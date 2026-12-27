import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1979247 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 123155503644696) (lf 548883) (lf 548883)) (lf 7315234853) (lf 5704884293) (lf 53332488618016)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 33538661834773) (lf 5436465223) (lf 16644907238)) (node (lf 6241394717) (lf 136902151184537) (lf 972894631594852500) (lf 1974385)) (node (lf 11476983971) (lf 35738356211743) (lf 51133398294605) (lf 141304224686305))) (node (node (node (lf 1695919) (lf 128654940913716) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 56630687948871) (lf 8302034753247350751392)) (node (node (lf 963870386017198226) (lf 136354475212896) (lf 963870386017198226) (lf 963870386017198226)) (lf 846777897163571348) (lf 62128917192783) (lf 1071986469458690250)) (node (lf 2214846487) (lf 102816351084699) (lf 118211661586583) (lf 141303419314353)) (node (lf 3691307043) (lf 105015911309487) (lf 121510733455565) (lf 3195149))) (node (node (node (lf 12013756563) (lf 105565599039546) (lf 12013756563) (lf 12013756563)) (lf 7583703087) (lf 120410416455883) (lf 15772442787)) (node (lf 101715631349909) (lf 855785096552530086) (lf 5704933443) (lf 132507057873101)) (node (lf 1318945) (lf 35738221977629) (lf 136904298930329) (lf 2039929)) (node (lf 3825606693) (lf 106115691389105) (lf 1826911) (lf 3195163))) (node (node (node (lf 99516339626131) (lf 128655746220096) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 7315529805) (lf 127008828350631)) (node (lf 102814874558611) (lf 35737953542169) (lf 8043744303020015894674) (lf 7584210991)) (node (lf 123708011454617) (lf 106115557138605) (lf 121510733439131) (lf 8389492828)) (node (lf 129204361732267) (lf 4765294659) (lf 123710025195679) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 131951596797976) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 14228693186) (lf 141302345490649)) (node (node (lf 10256777031044749778962) (lf 138552827412566) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 270245118056103956) (lf 14966989007) (lf 59930565173291)) (node (lf 10805813403) (lf 279256166205636650) (lf 52232641470487) (lf 132507192107241)) (node (lf 15235113123) (lf 34638576148527) (lf 53332555767885) (lf 141303956250817))) (node (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 127008023109831) (lf 9445746396616225063072)) (node (node (lf 18143619768341) (lf 1966192) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 7584096337) (lf 1071985919098699946)) (node (lf 6375596055) (lf 846779546229620890) (lf 972895731106496662) (lf 8892402629997261095088)) (node (lf 6912663591) (lf 864796144299262110) (lf 139103053766813) (lf 3326221))) (node (node (node (lf 29138736029715) (lf 123157785346106) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 120410416439491) (lf 61029808365607)) (node (lf 972865490711134356) (lf 855784546461073558) (lf 5839151123) (lf 139104396091597)) (node (lf 35736342732825) (lf 68723570810925) (lf 1794139) (lf 8121024568)) (node (lf 3825606665) (lf 141300197744801) (lf 6510338135) (lf 3211553))) (node (node (node (lf 117108525703317) (lf 117661971955796) (lf 117108525703317) (lf 117108525703317)) (lf 12282405043) (lf 14027432139) (lf 1071984270166769830)) (node (lf 120409073901723) (lf 4362543129) (lf 50583239802948) (lf 132507192090855)) (node (lf 1008911880453079192) (lf 139101174472861) (lf 122610245001371) (lf 141304224653533)) (node (lf 102816082649251) (lf 6644392003) (lf 122610245099679) (lf 3342701)))) (node (node (node (node (lf 1417373) (lf 102266661453876) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 5302181955) (lf 141302345490593)) (node (node (lf 118208171548823) (lf 128657491050586) (lf 118208171548823) (lf 118208171548823)) (lf 103915996995749) (lf 16040714443) (lf 131407546245347)) (node (lf 10805813397) (lf 105016045559979) (lf 51682885550102) (lf 141303419363561)) (node (lf 3557138469) (lf 4228341791) (lf 68725987057693) (lf 1157563659344150720))) (node (node (node (lf 3025491222364862709779) (lf 119858981978166) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819226795) (lf 126458200178887) (lf 6913024035)) (node (node (lf 252219172996694024) (lf 131956831289446) (lf 252219172996694024) (lf 252219172996694024)) (lf 252231819058266134) (lf 132506252353741) (lf 62129722712109)) (node (lf 14966595743) (lf 35738222026797) (lf 136903762043093) (lf 811091)) (node (lf 127005338427555) (lf 292768064666533936) (lf 139103322218701) (lf 3260687))) (node (node (node (lf 46731190542357) (lf 131953878499386) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 981897982156300482) (lf 468430992672604198)) (node (lf 1269787) (lf 31339772813337) (lf 14698586323) (lf 1080994218401956012)) (node (lf 10625756950164884652056) (lf 106115557187757) (lf 423388948615282714) (lf 141303956054201)) (node (lf 1400875) (lf 106115288670369) (lf 6376087639) (lf 3244331))) (node (node (node (lf 954848893111279762) (lf 126458065109076) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550856883) (lf 14027432133) (lf 7584161895)) (node (lf 981886983818403986) (lf 101717107974297) (lf 119311307530389) (lf 132507192058031)) (node (lf 2885984291) (lf 9298023808194401697964) (lf 999920078253801626) (lf 140754468831452)) (node (lf 837765199746654370) (lf 13624729795) (lf 1008928926440472734) (lf 3219847)))) (node (node (node (node (lf 385055) (lf 119858847760436) (lf 385055) (lf 385055)) (lf 15906349229) (lf 6912860231) (lf 141302345474209)) (node (node (lf 118209782145171) (lf 1835104) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 8781650092566125297862) (lf 130307900137643)) (node (lf 14832345237) (lf 103916399583387) (lf 122610110881943) (lf 132507057856721)) (node (lf 12080947362) (lf 106115691405487) (lf 123709890978005) (lf 3195139))) (node (node (node (lf 14161191059) (lf 128655075131446) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 1663051) (lf 15772475619)) (node (node (lf 119307280507029) (lf 136355548954736) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091735) (lf 131956429430988) (lf 68727060930605)) (node (lf 12819095703) (lf 68723570860085) (lf 136903762043033) (lf 1859795)) (node (lf 126455515504802) (lf 106115691421881) (lf 8265136760400524181660) (lf 3277077))) (node (node (node (lf 10182981046451145187346) (lf 119859653066816) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 131954281685166) (lf 1679437) (lf 128108608643239)) (node (lf 10404224882845128286226) (lf 66524816023607) (lf 14430134467) (lf 62129856929895)) (node (lf 123705863954585) (lf 103916399665309) (lf 122610379350227) (lf 140754200232120)) (node (lf 10994520702001000833058) (lf 9445602264933595545760) (lf 6376054815) (lf 3350935))) (node (node (node (lf 30238247673875) (lf 138552693194836) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 15906480325) (lf 925801)) (node (lf 4093878299) (lf 136901614297241) (lf 119311307415701) (lf 1080995317913796782)) (node (lf 6644129827) (lf 9298023808193998979228) (lf 53332555817045) (lf 1153060608667254972)) (node (lf 3020251173) (lf 15235375299) (lf 53332622934096) (lf 105563317338136))))) (node (node (node (node (node (lf 141841429446674) (lf 1245208) (lf 141841429446674) (lf 141841429446674)) (lf 7315365933) (lf 1459212463857246274) (lf 141302345490653)) (node (node (lf 47832446984211) (lf 128657222615126) (lf 47832446984211) (lf 47832446984211)) (lf 270246767524986916) (lf 4058707078566841499718) (lf 16644964585)) (node (lf 4093878293) (lf 864792845495992472) (lf 990909030104334484) (lf 508967238281003088)) (node (lf 12013854883) (lf 4362592311) (lf 68725718605909) (lf 141304224686273))) (node (node (node (lf 13825851550) (lf 131953475846196) (lf 13825851550) (lf 13825851550)) (lf 4228243499) (lf 118211393151171) (lf 9445746397716005191840)) (node (node (lf 963870386419859607) (lf 138553498501216) (lf 963870386419859607) (lf 963870386419859607)) (lf 828761849185206420) (lf 6510223437) (lf 1071986469458690218)) (node (lf 2080595991) (lf 855787295844221098) (lf 122609976533143) (lf 132506789224625)) (node (lf 6912532515) (lf 105015911309471) (lf 139103053766869) (lf 3244301))) (node (node (node (lf 14161240211) (lf 116560715481146) (lf 14161240211) (lf 14161240211)) (lf 62126769446959) (lf 120410282221763) (lf 1053968771877191842)) (node (lf 119307817394325) (lf 855785096552530070) (lf 5704933395) (lf 132507057873069)) (node (lf 35736342749209) (lf 68723839311925) (lf 1008925627905638552) (lf 991336)) (node (lf 7046832165) (lf 106115691389089) (lf 53332690034775) (lf 3244315))) (node (node (node (lf 117108525670547) (lf 131954281152576) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 7315497029) (lf 1071984270166999238)) (node (lf 120409073885339) (lf 66524816023605) (lf 1744981) (lf 7449960551)) (node (lf 864779649745649816) (lf 106115557138589) (lf 121510733373595) (lf 8389492796)) (node (lf 102815948431523) (lf 6644342851) (lf 123710025162959) (lf 3162467)))) (node (node (node (node (lf 13020446866) (lf 136349643374616) (lf 13020446866) (lf 13020446866)) (lf 12684992683) (lf 116561924366530) (lf 123710025179297)) (node (node (lf 100615582834835) (lf 123159932829786) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447603) (lf 16040730831) (lf 59930564976683)) (node (lf 10537361557) (lf 279256166205636634) (lf 51682885648454) (lf 141303419363565)) (node (lf 8338730055520019054755) (lf 34638576148511) (lf 68725987057749) (lf 141303956119745))) (node (node (node (lf 3422724115) (lf 105565330604086) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 117661570228418) (lf 1859683)) (node (node (lf 2066179465188917542920) (lf 2031736) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 31339772698647) (lf 123709085573325) (lf 1941613)) (node (lf 10805829787) (lf 855786745484361882) (lf 999917878962077846) (lf 9445818464107209818288)) (node (lf 56628540137507) (lf 864796144030826654) (lf 123709890928845) (lf 3162383))) (node (node (node (lf 46730922074131) (lf 1523770) (lf 46730922074131) (lf 46730922074131)) (lf 7583834161) (lf 129206509461699) (lf 56631493189671)) (node (lf 972878684850667668) (lf 1515577) (lf 6107586627) (lf 139104396091565)) (node (lf 53330676293661) (lf 68723570810909) (lf 52233044189211) (lf 8121024568)) (node (lf 468405150122541064) (lf 106115557171377) (lf 53332690001951) (lf 3277089))) (node (node (node (lf 117110136316053) (lf 119860995244116) (lf 117110136316053) (lf 117110136316053)) (lf 12550840499) (lf 13758980293) (lf 1071983720075411622)) (node (lf 120409073868947) (lf 8120705081) (lf 50583239802900) (lf 132507192090831)) (node (lf 1008911880453062808) (lf 139100905971885) (lf 120410684874907) (lf 141304224653501)) (node (lf 129204361715875) (lf 13356277955) (lf 1008928926708973774) (lf 3285391)))) (node (node (node (node (lf 1679517) (lf 105565196386356) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 5839052867) (lf 123709890961617)) (node (node (lf 118209782161559) (lf 131956025983066) (lf 118209782161559) (lf 118209782161559)) (lf 103915996995733) (lf 14966972615) (lf 131407546245323)) (node (lf 12684894365) (lf 105016045559963) (lf 119311441748167) (lf 132507192074449)) (node (lf 1315079681447600162) (lf 4228309039) (lf 68725718556749) (lf 1157563658807279808))) (node (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 5436399685) (lf 7181459523)) (node (node (lf 252219172996677640) (lf 138553901154406) (lf 252219172996677640) (lf 252219172996677640)) (lf 279253966913847318) (lf 123159329751244) (lf 68726792478797)) (node (lf 10671579287) (lf 68723839311931) (lf 119311441764505) (lf 811059)) (node (lf 127005875298467) (lf 292768064666533920) (lf 139103322218653) (lf 3178773))) (node (node (node (lf 46732801155093) (lf 138550948364346) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 1053955576194228418) (lf 495453140528185382)) (node (lf 50031738724379) (lf 66524279136309) (lf 14295916739) (lf 1135037413930401964)) (node (lf 88521357631641) (lf 106115557187741) (lf 423388948615217178) (lf 136904835801273)) (node (lf 58827831877675) (lf 141300197695649) (lf 6376087631) (lf 3260715))) (node (node (node (lf 954862087519248530) (lf 128657088397396) (lf 954862087519248530) (lf 954862087519248530)) (lf 12282388643) (lf 14832771277) (lf 8121032807)) (node (lf 1286173) (lf 136901614297269) (lf 121510330785941) (lf 131407411994831)) (node (lf 2886000675) (lf 9298023808194401697948) (lf 990912328639266970) (lf 140754468831420)) (node (lf 1053937981860438178) (lf 14161600707) (lf 1004422578034032798) (lf 98966247473176)))) (node (node (node (node (lf 148439304618014) (lf 123157382692916) (lf 148439304618014) (lf 148439304618014)) (lf 8707709976289488486564) (lf 6912925767) (lf 141302345441489)) (node (node (lf 118209782210711) (lf 126458870415456) (lf 118209782210711) (lf 118209782210711)) (lf 101716973625493) (lf 1712209) (lf 131407411962027)) (node (lf 14832607389) (lf 105015911276715) (lf 119311441649815) (lf 132507057856689)) (node (lf 12081004709) (lf 106115691405471) (lf 123709890977997) (lf 3219847))) (node (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 58829979623499) (lf 15504007363)) (node (node (lf 101715631349911) (lf 138554572243056) (lf 101715631349911) (lf 101715631349911)) (lf 105015642841255) (lf 1728595) (lf 13429734148749316948012)) (node (lf 14966579351) (lf 68723570860077) (lf 136904298930389) (lf 1859763)) (node (lf 126456052375714) (lf 106115691421873) (lf 9298167940976811278492) (lf 3293461))) (node (node (node (lf 10182981059645553180693) (lf 123158187999296) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 1466419) (lf 5436448843) (lf 131407277777095)) (node (lf 10404368998033204142098) (lf 3825655833) (lf 14430134419) (lf 7584211051)) (node (lf 123708011454623) (lf 139100906021045) (lf 122610379350219) (lf 136904768684216)) (node (lf 10994736874783114616866) (lf 9445602264933595480224) (lf 105784551419033653416149022) (lf 3227973))) (node (node (node (lf 47830433718291) (lf 119861129461846) (lf 47830433718291) (lf 47830433718291)) (lf 6863008549520194945170) (lf 15906611405) (lf 991337)) (node (lf 6241361947) (lf 106115288703129) (lf 121510330671253) (lf 1080995317913600174)) (node (lf 11208532131) (lf 1564735) (lf 53332555817037) (lf 141304224751857)) (node (lf 7315234859) (lf 8338874188302428700867) (lf 53332622934048) (lf 116558433779736))))) (node (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 3984766962290204688420) (lf 117111747289283) (lf 123710025212065)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 270246767524986900) (lf 14027448523) (lf 1925227)) (node (lf 6241361941) (lf 1531963) (lf 990910679573102740) (lf 508967238281003056)) (node (lf 15235080355) (lf 4362592303) (lf 51133398294557) (lf 141304224555201))) (node (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 127007486173379) (lf 9445746397716005126304)) (node (node (lf 963870386419851410) (lf 1884262) (lf 963870386419851410) (lf 963870386419851410)) (lf 846776247694688404) (lf 7583965261) (lf 1071986469458493610)) (node (lf 4228112411) (lf 855787295844221082) (lf 999917878962176198) (lf 9445818464107210014928)) (node (lf 3691372583) (lf 864796144299327662) (lf 121510733455517) (lf 3260685))) (node (node (node (lf 7748434236364146507923) (lf 117660227125306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362477613) (lf 129206375243971) (lf 1892455)) (node (lf 119309428007061) (lf 828762948696850582) (lf 6107619411) (lf 139104127639757)) (node (lf 53328528793625) (lf 68723839311917) (lf 1117012018962530456) (lf 8121024568)) (node (lf 3825508361) (lf 141300197744825) (lf 6510338139) (lf 3277083))) (node (node (node (lf 117110136283283) (lf 136352327729216) (lf 117110136283283) (lf 117110136283283)) (lf 3691405347) (lf 7315628109) (lf 1071984270166999206)) (node (lf 102815008776339) (lf 3825639449) (lf 51132995624981) (lf 7449960527)) (node (lf 1008894837821505688) (lf 139101174472885) (lf 122610245066955) (lf 8389361724)) (node (lf 129204227498147) (lf 5570617411) (lf 123710025162911) (lf 3228003)))) (node (node (node (node (lf 204809) (lf 138548666662936) (lf 204809) (lf 204809)) (lf 15906218155) (lf 14228750533) (lf 141302345490641)) (node (node (lf 118207768879251) (lf 1785946) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740197) (lf 13893198023) (lf 495455339820105802)) (node (lf 12684861595) (lf 270248416591036442) (lf 51682885648406) (lf 132507192107217)) (node (lf 1351717) (lf 4228341815) (lf 53332555767837) (lf 141303419248833))) (node (node (node (lf 5570207763) (lf 116560447045686) (lf 5570207763) (lf 5570207763)) (lf 16040468655) (lf 126457663250626) (lf 7181492323)) (node (node (lf 252219172996694036) (lf 2064508) (lf 252219172996694036) (lf 252219172996694036)) (lf 279253966913945638) (lf 132505178595533) (lf 68727060930667)) (node (lf 10805829783) (lf 1548349) (lf 999917328870719638) (lf 9445818464106941382832)) (node (lf 56628540203047) (lf 860289795624386718) (lf 139103322218709) (lf 3211535))) (node (node (node (lf 46732801122323) (lf 126456320278586) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 129207314800843) (lf 495453140528414790)) (node (lf 972878685320454294) (lf 35737953558581) (lf 6107586579) (lf 1135039063399416012)) (node (lf 53330676293657) (lf 95509714816837451367415836) (lf 51133398278171) (lf 141303956185305)) (node (lf 468405150793646088) (lf 106115557171361) (lf 6510338127) (lf 3309861))) (node (node (node (lf 117110136348821) (lf 123159530176596) (lf 117110136348821) (lf 117110136348821)) (lf 12148170915) (lf 14832738507) (lf 1908841)) (node (lf 837756402579759250) (lf 8120639513) (lf 46734747664404) (lf 132507192090799)) (node (lf 1335331) (lf 139100905971869) (lf 999920078253867210) (lf 141304224522429)) (node (lf 129205167055019) (lf 13624713411) (lf 1008928926708973726) (lf 3252619)))) (node (node (node (node (lf 1679533) (lf 116560312827956) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 6912794691) (lf 141302345474265)) (node (node (lf 100615985488019) (lf 136354072559706) (lf 100615985488019) (lf 100615985488019)) (lf 99517816152213) (lf 16040714439) (lf 131407546245291)) (node (lf 14832378013) (lf 103916399648939) (lf 119311441748119) (lf 132507192074417)) (node (lf 99517413499043) (lf 4228309023) (lf 68725718556701) (lf 3162371))) (node (node (node (lf 10403094675) (lf 1490998) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 57179973926920) (lf 7181459491)) (node (node (lf 88520954929301) (lf 131957099724906) (lf 88520954929301) (lf 88520954929301)) (lf 101717107957911) (lf 131955422773452) (lf 68726792478765)) (node (lf 12819095707) (lf 33539064504365) (lf 136904298930391) (lf 679987)) (node (lf 127005875364007) (lf 292768064398032928) (lf 139103053717709) (lf 3195157))) (node (node (node (lf 46732801187861) (lf 116561118134336) (lf 46732801187861) (lf 46732801187861)) (lf 105564995961004) (lf 1053962173398221003) (lf 495452590436827174)) (node (lf 50031738740763) (lf 4362543159) (lf 14295916691) (lf 1135039063399170220)) (node (lf 106113677910173) (lf 139101174472891) (lf 414381199000682522) (lf 140754200363224)) (node (lf 32438747488291) (lf 7121298999747529801888) (lf 6376087583) (lf 3309867))) (node (node (node (lf 954862087519273109) (lf 131955623329876) (lf 954862087519273109) (lf 954862087519273109)) (lf 12282388627) (lf 15906513101) (lf 860263)) (node (lf 2214830107) (lf 106115288719513) (lf 121510599237829) (lf 131407411994799)) (node (lf 3422871587) (lf 9298023808194401632412) (lf 999919527894007962) (lf 140754468700348)) (node (lf 1053944579064430763) (lf 15235342531) (lf 1843297) (lf 100065759117336)))) (node (node (node (node (lf 1433759) (lf 1474612) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 47834057990211) (lf 123709622460577)) (node (node (lf 819742003801809042) (lf 128657893703776) (lf 819742003801809042) (lf 819742003801809042)) (lf 103915996881045) (lf 6510223439) (lf 131407411765419)) (node (lf 8117414157133615939732) (lf 105015911276699) (lf 122609976631495) (lf 132507057660081)) (node (lf 1368103) (lf 106115691372719) (lf 139103322218715) (lf 3227907))) (node (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 50033081278531) (lf 15504007331)) (node (lf 119307817394327) (lf 105015642841239) (lf 5839167571) (lf 13429788191944845393964)) (node (lf 14966841503) (lf 68723570860061) (lf 123709622493337) (lf 1728691)) (node (lf 3288653861) (lf 106115691421857) (lf 9298154428528259072156) (lf 3211543))) (node (node (node (lf 99516071190675) (lf 1572928) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 6241755211) (lf 131407277777063)) (node (lf 102815008792731) (lf 66524279136281) (lf 14698569923) (lf 7584211047)) (node (lf 106113677893785) (lf 139100906021037) (lf 122610379350171) (lf 1153058409375531192)) (node (lf 96218878664867) (lf 9445602264933327044768) (lf 123710025195735) (lf 3277149))) (node (node (node (lf 30238650343447) (lf 123159664394326) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 8707854109071898132676) (lf 136905372803303)) (node (lf 2214830101) (lf 136902151184565) (lf 990910679573217476) (lf 1080995317645164718)) (node (lf 11476967587) (lf 35738356244535) (lf 68725987057755) (lf 141304224751841)) (node (lf 3288703013) (lf 1613893) (lf 436900847076114464) (lf 117657945423896))))) (node (node (node (node (node (lf 1597587) (lf 128653061865496) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 13691822274) (lf 123710025179345)) (node (node (lf 10256632915856673923090) (lf 136353804124246) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 252230719546621972) (lf 14027448519) (lf 59930565173323)) (node (lf 6241624093) (lf 33539064487979) (lf 1761367) (lf 508967238012370992)) (node (lf 12013887651) (lf 4362592287) (lf 68725718605901) (lf 141303956250849))) (node (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 127008023044291) (lf 9445746397715736690848)) (node (node (lf 1253401) (lf 1917034) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 62128917192781) (lf 1062978719843958954)) (node (lf 6375596059) (lf 855787295844155546) (lf 999917878962176150) (lf 9445818464107210014896)) (node (lf 6912598055) (lf 864796144299327646) (lf 139103053766861) (lf 3293453))) (node (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (lf 7583703085) (lf 129207314784459) (lf 57731273482279)) (node (lf 828750302635278484) (lf 855785096552431766) (lf 5839151171) (lf 139104127639725)) (node (lf 53330676293663) (lf 68723839311901) (lf 1117015867454570648) (lf 991288)) (node (lf 7046897701) (lf 106115691323553) (lf 53332690001999) (lf 3178785))) (node (node (node (lf 99516339658901) (lf 138551351017536) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 3984911095072614334532) (lf 1044962122311188646)) (node (lf 120407194820755) (lf 8120639541) (lf 51132995510293) (lf 7449927759)) (node (lf 1008911880453079196) (lf 139101174472877) (lf 122610245066907) (lf 68726725247036)) (node (lf 129205167038635) (lf 6644359235) (lf 122610245099727) (lf 3309933)))) (node (node (node (node (lf 147339658756124) (lf 100067638165556) (lf 147339658756124) (lf 147339658756124)) (lf 11879686309) (lf 1630279) (lf 123710025113761)) (node (node (lf 100615985504407) (lf 126458467762266) (lf 100615985504407) (lf 100615985504407)) (lf 101716973740181) (lf 14966972619) (lf 495455339820105770)) (node (lf 14832345243) (lf 105016045559987) (lf 47834259308566) (lf 132507192107185)) (node (lf 3557072931) (lf 4228341807) (lf 68725987057741) (lf 1157563659344281824))) (node (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 126458200121538) (lf 6913024067)) (node (node (lf 252215324504653832) (lf 128658296356966) (lf 252215324504653832) (lf 252215324504653832)) (lf 279253966913945622) (lf 132506252353743) (lf 62129722712141)) (node (lf 12819112095) (lf 35738222026805) (lf 123709622509781) (lf 9445818463007429755056)) (node (lf 100617059360931) (lf 1581121) (lf 123709890928797) (lf 3244303))) (node (node (node (lf 29139004497941) (lf 128655343566906) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 129207314768067) (lf 495453140528414758)) (node (lf 972878685320454292) (lf 3825655861) (lf 14430150867) (lf 1135039063399415980)) (node (lf 10625612834976808796184) (lf 106115557187765) (lf 423388948615282762) (lf 141303956185273)) (node (lf 468405150793629704) (lf 141300197728417) (lf 6510338079) (lf 3162411))) (node (node (node (lf 810733705035423890) (lf 1736788) (lf 810733705035423890) (lf 810733705035423890)) (lf 12148170899) (lf 15906480331) (lf 7584161895)) (node (lf 981871590655615122) (lf 106115288719541) (lf 50583239688212) (lf 132507192058063)) (node (lf 2617548835) (lf 7084401006900703232156) (lf 999920078253867162) (lf 139104127525053)) (node (lf 129205167022243) (lf 15235326147) (lf 1008928926708908190) (lf 3187075)))) (node (node (node (node (lf 13691617436) (lf 117659824472116) (lf 13691617436) (lf 13691617436)) (lf 15906218149) (lf 5839118407) (lf 123709890961569)) (node (node (lf 118208171532435) (lf 138553095848026) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447589) (lf 16040845519) (lf 130307900334251)) (node (lf 12684861589) (lf 103916399648923) (lf 122610110881991) (lf 141303419347177)) (node (lf 11544076450) (lf 106115691405495) (lf 105180088500219139439820828) (lf 3187075))) (node (node (node (lf 12013707411) (lf 126456051843126) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 57179973910536) (lf 13060772241828601151522)) (node (node (lf 101715094462613) (lf 138554169589866) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091751) (lf 131956429430990) (lf 68727060930637)) (node (lf 14966579355) (lf 33539064504349) (lf 123709622509721) (lf 6577340466)) (node (lf 100067236438178) (lf 292766964886405152) (lf 139103053717661) (lf 3227925))) (node (node (node (lf 10182836931263069331474) (lf 117660629778496) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 131953275027628) (lf 1053962173263995074) (lf 128108608643271)) (node (lf 50031738707987) (lf 35737953558553) (lf 14698602707) (lf 1957999)) (node (lf 106113677910169) (lf 103916399665325) (lf 423388398255423514) (lf 140754200363192)) (node (lf 58827831861283) (lf 9445602264933595545776) (lf 6376054863) (lf 3277117))) (node (node (node (lf 1237015) (lf 136353669906516) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 14832738501) (lf 8121098345)) (node (lf 1946378261) (lf 136902151184567) (lf 121510599237781) (lf 1080995317913796814)) (node (lf 6644097059) (lf 9298010295745849426076) (lf 1810525) (lf 139104060407996)) (node (lf 1417261) (lf 14161633475) (lf 53332690051153) (lf 102264782405656)))) (node (node (node (node (lf 1695903) (lf 126455917625396) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 56630687883331) (lf 9445746397716005191888)) (node (node (lf 963857191877664914) (lf 131956428636256) (lf 963857191877664914) (lf 963857191877664914)) (lf 846777897163571364) (lf 7583965263) (lf 129207851638955)) (node (lf 2214846491) (lf 105015911211163) (lf 122609976631447) (lf 141303419314385)) (node (lf 3154436131) (lf 106115691372703) (lf 123709890977949) (lf 3178765))) (node (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (lf 4362477615) (lf 58829979607107) (lf 15772442819)) (node (lf 119309428007063) (lf 105015642742935) (lf 6107603027) (lf 139104396091627)) (node (lf 8191210140627843104918) (lf 35738221977645) (lf 136903762026649) (lf 15168323762)) (node (lf 3288653833) (lf 141300197744829) (lf 9298167940976408625308) (lf 3162395))) (node (node (node (lf 117108257235091) (lf 126456722931776) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 7315497035) (lf 128108608413863)) (node (lf 120407194837147) (lf 4362543157) (lf 14698569875) (lf 7584211023)) (node (lf 123708011454621) (lf 139100906021021) (lf 121510733439179) (lf 2072701)) (node (lf 102816082665643) (lf 9445602263833815416992) (lf 123710025195727) (lf 3277151))) (node (node (node (lf 47830836387863) (lf 1753174) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834789) (lf 1695823) (lf 16108036326)) (node (lf 4093911069) (lf 136901614280857) (lf 990910679573217428) (lf 1076488969238724782)) (node (lf 15235063971) (lf 4362592315) (lf 53332555816989) (lf 141304224751809)) (node (lf 7315267629) (lf 5704818755) (lf 53332622835744) (lf 119856968712216))))))
set_option maxRecDepth 524288 in
private def p1979247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aae2c8834b0ec92aa63b1876106960d242c7800e809f013c1a58284954f041414247a7801e1f843d34aa58ba22a8e262850a95431cf41924a9f8d5a1d8a54ec57d10d52a6e39384750e592a6612e808105a20ac24b6c96d06451f6e3f687da952f1cd44f64a9586aa1dca549c035021601ca548c18303020c8a547c57d0ec12a362bb85fa951702043fd4a8984120c8a543c1ab0c62193a542c1ef06452a0e3568872945b09e45164a8189ae1cfa53fc12b0212059253ec15b01d204fa53dc44b07f529e6262886a8d9f0cac191810d11b11b3636680150d9d282e0218a0a94ef098c1c6830a94eb06cc1644a73802600443684a7189a2168c3ba89a914df15b410c810d11ea005a1d3c139027a241a1d2c3a7003a0e924f0c63d13c129b6040850e94d71ccc3264a69801a02ba533c42b090e12543944a658b6e16d400b4a638b6216cc00b45c78b8e17fc240850a94c3004c00a836e94bf04f41d44a5d89521b6433786ad0e05296e151829f022e01c252cc4750965295e12f825d10512956267853109fd294e239872a94a304e42964a4f8ade15c41fb8452949b04342b947ab8fde1eaa525c3ed08a5292608b895e948f097c1414a4586421cfa521c5770ec129062e48a04947f05341d94a3d8f12255a51dc78912a528e634f8574946f18b43718a02946b01941504a338d3e0caa518c04101d928be138873e945b00ec1924a2b84d61cfa514c4cf0a49289e002800909c123be15788ef05591ebe3d7801a944b13142864a23871a2752510c6ad0ec1276600380eb13b1287e03b82ae943b1cf422788d1064215d250dc4c513d9233600188cd0f8d286637e86a0942f09ac1924a1580d6033a509c3390ec919de33b874494230be40664a0f8db218b43264a0d80ca0a92505c9f90e7d282634d832a940f14e44bf4a05829a17ea501c1a90c9d280625485f893ff097439b49fd84960ec24fdc0c5017e01124fcc005000e190a4fbc4bd136127d602389e493e70cb43b249f185fe033a4f7c4bd0a191d2633d874893db020428649eb84961c124f4c4df01d9279e2e485f893cb12f427549e3836619aa4f0c1b30ccd277e2ce877493bb12fc275496f829a25ba4edc4530ad92766229857493af114c2b949d584c60aba4e9c2f304d20a7a4e8c2ef07bd273e2638794939b162c3b049cb829a0dfc1d949c98cfa1dec3ab49c7829a02c24e2c2630e6d270e04080b0938309744dfc383055926f625486db0e05235646a801a937712a438149b984ba0aba4dbc04f0509250e0298942936b1b8c327479f8f3e003a4d9c4bd0f2f014c27547958f2e1e524d8c41b0a1526be1a18764935b014c142493d89ae24f24d5c1d303ae15442a780d301ae10fc21d88ce86e70fb4235840a86e30dcc0088370935313442b7493b8f06269c49386c91275269e3ba87730b6e257a4d2c03d0139249e1b48926934706c433349a18de206c433249838852260a4cfc47b002e16cc369499d89b2109c4cd86630a5a1bc4377809b0045266e00484271333198c33386f1036d265e44c853510fd265623b840a932719e445449918de21cb24c7c98b0d961b2446e8017131b0da43ba498b8ee21dcc1b388dc931300340594987825a04e41ed48dd8b5223724c2c365054124be299892e929f045423d894e93071bbc331498183660b12308c611019925fe17f875892fb0bfc3ab497b8c72198a4bcc19d058925de29c875a839f092c0e744ab895611f24bac41b0c9925ce135834f053d0b7616e874692e30ce4185496f895217fa4b6c73b0d45254626b895092d70b2c3ac496987d610b24b3c2f30eb52596075832a92c70d943ba49618d561d8a4afc6c9129d25161cb894492bb1254396495b846a008a4acc57d0bf5255e33e875492ab0bcc3ac495385fa1d624a8c5dd0a4d253e3658016929b1b8c32a47bf8fde1efa4a5c32d07651f063f887c09293113c2b9494786b60c924a2c2710585250e25e84ec928309a417982c2927f0ccc3b2493d8bce11342ba493b8b6a1dc249cc535126f1e2c3aa49358a621d6a499c5310eb124c617e8756925f133c294492d84d20bbc161492989a224a2495c44f0ae924a62cc856e921b14d4486492786ce005a492c77f0eb1248e31686e30c9924862be8764923f1064326491d85ee1d5a48dc2f70eb12466207850a922f0bf43c48756922b18b439b491384d20bcc16249118a6a243e33e890d8f0e1d523e9c7eb0fa5242e12f83390505242608d85bb08da11ec35348f588da23d2483c4cf0a62149a482c25d050a0ecc05482ae9207125447e490183de1aa247fc6e90d5123f611c802291f711bc106801691f311bc2b948f78a1a2004040883291eb11bc3b848f38e7a0c5c2b748f183be0c9a477c085010623b60d581ad0f331e6400148eb808e13aa474c11b0649239e192813d0add2396075856e91c7020415748e183520ab246fc6390e7d23762d3801691b70d7c46548d98d461aa410c846f002d235e223801691ab1eb43cdc00f0f361e82469c6d90c9d1e563ca800291a318fc22786a6919f000c00787950fde1e7a466c7ef0f29232e36386c5002d2326135834f0649231e1a18762918b11241fd479980361e643f887ac91871eb400d48c187de0fb435048bf812614a245ec06b0a010b8e171882a85b30b4c41582e3101d0b4e16982d91025) (ReplayFast.packedGroup 6 0xec4523828506160c2411f8245031e013406d87d38f861f143e981db0006130626086330e6d2e1e1978b85828e0eca5c1c4bd0e6d1f0612f833700ab0154142421f84be0dfc197830b06120a141d8802901b6087c3e045fd829e17f25c0cb7d16ff0b9c4554b7d8e8e22aa5bdc07f16f622b25acc25f06fe2d625bdcb7b10dd29be3ba877114de15ba59bcb270b4e16a459b4b7b860a2932538c48f149529362d187750ee208642688a71149a045c00b88f50ae600d45794a4d843213442d1850308f2101c00b83ed14992cf60238b3c80ff01fc40e4b798dd2198a03fc07f11312dbe3f0883281ab226c36e889e815315e425f879680ff02a403f8b4701a92d4e2c685890f3526ae12f8b6e81ab22ac5bb80d511191ede2bb8a008e8b13042618794899b14e459640d581aa133443784bf0af21e5c2bd8539100515ee3a28758899b097c1bf832f05be2b0c1858a47050a0c241d880d301ae063c0c8823f03b61f543e887b70f4e01642bd84bf0a9e1cdc1f4800281ab133406a48cd9402202206ac25f0f5e21bc25f85790e6e15443cb85fb0c6a034c06b80d5119a053a3a2c85d0602200a266c25f06fe0cbc16f8ac306120ec452381bd055a2d4c29c87fb097e15e44d540a9913202a440e41c38f5e1cdc2668002815301fc12f80a916f20b9c45688a7167221741bf832f0506070c3a24b79915a22ac45385310eb22ce4165885d06fe0cbc56183b1148e266c0de8b10815301fc0548b778b8a2232054cb47015219b445581a78a621d52054cb47111a22ac29887590596097c0d388a512ae22a425486db0e0e092c42e82f7167620d4401838d16220abc0de85ff01520a1a0d3c25f034e24524e3c00d138d2dd6267853316db024c29347af8c66132e2658736834f132c266862d0dc6097c33a89b50c9a069c0d1841900062db43ca87af07220c2c19b83350f3e2dce2bd84a3894617e20e1c1c307612dc604982c296df0cd40c8828296db133426580d50f312dae25488b4964712f45914b69940222125b3caf516212d9608d85b896c712f42854b6183522c425afcb43105d2d7612582df07612d6e180875c96b30cbc142830b15860ecc07a8029023e036c02c87b50f852d5e24a842a96ab27b441d467b8cf61d0a592c7a90f2a18cc0ed407f96262c944568899103a21fc446825f098a2d1c455873700fe21741bf82df065e2b0c52383b1100606f429f82ad16a7266c3ac407f9672229c31686330c6a229459d880313da142c286883500f601fc17b80030eae19b433e841711521ebc36d84a916a309043834b4f87220e3c46a4b4d898a1cda5a5c73b05852d264328b4785ce1d1a5a2c67d0ead2d0e3ac82f705f21fe25a0c53f167f0be43ac4b3d85960a1259dc53f16592ce659385b70b6a2cde46589270ee52cd623f87aa966717e4598c43309d1139e2738288965f097c39b4b2d86021d62595c121005e03d406c4b2985f21d5a592cb2510dd2c9e3b8877506d2232a592cb13113221fc4468579098a2c8e274850b164310cc2fc4b1f8a861d6258ec27303712c6e47a83fb08f211dc3b84b198d561dc258bc14f162b1e743e547c18f82230a589cb131116174443e4b138b8a172443d4b1184c60ab20f0c1e10d492c3e28083eb0a512c36450857d11292c2e00583f50a512c261be833307611b3e0f786ce8943129c25088d4960f02042884b0582620592581c233046e062a580c1b10cd52bfe0f78ab30d452bf655986a095f7008424786a90fca07c257cc493091e0fea57bc13b014526d631689b495eb0dfc1c6882a95e704dc0764add95ba22a2578c4970dfa2bbe00e85f08bdb1904136873e8bd717b400f85ea95db1c4438b86a095d7134c31f873e95d304ec04f4ae78c76198a572c26d0e7e05fc14f4ae385420a9c136819695c3140427f84770b7604540674adf85d20b543fa4add8d5a229a564cac915b722642be888c95b31ffc0408830959f18fc320800a8fb32b3c3ec4ad795aa16ec27e4ad58a02046427e4ad384de135439f4ad181320b0a567cac90ec60ce440d857d10312b3610386a295970fb4202899c8fe3001413787f09593284c40e4ac7802603b24cec6a10fca1b524cdc83505f2200a3f8c0650fdf0a8c1508215032d1f663ec87608fdb0df416a83b08fd7113c1fd47e58d42083435447e3829a0ba41db47e184c60df416a88e08fb321242be88468f9f18ec4ce47bb8c76266a007c7d9001d1ede3f087ba80371fac00d479d8fd61e723d2c7ed0f49000e3f680028f6b1fb43db47b18fe21ed231bc7ef0c6d1ea63f787ce8c6f1f8c31b47a58fca18da00dc7b10035003e3d4800e8f471e8c007479d8f4a003a001c79d000524063208900920b0b444824a0b8082282a4ecc4df13b1263e3c1898e929b18b44a64a7584e629d24a3c26b128d268631e89a0934718f44d148ff8c7223fa54ac77f15292b1617e8972949711ac5254ac3829a0b841d94ac1823616fc55fc01506f12af6214866a8a8b189430f81610a892aee24b84890e592ae6393848b0e5d2ade22686390de61a82554c2d111c51eb634c85728f4304241ec46e595561b9400d87ad0fe21e8455486b50d66003a55ac1370649253e3b9894f0ee92ace36086c3002d2ac64658772955f079c1914aad885212623d5c7ab0035100e10681f287c310d421b83e10805)) (q (ReplayFast.packedGroup 6 0x6c5a987cb09411f4e12f887510c60dfc19782df170e0ec41428a4706160c244d5823f0052063c3e98bc0829f12a42ff8bf9029d30265d2885c8f6730243d988ac97fb0b944db89ab0f351ece2718b8100fe1dfc3bd8bfd0f663014605c37f16bb0cbc5ae47b384be224c431837f065e0b7c1d983b1050a291c18583091356052c11f8029031e01643d987a90f2a1ebc0ed4bfd80fe2e043bd877f174a21642e2886305ca26ac4db8bfc828b051446a4c09915a15245c084e300fe1dfc5accb5910b9301e254870697c7097c19a8be2980b1dfc42e45fd8bfa15b2601c579140130061ce8b9897ff109c005448389be09d439f443d8f361e7c46187950dbe10f42414bfd8cf2138c00684a916e61e8c3ed83e097f7124c2f74b5985be2d625fcc4a9140204042ff4bf7894a1abc3814bf584e62fce320873e97e3113c00545fd826e15ca250c4a10bf92fbe0a7801b0f952fb60da866a97d706bc1604be9821600d40374be78216140a5d8c8cb0eed0cde12f8336954f20ec5ba8884866f0cdc55349b784be0cdc4db41fb86761d8c0fd830896a31b845a84b0d87220e3c461468b84c60b6c47141c586fe071203fc07f103907161998a3e80ff1a2c17282e7059e071403f8b0d111620cc450880116822efc4364b0d8d160b9416781c500fe2ec458687dd10622d043ff4b0d8d160b9c03f81c516192a762c58a9c961b2c34509468b8d1622625dfc58314251a2e0e2807f0d161f745d884e30f7d1a2e5d88bbf0fba0e344188b410d161ffa5dfc7dd177d2f4e2678500977f1d1c44a4bb1976221ac3eec57d1425088e091802f01b504960928bca805b00a4016830d0e6e088c5ec41c5977e152403f81c510da1f745f282e705be0b944508bd310b52f9612f833914261d8c23289ab07ca03ec18547dd90da0dfc42d87dd05ce0b944508bd3967620023eec37f10b621b43a388a1167620042cbc25f0672284c3b184651356013c1f2c5970f3a1f720e2cbbf00fe07141f247c98a7e1d621f2c25f067221bc3e482cb059e0b9c16f82e517a60c2c184854904be0ce45098aab0ec615dc2c781fb07ca1d643d8c7b117b90f962a4883d10ca202c3d1879d0f6a1f145f283e5110d2f962688b75090217a45f0c5e717b70e740114bd38b922f4c5ee875897a720f45ed880a8f932aac3e447bf95561efa5a1caab0b8d1f262a487bf84be0ce4509858f13560a14185879d00522f2c3dc8123023e1b9402c47b18f3e1e743d187bf0f720f965e6805901b60a24091818f0a2214341f280028dcb003405845c78b9e097c19c8a130b1e2f2c18544a38b1e128a240c53317c107165df807f0dca0714437838d05ca120457a8b3b0fe912061bf8b430a7e200a043c79b0f7a1f24461814f0bfe171c24084c9010e14420e2c07f177e1b9417382e510ee0e3441e880b17b60dfc1c7839104be0ce45098aab0aee163c17282e7038a2f543d8879b17a62f8e0c8828897ab1f24461814f093a17fa0e2c2e710ee13445ea804709fa0a241fe81c7032207143cd8437093a230a5f0c093058624bc139827509fa2f7e1f5800a97b717042e48b75110d1b962a48bdb0d170ce412f82850092013c4d58a47071e0e4450987630b1e2f2c5e8830d009e163c3cf87ab0b9a1ea40c78bd903b61cdc372868b07ca12742414bdb8a922f6a5eec5310a7e1ff25edc339148e063c12f828513560e3c1c88a1315561d8c2c78bcb0f3e1e743d487b900b200b439b830d17b31a240ed4bd788d212ca5eac87709a213fa5e9c87700b2202c01680270a6614344434bd1948e26ac5e7c18f119d2f36264802f0a192f2e12f89ab050a1e7401487c501b5049e093830a97931e9c3ea81da978f097c19c87c11356284c185859317822f163df879e9787135c29c8b6c9783097c3e08285009a036a5dfc07f177b2ec444c4bbb8bae14325dcc41717692ede35c82470e092ed62eb850a97672d0c3fa4b5f899a2d7a5d8c58b142501fe03f881c975f208c36e881e975b208436d8822975701440594ba9957212ca5d3c5c913dd01fe44c807f11592e961bf8ba0974717245bdc4bd13d9087e0c081f080ff2dec10f807e97430cbc5614b978a722cfa10fcb97043e2dfa5cfc4d717322e762968b9b8bce008a5ccc42900452e5e10f8b7c9717130c02684ea843f087c16f885d172e0b3c4c586ab106a2474336898f171326ec454421f9712087a3e3c95f11961f1a5c4cb9717120e445c54b97931626344c788cb171b22a436d88a68f8f218436d8862843f1f1c2e7821f17192e3e18082f70fe92e363e089ab148e0cb41978b8e843f06443e385cd0b9e1f0410f898b171a26362d4898c972b0dfc42e421f8f82152410f885c964b135c53747c784be26ac3e38391170e2c945238287065a014c3ba857710ba2c8c5c9c803099a21fa592c391003226ac3e0825f031e2e2c5c98775065a0a141858309009a047c2fd858909ca1e7c5928736972715dc4c78b91940222a25c5cb8710b91f1e3e087c7071a2e244c58835123a19b45c8877506d22e2a5c8c5a917152e262a48b8910b91f1e2a48b890f82097c5c8832d050a0c2c026805301b61f143df87c7029e1e742c485fa972315245c487c1171f1dd43b985a910ba2e365c5898f13252c5e58b85fa97171aac4af88a90e0a1c0c12084a097131f0412f837f065e) (ReplayFast.packedGroup 6 0x1ff202cc3390ec61adc3738a13066e0164509858316b101663fd87a3169e19e400687db093e0f82027c33904be1f7a016c33904be070c605802d14261d8c373830906161adc3568059009d034e0c781790512139439b404f84be0ce4142890b031e03ec3ce87a70f721f540ed8019048208845e5858301a6013c336800d0399013e0278754805b070c0168059981625ac027c78b10b900b619c87630d5a1adc50986e7071e097c2fa83370f3a1e9c3dc87d512160a1408f818f005a160c027805896b30ce450987630dce1ab419b86b7071e047a0e1c33904be17d45a98a130ec607ec184830b03861e9616f82cf0f49070e07d84650f4e1f9c3d1833904be242c14286bb031e00a43448003038613041f24b53871a0dfc3d2c83b10c6088e3c5891a83ab12f419c825f14261d8c37385950b261ab43ce87a30f361f14461873706120c2c0ea80db04460004287841b0f4910f619c843c824f049c5e34b43844627ba586c4bd0a16105c06bca130dce16542c98b4e81a7035c0698058923f0b844d641d38efa16b428286290c46122423884b4803719dc36f81d300362c342e083050efa22a448f853516a62d0c605885696a716743b8877514c208641b7810d022615c431284850969247e454877d12d6247c42e4b438ba2302c42c4b258a8214ec3efc809038e21d22bdc21906dd006e00d88ac8a13295428085ab07c70fac20341a589a2166427f412987c6222200dc5f50036265c00d853b0a82200c1f1886e80371e2c48d8835059e097c3c5891b106a0e3428482af162201dc09481a50f1617042fa887f0fbe241c446886f0ba6006a284c5c104be17642eb85d10af60e341578b110a12020c0d281a10e6e2c943198798964b0cd4453457b906216744c587750c3e11d449341d383a615ea586c8bb1816219a1f1c00d097a014c172825f0e6e13b40578287136e26ac20083e300f62f3a2bdc8a9181621720e9c6770dbe22a4456825f13262c342bd85410a7614d445386db03a6200c4378bf705ca26dc3d1887f098212f44f7873700f618d4001457b961a1e2c12f891b0af6229c36d81d310fe2e4c41a8bf705ca26dc1c682af16221e7c03b807903421e544a887af111915ee48d83af04be20d41c682cf055e02042bd4b0d8f160cd245cc4bf12290cd659385b3066919de33b88b8803726ac3e0801a95c3058417a83d88cef19dc4554ac98c6a1cda45ccb4711712a9e2d68a11899e13fa3efc59d16490cd65938ab1048f0d9c53142058b5a1dd20e9c3350322091c0e986b10409176e26b8b6d1055006e00d88c30fbe176c25f879b08021604274491f86fe1f623eec44709691f6619789fc8cef0b9c33b47d388361934398850a8f7f19f43ad41c585d207123d8c591067a1d92251c27317d505162548a01094617fc2c881448dcf0cec35c87628dbf01fc40e45f785d205341da41a38c62068c32745c787da152e23584068827104c28540878826021a044c0270111139e29984fe894313442d184fe887b284c1c8c25f0a960c2a092c33904be071a08fc7a70faa0ce412f812480ff01fc44c404f871e0e4419c825f05ca2ff4027890b050a2c341f287a3031e012424f8003082210f203fc11f00fe284c2c5886e838f0b944d6412592160494273407f823e01fc0e34437899e134458941c789c61f745ac41c18dce247a043c4c70a1501fe5c0811f06721d7c12f807f0f12021c2e085c503822c4c44984cf0a6210dc0e387ff16ea2b844188047059e0a1221bc5c50b9a0b9455584370b8d07062e2878909a21b7c25087b10f7e2e3c50985c917ba1ecc2e685cf0672097c2bb858f0b2217dc27f80470fa60a1414481c10e0d1f4e19c86e111861d8c35c879a8f6317242e285c10f621efe1678b42894317245ee84d10942284a3d9c66d0eb512862c885cd09422c323d8caa710111b7e2e282e51686284c2e6858f17fa2c32043c11f010e2b22240c41b0a2110de1828a1315561f642c786b9169d071e18087dd0ffd021e5c0807f0f120ebc08f8549086e22a436f83390ec61ae43568a130b1e15dc55584d10a92138c12f80870f7e0c2c18487b109fe011c14481c7038213442bb84ff008e0a240c78c070dc22f22043c3390ec61ae42688a130b1e2aac1bd838d09020e3c1c68391010d1b7e27182cb171e0e343df44e7861a063c0ed44a18aee163c27f804717c61e6a240ca130aee200c41a848110fd10de2a48b8100fe1e24271811f0672097c1728aab12160a144d58a130f7e1d8c0c78047009215dc2c78391071e29545e5879f061a1ea45ec81db0e6e1ab444284c717a1072606580cd0222059a08fcb8100fe1ecc08f88ac829f0be44bb411f8efe1dec08f88a91816215442c85c51805047e2a48c090fa6302c12f88550ff2047c2e085c910ae135c5e185390a4e2bd44158077059e0aba08fc25f029e047c16582cf10561284254867914021c1c3818577039207043558777086e0cb427344a18ff21b7c37084a9140217fc2c6814117de04844f78857012614e4066411f84be26ac3e084a1095219e450085ff0e0e1c0c2bb8b5304821aac5ea8777023e0cb418544a18ff21b7c37084a1095217fc0a0812113de0abc42b882b0f97024c29c8a10829f0e441c7814f095219e450087070b1a091c5c3414f8dbe006c3e5814e970f2d4c5ea44a19186))) (q (q (ReplayFast.packedGroup 6 0x19403680ee8f8b13443e289a893cf00fc574458d84ba0b341564589894e16244f3414b829616342fd4c438e7a0b041628c418272027a61fc11700dd30f64d88816987730e415682af035202044024c3991022d844224c37854600e452d4c3584922352619c11b021e0c9a618c479080d22e633788b8985f11ac2284c2d821a03b2615c20903e130a61078256984f0d9408a8774984b04441ed4c23822a0592610c10f01dd307e0cb82a4983b12f421043358f0a0cd2056c0810159049e3c58126983718e437a8b0c983304cc04f4c17826603ba386c70d0c49301e20d8c06982b13144434bcf837208dc5e74c11898a30424bcc07712f1304e2578724982317442864c0f8b8a2812606c5c50bf5302e26285c30a19301e26285c30a152ff62b68bf9892e1a825f7c23503710a0e12586710e0905d60dc82c882df05d40b782828987099c2618736804f009c4674beb87fe233a5f2c5830ec92f8e3bd895697b312fc2c184ea867f092c60341fd867e0a0c0fe83b097a714cc5e94bd58b1626ba5e8c1ed06552f3e11786a2979707b43544bc984720eaa0dec343070609741668283055a06f45e04bc78b0626ba5e0c34307612ed60f98328870309741668381010a0aba5d9c191179d01561a08054970f04b405249ad868626b25c0c4c50b8627b25bcc577135d2dd6181875896bf06a454c4395836e19aa03ec39500fa0aba5acc5a316a7134428147d78f3a1f5a5a7c38d04c6238a000c27d00012d2611087aa968f0a8c1dc82a496870214286410180a60bd207fc3b501fe0ec207ecb430766040407e89e49687041c08189e4964f170c5004b258f0a1dd2586c1ed0d452b8609e8137064d284616d8b60941f14d44dbc78b12a526ae16a89fc8bef092c2fb49738122059a4b5c6dd0e09234e312874d0c411fb612587ec9173106c50748958ba227da443c41b0ba2142a43bc0cf019604b40b347df885619aa3edc58b127d1f5639e816702561e942b747c5891e15ca3d2c13102cd1b862978a108cef0bfc31bc06b0541176e00980110da5175e20d85978cea1942210c41b14d9107e20f84210f3115161b5836d002d10f61ae835f14ca005c23c8770882729342d187750ee20d741af841188f2005a1c8c32b064608541c843e181c615ca1c8c10d06f10766192820b065505ce110817303b10e3e50b83290462100a0e9c5ad0ee21dd410c81d3002e11d430f8629079a0dde098816283a7044c08b81d286e318e45bc42fb85e60b0217ac33905090a2617d8972844b04cc04e41db8c76070e31e800a81b70abc11282b081af18b4469401b8036000436f80d701b60c143af83710f1a0e341bd8b47107a070c40585370a7a058417a887707ba084412883770236045c063808f1426160c44a8023095e177c2a241c38672097c0e385f510ee14bc44383390ec6284c172825f050a26dc02481da81b7000436f830500361d7c06b83710f1a0e341bd88350386036c40141f98dd219920edc9ab08ca0f945e88b4f098a10445da40d786fe2d2400086df0f1a0dfc1c6837b01ae070e1728b7c825314a402cc49312d1006e1bf838d0002097c36f8b810f0e006c41f8867024e21e402c832d025215040e3880c82531e1c48d405980361e1c1c6883f06fe219c093887906f6016448d85350251049e29d891a8037097c00d8127038615041968171838e200a093c01b0f0e0dfc1c6825f02e2049c29d8535105a2154434898f123a2c9c0ed412786fe05c442e8787124e12c431483cd0eb1006e1bf838d04be006c0e1885d06f61e1c0fc81270ef107e63c3895f02be0f6417b883483870dfc42e878712ae0dfc1c6825f123620dc4c78335038622e441c401b8f0e006c29d8535105a2154434898f123a0cd40edc86b0cfa21cc262804f922a21c200dc01b009d075638c862882e316b42d8892710a9049e30b83db04a6298a08fc5d110fd036e0b082f507ba08441bb8117019d035e42e883515c2200a069c03300dd016641f8867101a1e34570402d84a61caa00dc781040900660b881f903b5000600d86df0bea19dc00c802d01ae00042a0853b0a6a097c19c805905ca1fec3fe83e10bb217440ea405987220ce412f8a130b06071c3fe85d9178d000602c82df059e0b9409385c10672097c50987630dce10f42c985950d5a1e743cd879f0f8a047c2ec85d7097a230c370873706120c2c069822101b6000431b86710836194a08fc11f051221642ed8856824f17d419c825f14261d8c373843d06161adc07d83e480b3016450983390b06097c09340d7805a006419c825f0bea0e3c2a0853b0a6a104c17280d70ff5104e12f83390722035e06b83e18bae071c3fe43918ff621a42e88596871f0e345ca878b123620d2144c11f0f162d7a0e1c859044620c20bcc78b1675047e3fc878b1765013e42a8223105900b600c802d023e150429d804e823f047c3d2833914261d8c2c9859513561e9c3f386bb04be1304142804d809a2f4208fc87500b20b7c17282cf10c6202441d878b168101662fa833914260e445f2402d8672097c5928b5280330ce412f802d0a8214ec29a804f00b2284c3b186e706120c2c35b86ad01f61e743e2801905ca1fec3fe85831685006612f833901f61e9c3ea87a312160a140c7802903b600645e580030b061534209886880b3016417287fb161a) (ReplayFast.packedGroup 6 0xec0524dab9166160c4474da984f20caa641c4dd1905369e23884770c5136961ce83dc9b470dac36587729b4313443e28a4b0ae5367e39d82a29b3b136c04b852c9b3701ac5e94d998d0619a26cbc235036d365613a82730015364e09b82710656127410581f29a2709d401181b51a2536462808ad500dd363e304860309f936360c484029b17014c42082f510cd36262148d8787420e8c0114d858dde1bc40114c01873e30026c1c4270cd536061cb832495f30fec57c84549aff08ac3954bab892e04f447e414982922eaa6bec09909b614b25edc39f17b535ee37a86f3004535e63968725042609526bbc32d124135d62278d209ae71ab44f54d718226058a6b7c1b5173214b26b6ca5b00e235ae00881969ad3121c215453d8a7a349c27f4d678ae615b409b85f09acb11ec3bf8d6507b60f5c08a8301002e0834193832314fe04ac13c859d01dd359623d8213002e043c6198325044e09dc12b86bf03e5358e35286a1031207c22aac5830aa91c863908717043535861b18361002d104652a8c57022e104246bc8d70add357e26889a911af15b407188d6804f0e0c317802691df1cdc31788ee80870d7439e8773041a308402183289ab319fc4be4aaf8a6228a22e1c35d155d0dde31483770c3d05be4d38d590ee61dc42da8544820b15e42e1402786860b3412e82ad055e26bc46381fd050a05bc0828465004d07d610581f49abb1dfc59c4d5b8eea1dc46acc6c90a890c1e39b83070d1d07ae0f580229aaf1cf40ca836b05491c7e38f86229aab0ca409a80ee86a70d4c1a880169aa70d7c6a8c35d002d353e39c89010d46236c10c846f0da931463c08c5096af19945ab86669a9b0e5c1604d4b85aa09940d089be9a9303bc00b813506ba351e0f183229a8b1bac37680228ce719cc4524c2186520c8c09a8c209a8716942d080168c6f01ac08981150c6e1cf427f4d41821a03ba69fc5450ee634f610b82a49a771ce423c847b0a0534e61c1886295ef148c57b4d378c46189c23984b49a6b086410b82a69a67232c3514d3186be0d74189801711ba111c2b8470d8e161c32670c2c50cce33843324d2f821e33aa696cab50a4e133c26d8070956b00cc04e449d827a2ad221ac419093a10d2695c73b0cce2b9c694c237036d349e2d585af002d349613a800512260bcc01987ee9a4716842b94d218d4e1a8411981f09a3f028409f4d1d8d421a94320823103e1346e2d385a90a8a2ac2626cc4d0ee1346608c82a0966f1dfc59b4d178b9226c22cbc1a90b2d345624683f108a1344e04c82c89a2309dc0054d0f800e027a675c13319d5343608881629a1704f409a856e9a13038c1944d0784561ca2682c25307bd340e04b800a9a0304e40224cff8e5a126c2fc4cfd896a187a67dc727040e095267cc5350a4933de371882099eb0bdc1604cf3889a113c2154cf19022098c4074cef88da114a2e1c5c30bf133b600885be99d700ec0764ce9953a21b42c1888a99cf0dcc2ba856d021e11dc2df4ce5822e0de2671c32b030206e2670c1391205337e11b802299bb026c2934b318e622cc200dc27d003501fe13e807e990b0b5c6424ad184ea2b4237cc10b002d1bde37b80210df10bd612f82f495970fbc5654b0f89a62c3a4d6c2e113592bee24b8afa96171ce45854b018c7a2c02632c64118c92a9e2978aa6843f08bc10f4c9f891a327a615c17d1855089601d8224983300ec60c4ba790f22e9c4444cdb86aa1dd24bcc14d05d200340e5c0b112f2072a66cc1b70ccd335e1c181a90b1933562e2857d1401334e13b873e99a317142be85f8999f014c1688286999b10ac3334ccb82f6199a664c7530191331e39989be998b09a404982f10589330e002806e990309a452d8c81000a2fba660c679137932fe02982d1050932f619987ec8a2301dc2884cbb86721d8a65cc3830b19060e0c181b6996f1e245ad4cb582fa065a3ebc35b0eed0d363eb834c996707bc35149d586fa2752658c25d056132be28284ff09a6101a554c25d155132b627f8b3b12a601ba655c00700dd32a648d84cd01390ede29f87be83ff07fc10183b6994f066c0c542fb84d20bea652c4d7145d328e0bd8196994308fc3d54c9f87e210b264ec6bf0ee1326e1a18c9984ba0a121a3c347192f16543b24c958b2610042744c3585f21d6a121c24318692c761618b1d058d324e1d581810655324626e873e91cb137c4724c8f8cf2073e00682e9039d32361998762991701c41524c89868a0ec2643c73f09be01c2642c38311c5320e227856c99030a8c0198a5a98ff0fd42164c7d81d60ca263dc0c500e931e62c1876098ef17bc293440b87de102a63ac6ab139931ce075857284830fbc20341cd87de30c201fca91036d00f601f803d0e7d067e120819f039931c606780cd00660292637c06b09fd31b61cb8c6d02162322636c2ef054131ae199882898d30d6c13583228a9723042a54bef858a2fbc1614c67800e01c2632c1ef0d4d317e151829f022e317a631c26b053e31861ab8359002d317e10c801698bb09dc62dc279001531663b087650d6e0cf43cf4c57899e14c427e4c5588f6046c00b4c5384d618da628cc4f0b66298c4af835d0ee5313e3ba877106be257a626c8cb06da1dd2625c78918960f640aa801698971e2412983d6989309b4137800a988f003c3f486ba988b)) (q (ReplayFast.packedGroup 6 0x2ed2726c3ef07da13743538e1111820c7c2ba813d1c9939d60f386a69ce712640114e43827a390a738cc5d0e7d39be13b81989cdb1cec3208e1686e709ac1b94e6b8272008a734c31b061e086a733c55b0d42125c37e440b89ba001c227840a9ccb167c00b4e63827a179c4ad8023047219aa510c82314422082730c11902360a92728c01f1ca1397e42280810fed37c61348df09cbb210c00088149caf0bc467b4e3d90f20ccc42a42bb80820aec72b813d0ab638f47298e4d118136661348d989cb704e409a800b04ea011271bc3390666204a70bc04500150eb642582bd927e217215dc04108ee0f8c71284d10b32350c72b813d1c0a0af42f880210912125c1d483ad005a090439f82bb0cd6377215ece57027a010423b85e712b6008c11c82bd07c6090470b42bd9cae179c09e804108ee0f8c71284d109ea381429480230472166471b8d43005a09046e282bd074935fe11c8d7e9cb31e4c4aa4e57808211dc71284d10b8e101c003840a9cab1d846e7402d8f1200b2729c04108ee101a728c0210759393e429883f10ce1f844594e479c323472205c40b0ae9390e00f8135149615d2712c0411b7b11dc20643c38c4e0f0c3ac4d1d8ec222b2205c10f026a03b21b9cc61054901061b9840b1a3a36f40208e250b8e393a6dec40b008208e42e38e469a3b39141b9c40b008236f41b98e0f18e634747218e4f9c8e393624b80229c8f1a843528739063e15ca721c2391182002a68ec56d0ae21ce418f86a68a9704d400584df0add102e7218dbd0082102c7128e451a3a001c01184970a9534766de80410816389426885c70ae603b40098011048234822a5c54b1a3a101a721c0410472152c71e440b86e6383c71e80231c6215b457d84970816347600a8d1c9c7b08e40f08d1c9c5f23941e2856c9bbf008c2478c7389be31ca61cc78b1c5d28361378a0c947f22dc41f8a371165228629685250a720892432c4b9093120f661c882e81af227c44d889d01ae20ca405c8530002209a3a5c87310d221c445c88748d07215c42f88b910c5010641e80411b7a3684075831d0d05175e0d485d68d071344299c73f07de002a1e2c3ed0015010641e8e2509a20dec33683c50eee36843b8832d1c1604341df84a101da33ac3a680410b8e15b430483a9074a008411a85f10a660b14165874b10ca228451f880a878b20f471284d1078a1a0c6dfc66d1c3236fa67bc26905452f8667b881e878b20f47128be1075a08e471e83c50456390a6ccc2ef0fdd0f166cc883d1c4a2f841d68021047208d41158e3d1c6e17c439587891bbe13e428b83c50e7619ac3404ddf9c4a391a5f0cd99107a38943368e4517c2377c33e8de89c971e2448d4e498cda19f46ef4e4589a238e62e3856c9b3320f471284d107520e9411c82351c7a38e46cc86838d0614ec7224d99804217c433f87931b322d0470f88ac9b33391c28b8d989c8f1344722cda11c1613fa71cc83d1c4a0ea411c822b1c7a0e940108e391c8739046d08e0b0349390630386090e5538e62688e370be238e4395879114aa19f402389690a5201dc0498e1f1c7f219c4068a6985d229a271ec83d09a20084525856c878b38dc39583c5077e0a847064e3b916e1b8c4594e399c6e1cac3a687909c6f11c4259483d9c6e0dcc20484dd07de15cc171c31d0e7d035e0d480d685a70b4c41e82cd10c90b4e16982e2930b09a44c24e3786e6383c56383730ae613742044e3584be2e0a719c7830e55382e01a8e0a9c63137426f800a9c5f1d641e186289c5b2b743b14e1b846a08e470bc66b0cfd2b1e204840d000e2b1a6e0c47108190dd6009801506e936f66e08dbd1c4a008c70b8e1b1b8236f4712802309a209dc1d08dd51c5719b47094e2990ba0d0c40e4e1b9b8236f47128e1b00452d7e458883b10122d7c4424e278a2e10aa712c13d026a26a270dce171c35388e125885c9c4314ec2f84e1f9096387642e8899038a200a70dc01d1b7a00240028407002603b46d04e1995ba22b26dfcdbf1151385e3208e109c2b07a40c54e13914a229c51b88349c2308e411886a29c1f04f409a85709c1b1b7c4254e0b821603b2700ce0110453826248872a9c0f1b7c4294dc1803e37046de8009000a101c00980ed0f8938163368dde9c07097c4b84e01903e205c45c88209bff135c2924dfd8196033408880729bf718b43274df990a2218c411889f174220226fbc875097a22126fac8730c5a21c26f9c873136a21c26f8cd611bdf0bbc14f4ded908a12f44214de58ec236e66dc886e9b8336f46e080091bca101c23584d10ada179c632867d1bd719b46f4c8a710fe22946f3c41b124537966de84d10d02378e31e8cd2878b0f141e0872a9bc3229c37188a49bbf1d0c4554dc184ee36f42688dd51b82179c2478c651bb9373e6e788ba9bbb22a4453887f117222926e0cdbd09a200246e0856c9bb722242e488a29bb336ec43f4dd7910a172444f4dd58c7a1cfa6e9c85f113637462fb88049b9f222445b88b91165373645889b51169372e20d88b09b93229c4da88a49b8f229c31688a49b8b134439f4dc396f620326e0c441080d36fe45389bd113136f600484089b77172444c4db98b1622626dbc35f002d36d61358be89b6711ec3504afd802e111c57e4db184d61a8c3608ab31a1331846844daf827204cc1954dad8266) (ReplayFast.packedGroup 6 0x38142ee857301c6254c14484dd07de3bae39f826b1d2f22b445488a7103a3bac42e4cad87de0fac202801703be19fc39f83171cde086c4a1c22d045219aa144ccad05110ff6191822707ad0a26004800707fa09ac1a78289064608240cb43fd87de1e2c39f831707fa1d4c30583d887fb10343c583fd1b4e0584437887f103a250c4014cad8f16001c29d8cac92a7381478c8a8907da0fbc5fc8f171dfe381426e8009000e01044a98e97081a004c00a83751462065c75b8e0c9d2f2a241f68e0507de2fe433e866d1d2e3b462988de89d2f2a2426e83ed07de2fe478b8e4292a719f43c48ed1081a004c51889530ea638ac16182c11d2e14640dc80210be1254e4a98e0c9da33b443a98573061a2bca78cc77b0ee13c5e702867d15120fbc1f684dd17f228bc7154f15862e39bc10d4ac7958e15ca787c86f170621fa77fca890bc2177c0118e0507da0fbc743867d0bba37aa72ac4dd0ad91c7e38f86209c730f6c12880229c4b0c5c39f4d518eee10146a84e2198c20c8a3d0c35103be1e826a3cb7b0ff134e6452887f13ee21ba5fcc4dd0bfa2fe47438022951339547128d47065a38e477f8e5503e22a24020866d14e231cc2b985fd01c60c5c18c8e21152a1dc43a6874f0ef61df439f87a5001637540c286f705823c3c2f38023047608f415d8d390e0e12a444c4d39904620ec69c8863059a0ec2787c409094231c461f4f0b915e220c15d89749c43351c71c832d1c423c1e71688ac9c4338e40f88a891caa3bfc6a38a710ae6038c2fe8c730cda19f42038409002a0de47858789167601bc27f8a551c41351e71c8e5503e201047878e2f1e0e09dc6a34f0f9e1e09dc1918f1383121cfa787ca711e193c2e2f38de89c73395471c804103e23c2c7874f1186421a9a522ca450d4d3c3e2e38f0d98e6002a785cc650ad23852519c73b0ad228ca542c27715093bfe77f86809e130c643534e1584ee3852783c56d0ade11ac07180169e0b20e41c188609e0703a41954f0184f21cfa77fce5503e2171c6398de300153bf636d87049df7124c24b866a9df309dc31e8c8b0362008a77bc1e303153bd6688873e9ba722c47768dd29de7097448a4ef19a2e2272777c6db13d534e669c883a9ddb217c1c188369dd70d0c54f4ee9829a201270ac1ef06552a260f8804104d6102470a847709f6350c6308a8906e5385620484d103e209ac7028e1509f21d4c2e382a30e7e31cc0bf800a9c2b07c420484d104d613fc0328e151dcf37540054e158812134427f806518de07c4702826b0082171c2038e251a463854773800a9c2b179c2168e15044a14a2773ce0503e210242688c6f008213fc2e38c6500ca19b476a89411c253b960ed873e9dc71e1c33f4ee1854a031414f4edf830219aa76ec023035e322a76dc56706553b6607485e10ae138564a082f31d2e394a645ce1500450a26135834f0512322a76bcc65001514ce3508e870df907c670284090a6607c470685c7080e004c23b8a3109a23b4c27c87531baa1fba660ccc1114d3b5674b809e83e314cc702840909a219fc20385c70026005423b8ed30a6215b42b985fd15e617c40028a0b00421bac0f84aef80422bba769c4d11da333c427f4ecf816a0f520f8c1f10d493b36000881c9d9706d416045339c0a102429d81a50a661344764c5c719e13b1e73f8bee9d8b06a416d838d05593b0e2688cf11b42292c00f8e0a9d8302dc3ac4ebf8fa6213250cce8717f2286275ec541136d3aee13482f319ee1cfc0bf87ee96bf2d7c4114eb99d1221c2747ce8f11113a2674488b29d6f0a9414f82ff00e128c639e85730bfa28c275ac42d0a553ace3b28e37102226bc4204eb189ae17742b64eaf9b2a1cfa756c25f06113aae39183dc9d53124c2164ea7808e0a92752c4df07113a8e428800110453a86427800110413a7e01d800a9d3b1b7c4244e9b90a621242c588429d3321341bf885e9d2f04ec09985709d2b17842b8812b0c492ff60848a3097f311345fe47a1849a086a263c44d17f10c2e0868a3083af0c2c0eb837d098e215a1c5c88113da20121c4c0231d2a002a186c10d0f41075e185830d07120e2c0eb8798907b2114417885706fa20f274ac73d035e0b22749c871136221a2748c73d160638c2612c11718493a3e43e858b10d13a2e745882c9d1b388c382441f80462c0400541ad835a020c20f4e8b86fa2152744c58b11353a1e35082330d4d3a16352802103e1391600e86fc9c8739146d08e4309fd3a0e420838310513a062948e7f8066002a73dc64103d61a8a0f2c64103ca1a9a678c56d1c8615ca52bca5719e1395626884089ca70b0400581af004539361c6882c9c8704dc7054b87819e1fc45c380ca972b2e544254e258b8e101c23b856c9c37214c1bf8866932b29fc1ed45338b32265215dc2bb0dba1b6c45742bb91621b8c45a40418576394c72684dd1c860fbc1f583ed0012381402085771c4a168c2998e191c36008c5cd8e55145e0e5439f84971cf514ce15d8e051ca613741f780411c4a28bc6a184fb1c9a390c0048e7f07560d442998e6f033239a617e82a08a6701047128d430576394c26e83ef145e39347218e7f0756094c00480071cd214ca73fc22b0e7e39bc7344e7d8bbe12625cdcb9b155d39ee18e85749cdf09ac7374e79846208ac10d4e778d5a218a5dac3a104e2)))) (q (q (q (ReplayFast.packedGroup 6 0x135c1348b6d198a2dc42f385e912b5346e68d8c4c9f3734d46a14f9983de062a7cbc11102260a827cac7f70ff224fc4064bd78e562f5c3524f938d823cba7c8c19702fe05f47b1472183c606543904ef784ee3bda7c7c27706513d9638c8f6512bd3e3611883249f1711047c5847c93d315b44f485709f171c2424c4f8983be0c8a7c3c5a3134e32743b8895f149204347c2cda116a53e0e25e882c9f031b2c1b387789eff2acc37681e09efb0d4c1cc83da8f5327e478041738f5205ca7bdc8dd0ab615747bcc35d03ce39d439d83289eef211412f88169eeb106c5834f7384e20e5c7a6c3531e993d3e2588f4e92e303444b84f71993e14b27b7c4d109f935d6004863f1ae93db631f844f0fc93dae4268f69927e217a7b3c0e31cca3d047b2c1130c493cbe2238c649a0309e47978d0100453d8e68484470d4d2c3631f844f1dd22c346564f6181c615d2684c26b1a12005a7afc7390abe39d27aec9af10293d2e2588f4a9eb7135c07582791e5e24f41958f598bd23d5e0f680228d9f190413b86ce9eab09e47974d5f9a86357a7a9c26b18c23d326dbcf4d0b8636da7a8c5450eed3d36192832301c63d327a7c6c100823d2a3f5c63f0fd53d360f380169e971b04223859b08f9325e46e88d69913111c23e4b85848a32221a5c34b192d0d363cd834d170a230a65ac20919693d260958a9f8212058a183c307153d3d1e64688629e8b01945a94b6b916a22745b587029e87007c2f08a4e8b2716542c9879e917b134445e4ead86723ab27a0c8d70ae21cf434c83289b9f373c34188c71c0136061388d809e7f350c4d44f3d88a631ca79dc3fb00153ce60118449863a11242ba4f3786ba237263ec27918f93cd626e8533889e0fec35084950a653cce26e856f0ada038c22180169e6315dc3b24f2f81d623940ec83250aea350c732811b08da16fa791c73d06552c363768b0c9ccb166c7324ee9889a1bac350434986921d92702c1d91a8533b62248022948b005467644c7913a28dc4194289942e0ca411881f28417329404e41f189ae15d407581e303be002c2118cac81db0bf43f7404183e238141448477081a169426885c7098e15d45228ceb09f613d4203800701da04ac064801d003e090400483e3155e16642d18d430cfa15dc0208f2311a2082c1038ebf1dd20eb46ed4f238cfa3c8a522c1f11c0a0a2423b840d09a209042e384c70aea168c33e8577148a391a656c4dd004603a42ba41f183e232b2770c5451dc137ee4408883105e06a46fd4f2d8e7a15840ec4f25895221b273bcc6104d63ada510c7650ec2288473e83431ced3c7e0d4882c9cfb20844d788609b9b27cc10d483d895e39f20f8c4c7051220f42d185a509a215dc6e681f1000e0fb41f7857501da007c2998e469b9b0a2441e85a30aee01047238d431b9a079c468483d8d02131c144847707c62abc336883d1bd12bb61b9826b0412388241ec6810b8e13442638575051211dc1f18aaf0482101c2cc85a31a8613ec2d284f50aee010433688c111a23a1c73a8aed0dae1bac38a820b0412008c675812b1d7e032478f8955054e0b2c1d688a31112172441e4f1f9d66381a6e6cd431b9a1cec32081d91be703ac0054dcd9cea158c7924a898aea2a240ec82790789330610586a6898f131c656cdbd05112c3e500886c95e321c441681a91be51e96458883b03523732263c2890b46381426387a50ab611dc2bb83e304823c7c7438e4693e3330444c49bd86a60c9a263c28908ee131c2d1840c8ab31dfc4c544c7851211dc2068b0f15de0a2423b83e30f4a38142ac866d09f6350c4f8800907de2bc42638f1d072a32b475d89bc898f2c3c1448d4313e238141f784fb09ea1e942e085770082234426381e70416081c2f8813b0262032475f8ee99e56387c50088ba9d7f0f6c3a783d495e32c3c1448d430f4a19b45788ebf1bd127c6144855d008227c275fc2890ab6230435281e703e12c3e14484770b3210324f8cf2503e11e9670282890aba156423b85770082101c1f1840d000e13d42d284fb1a86168c2cc8ebf0bd22e6c5878ee91c1a3aec51d809d0f4a27c2774c1df115a27cc1934ebf9c0a19f43368de90512381423b840d0b32168c6a184fb09ea0904203867d0ab615642e08577008219b446088d1098e2bb436b871503ce082c10485f1027604c406483db1d7e3aec15382cb107b20f479587d30bf63ba442f4f2b9146212449f885a9d7f1b7c75f88449e5308cc117866a9e4f2214500887c91e30d744784f259512316c0ec4a8984ee078c19542899512001c26e83ed07de254c144856c9e471bec336867f137a25041ca4f2185f23b5278dc2631705390e3c38e94958f14ec38f49538eee15cc2fe873f062e30b2144c28912a62a241f683ef17f22b1c7024dbf80e21fba563ce431b7e0fb426e801d158d390e1f684dd000e3c6c26e853b1c8536fe78c8dbe9d43179c2f48022937b386436f8ea11d4626f44244f1f8bd22e6a78ec4970df53c6e2b985fd19e2390c5798c2d0ea600445718e0c9e33177c77fc5e100451a0e3418860995b0fbc1f58009145e3bfa144c28915120fb44a983ef17f232b46f2ce191bca22b278bc8330b1620b2656ca8907da13742b980e30bfa254c1f78bf907d600246568a2f0046125c2f38eff872a3772144ca8909ba0fb41f78bf90082) (ReplayFast.packedGroup 6 0xb5c47141a38f62068c7ff8e89115a3ffc44c884b1fc60b2c1798ba11f61068e3d881a30f263ff20d1c8a51c1a068c3d88de50abe17641348fe68abf135c2f687b1148a3f546ba800b04de1cfc2af846d0b7e358468c47b1a0021ec474487db10921b7c42d82f316dd1f6e3d890010fb6219c703885305e634ba3edc7db09ae1ec48008f2b12e20bcc2ec4ba18b1624fc57a8b6110551f6e3d890011d1222644568e0d05960bcc17f87db1d36162c7d847b191321ec47ed9001116e401c42988671c36209c5d089771019401e3d884d71fb64004795897192e2162c75949719086215440a825f06fe25c42b747b1a0021ec47444fdba0023f6c744ce8911653f6e7958fdb0f613efe7b482a105460dd47df5005842a005a7edc8b70eb614e47e8c4d71fa217623d8c8ad1b7240043d84fd18ade3da475d4c4384d2137c26e8c431fb6296a3d8c7b11fa1400670688b7122d3da601a810b00e135f61798d7c9e573cac3c48577075a22b26e1c25b0e6a3da26bec2690542046403880071afa0264568842d122608d400f83a88fb7212c6e187da9fb3097c4d64f6991d60a823edd00510851ec680287db0f613cae2bb88b720023da42bb87571e561d5429c884b1fb2401c41f8a111019401e49f882b14221fe27d8ce8b1f613f661798e0c9e57212c7ec8f2a9b870af441f88891bb6370a7eccf69200a22b43edc7db1fb1401643c9003927e21527b4c84d1ed222ca7e9cfd3105d40067fe8fff85fa38327fdc47b1ff53ff645b87569ff711cc3974ff98dbe210a7fbca93018d3fbe5058fee9feb1d647f9c0c70a853fbe00384df1f9215d27f5c2170ee53d960868113149e15c424286249c3f02645f74dfb8576387c3168dfa916f1a0445b8feb1fde1df42ce89df0ee23d9410c898d14c20dbc3688ff1821a044c2b88625089a12d24c6c9df0b3a263449388f508ea3a544f44fef9fd638325d2c85d1096207444c8ba510053ed63be859d13be1dc42a2846f08ea3a547da4fed99123d426accfe90ab21dfc17e898d06ca258c46e8d591d0b085c69a8e85053d3fae34088b70cfe3fa63bd8da311ba356a742c03700e12a0e16782e50fe924a6541892897731e2c2a08161060234dc00f8c708557212c437883510fe3a1425e838d083620d45dc82aa8bb3135c2b7856d193e22822cac41b13622ee42ec85949fcf320c26b856d0e7e327c3208d7d00153f8e766884a9d0b1b744544e45803e39122afc64109ae157c2968c7f092a3a127eac47b0da937ee4ba8dfa9e170f543c94eab89a2166429d84fc860f1ab41834e1f9e16220c3988ef0972b028c0224b498b921f4a535c8851bee345c44f48ef9cfe1fba35bc20f04220a92155c8ef0a1e0aac32945958dba212c42e8b950666323449f8a6b0d721adc2ca879f0ca62d24184492993d6215245bc04d0cfd071e70883a883473f54437404d914a22b40d18681009a134449481c7116e212c36f8e1f0e2e2e1e03582ff0a7e2e1a45bc681034601340e3892909a21e24425887f0dbe1c5c59d883510061a2e1c6868a838f14c47e6404d8d02068c45b895110de212c43f84bd1fce207412f8339038e200c755885d05be1cdc64a82850f8218bc0264eab9fc63aaa7f3c86f10fe12f420d87871fba20d453688031d561f8442e4b3f8a822cfa7f2c54112fd3f764aa82f30e2e150426f84dd1fba3202755c787060205842a080cd0c4e31c409c8eaa9fc70bdc0b08541019a033c38f808b1fc3167c0394fdf82c215040668c7102720f627eecc431fb705ec00548b78d0222dc3c48fac9fb321547e988569fa321144218fd310913f3626b8fcd0a4d1c5e1798716916f068c4258db90dbe22dc6ffcdd91a7122de340850709ae0eb442582fd17261c5c50888348e2f17b41348ebb0e7e2fbc31f8e7e8347229434081a30e9a371c3368717116e38ec4918975081e37fc444471783461c5c02086810f0e1e243a68fad09a213f42bb83ac834719b43408fd10346212c70986df1da225520d1c8a51fa2068c7ebcfad1159068e0d188ac8f63376c4fb888883471a047e8866d10de229c42588991b72378470986df05ee09a44e68765065a0a8402386b3139a1ad43d8879f09d6068c3a24a11871a28427eac87f1bb227da7e9c5c913ed3f4645286810cda37a426b8cf9081e3f3e49188a69c17001c04e4ac790962cbc40e492989a21664494853b158e382c27f4e4d9c9a210a4a8c53509ae25447e6c525193e157a7e5c6e310e534be3f0883e8abf15b4697857483cb23742af86c703c936ce39c855f1b6626727e4c49108a53f1e4588fc590c61f8441d4fc3913a05344034fc194e61dda7dfc215021a005a7dec82d101e1e5c3fa4fbb892a124479d4fb9889a1f927dbc12f027203326d9c4471b653ed6009847b13d13d5626f8f549d1321c47448f6a9c1704ac7054fb388da15d27d8c8431e3e2c44416472186ae1c82774cab31dd138162ae8e049f5f001c22940ad90ba226443f8835015a200a7d6cdb9075902b60a680ac9f5738dc3b14bf98c7e113c5fc4fa98e7e28e639c80eb147231f27d3c6a30e760caa147c28f15d51fae26e87ea82a322247478857127e2112090c12102a13e962d184d10eea1dc41ad854508f211bc6788b529f47232c2d48fa191b61dd27cfc1e718f93e762238d528f5b038c3d68d08998b)) (q (ReplayFast.packedGroup 6 0x3dee10c88f89eb311e42064acf9bfe22b47bd8fa30e762b3c0759023127a0ca47ac8a389ef73e8c26b8f7b0e7d3e8e7d18f36a0471db46a9844718e540864ad82c49ef709dc13c800b089e3dec465876907c13dee5fc8f7b1439407e29c84d71786024c65285e718fe14a27e6cfcd1ce940761ee83d70226059280dccb5064540663c4891ca02f113471885729de722747798832a02b1ce438b5013906a37645bdcb7b1005297652e88a89ba70c6471885731ba61cfa808c267000529764528899115a297445349cd939a22b27c9c29d065136c6135864103de40246d886eb004603a41948f9318c128660758739147228642ba500f874602544a050098dda07b46d85001996a065c10a8c7c8f5b0d6c3d68ff19f3e002a3d6c8dd0fae1b143d64e67865a1d8c4564a19888e318247cc6d51faa23e2299c4dd089e28642998e871cce339a7e8c6ad0ce23bba7e6c563064d3f160ec81f29f0309c41604027804e27fa7bfc2df105a3c7c4e04f378ee23cdc3b94f79889e32b27b7c44f0d513d9e5228fd49ec31dec62785a70b52354c4af87729de309e424e81d919ca01121c0c27119c60b220d6c2cd0702163415781ad0a15324631f8c909dbb11347b08ee89d8736e44d74b8384ba2e0a752c01d01d215bc2ba846d158229142df8329023234047488453001207ca748c44f03de002a744cd6107bd31c62a08c709cdb229443f886f020217044fb4cf584b633d452b4e6390fe345c44c4e27900627b441a4e1f8e6237ee4d8887e81171e2c0b083010a8231c406780cd0116008c0398251073a309248fc85d123e200a52cc72d14b21c9a4c6c4e505091b6636c887284f7001c004827a931726344c54c598dce3162078c00501e1074e3be81d29887135c6214d93800a364a6fcc5f500fd359609e8d648edf1dbc54a4ddf8d8e3de26d1c4271bbd34ae31f8d2a8aab12fc2aa441186de10425fec35917f91e063c08da314c6356a0ebc73503ad1eb63d680169a0303ac6804d4980223d9a078cd4901e1074e29d81d29b2709d470f43fd87320ff2144c26b0511353e0f78d4e9acb00746c9476f8ede359269fc0151a7d0e3e135838e95db00545764df789f63b0a6efc63b1cc5152e09e854a9a571ce47364d2389ba3a92662c2731db9322e13b8c8a993b00246954b9f836a2e7a636c2f1198931560088f7e985f377c472440b8816320a208c2190821278e31e89e2984f13446914bfd84d231b21e4c3c9184d2e860da8b9895ff190457f4a6b875e2e823c1c7831f01279e2d18f6e85a709f416949858e723a42177c2ef130923b62498e2686170c5c18548b982562ff228fc51f13cd1d2e1f68c2e86df086462a410182020dbc59b8c9d0e9640046ff88b914d622642ec85771f9a14e44764a6b993a22a245cc4d70e2d1d2e59b877d0b3a3ed44ef877114c23fc446544c19bf221421b7c4c106de14e47e6436f82020dbc3be8c9d114a21fc535874b097a22e47784dd79b8e1cda4a8c951100935f67b4856e898313048048fd11af9374e1fc86429afb40242608d7d05e609a4621856f0ada1cfc7b483f90c8605fc1514d7d82020dbc3be8d7d1d110e2e1c5883696ab37dc44288091bae2d526bec36f193a04043bf877d1ba635f47e24a4188de1b42260c10106de1df464e88b70aee1db480484c105fe37ec4bb8a41109537ee17f876d11ba09a43ad829f054206546e1c0b917dd29066e3874b1482220478d883694830bfc5208d7d8cde37ea520c8b110ea37dc45a8dc312291306804836f02021db42bb877d0efe32745208d7d10962bd4260889911db217440184c3829a12a430044c19b8e227c458887510c6202445a883b029a098c16b84c1098617ec156807d0b9a23b2520c76d0b5215dc3be877f20223a248078a40a0230bcc1348c430e7e0a844fc8070a01f21fc80781a390b6068c419500f897a17242fd8803029a40364f6882a948321b4434885514821fea804c10106de3d963be8e0c9bf3218c1bf8df886df040445b836f2012157c706436f8b3a3ed44ef8771043226345308f6506dd402e1808542a0133274803c9931c2540067f18c9d820222dc3bd9007193a167480050078202263c7f4877b200e16744ef877114c2257c089810d0c4a12bc527500782021dec45b9001131e1dec3b88a6f0eea257c36484dd021a15c45278fc9004212146bc50018b4e16a446e895f0ee608445d44ffd86061d5a5d4cba90e5d3a2642488451bda3a22545ca8b10d13f6e46388109f6322cc33a8a3e9e5719d45014e9b8f1624c2745c62b139f1cdc4f98dc2899313244e74e8990521fdc2e489ec85a30b445a74e3784721bfa70dc54105fe1d72703c001102530d62a08c34953f189454f85709a5f106c33a8922985715043aa4ba18fb60b5c3f94951922a201a2cace8718561a9a155c115027d068e1be8800820322b408089510345040608081a3116e16543c588a5123a22a4337884b106a098c1554b5b8f1615045ad4595820221bc45288a910fe12f433785948abf0bcc3ab41018abe0b2c4378ba105ee0bf41808a571096207408088029a3304b40b14ba19096157c5b782f31c6e0aa4437885d1336207412f891e96df212c452897190ba1f8441a455f834622dc4b8437d86fa157a4b8c7870ead1f6e16682d10ff11ec642a87fb1d1620b4434855f84c6) (ReplayFast.packedGroup 6 0x17a42f384d706761e242668e0d05fa17b451d851700460cf439d826f0016113c3f58f591d0d0cf664887ef0dda0944005806115662c145eb823107b90cee0a78b37094637fc06b81010b82135c43788991ffe26542f685330e7e18ac51f87ef008e22b42c588a50eca1d84425833d0676162c41a89c509de118c3cf874503562c8432845338e7609bc299800a932b053c59b80d7103a226443788ad0b16284c42544a3829e2cdc6ff80d7020217a42f382f709461e24266898f8046252e128839d2039128e011839d15a2128c0058c910c7e14ce22785331ece28c42ecc01300221b521fecfcb10e1035e57b8dff029e263c4a585d90b82035c3c484cd0bd2135c3d4809d0bce22b44e681bb1d420e641288995047629641fe8c231efa11ec52943fd8732135c1fe831506420f5c2b98753193e14a21fec4d70f521cfc6e98b0b0ea60ff24cac399046641041968995064d273613b8023073207a471c47a584f203ac011804512e2045c63d40d7947e035c3d28af08bb3053c4e68789131e37fc57b85d9148a252c26b84cd0f522ccc13b873f031238ec1cd8399013a008c7b8852d090e15d4207890301c616fc23d87250cda3f3a71dc8ad1c730c8c5e5c32d20812cce3c484cd09ae002c71d873f16660e6c1cc8f389667135c00587891d86308c04e8f710a5a15d4211830b1c7127364c78a5d1297263c57b814f1bfe135c4e68b3312962f2c73ecbf300152f2e2f485e71eb62e761cc8022966737fc26b8e7d17e62ccc3608b0d001527364c7814f1bfe135c4378b9d0bce17a45f989cc973b263c6ff84d717e62f2a599cdff09ae2ccc2ec498f95ee37fc0a7877f099a28641cd84d7166e1ea404e8399131e103c5ce498f829e263c51f8b371f9d273644c8023073207b47ad800b11a21aac4e64ec3803e0074074800b195a07cc23689bc979737fc26b8ce715ee053c2ec8f671796002c73ecf5b01d60e6c1cc893d00452f2e71d8f34966716fc0718bf10ae92bde0a78397143209c417b8dff16e23e0456884d7145e061400581b9192208a4117832b14fe0f743c48a5c94331dfc3b78cda898f024c17c902116e1053e0a78a191fd2131c7eb4a19898e38324c6c4d704d61cfc5f9800b01d628642f48af70046011414c89719f1a0ca24a5c63f089e3a843768bca898f053c7b0894b1cfa37fc4b8898d09ae09ac39f862b16663b0c2e084c710b93b0e6ff84d70f522634135873f1ec217644d68a451c76190c0bf818914b634243a8875308f611cc75cc72f0e4a08b412a4e3b87f20fd481f44c7898e38ec43888731f5220b2263c89b0cea131a71dc58b0bf605347e188051f521fd2599c8b31c763cac41f494b9cfa37fc4b8898d09ae09ac39f862b029e3d845f98c91207a17042f385e9115a2ccc43688550ff620b481c8023001605341c181ed129631f2599c85d1666226c4028eb914092cce44c8adf0b1620d40d489bf0b2e1cd45994e7d9bfe25c44c6853905fe1d6c3368e1304d6135c5f98c910fde2b3e02e800a931b135c135901f05e6320475d8cb51ed23e4a4b8c971029e3d844c68855102a3b0c43c498d90ba263440e8bd5113126364518827101a0b7c0068ace92e325c46ff901f1cfa26344374e7d90be20ac7d48860931b053c7b089711bfe407c7d88e7d113620cc40d889d0c5a263273ec14f1ec225c46ff901f1f62162c73e89af11f2207c7d4c675146d25c60a7904510de410c7d489711d3222b27d4cdff04e2324426b8bf31f5217a42f38271004640bc0054fa99bfe09c464884d71fce2b047d45045829e410c6ff901f115a411474c8855105a06f440a408d811a14a2822c85b106606f440d4e9990ba162c74c50438ef63e8a820cdb90ec940fe26b88a10ae940f61358c9109ae17b439f8a190015263612e8343059a1cdc4c687649f8f3a6442e4fa997e631747d4800a97e709dc5f94e99935e2072567c80d104e053402980b2935b135c2928527193e2b3a4b8c86d10b6228c4198801103609744d648f9907e26bc407414f829e40f447c8fc71ba225c44254dd19136217c74c8dd09f8f3f1c428503d91f237fc33f8e0d12ef0bfc4bb49cb93961fca81cc8550ff60b5c41644c190aa26e440a414f829e37fc47c81010bd2179c81c85390a32130481dd03b122540e60a788f91bfe40f426082f31d3b19fc3ad44c1a0723a7426082bb147e0cfa81ecc6d01260be46c98dfca077256c4a050398dbe21020a7c8f9020217046ff84d70e2e19fc0a784c10dbe2124420896f0fed28fe33a867911611e963d28a3f0b162802677c57519de15ba47cc8f9057640ca372c14d05d21b92819c9932066217281bc85d113222a44b78802897315b424c85a7097140d64c9903391320cfc4544fcf9f9e2292818c77708fa354a4dcc2cd137140be07584d7203e02641d08045064a045c03a502d940222c263ac83910563bbc41d495392a61ddc2218d52959f08942ba48f99bfe135c567826b0bda1cfc64887ad00163d6c0758a19127a17a46c38023179207b463e8c6106ae111c47c86a4959f21bc6ff8acf0ebe22642c58c750c7e1904005902d14722b04472502d81d624f42f4876500460cb40f68c7ca05708540cd5029842e066a813c4d70a4a327c2b64c75959e37fc26b8c7519a6135c812cf01001531d63af889918ea14ca811c21906f1))) (q (q (ReplayFast.packedGroup 6 0x38c811433d8946035c62887871e322ae419e826b09de1b8c389883d07563d54550859b0b3e318480d8e76907b1c240208713003e32fc21886ff025e36c47a787eb11a631840058f9f1cc91b8e06b84a30f0e0cf42778f1915721b8c25884af0e32008c630826b01d237fc194859f1cca32d40f389d91d6d1b8e1358c510f0e1b8c41e83ab1eaa3564550872b0b36167c73288fb842e39da41ec26b0f0e007c41e812f11a6189c2cd859f1cca15043a989d91cee06546df483d81d209ac6ac8a1703b20cac39583591cca23ec76c46e39b623d3c5998c610e562c347f8825489df09ac06b8b3f1fba0bcc6218c81145e05fc277433d81ae128c6288f1915721e1c371883d0e261c2419e83ab003e04bc37f88d30c4e0e042cf8e650a8201d47af8bf3153f3404005433d81ae128c6288f19157220f438487150e261e1c1388b3f067a22b401184910dd62a7c2bb859b0b3e39947f78163013e189c3a982c517de05ec0c08dcc907b1b8c06b84a31e322ae4336883d075603a40978e1f11a6373c73282130422081c194873b0d46384a70fc4a301ae314478c8ab9107a1b8c1d580e90cda12c438c8dff0aee399470988ad03ce1a8c39d89f306512e0e43f8b83103937fe07488e51db23d0c2b78e910e721a8a6e7c66d01ae1e1c3958db39666384a41ec0d718a21e1c1388b3f067a008c2578db30e5609541088011040e20f26d9c4af18a20cf43c38b3f04e22ccc2ed8dcf204620f60b1832911a6158c2b0883d145e0fd421746e381ae128c6288f19157219b43c38f550dc61c4c65f8aa11cca3cb46d980230dd6384a6d9c271167e28bc04f82c9030a06e2371c0d7094631443718db29bbb20d41c1885c8dc703a437182550422081c1934db381ae36cc25780229b6722b406b8f190f0e36cc550caa10a82187a6e9c765068621726e7c40311f600240118d49885e20f2599cd4915651b8e25180d718a23c645998f5515721e1c07485330dc60c0c050813f0eb2187430b8e430e5611bc7a146e381ae314429980e90cda1e1c2a081590e3e04fc732807703b21d6412d82cb0dc60abc41a46e39b8e3bb478286e319f725d443f4b3381ae31447aa878704e22cfc19e8d590046027c25782c915421cac0dc836f15212ae625180d718a21e1c599855f15720eac00f80e919f61bfc1c08db10812152c0058f4b1cca31847cf4cfb84d635e42588c61065233ec1068e651e821b4a55cc0d709461e1c5998e1b04d631447aa8d591b9e32fc01184af15721bac55085db1cca01c45764dcf84d62a6c3938c611ea61b4c2ed82171d6d2cce25180d70f0e2ccc7fe84a301ae314459988ad0f0e0cf401184af1af2124454f8db38aee3f1a599c4a31666035a6acc255040e08441914cbf803e14cc37f4c7b9cca3cca638cbd71e4615ba615c4b10c263d0a60ec22b0e592a863128f4902c615bc0898aa097af23940f481df1e66002a599c78718552c8628f8d228947128c736424d849a3df2582c9ed10052bde180816118e12bc608883de94731e2c1808fde8e8b1e2c111839705ee182c1ee8f810452008a251c0d70e8a17842ef85c1094615dc2ae859d1cca008c4568af10eca28e4196826b12e12bc61388d8703b129762a0867f0ea9128e3a285c10946035c4378a3910fe12f441a89ed10060bfc2a08e9c947320d4437887f097a207412e87371c3e2292251cddd04e2035c3a285df1922361c2518a330c823c324fcc77d1f45128e06b87450bbe09c451784831922159c251474581ae21bc3a2878b13f219fc48e8835114a21fc60e880293f319fc5ad49cd9f0620ba4cac25d197d263e73288d68e8b1d1406b833b131e401c45689950e721cf426e84df001607bc4e68bc907561aa46a7856b12e1273626f84dd1c2a2a142b5832d12c23b5a4cac8ad17e6265413c88e50e7e15dc4f98a38932b002c31f844f1906166c206899d0fd63eec218498f81ae0cec4ca8e19131e27346e7498f932a035c19d8e19115a1d14517898f0742373c1798e2d0ec20cb42bb8ae50ada33b4321498f945e26543d480d7067609c445689f9001606240c2832b0592263c7c049f99c320fe4521856c932b09c406b833b115a32444ca84df13f2361c2268ed70d562734509c81d118e21724fcc4df0016035c70a8a8501c615ac76b9023139b0bcc621867f186926561388c9117e6002c0758f550aea11346c3498f85f23062251cd8709451d1606b833b067a03a441a88ad0e8a2b746e38e2d0ec20cb42bb88e51db215bc7a1844309761cf4009800b065205f475b87370fbb097440e4745803e007437e80d706760e0429987450fba36cc2cd859f1cca2fcc0f3800b18fa340463080748fbb0e0407488e51c1e15bc2a58e910e7a353c194474581ae0cec2998381115a007c00e86fd0a8219442bb8db31cca2fcc0f3800b13e631f2328c12f003e383c3ee86208a670e040748f55094738540054381803a007c7bc433d81d2007413883a307020cac0ec8f55064a023c7328f331daa002c74881811e860bec009837886771df42ce89df1e6e336c1af8d5308ea23d4312861f1db215040b1414f90aa3d7443c40d78676035c0a7833d09463834715891689df1fbc39f89f91ad9128e0a7833d1bfe1e2426680d7020217a42f382f7131d0cf619d80d7029e29746ac8fe28677053c6ff80d70202) (ReplayFast.packedGroup 6 0x1f5400f88e5005a35fc62e800b1b5a02946d4866b1522354c1af844102ce01cc24c84750ee22c8e3a680c9114e2d5459186db206936b60d989e314ea0b042488f209b5300b433186d7206535fe47286f319062886367800a8fab00b45108f5503b628843ea8f670aee391c0168d498a66332660d802298e3199c33182370df51f563ea842b07e239523eac4b7144235243668f550f2600b44c284dd1e6628bc39f856f002209ac3ea8dad152632745c18cc91fe926160168c5d0016102439f8a6f0df631c45eb898501c615ac191847d200935267aa802d0a66351e6418d229a0334043674d238856344620f8d018dea008a510c02d1442338e31c8b0d0b4e32fe4ec81da961b00b447281da94432884599802d11ba3cb439f8c5d04ee16a42d389d91aa62c840398a2f081a2c342b1865f0cb60fc46568575003a077c6d681670476084c3b98c978e9a03245c1456391ba3cb459983fb0ac623c460ec6fb07292c36510802d11ba3cb439f8c5d145e327451cc40f147128860168b0d11ca12dc510873d09ba10ac204800b14de1bec6388bd7130a15ac8188c69205129be335841f03023c0a510c8e5005a28bc39f8a6f0ade2884135874d01c636b43a7807301962e0e437901310fd2cce2d38d5311ba16a446581e71f992c8e42a885710b620ac5d187f894431cfc2b6856f14423172586cb0d0e7a36dc36284470eee3c242b84b0d8e7e325c4798aa18d8e1dda53ec86f10fe22646ec8b22947321bc43f8dd916c528764658a1c94430fc407488d78cce337c33141f18922123433141018cca125433340bb802a166c46b402d81ae00b42ee853501761e2c2668223135902ee06b802d0bba040426b8cf901762884135873f07ea035c2ee810104d6135c67c8535204e327c2cd859f1cca15d463080eb1d6e065400540bb8bba135c29a852719f21e1c3aa8759204e327c732857503e228e44d680bb0c4e12bc38c872318fe3c5439f4a398bba135c67c8c9f0aea1e1c29a8ca5203e31fc7a484af0c4d288601680d70bba040419d8535204e15dc51c8a21115928e606b802d0bba040426b8cf9193e15d40758535204e39940f8833b17e6002c46886ab12cb284c45648fb979230741d547458c5a1a3a251c97118fa34420d7c8571a8e20aa045c27912c900b673680d709461e1c0d7802d04d62b141a782fd0542022c1cb8a3909df3da40b0ccb50651022e1a788c907b205847b4402d835e128c06b878701160e6c1cc80231e3212bc21886eb166600b419e44318bb637a219ec4af0bbe1cb412983c71cca1892045c4a3067a022c36b86ed0bb629f2045c4a3035e0cf406b8021003a022c6288745086213bc58688fa94fb371c43f897511491d1617b8745128a3d5404f44ef84a21e1c54d872d1efa18743aa433d8946035c628833d035e1e1c2778f19197e008c37588fb9b8e21fc45285d710691b4e3c382531cca18941e88756867b128c06b8c51035e0cf433686d31bd100b62578787005a01047328f330c4a10bc0af8f8b002d1b4e7a78f4d0e761cf478c8edd0a66008a277c27105ee2cfc4a282c11832338a19ec0d718a21e1c5ad891d1e323d5419e80a114fa008c257872d0e4a094c73286d31e6611046a4433d9e3214cc01184af16661c920d7c4a301ae1e1c19e81af09de23ec376883c91f7128c06b833d035e1e1c2778aa1046208ac47d8b831c55322e630831306de11bc2b84b83a01236c47a7863f18c231f400548fb95361c9c6308d0918fa004447d4aa1804210c406b8aa10cda2c347094aa181ae2c8463084b115412c861358a170646038c0758cb51d6d2a86010843101ae1e1c3968725044e2a8441ece130bb719d445241af867a128c06b8787035e1bb41198239046e371c41e886f170620d20d7c33d0946035c62881af0bb60e841158231115a2c843368d01106a322c6f486a30c562e0a680c6ab14252c8606b86e38f0e1cb430387548bb706bc19e80210862128c06b87870bb6181c3aa866d161a384c19e801d0042128c06b878704e22cfc59087a915d20b240ce8dc88bb706bc19e80210862128c06b8c510f0e176c3368b0d1c2600740108c510f0e09c459f8b210f522ba4164822f04520c8c19586e30e552c360f68f4f154210347d380eb1619176e3968725044e093c55085db0da6408c2378479064631f439d873d04ee3cea550c6c1156610340718da9161920f61388b3f0592306419541af867a128c06b8c510f0e20f433681af074208c44568aa11b821c6470980210862007473d87eb0016239455c8c7c991721c442a8f7f10292a861d08db31afd06be41e866d067a008421884a301ae31447aa8aa11b822c3470984a301ae31447aa833d003a00843c38271167e22b404f8d23059228bc11781af0c860fe4191856d15730cb47984aa1803a1e1c5508e6503be093c395823b06de2a441918271037520f619e80210862128c06b8787107a2ae4258840d1a0208ac11a8727106a322c6e6886e99172acc3618c8b0b3e137c46b4dcd9b8e2e0a645c01d00421fac361800b033619046454d0181ae2ae4258883d18a21e1c6808dbf8c261d52680cbd718e2038c00b824f0e4e08ec8118a9103752c3636787eb00152ae600e87870e5a08ac1278e65154120f600e8c510f0e09c459f83a11eaa027c164822f04520c8c19587270dc7)) (q (ReplayFast.packedGroup 6 0xeac0528ac50f121cb41e383c107761d741948ff70a85052e01680730cfa112413b80091ec2082c1bd85631b0e0e6c0748a9f0976135c4c2842b04fa09dc0b6867d060a199c0c08329065a318422c90411bb6228c4448879107e219c5d3814b0a160b541d88083047e09141a6879f083a1e524c2c449041601cc7b08277005a19f42b1839b153e135c0748a910012293c4c28328949f2b045278a9380262afa548c44904ee01cc7b0802d0cfa082c374837103de2bfc591840f0d46038c2b186ab06520e6c548832d0976135c5ce876115252eb642d8bad10652e76747876317392eb62c6881a973b376c2854449805a01cc33e8e3108921bbc0f886630aea10946f9444980e63d84105802d0cfa158c1cd83a301d22a7c2ba827900160fc464e4073805a01cc01084490e7218ec31e8639001603ac472857508da2e7452285bf8b7e07cc08d8c7c973b01cc2248739005a18f431d800b01d615d4472846d0c7200846a98c7d08062a545864a21897a21fa224c073005a11245108de5164711345914b5584ee37540164b238de62402510c44904ee1cfc51084b90ac22762510c20b089209dc39f8a21161b2e3481949db892212344f149d984ee169c46e8d5311f3078c1944449841601cc71883190e7e11240054073805a01cc39c863916aa2c3407582e39f662762039c20b143a01cc016820b05c609dc004800511f22f5c45689db09ae10ac20f866b01d206045e5832893b709dc004802d14562a7c77c819b002a29144ed48f9805a23e4171827700120014039820b03de2a4426b8d2301d20ca46a7865d031608540cd8c8b1ec52a4613b802d14562a7c0118ef92052306a47cc20b05c609dc0048073005a158c1cd8a9f09ae2a44016856301d20e6c6c3827706f607bc19488f91c1e0dbc35348f98f2600b43ab82cb09ae00242238c610856199c0ce88f913820ab247cc82b107e3c5c47c4a9f94563a92171c20b05c628761cd8b9c85c738c410582e3005a28ac1058a9f17ae01cc2ba856f08da29145608453176a0fc450e8c1c953f38c4039820b153e03ac18f800b19063d9c4684a9f80e6082c2ba856f08da113c7b385bf1c22046454f456391ae256c481866480e700b4671820b005a0c642b1800904ee361c6ea8a8114422f5c5d6842b083e19ac1cd80e9027204bc0c0832906be0d6c6a980730b4e15c459188f497af08e437d4bad805a082c2b18277150200246ea8a21152310ac6384a2184ee34c40f281ef0eee0ca407188ca8ac70c642b185a989ba002a2b1c3190e7e28bc18e856f0aea16a42b1800b07e2307411c8a1d846a19aa2b1ca1d00150c6626f8f00841700b4105867d1ec23d5451084d703b6260c6f18563063128861058f611eaa00b433e81db14421bbc0808663084a002c13b8a91065a103c39f8b8389764104549cddb0a162222510cf611eaa00b433e8a210f12158c13b89a1004603a4192891d0eae0c041e68d1e8ac71e247b08f55005a19f42b1800b09ba1f1c5228ec3004609443788a58944300b433e8319001209dc4d0802301d20cac4c2c18119990c667b08f55005a19f42b1800b09ba1f1c18c83f1195a15d437880e30cca16fc114847b08e61ca23e3c56d0ade03a446b83f10015158e7aa8d491566002c0718e3112550c667b08a45005a19f4333866300161bc466f84dd03e603a45158ac1064d082e016831914323d545aa87c709ae158c00f84290a4a14b429c820a8ac700b43e384d71bc600b418c8a190f8e3d545aa898509ae339c2b18a930add261626b8f55005a35247b3856d19061a4c51047c7863228647aa8b550f8e26145c1827715120c942b0873e97072d540168e310016339c462c42511892d560ed802c930b261418c8a190f8e3864516c5771a3926163e3802d063228642998f6719911f1e18c802d11ca2c344c28d7f0f8e002c516857101c612e43668c5d08122a24548832303c6005c23e848b090e19aa544cbcb115928b60108491088212344f18353007e19aa4c2c31909722a243668a2d09ba239425b842b13092a2651683190972239429984dd1a4600b2516c31911ca15bc0748a2d00463bd45eb84b91e660d441918e6f0d9a1e82516c56f01d223946a3802c89731dfc66d4319805a0c6426b8b5509723d547b38ce703b62a2455b8a2c951300b418c84d709723d540ed8ce716aa3d9c6a48a2d99a6158e522800b17fe0fec23685bf18663ca40f944b9805a0c645aa84d70b4e354c2b184290a5a28b40ed84b88ac7169c2b18639197d158e46e85a709ae2ccc5178a8113b209dc62e8a9317fe2a242b14b5589ae23942b781db15271cfc517827717fe228218cc02d06321cec31d863d001603ac7aa88e503b223723ead01310dd0c663ea802d063215dc5498e47097300b4010801f0b4e23742068f2d0e7e09dc13c8c5d1f76109467684b895272adc5998f6686331f543e38319005a1f546bf8de48f8f008400f84dd19da15b218cc02d0faa35fc4728c5d001610245aa8d69091a40c42b88c97003e29cc0b38a930f8e197c18c87750e9a1d3c0678f811705270640e825d10691f1e080819d152206cc3b58757059629cc8198bad0f8e270441a4b5596aa325e1ad8b2096ab1f5400f88e5005a31740058dad014a36a45aa865d092215c40718a9302ce0c6464b877486330d7418c8ca696ab) (q (ReplayFast.packedGroup 6 0x8cc1f8857301c6005c23e860f0e7e0c2c1ed88a9047a3bf4453423387323ca41fd8569088626f205dc073005a053c0118563017608cc39e8eda846700b46f1802d00e6053c2b180230176022c11688d700ea002c11983f10f1608fc1ed860b0ea908fe03a83530b3638942b9407580e600b403a867d1ec2053c11f800904ee268401185e10bd203a409e849d0656385419681810cce103c5c18a2b15822a4c4eb423f805a01cc03a867d029e3d842e08e3114560c64374837103be19942078afd033a038c11f85e10bd21074005844f0bfa1a842bb8ac10d56127413885610ec214ca2b0c82f139a142a11fc563047e008a18cc02d00ea38c45158f6100e60c6400e85e101d21074005856107e217f45228ac103e62b822b0c02d00e601d418c801d1aca19f466c4533904e32e443343198cfa053c2b183190016008c1e3c0bb01150c6633e814f000e008c11986f1045a1b8a0a7c493092e198a03ac073005a01d418c814f001209dc6ea8a810ace12ac00e813d1c2a1bec2158a6e829f0c642d4802d029e0c6403a8073145e0f1c00e85e10bd203a409e800b0ac21bec1ca83f10a6617f22b0cb33129114ce2bb8a7c878f00b403983190e7e002c01185330be22ffc6d18f290ac223c419388dd078e354a2b0c3190aba15a44a98f5907f514ce3be859d13be354c18583c7888615ca0a7c07500e600b40a7873d09ba135c2b383c70956007409e832b1c2a060437d87de8957008c0f4832b047211262158b00878f38c40a7c02d1bc600b4515807500e6053c1e38eeb05c6008c074841d0883002c22785fd1ece1a84020865b0fd50f1e016807500e63bac77f82e398361bd40f686a90ad2113c7bd84a2846717c45ff88d6829f08cc03a8073005a0b8c0a785f111ae158c7ad8bfe829f0b8c1198a2b00e603a420e800b089e17f42bb85e90b82053c1e3840f16c63c9a20ec13b027a3bc21e3c44f0fd636f42fe434d8be22e6446b42e3846601d4039802d18e20b8c00e8aef0176158c0458bfe85c701d4039802301d204f4171833d98ba0cee7e2832a85c738641f888ad148617f2119c02d00ea01cc2f085631dfe08cc11fc6f503da1aa40458bf0846700b403a80730bc2158c46b8a2b004602ec045800b07d60fc411681990d9a386403988ad0ec238b42bb832d0ae6086c0718017041611f2116c22d04521992105c6070c1a1d5205dc22f0466199203ac073005a008477d82e30042007c39e8e310ace06cc6494073805a01cc19d80bb0e7218ec31e863900ea19f43c3823f067a082c005433d80161bbc19e8f54847f18e439c834d0f0e19f401086ef095e35e203ac073005a02ec31c863d0c761cec39c823f069a0cec016801f078e002c0758f5511ca40041cb859f158a2ee403a8b94847f00b405d86390e7208fc1a6c20b03b508fe039833b005a02ec31c863d0c761ce400f8021001603ac7aa88e50aea0eac248848d047e19646928e96847f19a415b87570c2a1d6a05dc073005a02ec11f867d0f0e1bbc25781f10e5a1c941098e650c4a187c2b885410da63d2211fc02d00e602ec11f801f06760d34004841d09ae112420486cd09560dec1cb8af70a6611041228ac502fa0654684453384ee166c732856106a623e2255c4ab08820d4c29944ab9e5a3992224c41d069a09dc004802d00e602ec11f8021003e0cec20486cd089215ac2208c6116420eac4ed82f30ae20a7c15081950df1110622084aa8ad700b403980bb047e0cec74b453384ee0c8c19281e301c615ac2558016889309dc732856103c63cb419483ab042a06cc77b441d96aa0d321e3c42919f10d3601680bb1c6201cc11f833b069a1b3402088c51ce10d3601680bb1c620084080824f945e06da11fcb23089a1bcc7dc8e311cca15b205dc073005a02ec33e8787047e093c00482771342008c0748cef09ae1d5c3aa8541185610ac33389e103020ca419583b9025e0c0c312859b18c1093e039802d017619f411f8e310416002c63d87c7049e32b41f8834c849f1e1c33e824f1b7e26421a6c02d017619f471886630cce1bc4171c73f04e2060a11fc67d0dd20dc40ef898f18f6135c21541df83ce1b0c35140bb847e135c0ef8277001202ec016842b069a0b8c77c801d01d21bec76f832885c709dc0bd817d05c619aa1a6c32d00e60cec05d8f0685c72f5c191423f96aa077e7188073067600b405d820b001628ac0cc86cd1c3208fc39f8271115a077c07483210046290c799856d04360fc44a141df8416002c515819906761b342ba856f07e2399460e81df1cf20c9a11fc07306760cb439f88f3029715dc064c765115902ee01680bb000a00246f184d70856344401680730176052c6f184d7067608fc6c381ef04ee001407483291a9e1974064818b19160d5c7c8414b805a01cc19d80bb047e07bc13b814b09ae158c1d180e906520b8c6458f2f18c10b8e0168563000a0326097813906f609142a086511fc20322122c87f103a20d45548802847f14cc680414b96aa02ee718802d00e60cec05d898f029608fc4728f9f00460dbc60d423f8016113c01186f51339052e1c0902480e700b40398f6102961ce431e863903b603ac472820b0aea291401084410b7d082e07582e311c9052e01680730cfa082c2248005001209dc4d0814b003e1bbc4c181010cc606cc0bd81811ad2) (ReplayFast.packedGroup 6 0x243470d89171322212c71e8a7995ea238c199883f1e3622224c8c84b0cfa24343c387550a760dc42af8835173a03444cc87390c5627145d38669036e00841148991041633bc4c7ca79131e21a25d3c6ef0de221bc4c780230bc233ba5cec83509c329dc42540738cfa1e1c3ab82cb0eaa14ec2af890d1c36245c31e86630cce1bbc66f819d09c217840398b9d15eb2bd47414b9d970620d25cac5e10ae2185c09f4b839622397c15944e18cfa1e1c3aa853b000a09b448684e11ba92d9e5ec88ac96ab0a941b9835709623ae25a1c07102321de2599c6ef1af129e64c78a7896471ff443e8a0510ad2c86433858310a92c065b38aff8fee21146f68a6c95fb008412a4af794462102579c5e50a6a149a566cc0f0ff525a60948969003e2ad2560c1d919ca0c9255fc5ad08792a7e41985c510612a460ce89be948b133c294852502762912527ca4f15692a264b883aa94df14c451c8a6f025129f640d885b106626e61c189b891f309dc47c41298a62133c094890694df14c42678a45149f007c09d8969155d291655a809d09fe001c2da84069473133c2808d910066001c4838ea90a51282e3ba86c714c510660498dfc882b105420c879893ef21bc44685791131277e6748897114615e443c40a9903a2234054889893b31df44ebc7730ee20d74531426184c22b2435d4453865a2f920f8c1f108a5268639d873d07f5263e25f84bd10f526163b884750c51260e24584970c4d18de03682ff0a7e18dc067422784aa089c11583228b630d943bf87728a8b1df43b987710b6215124a9c26b0542318c0368217002d25262988c570b8e3b4a4a1c8ab115219e43a148e390561fe413188e2925324a443a46c38d862b343934929925221e247dce611d6d23ce1f8842a91c7238c42b41a3834621f2478c0e919dd214e19f885e8983130441646e7948a3f546ba45938dce164c62c4825830206da3d5c7a30f3e000c3d5808301b51f8e31e87ee84930924358870485e309a404782f08f571eac3ca80831775172e2e58b428fbf1d3406647d99e4a21d22bdc7750af61dc23e3c89b10da27dc43e47a590da279443e47a18f4215d216cc8a91132200c71187e310b90b4e16982d910491e8624683f119dd1ca67a885451a791b8e268856f17d22d4a178c2f105851b4e45785d7110515ee539857a8cbb282c6168fc115e510f621e877481cf039c677465189661ca230ac26b06e60d5c10483288c1f0fc4573460d8c761cfa304c2731ba9181e32c82c48b7f219c42987d9104d16a61388e048b3f059c088811509fd166e29f84d118de01ac17f8f9b0a7e0bfc45e80410eb515ae29f83028ad3171c35285678b8e07343544561839a0102209c41313cd14ce26885a31f4a1dd42098c3f0a05145e2eb841b0e6229b2255c42b11ad11063be8754883b07c41f888d6878f3d64020434d9ada1fba0d7c1af10a90cf63ab86090eb50b8e37a86a8846721544b787fa81773e5c0b3408b9c460ec203ac02d00e601d431d863d0c72022c074813d0615022e01682e30cfa022c80c80bb01160b8c7b0802d0cfa01d431c863d0c761cec03982330bce076c01183a11a2508ce2f88aef0016122424b80eb185e0cec5228255176a0dbc39440bb811600b4171867d00ea18ec03985dd0bbe3c6421586f1036a19a2045c02d05c619f403a873900e6022c05d8789122e1d5c3aa830103b6150c2f385190f4902ee04582e31ec200b433e80750c7218f431d873b0e7201cc0ed80eb063200843788aef12e208cc19e866912b602ea19ec5230a2e011414c875a84672a4c5608f3c811700b4171867d00e61e1c04582331e31022e016807305c619f410587870bbe23ec19e80230116089c4c8433d805a076c03a42e385c60cf401680750e7601cc1a685e703b603ac011839912e22864544434d805a0b8c19e80750c7218f431d807315de002c61785771c8e15641aa840318f90cf6171802d00ea18e4586431987560cea171c0730bbe00b403a873b03b603ac0118971005a01d431c832d1e0e1df42ce8d53047f23d463940bb845e022a03ac02d00ea02ec11f80730bc217a4171430b803a0cf2171c7890cfa255c8058756847f00b403980bb0cfa053c11f824f9342008a11fc075005a02ec33e878900e6053c46b823f0be2109c2b1834d078e002a11fc14f1dfe08ce378825113222a6c3078f7c817701cc05d80e9027a08cc70a8e3100e602ec09e80e90466385401680751432178411f873f04f2110211fc073017617a42f08a3900e602ec517813d01d208cc70a802d003a3362119c073017604f403a8a190bc2379205dc073005a02ec11984dd09be135c11f800b164617c211fc56709ae137439e802d0bbe12ac718423380ea02ec59b8073005a0b8c1198b23004508ce016807300ea02ec59b82e300462cdc171824f1df502ee03a8073005a02ec50c84b9072e0e642ae80231e3a27642498394817701cc01680bb0e7a137426f84d70ace002c2558efb0bbe06045448328817700b46f1802d01761b34020807500e608fc456823318ba002c075830b0bce008c5e58970861717c45778a891df636040db4233800e2314011823317fe17c211fc02d14560664366807500e617742ef802307321e8411f800b08563ca4045423f9cca01d401680730bbe008c1cc878b01761b340208e190cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21fc33e891700b625dc058885c81672724456867d122e016c1d6805b00621d94196826b0542011c4f2886e80631efc29883b70cfa272402d8073122e09f40598b1300620a6c42d88a310fa222c49f8849098a09a43f88c110a1601dc207894113c20e8c00587ef0c76134c20e84f907f50a6e33e891710ba01cc02d87bf076e14c40598b13016317ec0a688028063226458984e3068e2c8c58984c505362b7c058854f0aa217ec2fc845b01ea053401887f48537131480687f881671efc29883b70cfa272402d8073122e0a6c31d8dc504d609a443f83ad1f2a219c059883e853713443f8828b0015016e02d82f304d20a6c3f881db1b8a016c179829b0fe2076c33e83b7139209a4039891708c233840d9800b09a61cfa230c26905e60bec4a081b300ee1fbc02384610b2215f471f459190b629a440044618ffe29a442c426784ce21f214dc05b05e6272433e896700e6245c4ef829b0a7211842c7c73909ba38c40d98b5688c3277c03a826905e6259c75d80b9058a250423081b5026a0ea2230c9df00ea09a41798577058a25040da8a5f0add0a6e039805b05e627244ef807504d219f44b3891705360a3428c85e9173e0b1214dc67d00e615dc02d82f304d227244ef8075122e3efc621856e85231fbc019834c851b09a41798aef14be0bec4a081b311de001c57442678aee22242be887b1e6606fe472800a8167376c23040b1901a228c41f88971702222202dc57705360a3433e891700b61efc16582ff02c202cc4068867107e05340588a55008e2622058c14d0706222404083b5016206fc15940b38aee0a6c02d81610b22163c2be80b302c21efc165867d122e138c13e826709a213fc27e829100ca002c264c63b0b9d0a46268828b84da3752133c83110f600c442c40b38aee0a6c33e87bb18922954267808380ca3b9a02dc67d122e01cc2bb829b051a14fc298828b05220b5c02d885b1066200443e88e3141a0a942788ee480b715f450685310a7e016c3fc882b10ae216416d808109a22bdc1358ee480b715f4506853f15be016c3fa883103b613440e28a2b1051016e2c785910a62138c13e803117ba00340a681c5108a09ac75380b280630e0c2e484611a962e1404387a30f3e1ed400184c900b6099c0418bcd0061118654b8c8485af20344518867107e222414ac14d05ae00344e14291853614c433e85770522002431d84d313320fac28182950e7d0a462bb82910e7218f40cb8015080e140c151c06500150a465ab8ca302f6083c10b8a6713310a2e14d85310cfa0a2c3a882a3053a0a4410a87ef0fc6328c0048b5685470a6c14587510fe2076c33e857705360a2c3a887f105460a4c278873e868f20c43ff885905ae0d1a151c2a31b3e1cf4136850317be2662145c0730cfa245c3ab8299051617342308c31039a00242e7c3eb1331118623080150d6e2ea22e6c67d0eae0b2c14d891700e615dc146850316a612ec21b88990a6214fc2e6857d068d1736406883f13da2222230ceb908e22ea4120822d04a90d1e43d87ff10b22b644e3429b8aee06bc146c77b1ab5068e0d1884882a305440d78fe90cfa25dc03989170417217444c81ff9006303c44641af8cfa05444bb8073122e05840d789df041619f448b885d0cfa25dc401867d12ee2b7c03989df029a07fc54f85fa83ff05340ff8c0d10d507fe1c1814d068e1d842fd8601076a11840ff85cd0b9e32843cf420b901a219c6078896835f19f448b807300ea3f5a0b0c07311310546039889910fe054403a8073162605840d7880300e6277c4c782ff0a1a17ec03b8141018e011c4468b6710dd06be0a8807502c201cc4ef867d122e2c4c053820b140a06ba0b0c26b0ef6313c1ad877312be39840878160841701cc0a88075131e2c4c43e89ed10650546039867d122e054417f89c91fad0546039867d122e150c5f187d502a101ce3c0867d0f0e1d5429d855f121a386c48b828d00ea20d40398ded14421ec2039c67d0f0e1d5429d89170abe01cc004863b1332103c14680751c3624345368af5074a082c21283f1000e02843ab82cb05361bc40118b9501a2037c270832d0be63adc3fb88451082238e12d8c84853726642078665033a2c02146c7870cfa386c486855f0eaa14ec03980090c76266420785f51321082e039867d0f0e157c004863b133210941f8840f1c36243400380a10eae0b2c3aa853b0bea245c14b828d0536065c35b82170e4e1cbc378820b0c261874011877911c632b44c84a6d901a20fc53688889323263c41a899714da200a471c3a515ea04fc06888ad173a238c2f98afe91c720ac635883e8be70ccc47140738cfa1e1c4868917046a01cc2f9863d199517ce33e87870abe245c4868755046a01cc2f9875705360a3414b8cb506e20b2c29d8e1b032e266400a86b7042e18ac39c8fc90e5e1e0410586130ada1bbc4c88a9b14f2212a377c329064604d45e445f38cc619a431e81b7194608a410b8726846b10ac6b48021166501ce33e87870eaa14ec2af890d1c36245c1b8807313321ce439d8781174e01d411a86ef0de217cc19d83190272002c022804715362d9c4464a9b905a21a45458c1110d517ce7b48f49054a2d541b7870d026e17ca11ac669036e08a411a822f153638825dcc1b70cd12e9e3c0867d0f0e157c03989990c561d5c16587550a76) (ReplayFast.packedGroup 6 0x305c19249e584d20bcc5f7801d027206e417d49dd9f2e0592028c4cf0e7d012e25f8bd909d23254028804b17d524ae26e892a939307bc7c744cb8c5e132a2e7c63b084e14942f185290b9e14924e1c06d0b5e13fa4d6c023036e3bea4ccc4970bdd264610b819691af053c46b49478ffe30443fe493d8e7a30da498cb771131247e1cd83229233198c7dd8c7091f72ffc33588e312b523de33281010df5238e09e8a508fe31dfc49847d98ba2286a06fc0df0ae51f5e1a9839b07b51eb62a0890e8f4b24f422685e709ae15b408786f30c722adc3f28ee911963f520fcc63903f11ca66788db50ae5040e081861e8db305ec0db44f388ee046c2dd449d90ce31e442a44798d5631e2201cc1110b10e3e33e800086e7014c5ec435b8a6a1102197c7750b662ac2144c32f123e21ba0f1c6a511b21cac1fc84af08a102b636c887480cb389c43f406188f213f2019c35b04d60e3c0568005000e00cc26a80650542307c3a8801500bb101c280403b80420eaa019c403071e00ec32284ef015a00143bf877d00ba09ac1ad8729008e3da401c806100660ca44b881e30f4a005c46587d708da11cc39f869b05120dcc1d5801f093a31fc6ce437380ba0e3c3be80ad09de00ec3948039000a3da40f186450e2d0a2658985eb131e13cc1b9900f2076246424c41e384d60d6c194828900221e9201dc1e304d602b426d873f09de00141c7877d00ba0d6c01d8729008e3da403083290f4a0a2446586390fae21c4447857713b91e9600a820d0b721f5a394c4ef015a00141c7877d04d60d6c60f8015002216e4394403b880602b426d84ef071e1dfc3be826b06b601945068531074e3aec65a83ab0652008401d8c7683c7078c43f44f390f621f458984f28bef0bcc15044f390d215e459141e3871e1df427780ad0ef601741ad8c0508060dec0f144ef815a001c002807509a225cc4728c731e8a1eb45384403815a0014135835b128e00d45768c1e83c72c4c0f1826b00ca0a8417988990806224c4048a1b1075100e2fb880283c7226413581e30ffe21ac5d1883105e6100a0f1c1e30ff617dc43a41e38af217ec0a68b27101102b602e826b06b6078c0568403853e13bc15043739626263c47b837310d620b45458c1086e70dcc418857913c90dce5d1880282fb136429340ad871e078c03a817d0fae1dec3bf877d00ba09ac1ad82cb05e6100c1528eb7008e3da4009801114e60ca41b981ef0e7e002c26c80ac880709ac1ad8217196a065c63483290dde238c004817f026a004c53983ab0d52008422841e383c605f43eb84f30f4a100c1c787d70ef61f64368847918ae279c27e873909a61fc43a7896716ae401a3ecc8cb0d8a01b4657440384d60d6c11781810806307c03688ca8f4b0e3c135835b0ea232d414f44f3871e078c0be87d70ef61dfc3be805d04d60d6c6348329026a13cc1508953188a11bc26886f98ada170481b44f384d60ca409a87510412134c2688c4518621412104c4fd09fe11e437c41e382fa1f5c1c7826b06b60054008820d12a6238c3a884d113ce090439f417d871e1dec02e826b06b625cc610817d14ca079c10481e3053e0a9400582f309e61cfc31d900682fb23ec0be82090fb201c460f438f86b61dd41c787a512e7168c03a438f86b61dcc3ba847b04d600143ec8ab1002e0e3c01a8d3e8fb3004408c8c1e8f4b0d6c3b9877508f609ac610820d14ca005c47d811902fa307a02ec26b06b60bfc629829f054201d4033805d11c6082400b87a50ee611ec3ba47a584d60d6c17f82a100ce314c03a805d11c60a7c0be82090efe25cc4cc801d03e6232c3eb85770efa264402387a504d60d6c17f82a100ce314c03a805d11c60a7c0be82090efe25cc4cc801d03e6232c3eb85770efa26444c78b130fb1266613580ef12e20eac50b499184d60bfc150805d00ce314c03a8539001609ac26c873f161618fc04880ef0511238e135835b11c52626254810492e71df444c82ff06b6314c03a877d0efe02ec4c78b130fb21df41ad82ff18a601d44fb47d984d60d6c17f82a1008e1dec3be85f909d61f623f8c26b06b60a7c15087f1196a01b4471cd5518d1199e5ab83f30ccd228e1b587728fef1fdc4eb4829896e32223fbc8db14151fa616a87d58352331c50147cb951a313a3dcc2cd19351ed624989ac8f3b149429485e90bce089401189a512e11e06280847714a91ade03b89b88d0f05344c44601881e2c1a2f9c11b0b7907fe52c81ff1af1173e291813b11ad054613482fd05f624b40d9829080b700c402d82f302a1173629882ff0c6e01ac23080cb019e1dfc4b940bb85fe09a43e58b71025e02ea2aacd290ccd0dce39d8c6106e61be419489710d2e3632130c61f0c4e040e08a816280af16b45538c3f0ef100ae1b7811b0c7e11dc1f68cc1002d003e25f8be50ec213a4101810308c61e7c3ce800f0f721fa425f84e908c60ffc35d826100ae00ac01487370d0e1552130c4e908c62e2c13087948b231b743378b4888c3133c29f86370b36366c63784770b750d1e29d81a483ff12cc00a825482c300442dd40b380e6226433e891700b600c4179875f035e02cc0b082ff03fe217214dcb811005058613584d1145637543b2832d03b640045064031939222b401880b38cfa245c02d83ac806302cc018807516ee0582059c1610166)) (q (ReplayFast.packedGroup 6 0x29627182290ef609543978b97103a21740548c51014a212a397c2290e5e22323aecb131a711cbe022867d00ae21fc2e889b111491c3e17e836515e21dca02bc22900ae0a720e5c14d0395184e42a827d0bea17140a687cb1ff116e644784bf10e10a7644684bf10dd0a2600a80110b721e0a0eac2ef04d22bc414e8a5a80af24ec3bd82891682011433e86130a62255451c81290132026c38785ad154e015c68681d48e1f0a2430985310ef625541138e0c8dff269c39f8a6104811afe44089b51105184e114887f08af1314446428992760a2415bc2b7170e095215bc77b140e0952144c77b008a19f4113893b04520a2415b816f14dd0da62928529148a04ec55a8500856f215c41788810fc22112144c731098a20c42eb888e84f7095440e89c1106a011433e88a5059e06a4156837b071a28644254255808a19f4116c81d106a217466b88a48453011433e877b1f0e00b2113c77b153e269a105c87f16f620d204bc01f003a1bfa022c77b008a356c3aa8c4f012e150470640978ef601143ba8d5b0c26025c4af8369189e2074425885d014b097c14440978ef61d543ab861312be01143ba8369065a356c627853b0a7e0c0c15482cb012e22644258c091335025e40d88111396204a022c6130d7e1b2c4cf88dd012e299413d895f02320454087836f0ef6011415b820b014a371c52840a584b6295c1138971064a0ca41e0839b03e61d7400280a51fe5011630986bf0d96267c46e809714ca263c13d870f12be046408785770ef62d145f1805b0e5e0954114822d0cd21ce439d863b0386103c02289fb00ee143c22b472f9626263c1808457160a0bdc4078b8f0f2e20b222bc81714da21a204bc61304f61c74387895f022a043c3658a6511ba1afc2bb86c90ef61d5c3aa820b0a721cbc17b8251078220d422b87bb012e23b43348663030a06da22bc86f103a176c22b84bf0f2e200a22bc891146e223a04bc7cf08ae2ab4011813f0a36025c0ed86628e5f1dec3aa853904161d5c15b830284f7184c35f827b04161dec3aa86cb14ca257c08a810f11ba267c1b785770d921aac15b872f0a72263c40e886f0f5209746eb47a9906e3f4c419472f8eae0c0c1ed87a91ca21d5439785428f5338dc52c472f87b63df43eb802315761cbc25d87a9013a14b424389030e591cbe6e38dd704b60ca40e88fbd04ba1cba15bc6130d7e082c3bd86cb14ca23744cf8b29015302a4437427b8c261afc365836f12be043c3bd875704f60adc594891d04162e4a04ac09500152e4e36586bf133e2e9215bc271064a0e8c1948bb5056e36140c4866492bb141c4cb427b84161dec3ab87550c26257c08786cb14ca237435f899f0aee09ec18185430a0e21bc4ae84bf1119257640e8797172509ee3aa87570a72263c4ae873b0e7a09ec6f18555081e2c4c285887e92bb2574004863b0e7e0fcc2aa495d92ba2e7439c863d13f6002a5cec73f16af289c2aa427b8e7609ec4ae8b570cc608dc0c1420b8ef6184c36588dd0d7e267c48b897d0aee082a397c82117c21a3a08fc11f1119184e3bd87710ee6046c3aa8b9d002e0844397861317512e763bd8757002a3fec23983cb1d712e566d383e29717231c40e4b859a6e004c08a8cfc929700744a5436794c60d9c6824b4384a23692470c2fb1882244a2aac5550cc51e1616d88e08a8b0d943c28778865f3134197836f0a891b6e36d833e853b0a745a14a05940a218a578c36512be1b2c38d8af115c52d963b88b650ee50cfe33c833e96ef01dc6084b71892e17c25aacc1510d12d260888b3387b20f7c1158256894700241fb8d20830f128c4b8818718b525762158d6912b92c9e004863d16ad2c3e38987110c5204c430f4b0b8efa1dc2580c80910761f644424abd8eca26362c1888c8077007c01d406d8d7e01b445646ed84d60ca2036c6bf15661a4c37686eb0046247c4c681350d2a1aac03683a5065209ac509406d873601b442586ab0e1b32ec40e406d8d561d84097813d026a15dc08e8e0f0e1a01b44ef498d915a2af41d1839f0d5621044c68fda957b0e7c3558fab131b04bc09e81350d561d842bb811d1c1e1c340368ce8923f1aac73347a58e721a8c24886a68bcf1bcc55e41e18f4a09ac0f085e70c721cfc2678af7139207bc7b482a105e629e20f0c26b004207b44b88323074208e4112891f054a0a8457f8bf30e7e26340cb89910c7e14c400a81e100ea114257fc73909b2135c562c6a30d5211bc228498d804209ac5f9873f0a52065c4c8863f131a005422881e0923f09ac4b880351ed2133c5758e7c8bcf09ac48f829f054232d41918329026a179c011491f8f4a09ac1798a79196a07bc1528af70e7e18fc0058035064a247c0118c7f11c5247e00f83aa8f6b1d4429345e7806a042c7b480ef099e14c42f387171a591e961358ac5069e0bf465a82a10646247c19483970732008c01a810b1ed2089407784cf0a6214a43d287b495ef136c26c800a95b311dc2804ab787422f4254fcd530ef616d4627428d85e6310c0198ebb051a35f254dc01f00420ea254bc07516252a36500881a94f30ca41918135075529b63cb87fc94d3305442f40a98152200a533ca0110b52886510887494a3263c39b4a218aee2c3a50bc86d0b8a21aa506c5a50059018e031800a9417097466741bf990606fa501c0131526) (ReplayFast.packedGroup 6 0x1e2c3ac82231272136c0e7867f03a606c42f181628363064457b873d0e72008c0d8818b1e52077428e8a631a6e0f3459241d3833640ac7f541cf8a6a040c3c581911272088c26784d709b6136433f81d30a3a178c011841f0dea073a0e9c4cf09b6027426b852b02c6196c0ea81cf9c3222b44468c7910dd064600f815b0bca34da0b6c1e907320cac6a08322820714d426784d709b61364081851f0bca178c0c8890d06b61d6c0b6826e8323040c2f185e50a3e14d426784d709b6136415b8191008a1e1c5ba83891b0e09fa0c8c67f0206178c2f280230a3e147426d84d915ee107c5d586f514ea06420b6c3031b0e0e22081c535020605b40e783031dc61d620e7c1030a6a073a0b6c1030a6a05b40e7c3030eb505b626d85350206058c2678af709ae19f44468303056e1d643be816d0cb6064457f81ef15ea063443785831d65064629a830303221d620b6c4cf0cfa136c0b184d715ee1ce4295809d044a007409c816d0cd6060457f8e9682db0adc44686fb1c2a2bd4113816d031b16fc45d416d90de2f1c40e4163803e074a081c53515ee1ce40b181b302da19f4081818d1b0e10a42f3822903231df474b41038cfa2bdc0d985350e7a29d4160852101361d3c4f182891306122c081418d8cfa2bdc0d985350e7a2a6c0c6874f058a148404d88fd13c50636144812f1a6d05b60b18af7099e135c486835b13c2148453a8d8904dd058e29a81630f0e1df426b84cf147e09bc0b687f91012201440686dd04961c1435586ad0572201a0b6c4d7099e09bc51f816d1176219c413818d0322073a0c6c4d7056e12ec267826f02da225c43c882700a628fc433800d029213ac2c088b311761b743cf87a70fce09ec0c6862d0d7a0a0a13dc86706f60e141c38b35099e135c26d84d915ee1cf439c842d0a56026c13d8e528573135c26d84d915ee1cf439c82c682db28fc26b8af7099e136c26c873d0e7205b443a885510e21b744f586ab0d5a0b1c439416d89ae133c57b816d057212ec02982ef10b22c8427542ef89ae133c57b816d057228fc26d84d90e7a1ce44d785831b56224c36e89eb0d561ab444882c783de319435187a5193e114437e8239140614aa15cca3f103e204c4118819102a160c125804b0d7225aa137c26f056f0adc3fc82df0fe50ade17282e9102509ee01182cb057209bc66281e90721058e29a84d9046e08a4295809b04f60a2402284cf0a6a1d643aa84d9046e14ac04d822904f60a2416584d715ee1ce40b180110336331413fc22710de200c42588ad04fe24fa0b1c1630e3e189c25885bc851334dc5c2816284f714d43ac82cb099e135c39e827b0c3e188c2578f491ae21dd4192826f9016089c1378e5d0b061ffc13fc58310323f64423427b8a6a1d5439e827b02c6189c257867e84f715dc2d98115021e046c3138325095e09be759880a846f10b4243801f04c108a629582b90eb1089e42a87f91b16204a0eacaf703d62bfa0e9c429013a14aa027c04f10e5063612582e10e6e073c13f83b082df29ac3ed881282bb09a41378bff0aa9029631c823117da23cc1714057808a14ec0e98758808b1dec022867d00ae02940ae818d04f62ce46e3816f109a2cbc40f416f845205bc3bd80a5123609ec298853b1626015c6fd418d814a05bc3bd83970ede313a0aec16f014a0bdc3bd891b0452011417782c706ca2bc43bc89d302ba0a2465189131a4a02e40ea40a582de0294022867d0cda1dec3978b97044e0bcc4aa82691b2614c429a8a5b10aa1fec436818d12f1089e113877b02de1cbc5cb80a5008a19f44378531099e1d6451c8129056a1bfa113c77b02de1cbc5cb80a504523144113886d10d61fec309881482df08dc13d82b702dd09ee052886e846f05bc052886f0ef62cea0b7c27b008a19f43bd8237014a05bc438427b846e1dec0b7827a858f1dec0b7427b846e00cc052882d0ff6210c78f82db1c9a2c42123c5d7102d08de05280450cfa22944378835100629bc05ec51710fd029605280bd04f5029602280a50ef61c3a0e5c2c305822ba400281b882bb185c1b340bd814a0bdc022877b02ba1dcc3b882470ef6011405282f702ba1dc448d84e3045219f405e8b9712962d9447a847303962c7428c809b0a36008c61184990e2a0f720e5c04500ae1dec05e8b9709c6029417b867d1b2607540ae8a95073e08dc6a28dc7158d0576364871b124e253c1ef40bd8452138c052828905ee1dec48d80450bd6150c0e5815d017202f404782ef1686008c16382370d921c6c49383de858f1dec05282f71686011433e84e314320f641ee89270e461c6c47a8d630932371c2178009037233d4787415d8396029417b84e30452011433e877b02ba1dc45b2823708e62c741288e3282bb02943bd891b09c6150c4af815d008a1c6c05282f709c61dec7fa8a4907bd08de05284e304521dec3b9877116ca0eec52941cb814a1dec48d804509c6150c1148b130cfa0bdc02b87090b622a543b987710aee08dc0e586eb1b8e0b1c58e83bd11d63fd2163c0770e6e27bc7bb4237847208dc5a180bd058d072e011808f073e2c72052c4e30396029228ac5150e7d072e0198057008a19f43bd885d114a2dbc0e58b3f172e398a0e5c77b0452011433e866d100600340e58255823e34e20e5c50710060ba4179895504d232044cb818d0395))) (q (q (ReplayFast.packedGroup 6 0xe601c800a81df13540054035806a002a012c0250015001e00380ee8143001c0504005800a03ba04ec0050139027e002809e815b21c405689288227226c60a887c8213044c08489c8871320041c488cc883b160c4d94419825e0472209c859097e215201ec03d01410e2e4d8838a87a32b7c3fc82db10550f165698aeb00150ef631087510c490e466e888b0871320042e287fe869b0f7c1a683d8870b2c0444942e39e520b8a1b6c48317ea002a0f5c02303d60b8a1b3c73b058a06145f7434d845630a2177c78b09990b1e2be89ae8577131448a42b980d2169427f426f970e133c1378a06852701ac72b428d8cfe0a2618082838a7e1d6a13fc5c7159630c4350427581260be4138827484f709ec1ae88db14ca1dc213dc7750b6e2ac213cc36d15c509d616180cd01963edc034816684df0bfc29c8c6f0b9a076e30c8a14811b076c32b808c84db0be4049826d0e7a260457b426d85f214e45b688bf085209b409e826f0e76131a136cad104d909be29c88bf08522db409e84c7120609cc13a88fa829f158c080814f057e35ba136cbff0a4629d211fc06b10ed08a670c8dc7057625d44dd88b083eb1cec51a81da83e3361433441a394861b8a0aec16f0fea203c170882a81cf13440738575078a3642075c4bd060d039e26f8007003e039a061c2f304d218241a6873f0cb23492038c021177101be136815c80cb0114032859d161a01bc03285a70b3a23742ac877f124e084c03882fd00ca16740f8407187be0f5c0978c2280df01942d3859d11ba01bc03a807101d615643bf8925124e084c1ef80c31a6a3832075c04500ca1674586407180ca16740378075008a0c0417f86df00e10196022806f00ea0194075877d0a821d644bf83010af503ae037807501d61dfc4b18e0c80e3213c42488510db62102032c07100ca1df4075418b865a0b62075c04516190196022806f00ca01c403a857b09be1dc43ba8219148233c42b980d11d761aac196899309c231d2038c06509be0114037802d00ea15643bf8a730eea258c196892711ea15cc51880d119d61cfc0388eb11c1901c60758a5700e2212a075c2f70c0e2472038c62b01d6247403840eb8c56196403882f7058901c639b8a7713990196022806f005a01d407581db00ca15643bf8a730eea258c518902b0e7e13740058e0d0e7e1374540898b1e32177c581844880cb01bc03a804500ca3d942bd4065808a01940098a731ea10196075806f005a01d4518806500161374306406581d601bc03a8a3100e200b431e8a8100ca1dd415082a50e9e05ec593406580de01c401680eb00ea28c46ea863d15023b5425d818b1f6a17042ef85e1207601920c5c06f008a00b40048075146237546ab801703461024336863d150205ac146823f15ea07d4114847d0d561dac63a8ff505960a5c0c5819d1705068e03780090812068a11fc01d15de27a20d1c06f005a01d4518863d1502002411f84750ed6157c3aa827900de01d413781a284f33ed474a85df095509be2fa8542847f01140378075161611f4114c4b7003e12244f440eb81d601143bb832d1616156416c40eb808a01bc016846f01d61b4453982190eea1df43a78e8503e301bc0e1c0751c1903ae075860f038607c20ebc42715cd03ae24886fb1f9200740ed841c80df168c26880eb03ae2d64678826f0eee11bc4f3853f008a08fc5f4822900dd08fe02281d713ce14fc0758a4d0e9a168c137877709a22d64678846f0da2085c3a88f4518be2b944e9823f200d09be0eb89e70a7e168c26880eb16b233c45268c570efe01143b5826f1e8a3d4414984430e7e002c0c28dd511c2401a137c5a309a233c45f4806f14c208a63e28fae83af03ac2d18da109a201142e385fd0ada19742d184d101d637dc25085c70ada29343be8a550bfa17c424984970efe2a6c23f85c11b4214fc60c87510e9a0344114814f15ce1cec0e681c305861ddc012832d03ae213c441880706fa20e20ebc0651096075c41a422981d6301452640eb8b4612e442e88a7008a22a4113877d09de168c02280eb0a6214fc1378b5900de168c002822880df01bc61f8fc084df089c075853f0efa168c25c84d1008a171c37c40eb8b4613bc268804509fa12846d08be901d6401c17c8a2f0ac21d6a075c5a309a213f46d080e301d203ac6f18e2f001618ec6a883eb0d56235c3368eee847f002c31d84d116b224641f8872884531344075827911ca1f1457785f11a160cea113c97300ea104c3ba853f1aa608fc29941d389ae010c267870103a507a643a81dd867e21520e9c5f513ee06c645485f5126228020b6c0771961058e0b180a8820719144098baf0fa9010e081889902da011445480a902c620d442e881d015214e43be87590596135c3be8045070600044fe832d0eea298c021884a82db040c40e80a902c620d442e81bd1159058e29c84cf09b60be420c4103815213343c588988153040c26784d70151040e26b84db09b22bdc39e84bb0a6a040c49c878b04461d640b180450cfa06c421681cf0bca008c0b68a5703a6066c00a845118aa375a0e9ca5700462bdc39e84bb0e722c0c0ea8dd6839f01143c589390a6a133c26b84db0a5632a4096871f0c4e12c439185f3130d06c626784d709b6007c2f184af013a14ac313861f092a0f440af85bd08f61caa0b1c1030a6a) (ReplayFast.packedGroup 6 0x18f43d085271cb6223402381d7113214bc175422b817230042138d9500962b74355875f003a06d411582bf073e1994127872705ba1ce416287b50f210e7e7248adc85bb10a4332824f05ba1c9c39c861b0a4d0afe05c83a1036a109c6ca8add0a460b1416581d7073e22620ebcadd0e8e22ac0a7c275109637e440e40b980962b743af804d0172049433440b9829e1aac56e804b13c62bdc0eb82bf07762264294852d11c602e442e875f0cb2256c24487250f2209d4298881d17aa21ba0a7cadd0096278c57b81d711c61d7c0268125029d0afe4f18099057e18ec33543bb91c614b429485e31c8208ac01143b78bc6179401141d795ba1d7c0eb8899009a0e7e4888b7c83af2b7402580b913c62bdc355867b115609d433e881d03ae198c3348df91b2a02645a5884b036a14a46ac87510e4d0bb603b8093138e200a05cc04b13c62b743af80b901320bb40eb40b98096278c57b8add0d561d7c29680b917b612240268749115619f43c4872481732b74025875f01721cec33182ed809a049633e8b7c81731d7c161804d05ee2df2025c04b15ba02e413a881d0cfa1bc46c288991bf2212c13883a320323f1c2be888d098e03a46f1833a80972b7405c8275103a3614303804b10ba0d0c092808f0a820be40ac80cc8097012c56e412590de200c092884b00ea2af2175cbd910dd0b766c28d0700450a4e03a84d119dd06be0d780730c0e1eb440e886f024a200a0d7c1af106a1b7c13ac2f3006106be2838045055209d440186df04de06ba13ac045106a21fc0268b4e83972b743c4867d0d5606546c282eb0e4a1c9c010848707820f2c01f8668832b1d7c56e883510fe0204026867d122e20741cd819505262c9a0cac83515ba19f4185863b0c02155206bc0d710060c0400740d7817a21bc56e867d122e035c6dc819481af2b740e1829c817b2b7405e804b8cfa012a05ec1cb01ae2b740938835100622943c488a7017a069c12ac66d146d073e2d58a54839721bc016888d0b060a7406b8803114a225443f8a0f032b1e5c40e400f81ae029c0ca81cb0a8221bc6dc8add0e02070c00741cb8f7e2b7206bc0d71079003e007888c81af035c3af82f9032a21bc016888d0b06073c3b28e2912aa176c0e541cf85f2035c2ac8adc81af150429c853f01ad065656e83b7114a371c29f87c905061e1c3c4866d1bc2384c4ba819510fe1b7c13a884a838700b402d81c28097012c5ad8375100621bc56e8073103a21fc092884b00ea1074446404b95ba1e3435582ed039e10a4175804b05ba146c12a87551155095656e86ab0f1a073c21482eb05da012c16e824f04a90b76213852715e614dc455880305ba30046ca82c90cc21cfa025c15b15ba1e34380875f099e144c26b852110de189c311888d096215dc2de810f027e0e7c41a804b001d073e3558add05da073c05c425581220952176c78d0bc6179417542dd85ba20d2175cd85004609443934255906a0b74401424f884e10a404d824f0131012e43788a70d6a223414e85830096099456440ed914e1ad446a404d809a02e633d88aa809b0954175804d059638643c484cd017209bc7f2803101af00b43ae40b98f1213340188e4b167e2d0406b80ed144e0bb405c8eba85db09a41b3873e81db09a46e180ec84ab0bac1658e19103a0b9c4558789168a01341758e19103a0b9c455878905961f24266802d04a90bae02682cb1c32217417582d505be22ac41a881d006222942ed8195005a0a740e58a071fca21fc58989b0839722946e38e190f0e378405d8cfa832b01ac29f8b410c6e1e1c43b404d90060ba442e860f106a200c172881d05da22ac1658e190d560e74026801506c2312c0ca404d90060bb44558e1905ca183c41a8789123a0b2c5a288a5103a1aac1ce894100ee0bec72582690c1a1824651894b069e320429881cb009a21fa1cec39d073e008c3c48b451c9609a40ca845713a62d1c6f88c81077612b427b84f91c1211f222bc269032e328c0bf89130a2a027a0cac789006209a400a836104a637c44e8819513ba2fbc0938290809b106c02684570a1d183e16d88028c1b049c17d8ca31901182640182ed05b622ac41a82fb1946274a099c60902660012304ce9f0266001a220c5410881181e29d890e86db18e41b643758a7624da149c19d1961085617982690a7e2d0403582930cee032c10a8637142a023c00b83cf02ce1df41ba45f385e609a40d985f28c0b09a4304873f0c760a8a2f9c2c11226179e09c809e8b9f17b415145cd8a7626dc2678c5713860ddc2dfc4710a3916ce29f8caa8b6313fc76484fc8b4f312454045a598921cfa2cec5410f162cb22c7c099025105b651c816d025115ee29f8cb68ac72bbc52f81ca8567103c2948077056515663c4875885631ccc32582b0801f003c5ec45438c7618f473f45338cae31fa28fc13b1af5147625a84870bc628a2126c5ab1a4e180c302824c8a33038439f44ef987a207a270c4d70f390e2e283838a89bf1d0400d44c98012132226dcc4911dd073e0e78cf889ab1cf439444c789ae163a185c0e5061512ae57b8e80894338c471742b989a20ae2241c4d90b9d11fe4fc806488df1374462444989a2310a20fc271156d07960f28e3081df2cdc03240e189a603ba005c0e100150396072800a81330264005405f80be002a01bc0370015)) (q (ReplayFast.packedGroup 6 0x178c22a422d8efa14d455385ad018218a42df8c56832b0bbc7f1821d0cfe09b42fa80430a6a023411682370eb20654048883510ba0b5411e8e19171508f67388d7b0e7e109c335825b152108de10e867f04da20d429a85f50086087433f808d1d2e0b2c13685351ce22fcc39f842704b6149429485dd0bca26b405b8d7b1e52306c33586ab0ace06745e989bf093a2162116c82710ce20fc73884270d6e14a210ec5350bea010c49c835b186a3f8c4b28e19045a120c0e0c6391ce106f608b83268207204c40f880f05aa040a0cac6110a4d059e11c8e6a82c7091c407415b81822612092c73f0fde24f401c8d6b18cd03b60ad83d907ba0d8412b40d78a6a088a05ec63904e228bc60d80e118ca07bc4ed8d87004636bc53a40bb921a259c80340ab906a4064725866d0cfa3b4204dc04d118d024e2f28cdc80b311dc120404d8096013406b88aa809b012c2ed8e13017a21fc02581670176024c0b1804d16da016445f404d814e21740b380bb103a0d0c05e887f012606540258dc7024a2b7440182e1009a22643c381ff080e103409481a7037a01dc04d866d0bc6008c00681c1043a08dc07985af01da29540a18047015508de6558f3114a907fe00984b108ee0dda0decaaf07d608da026c16701762074026888d014e0b1c42e4167809a223405e887f014e217429885390a6a200c44c8ce9181d024e05e887f014e2b7405d8163037a2db417c8093019a032c098811102ce1e1c3ac41bd81762074026888d017a21fc053885d009628e45e3886e8177013444680bd10fe029c42e8add12aa1e1c44c80bb0b8a15f4058404d8d562b7405e887f009600b4026890d02db0104755404d82da02f443f804b005a029c42e875f113201340de82ed025106f63af80a7017a21fc025802d0a6205b4026889909ae217462b85010aee011c4d7881d18da1a1c401416d814e1d7c6ee8835032a02f443f804b005a14c426b8dc7009a06a41598596817b065402585db1bce229a053c19500962b7433d88ab0f1202f40de80a7103a05b4298853b0a7e21fc44c841b1bf2212c0ff883505ee0e5c4a58511163907fe0ca867b115606f40b6853110fe14fc28b880282db029c40e875f0cf622ac0de8add0f120654025891b009a20d40d481ff10fe13340b641ff8cf622ac56e8789123620d40ca804b1b8e175a0e1c789168209ba053cadd0cf622ac0de81d710fe02f40ca86ab1362029c2628803111a15ec29f80411179029e0ca8add0cf622ac0de81d710fe106c05e80a703862c1c41a41d78a6228ea0e1c67b11560bf40de80bd15ba1e240ca86ab12aa0e7413482c30a6201dc240887e837b19ec45581bd10de0bf4025802d111a12fc2c18dc7139d06f640e867b1156012c016888d10de371c25f85830eca1cdc1408bd8817b19ec455804b037a00b444685c5017906f633d88ab037a02f605e8898837b19ec4558add0f12012c35585c50b92223443f84cd034e14c402081af947628e20cac04b1149035e339874280972b7433d88ab0cfa075c0de885d0f12012c4018b5b0396070a025c67b115606f442e80d715ba19ec4558607009606bc6c2867d122e1e2436f81a7109621fc6dd819483af22340de885d03ae200c33d88ab15ba1e2433e804b106a07fc30381a711322e0443f41ff8cf6035c45541d78cf622ac56e81bd10ba1e240e580d6837b012c41a81bd15ba19ec05988aa835f2b7433d88ab0cfa075c0d7878711321e2442e804b106a07fc401829510fe14c43ad80b3060508d66f98e1683ff19ec45581d715ba06bc025878910ba20d433e828305fe06f60de881c83af19ec4558add035e1e1c44c878910de016c74c41af8ebe2b7433d88ab0cfa1aac392849b03ae212c0ff81af0396070c4ef8add0cf622ac33e897d103a2d141808dd2839714fc4ab41af95ba19ec45581af100619ec455804b15ba09f40e5822b86062d120e5c89915ba19ec455867d009633444468075034e2d1443f8dbb039507fe33d88ab03ae212c56e860700e621bc03a881d111a07fc1b9880283ff19ec45587ad15b9075e56e867b1156012c41a838d03ae22640ff87ad100507fe33d88ab15ba01cc40e867d009620d4554890d10fd075e56e867b115637e40d7c0b31039053e07488c880971d7c0268b7d00962b7433e901880971d7c026804b16f9049635988a68173124c246856c80971d7c026885d00962b7435582750cfa207405c884b06fe1b7c3c38727047a2f0205cc12515ba19f402580b910fe053c31d8ae707e628ba0a7c67d0856278c33481af036a212c01183a30615049656e8275103a19f442e80b910fe012c355812513c62b9c0d7884b029e223416388990f0e304a0a7cadd04ea207403a8df316f21f12092cadd04ea19f405c887f081e1094249848d046a1e1c6dd86df1546212c44684c70aea378c6f940b98172109c6ca814f024a026c164865f0cc229d457b82c3003a10a40258add03ae09b413a82f715e6200c40e885d113207fc6fc814d0ea2212c6528527111a17044ac41d79b2a026c16182cb16f904960a780b9084e365456e8ba105920b0412782cb0249053e1cf80b918021d7c214822b00460e8c0258add03ae06cc0268af7057e22640ff814f0f210afe04d8af316f9075e05c84290456008c09a83a3027a026c2138d9500960b1433282cb0e72) (q (ReplayFast.packedGroup 6 0x1cc4399838b0ffa0b6c156807d05620e4c03c84148a23226442e887f052a200a287c2950fe5142600c884a8a0b2dac33788ae89cb3dd440144e18ba2153a26fc81710ae26bc44444d9903a21744d788ac89af01343b044cb98ca11b41f944c3858a179c16041ff89fa07fc203449d92260bec59f85e6893719fc3ab448d8d52123c562448398920a7a240c1330a510d961b28b3311460f7e1ef821316650996132901088ff0bcc39e8739024a0a445f7446590d215e443e40a595360ea411c80a488ab007400f82ef14f10f961b28772867334544ce43378e72199a186c2711a990b9e13483651bdd0ade29f823f04de1dfc4aa42218f122d12100c427045106961868132831f18e4213866b0a4a147c2944171856e224a03fc44f18b9006e03f82210bea063c65d820106721d94232817104be137c1738e03050a0cdc623801b09ca0692110c019115506962a683e4803732ec00c825f0e6e006c3448eac831f0ce4523801916fd05c6380800081f726344374019800203ec42e807f02e2181c3c3853b0672097c0938b3b1506242c1428047034a22340c7883514ee0e3400c8eac831f132c4524019824e1e1c59d8a83050a00a407b818f1766000c2c387d10ece1acc00c8221055905c60b88bbd10dd05c6437847f08aa00b413e81710cfa3b320b8c33904be2d6c0b8447f81f6217222bc3010a821d6222ac88d177e21ba0fdc75b167a13fa07dc4550e0226bc1bf8e0301f6231c232825f03f61e9c3f386bb0d0a013222ac37f04fa0c145ae8ea28857005400885bc885338c42508a710ae510767d0877081bf38c408d811701be113c70b440d8b3203a42f089a887f7017c28043f38012190419e43dd9c6237cc2b98f9d039d082e08f820a82a32f6c0a843c99126171444f437d9012218c41d837d11090f16718873e8777134c27f84fd00d2232c6a8439f816e04a2049cbe501262f620d7c531147a06ba02ec4cf0a622abc294813b00b90e7602f84fe85eb28bc1388aeb01c207bc19e87a505e9049617982690be604921c7c13500090dce13583c503de23644e443498f161b7a19ec6a30d4e124422842f595260bbe6c3832285db3bcc44d41658efe0bf41b283d707be04bc1e4816485d721f4419888b04ae206a170c2f905050b7639d863d0c760a8c3f142c7881e138215fc861113a130c4034059899e14c452a80590a010af62f980e104990ade5528884856b18ec31e82a285670e5c50c4205899e09320adc53b0efa1d642d68abf040a015c282815b1aa50a0632b8e7084af13144ff424f8a7626da11fc2ff0a7e18dc11f424d8c0a3aea123c271192213445178bf5037e37cc20f85730f8a008c2a58a32846f1df43fb42298a6a136467c85290bca382a10ec88d115233544ae4093808e024a037c63915023124037844f084e0f1c4d04093865a024a0e7c1cf12e215bc2b9848f0045073e07488e6832b1cf427e418d932608a20b3cbe91581040e000884a81a7371403a409384d217da046c57d0691020e40f88230ce2040a01bc4cf001e14d4041808d006e180c2d585af120e2abc06983e30a0100de62b809307d61b840078083080e004c6618e7f0252133c5798b99011a00dc40e878b056e241c2678af318ae0fac370804702ce0c0c19e86571fc6133c73841678f161df45d082c906f60e840c682f51095024e00780830dc2315c046877d0f16133c29a8cf90a52076c2f185e50026045c0118ab50482024c3ad82b50e7d024e5f48047056e19fc5f68f290dea2f5c19388ad02ce212a046c4cf001e14d40498cf90a5217940ca808d156a073a0cac4cf012633e42f285e3004614d40d38083001e035c33f81950b5616bc2d681db0a0209045f686f51d2d076e6558cc309550656007853518ae1b8468686291b4e1472049c5350eb20b2c0d38083099e003c0ed8047032a035c049867f1a1a10a4213865f1a6e008c6ca852305920dec1d0884b043a2e5462b421d8b5a059c0c641db899e14d42844195834e020c267800f032a0fac4b486571ce23f8a0cac0470a6a1d641658083099e003c51c84fd15aa10a421385ad19860c0c73f8191120e008c126884b1016059e17a881c8107133c00785350106069c2e689550b5619fc04680bb8cae0652046c4cf0a6a33e429485e500bb2ad4705805c810714d4267800f010633e429485e30bca180c01186e1156a0bcc13489670cfe06d4765854302ce19aa041c77d0a6a26dc007808d12ce020c0ed85770b56087405d822d98c2078205dc5350175087642582bd1c9d076e62b89690dc1020e29a808d099e120c62481db01061b820edc5350906312426785ab080e020c280408d8a6a133c007808d1b1e14040ed86050cfd076e29a84cf138634b400f85330cfe133c0cac4270b490236267800f07c60fac2d58471189202342f185330e7d023629a84cf138626dc4838d1911a5003e29a808d12fe0bfc00784cf03b631ba007c08d0a6a25fc3be88ad043a09b4046819505de01d413582ff10de22342c1876117ca1aac007832d18360a7c65a8a78832b065410ec08d0cfe25da0cac08d0a6a25fc177885d04da065416a8834832b09b4425877d1152388c4568b091069023629a85f5008608740ca877d0eb22974046822d046e207411ec38f109508de3be853513ae11fc7ac87f71ce2109c2928b1b07f6) (ReplayFast.packedGroup 6 0x1e603c877d065e01944aa8535131e0ebc437877d12aa14d443f877d0abe19b44aa853504d20bcc1978065111a01145c6823d154a19fc2f987ef008e13b421980ff9c461c1a03cc77d065e019442583af047a01e43ac8535106a098c401840310fd01e63be832f008a2e34425837f047a0b2c03c8839105a1fd433c824b001a05244f586b10d5e1e9c3cd8707076a1f34647849f0286064c0cf88c280f30b2c3be832f00ca22340228b8d10960dfc11e8263055a27544c9880300f2229c3d7824917ee21bc1d784bf0e6e388c0bb80ff119d089e02288a8834b02a4456884b008a00020c8cc15111905be29a8b54815322b405489d90d5608dc0228b8d00f627ac28a40a9808a264a03dc8ad0efa01ec054885d01af089c1aa81a4815300cc41a87dd13b200cc11e877d008a02a4165816f0eb20d5466d861707bd02a6019881d02b621bc3be823d01ae02a443f40d790ba200c66d8577136502a60228033047a1df41ad8535015219fc3ac8303143206441bd83991732097a03dc8ad047a1df4022884b10ba03bc44682e700f614d406b80a90eb2295c165881d100620d401b838d10de0a7402982af00ee01e4276852707fe10042e084eb1766282a12fc535143e14a203dc8ad10962174173823d00f62074401887f05a220d203dc84b10ba049c45682e701de223419a823d103a200c28a887f023e229c437825f00a60b944f7807b050e1f0471a863317661abc21d42e781de223411e877d008a093c4db8a0f05fa263c43f8441110e0b9c1b288a4888308f441a880310fe047c4f6436586ca17cc30b89910a8910ee2c08401094a10ec233423d8efa15043ac8301008a110433688a91fca2974711881d047a08dc4ec88a70d563bf22acc6d712f62e32275c58509d603dc2a841af881a06ba26dcab303ce37cc352841f089a008a09dc4cf145214a409d84da8a9b00ec562454b88a21a92117c22f104906e60bd81b889b7027470584da881701d43738c8287b33124205892b11720f622a3c10d0265150e0268c8c8a6f00b42688716839f09ac03a80d309a2158415a82dd0ea6140203fc4d10b462ec407183e100fe073a211c42314f514ce2db83fb01e316d453285a31aa603c447c452f8e7213fa295c2f30f0e01cc2598fe51901069617b8945072e06946c042a184d60a8414f8cb50dda11547b4810b000a001c5674523842a09ba290c271006618e405e85190d8e06cc0f78ca6843b087472c412998ae04a452a451f899e14c462b8ad50b75143e4d08c5c89cf289c2f641c59166226c40281c510bd130e2e085711625100e0408c85080504a65278128896714ec3c3895484e709cc26144439b2a02645f7442985462794687440d88ee0f8e1f1805c87af09ac0f7851882cb1dfc59d816487ab2b842f743d3899e139a0b0c01502c105960b28963042629921c0c2a309fd060e0d389350efe0c0a080c0210e7e060c080430b8ffa25bc42b429b911a0a6c41a42d385a6204a0abc1571d5d0b5e73c8f8885a7203c287881683e7200443e8833010229f20abc0e1099e06cc19b414f9d722ea457e84b2829719d444040e98cf2227a06fc069023903166f98428812f09c40a5802280d7134400e80e9081a037c0048097029e0314135833b027a04e41d189a91e7e1e842bb85a30b42185427b806b0a56135c16b40c5829e037c00480e909a203142d180650bfa26a42148443128607cc6a986cb0eed03160a780df001203a426880c5040e10a427e40c581be00240a780e9003a0b4c06281571aca025c20684d10a7e0b5c18580e70bf90c2e0a780df003e13442ad8a4b0a0607cc0088caa85a703a40a789a9040f15dc26b88ac82af134475087a1155d0316062814f81be13441c0844f0c7e17f46a181e71cea086457040c581be0024074801d018a09c40a5c3a30675031604b80c481cf15dc26b40c591560b4c3a3409781be002420680e9003a13441cd814f02960cec39d809704e226a479f87a10b4616841a889bd041a081c0628157025a039c29683d307ae151c3c4874d06150f4e16583d316fa1d4c5d4830b8aaa0632062c39b029e03a404b89a90b4226f479f82070296007c268857514960d4406f8009027e1f5c1ea82cb017e039c3a88b7c817f02fc05b8500812f052c1cd814f01be002407484d10262025c2fe84290886140c27e81f306a626f40088207195603141ea409781be00240a58d6502620e6c074801d06761cec20685a31a8616841a889bd041a081c3eb818302620f5416585e9003a025c5be8ebf0f1223da04bc01f012e0c2c3c4818d9132063443f430b8f1e1a04328414b8736037c07484d1089e17f46138d4303ce26f206fc0e901be26a42d18f3f18ba07641cd830b03ce1154196814a81bf0c2c62e84d1027a04ec70280df0bf90c2e2688c5d003e23c409e80e906563c4c18540df81d20c940ec84471c2a037c00b41f3801200742688d4303e617f42818ae10886354c08b835306f1073e26881ce852b217414a88988a3b14fc400857d098a172c555808d16e62c5a28dcb13131e146c4548e930f8e26244d8888e8a372c4c43e887b10d215e45b44517902e131440c42b1947e2d7c36e82b088431fec21088688a2b22a402288ac8a271b743f44415914a217466b881c82c718b40b143939102223c3ec8804856306a43278a870ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x26ec44c415f8c8614620acc341050905463208cb2828718bc32487950e06129c3cf413784f61da44b681e714c904b61a7826b183d03c62db80f0824b2a1470a8137021a0012090cb15024103ee13882ef0a8e0caa076c397125a2ff409988c881d709dc7cc40db8bd604fa061c6a70d4639142488cde815303841c040a580d62fe462e8df306561f147ab407f84f6168c03f8c5d07b9026e0d7812881271354049407f8b4601fc3b58bf88127113c31c8c8316a62bec1f582e30045023e13488de80f7097406d407382ce13fc039850080f3008c2f78527156a089427f850109e625c2039c4770b76043c474404384e201ac2688bf31a8a091c5758a0d09b6350a00cc01910b9009e0f78a8515260fca00cc8a50136009429d827d0ebe009c3c387550eb2010c0398019109609c457580790e72038417a81ef15661c2438c848d0b5e04241de407984e22bac0398787167e14ec51781ff0b5616bc69382411566079c2808be906560ca41d182111a8a078a021c02504fa1d7c41a80430aee1362021c53b0085009e012853b006e01e441a80430b32009a03cc025013600dc43f819100e71664755834709a2091c764402790fe2234262802680a70e1c1d940438f72009c02384bb09fd0096000886e801f17cc23f80c2800302a40008053001e00942a082ff0eb6010c31c867e808701340548001004a3af4271885d191a212c03a80fb09ad0096007862b00a602a42fa84e3004a18e45c68043111a01d442580731152265c07588a680e702a40078025008622342718075109618e400089b7011d010e00780250c720562012c4e3005a223403d84e3005a22342c1805300022f9426b8025065a0bf41d6899303c201ca012c4e3005a223425f80010b063a2c007c0a90002003c74d8a0f1d7a014c27188a910fe200c25e8079005a01d41e3804310962e34453868b106a05442f9846f004a0c1c31a86330f2a164a03cc0010152283c43f8ebd0ebe223460a88a5111a2d9c10580470be63662021c78b005a01d44db8ebd05fa01e4021834d02be182c1ec8c871cd101e61b08d6106c639942238a310e7e050c4f4801d1c1e03b2021c2a7053e01e4624400f8002138c021800f111a00b403a884b00de023e0268c8d10b9003e2c1800100a602a4021800f17ca135c1d6832d03c1010e049885d011e024c00080a909c600b403a884b0a860bcc04e81250a82010a04ec269014a0f140d982fa8127024c04e812d106a138c03a884b197a2172096c88d0b06000417f83ad09c62f9419682a0813b0274446887f106a30440408802813b20d442e84e300ea212c1318803190a21fa049c0531151023e446807b81260002039c4bf070a06940f588810a2620ba029c0a900021e1c7f2807300f61ce4029853512aa04b4047809d003e179463f8cf8825b1ce429485270bc631fa047c001015201cc3c380530a6a2554096807b0e76138c016888d1fca1d7c0bf808f003a2ad422982a4811f14d43c3808f095e05f20bfc7870a6a25547f2822500e606ec3ac890d0e7600b414b8cb5032e0ca4008820f08560e941bb8713095e08ec0becc7f004608a4681405380f61cec05480010f0e3f9403984e302fa014c179829106cd05f6054807302fe1904295883c82b3013463c412d80f618ac00084e3015201cc016888d0b060bf425f89ce80f7138c00080a900e600b43c38fe500f604b417e8a0f04161e1c7f280730a5609a40be412d80f602a400087871fca01cc271812d0a6a0564295826905e605f60dc8913093a0a420acc0a90a6a014a096c0a909c60004039802d111a1e1c4aa812d0962014c63c8001015201cc271802d111a160c3c38fe5009a08b41d6412d80f6000405480730f0e2554271802d1fca082c047c08f003e1794313812d02fa3ad2047c0230bc6098203dc001015201cc271802d111a160c00e807b1a8a135a03dc4e3000202a4039802d111a1e1c03d82fd1476094404784790e55023e30e84b11d1101ee2718001015201cc016888d0b061e1c7f2807b0a6a25540478af709c600b44468583000228ac1d6408f803a0084004809d085a14a40ea84d680f7007401080a900021e1c7f284e300a609a4179903b013e0a42029c0a9000201cc3c384e3005a3f94105404382b2023c06640018ebe010c02981f909c6000403a8fe2800322342c18043000202a42fa881d03261e2c48d88031366265a029c88d100620740298b66808702a40008b3f0f0e1504111819f1fc50006054807b0f16115c10180a900f6138c2fa881d0002212c03a888d0416160c02189390cfe08040e084d6840707e44468583097e1c0463c8be50406207426b86850696311c23184e883f3138c054807b0f1600b403a890f0cfa212c29a81f9009a1c320fcc6390dd207e41b886c3043e33cc47f407b903a138c03d8192846f1e1c5ba41eb8ba20e2a0d2ca6910ad067e2718075032722342c18fc6820b0e3c19440f9853621fa07bcb6316620412014c02901ee0362054c0f9111a02a444c40f989c601d4425802d11321d7c2c5801909ae207431c805b115228042e08dd90816169a054c58b09ae1a143b28761040612fc2e2854f0aa2117c07c8a01188d01ee03a850880f3319c0088b4880af22b43be823d00f602a40d2851500ae01e440e414984860ec20a1ce310c72177c2f0856503d5) (ReplayFast.packedGroup 6 0x1ac00481290be1010e2688bf300fe22b42bb8d431eda27cc0c3400984e2051c00484d100e62bac123836d17ea168c2cc85a11a86010c6f98f7303ce1e4c42e889903b20ca45a0837b065a31844018ac3103901ce004814704e2019403982f305ee0be404c8167016207646a18f848163002403288ad04e2051c268873f00e60bdc17c82f30132059c02c80e318320b240c28df301ce069204cc07305e6002403288ad05f20bdc138814709a21cfc03583a1004602640718be901ce13fc0d28b530ea21d4c20381cd002a11c475c8e968133019404c88ac80e709c4004814709a21cfc0398531126a24cc2b08c570a022b546a180b107ea195c63f8493088619fc5e18721198502c60a3800900d62e6c55783a10b5101ce0048065115a09c40a384d10e7e01ac218863d0c7637cc03983a10046026607387c480e709c4765833a80a3046c1bc4027a046009a004c88d028e09c403988ad0066002428c80510a4218ec04c887f0162030c608807701ae2fa4075877706520c941068bb481d701cc456814700a202c400482710a3218ec02282b30186015c0c540d7828e09c428c80e10a5e140c70b843d039a1d443bb83130585030e070853f073902c603988ad028e026443f8057113229940fb8577111a0c1404b409980e622b40a3827100121464028863b0a42038402b85310132241c2948d6517f5025e2e284c50a9e154460885fb0bf203d4595845b178901460a380510a6201cc4568057001209c404b827b0ea214fc58982b3008a2fbc03b8104812f051c1388519006601143218097034a0d7c7e0405180e622b402b8009028e03841598033008a09c40cc867f05c202c4575805114ca13fc031818b176102c60a382710a320384019864307de28e404b84fc80a30d7436381e704360b5c12c40098162051c1388073115a03c4004804500ae223402885210c7a378c26788a9008a264c0bf8b1910fe055c3a78b77058902f606b902b1542066a028c073115a0acc42e80b100e622b405e80c300a1035e32080ea817b051c13880f100661ddc05e86c70c82066c07540c384e20d7c1898133059101460588073115a00cc0288641139240ac075405180e622b4019804504e202f4196835f00a20cac1bd881d05be27f44544051828e09c40c4805101ad02f66e3814704e203c4022877714e606ba058c073115a0acc0228057111a051c138819d036606140c0873f097610dc05880bd01861aac46d89c901a2155c21c86a90dae3a3428a40bd9b9202c628a866f114901ce03980bd111a22642be82f7128a0e5c0a3827109ae2bac3b2832d150a3a7c6c04073817a1d7c446814700e624c442e88990f2615f45a080b080e702f4039804d111a0256547889880e703b405e875f028e09c457580fb03d60bd4320814f152601cc2e384710b1e17ac217809506460c940f68e9f02e902561d183a103c101ce0a7814701f61d7c0f582f50c821ce41388aeb01da02f404a83fb09fa01cc51c847308da0e8c1d085eb085e078204ac75f017a03ec0a78a93028e07ac17a86410e7209c457580ed0a6214fc2f5842f012a140c5f48167083e0ca41d180230d3e1a6c0ea4095828e14fc298801504e22bac239846d012a08043a987511d7108061388bee812b306404a841f03c33514739414f828e03ec3af81eb05ea190439c827115d602f4076888d040237641018ad7029e14fc10585030aee16ec0878e1700ee30440f0887c8417051c1388aeb1d8d053e0a38ad704e22bac3a987511752053c108816103ce0ca401a85028407051c1388aeb080d08060a3827115d603b405e875f0b1e147a0f5c0fb017a223435581fe81f7051c17981eb01f61b04630895283d703b480a41d5895a126207dc14704e21cfc1eb87a51b0e03ec4a04193911a08042be875f0f262d040c982bf1169064e3af888d147e08042be87931682248c2078193099e14c40ea81eb0a51064e51f89230bd61a0c7e881928403227c42d889d1fa2226a0f5c0771ba6204c37287f283c3302c59140e981d235cc42d40ed817a22340a380ed05ee0c340d980e103d503b644680bd03c203b40ffca8f0ec6206c1a1885a83d707ac44c81f98afa135a0f5c27111bd03b605e875f028e0bcc13a80ed0f262d0449982bc820b22344a38c1110fa215c4b78884817b1d7c0a382710a76049c0f5860710ba078445481f905e60b743d989eb0dae2e3405e83d70a32176446c810483f321740f08b8a83d7051c0938019111a207425988a5006e305443f41e38c0e00da0f0c1470d5602f40264147828e009601288ac83ab087445641bb972222620dcc88510fa1194500415f8c7e1a5c0058328828f1d7c02b804500ea223444c81b10af221ba029c14700a5035e6e380d70efe1d7c02b8045012e09c401981a502be06bc196818106220b0417c82d8835f01145c6806504e21d7c02b87770d5604140e8868f0a0a22d2082c1050645069600484d30a320fbc0cfc4fd0b66140a04bc0650ebe015c589804501ae17ac37b82710aee1db42da80f10a32190c1fa83f9033e25c44328096833f22340688551032f131443f40d780ca09c406b819714ca16dc078835d0a321dcc321820d06521154003419780ca1d7c02b8045132617ac44687710d5605fc022854902e2064e2078dcb155e22120bec99302fa22a20bfcb8d02fb)) (q (ReplayFast.packedGroup 6 0x11b435040979aba101456588c1002e1e24612871b0ea902366ae853b1a4e0dd43c5817909fa13fc6558acb11821c6c612406380761b3c028807f03da03840048aeb0a3218e434f808d064a025c06180bd015213f427f824108e239fc094842f00c62a4c05880d70bd61e2c6d3406380761b3c28c86390012025c57580c300a202f4094842f01c213fc73f806309fa0904238808d0d3e01fc0f6815b1aba17ac0b580d7893204fc01140bd80761b3c57580970186023402880090a3218e434f862b00fe223441a85310a7602f402280331aba130c5af808304ba1cdc0f984c5061502f629d8531115a376401d86cf00a201fc446800915d6025c061808d01c220d406b8e170b9e2b041d780bd10fe039e29d80810a3a1fca05ec53b0a6202f206bc53b0a6200ec367805100fe01dc05ecdd9111a289443f40b1879a0f3c3ac4097807601440f38a65115a023455c8324811b014401d86cf0a3218e434f80e115d601fc0f681e7001600d407280170046038c04b8d2708e6023204bc03b0d9e146431c80e115d600d402881e70016005c07181ed01ca008c34f807f0a5e140c29d8471011b10bc2f5849880ff07b40f3806b1abe350c011848f0f8a3c341908c9080a300ec367805100da1cec7b78c5c80db2bac6f9832a80a300ec367805100da01e65758035065501b6036805100761b3c070873b04d6317435483ed09fa14fc6558be9037901b6028803b0aee30cc03f801700da08644658ab306460c9c45685bb0e7609ac0998be90d520ce40bc892f00f101b6367896d0d4631846a983530e7618fc01a8ac080a301b4028807f88f611b43524051807601b461986cf01c201446ae83530b760c8c4b6853b18ba2acc565850080db00ec36780e10119014601d86cf01c2005c0288e711a66077c56585030a0214ec2dd40518076005c57686cf01c21cec31c85c3011a010e04c85ba80770024021831d063e04d4575805101c237cc01a800b00da2f24046807f119616d401d854a80ff0024036803b00fd02362b4850280ff01b40048043063e0c74575805101c237cc01a800b026a2f244568519062601fc35286ab1a76005c10b82a5142501fe228874b08da140a036c043063a014428c862b15d637cc44680350626002441a8e6900b201fa028c043063a2bac18f8bf30c8213441c78013067a01446ae808d00da1762046cbf3099e01442688043071e0c7450e810f0212223425d864115d60c7c0688901091a10e424280b100e72c4c2ab405180860c7c5f984d1063a2bac320813500122f242a6404386f6002441a804300e601445f9864103de272402f808d07e631940a88e110f4a11a436b8bab004628740978a93016201144548097017a067406b825d059e0ab206bc33f1025025e0048bad033a02f2046c0511392236c48f405f83de0dbc265405180e6010c00480e101ae0144575863f0636017c29883a717921aa41f683f10896315c56a8501155e14a40ed85ef0c063b0202fc05115d60c6c187863f01ae03840398043111a0dec02f815b04f62c4c04680970aee1da43538439032e153a04bc0091762037c122408d825e167c29f816880bf0144575831b0c7e035c07080730086223400488ad011a1aa43538bc90d5601b400f812f027a017c3b0857709fa101425a80b103fd0236456805115d6035c0398043111a0fb402f81950aee01e621c888d1ba6205c28b84e080bf002445683050a7614fc6ec81f30afa0b4c591808d012d014606b80e100e6010c62e8e7100be1a7c194807900a20cb40708e710c56002441a815b04f6354c3b6846b0186140c0ae82eb008e3264169407998ba0384738805f0d3e0ca4028827b1aa61db42358c5680bf039c0708e7118ba035c004803b00a2377c532805f004604e4695806311962ec418886a480bf08c44b888db0d49014606b80090076038473886390c5631740398043115a0264028805f0a620e9c03c405f911a0bac2be8dd305a5014662e80e10012017c0618e1702c204e40288a888133026445640e781c239c431c862b18ba035c039804300121a6c5e48329074e04e46958e45065a017c02288ad01ce14ec11b40e781d6223206bc0e100e6010c44680091aba22b40738e7101ae18ac19683bf07721d64499853b01d7248417540e79aba22b450e8043111a2bac31f844b06361aa43538bab09161aac54788990a761e2c1e140d7801220d40218d5d07362874070807318ba39c4194862b03ce1a5c34f80d71c2e039c0758059014503ae29f8179080e2b5a073c0e101c6028c29f8ad90185038e298878081af22340318e7f002e035c244849301c6349c27b84ab0bd5038e23e84f9095630e42f540d7920e01fe40e825710fd01ce1358aeb00e60d3c73489c90072173a039c043111a00cc456800900e61ce425d80e1099e0f5c4e4832d18c20d641b98bab179204bc03f84cb18ca10e423480b11bb22b6c2a740b18a76188203fc961115901ce1358aeb00122fcc51585cf1c2e04e40398bc900fe079c1888c1e80ff1bb43528d3b18c101ce34f86ed18c211b4235850280870024268806b17e601cc1d5804304621bb46308447184d01ce2688a1d202e11342d08d430aea0d4c0f38bab06521cec7dc404389a22fcc03f88ad00d6002401d83ab1792010c4d48573089e39c4061863900e6026600c881c80e7) (ReplayFast.packedGroup 6 0x144072853b1626002431c8d45106a0ac41c94007802600ec575863f0642001c35383ed002e30cc5f3401780262bac190863f000e1a9c1f6843917e601fc13580d1002e067c446802b0aee2c4c2a9401780262bac190863f000e1a9c1f6826b0a76140402380611955001e01d801315d60c840038c3311961aac516400795d609ac00980070a0613f408585b2800f1aac0098aeb062e09ac5f9802b00a200ec202804311962acc00b821300c613fc0238cab00d2017414481791d7e04ac036800680bb01743c9406995d609ac65580510eb21d5459d80c10cfe1bcc37a84b5004618a4035806880c72bac1358013062e2fcc0158051007614ec29f8a7f00c60f6c034806b00db2dc40df4069915a07fc44640638ea23c2a021c0510d26004c190826b005600ec004801107c2018c06e853b0a7e351436a8d5d007b03e40f9401380a200ec004808d15d609ac0098695064e08641b788db007a101400b89bd0daa045c385870909fe15ac3ab403d8a0613f408b85b2802700ec028808d15d62fcc00980790086140428180690a7614fc01e406980d209ea021c4050086005a01ec07f111a00ac6ec80090c7e00f45758051007615dc27a85bb088a3a1c287840f00da050455285fb10f901e65f9803b00a2023403f801315d609ac0238cab0a7e018403c809103ce07b434e8017080a143c27e8577092a13641448b3b0e22196c37e40918c7e0c9c353890907da13f203fc07f11a101e613d83bb00d31db453281e7064d0186575805d801220d402e82d500ba015c1358009106a326c40e405d82f22172009c03b00a20234575826b04b618fc5f9802b001220d4009805d008e045c08c806902220c9c0528777007a07b434e88ad00c213e403680790046024425a86290f16057440e887f1936100c3fc4091961e0dd411b4079892e122c310406d9bb220d42f5813f00461bcc1c984e510fd018601d8051011a2bac015850f15aa125429d80db0045017601d8051011a01741f6869d1866140a02ec02b001200ec028808d0c7e017429f803d0a762fcc353807f111a2bac18a8e8704d620d42f58b1300c21ddc08e88ad028201b40aa80ea80db22b429f853b02d20ebc43f80e71821018627a81150a1e04fc24a802280bb2fcc01d8051011a18fc353807f002200ac27f857714ca349c08a8dd900ba17ac09f8d4503750176575826b111a00ac00480770142033c1808c1109bd00ae028803b0012133c5f9802b00ba002c046405d899e14c456a801100260fac02e85290a4a0ae4034853d01222662015c061099e2fcc028803b0056005c071806d00f2023662e8a091ce101e626780610056005c071853115d618fc202844504d6315c2118e87195615dc53280230122241c09880cd06021362036c03515d618fc2228f10805701842678bf30a6200ec0f3802b09fa295403c80438e7631741f68e74805700ec267853100c202341ae81e7002a002402181d90e76317473a88d100560fc42dd85290a4a08a405f86030eb1010e01d84cf0a620184046835106ba0d5c0f3801517e60c5c575806d0382010a046c1e706460c9c39d8c5d1cea23441f8848080c3133c298805100761a440308695082228ac738832700c6005c4658ab3042622b40468577012e14045f4803702c220742ae89071ba602fc76740978a62133c1f580370a4a15740b0408d8a62133c27e8a5507d62fa401b8529016e02d4785875880c70044619820880a300ec00486cf01c201440f381ed00fe2234031873b04d6317418a808d0a6202a43558061002e2b541f5852500ba0edc03483d3012e29941db81ff1159018623d806081531a84460844515aa005a046c05100c60c8462e873b00761b3c03f81ed03ce0384004808d0d422304222844b002e008c56a853b0a7e00f42f5813f022a0444281408d80a2018c190831518ba1cec01d86cf00fe07b407080090162008c04683eb0152056c09b88cb0bd6140c05e8111007a04fa046c05103da02c401186990d5602340318321062a3174135873b00761b3c03f81e701c200244d08405002e035c456827f148603b40a980de81db223401e80ed046e13fc08880da81db14ec0ff40eb92b207ca06bc06318ba014434c81e71342101400b81ed0162008c0468321062a09ac39d803b0d9e01fc0708009106a056c13d81370bd602f401e813f022213fc3a68c9d082902f629f83ba8163014434c803b0d9e01fc44680a9008a056c36285eb10ca103c552887e81531aac046806304d62592046c05100c60c8418a8c5d04d61cec01d86cf00fe22340f681e701c200240468dd90bd6025c29f803d015213e46558111027e008c22580b10a1d02a600480630e7600ec36780e100a2079c03f8c5d062a09ac04680970a7e00f42f5832103da02a428180bd0d42111422580170556008a05ec03b0d9e038405485030012018c39d805103ce01fc62e831504d6023404b853f007a17ac6ec8321111a07b434c847b0a1e005c08a813f004602c621280b110fd02a601d86cf01c201440f3807f00c61cec62e831504d6023404b853f0bd635746ec8009064222340f6840509ea2b2c1f683eb1182005c3c4811d036e0554335802309321c7438c80a9016313141c540a984ce33fc43e40979aba02a42028acb1182025c00b878909fe04543aa871b1d7d02a627e8ad708f6))) (q (q (ReplayFast.packedGroup 6 0x60a011c4cf0c76109c57c8a28801700843558147000a01344568d530b6a1dc4011874d0016133c62b80e31bc61014013c2810955002e01180050042013445686ab028e354c2da87710e9e1d34004883500ae007454a881d04ba0d7c196800b10ee217402382d50509008e0028021009a22b435581471aa616d40048835008a015c00e8a95103a0cb4011800b11520a0c42e82cb0706022a011c83504ba133c29881fa802f005c4004021801200a433e8027028e0014015888d09a201ac6f1802f0042008c49a85f1006a37cc1494035828e0024014802b111a01ac01380050cfa13446f1802f0042008c49a85f1008a22b4141801d0992068a011c009028e00740148027005e00d426880450cfa00143a880230992081c27e4023801200bc00e8303028e00d43a8806b000a19f42688de30042008c0228c5d1be6061c1fd80d315260902010c02102021cec31d8df3063100d60e5822a805f051c0358d8509a2378c33e80090f1200bc3968a59090e01c2017c147044201ac268867d0012094412983c1079600fc0118d43017207c2015c029008a22b43b0854900520114456802715b500a60028b8d02fa009e0138147001220d40f18029003a015c0a38179142500a6446811f10fe286c4014027828e181c0ad800509a216647558de30942031436685df0c760fac0208c70803b001401988ad009a051c00e86071152007400281470c0e093c5c6885d132627aa00ec033115a051c1358005003a0d3c17e81f501a622340538094803b00cc4568009028e09bc135800501662e343c98027003a2234268806b039e034c6f181a7056a18ec0518234804f2274074889e803b00cc456800503f1005e6ec8a1b10f9004e29884cf01c60f8c280400b80120014032803c800f0c2c4424005800e015c000800510dd001e0028025000a01d40098009106a005c0038af700162a540198045003a00a40158e71005e306c013402f80ea011401988a9001220d4182808314ce22340018cb9097e3c7c2dc402b911a18ac31c808304ba1cdc25f84131efe16e2014c00b152a01143b9832d001220d4454885d070626aa00ec00700262bdc0058a950066001403a888d001220d42e2881b10b600743b98cd7113618e460d8e71004f06dc213818f0e9a155200ec009106a002c54a800500ea22342e2885b070600cc40d82cd04ba17542e980450792285c1968d5308b201540a440178026141c0058a950066001403a888d001220d42bb8777065a354c22c80150706005c436881b14fa26542c2825d059a07f409083b2802f0e0c2bf8579102a130412e82cd03fa241414280530f361ef4044401380162a54022800500ea22340048835002615dc3bb832d002a0e0c4d588a8802b21542bc885a8027004c002800b152a00cc0228075131e22340048835060a22a45338a8d0007097416689b913fe26fc0bb85510a9e00bc09183e900061f0c014815901b1004e0028a968017001c022800511b6232c0138013083a043c005873f065225c457b869500ea002400b400b9196004c20e810f11b60114004873d003a1a541938239002a00ac00f8497092a002a015c69318ba001401a86fc802b001403a888d003a1a4c62e804500290076002804500ea007428d801d18ba002400388db000a004c20e88cb021e00ac013804500ea19ac1f886a903da005a00ecc5d0012001c46d8013083a232c087802b004e360c00e402b845e365c193401d98ba004c00388db1196009c01980450012126c00e83f10cfe1aa43aa831b0a722864181401d84b61cf446580f30d5600cc022800500ea0024015803911c6286400e40398e7a17bc005402b800a317439e800711b6232c013803a8027001c46d88cb004e01140028075001200ac39e8c5d0072004c010801700773d6421140398056317412d800500ea00243bf88cb01e61aac01980450d2600e400e8035884e00d201cc00500ea01140158c5d0d26223400acb13002a00d67ac89a080571dfc46d800900561a54377402b800e236c46580270e7e2bdc022800500ea00240098021002d009e39d815e80271da446580f311b61aac0038005002607b401180dd004e3174738832500721062013c77f0066011403a8009002e2bdc39f825b003a109c1ca401d926220d443788a9111a12fc39b881d003a226c2bc902c803b2234318885d113227dc1c189b9059a26fc2a881fd005e191c0a14017911a2c4c28d8395002b103c55281b88027001403a888d0012236c0038045158a0f54354843907ee0fc439f8013064e0344450898f00e5004e03a80090026007447183950a35004e4ad866b0a36002e292852d0a722692003c00500ea2fcc5138033008a074c45440058076001c25d84d1111a03845428e15021a03440028013119610dc0058c648027001401d800701c238542688a8501a20cb444684bb005622b44b08c651bb2002e21c8556800b00ec00380e11c2a1344542810d000a04ac02f81250a76056c31086230f16002c630847508d23192005ce15150a0434013400780a200ec5f98013000e3174738800b006a37cc31c869b0646005400b815b1a4e0d445768098802f15dc19680170b6a032200bcd530b7500565f98013000e39c401a802b001220d406185030a5e14ec2038015002e04b4288401797e6001c0618013006a39c4297802b1be6) (ReplayFast.packedGroup 6 0xc014888d0afa0eb200fc00b0006212c019801f004a22b401cc9df0002400a012c045115200cc012801f111a00a42e48c030465009602288a9003e22340198029004a262442a40258066002c02288a9003e223401485c9006a01144548029028200945c6833e804b00944bf80330016141c02288a905fe007c44680290b9231342bb85f918223c9403b89f51fe50096019800b0a0e011445482ff003e263c44680290b92000c4258025106a27145528c110c56103c03b803502821f7c5ab80330a0e007c4468003004a2a94207898f109620d44e2862b0e7e327462440358bfe17ec2bc8f24804b0114134802511be0bfc001801f111a304403b891312822a940d981b515360ea42078bd71f6e04bc3a680c715ce2b3a012c0330a0e0bfc0228003003e223439c8a27004a304403b891312822a940da8a9b0752103c7db874d18e1009639c826905fe000c3f78067159e232c1fb84a30b2a0dac4e9401f8066141c001805b006a00e400f802500ca346c01d8639098e02743a68fb705e1007e01980250052172400580330a0e00e402d803500ca346c01e84bb03ca1374285850d0812103c03b8993007e1d340e480cb003e019c25b88cb1fd900fe718806503ca1cf431c88a9001600a43ad83371346156433186d913761bcc77086ab105100f603286390a0e016c145873f1892113c01e85070aaa04042078d6716c6288201ec065089e18e41e387eb08de196c6b387e511b900e6019805b006a00f401c8449007500f6019805b006a141c0058793163d00ee04780648073141c01980290b92000c425883516f61ec201ac0290b92141c001884b05960bfc179883515ea098c5118a8b0102021425e8b630ff222a407e89c50b12352c3f683e706621eaa019c02f00661344001852300521724283884b006a18e4047828b0e7e31241be87b7006f113c26885fd012500d601480031096019470c8b8d115a264c4dd8f468067000c2918507057a0a6c014402f808a02cc456402b84d21fbc2148bee8053002c44c4027801608fa011c045115a000400580031096008c42a886d005a2a7449f4023808a008c0058461115a000c425800b1c39008e00580218006383200cc05700061422005c057000221bc001853b0042181c3c387590596006425982ff106a2bd4005801d8006212c41a82631875006601080570c0e0064001884b1026323402b80210c0e006440f87870a761d54355816d003a223460a88168043217445480210006212c02b833306fe022a010c53b05961d6c33f80370006212c0108e070a460af41e8402180060b5417488351fc60854401401d806e015c29a86070f0e0064005883512aa2072005c7871266181c001884b00ae0aa41c680050aee3acc1378f6b0006212c131875f0f0a3e52004c0031422212a002c531099e13fc62b839f0251000e0048835000a000c00e800b110206a40a586be801700840058789003a009c01488ad1bb200040118003001220d4167802b10e22cec402800d010202bc58380870092105c167825d196201f403d81a10f3100ae0118009106a00a4456800104ba00140158075111a0aec439402b8042002c3c48005167600ac69788068057002441a81a91532008a014c021004e002441a802304ba000c00e800500ca12e43bf8a19111a15dc589837b10fe131455489510e6e0bb459d80f71be90086010885c804f000c452800300ae008c00c802706ea19b40048835003a00146e38a370da5009e01480570002000c0048835003a009a014c02300ae00040018019001220d412e801d000a05e403a898f009d008e010885d0046015c0008003000a002441a859d0052208440f881504aa0dd2014c0570002000c004801d106a093c013c075131e108443840238046000c004801d000a009c014882102c6207a014c01d000600146f58916804f00740118045115a376400080210006002441a885710be204c42a80270b363dd43fc40278042216c001885f003a215c603888c8047001400e8003004600cc7004023803a000c002818c8043007443f83af004222b402b80451152008c0028b8d0006226c51f885280470084456805700660014022801d000638040028065111a131400e8009106a0e0c589825d0b1a06ac0d64021804200140264021800a008400e80031bd100860008009106a000c00e80050ec21d8c0838345004201d41fe886b10e621a46fa868d0b0e10fc5a682650f4500863b183450ec2041c19688c7001220d41d7801d004609ac33b80210a761442010c66d00421d52011c003003a00141828be1103e208440b862d0e8a1a3422e841b0f3e05cc4a6402184d619dc00e8003000a002441a887f200e200c3c38294803b000c0028009106a371c0058045115a01340a38531003a21746f08e13114a19b40d48761118e24d44868577103a0bfc56d8a5505320b1c32a401d828e002c3c4800b00060024266809a801700140018009200d000e00580210d5600740028009106a0c1402688ad00ae019454a8777103a22342bb88990b8a008c43f84c500062172011c147000a008402688ad00161aac3bb85b50b6e1dcc54a80570012133c2988de300461404013874f10ee1032013c531099e140402c840707d61552011c147099e378c298800b00421aac3bb85b5000a019400e800909f6008c62e8533004e)) (q (ReplayFast.packedGroup 5 0x2232002c0030042015c00280010015001600280031096006430386de803320740018102800b001401680031096006c00c85990dbd006e002802d0006212c29d86de8033001401684d1000616c2002c0050bea0082002c0190042001400d80030017212c0058056800b14d4003878b12662cec0938005081a28e200cc88d003a006440b85170ba213ba00ec1131119006e0008057004100560008a010a29004e17e89350a62133c0098205017604ea009c0070006212c59d8523069100466bb89d28017006c40a40078016008400580031096001c0088045115a004c0008032802300445c688a9000e00a4009802d111a00542bc81dc802b001c00f8013804e001c2ed80070022004c0118de88027004c45680010022001c0058003109628fc0568793002a0074298893312aa0b2c41a8af516c1007600a800b00261e4c0038003115a00040088a3f015a007417982690326157c2b188b6802b001c00580030721004e001884b002620d413183d1000e01140058af5055a06a41c84013808a001c005800307220044032888d002a001c0228a3f002500560088045171a019401f401380222e341798549000e371c00580030c9e19340ce840f12260bec54d81390bde2abc04f802a8023001c009802d111a0044014800b002a011445689df00022b3442a4015800e004c008802d111a00a4005801f0b8a15e400a87fb10ea053401a401f805200b40d840138022001c00f8045004a133c2f6867f0e2e004c49a828f0545009600f8011000e007402282f30cfe1c5c015875b09e209cc0bd8cf6803f00940178007003e069a017c00700161e4c0118025800e004400e8537115a00a444680070006212c0058dd9038a15f46038b22803b000c57a83d10039004617f80070016000c012802f0a6e00e415b80110e2e139c4658739179e27940e382fa8073002c001884b115a009c01c402f8006212c0058007005e22b4000826f006700b442a89df127d00be0038025001600a402282b7115200b44468b13180621ba012c00712ee007e011867e800f000c0038045003e009436b8b8d0c7200bc17f826d15ea00cc69980118022019c13c40338006212c41a826303a208bc65a83091b060cb4241402f800e007c01e803b006600bc446403f805222342e2800b03d215e41c48a01140900f62678531051609340098369084e0a8a012c0250077089c003403380de0192017c029001621742e28035140205342bc87fa804b001c0228029132612a407f400f801e157a00fc01f10fd001e00f80290016000c4568001004a21a46ec8523005e001a012c003115a002c01283ad0aee3eb40018948804b) (q (ReplayFast.packedGroup 4 0x1704007800d099e24d455785c5111a02ec45b400f80021704006890700ee000c4258005000e093c005889b0a46081441a880105b6288a006c007000a00041278dd880170024322867f0cea19140048007000a000412782fd126a3764006800b01aa1f4a005c00d0b22003420d8007000a000412782fd126a376400586750c8a00243e98f7502e22e3429b8834801b001c0028001049e1fc445682fd126a3764005800d0cea0024442887d0dba12a45a88435176e0512005c00b0012001c0028001049e0bf44548801001e16445ee875a801f0024322867e801719140048001051a001a004c0090022003c0008007000a070c0eb824f1002345c3fe400980160024008c00b0002001c00282fd0062070c0eb8003109620143458880801f1cc4000800b000e00140e181d7001e175c3fe400f8e6a000c4258ec50017002c003800505fa00c400088350a6e02aa005c007000a00040eb888d032e001c000800503ae0bf4018888d049e01144568dd90386002c402889b110227b441a802b04e605ec008400b800e000400281d7032221fa000c00b000e21bc00088ad01de27dc44c89310029002e00380050006212c02b8a0f1d7a00043fd800b106a39341318a8b05b60aba005c005000e3af4507878b001e001402b8001000e26dc016887102de) (ReplayFast.packedGroup 3 0x67b1156002c41a80070002004444680050006148c007824f002e002400380010026357400688ad002222342be8b90802700540098009171a264c00c8e19171100660028001000e093c0b283e4802b004c0048011111a001c3bf88ad1c322a3a009c007000a000412788988017001400080030016148c00782bc802300040038005049e2264008800911510046254800d0bf215dc008800701de22b40028001049e002c02589f08023000426880050006002c29186390e7e0a2c01b8c488017002c452400f8012001c002800105fa24d433f8007000a004c000400d8002001c00282fd0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1979247 : (runProg 6 (evenMask 217) (s1979247,get4 s1979247 0) p1979247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h50 h58 h59 h61 h63 h64 h84 h100 h114 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u20 := (R (R (R Z4041 u50 50) u84 84) u114 114)
  have u36 := (R (R (R Z4106 u50 50) u100 100) u114 114)
  have u68 := (R (R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84) u100 100)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s1979247 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4024,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1076 6),(R u36 Z1704 36),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z484,Z4126,Z484,Z484⟩,Z1275,(R u7 Z1965 7),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨(R u6 Z648 6),Z1420,(R Z2167 u122 122),Z2859⟩,⟨(R u65 Z830 65),Z1540,Z2334,Z3304⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4058,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),Z1763,Z2483⟩,⟨⟨(R Z524 u67 67),Z4144,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1318 u122 122),Z2019,(R Z2747 u125 125)⟩,⟨(R u7 Z691 7),Z1471,Z2211,Z2903⟩,⟨(R u20 Z900 20),Z1571,Z2360,Z3373⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4077,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u20 Z1170 20),Z1880,(R u121 Z2532 121)⟩,⟨Z565,(R Z1370 u123 123),(R u57 Z2072 57),Z2782⟩,⟨Z739,Z1493,Z2268,Z3052⟩,⟨(R u20 Z962 20),Z1618,Z2382,Z3443⟩⟩,⟨⟨⟨Z453,Z4097,Z453,Z453⟩,(R u57 Z1225 57),(R u6 Z1921 6),Z2636⟩,⟨Z612,Z1387,Z2112,(R u63 Z2815 63)⟩,⟨Z784,Z1518,Z2309,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1034,(R u1 Z1644 1),Z2412,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4028,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),(R (R (R Z1743 u66 66) u100 100) u114 114),Z2467⟩,⟨⟨(R Z496 u3 3),Z4130,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1993 71),Z2707⟩,⟨(R u70 Z661 70),(R (R Z1450 u61 61) u157 157),Z2183,Z2886⟩,⟨(R u65 Z837 65),Z1545,Z2340,Z3308⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4063,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),Z1789,Z2487⟩,⟨⟨Z528,(R (R Z4149 u50 50) u114 114),Z528,Z528⟩,Z1322,(R u36 Z2028 36),(R Z2752 u125 125)⟩,⟨(R u7 Z704 7),(R Z1479 u125 125),(R Z2220 u123 123),Z2908⟩,⟨(R u20 Z907 20),(R Z1584 u127 127),Z2365,Z3380⟩⟩,⟨⟨⟨Z424,Z4082,Z424,Z424⟩,Z1178,Z1889,Z2607⟩,⟨(R Z575 u68 68),(R Z1374 u123 123),(R u57 Z2080 57),Z2793⟩,⟨Z751,Z1499,Z2276,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨(R u20 Z968 20),Z1623,(R u63 Z2388 63),Z3470⟩⟩,⟨⟨⟨Z460,Z4113,Z460,Z460⟩,(R u121 Z1246 121),(R u70 Z1935 70),(R Z2645 u123 123)⟩,⟨Z622,(R u20 Z1392 20),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2833⟩,⟨(R Z790 u72 72),Z1523,Z2317,Z3198⟩,⟨Z1041,(R u1 Z1659 1),Z2421,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4049,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),(R u36 Z1747 36),Z2471⟩,⟨⟨Z507,Z4135,Z507,Z507⟩,Z1300,(R u71 Z2000 71),Z2727⟩,⟨(R u70 Z670 70),Z1456,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2890⟩,⟨(R u20 Z856 20),(R u63 Z1550 63),Z2345,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4068,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1150 71),(R (R Z1797 u67 67) u100 100),(R u57 Z2503 57)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4154,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),Z2051,Z2757⟩,⟨(R u71 Z721 71),Z1483,Z2252,(R u57 Z2926 57)⟩,⟨Z937,(R (R Z1609 u64 64) u160 160),Z2369,Z3386⟩⟩,⟨⟨⟨Z434,Z4086,Z434,Z434⟩,Z1198,(R Z1900 u69 69),(R (R Z2618 u59 59) u179 179)⟩,⟨Z580,Z1378,(R u121 Z2096 121),(R Z2802 u114 114)⟩,⟨(R Z761 u8 8),Z1509,(R (R Z2299 u61 61) u173 173),Z3097⟩,⟨Z1004,Z1630,(R u63 Z2394 63),Z3521⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4117,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1255 121),(R u70 Z1944 70),(R u20 Z2654 20)⟩,⟨(R Z631 u69 69),Z1404,Z2147,Z2839⟩,⟨(R u1 Z798 1),Z1529,(R Z2326 u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z1051 u69 69),(R u65 Z1679 65),(R Z2433 u127 127),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4054,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),(R u36 Z1752 36),Z2477⟩,⟨⟨Z516,(R (R Z4140 u50 50) u114 114),Z516,Z516⟩,Z1307,Z2005,Z2736⟩,⟨(R u70 Z677 70),Z1462,Z2203,Z2897⟩,⟨(R (R (R Z895 u66 66) u84 84) u114 114),Z1562,Z2356,Z3319⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4072,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1156 71),Z1852,(R u121 Z2525 121)⟩,⟨⟨Z557,Z4162,Z557,Z557⟩,Z1354,(R (R Z2063 u72 72) u100 100),Z2768⟩,⟨(R u71 Z729 71),Z1488,Z2259,(R u121 Z2942 121)⟩,⟨(R (R Z947 u67 67) u84 84),Z1614,Z2377,Z3417⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4093,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1214 u72 72) u84 84),Z1905,Z2624⟩,⟨(R Z601 u5 5),Z1382,(R u121 Z2104 121),Z2807⟩,⟨Z772,Z1513,Z2303,(R (R Z3101 u122 122) u123 123)⟩,⟨(R Z1025 u5 5),Z1636,(R u63 Z2401 63),Z3613⟩⟩,⟨⟨⟨Z477,Z4121,Z477,Z477⟩,(R u121 Z1261 121),(R u70 Z1950 70),(R u36 (R u20 Z2666 20) 36)⟩,⟨(R u6 Z641 6),Z1411,Z2158,(R Z2854 u127 127)⟩,⟨(R u1 Z811 1),Z1533,Z2330,(R Z3210 u122 122)⟩,⟨(R u6 Z1063 6),(R u65 Z1685 65),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4025 u50 50) u114 114),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1077 6),(R (R Z1718 u2 2) u50 50),Z2464⟩,⟨⟨Z490,Z4127,Z490,Z490⟩,(R (R Z1291 u58 58) u154 154),(R Z1979 u167 167),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨(R u6 Z650 6),(R Z1422 u84 84),(R Z2168 u122 122),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u65 Z832 65),(R u63 Z1541 63),Z2335,Z3305⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4059,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1124 7),Z1783,Z2484⟩,⟨⟨(R Z525 u67 67),Z4145,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1319 u122 122),(R u36 Z2022 36),(R Z2748 u125 125)⟩,⟨(R u7 Z697 7),(R Z1476 u125 125),Z2214,Z2904⟩,⟨(R u20 Z902 20),Z1572,Z2361,Z3375⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4079,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1172,Z1883,(R Z2537 u114 114)⟩,⟨Z566,(R Z1371 u123 123),(R u57 Z2074 57),Z2783⟩,⟨Z745,Z1494,(R Z2271 u100 100),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u20 Z964 20),Z1619,Z2383,Z3445⟩⟩,⟨⟨⟨Z454,Z4098,Z454,Z454⟩,(R u57 Z1229 57),(R u6 Z1924 6),(R Z2641 u123 123)⟩,⟨Z616,Z1388,Z2117,(R u63 Z2817 63)⟩,⟨(R Z786 u72 72),Z1519,Z2311,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1035,(R u1 Z1650 1),Z2413,Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4029,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1091 70),(R (R Z1744 u66 66) u114 114),Z2468⟩,⟨⟨Z503,Z4132,Z503,Z503⟩,Z1296,(R u71 Z1994 71),Z2710⟩,⟨(R u70 Z664 70),(R (R Z1451 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2887⟩,⟨Z840,Z1546,Z2341,Z3309⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4064,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),(R (R Z1794 u67 67) u100 100),Z2488⟩,⟨⟨(R Z548 u140 140),(R (R Z4150 u50 50) u114 114),(R Z548 u140 140),(R Z548 u140 140)⟩,Z1330,Z2039,Z2753⟩,⟨(R u71 Z714 71),(R Z1480 u125 125),(R Z2221 u123 123),Z2909⟩,⟨Z913,(R Z1585 u127 127),Z2366,Z3382⟩⟩,⟨⟨⟨Z425,(R (R Z4083 u50 50) u114 114),Z425,Z425⟩,(R u20 Z1181 20),Z1890,Z2610⟩,⟨(R Z577 u68 68),Z1375,(R u57 Z2081 57),Z2794⟩,⟨Z755,Z1500,Z2280,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨(R (R u20 Z975 20) u148 148),Z1624,Z2389,Z3472⟩⟩,⟨⟨⟨Z463,Z4114,Z463,Z463⟩,(R u121 Z1249 121),(R u70 Z1938 70),(R Z2646 u123 123)⟩,⟨Z625,(R u20 Z1393 20),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2835⟩,⟨(R Z791 u72 72),Z1525,Z2320,Z3199⟩,⟨Z1043,(R u65 Z1670 65),(R Z2429 u127 127),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4050,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R u36 Z1748 36),Z2472⟩,⟨⟨Z510,Z4136,Z510,Z510⟩,Z1301,(R u71 Z2002 71),Z2729⟩,⟨(R u70 Z673 70),Z1457,Z2198,Z2891⟩,⟨(R (R Z870 u2 2) u50 50),(R u63 Z1552 63),Z2346,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4069,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),(R u36 Z1800 36),(R u57 Z2505 57)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4156,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1347 u59 59) u155 155),(R (R Z2059 u72 72) u100 100),Z2761⟩,⟨(R u71 Z723 71),Z1485,Z2253,(R u57 Z2927 57)⟩,⟨Z939,(R (R Z1610 u64 64) u160 160),Z2371,Z3412⟩⟩,⟨⟨⟨Z437,Z4088,Z437,Z437⟩,Z1204,(R Z1901 u69 69),(R (R Z2619 u59 59) u179 179)⟩,⟨Z590,Z1379,(R u121 Z2098 121),(R Z2804 u114 114)⟩,⟨Z766,Z1510,(R (R Z2300 u61 61) u173 173),Z3098⟩,⟨Z1013,Z1632,(R u63 Z2396 63),Z3522⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4118,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1257 121),(R u70 Z1946 70),(R u20 Z2656 20)⟩,⟨Z633,Z1405,Z2150,Z2844⟩,⟨(R u1 Z804 1),Z1530,(R Z2327 u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z1053 u69 69),(R u65 Z1681 65),(R Z2434 u127 127),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4055,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1105,(R u36 Z1754 36),Z2478⟩,⟨⟨Z519,Z4141,Z519,Z519⟩,Z1309,Z2011,Z2739⟩,⟨(R u70 Z679 70),Z1465,Z2205,Z2898⟩,⟨(R (R (R Z897 u66 66) u84 84) u114 114),Z1563,Z2357,Z3320⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4073,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1158,Z1860,(R u121 Z2528 121)⟩,⟨⟨Z559,Z4163,Z559,Z559⟩,Z1359,Z2064,(R Z2776 u50 50)⟩,⟨(R u71 Z730 71),Z1490,Z2261,(R u121 Z2943 121)⟩,⟨(R (R Z948 u67 67) u84 84),Z1615,Z2379,Z3418⟩⟩,⟨⟨⟨(R Z447 u2 2),Z4094,(R Z447 u2 2),(R Z447 u2 2)⟩,Z1216,(R u6 Z1909 6),Z2626⟩,⟨(R Z602 u5 5),(R u20 Z1383 20),(R u121 Z2106 121),(R u63 Z2808 63)⟩,⟨Z775,Z1514,Z2304,(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z1027 u5 5),Z1637,Z2404,Z3635⟩⟩,⟨⟨⟨Z478,Z4123,Z478,Z478⟩,Z1263,(R u70 Z1951 70),(R u36 (R u20 Z2667 20) 36)⟩,⟨(R u6 Z642 6),Z1413,Z2161,(R Z2856 u127 127)⟩,⟨(R u65 Z821 65),Z1534,Z2331,Z3301⟩,⟨(R u6 Z1067 6),Z1687,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1079 u150 150),Z1724,Z2465⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1988 71),Z2700⟩,⟨(R u6 Z651 6),Z1428,(R Z2169 u122 122),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u65 Z834 65),(R u63 Z1543 63),Z2336,Z3306⟩⟩,⟨⟨⟨Z368,Z4060,Z368,Z368⟩,(R u7 Z1127 7),Z1784,Z2485⟩,⟨⟨(R Z526 u67 67),(R (R Z4147 u50 50) u114 114),(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1320 u122 122),(R u36 Z2023 36),(R Z2750 u125 125)⟩,⟨(R u7 Z700 7),(R Z1477 u125 125),(R Z2217 u123 123),Z2906⟩,⟨(R u20 Z903 20),(R Z1582 u127 127),Z2362,Z3376⟩⟩,⟨⟨⟨Z417,Z4080,Z417,Z417⟩,(R u20 Z1174 20),Z1884,Z2594⟩,⟨Z569,(R Z1372 u123 123),(R u57 Z2076 57),Z2787⟩,⟨Z746,Z1496,(R Z2273 u100 100),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u20 Z965 20),Z1620,(R u63 Z2385 63),Z3446⟩⟩,⟨⟨⟨Z457,Z4099,Z457,Z457⟩,(R u57 Z1231 57),(R u6 Z1925 6),(R Z2642 u123 123)⟩,⟨Z618,(R u20 Z1389 20),Z2124,(R u63 Z2820 63)⟩,⟨(R Z787 u72 72),Z1520,Z2313,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1037,(R u1 Z1655 1),Z2415,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z4030,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R u70 Z1093 70),(R (R (R Z1745 u66 66) u100 100) u114 114),Z2469⟩,⟨⟨Z504,(R (R Z4133 u50 50) u114 114),Z504,Z504⟩,Z1297,(R u71 Z1997 71),(R (R Z2721 u61 61) u181 181)⟩,⟨(R u70 Z667 70),(R (R Z1453 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2888⟩,⟨Z845,(R u63 Z1547 63),Z2342,Z3310⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4066,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1146 71),(R (R Z1795 u67 67) u100 100),(R u57 Z2499 57)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R (R Z4151 u50 50) u114 114),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1344 u59 59) u155 155),Z2040,Z2755⟩,⟨(R u71 Z717 71),Z1481,(R Z2222 u123 123),Z2910⟩,⟨Z916,(R Z1586 u127 127),Z2367,Z3384⟩⟩,⟨⟨⟨Z431,Z4084,Z431,Z431⟩,Z1191,Z1892,(R (R Z2615 u59 59) u179 179)⟩,⟨(R Z578 u68 68),Z1376,(R u57 Z2083 57),(R Z2800 u114 114)⟩,⟨Z758,Z1506,Z2283,Z3095⟩,⟨(R (R u20 Z976 20) u148 148),Z1625,(R u63 Z2390 63),Z3495⟩⟩,⟨⟨⟨Z466,Z4115,Z466,Z466⟩,(R u121 Z1251 121),(R u70 Z1940 70),Z2647⟩,⟨(R Z627 u69 69),(R u20 Z1395 20),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2836⟩,⟨Z792,Z1526,(R Z2323 u125 125),Z3200⟩,⟨Z1045,(R u65 Z1673 65),(R Z2431 u127 127),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4052,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),(R u36 Z1749 36),Z2473⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,Z1303,(R u71 Z2003 71),Z2730⟩,⟨(R u70 Z674 70),Z1459,Z2200,Z2892⟩,⟨Z876,(R u63 Z1553 63),Z2348,Z3317⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4070 u50 50) u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R (R (R u36 Z1824 36) u44 44) u164 164),(R u57 Z2506 57)⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,Z1351,(R (R Z2060 u72 72) u100 100),Z2762⟩,⟨(R u71 Z726 71),Z1486,Z2255,(R u57 Z2928 57)⟩,⟨Z942,(R (R Z1612 u64 64) u160 160),Z2372,Z3413⟩⟩,⟨⟨⟨Z440,Z4091,Z440,Z440⟩,(R (R Z1210 u72 72) u84 84),(R Z1902 u69 69),(R (R Z2620 u59 59) u179 179)⟩,⟨Z596,(R u20 Z1380 20),(R u121 Z2100 121),(R Z2805 u114 114)⟩,⟨Z768,Z1511,(R (R Z2301 u61 61) u173 173),(R (R Z3099 u122 122) u123 123)⟩,⟨Z1015,Z1634,(R u63 Z2398 63),Z3524⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4119,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1258 121),(R u70 Z1947 70),(R u36 (R u20 Z2657 20) 36)⟩,⟨(R u6 Z635 6),Z1407,Z2154,Z2845⟩,⟨(R u1 Z806 1),Z1531,(R Z2328 u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z1054 u69 69),(R u65 Z1682 65),Z2435,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),(R (R Z4056 u50 50) u114 114),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,Z1757,Z2479⟩,⟨⟨(R Z521 u67 67),Z4142,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1312,(R u36 Z2016 36),Z2742⟩,⟨Z682,Z1466,Z2207,Z2901⟩,⟨Z898,Z1565,Z2358,Z3321⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4074,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1163,Z1863,(R u121 Z2529 121)⟩,⟨Z560,Z1360,(R u57 Z2067 57),(R Z2778 u50 50)⟩,⟨(R u71 Z732 71),Z1491,Z2262,(R u121 Z2944 121)⟩,⟨(R u20 Z952 20),Z1616,Z2380,Z3424⟩⟩,⟨⟨⟨Z450,(R (R Z4095 u50 50) u114 114),Z450,Z450⟩,(R u57 Z1220 57),(R u6 Z1914 6),Z2627⟩,⟨Z609,Z1385,(R u121 Z2107 121),(R u63 Z2811 63)⟩,⟨Z777,Z1516,Z2306,(R Z3104 u122 122)⟩,⟨Z1031,Z1638,Z2409,Z3746⟩⟩,⟨⟨⟨Z480,Z4124,Z480,Z480⟩,Z1269,Z1952,Z2678⟩,⟨(R u6 Z644 6),Z1414,(R Z2164 u122 122),(R Z2857 u127 127)⟩,⟨(R u65 Z824 65),Z1535,Z2332,Z3302⟩,⟨(R u6 Z1069 6),Z1693,(R (R Z2459 u64 64) u176 176),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),(R (R (R Z1742 u66 66) u100 100) u114 114),Z2466⟩,⟨⟨(R Z495 u3 3),Z4129,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1991 71),Z2706⟩,⟨(R u6 Z653 6),Z1433,Z2170,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u65 Z835 65),(R u63 Z1544 63),Z2337,Z3307⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4061,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),Z1786,Z2486⟩,⟨⟨Z527,(R (R Z4148 u50 50) u114 114),Z527,Z527⟩,(R Z1321 u122 122),Z2025,(R Z2751 u125 125)⟩,⟨(R u7 Z701 7),(R Z1478 u125 125),(R Z2219 u123 123),Z2907⟩,⟨(R u20 Z905 20),(R Z1583 u127 127),Z2363,Z3378⟩⟩,⟨⟨⟨Z421,Z4081,Z421,Z421⟩,(R u20 Z1176 20),Z1886,Z2598⟩,⟨(R Z574 u68 68),(R Z1373 u123 123),(R u57 Z2078 57),Z2788⟩,⟨Z749,Z1497,(R Z2274 u100 100),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u20 Z966 20),Z1621,Z2387,Z3469⟩⟩,⟨⟨⟨Z459,Z4100,Z459,Z459⟩,(R u57 Z1232 57),(R Z1926 u166 166),(R Z2644 u123 123)⟩,⟨Z619,(R u20 Z1390 20),Z2135,(R u63 Z2823 63)⟩,⟨(R Z789 u72 72),Z1522,Z2315,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z1039,(R u1 Z1656 1),Z2419,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4048,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1095 70),Z1746,Z2470⟩,⟨⟨Z506,Z4134,Z506,Z506⟩,Z1298,(R u71 Z1999 71),(R (R Z2722 u61 61) u181 181)⟩,⟨(R u70 Z668 70),Z1455,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2889⟩,⟨(R u20 Z847 20),(R u63 Z1549 63),Z2343,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4067,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),(R (R Z1796 u67 67) u100 100),(R u57 Z2502 57)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4153,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),Z2045,Z2756⟩,⟨(R u71 Z720 71),Z1482,Z2250,Z2911⟩,⟨Z935,Z1587,Z2368,Z3385⟩⟩,⟨⟨⟨Z433,Z4085,Z433,Z433⟩,Z1193,Z1895,(R (R Z2616 u59 59) u179 179)⟩,⟨(R Z579 u68 68),(R u20 Z1377 20),(R u121 Z2093 121),(R Z2801 u114 114)⟩,⟨(R Z760 u8 8),Z1508,(R (R Z2297 u61 61) u173 173),Z3096⟩,⟨(R (R u20 Z977 20) u148 148),Z1629,(R u63 Z2392 63),Z3517⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4116 u50 50) u114 114),(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1252 121),(R u70 Z1941 70),(R u36 Z2653 36)⟩,⟨(R Z628 u69 69),Z1402,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2838⟩,⟨(R u1 Z795 1),Z1528,(R Z2325 u125 125),Z3204⟩,⟨Z1048,(R u65 Z1676 65),(R Z2432 u127 127),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4053,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1102 70),(R u36 Z1751 36),Z2474⟩,⟨⟨Z513,Z4138,Z513,Z513⟩,Z1306,(R u71 Z2004 71),Z2733⟩,⟨(R u70 Z676 70),Z1460,Z2201,Z2896⟩,⟨(R (R (R Z894 u66 66) u84 84) u114 114),Z1561,Z2351,Z3318⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4071,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1155 71),(R (R (R u36 Z1825 36) u44 44) u164 164),(R Z2511 u50 50)⟩,⟨⟨Z556,Z4160,Z556,Z556⟩,Z1353,(R (R Z2062 u72 72) u100 100),Z2767⟩,⟨(R u71 Z727 71),Z1487,Z2256,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R (R Z945 u67 67) u84 84),(R (R Z1613 u64 64) u160 160),Z2374,Z3415⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4092,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1212 u72 72) u84 84),(R Z1903 u69 69),Z2623⟩,⟨Z599,Z1381,(R u121 Z2102 121),Z2806⟩,⟨Z771,Z1512,(R (R Z2302 u61 61) u173 173),(R (R Z3100 u122 122) u123 123)⟩,⟨Z1022,Z1635,(R u63 Z2399 63),Z3602⟩⟩,⟨⟨⟨Z474,Z4120,Z474,Z474⟩,(R u121 Z1260 121),(R u70 Z1949 70),(R u20 Z2665 20)⟩,⟨(R u6 Z638 6),Z1408,Z2156,(R Z2853 u127 127)⟩,⟨(R u1 Z808 1),Z1532,Z2329,(R (R Z3209 u122 122) u125 125)⟩,⟨Z1057,(R u65 Z1684 65),Z2437,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z4057,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),Z1760,Z2482⟩,⟨⟨(R Z522 u67 67),Z4143,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1317 u122 122),(R u36 Z2017 36),Z2745⟩,⟨(R u7 Z688 7),Z1468,Z2209,Z2902⟩,⟨(R u20 Z899 20),Z1566,Z2359,Z3372⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4075,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u20 Z1168 20),Z1869,(R u121 Z2531 121)⟩,⟨Z563,Z1365,(R u57 Z2070 57),Z2781⟩,⟨Z735,Z1492,Z2265,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u20 Z957 20),Z1617,Z2381,Z3441⟩⟩,⟨⟨⟨Z451,Z4096,Z451,Z451⟩,(R u57 Z1223 57),(R u6 Z1915 6),Z2630⟩,⟨Z610,(R u20 Z1386 20),(R u121 Z2109 121),(R u63 Z2814 63)⟩,⟨Z781,Z1517,Z2307,Z3158⟩,⟨Z1032,Z1639,Z2410,Z3754⟩⟩,⟨⟨⟨Z481,(R (R Z4125 u50 50) u114 114),Z481,Z481⟩,Z1274,Z1958,(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨(R u6 Z647 6),Z1417,(R Z2166 u122 122),(R Z2858 u127 127)⟩,⟨(R u65 Z828 65),(R u63 Z1538 63),Z2333,Z3303⟩,⟨(R u6 Z1073 6),(R u36 Z1695 36),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4023⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1979247 ok1979247)
