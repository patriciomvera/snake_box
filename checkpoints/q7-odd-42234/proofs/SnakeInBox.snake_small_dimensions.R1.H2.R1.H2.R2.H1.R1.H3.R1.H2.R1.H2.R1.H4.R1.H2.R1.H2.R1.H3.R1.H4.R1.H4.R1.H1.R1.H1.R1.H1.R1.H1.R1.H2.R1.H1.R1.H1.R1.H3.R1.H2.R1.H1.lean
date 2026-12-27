import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 106115557187757) (lf 141302345490649) (lf 128655075131446)) (node (lf 981886983952629915) (lf 13624713411) (lf 136904835916005) (lf 136355548954736)) (node (lf 127005875364007) (lf 8781650092566125297862) (lf 132507192107241) (lf 127005875364007)) (node (lf 270246767524986900) (lf 14832853147) (lf 3219847) (lf 270246767524986900))) (node (node (lf 1812111379) (lf 9298023808194401632412) (lf 6913040483) (lf 119859653066816)) (node (lf 2080595991) (lf 1630279) (lf 68727060930667) (lf 2080595991)) (node (lf 3020251173) (lf 5704933395) (lf 811059) (lf 3020251173)) (node (lf 252231819058266134) (lf 105180088500219139439820828) (lf 3309867) (lf 252231819058266134))) (node (node (lf 98966516703378) (lf 105015911309487) (lf 130307766132933) (lf 119861129461846)) (node (lf 123708011454623) (lf 113813212455107) (lf 139104396091621) (lf 123708011454623)) (node (lf 8707709976289488486564) (lf 120960776315076) (lf 2072811) (lf 8707709976289488486564)) (node (lf 4362543157) (lf 9298167940976408625308) (lf 1572928) (lf 4362543157))) (node (node (lf 1543675913) (lf 106115691323553) (lf 128108608413863) (lf 128657893703776)) (node (lf 1315079681447600162) (lf 14832771277) (lf 7449927759) (lf 1315079681447600162)) (node (lf 1450033) (lf 122060220711062) (lf 1153060608667254972) (lf 1450033)) (node (lf 270248416591036442) (lf 123710025162911) (lf 119858847760436) (lf 270248416591036442)))) (node (node (node (lf 13020446866) (lf 139100906021037) (lf 141302345490593) (lf 116560715481146)) (node (lf 10805813403) (lf 5704818755) (lf 131957033582820) (lf 10805813403)) (node (lf 58827831894059) (lf 6510223437) (lf 132507192074417) (lf 58827831894059)) (node (lf 103916265447573) (lf 1810525) (lf 3244301) (lf 103916265447573))) (node (node (lf 10403111059) (lf 35738356244535) (lf 7181492323) (lf 128655746220096)) (node (lf 14966595743) (lf 118211393151171) (lf 59930565189677) (lf 14966595743)) (node (lf 4094009381) (lf 6107586627) (lf 991336) (lf 4094009381)) (node (lf 105015777091735) (lf 121510733455565) (lf 3277149) (lf 105015777091735))) (node (node (lf 3691241495) (lf 864796144299262110) (lf 129757943210180) (lf 128657222615126)) (node (lf 123158188531868) (lf 1053955576194228418) (lf 139104396091565) (lf 123158188531868)) (node (lf 3154468903) (lf 1761367) (lf 1925307) (lf 3154468903)) (node (lf 106115288719541) (lf 6510338135) (lf 1835104) (lf 106115288719541))) (node (node (lf 50031738724379) (lf 106115557105825) (lf 127558852591782) (lf 126459138850916)) (node (lf 125906229436579) (lf 15906611405) (lf 132507192058063) (lf 125906229436579)) (node (lf 132504104607919) (lf 136904298930389) (lf 141304224686305) (lf 132504104607919)) (node (lf 12819325083) (lf 1008928926708973726) (lf 128654940913716) (lf 12819325083)))) (node (node (node (lf 1679533) (lf 139101174472885) (lf 123709890896033) (lf 125356808634426)) (node (lf 10805813397) (lf 125907840311491) (lf 1925227) (lf 10805813397)) (node (lf 102815948431523) (lf 132506252353741) (lf 141303419347121) (lf 102815948431523)) (node (lf 103366442524820) (lf 68725718605909) (lf 3162383) (lf 103366442524820))) (node (node (lf 5704425491) (lf 34638576148511) (lf 7181459491) (lf 119860995244116)) (node (lf 12819095703) (lf 117661570228418) (lf 68726792429645) (lf 12819095703)) (node (lf 12684992683) (lf 50583239802948) (lf 141303956185305) (lf 12684992683)) (node (lf 104465954168982) (lf 139103322218709) (lf 3342701) (lf 104465954168982))) (node (node (lf 100615985488019) (lf 292768064666533920) (lf 1892455) (lf 123159932829786)) (node (lf 6644129827) (lf 6241787981) (lf 9298240007368016167084) (lf 6644129827)) (node (lf 16040468655) (lf 51682885550102) (lf 8389492828) (lf 16040468655)) (node (lf 105565532897460) (lf 6376087631) (lf 1966192) (lf 105565532897460))) (node (node (lf 102815008792731) (lf 9445602264933595545776) (lf 62129454243941) (lf 138553766936676)) (node (lf 125356406513826) (lf 14966989007) (lf 1080995317913796814) (lf 125356406513826)) (node (lf 131954281685166) (lf 1794139) (lf 141303956250817) (lf 131954281685166)) (node (lf 68723839311931) (lf 1843297) (lf 102266795671606) (lf 68723839311931)))) (node (node (node (lf 1433759) (lf 139100905971869) (lf 9445746397716005191840) (lf 136351925076026)) (node (lf 14832345237) (lf 125358017388738) (lf 15906726059) (lf 14832345237)) (node (lf 837765199746654370) (lf 131956429430988) (lf 9445818464107209818288) (lf 837765199746654370)) (node (lf 1499191) (lf 68725987057741) (lf 3178789) (lf 1499191))) (node (node (lf 99516339626131) (lf 106115691405495) (lf 486445941139456068) (lf 128657088397396)) (node (lf 1318945) (lf 7047094341) (lf 132507057873101) (lf 1318945)) (node (lf 15906250925) (lf 121510599237829) (lf 140754200363224) (lf 15906250925)) (node (lf 3825655861) (lf 139103053717709) (lf 3219847) (lf 3825655861))) (node (node (lf 100066162565266) (lf 141300197744829) (lf 495453140528185382) (lf 131956025983066)) (node (lf 93469629776035) (lf 13758980293) (lf 62129856929895) (lf 93469629776035)) (node (lf 12819226791) (lf 122609976533143) (lf 68726725247036) (lf 12819226791)) (node (lf 1531963) (lf 123710025195735) (lf 102266661453876) (lf 1531963))) (node (node (lf 102815008776339) (lf 9445602263833815416992) (lf 7584161893) (lf 138553901154406)) (node (lf 1324087980348203042) (lf 16040714443) (lf 1974385) (lf 1324087980348203042)) (node (lf 3959873587) (lf 423388948615282714) (lf 1157563658807279808) (lf 3959873587)) (node (lf 68723839311925) (lf 53332488618016) (lf 119858981978166) (lf 68723839311925))))) (node (node (node (node (lf 1335443) (lf 106115557187741) (lf 123710025179297) (lf 131953610063926)) (node (lf 4093878299) (lf 13624729795) (lf 136905372803303) (lf 138554572243056)) (node (lf 100067236438178) (lf 1712209) (lf 141303419363565) (lf 100067236438178)) (node (lf 252230719546621972) (lf 14967070923) (lf 3227907) (lf 252230719546621972))) (node (node (lf 1812127763) (lf 9298010295745849426076) (lf 7181475939) (lf 123158187999296)) (node (lf 10805829787) (lf 5839118407) (lf 62129722712141) (lf 10805829787)) (node (lf 7315234859) (lf 6107619411) (lf 679987) (lf 7315234859)) (node (lf 279253966913847318) (lf 123709890978005) (lf 3211569) (lf 279253966913847318))) (node (node (lf 116558702747794) (lf 105015911309471) (lf 130307766132901) (lf 123159664394326)) (node (lf 123708011454621) (lf 120410416455883) (lf 132507057823949) (lf 123708011454621)) (node (lf 1433647) (lf 120960776315028) (lf 2072795) (lf 1433647)) (node (lf 66524816023605) (lf 1826911) (lf 1736788) (lf 66524816023605))) (node (node (lf 3825393685) (lf 141300197744817) (lf 131407143297191) (lf 131956428636256)) (node (lf 1315106069726666786) (lf 15906513101) (lf 132507192090855) (lf 1315106069726666786)) (node (lf 62126769446957) (lf 123709622509781) (lf 141304224751857) (lf 62126769446957)) (node (lf 279255615845777434) (lf 122610245099727) (lf 123157382692916) (lf 279255615845777434)))) (node (node (node (lf 147339658756124) (lf 139100906021021) (lf 123709890961617) (lf 117660227125306)) (node (lf 10537361557) (lf 5704884293) (lf 136355080093924) (lf 10537361557)) (node (lf 58827831861283) (lf 7583965261) (lf 141303419347177) (lf 58827831861283)) (node (lf 101716973625493) (lf 53332555817045) (lf 3260685) (lf 101716973625493))) (node (node (lf 84672462880915) (lf 4362592315) (lf 6913024067) (lf 131954281152576)) (node (lf 10671579287) (lf 127007486173379) (lf 68727060930661) (lf 10671579287)) (node (lf 7315234853) (lf 6107586579) (lf 8121024568) (lf 7315234853)) (node (lf 101717107859607) (lf 139103053766869) (lf 3342685) (lf 101717107859607))) (node (node (lf 5838921751) (lf 864796144030826654) (lf 129757943210148) (lf 131955757547606)) (node (lf 2617548835) (lf 1053962173398221003) (lf 139104127590605) (lf 2617548835)) (node (lf 11879702699) (lf 51682885648454) (lf 1794235) (lf 11879702699)) (node (lf 136901614297269) (lf 6510338127) (lf 1867876) (lf 136901614297269))) (node (node (lf 50031738707987) (lf 141300197728433) (lf 1071984270166769830) (lf 128658162139236)) (node (lf 125906229502117) (lf 8707854109071898132676) (lf 132507192058031) (lf 125906229502117)) (node (lf 132504104607917) (lf 123159866687700) (lf 141304224686273) (lf 132504104607917)) (node (lf 855787295844155546) (lf 1008928926708908190) (lf 131953475846196) (lf 855787295844155546)))) (node (node (node (lf 13691617436) (lf 139101174472877) (lf 123709622460577) (lf 126456320278586)) (node (lf 12684894365) (lf 125908377182403) (lf 59930565173291) (lf 12684894365)) (node (lf 129204227498147) (lf 123159329751244) (lf 9445818464107210014928) (lf 129204227498147)) (node (lf 101167217803412) (lf 51133398294557) (lf 3211535) (lf 101167217803412))) (node (node (lf 3557007381) (lf 4228341815) (lf 1876069) (lf 123159530176596)) (node (lf 14966579351) (lf 126457663250626) (lf 68726792429613) (lf 14966579351)) (node (lf 15906218155) (lf 50583239802900) (lf 141303956185273) (lf 15906218155)) (node (lf 101167352037526) (lf 123709890928797) (lf 3285391) (lf 101167352037526))) (node (node (lf 118208171532435) (lf 292766964886405152) (lf 57731273482311) (lf 125358956118106)) (node (lf 11208532131) (lf 6241755205) (lf 9298240007368015970476) (lf 11208532131)) (node (lf 11745452199) (lf 122610110881991) (lf 8389492796) (lf 11745452199)) (node (lf 136351858475188) (lf 6376087583) (lf 2031736) (lf 136351858475188))) (node (node (lf 120407194837147) (lf 9445602264933595545760) (lf 7047274597) (lf 128658296356966)) (node (lf 1368103) (lf 16040730831) (lf 1080995317913796782) (lf 1368103)) (node (lf 131954281685164) (lf 52233044189211) (lf 141303956119745) (lf 131954281685164)) (node (lf 68723570860085) (lf 53332622934096) (lf 105565330604086) (lf 68723570860085)))) (node (node (node (lf 1695903) (lf 7084401006900703232156) (lf 9445746397716005126304) (lf 138550948364346)) (node (lf 14832607389) (lf 125358554259650) (lf 1071986469458493610) (lf 14832607389)) (node (lf 1053937981860438178) (lf 5839167571) (lf 9445818464106941382832) (lf 1053937981860438178)) (node (lf 31339772698647) (lf 68725987057693) (lf 3227941) (lf 31339772698647))) (node (node (lf 117108525670547) (lf 106115691405487) (lf 486445941139456036) (lf 131955623329876)) (node (lf 6509830175) (lf 57179973926980) (lf 132507057873069) (lf 6509830175)) (node (lf 12684992677) (lf 121510599237781) (lf 140754200363192) (lf 12684992677)) (node (lf 66524279136309) (lf 139103053717661) (lf 1474612) (lf 66524279136309))) (node (node (lf 117658348609682) (lf 106115691389105) (lf 495452590436827174) (lf 138553095848026)) (node (lf 1351717) (lf 14832738507) (lf 7584211051) (lf 1351717)) (node (lf 16040452263) (lf 122060287959238) (lf 17249050861) (lf 16040452263)) (node (lf 33539064487963) (lf 123710025195727) (lf 105565196386356) (lf 33539064487963))) (node (node (lf 120407194820755) (lf 1597507) (lf 8121032805) (lf 131957099724906)) (node (lf 100617059360931) (lf 14966972615) (lf 508967238281003088) (lf 100617059360931)) (node (lf 1482805) (lf 414381199000682522) (lf 3162371) (lf 1482805)) (node (lf 68723570810909) (lf 141302345490653) (lf 123157516910646) (lf 68723570810909))))) (node (node (node (node (lf 1597587) (lf 103916399665325) (lf 141302345490641) (lf 138550679928886)) (node (lf 6241361947) (lf 111063963566275) (lf 136905372803301) (lf 138555109113976)) (node (lf 126455515504802) (lf 6510223439) (lf 132507192107217) (lf 126455515504802)) (node (lf 270245118056103956) (lf 14967070875) (lf 3178765) (lf 270245118056103956))) (node (node (lf 10134659219) (lf 9298023808193998979228) (lf 6778806339) (lf 125357211287616)) (node (lf 10805829783) (lf 6912860231) (lf 62129722712109) (lf 10805829783)) (node (lf 4094042157) (lf 5839151171) (lf 6577340466) (lf 4094042157)) (node (lf 279253416822489110) (lf 123709890977997) (lf 3277117) (lf 279253416822489110))) (node (node (lf 1237015) (lf 864796144299327662) (lf 128108474179749) (lf 125358687682646)) (node (lf 105563922088092) (lf 120410282221763) (lf 132507057823917) (lf 105563922088092)) (node (lf 3288719399) (lf 118761551593620) (lf 2072763) (lf 3288719399)) (node (lf 8120639541) (lf 53332690034775) (lf 1753174) (lf 8120639541))) (node (node (lf 3825393673) (lf 106115557171377) (lf 130857454854342) (lf 136354475212896)) (node (lf 99517413499043) (lf 14832738501) (lf 132507192090831) (lf 99517413499043)) (node (lf 1369129474381430828) (lf 136903762043093) (lf 141304224751841) (lf 1369129474381430828)) (node (lf 12819341499) (lf 122610245099679) (lf 125356405981236) (lf 12819341499)))) (node (node (node (lf 1417373) (lf 106115557138605) (lf 141302345474265) (lf 119859250413626)) (node (lf 12684861595) (lf 6778691653) (lf 136355549880550) (lf 12684861595)) (node (lf 10994736874783114616866) (lf 7584096337) (lf 132507057856721) (lf 10994736874783114616866)) (node (lf 103915996881045) (lf 68725987057755) (lf 3293453) (lf 103915996881045))) (node (node (lf 1220629) (lf 4362592311) (lf 6913024035) (lf 138551351017536)) (node (lf 12819095707) (lf 127008023044291) (lf 68727060930637) (lf 12819095707)) (node (lf 7315365933) (lf 1744981) (lf 991288) (lf 7315365933)) (node (lf 105015642742935) (lf 121510733455517) (lf 3318163) (lf 105015642742935))) (node (node (lf 47832446984211) (lf 860289795624386718) (lf 127558718357668) (lf 136353804124246)) (node (lf 2885984291) (lf 1679437) (lf 139104127590573) (lf 2885984291)) (node (lf 11879702695) (lf 51682885648406) (lf 138554170359994) (lf 11879702695)) (node (lf 136902151184567) (lf 6510338079) (lf 1884262) (lf 136902151184567))) (node (node (lf 10404368998033204142098) (lf 141300197695649) (lf 130857387475110) (lf 131956697071716)) (node (lf 98967590576290) (lf 14027448523) (lf 131407411994831) (lf 98967590576290)) (node (lf 105564995961004) (lf 136354006221012) (lf 141304224555201) (lf 105564995961004)) (node (lf 1548349) (lf 1008928926440472734) (lf 136351522422836) (lf 1548349)))) (node (node (node (lf 385055) (lf 139101174472861) (lf 9445746397716005191888) (lf 128655343566906)) (node (lf 14832378013) (lf 125908377247941) (lf 59930564976683) (lf 14832378013)) (node (lf 102816082649251) (lf 131955422773452) (lf 9445818464107210014896) (lf 102816082649251)) (node (lf 103366241058964) (lf 68725718605901) (lf 3195163) (lf 103366241058964))) (node (node (lf 5704491029) (lf 4228341807) (lf 59930162520133) (lf 125358553464916)) (node (lf 14966841503) (lf 126458200121538) (lf 110016382146554406048989228) (lf 14966841503)) (node (lf 11879686309) (lf 46734747664404) (lf 141303956054201) (lf 11879686309)) (node (lf 104465886920854) (lf 139103322218701) (lf 3252619) (lf 104465886920854))) (node (node (lf 118209782145171) (lf 106115691421881) (lf 495453140528414790) (lf 126458467762266)) (node (lf 11476967587) (lf 7315628109) (lf 9298226494919463764140) (lf 11476967587)) (node (lf 12819226795) (lf 122610110881943) (lf 8389361724) (lf 12819226795)) (node (lf 136352328261814) (lf 6376054863) (lf 2064508) (lf 136352328261814))) (node (node (lf 102814874558611) (lf 9445602264933595480224) (lf 7584161895) (lf 131956831289446)) (node (lf 56628540137507) (lf 13893198023) (lf 1080995317913600174) (lf 56628540137507)) (node (lf 3691421747) (lf 51133398278171) (lf 141303419248833) (lf 3691421747)) (node (lf 68723570860077) (lf 53332622934048) (lf 116560447045686) (lf 68723570860077)))) (node (node (node (lf 1695919) (lf 9298023808194401697964) (lf 9445746397715736690848) (lf 116561118134336)) (node (lf 8117414157133615939732) (lf 1026937276964839618) (lf 1941613) (lf 8117414157133615939732)) (node (lf 1053944579064430763) (lf 6107603027) (lf 9445818463007429755056) (lf 1053944579064430763)) (node (lf 279253966913945638) (lf 68725718556749) (lf 3309861) (lf 279253966913945638))) (node (node (lf 117110136283283) (lf 106115691372719) (lf 468429893160960036) (lf 136353669906516)) (node (lf 6510092321) (lf 57179973926920) (lf 130307900350669) (lf 6510092321)) (node (lf 15906218149) (lf 119311307415701) (lf 140754200232120) (lf 15906218149)) (node (lf 4362543159) (lf 8265136760400524181660) (lf 1490998) (lf 4362543159))) (node (node (lf 117659959222418) (lf 106115691389089) (lf 131407277777095) (lf 125359358771296)) (node (lf 55528894275619) (lf 15906480331) (lf 7584211047) (lf 55528894275619)) (node (lf 16040583343) (lf 122060287959190) (lf 16980484285) (lf 16040583343)) (node (lf 279256166205636650) (lf 123710025195679) (lf 116560312827956) (lf 279256166205636650))) (node (node (lf 837756402579759250) (lf 6644359235) (lf 8121098345) (lf 136355146301546)) (node (lf 127005338427555) (lf 16040714439) (lf 508967238281003056) (lf 127005338427555)) (node (lf 33538661834789) (lf 423388398255423514) (lf 3187075) (lf 33538661834789)) (node (lf 95507501207548606221221916) (lf 123710025212065) (lf 125356540198966) (lf 95507501207548606221221916))))) (node (node (node (node (lf 1597603) (lf 103916399665309) (lf 123710025113761) (lf 105565599039546)) (node (lf 6241624093) (lf 1613893) (lf 1117024664621465828) (lf 6241624093)) (node (lf 1400875) (lf 7583965263) (lf 132507192074449) (lf 1400875)) (node (lf 103916265447589) (lf 999920078253801626) (lf 3195149) (lf 103916265447589))) (node (node (lf 10403094675) (lf 1564735) (lf 6778806307) (lf 126456722931776)) (node (lf 12819112095) (lf 6912925767) (lf 68726792478821) (lf 12819112095)) (node (lf 7315267629) (lf 5839151123) (lf 2039929) (lf 7315267629)) (node (lf 105015777091751) (lf 123709890977949) (lf 3350935) (lf 105015777091751))) (node (node (lf 3691175955) (lf 864796144299327646) (lf 130307497435301) (lf 126458199326806)) (node (lf 123156108132508) (lf 981897982156300482) (lf 139104396091597) (lf 123156108132508)) (node (lf 4228259887) (lf 120960574849172) (lf 1925339) (lf 4228259887)) (node (lf 8120705081) (lf 6510338139) (lf 1785946) (lf 8120705081))) (node (node (lf 1269787) (lf 106115557171361) (lf 130857454854310) (lf 138553498501216)) (node (lf 125905692565667) (lf 15906480325) (lf 132507192090799) (lf 125905692565667)) (node (lf 106114751783085) (lf 136904298930391) (lf 141304224751809) (lf 106114751783085)) (node (lf 12819325099) (lf 1008928926708973774) (lf 126455917625396) (lf 12819325099)))) (node (node (node (lf 1679517) (lf 106115557138589) (lf 123709890961569) (lf 123157785346106)) (node (lf 14832345243) (lf 117111747289283) (lf 136355549880548) (lf 14832345243)) (node (lf 102816082665643) (lf 132506252353743) (lf 132507057856689) (lf 102816082665643)) (node (lf 103366442524836) (lf 51133398294605) (lf 3326221) (lf 103366442524836))) (node (node (lf 3556941843) (lf 34638576148527) (lf 7181459523) (lf 117661971955796)) (node (lf 14966579355) (lf 127008023109831) (lf 68727060930605) (lf 14966579355)) (node (lf 11611234469) (lf 51132995624981) (lf 8121024568) (lf 11611234469)) (node (lf 104465954168998) (lf 123709890928845) (lf 3309933) (lf 104465954168998))) (node (node (lf 47832447049751) (lf 1581121) (lf 129757741613220) (lf 138552827412566)) (node (lf 6644080675) (lf 7315497035) (lf 9298240007368016167116) (lf 6644080675)) (node (lf 12819243183) (lf 47834259308566) (lf 2072701) (lf 12819243183)) (node (lf 136902151184565) (lf 6376087639) (lf 1917034) (lf 136902151184565))) (node (node (lf 87421711769747) (lf 7121298999747529801888) (lf 1908841) (lf 136354743648356)) (node (lf 125355869642914) (lf 14027448519) (lf 131407411994799) (lf 125355869642914)) (node (lf 131953275027628) (lf 136354476007638) (lf 141303956250849) (lf 131953275027628)) (node (lf 35738222026805) (lf 1004422578034032798) (lf 138550545711156) (lf 35738222026805)))) (node (node (node (lf 148439304618014) (lf 139100905971885) (lf 8302034753247350751392) (lf 131953878499386)) (node (lf 12684861589) (lf 116561924366530) (lf 495455339820105802) (lf 12684861589)) (node (lf 129204361715875) (lf 131956429430990) (lf 8892402629997261095088) (lf 129204361715875)) (node (lf 846777897163456660) (lf 68725987057749) (lf 3277083) (lf 846777897163456660))) (node (node (lf 5704687637) (lf 4228341791) (lf 59930162520101) (lf 126458065109076)) (node (lf 8191210140627843104918) (lf 5436399685) (lf 132507057873125) (lf 8191210140627843104918)) (node (lf 12685025453) (lf 50583239688212) (lf 136904835801273) (lf 12685025453)) (node (lf 1515577) (lf 139103322218653) (lf 3187075) (lf 1515577))) (node (node (lf 118209782210711) (lf 106115691421873) (lf 495453140528414758) (lf 128657491050586)) (node (lf 11476983971) (lf 14027432139) (lf 1957999) (lf 11476983971)) (node (lf 16040452267) (lf 119311441649815) (lf 68726725247036) (lf 16040452267)) (node (lf 136352328261812) (lf 6376054815) (lf 100067638165556) (lf 136352328261812))) (node (node (lf 120407060603027) (lf 9445602264933327044768) (lf 8121032807) (lf 136354877866086)) (node (lf 56628540203047) (lf 14966972619) (lf 1076488969238724782) (lf 56628540203047)) (node (lf 3959857203) (lf 423388948615282762) (lf 1157563659344150720) (lf 3959857203)) (node (lf 68723570860061) (lf 53332622835744) (lf 117659958689846) (lf 68723570860061)))) (node (node (node (lf 13825851550) (lf 9298023808194401697948) (lf 9445746396616225063072) (lf 117660629778496)) (node (lf 2214846491) (lf 125358554316997) (lf 62129722712165) (lf 2214846491)) (node (lf 1053944579064422562) (lf 5704933443) (lf 811091) (lf 1053944579064422562)) (node (lf 279253966913945622) (lf 68725718556701) (lf 3211559) (lf 279253966913945622))) (node (node (lf 117110136348821) (lf 106115691372703) (lf 486445941139210276) (lf 138552693194836)) (node (lf 123705863954589) (lf 1663051) (lf 130307900350637) (lf 123705863954589)) (node (lf 15906349229) (lf 121510330671253) (lf 136904768684216) (lf 15906349229)) (node (lf 8120639543) (lf 9298167940976811278492) (lf 1523770) (lf 8120639543))) (node (node (lf 117659959279767) (lf 141300197744825) (lf 131407277777063) (lf 126458870415456)) (node (lf 55528894341157) (lf 14027432133) (lf 7449960551) (lf 55528894341157)) (node (lf 8781505959783715651750) (lf 118761685827734) (lf 16980353213) (lf 8781505959783715651750)) (node (lf 279256166205636634) (lf 123710025162959) (lf 117659824472116) (lf 279256166205636634))) (node (node (lf 981871590655615122) (lf 13356277955) (lf 132506789404901) (lf 138554169589866)) (node (lf 127005875298467) (lf 16040845519) (lf 508967238012370992) (lf 127005875298467)) (node (lf 270246767524986916) (lf 14967087323) (lf 3195139) (lf 270246767524986916)) (node (lf 106115557187765) (lf 123710025179345) (lf 126456051843126) (lf 106115557187765))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc22988130cb6199c2f7864f0646205c3e987610c091f4e35a87d30c59205e24087350cf1204e2dd85c90fee17142e381770646204c40ac5c10fa708ac0f787d2902715042e786ad0b9a120429d81cd101b1d842de480985fa0ac2389c48108c9114e40185d50b7617143fb88090a3e174c1a587130a5a14a415085c1037611bc22985cd0eaa1194406881188fa1742407c2930509203626084e908961124076829502d60c4c28e48039006172a404c8090b8d202e11b82350b0d20260bb83230a49200e2e288030b8d201e241853a9007200c2dd480580d61a3a401c32302ee17542928423100315042e747ff8846149215bc3f3056e0cc23fec1770a491fee15b83f28ff317241c5875e837716ec0dd85bc8fef1fdc32883cf0c851fde1e383c90c8106760bc819c84a7172412985c08feb00fc10781908fe7012c1a841bf837e16f23f8c601094e17f23f7c0a9018d1fb60ab815b01b11fae07e846c86df0dbc1a147e985f60bdc142473988521ce23f3c22b046617ca3f2c5b70fc7129c21c47e1884610e23edc7db0cf6129c33643e980320fb21f3c3e900360f9a3efc0b300b51f760de85bc8fb71284255866a8fb3012c2fc45b5868a02641a045a78006169a2d9c00f00f9163e06a858e8b4f00f42cdc193032204ec077458f825e03b2005c5a70015160e2d98582800316d4000458b8b6a166a005c58f001516262c4800a8b07162c00540018b0600023ebc4230d311e9e23987a688b710a422d47d5839e1c123cfc2d90f3d1f4e05e81c104a11f461b6841485e71454179851c8f9f06e434945918622106a25dc4b90976004a00bc591002d1f36099811a8f970a9c3ba45ad873607ec2aa4033806607ec0c0458d801616b42c647c9879e0c8c1a547c78942154a3e2c38d0c611bd615386f48aff15fc0004147828e05140ce47c38a461d823e0c38d0aa11efe16e84d28f7b028c04480c68f7707b42a947b98956154a37cc3230c61134626286f8899f133c00884d08f6f05e411981de848f02c405a8696848b091c00c82448f6b012c1a747b38a4211523d8c2b105de0bf428b47af87760ee400943b7876a0edc009421b801e004410d47ad816a092226cc30d09b211d425084fa8f57064c0c7809700851ea630a81f10c510b8e17183128f4f108414e47a5863a1d7a3d1c17702ea17c23d0c365068516de21084230ce516462db85908f3f0a04164479d82ee05fa3cdc4a70aa11e661c485508f2f02f412847958ae21b923c9c233033d0fe605e83f88f231084292478f895615423c6c4750e151e2e3be851c8f13108c21d404f833e013c0ce478788fe11223c2c2330ea11e0e25085508f030a4c224845d05091dfe19187608efb11bc295477b893a15423bcc1f30aa91dde26c8775885211523b8c02d0ee11dce01e81948ee30a1c1a2476f817a0fd23b6c30d07e51dae14683368ed30a3421f476786361cd23b2c1ed0aa91d8e18d834c8ec3012c1a6475f851a0cc23aec4a708751d6e18d83308eb30c6c14683348eaf03fc236475581fe11a23a9c31d07160cca380c0bd0e011ae615386b88ea305e40cf474f8396063a3a6c46f0a510c96192857a8e970e5c2a847498ad215823a3c4830ac614ea3a2c4a70aa51d0e0bc85248e83154c39fc1ed031d16e60db852c8aff16e42bf473d861a136c27d4253817a094a2c3c587002d068602581a08e770c3427d46d9806e1b6239cc4df08ad16162c2800a8e6f0c6c2bec037066515ee2be857a8e6b0a9c1a5473383f21552398c03703010a761468438843f0a0416c829c843b087c006821c8def0c4437b46bf842a1afa397c2e305be1122396c4eb01fa119a388c2af0e211cae03983868e530b9414b4727855a1c94232836109d613a402b801e8e4b001c156872388ca1c8623484eb02051c7e32e83670c891c762e884790b951c6e275851a8e3311cc2e647178422064238ac3df08291c4e0e1852c8e2313a4232470f893a1122386c0f303651c2e15384548e130714296470783e2077a382c1ff031d1c0e0f981de8e030c341fb46ff836e14f237ec27f05651bee0e5853e8df3130c00946f789861472370c4c70dc11bd626e86f388421152378c42109ba11c422b46ef847206c2376c159003d1bae1c683f48dd3120c29c46e7839614f2372c1cf0a791b8e1ec835c8dc31324009445b89be116a36fc0b5049516562dc85948dbb08440e482728db70a5400946d986360cd236bc1cb03611b560f885548da70a3c1a044cd899a004a368c0d502351b3e1b386cd8ae614e2365c3650a7d1b261b2853c8d8f073c29d46c5839206c2361c3e506c11b061b386a68d7f084c00946bd8ace14f235dc4290d73137c22a46b7871a1552152c2a508a91ad60e6853a8d67073429e46b1890214e2357c1cf0ae214ea356c4290a491aae0e581b28d53120c353c56f0a711a960bb81f302fd1a8e146843c8d43108421d469f832a1a76107869b841a004a34cc31d0a491a5e1b2835c8d2b113422582e7098a004a344c44d08960b9c14b40f785fa03da24bc423094e125a07bc15d003d03d61a6804b0bf5013e027804d01ea03dc34480008d27012c0cf459381da113a2c3c5930b03002c2c085868d23136422b457b8af60002347c001001615ec2db85848d1b12ac345c1f90aa51a2600b857f0b72164a343c593002d) (ReplayFast.packedGroup 6 0x4a10cc00f001a13520b2c2a70f6904a610b8219002502a605480c481c3072c0d740cb89ba11c421084ab0d4210e437885510aa613f409480cb05a6051404385810b1a168c2ce81650d160382432c36506b5218e0f9818090c302ac02c48418ae2210242fc343068a026c36d469b8fea1a6a348c4290d212176221844505d5212627184668e2b0c3c38a470986be0bec37e445386d21aca1eac6ad0c6d0dce286841e85470a543c3427d879e19120c2c311083d03460b5827480d70094020406382d61462000c82508a61744151800103e61de42a9839109421c242e3400187e20f542e983730b8607cc0bb87790aa607d40ee81df0712021425684ab004216342c4837500d6167429280d101c60004352818504fa00b43d0806306a217121eac3f103e605dc3bc855303ea07740ef84ad095602142c680210b3a0dd429280d101c607140bf42a38ba208cc11585bd0b822124405836906ce170c2e283d50545033e06780e286e707cc0bb87790aa607d41b981df095a021401048578a8e18a2405c5730d650f561ea880a86e707cc1b942a386360d2c151880b8ef207d41cf839d101521562a3867c8dff006c02d4453904a21242ea84530dfe0d9c2e283cf06151bfe1e1856510ae17042a186ff0b8e0f3c2e288550b8607bc42cc1770e61215e2b281770d6616f411988590aca1acc2de83c3008a012c1ae85c488a717440bb84530b8207bc42b83690b86216e0e0873090af174422985c103de05dc2b286ff030200b41c78843806e170a229c56502ee15042e7845306d20d9c2e185c506361ab43b085250b9a16f421188430d69114e2b285410b9e05dc35985bd0466215c2e286cf0a7a11bc0db819f008a1b8c2e384530b860c7435685250b9a108c421c4810b95114e2b2853d036e0ec422983411086172a42bc5650d6616f442b88598dfe067a42bc5650d66012c2de48558aca0ec41c7869708320094048804088a71594229877090a71e841a283af10a309fc14c484f87460d0a426c6ad0c8d212e15086ba88a70ec42294759806e1d62424c5d3046f08dc2e8484787c20f7c00f44cd89961332422c091083d0e3e1d8834286fb0df41bb806b00d20e3c3474843850e20fe211883b893e10e241cc03706690e6e15384550a3e0d2a05dc4830a7d0196186876d00ca0fdc1cd80ba83eb07d42578552904b00542dd481586821f1614082d905311e5e15382ba802b00542e4458b81a220fa1b9c77902ee0dcc0ef40338aa6128441d40158b16209400a80330ba215c440a40338066171c0f9855309421c262a385ce89c30a5c22742a589c20a9223ec6970f42009423e45ad8a8e19ca2d4c3650b2f120429f458b802a20942ea8567102902ee05d858689470a841ad864e88fb0d943d08341021a010413f8387001e151c17a82c8873312dc224430b8a86171a184c2330d250c1618584a309f50af6057802a846f11f42944235820211b2086c08b004e010200ac0150b7503e60fa855302460772050c22b00c307c43cb4015802a018407c409f872e1f12030c5c90b8e00ce1c68778802b00542e44023804202140ef40218742160c2d4401590720dc40bb80f903e600cc2e18015036e00843bc85ad0aa6077c0ee83990246160c2cb81c50ba607040dc85c10b7a1ad429e83650b8a008c03680a1013e0d441fb82a7061a210a010c1b7079217140e286c90ba500560bb81f30b5a1e740c0877903be077409080cd00420e642c4858d0b06162c2d0859701c601b43a28015021900ce41c80f9046e08cc11a822b0b8616f42e087090ba6073435a853d06ca171401985ad00c22114343406587320c22030c3c908de0a8c18282bd00ca0d42019c17703e601843438033108b07cc3bc8553073221142c04061879211bc151830503020af40308350908b12bc25985d1090a172a421c5d109061732420c4850d6920fe249810c80470c9c011834c907b0a4c1a0483b8a8e198241cc0f9106a172241bc2a307aa0d2a41ac3970ef120ce21185e886430bcc189431f863e0c842bf483186361d8208cc0d7023120b6400836110430f8c00f4801855e007a3c9c4230c911dd6242853a8dd30c6c292459f889a112406988208afb12fc227432b88fe112a07cc0f90a86175207cc0f90b750ade271846481f3172407c85c70b86094e1c5831d0af903e62e480f90b75060e195800081f303e440085d481f31dd415b85cb0b8e03e4237877108f6174a07cc5290ba60d9429e80f90b9a1ba441685d081f306dc1b2842302ee137c356832b0652060c39c845501ba0a842bf835f0b3e01143c981b70b7a03e40e681450b8207bc129482f837614aa416c49f0e791dc61b28538830710f43b8818290570f1c2e34829885e209e19485248eeb1dd441285ba8387070c295430986120fca412c7090ba5208e2268449104304f4076481f8e5e0c4a229c4530685207623785290ba5206e2948676902f14a433e4775856e17541b2853909021214237881707860d6c150881b078e198c32f854109ba1dd4330481b8cb2195426e85410eea195a40bc5bb02ee0d9429c88170712172424283f3061a174240cc30d0cf5205e1b2853d036e14e43d08453868200b4220818103da158215bc4530b8a1fdc2e385c906460d2c2e1838b056d204e3f3819c9007001c06986888fa70c6c1a544539006)) (q (ReplayFast.packedGroup 6 0x150c242846f102e063c41289b18c16184c4d7c81b0e69205e4c381ed044625340168983102e0cd43e3831b0c91205e31c87390c6d080e2a5897b003600741268445102e151c10149ad8d3a26ae0e4818e9037182c18d86088407001c14b8203103526a600d800700060e1c03e800f052d269e222801d000e151c07f829710370364008811c902f152c4bd8445000e11bc23f8297002200742a3811d01b203cc2a3881b0e72205a4bbc9770c69269606d85b7087a267a4d1c5d51343266c4cfc66b0c8a19a44cec2a70d75266e25485ce932b14a44ca49998a521f8e33e866f0fc61a1212dc25f04b614624cbc9970cfa19bc3ae8684932f06fc29749958cfa19bc2548684932716dc21e85290cdd26464c88987930e1a0a4c8c5b7131f1f6c4c784390cd6191444d8668931f19d433d866d0c962604379498d8c9e0f24333498b8c960f243314989854e19224c3c64f0cfe226c33c498593020d2a4c1c6750e7219ea4c0c2a70ce920ee341867f107619c22dbc5b70cd610a4334497f8a521a12161c2c3052d25f6335873d0cb925ee003829a92f3032c32f4977872e19724bac397066125ce30186010bfe13642fd48c38bc617bc2f585e9118617724b8c2df052d04960928020846319e41c886548447003c0088222845f08bc1188686830b15d40c2496f85be0b9420f496d8eb60cc418e8640900b014c1b0406980d220124b5c1f30f8d01061a285b5008125a620083fb0681259e01b860710c618b24b2c2ad0011258e11f823d100125860a7851892bf08fc11e801e92bb06b4236895b89d22566275801e8273146c289813902d9255e26885168d6f07b435b4955820220041b0495380260a541a049518f56010c00680ee929f0bbc158494d81d2064a4a5c0eb1162113a4a4c14d02dd251e3d088ab012e0b9c009404f8a4a10ac02740a9883e02a420a46eb817a1baa4a2c765031d082e00085de822f045c00f420381fe1232100c2030402004a104c20b0412004a404c467101211a24a1c239035d0ea61d683a900251d76211875c8f4f0bec17f8756883b129c3d342e18832107417083149283026c110493f872e1e6a481c1b308d2240c233493d86ba24ee01280588fab08b4119862d0faa186a49cc15b020524de1d783b3002524d600186ab039600942cd493387921cd2498c2f505060b1a497c00500b5242e055890a925b0244062492b894217a2494c47f08cd249e2aa81db06f1249605a8914924705ac13c49218a2a144c0b58311076e1afc2b0491f80a60022181c49d0606144a0d2c23302f2069248ec8250bb112ee06585ea880f101c06184bb0a31246e1b3835a92330404233491785f61bb2379c4df0de524561ed801e8fc7108c3f14913854e1bca488c4730de5243e2ec81790bad243630b84ab0c21242e014807c921306f41148060920f11c42e84905813e18cc1c88650920702c407b490182b6007a465c05706b900560bd80148fcb06f446544a989221f9206fc4a901bd13ce045801289e313c400e84f286fb0c741be48ad88f21cea431c17710c521de0e088768547130c151458b884622b21c7c363071d048e091858a8233054c08c48d585ea2352430c02910c123fe00180e90f5523f61cb88fb8636233a47cc19111ef00b419b48f5878e0e343b643f3878e0e341f948f3856211a2478c0d308d123be001804091db1eac4648003117915660f6855891d7121435748e9806e06e40c048e783e6154a06ac0d501dd239601681968ea308a43a848e3800e0ac2470c1750f9d237e372804091bb001402048db80b622f221dc4a708461d1421d88d983da036c0c748d781a603ba46ac28305650a2e1ce828b0661234e240853a91a306f40ba88ca919f1b4419848cd83e2154a465c22d0d2523260c980250f55231e1c88782918b0e442a848c3872e1e0a456c47911591c3e146839106611b46143870f0aa1052e11c81c9001a2304045809103d609bc2a4814b0da2063a460c1c9032122fe0f885f0917b06cc34781b09177026439488b9800a010a458c193031e025c45848b7831e22d61028207002522ce0c9818f0896113404b82e7116304fc00941f78aa2155425681f70b0922be0ae824d003613d2456c49f053922ae1b2834091530ba404d801283070ca40c14089870e152c051808900f9111e2b08347088e0652453c3a309a916c600585b1096922960588058914700f401f807e9143025c020489f8e6a177a44ec2e70531226e23a86f09133023403e4897826a05ba44ac21104ba225204ac095018d22560488190912703bc0ca489186360592447c0570361114e2b98452911b0c8c2c0488b80ae06d2444c14d04ed0d36191834c8e1b0114386434d879e0d32443c3c70edd221619183c50699220e18d834e8d1f0564082428985121a3a440c04b034521fe1c8855490fb0c741c8833290f70e5c399487987221cca43bc1f90e6121d619183c50ec121ce0e8853c90e3040c23640498092067a2d2c233029305e4349400182f6000200bc149002d160e0c98255032907f62c185a503f921be01b886290db0f143b644358aa2149421a833090d70d9c434c5730dc91ee60f887b8884b1094213857a90cf106c29884168f13006c18a46f1854e1dda350c3cf0ec1168e1e787668b030a9c1e7834a89ab0d8c1a140df81be1e2225fc4bf097a) (ReplayFast.packedGroup 6 0x11f40ac815d088a0024044807d04fe0a44046846d032a178c4b28485137a0c54433496588de1f8e29487bd8c7a186433e864d0cee17b40bb89d28bc711b41ad881d090a16ce1b3848f914e117c00086150c26185c26c860e88bf17ac2f385e309b217a210fc54b043d095e2bb8519090d087e2a1821f0fc6080c2d9825708be0934457801d02b21ef424783d913d62762247c7e308be123c126801d07da12241b289b512bb0d0c49d803d12ca0d7a22fc7e3047a117c48a828708de257419e8999039a271c4be80db032626d24aec28712ba07343598259138e11bc4be80db13c5117e22f8453091d117e11e87e3050e11bc22f85b7132a263c4c349a58872267a4d0c025117926564d18365090d117e11e87e3132a1f141c3836f08fa27a400f846108be0c0416f8318932b0a1c4aec46f13310dbe4e5838684af16cc3f18227050e11bc12b836f049a00740ae8159029e1ef44f883d9134a265443489a112b926563f1836f049a00740ae81590f7a095c1ec89ec92bb18142f788e10c9d0dbe12b85b30fc608f448a821f0b66095c229823d0fc60a1c23789950aea0dbc20d8261003e13a44e1436f861e007a12dc1c90b35095e2d9821f0fc6080c12b824d003a05740a783130a3215c412d833d13c9096e3f1824d02b20574245834308da09fc004803d1369095e2d9821f0fc6080c143846f06de257419e89b307da0bfc178825b133215c428c8257136d26ce11e882092bb25744d989cf8ae21aca4aec46f090626621b7c7e306de120c2b887c50d1e1acc1c3833d13d10dbe3f1895d0f8a0e1c23e836e92bb08f4143846f12ba26524d1c35d06b6007c154c055055200224aec80112ba0d822d9c21f0fc60a1c2378249048a00740ae81590f7a268c2d983d913d6123c1b4846d0b6e27441a186ab007a016a2d9c01d07da12242bc828708de16cc1b286e70baa172c4e78825084618522d9c46f0b65272e23e83428b670a1c23683590b65268e3f182490f7a053c0ae801d050e11bc4e583d913de120c4d149ef8fc609240ae814f0f7a00744e583d902b227ba4f8c3ff080214624f7c01d13db0a1c23789a51329272e143846f062614642bb8483135317544cd85ca8fc7006c4e547bd843e080c00e801902ba05640a7879f070e11f41a187e313521ef41b48363090e26964f5846c8f7b1e7c1c3847d06860a1c237848f0f4214c429b87bd04f2023403e800505320ac4111846d134a064a4d4c47d048a27a44d449eb84fe0ac24f4c7a10a6e279e0d9802900b526a6143846f090e11b413f8009005216ce0d981b70b651f8e10f801908fa0d0c0a7815902ba0074143846f0fc627941b489c305be26a414c49e58626146412d8259136d1f8e10f801908fa0d0c0a7815902ba0074143846f0fc60da41b189e5135309fc4d449e5803a0ac44d4c46d1329247633f84df0cf11f8e18985190a6215da337c89b0c890c4e16f831281e303c40a0421f8a96087a2d9c52b0fc5087e2a1821f015a0a6a10fc5b3043e0e1c05a8249049a080c33781cd13ae0a1c237829f003e00441ed82ff13ca20ec07789a913b607b40c7891c907719c433f8423107527960e685710a3203bc12b89e3831e26d24f0c1770dd119be05a846f003e0f6c294863d0cde19f4342893f0cc911f6013847c93bf05e44e9c31b0d5916ce2d989d293bb14f412e841e93b71f6c2a949d393a605640ae89d988da12224dcc019003a26e41aa83ec8b6716cc2a1815d029e275c1018519053e15c42b7853300222754077818f10f7209430486070c36183c43d85d88b67274c0ac815d08da11bc143854313290a6e14d829f000a16ca4ebc2df053d275600780110441274e13f829a8407152c10149d19076273e3ed84390aa61fae31281f90bc9080e10189cb003e055437687eb088a03624e6c3530561272e05a80ad070e151c3cf47eb8a8e1faa4dcc23d035215e429e47eb8fd6080c3cf82871372036c23785cb132f16dc21e47eb84061e7c0ae8019000e000c143846f0532003c16f89b900fa036c1c385430fd60ac41ec8997090625f44e3c7db138e19c24bec43f12fa19b24cbc543091e036c0a7815d08de14642bb823d132d272608a80d8938f19fc24f8682938b20944178618938715d428c49c1894223324dcc9b9137f02d405683869373007c376815501b11e9e30886130196185a23ec08b00f9080e00d854b003a093412482031372111414a89ad0f4e11f41f183db0a8e26f623789be88fb151c00d801d049a1e9c124800308de11f44de848d08a626fe412860b0c26267430a49a7934e17aa4dec01d00360924237848513760c3c2ba841b0112098417c8518914f209430d447d8036007412687a7114e123423e8864914f11bc24288a7070e0bd41ad83631375229e08688a7137714a441286188f4f007400d80030a8e03fc06c87a7023a003403e838705ea0be43ab49b98036152c00e824d0492080c0038003050e11bc14c800f05b20b7c03e83870a8e150c1f183db05fe1e9c4d9899104b615c428c853d04ae0cf44dbc191136b20942df49b388de2652381c1770e0526a63ed88e70b7d269e2f382c38bbe226c2f44203800e0b0c101497b8852115a40bc63b0636192a101c97b088a152c00e801b000e0a1c1268249134e080c27081cd002226a41e183e307b6151c08e80d901e6))) (q (q (ReplayFast.packedGroup 6 0x277e32183970c5d27764ee85f4887f10fc2e549dd845218724ecc3970cbd26e631a89b90c7d271625588e69387032c31549b98c76032c31b49798cba25e433149b385f21e7a48ac3dd12292666303822d0be126561af8993804a0022487c47d03291e8e3d1890e931f08cc2fa49618cf21c2c32748db89d605a44e148af870e105c051836e914b184411586249043186c115862c8f27095c2aa879b0f51018e2a5806282cb19d43258603102e05923b9c7730d371a6c26e84db0ce51dce27f86750de3192c3e5867a8d3719d426f867a8d1f2084432468582aa053c0a0467d8a5219f2340c7930c8919f633e86810f061a122d9c0b1003d14ae30084a10c05018e2a3806283870ce4394406383860dfc031421f874e004a0d4c6430c92191c26c864a823f14ac4c7855080c7018c22281c307120a1c08f800504fe0a4c2a181a9103a120410f85b304c21d6c10545b38b660d6a10fc203043e09140e588ec8aef155433f864f0cf21bc4341452b8ef212362f587830bd10c6602181948353047c0e180050a86018c149827f088a0b94237847f090a06a44e888a506c1087e02185828353087c1d3801307120c64207840b081a27440ac8361016206a4124816b04f2098e0f685550ba9087e1e089b50407026404d8194823f018c22281c305ca0e2413183a3067e0ce41d58203103a120408f8245043e160c159835b1379047e222811f090f209430a861b0f06185a08fc69b023d087e00d821e8407070c131833f00c60e8c222846f08fe12144da82030b060912101c3a3136a0b9434d83a307560ce4101831986b62742101c2b300360bbc10143138096182a131c7290385098630480010bb9018e2a3806284bb02b412dc02b001109660f981f10bb5095e30886d50c49018e0e1837f00c5095634e8196840709242bb815982ba258208fc24501e315e4373406382b2018c0e182e510a2080c19c835b07560ea419f83a307120a64003825504ae0c6408f80f1115e21c2078c6b304b6098c12c80f084af09241228579003614f427a81a713b1095608f84830d1e095c0b585710a7a1b9412a80f084af092412280b10d56209430a86110f36186a0acc1c3040611bc14383ab1331018e0e182e510a2080c19c835b07560ea41d18389050e007400c815d02b205540a7831304ba0014003846d04ae09840318319938e15444c340638ae2018a130c2450912146429988da84af11bc24382571326018c06d831884bb070c1728298843f0074126420383860b9414f41c38a8e070a0ebc8b50329070e2a58543038614ac10f844504060984149829503ae1214240825d049a0074004879f062a0acc3b9848d132a0fb41b4857313b926563d08365004a0d7a246c48106de21941b489bc84bb120411e869b08a626f41b288211345075e10f8261052a0a4c0e18445040611bc0eb80090ee614a430c867d04ba1a120ebc21f04c20a5414981c30a561114101846f08fe075c126801d00120acc4ca8773138a0f6424647738d3a1dca4cac52b049a00743cf836f070e0cf4014858306c212320ebc21f08fe070c295846f03ae26cc4e8469b83921a6c0c7431984b205020ebc21f08fe075a130c1c3043e1114130881d090a120418c8995091e0f642784995850e073c0c781ed0b0600b449283d90f7b1ef44c383350aa6230e40b831b118524962e485d5105f15541cb86390f8e18ea18cc52b049a007437e879f070e11f42c1831909e320bc27885de905f1e8c00087e38c2a206c2f6c6ad0c2513c62ec85d70bd217744ef85e6891b20bc4ca431990c20d82130c1c3047a14ac10f84450406207424082a904c226cc18c892513790c660e688ec84c31204082848509e207341c389e7070e007c1308367117a242c1ab800f06320c02154c2d905020a5a130c35d05520d6a12ec68112d617b20ebc21f088a14ac0e1820303ae08f4237801f13760c3c2ba841b04c2030c12e89c3117a0be41c2c90b070d075e4d681c905b2064c23e83868387150c0eb852b04920074101814f02aa05640ae821f088a070c149829500121f8c1a189cd070a00ac1aa846d07da27c41b4848c8fc700f401d821d0282004a0e1c1d7078614ac1248159048a087c22282870386121424087e3137226764ce89d38c3600042f7499d933a082c18d834b054e1732105c20b0c1526e635581cb008a064c0c7802d03da1d8c31f864f0ece19e23b1c763133b18e4304861d138218ea3b1c3350ec6154c40b88c3894219223f1c159048a0f644dc86ab091d070e295824902b2057400e846f133a070c4f5846d0fc5070e4ce81d70a5609240a7815d003a0f6418985770a320f6423788251186181c0e18618933b14ac1248159043e11144ce49d18a5226524e5c03900552676122899d119206ca0ebc52b049200743cf820302b2091410f83870a8611f40eb8343052627a40048029036626760db852e932b19f4326899d0ced14be237852f0ba5263e30a84a10c2d259640d860b0be2059430947bd8c7218bc31b889b0c75178e30f8627113618aa295c01b0f3e26fa0ebc245043e11141018249003a05740ac879f070e11f42f18005005206cc0eb89eb08da14ac27086ab137a14dc29982df082914ae0db844508de14ac0ca89d5052d14ae29587bc83af11141ae8537052e27540ca81d68bc7092400e879f070e) (ReplayFast.packedGroup 6 0x152c05084450502021c031846f13a20b94002827f06b6122c1c4868f04c60342347c2e51376080c1e040d1874e103c20680d10025122e4bf83890bb21d9410183188173122c04383ab05020b94143846f01721a3c42888650a8e264205cc48b010e0eac14380b88917122c347c2931339178e240829e89c3121414f43e387c618221bfc551121a12ac4fa436f84ea14cc13742f78cce0aee30786d50c450a6e0a98a1085030dfc043c063133a0014003828104fe20742a38543010e0e1c2a5894905ee0dbc15d829b003600644c484f508de122439e86d710e10aee13f8281000a0a1c23784450902094448789890d860aea1b7c54b070e0224433891b05be0c544eb801b003a1114240890f020a284c27842f792920a04003854b000a022413f8293051e0bdc1b7447d80fa11f444c800d11250dbe244836f003600644c484f5144621c21b7c38708fa22644db836e85ef0da437f841684ab05e437440a38ade028a05cc48512e5021e2a58a19133a151c40e8007000a018c04380b904aa0a1c14f8011001e11bc07782f713aa286a17bc261138e1fbc0e788d884c3271c456868284ab1114240829104a20bdc2ea85c90b7e24943d481f10c56136431342518902123a05cc087000e001405c8287053e004424480ef001e09444ea831911a9094623787ef140221a205cc08704aa001414384450522007418a83d9078612044c382610bc6138405c81cb0dae064c0c78045005a07b43b140b9940216fc3f381f1017214cc3d540b9883e02e43ee825089c313844d3426187b20f0c17b84810416269c130800107c70c6c39a8612810f095400c801d000e0a1c149808707da0d9400c846f09120f8c08087bd01c2073450e43e392ba1fba043c255003a0a3c18a829300320a1c1f185330ae60fc41968371091223542ea846f13b61ea421d80870cd90f8e1b488df083d09561e1891514421a3c1f1846f144a0954143883b138e1cf40e588d887c70f8c1f2801e944b001c240810504aa03844de468f922a09fc003800505261a3c510848910e21f7c511c6d713691cf64e3882513de049439e860e8d1f0f943474a2185fe13d24dbc537136d178e2f18628943f17ec1cb85f4915b19fc33888ad0ccd27264e4866084ab09fc003887108de172414382550cea18dc4ec876c934b16dc4d24a1d938e1f84338866d0cd617940fc86249033080440c80129433150c50c4a1b863226d250cc81d1293151c2418485050e252250bc1cf1369237e00283430122237c0624a15894e2332487c899121d284e4ff81b4834306842fa48ad89b622b2508c14d028120660878818941f0bc417f8518933b152c4ce4a0d8ce6192434d870a94171804418864894130bec17f846c940f044406c4a0582ea16f2499c9330cc11f462ba87d093f727ec31d41f983f21f1a501c56f0911280629b87aa93930e5c31c49a99392007a4cec543014220744d4899c8fdf271c3f749a989060a1c237897d8a8e26a246cc9db11b225f24ffc98900b526a64e385cb0fc31f842e7499d814226721f4c01d07d1267614389738a8e252623789a89217032c30848d58906151c4e3846f0fdf27bc2df87e1000217923dec101035d10fe06d843e890f235c4ea818e8143150c05042bb8b9a09562e482bb04471aec15385c4814320742408485088a028414a822303860cfc12a83a3090a0e242a3848684ab1ef40e782548f7b0e8c1c485790dce14f40db854713f20dfc1ae85d5008a16fc3c2897289c300042df42238446207424284198b7e0e0e00085ba8447028414a881d088a088c17bc1cf0d3a063a111c0a1103a1204242844500c6088c17b854709c212041a1803f07060e141f283e312760acc1af4383890a0a5437f848108320e0a37fc31500360bc41b74419852a0d0c01f8013007a1204222846f015214cc0c781310012036407985cf0e72173217bc063103a111424284810142088c46a85470f3e006c17b82ed10ca1064270c33d0a6e064a20cc343007e031420b83838af2261c29e81b70b8a16fc4b987e70291088e36b81cb03260cf401e85470dce15e411189890832016a111c547070623543cf835b0dfd028640e8481090a111403184e10e520aa4007801105be151c05082230f7a1fbc247899d0902121427847ef890a07340d781b11292242c1378271070e15cc3f747bd890212143de84f1091e26761b383d907091ef624284810f7a14dc0d8890b070e0f0c1aa899c8f7b121424087bd070a0f6424747bd890a12044de87bd0362242c1c383c313391ef629980a881430b7c3948481090a111414380a1039e063c0c981ed0f7a21ac49247bd805a1ef21c2c38506b9028600789d5031e06dc2998537015217542e485bf014217024fec9d90c6d277e4ef864e93f71a0c1cb866293b3276433c45d98aaa09642ec87330c0d27e64c389f78aaa15443d484a10c2e27d636a862a93e705dc0ee49f185f60aca20cc3d906c60dbc3cf82f506b50b464968418824b185c00085ea810f12843e3878309b613f427d808705a204924f7c615000217a2014c029001124ae49585ea93db186c30783970c1127a6309822b0c4d2626059898893cf08b4303498981560e1a051c3dd070e028c20d481982ce050215dc6731032262415d412789fe049c27d49e58e6a17fa4f1c7350c5d1a4633086910cbd)) (q (ReplayFast.packedGroup 6 0x189446685470fb5013e00b820b12360a840a48547009e19d431b867308f212a2027c9070111005e0a4820b00c6005c2b980cb0cd21ad433684750c2217f40bc804e8197032c31b820b002e0a3432386370ae6018c36c86c70bcd032e10580170ae6018c35a814902c9005e0a486f1019619a43368645063611d400b40cb82921e9c0a480cb0cea1ee431340cb8292151c06546f5839614ea378c9b90293082c03186f1036e170c0a481cd039e1b3c3d186f50c2221bc2f246f58f46173437a85c48293082c2b7806302920d9c29c46f3814a03120a4c1490b7d08a60bb885a82931bc40a481cb0b8606dc37985ba8293259437881b70dfe189c2ff86470452052237fc5cb0b8a170c37a81790b791bd621086e88de7096442c46f18416018c35141bd845206f2351c56f0a7511ce30e89dd0bea18bc0dec179037a1a4a011c0f90045018630e89dd00c217d2110c9790ccd082e1108473041508862398547044111ce2e485d508e61a6e2e185bf0cdf0e5c1eb45d9872e1762335c54711c914de3d48678875712bc0c8819313aa0eaa298c397143e18744ee81790e0d11ce29889b486071084146847312261e5c21c84d7060514c603186ae895f009c0458042891f1e142de44558daa176a18bc3170c110f8e327898d0ecd0f5e36a85c080c306f403043178c7e0b0e36a861c80c7150c031429d8dfe22ba031c0630b99082e3c7867880c7018c105881d053a11bc161891b0a8e0a84092877713dd0b0e031829d0a8e123a105c29d00c6151c34d85d1058611bc10580010f961852162c8250416183c1e483e284c3021c1a040898b6e0984044845484c31a6c488416f82de2442065c69b019619ac337866c819713c406589811221088611089fb04c2032c4bb404f8d46032c31a85fd0c8a022418d8233054e17f441b804e802f0a9c39a883707ae005a131c4210ff908864e3855104c105be26e868282cb032c0b2408989ba19b203ec6830ce21bd43274063903a12bc37980630f66065c14e86f104c60d0429b85310536004c0b78387011201f4110801b031e0c5c42e416f85ba113c07482c500110226044838700fa0064056816f04ed1bc6237881d0de60a7425780630a8e0e241d4829b039e27e437888648fdf041407047b387460da41a044af8baa12bc2a3881d053a11bc26cc4d912361bc615085d10eee173a26cc5d10b9e13642e444af8a8e2074379829d08de12bc37885c5054e226c31c86010f070c6c3da46f18c2e19ec21487ee895f1bc42e282a7095e011444d88830c7112be0e584ae8de31a6c37844af91fe22f2256c4ad095e20ec3c144af941a192428f8932895b192c40b898b13091166319862f07920e6a0cdc9930b3504de09a81370329013e027834f0336116200bc4dd0c22189445281f1119a1b543d984af095a0e7c2c28459002e0772379c29d09111a8e4858616853b151c14e450b87921fca221c28d0d46110c19a44df81a60022251c82513da176214ec81d090a0a742b884a30c2619a43398679142a189a251c81d053a14c424285b708de137c33f891d0d761c2c25144df853a142c043881d0ade15c42988485124a0d041c48792853b2074242846f053a137c30986690ce619e441284a7119a1bcc31344df91b2207424285b708de137c33f891d12c2212c43244df8b9e11bc40e848511b2172c2db8949094e137c4a58915119a1c2c30f491589be11bc40e8485053a23642e585b7129224544a5c70b0c15252643282a1127f1aec2e748d9853a23642ea8925903a121436148d98baa207424285cb08de2074242829d11b2182431c8635122b2094379c1cf08750a7640e829d07460da420a83410a1a021a14ec81d090a11bc379829c91cb18fc30e86090c72285431a46f3903a121423788e512360a842e586f30b9d239647285c4921f001402c490d931e1822254c28d095123962db870b09be173a46fc4df0c912366146899a853b16dc33986790cd20a7431b48d58d261922458c0bd0cc10eae09d808d00250b4e16983aa915b04cc08e48718f0619ca41dc9fb13be27f444d876286ff0dfc12b478f8cea19a44fe878e8fdf205c3a186028f5318dc4ec83c08ecb0d1c2cd819301ca0ea23b1c9c90cfd1cf64d7860a8d871e4c4f689771392129c466861d127e188a347c2590aa5065e00681968cfb0fd415d45e38daa183a2bbc09101260642278c64b0196193a203c16909ce101a270c4c90426158211dc201047609d225ec60b02ee177a14ec4a70539122e3cd86728887036c47243c18c261b5431343ab85aa10e206ac12f01a90e962e283c90b910a7e4af81b0853700444a54281919a18aa131c03d068d09461cf839d0b09087e22184bd1161065e01f8196843b07cc4f940638882018a101c2430482007a0cbc3a9068d03461d2821e817303ac0eb40a182760892043c46f050e021c1728063103a120424185e3075625f2031c0b9010e0b9414f854301a2021c17280b909c2152c050827f000e0014222828100c6065c2a382030782087412884f10d3a0c62128c573039a1acc0d7840f11120412101c3a70406094210ec46f0712004c1e0821d063207b42bb421d843a13c413181b5035e14cc29b805b003602941704263853604120cbc91b06b60f0429b80990136065c2a3825081a3150c043838908de151c33e85470172) (q (ReplayFast.packedGroup 6 0x4bc08d416382c6129427e47a78c660a3432e443582f210d23cfc48105f11e5e211874284b30964312478f81d2113a3c6c67f084619c22bec0eb0af90c9619285248eef207c28b45a181ce112a269c2f50f3e112426985a08ecf11040434763810e150c267473d8506119230bc6830c2e18aa38bc6430bf606f430746178c06198c484861684b317f412c86108e0f0ac417c46ff8d12208c0768011052d1bc62b285388db30bd414182f88d3725442cd44018a76100429f467d893a11244e342ff8e5a007a17dc2fb05fe119233cc5510aaa12ac3f5440582a2053423343ff87fe101429c415782a6055c233452b855e246a0d0c1a10c5d149e158846481ef0be437680f708cd13d615882fd88d211940ad84f485f311a4480846485eb0be417a84648047119c17e8468802f107401183d90a96005a1edc4d30a550e7e38c85ca83df102c29c4123800e208a011c41d0a4e152c011801703de0f6c1ee8123073e005c1e185c30b8a0c6c11dc76113c9059e0b3823a8123024413c45a18b42112416e801287c70f8c323467782ea23a21cec39d0c4d1686226813d089110762a385430b4217542e1841d09170e5c2e4441d8b96122c2e5841d0b9d168633b85a10a9623ac4da45a18a96005c1e185430b41024e0b4823d012516862e485a10b8519de2a580170786150c2e185c10baa17241cb80bd0cf90186319863f00c21822339c51d0a2605440b6466f8aaa154c3b184a712ed19ae0ba88768c9b067c3c289e68c3314dc31445ef8d561bb436b45ad819617322d0c5d10baa0e5c3b645378cc21c0433d45318bfa180424f86028a5704fc11243f9861a0fe2049c27704e2024c06345218ae21ad2278c81f0a39138612180510dad134e007800d09a5136600680eb0d2912ee22780870895116624288ce885312141cc44038bce179425d85ee87c713c4322439f839e15cc405895f035e100c444801e84171a7413c41ef802e0f0c4d8812303de150c1f186270cf20e7c2a3820a87c7005c1e183e3085214dc28f89e287c7005c1e1839f0a621d9c30f864f0c9607c43e38458873f15bc24283e283df07bc313839f0a8619e2203c5b70e850e7e33488cd094e16b20f7c54303de187c3278645119a129c22c439d938618920f7c1ef0a8619aa091c0170786048c2f341ef802e0f0c3b341238bbe1d9c2ee402389b20f0c27081ef13620f6c1ee83c30046048c000801f0c8e18dc2b983c302d220c42ff81cd108208f42db840704ed048e21084290b86048c00041438e6a1912091c52b1082151c50540238a8614841ed83dd07e20dc40118619003e189c33c814313d21b54466839d073e03e410e858d0b42048a30cc37107860fc401184290a6f151c3b386488a571d9c32241ef8a5613641e181ef0e7914c6317863b09ba1e320f7c5c313c21712011c1770c3a18fc0f786d50456233416a80228a371cd430542e38a360b8c28a452b8c8e18dc18d87fd0c25138626c83c3002a26c2114c1ef0451136600b867709b210a442a44d9802e18f430c89e10c99128e24089bc83ef07d40fb44098606128a0a5c2070295101e2048406895b15d449044a9820220b2251c13f128d123e080880088eb15ac270445f83921c5a193c2fb13990c8619f88ba860704fc45440178a86005a12cc1bd0c8905963b085f2823f0c8428e404f809618ba00bc063009e005c1b3853f06ba06dc022811f0396123c2df411f809e018c00b83670a7215bc367854713a616fc00082590bb5005e00b8a170baa16fc0b285c8802f1754031853b002e15c42a3811f13fa21c433a411f809e018c00b85470a7615c426c80cb88ea174200bc5d500c6005c08f869b0c1e188c36a88cd071212741d580ca82cb19bc2e1411f914e018c29d887b0ae2151c0b2845f023e183c331896b0cc1047e1cb811e82cb018c43d853b0ae2182431985dd03e605262a3882e809f018c0278165029206a62b986c68293052418183270a8e06a222cc5470c910c9e031801706060c9c47e865f0cc611d42a384ac864f18dc22c863a864b0c9c192447181d222ca22cc4dd08ea1162181c063009e1abc0b242c585ca11220b2c04f00c6005c0b286b50ae62104162416582ca186c32785ef0c0a05be0dc85a482cb1e8c2a381650c5e182c2fb85df03e623a20b2c7a30fc61e8c0b285e702de17fa0b2c16506361e8c18186ad0bd10c0e2de816f84661f3a0b2c5dd0bea2434470404f8baa013c00b806302ca11c40b781cb0dea14fc1d5840d070e0aa42a3829b0f7e11220b7c5bf0b82013c0b284710a8e05bc181820b119a14ac0bc808888e3018c2b786f512ca0f8e37a83e30c4e187430f88910be50f8e37a85c5037a16f2181c8c3119909662f589c10bd1082e33989c10ce905be31d89c10c7105962e085bf0b86096411485ba809f013c0a4c67907c618fa027c537009e183c30583c91361013e03180170946013c0e5836b0a7d013e2a38149009e190c2fd831b02f20592027c397009d05963568660829318cc30e8317071214c44668067093a032e1c382a90891022629284290b9d01f60748688809f1b541cb88fb0c3d005e1058017009e246c15083670ce219e403186a702dd013e00b863f0cf219c41058063009e1a0c238807c809f193c33886790ade0c0a00bc20b0292005c027886b0831013e0a487a7009e) (ReplayFast.packedGroup 6 0x13e241856f0dea16f4241856f0a720da435786f50086001c391804f0a961b04015824500a60aac141800500ba14ec0db80c909d6007c0d2806700e601dc0f6831881931c8c150846701e601ea027c02b0ade120c36086f50a720da402180070e460a841f8804e816f0a344b683910b8d014e02184830ade1bd4003872305560a84360800500ba14ec0db853906d20fc401586af030e062c0778137027a145428e84eb09c60ffc2058413003e1584029854b009f037c02780618c0a1ed4327404f81be018402780b70f6a1c7a05bc0b70c821f641a740b7872201c2030c5f50bfa1c3c2fc4053848a068405b806700c21e340648207032e014a030c1a100c2032409c82078be622fc302413980a604e40cbc1f10f7d018630e863f0bea18240f880768087120c2b786c10d5e018402188f1090615bc37a86af0d821c8c030c2b1129e00740304043890615bc37a80430e45013e2fa862f009e0d34318413984aa193a06fc19701be18ba064c5bd00ef1edc103404389060adc2b7853b036e14e41b486f50d8200ac357800308d203cc06b80770272010c2a580c903431f9c4cc40c98342067406442078c22186c3a28614834306740d041a587ba0e1c20780b683431fc4302419d833a0c4c0d140438056120c2b7853906d21abc29d800302721b0437a81b70a9a069401684af0086081c11381a083f7194c32d84a70cad06862e381a103f621f419a8219851a19c20fdc5f5009e068a0d0c52301be06820d2c19503ae08140d241398272065410b8129034b0c443394139831202fe02180990ac101de241856f0a7606dc29c83690dea1b0401586af00ee15142df88130b7901de24e800304320c640f685530c0a1f54440864e80e30a344b6406189d204e2015c02b01d20cac260849d09061a540038689007e06540f685530ba900ae241802b00e215bc05f80610df601dc38982ad06d501de038856f0056140c3934061805601dc156802b00ee09fc0388483089212742b182a1017e15bc35781a50a960af403081fa857b1ddc03841fb8c0a07ec32740618e9601820d2c2bd0c9e190c3e0864080ef120c03b419781be1be205fc0710056120c26c82a30526004c22485b5007e14d4051c34706060642038c02b09061abc37a85390a761c9403b82a104fe1134224818b09a201c41b48347032e0e243fb809d06960d4419187d8813b190c3b7861e80e300ac24186f500ee14ec13f844d08921344260849d030e062c21482ab05060a8429c872506d6069423384eb0a0a007c05f809d05c601c204ec3a7014501c62a6865b00e21e6404e42e386e21534038809d07121f24327862f01be233a0d2c02b09061bd403b87250a7609fc22484c1093a0a840db86af01e606942a582bd0c9e18bc32080df058f0e4446742bd8f9217e431880df0f6907ee3c1863e834b01ec064c5f30c0a02b646685f080f7204c029c60b10361ed2015c48300a600ac37a8077129e0ac403d8103004501ee202871a80ef1c840fb402b80a6120c004802b0036006403b82bd00a2040c47940778056006400d856300a6120c00484d909a2004c22482d905620adc234810309c201ec2a6402b80a6120c26c86af00be01dc01584d1089227ac3d8801d02d901de233802312b1017e0fb84e90f3d00ae24180090072003c2b1805308c602b40e5810300be00740ab802b00ea01dc163854d096e126a056c039001e158c24184d90d5e165c0c888b5011a25041588327003a0bd41c3816d0a9a12dc3d840538906002438880ad00a60be400f80f7120210140ab80c90982134425b84c30072060c36082e3034a14d41ab8191011a00aa0d2c4830d8200e424780f30d5e02ec0db8353008a21841ac82070a9a07ec1c48781034606944f347818be6181436a85f0840f081c0f5435380560d7403b83ea8193145c28a856f103d014e241871109b21abc00c805302da1e0414b82bd103e255a056c48300121abc233846909d6200402986ab052e0af4268844901920a1c05642bd80de272a14bc3e106ce0d72064c48308921c4426c86af103e19cc2b180c9057a02ea064c05306ca14d41a98297001e032405b8079075502b60298245048e02d405685450a960d7401583670e56201431986670ca220de18e88ce900b00b419b861d110e18c23c0c05308c6040c41b88048e4f138c2418449136613ac274827f003e11a408186fb0f021c9c02b8837816a1b5a3c0c78106d501ee028807b0dae00ac4df803905ca004a3bbc56f0b911c5e2a58716857b0cac38880e90316002415e801f09d610143bb42bd80a60af41ae46fd8e121bf400d893a8fd70d7c1ad80b30fd520b6416893a905f0e24455470986ca1c2434b482d803602cc40ec6fd10c91fae49d8059068600141dc829880830d140208025000a1f8e34b89f106bd1f6e0758012823f158c0a8811f0ac214ec09a826502d91f3e003875d81a62022395c9050cb6199c1c5863e8b13179432982530cb90b4e0f6887e83f70e1c3958077003e03f4004418385ea0b220bec4ab0f81037e18e831b0c8103763ae80dd01be108c3cd874505a605f40fd85250b12060c01047cb839e1fd20a8c4f1003a054440f851289e30bcc27847bf8be605e434947a981fe1d5429981ae8d271a4c30f425188e618220fbc47f08c907d60fa825103ed129606b8102825f))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc25686c109d60bdc09141ef8906130422584490ac61b04021874703a2048c07f86ff01da09fc09d813503ee15840f7851c87bb208c09c86ff055627aa1e6c0450699048e0118469101227ac09143cb89ca139c00f43a786d61ac21c2c6030606192a1a9c2af05f621921a7c01b003a09221a5c08f00250cde1b48319068620f401dc03b00110a2e0e588bd003202c43f742898aee031a01ac31d10fa0cc4145803500620a22199c5471262126a0afc42b104d045e00f80fd022e13bc0af432781fa1fb4233431f855a05961ad83df02c904460088111116a07aa0b2c35f02ca0d6a18cc93712a50c5e00f83e106ba029420b43138896112407586da827b00fc1d9834281df04f407742f985f60be2183c5670d8d0c0e1e7877e85af138c00884b90a2e0b5c2a4849b02322122117c6130c4e06f42ff41478cb2192c3318683078a1baa024c17909f613f41838147045e012434342ff908a02a2062c57701890bde069810285cb05e434c42e3893a231215fc34d0c410af62418000806f00dc43e42bb86ce1bc2114c2290b8507be2b2850703dd0ac60e786bc850b0b9c1a0428385320d1212cc1cb0321095632b877f0c010946300858b0bf908661db856083f7151c3b1419d87160cc20cbc7090689061e1a282e50f41060e15087f282cb0d6405982f880ef00d4199407380ee01ca09cc713021724e423440bb87620e3c450856080f71e841a28295077d01b63b387b280c300341df405d80ee010c01584830d5e0174030865c80bb120c357802b00ee01742a580430a9201b42a7807b03f6154203dc3c70f3604e41fa406d8c4a221c329405d8306014c0e584830d5e06dc03b804300560aec02e83c70c421b54306405d8a9e15543c9820709c6119c079881307ea02f4303405380ee010c24186af0e8e01ec02982f700ba05941e386210176183202ec54709061abc03b874700ba00ac029804300f60bdc18b83cd0796061c33882190cfe042c30d88210ed60cc403685230d0e04240ee410b83da23e2036c5950c3620841b88031006a01b41988523063e042c0f1418780a6060e2a384830d5e01dc0158792817701dc36a405380f61d1c03b80430056152c2a480bb00a6199a05dc0bb0aa205961e3865a81770f1c0fd407b80ba120c03b80430d5e01ec319876f0c3901ee3a3848300ee010c357807b0176188c2f18053808600ac32e807700a504e645886288177120c357802b008601dc3a3807b01760cdc016855503da064205dc28d0ede189203dc6670ede18b202ec0bb06ca120c3a38077008600ac357807b0fee017409c86230cce190c32886d50c1e0c8c2d3834d0696011415086d70eaa090c004859b0db20cf4142413989061abc2e0804300ee02ec1b2807b0fee1dba02ec1390c46197402e866682731fdc2e3809d0fee1dbc191816480f702ec241874700ee010c01586af00f604e427484eb09c6060c003801f0b4e0d942cd833b0a96061c12c85d50f36173a0c1c3650b4e00243e789450ba904e62d383650272119c23284df064e0ac40c7801b0326152c44c833b070d04e61b2800708ca119c13f82ab02720fb42d387650676152c23e83868273169c1b280190206061c19d876480f702ec1b2848300f61cf417a852680f700ac15f874709ae138c0cb40778056120c1c480770df6072c3a3807b06ca169c09c81830a8e061c15f819d09ae065a0cec46708ca03fc1418008832f173c2ea84970b95061e4ff89bf0dad060e03b81cb0e8e010c2e385c9071a175209cc077039600ac03d85a709061bec1b2805b0bde06cc27480ff00120aac232407b808601dc0e587470e56152c24186fb00561abc09c807b06aa0f9425481b28273120c021838900ee072c3a3872b0a961abc1d5802b070e151c17a8139036603fc34d8005030600442434139839600ac241802505fe03fc05880e0804b166c012869a80f7072c1f487ad01c21b5c07f819b000a1f7a03bc38900f604e42ea838900f6065c03b838d04aa01dc24186af04a20d0c1a0819d007a061c004419d817606dc09c802b09061abc003872d101203cc2a582590682227414c801105be05b428b84e30a9606840ce85cf040e1d12128c5f90c8209443104255871201ec0cb8077071a120c01587250f4222ac01e803f00121f1438882ff0b8e152c1f28384832f120c357804300f609541b2819684ab17042de83650b8a09461e481a58f861f920cbc6230bf6190c38b804b069a19420c3c27f0e4504e601584830d5e1d1c2b18137042e06242ae81290ce60b7c1a341378ac6158426486e1098e00fc1a38893000e0a6203dc13700f6150c2e1838b0b8d04de021802b0cba18cc2fd807b0a8615142a086510c1e1984064c1790fad01ce03d802b0a86120c02186af026e02b43198651063a01ca03dc07700f6010c395802b09061abc06481378c4a18743d286208193010c39580ad817a20ac1fa407b89061abc021802b0a96151c36185d480ef010c2e440738c661e9c19840618576014e3cd805280bb1b542a8860f094e014e2a48660809f19143af862e8087120c357856f0d821bd429c83690086001c02785450a8609442e385c50e460a841e787d2809f120c360856f0dea010c0038723054214ec0db853906d21abc02784e308ce03cc08184050a2a12742a3854901be018403d80ad0be5) (ReplayFast.packedGroup 6 0xd6a1e2c481119d0ef61b486a887730da4366430188960c4c07580e906010ed60e581af0d5602c4497439d839603fc1ce43518f6624dc2a680e506a10e760d786ab00b702c402d438f891e06d2054c36910d222ac09e80a905be059a0b8c547099d0506089814101b205340b843518226036218ac4850d4d0bc61a8870d08b508561f487ad042908362a3820c85a30c5400d82f105a10e1625f831285df112c18980eb007e0d0c1dd83a90a99059e18a82ef07be0d6a03fc3af126e0fec1fe8166807b153c3614009807a002203ac075001101be037800880f301e4004405580aa0022013c02700110016002807e8007000c03f40598006016202dc00300b50dce2e383910b850ca61e2830d10da0fdc1c6832886771a0c2f586030c5619ac31d43298cce02f43164147828e18aa180c3b3066d0be63ee85c085cb03a406c42cd90561722118c2310c6d053e13c814f04e50ad61c28658807311c401c8190829f053c44b426387ba200c091402381ee008c17d826284ef258c11f846905f2098e0d6895484a702d407b420d802e14fc3b3806d041a152c02084a2841b005c29f876706820ea42a1853d04a612142bc820d01d6063a129c01700da280a114c95b08d5025613c8271014e025210dc2510c05084e00d80c107c20b820f7c39d0c59050e2dd81378382170208fc61d12ce176a05fc5eb090e179205dc3d50c7102b632c82530bd5024e316861d0bb2188a048c11f015a120c04880930a8a15042db80bb0c261ff42f340bb8a8609dc2b180bb0d66086c1b283690fee151408f80930122227c28d82630285024e13b80bb039a158c3598543015a047c114821103de15843a78213017e235c49a8092817709dc09b8563056a02ec37383650b8502ee2a2856304ee0ad409b80ad0906170c1b280410e12015402b80bb13690ad62a185c7015a120c2e680910b02171213bc5bd0a8a02b4241811f0a82024424b42298ac6047c114421b826e170a10ac1b1035e1f7c00181048427103c1ff41df876a1afa09bc30b065a04dc0ef828d015a120c237811f0426072c47680db0a82265a109c545015a120c08f82130b7a0b942df42138a8216da0efc11f0b9504de08f85cb01220a3441c85ba8257073c108818e81eb150c13e40918a86024413e40bf802200341de84748127117c0f780bf0f55024608f85630676086c359809108be084409b40918a86086c19d85630d660d942a081cd015a120c23780f50c8e192446f8091047e06bc079897a8123086c19d81cd08a6158c0568483012604ac35f81df08ea0d1c2b080130a1e02420efc7af012a084a095c4c7077215841a388a100062682049c33b0436114c2b181cd0126007c2a186b306ca0f9c2a085450a46147c056848308de047c14383390f8a0dcc2b081ed042a1afc06382cd051e0b7c15a830109ae142413b8227134a267c21e85bf0256077c0ee80cd06520c8c385865486531904194806886e71434263850110a20c0210dc563067602b4241821b06ca1b9c020870900aa015c20380bb87620e3c05d892d06e5101e19d821b06ca158c373817e86d7191c39c8648867702b4241811f08de150c07a85c50a820d9419d82a1127e173219dc35b06be1fac059893b068908a60e786e50422064409bc33b026d086e2a185c501eb0c8c2e340ad8a86158c29c80ad06ca0da43fb853b0452072c2e385c5064603d4191821a86130c8c3cb42298ac614e4056836902ff15144da40ad8ac614e429d85410a8a150c08f822906ce05fc0e581cf0b8601cc2e380ad0c220c242fe40ad80e6171c056828d06d502b62f985fb071602b21b5c309033a183a184c31d080d05fe2b1853904520d9c2a1811f02fe09f62e3831d0b8505fe0bf85c30ff2171a0cec31d033908a61b585c50ac614ec0db85450b7e08a40e687a3061216f2114c11f0a8a0dac2df827d0452179213ec27d06d7150c06f85630a720dac29d85410a8a047c0e580430b7a125e2db87430b7d102e32288310bf90bde3b08600845308a4312427d8b8617143ac85ba8447088c2e741c3906617920bfc5890c690146028800882a309f4329411f890a158c29c817f023e1214260844b026a11242b182f70a7603b40a8800704ca070c2b0417f823e1214260844b026a11242b18369076e158417b853b04ca03b4339800712e1047e26084850ac6147428a811f003205740ad85430892112c06d854505ee14ec29c81b709e21b041b4840b01be25c42b0800503da016c0da87a302fe17842ef86a10bad047e2608563090a0bcc28a851d0a820bdc29c84f709e20da4205811e82a313c40a8844a890f162c2ee447d92de2142049c0190125118e0d886dd014a0a22033c55506f207b403381ea84d7145c13585128857173c25385ca838b07142dd44298f8e173a1ffc3b70427084c49142498f5a09243c4841687eb0ec43a4410b821611921f2c211074f15b42b040d190c2134c068838680fb001c03e40bf831a02fa10dc5c7078a20320fbc76f0c5507be10886e10a1e02440c8411f83ee158c24284c1089615142b0821b03de047a0fbc563090a14ec26084490d6a07dc1d384f10e4a0994394856082a3054409a816c85ef13044758563090a136417b84f102a205b210cc0eb04310bde2b483b70ce615841888128807300e400441f78906130422585630d6a)) (q (ReplayFast.packedGroup 6 0x6e623d85ca830310ac2a8405b8366016c0d7417b926e13520bbc6ab00b603820b6c8b91325057e32c83910c7505360758339089d05261c687c10aaa0ddc1bc812d059e020c2d84137889a09fc34441298ebe17f2090c4c10d7e0fd207cc1a3068e0a54094819481c708444d540cf839622ca066c571100d00be25b839909c6151c24d82d912620ada010c5130a2a119c232830f080a238c081401585f6094a005c0010016170400a8021077a0da40f9817708a600cc0c0802d109e00ba049c369062900be0f981770066060435285bd0b9a171c3db8233005e057c10e8121019a01a42bd83950b32155c25880e2806706e42de402183e6008404980cf01f204dc41a81490066198a0a4c65d108219dc2fd4137804210cc06781f30a9e04da07cc0cf012600840f9854f0c6603e421981378a8e19ba07cc1f311ce127400b86350902112c06d879d036e234c2b88148819f170c0498021002e03e44e280cf0ae614ec24185d081f3024c0108017019e15cc46985ca819f07cc0bb80ce81270084005854f02f60764049861d002e07cc0bb80f90c561f1c42b40f98ade201c067c1b70e6102160bb8843030100861b98778801705dc399868b0456002c219842b026e1c0c04282d501f205ec0ec80cf06e200841f889b4819f1ccc345849d0456087408380cf001610cc215814d0e0605dc2e3833f0b990536127848309c6212415b833300220b5c0a6816c826f07cc43f85470b8d002e06784f90e6608ac38180850d160b5424e817701f207cc2a781370d4a06042c680db0b5e12d4248842b0656002c196832f002e1ab4118400b8d16033c27c8177045603e439982d50e0602142c685af096a0874249800b0b561ccc1158703010a1a2c16a8177002a14941f88375074104de1278136819f1ccc1158703010a1a2c16a821d02ee03e40f9858d0b3a033c192868d07aa07043ce43d5819a038a192c85b0c75033e345873305aa08ac381808502ee03e40f9821d07aa16342ce8585005a0e243d081c10d4a033407180cf09560c9432543d58382060219fc42106ea1492067c437019d0ce619f833903250d662b08447007e13321a8c13b012e004a0dec151081505060de8140831f08440a7818f0512006444b43278c56180c0de864a842721fc109887c862f073c2bc411786ca21941af80b3022d0b9e07280d884f3007400c83ee818f159c0e7821104e209e40538895018d0b1e18e82c685a721d4301429988c6053c11f828885070da443442598ba2136c2e7424586d2116c29f423589021122056c5c706ca08d412c863b10fa0914056425991ea08d2109c02d0425091601682d304b108d61b385c8842f0d941b3848b0b85084e0f68258829f08440a7818e83df170439985ba8327064c075885f0321068e3d782170f5e03ac0ca87af01d60eec266833f089d062600884cb0b25057618185de8283152c2df40a98a9202a422a85be822307442cb40a98a921de42df407f86ce02a403f811107f60ebc1d9869710ca01ac4288344822302a438e841911560a1c0ae407f86ce01fc48d835f07c204440a0893b07b9044603f891b07c20f7c00f83670ee211bc0548425091204441d983b102e60d14143823509de28720b9c8dd11de2652088c36711561354496841f12de059a03fc3670a7a06dc3b880a902e600b403f842508d2122449682af08c20b8400f8359036a09042df811108fa22aa088c3b1022217520b9c36710a501fe3b8846f015201fc143841902bb15242e585d1107e173a03fc02d06ce14f40db80a900820d042da82af055a0ec447781d11326084c34b801f00fe16fc4e9811190c616ea054c36702221dc429e80a90dce0ebc49b83b10912050442882ad08c20d14004818b140e0d420a0c36712360d7c1f081179276243c141411186ce044448d835f07be0f841fd801f09aa24ec0e586fb091204043de815d08d904462b2836710d2045c37d871d022205041c481730a9215944e385cb0b6e11d42ea41738b7e175436a81ee828322ac37e84d482230d9c08b853f063e0abc08888ab09aa0a640c5800905be0c9c18b411186ce0c7c29f81b70df6159409e886907120e8c1fd83af126e1a5c14c8045000a0d140c4818b001224f412381110b7e06841a8854d01e6050424e817306fe18b20b9c1a3119a181208bc56506ce04f408b8969068a1ecc1a08697000a0914234848907aa0ab4230801f02e600241208350848b1ecc1b3813d0d2e001449e8247091205ce49b8565055a1184004811106a1045e237856506ce21a4143885104fe00441d782df05ce135422d8009098e0f7c1f08359056617bc2308173022e15244d489c7087d045e12281170a99131e1b3813d10d21a5c379886689731544256c4a10b9d12a609981ea845b067c11685c0894f004c49b841505be0d02251ca050a4905760ae85b2892f243c159443987221b5201ac391006910961b3880a80630c6c14681f508720cd40188424890f16f429089cf08de120c1b285b70b9a173c35c85c488eb10e42a88287105d11ae215868a88d30f84465445b810e1eca21ec3650f29101e0d6846c87d301e40f543e78396014a1eec3af0f4104be2ba869d04e609c4061816b002502ae0ff814b039208e437781af000a07ac0a980d7025e1c12002c0050156000a002c029015600121eac363055e) (ReplayFast.packedGroup 6 0x3860848110815301cc05483670292171c18a84190a920e4425c85d0815317140548149065a04d42e383910e6e047a054c1490b8e02a424080e1006e177c08fc88d0bcd00de0a480370b8d038605484850292171c039832d0a9e10940a185bb10f2047c2a4814e815305242e3839100e603d407086c102c602a4246416380e61b0407a80010b7e152443c814f8c56231c31440e180e603d40a485c707220c7407085df079e1d6c2a88287093a08d439a85e681c303842e341498a9607042df41358902098a084c4810d9e042407ac5730d6903be1b880e10bb6177c15b85d681c30e4443c87370c3d020e36a85be80e70cb407085c70a9616fc00b8073065a020c2e480e10b8e151c00b84810a9616fc2a783970aaa07b40f9848d0aa227dc33e81cf03220a1c47b40e1810617241cb831d078a17241cb83c7063a020c21980e101de1db43fd83f30cea052415c86ba81df172418e897481c30c7404185c9072e0cc424283970da1020e07085c701061722070c5c9072e151c0c04083872e060424885550aa204b418e83c706ee0de416780830f4a1db42d840bb8a920602044c55503b2076c1e0879104ad01262b88774808f175404885650112093c05f80e101de011c1d8836906820d0c17f82df05a1011e2dd85650a86171c02386e703960d9c02488ff11a622f4034c045069a1712024c5650a861b9c1b380df0b86159437a86e706ce072c0488489073a166c0168335051a172a023c5650a82150c2e385bf049e011c29e836701be11cc02481790a4a01a414e868080d3093c469827f045d01262fb8251079e234c4f240478b7a150402385cf0b86162c2e540478b7e15040bc8543049e0a7402480470b9d012615d85c4808f06dc2df80910a8209643a880470a86171c0bc882901ea1494218857f049e11bc240804902c60c1403480ba81df175404885d081c302fc2ea85bf0122000205fc5450ba902262ea85450baa170405f80ef0b9602fc07084250f460aec2a18541090204d413e80890b9904d61d8809681df17542a185c701de04ae19185c481df17542df85c1017e0384077812b0bca19140b785fc825704242e285430b8e0f3c11d410989020ee413140ef8baa170405f80e10a8615042b286b50b9612040778649097a2132077c4810b8e16042e640e18a86171c2b28091050621a443581cf01be042432280e10b02038c07786688213073c43485650122053c20780c3099a0f92070c5fd0c8a05443b040bf8a86171c2a085bf012210cc05f8283035221ac0e7821108de037c08480e102f204ac2fa853101b61da2084c86b035221a40e784330aca0244071848901df053c1ce840f01de0f92070c46f0866038434084430c5d03861e787ff05ed02fe21985430b8e15042df8091017e01fc1b484530f4617141918525084608b430040bf8b86150c2e3831d012215041468839086602fc2f44069893a16fc03480e1092a04241be837b07a60f441c9858681c316fc2b281e103c607b40d082190e9d02d60e6807f06ca02d402b828901c20d6c09a823d080e257c2768a20826b0d9402b80e106b61f2c0e686cb0d661ef43d4801f00aa1fa414789ad0d3a004c09a836e81c3258c24780e083d30d6c1af80b3062d04ce1b2813d03960c640f482930535039e07385a10266036207ec7710d960fec1ef83e1012e007c0ab80fd05ca07420a9c15309490c960698104862f0164487819a858b130c16242ed80261a7404c819084071204101407380e6209216cc42b1199080e2a5806281e3072c021825d11d902b605680f0812f22ac04b87a080bf1214015832b0b1e00bc2a6805f059203fc1a980b10406222a02fc02b0656163c076813b026a017c12183e880bf121402f80b10f610b5e048854104b10b4e1c483f885931d74225402f88fe00ba0c4c00f052a06244778346857f1afc1d340a7925a029c05281b0853302440e5856705310a7602587e5057d08b635e81b70b4905ce1b285a9062e1ac208ac0450459025e416870880d7007c120810d00d600ec04b811503d501ae0b9806b071e0aca145c1cb01d622da136c5490b7d02d61ae86ab0dae0d7c05a891684bb0da42b786e683d3015445e41e780120a2c497411790a2045a0f2c3eb10390186008806083af00241a141d5803a006438341bb8ee21b2c2b381d083571c0430f419380d20de204ac6e10ac21ebc0b5809482ab11e42e8413f855a203a098c64b05a6196208ec1ab04b503e63ed89ac81631c444ad8919003d02361d1808d05920bb400d8415082e09b4496408d87460a72040c1bb0ba501be15782ad00de002401f80b101d204c4226844f0032118425f82e503ce22b2037c2af055a03e408e80f7090201bc02a835703260d140ea8295088a1a7a037c2ad01f2047412d81e900de0d1c0478381010101be07c82af055a0a54037808c823b247c12e40f9855e03a44a68131032a03e42c181b70032091c0f289d5011a047417280ff03a90476006811d093214bc22540b180120cf409880b1016a0d72098c01f0dda0554172408d802603ac0ca81d701f204c409f831309761174199854c80df096c046806f032a111407b422f845e191a16ac5df0646178215bc04b11a20d342f0427f8b8a171c2d185c284a7177c44685e0846317142e3888d0b9908ae242821d89a20c4a0e0c00b0b75))) (q (q (ReplayFast.packedGroup 6 0x15e2a885d480ab0ba416d849a80931f04110404186ca061a011c54b004500ee04d8224804702fc2e380ef004600ec02f81cd0472250c37780ab01e6015402485490b5a01ac06b806706ca015c0208295040207ac00180738116023c3d04067874a0dac4c1832300ce0e34348406b80be073407780550076012401186ef128615242d680f30156041400e80190b8e01ac1b281e5008101ae022834d06d5017e02a80230076017c034c54f0b8e17241c68231015a07ba02fc0230b92171c1c680ef090a017c1b286fb03dd017e2e383c7071a1214011803b00be072c23888bd008a221404e405f8076171c1c680f50e66170201dc0230a9e171c07780550902152403480a107ce01ac09180ff0b3e0a4c02f849d098a134401d80750b92047412d838d00e61564044406b81de12042a482a3013201ac058813f1116017c07f84c5081201e404440a18a9e171c2bc8771028e12e41c685c880d303bc0e686ef0b5201a202ac02300aa171a035c48301de1b2c1218241034e036c00f40558a92172401ac38d0301008e07880e90b9603bc229854f077a0da424085970df615240118123020203fc0d3859f052600d41a18389097218ac39985ea806b043402a803b006a112a02ac7cd07b607aa01ac58f014207aa011c0ef06d2120437d8469006a0c7c0b2802300d6123c0bd81b501ce0152074c0ef08a6000408885bb01de072c08f8937066e03a445b8295115608c208fc011051504460778453000203c42a785c70bca0974334807f111a0f8a078c4330a9203bc2e381110b6e114c000842b01e209742f3871908ea177c16a858081e303bc22985490222000421983690a9e03c2088c369077a0554219842b03020e241a082870fc104261de807e81eb094c2f340f18806122437d40ad815a1752077c54501bf00c42ea40db855e08a2068c1c9035d02ee2ba8591057d02ae2a480aa816f07244af826f0512029414f40a98da6075a044c08903d5026617a82ca8113055c08d407788e200240514073835a240a027c6cb06ca01041a2818b089901360e385c080870724188830f12be04ba005c26f0a2209ca000c5c10002002c136400188d600c404980010b7e152402181f90b9d010e01880930ba100c62e18021865a008401881cf00e615cc02188d3002e21ac11840438b9601cc010803110d602dc0188547004201cc0d4846f039e10ac3b480db0e8100c60218073009a00c41b3804f0b8e152c37185bf0e3a151c03b842b008a010c010832d0ed2036c46481b703961e1410d407788562334312404f8722010c026804e80630134021832d011219b4146803102be25b2018c0430112013433680310a9616fc2a3871d085601da044c031009a02643128089009a152c2df854705b1026625588c50b8e152c02680430e3a00c42df854700ef00840e588cd087618a2027c1810a920dfa018c04d065a00c42e380df0722013c18181288063152c2df8077009a00c42fe87b90be500c62a585bf00ee013404c86250c3e12ac23c80308133152c2df8077009a05e446684ab0fca191203bc04300e318ac30182b50282192a026c04300420cb40388077090201f409c82a1009a180c04c88170f6a192a04cc04300e60084240832d00fa04e409b80eb0a9e02a42e3815f106d0136010807100ee1204196854f008601f409c813701d601cc02680a90132171a054c3670902151c37183d901a101362e2807105f20c6c05485c70a96151c2df81a10b7a05e4292864d11aa07d4218842f009a15ea054c0770133120416340718042072c038854f065a010c03980990902165c200840d011212040e5854b0a8e0eac269838681330cb400b80898b8e084c010407180e2120403bc5c10086174419680170b8e0e4425c8549087216fa038c0730042010c29c853b0dea0d9c0db82c70b8e152c2a385bf03420c9c2de817911aa128446686928087008419680730086005c2e3831d07221164196802100e6010c00b807700e2073c4358099008602a4078407180e20222054c3250d5605dc012407180e600840218367065a01c2044c073065a008402180170b8e15bc37388c5004201cc021832d002e171c1c8831d0a9e10ac2a485bf10fe095c21a820680ef00840398043065a005c2e38391003201dc1e5818080ef0cb401080730086005c2e3856f00ee073c3ca816901120b8c28c408988260c441054077803200740108073008615bc03b83670dce02241e1891b092e0d72044c32d002e171c1c8831d03020de42a480890b7d02662e38391063a0cc414681bc80ef0cb40108073008601c600b85c7072201c42e540378132107a01ac3df0a55008601b80210b8e0e4418e80a90221008601a802100e602a419680170a96120c2df80f50a8e10ac3474021804200d605485bb000216fc2a585c7072202ea010c0a901de093c084811f03b2171c1c8831d118a21fc096802109461794258807703f9008603981090b8e231443f812d093a02a41c8818101de15cc01085cd085a00d2010c6a90906138c1b38020823f171c1c8831d0b7e1de4088c75f0bc90426054832d00e6005c2a586a90b7e0d9c2a3842b0f46239c0e186e90bbd03be1968073021203bc2e380170a9616fc2dd81d100020af43514109815201cc1b3810902220e442e3854b083104462a7832d0cf20cea084c56f10e5) (ReplayFast.packedGroup 6 0x170c1c5876d03ed010624080030a820d943b8855b05dd00f601980910ba200cc2a08033012200c400085430b8e0f1c38e873b0b96127c30c402b80561712019c02b0062000401983a5008a019a019c0330902010400185d50002011c1bf83890092151c01e4049890207ec4554047800600c42e3838d06fd00ce0208032800b1754018838d000900ce2ea80210002000c2df85790a721dc410b82c28057011401580330a8e00c400185bf0a86271c12c85d50e3a1cec140402b8066000c00085bf005612042a185790dea16f417c85a48067000c01880010b8e00cc02380450a820ca430b40478066171c0018031000216fc0e583e70a8217542bc838d11a6172c36a817d0c5500ce019804707ce172c38e825900620f2400085c10a6e174424f873a808f16f42e3832300620f243b040338b8e0c8c01883c9101a00ac240803300060d3c3e482a105f90116048804180ba175201dc48110120ed409140278b36079c45e4017800e17442e081cb0002000c18680bd07ee0f0c166841d00c61b2a003c0910baa005c0138485000616fc3658001000e209200bc0210002000c00b85be804f02442ea80210002000c2df8027002f18743198017013e1b52013c091073e000c2df85d5004e151c2e38031071a0f5a018c0010b91009e21585b708ea172a003c1cb000d008e00189b48003000400cc031008d00061b480230ade14f40db800104ba16f400c801d800616fc2de878500961712000c0470002000c2df85db119a011c01183bd0002179c2b7809306d214f40db8539093a10ac22d801d04a5008e00185bf0706009c0118349000616fc1b4803b0a7e1bec0db85a50b7900ee240806d0461009e0118041004e171c01d85c48083000c01ac5bf0382011a013c371004600d401385c4806b0dc400180470a9e0be402080350c95010600185bf05f2011c2e081f10b8a0074214403b86d201b429f87b3052a0e8c41e884f00060f642a3808c806b00742a6402786d2011c2a78003027a0c640088167004e1532011c0230b8100ce1e686d68047008c00185bf008e2334014c4ab0b95008e03f8369008e153c001862b0c9601c409281cb0df612241ce859b0012029c1da81010046171c0b882448047000c2df8369008e0d3436a804507121b5c0548248803b00741b380030b7e01fc011813d063200440b38027070a15f42de84810e1205e408a402786ce04f418c80eb08d2072c37d8597043e0314099814d0226036420b80fb108d008e0018418803b011c1b3856f000200642de86e70b7500661de80470332025c1c4800307ae16fa003c0970712170404885d5000b020c001c54b000600d411840038006172c0018035073e152400280350122000c2ea8007085616dc23a4007800a024406f40058a8a000c01a85d5004226e4001807f000602242a485d5085600d402440038a8a175401085c306ca000c41e838905260d142da802311ba15142ea854b000a228c49e87e907d6007c49b810f040a03ac0f5877b0d0900160018293006a0d942da834511ba013c2a58545107a001c2a48019048e001434b8297015e0072002c0190036152c2da822b0a8a0d142a4802310c202940598005003b0efc030805f0236113c0c681ea800b24dc17085330535000e01a80230006001402c801b01660acc432400586ca1f8a001c00306ca00d42a48023000a01144c9891f068a0d0c013800d075a0eec04d83b30b8e17540f2801d023607ac113824b0f9600a43b8825f0d9500a601185490b7a12142e487c1125605d4019819e804f00144c98041002602e400289930082152c1b2834307120d14011802708de121422284410a8a175403d8029000216ea014c0350baa152440c884710ca0a8402b84ad0cf61aec33a402786ca1b2c0dd81d1077201ea002c365006a1f8a001c365006a000c0138029032d000e039854b000a000c0578696806b008c077803500de127401d808f090208d422582950526163c04c8365014207ac03a85a109e60d2c1a14075807600d4037849d011e03bc240844b0b1e008c11a8293013202840f585450ee2152c03a809c81430d4c12380f6813b0d9400280270d2e01ec1fd834281330b2409181d50205023e0378549011d00ee03785490076023e21580be807701bc24e803501de120411a844b052a0a4c1a8813b01da080410482c900761e82037c06f0a8a17542a5808f0b8d01be01180ef06d200d4070854b0a9203bc02383f1006a008c2de810900de11bc2e3815d065a026406e85ce8133171c0a8877f0c8901be01180ef06d200d429f83b903a100d607785490a8a175401a809900de022204cc49d08561204180406f8a8a03bc01a8283004616f404c83710baa15441c4809d00de06942e0409d8a8a175404e80ef006a0a0c1de83690046152441e848103ae0bec07e84f4813b1eec011803501de0a0c1de807f04f21b7c2a48a2106d2027405788a306850276077803506d2008c0f58153068211b450489ea81330f0c1e7806f8b8a03bc01a83bd06d2008c34b886500fe04f44308481063201bc18082050951023e3e085c8811712742158481062500d62e480350113152c2e3403586e203bc2a285d500ba15240448173006902262a48023074a04c43e084a104aa192203cc3a50efe190a035c3650082045c1a240678356192a02fc2e90509)) (q (ReplayFast.packedGroup 6 0x6000802a800b05a400f4003858a0bb2000c05500a600041088003005a13041f28049076d00060298003005a0004002812100a90016001802d00020ec40c4400180aa006402980030ada00b42a280310f4613041858541000e00a42b082bf000a00cc0008609063a005a000c053000615b401684c10062001c014856103da000404285ba805300b42608053000615b42a281df076e00a40b580c1082209c40ac824c8067000c029802d09820afc188856d0ac211fc46d851d108e09a405d4031805a000c02984c1004600c40ef83b702d61df401e4031805a000c02984c100460c2c2a0856d0ac20afc1888005006a02ec134878a800b0c44002801d030a03041348a0f006100b6025801880070064001817f046e16e402e4003803208dc2a285410616000c01684c10b92173c2de85c30b7e0c740bc86ad033a00cc2e6402d800615142a0830b0b96173c2de85c3019216fa00bc5ed0c29000e029805502fe0c2c22f81c9005a017403080030ea6005a030c05502fe014c0e480e3042215ac02584c101d61584176874d0589017602982110ad61fd404a405b92be010202cc1bf0a59015e271892880ab08dc00c40538032013e296804d0031012e0dc8528809303ac2278321032900de0098191000a00da023c57709a101063de8040808b11fc058403d8aea1474179841100790106447801e807b257c13a40358aea211c11e8169007a0afc2b08311006a00ec1aa81af04ce061201ec3fd0abe09d201ac3110aea06c40da826504ce00ec01a841a807705a40ad8518806b0c4437b8519141e11fc27b4033850e1e1a018c37107dd00ae1b8854c805315b41ff402783920a7a011c1c5003100861c385c680030004040401d80021f4200cc0010ba5005e0008664800f00040e9400580020db2001c63d000300142de8001003200cc2e3802300560a0c03c8003000a16f401988750b8d000e00380010032000c2a080230506175401985c70056190c47a864a800b006401180010506172400180210032008c01580010506005c2a085d5004e00a401380330b8e000400c80030a8217541c68023004200ac1ce81cf0506005c2cd800904f6001c00e864b0cda0c8c25984b1007a14942138004804f00cc2e380030a821f042ea4003804e00ec2de8035000600ac022800704b200cc2e385bf0e3a00c44e3873b0c9619ec184866c8063008c00c800700020a0c0e78030807700d402280070066171c00085670baa271c3e040358066000c01a854c804f00cc00180270a9900ce011801900020a0c2e48547000e00ac019864b004600640108001050600740e7803b0902005c238810b030616f201dc0070002150c011867b0baa073c38e843b0cd900ce00085430baa006401180210056001c14180330a8e1f2c12c808b002e1c7439d40338066008c010802b0002073c2de85cb090211c408582a10a161712019c5470a8617542558479000e096439d402180421732015c0070002008c00c81cf0d9600cc01d802b091100ee0108007006619d4000802300320a0c32f83650562175400e804080670004011801906ca073c15886cb000e000c2df85a9016a16f403581e9046600fc22e82ad08c2002401980d901ca004c02f803b0a9a015440a849a8077006401183650002073c2d48003000e02d4035803f03d20ab400486cb08c216fc2de823300660364072801300be0ea4130401d800e00640008023039e000c2df83c3008a00ec1b286cb10ca1a5c15883c7003a171c03182ad08c202d42a3819b0b7a133c119808711560ea401982e6808b006401180010506172201dc0010046006414183a4806b006401180010ace08440d183588043000401180190506172400385d1061a032c010851f08a200d426e82a50736115c01d84ff024e17540a280648043008422880070002008c00c8283039e00d401d85d50b8a1b2c24485d10b9200ac020c76d071a171a01ec003124e16fa01dc0070002008c00c8283039e15042b38307018e1b2423781610c96190c1868772806b0f0c000802300320a0c0e78003074a1b2c03182cc804f0004011801905060a62010c3490002008c00c8283074a1cd2003c0070002008c0e780530b99001e00c80070002008c21e82830b8a1724153850a800f001c000802311d600642a38486800f00040118019087a171c09580010032008c21e81cf00a6171c14180910baa0e9447580210cbe191c3b085bd004e016c06980068043000400c8023087a171444685c6803300640008023039e170c01085d50122159c018c18f018d008e0018035004500ae1b28001039e083200ec3c3078e080c2e34017800207343fa80cd090200ec07c80cf0626040414a889701460b7403b818d101e0aac05b40078d6e1d3a002c3c9000616fc191838d032500060008023000200ac00b8007074a001400e803d0b9a173c2e282a705e1005e00b85d5004200c400080030b7e170c2bc804106ca1b9c2de89090b81010600080170af200ac00185d5003a072c03486f5042a018a00bc0170a8600ac04880310ba21704022801d05a6025a00bc02b0b9a00c4002802b012216b400b8222800b15042e08547000a171a00ec2f9003900f601581b70396001c00e4033800616fc2de8179020e035439f81dc805700cc16b802b0066024401e85430082011601885c7078e) (q (ReplayFast.packedGroup 4 0x4001804e80030004006804b0a522044151801108de001c2dc8004800f002400f40038002000c005800f000e004c0b686ee800f2304003401391fe001a008c8b5000d003e0a58006801707240034009807e001a002c191000d000e0ff8006800308dc02c852d009a001c006852d036e00042ba804300060014025847f001e002400984d1058a144c00e84e9004e256a002c001000a012a001c0070022016c00d84e9055e0f7c022875700450006006852d036e005c02580250002001c23f800f000613442618047041e0bb401c88c1001612bc11f80150db2008200bc007001a14b40db87f500960a8c07c400d802e14a2001c00708fe003c0e48003000e11fc22482a900fa00a400688c1095e008417d83ed004f02cc013400d800e11fc224869d0e5e0a4413584e9001a256a014c00703921c4413b8040804b11fc007802f0232015a011c025000e07240d986c506c208fc247400f89b2001a006c051004d0026003800f001a030c1078036800b001c2ba81c900861fd426880f9052a0ebc3c7834705d60024160844f12be063413982710182001200fc21d000d005e23b85cc802315d40038363027a11a4008895f047a0f7c38a89a3094e0ebc07289ac8023001c02181c906c604f4068812f0022017c253803b108d001e011852d0031) (ReplayFast.packedGroup 0 0xc80590096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  intro h20 h44 h58 h59 h61 h63 h64 h76 h84 h100 h122 h123 h125 h127 h191
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u12 := (R (R (R Z4015 u20 20) u76 76) u84 84)
  have u36 := (R (R (R Z4036 u20 20) u84 84) u100 100)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1509,Z2467,Z4072⟩,⟨(R Z630 u69 69),(R u65 Z1673 65),Z2675,Z4162⟩,⟨Z942,Z2005,Z2886,Z942⟩,⟨(R (R Z1292 u58 58) u154 154),(R u125 Z2312 125),Z3320,(R (R Z1292 u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z373 1),Z1531,(R u57 Z2490 57),Z4093⟩,⟨(R u7 Z697 7),Z1746,Z2755,(R u7 Z697 7)⟩,⟨(R u6 Z1063 6),(R u57 Z2074 57),(R u57 Z2927 57),(R u6 Z1063 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z2351,Z3524,(R (R Z1346 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1571,Z2579,Z4123⟩,⟨Z775,Z1879,Z2790,Z775⟩,⟨Z1105,(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3136 121) 125),Z1105⟩,⟨(R u12 Z1387 12),Z2381,(R (R Z4035 u20 20) u84 84),(R u12 Z1387 12)⟩⟩,⟨⟨(R u12 Z529 12),Z1621,Z2630,Z4142⟩,⟨(R (R Z866 u2 2) u20 20),(R u70 Z1946 70),(R u63 Z2823 63),(R (R Z866 u2 2) u20 20)⟩,⟨Z1163,(R (R Z2222 u105 105) u123 123),(R Z3210 u122 122),Z1163⟩,⟨(R (R Z1453 u61 61) u157 157),Z2415,Z4054,(R (R Z1453 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1516,Z2471,Z4079⟩,⟨(R u70 Z661 70),(R u36 Z1695 36),(R (R Z2696 u84 84) u100 100),(R u70 Z661 70)⟩,⟨Z1019,(R u36 Z2022 36),Z2892,Z1019⟩,⟨Z1307,Z2329,Z3375,Z1307⟩⟩,⟨⟨(R u65 Z405 65),Z1535,(R u57 Z2499 57),Z4097⟩,⟨(R u71 Z721 71),Z1783,Z2760,(R u71 Z721 71)⟩,⟨(R u6 Z1074 6),(R u57 Z2081 57),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u6 Z1074 6)⟩,⟨Z1354,Z2360,Z3746,Z1354⟩⟩,⟨⟨(R u12 Z480 12),(R Z1584 u127 127),(R (R Z2588 u113 113) u122 122),Z4127⟩,⟨(R (R Z791 u72 72) u76 76),(R Z1901 u69 69),Z2794,(R (R Z791 u72 72) u76 76)⟩,⟨(R u7 Z1122 7),Z2170,(R u125 (R u121 Z3149 121) 125),(R u7 Z1122 7)⟩,⟨Z1402,(R u63 Z2388 63),(R (R Z4040 u20 20) u84 84),Z1402⟩⟩,⟨⟨Z590,Z1627,(R (R Z2644 u113 113) u123 123),Z4147⟩,⟨Z880,(R u70 Z1951 70),Z2838,Z880⟩,⟨Z1198,Z2261,Z3304,Z1198⟩,⟨(R u125 Z1470 125),(R Z2431 u127 127),Z4058,(R u125 Z1470 125)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1520,Z2476,Z4083⟩,⟨(R u70 Z670 70),Z1725,Z2700,(R u70 Z670 70)⟩,⟨Z1035,Z2051,Z2900,Z1035⟩,⟨(R (R Z1318 u89 89) u122 122),Z2335,Z3382,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u12 Z425 12),Z1546,(R u57 Z2506 57),Z4114⟩,⟨(R u71 Z729 71),(R (R Z1794 u67 67) u100 100),Z2770,(R u71 Z729 71)⟩,⟨(R u70 Z1091 70),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3095,(R u70 Z1091 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2367,Z3817,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z512,(R (R Z1610 u64 64) u160 160),Z2594,Z4132⟩,⟨(R u1 Z811 1),(R u6 Z1920 6),Z2801,(R u1 Z811 1)⟩,⟨(R u71 Z1146 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z1146 71)⟩,⟨(R (R Z1422 u76 76) u84 84),(R u63 Z2396 63),(R (R Z4044 u20 20) u84 84),(R (R Z1422 u76 76) u84 84)⟩⟩,⟨⟨Z609,Z1635,Z2648,Z4151⟩,⟨(R (R Z895 u66 66) u84 84),(R u71 Z1993 71),(R Z2853 u127 127),(R (R Z895 u66 66) u84 84)⟩,⟨(R (R Z1214 u72 72) u84 84),Z2276,Z3308,(R (R Z1214 u72 72) u84 84)⟩,⟨Z1485,Z2435,Z4063,Z1485⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1526,Z2484,Z4087⟩,⟨(R u70 Z677 70),(R (R Z1742 u66 66) u100 100),(R u125 Z2735 125),(R u70 Z677 70)⟩,⟨(R Z1051 u69 69),(R (R Z2063 u72 72) u100 100),Z2909,(R Z1051 u69 69)⟩,⟨Z1322,Z2343,Z3488,Z1322⟩⟩,⟨⟨Z453,Z1561,(R (R Z2562 u58 58) u178 178),Z4118⟩,⟨Z739,(R u36 Z1811 36),Z2782,Z739⟩,⟨(R u70 Z1099 70),Z2154,(R (R Z3099 u122 122) u123 123),(R u70 Z1099 70)⟩,⟨(R u12 Z1378 12),Z2372,Z3868,(R u12 Z1378 12)⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z1617,(R (R Z2619 u59 59) u179 179),Z4136⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1938 70),Z2807,(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1153 71),Z2214,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z1153 71)⟩,⟨Z1428,Z2409,Z4049,Z1428⟩⟩,⟨⟨Z618,Z1639,(R u36 Z2659 36),Z4156⟩,⟨(R (R Z919 u3 3) u20 20),(R u71 Z2000 71),Z2859,(R (R Z919 u3 3) u20 20)⟩,⟨(R u57 Z1229 57),(R (R Z2299 u61 61) u173 173),(R Z3314 u127 127),(R u57 Z1229 57)⟩,⟨Z1494,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4068,Z1494⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1510,Z2468,Z4073⟩,⟨(R u6 Z641 6),(R u65 Z1679 65),Z2678,Z4163⟩,⟨(R (R Z945 u67 67) u84 84),Z2011,Z2887,(R (R Z945 u67 67) u84 84)⟩,⟨(R (R Z1293 u58 58) u154 154),(R u125 Z2316 125),Z3321,(R (R Z1293 u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z379 1),Z1532,(R u57 Z2493 57),Z4094⟩,⟨(R u71 Z714 71),(R u36 Z1751 36),Z2756,(R u71 Z714 71)⟩,⟨(R u6 Z1067 6),(R u57 Z2076 57),(R u57 Z2928 57),(R u6 Z1067 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z2356,Z3546,(R (R Z1347 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1572,Z2580,Z4124⟩,⟨Z781,Z1880,Z2791,Z781⟩,⟨Z1110,(R (R Z2166 u105 105) u122 122),(R u125 (R u121 Z3137 121) 125),Z1110⟩,⟨Z1388,Z2382,(R (R Z4037 u20 20) u84 84),Z1388⟩⟩,⟨⟨(R u12 Z530 12),Z1622,Z2639,Z4143⟩,⟨(R (R Z868 u2 2) u20 20),(R u70 Z1947 70),Z2833,(R (R Z868 u2 2) u20 20)⟩,⟨Z1178,Z2250,Z3301,Z1178⟩,⟨(R (R Z1454 u61 61) u157 157),Z2419,Z4055,(R (R Z1454 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1517,Z2472,Z4080⟩,⟨(R u70 Z664 70),(R u36 Z1704 36),(R (R Z2697 u84 84) u100 100),(R u70 Z664 70)⟩,⟨Z1022,(R u36 Z2023 36),Z2896,Z1022⟩,⟨Z1309,Z2330,Z3376,Z1309⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u63 Z1538 63),(R u57 Z2502 57),Z4098⟩,⟨(R u71 Z723 71),Z1784,Z2764,(R u71 Z723 71)⟩,⟨(R u6 Z1076 6),(R u57 Z2083 57),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u6 Z1076 6)⟩,⟨Z1356,Z2361,Z3749,Z1356⟩⟩,⟨⟨(R u12 Z484 12),(R Z1585 u127 127),(R (R Z2589 u113 113) u122 122),Z4128⟩,⟨(R u1 Z795 1),(R Z1902 u69 69),Z2796,(R u1 Z795 1)⟩,⟨(R u71 Z1139 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u125 (R u121 Z3150 121) 125),(R u71 Z1139 71)⟩,⟨Z1405,(R u63 Z2390 63),(R (R Z4041 u20 20) u84 84),Z1405⟩⟩,⟨⟨Z599,Z1628,(R Z2645 u123 123),Z4148⟩,⟨Z889,Z1952,Z2839,Z889⟩,⟨Z1204,(R (R Z2271 u76 76) u100 100),Z3305,Z1204⟩,⟨(R Z1475 u89 89),(R Z2432 u127 127),Z4059,(R Z1475 u89 89)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1522,Z2479,Z4084⟩,⟨(R u70 Z673 70),Z1727,Z2707,(R u70 Z673 70)⟩,⟨Z1037,(R (R Z2059 u72 72) u100 100),Z2906,Z1037⟩,⟨(R (R Z1319 u89 89) u122 122),Z2336,Z3384,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u12 Z433 12),(R u63 Z1547 63),Z2541,Z4115⟩,⟨(R u71 Z730 71),(R (R Z1795 u67 67) u100 100),Z2771,(R u71 Z730 71)⟩,⟨(R u70 Z1093 70),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3096,(R u70 Z1093 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2368,Z3823,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z513,(R (R Z1613 u64 64) u160 160),Z2597,Z4133⟩,⟨(R u65 Z821 65),(R u6 Z1923 6),Z2803,(R u65 Z821 65)⟩,⟨(R u71 Z1148 71),Z2201,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z1148 71)⟩,⟨(R (R Z1425 u76 76) u84 84),(R u63 Z2398 63),(R (R Z4045 u20 20) u84 84),(R (R Z1425 u76 76) u84 84)⟩⟩,⟨⟨Z610,Z1636,(R u36 Z2650 36),Z4153⟩,⟨Z898,(R u71 Z1994 71),(R Z2854 u127 127),Z898⟩,⟨(R (R Z1215 u72 72) u84 84),Z2280,Z3309,(R (R Z1215 u72 72) u84 84)⟩,⟨Z1488,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4064,Z1488⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1528,Z2485,Z4088⟩,⟨(R u70 Z679 70),(R (R Z1743 u66 66) u100 100),(R Z2749 u113 113),(R u70 Z679 70)⟩,⟨(R Z1053 u69 69),(R u57 Z2067 57),Z2910,(R Z1053 u69 69)⟩,⟨Z1330,Z2345,Z3491,Z1330⟩⟩,⟨⟨Z454,Z1562,(R (R Z2563 u58 58) u178 178),Z4119⟩,⟨(R u12 Z746 12),(R (R (R u36 Z1820 36) u44 44) u164 164),Z2783,(R u12 Z746 12)⟩,⟨(R u70 Z1100 70),Z2156,(R (R Z3100 u122 122) u123 123),(R u70 Z1100 70)⟩,⟨Z1379,Z2374,(R (R Z4032 u20 20) u84 84),Z1379⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z1618,(R (R Z2620 u59 59) u179 179),Z4138⟩,⟨Z845,(R u70 Z1940 70),(R u63 Z2808 63),Z845⟩,⟨(R u71 Z1155 71),(R (R Z2217 u105 105) u123 123),(R u125 Z3186 125),(R u71 Z1155 71)⟩,⟨Z1434,Z2410,Z4050,Z1434⟩⟩,⟨⟨Z619,Z1640,(R u36 Z2661 36),Z4158⟩,⟨Z935,(R u71 Z2002 71),(R (R Z2880 u64 64) u184 184),Z935⟩,⟨Z1269,(R (R Z2301 u61 61) u173 173),Z3317,Z1269⟩,⟨Z1500,Z2464,Z4069,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1512,Z2469,Z4075⟩,⟨(R u6 Z642 6),(R (R Z1687 u105 105) u113 113),Z2684,Z4165⟩,⟨(R (R Z947 u67 67) u84 84),(R u36 Z2016 36),Z2888,(R (R Z947 u67 67) u84 84)⟩,⟨(R (R Z1294 u58 58) u154 154),(R u125 Z2318 125),Z3372,(R (R Z1294 u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z396 65),Z1533,(R u57 Z2496 57),Z4095⟩,⟨(R u71 Z717 71),(R u36 Z1752 36),Z2757,(R u71 Z717 71)⟩,⟨(R u6 Z1071 6),(R u57 Z2078 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z1071 6)⟩,⟨(R (R Z1348 u59 59) u155 155),Z2357,Z3602,(R (R Z1348 u59 59) u155 155)⟩⟩,⟨⟨Z474,(R Z1582 u127 127),Z2583,Z4125⟩,⟨(R (R Z786 u72 72) u76 76),Z1883,Z2792,(R (R Z786 u72 72) u76 76)⟩,⟨(R u7 Z1116 7),(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3138 121) 125),(R u7 Z1116 7)⟩,⟨(R u12 Z1391 12),Z2383,(R (R Z4038 u20 20) u84 84),(R u12 Z1391 12)⟩⟩,⟨⟨(R u12 Z535 12),Z1624,(R (R Z2641 u113 113) u123 123),Z4144⟩,⟨Z876,(R u70 Z1949 70),Z2835,Z876⟩,⟨(R (R Z1184 u8 8) u20 20),Z2252,Z3302,(R (R Z1184 u8 8) u20 20)⟩,⟨(R u125 Z1458 125),Z2421,Z4056,(R u125 Z1458 125)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1518,Z2473,Z4081⟩,⟨(R u70 Z667 70),(R u36 Z1707 36),(R (R Z2698 u84 84) u100 100),(R u70 Z667 70)⟩,⟨(R Z1027 u5 5),(R u36 Z2028 36),Z2897,(R Z1027 u5 5)⟩,⟨Z1312,Z2332,Z3378,Z1312⟩⟩,⟨⟨Z421,(R u63 Z1541 63),(R u57 Z2503 57),Z4100⟩,⟨(R u71 Z726 71),Z1786,Z2767,(R u71 Z726 71)⟩,⟨(R u6 Z1077 6),Z2117,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u6 Z1077 6)⟩,⟨Z1365,Z2362,Z3756,Z1365⟩⟩,⟨⟨Z490,(R Z1586 u127 127),(R (R Z2591 u113 113) u122 122),Z4129⟩,⟨(R u1 Z798 1),Z1905,Z2797,(R u1 Z798 1)⟩,⟨(R u71 Z1142 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R u125 Z3155 125) u127 127),(R u71 Z1142 71)⟩,⟨Z1408,(R u63 Z2392 63),(R (R Z4042 u20 20) u84 84),Z1408⟩⟩,⟨⟨(R Z602 u5 5),Z1632,(R (R Z2646 u113 113) u123 123),Z4149⟩,⟨(R (R Z892 u66 66) u84 84),(R u71 Z1988 71),Z2844,(R (R Z892 u66 66) u84 84)⟩,⟨(R (R Z1210 u72 72) u84 84),(R (R Z2273 u76 76) u100 100),Z3306,(R (R Z1210 u72 72) u84 84)⟩,⟨Z1481,(R Z2433 u127 127),Z4060,Z1481⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1523,Z2482,Z4085⟩,⟨(R u70 Z674 70),Z1736,Z2710,(R u70 Z674 70)⟩,⟨Z1041,(R (R Z2060 u72 72) u100 100),Z2907,Z1041⟩,⟨(R (R Z1320 u89 89) u122 122),Z2337,Z3443,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u12 Z434 12),(R u63 Z1549 63),Z2547,Z4116⟩,⟨(R u71 Z732 71),(R (R Z1796 u67 67) u100 100),Z2776,(R u71 Z732 71)⟩,⟨(R u70 Z1095 70),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3097,(R u70 Z1095 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2369,Z3854,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z516,Z1614,(R (R Z2615 u59 59) u179 179),Z4134⟩,⟨(R u65 Z824 65),(R u6 Z1925 6),Z2804,(R u65 Z824 65)⟩,⟨(R u71 Z1150 71),Z2203,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z1150 71)⟩,⟨(R (R Z1426 u76 76) u84 84),(R u63 Z2399 63),(R (R Z4046 u20 20) u84 84),(R (R Z1426 u76 76) u84 84)⟩⟩,⟨⟨Z612,Z1637,(R u36 Z2653 36),Z4154⟩,⟨Z913,(R u71 Z1997 71),(R Z2856 u127 127),Z913⟩,⟨(R u57 Z1220 57),Z2283,Z3310,(R u57 Z1220 57)⟩,⟨Z1490,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4066,Z1490⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1529,Z2486,Z4091⟩,⟨Z682,(R Z1744 u66 66),Z2753,Z682⟩,⟨(R Z1054 u69 69),(R u57 Z2070 57),Z2911,(R Z1054 u69 69)⟩,⟨(R (R Z1344 u59 59) u155 155),Z2346,Z3495,(R (R Z1344 u59 59) u155 155)⟩⟩,⟨⟨Z457,Z1565,(R (R Z2565 u58 58) u178 178),Z4120⟩,⟨(R u12 Z758 12),(R (R (R u36 Z1824 36) u44 44) u164 164),Z2785,(R u12 Z758 12)⟩,⟨(R u70 Z1102 70),Z2158,(R (R Z3101 u122 122) u123 123),(R u70 Z1102 70)⟩,⟨(R u12 Z1381 12),Z2377,(R (R Z4033 u20 20) u84 84),(R u12 Z1381 12)⟩⟩,⟨⟨(R (R Z524 u67 67) u76 76),Z1619,Z2626,Z4140⟩,⟨Z854,(R u70 Z1941 70),(R u63 Z2811 63),Z854⟩,⟨(R u71 Z1156 71),(R (R Z2219 u105 105) u123 123),(R u125 Z3193 125),(R u71 Z1156 71)⟩,⟨(R (R Z1450 u61 61) u157 157),Z2412,Z4052,(R (R Z1450 u61 61) u157 157)⟩⟩,⟨⟨(R Z627 u69 69),(R u1 Z1656 1),(R u36 Z2664 36),Z4159⟩,⟨Z937,(R u71 Z2003 71),(R (R Z2881 u64 64) u184 184),Z937⟩,⟨Z1274,(R (R Z2302 u61 61) u173 173),Z3318,Z1274⟩,⟨Z1502,Z2465,Z4070,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1513,Z2470,Z4077⟩,⟨(R u6 Z653 6),Z1693,(R Z2694 u100 100),(R u6 Z653 6)⟩,⟨Z1004,(R u36 Z2017 36),Z2891,Z1004⟩,⟨Z1306,(R Z2324 u105 105),Z3373,Z1306⟩⟩,⟨⟨(R u65 Z399 65),Z1534,(R u57 Z2497 57),Z4096⟩,⟨(R u71 Z720 71),(R u36 Z1754 36),Z2758,(R u71 Z720 71)⟩,⟨(R u6 Z1073 6),(R u57 Z2080 57),Z3052,(R u6 Z1073 6)⟩,⟨Z1353,Z2359,Z3613,Z1353⟩⟩,⟨⟨(R u12 Z477 12),(R Z1583 u127 127),Z2586,Z4126⟩,⟨(R (R Z787 u72 72) u76 76),(R Z1900 u69 69),Z2793,(R (R Z787 u72 72) u76 76)⟩,⟨(R u7 Z1118 7),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3148 121) 125),(R u7 Z1118 7)⟩,⟨(R u12 Z1394 12),(R u63 Z2385 63),(R (R Z4039 u20 20) u84 84),(R u12 Z1394 12)⟩⟩,⟨⟨Z580,Z1625,(R (R Z2642 u113 113) u123 123),Z4145⟩,⟨Z878,(R u70 Z1950 70),Z2836,Z878⟩,⟨Z1191,Z2255,Z3303,Z1191⟩,⟨(R u125 Z1469 125),(R Z2429 u127 127),Z4057,(R u125 Z1469 125)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1519,Z2474,Z4082⟩,⟨(R u70 Z668 70),Z1724,(R (R Z2699 u84 84) u100 100),(R u70 Z668 70)⟩,⟨Z1032,Z2045,Z2898,Z1032⟩,⟨(R (R Z1317 u89 89) u122 122),Z2334,Z3380,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u12 Z424 12),Z1545,(R u57 Z2505 57),Z4113⟩,⟨(R u71 Z727 71),Z1789,Z2768,(R u71 Z727 71)⟩,⟨(R u70 Z1089 70),Z2124,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u70 Z1089 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2366,Z3816,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z493,Z1587,(R (R Z2592 u113 113) u122 122),Z4130⟩,⟨(R u1 Z802 1),(R u6 Z1915 6),Z2800,(R u1 Z802 1)⟩,⟨(R u71 Z1144 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3158,(R u71 Z1144 71)⟩,⟨Z1414,(R u63 Z2394 63),(R (R Z4043 u20 20) u84 84),Z1414⟩⟩,⟨⟨Z607,Z1634,Z2647,Z4150⟩,⟨(R (R Z894 u66 66) u84 84),(R u71 Z1991 71),Z2845,(R (R Z894 u66 66) u84 84)⟩,⟨(R (R Z1212 u72 72) u84 84),(R (R Z2274 u76 76) u100 100),Z3307,(R (R Z1212 u72 72) u84 84)⟩,⟨Z1482,(R Z2434 u127 127),Z4061,Z1482⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1525,Z2483,Z4086⟩,⟨(R u70 Z676 70),(R (R Z1741 u66 66) u100 100),(R (R Z2721 u61 61) u181 181),(R u70 Z676 70)⟩,⟨Z1043,(R (R Z2062 u72 72) u100 100),Z2908,Z1043⟩,⟨(R Z1321 u122 122),Z2341,Z3446,(R Z1321 u122 122)⟩⟩,⟨⟨(R u12 Z437 12),(R u63 Z1550 63),Z2548,Z4117⟩,⟨Z735,(R u36 Z1800 36),Z2780,Z735⟩,⟨(R u70 Z1097 70),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3098,(R u70 Z1097 70)⟩,⟨Z1375,Z2371,Z3866,Z1375⟩⟩,⟨⟨Z519,Z1615,(R (R Z2616 u59 59) u179 179),Z4135⟩,⟨(R u65 Z830 65),(R u70 Z1935 70),Z2806,(R u65 Z830 65)⟩,⟨(R u71 Z1152 71),Z2205,(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z1152 71)⟩,⟨(R (R Z1427 u76 76) u84 84),(R u63 Z2401 63),Z4048,(R (R Z1427 u76 76) u84 84)⟩⟩,⟨⟨Z613,Z1638,(R u36 Z2655 36),Z4155⟩,⟨Z916,(R u71 Z1999 71),(R Z2858 u127 127),Z916⟩,⟨(R u57 Z1223 57),(R (R Z2297 u61 61) u173 173),(R Z3313 u127 127),(R u57 Z1223 57)⟩,⟨Z1491,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4067,Z1491⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1530,Z2487,Z4092⟩,⟨(R u7 Z688 7),(R (R Z1745 u66 66) u100 100),Z2754,(R u7 Z688 7)⟩,⟨(R Z1056 u69 69),(R u57 Z2072 57),(R u57 Z2926 57),(R Z1056 u69 69)⟩,⟨(R (R Z1345 u59 59) u155 155),Z2348,Z3500,(R (R Z1345 u59 59) u155 155)⟩⟩,⟨⟨Z466,Z1566,(R (R Z2567 u58 58) u178 178),Z4121⟩,⟨Z769,Z1852,Z2786,Z769⟩,⟨(R u70 Z1103 70),Z2161,(R (R Z3102 u122 122) u123 123),(R u70 Z1103 70)⟩,⟨(R u12 Z1385 12),Z2379,(R (R Z4034 u20 20) u84 84),(R u12 Z1385 12)⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z1620,Z2627,Z4141⟩,⟨Z863,(R u70 Z1944 70),(R u63 Z2817 63),Z863⟩,⟨Z1158,(R (R Z2220 u105 105) u123 123),(R u125 Z3194 125),Z1158⟩,⟨(R (R Z1451 u61 61) u157 157),Z2413,Z4053,(R (R Z1451 u61 61) u157 157)⟩⟩,⟨⟨(R Z628 u69 69),(R u65 Z1670 65),Z2674,Z4160⟩,⟨Z939,(R u71 Z2004 71),(R (R Z2884 u64 64) u184 184),Z939⟩,⟨(R (R Z1291 u58 58) u154 154),(R u125 Z2305 125),Z3319,(R (R Z1291 u58 58) u154 154)⟩,⟨Z1508,Z2466,Z4071,Z1508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
