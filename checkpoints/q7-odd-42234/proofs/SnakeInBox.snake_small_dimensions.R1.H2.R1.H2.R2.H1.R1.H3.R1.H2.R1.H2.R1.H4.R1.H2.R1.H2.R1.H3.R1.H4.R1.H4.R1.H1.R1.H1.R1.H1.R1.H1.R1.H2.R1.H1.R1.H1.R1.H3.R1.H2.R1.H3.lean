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
private def s2473894 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 2072811) (lf 548871) (lf 548871)) (node (lf 819750800901554310) (lf 105565330604086) (lf 819750800901554310) (lf 819750800901554310)) (lf 141300197744801) (lf 139103053717661)) (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 4058562945784431853606) (lf 126458467762266) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1035945575865442438) (lf 6913040483)) (node (node (lf 12416458901) (lf 12080021509) (lf 12416458901) (lf 12416458901)) (lf 279253966913847318) (lf 16040730831) (lf 62129453998121)) (node (node (lf 14966579355) (lf 16912449543) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 999917878962077846) (lf 62129856929839))) (node (node (node (lf 73733) (lf 16980484317) (lf 73733) (lf 73733)) (node (lf 3837174991453258285064) (lf 119859250413626) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 5033730115) (lf 52232909938719)) (node (node (lf 5570207763) (lf 3195179) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688745) (lf 128658296356966) (lf 62125695688745) (lf 62125695688745)) (lf 58829979623499) (lf 486445941139456036)) (node (node (lf 87421711769747) (lf 15033171973) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023607) (lf 101553310987325458780586000) (lf 59930564976683)) (node (node (lf 12953329821) (lf 14362001425) (lf 12953329821) (lf 12953329821)) (lf 7084401006900703232156) (lf 51133398212635) (lf 1080995317913796814))) (node (node (node (lf 1630343) (lf 1157563659344281824) (lf 1630343) (lf 1630343)) (node (lf 1053937981860438178) (lf 131954281152576) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505183301) (lf 1004422578034032798)) (node (node (lf 12147925139) (lf 3227973) (lf 12147925139) (lf 12147925139)) (lf 3691421747) (lf 5167996997) (lf 495453140528414758)) (node (node (lf 4093911069) (lf 1105937) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 6107586579) (lf 68726792478797)) (node (node (lf 93469629776035) (lf 16912449553) (lf 93469629776035) (lf 93469629776035)) (lf 4228341807) (lf 68725987057755) (lf 132507191877809))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 125358553464916) (lf 11879686315) (lf 11879686315)) (lf 47833655337027) (lf 123710025179297)) (node (node (lf 10256777031044682629126) (lf 3318163) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 270246767524986916) (lf 15906513101) (lf 57731273498697)) (node (node (lf 1302559) (lf 14362001415) (lf 1302559) (lf 1302559)) (lf 35738222026797) (lf 120960574849172) (lf 130307900350637)) (node (node (lf 1026915284114751620) (lf 16912449576) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1581121) (lf 105181121517887267174711324) (lf 6577340466)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925307) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31338833174565) (lf 119858981978166) (lf 31338833174565) (lf 31338833174565)) (lf 106115557105825) (lf 9298167940976811278492)) (node (node (lf 139273) (lf 3195163) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 138553095848026) (lf 16040468655) (lf 16040468655)) (lf 57729796874311) (lf 7181492323)) (node (node (lf 828750302433935496) (lf 12482723845) (lf 828750302433935496) (lf 828750302433935496)) (lf 101717107859607) (lf 14966972615) (lf 136905372803303)) (node (node (lf 8191210140627843104918) (lf 12080021521) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 14564384981) (lf 7449960551))) (node (node (node (lf 1122437) (lf 1153060608667254972) (lf 1122437) (lf 1122437)) (node (lf 32438747504683) (lf 128655343566906) (lf 32438747504683) (lf 32438747504683)) (lf 6644392003) (lf 6376054815)) (node (node (lf 5570256915) (lf 3211569) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 131957099724906) (lf 62126769446957) (lf 62126769446957)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 15435874309) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 1008921229322190992) (lf 495455339819909162)) (node (node (lf 8265006124671624773776) (lf 15033171985) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298010295745849426076) (lf 423388948615217178) (lf 1076488969238724782))) (node (node (node (lf 630801) (lf 1157561459784024256) (lf 630801) (lf 630801)) (node (lf 1417261) (lf 14362001480) (lf 1417261) (lf 1417261)) (lf 97926681115943859833552900) (lf 53332555735073)) (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 6241787981) (lf 131407277777095)) (node (node (lf 6241624093) (lf 12080021511) (lf 6241624093) (lf 6241624093)) (lf 33539064487979) (lf 50583239802948) (lf 62129722662957)) (node (node (lf 55528894275619) (lf 12482723880) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405495) (lf 51133398294557) (lf 141303419347153))) (node (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 12685025453) (lf 136353669906516) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 141302345474265)) (node (node (lf 12282224791) (lf 3285391) (lf 12282224791) (lf 12282224791)) (lf 270246767524872212) (lf 8707854109071898132676) (lf 62129454243881)) (node (node (lf 6375612447) (lf 15033171975) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 51682885648454) (lf 139104396091597)) (node (node (lf 30239321546787) (lf 12080185396) (lf 30239321546787) (lf 30239321546787)) (lf 292768064666468384) (lf 123709890977949) (lf 991288)))) (node (node (node (node (lf 1204359) (lf 68726792364093) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 128655075131446) (lf 57727649128487) (lf 57727649128487)) (lf 7121298999747529801888) (lf 53332690034775)) (node (node (lf 1187977) (lf 3211553) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 131956428636256) (lf 12819226791) (lf 12819226791)) (lf 468418346611163204) (lf 7181459491)) (node (node (lf 972878685320429704) (lf 589829) (lf 972878685320429704) (lf 972878685320429704)) (lf 101167352037526) (lf 1712209) (lf 136355080093924)) (node (node (lf 53330676293661) (lf 12482723857) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021021) (lf 136904298930389) (lf 7449927727))) (node (node (node (lf 1105927) (lf 141304224751809) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833058) (lf 12885491776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624729795) (lf 123710025162959)) (node (node (lf 10403111059) (lf 3211577) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 138554572243056) (lf 106114751783085) (lf 106114751783085)) (lf 129206375243971) (lf 129757943210180)) (node (node (lf 837756402579759250) (lf 16107044869) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719541) (lf 5839167571) (lf 1941613)) (node (node (lf 6644080675) (lf 15435874321) (lf 6644080675) (lf 6644080675)) (lf 35738356244511) (lf 14832853147) (lf 4169459615997977296944))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (node (lf 7315234859) (lf 15435874376) (lf 7315234859) (lf 7315234859)) (lf 125908377247941) (lf 53332622835744)) (node (node (lf 117110136348821) (lf 3260747) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 7315628109) (lf 130857454854342)) (node (node (lf 14832345243) (lf 12482723847) (lf 14832345243) (lf 14832345243)) (lf 279256166205636650) (lf 50583239688212) (lf 68726792429613)) (node (node (lf 55528894341157) (lf 14362001448) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372703) (lf 68725987057749) (lf 9445818464107210014896))) (node (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 125358687682646) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 141302345474209)) (node (node (lf 118209782145171) (lf 57349) (lf 118209782145171) (lf 118209782145171)) (lf 103366442524820) (lf 6376005711) (lf 66528037642341)) (node (node (lf 6375596055) (lf 15435874311) (lf 6375596055) (lf 6375596055)) (lf 35738221977645) (lf 423386199232135190) (lf 9298240007368016167116)) (node (node (lf 56628540153895) (lf 123157382692916) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421873) (lf 139103053766861) (lf 141303956185273)))) (node (node (node (node (lf 1597587) (lf 68726725247036) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 105565599039546) (lf 31338833158153) (lf 31338833158153)) (lf 9445602264933327044768) (lf 53332690001951)) (node (node (lf 1204243) (lf 3309861) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 128658162139236) (lf 1450033) (lf 1450033)) (lf 468418346611163144) (lf 59930162520101)) (node (node (lf 50031738740763) (lf 14362001413) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558581) (lf 53331750395977) (lf 61030211084363)) (node (node (lf 123705863954589) (lf 589841) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472877) (lf 1117015867454570708) (lf 132507192058063))) (node (node (node (lf 581639) (lf 141303956250849) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 123158187999296) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 1008928926708973774)) (node (node (lf 46732801187861) (lf 3309885) (lf 46732801187861) (lf 46732801187861)) (lf 864788446912544912) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 1946378261) (lf 16912449541) (lf 1946378261) (lf 1946378261)) (lf 136902151184567) (lf 6107619411) (lf 62129722712109)) (node (node (lf 6644129827) (lf 16107044881) (lf 6644129827) (lf 6644129827)) (lf 4362592287) (lf 999920078253801626) (lf 141303419363565))) (node (node (node (lf 1417349) (lf 3326211) (lf 1417349) (lf 1417349)) (node (lf 4094009381) (lf 16912449608) (lf 4094009381) (lf 4094009381)) (lf 8412670172895966150788) (lf 141302345490653)) (node (node (lf 47830836371475) (lf 3342673) (lf 47830836371475) (lf 47830836371475)) (lf 33538661834789) (lf 14832738507) (lf 130857387475110)) (node (node (lf 12684861589) (lf 589831) (lf 12684861589) (lf 12684861589)) (lf 279255615845777434) (lf 121510330671253) (lf 139104396091627)) (node (node (lf 125905692565667) (lf 15435874344) (lf 125905692565667) (lf 125905692565667)) (lf 864796144299327646) (lf 68725718556749) (lf 9445818463007429755056))) (node (node (node (lf 1302663) (lf 3277077) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 9445746397716005191840)) (node (node (lf 12416376981) (lf 1089553) (lf 12416376981) (lf 12416376981)) (lf 1499191) (lf 4058707078566841499718) (lf 66527500738601)) (node (node (lf 12819112095) (lf 16107044871) (lf 12819112095) (lf 12819112095)) (lf 68723839311901) (lf 122609976533143) (lf 1957999)) (node (node (lf 100617059360931) (lf 131953475846196) (lf 100617059360931) (lf 100617059360931)) (lf 106115691389089) (lf 123709890928797) (lf 140754200363192))))) (node (node (node (node (node (lf 286739) (lf 2072795) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 12214403126) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115557171377) (lf 9298167940976811344076)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 7181475939)) (node (node (lf 14563942549) (lf 12080685108) (lf 14563942549) (lf 14563942549)) (lf 279253416822489110) (lf 13893198023) (lf 66527500509225)) (node (node (lf 12819095703) (lf 16912539772) (lf 12819095703) (lf 12819095703)) (lf 106115557187757) (lf 122060220711062) (lf 7584211047))) (node (node (node (lf 172037) (lf 16980484285) (lf 172037) (lf 172037)) (node (lf 3837174995301750325256) (lf 123157785346106) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 6644342851) (lf 6376087631)) (node (node (lf 1812127763) (lf 3244331) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 131956831289446) (lf 62126769446959) (lf 62126769446959)) (lf 58829979639883) (lf 468429893160960036)) (node (node (lf 102815008792731) (lf 15033475168) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136297) (lf 101553901283135817486237712) (lf 58830516477995)) (node (node (lf 15100813469) (lf 14362484822) (lf 15100813469) (lf 15100813469)) (lf 9298023808194401697964) (lf 50033349713947) (lf 1080995317913796782))) (node (node (node (lf 79174032212100) (lf 1157563659344281792) (lf 79174032212100) (lf 79174032212100)) (node (lf 1053944579064430763) (lf 136352327729216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042054213) (lf 1843297)) (node (node (lf 14295408787) (lf 3342661) (lf 14295408787) (lf 14295408787)) (lf 3959857203) (lf 6241755211) (lf 468430992672604198)) (node (node (lf 6241394717) (lf 1187975) (lf 6241394717) (lf 6241394717)) (lf 16711688377) (lf 1744981) (lf 68726792478765)) (node (node (lf 1351717) (lf 16912621692) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 53332555816989) (lf 141303419347177))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 126458065109076) (lf 11611234469) (lf 11611234469)) (lf 56629748359235) (lf 141302345490641)) (node (node (lf 10671546515) (lf 3162467) (lf 10671546515) (lf 10671546515)) (lf 270246767524986900) (lf 14832738501) (lf 57731273498665)) (node (node (lf 2214846491) (lf 14362402902) (lf 2214846491) (lf 2214846491)) (lf 35738222026781) (lf 990910679573102740) (lf 139104396091621)) (node (node (lf 1026919682161262724) (lf 100067638165556) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 35738222010401) (lf 123709890978005) (lf 2039929)))) (node (node (node (node (lf 1204357) (lf 1794235) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 123157516910646) (lf 22542605918217) (lf 22542605918217)) (lf 141300197728433) (lf 9298154428528259072156)) (node (node (lf 270353) (lf 3244315) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 125359358771296) (lf 11745452199) (lf 11745452199)) (lf 44535120453641) (lf 6913024067)) (node (node (lf 972865490509791368) (lf 12483338298) (lf 972865490509791368) (lf 972865490509791368)) (lf 105015642742935) (lf 16040714439) (lf 136905372803301)) (node (node (lf 1318945) (lf 12080783412) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 136904298930391) (lf 7449960527))) (node (node (node (lf 1220741) (lf 7449862207) (lf 1220741) (lf 1220741)) (node (lf 58827831877675) (lf 131953878499386) (lf 58827831877675) (lf 58827831877675)) (lf 3615931174303144902723) (lf 123710025195735)) (node (node (lf 3025491222364862709779) (lf 3260721) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 62126769446953) (lf 136355146301546) (lf 62126769446953) (lf 62126769446953)) (lf 120410416455883) (lf 130307766132901)) (node (node (lf 102815008776339) (lf 15436128358) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023593) (lf 1080978823360118928) (lf 486447590205374506)) (node (node (lf 1335331) (lf 15033573472) (lf 1335331) (lf 1335331)) (lf 9298023808193998979228) (lf 414381199000682522) (lf 1974385))) (node (node (node (lf 368669) (lf 3162371) (lf 368669) (lf 368669)) (node (lf 3288703019) (lf 14630469704) (lf 3288703019) (lf 3288703019)) (lf 117111747289283) (lf 53332622934096)) (node (node (lf 12147990677) (lf 3342663) (lf 12147990677) (lf 12147990677)) (lf 3691405347) (lf 7315529805) (lf 131407277777063)) (node (node (lf 10805813403) (lf 12080701492) (lf 10805813403) (lf 10805813403)) (lf 33539064487963) (lf 50583239802900) (lf 68727060930637)) (node (node (lf 29140078370853) (lf 12885426216) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 68725718605901) (lf 132507057660081))) (node (node (node (lf 385055) (lf 3211535) (lf 385055) (lf 385055)) (node (lf 15906250925) (lf 138552693194836) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 123709890961569)) (node (node (lf 14429708439) (lf 3252619) (lf 14429708439) (lf 14429708439)) (lf 103916265447589) (lf 1695823) (lf 66527500755017)) (node (node (lf 2080595991) (lf 15033491552) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 51682885648406) (lf 139104396091565)) (node (node (lf 56627600613411) (lf 116560312827956) (lf 56627600613411) (lf 56627600613411)) (lf 292768064398032928) (lf 121510733455565) (lf 8121024568)))) (node (node (node (node (lf 1335431) (lf 8389492828) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 131953610063926) (lf 57728185999399) (lf 57728185999399)) (lf 9445602264933595545776) (lf 6510338139)) (node (node (lf 1319057) (lf 3277089) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (lf 360328107062231048) (lf 106993846205060452603936802)) (node (node (lf 972878685320413320) (lf 1089608) (lf 972878685320413320) (lf 972878685320413320)) (lf 855785096552431766) (lf 53331750412361) (lf 136355549880550)) (node (node (lf 10625612834976808796176) (lf 12483436602) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115557138605) (lf 15101272277) (lf 132507192090855))) (node (node (node (lf 73735) (lf 141304224686305) (lf 73735) (lf 73735)) (node (lf 10994736874783114616866) (lf 116561118134336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 111063963566275) (lf 123710025162911)) (node (node (lf 84672462880915) (lf 3227961) (lf 84672462880915) (lf 84672462880915)) (node (lf 132503030849709) (lf 138555109113976) (lf 132503030849709) (lf 132503030849709)) (lf 120410416439491) (lf 129757943210148)) (node (node (lf 981871590655615122) (lf 16107217008) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639157) (lf 6107603027) (lf 62129722712165)) (node (node (lf 2886000675) (lf 15436226662) (lf 2886000675) (lf 2886000675)) (lf 4362592315) (lf 14967070923) (lf 508967238280806448))) (node (node (node (lf 1417361) (lf 3227907) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 15704342600) (lf 3288703013) (lf 3288703013)) (lf 954875284410613892) (lf 53332488618016)) (node (node (lf 7822230220957683957892) (lf 3342667) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 92484965266054652776169490) (lf 3984911095072614334532) (lf 130857454854310)) (node (node (lf 10805813397) (lf 12483354682) (lf 10805813397) (lf 10805813397)) (lf 279256166205636634) (lf 121510599237829) (lf 110016382146554406048989228)) (node (node (lf 88253503491431971867082756) (lf 14630469672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911309487) (lf 53332555767837) (lf 8892402629997261095088))) (node (node (node (lf 1302673) (lf 3178773) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 126458199326806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 141302345441489)) (node (node (lf 118209782210711) (lf 1105925) (lf 118209782210711) (lf 118209782210711)) (lf 101167217803412) (lf 5302214727) (lf 62129454227529)) (node (node (lf 3468267126628559306774) (lf 15436144742) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 35738221977629) (lf 122610110881991) (lf 9298240007368016167084)) (node (node (lf 56628540137507) (lf 125356405981236) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421857) (lf 139103053766813) (lf 141303956054201)))) (node (node (node (node (lf 1597603) (lf 17249050861) (lf 1597603) (lf 1597603)) (node (lf 57728185999397) (lf 12482838586) (lf 57728185999397) (lf 57728185999397)) (lf 9445602263833815416992) (lf 6510338127)) (node (node (lf 1543675923) (lf 3162407) (lf 1543675923) (lf 1543675923)) (node (lf 26941189365801) (lf 131956697071716) (lf 26941189365801) (lf 26941189365801)) (lf 468418346611146760) (lf 59930430971941)) (node (node (lf 50031738707987) (lf 14362386518) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813353) (lf 62127843418185) (lf 61030211084331)) (node (node (lf 12953329823) (lf 1187912) (lf 12953329823) (lf 12953329823)) (lf 139101174472861) (lf 1794139) (lf 132507192058031))) (node (node (node (lf 1122439) (lf 141303956250817) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 125357211287616) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128323) (lf 1008928926708973726)) (node (node (lf 10182836931262867980292) (lf 3350935) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1080961229026328720) (lf 1053962173398221003) (lf 1892455)) (node (node (lf 4093878299) (lf 16912523388) (lf 4093878299) (lf 4093878299)) (lf 16711622839) (lf 5839151171) (lf 68726792478821)) (node (node (lf 11208532131) (lf 16107315312) (lf 11208532131) (lf 11208532131)) (lf 34638576148527) (lf 1810525) (lf 132507192074449))) (node (node (node (lf 1679493) (lf 3350935) (lf 1679493) (lf 1679493)) (node (lf 7315234853) (lf 117661971955796) (lf 7315234853) (lf 7315234853)) (lf 1026937276964839556) (lf 123710025212065)) (node (node (lf 47832446984211) (lf 3195229) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834773) (lf 15906480331) (lf 1908841)) (node (node (lf 14832345237) (lf 1105992) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 120960776315076) (lf 132507057873101)) (node (node (lf 125906229436579) (lf 15704342568) (lf 125906229436579) (lf 125906229436579)) (lf 864796144299262110) (lf 68725718556701) (lf 811091))) (node (node (node (lf 1433735) (lf 3293461) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 138552827412566) (lf 3154468903) (lf 3154468903)) (lf 963883583311200390) (lf 9445746397716005126304)) (node (node (lf 14563860629) (lf 1187973) (lf 14563860629) (lf 14563860629)) (lf 279253966913945638) (lf 14027448523) (lf 57731139051561)) (node (node (lf 14966595743) (lf 16107233392) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 122060287959238) (lf 62129856929895)) (node (node (lf 127005338427555) (lf 136351522422836) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 139103322218701) (lf 140754200232120))))) (node (node (node (node (node (lf 548883) (lf 2072763) (lf 548883) (lf 548883)) (node (lf 1035927981531652230) (lf 116560447045686) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115557171361) (lf 8265136760400524181660)) (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 131956025983066) (lf 11879702695) (lf 11879702695)) (lf 57729259987013) (lf 6778806339)) (node (node (lf 14564139157) (lf 12214255621) (lf 14564139157) (lf 14564139157)) (lf 105015777091751) (lf 14966972619) (lf 132506789404901)) (node (node (lf 14966579351) (lf 327697) (lf 14966579351) (lf 14966579351)) (lf 106115557187741) (lf 123709622509781) (lf 7584211023))) (node (node (node (lf 303109) (lf 16980353213) (lf 303109) (lf 303109)) (node (lf 3837174995301750308872) (lf 125356808634426) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5570617411) (lf 6376087583)) (node (node (lf 5570224147) (lf 3260715) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605737) (lf 136354877866086) (lf 35737416605737) (lf 35737416605737)) (lf 58829979607107) (lf 486444291670442020)) (node (node (lf 120407194837147) (lf 15301640197) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 132506252353743) (lf 495455339820105802)) (node (node (lf 123708011454621) (lf 14630469649) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401697948) (lf 423388948615282762) (lf 1080995317913600174))) (node (node (node (lf 237585) (lf 1157563659344150720) (lf 237585) (lf 237585)) (node (lf 1053944578930204834) (lf 138551351017536) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042086981) (lf 53332690051153)) (node (node (lf 99516339626131) (lf 3162439) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 7315497035) (lf 495453140528185382)) (node (node (lf 4093878293) (lf 327687) (lf 4093878293) (lf 4093878293)) (lf 1116998273120780468) (lf 51132995624981) (lf 68727060930661)) (node (node (lf 29139809902627) (lf 12080021544) (lf 29139809902627) (lf 29139809902627)) (lf 4228309039) (lf 51133398294605) (lf 132507057856721))) (node (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 128657088397396) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 141302345490593)) (node (node (lf 12282159251) (lf 3309933) (lf 12282159251) (lf 12282159251)) (lf 252230719546621972) (lf 15906480325) (lf 66528037642343)) (node (node (lf 2214846487) (lf 14630469639) (lf 2214846487) (lf 2214846487)) (lf 68723839311931) (lf 1761367) (lf 132507057823949)) (node (node (lf 1026919682631049348) (lf 102266661453876) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 292768064666533936) (lf 123709890977997) (lf 991336)))) (node (node (node (node (lf 1335429) (lf 138554170359994) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 125356540198966) (lf 31339370061863) (lf 31339370061863)) (lf 141300197728417) (lf 9298167940976408625308)) (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (node (lf 12819226795) (lf 126458870415456) (lf 12819226795) (lf 12819226795)) (lf 57729796874309) (lf 6913024035)) (node (node (lf 972878685320429716) (lf 12885426181) (lf 972878685320429716) (lf 972878685320429716)) (lf 104465954168998) (lf 16040845519) (lf 1117024664621465828)) (node (node (lf 35736342749213) (lf 12214255633) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021045) (lf 15101272279) (lf 7449960495))) (node (node (node (lf 1351813) (lf 141304224751857) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 136351925076026) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 138554169589866) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206509478091) (lf 128108474179749)) (node (node (lf 120407194820755) (lf 15704342533) (lf 120407194820755) (lf 120407194820755)) (lf 11511308769138242404404) (lf 1080987069898670224) (lf 495454789460115498)) (node (node (lf 2617548835) (lf 15301640209) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 423388398255423514) (lf 508967238281003088))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 15033172040) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 53332622934048)) (node (node (lf 14295474325) (lf 3162443) (lf 14295474325) (lf 14295474325)) (lf 3691405331) (lf 6241755205) (lf 128108608413863)) (node (node (lf 10537361557) (lf 12214255623) (lf 10537361557) (lf 10537361557)) (lf 33539064422427) (lf 46734747664404) (lf 68727060930605)) (node (node (lf 55528357437477) (lf 589864) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 68725718605853) (lf 132506789224625))) (node (node (node (lf 647199) (lf 3244303) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 119861129461846) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 141302345474257)) (node (node (lf 14429905047) (lf 3187075) (lf 14429905047) (lf 14429905047)) (lf 103915996881045) (lf 5436465227) (lf 66527500754985)) (node (node (lf 4228112411) (lf 15301640199) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 47834259308566) (lf 139104127590605)) (node (node (lf 30239724216359) (lf 117659824472116) (lf 30239724216359) (lf 30239724216359)) (lf 292766964886405152) (lf 139103053766869) (lf 8121024568)))) (node (node (node (node (lf 1597575) (lf 8389492796) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 136351656640566) (lf 31339370061861) (lf 31339370061861)) (lf 9445602264933595545760) (lf 53332690001999)) (node (node (lf 1450129) (lf 3178789) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 138553498501216) (lf 16040583343) (lf 16040583343)) (lf 3837283095438648967176) (lf 1876069)) (node (node (lf 1269787) (lf 14227767301) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 62127843434569) (lf 136355549880548)) (node (node (lf 10625756950164884652048) (lf 12885426193) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115557138589) (lf 16711885013) (lf 132507192090831))) (node (node (node (lf 188423) (lf 141304224686273) (lf 188423) (lf 188423)) (node (lf 96218878664867) (lf 117660629778496) (lf 96218878664867) (lf 96218878664867)) (lf 1613893) (lf 122610245099727)) (node (node (lf 1220629) (lf 3277113) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 129206509461699) (lf 127558718357668)) (node (node (lf 1286173) (lf 16643981317) (lf 1286173) (lf 1286173)) (lf 136901614297269) (lf 5704933443) (lf 68727060930667)) (node (node (lf 3422871587) (lf 15704342545) (lf 3422871587) (lf 3422871587)) (lf 35738356211743) (lf 14967070875) (lf 508967238012370992))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 4094042157) (lf 16107044936) (lf 4094042157) (lf 4094042157)) (lf 1026932878448541828) (lf 123710025212121)) (node (node (lf 1237015) (lf 3178833) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 14027432139) (lf 127558852591782)) (node (node (lf 12684894365) (lf 12885426183) (lf 12684894365) (lf 12684894365)) (lf 279256166205571098) (lf 121510599237781) (lf 110016824881924623227781164)) (node (node (lf 88255274378863047984037892) (lf 15033172008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309471) (lf 68725987057741) (lf 9445818464107209818288))) (node (node (node (lf 1433745) (lf 3195157) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 128657222615126) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 9445746397716005191888)) (node (node (lf 7896026205551422750854) (lf 1089543) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103366241058964) (lf 6375989323) (lf 62129454227497)) (node (node (lf 10805829787) (lf 15704342535) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 122610110881943) (lf 9298240007368015970476)) (node (node (lf 56628540203047) (lf 126455917625396) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744829) (lf 123709890928845) (lf 136904835801273)))) (node (node (node (node (lf 873787397950718084) (lf 17249050845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3837174995301750325284) (lf 116560715481146) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1597507) (lf 6510338079)) (node (node (lf 1812111379) (lf 3309863) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 136354743648356) (lf 62125695688749) (lf 62125695688749)) (lf 1663051) (lf 59930162274341)) (node (node (lf 10404224882845128286226) (lf 14630469637) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136309) (lf 62128917192781) (lf 59930565173323)) (node (node (lf 15100813471) (lf 14227767313) (lf 15100813471) (lf 15100813471)) (lf 139100905971885) (lf 52233044189211) (lf 131407411994831))) (node (node (node (lf 1237127) (lf 141303956119745) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 126456722931776) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 1008928926708908190)) (node (node (lf 10182981046450943836164) (lf 3178821) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1080969475564880016) (lf 1679437) (lf 57731273482311)) (node (node (lf 6241361947) (lf 139271) (lf 6241361947) (lf 6241361947)) (lf 12953526453) (lf 5839151123) (lf 59930565189709)) (node (node (lf 11476967587) (lf 16643981329) (lf 11476967587) (lf 11476967587)) (lf 34638576148511) (lf 53332555817045) (lf 132507192074417))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 119860995244116) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 123710025179345)) (node (node (lf 47832447049751) (lf 3277149) (lf 47832447049751) (lf 47832447049751)) (lf 29140480991253) (lf 14027432133) (lf 62129454243941)) (node (node (lf 14832607389) (lf 14227767303) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 120960776315028) (lf 139104127639781)) (node (node (lf 125906229502117) (lf 16107044904) (lf 125906229502117) (lf 125906229502117)) (lf 864796144030826654) (lf 105180088500219139439820828) (lf 811059))) (node (node (node (lf 1695879) (lf 3326229) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 123159932829786) (lf 4228243499) (lf 4228243499)) (lf 1035941177349128326) (lf 9445746397715736690848)) (node (node (lf 12416458903) (lf 327685) (lf 12416458903) (lf 12416458903)) (lf 279253966913945622) (lf 14027448519) (lf 66528037642313)) (node (node (lf 10671579287) (lf 16643981319) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 122060287959190) (lf 7584211051)) (node (node (lf 127005875298467) (lf 138550545711156) (lf 127005875298467) (lf 127005875298467)) (lf 106115691323553) (lf 139103322218653) (lf 136904768684216))))) (node (node (node (node (node (lf 548899) (lf 1925339) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 117659958689846) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728441) (lf 9298167940976811344028)) (node (node (lf 1187857) (lf 3162395) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 6778806307)) (node (node (lf 14564139169) (lf 12214902838) (lf 14564139169) (lf 14564139169)) (lf 105015777091735) (lf 16040714443) (lf 136904835916005)) (node (node (lf 14966841503) (lf 1187880) (lf 14966841503) (lf 14966841503)) (lf 139101174472891) (lf 136903762043093) (lf 7584210991))) (node (node (node (lf 565253) (lf 141304224653533) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (lf 6644359235) (lf 6376054863)) (node (node (lf 3422773267) (lf 3309867) (lf 3422773267) (lf 3422773267)) (node (lf 62125695672361) (lf 138553901154406) (lf 62125695672361) (lf 62125695672361)) (lf 12175256455500821782594) (lf 486445941139210276)) (node (node (lf 102814874558611) (lf 15301910628) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 132506252353741) (lf 495455339820105770)) (node (node (lf 15101075617) (lf 14630920282) (lf 15101075617) (lf 15101075617)) (lf 9298023808194401632412) (lf 423388948615282714) (lf 1080995317645164718))) (node (node (node (lf 368657) (lf 1157563658807279808) (lf 368657) (lf 368657)) (node (lf 1053944579064422562) (lf 14227767368) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681079912863791333380) (lf 53332689952801)) (node (node (lf 117108525670547) (lf 3211591) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 5436448837) (lf 495452590436827174)) (node (node (lf 6241361941) (lf 1105960) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 46734814781461) (lf 62129722662989)) (node (node (lf 55528088969251) (lf 12214255656) (lf 55528088969251) (lf 55528088969251)) (lf 4228309023) (lf 68725718605909) (lf 132507057856689))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 11879686309) (lf 131955623329876) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 123709890961617)) (node (node (lf 14429642899) (lf 3342701) (lf 14429642899) (lf 14429642899)) (lf 270245118056103956) (lf 15906611405) (lf 62129454243913)) (node (node (lf 4228128799) (lf 14630838362) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 47834326425623) (lf 132507057823917)) (node (node (lf 1368103) (lf 105565196386356) (lf 1368103) (lf 1368103)) (lf 292768064666533920) (lf 139103322218715) (lf 8121024568)))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 126456051843126) (lf 26940786663433) (lf 26940786663433)) (lf 141300197695649) (lf 1826911)) (node (node (lf 663569) (lf 3178785) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 128657893703776) (lf 16040452267) (lf 16040452267)) (lf 44535120437257) (lf 7181459523)) (node (node (lf 972878684649324680) (lf 12885991488) (lf 972878684649324680) (lf 972878684649324680)) (lf 104465954168982) (lf 8781650092566125297862) (lf 131957033582820)) (node (node (lf 53330676293663) (lf 12215001142) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021037) (lf 16711885015) (lf 7449927759))) (node (node (node (lf 1613957) (lf 141304224751841) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 138550948364346) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 10403094675) (lf 3277107) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 136355548954736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 120409073868947) (lf 15704563818) (lf 120409073868947) (lf 120409073868947)) (lf 11511308769138242404392) (lf 1080987069898653840) (lf 1071986469458493610)) (node (node (lf 2885984291) (lf 15302008932) (lf 2885984291) (lf 2885984291)) (lf 35738356244535) (lf 14967087323) (lf 508967238281003056))) (node (node (node (lf 9887797121271134814212) (lf 3195139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009387) (lf 15301640264) (lf 4094009387) (lf 4094009387)) (lf 125908377182403) (lf 436900847076114464)) (node (node (lf 14295670933) (lf 3244363) (lf 14295670933) (lf 14295670933)) (lf 3959840803) (lf 7315497029) (lf 131407143297191)) (node (node (lf 12684861595) (lf 12214919222) (lf 12684861595) (lf 12684861595)) (lf 32439015923739) (lf 414377900465750036) (lf 68726792429645)) (node (node (lf 55528894308389) (lf 14227767336) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372719) (lf 53332555767885) (lf 9445818464107210014928))) (node (node (node (lf 647215) (lf 3260687) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 123159664394326) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 123709890896033)) (node (node (lf 100615985488019) (lf 3219847) (lf 100615985488019) (lf 100615985488019)) (lf 103366442524836) (lf 5436465223) (lf 57731273269289)) (node (node (lf 6375596059) (lf 15301927012) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 51682885550102) (lf 139104127590573)) (node (node (lf 56628003282983) (lf 119858847760436) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421881) (lf 121510733455517) (lf 141303956185305)))) (node (node (node (node (lf 1335443) (lf 8389361724) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 138550679928886) (lf 57727649128485) (lf 57727649128485)) (lf 9445602264933595480224) (lf 6510338135)) (node (node (lf 1712273) (lf 3227941) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 468414498119122952) (lf 59930162520133)) (node (node (lf 50031738724379) (lf 14228168788) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 62128917192783) (lf 1925227)) (node (node (lf 10805829789) (lf 12886089792) (lf 10805829789) (lf 10805829789)) (lf 139101174472885) (lf 16711950553) (lf 132507192090799))) (node (node (node (lf 319495) (lf 141304224555201) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 119859653066816) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 46732801122323) (lf 3277117) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607917) (lf 981897982156300482) (lf 129757741613220)) (node (node (lf 2214830107) (lf 16644087928) (lf 2214830107) (lf 2214830107)) (lf 12953526455) (lf 5704933395) (lf 62129722712141)) (node (node (lf 6644097059) (lf 15704662122) (lf 6644097059) (lf 6644097059)) (lf 4362592311) (lf 14698504347) (lf 508966138500743216))) (node (node (node (lf 1286277) (lf 3293443) (lf 1286277) (lf 1286277)) (node (lf 7315267629) (lf 16643981384) (lf 7315267629) (lf 7315267629)) (lf 1026937276495052932) (lf 123710025212113)) (node (node (lf 30238650327059) (lf 3211601) (lf 30238650327059) (lf 30238650327059)) (lf 31339638579221) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 14832378013) (lf 12886007872) (lf 14832378013) (lf 14832378013)) (lf 270248416591036442) (lf 119311307415701) (lf 132507057873125)) (node (node (lf 99517413499043) (lf 15301640232) (lf 99517413499043) (lf 99517413499043)) (lf 864796144299327662) (lf 68725987057693) (lf 9445818464106941382832))) (node (node (node (lf 1695889) (lf 3227925) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 131955757547606) (lf 3288719403) (lf 3288719403)) (lf 127008023044291) (lf 8302034753247350751392)) (node (node (lf 10805764245) (lf 1187845) (lf 10805764245) (lf 10805764245)) (lf 846777897163456660) (lf 7449862223) (lf 66527500738633)) (node (node (lf 10805829783) (lf 15704580202) (lf 10805829783) (lf 10805829783)) (lf 68723839311917) (lf 119311441649815) (lf 9298226494919463764140)) (node (node (lf 88859811084653856798556166) (lf 128654940913716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691389105) (lf 139103322218709) (lf 140754200363224)))) (node (node (node (node (lf 1089541) (lf 17249050813) (lf 1089541) (lf 1089541)) (node (lf 3837138962656239321096) (lf 117660227125306) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 4765294659) (lf 6376087639)) (node (node (lf 3422724115) (lf 3162411) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622121) (lf 138553766936676) (lf 35737416622121) (lf 35737416622121)) (lf 43435877294147) (lf 486445941139456068)) (node (node (lf 10404368998033204142098) (lf 14630821978) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558569) (lf 62128917192777) (lf 59930565173291)) (node (node (lf 123708011454623) (lf 14228267092) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971869) (lf 51133398278171) (lf 131407411994799))) (node (node (node (lf 1368199) (lf 141303419248833) (lf 1368199) (lf 1368199)) (node (lf 837765199746654370) (lf 128655746220096) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412161093) (lf 1008928926440472734)) (node (node (lf 10537312403) (lf 3195205) (lf 10537312403) (lf 10537312403)) (lf 1080969475564863632) (lf 5436448843) (lf 495453140528414790)) (node (node (lf 2214830101) (lf 1187847) (lf 2214830101) (lf 2214830101)) (lf 136902151184565) (lf 6107586627) (lf 59930565189677)) (node (node (lf 11476983971) (lf 16644186232) (lf 11476983971) (lf 11476983971)) (lf 4228341815) (lf 53332555817037) (lf 141303419363537))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 3984766962290204688420) (lf 123159530176596) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 43435608825923) (lf 141302345490649)) (node (node (lf 10256632915856606773254) (lf 3342685) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 33538930286613) (lf 14832771277) (lf 66527500755045)) (node (node (lf 8117414157133615939732) (lf 14228185172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026805) (lf 118761551593620) (lf 130307900350669)) (node (node (lf 810742502000967812) (lf 16643981352) (lf 810742502000967812) (lf 810742502000967812)) (lf 860289795624386718) (lf 105181121531399715726917660) (lf 679987))) (node (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (lf 1035945575395639430) (lf 9445746396616225063072)) (node (node (lf 14563942551) (lf 1089576) (lf 14563942551) (lf 14563942551)) (lf 252231819058266134) (lf 14966989007) (lf 66528037642281)) (node (node (lf 12819095707) (lf 16644104312) (lf 12819095707) (lf 12819095707)) (lf 95507501207548606221221916) (lf 118761685827734) (lf 62129856929871)) (node (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744817) (lf 139103053717709) (lf 1153058409375531192))))))
set_option maxRecDepth 524288 in
private def p2473894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23da5f2c10506660bd45f2898e91ef1cec47b4bf793562b462e88812927f20cc414408797ce26fc4c386f913462f4404348f795a2266a043c98717ce26fc37c81c7039a26dc49f88f7010e16242c6899b133e26ac2218beb17ee02d42a8854d0ba614d429b8ace97ef024c048810901da263c19187ea97d71a0c39e84450d3d2f9e4c389b70d062f9c4cd86fb17d52fd6384882d0ff12fae34f87310e761ccc4e18beb13752fce298854d17e302d41794bef8df6266a5dac097012a1cc43998bb497db1cec40a4be797ce266a5f5c097012a01dc03a882d0fb22fa63ea87090f512f9e2218595133d2f961c6899317c70b243f04be185822f725efc6f313352f761db82fa97b70c5c3f44bd98dee266a5ebc6830e661bc434f484f91de213a5eac51f17a71df43d6485f90be01c25e8c3170fd92f3e221899a979b147c3d64bcb85820bf25e4c72d0e4e13142534bc7831e0ed41f54bc58fca26fa5e1c7890d812f061af83e6977f0c9c1618bbd86be0b8242ec85d009d2eee18e87e897731df44dd4ad18dee2eba426c84d15a12ede2348568976b1f644dd4bb386ea205a5d8c7a90fa92ebe221869e959b08ac11785a70b4a045c08d84a509422b3a466cacd094d116647688cc874b10bc26b845887470e9402e83a296f306ec18482f29657149c5bc439b87362caa5d6c4e109ba1ac25d5c79b03f61b4a5d4c70114ad2dde23c8b76974f138c2294ba588ee2e9436885830f361e640798084974b006c23b86d10daa1e6c1004ba39516162c5384ba1949a162c5244b9f89c611625cccb99173e273437a8a4e973f1c0437989d6973b1e6c3eb4b9997322a6a5cdc6db005a00bc48986fb0d6a249a5ccca550df627725cbcb9714a21bec4ec4b978dc21b8c4e645f39006184c54345f18be617c25cac1a702212e4e1cb82f0972316242bf4b8f8c6219d25c1c3270fd12dde3cc86d096e31cc43584b5d83ce1b625adc66502212ce60f382fa96670d043fd4b0786821fe2249c93509262ccc5838b809667124c49a8b33062e0354012802316722434418893916b624145b68b7696b70c6c47e4b39864a23f259ac58f0ff92cce4808493062e24d45998b39062e2ccc36d80d5004a00841f08b35120a2d3c58081e716b624c45ae88fc9673243441e89210fde0c5c06a88f711e6007c59c4b5d8556087a5adc7ef01aa23dc479801f1072010c088810f02a605e40d44b35863e23f2599c7fd160f163c5ae8918892724d45838b5d0926241459987fd0db60354012802116b60c42249c493166a2402583c93501aa24642c78b071667124c480802500460cec59989049673010c08780cf16722452249c49316e20d045ae87fa96e3124c5b887ef0682035447b88f3003e2d5448a80cf171d2dc61a087fd16bb16545b8449392320d042c787fb01aa2d74486883d10762484249893096bb24641a0858f0ffa03545ae8b8312092ca636d87090e162ca25c7c043021d2d7636d8025004223f45ae8931055608925c6c18b02212d7636d802500422d7411046e58d121b945c5c4690d7d2e2643f88ed111d2e1e1b28352966f009c0118b3690e30e04177485b80e2216c4384b8586d60d4a5bbc90905862dda5c1c6db004a00845808b5b83ce2d6a5c0c3170ff52ce6013802316712c1e01380210afe2c1c3fe4b7f885a11f2249c9110a3e009c010857f08ba124a5bec3350ff92dee3b2806296f31d943ec4b5f8ed22d7a5bbc36b05cd2dd63c18b738d021afa5b8cb5512292dbe34087830dba1b025b6c3c9061d2dae148808496d31c243fb4b67866a1fea5b2c33f0ff52d8e37587ea96c318ac2be4b5f8ed6018a583c6db08ba2c1a363c7890d8d221e476888696bb1c2449481f111f92226477888896b7088447e4b5988d22d5e34086c296ab009c0118b5096a711440314b518a6215325a7c335061d2d361b2881696971dbc0314b49837a09025a3c4770b052d162c58b43907a1fda5a0c5870ff92cfe2c387fa967b009c0118b0496770cfc3fc4b39906224e459bc5d10aa12cd6012802316670b041724b3186620c3a597c6370b052cb62c58afc96570e640314b29924a2c844944b2790621fea592c68916471e2435f4b218d02009c01286a2963f170440b4b1d88ce1afa58dc3b307c92c662c887f6962f0ce43fc4b15804a008c1724b1386721fea588c7070fed2c3e22e8568961b0cfc585c83b0ff1232647588c896131a243f04b07892e2442582c5330a992c0e1cb841a96030cd41884aff8e122bf641c87f695f72234452c8e911492be6161836b05c12bde160831b05c92bd622186a295e71a043504af188a2155c17a839515df0e4c0314aed8a661f82575c5870af92ba613b823095cf1ad435984e50ece018a572c6b50d6613942294adf8a162b7a571c6830e661c9a570c6830e761c9256fc29501092b76341872c83e707cc0fa8ac5958a002256dc0b50a952b6605a82e495af07c417d486b83be1ada2f8c5f100c5217e4358851809e214442f4ad58ef61b02569c84d016e2b464258008959f0024027884b11da2172566c8cd11da2352565c74515930dd440a4ac788862932259c4b308652b16038884f11de21aa561c86b00e12b06076857e957f033c2af4abd864e280255ccab914022aee19589c695730c8c19089ca956f2ad4500832713c52ad618e832113cd) (q (ReplayFast.packedGroup 6 0x26bc2dd87e7137e20e4645c9bb187f1d1440945558912155402880550c12182c4e18c3f185e16ec66685bb185e322c4d989bf012e024c33e8c9b132e31d45b1899a993720fc65e4c8b812e024c33e89c30af615f423b899b1936322c4c54c9b812e024c33e8bb31922265c4c9883f195626ea645c9bf191620fc4cb8c751961322e4df89bb1086322c47d894317a2326c078801d03fa076c18683f505dd326e4c78c9b0fcd333604b8093197719f441c883d132e32ec4dd4cab991232aa665c7070da530fe61780970912024c02880550aaa182433e8c3f137e20f44cb88391376270c2dd8cbb969a32246558992987f12244d389a30a72187c2b587e901aa30fa655c809136d31a641f883d104f26ec65d89be8aab155461c89bf18d232ac4dd8827106a1b6c4c3899719930cac3f64cc38a722eda655c99b187232e44df4c698aaa12244d38c2f012e024c2dd867d135632ac63489ba997f184c6264cab812e02546554c39891230bc04b8093196e26ec40089b719861b6c383899b1366261c344877b198a26ac28f8cc90ff626ec4cd851f130e1c1c4d986db197e1ed44c782ab187133264188997198f0aac3da4cc5905e19f2661c489103a1fda660c6e7171532fe36d8c430d8115562aa880100ea01dc3d24cbd937632ee4cd8cb98dfa1f92634c61318bd30c6618898a8aab15543c989b318d232de3b18097012a20b461bc70b0fb115563b18489012e0254049809100a201542aa87050d621f644168833137e18142ac8c368aab01d403b87a8891312242aa858d134515562aa89bf0b2e1222581c09501260cfc5814555934e187c2aa4cb58d061a82659c7dd05f521b64368070995f1c1435845558912269c2dd85550bee267c4cd85390a9215a4242c4850fc91556244805100aa164c3054489934e024c048805100aa26ac3028555195e042418b8595137e16244d1899b0b7614e430885690fda12243254cb19852261a657c0d50c2616244d18cad8a7215aa655c7630fa9329e1df8c0299131cd44094c8781aa0bf2642c09301220d042ca8c9698ff070c3504c31864230fc4c780e5019e30c2617cc7f185e01dc039863f0bc6190263fcc2f191231fc6438b3f137d31fe6448c7f138630bc2dd8317190a329c4df4ca98db61f9a653c097012a1f9c40986db0e621f6464589ba994b1e0c651c1f10d8932162c3834316663212650c7dd0d81322603b80731911327e28f8c9d8f061eb2643cc2f190e263c3f48c9b8126024418b831d1316162464bc0cf0225321e63f89c3185e16ec03b8073190e26fc64b831718ea265c6448c99812a024c61e841a992f321c3f489be992b1cc44094c93932632461b58816991f1bfc3f34c8d8fce322e37f8986990f30bc03b80730b0e321c3fd8c898cb216bc31e4c8798fe270c2dd8339066a32164cb8bb31315320e049809101da320619d811098ff30bc03b80730bda17dc31e4c7d8ef631ee34486be98f30b041704c71816a31c263bc0c905e931d60498091062e0c844c780ed0b1204425c8c0ed172131ce067834498e310d42af4c6f839e2bca617c05500a230bc2d7860498db073c3514c6b8b1e2cca634c9bf0fca1bb44c34827812e02543eb88270fa5319e04b8095105a1c243eb4bd997b226ba632c5bb18bf31344cd4c5b83e21b02626c51f0c9530be617899f0b76195432c862b134e31344df87fb18b626cc5998c5f1315318e0e78af51335318616087e098bf261c62f833b131d317e18b82c103e22f741a1899698bb30944cd4c5b8a661fdc4cd8707184a26ba62cc1cf05c1315e15583e498ab110c3534c53839e1a9a626cc2f189a262c32a8b83132e314c5dd898e98a7024c0488c4f81da0cdc0884c4d985e196432a8c4d189e263c3f4809501260c5c1908b03132d314605a854e989f024c0488bdb01da0442626cc2f00aa0144306862b0c1530be03b80730c7e19546174c4b827e1932624c4350a91311e2988c24988b1b6c5da4c4383e2261a620c531176d30fe0498091062e044261ec35d102d30be61785bb0126024408580b5133e304c4d14c3b839e0b92111c6db0e0e1c2c4d989bb03e20aac1114c398672265a61bcbdb022530be4cf860f185d30d64c38c338e06266a618c093012201cc4a180f50666044a617c0d5185b268c615c5310ad530a638187ea984f0aac3d74c2588861522611c73b0d41307e2988548976b26dc043868317692fa63418be8976b2ed44dd8be98e661a825dac087136e1a0c35089b7012e025403b80750e622ed43f78be8976b1cec5da882d1385307605a8c1d133e307c2c789a3133614c4610c4430a99307e4df89b7010e30744cf868313361bdc57a4c1d8b2a306e4df8c199336305e37b87e497bf2f7c4dd4c158c2e192a609c5310a95302636d8709181130460fe86d8981f07f436a4c0d93361bec4c34c0b8a6616f42a5455580aa01442aa8604981326cc603c469164530163d6851f1335300e16482fc9803081c3d74bff866a0bba5fec51f0f6d2fee36d87e497f31be43f24bf385f6081c1f2408797ce26fc4c386f917a2021a47bc4410d3d021e0438987039e262c0e188f697cb0ebc17e4bcf9006190247bc0cf05e5021e0438987039e262c0e1899f11ee2f3c5f948f7936e070c4c381cf13162f9c4df80870d06267c29888f717ca270a47bc99f0d06) (ReplayFast.packedGroup 6 0x2243ec8bb10f9215e470885690f7238443d407191d201c242cc8e910b121564748854915723a446848a191d222aa429c8eb10a5227e47588b2912f23ac44b488391d6220a43bc8eb10ed226e47788da90ff23bc450487591de21d2349c8ed0d2521be476889e90cf23b444d486391da21fa349c8e30d250b4e45782d280e321bc038404f90ce013a430c861009d2166431804e80132164004485790ae002242ac8550011214e42980089a931a0c5764af1805e2bc2676c6e119d9088e18f8222974b00545d241f3806e07ca6a3c7e91525341e0208d069097009442546e58ef61b92363c6890d8d34160208d0499eb0cdc67a4c6f8dc631ba070c03501c10abe04682ae8327022c0c941958116065205ec02301790ab604682ac83a700940e941d5804a075206fc03501bd07de01b81f688df00e42374471807211c2223c027088d112601384488a43023c2904523811e148a05dc0230175351619f8870960720c45814cef812e33ba641c58f19052dfe0208b7e974f00bc5d34b9f805e2e7a296c0970a5911ee020847a88ff010423f44818082120223ec04108f9115e0178456808700ec021452f812e14ba294c0970a5114ae04b852a81a700ac06942bb812a0aea15cc09505710af604a82bc857f025415f4ae984962ba256fc04115bd081601f8204840300fc10040f5807a03d2229c02f08a5079601681e48353024c0d44203807e080a22ac02f08a9116e017845a83c300b40f041e3805a078a0efc02d03bd34760158d1c992b135c64a43a5805e0e92425c6810d161a3400481d5109623b444a4d4380c20eaa6a0c1a70cf534fe3e885010fb134f660b8a469a7710b436a4d398c3e297269bc14b082934d629c8a5a9a67149c33d486990d201c2698c46918f534be2eb8d2d86fa205a695c14705c5219602788e110c934a630f85390ad1349e39a88149a4b170452e4b7588d22dd2691c1a5082d213e4278008918323ac4604d21816a0b8a45fc8d711de22fa68fc73314c93476057814d01a5346e2e088129a33070c1704d178316194268ac7451029344e29c8a5c96f70e0420847738ece2dea3b8c77100c21dca462c8ed1189344637a8c269a1f0b241df83529a1b07f418a43d98306061c57543d787b201fc1eb4d0b8dd61f92684c7dd0d7d2c6e4ea8a9114460aac58d4d0788f613f428587d29a0b0f5456f4d038c0217fc0314d018bf617f403146158c2a194467fc4ef0ad1101e20383f5061933f602f8061074133ee0c383da99f3147c3bd86e719ef1cd43d64cf587a203a41874cf394520d9451f4ae595ca33c601786b499df13842944ced8d022eba675c2c9075e0bea674c44314952dae01f8b6a99cf00ac017855e99cb287450d8a2119c714cc6124ce18e161ae266fc2c3058227fa66ec5870ab9336e4bf808499b31a043418aa090d323b44344c95885e12e262fc02b005e1582604c2c305c12ed62448c090bda267c64985e713562ed44d98617188b31044cd4c09988a165462f89bb0b7612246498bb5188a178c4d58c090e1626cc4cd84691386024c0488617192a1ac42ac856f01aa042a604c99b1366025c04a807500a601dc02a89af0d02201c4db87770f5230243e94cd78e76204a65ec2ab0f6d317e622899b192612242f189ab0b762f9a622c9c3185e025c049805100aa183462285970cf9311641c89bb091216ec6448cbc976b2ed4403848897cf185c6264bb5891226dc5da86db0e0e1c244d789bb13361a0c3998be70bda2ebc4cf4be78e6631144e14bb5976a014402a85bb17ce270c3fb8c5f107220ec30689971766326e642898a98bf26dc5da8be7138626ec39a8c458b76204a5f3cc93091216ec2f389ab0fee20b44dd861718bd2ed66228be700a201545da86690b2a18325dacbe7193601540298be70eea26ec03a80770f4a1b446498565128601dc4cd847b085a1ac44d786f31769326e4e185bb19352f9e66b8cb717ce26ba587c531161d335e64984890bda267c62285310bce26ac03a80770f4a185c58786d0988b1c1c62289ae992712244018c9299771dec3924c93992630d44df89a300a201542c3858b0c19324e2dd8489138632ec4c5880b1925335641d8b68997732ec61a8c85137d334e405899299a320ec5b24cbb985e30d44df89c3012e024c02880550b7632ec3064ccf9012264a666c0ed0af9331638587fc98db1a043718c6c997b201c4db4c35986a1f92658c703130d326e4098097012a1cc43ea87d90f261c144db873b135d322e344878918b530661df82fc980b1dec35f4bb18586209e1af8c588aab1d145d74489985e025c049805100aa12242aa86050c1619f44198cc5104d15565d889bf0aaa30644d74bdf97f626fa5ecc097012a1de43c487d50eb226da5d8cbdf17b217dc4d58555135e122440088210fee26dc36d8bb113761ccc3be8c049763025c04a807500ee2da45d84c75858214e434087e098cb0aac1f64bfd85562ff2618c6dd16e92f7e5ec85f71356269c309882d18ca26ea5ecc555135e122461780970126014402a85bb1386182433e8bd9191620fc41c8997137e0c9c63a8c3097b330bc04b84890126014402a86090cfa155464d8bdf17b226fa5efc9af10722f7a5eccc9b0aaa2f62655c097012a1cc439d87d30f2626da64dcc2f012e1224049805100aa182433e89c30aaa))) (q (ReplayFast.packedGroup 6 0x1bf44e640999b0637a46eb8de51ba20b0c2a1893512fa02641d9832506be0b8c1a9835118120f9408b811b035e072c14f80bd10e613ae437884d0d1e08ca04cc7db1bb61a243478691154a290c6ed82c30ad215ac22e80d51bfa37746fb845d154a1b540f38099181e285418d82fa8133117455286d50da20a4c6ed8801137a25f449a8df9155e1e9427585071bf623bc04c884f109a231c23887010a3e31343d685c30b7e1ce442e4df78db61c145578a570a3e19443da8165054237da6fec45d1bb620044de897d126a0eb41e183bf078228546868ddd1bee1b5436881ff1bf21e94275850710da214c04c88ef1bf7113c2194df98ec61e6435986b103be114415b85290fb137de4de897d126a1b6c3828aaf14ae313428f84650b8616fc3d68ac30e7221426eec7790efa1b443828aae9b8313f42944423868e108c6e089d713e60b0c6ee8a9d1b7e28ec1d9832506be30241f282070b2a0bec4b387fa9beb0a843da4ddd9ba2275a6e0c347084637046ee8df393fa37c65598def9ba227826eecddd1bdb29e44e88dd113d937766ee89c51bd72fe44fd4ddd9bba37a66f08de793a637966e88a869bc70f0c1e0885e9bc30b0c6efc5390fc137763418dc50d0637446edc801155537664ea8dd79526374619487e89b83360c6e089d113da256c6df8a349b8337044e989ef12b637426eac0bd1ba7215443c4dd19b7e28da6e7c7090ff137066e78dc09b3f07341b082a50456367a6e7c3471b7e0f5c6e6c5951b970cec3fd4dc18a7237044fe8dcb0fc215ac16480d513c625bc1874dcb8d06372640089f69b8f046c5674dc18a720b0c6e089e10fc21a0c6e2c80113b5370616185390fc237044ad8dc39b7e29126e0c68312b636dc6dfc5951b4136f643b88609b770b0c2e185bf10ba0d9c173809b017936e628f84989b6f200451f4db5811e022c3284db38d061f826d8ca8b14e2184453f49a7934e00540088013117536be2b488bd917a192a6d6c4470012230a45ec42709de152c2a480b70906131c45e4da385861f82672cb550a6233926d0c3430ff533962de85a509e63682211c423144628745128a210b7a33926cfc73f04bd2cf619d87f88847360c21189eb138a27c44f98901129226244f789ed0b7a14cc2a485a70b4a110c222843d022e046c2b484f3167a1f8416788531b46233c43086e309521cfc4a34b3d8d021a1c6d144238586108c5308a5b14d6297429c87e10d0623164008a6488470b0c6c18b3d124a25b45458a7114fe16f429c87e10a92304c2d28423016e13042b48d9f09e622f622388bd118a213434684709b3f15a46cdc4830c952cf66cd85331b06367c59e8dab952a0b0c3f086831b5320045474b8982ca045c08d81931712037a6d0c6870d0a1a0401c85491826110c05b8da09b4f064c6d2c85911252cf62de853305861f8459e85491826169434086850d0e110c05b8da30ad122ae0c984a91156224a6d1c03909e6368623880091195367e2998a6f0b7a36762a484431491366e1618a8914da14c43f08d998d06365e4008a829b2b0b0c3f082e518121a1434380b9016e0d9c426885d1b27173c6c8c4450a91363e2548853119d36364448ac29b171fa46c4cd8906560c9c4e24d8993960ca44f34d878fd236166c283230652278a6c2c9c5063a271a4adc35f12b5360e6c08a7d0c3e29ba6c0c6130c2e29b22f9c5f3152535fe16482fa9afb157c216857e9af72a4c2e08a869af30ebc1b283e49aef147428b885e9aeb03441ca82f09ae7284439d8a0c9ae31dcc03184510d6d35be1478293038135b60fd86d89ad7142428284329ad3016c02b860918bd359e020803d0afd2f0e3448bc29acb2a3c2e08a829ac70ecc1df8a00983b30744d74d6199b2357e39d869e9abb1a0c34f4d539aa62aa439d8a9a99e300b46784d5b8c72143431e807f030a1e9c364857e9ab301fc31f463b805a00ac17946398c76020431c4d578122010a6aac0430225354e39a87451531260e49b89bf00c525ee4bd89830e8a354654585c114fd25fe53685c114dd252e4a5897f1025353e6a686090ab535362af815b0ab5352e078830e930725ec4bfc81506d627c42e089ee92c7005c4b1497b9922204c3a289f292ef017c0984973808200fc36c4953837a254a4b7c33b13c525ae0e78af892cf0cec50649638192257e17982f104da07824a5c94b1025256e161832518b1255e1d7831f07c9254e13181de929f0b241d7831f15ad252e51185c11441251e0e68af2803b24cc00e49439236254a4a0c917129d24ee487894a923f241c4a348fb9276250a479c923128123be49b88f291db24bc47748eb922623b2474c90311d5238e49588e891c3249c47148db91fe2382468c90b11b522ee48f88d0916723ec45d48af91f222ca01dc029007500c647a8030810b007c45740438052010a00ac0150109004e009808480230044042401d92f600724a9c9630039253e4af801c9297255c00e4947929e00724a1c983003925064b5801c91e725fc00e48ef92ee0072476c95b003923ae4a5801c91d325cc00e48e392de0072470c9470039236e4a9801c91a3259c00e48bb92860072459c941003901ee03d801c80f301e400e40418082007201fc03f003900ee01d801c806300c400e48af91e6007203ec07d003900f601e801c809f22ec02740099176) (q (ReplayFast.packedGroup 6 0x37ce3518c7105c930e605a855e8847108c61c8df29c771acc71d8a389bcb16246664c399872108c30989d31bca27ba71fc68f0a7e1f8271ec1ef03d62b1271dc1c3177d30e62118c391be7275454989f106521f9c3818a4c9873108c04c8c391be538ce55983291c651bb637687e69c671f9c3818a58987330e46fe4de99bd2271261ccc391c66277c54389bd12fa24d41618ddb1612295c42dc53f0a821a243c482c30dde2f0c35f81ef03d6119c429885b109a21b41e1835306d20d9c42e8e398b7e33c2719c7e51c631bb437589cc9c570c9c3f34cf18a32192a61ccc3919e20ecc5c1835f13be38cc19287631812070c3594cf1987238e46788e31137e277c52b8a431bb638ec557877d0e02147c3d6864b0e6216ec71586b09c7733c43b18b770d6238bc22887d907360adc68188289c63355c3f287e9062e361419489cd0dfa162407689dd0afa04445bb8e309c732a946e889d89c6f1ad43588e3584de077a717cbad0a5130e636d8c3907660d7c71787050fca38ce4ef8e17155d38c60bd863c9c5f2a944ec8daf86521f9a61cc6db1872162467386db1b5e1c143f289bf14ae290c557851f0efa192c3d685bb0e6238b62ad8e2b905211441cd4e0d81da0c3a6f0c3671ba7072c1704daf8db631ee3f28aa498732004465c7e51555108e04c85870fee1fec383842313fa27845538e210676285a211c5870fee1c1c38586db0846183c2bd845d1196184c5488a8d10021e0c63d8a8e91972a145408783100231ec54144238b0e1fdc383870b0db61fec21189c513e227e44fa89e90f06147c3da82ab13ce200419c89f71916278a42dc5410a7e046456244238586161c3fb87070e161fec67384230b7630e468182491002232c325885b150a147c52548cb862e0d1c4ea8a8d1c42282c19c8a3906be2c6a42dc31705862c5438586db0b0e150c2b28db50c96193435e8daf0fb6150429f8ded0f122f0c35f803708ba15fc06a885b05fa232c1af819105c6302405e81ad1ba5232e465851f1bc2284a465ca310672280a42dc4ef006e0f0c1e0885b1586232c427846f03d6147c4ee4ded9552147c5294daf8fc216942d38b090d1612fc276811709522e2622c885c8d7b1c1c3858e150a3e2a8a211c5870ff60c5c3fb8cdd0ab602d435482e306ba20a204ccd8308461a5404c86bd14d62a2454a89fd130224e453d85bd058622f62988daf0fc11af635e8ded0d7a360c45e89eb138a27c44fd89ef0a6216f42b587e90b4e1934191832b171122f66c186bd1bce22f46ec4cc38652351a45ec2c30d2a14e43f085690072330c3f48329139e23f445e4cc3807229a449a88bd8b7a22f235ecd830d7a296c4e889191342258453689ed14de14cc16185bd1986200453a87e10a9615243478691159a16942d3864d017202dc21a8855109a128438e81190d6a224c42e81c303260d9c152825e99871c2c53b8c4d14911af634a8d830d7a200466189f713d627c44f785310b7a152c2a485690ad616942d3864b0136107c25081170906111c05d887d1185330e16188011b06383429c8cc3151e2c2454687f90ad2117436a81e7062e0cec1a18e299416389e6b18d7e9c1b274c3fc8bf3862e0b0c19d8343141228dc6b1835f17e63022661c2c31002360c29c8e0d1612330c5294e0d9b0614e43f186950ad215ac22e84931c1a380436a87f905260cec1008e19803606ec5724e0d80720b0c7068a628d7b1af44f58e191c4b14c42b446bd8e0e1af452e8a4b18822a0235ec7070a721af45468e23976e293235ec53905861f8c34a86bd0ad215ac2498539007211a45238e0d8b7a22f43f046bd8e0e1c2c5318e15154616f462640998846360c04c86bd151229ec29c8e1d1c1938861df831b1c3f07c46bf4e1d8e0e2a9c70dcbb714b11af66c186bd13de27b429c85691c1a386638389f508d227a26ffcbb713d11af61a386bd13aa36fc51c835f064a302458d81c31bfd385e155832507c938563838a509c270d0c3ff46bd9b061af44e88dbf146a0ecc192835f07ca0aac2ca8a770e161fda708c31b15ad1af616185430d7a274c6df8a3707660c94704c35f05c60d4c1f38137013a058c6eac11f017a21dc44546bd8586150c29c86bd11fa25146df89cb07660d7c3f085690ad60d441a984270372046408b811b109a21544398885017a037c18c82e28d7b14e416185430d7a0ecc192835f0fc2302417185690ad60d4c01281c5013600e421381171ba91af670486bd1c1f1c1c706c5950fed382e285847a9bc30ce452046bd9bc21a2449589b3147a1af455187630e161ac422887f70736154c41446bd8d1214e42a1877d0ad215ac5288689125225c44d886910d1e14e4380851f08ca1eb435e871d023616b2704c5391c1238143b18cb70e161ac467884511c162da42a9882910020e6c51f4e0b9c062edc7034e098a721f8c2b4856b1b6a00e422e84931c0e1c0428f846508d231343288e030b8616fc0b28e010ef21ed415082a710bd381e4008a529c0b20045544e0390022a82700c7070da137fe3b1870b0d6502662118df3013237f64e28df993f637a64f48dbb8e061f9235ec009109a232c4398471189a170c2df8dbb0396217204cc09914f237444e840999b0637a43ed809913be15a45c187e90fca11744e58d850db61af44ec8c0f0da237e46fbc9dd1bbb) (ReplayFast.packedGroup 6 0x2bee08f8afb046539ee51d8e070e161e0c5204e7995361df454c4e778a6215a401c88bc9ceb28fc3be8a4089d7173c2a2885d09d61f82739c7af0f5a0a846bb42a59cca0b0c58a83b306be256c1f28c0905c60d4c1a882ab053e0a9410381c5016e047c6bf888b111a22941198e6d10a625344b689791ce30cec737c70b0ff139b629a868f0fc122861af818f07cd127e73282c307660d7c6c683e506a60d4460482e300de02740d7811f1116223444b8853114221640ea843d055e173c24f87470a3a134a735cc4d139939a629887e09ccf06443264e6585860da405c82e29b1b0b0c1d9835f06a60d4417183e5013a047c13b8d8c897f026425f8df1900637c2731c17b082d398600a8011007d397e39384c50e5938d635a86b1037638d2444c88910fe08cc1ab809d023d39763ab8e589cb71d8435b4e598e0a1aca704c7470a3a1eb26fcc1930c9d363e0e78c08897f02642cd880314d6278425f8d8e9b872ac43c18aa69b1f29ac6e188d585860ecc70444bf8636373450b4423809e237c2f0434b87660d7c16182e306a60f941f3809d026e0a7c05e887710d902662118099138a27f46fc89eb13e227bc2de85330c260d2c4f98549086a23543588763097d235638584bf93d231344fc434b8c2626244a48901097e0b4416785bd0a6615242d385a50c9610f42228443069e045c1a584ed109a235442e8523039a1d24153825e897f184c4a489010b7a14cc3f085490d0a1a1c34185a70b4a192c222811b09da363a04cc4bf0132376272bc5c51b2123163c986d08133108c25f8a5f14fa14cc46280989cab163c3fb87fb0e0e0d0c19d8a8d1c7b28e44a78a0a9b5708b41ac48c593aa36ac4628a8a9bc31c1c3858d95951a1e0c54848c58b1e1fdc3fd870706762a347108a0a90b7073c6ca44bf8846026442d88c5097d36662e985cf10a12c8e1618de0918b374442d454785ca1f6c2a386a2897f23145358a891566184c2de85331272260416187e10b4a169c08b811b0232163c25f8a9f0fee1fec726870b062e0ecc1af83e505562ac2462c2c3118a29a449a897d137a2a1c29985bd0c261f842d385a5022e0a6e08d81191bb610a456686910942128c38e884f109a2174561836703960a6c12f44bf8852256c3418687109e002444888d30326193c25f84ed0951231616188c50c26187430d8a5d1b3229fc5f98b231b2d2fce2c787f6964726944b2891d0db61c1c5408a4b0d122c8c5e187e108c614dc71e48c5918a163c5f94e538e0e1ad2728c5350a6e21326d4c5cf19e12fce5f987fa9b3336640e78a4b12cf1bec57a48c5918a259c6d4858f1c9b1fdc3fd8dcb0686390e7038e21140136a616183b306be0c941a98c0905c60f9c1a883e5162a045c08d81c50396022c14f8233114e228c43d8865017a16fc29985a50fc210a4429880112e9259e4b3858f05861fdc3fd8da90a662c241a18e0794761c1c51e4da994c228cc383833914c63884502496785860ecc1af832507ca302410b82ab040e2f0c17d858f0fee1fec4b387070e162a8a462c95b1b52231418b858f0ff5380e29985bd184923160e782c31c06163c1618b150ff623141a187db132a25546ca4e038fc214cc4624da985861a0c3f085330b1e256c51981cf0fee1fec36d833917d228145338e210e12298a42dc9cf13a614cc2de861310b6277c2a487e50c9612344e6485b93a6273c2de853310b6272c56cc58f1b41216e309894511fa0b0c2b283b306be1f841a983510b4a046c08c81b90852213c2c788810ff6038418b833b05fa271a211c0990846216c54a89d5151627c456c8d7d15252b662c387fb1c9236a436d83170b0e0b0c4ea81cf0d0637ca42dc4230132216c4f989fd13de2b646e44deb8df2332256cc9c515b237aa6e2ce3f0fc2356e2a0885295b3184c2c387fb1ab62b646cfcdbf13cd356e72486db0b0e1a0c5f486a313f210d4384855b13ea27a42dd8d9b16452b663098d9f07662b64164896e95b3071c18b86831312252448087e11c7e15044298ad907ca081c17d896e95b31a0c1b188610e7a16fc250872b069a16a242dc4230132216c6e28ad91ab635f61948e4495b32b646adca9f10022a6256ccd5b15b21b6c37d8e071c85356e3098d9715112b660e782c31c9a356c5598aa70b0e2da43fd8a5915620c5c28f864b0b762b6466e4d5b9bb6380c0e782c30b0e39245b487fb062e161c17280b519ba157c2ff8455003610b46be857b030a356c31e86d901060c241004e4d92b638847268ab3148a285c2c38b129c9b376c34081cf0586161c72687fa9b8b216c6e289e09c97392c3f34c198466229443c485b8846026442d89d718321b6c72489df1c971bdc4e64c198fca277c2c387fb183227645b489cd1c96277260cc3170b0e1a0c16187890d7e11742bf80d518320cec4e34e4f9b0a1f9a42dc42310b60262721ce491565216e1618e4310b6184c53f8a870d06073c2c38e490ff61b6c726c3171be5392e3998bd490b7390c42d86db1c922a7437d8a569c93161c3fb4e47936225c442f485b9c86216c4ad8e47062e0c6c59f8a43142a16240768de50afe142467a863c9c8f073c34182c30b1237ca42dca7f153a161c527885b152e2da454d851f0efa1ed41558dbf1475216e4d6896d124a0b0c42d8b089c8b1be43f34e439b5e1be4720c703149d)))) (q (q (ReplayFast.packedGroup 6 0x5ac051811e9ddf1a0437186a29d8b05b472a4dd7813a02841ab87e104fa3b2266dcdd70b36026466d89d514be3b147768329064a2a4c6df8a389ddb26a44908eeb85860dac648881509a22c8c774cebd1dcb04f41a94ec594be0ecc51c8ee506523b12772c3b31472297c3f48ec59b7e2a4a75ec5dd10b2237266dcdd70b360b0c04c836b1d7a336c4e7898511fa3b1418b8c911a5e20541a983510baa09444308877112e1a6c77189de8d371a6c3f24ee18026236a34dc2511dc202f417381af0d353b86001809d05ce1a6e34d81d49d8b23f44c282c306d634bc60482e319220d4c1a8824d035e02742ea886110ca216444b88a7111a075408f8bed00d608ca66dc2c306d63b14770831706360ca41928ee506a60d44161836b192234bc40a85d504a23b8c212c59b142a24d44be89bd1486218442c8877111a336c2128a7899b726fc6f28e0d0c6e18d41e78cda9dcf004c4774ee59d9e3b8e2ca87fa9d9f3b3c50a4ee19d8a166c6978ebb1dbf34bc161836b192217545918d21162a0b8c1a9809d1b6a36f2690cc910b760b0c1b58617162a3b644d08d2119b93b666978ee09d770b0c1b58c910baa2c8c75d8b1505c60d4c42c809d10f202f2762c59b05860dac48a899d12ba3b1476f831b064a28145198ad914b6185c6488d2f102a0d4c2ea8ed910ba2164430888710f2109675880bd023e0b9c0b581c50ade15ac21288529dc31874161836b1922175472a83529dbf267448a82c306d63b7c30b8b2305c632446978edb0baa36f66de80bc9dbf166c52d8ad911aa28ca762cdd114d13af66eb809907663af44e789cb1d8a36fc4ef4cf18baa33c2762c7e9062e0efc1d9861587820f0c1d689cf138e3b144a288fd130a0b0c1b58c911a5e20542ea8e0d13a2185443a885104b63b72052c56f0ad2029406f4ec58c1e185c6f289d09d7b375c04c8ebd1d8a37346df8d629dbb0b9c76d80bc9d8b0ecc5198ad91d8a296a76dc09b0a7a15aa762c617076628cc1df8a05133a245476283c107860dac6488d2f102a175476c88510c2b22044488ac30326194430a84ef0a7a037c2b74ed98ea21d345308a671daf1c2c58b4ecb8f122a9275ec0991bae3b2c10cc32914d20efc50a8ecf07660f041e182c306d6324469785bb0baa0ca44de897d126a086452b8ed310ea214475e8ed583960b9a769c8911586064c768c5130ca108661948a69137a25f449a8ec1016a156c52b82e7086a086c0e5821910a2126c2898ac29d9f183c30b8de514f13b2e7658ebe9d9b02d466e4ecb87660efc7658995133a263419c87fb0b0e268430b8db49d97166c1b58c09038a0b0c1718b23162a0f041e18c911a5e20542ea8e5510ba21644378879017a02843f083571d931c7c1194ec789aa14a2762c9551b7e2572761c0ed021d3afe6488d2f0b76175475f4ec18aba29a275fcebb05862c54591885910f20dac17180b510a20f041e187e914d225f4561861b0aba3af653480bd0142026c2c4856b14f13aee3f489bc9d7330245918eb7838a2b3a758c53d014615aa757c44f0ab539561618b2305c6216404e888d023d37660c986149baf0b0c04c836b1bae10ec49089a913aa3764758806b1d5e0b0c1b58eb705c625ac64883530a8a2a2c0b5856b1caa29ba75bc2c306d63ad60b783529d6337644ea859b05860dac758832514722b6453785310fc220541a8871f1d67201c5474eb1935224847564eaf864a28e456c8a6f0a621f84648881506a217642ed871f0372094443288a704653ab6161836b1cca2c8c64883530bb23a94443885c9d53163c6664ea58586399417180b7023d375e04c83c3077e0f041d98dd70876275451c8ad914de14c451c8a0b06d63a945458c910bb2176c7544eab8c4e15aa754ca6f135224844b488150ea221744348a4d1d4311947504ea792d62a2a752c9a9124225a472a8b17149a29bc36d8de10e161c1c2988a91151a11a464885d90bb63a84434885d1d471d3415387ae9d43189c2b44e9f8ea21d3c5674dd79bae10ec4ea4dd78876375a74ec23306ad10ee2e88c90854b21a421d8ac281330264152880313f93a6e34189f69d3327e43c189f49d2f27dc3be89f89d2b34fc294443b90ba10ec4274e1d8c2e30aa152c099054a200c54a4c21951a1e2454744bf95221df454742a5813212fc74a82a490b71c1c70f8aa685bf06fc11f42a593c20a9418d8329064a2acc52282df142e0b0c56c8b1714f6185c2988a591c3a2a7c0e782e7017202dc22186db127227044c087e11d161a9c34386810d0a173c55388530e1221843a48ab085bf2784152832915660c6c50b8325148a0b7c56c8b1714f6185c2988a591c3a308454f42a593c2166c3f48ab310b629141d988a10549216e4f087e915660d0c42d81cf153e2b6453d86170a6238743fc485b981227843f48ab306ce0da449c89c113020b0c56c8a7b0c2e14c474b87e110b615ac2b48a9f117a109c70e85cf162e217450b82fb03d2036c4264e9795b229ec2988617127227044c083bf142e2c5c70e885b153d3a5640180989d27163c6e54e919d1e07f42c186351cc13a1e1618851109e0d9c7434e8f83fa11e47304e8d811202341124e8b88861bec2a487db15e93a2629b80b70a9510ee29a843b0a913a1e05183529d0b1524741c4350d6d3a064c78e7f9906268a73ec7831479) (q (ReplayFast.packedGroup 6 0x1e1428c8d9f0096013444d85e11113313452c469b85860d9c76a42198132082c1d983bf1006291450b883b04322ac4212869b0c1e185c6f28a7a8d370ecc52289c113022c8c1618b1507820f0c1d6859b0a86146434d888906d20b8c66dc13f0c9e330e28f8a5891132c8c1618b151aee3c3c73987b50c9e224414c818b10a2104439b835d05c630240e288888d372c8c1618b151a5618562118e728a3327044c083b307820f0c3c28d9f10d2223c52c8f190a311096558870114b10d2e7548a7a84330ce44188a168417082c1a5821914d210ec54942198696082c10c8d7a85371d5c35842198696277c1058099101e211414d831b15263b3c2a1831707c20dac1618c911a5e175410c8f03084a0d4a10cc34b0416277c14d8a930a86086214dca93053610ec534429b95260a6c4ef434b8696330c4ea434b84161fa4194834b085310ec4e7434b8fd20264105880f108a0f842a1832911fa261418e831706d60b0c6488d2f102a17541a58f0306a60d444308877112e1a6a1a5c5430c290a6e69785431d7e3aea105c09904162a544ea8a9306521f9c36d86f90dfe2a2c5488763106a38ea105c09904160d2c4ef8ab305360c9421488031bcd10a6534897d126a0b0c4018a870a6616f43f08bbf0b4a169c744811908510a6e1058099069629a44de897d126a2acc4ef82c31cca336c6f38a870a6616f43f085a50536169a66dc0990696336a152c61b0c3a399459182c3077e0bec0f481ed1586366474482a498331cc435b4ba99de20d4a1a5cdef1ba21f943f48df71b11082e105834b0be62aca1a5cdef0416184c6e882af9006274a105c2c3013237c415789df15662a1c1058aa51c4228541a58325148620d45d4434b9c4228544de897d1566150c1618b23175220d452183b306be22841a5835306a20f9460482e300de045c08d81c5042e081c05e8bc318312ea65598aaf0dd21e0c5d48b091bb52ea63ed85390d7e29e4424c45d1721082e4ef8099041620d4521835f064a256c6048a9d038611c638287630d65082e4ef82c3013221245578ba908e229e42c48d8f1aae295c28f8c4b142a0efc17d82fd01aa15f42bf845d0a1218f40bd810b016a0b940e181cf040e082c54e87b7092a1cc47414c4b8b120cdc0768c4b1c19363e2c489df062e0c6c50a80ed1c1a355c625c401022111c61f08471150d2efe2e18f12918f2aac3418a9c88e30b0c29c87e10d7626f44be89350ad615a421384710636295c28f8e391e32119432881650326223c448886310d2037c1e080031d0d11c629c85690ad62c8c6258bbf0b7e214444888c71b4a11c428f8d8f0ca136960368dd8977f19343258165032614746d248ad816a30ea157cdef1be2150c04c8dd113a63774157487b8a1218f2157c2c313ba20d44e58d8907660d7c5df835306a20f941718253022e046c13b82af017a21ec4564f1b864a235278cc51f189a050c328442389a2108a625c2c306d234ac62582e29e2f2ea44ef4df7906a37da78ac51b0e6e1eb2789c1170b4d3c4616182e7017a001408d84a90b5937766ee87e49e1f35dc6fc4f0d832601c603888929e1707fc36c4f0983f20c3228cc851032614643284f07839e2a7a6dcc039006636e44ac4d2b858634aa782ca131bca29da77ec3bf199a282a77cc6870d0a13445674de78c26379a695c3691a5537f60c98d770ca121fe561887f0465351e22e849899b7200c55948ab86be0d4a196c08f0116194a04cc09919b627c419689eb115627bc2e08d471bf922ae66d8099065a27ac4f8859b1156351c77c89e305920efc78185951df93c0e1b688151dff09441a84efd877e175c2ea89891202217444387fb05920c5c1a182fd13ce3bc45c34ef99b9a27aa6fac7871be9367e1e183c11585351e5a68d9e928f1d444a348ab99b637f2196cde913f6351c4f885d1131224044e2832d13c60c7c4f3881710260db41b78ad913da185c2988c1f0ad6193426780dd1b4d0cb64fd85d11312240417c881710262d341b6836f13ce0cb445588511161351e4f887e91a8e27ea77ac98b0022005400988e89d4f201c4fb4d478ba2205c1b7836d169a204c4c489011a8e27b430b8531183e15ac32684cf10b2224c6c7c1650325351e5a68ad913cd22ae3a7874b13e63b5c4fc442988521934325819309da223c45586911099336e66d80991b1e351c194831b19b602647538a7d14162a4c6e68eff14bd3a9e6a3831b19b6026477a8ea71de63bf2753cd470652026466d8d7a91571524326864b098e22aa692c5d11a4935ee6bd8c909a8f336c04c8d471b1f275477989d29a8f336c04c8ef91b1e351c7538a5f05860dac6048b2305c625ac0e181c5016a2a2c780ca7d135224844b482c306d60d1c4a58c910e6213442dd85cd10c2337453785390fc20d4c359811b0e0e214c3458a8c9d4f3bfc53e4d8f94fa0efc1d98a0b1472363c19c8eff14be2c5c3fd85871b0629bc52685391d4e1c1c5db8a8c9dff171c6484d8f86d630240e282c305c62c8c5498d8f14fa26a44908969068e252c64884d10b9a219445388e51bae3ae471f8c8f0ea53be666d80991df23bcc3f48a871de63bd42a18ede9df33bd477c8ef3077e3bf66e68a089df33bcc77c4efb866e383277cc7e9150d3bde36d86b2801312a4469804f127a002277ac43b14ba3bce2e08c909de3) (ReplayFast.packedGroup 6 0x28ea10cc3c307820ecc6b1890d132a25542ca833b0ffa1b6c3858709147628f4518868108de21a410c446f8f1e2c72157c53b0ad10a7e157855c8003082c0258099053e0002224c31b05c50a7e309883b089213ac14f831b1a410a7e1a1829f19210d2e001809d0d3608ca14fc6170b2a1254307846f0696186c30e836b058616ec2ea85d70c8a157405a829f05c60b9c10a87b4853f0dac3c3878315861ff440a874d0e8a0a7c42844eb8c2e184c307893113723c1418d8ed88893185c2ca860f077e0d0c23784491921127e011802505cd125636d87fc88df25346f2896088930efc1d686170bae183c1a5861b09d6367a1a5c98d1bca2682157c5bb192100061f0804b06d6082c1618099068e00041578343192234bc4a5897b0baa17043a6891d134a2174443834b06a63bc4224885b141111262ca85c10ffa355c525870718962a044bf842388d215ba1a5c5d50b82269448e8851112225941e183c11bf90abe04c820b0096000441d8ef315090006105809910760f842a1804b06d6324469788150b761754415874d0e8a0d0c157803911e224f4000803310c223044ac84490a3e1c0424a42af86d620543a2874d0e6a32442ea85bb1a5e166c2a182c3055e3b7c1a983510b2a157405a82e7004a086c1048215038a0d2c3c186c50d821ed4345808f0a2e147c43088c910a63ac4237434b8b76157405a82e7038a00943fe834b093e1ed21a5c7870466229c432880713690abe1b588150e9a1cd464885bb1a5e0b0c1d683c3077e0f0415785950696157443d80b505c60b9c10d82150f6a1e143c18422855f0f041e1836b058616542ae80b505c60b9c012821510f6086c3da87850f060aba43dc08f1aed20ae1618931137216541a1855d016a1a6c17182e710ca086c10481cf11ca2a6c3a98bc30ffa1c1c55146bd86ae071411944eb8b7617542ae834b016a1a6c428449f8a3e1af452744238b2a1ff41b58c911a5e20542ea874d0e8a0d2c7238707141a3834538434b920a383448c42af9b6a34bc1e083c306d60b0c6cf886910ea223c2a182af039e3b72157c2af0846293a157c7fd0e0e0a964038aa0853f2494383892884330dac6488d2f102a17543a8885c809b1c1c3fe404b84160b0c04c804b13c220c44e583b3009a273c10c860f0c2e27442c78ea90afa271c06a831905f90866418882d13ba08644e985bd1cd508664e583b305860d7c1a88353128a23f44c2859b0432274414f858f062e0c644e38ea901da18dc6ab810f0222054c0d4429f85860d7c1d9835118122284126849e84330d7c16185310ad23ac461587e1084e05ac0dc884f10a6220444580df06323a92026c04b13c2013430982ae809b150c02580990416278441889cb105a27744a288fd0b2a200c4e9804d138e0cec6ab89cd0a3e20ac4e88de51c1a03b42bf83d910f50136161835f07660d4c08d811706a20c645ee8c0905c609ec0d9824d0431012e1058099009632044c089c114d601345228847064a0a7c309861d0c3639946c6429f864a0ecc1af893913822604161895b153e1c2c5918e6518120b8c1a9835107ca071404e829f040e13ac6bf88bd142e29ec19d8b34809b20ec558804d1512184c2de8888809b20ec558893913822604026834b142e0c6c152404d87c224e44e0898105860d0c0268d5714b2147c3808c4d1b521ed432885d305420a9c0c588511da60f0c0b28c2b14f6163c08880ed10b6285a66dc1e716dd3206418882d100632046618a33146e184c2de8c4d146132061618a67150a25e449889b91482184c29985bd07660d7c1a88acd1c09216e18d82fc884b03b42c78c808847147c3288f190325012e16185430096108c4c089391512109452283b306be0c9460482e316460d441a983e5038a045c08d829f0431109602584231512184c105809910762ac42ca83431aae296428f882b14f6312c3fe8a17077e0c6c42d8f07084920ae29c856b0ca203545c6442585860b9405a84248847150c1058099106220b4211882b19870ecc44dc35f1c2d20ae2a18831105a108c1618a37121a265430985951056358c500831b05fa0bec7108b2303ce28f46ab8a310a3e1c0466181cf040e381c44d87b49987035416182e5181202d404d8369021602f40c588790c9e16fc42c489b8ef21b4a415c5950c2620c419d87fd0db620ac6ab8a310a3e1ed43d68425016a226c172820d100228fc5e187331c0d226e36d81cf040e381c362846908ba2b0451a482b8efa36da212cd170225108e1618a8512f224c452083b306be0c941f383e505c630241a983511646064414f809d038a086605e887310de213471f82328097082c2a182c30132166c02588031e36291441d85950686086450b831b05fa03543fe8d5710b6043c4568a9e84332ac449c89c10b36150c16184250696086444d8a590a3e31343d6842306d23b9230ac45d0af629ea10ccab1009b1df44038aac8097082c04c83ad07860efc1e083b30432200c5228a1710762ac4212804b009a0d2e30786170695013630a82c3009a0da4173814719b5185610a882a809b226c2ca893913822604161804d0c29226e153882b99861ed230ac595148a24e44e08981062e35dc3da864f053208540c5841106ba0b9c05a85199aae044a026c59b0a8616ec30a855d016a1a6a025c939138226042cd85431056))) (q (q (ReplayFast.packedGroup 6 0x3a762f1855c9d0f1bd45f44e058dea2fa45084db788ba2c9210bc25f0c923a1c10b8ab11986291210bc597042e330c7028a3b0dea2fa46db4e438cf219fc27f852a9c0b330c41786951c0a390c3fb4e05905e372a10bc82f14820ecc1af832512b62a6c60483e5042e081c2cb87f70e0e2a8c5e18e049d0f097c3248e838b2e368641e8da097d3073c5f44e6b8a662c22732c597162537762cb87f69b571c1c640c3430ff1097e12f898393be37744ee48a18c6618c47304625816a153212fcb1d190237bc4508d570c92260c307882b14ae39ac53c8e8314d229e470b8701137a25f449a82c31002200c5558a870efa188c31285331cda1f8412f8e650d223c546f1885110c2214c561811b1b553a0e2fb85851ce7069c33c4e6b8c3e200c5434e2d811e02343da4b4b8eda2d2a6fec1a71bef0cdc20a49838c9220ac52b87011bee29e44c18dfc9c2f0c6c6278a1493071c044008aab04be16344008aab0efa3c544018a87058638fc4de897d126a39ac4c18a690a661f843488e171b1e21746f18723109a046c1ac4983937e24dc2fb8da91c5a1cc43b6876f0f5a260c28881530cfd39ae4df893710062a1c4008aab137a25f449a851509461eb43988e2d14d214cc6c78e3b8d221f82716c5f71c5937de4158df714ad37f654e81cf17d220ac6ed4df78e0226f44be8935058620044018aab150e1df429c87e11c7e097c3488f151bee385c6f1885d109a046c6fe83589c2f0b0c1b4811706ae37f639185ac9bef145423284a309f137063ae802d005e1ada617cc2f1b8137c6015802f122e17dc2b14c2f8126025c617867e9bdf2abc52a8de7865230a2627c1a70b1a313a6ecc533058602dc08d80aa9b83024c04b867c9b5317dc2ae4da5807200d42b64d99809e23626c7c5ad0b4a046c08b85c5159d097e1b381cb054e08ac39c825e9b1b144433f4ad395a621726bdc4450e8e314a6bbc6831a431ccc34f4cc990062a12640c64919022c766008cc9163a323c5214b1d87662c72664caaf148229543818cc8990320dc4504c0186520c945214b1d86be315a49ec95b14fd22865598ab110570ca464746498132012c450882b127a20ec4f383b306ca27c44e28b4d102a16ec2e885c10e6227ac4f789e90b2a156c2ae8435018603346008c810c92312c4fa87fd0e162c744f94d1788d21afc3ed85689903262c48186db0df627cc359844f08a223a40ec8062980316ec2ca855b086a27a41d989f1138a1de46008649189627d43c48ea698971c243fe4649862e25bc1f383e51afe1924107849a980327a44e286db0df61bbc4f989f50d62380436986b308a206ec0ef82671b821f4a58ec6811dde1b04103820907c924f6450804b1312252448089f1138a27e449e861d0c3627a4380851f1bea2c6e43488f112fe21742ea874b102525fe2eb897b86de205a49ec8a1009627e44f889c513d21c0428f897b0f5a1cd449e497b93f227c44f4877d127b27dc62685c1100e27ba478c36d11ab1d3440a48d396de1d146008af291931d0c40a48a1809602644fe882b106220b44fc89e7114227c2460c0df0ad522864e282ab13d21c0428f87b50efa3722444c7070d65220e3a387b69057012c4e289fb1b7620aa0f5c68d03d61b0242dc42f09ae1152415c04b13d11af623484908d3714cc2a446458d1e214a214c461055d082e05a8560814b16242ae404b8132082c0008921135227540258a95014a20ec51c83b30852191452f407180e20652322c32506d60b0c7328c9106a60f9c2e385d902c63952214c543064a0ecc1b589a912420b0c4ad8a8b05c62be45918eeb016a070c0e2859b1e01029600080990416012c54a89d5152202942148a5f06d6324440a85c70e6a3acc53e459d83723b22214c4290c1e167418d8a0b1bca360c1b5846e8b3b10a42a1836b1dda14ee64882c30b3a0d4a214c54306d626a449089690586324440a8f0306a60d44398874b0e6a1d1409e8ebd10c221940278a8b10ba046c2cf8877114e234c3f081b904662134037868b151a1c1c35981c31e21029604c820b0002012c4238a91152a0efc50583390852297c052860f077e282c1b589a9124225a464888150bb2176c3a68de31d52189c53740a58002082c04c804b152a0b0c1b589d514be25a449089a9077e282c1e083c3192220542e385d90bb61d3439a88611bc6220c3c282191aae29343808515014a1ed4537821501da163c17380b5021d029623280a484332194453836b05860862214c099041600040258a91152a10a4307836b0b2a3bf46c1846f902a1cd4759442984160264000804b108e0efc505833907822a4454a836b13aa26a449089690586324440a874b0e9a1cd43a28a8f1516355c52687010b2a1ff46f08707151a201c53e8c4b0b9a29bc6f1885d08ca1454237886f09f21a342d08e9c809727541a38831105a28e41af832516350006025800108520004025820b01323bcc29d89dd1076272c4e9854306d6235418b85950ffa1c2c4eb8bed0a2d14ee77989d306d6205439a8517900e276a000c04b041602640008517107610ec7798f1b1465145e1b58c91102a17446928a670e6a201c53244eb88a61ada196c5d10659086657c8ec50d790006025880f0416026400088470a860dac16182191de63c6c64885950b763b7c2ae8317016a0b9c0e787fd0e16) (ReplayFast.packedGroup 6 0x372c6b1421b90722da41d983bf05862c4c50788031002086c7358a10842b20e410a89058b22162c5028a3314b6200c58b880114ba1c24532853910ff2c245314215907230bc6f882151b5217dc4148b5f0fee054c3e2867e884f0384324842710fe38cc1d983bf0586374449b89bf142a290c1cd85fb0a4e1da42c98a69120a2a740e7880115561a0c4b38a56920b29a4419880310022a1c55585330b1a33d46a086410a1a2c243e78705154923062288cae911f023c044849b133122062fb85fb0bce122448b839b146521fe71983b3077e0eb46e8887f1485082e21a820a884f0ecc1df83ad01c219246e88937137e2acc521883310fe0e6c2fd842690ff28544198dfc90c7069c19b841904d20ea40ac8d548d27149c33f4623885a114a28bc5330b4d109e29381a70cfd06e615b87d481c31924070804313ba109c0dc836b192220542e387350a2e274a12fc1af049a08ca0dcc8fd130a190c1b582c319222054478835106a61d2c3a2813d10b2219475e88791132167c3f081b903aa097c173442793ba251447e8985077e0ecc4e389cb130614ec2c8858b139e27444e68427111d06c60d881d480df1f9c0e18ef680870384324806f0085127e37487831c590d2e4038a3e843728dc29d8a08843320f46df4215946614ec50241c5907a3732037c59706d60b0c32186231986085424f8c91102a23c41a883530e961d1439a813d10fe2164432885110ba086444688a711ae0c6c431821b0b8e01bc0e282331ca201ac3c3827b0fc2047c00280b70d261ba43628ea50a42120c2a641c5838a06e417385450fc101be036806f0696047a10dccc30636218c09e887f10ba0b0c32189051d7a1ba43c181eb043521fe032806700d2265446089ad107a38845888e4684330b0c1b582e315f2071409e849f1c2d08563118219062e0f041df8cc306d60b0c648881511e21d2c3a2873510c6220446082150b9a3b14432885d0f0a229c24a890503d608cc1ab821b8236167c426868b0fc1085666183bf06d620543a288c11102218c39a874b11e2324410c83c10786086c2ed8ec910b2219444688a70f0a0c5c66182c3092a24140f5823306ae047c05b82e70412085436284ef0f69086e66188c11102218c18b82c30c863af40a3813d092a24143c182e703d60d5c10d887e920b0c5c4828e4c84370854104821b062e330c3c287b509de1b145c089058ffa20f47034219877e330c10c88c1932a14ec4c6421986d6205439a874b192223c466183bf11020f041618d2b10b2219443c88a715f20b8c10c81c51bae171c05e4881920a14ec486486392aa14ec4a6462386d60b0c3218979126226e44318c91102a3c0c1a8835311020c9418d8622910304f4268886511ca21841b582c312d62be41718753038a027438f88531b8a39b475e4863877e0ecc311ca13148214ee41e8b12853f09a415d404381c21924021829e884f189c76940439bde20ac4df8427180214ec30f80428a7737bc4158a8706d6218a213c4270c460dac29d46239bde20ac4de893506d60b0c3218eeb1d6a3ab2213cdef105626f44be893506d6324440a88f10e6a2aac4038a870c463b1214fc0e106d60b0c3248b1d053e37bc415893512fa26f44608c91102a23c41a883530e961cd409e885110ba22044438e55063616342c98a7914d2109c7788c2a918320ac4de897d126a16342c98a5714f229a4447c5310ad21194769429f81c20dac16186491bde0a7c4478c91102a23c41a883530e961cd44608e55827a0b0c1b5849f15f20b8c64781c5137a385e42e885910de21e4119806b1caa171c12f488f911e230619489bf008729e40218e16911f0f041b582c3162a0b8c59180b5191e324440a89bd0b7634ac3a587350432171c760429f81c237bc1b582c3053e0ca418d893512fa26f44478c91102a23c41a883530e961cd409e885110ba2aac4408427100e2a1a213c5390232046c3f080df037215c4213884c911f0f041e1829f065226f44be893506360dac161888f14d214c4648881511e23b4c2ed85d90e6a1e1442c8865111a221445388c10b8e3b5417348c18a6202dc4604ed58586086c0e2821504661ed41ab84ef1de215c2769cc9111e23b262ed85d91bc5223e14f8329137a25f449a836b0586150c4478a871922205447885cb0b9a3b1442e88590f0a21bc43c8ec905ce02f40018dd69d93086c10a87b50a2a295a762c5cb0b9a378a447c32910c7205439a884b900e2aaa14fc36b05862c541718b23053e212c6478c9106a626f453485db0bb215142e3885d0ad6221c778484b9096323c64885c714d1212e1e08b2305862c541b58c8f192220544de8a690bb6176439a8218853f0dac16182e3016a0a7a12fc11b022e02f210bc70314a90386324825f042e27842cb8ec513960d7c1d982c306a620bc3218b8105c60f9c4258139013a058c4e881951d26223c4e3886301c20bf2425c9dd1d8a272c1af83b305860d4c1a8882f128a190c1718c0907ce0f9405a8139013a06bc126818b02c60a8c76489cf0a621f840ca884b1b96223c4e3886703ee2f72764c82f0bee158c33f867909fe13742954ec58b2e20bc1618b13138e0efc4178b13138e3b145c082fc9d8b261c06a81a70686010c0884ebf8a62273a75dc4fb0a5522b64568da89d6320f456c4ea7885a1152752cdf51585)) (q (ReplayFast.packedGroup 6 0x7e04c890f120e00ac014800f001a002c18c82c111f20edc00f82fd01aa042c0c588f51ad2234200fc00b001e003448382c1190e246c47c89230132243c00f8b83126e165448b8ce511760edc18c802b00520bf406a8109031623d440588d0803f026448789070632003c006800b1e5e321c48d8099121e241c1db82c1063200bc007800d001600b42ca87f5122e244c46d8b9b05fa036c35a89270886073c0a18dd3003d2ce61608319167135a6007800d0016201440588fb1ad222ec5e08916994b11a46524f638f061b127b0c2ab1dcb147c3da4dd386e2374a129c37105c2094c1f24c878132243c4838319001e00340058ee5013223e464380eb00ae00a4015810b1d9215f27afc5890abd3be62e88bb2990f0264487890706323be404c890f120e0edc47c805703520b0418c802b0052321a77cc00f001a002c772c58f1e5d3ade44b81d4990f321c08548f9801e003400588db120e026448788f911f6081e1ba83b705820c6417082fb040e2eea5e0c5c7176523e604c890f120e0edc007800d001623e42cb88db05820c644178bc115ae238a5e0c00f001a002c3fb8ee5100223b25ddc37507c90ed61608319076a037417e41cb83963ada47cc00f001a002c5dd48f586320ebc5e0401f91f223d400f8c1f0d4e3be43514e9f82ee03d25ddcbbb11dd0266007800d0016026474f8f5d900a23ea74fc00d0016003c7ae89371d3e3cee4a08ce78b2a339a74fce9f001a002c007802d01323d7449b8d4511d2241c16088f5003e355449185d11e76163c48d8f478c2e22f279dcf5d126e35544918343001a002c007802b0052044c7a3818b10763cec00e4e9f801a002c007802d01323d7449b8d4511d2241c4898e9f11fd35562cb8d549d3f110c16088f911ea007c18d81cf0df62bd461d8c530d0e1a1405c80b71d3d3d7604c802b005a2eec481838105e93d5e10086d89e9b1e2c4344f438fce00bc01686db0d69317e04e811c97772eec48348d586f62352485cc5f12450c7637b87e68133241c18e8099001e003400588ef11f60034005800f1e9a2eec474409980160034007831d11f6241c7a1809912153d1e015802900160d0c56c8113021e066c07a409990623d3404c4f4392160efc1648597001a002c0078f4d11d220c4400892f0fee3b944718f4711b535561a18d54863b242c4838f57063a240c7a48f43126d3d264838f490fd13b5e2ec8812863b003c006800b063a3cbc2cb883d063a0b241a1836b0ffe3b5c7adc2d501c1355601580291aa90c760158029062e0c7449b8f598b2e35527abc90b001e003400589231eae23a462f8c909eaf00ac007800d001600b47a182f317b623ba7aac27b10d13d4e17983ef05e93d4621084a69e9f03742b548b790b222dc1bf4f43805600b47a14f4783e23d1c17d4f4d805600b47a5c39705e93d2618b831d1e893d1e18b831b1e8b18ec4814f43867e0bca7a0c3eb02820f920a1cf3f07ce050c09f8c129e7f05240a28c129e7b18446264f3b9226147c3294f398cca042a62fc00f001a002c2dd85d118be250279bc8131e6b1f8434b85489e671f944774f31865223fa797c7e911dd3cb62c58f2b907a2d92794c31f18ad3c9e3688f258daa1e6c1004f2386ca3452790c0eb03513c3e0e788f911ea007c6bd8f0f15e93c7e342868710993c761ae82e29e37003c006800b0e12238c63688da9e270aac788c7830f5d3b0e01580291d853c3e3428687159d3c1e1ba8c589e0b19ec3f786769e03074c47d4ed78e163b5c4934efd8556255a77bc46918f93bbe30f8c409ddb11a430f85689dd7044c087817703513b96007800d00161b6c3838709124e00745f488da9dbf11ec36c4edd8e8a007276cc5d116993b5e007800d0016316446d4ed5888a10f45674ed38ba2205a672c6170a6223d400f85bd117a1f8467285689d9305ec0d44ec58b0a15720e8c1d119693b063b0875f00c53ad61a08ead819e0bc2752c4691cab1bbc3614e4d88d611b45624e33873a0e7c03141b384f606cc1184e2186ea0c940e78dfc9c2f1bd46ae4dfd8d4237c63ee82e0964326ac009801111e52bce1bd88d38ea22052454c687058a1f82156c3350619074e3c186dd0d021d14579869f16422dbc4698813102a38b43d78259035a133413c814910a221944548899055a2b240e94def8b0e15ea6ebc33d10e1371617e827f05fd2d4e41d8ed695df15742af815d16a52b566ba8aee920b1a2456a48638d561ab42744215842a0384324890510c60d1c40783a3107e0efc1d68dd1126e26fc50a8593034e0cdc6ab8a69083209a415a83a902ba056408480e901ca32442e38a87171e14943168d40971f004c00a803c90c703843248347042a203c48283a3107e30bc1df83ad171e218c50a4b8f81c219241a38215101e24141d1883f077e0eb46ab8de7171e280a6aac1a702252e3e19b81a70832044c13481590751260e05a855c920b0ecc1df83ad01c219244828a43107e260a482c3b3077e0eb407086491bce28c441f890497031e4c3694b1d9852293a4c1cdfd142924166fe8a02884f14945c7421b8afe14245bf421587660efc0708649084e085450b8a450b2e20e458942158436085441c83b3077e0b0c48283b3110220e46f88983107230bc1cd85270cfe10143fd421587660efc16182150437165c41c821b1307) (ReplayFast.packedGroup 6 0x3e6616082e2977330bc40489b7186a26fc41c8bb89f2f30bc4cb883d137e20fc634ccb9137530be56a899f185e16447c6448995aa267c2f1848895ab2b542cb8f8c95ab2b544cb8c69185d3e561bc8c2d8bb6205a56acc2d15aa26fa7c4c5d9087e1522616c0930b2e024464689c30a862ed404b86770c1e3e541a0811101aa30b42cb8c2f107226ec0498bb5012e19dc64689c300ea01cc03b862b1f12269c7bf89b69f2b01d403980771dea3e5419d898f040e261a7cac093012201440898111015a034a7c9c33b0ff93e260498bb5012e165c33b8c8d138601d403980770c56269c2e38b4d199d2b567c487e885470a8c56a4f918e0e1fe27c7c80b0c81334e1b28cd29f1b30d44df4f8b96e2152227bc365102913c627884f70f5932367c5882f137e20cc6464f8b9f16025c049867b185e01cc03b88030b1a19027c5c5e70911323641b8997137632347c4c32b130d3e1e12b83e49f0b21dc05d4f838e9e204a7c0c5cb102536666cc85229eff171c6444f7d8e8a1a7a7bdc5c710253de630b8d1713353dde2e88c889d231bcc7484f758e622b427b9c4430b8e15227b8c45d11890a061e28787054207b414042d390aa0b4a7b7ccb10fc93db60898111015a03d25b8c43516e2204a7b5c0cf0ab93da64e181d313752dee04a809316f52d261e4833100ba3d9c0a6815306b61044404828316920bba7b3c33105e13d961b289fe9e9327fc6458a289e770c447a2830e9e030bcc17781591e013cc61778f1b87120e2c0314f0f85e60bbc35986b502b21394780c27100c53b0e40988170e960dbc42e4ec1852a0f7c04087a49d231ccc5d74e8f8b0e156a745c4e702ba018a6adc53f1ab5052e2dc880b02ea052c0984e619be21a8a47bc74f11ed144e678864b0c9a144c0a0885e9ca7263c0098011002a247a719c9070596214a6e0c04f11ce1d4a6b8c6991be12d763bc8b5c9acf0b0418c82fa8b9f14742e78c14832306442e9864c95ab0aa442f42af883e0aba000c00115a9340e0008e32914300044504b8f80022e3a5a5c001169534060008ec095df00045774ce780023a3a670c0011cc130ee0008e90983300046b8407b800201ea03cc00100f100f6000803c80fb000403e403f800200fa602c0011acd0106000804092e700044b94b5f8002340a3b9c0010ee52b9e0008d00926f00045af439b80020e6a2f8c0010be124ae0008ae690d7000443540638002018a493c6e71ded248e22a85609227053c09841c784c608fa007c001001d00b613382ba80530c8c3f4401f82a6105a007c7790f0625cc471400d839a071c567400b81e60c3a000c02d124e007c007800d00160004014833b1225246e3a883771029245e15c8d06922723bc72288da80b31bec02c490b88d2331a47fc6370af923e629c8eec8c770a1420c40298002003c006800b00521b6c31d87ed11dd23a629c8e8a8c7700a44898001001e00340058f3b001a002c007863b11d2236c016892708861b6c007800d00163c6c02c8c53003a02e405b87491e1d01660e78c3b0fba2bd2014c02911fe24dc585800b001a003c014893311f6007c31d88e9005a249c46d8001003a25ac4688b6d0792016448b892b061a07fc15d88f9107a242c61f48f991f21ffa48bcc190ff1243e21c86850d4500a6006800b001e00a46e040578a4a1f3a015c257044900a6007800d001600a4491802b1eca23ea015c02912460034005800f0c7623a44878057107200ac00e405780523d24491402b805a2b2c49340298c86339c48b802b0052301448d805719c2042406a8e1c80af015c01580291dd5339e6738e529d17187c2b54e53801e002c0068dc191fe23ba6aac5390c2215aa670c01f00ae03fc0d48179061d000618b800f001a002c000894119ce23bc31d8f3111d1331e29c86110ad130660168927001e003400588311e01301600f858f1d852e6e2e88c1e80030034005800f062e23fc49b863b11d200b449388db064a073c49d8d55124600044688f5d1aaa248c01689270ba23a2c489493390621fe247fc8ff005a2fe4493492f8a6215b202dc33701da2db2017c0ed0b1a2d82016c02f005a2e6c49b805b125e24cc3b18ce0925f003c005800d173624dc72988e300b63704497802f005a1dec60286b90e62331c3fc88311831331e016802f180a1ae4398805b1b8224bc007800b001a2e6c49b8e5311c61dec00f83391833236c7a1890e980b2e6c49b8e5300b63704497800f00160034471877b003e00bc01686db11b6301419c890f055630643d74c05801a2e6c49b8e531226003c00588db0db6016c6e0892f11c61dec7b289230a3e30144188cc7121d301634487fb0b1e30127b2c82f1e93165c3fd4f458522080a729c02f005a394a7a1c2ab0dd21eba602c91b08d23012797c33b061923e607f841880b70034005800f173624dc47c88e9005e00b479788db0086234402d86b69e5f002c006800f11f62e6c49b88f911d2007c017802d16a633844878d698e622b22672c2930405016e02c805b101220143ba4c87866e069c2084b9b801e003400588db1e860c5c1948f4484ff067c33b427984fe09e25c1c1b5035a0b8213cc27907c9241e16685370fc1240e04d8ace803f003c006800b003e3d24477401f803e240c47cc02b005a0d0417948f58b8e205a0a1c82d16d1026629985c70a95))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc424489ab17ee261a029c051010e26bc24489ab00ea014c03b805517a61e9c22980950e62024424386a913761dd44db87a50a3e20c4724847b16f502565e98087135e025c04a8cb50e1620ec3ec4cb580a201543d3845317a626ec65a89b70422270c667c8311b7d084639a8210996b01dc03a89bb091226ac28f8073100e20044d38c9313851e9e3d38051085a2f4c04389af091226ac03a80770e62024424389bb136e1e9428f8b7b9c022dea3d3c48913562f4c03a807300ee1e9c41d88311376270c61bc51f04221cd44db88071926269a3d3c01b010e26bc5e9805100ea014c03b8c37196a333c3d387070ff21acc19f81de999f10bc00d807500a61cbc404823e996b12244d58bd3186e26ec28f8087135e0144216843500ea01dc3d28e0113661b9c248846915b2268a61bc087135e025c04a8c369927184c2e0864a97bf0b8417482c701792f4e7b789be96f726cc37389bb041f1dec3d6405180a2021c4d7848913561ac43988091090e26ec4db851f130e1c041074b0388f61b52107cbd31375014604389af0db601444d18bfb137e1c2c38389bb130e26cc23484891356147c3c187b50932083c3624487810e26bc398875d199d014602889bb010e26bc3858bde84471f745ee409381da0ccc1884091810e26bc3988763199d014624489ab0aca324c65c89bf1d1e267c04389af0e0e26cc4c386db012602440288223062e32d40f8831f132e2c0c2c789c3022617443c180b50d821f6c2a54223997226fc04389af0e0e15946498e8f00a23a042b28c931d1e267c04389af130e1c1c4d981f10db6024c04883410b1e044c08880b501aa0bfc18087dd0fbe0b241d686c30a9a264c2438b7b0446265a028c9b3130e1594049809100ea01cc02880771dea39fc74082c103e20bfc06a858f0216034c2bf801908f939fe18d8e80999f08444e14cab803204c2633c70b16192fde3808bd4842308444cf848917ed30ce1b28efc978b0dac40a498f99ba02b45754211930e2f141088c33137d08464c38bc518ce26cc04389af0422263c64ec59506760132108c595130e2f1463389b3010e26bc4cd870113763274108821300ea01cc03b8b11009a20ec1a089971dea0edc5dd4c9d8b2a261c5e28c671366021c4d7899b0e0226ec03a807300ee2c44026883b0682265c77a8c99876e359a633c6ef13352f165e28987010e26bc03a807300ee32142ca8ef518ce26ec3858c8d1592265a646c83b1c25319e2ca8087135e266c24489ab0a3e32f44cb83430ffa1c1c64e89b298c702d417b4c5d819e158260dc01701a5300e1d78c0291a70b0417f44238f0a1eb2070c36d11a5021e60d899b01c2267c0438997091226ac2118dbf106220ec62e89c31376319c3798bcd0efa26dc03b807500e63bd4244804b199d31760708caa884726cc043899701c2267c6df8087132e20c441d8f6881c312244d58423136603844e18c6715a1038621189b3010e265c41880e118871c2464040e1810e265c418807700ea01cc5818ef5012a024c1a1841b070e03844c9442380ee01d40398087132e31744e18b031dea20c4211868118861fe436d8c63130d310e19c898f130e310c3718c8298bb021c4cb84891356074c2e889bb10760d0c64c44238d02021c4cb8097012a1de43c189bb10761f543eb87310db62ebc4cd40879836021c2118e7e8eef1c243684423810e1ddc60d8779091226ac1f0833b084626cc76889bb0efa26dc7bc899f0a6232344e185d118b9323604387770ef2306c21189b306763b446464f798912373440088469da312244d587090da21174622899f19a716546254c458c2e3892211c08718360cec24489ab0c2e108c622899e8847024c04885950222266c06a8422981b186c7684777981a1dda641c6810d811dde24489ab0eee26cc6418f791345320e3f289bf1906021a65ac5651d011dde4c38489135637ac4df87771386319c4098ac90ba2262c655cc85133d319e3a289bb0e1232aa60ec73b0d062fb43508bef86ba070c1774bd9837607823bbc695010e37ac4df83e100ea01cc0298801100a264c1ed8777066a0c340fe81e112be0bbc60e881f0ff51dde2448648810f263c4c3831f17b230d44d980871c8a26fa0a1c74910b9021e4c38bef17b21ddc4c38087137620046888733136d021e04b809518ce1c2441681430f261f6404389b70e6232d25ecc777131e261c18f87791c8a26fc5ec89b318ce32364dd877d100226da5ecc783137620b45ec4777931e261c18f848907c2025c04a89c30eee334c3a2873b137626dc64687d30faa21143f787090fe226cc0f883b70126024418080d50221334e4e1807500e612244d580771a36269c669881499371df4688477793861a5402980550eee1cc424489ab00e601d403b8d1b100e269a646c7790f2626cc61ac681185f1b8c62d4ad5886211f2244c99b1f1a12244c98f97185e0ecc56a899f107226ec4c3889b19352ee62c98c9689133e5c56a899f00ea01cc03b8c35137e12246428ef5064a261a244c0930912025c56a899f186a26fc2c8867700e601dc7c7848915aa267c61a89bf191a270c5dc8f9700ea01cc03b8cdd016a3e7c4c78f9d09122b544cf80cf19b93e7e56a899f185e20e44dd8591191a270c40489b70e6a2b244c583350ffa1b6c3d782ab130d3e7677a8f9b86ea) (q (ReplayFast.packedGroup 6 0x3ddc4f550278d9a0702812c5d11471408e26e8452a043095475e501f89923af280ec17d016203d225cc52b0cee12e40a5501b954e171c54049bf80be01841d44221839e0c9411043bd907e26fa1ddc3bb077a2b0a349c83f0d25406626e84e30cfd405e1e784189e1b1f541418f0ca02b307c2a4853314d93f660318fd51fb1404e05a8112a02316247b5500f819e3d7a43dc87b07d5371e08b8dc6a01b0a44100500b81da0cdc189500986d6349a803c65f0cb2156a802c5790629400e23b8040a003355c0854d0588f234141e983d511653ffe07983d106293fe623c83d1079e3fe27fec2870fa93fd60fe8c0f0db214347fe8d0d030a2e3c7fa8d6f03b61c527fec50d030e0a540094ffb87a2084419883cf171e0c427fcc0131fd93fde3cf879d171d3fd63cc879b171d3fce3eb87cf04d60ae27f8c89710c12c7e1ae8b1e9fdf1cd46134fed88ee11e4008804092870054008801312853fae39a87ae9fd307fc67385829fcf018c228855a9fcb13f423d4fe38b263e8c2ae4fe183b60bca7efc2f305e2257c4318fd490cf355c088427b83ba3c0435b424d835a09ec12688669fbb0a1415d4f4d8f1a3d327edc33716d93f6606582f087c7174440b87e90c2e0f8c3264fd78b8e16aa7eac3950726018a7e9c0cd00c5219e0fb886703a9240e1db868b120534962de8d2492070dd418c82c105f60bf45d98ac904a60b8c5c1814709a2240a1a4c7e106921c9a7e8cf5b13d93f3e11e80129dbf020c6b78ede9f9b07f43894fcb870a0e0c031439187220e3c0314fc98942217a639c2ef18e60bd2705c6d31c161b527e3c3c906193f164e8832b14693e1e12e8f869d170c7c16581e917b901460288e8a9e0301447804f3180a23cc2787c0511e1d000602880009a07014468148a180a222825a5c051169534060288d0095df01445774ce780a2339a61dc051187530660288c1880270144009401180a2004200ac05100292d7e0288b5e8ee701443b94d0580a23412573c05115cd2e960288ba4926f014449b439b80a20e6a2f8c0510be12bc60288af0925701444954adf80a22b7a031c05100c5180e32c86029f8701442f785eb00c53f060aa8eac9f7f0ccc7d9c0cf1f65308e3418c229dcf014400a8ee69f7b14242868c109f771cec6764fb9876e29027dbca0b03e22a327dac6790cfa137c2954f1b80a23c6a7d9c0511d5a0bcc0008fb184da3ebe0ae83a69f5b09c413782f69f57032c7d4c33d05e13e9e2e88cd69dc3014400a8ee0976b014418886d5176a1b4a7d2c29304013e8e02885f50bf2018a7d0c0510026004400a88d09f3f185c5db4e5583e23952218c503086212da642c17d19091f2633c87c90ced3e7639a89f69c2f1c143694895830e385a433c8671129110628d8441092126fe0d3867c836f26fc17d82fd0fc2026c0db884c98bf16ac2d2816f18bd3e5e0f38c829f1f0adc20d4f8d80a21f443e782b70a4e2b9c1cd88289b331cc428887ce982b174430b8c410a62307c60985691026205c60a8445028a11b43a88d989d8f13ec7634f79877e0b2418140e381c601e27b7c64913c93da60e989f89e1b098415c4ed1814e047243dc18f10f53a462c5857a9d0307fc3694e7f8a120842726c78913ed391e2348e338f122dca70bc62d1de9383e3c48c349ba70ce41864d5f8d06357a5cac59706862e526c7c46916e535ee2348d618dc22dca69dc9e50592278a692c6110c952f9618c8be499c328940e789c8996f0c6419289c6996b01743064cb194561d145124c85816204c25c7c05100222e3a63cc6e30dba2772634cd2514be171c53e44e988ae13a261bc0eb0af92f4e0288013002a004447d4bb583062b7a5bdc29301212dae079857c81230144048421585aa085256ac7331c2d012e16a804a8f471c5c6b041d18e7e07423d0c051029a018a303c7a101061e8a301c60300be181a4e1c5331b1d26fe3ee8e3293771bcc5e645558de61552006c025001926de01c8e4c9367022c78649af9252391a4d5c3251ba523063b288c0933f1bd46bd49478dc6251a4cdc6831d21265e2c28da88b3b09442ce42df85160b7a4c9c50315a9071e0de81c6931701440098011002a238a49dc0510026004400a893a916701440088015002625ca244c185062908460288b6a8123004c670408794d6387453d4077877e35fa028c051133501d62e880738a623e2a02ac37500a70c6463c40518422270c24489ab00a617444cf807300ea01dc2e089a71016264c3248f6f137e021c4d7805501221c2c35981db176a014422788b3019216542ae40539ede26fc10889c300a6265c5d9898b102e0d740288435190a0d044cf82f1134702d42a8498f9a76114a108c087135e015465b89bf04221f924c3c3b70f4f07c46b34211810e26bc02a8cb7196226fa02ac051091226ac03a807300ee26ec1088c69137e01544d98b7f0dce1e0c3d389c31006269c31e86131a2e37bc4d147a7937612244d5807500e601dc61b44878c2617046264055810e26bc0288211089e0154029848900ea01cc03b8bb50e0e1acc24388471002200c3d2863d1c021b4c23d81bb131e22ca243c087135e383c108c489135626ec28f899f091226ac03a807300ee1e9c4e18211136e201c24347a7891226ac03a807300ee200c243c9a7012f184c04ac5bd0c9501564dd8487136e) (ReplayFast.packedGroup 6 0x18ac32e865f0e1220e45b39071145e2a7c52289fd12b6278232fd0c107b60a5414390e707ae020c870862b052243ca32ec65d0cbe1f52879c08321e310d436d90f320c5438684a863f21c21f54422870916fe2b02860c0812181439e1d2808300fe32542dc90e721e143ce87486d8a1e332542dc90990aba165438a50e9885a11ea1fdc311062e0fea873c3a500fe42642ae828705220a5404184350db643a48778591216213748738454a1df42543ea83f70fde0fd417890ed8c92289451690eb939235f44f250e9874a01fc84c855d050e0a4414a8083086a1b6c87085910b0a43a4873c42d21cd43a6041847b21cf1b6483150e5955a1e2455350e1a12a1f543f78844a193249c538509589ba14a25ebc62d17ad42460f18272874b202c1d24bd7802a004477388ed11c22f5c00e4abd83e2241255acab5142a0c645214ab5956a2af2690cd210fca231a1fdc7e707f50e9640183a502fe25da1d2d0c9074a16e40c383db07be232c870833921a210d436d845708b6005403086350c5a143484a904503c2424486c835d05de3dba822ca9f155a1a0c822509586721b6c41d87090faa07841f882ef2129438e1618e68a1c3061c36d90e1002a115a870c62d0fca29a454e8aab15663e9c54950df906a1f52690c7e5153a2aac6908aaea13302bc84c50dd8592434e2988b08a07f29a45598a790a6240fa864d0d32191436e3fd83f90cfd43666a98814a1934324148829521af1b6438750ad80fe020c85685750c7d434e8698291052a0a1c03f808321a20e943ea8977107620e43f885b907ae0c44076863ea1ab2a940e98aaea1a7432414882950db21b6c21a880320c525de22b845b003225da868c4dd08b5433e14382951faa0fd426e87d4a19b052c33b50cb80be01841d350c9885a115a465c80b1195431e8228d530d3e2054854ca3b06ea27ca465c8cb2182004c14682112152431635681c0a1872804508908d138d083e3f28aaf154a295c5558a930a3e1cd410745738ae611ea372ca59155a2a9c53d86e5156143060c3817f0b72201c64a50a9900e42a285ec2ab147542b61e78307108e1fea854d0bd11963254856801b086a115403090a90e22070c36d907519ba033c0f250bd9196325414a807f215a006c00b84350db6115402f806109ba42a409881c30b72200c6b6847b0c5642f438490bfa07242ee6a990bb153d40e63539039153542f64018715050e0a543ea81e5108a0fd4832423b8476070285dcaad0e662ac285cc9d7152e2a646458a0ca15b232c85650b78c92393c51650b59c9e42ce4ef8a2d008627ea858c83f0fa942be39a84f6a15b006c22b84530d5a135c854d0a92157061c0bf85b8a153004c108828d0381429e84f8649213b289451381d3145542660a6813091970204405808307be0f6c46590990d5a11448428fbd213a18d431690a5900e428636d90a4a13b201c040808307be3ef41ed80170db642748508713038a42963248a1b143e289c8358a28a14740f44fc50a1810602041ed86db0e16426c292883f0cf6052c1fe85070fa9427e3248a2ea13b02040418de507bd426e3f2864914593ef60418081002e201c0fe81c11f7a090c02e81310b72140c2838c10a1330204405808307be0f6c465801b002e10d436d845500be135c26e81310b72201c40186350c5a14347de909320b610d436d83f710761f543fd83f10aae425e17890958c9227946709074a1271b6c8314b8585862e12848cd53178a27246298a24a07b27d44f689f7124e27a2465c01b207a232a847c9d9144e28f444d89f4a11b0aac3bd8feaa0ff043c088815301a541e634486c0a06f299c2988a769fc329943448a629f6f3edc4ea48cba06e1ab440580830102006c21a83df07b641e446584eb0672018483f860f0c6a18b440382430382079c401870b0db63f8417786492117286c50f8a27211342045db4fe1a09e0d744df8fe1016a4124843854d1a4e14c453a508794ca31ee5e18a629197202c81b808101060f7c35688cb100e31ea842cfd521070cc41775081943e14c450e4c7b8036114c7e68c7aa0ff020483ec01b002e16e483dc13100be114a83cc6ad0106006c40381fd08a631ee0e080610485232e40590370d5a006c36d870508a601840418807048607040f3880718f62f0c46550778d3e204c818d03114c141d666c86a320d941ce82c9071a0da41be66c9068a0db2a645388a97149e41ae2348b24a0d31a8c3d189f7039e276a831c7e520c5419e3f283fb95562a746af8ab287ef0fec1fb87d4a0cb0cf4756506395562a743d18ab2a0bb336482e4ecb9d962aaa830ca990f122a5a82fcd890fd9417635187e51539416e82d904f94b2413c558505b99b2354c82d869f153229c454b8927149d416e5518aa9153629dc8238e32a0b32a7c55389e118da27f282bca7b0c2e2a52819d03314e14156546861714e5414e53b8617152141462348a74a09f29ec5568927154d413653b904ba08e15a2824caa317862aa2823caa308d22952822cab1155a348454f4cd999b22a643448a96a0872ab45e18aa6a0831f94559503f94d240b4549503d8956114a81dca790c2e2a4a81cca99149e2f5454550378036115a81ac1d3151940ce30b8a8aa0631744545502f94de296c816c5d10a9140ae5018a131422283c67c8a0aa05327c44fe89f913ee))) (q (ReplayFast.packedGroup 6 0x1c1436d83f92209083e09483a50d5a1b6c10783f70e161c1c239911d20c618ac727511d886a0cfc177835d1ea602d488d862b21fb43f4827854d102a439e81b853121cd446e88390dd222b2ab450b8aa71916278286ec8170ba229946938a6688e743e41ef808316fe32542dc90991ea611cc727d0dd1c9e27b286eccdf1eb628a484090cf9612289a727c9e513c627dc4f590dd13e911ce2c7857a87ef083c09483a508e60fdc72790cea20318ac88250cf8db642d2727c6db0e0a42dc3158e4f21a50fde1d28129041e11cc87c83df01060a4414a91150e2643e410783df01060a5409483a50d5a1b6c86782ef062e0fdc84a862b2201445636d87050db210b42b9847b0af22d84887d0410fca2aac52b89df155e2a4c870c73517ed11ce87c83df0106325435685b921323d4c87086db16fe11cc7a4ce4f20d52f5e51388959e922722239c57b0b1a426a107c129079e43e41d286ad1196083c38587070406444c2398bd7221e2254850510f86722c0417782f307ea03ec6e54bd7879e18ac31a8bd31ff62f5a239c7070e16181c19c86ad0b7242641798473214240fe41e8e6488e716e488784730b163cec642857700be14bc287420f825243e421a86db041e1b9481f91152231225631688951eb63e8288cc6db2211445e3d288b2a22b1b6c1d28129041e43e43728705220940fe7fd862d20131f9481f46e5879e1b6c31a80110fca3b9a107c129079e43e41d286ad0db6442c10790e1222a41ac80486e4a22b1b6c84d883f1a821374292801508a5438636d87052211083e09488cb079e43841fc86db041d444e26b842f08a5083e017820ea0131f9480444738afa11cc2bd5009945a2aac1fecaaf201227ea107c20f20810fe61d286ad21f204a4465910b079e1b6c887909b0a4a20fc33d83fd034a0fe48588f3b0a0e444664285b8a21f2e3c886cb7f0b05442e842833109ae0bcc84c85b8a1c343e47f690e0a2131f94859510795222a345478a0b157a2752715cfd505e904a640181288cbb28b44fd82c306a504a609490f907b6020c4658287051a0a4414a83a50d5a38ac227845100f642b42ae85730b6a02cc2ba86d90c7e19742c88712a15b032406383a304e6018a715c1290c1e43e41ed829107ae0e9435683ad086a38ac3858707215a442481e908f945e3d6c4fe503da20e3f44298904b0ad240f484784691eb6286a7e8cfd1143d4426580833501aa0bcc17780b506ba43cc5358a7b14b2310455350f3a1e6441e5328a1d146642bc53350f38a9a30ac40a903721cf1cd453a50ad85220f5c31590ad1602418a715d0f907b60a4414a80830db6439c71590e90db243ca715d0e7025243e41ed8287052a020c3159095108a1f5431586db0c9240a450c8e2b1459439e87c83db05220a5404186db21ce43a436c91058fca41aa881c0c50165439e04983d6825343e41ed8083192a232c143828d05220f5c1d286ad0b72200c873844f08a201ec05881290622018c1398333074544063f6906b9556295c53c906b154943fe5148735145543f65328a5b148e298c4938a66a1f728d45188a3d124e290287cc081192a42aa873c3d7074a1ab446583db01060a541488c950b724264873801901620c4487c90e90db243ec2758b0121421fd43f884dd0ce943ee18b86ad0db643ec17a90cb08a543ee3f390d291570b0c45550f9862e1ab436d857d0fea114c86582f5005e19243f68a2ca1cf0f6c0418c950b72426414882950d5a01ec0a58131085a11340a786d905ea439c87c870b214214ac78250f98db643ce3f290d394d228b45558a79154a27ec16190d2a1e3042c1838112a1cf0f5c870c0ed0b0543062c59063a13e2f5e5eb8f5b1452286c5138a2b1d4b33e45114bd793f227d44f489f119f227da1d2c80b07491eee0f88ea487f721143ea870c874b200c1d290c111960fec3dd8bd707be3b04041829121ce418c31590e921ad418e8608bd70e2a0f7c041863f086a161c85d86db1ed643c481c4bd7a18210d41e790e120c607145eb5063886a1b6c831855720ce0ce485d903903860bcc8785063886a418c19c8b1307ea42ec36d903903860bbc878c64919c333844f250ef949e2a644eb8a8b17ee2a6a876c69f20d94386860909310b6431e2ca8e4ca12710d4831c6db20cd393687085b88f770fec1d29093107e36fc3dd4d5f9c9a27d23ddd0c10f760f7c04182950522439c849862b21e11eee84983fb2182232c21a86db079e1eec316801500222f4c4708d5f11d91eee1d283fb212607141e790c1086a1b6c42d9063107e1eec33d814b07fa00443cc90b08f771eec29288b2a12f0cc44af509387f60e9486088cb21260f7c0418295050e42543ea883b212e155c8775097a1820f7c14882950e22157436c842d00820324876509387f60e9486088cb086a1b6c86390930aae162431f850d09fe0fdc833870910761f541f89096a12743cc84990f790762c4a87ac635002a004460250f38db61c2483350c7a18e20ec2ca8b12a18f430436d885b0b72426419b895f2135197e2be857b171e11ce078847300810fee1d290c1086a1b6c1ed83d701060a5414890e70cbe0fec31590e90e2a164436c8cd91ed6431a1fdc0830c7e1c3c4238dcd0db60fea870d0990ab90fee21a86d90af20fea32fd0c107b6439c143829501060f5c21a86db21c2) (q (ReplayFast.packedGroup 6 0x17c8898713231232142dc862d21d2445c0ff86d9051e07048a85189a286445c31686750cf6041c18751858c92288a000d14900021c1440386db2309461e3248a291786289a8c2c081192a090c23e9183965e44128acca2f1446174450e502797863ffe51383b31479090e0c290268003201c094914904861144356918300021ab436d8fff221d41465058617140d3ffe04084510a56414457890b480031c4c00091591ffe18dc07986cd0b054566389808100fe1e9436d90e9216645640778bd1061d460e403917f8db645fa8c0c3b7143145fe3f28a2d15562acc55790af1485409e0be85b88487020464a86ad086a1c4c22984dd04861b6c3f28aab15662abc859833d05de0d74693424380fe018412186db108645f480486370b7204b40be8079204e160a8bec62f0b7205d433d4fcd819a3f8a73ece7d148103de2ae867f0202030c07b83131f9a00fa8bdc26907514146317827e89232a845298ded20a212428bcc35102da047a8bbc7b504ae1eb2119c35706a609f4119517586ea28628b9ca031416281c28f91729a6f053c69b517394061af4507517194c645be52d8bb7148d45b654789051519007e0ac801e9b6b36d44d4516b929e28528b4ca6f0ba2296a8b3d167140942f635387af1adb42f44eb497385922852459c8b31ada25ca056c0ad0079459e1d78a32a2cb1744546515d94c245745355163825a01e28b0c7451789457e0e98a40a2bb299c0e98a62a06b2a2c81a8a90a2b7141c64a5159982225ca866c9731ada4334317862d0025455e50c83b713fd45561b58356a2a715fc0568c04a2a30c548a7c0e50079452640391489a77426417a4cdf99be34ea8a6c1f1142907e6187830d007a07e45c7514b877e28128a4c8032125451e52c8aa7171629ea8a2c79b056a42c28a1c1ff06293a7e51783bf142d258e08989631d3e043a8a0ca251452338434186a2a27f16e433b81751c9944f651283b3147544ee66c869f1ae644d43d188111a1e28a289cca2f0766291289bc1cf13f92e7e2f18b9ea26b1c3440b8cd719e504a64058128a26344c43c1877d154144ce52a8a771a622aa2898caa30f122aa2897c70b08a943e63f28a9d15561a0c87c512d8efa44ae39a8bcca25329d430b8a8ea24f2aac4ef8aa519162852891c183171d43fe5088735142504a640381288ddb154c5d3428d86461bb2094c1290b5e0a3286bcc4d1435430636d9104a08317a403145b1949229bc53a8a7319f229da1f7d12321fe204a1ebca6b0a6229ea146c28d0d5a04a427185bb086a1b6c1f7842d089e200c2d890410e0e0f5c8609097183e3f42860d0c10af50f5e2dd8f5307ae435c1ae8ea9224b205c5568a5914f62a9c77b8ab0a083200c35684e30db6410488c5123992243c64fc8c8913ed41062dd90411ea60f5a820d0d7187a410286bc33305dd16c61f7812910060a34227842d0d5a138c36d87050e1616c488290b78b1a15ea7a9cfd5067a0bba2d8c60d21be0fe60ad815d05e90fbe14686ad0252138c2dd90d70bc615642a985ed07f216c438383ef07ae0f7c7a9847d0af642821f7c6ad07de3cce3248a29145e322451543ef80020fba1efc08107bd16c62f185590d5a1b6c2d883d71ea642da2d8c5590d5a1b6c8848fc305e616c417a8305060e02cc13281c11e650fe609490d70ab20a342f186ad0db61c1438590df07f23d4c1eb43f98bc6437c271800107f1437e3248a2d1bcf27244f28de714350fe62f185ed0aa60fe42bd910487f311f404084fd07f1435e5d38128a12f28747ad89eaa12b0b24584505d86660bca146c80705193ff60c1817f016601e2760c36b06ca279a386ca25169a28ea146c1290b5e0a321ffcfd505ed0fe61ed884507eb0a547fe43ef87ae211c5b3428d87f20a3409484e31d4e437c2a9857b0bda3f0c2ac85e30b76115400d83ef0e1a417412383f51d823d5a1facb13212e0ffc1fa90908e1b0f6c1eb884701021fec3d2830521ad0fbe12387091e8a1c3415b883b0ff62d941f790908e1b0f6c1eb818316020fee3248a29144a335c51743f98252437c36d84350bda419a146c12909c63a9c86f85ef0aa615ec2f68fc30ab2178c2dd8435010601fc14a8291051a0a1c84a86d907f20fec386905da176204c827470d907606e21fdc3d70352355c87843f98db61c341fd905d0372070c1fc512189c611521efc08307bd447e5178a17148a2a9c88ec94f13c143e654e8ab31efa2aba86fc12909c6116a86dc83115b1435615b90de9e931f94465ca69183e29e2094c8070251197e78d82f487ef284c4ee8a41040e27e21d2ca9d21aa2aca094c80b0251083e48f88ed003a236c55e88e28253200c09490f9074a1ab4465820f089e11441fb870b0e0e197c1ef808300f63254295847d0dca3d2488e863f0b2220f486d511d99ba161c056857e9e931c1c7268def18ef1644850465f8e0e0f3c00081c52142161c87a865e87ef0e941078451089e04a487c86ad11961b6c1fb8c7707be01ec37283fd8fca28b455583fd156531de356845108e7000488c43f7874a083c228844f025243e435688cb0db61c141fb83df010601ec23e84730dca42dc3158f488dcb3f5463b4473a1f20f7c0418c951c9a16e42ab80b11ea6160c7a443f7874a1c1409490f90db60fdc372910480030cc400082ee87f30fd413943f7874a) (ReplayFast.packedGroup 6 0x40e622a84e30e1210d436d8f6b0aae1fd417981c3100e42fa5f7d0d917de40e242dca9f156227845228c9b155912465cf800108ae08d409484350db61244897885b00be138c83a85950aba201c85e90c10c6a11f42bf80ed132542f640390bd219b41c488a50bd900e1b240f391869ab3020c6ac5075a25e10d436d90bd10760cfc3fd85570b0e0bcc0e1880720e942f68658eb49d3f1e0c61a4c7783a628925cfc00108ae08d421a86db173e164463b870910b6115426e913f222218b48748e9f215b1c2440390bb0db642362da91411aba409e7ad89f29e6707fc1864e9f8b223a74403913f0c5a18bc88b90bb01923cac866807b0ef235bc0e186a7217a2a6a63bc00108ae164474e8235173e1244897883909ba19fc275c1010ff5124611a870e88af115c11ac80304690af61588aa313b228f477e8a0e8563441c2488b2517860ac48238a76856345cc55e81f108d2274211ac0010e0e1c2c35684eb08a208d4376855905620af24c9c64917ad112666f8aa713c227f450b8e9f1c210ffe10389fe857b178c38585bb100e3cca158c6db05620cfc1ff42b18bc616ec4238b670ff60c5c4038bd10b5e37bc2be911f08ba035489882b11392289c65189fe8563329c815423589d6114400087070e161ab40949027057a201c63b855d016a4234856899321be444406680c300c6430460286350c6e004c1588235089209ca888c62b227d42b638382192141423638381c5067242b2224c35d19be19244e489e5089227fa15ed02709d60004383870b0db6201c63b82bd222a442c7844c778e0e161c63b42bd80021c2c27590270d5a11441d18129057a1572784c9c9144e28ac50c908d1451264e4c985b31bdd0af606680c306761b24031803f1e1206fc15e510b9eb627d44e289e7129e278a87ec33f1faa0bba86fc52b010213fc726503d947e2844550902f929e276a813c0010d5a13ac7b585570fea0bca275c0010e0e1c2c356812909d62e9c889805f00c2201c81789bf204e437c831903d0e0e1c2c72750df8e0e1c2c19c830d1fba104c41e90ad9c1a4282813c7070e16409c7279063207b162c31590c0a04f1c2c38386db207a1fd4186830f03ce32142dc860f0aea409a81ec70b0e0e40f4860862b20c540f638587070db60cec186830f03ce32142dc860f204f423c81e90270b6940be5d387070e161ab421a86db215a0cfc17782f306ba40bc86f8f2d2235437e05a90fca18344442be502f867e3834156902f20fa079c82790870a6216c2856d0cb1c5541f62cb8f2aa05f0cfc1798435169e0ab467a80d501f6079c8858f2b0c1e413c8438c2b205d41ee54b89d9147a256c4fa4abd94a62af44e642bd857a09ca814cfbd14c540868b48a7a9feb2ac42e88a909f7b45945534e2b86820bba000c0011c5617b45d34e2b8002138c2dd91490d5a1b6c5d385590bc61f945168ab30c9238ac76fcb4d1485379e3248de69d77205c76089e51766286261dcec122ea27925e8c6e5209d23be0748b8e8dcb205c4098cf30e6a28ac27dcb4d148100064018000881f0b0c1a840f78fca449a000c6db100e452407b870500022fec8934001a29203dc3828001100e04a427d86e5081e437c8a4880709f603dc38286db17f62aac5528bc31197079c04946e58db61b94315909b11670ccc70646e588a6017c889907d0b7232142c1831508fa020c10146c9861a03e418a45118b263daa27dd14901ee1c14122c807218106de0488b8f062503de0008807229204a436d80f7036e091480883fc8973142423e440f8c5616147268c950a0615ea122c1b70d5a114c20786db221e1c4c229806100be444c36d862b0b724264642907b0b06005c36686c91fda091414b90b505e6100c17a440f89ba1ab436d90cb081e11cc25c908f0c9240a44e489ff040e2862207c8430c56163433a41b7836e1b6c887871308a245fc35686db09f628b45558ab3155e3d6c3be873513f61eb4372840f0a2223bc3168013192a43a45788d6f219913ee22890b51faa12e65e882ee881f11443728af11faa393445984b909f619dc20782ee836f114c25e86ad086a1b6c3f2893512fa26f45168aab156629a455788cb142a29e485982c9077e176c2988d2711e20d7442e88611cda153405a81b7062e0bda459c6751d763932239ca2d13be2acc5578a431866285207bc001100e452407b87130d5a04a423980f1007a3ef464a91171ade22cc2bc85771c9a41f2239d14318760c5207bc807229204a435680011fea114423980f68b6f28ac7ad89f889931cd46938c890efa1ebc3d68149099240822daca291eb627da07bd14902521ab440380011fea114438980f70a5e16d42db8fbd01ca01f22dbcc950c7e445c2dc81ff1dbe02c6058803c8b6b34348a182bd222e091c03e8315215a1b3436580b30b6e16d428740f7a29204a4356880700023fd422887130db6462407b862d1f7a01f405680b10b72456c28186d906120bcc82f90b29f3b3e744fc40f790863fd4295859301ed46268a481290d5a201c0008ff508a21c4c6869143057a445c123807d215a45462c9855c9feb1c4c36d9151231244241988b3122160bcc31f85091fea02b28c4c45300be444c38986db231232142dc862d222e07fc186831706621f9c859518980c2450c59882bb137e321a8a8c4350db6210c804845309ba)))) (q (q (ReplayFast.packedGroup 6 0x1c2c22d4913939e298c50281f1210d181e4ee8aa3142607c482445af94c23a1c4f544fb943628746208a2688e7204c658874509f5112e50d89cd14a2280c4a78a30885f2a541feca23169a28e215ec28b23310ac62db908f191216d2121c5af01ef04a48c78019003610bc21680f7100e200c23985b910160ff42258913056225dc040807f04861e9436d870f17aa2d3c7ab42b1885a10bc00c84350db61ab4383844d10b6181c69d8f5300fe090c7158b2f169e0d7482782b1057a414c82a8a291d4a286a489c80b0b72052c7828e9109ba14ac868808101061ab43838d3b04063cbc727444b87fa10bc00d880b0032052c216844f0896264c3878913010201fc12187a51eae2d3c85e49138b72426448990091c99264e2c890df0ced0ff6217801b101616e400c814b085a10d436d870b0e122fbc4bb845b21a201fc121806104062cbc0f0831519e60ff48658e2b21990ff636d870b0e1220ec4c9833f05e602d41fe4fdf945e29ec50b8a6b059239a21fec3fd2229264e36d89bf082a1fd44c94cf3907245f25f7c7090e1610bc00d880b085a10d436d8def218e01fc1218203062a4334275c5951ed5132641d8dbe88e7202c239918f100e03dc00d81291fbe020c03f84c909d618fc679843508b6018436d81e117de432c715907497df385485d908d067e2fba70ad0bb1c2a2ac2679c6db0d5a1c1c226885b21fa33cc19a8e0c99e744548838bd7223633cc1b28a41147a33e4518485b8e0e418a275c4c9003613ac21a845b00c21c3c0f0885b219638ac856485b8db641f484644eb89923f7c21a86ad089a355c315860f0db61c1c03f904f09d6216c8228335169e0bcc17780d5016a0d7487950458b2e2ccc3f886651ed9216e82790a31eb63c22275c62b0c1e43f43838fd12146425c7ad853114362edc51344c99fbe01fc0418435089e132431f85870db63dac84644c99fbe020c225852b089e10d427587f1107a190c85d85430b361c3c856885b0db643646798c1d124a26b42648a9a89d71644275867e9fbf183c7ef906920e642d4158c6db20ee0ac421a904521762f5419a8beea16b18d431b8014a0ef006c383820305620ab485050739fbe10b400d844f20d21b6c3878f571b9a1fbc7b58bd5a17619242da85b714362f5451150698a1a1e92804c7f505e241d27efc62d0c5e00527ddd0fb147d391e50585d1140938565568a59153e467454a449189222a3a158c42d00363d5c21a86db222a0ac485d8cd920ed0ac636d9107086a0ac45518e1514c63ef46264d2199b243b25a8cb511aba27da5a8cd5d18a6276a239c80308e5210e15a841688e7463c2178807101611cc07b870b003604a421a86db10862d4422d806121960784715864922812d4607b859501ee463c40387090e1610b421a86db16a23dac560907296a3336485c91151ed641a2421c7090e1610d436d883b108643444c987f516a20c3c18682430aea080c041863e96a31fd436d91151a423f7c05a858f07fb42e41fe87a316a229d2690c58f20e1264e5898b65222a19245148a1b144e28947dd8a1c90871b6c2ca87fb16260cfc403899288e7200c40380f710161c2431588390e1610d436d84730cc21fec19d8341219913ae275855c88e718ac41c870b08e643442cb867e88e720e432184350b36150c2c88dbf0db61c24385906d19b22ca434f86a304b611cc5b3911522761e8c89a874f027a26d475e4473a0da41c489b43fd9c8e2992122ca611cd229c207bd18f048a03dc40384351a420ff42178803101616e400c842d086a1b6c356844f2012160c07682431a7642d21fec80707fa1b6c21a880321f10ff621788030036201c40585b90032052c21686ad089a0ff4239808100fe14ac3d2867b1eae33d442144738d5a34ec88c43fd900616e436d83fd0486460a1fec6db1a760ff207bd18f048a04a42398803100e10d436d80f720cd424e39d84f681ef10bc00d8807101616e400c86db0d5a1c1484d80f71a77244c69d4473900611cc403909288e704a48c78019003610bc2168245100e202c356844f0e0a052c85b85b90db611cc07bc07f0486080c07b44738db6244c84c82f521a6417c8ad883f0f9a105a122c8031016463c09488072202468c40386db221e113435686db0c5a18ac3178015048a4534884847303fe0ccc18644738fca11ca8a6cf53221144068c7880b100e424c36d86ad089e1134382910123421f945168aab154a277c3248bc3210a453207bc31501ed468e21a8d218db634828d0c7e5145a2acc5348a431db22a4a8cfc733233b1df44dd519b93d6073c4e75199850a09ca8cbca15076e290a8cac1cf1845391e52d8a471c8e298a8c9ca97149e29c46208a60a32313fc28687d4a31f202c000518d9542294c53a91311715462e4ec878913b5462650883b7147d461e3be87ae847708ec0fd8012a2ff08e40e0517585822c228b9ca531f3e2a3a89bd13713c11916322886ca2d31df461351658efa2ac28adc83f1a81452651e83b7141d402636d9008a2873fd4533513f86ea349a632caa9147e31944ed51179916285a888c8390e1d43061c09064a17f28ec39d8a3ea0730aac5cfc77d1fd512462e88a6488af11a4362423b8476004a000c803046a000422b8b9f09221c2481c90bca11b42ec84650bd900e41d632485b50b6e28944e48e8713c9) (q (ReplayFast.packedGroup 6 0x7ac72850718db600bc38587911cca41c45298fa7149941c636d802f0e161e445b98e65236628a4324858f16c941be0e18af49ccb28745328a611c671924690c33f18392dce3e28b7314a6293c7278cd696e72dcc5d8ca71206631025b9c44316e629d45478ba38c2e31025b9c73b1a411f1652d8a47234e46aa3c8c02f0f22178c2c886750ab61f140004791805e1c2c36d919d005e1c2c3c886db17462dcc2c58e9116ce11743fd8317190638cc5178a9f13c229145d889fc9c6739948378e329ccb2c9454c4b739cca29ec52c8a9f08d243945b94e659cca294c5188a1b2126293a732d06d1906110c838859716cd320e5358a33143a29948498a60974700bc38586db17463a4422e8c829c67294c51890931435320e85c8e3315f72bec5144c6f9466468c50e4ba3a35e46d23c8c02f0e161b6c10c8e650f22276454b8aa114c629cc5288aa70e763cb42218c5313e91e46732802f0c861c2c36d879118de0ce4589830d0b162e8c0f391ad190531be732802f0e16086436d91b51e5a3a4422e8c6f155a445c4f04c6fa36e31bc83791b0a36f336483086bea0df110c8374c6f94ca29844e789eb0e7631ba8dad1ad1dbd1e46732802f0e16086432186db0f222c4c2c58ba1174629ec53a91b314b51e4601782190e161b6c1ef8ad90f213996017870b04321b6c8ce802f0e161b6c8d78e65005d452e8a58a1ca367110c3d1479199b246cc5248a7b14ea296c3c88a70a36733648d991af233946ce1e783d117a6004c0088015128223ac470879111d946be66c91af171646c64e68a531916280a8d7d1a90f1211a44ed8e55142146b63c48a74a35733645c551a98f12294a8d3c78914c9469651789e1148a253c50b519d99b22a848ce8aa6a34728144a789cea343099c1368416a33b2a5c531879114a1466618d89faa31f036c17e502f9cd229e27c1caa31482284c4a789dc95f728fc8178a1084ef0f941f3827702c62bea266c4cd1f05460e6448aa0a2fb450c78290212052249c8874cbb8d1232ea8b5c179030604428a6c4730e193b7600880131dba23828a0caa3152e40a461f513ba06e2f8c509512fa2d62a92843ca631f7a421a893ca1d17de35fe6bf8a049f433bd41b58fa0a24b0ca44b5508d936242344cc511b94b629bc7d38a7aa233004c00a88e0a21f12445565089943e422450d5109a26a456481884910e7613dc5198fa7147144160d2867aa2033b0440a50fd95ea29aa4c9c05d13250ff632683fca1f729ec81090f9946a2d3450f50f381ce00f2876c1650329437e66680931c1a18d431b82109f5b3eb47e145df809e237c2ef50d982a6055417850d394ce074c53550d194ee074c53d50cd814202f2731c1871cc5431e2988a04a17b1dac1cc88289643005459045478a8e1f8285bc86f036542d61d988aaa15b287c16189eca137292430b8a4c95c324444cc8a530f122b8459247918e762eba289c4690b763f0c1248d170ade205c326879102ca144a846c08f01122684234849885bb0b742a64c638386318a843ca27169a28f2479c9410ba223ca83bcbb313d541d63c7846d0d7d41ce1ea83d3108541ae045808d07d541a63248a249dc30044770506784d20ae24bdc5db12f5416e0f7879119053e0e268869e8d8700e401b86c2985b0df46164f518baa3e0a79fc5db1e7e205a5c4c4450e9e1a7a570ccd718461e8c5f68ae1099a09640a484f317123d42824c9d10c2e2752822c38710510d261a48d26805f2fec36d8807101628b4893802f154a201c555878920d6232c83c402f8c9200bc83550419ff60c3a13dc06104f54026513878914513f6606485609eaf2aa45478ded0f5907ce16488ab17ca05ac05181f29ea7185c51a4f018bb6176442e46ab8d561d7c7804f498d161afa797c4671649264e0688992881f0dac20741298d5204a2782ce4f14b13b9e2348bb70d8614c45f74e4f948e17445264cb5858227a43dd89c497ab29642348a7a893b127439649939f8615824bbc5bb102d232633a840d0ced216e19e8fd890870044773466b8bca41021dec58d077918361e588428aa7026c05d437b86f6232222dc1dd0cbd0fee0308cb4857b27545478c8b14150ac65528a6914ae29e481d8c40848706e403140f784da0eaa000c6db01ee138c09480010e0e1c244c984550aa615642f685e30036201c405824317aa0cfc4af42439016201c5ea8847166500064018129048603dc21a86db100e202c00090670b7610d436d844f1e9210b42bd8705089e1ab427185bb05620fe42c6860c82530fec07b84e30252116a11aca4306ea27ea094c8031e0a03dc27183fb12ee202c11a842d00361ab412181291ea6201c42d860d057a19ac87e8e4e8cd720f419c8b13061a19ac31d820290b717a41fc885a857b1b6c2dd8063057a38ac1ae9124857b0e8c7278f2f057a080a7a9ce910af618343fa815b02ba0bdc403885a9e0b200c40383fb101608d4356824301ee1b6c882842d0af61634271909b07f2183276fc9d114e629d450381f120f13a9676f8a2c9c9b297c28f8a469a7719bc20b4bef939e07c45024b2f93ee2ecc51f43fb97de03dc2f6824309c610d436d83fb165e3a9c6f7880720b50fee5f780f70bc617b42ac84e30b761c2c897801b100e202c1fd834112bd33ce39d8a3a97df1c44597c44f231d264e383845a92ef) (ReplayFast.packedGroup 6 0x28cc810861707664084782917108d21f7c5d4856e8f872c2c3e1878e970f17447238a3322ce0b245c34b0b86862c2a6c7c68121c51af634084430dc2363c35e869f0ef23662585c131161544ee3718c22a267329c4e350c98fbe432288cc9b70ad143964fe8b4d13cd432656d82f09fa33f4450e50a59d7628ba3e1cfd10f86424e53d90572097310452c4fd9a2ce449a3e1cafb1db21f0a7e8ca6b1f6b2d345194ba394062e8c5034f558dde275a289ca8b149a1a042894edf93e6271468889e68263200c0984ea981e23cea70ac649144d358651289c9145228641558733230d326e3998c9a97a32a2c4ea8e9f141513ae18f8bdc826304c45e889f509d604c47ad8a2697a313ac0988aa7154600bc36d8807154244c439a8bd113b2309c83e8a3c97a32a9c39a86db151a1eb428f8a5096eb4504553413182622dd401784eb0db62f44748880708ba16dc63e85b497a304c42758bd09a13309c4f34bd1900e418a5bac02f212604a40988b7515c242925bac13109d6423c098802f1aae13ac36d84fb17a2342463785b71fa21e0c5ba8f5b139227fc6518a1a9a1320f42cb81a706863ed40408f6c97a313ac098802f212613ec094903f0db6425c2db8fd116ea3d6c4e48a1b14321e0c19283751716309c39886b7038637c25bac53113ca3a644e289e713d224044a489891d820ecc27b8b4d08d234243a6874b0bb61f84430856d03d61a2c1a980a310a513ee3248fd11446185c27d41f3875e07ca4c9c1151a1d05c666c899302e21afa4c9c1d314aa44c46b0486394b2083c6b047f588862952329d1310ca62a6454d90c9149d194e86881d314aa411c6b0427b84f6450c70a81d3206114b62348bb71d4218a47aa427ba176204c70a420f8f062ac20b8c7831535052e5588a9f14b22dd453d4131805e05c4849812915c2264c75484eb0db6201c3298fd90ab61fd43f7827b00c6083c2dc814b02620e9c04082ef0a5a218a107c4db0d6e076c257820e8297052c2dc813100fe05fc15d84188ca71b6c754802f212613ac0b88129100e16ec7e1827b067e2f443298dee9d5305c40178335212604a413d8fc31c9f16542ad4e3d84060ab2570c5e30b22156a44ace3d13a905c636d880702e2393c88a4171912a201c01784eb0db6393c0b88f2d1d22194e22e8ea918fa40f451441719d522b848988ea902e233e488341719d5228a44ba89db221e2a3c5088b4d102e37b41df82c903e20dbc18186c50f6a3134329817108ce0a844d94ea9955227746458a129c9f00bc754889495c3294c7278c88912b201c275904f100e00bc849812909d61b6c2cd8ae1209646c444a913121ca3b7c493907d207943965158aa90d1244ea825d04b22321a2439a90e519f2144a570d13122662b845238a1b1492294c298868906931cd41a44ae1a23644cc898833515c2451c50f891912c2296c4e88a750d120d2429b8535164a07ac65d8f1510a6119c46784a6a28f11a48a38c7d1451451e23484f7228e0354493892f14c9451e89e907d147d2b8639887350d6e299453a81db21ce11a45708f3aa26744c4899511ba096446c88c513d9602079c482511ba2fa322288cd18d14ea1f6c8b9504b94ee40dc829904a994711a465151178682165c06581a30a3143967278812a1a7297c52d8d178c2e345a7aac783144a26b44b68925147644f41b284f7169a34243a6874b0bb621743628f5506a1424e275870e98ef004488c4bf183862fc260acc7714552ec660a8a4f1762298260ad0d121a6074c49889b9182a2a42275c80709d541ee83d8a2692c7033c1a0859512c53e9e3ef82c91f3e282a773ccdf0fc13afe2cb8dca9ccb165c5994c6388862bd4631854c965306ec01f4afb9462393c5a648f791ee29bc2348b5703ce2c04570c0d50ad923de3e183651f3e3b4c52d47c394662e8c51a478f943e287450d8ba3144503863d580e1122226645268a47182a2922070c68101c2144e4ea8a6f0f76282a070c6db0f1e2ca447b879101c240843dd8e4681c325fc07085128f233afc4e845138d02144c30e864d1dce059450381f11ef1144e34086c320b6144c23484671342217a3c7c7e1059228147238c2483f33fec0fc46158c92456475d45138d86395435f898d0f1e217a275c02f0e1613ac41d8513144e2a5c5508aa7212628f2289c02f09d61fbc3858cd90db6144c5568a5921ca2c945c586148a2713ac3e18001005e20e441d87ef0e16445c2ad85bb226913ae017870b0db61e442758a27152e2a8455386490e7613dc6908a3c89d73994017870b19b21b6c2758aad21ca451c6db8dee89d71b6c017870b0f2239947d3859b15f62b8488d8a29125a25d44da8a75151e185c28984eb0c91446e2cd86db005e1e443858e651f4e336457d8ae10e761e2488d919d09ee2e2c51a519d8f121b6c017870b0f2239947d38cd915f638cc88dcb8b143d2bee2c38def08ba2c94514864916ce334457d4fa7944a42e43248b670b0e41b2732c791005e1c2c7328a97151a2a845318fa7154d3996017870b0f221b6c7329117155a296454f90e5222a363c754911aa22f00bc38591089ccb1e440178e6514d6296456c905720e3310453d4e65805e1c2c3c886db1cca41c4492896d135a2a6451289d7151640c483090b90c920ce4568881706ba0bc405a874115a21d0c4bf885d0a96))) (q (q (ReplayFast.packedGroup 6 0x44660088015002623aa87ac0131281439e86e860f0096422a5d4c80f20422ea286ec073154a4374425c689109543760398a6921ba28b286fc0b90ba6152a86ed0e314f1428638390a09d8723c47614ea9802e3aa286ac63721e9434e321804a9f570e547d54fd78a663f5a5a4c38b1691191e0458646996b1f7465a41f9866207e2021c2d500853b7600a8edca0b71b8c82d50c38a86439a220c6f308813e3641f8f8ca17b0ccc86f50af8ed6435284ec2c322a9339e0ff8ce6a10f20d485e4ab585aa2ad25c9c331172515ce284857280a309c402843ed811602341f64647831e191c88c4f09813a08ca039c80300e53c165468aa31542235c5284e9599b21f8270fcbb7143526ee4dd8a269b1f1ba46454d61946627ac65b91269377289451586dd1ac1235e39989ba82973a543ec4073826201cc0a58e910b162d1422e87f70ffa15f441c831701aa235c19a88072262363c6539133142e284c50786e92185363e5138a2b13fe27240f88bd78dd21b1246bc0730262052c2c587f710722d14403908f0b6e235c51389c90dd23c2246bcf5b1b1e279a30aca19159227920a5c14b0c2a0ce419f88071c2a19245148a1b201227fc4e4868911ad2e865539029222918560a58615066a201c5d08aa714b2445437789e0974318540a58335100e2f5c18b8ba11b312f5e5eb8a1a97432e8470f8a3897432e842e88f048c2b185484f503da3062a8a814d0290dde1b9c4ee502994aa3f6637489cc9c3f387c5464bd7944e27243778bd69e0b40f43448789169a28c450089cb11af1bbc62d41f5900e43720a5cf0500e704c403981f5029616c641e8b3a829715b446b814b100e16c27e8cc891e8f201c53a414b8262052c46b890300ea2a345488a4d0dce201c88d4e7d8dd227526eec7e1196730f4864490394c6299c4818a4698f3076c78749038f061b9c86948d7826201cc58681f489f7138c35841f580e604c40a581f5162e20f45a984fa8d1b313452841f580e604c432981f4845301d450f41f599be052c34a880703ea24a44b88a6320522a345398f4713e907d666f86491bb901ce0398131170e447c0398131170e01cc0fa8fd10452289c50c8a2b13fe1e0c1db89c90d171ba40f8831f08db32cc62d42298262052c03981f51fa2190c1148a3d148228cc486899512aa28d45008e7d0a620b243f0868b0d1a272c37481f11ef21b1406e80db08d211b44db884f1f160a8446b85d90a421ed2114c07303ea3f444038c79120633c427b90ff059208a27e8c1311de320e4774c59706821ffa0fac07302622e1c0fa4ec19eb6279a5c3c5971f25240e87384f683eb2e1c66f81f5121226445138951210228644f2890313fd07d62cd8ec11dd228f45208a33121a265451a8a0113ce14c46b188170bb6176446a8bc510ba221c43781f49dd33ba47ad89f49dd33d6c4f1894f1389240e48187e09bbb42045848a289b1f27e485789f699e32a848578aa298f3299c8578a64970f363c039488590723772431c2670fb101ce039856d954e037e8498a6a80e736640398a23143e185c84540738262052c403859b00e60be435e8b87124226a45378a39149a2a3c298846910c613dc5a682d10e821d0c2ed8c410ada2164314888501bd2e1e2e88b8717532d3451a4b87826201d235eca5f14b628cc52383650766185c7cf87df1fa225fc6788f03175101ce40386bd00e629bc50585310592218a039c5d100e5218e5848a8e8d7b297c5198fd10b762e1c27b81150e6216e488986b084531f84344903c82e3076c5724073969a17440398a34829708a40b8814b1d2211742c58a9f154e04c457e8862829705c45358aa7153e08a409886bd15621b740a546bd94f62a7c55388390d7a29620b8c2290262194c774909d02e228ec296c4f7100e354a0b8c52d04523a4422e8ee9100e05c45518a6314a22a8437991b282e331e40b84e1386821ff25f2c2c917c9194e41e86528a5b08a4296883d0262194e2cb8e128a5b3ba47ec8653152e2a6c5388531149e1b9c29641f58592343c3f083511de216740fa8f788ca73ba484e8ee90ca62a8c7918a3c8ca73ba44038652a06b0cd43fc4fd99dd245727d3ca3b141a253c4eb4ee98452363e41c81311bb92dd67818ee8961740d454a4229961608a45ba45558aaa1f6c6124b0b8452201c13d4229961608a46cc8d8f1446192451c83351c3f282c4a789d49b1f08a45858d8f148a427c5178335223a285a6c7c2291616363c18b83351742387c51289ff139230d440390089c3f17445a68d631402387c4e54ba19fb2287247bcbe3141508a611488f70aca2a545468a5f151604c43fe880717422a3c22186e10f4523de1148a8d15161a045118a5f14de14c447b8da313e123de585822915162a343408a9514be29bc2988a4d0dc2288c3f088f71f4d08a61148f0582622cd26c7cc830f87174475d42299616366411487c3145e29ac54f8a7b1b1e27f2641c807190508a658582291b33421c553422982622cd41144af58dc22bd242ac26d00c508a6585859b0f8628bc49c8981138229ac54f8a7b20ae291489c86810a621f846c980870ad20b2416782d103220354235846d142e2d3c580885510a60a44446886107b63bc41b0816106aa08a443647c39616166c3e19159206217442eb85d514660d9427b8751175324544ce885d110e) (ReplayFast.packedGroup 6 0xac45394abd984e28c2489c735165d16ce3738b248a271ad413786b087fb077417a427b8a260ff413d857590762b6213dc8070aea200c13d45759016201c039860f1006244c1fe8803100e144c40580730c6e18d419c8ea920c607e47b485750af21ff42d98129086523ae8d38a6291c723ac46d88ed11c640f448f49139e8e441c88a902b157a244a6ccc92d12ea26d442f4d61924a25b44d6885e98df139c3ba4895808200f42c143ff81da0cec6e98e0c87fb202c039860f1ac2144c1ff88031e920ff43858fde8e1b07c44e543fd9aae112c6cc858f0682469444a8c6f0ba21c341fe84430316404c2a84895912a288a57acaa7153e1a0457a4f4987fe144c2c790bc87ff202c7ba8803213e19247b78f4907fe2722827caa713fa29144f08987142d412e3ec87cf05120ae270fca3d1c3e280281ec6ef191540a639d89f6a04b205c40a910f0e7640c2810c2c106ea0c643f0911d102d3ffe5d989e29f073e0c5154fdf86822cd26b0c5130b1e35845998803108d35867ba880b00e6183c22585b7230a358462688030ba211226b0ca63229635827ecc2fd194e460276cced915153dd6289858f1aae3dd42894f699ed22c027e8c70f0ff93ef650d8f6113913dd685e80ed06763aa483f4f6984222d3a7a4c64914313d1e8148aa313b21c045284abd8c0e44542e88abc9e0b29944e78c8b14092dd655689fd15623a1c4f0427b96ea09ec8988f049db32a444ea8a4d151e110c56a4eb38c6a18dc00990d49cd30c6418f89c497970c645e5468d8d1a2a8a55ecc4d157a2942723c9dd19162aa2711ca3d1c3f272c6458a3e9bff09c41d54dd384220c426acc03d007e0c42678c83b162d33be54689f1151e45d45054c839c5e1f625d8c3c91ba52ea63718c1c96eb2dd454d4ba3859a214a5baca9715162a7c5278cf915312dce5198a6114ce299464d89ce95f70f540778b4e9253017c02e8774923301740ee892a92071cd447bc6e922d11f1678d8f3105e2077406580628f471adc00086b28f1f0b146d646bd8a3e0a8c3da46618dce3f62323c46b1e9118fe385829a8c77273c1928a0517de2f820c7c18f0ca114d64fa89f31ed227f2289c7e31016021a27fc6470c990ac68688a70836f0cfc41e853b1ff60c34330863b036d0a962cb8f6c81c301cc307908b01be038440182b1147a2a9c152880719e10c0e6198a0e856301cc30783030d120a9427f82b118823d1a27fc7db22dd0c0e039860f054a24641588c41146a29ec53b83651a4e3d1a158ca5514b228c41b28d27100e294a152c8390e163ba2070c0e1147a0a944018aa6854b2a5c27b873b0549038640180e1146a29ec53884f70e763d1a070c0e1100e3362070c0e100e6183c1588c4114b214b48af8a3a85630384039860f10723afc18140e19006320a043c2b10a6a1af404387db0fba200c0708a8d14c629cc7de8aa71e6e2e6c5688a97086a1cc4358870b100e40f2070c5350d7a021c34487db1e8e201c8b940df80e6183c49489f4810f021c5318a73144e14c44018aa701be03845518807154244c41a440e190062a9c531883b16a62c5c54b86db14a2110c3d182a481bf387c513408780e6183c57d908b1006038406f84ff152a2ac4107808701aa2c040f386c10dd2278227fc8030a26240c40180730c1e14c427f8e231c8e01d227fc8031761037e40180df01c2200c27f851394ee40847e844ff80e603843078903060714c45db8be3140503863c7883b100601cc307830301c22d4c58b86db100e2dcc82540e180e61f1431f850d09fe0c0c41d880318ce144c5378a7b14e203847ba87ce8a27319c18185310a262f8c5d147c5860620ec401833f00e6061c0c2817b169e10541ae87c514f6408440b47c59fbe14c476988f6860720ec1818b53162e1b6c40387c4860701cc3079171229628141648a5b100e29945f786c70ace0c0a57dc0730c1e24a64f689eb0a6237fa35ecb7512521f6c039860f19de24a440180730fb6183c35e8ba91ab228e45228f9f15f5391e36d88072236413a6acc6891d663b6470d4ba9975229ea494c0730a6a24a45468a6314e6289c4fa85311ab233ec70e80d5169e387e5f18a0e96eb200c6cc4929925201cc307908a925314d45ba89289b1f272c6c78a0096eb01cc4018d5919f6183c5ba8e1f169e035472380871529391e5a780d518562ea270fd093175239a41648a011c8e2d325bac9f113fa174487249b189ee4094409492990061af62cd86bd14d5212e41f82b50eae1e5c3e84535803e28b45348a790a622a944258da2803f437430790e70a6a422c316862f12523d6c16a801e9253200c3ee862d0c5e190c2cd8b751c3e24a44d8898b147a2a9c13a8fff169a13dc2ec85db1e06103c43288a70b39387e2cd860f0c862dd43448e1ea097412c53d4e1f900e29d46208a528a6b449c86e860f2112200c29a491994b6299c3c18cc1148d14d686e90e70c5e18b47ad82d50a6a007e41e81a70686165c6ab8f6d022604440728b8f01a60ad41e7801e8a6b0b0c321859b16ea438c4d0891912c228d453d8b4d07660d7c2ec85db0fc214dc29a85451e060d441738861035e214a5bac2c31466267448a8a6b06be2d341d984f709a22dd270dc7db1c3533be70f8a1e8faf1f5c67787d0a24f29cc53185311b46289a87ac011002a43d288ec54505c5)) (q (ReplayFast.packedGroup 6 0x2a0a8f9c09923e315348f7ca5908862a7a8e2ca7f14ba274c54190ab1495440e293904aa1571a0c683c4430df61a7a57dca4908864052062ca09076e28da01fc03f0e120d0463c403f8e1200fc062833515f6380470b8477085a11d40ff8d570d6247140cb877295f7341c01f87b92155031601f8afb08ee00fc57d842d01893ebe1a08c4a95f71c2457d40c59a0e20e4384803f00322c3435887730f72032c70b820100fe03d40624d13899a344a792c56100a20bc2683c709160d2e762e38f8a960729142e38a32807f1c248f4803f206a2bec7f2847b160608042854b03a1ca2e7257dcf251e0104b622986b0818b0d0489991a2807f47a4384803f018a020403f812d220603bc1008b02825b031403f8081105a47a4384803f12321dcc03186b109ae11ec46286d504022bec096880c818b47a43848919161a140c06287730d6243a4683857381060ae2281cf010f324702062c709007e47a41a080c500be20b43848919161a01341788f1b029e3ebc23d85730106140c2dc82b9101a1d5c68351ed876e0c02881c121220547ae319858b0af947a63848fdea1571c24358879b0f322464216844d002a1b546ab806304020cd40cbc0e9032e032c084412d81de04b45a780b3215603142718062a24344842af51e79416184c50451e583ce2f728f1c3b7179547862dd8e8e8437161c10d8aeaa3bf02040c291dd96fe37ba8b3caeb097215fa3a3c59522cd050e3a38142880310942008e0ca3b716448aa51d983ba018a4d9c01b08cf06ec705429d88c6119c56241658a3e3c6432881651366064c44888510e920a743db51d798d22a2454a85bd14d5475678f868f0ea5474e45482c51c761d4a594d1d30676190c8ea80170036475c75a8dcd019e0bcc5948407108d475e55885c10676299c60980b505e20d7447a51d58d2a474c55885c10676257c05a80cf1826299a8e9d1d523a62cca8eac56523a1474e41883350c86355c6aa80d5169e04448b59132a3a3166c2ca8a5514ce110c2de901497e32fc42a6455788a611ec2ab8ec4920b1d1468d467d955e2a944828aaa85b3133416c854a899b14cc2988a6c85b331a42de8a8883a3308c0e481d10d06335c5f684cd05b20df43f088611ab63af2280c5010a1a19f2567c09f028a2b3a8e7cd571f8303441a085951f82044a144cc8301060a2471787ce990734fc64151cd81ce400c36c48958afa03ac44a51c786ea315a8c2c02f23023a3c0394f179e2e2aba0b3c16702ca0bf2378c6f1153646143f2423184621caa378c6f10fc913be7a087b509de471a7a7cf4f14d1472e53586db0e0e42ec8d68a9f175e29620b1c1dd0d6504de2dd8b4c80e3058c09b8070a3931d043a1886091db0054008801311d933fe150886889e313c467f87ac9daf1d2c76b51c7855607b403883ea8d7310d436d86b8a38b00548af51c38ece1f4a780c7050da12aee5058abb05f9225600888949d8723c47808ec28dff218442e88530dfe036c6e2518d823e0d5a43dcf4110f5098e13182409d5703a48d2492f807200d449789608dff21a442680db1d551bf637e86ff1399461637b8a548de31bc48c28a569e9f295c2218a9c958f297c5638a8a9577288c50583af14711bc6378918c8c3318647a7432186422aea1b0c36110a14706383850690cf1fbc4334155882610647e58fd504e205541d451bf8dee2a5a8dece87147538a67148a22a37739345334ef794b6299c5238ef714c546e65468a5f149a46de6208a6e9db33b6452f51b5856e1f428d9c4170202104a55bc9e10e8a277255acab5156e27ea8d8c1db0d6d46be55889f906d628aa8d6caad0d062a7a8d5ca5914f62d6454f51a994de35ec54551a78fbe0d4a8d2c333061d39ce2c98e72a347355c084519d83b21aca36fc6df0dd6293a8bdc41522f6106226dc503192a1ac449484daa31b1bf452751858de62a728c1cab113c2309c52251818d5200028becaab153a1cec55951758dee1be44e650918002200c3b84247848e42428b9c5bb19ad45be0d4815302ae15728b4c6810f75459e061855e9f5b16547b580cf06823eb42ca8341157e00043fe515f88f6141a8aecae51c6e077c0308452a2ab20bc3fb5147943228ac4e48a291fde28ba8a0ca1b14561c044e451398e621ac485d5133a1b206a2893cd6d07c92eae5d58012a23b1cc472c511b948a0edc50b50f58a12143436850e79026205c3a290a8a1cb0a2414286d296eb2dd454f4e9188f23a4286eca550efa294a6a1c05f1a852b7e283821115be1b4a86ac2950f4900fe01f80410da912ce23a84b2912b00540098894a1a31b5436882930f49431e2e88c4696f72a444f88b7b151d424e533877d14c92dee4ea8e871515141e36a8b7b0da1140e28385030da1142e369850b0da942267e58414a0c746a4528407384f6007c315880b00e540f63448726a0572a7c5588a4513c2326c5564f75954e291450b89fd13c239a47ba4dff925237fa809c3b71eeb0b0456b4f55972e293c7aa8a968c7718ec4f54cf386ba25da442cd7323120edc67941b7803638da070c70b1109037e87a8943223231044c5401f84f61f8c405801f00e60384316862f01be06dc13d87e3003e0384039862f0686069c2cb8d571ed90a961a181a705493dbe0a9841a9e93165c38787f689b7144c35884db00c5374e8638a068563) (ReplayFast.packedGroup 6 0x2f4c0b2893b0026004400a80df003a2e3c0488ee105560c94103891f062a0eb45dd403182ca24ec0098011002a037c5c780911dc200c448f8325003a0aac66188d1062a0eb45dd8f5c8063059449d8ee1064a004c008801501be0074155863f128601b459088af00620edc160800f0b2e1fdc36d85e1134e14e430f8bdd11d2037427785688bc30044009801501be202c7ad88d082cb05940368da1164111064039090810b262c31f89430026004400a894100e614c4042416580da165c59040859dda269a036d1190c7e250c0098011002a037c00e806d1a2e262a036c0130022005446d8013002a004406f801d0082470447086f30a3e18fc4a188af010a185c007816500da11942208f19181a3d848bb8da682cb18fc4a186170026005400888270082470406f801d001e004c008801501be007447086f30a3e18fc4a188af010a00c47b091771c121eb478c864b02ca3b7442c88e911ba1782413c0130022005406f801d0082470447086f30c7e250c4578085006214c430b800f1d42364c70e8f6102c918fe2c780150022004c602446d83e211b2281c31f054b07c4111c22318b5037e88c80150026004446d82a50022004c00a91351286010431f8c770a06262c2348d591ca6037c49d8e5503e20c7c111463f9ab2394c0088013002a0a9489a89431dc245a44c587090082024436a42a58026005400889410c7e1c2403989a7054a23844c58d591ca63b8406f893b104e23ec402894f11a1209e2998f728c7f004c00a801112820a9447084430c7e20b441c8bd311e61a6c45d8073101610bc7d088168c7f00540098011054a238406f893b1ab2394c770831f0c7e22ec039880b21f6234477a8cdf104d18fe00a801300220a944708941088614cc8f88013002a0044770863f11f6201446888e31dd23bd2471cd591ca60b2406f893b063e00540098011054a209c470463f8026005400889410a660a947b988e0854b004c00a80110082140c152863f1ab20054009801111c50a96009801500222504020850300e6269c06f82a517a6171c2998c48854b1c2c41687630d62114c26e80612095037e00a801300223b8441d8d591ca6037c77a833f04ee0a94385911911c22d64635894296b3262c36d81f116b10a9606f8b0d1de9037e0098015002201048ab84c91016269c8e989430c3e0a9463b850301bd0a9688c8013002a00444a085331ab200ec22182a523e32c848f4c5bd0a91475638488c4a3a7004c00a801109920b5401d8b8f0686163c83f51578026005400888d11076310c6ac8e53077e3b8418d82c115ae262a89ac5871809356619d8015002600446ac4f9b86323e6a6e8c0cd0346042a0fcc7e903f244d449d41f9802a004c00888db002a004c0088dd106463bd40fc891ea26b1fa41958ee08abf086c2af4ff38abe138c66e4afb89ba138c33d47d78fae2bec7f9513381d6039c5d5803c95a715e40c2850686e70c9415581cf076e0b045ee83e503d21f841b88373133e0b943428ad2a1f709dc19a81ec9e43161c1a08fc1019e2fd4087811310623c827ebc341084a38340bc91329f4b380479bcfa50da9001629988f51026152412e8145099e217442c804f10f2230c4738fd7000a02ec16d90fb23aa1f82002c005013e3cdc2234fd78a6615242678443086e1d4c87d80bb013e02743f0871d1fad43ee2a484cf1d12474c42644f5800a02747eb851709ea12a287cccdd0abe11443044d178f061b9c68b4d9da3022b825fac5951f823eb48078f6b09c6182257dc52900c20ae2217c34104ef47a413b4363845a0d421b0c36306c109de57d8bf51de209dc3848b0d1f5e334c217861721f52bee13b8bf51f5e3bc401f880b10122bec6ce8a9495f72bec40990818c262a2257dc61323e909de669870904ee2bec7ef8a5a9b3b3bc401f8a8b1f5e367257dc709161a00fc7d78bf504ee42048f48a7121f2202c57d50819fbe29ea13bc03f17ea334c7d7827714d647bc60f42778e122c3401f8faf19a609dc89a88c508ba42045a68e25146542062b290810ad109de7d7803f19a6205c1ae82f1016a202460982769f5f3ebc19a8cd31f5e0cd45fa87091de200fc5868b7d23e203ec8ab51f196fa163c19a82f31366257a8abcb7d0b1e475c4058335062207f44af80b5100e442453583d723e13ebe7d7859503d93c9e00d842d1e4d38a61648d4883db1c247ef81ec9ba7297c56385489b3b335c4048a8e83db3bc401f81ed101620148eb8d9d14de297c5638c1e9b3b07b4405803f100a3bc48eb8d131ba629c46ce8a5a9ba707b44058ef11b06201477891d7007e344c38483411aae15ac2b4864d01aa11740c588c5021202d48fb91f314d609de5308cd714c907b6778803f0e122c340f68d630f22344c40182770a7b29bc2988a5e84ef0f5c689859b2102374c3ef8e291466296c5308365063e14f427b8b4d06a21cec3a885d71d1609dc1a94e298a6243ea0f6cef1007e1c24586834117ea43ec8ab89d5149a297c5458ac71416288c1648a39063e26a44b489210fc215347148e8b194e3a84342809b03da214c06e886ca2af185c2b4845d118a455c88491ad17c628ba778c7091de147e630f8e249ecb28047b28a16a3ef47d48e24d139a26133452d5157940a283450889c7140635cc8554d639ac6455a6b9cd73142d47d653f8a890e76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c418d8e27100a2862225cc75089620148f9444b996e112c16090910db60edc5e58ad701aa3e9c2c5880113b636dc2bf4fa78c9220144e44c75938a278c4f3894f100a2792225d0910e122014225880521221c242018c751dcf28947d38a9698eb2014773880521221c24201907b100a31d48f9ca0113c6271c4ad89fe98eb200c23486811caa274c63a89c4a3e33b9c5384fcf9f9e293a848c82d0fee165441687f70ff2200440288030806165c1a0858f067641a4689864913ca42444ff51918a6647a2848ca290d0631827eec08100fe1ea27e7c9e9143627344ad8a309dcf27b44e88a1f12b628d2059c0b300f13a6e66c8ee681df3a6c4f9403d81de00f27c7c6fb1907073c35046eda1222a02201c70b105a1fdc7c78c830e161d8c35982670d6220b47e787f903be0a2400d84030dda20a27c7cc830e161d8c35982670d6220b42c88ae710523f3c3fc840303be412c00d902299071d8c385882d0fee165c6414db385260a143e8428999060a24359499b93d2266c4f54d55959227ca470c1a7107e106a130c26111c209a2679c8170b4e0d7408a835a91c309844ea8d851b120f2418b8e0d13a223844e98fdb01aa3552470c2610c92202c4e4440b8fa6102c3e7479193b61cec4eb4485889e1ada134c649139109864e28d89062e3614134883713c220fc4ee8f5b13921e440d380e506ba202469389da81cb1044242805d04c20d6c4058cf51fb6039409944859fba0c32134c1a7138a12143c88419082a09a47ee830d0f230f247ad89c8890b069c242879107330e645734791834e12142dd89c513c21e4420a83c9192227223c8c9e119e612123acc8f513a512160d39017138a1d64242800f07a203a420a841904d2355c08481591fb60ea2242c9e1034e149433f867b139a16342c9862d13a21e444e789d30b8e152424291f88eb3069c80b8cf5001e149433f867b0b1a164c28687910eb223843b48bfb1f191d661e483f113921d8c3ac82c313ae36cc4ed439987323e3a1f8c82907e2464280bc2b5202d474e0d38835067a0e5c20d8fab056e24dc57391c0927f17dc49f4f379e6e1b428e0c39722af20dc41451358c2e27b2499c343126544663088c40a20b1df47b0509195ae274a0b8c01b02e1411e3588f6f889a018a700c45d1fbe29dc1a08c79106220148238e010daa0a4c40090d101020f6c5a78fa48f8f0e5c49b87c71ede0bc2144c2891fcf099c15c4fcf8ec6319c416870b12323ecc7dbcc8305120ae27d0c0cb1f413ece4198ae7209620a42938d029f430ccc178476f8ede058a7b9c8bb036d3da671b8fa522ba11d48744f618e023d827aec701184d3cf61a0859700993bd606a88e89dd3273c5028bef09d53b863e3841a9dbb291c47c8a5a8f2f4764177450b882a106c14382ba836f142c36a8e0b21d206da3cac7950f2e003a752c82f1d7d05e60bc81770629024604080909ca727bc7bd89ea9c7b03340ae855c9bdf16541a080cf021d2ba623c90f51bdd2b8e5a788cf8102020c1ed443d8d0210f422280270a662dbc3c18c310fc21b0c0da85170b4a38b405384f310a6228c46784a90e66461c5718acd15d138264828a4e9bc3295452c8a4f03a629426d3ca5519c62a6a6b7c8f9147935666268a849a3f291c52e8a5f1e7a296a58dc15100c5031e0638078874f187458d41d7a0ba0bc44af81d7074d329652f8a5d2376324a0c1c3351e7601fc0c18e3c8447163c3838d571bc2088c19f8b65194a10045054ca5951a1c046ab8c5b0fb60cfc5938b651e4201cc8eb8a5f15b62d9419f8519081a0bc2111cde10e0e2a343808a390076282c7db831f044531de41f9104981b201c218872e8f3f3a945594297801e07ec7e7879f052d09fe319827e980b07ec6b786d297a711dc5c7c57b0c622b4e2bf8ad30af52d667d18fe6964318cc2be81770ced269e35986b103ba1144031498b81a217e42ae4943a1ea141a4a0c613149924f63ce879f001d0f361e6800e923f2a2430f8a7a8f4b45ac108475b8da6142c3d2407d941216f4505407b8efa2aba03cc07900fa01ec00744d58f2601843ad87d309aa202448f872e92773f2c1e68416923f0b7c5c048fb8686163c3ff48f38b2e2bfa476c79b0f32003a450c8a10b05238e2c2857a91c320dc1cd841491b7205c55948d181a2018a073cb770af615f407380eb1756400a45dc1bb040117862f08a3a915f164c6d448439ed6403c2718fb2904f3dec519463f93961c0c51845e1982e28c2277c5c10fb6204c38e85a489cb00d401b88d3129911b63848f5a812f147c04b43dd8b1645520fcca37127a274a0b2cddf13d9037e272855a8123020c1ee4085866a0bc2036c5bd1825010628f8d248077355c7eb4031949e1ccc529401d9a3e298200ac6f92329004e3a0881280232cc4324400f801e07e4421400f8026004400a80df003a059449d800f11f600c44708ee119362004476403180da2c8400980150022003c47d882f171e00c477a803b0b2e0d040878b11019e021488c400f82ca24ec5c780311dea3da472983b70026004400a80df003a0104770831f001e02447d2898b0f061ba42364091801e2e3c0188ef51ed2394c770863f1286004c008801501be007436d87071316329488c400f9dc2059449d80130022005406f801d11c23b740078d10806301b45908031105e) (q (ReplayFast.packedGroup 6 0x3da65cd8a909e43014c1a18b270b2e2a446df903714ce3e4454d8a550886200c8f48a849c331c1c59e8df996221c1c2ca8b0703933da470c81b680a7163c52a805316663f7c3838d57153611cc53381c9088620bc296ca9123223322239c3410b1e3dac79082f78ce2325a0e4c0531fbe1c1c5588a670392290417b85c7150a202c2968a2a85ef2ac454d82f71012335c55442f788e62a6a0e4ca5514ce014c7968ff50b1e3f7c3838a9b0886355c36d8b33068215242a887db016a044c206906f05ed014e1f78a1313f2277418d858f00a60d0c0268a9b164e2ac41f78a1313f20b040e491af13ba2e646b8d19510122aa20e4caf3137225e449882e1102a205c17181c909a235c42dd8147016a21743f08cdd1ca2299a029c3ef142627e42c78a410632014c0268a9b1dc22ac41ba8df9102a299c6b8902080a70fbc2c7805313f20fbc50982c114820c644ee858f16222a6c7f4c1cf1d9a2ac4770c8050b6d3b361ba82e080a71fc40298a8507ff202c2db405393ba284c4fc8a4107fe2a6c0e780530b6e0dd4759c80515610ffe2cd8a1313f20c641608d4b07fe2ba46fc8ab1105e200477080d50afa2f7431e81e700fe1d6a6fccbb31f3616ec76643ff93f20ffc2db4d4b803611dc7d243ff95ca070c4028df900a50fbe19d858f199a2b041ff8d4b07dd0ffe2c78ac108f233340c383fe92873fe41e886d512860c2c7f44df986ea2ac21f7d0030af234321e2c18715bd0af603987fd2302156c2dd88030ff63674385884720d21b6c15e880b0262428475983cf2016079c1f79042857b1b6c1e282bd15190f16385913100e646042ad8fc3049216ec1f086db1006424455489b5125a2ab455089db1bda28444fb831b03e20b0440b82fb0f5a0df41e383c50e96366442c861b112637e2848c70b0b761b6c40191151912181a834c0730ffa46042ad8fff9f86200c3fd8fff0e16211c1c981dd05dd3ffe0398d9d22213f3e0678eea8c2b440430a4fc9902e2cbc66b90a891ff163c07588fe9dd329245388a6f1dd229d27d3c6831b453ba68cf8a769dcf192474d4ee19426478c4fc4e9b9452288c5158a191392441450d4e9588ee1b42723c15904da0bb41d04e2781f6391a6dbca09196e404a636c29104092b6e51986c18d82291a4cdc6430c9216dc50d8cbf1441250607d8a911d4a284a43fcfff140120b63d58bdd1eb607c44e442a58d76279c4e28e9905491d6616082f90d7632dc1db8f7505f60dd45f781f10eb11f1e5e08ab08f870edc1f246c19ec2273a31dcc69176518e64f389f9193627ca302c74d1e21143e4fc899b13e513fe43f8a6489d7291451987c31471100e2518fc881f7100c4168e9301f511fe52f8a4714ba298c4858a5a8897360c5db40fb889603ec275880321221c248fb8a5d14c63bb452d444b880603ec4168dcd148d100e23f844b0806355c8f9444b88fe112c07d8403105a298452389cf140a28cc34087bb14b631ac31d447f889603ec20190db1b6e298452389cf140a45a452d444b81f64244384882d14c636fc71380fb21221c245318d5708063e9a1f9c31b05fd09163dd89ec81f70914848870901f613ac201880510023a6a122d091089613ac416833f072e1f1c41482f10b762b6a07dc44b105a2c4c07d824502062e4a122c801100a13ac84887090806481c27f80fb1d4a4244384840310023364402844b105a2c4c19c84eb10061b6c6c181a101fe24dc187831107e6079c3f088290c7242b42dd8c6d1882338c54b40fb9d4a4244384840310023364402844b0672150c27588030db603ec1cb90db1b0611fc0f384ff0a1e18e430289f3144a0b0c12246398d822942302ce0318d9143e5268a8d171629ba27fccd91abe368c804447f92820c4207dc82d2122112c19c8ee1202e3a942a188031052105420d83d10f9a1ef400784ff02b6181426c8ea508960ce44168b131006424438490db01f618e479d850f003611fa27fc44b067242447528801100a13ac4018d570e12100c5c990db0212360c06a84ff1d293b864118ee098eb17ec1cd494181aa1f8427fcc2b21590c4e07f83128897112c20184ff100a3ba47e744ffa122200c2258a4b0e12100c275882d149a25042de8805146229345288a4f0d0227344888a1b1f9e31ac52487e10c96416c16882cf09fd112e275880321221c24416844b18ea2a046358ee914da3e7c53e4c75889631d440190910e1220b46358ee91b06380c7734ee9905a3992773d1b7151931d640284eb21221c24201882d152e3b9c75f8e9315163e7c538444b905a112c749880321221c242018c7518db29fc4e98a8118da27ba63ac80521221c2422584eb080620b48f8861f1d7e41a45db89f5147a31d44ec4c6d888631b2275c80321221c243ef91f71a2647fc90292091dd214cc50481f121b613ac51b4ee9a4124244384880323ee4814774920b14653ba63ef8ee8a41747dc4018d13105a2b62904c80323ee344c903c82d1d254816540853314c5480e5258533148d480653f853314c147fe4e98533139d47f6030805d0c0a421a8fbc82d1b9a47da8fdca73178629d28fbcd57080636dc8f9ce271f4f258c2254e27905a31ac2254db7905a36fa225d0910e12100c22589f313ae283451d8987152d112e8488709089627d451e89d9100a31d64ad8a26889731d422589cb1402) (ReplayFast.packedGroup 6 0x30e06180788183030403c40d3825e01e2057c0af00f1006600c80d2826700640994017802e04ca4a5c9d30b8e273a413cb03146d18465448a950c2229ea3aecd1b13e10aee52688f914dd083e5428a811496345c536415582aa1d5c3ae87311e8e0aec553820f230518564f78f5b14410aee404815512c61cc430a41558eae34040aa82bb12c60ce40e28809104e161c6a686a90ff9209e3248e151a6216da15dc75d12c61d5c15d875f9012423a15dc15512c61d84680875f0eae1cc47a382bb14ce298c84b89cf148e1e0c6138bcd1466297c19c883d034a3f2c28542bb8eae3d1c0aa875d100e1cc46bf8f7b150a274c54087830b2e309c29d8a3682ab055465b875d12c634043af87570e620aec413883d102616ec2cb8e10857705543ae89630576209e4fe8aa7142e209c4f042bb8eae3d1c0aa880712c61cc415d89f1151a282c41389d48577346c5428a81193e292a0aac7571e8e355c4a583ad196e258c40387611a021d7c3ae873100ea06841a18e1b0576389c0aa8415053205647ac8f111c29389e41e91d70c92266c51142bb86863f2c208850b05760a0c3f7835b0f42146270dccb70686252c3ae880712c61d5c3298b3523ae344c404914b1f16423a4a5ccb70eba201c4b18d010ebe1d5c3988e1b1012252c2244e1b907a17e42c88e11834a390a65bc75d0e621d5c4b18f470f4e20246b147a79eea1e9c51e89e713962804413c2c11c211e9e4138aa313f227743d38a12904f209c4e38f13141d209e7348ac9054a27d23accf4700ea209c7ba8e1b0eb2278c4e38cb7238d1d6670d8e69102637bc3ac82a49c3728dc5818812904f446c8a480c5104e37f63c183b71e86271a55ecbcd157907060ed81c08fe719dc3f9867a92c720244b191cf1a01258e3ae88070ec21d7c3ab873112c61aac42d8dfc9c0329ec5538a8911f229626fec9630ff2211c6fcc5970ff9258e18b833f066a447c4098def12c6171c54289d30dd237e24b1cbef12c537e654289d31e2628da6f7d01b14c50a1e20d8287082935fe8eb88129363456427b89b1146533063c19057198135c682b8aa7041e330653d8a591c363302698ca1b1446345c50f4abf85421eba4b1ca1d229635fa10bc21713b924c6309851690ab190c829460785ca153415781ca850f0a1c016407580a62a8c52a860700e62a1403a858f0b2e258c53b4075926201d4509833b164e014c3038073150a29547528aa31992215203ac93100a60be403a8831100a3e0a03ac05315462afc3ff831706820d0c4ee807514812afe36d893100a62a8c4008e269263014c3038073150a299c55885c70a6626e44bc8931157d3326076833b1aae3aa47eb907e9653355c7ac4abf800a152a3fac5c117651d1e29c8b088c0f1fd4094c1290e8e014c2ca83430ffa1b6c2db88090c0d258e4858a9092831b6c698485591f229da3fac74713f204a40298a411426277455181f11f72359a3a3c12901eb033c1a08d571f8203d40bb896308a23ab442a82f282ef11cc63540f59bde0d042ca8c9702ee1d1c80780f48253165409487f5157e27e23fac1290b2a1fd453b8d4d1b9a14b466689411d92355c2124941825216543fa8a771b9a14b4076833b16da012c51547f594aa014c551846905aa165419d87fd0db62c9455488090b6d04a62ca833b0ffa1fd402987c714ee04a454285390c3e413240dc0cf20b91fd6029859506763f423e3c0ed043514b68038ccc87ff0d0c1fbc5950ff90e7e18f82c11e0d075e076833b1aae250203ac1f117c227e2029c05314ee0fdc4fc8d5700ea3eb46f78ef5150901d61fb89f9068201d42cb8d571e7a2a6c296882f156220f452a805314ee299c81b8443183e15342e380b5150a044c087880b034606740eb80f5002e257a03ac3f70a5a2a441ff839f0fde1f1c54d87f500ea211a3fac3ff14ce27e4296805314ee200c6228a851dea38023e3c39f00a60fdc54883ff14ce295453b844323a2307c542880322850e7e02983f715220ffc81b8a6713f229541a0852d14ee013454d8d570886307c2a69143016a20c4775839f05e10ffe4fc834100a629dc2ca8fad009a355c5428a9b1652258a1fbc52d07ee0d0c41883ff156227742ca804d17322a6c16a8d710b6d0ffe29683f710622ac4029883d152229dc5338b9b00ea1fd454d40758a5a20c441e8a6700a62a445588a770e0e01d21fbc2d50a5a014c52083f715361c1c6648a6707fe2a1440d859722aa1f1a40dca77150a299c54d87071522211c2de8c1f086a206c3584cc994820b540298595009a0cec50982c1009a0c5c8f28707036d0fde16a85b707ee3aca4a0c30f0222043c8b580cd03510fde52089dd064a073c29682d50b6e203c1ba884707ee1a545c386db1bfa20246a9452d80a629dc296833b1b9a3e445338a9b14aa110c4a08ab117363afc54849418a5a0cec7c88a9b05f2014c53b89411dc22ca4664452d80a6284c7908df9153614b418b83411ed13fa63418c829ed3284c52089f905823fa44ee452d80a637e454d8ee314ce29542218f6915621fec2cb852c9ed3014c6fc8a9b1dc6299c52a844314ee3fd42cb8f689feb014c5098f211bf22a6c5208b3313f20b0418c8f0713b93c860298a77068636fc7c88a6715363c8452a84431fea165c79589f913ba355c18d8f59016a01627facab114ce))) (q (ReplayFast.packedGroup 6 0x3e4a0c7ca230632063c2ea85bf05450c662eb85c305471b74517418f831e28640bb8a1d0546333c51742a39446272450d90e11452288c2e08318831f286c5118177143a147c1da8595031e021c3d591411f7a147c4e48cbd0e621e1c3bc8909132225441518ac3144a2144383804d19961acc1248341087b06ec0ef43b58f56288c3c291411f7905de2a181770c8616f436e9158831f18740c742a38de6147c15186bd0f6e1e1c434814282ef021c5118177076a3cf451243b5810e05dc51189c914363bc45158443076a021c4e48ef11456200456a8a28876b28bc56a85c714520c664038a2082ef288c04389e502ee1c243838a2b144a27247418a1915960c065178e87100228a20bbc9e51446021c0bb8a1f0b160f745e98a2f0b8e28843158b611d2203545a28a19060227fc6b18bca8603021c07880f303fa2eac36991410ef23fdc8a341778b2e14c42b289e5010e24244c8895122aa28bc2ed85d90ca628645c389ff1ac6337c18083191d9a079c0d68e0b076a107412986fe810f11cc50d843d00e6288450e8a27010e171c2de8a2f1446266c41783350f45021e2398087143610f40398a21143a289c0bb8a232232287c3a6c58f199105de2398a1b087a01cc5108a1d144e1d3419a817706ba23d4517882f0f471fec47c858b143d05de239874d066a286c21e8073144205dc5138bff03b63cec07688f9143d1d362398087143210f44f2899b0a5b2ecc5174473810e10f450e8073144214b451185bd0e9a11cc51580fb214911ce2968a2308e6286a3a6c52d1446286c21e8a1d00e628843098097196228aa296ca1b087a01cc5108a1d144e14b47778a1e8a5b27fc0438a1913920c7c2cb8177144e2bf4515852d105a2792296c087143227240bb859715fa28ac15589ff063e289c0f88a1b0dde10f450e890913222544635882f145e1e0c5ee86050d8a0b341658f951dae2174231884c810f05dc2968a2b0e16194c0bb8087144514b65138a1b0a5a287c234843d143a01cc8fc8a208a5b286c2398eb1144511ce21e8a1d00e6025c510443d82ee289c21e8473038a0ce45a98a231456286c28f8d310b0e1d32239c177087a26ec5138c7102aa286c2968a1f08e630543d188f9144130563568b8688e714b450f8a1b1392286423989e5064a26ec60a882f145e30ec0bb8c7102aa289c2c88afd14561e0c37486b7038637c45c5452d982a26ec2c8843d0f8e14b2239c1771376305421e8591144e2df450d8d571b3a288447c8473143d31c651381771376164457e8a2b182a1e0c4178a2f1432272415586e91fd628a260acdcd08792bf63858afc937728644e489bb1456289c50d86ef1d92288a4ddc59502ee1c2c7c9843d81ea10f23a6cb271dea28bc6498a20887b289c4e489ff13ca261c50c8177010e0864511430193fe28646b18d6682ef27245138a2502ee27fc1808a1f0d021eec50d4177887a05dc26481770b2a27241808a1f087a289c0bb8dcd1072288c3a68ee114411d3621e8a2702ee03ec5178fad1432289437189e519c230ec1928e6118e20ba2180c43d01f605dc2c3874d14420c0487b89bb107237324ddc03b145e288c2e08eba8603289451389c90dc6289c4ff81f102ee161c512830101aa15fc22e8b56860310f4513817713fe07c42c3830110762d943fd8cdf062e0bfa180ca2713fe07c450c8d63063e0c02456c45d0afe0354180474d82ee289421e80fb145e289c34089c90dc6201c514873b22e63a3c21a869e8dbb200c510443d944e3054517843d144605dc36e880113751b762c88a250a763cac4f28cdf164e0c5c45689c8887b289c60a8a2f14561e0c51286dd100228a43998bcd1435064e30985bd0a661b7421e854882ef01cc50e8a210a6628940c9858f02ee1d3451185bd19c6286a3a6ca270d02272474f8a2b10722ccc63089e482ef064c2c78a2700e628740bb89ff0e9a28bc60a8dcb107233223a6c58f1d4a33220c9ca2700e628745108a1f1dde286a0bbca210686286c7778a1f0b1e2c9c5178c1502cf20ec3fd40878686289c32187e302ce1c2c6468b351436165450f80871b06310450e41679456059c50e8073144216f430990d682cf28ac1a18a2707c224244c885951392450450d8d571a621e0c28f90db02ee28bc4f28ef51442184c2e08bcd0c9e205c3a5874d031605044288425112227fc66f81930636059a77ac807057934c63218d309dc3242c50d499b80e6287451080fb1d4a288c2de899a9d931e0c7de482d99be20b2759c1a7066e1062721c6f30e92073462a4cb18a8614cc2de8549085e286c2218a250e163f7c84548bf888e22fc2914bc79962204a002c005013122763ed87df0a8d07de44e81f690f71bd41558bc71e8221ec434814319791e0668089a68eff03345a586b108a2113c72180628e571acc4d381dd01a215743008fc310191916394872b0f021dfc32243638592214c427886d07760d8a754cda90bee03347578b4b16b2390e8ce80c29c4f00f409080b29c37164c2ae8eaf0185385629584fd0c6215ea6bfc58d1999345e54a851f156133261f78cc89363203c4d842d98a860b6264fc80f22111f0e18c87c2959f008c56746f18fc61bc24b1c325238d04be3f1821481930b048c74079819201e2093c12700f104860908078825704ac03c40f181e201e205fc0bf00f1) (q (ReplayFast.packedGroup 6 0x14cc2e388170fc20b6c04c47d795b22f1a3bbc5cd1a591cee14c873a8dbb1b7c3f244cd9f4639ca14cc80f1aa624248be870905321ddc85f883b0ca61b7474d4299901e0a646b9890922fa354c3848777217e2c3443882c11076194c36e88fb1686475c62584cd1e691dde40782991ae61ddc43882070f211dde4078d53121210bc8be46dd8b2a2da214cc80f15ea1e4400f8ee30532354c3848cf08533203c57a8791003e3b8c407801f217e3b846a987311d3e1c2443887770dba0ecc32488390fa20a645dd47779aa61c247708777178e1b4422e880f101628823bbc7d70eee1e4457a83ef01e60c3c18b8ef48eef1f5c3bb8af51aa6203c6738315061a338418b87091a6245f277ac80f1dc51f5e79087771ff2203c23c8f59001e0f547708d53003e3c1c60a87d71dea2112783c0f3101e47ac7834f599dc207fc3698f219aa6203c484870922f93c1e3f4917c9deb3a7c36e90d310e13bae18586d89dcf18c4319800e8eef354c770880f12121ddc8be4ee3985245f2770cee31aa63b8474f88710e12203c60a90d3010e33c47e485c1101647d2771cd531dc223b46ab80e90b2e0cec0ce81109dc3203c484917c8dbf1b7c8df4ec98fa234fc3d4473b952e1cec5504e9f866a09da625c343133529c6384865294331b6c645499b82ce29c450c8597168640c46a989ad124a25b43d5880f1d36266a50ccc4b1aa5059e0b38e9e933700148fa41679432203c19d8a71168601cc8fa85c702ce205c8548b671aae3d544cd8af482cf0cec50c81671aa528662cb858f0b2a01cc50c4e9f952e203c6b98cd90f2241847aa8c5a94e3354c6698a9719b2165477183f7107220ec36d8af520c242e45c581d714e13a6e03990fb1d23202c730c649010d38ee15b8fa29a6330a43c84057907e23b402b8d309be303ac2c6857c9b6304ac8b1880c9b0320fc31886331a6323b400782b50fa1338623b847901e62eac0784cc9859638ea65ec47708f244ca60acc15151532c63a1873b1ac131c62b28617182a40ca484cc710f21007e00f8791121245f4638cdbb15e9305639d8a8e978f29d439d8a7092132f1c00f8909062e42ec41d827715b22bd460a80f5168601cc8fa85c71cca09dc0398d130a92110c50c4c15907609dc75f8dcd04f61e8c4064bc7803e1e444848317217621c4194917d1076373c00f890921761e44438832922fa20ec18b8ee316862bd456c807323ea344c2e38c2514e23bb454b4b4394ca1cec5304af594a61cec5274a199b62464a00fc909062e42ec8d68a9f13c2007c4fe9137065245f441d8a591dc61bec87e401f93c2242418b90bb003e35cc191917d01ea20ec13b8f5514d631ac50c43d1879e0f440074a239ff622ca00fca5921760c5c4848a9f003e305c8be4a219a5247d250ccaa714b246ac1048af4803f20ec13b8a5918d63734553801f1375242618b90bb12122784522832b063e0c948be8d7313fa09dc5538d5714b225445358073137627fe41c8a951fae360483849bb94d631ac7328a7b0c223102484c31721761e444848a3b06560c7c192917d1ae621c413b8a971aae3d54527895100e648044cd8c6b1cca29c46d88bb693372a5c66c90bb107241847eb8b8b14e124263c8831721761cec51f832b063e0c948be8d7310e209dc6ab8a53121229944a8c0cf0b2a37347e088391dd5242639d8aa12176150c03991f5121220e47eb8eef14e924266358e6514ea44645474871a05227ca416c83f1faa105420981a5056e018a3d1c38116920cc41e48b6d061a1bcc1ad828b037e098c43846f38de605f400b46f3816205f4099431994ca3dec54142a38b0a11e42bd4229976a0c320c7c58d158105de3838f8a810f08a40bb818f143a021c50d8707144a110c36d86dd14561f6c2998f7d054505de0c78a1d010e08a450d8707144a110c0bb854884531b745158177045227947ef8341143e1ff450d8597063108a61148a2f126608a4517861d05aa1b744008ee68c3b165c8aa42298dba28ac1148a250c3a2b2c50c461d845228941a1818f143a05dc59a8a1b188e287a114c18f143a1874329834314462cd411446dd8dba1bcc66a80868de7021c50d85970b1e287c3798a250dba1bfe41d8daa8de7288c07d8a2f031e431c50e46dd81f628bc0bb8087085e3aea35ec59115fd187630e8a188a5b16445a1431997ce288a0c7c0870b2a05dc18c8dbf068620ec418804d031d0c6623989e502ee286429680fb0632200474d43199432021c4e4859508e627944798a2b0c3a0c64517461d82ee2eca239c30101e90c664178801162228a464d8a2486030cd42ca8dcd019e206c75a8d57021e09b47e08c9701d2018c20681a9105e432a0c7cbc7145d05de0c78177143a1644180831916ce20bc517808716fa1c1c5128aff14561d1436d85bb0ab610d440a835d076b1a9c0e18bfe863327940bb8a1d031e0c040e28a19010e164457f8a2b170e3a943838a2f15962892180c18f13fe0c04417883d145e286418c89e5040e272218cc17701ea2872180c177143a03d40bb8a1d031e16440438b11144a27944e48aff14560c040438177143a063c2c88b11144a2bfc5158acb043228620c7c177143a165418c89ff031e28ac07d8a2f02ee28740438faf13ca1c242dd87f70aba20ec05a8f9b14310c660bb8a1d0b2a021c0c78a2b0e12) (ReplayFast.packedGroup 6 0x1ab48798063096210cc22e852b0f0639ec18189d88a57447c57a86c517de14ac1b2870d1ec914ae40b88f51296209c6198a0887bb3ac407e858b166620bc0878f3d00e6355c15f808705fe447c715835d102e252c4138def129e2d0a17fc34101da2d3c04988cf0f490afe79e858b1fbe1b6c599882f068201d415f80ed01ed0afe0398809174208ee89881fb1296209c6f782ab0476171c78242979786299211dcfeb150507ee0fd8a01138e283c50890ff11ed07ee0fd9149076e363c8c441fba262204c39a8a3f15421a2c4ed410f81fa162c599882f1d62043c404902b01fa162c599882f021e3ac403a81fb047620245b9423b901630fc4a588270b8e326c104c809150507ee405834114c229fc2e388131012266a087c10f01fa1c3c7ef410f81fa3f7c6ab83ef0b162ccc41780870db60d04758807503f628ec51889cb1402291451987450886082434f8ca70fb6043a104ca330886315434f82090fb63de4087c0d516c2043c4138c5083f70fbc6ab882f010e01d40fd823b141a3c8c50b423b863e08ec4eb41fb87de021c41780750b1607ec6b68a9f1af228320fdc1fb055608ee79189e083f7358c1f28f65194e035407b40fd9d6201d400c80fd03f620bc7a48805047627cc4f389c5193620042da423b88da021a0fdceb1003207ec043908f1eb61f5a0fdc019052e07ec03a40fd80322d141ee80fd04760a5e404902a847700645a283dd00ea03f40fdc1fb04762e6414b89e7138a202464d89f6852f07ec56489cb1012073c6118a3e847727cc51d8ac9153d07ee40490ba81fb01d4043908f22021d14813401980ea162c00c8b4507ba1fdc5c382ff171e2f4c23c8a21052e03f42dd86591f4615f406a80eb21e6003c8ce81d903f61cc411d8ccb0ef20afc2958813148914ae043852b17ca271a295cd631136021a07ec58b0ffa2f4c5c7847919ba03f406680c30c662d6400781d918090afe4f489e71eba271214bc0190b161ff403a8b8705fe2f4c5c78479144214ac3fb83dd168a355c8ae8ae512a607640dd82bf1996180c5908adf052e203407e86650af2042c60d8d1d02b20d6a07ec58b0afa03f43f9460395ca07643018ba70afa30dc3588b13052e31ba295c58b0c562d8407e80f90fe63a743358ba70a250bfe2c587fd062e0f745a28f47180e3d1c40482ff0f4e45248c48dfd1b1d00662c58d5700ea0064417883d0fe203dc06a80ed0db61c1c15286950a56381c4e58a0103e20c6c469465b9a321ada295d04f020214ac56442a593ce27d44f18e69054914ae40482ff97423e7487f873513b62a844c38a3e8203442c04340f796b615f200cc7070db6162c6ab80750ff62b6475f831705fe2d842be91eb0afe18c45bf847d001e006c29580190346040432d81331ebe03dc35b886b12a609b44148759180e20241ad8ba11f3a43fc1d687350582276c56b8aa081ef1cc45a5875880333afc38386db00ea042c33f85bb02b604cc00c85f71f46301c11b80f70e6232dc6ff87a7075a0d6a07bc7070db61adc07b880906b62e841d689130f4d14ae29584e100c221aa17fc58b0ff60c5c75f8ad90e0e1b6c5e38ad900ea162c36d87071d7e03543fd8c15100a0c5c62582c105fe0bf41db870d2291312e3838a01138e283c50b89031012284260ac58b0ff60c5c603c0871eb62f1e4fa82a513c52dae2e68860968728242e38a0496270a548914af59502298c4b78a3c848b278c4f48245138928865d6852a92df171c5a648ad94c6299452386e71ded22160f38cca90e307c467547d793e627e43a291010fae3ac432447d793f627e465c89e88f23355c627473b8b1614ea36ec5b7010e423c81387450c9240fc88042998d3e204c21a91e083af075c506801f14060a641a183411402271c4b786fb1c410a660eb8a03141a2844341801f19a6283c3708299140203d44e38e2113c50a6641d8ad9180e281a0ebc595003e0cec6e690f719a61ff441c8cd90db6355c4a882990dba1a7451e8a3f0f122e2c0eb8a348dbb165419d87fd0db6357c4fa8b8b03ae27b234ec01f15910a6652789cd146238844f441a98b8e001200fc01f15e9059e060914f021d054e3198b6a803f0a64407801f0dba45f202ac3331d59007e4078153003e47d43eb8bc70532354c0b3858f00aa21c459980f510722d0c7018c1480ab0a640b3880f02a635cc3dd90bf03521a7402a41a98e760a640b386e119b21a8c0e7879082a7054c3eb858f178d054e3eb8bc70f76354c666833b01da355c088810f02f6054c0d488390ff51f1e0008ae0803f007c3eb8bc7053201cc3e387bb0fae2f1c14c80730b0e007c85f8e8f0b762ecc85e8870803f1eec40788851ae61cec3eb8bc7053201cc2c38cd90f22007c0f888ad1ca91f5e40787d71ae61cec234829919b239543c847d78e7611a44078a21182a1f5c66391f48faf1f5c43882991f5a01ca510c7d710e2354c484c8391cc91f5e3c8873b0532203c00f87bb217e0dd42b28167039e24246e687d705c21f7c5db49098532203c5a180731a2630942e391f48faf354c41c8c708f77203c484917d14421654407890922fa354c41d87d7101e24248be8d5310762c4c6b9879115ea1cec14c8cd90f752886407890922fa28845a1833f053201cc8fa85330b8e33646ee4a2190e2203c484917d053201cc8fa8b4319b2)))) (q (q (ReplayFast.packedGroup 6 0xd2e037836b178a205c2e6834b239113ae1b588170b760b0c17180b522a10d2e268806f06d60b0c1a583c50fc10d2e34887430695135653085c714fd11be4be8935158910ee0458a8713a6449453f434b9c7e1c7c1a543c58b3e356c0d7909c8697371c1ab426984b63fc40d840e1a1ea0f12045cf5b01c2012c0458269069607e451d434b809603840458269107216444e5896b0636372c50042698096038441c8dbe83f3164457e41f580d6047a070c36b01c201cc0fc826903ea0d2c21d84d508de2a4226ac83b1b562a2a1a5c0e10d2a09a41b5880f069507d613481f901c20dac4078a5f03ea1a541a5c807204907d61b58bc50e6201cc53087070d66070c60483171f2220ec0fa426983f20384039826922c20d0c41e87f90e1201d2134c1f9107a038403983431f220b543298709204d07e6070808b101e0b541a384eb00e60dac4798a411a4e0d2a070c08b101e03844138c9081c33a0c40791d71921022e1618bb315920ecc0708695003e22144ad8b85027a1344781806f05aa0d1c045859b11fa3af4321826881172ecc56487310766103c113808b01c21a5400f84d5170a0f8434a82c305aa0d1c0fc88bd20f5229641c8b1889ab0f84384879317022314606806109aa0a1415c488587c20dac47a880703f1038604587ab17660ecc5c2813d1592134439882c31e0601bc1b5880f01c22c5457c82e310ca070c47287530e2e007c72c88850a8615140398b091bdd2216564808b0f560b0c1d98f03176613440378b85027a038458a886511ca1d4c207871f009e237c2eecbb307662e1409e8ac909a20b0c02587e10c86167c2ee40e181160c5c19280e1139e275c2ca8cc481c310ec19289d701c22752045cbb307662e1409e8ac909a2103c1618f0300de0dac0458023013a2194430885d114e21dc44380bd12de151408f806b0b3a1f82045c2e305ce0c9401281af00ea2194565888480df01bc4ca808d01160dac1d983e880df22944ce806f137a13247ad48bd8d02167c3f0406f809201140338069008e01940378d61182e2662037c8bd178a1cc403748bd86522612037c06f15f1229664885d10b8e26a44d288a5137a22f405a859711de26b457e8f5a91df26144b5895b062e2ca44ca48bd8a8601cc034806700ca0124022804706d60b0c17182e7062e165c0268d61039e2612452c8a5130906c634c81b0914b171c5e287e300ce0194022836b05860ca410a82e3081e2e1405b8545023e1f8444688a50b391dd60498f451c19144e35885130ee9226e17f8c5c910b22640ea47f381da0c540ff87f3001d21ee79988ef061d1fce2c681528faf0f4464347c384da0564031478f94ce322453245cf9a72296a157cc1f16aa173c1578e890f1e22f23d3c0cf07b91e1605a817b021503e607c821a8af323d42bc80988efb067c49d45b5907a192228cc33b07ed12fe2998b9c8003000403a4371980a003a04ac80b0a310006000877d012a2ab41b8909307ee16543fb83430f0a39d44238acb0b6a39e21b8c77d000212fc53a83710ffa1df404a8aad097e29d41b8878513b60d0c19d8e752312258a3c2c0011c263a5a2dac0010ca639d43be91310ef23cf46658b871d2e079c50891891acd12fe3be89db0a860254556913100023f7c2c783ef1d2e284486e82071cea194c1a1910f009a155473c43718a861df404a859721ba12fc8878be6812b44c400085b523b612fc04a8e750f0a1e1c3be877907ee0c5c19d834113b6284474b8371058239e44428bdc8b6b424c40187a70002187425f85bd0c26313486e40959266000600080950b6a333c73a45b58fae44c44ed809500021c1c73c85b5151e20bc2c887fb100a021c4ad83411d2d16d61f080950002355c321866b0b690dc619282ab136a24b44ba83e1142246243e1837110f516d640285b48faf1df403a47a7950a1df454147a597e21a8a04ad0930f4e3a5c000880300ea1df454187a5105e12fc3098ded01291e9603a91310efa00044018a830e0e399463584bf0f4a3ba23d3c00105aa01d4402877d0b691e966f68d248ee316f46d3475994aa294c4e68a4f00623fa44f4470d8b2a45bc248c0c302150c664ea8a8f15162fa44f8400180021df418c8491101628aa248c0010efa44c43838e7922ca42ec36d83470b6e13dc6908a40800344c4383831921762ab40008a8f1016021c74184f7147d000618c91310e0e2ab43b880012176190c40985bb1c9e124218cd1310e0e42ec18c870d155a2a0c3ac8d6510251d665548a990432424c2e38c3e8e1b459418c91310e0e42ec36d8e790efa29544ee8a850e1a46546ae89f908863cac2c88a668e1b42ec68d84be8ce31644795431980ea44c4383877d1cf242ec5548aad147e2b2c4fb881506320d7475a466b868216547e08fce8ccb0cd45d4439f947a0e7c50746038e0e352a300c7070d6115e605a835d010914ae1cb828705dd14667ad808687bb0bcc0ee8aef05e1000e05e80031e110c0e71b86b50d6206ec3dc8cca85ff2d7c1ce8b5f03ba0bd45af81dd0c022d2c2ac86b6857f271c5018f6114010a96030876d10d508ee4058086821f27d44e289f90dd20a9207bc58b01fa2ccc1a080f71ed6033c338851881ef03f47ef86db0b162ccc41783411d6201d408786951e7a445c6ab8073057e021c17f911f047603dc1ee81db03ba) (q (ReplayFast.packedGroup 6 0x8fc4c48269137a06c44e08015135a09a44de823f13120ca464789b90e0a1ad41ab8435111d06c611f898904d226f441589b90652011c034804900ce01140328471036109a619689c101f626e40b68268865b08fc19643c18e1220ec47d432d93120f044d4816d065a1c242078998865b26241e28995078226a419683ff1339103e02380690092019c02280651b3243844dc43c1808e01a40248067008a01940b68d9907820f144ca808d011e29c44dc80010f650f161ba832507d90f06034806700ca01240228731111232c211fc23f137a05b4134842f137109a602380690092019c02280651b321eac000808d011e1ecc71687310e661b6c35989ac847f011c024806500ce01a402281e317f62f6c78741e397f235820b6c16d03c608fc13483c10fca26f21e0c33f0b621ff414dc9a91b6a185c2c789a084d30d5c14d89bc847f2654134823e86af1c0c4cc434b876e2632134c16d1002078c134842f065f211c583429b83c610bc14d89b884d305b413483171bf109a64ca880113820fb41b288091321078e0f1826913110a6e380899883c7078c4c4806900ce01940248045008e39746b0816d042a079c5c04215839e0234044821f03cb1bec4cc41e382da01a40338065009201140238953065e35840f181e503760184137821513721e4c60686d6842b20044e0816d011a023c3a286f5042a1b4a12fc75704be0a6a197c953131205b4197834b053626e21a5c98912a60cbc0b6808d011e20ac4de86011c6a1cc436987790f650cbe357816d04be09a64048f5b1321097e3c988070e5e135c21888c4847f26f419587e882db20044e0816d17f626f20b6c047009201940338069008a05b46b086db011a023c38489b90e8a1eda10ac7790f6106c67228d60835f351c4cc416d8e0e26f436d816d1b5e26220b6c7070db605b43f589bc82db05b438389bd062e0cac1918995131a1aac67a81b10d9607f40ff81af001e0bcc17881dd07023f540fac23f095a1cba0d8c6d91fee0c420d7c6cb03fa07fc060800f096a1cbc40482df038e0184842416d93321b6c22e8089011e1262097d14f0165047e3d784f119fd02f619e88e0814302842e685cb10c9028640b881306f21d3c432406f8ee61d9c7e640038142022c0548bc506d6205c268800304b600940d8806f058625f452183b3081e2e140d7813d10ca216442e88e511ba02f43f08e510bb902f612d86990e3e1d4a054c08b036202844be8003004a01bc1b58bc5102e096c26880bd023e103c0d780a9039e370438f8003004a2f141b5881709a2096c037885d05860b541a587e10c92394445140a9978a0dac40b84d10006096c012806f10c2022c4be82c304d20f1405487e0823f000c0128bc506d6205c268825b00de028405e8859116a21e404583e105860efc10a8269065e0b8c3f08545219902f604581b1155e0dac40782c305aa0d1c09a85d7027a34ac5498353062e20fc0d383ad22f502861b582d5102e02f42eb8d2b0142098205ec0bd009502a60018bc504b60dac40b84d100de009443288a710c2225c42c888d058607545f682330152047c035816d04bd02f616a864301420984161806f000600941b58817178a134413487e104b6190c17185451d7a02f4275895c8143000c5e2825b06d6205c2688025036201bc1619125025e0ca45c282e31a5637041e08545014102f60018bc504b60dac40b84d1004a01bc1e28b6a8143167c75e400385860dac1738023036201bc5e2881709a2051c0018695014202f442c8dc1111a21e43f0871f06a20d5c0b6809d03ea047a1e0cbc501160b0c3f082150e3e103a05ec2c306d60b9c40b8147178a302404582511e060d5c0b6809d017a171c08f888b113e16741df83b3078116761b58c0904fb0b5413e40bd86d6302416a827d01790f0e41f8eb2817b0b0c1b582e7178a09441ab809d1e06205c0a38c0901160efc1d980bd10ea22c41e0c215065d0286161836b05ce205c0a38bc500de151405083c104a23c0c1ab816d0b3e37521e0c0a10a8a051c26880231b79000e161836b05ce205c0a380230006151405080bd06d6205c5e284d100de0b0c4398879110e21641288f0306ae0f0c2cf811e80070b0c5e2801f0e2e0dac1738c0901160b540018a9d04fb0ca413041f591ea02f2001c36b102e051c5e284d1004601bc1618af311522164432888d10f2229c00182330b8e07d20d8c06f06d60b0c5e288171a4e2354268859d0a860f042e681b105ce008c42c886510f2229c00141b187820dac3d58d2711aa205c5e284d100de17340128865114e09f42cf889905861f8402181b09147190c75e459d917a0f063d58bc50e8a23541b58d27102e0f04021859d027a427413e81af1d6e228a2cec025178a1d141b5881709a22354693806f058621644328269111a226445387e103aa09f405481af22f107d6616836b102e2f141618545016e1f8408f816d03e90f061b58817178a134446a8d2700de0b0c1738023028e2164432888d10f2229c0018545016e1f840fa83c1078616748c641f5881e2e140fa859c917b0dac3d58817178a134446a8d2700de0b0c47a85cd122a257442c886510c221e44538043078a000c17343c586d6205c2e68bc509a201bc16183c51179097e12f840e84fb0dac1618353213a09f412f48bd84d21f82442c74514c1) (ReplayFast.packedGroup 6 0x22262ee85448d1701d47a3888f0f061a2c1db85028d1728d44e58ca31461140e3c1868b0a062742345c8890f061a2a447cd5714e62a0451e914913b2223618f82ab11d2222e06a811103160faa444c9d3139a3bbc4e7443189aa10c21cfc39f152d09163448244847f29ec7cd89ec823f28f410389d8806700cc11f40158066005408f40a1802a0282237c01508dd21d600a8dc0855f00cc1574873802a407a0d4c033002a06a21b1c033002a0d8a322c01500661912201c0150066100a002c033002a0012303c033002a181a1b0c01506c1050e00a8142874f00cc00a83a68397005401981ca853b00cc00a829c90db00cc00a8ace90d300cc00a8ed483a3005401981d086e70054019837280e300cc00a807090cb00547614861802a472242fc0331b59177e00a85de90bb005445b41f3802a07ca1ddc01500660eea42cc033002a371a42bc0331e3d214e01980151e9921460198d5a801b00cc00a800c909f00cc00a89c2909b00544db482b80663942413c01500663ae23f5c033002a367a3dbc0150066378a3d8c0151d791db601988568ea700cc42746e18066214a361c03310991a66019801515851846019801510d9177600a803310d116c600a88588b3f0054432404f802a013a2cec01510c115be00a88508a8b005442e450b8066005456644f19ea628e2275c08b010d1396409873505ca0c6c4ed44d78ee6269a256c6ef1715127e4f08a1715ae2a9a24cc9ed146a2ecc53d449793d229645d98a30886327cc51d8bb3153d0e7e4fa89d9073e2a9a207c9b110250b4e01982d287e745d472089d687db308c1e2ca9f14d646b48f786a286af1cbc26c8c0c8697007c409432d9f46234449142ad9f463b12135c973145909a651e8a3b139644ec51f4221945a2a9454e8a150d022f8a086c0c121e604320aac187186d048606082f0818f2a142e38a668073106c135850a806f031c090815e806b052c41482b716bd00ce4a2803312fa00d43818958806b10c4019c959006e00d44b080330072088430f861712ca25a45708435092e09a40aa4221806a0ab44b04155806a258401b815512e225e435e8356806f00d44b0832d12b900d60aa8971044200dc01a83ef18d625344a482c107e62512110c34b12f225141e2896d07da20ec4aa83c512da05544b8842f129200dc019822087db1bec4ac434b928a0f144b686f5069620e407b43c5878a05541f78970878b25341f68317078a0fb419f8955062e00dc01a91ec87db05544b88707166909a6380894482ab05544ac86ef12890556134896107da103c35d803700721b0c344868112ea25b40aa86c50ef21e0c4bc870b165a0a246338e490d621acc88989530e5d10963188d7e881f10944be840f084a10c63f2897c884b10c44b68037007210945ab4431886225141348961006e00e424c89790e162cb432480870d8e20244ba4499806e00e424f4431928a00dc01c8431130203ec2564431928a00dc01c843109ae16ec13489610d7617042e8896512ba461424c4431928a00dc01c843109af25a441c84ad92f2127e3c18bd6886309a44b086bb086225940398587093246143f88ffe893309a44b08587006e00d45a08b7d062e0cfc4a691ed12a910c630984990e1610c44bc449984d23f7c4b04431989a2562212c6e112b10a6e00a85c11a36205c2d285a704ba131409d8dc084d30a6c134440f8dd6256214dc29b07db25f4685895885370a6c35d803700720d5c1f689790f061b14373895887db229403943c589ca25221abc9690c2e0ab601a80390add0a6e01b80390db60a6c156434b9b7225a214dc29b12fa1c2c4bc86db006e00e47b1432d8aca24ba156cb5712d90a6e35d87e3005e09a64b285391b4908fe1658ba2843f44d44f84215950a03ec5434213811608ec0f2d0e7104e2b2c26a41e38d6a10b457241af94f618447128a6a830717646c84021802a0084019885e82f71d8c1cd893e82db17d4349408f8b263aa2034c2ff0ac2114468182f480cf14241e84015802a2612032c76d2381005600a823f137901261cb9082808f355c2ca866b01ea20c45b340458b2a3794212817b22dd00560328067008e01a40228049002a26bc04789c101f6127c4dc408f811e26e40328067008e01a40228049002a127c4d7408f811e265441d806500ce011c0348045009200544d789990dde2b64846408f802a0f841e28989011e0c5c18f898d1332355c4a8899d00e6269447a831f131a0c5c0328067008e01a40228049002a26bc1ae8bff1dde26843ba81bb0125023e1e28989002a0fb4835835d06ca0eb44c8834b17fe02141568b4f0376080c0c180ad05160d6c405814d0265023641d8dce8113113c44d401584d200544de8047009201940338069008a078a00ac047009201940338069008a09a46b08015038602240f28e8c8113011c034804900ce0114032816d1b3209a46b0808d011e022436d87091372000439987b081130c5c023804900ca019c034804504d2358404486f5042626e410a82771311022600a81c3011a022410f81e70112023c0d786d484d305b44cc823f137a09a44dc80010e0238b2134c23f137a23cc11f89bd04d200fc4c48317064a3e4441d899484d30a6c01f898901f6270466a899506ea0fb211fcdbb133106c68d081de802b011c034804900ce0114032816d1b32))) (q (q (ReplayFast.packedGroup 6 0x27bc796833f1de2344c5408a4b0d02318a30ac1ef010e1f8c1d1821515120dac4e980ab14fe07b453e861b207e2822225c7e3042a2a240f7808703da29f44e980ab14fe19c40e289ef14120dac30d43a38f5607bc04381ed14fa1854732907d105e28dc5448365089508260f68a7d074620f4732820888771e1c55f420984122a240f78087015610ec4f742098746274c0558a7f0fc608541cb820887470d740f7808713a61f8c51b83a314121b1477e821487470d740f783a303da3a9453e46c583de0d741d1c44b0745199641c8ebe8c37073c160831b05c1155685885250a4e1df400741ef901207ba225c0ab14fe2a240f68a7d1cca20e468a8a8483df20140f68a7d015647d422589ef03de28dc33891c483df112c4f780ab14fe2a0c40291f5151207b453e89d303de2a047788a8500023442225c80501562a0c54489d314fe083c8ca43a783ce2ec2107c9d30156083c53f4209900227bc7438a8283db190c10480870c9207b454281d314ba190c2ca8922841307b454281d314ba13243f181ed042a2a240558a7f13a628dc10489ef101247d4710820f8df6292a104c7e303da08545448a85085e2a0410481ef93a602ac53f87890cca30d450441ed8f56083c30a81ed1512292c40481ee841f07b45448a4b03de20240e9847314b907be3d5864312aa274a0f6c9d3015629fc4008a830e662fdc52541d383a620043f1821501f602ac53f8a830002235c52541d383a629b454480ab14fe33a45cd41d39512150c32191d703a628240558a7f13a6083c51b8bb313de07bc0f68a81186a1e2440b8a8306ca25220f7ca890a86190c8eb80ab03de29fa107ca890a86190c8eb80ab14fe15d40f7c1ef1509074e3218543041e0e9c54480ab14fe163c1f78dcb1502074c542883b0e990e9e10785430c86436c3a6420f815629fc4e987e314da292c22186fb041e08546bb8d96841f02ac53f844317362a220f7c555149502ae0f7820f015628dc418883d14fa20ec5428a8913a6292c28f870110122a0c0008cf683df083c0558a37107a29f40f7861b149620ec542851f010e20c4544891d13a61c046fa83a683df031410780ab146e20f453e8a4b1062475c41d8d58818b083c0558a37107603144048087125e3d6c4f740c5841e02ac51b883d107620c454489d312aa292a055c20f08962a244e980ab150a1c2c41c8a7d018a00fc4f78303086a081c504851907de29745cd8a6c818b02ac542870b13a62a040f780c51fbe2cd44f7833b1b6d07be0558a850e16274c49785191b6e27ba062c20f01562a1441c88a514d902ae4e9844b15120f84107891d0f560aac42380c512ba2a0437480ab064a27bc52580f7125e29b452e8d130c0a3a845db862908d23e2479f86c50a8a07bc2ee40c587c2083c22587ab108e1de43c18a810e0e3cf43698b8713de079c50480c51acd02ae1f0820f08961eac423895d15021bb419d8a4b01ee29b423486c503ce02ac1d6830c8157112c54489d305560f8410787ab108e257454086ed149603dc53684ad0c0a11a436281ef03ce1f743ed864703d6190c48e87b5184e2eec1f283eb1e82132c28a89ef06ba01c42a28b01010a1b0c06a80b5015525764e9844b15121c1c79e8b8713de081c50446ed95021e0c4e986e9141203140f88ca10dd9112e107882f14fa1f8c10a89d30896256607d850390020002225cf611495083e10789591501083e52589d3089628dc10783b705f21bbc0f88d6713de2c1c63580f50e16140c542420f9412083c54480fb12ba2a043839035100a18524aec95d14da274c3f1820f15120854525870108d22c946cb495d9d262822107ca0913a6112c51b8e71150a083c2c78b1116ce2a0448182090c29083e5048e7112ba0cd47c8820f1cca29f24aeca091ce22a142258a3713de185489f820892b32c442c78e1892ab2a0c53e8a8500021c04895444b8fc636fc22589551501112e5258a8706862b643fd8d1314da165c22549559b562a1a071c19d01c6042a233c4670d65097e382825e92a30b7c39786cb19c925361cd9156806b1d8c41a88c10e0a0e6c0bd803492971da44144403845a08ac20142f785ee3daa4a4c809010d25162c8883916cd24ce0788f3a8437477c10d486b90d624be2ca83410f4d248e668866b9aae19aa489c63d23b923f603c855c91f7020c03f915e85db0bb42b048f78ac211447ea4573845e2162294d04b029615cc29448f594921bbc53948ef949a27543808a9091cb27144f4870113f10c2618480b291bf01748e1826712550f7606783330b120f7246ed1d9210923465bf86b084df2ddc4768e81001d057e066815e83c309bc00d81e089e71a243c186bf09e632ea03dc00100f51ec60a487b0917b16ec1a5407b80f62aaa3f5cf970621193e409897f0a831d0c3a08544828315044028a2d0c8617cc54389350e4e397c3968a570e7212942518141059e31342e185a10f6e0d622a0c6430be61a3c3488a5702832a1c3d58a931e2e147c67b8ab322ee3c5449a8805145a216445b84a3117a170c5df87df0a82193c3a981410fd60d4a45ec5450f6e1b0c1688358916f16b42d488510b86167245acd8513be466450a48b1a1e615f2454c1db1bad22966c18d1315022edc52548a3921628c244fc9ed0a7227ba44cc343154e298c5408099016a2ca2447c6c30a89) (ReplayFast.packedGroup 6 0x6be0f6807300423a7c558809514d647bc54f89e1100e2b545564021812a07b453591ef14b22a7c50b82f713c2165c2c78a7b07ae06bc039837321f63a840104373835e202c04382f70b2e19220d7c2f70b2e163c82b81ed14f6025454f8a5913c21bec53581af18821174553830321f61c2489b88c507890c0e1d38ab085ef278417b8a17012a07b45358a59153e24e437d8303039e0fec2038a45078a10341b98ab0881b1c245c081e706362f82203c2f70686101c41d87090ffd101e203880b156229640f68da1074d101e18182f7010e101c5228343010e0b542da846d0ffd101e04a895b153d0fee04a8a9f039e0c6c0f6889d14d50c0e17b89fd06821ff41818a8903da43ec40391ca804329ec55886fb152a345c82b8df51c86364c24d86191e320082181c9fd05ee07b487d8ab114b2166c1d389fd05ee07b487d8ab10682355c50b8f2b01ee291488d888d14f50bde0f68a6b012a47bc82c81ed00e602ac04a8a6b23de0d0459987fd0e1e20e48c88a9484f7211c3fb41ed83da373417b8303101609ea181d08f1072427a13dc27b03da373419d85190b2a0c0c6668ac101da38341d1c5090622061c108430381562a9c04a8a7b0a72296438788391f3e2a5217bc27b154e07b419d80951f5a033c40d80ab12be06ec0498b0114f6247c06a853917aa15c213dc27b03da373419d85190b2a1c246ab884705ee025436e880916e909ee0f6833b0b2a025487b827b07de29ec18186dd16da035440588e901550c0e860847284f707b40e2859521ee146436d8dcd0676025454f8aa71b8609ec85380cf1d5a257c2038b790fd509ee553859521ee2ac419d8095153e336c7e341ed93c2025454f8a1703da2a9c0f8827b1b7e20ec5b78ab084f707b407a904e83db285c07a89fd0582278418d8095153e44dc0f686db0b2a09ec6df85b5145e37cc40491ac84f703d40f68709012a1d7c81541ed942e27842ca8095153e0ffc1fb8a45062e0d044fe91370582296437d8df312b646b44048a2e812b07b404a8a4504f60c0c3838f3d170e27f40db8a1722362ce2181c1ed0606201c7004303954e09ec0f68a7b14b22ab418181f907ae01cc48f8bb6860707b45ea8a590b662ac213dc1ed14f602541d1827b142e2cf428c884714d60fec87d83030c9210d4517880b23ae307a1fdc1ed0ad909ee1fd827b13c10fee04a83a3152a07b453d8a59160e24bc42383d7007e3e7c553427b812a291418f83a303da27f4160827b154e47940db427b93fa0b0404a8a45063e0edc17c86bb093d02560f6827b154e02541d183fb1076320204ac095043229aa04ac27b14b22a9c0f68095123e41c213dc7070ca61bfc52c8707012a2ac41ff83a6812b025413d83a307fd0fee6608ab0874707b438587071ae22ac213dcd9d0a59025603987070ca601cc3838a6b03da29ec54a809513fa05c413d8c4508ba3e9213dc0730e0e02544fe833f03da1bfc5588a9514d629ec52c8807155a136c4f08e1d17ee035489c904121ea0fea04ac0730dfe02520f6c27b074600fc4fe8d570e162cb454a858f07de2cd45b48cd5142e0c5c1818a45058210d420681ed17ba478c0f380d51c2e23b43dc8e592322070c53582e50f0a2baa206c3ef0c06163c66a870b16ee00fc6ab8b2d11fe2b4c5d58cbd0e1a45721d1c9e104f61c2c553858f1fbe2cd464689fd062e0cec5229013142d09ee52c8ab104f603dc2068a9500e60e8a206c0f70e0e163c59a8b110686211a1d3ca950747475c8408c4c84f703dc5588a5904f627843808d5707460e9c56c8bf50686100422443a7901244541d39042874709ec14fc70707fd09ee2c38ab114b2291407b8a95108e2c446e18f6113c108ee0dd8202843f0a7c20a421595721fa205cc76509f502a60318fd502b60bc203bc80f0c1e01dc1d18215047602e46c1827b10161c1c26d80a9043e0cfc59d8c7907f6180435a85131252139c2dc8c85081a32142598cab208201fc45d875a87f709ec383833f18f22cec405844b07f62e9c271842d1faa018c7d08fa4889731e42dc8f0f03ba216c02f844d190a10360578121081a468a054cd831016021c0548076817302e411dc2151d36360a10ac44b1f5a360a05cc3a3017240ca107d0fb0c9102e66c1823b20a6412437a91291c6601de03b8d82816f02dc05c888e8263007c27b40779016021c098905109e201dc40788472092192421786708263202c307820f02621464039420f9016021c03b880f108e3a7c025821e80ef360c11d820f00ee40d43244077a092085430d912920a213c4107831f00ee19c64a7905480ef2e040f380768c37186c8289049042a19c410f842f20aa322c377909a8ce3186c82884f1040e412230dc20f206a112e7488d8283ef1db40fb4215842a112c278861589ee021a225c44b15221cd41d18a8e8897215439a861714ea0e8e4038d82841f183c1078d830c2e0e8c42a844b0e6a1d1453a90330e0e2024098444b90aa185c36d84f113a22ff452443a39b06183c384880b0261083e10782159016360a107c4f10c1e021c6c181310e121c1c8298f231515082655e8bcd139907be52691a9151902ae10781ef010e274c0558a7f0fc60e8c10a8a89041228dc22589ef039e0b0c1928ecc88970e8c54281ed121229f2104c3a3150a08240f68a7d015629fc2258a5d0c2a)) (q (ReplayFast.packedGroup 6 0x27d44e28e6910e22522042c11f000a02144f989e3042623cc4fa8d5f186a2712109c54305ed021608f880f0a8602141098074810b001408f801f101e150c479807319b23d5421880ab1c3e38840428aec85373224597411f823e00142c58afd01ed047e14d830305a60a6c2a181c9023d0c0e05585c7101e00147418498823f355c05585c7101e0014181811f11f223a424b80d51729047e0028543101e283c44c811e86070dac4f442d3853602ac169870706060c141bfc9e913da0dae47c89f4860b0014169870706060a6c05585970a762f04157430385a61c2c07b800485b31c047f742d3970e0012157ca311ade28d214dc543000a01cc3838b87000a150c039870703922cb407b41c98e0e0722107c707168a0c0c41e8b1683a7202c05585c721cd05de01380230a9d03fe5018a51212a294a042c2c1138d005642c82d2800b02140bb80150ba200145a980ff0c920e9c04340ff802a150c0428177000a33c438480730156184c2998b530672174404a8ddd0a92204c40b85a509de130434b825d07d9001604287ab002a001407f80ab166e06a207fc0150ba2202c5a68086800b021400a8543000a3a6c0e94005802a174448680850f560012042c0150ba2083c03b808501fe0a6c34a82af00e90a6e2a1807305350abe6268a49055e27a207fc085041e05dc40780ff05b21c1c0db830506161fe44238b6d1cc10b6607f80150ba205dc042880f0dba0f24873807481ff03fc00a8707041e01dc0bb880f010a1b74405829b880e02aa07fc177101e03fc4238b3c81ff05dc00a80850ba20ce43fe8649010e3f6c07f8c3d01c902161078177002a203c2e88813102e0d7404280b50a960b6440390c2841f05dc1078335101e163c6ab8b670802211a107c177101e3a4c423805b1cc105de2a1801502ee074c405808700e6083c2a1837f002a05dc0e9880700e61c1c4058087101e174440b835d06d643c440986e522720cfc1788435134505de1bf80150ba214cc0bb80150ba2204c30985330b4a131440b825d0b4e04ec1bf869507ae0fec0138421009e230c2238c4d1b36324c551829b091a2c921fdc0150a6640b21ebc53306fe00542e885490e1617445b8437f802a17441eb83fb0156103421f80150c2614cc1f085d110260d2c40b85a50b4e131438b813b04ba0fb4671891114a2167c34088b90fc22f8c160837e881b00541fd80ab07ae174421b840c887f280c6718a0c886f20ec384881306961cc43c98b810f9e36cc7638201037e1cba206c613080f17443b88c4d1c110fee00a85d1100e0d2a1ebc0150ba20fec1eb80aa87f7150c40b8073101630ec87d914c87af17441a58717102e204c12e85330c2616942d384c502760fb46718a31169a0f5c04343ed949e2494626887487af17441d3c809069500fe340837518c2280200ac03f074e20ec56c83a7002a2934537807707f61c247b88e24874f2a441eb880700290cbe29887450d3e15341d38864802b00fc1a183ed002a051641d8e6e802b0cbc53785430a7a01dc5478a4d12422a440008735028a02ac40580871f123cfc615842910ca23c41a4859d0d22275447786e101b200521f6c32f0a8629341fd83ed1db10fee1fd8a8c87db00fc41d8c42865f00fc2ba85431db2163c01f83430a8601343fe80730e1602ac0a28a90807f00fc4f88a39065e0f1640584ea865f150c31d403f901e0fb41e2803f0e0e0cba1e2c3ed0a8601cc055814515221c2c2a18fdf07890fb62a183ed00e602ac63485330a86374a1fdca6f00ee31021f6c543151628e487d8a91028a1d14055880b0c290f5e0a280aa878b01dc8dc4145878a27c40a285c7176628e21e2c80f0f56051442385c70a66293463582bb184a2a3470c8a8a828b05142e38533149a0f146128a8a878b14cc25f8707151a0aec324808700b620246774145867e171c409874515161cc440b835d0a8605142c782bb151a1c1c300817102c60484226885a828b2934026854300e602ac63485330a962a3437389d50f5636540f58ea30a8601cc0558c69124214cc7c48549102e322421b81450b3a1514370845909e90406080802086e72014010433b94222c2450743038e0e14b40e441ed8e6e07b217bc50f13ed07b62e2843f0a36128426941af894a1284115888e820303ec080882f1e92165c3fd83430c3a399440280fb010e11b44e286391b91040641785970ff60d0c75280fb1cca20145888100827311142e28c1e812b17242a581390b4d00860f68a6b012a2a7c49c8a5923de00840d780ab0a660cec17b89e10df60dcc558830301ee29ec48f8e43183e17142e485450f4a15341d3cedb10ad0dce01082f71aae06bc52c81ed14d643ec55389bb107627fa17bc9fd00420cec04a8a9f1aae44dc1b982f70b1e03b47068ac1199a0c448b58e7e85ef0bdc0d781ed14d6296453d891f18823894553845d23a90dce04a8a9f14b2278437d81ed14d606bc055853323de24e4558899f0d46243c7218687016e153217bc9e1004229640f68095153e1bec6ab8373226e0cd41d38a7b18d60bdc200874c874f02548d681ed14d606bc05585330042296454f8eed175e2a9c74f90ba86e7025454f8a590df62ab40f683ec85ef02542c5873b16ce20e481541af812a2a7c4f081af1016021c4fe82f712b6291217bc2f7107a3afc01042f79d22) (ReplayFast.packedGroup 6 0x11dc6828e0d062a343408283090256339a04dc09f01350fee1998d031f421e5a14ec29d18f909662a485510fb614dc05d88790b62096412e86a487ef0b1c37043ed838e39621ebc59306661e9a1e6c7d10cc61f4a1e5c33710f50f1641f8d3312990e7e41f839f073617ec29387690cf610243ea439f907e0e7c1e289370f96348a1e2c527107e3e344a687cd1a750e7e41f8269105231dc49b436d8bf61384414430b99523e3215fc3cb079909ee05a91a280cb018c573806483af069c2c98d57192d03f63ba80ed144622cc7fc8d6b0b0502ae0558a8713a61f943818a4a818b23b470b407d86162ed2029cf5b138900fe07e89e3007e2804029883b1eb6021c4048053018a1fc403e80fd13c600fc500883b0b2a2c9c50182191416284c50b86db225a284207ec0f500f900fe1f08053018a1fc403e859501fa1c2c0268a13141e00fc1cf8a0a81fb271c16a80c50db6014c50683ed142e38845658d73142620e41b640c580fa165407e87fc80a709ec505807d1b7e014c50b80fb1426200400082be80a701f42ca8b3313c6271c6df8a010fee014c50781d70e16284c48180c51421075e03e85950fee2ccc029870f03ae09ec1b6c6491291014e03e85951666278c6df8a0100a61fda13dc07d0b2a2ccc4f18dbf14021fdc080803f00a71c2402987071596283203eca05000a285c07d8a130202282c501851f04f601f48f3864a84f728140028803142d03f61a089e307ae285c1e2834113c60d0c50083d7142e0db45098acb141a16541ba827b007e25dc75780fd036e23ec1008d6908cd09ee1a183d706da165413d43d787ae0d044f183ed938e03ec50688011c0a284a1ebc5950fee20741dcc77f0ab90e7e50089c70f060aac3748ee514050db607d8a17000a28142ca8a09191a0fdc3fb83411072282c2e0887e86d7114444d432f8ec611c438281dd1f650ca67358a68860b17342e587830c8e07ac478854510b221bc22c86c30b5a0b4458482330952204427687ac8607069c19983810792105441f80e485ef0c0c17b8aa486072a34497807314a2298c54080050b7a184c55380fb189a2a8a17bc7e9060a0c0c5318aa7000a0bda182ca8d0606298c1948a810b7a184c1828aa501f61a32194c30300e60bda182c32b13b10c0e49782f793b20cac552403f807e0402169c2b712750aa61608dc4853735345a54213894217142d241958662149c29283d1105900be89880fb106a3b2c109802f034e0e648c58317053500be89880fb04260aa43bc8195005e0bdc169833d015241948fe42f7a26203ec76582130ef2065441a84df17f61f3a169c649100a4022154c39707360e1c6af85fb05ed084e1098789226203ec76582d323a6462c6af83290551084e898908701f63b2c41a918b04260e6c03188290ec641846be8fab13e9084e89888350ed220a41cb83871abe40248698c21034e084c34942d3a31644c407d8ecb106a0b4c3b48829072e0e1c6af82f780964022169d087106a0e6c03188290ec641846be8fab13ed0aa689880fb1d960a6e614906284d342bc5734213a2621de41098ae70cce42ba109d13101f63b2c3bc82690ed23e348e086db042509a6831913101f63b2c4a687630dbe474c109cd5f1b5e462a0fcc1a70bee164c0b690871fa615720cad13101f63b2c3b19061182e418a017c835005e46d42f840138baa004a022c0c70096021c5188d571012031c51e89cb0dde00145198a3f1c461a243c48a011716011451a40c7807e031c7ad8087101203dc7dd40c7807e031c0fc8a3b1396073c0628268807f00fc062c08b129100fe34e80c703f20dd432182d504263d6c043880b018a2024154913f125a276c19282ab0dd200fc788874b053631945dd85cd077216c444981948553031c0fc80748427031c0fc8aa313b2022c043880900022a8439a8f47184d04c64c18f9a818f00140398a630262084c0028a3305a61c2c15480c685a7001452e8a330552299c5968edc855300144e782d50f56240c84b880914c9084e0028a6100e6297409885cb0b9a298c5198375122a0b544e7919b064a251c2d8887917bd04c60028bb3146500fe1548604800b001401f907d0426001407b82f70426150c0988a9b14aa110c16980c720290b4e109813105ee2a6c181880b010e201c5cc801f060904c618182f7065e28ec16982f71016021c4038130865f1d147bd80ab10160bdc1098b990606021c4038305807e0cd427b8c1d147d0c0e17b803f101e0014181859706821ff436d830510160cbc5068f651a290cbe40580871ac60dac1978a3b1866275a197c5310e8a3c8c518890d1396110c6238ea10876176c2ec881506da15142ee8629065d0dae51a8a0713a20d94794409b81360bf2182c0ab0b8e084c1a5880922990c0e109807485ef00fc00282f71e7a00fc2a18213000a01cc0558597068203dc3458a03141e23e450342f7800a00fc79e854300e60b4e0558579007d084e01f890900090796030910283a706740748110823f003c2928631077900fe002803f1d7e20e403a85970a76047c40781d30db900fe0028e83007d02162678548807f00140f28085023e203c2a188f300e60e7c21880ab0a66171c01f881683cb047c0428075078a203c2a181e4810b047c4f98543010a01d43a28e53101644040434085800a278c4f3808511e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc07d8021003e037c85c86db10262cb44058d5081bf00640948f55101202bc09480fb0032008406f801f19b20a6206fc809003202bc07d8021000a04a40468cd9007e23ac53189cf185e2982057c80501ee006410188090042007c094815c81230c242d24019900a0084002808d003204a45318bef139e291c094800514c61bbc40482968033161c048801b089e3abc6a6892f1c6e1c2c00c80df100a02ba06fc06101be21aa057c92f0b7604a440480210c120af41a1810e8123023407a814d012207648bf8239101602bc2c38129011a0814636808300fe0d6c23e82710af61acc31e870b00310246048880b01562014010808d0b0e202401f806316b211440a280df0d6e156c05a86b1038616ec385807502ae0b0427241579f3a1d72087c129011a0ed40874091829a202c0558805004204a404680af0b0e202402e8d4d043638f40668d570aba0ab42dd81571226044c1a1809106b606f40df87310d661c2c0fd8074837f04a43ae8ac90089053687985870252459a057c5870252053405780b10abd05360a6880b0de6005c0c08aea825302340e48207037e1cc409481d10e0e18043598451089e254c0db8587041e0d6c100919d0f422c6c2ae42018252081c0df873103a2072438386b312a60234300844f036e083c1ad88051c92202c0938200841f2ba41ec8ade8403161c37980af15d643e432c855c836f119c0db81ef91f608020e8c1bf10120742094c1bf101204a40e8c01f06e504a60df8731040e072438386010d66114422787c304da077c7e5839108ce04a466e41bf839207443838809037e2014010880b041e00040558d1b07fe07ba107c207041e02ac07d8021037e0dd2107c1d1053e07220e8c20303a203ec01088130b36074407d80210e1206fc10381c9011a00fc6a885c113e2275416081cf06360ffc7668a3883a3202400081bf040e2e643ac81d1179a0c620e8c9f915522a6c7f489dc837f202c055808d007e20240e486bd000220140808591040e0744383820f009a0c5c00c8075036e10fc0f385bb0b9617342ae80b5037e14e411f82c11932234c58a82e50fc2272c51f80db0d1e072a11fc9c511ca34220e8c809040e04040e486bd047e1b6c000821900ea10dc40481c90202190c103854313ce243451f81d1147508fe40481c90d7a000408082070a5a01d421b89e7139646f451f4207811a03d40e44203901602aa0f7ca8f05622a420e4c40d101207240f78021020203ec52f8a6700022b6a0f7c80f039228cc4048a65101607bc8eb8c8914ce43ec83b41ef839228cc404859703de43ec57e869d13d507be0e48a3303de2024532800114ce1cd461389ce83df273c0f789eb085e299c3808a4683df0724519808d040e00fa0e4c1c9078207244e7880914ca299c0f7883d0b163cb458885ae83df291c52f89cf14ce1c044048a65225a0dca0e4c9cf1012299452381c9100a43ec0108a6721c241f452f41c9948e02344e7880914ca27ac0e48a610d061bec7438c8314ce1eec07d8020838b001423f40df89ce037a0dfc23f1469057668d8b0a828b161c7f9408d90160232094c15d075502361b980ab038a023419a83391f8e07bc0a288091e8e080c0df8128829b05340a88cdc82530ce47e381e707920b6402d812900ee47ec29c8cf30b8245b2101c33506720b640f7808d038a2db47e3880f0406020c2ca805b229e12042278eaf086613646a74335888a07be0e2808d05b220240f78447066a02aa223ccd9003e2a2c54689d50dc60a620f7c01f0156346c61081ee888b071416c8445101e211c6e6444585b21c2c28c43b597660112046c2d9193a0232158c8ef13aa3fbc51c408d838a02ac1588445067202341da44458156071422282b106eb346c40a89f106ea28e21dac80916f60cd62e0834a856311140e283351d3e2e6440480011eae307487741c585b21f8c2c881c5076a0ac435e8447147611144eb8a9b08960cd424a8c27101201ea225ca3b088a3552223cc9d05b110fe21f84470e0211266448a52888f10fc2238c89147d111e6138bb31f3910fe64489da85630b640e28591018e0ac457e8f47087e279c74c89f9138a20241558f9d0f5d10fe49782d885630b640e280c7076a203c05589f3128a2a5c6f080f711f20ac21dac69510120b6405583b519b20714063801f087e25144fa8b9713d20a644f6889f1dd910fe16c81c510120ed406386950b22203c21f43b58b221af42238695003e0d2c2dd855b102a10d41ae83b516a1111e34a8b98888b202400f443f8a6a1c3c5be443795923b7a16cc809100a008400289cf086e10fc1f084450b160b64002883915fe2d9c06389ea85b300145238a6514ce424c16c444587c21d3221fc805004210dc0028a65101628cc39d83391f8e475c0f38c8914ce33c404686db18f510de4058805087e00840028a5b14ca273c0558437088e27ac3d184451606299c1558a470e6a1c048c34447901602ac4028021000a10fc21b8a65139e0b543328a670e6a3a1c56484d51606083c4564437800a296c3c7843720ee111641c8a4714ca3bc481a8a6311d6250221fc021000a173c68991d70f1e10dc5d989eb085e45c221bc00514662d4c1a544318b7a31344748a48882b11ac42f440d800a0dca203c023004a0ba2200c08714590c2625284a1111d04160768ccd0b06) (q (ReplayFast.packedGroup 6 0x40208008809b201c53290e1139d011e74180008033087c20c4009809a014c0238019010e0024080405384320002023c00502020132022c019010e011401f8a47000a04043244045800200fc5238005004203ec020c831067e2d941cb852b02060bc201fc0010032021c6df84730b6900ee16182e2803b21640184009800627aa000c045009a011400c8087003a000407d80210116001401d4001807e000403a801d0012022c03980ab008216f456d4041803a022c03980ab007e01d400480450032021c3f180471fbe347c68980411b060abc17b864b08621a546268ded0a3a124c5248b09188a307c16782d10829011e00e86db011601cc055803f00ea00240228019010e011c5288a4714a6480c07f874d1492185c89e80d50861011e00e808b00e602ac03a8cbf001101060558d130012184c03a9171232616f40c9868c807f201c40080450032021c010808b00a500ee0398a3323ae2d3200ec04712b2010400e87071fbd00c645b85bf0b51007602380fb00ea010402380090032021c01d8fdf07de1b6c01f8209003a201c0558adb0b7a184c2998c4d0a2e2f8c0bb8bbf149e046c42b8142803b200c00e80770061023639384030e4901060208a35008e03ec53b89d1001229242818f60808f010400c8021000a011c2398a5a808f011c383842f00320084022808d229a16ec04b8807193d025e38384411d1d023600c8009015617048a64047885e01144238bf28083011400c80870076011c020802100a7475c0028fb4808303ec03a8047015600ec00480531462010451940538aca014c70c80fb00ea00ec02380ab001220045cc80010d8201040188c271399014e01d804501f601d41a080470156002430b88e901aa02340c58867008e02ac0298d2908ba1b4436a82930682207c45d82ee811b194432685bd1c99014e07d88010682006402380ab11d203545808b4f1a5207fc46783db1aae117486a916b0fde1b42023c03b21f601d400c80450aca200c0108847000a103c70c8884807700642394009808a0134022808d01f601d451c89d50556006404383411aae0ecc004858f1fae00fc164831f11162aea004c019008a28e404680fb001223bc1a0804713aa01d4537853d00762004383880318f202ac4748d2901aa11748688ae31f4900ee52682d514be24845458ac700760aac4078c1f0a9a051c72185df0a36220a01dc61f012a390c09c854d0b3a3b6c7c24009808a011c0468009149a01cc0558a8d13aa03ec03a82bb04463f7a004c045008e297c03980ab0a660064043808d01f601d44ea8a8d0dd20d0451c82ab12422a2c3408bd107661e0c64d905b007629bc6c187e10f6a3c4c61887eb0c8e07ac83a82d109961d2406a8859109e2134004818d02e5011e0468045008e014a046c0450042001452f804d011701143354077812e02aa029c045009b006473040458032021c0808005008a013404589ea809b013448480f6809b01140808005139e24545198019010e296c026831f007e2e1c75f86db1072299c029807314c602ac2e78d1301f1014e0808005008a3afc41c8a670032021c51983651e7a3454530404d808a040400289cf008a04040028019010e28cc1b283b31cca20e462b8a66808b164402688390ff60d0402681010d7a031c00c808713ce13dc080804d0d7a031c4fa883913d216443fb87310f8e011405588f913d901362c881010032021c03b808d01ea3d6c05785b700a6239481c89f7100e0aac48085650032021c0808365076602ac44f861f07ca0c5c02689f501f30c145a640f5815e00640438101011603dc4f640af925e01da046c0770032021c4978ec080ef0064043808d00ea01dc00c808702020d941d984f70e8a449a03bc019010e01dc046c4731d8101de080880f0032021c1b2807713ae2adc40a407780320404407831f007e0c0436e404581ee20e40228e93007d011641c8b3f0d7a006408082f9008a16ec07a8eba808b161c2ae80f91d1d0066046803f101204a400c804514e627440f888f523f501160228077107620140108005025202bc6df8a62815f043c046803f100a008400282c1101202bc40580ab0e8e2992057c045099201de0a28129011a202403a8077151a39f48834077900a008403b85c1040501de0a288050042202400c8077189a1122022c08d021e02bc0948809147e28f4022802101f6363c5204145821e04040028129018e023401f82c10032202410c880b1a2613fa087c0af011a043c0808005028a279c07a8a32828b3a0c087c10f0252023400c8809028a05344fb824513e9053607d8021003204a44048d4518ce2c340e18cd9003e1b6c350906c828b043c07d8021000a02bc4f38a331f5a02bc51c8129147a006451a88a30155043e402810f10160084002808d01ea3292098c1bd04c5043e00c81291012428a057c373011a00fc08780af028a2ecc2dd859502610516046803f076e006409489f513da27147348cb515ad02be40480af003e24bc087c005003204a44058d130b9e45c206fcd1b040502be002808d007e04a400c8809102620540a48377015e202c4758a5d122a299452d8fe10e4a172c2528ddf00661672057c81506ee204c0a4835d15923ad4094801910120d1c6af89f513ee27b44808689207a1c944f484c308d2151485b86c6803304a4404808d0032) (ReplayFast.packedGroup 6 0x2d40ed8121089a03f4057806d066911a6234820285b71f7c3ee8ddd0a96205c16d808a88d320140488097020604a407a8735035102463ef820b00ea04e4081812908d211cc23790c101160b0416282c701fe016c111880501ea1d0c2e0809088e711a41058075040611be200822105860cdc0458ead019e23da236c0af0272040c0948d2f0a82031c21486c288d311a41da83cb040610041108fbf0586022a234c20b00ea11b4200822105860cdc0458ead05fe0f747ea80f5015e11a4125446d8b761f7c08181292182022c16082c5058e03fc02d8223100a03d43a1809088971b6c382844a883f07c43ef854b0a921b1c40b841f10d911a646080770796119e47c80c685db11441768c18812302443bb80f484171a54100820b0861112e64580768893383c07f4447906a4112082c105086f0cfc3cd8e808827184c19a433f874a0cfc00743698286073c4b380c6869b14cc2de8c25018d09d6087895b0285082e081873d0e7e1a54100820b04ea1a0c170caed066909d60818683048f1f7c09c8129029a0cd42de835484171a541008103012e0d3440284010416091c1618274848f1a541a680970402040c105824704eb419404542478d2a0c84100834d106a1cc4081820b105216ec04b880508020cd40a6873f0e7a04a417084370252201420083690b3a0b5441a882916be0adc19a81030d06091c19a822f10a21f82123c103048e128c56e42478252151420081030d2a1edc1ac811b0232177413a824703560c2456e42e1906a1cc44148b5f056e201420083350e7e1cf434181290286073c170831708260eb4223420b900a10041ae8825072e022c16180970d06031c0a181cf0df61a8c10582e6888f1f8429f83530ae60d42222cc8b02850d3634a8201069a0cd2220c08b01fe08e47cc443f80ee00046bd434d8d2a08041a68431900a10021d8c08b069f05740a1434d821e0ecc09c81030e7e1cf4094834d0c261e2c3c6871b0e3210dc2e1856f0d3204642d687df06b10d3608783b30272184c081873f0e7a1a0c09483b10e5a10e411785c300620d3c1a68431018d0ec608783b30272184c081873f0d0604a4390843f177e0ec42d0835905a20b3c18443b18272184c08783b3087e0d1c2d383b10fc110fe3ef85a306b110e639685a5045e14fc00e44378f161e3438c85a90232045c4444433977e045c8d344318e7a1cfc2ce856f0d060d441a98721045a08bc08c885910a21a6421c845f08550f661d982c306a222ac285822f0a7e21621d8c401059e00121aac355094a16921aac7e10a2e0b3c42c42178dfa085a190c10301f61ccc03a424b82061cd407d418d8a0a0f620b4c3b102320d541a983e507ce092c11787df05a206340b483090b5901166648b09059a0c24022431f864203fc18f8142885f025c05781390b7a307a062c211018910665848076874703b456083a3199910564028401058602d4087835f02860574171422983fa08a2148c093052222ca207c5310c0d03f600d80fc808b1f7c02243078bae399a072c3c901c901f6183807c832f0ccc0cb42a38c620a8a206c59b0c81101e2cd86088807166c40643ff8b3618f21f8c59b0c15005e2cd80168267166c09943ef8b3612ea1ecc59b096d02ae8b180aa81a7034c05543cb8bd602aa1e0c5ef0155049609280aa876b17b405543ab895e02aa1d2c63701550e6631780aa86ef18b405543758c5602aa1b9c5e901550d162f380aa8687179405543418bc602aa19fc63501550ce625580aa866b200c0554329803611dc79b431b880e209a07ec33301f90506401814086331dec5e643058036119a072c33701c90c062e08b4c812b14cc04a42f780be384216cce150a5d0af641a83f08577162442140e78b12039a158c42d0aad084e26388be816f14cc1094023804602da0e5c3330ee9009601281ca855f20dc1cc4027804e21a214fc3d10795075e19e81d685330cc482042978b2637420b1c76102c509de3198df084e310b4811426184c2050a135c5b90155098e68589e884b31f4c3e782b501ed00568798014848b000c045400180023b2a11fc001065108e60008ab4846b000445a4223800240ea0a0c00102810886000826a843f0004237421b8002088210cc001118d083e0008f16841300043cf42078002236a102c0011e9d0806000917c83f7000483941d1800244ba0e4c001205d07160009196837f000411a419380020e920bbc0010cb905ce0008c7282df0004859415d800230020abc0011d9d053600085f2828f00046ed4145800216620a1c00113bd04e60008a928253000449a410f8002290a081c00115550406000834481ff000450a40fb80022aba07cc001108103de000884481eb000455940c78002295a057c00114f1025e0008a68811700044fd408780021c4a03bc001154901d60008a9c80e7000438a405380021c42008c3cf0021011e0008a931566011c309804d900e02aa023c00114d2174473389350e2e1eac5d98813102e192c1bb84cb10ea096434a8f4e808b16942d5816f1da1010603c912111f900fe0008a1517c628b2010c0010fce19f200ac0bf0165002605384a509420052002c001126a28b4555811b022e0c22000c03f0002002419f8047000a03ec41d8277004231ac03981c4800b01d40208021000a011c02291bb14be324c02680aa8083))) (q (q (ReplayFast.packedGroup 6 0x1c143588435000e152404b402580961004012804f84960b6a012c0890416040c03680070096100404b8127004900ae19484371749009609c80250c26080a012c14303e6025c09c8e6d0fc21a4438e802509a2174c027402580ea1c1416a8143012e04e42d28105046a0ca4063812d21be1524744854b0c96123c0128023091a00aa0f9c097027202bc298847321be07cc027c7ab02521cc42dd85d101ea013c22389ab021d091e22682a4825b01d439884bd025907ce09c8129015e088c73b41eb8206055611f807681a7050c07f81c503e2034a044c0890802040c03b8007012e01b458481278a66080a091c14300ee03fc0de810281a703fc087831f05f50226081806d000e025c04480771cd60cd2044c1430002001c04b806d0272040c07a80c700ee04a437785d10c9e2c240f5882a800f01b4105807502061cc4044800701ea092c0698401024601dc0008155018e1b6c09381430c9202bc64583dd01fd07be07f81bd99161bbc063415580ee050c32489a71aea0c5c095833101fd04ae1df8ad6824f01dc344815482471c1446084010c92246442d40d3800e03d41258089041601d439880d311821c1472c8fcb003a049c5bb82bf1c5e048c0f7812b04dd048e72c8705233a06f45d5806302460d6a0f7cf3703ce04ae03f812b02620d6a0f3c8ed04b23fb2093c8c10e0a007409387050d6239640f390e913663cda0f3c0830f3222ec36941279f96396438283c911f60c14098835b0256049c476915f00c63c0427e88de81a7022403681030002034c1014191815e050c0abc689028312b406340d380ee1a245848539015e050c06386ef18b600c602d80fe803b113c3584007900a0224081820b00ea04e4200815700ee00d407d807b066a184c00387370e720504390801c800f082c03a81030112034c0ab8077006a03ec0c8843508020cd410781430272031c09484a50d1e14fc00386130a3e1ce46fa842b08be00c45df81190bba11ba0c8c075006a31740b7401d825200740a0415782ae0cd20bbc927015d055e069840100da040c5848539015e16247b58648829723e405740d3880202241058075020601b4069412f989a031a069c2ff0116034c03b80350086050a069c81d0f121a2409c83b50c262d7c12485ff0b761cc43f08539015e034c07d82b7018e050c0a586ef08961afc42480fe81a704a439b81410e4210e2044c20b00ea040c09c810f01a603d4044807700020cd44028401025e031c3448129121602bc2c483b91ed61b6c04586bf17863cbc22e846303e62e4407f4155895a050a097c2ff0096022a044c0d301ea082c03a806d02062014034808b021e04e4094873108020d7c04485bb16be17fc1da82490c260f6439b80fb08e21c14133881d02950226087840100d2022c1af83b3018e04e4094814d066a022409780af1a5211841a88e390e42094400ec22f003904be2c480a5172237940768eaf018611e4686815507fd022619a814d021e1004034808b06be0ecc07f823917ba079c1a881771f0e089c11780890b120294757855b077243140614089818e04e409480af085238e442c4069819e0dac044889b05fe01a405283fb03b61ab40f78e0a81a7082c0368139020604a4398824b0e861d040ab88110b82175c2ce8877112e034a07ec2030801034e0878543020601d407e808b032201dc34487e1000610048668f9b05ce0b8c07f81c302ba12140ea81ab0186034c0974191901e03dc46087051cb2052c133852882af092c087820b00ea01b439880fd1766022a07ec0c7101e03dc087810301fa050c03b80010dde1a245c580af07ba03fc0e2831f15ad03f672c88c10e0a0642048cbb3021d01b607e820b00ea024404b806d021e04e40ab83dd01160b0c2008203100a1fd407a415781fa024404b820b00ea055c40284010586022c10ec36b07f5055e09c80fd05f2024404b8157041601d4036873101ea03dc125821d01160b14163846c843b015440d835d102e0a242dd86ad18b903f6048809700da043c105807502061cc407f822105820b2c166808b019e201407a824b0e861d0406380f7043a403c07e421d88a2197c356819183ba14a207ec139025202bc11183070b3a10a437040918272024407a80fd0b7a0cd207ec20b012203d407e806d021e01d40818731048e0644124825704b6087439c80fb0fbe1cc42a48435195e1f7c2a484350a961cc47c3831705ae022c8d890c9071a072c110421d8fbe0eb40e28e0d01da22cc18b8143062a079c21e85490d720872123c7df0109064607a87dd100a091c200409181fa01b4087820b0272040c398824b0e861d042e88bb3101e03dc09c85d100ea040c045819100ee02440a180ff0596107a0c8c70512322ddc717904a81fb03f4234808b041601b408180f5044602bc3ef856b100a035409c80af08e603d41118543021e1f74200822107660ccc0c883e90e72091a1f4c10f0252013c12b825d028a355c5c683e888e713442678c1e88df1ce439b854488d30b0c20082db900a03d2027c04f11ce1d5207ec223015e01b40878139020604a43a18741060e16c443c8ef90ba20c1c04580fd01fe0b3405d8c1281fb1744048c33305b501b61058075012211a4200822100da03d404b81390ba20b0c0458337196501b611084010586022c19b809702720e5c5c9804907f6) (ReplayFast.packedGroup 6 0xf4441f83e1073e0e6c44087a90a4e0f1409f84050619053605780e1008a001c398814d01160e5c0ca8fd50402456c41f834309c6187c657808516561f3c15a87a8829b02bc0708045000e05342008fcb0a4e20fc14f81a700ee19ec0638eef0685053616a804507a20384003883f068e05340d383371d66405c15b800f075203a469b8188829b20fc1cd85270bf63502070c007008a1cc4070814d040106b61e88416829b0cd4307883f034e0cdc67a82af202e3b9c00780af057a0c3c06a8cac81c3001c070870500ee053402283cf035906f606381030d1206c625680ae829b031c0038ee7015e053400788f906ed053647c839881c301143988007107e05a41e880e1029a003c0d6c2b5078505ee001840082d3149428687ce829b01dc1cc86330139038641f805701c2067c0c28b311a1a06c435940858e0a021209fc2b505261f52042c08500ed04ee3828056825701dc04ec467015d02165db80c6808b02140228202813714941bb867a80f31a3c0a64045810a0b6c08180ff00f202141a380970a66007c12587430b8e050c04e81290a82221c225809b000e1cc4022805702c204ac057861f0b4e169408e871d120d04ae13b8056808b040c07f83470a66171c094804500ed027607f809d020601dc0de8142813b04d41258007013620fc00f80850e621c1402b819f013a0b4c031409d8136001c125801f0e621c1402b819f00fe20fc72c8caf1176113457d8d811c15026e03c80970206092c00f8085068e043c18f81c5021e171c3a1853301fe04a4398809d102e01dc1bc8caf0a82332421a88870a9e026c1848c5e81a73184045409d8e8603fc094810f102e0de42a0888700890216081808501ea1d043a18221080201e404b80ff02520efc093808501ea080409f8221080201e407f810301a604ac3f0868f0d221c7c38283bf012e04a4398835906a204ec40886b10a8210d4361809d0a9d04ae0698103022b088420c40d3810a08040698007027e01e404b80ff02061cc429880af06ea04540b4807702561cc435886db088904ae1ba816900ee088420080ff02f61ab40a1812b062e08d41778fd50a4e0ef20bdc3750d66069c41f8afb00c60adc8d087d1052a3b220b4c83f0e0a32bc02b819f15f60ca42294115800e01e404b8531015e0dd43ed808501ea0804069813f0442100408181290e6204d41b98541105604543828caf00ae444c092826a822b040c11780ff077e000424e826b022a0d62042c40101fe0efc19a822100f2025c0818129010a049c12e8efe810b01e404b83350a661344042413f880203fc12580f500f2025c19a810301f60884094813e829b1a44011413f877e1cdc39c81278a6639b43f086910e3e21641ac40d381a6022c2008127025f000c07a4127866a01e404b85330802034c0458da30802043c069808b06be03fc1d7822102061c7c1a840d3844201e404b80d30402086417040d388021cc406981271cb2038e0718142824f001c321810301f61cdc07f8401021e0ebc110812902860c7c09340d381fe100408783af0442001c32181030252050c18f80d301f61cdc093c2ab1fb2255c7a083eb06c2224487640d38286100406980e383a2043a069c103080208840ee8007065e034c08780f506ca0c7c0ed80ff0182300c06a89930165034e07a8731195e1c14087831f028603fc1d78129083a11341948063015e04d42a08c0301b61b0c0f482fa80f3001c3988127025e04fc06987051cb2007448c81db00f23f8a069c13f025e038c093800701a608840a681dd1f4614420a6c17307120e2c60c40d381c6034c03b413f82061cc400380ff024e038c097814d01ea043c04581bf047204fa0acc435195d04fe07f82c10e861a540948731076e32647cd8ecd038606b472c807707ce2b5c09f81d5112e21820a6c93f100a164c6d48e4702b211c44958143143201da097c0e3024e001c12580f50bee164c757855b08a204bc68188fd03b605ca097c12701c6092c07a8007020603ec0e280ff021e164c34a80c70252022c11c82c119322f2c6d480b5100a0cd4107840106be22ac661835104f20ba40b480a3045e0a7412640e3824e001c39880e3049603d4096c5f7129a11442c9855a81c704b4398812701c6001c07f81d70d6e022c0a181c318722bda096c593000d048e09680f481c7001c2c98127000e1cc40978123089e1c1472c8057029a3e8c2ac919d1aae038a0a6c057033e01fc41f86790cfe398c6c087c11fca22ec36b412f800e049c228817b01ea3f2c7ea812d848a1002093c0070e62080419081f9020b24fc2c980898bee157405a80cf06ba1102036cddf015d0056807844f0b12403c7b584e3080e0fe40a881db002900ae5c884b91bc900961998c790395001e105807502721cc400380970112050c012808b00da00ac8d881db086a396412580fb00f603d40638f61021e268c7a5404f8e0a3c9c358402b800e025c036802b049603ec07a814d025e04e2015c20b000e025c04480250116013c036873100ea1c143588435024e041438286b116ee3254201802b025a07cc1388ba703ce0e94055826a83e73cdc28380f3053104b638280f70511049e03a87310e0a1ac421a806d0d360cd2082cc1f015d01b609c85d10b7a0cd407a404f800e025c09c8127009e174416d404f841601d40448731009e)) (q (ReplayFast.packedGroup 6 0xf40408caf056210b40a9847a807b1cc4003804500ae041c10087050396075401b891903b2043c07a814f00fe04c401e8143011605740e18103014e2be4200403d803a00f46d880c3016500de0e58731000e011402b810704021c140ea807f0262053c042813f195e02ac460806302fe0664607803681571cc4003804500ae041c100870503960754040810f01ea053c03f8131027e32bc64a8085020605fc60780a708060e6413581251ede02aa053c0970102080c1ea85c706b6029c0c0817d0b0602ba0bfc081192a1b3c0bf83d503820d6a0bfc403073209ac0928c8502fe0c520f4c271195d00de00e803681e7020407986330b060ac433c413f8e0a075403f808105721f443e9867302a604fa0eac8ed1d02003c2928fe70fa5072e083911d040107060be8314829f041c1008731029e39620c3c8ed0c463c020a7c107040201140428057000e1cc43828caf029e2ddc0d680f30c66054c2c181c10561053e657826d0e0a061c0408c950396113421680630daa053c21e8f1b08060e6413541cb84da32bc0c3811d0e0a02044d98453007a07068658d4303f60bac18741878e0a23b47808e8121d211d448b411d8e0a230400e8e5904da1f0c03182ad136623ec71382b9001e23b429287d2820f001c3988107012e0cd40228057010a20cc414811d100a05040578539080222bc0678e47011611c4161817984321f820a0c5850ab6054c00788ed035a3c2c753829119f9041e0428731000e20cc4148057020e0e3c136839d080211c4045827500e9041e2a18731010a001c419805710520d7408385270722340c200808b0586050c0ae8c5900ea1c142388caf087a263a083c731010a001c4198045020e1f543ec88ed0d9605e433d81870911041e398800700ae20cc0428829023a011482582b90f7a01fc1fa81ff020e2f3c8028f0a820f19ec33a81070625047604185250f32419c3ea408580ae001c39885bb010a149408e85f7068a025c29981c1028205420e0c007008a021408e807702060d142dd8ae70bee025c0e0861f084a02ba0e0c689049204a421881618a6602dc1aa411d800e021429280570e6208040a08077023a0ddc318809c8283020c3cc87050fa6237c15c411d800e011402b811d00ed049e19987c4823b16ec08e8209040604a407a80970f5606a208ec3411bca0272042c5bb00ae01140038731023a196432a8657010a0d042fb85f51f4608041f780c7024e053405781410819053638288631cb10506081807700023f744a087ce824f03d408781031dce18cc15981ad0faa1f6403b8001051e0a4c36d86890d7e2ecc22e808b1bf615fc0e080f0810b001c08e86570cb2183c2dd80450e62025c04283751dce14cc1fa812715ce0acc3ea829301da0c52093c73107ea015c07a820919e60a3c78640858206001c02b810f023a183c0938097015e14c42dd812902822b9c042824900ea086439e81ca8283040c04b8057021e011405380f4824f16ec1a28126823b05340a081d5010a03d405780970b76015c08780450206029c08e412781ea04765a680fc814f14c4094861f169a10040fd8bb30116205c1ae83790a82221c67985a70b4a1c743f080a7023a0584007828b06661b241784085812e02bc02b810f000e040c094834515ce17f440282490802187c1d9808501160b0c05b8126810b025c057853103ba021449541d5829a025c0a080af0a6216ec00381030252080403a8219068a1cf439f861f039720141aa8400828305340038141040206fe04b83450a6616ec0a8c2050a9105060a68045000e1cc40a08151037e1c146578ba5174d06fe00780f315ce20cc3d481bf0faa199c0a941bf84ce443435b4151808a001c081807f035a01dc34485fb15ce0d142dd88050802025c29980971b46152c04580b51a060ff20a0c0450b76015c00387310282003c10481fb01da05420c4c66d0fa1054618a8293050a15f433486670fa905060038731008a015c0a681bf028203d42dd810f00fe03cc0c4815107e2138c10481fb062a08ec35b41518b7605420c4c04501e60534003805701ea16ec08781cb02a306640a8818903f62d3420041cb8e0a06fc0a080b907e106fe2dd806100ba0fc41018208829b16ec02b8045000e1cc41a085f71f4608046f2814c835b1c14137414d815e031c07a810f11f22ecc03b808b03ba396209fccaf21d23c02097c585029503865c580ae80af0384003883f008a04bc02b813f0cf614941e88df6827f069c0034057800e069c003805715ce0adc022812f107e0cdc20d413b907e1f6469f866f0359015e0978007107e01143988201027604fc382805707a2067c6fb413b825e001c0228731018e1e4408180770d1202bc09d8143029a1de4256414d907e06e447c814186860dcc031413b907e149c292866f07a2105c15b806311f20dca005c00b001d04be09780070f220112097c0e1000e04bc292915b0e62001c0978081027602bc09f8077000205040a1413f800e149441f87310f3209a43e78705040104ee08182190d1204ec03b412f815e04bc298814c825f001c04b812f072e3f541ca8393040217d4176412f812e06fc2008007011604fc2fb812e827f022c04b81bf08021cc4003804501c204fc4a6812e827f0f4441f8527137e19ec1cf813f033e23b20dfc0e1000e20fc1c184cc827f) (ReplayFast.packedGroup 6 0x76405781af1bbd07660348007020601d48078435028635740e5c6fb018d023609c810300d20864003807501fe043c0948191202202bc1118805066a088420085390c3215a40638bdd177e023422e8b5d087d06be402822080d303fc0878191100a08845ee814303e201a403b4191835e06441b581bf87e61f920d7c1791a0601520c8c179043a0c5c0c880d51036015413681ab97b20c420c8c191015e033c18b82f305e209b45af80a4832323a419a418f8bc2043a0bcc31f1572043a0b0c1a70b2605b20aec717000e04a439281af0e4d05465768096829b0584115903c8277054404b4067800e42aa01dc03b0bee06fa01dc067100a100401d807715ce1dac238870503860774133826d0286022c09d82c3021e05745de4067807601dc573876b0bee20cc03384710e0a32bc0ec814d04e23cda033c805068a17dc03340e18286034e85580c680cf025c29982210e2e05e201dc689068a17dc04b85330fc2201434483450bee025c57382490b7604a4200822102c2183c30f8d7f015d00be03b80c710661a24017839b028607e404b81a700ce20a401d87630f96149403a87d70891019e0fc8097034e0d141578533066e0cf406980fe807719ec0c7867e805f07e404b81a70ed217ec34991c1088e1634045840121c602ba004c717005e00ec04b807700c203ec0338837034e17ec0638009106e17ec06386e70d1213841b691c1070e022c20082c301c2069c2c68679047e0dd2033c139082604e403b8717005e00ec04b8007025240f419a85330b7a142c218403b80ee064409c803b01f61c5c00380c70dce0c6201dc5ff00be200441a893710520e5c0e5808b00ae031c01d8077006a050c03a82191f1d00ee19a81cb0bfe00ec19b8067100a100441a805f126e20a41cb808b05862004081806d8d1201b201dc8010396040c02b8805080204a42ff883500be24dc414835d066a03fc01d8077000206aa01dc5ff106a017c49b8829072e08d4063880100ae2014200808b06ba00d403a81e50ac202d401d41e5886a050c37d8c52839717fc41a805f126e20a41cb8335100a184c0e589e51436079419b8067143e14e45db8a27006a0fcc0fdc27d0fd907962ff883500be24dc41483971b0d072e2ff883500be24dc414839703221922033cde51c1a019c5c841918bfe20dc0d381908383007c5688138836b43643b941ab877e1a2430984331a1e0464046419b8a0215520c8c5932032156a004c67b0012063e307858d188202ba0c0c58d02fd01162c68ee7008a22c20bfcee7112905f62e3809a829f081434f413f81ba036c10f41318a2a108a097c13904461942092c0f51a3604e2083cb59019a0ab2042c383070a2d62022c58d17a500960cd88ec801320dc573867e800f1cc4081800700120c8412580fb01ea1ce439b8025012e17dc07d8805080201140a185930ab611444a6810f198601a404540659986050a022c0c7100a100419a81030bee03ec09480770dce04bc2ad8da91d5e11444a6810f164a027422e846322a606ac42c90b50116021c395403788d61b0a012c009049603d419a80070012092c07a810700c2017c0128731008a0c8401b8143015e031c08180fb0e6e1ce403280850d6d01960e180af0c3e01ec29880fb02521c04032810f055623a43da80950b3a34a443b848b090608942a683250aa501961e88065087a0cdc1864107801201ec01280af0e62001c0228321049603d401b80c7020e1adc35881c30db6050c19a8125106e0f444a68ae704ce3aca092c0fb021e0aac3da8d2909160fec11283250115041e0048025015e092c07a80fb0206021621a8805010a100201bc04500120c84125800701ea00940578103100a1cc408386b7066a05bc0ee8036820f100407d8435010b14c439b873902520cd4055859d10ee02142a6855311d102ae2e48548810b0b0c3f080790a9900de57391c1119e23a406a91a4804b040c00380450012009401b80ed0c62160a029c01b2382091c4a6403788ba11e407d80c70b6601da012c009064201140038731004a00dc02987f3010d014e3f988d080173ccc0054037800e063c02240258012001c022824b01ea040c19081fb21aa00dc0298087004a05ba029c6d91dd6304478588a0806f1cc40768543075a0f440fd840101f6117406385b300ee11dc01b8053021e355c042843508a6017c05586cd0126163404583a1082a15f479c882881571b4c56f81fd1ffa0cd405a8b04810b031c07d8143055611742d980770d621b34188831707ca0d7c199808a806f03ec087814305560184229803680a703ec087814305562b9c5d380378d6e0774045835f02ba0f92004c0370e62001c0228057010a014c05380ab020603d43a18d7f014e03d403b810f05f2040c094860f1dce0dd4000802b012e08fc29985c71782082428b85a507a6002467981b505060a3c83c86db079900ae2c28eaf005502ce03b8c41018d02ae01b810300ee00040c840a782060cd405380771afe0272053c33500ee02ac063814b0c62029a055c833066a20142008829012e08fc161808b1a06079406386db1dde2f0c46580ae80a700dc00382010e620214419882900ae20cc03a810f0286014c0f283911a0610044ad808a814f16142ad8b7f031d00f65e08096806f015c0838201039600dc38280610e62001c02281d5010a)))) (q (q (ReplayFast.packedGroup 6 0x17dc49f9087035d003600680270286022c03a814701b200140fc8028804f00a4006811703f20012006c801001a045c03a808b022e03ec0a68142801b200400680750432025c1b4808a801b0cd400689d704c2392a006c00d13e609f458e400d900a00344fb827d063a294a006c6f9005200140d388371c8a0c5c11a827d202e0abc4f589e50a6627a422180ab1a92110c0028029034e20dc16782d119ea003c292867b0a0a1a0c002809f17d61a8c013800d129a10742744029805201b4044402990020cd401480970a6604e42de88050802040c0a1803501fe04a4309814f01f605545f1811b02321a3c34885a50a16128c140821e829f00a401a8805044207ac0a7800501120e5c41a876302ba20a20aac5bd1261053e4008029043200a404b803503c900a608b880510020cd401a814f0ec600a44ea89db138e273c4e4853305922c248c8815913b100a601a802902a905760278ba7195d05563f287031405053e01a880510020cd40a789d713b6271c4e78e291391053e0148bf9141902260c388050111036674380fa816b01d410c8007012e03640a140a9a19e28a201ac005006a0cd45c980b500da02a404b8c0b0271036668380c68153053c01a8005066201241cb8835037e1d8c0ee882901522fec05c406d800a0e5c8324035829e00140ae8335030e0364057806d006a119c03b406d829e057419a818701b21d8c0368caf086a10ba036c187066a0364045880508020b0c400810300da01da06cc00501b2061c0a7815d066a022c402840105862004081816502a9061e4028de681b3162406c4165800a33d40d6415d900a057432490eb14490576400808b00ea08640a780051002050c0e7805703961a820a7c11701f6050c09c8801000e040c5fb80c6829b3a1c081412d829e01d2017c005005e040a08ec33d0342032c08940f387a221ea06cc33707463bea05bc33d034e14aa03cc621016e32b403c80d9081d028e361846f0ea61b8416483630c220eec1b382a9045a0d6418480a281b7036c6ec408f8a6634d2038c005025a164c038808e814f16ac391835880871e4c70b4005900203cc08e80a7000a010c19a80970272184c0ae807700020534218415d812e14cc09c85bd0ec6312465740f3866a047402187ab000a05740b287e50fd218fc34a832b13b616f430980f282cb029c51c87e9065627520aeca330fd20cac4e74115812e0d3403a40e1840a07fa021c04301c1027e341873f0229010e0c78335008604743d580a7000a027c5458a61153216f43f280f38a6615242d2864b0842128c2468212813f027c60b8a52813f001408e8043066a34f429987ab0d0603cc2de87e9182e0c9c04a87e10a9605942d2864b013e128c29180bb10fa2362079c0a701e504560e686a080870cd4309804281e737ac4ea4043814e010c3f240a790020714081811d0076001c0028097022a03cc03b80c719da01d43b180a6829b14cc0818689000e04a40a687e10b920b3c168815c81e707144028401023a040c01d8005022a20cc19a820f05aa064410b827500ea1d8c2388caf030e20a413680f303320e8210bc1c5021e0d7c1618005012e14cc1d9811d015e187c7d380750ec632bc21a81510d221a3c2a68351016e08ac011420f838a0474045832f01c301d400280970206001c07041ff8fc20b7435240278e6224dc34f8135004d07160e28d8a83ef289c3758a1a838b04740df8bfb0ec6071208ac801042a001404b811d020607dc4028179066a14cc0ff811484171a2401f41ff90661d8c01d882906ba20142008471065e070c604808a83ef085410c8005012e0796402822105c107163b78fb2832333f44a5416b86ea15ea08ec801023905962998e56828303ec10b87e501f5028e051816b0c89047608b81e5021d045e10b87e480d30b141fb406593d22d8c4fa4005900a0194034800501131924200404395161bdc5264005800a010c04485850bee156c4cb880515821094066842d08fa24dc0a0893e81df27cc60b89e88113010c40080050bee01a40448763127e04746c580a6811301a4402880100ca022c057840104320b0c6ef833480cb01a46c5404380d2019408788050802010c045406580d20192038c6a90535019610b905e800b164c03482350bee00144008833100a0cd466f8d6300ca04a408780ff018e022c081840100e202bc05280cd126e022449f407186be190c30f91e301b62f74455835107ce09e408b8071045e08ac0c583090f1611946c684f880cb00142fb806500d2164c11a81ff00d217dc052823501de27cc18e89e880cb00140348593046a17dc0ff8069100a337c19a88010b2617dc032855d01df20140348cdf046a02d406689371e3a24fa032c0ef02c9001603481910116043c0e2823501fe001440484010087019407d4005858203ec0948103000e0bec1298805066a100471f835f216a010c5c18279000a046c65d81f683ff32a41dc41919b0e01a603481910fd106ae26e82d880d306ac0348b5f073a0152082c07501f6041408141e580f603ec00381e1828607667ae80c6835f24dc3b480d1065a078417a41ab80d2206c067833300aa0874052826d015e01a419a88e901aa06aa034c80100d10236115885880d3040c0348075021e023407d81059936050a046c08d0b26262c49b8104811b01a410c808d076a) (q (ReplayFast.packedGroup 6 0x16040f18d570376042c70b8c1b02b6046433c409181921c145bb88ed001e141c5d58e9521ca032438280910eca114c71b409181921c140f487d280531c145bb802900fe0602032c7051cb201943e440298e0a2ddc00790e511da01bc1e680e6804f009c3f4808b0052043c40480db00b100a607b87e9005204aa034c14d1aae0422014c7e900ee022c01380f700d200a411f80e880d3032400980f7004e20fc3f48077011604a402c8585010a202408180070002046c2dd85f91f4602443b982b704921a2440c903d0e4a0df411384a1094a09cc2ce806903861ab461c82e482371614042811b107e3b14213800f057e0ad48d94109833e20fc07c816105a604220a6c83f0b2603e40d381611aae3f2c084860d0ece0adc0cd800e823718cc0cf883f0b0a05b433c8e3b1275009e013803481233e8c15b85f90ee600743ec8d3f0cae11f447140658bf224aa013c0650236009a027c70504be1d5c42583ec804f013c5b1802680271fa409c80f700b2170404580c90026024409c8059026a015c68d41478a823e042a2413584be254c72e4047821e011c06fc0071025004e3f4805901161924200801301be043a009c7e90c92004a091c90b0405004e200814300ee04e4045812900b2031c37788090206015c000868920f20dec00990b70e4d004e6978013024504b613189f4824b0f041e5806282470dec2a2411b800607dc3f341198f7e19da084cfa3034e05847e58063052e40740af40f98792069c0b08337211103de3f480f580b2022c101817a81d3202408140e180b2043c045803501bf202406dc007159103663f480d38272034c200805901be202400340c98fd201d406481cb0285034e045800300b103263f480c902061fa403a808b00b2308c0e78142819320243f48034800b00140f340bd800a049205bc0051b61005600280148157001420140a9800a101a023c005008d029e0028fb08147001415d409f800a082204ac005040d023e0028200811b00140c94089800a432a03cc00501f101c600280f680db001450b4059800a03d2029c0051489013e0028aa6809700144f040498b3e229c5e181b30e4d00ee4048035800a048a019c58502d500be2a2830910de08c2013c00514b1007e026801e80471c9c39281b3094a00cc5ee4009804601d400480fb012e022c00280f50e8a3dec00280f522c203f2011c6f1001300bc0118235004e025c0048205007500be0028027021e002409c80f501163be404b40238012009c0458005012e03d4063820500ea050c0118035005d00ee002813901ea022c5cd80af0063012c02d8400805f00140e080f480530b0c1608031080100260138097011600a41028009046a03fc160802f028500e62e3869a805f0014063808b00ea03d40178023006b14cc02640238df600e40e7805912ce1a1c3428022805f01d437d808b039e08642a34009800a163407a80ed1aae002462785c7012100a60138097015e022c0148205005e08d407f82c10286001410280c7012e14c403a80f50df6016401a86870d0a00e4011c183004500e63a88c52806b001406380750df6025c29880f5184a3164408812c805f0014057853101ea00d4312802e806b001407a810f1766171c026402f9aae14c441f81a7066e405c08480e9001e15242dd817c8053009c10c8007012e02bc298808b01c201d2013c0ef001b09f43f4400986ea15f2002c005005220dc00480b7000a00241cb8029001a1d8c8e08ae7056e02f2004c029001a01c40148335100a2004013811701f604a404581030802025c1618533001216ec5738249005e03fc1df80c702a21a3c34881ed10b2029a017c005005200344108c750b760cd408b80970a6620dc0d38337050e3a12004c005005200340138117011620dc0048235005e2d2c01a858d05ed00d6006802f169604d408b88050802002407f8335012e14cc16188010206050c09480fb015e031c0a88ea10d1e1a4406d8b2300f2028a017c029000a069c08b800d1002040c0a18837100a10041618335001203fc414894d06ba00bc2c690190cb500be25e83bf0586025c057861f019205443478095063500260028029100a045c20082c31002040c0d3833700722534004802f075a00d201cc005005220dc4118038806b00140148837100a1004400810302520cd4414894d06ba12f40a8868f0d220d440468352805f001401488371e660062013c029000a00344008027020600bc01d84710e0a421c01a89b303bd009e0068763066a2014400802719be014c50e85330152013c024815d0069014e0068805004e337c11a8763066a2004029815d00da276c4e78e6b13b101b6006800500521d8c0ae8837100a069c63a8ae7056e105c1ef806d03020a541854053805200140d3800d100a009c66f82350ec60cd44008053129a1a4c2c6808f00920cec03689db212a2762036c335011e200419d806d051a2a82036c08f161230a452840498e0a06da01ac029000a00343b1894d0a4e20dc4148705228a1f6477384090789009e0068029000a1d8c6ab8837034e0cdc6278cf5202e0abc00783c502d21b6c38281fb06fe0cd2006c005001a0e5c83281bf10020cd410c8805012e14cc01f800d037e009c002880117320864003807518fe0122013c029001a20040df8103000e01d40a1802701a6025a013c005072e) (ReplayFast.packedGroup 6 0x26e03e80710eca2f6c3e2409380061634067900f020e114422d408980060d04288408587aa3aaa03ec117000606fc0028381067a1f1417888a9018211343b28caf01250016002811680df000c7ea879680db000c0d3816318f2163408e810d1a02411a031c34306ee0ce41354053a13232148d1404f8006013c46e404b81061e740fa40298006069c5dc40058fd200a455c80030052024c3f48317000a069c0df870500d231e4012879911da00ec2938765017232bc8ad844d030a03048d1403b8006069c41680631626032c8d140258e0a20fc01285270eca1f3a012c0030e0a31e4416900d1c2d001600187e91aae024c18b80050076051408e87e50db60fcc0348c790ee6018c6578bad089a03040908113004a102a01dc081037d001600180290fd20c5c6ab803b000a20fc0d3858d013500160018093037e1c14034802100fe216c3b280ab000900ee025832300d900a600180930fd20c5c01d8053037e1c140348c791aae00a443d80c500fa06740cb91a30ee6018c060844d195d00a6001870518f21e644678f0100520c3a029c00301261fa401d831700de014c38280691e1e355c0388773036a1abc06581131e4a0512029c00300de1fa401d831700a63f1404280cf00aa206c4af8089014e006c22a8c5c810b028c1958bf9147501be001803b01261fa418b8e0d0522233c67d80ed168e01ba01dc003012600ec41f8195037e1c14034805100c61dcc05c87cf22b61e6404288ec8077024c05b803b037d02de00180930fd20c5c6ba81bf11822372032c00300aa206c05380648163000c14888b30b1a054c1ed405380a60cac02540a3939627541f189ce81370444075811f056a106c1ae8fd512ee1a4a019c83f0b0a0d04019842716fe156a045c003019e0bcc0ee81250006022c1788395008d024e01887e4801701cc005407180e23eda048c003067a164c3d3408b800615842ae86ad15e10016001803b0e0a1ac4889817116ee07cc194815d1c5e001405b83a504d502160c282988077000c1988d570e0a00ec0798b770289020600188c11faa1c14034806301a23ea203fc70500d2097c16f804280f34194001400b80060cc411489431662002c078879d1d2901be00188b3012607f410880c11ff901a648c800280cb1444001405d80060cf40514027810e009a02dc003034e0cf42c6811080a33eac001404f80ba216a023c4d700050116001883f0662017c0d28373105a026c1e8403b80060cc463c811d0ee62374358844d02cd00d600183311aea237422883cb18b900c67188a510e062762013c003066235d463c88dd12663cec1e58eaf075615dc6fd402180060cf42c487a68033134443a40178c1e456a008c2d5000500362e585cd0a8a216400b4003801a0384001800d0032004411a8059034e05bc072835d1012092c40a4019802208d4010800d0272000c18b80fb00f2009c0b783c91e6600640c580c70a3e04ba014c475229d0086006802100ed009e0068059011605ec008805b04690086006808b00b2009c0bd401790de08ca008c003001a03ec02c80310052004401a8096802300c40068011015e050c01480c901b2000c07d808b02520164063870111aa1ddc404824b020604c48c381470542177400b80ff058203741e382fc8023003401480310192008406c800300b2004404b880904963dea009c70119122e7c15380131a4d00d67bf80e88063003407a4021801a000c07d80770f06008405781430062055c0814031801a00ea010c003001a03ec03b8661028600a402d80ff03e220240104029801a00d2013c003001a03ec09c8059018e33e407440178b26069c04280e480273c543d840118b1a069c1518107010a355c15f817f00ba08dc03f835b002e04cc0588490801b00346f4400986ea35fa001c013000600241d8400f89ee1002004c0131b12000e00982350006004441f83170052069c00490170b2605846ab811303a60334476800f00c6149415b81b90cfe01444704011802600446c483b08023034c0098003046a09f418b864913ca0a7c7e38fdb0f3207f48a784751e0203ba001c0270116004c1a7802700260c5c11a80110062355c0228097011604a402c87ab000606a407e4045907e069c80b859302c2074c089800f019a14942808773048500c6008883f004e022c02c8013046a002407c817a8023004401380af00ee031c09c864902461002008c01300220114045834f0062004a022c01300223624018c79104690046013808b002608d4008834f0272016402d8ef30801004609c80590022025c2e88031008d00466f2833f069e03b402d8011080100f63c486891cda2f2411786e0804f04b413e8013804e004c01e80f6804f03dc0098027019204d4022403d8fd200f2022c7e900b2025c02b8f7a807b0164045803d021d00a641f801d834e0cdc80b801d01020a7a00ec70511da003c3698f010a4a07f423a87cf229e1dcc05f91a28027007402780c9004e00a40098d57020201940ce804480cb230438288ed0b263db40d187731256018c8ce826711be062470d401d809e0324014802700261c142c9806f003a3964182914f03aa030c0ce9000809f032400980f7004e00a4034804f0155011603f87051aae3dcc2c98705125601940c2829680530324013801300520244319807f0e0a16340ce80eb008a))) (q (q (ReplayFast.packedGroup 6 0x26002800700ee031c3738783009a040c34481430012316c07f4009800e00140268103018e01dc0bb8001000a0164003809b011a01dc063804d020633e409c824b0dce13cc3448783004e042404b8401069214dc4bd88651dae23c43ef8459007a1672003c1410003001402c800100121c140038097097e0014006810f040600da006c0070002002438280e7001e003441f800100121c140348031034e00943cc88ed00761d9405c8527195e19ec22681850182468a007c00d107e000400e8008801b001402c8007012e04e40068f7b000a0004004870500d2015c12f804310120b7a006c00500b2001c04b804d014500260028007040a001402c8007012e00e400280c7028601d40038097009a019c0814007801200043828069000e011c7f14007800a01640068139001200043828069000e346c3988070800f001402c800d021e00540038203001d00560008009101201fa006c00101020026002805901360024087807502860054044800d068e005c07f8179003202bc745891b0142229c00f8103000e08641a58ddf0b9a172c166859d0a8a00bc011806b10a5007e404800c80330164052800c802f00142c980c300aa03a406380d103861bec2fa88090ac6001c21a86a6801b001402c809b002a0224004810f00ea10041b28017044200640578ddf169a13dc34186850d0e1d44006401980b204dc0864017802a00240324015800a016409c80170b820e9c00a40178406005600280590802002409c810f169a13dc2e0801e8013001402c80fd027200c406180090b82205c1ae80a680130164004881506ba01e2004c005009a023a000c00500b200240008097002e001c7bd4001800a01dc0a180170206000434480c7036200cc00480930029005e4048015800a01640048015012e171c04f80050012005c05780150161005e00280590012005404b853300ee005c08180070d12346c09c8791007d005e00280330286002400a840100ee005c002805901361c5c04b85c70d2a1eac09c86131a36025412e80c706de38e443a40178f2203fc6ab81f100b603547bc4015800a100401980770042005c08783b300a200640578005021e0024019814303a200542c2802b02a61e52010c005001201dc063814b000a000400b80330eae1de400480150b0a041c0308085090a00ac06e82650e5e3034010402b80661d5c0838085090a396c0308585001200ac2ac80b704ca0d5c3978021831a15ea00bc005001201dc010800501390026002800900ee050c01a81bd1012005a01ac005015a005e0028401002e043c1d98009015e00cc03b803500a20066002805901360d9434a87ab0e2e050c06384ad0fba2d3427b8f0306a604f400c4035800a01340004017800a00240578035012e14c403b804d0206001c05981390416001400480af012e14c40198077008a042c07d80c70686005c5db4035800a00cc0a1840100ee00d407f8221077e07c417d831701150026101800500ba0014010814300ee01340818007016604e400481ee8167001402c8ad1012d008601080328163187c05980968093016404d85d90bb615ba019c059000a01d403b8143128e1b8c0588033000a0d1c03b80750d0220240818007000201241a580588093016404d85cd0b960122058c203006502b640480008147174406f405d821e00de02e8400806700140a180a3080200cc03a80ad0162019404b8005021e100404f800500b2026c03b86e30d022e24057905b128e176c2b780370c52189c34c40ad800a038a01bc059000a026c05780770d0213dc5a687510e9e176c0e485451c4a0b4416780368153043c4b7840081470014019810f00b200142008139060201760268051800a016400384f6806700cc0288059000a025c29985c70275014607e8059000a00cc03a81390b8201744048005006604e408a80050066028c10d8539015e034c086805109c602a2051c00500b204e458f805480bb001402c8cd7020500ce0028033009a02d2019c05d000a00cc0578075018e013421f405d8406001409c80770802017400280590136025c2e88075018e08146768f51184a3b4c3a8853706de167443b80a30aa1017600280ad01fe100403a807702861b8c0f8805d015e086c7bc856716ad02b6002805900ee01d40a186e3019201340728102813700140944059800a0162023c0c5008d00b604d80c90792033c07c80f5019a2db4799807d005a02b4120841106b605d409941078b0a041a066c061010a0332049c093002900160028116814b030c05288091179000e08e8002822346c4001410da022000a00ac0150005010602080028217065400141098606000a080c3d7000503f60eb800281f7237400140f99ece000a07bc10d000503d6841800281e3058c001405580aa000a077c299000503b63c0800281d3206c00140c18182000a073c17100050046008885c81cb307400140e18d56000a06ec1730005036e842800281b33f5400140d3a01e000a068cf1b0005033e5a48002819b3cc400140cb9aea000a064c3310005031606880028187033c00140bb85de000a05bc2f50005029e17880028147004405d409b8702000a042c1dd000501f60ed800280630cf40014005800a06fc03e87e50062026c04282148137000c0df80050fca1b6c034809a810b000c3828333024e3c3c3b2808503a9) (ReplayFast.packedGroup 5 0x1c9434886e101ae3de41068ca6801f00040018059000a003404d8007001601ec693836f11e2204c2a180c702862fdc38088730f59002600180050002002c0038009021e050c03d81d88013000c00080090032003c01680148033080c00a400f800a003c0878003000a00040824015800602ac0058059000a100400c80010006002c0028007002a050c03d80c70e022f3409c80090192013c67a80f3034e017c0298062802f309c08740158016016400284010032003e00280590002003403a80c917320392006c003000a040a005c00300b20004002824a800720240038059000a10040a1800d01fe000c619810e8007001402c8017009a003c04b81a70062000c05788e90132035413d4003802e355c005858d000634040048017001e00546ab800b0b1a069c018805b000603ac49e806f003a006c03e811101762e9c88984dd11921cbc11e8ee6803b002403080eb127a03dc8e684b112a100566ab80150015003e048800a801b01640028401001a043c026800f12de025a007c0170202002a006c0050012005c6ab800f0f2202bc026800d0f3a23a406a80ee801b00140048791015e013430f8097003a00345878c10801b0024064800b01c203cc0058083001a03ec06d80d9038e03e439784b5017d007602c85c70a623e2c0054017800e001400b8058801b0024030804a801720240028059000e01d43a2800b012e3dec026400b80b2001c002840100ea0034003800100b200140268d57018e100403a87451732050c00580af0c3e14e4098843b003a03fc5f186850d0e04fc656401d800e001402c80750e8a02f4007c0c90051002e003800500b20004004804d00e601d43a28b9900160ca400781390b0a0a8c02088130b76156c21a81ab0d4e09fc0e18370803313dc087400f800e241402c400d9e46043a004c005000e01dc00680ff028607c400481790cc2043c3c18ca117b90036002814300b200040028007001a092c03b878300123d0c087400d901201640028009021e003404b8401001e13da006c00100b2001c00280770f060024087800d080220241258f43028500360068101000e001402c8009021e014400bc0c70272147c649804c801f000402c80050496013440480a8801b0004002808c801300140038077018e1b9c00680ff001211140814009800e001400680ff00ee031c3738783028607c40048457015d0026000800500b202340638009010e03c400784bf012d0056018806c801f001402c8007020e121c09c400d80b200140008009001a092c68d8139021202aa006c001000a00240468087001a00040028059012e171c29980871f15003606480cb01d9)) (q (ReplayFast.packedGroup 3 0x32240a485cb002209545cf400f800602ac004c00300020014005800700f600240f0810e80130014003814300121c0400940098002000c002805901360034003800b001e025c004834707c201ec6938c891eee3b5c0a48011049e095439487270d1e1ecc27688cd0a41004e0008003000a026c02c8007001a003c04b800902860d1c1f0807b1a4e322476b81491d460042007c09b0002000c002800b00b2001c0068143018e1c0403d8bcd0a86004a004c0010006001402c80070016003404d800901fe01ec2008221102623c4693836f001e025c0248e6d0bb221942ce84590286031c38087ad08763fac28a84a70d32) (ReplayFast.packedGroup 1 0x18001000a002c003807b018e050c38080170136003402c8007000a0024007834707c2031c0a187011a4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473894 : (runProg 6 (evenMask 217) (s2473894,get4 s2473894 0) p2473894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  intro h44 h58 h59 h61 h63 h64 h76 h84 h100 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z527 76)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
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
  have good : Claims4 f s2473894 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z945 u84 84),Z4064,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1623,Z2374⟩,⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1132 u151 151),Z4134,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1797 u100 100),(R u57 Z2490 57)⟩,⟨⟨(R u76 Z565 76),Z3907,(R u76 Z565 76),(R u76 Z565 76)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1994 71),Z2666⟩,⟨⟨(R u71 Z727 71),Z3975,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1508,(R Z2221 u123 123),Z2810⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3192 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z975 u148 148),Z4081,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1647 1),Z2395⟩,⟨⟨(R u1 Z377 1),Z3519,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1170,Z4153,Z1170,Z1170⟩,Z1860,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z607,Z3923,Z607,Z607⟩,Z1382,Z2033,Z2710⟩,⟨⟨(R u76 Z777 76),Z3995,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1528,Z2285,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3311 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1053 u69 69),Z4098,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1705,(R Z2434 u127 127)⟩,⟨⟨(R u76 Z450 76),Z3635,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u57 Z1220 57),(R u6 Z1912 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3941,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u76 Z1417 76),(R u57 Z2083 57),Z2761⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4011,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 Z1549 63),Z2332,Z2895⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4116,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1748,Z2468⟩,⟨⟨(R Z496 u12 12),Z3756,(R Z496 u12 12),(R Z496 u12 12)⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1947 70),Z2650⟩,⟨⟨Z686,Z3959,Z686,Z686⟩,Z1483,(R (R Z2168 u105 105) u122 122),Z2786⟩,⟨⟨(R Z894 u84 84),(R Z4046 u84 84),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1587,Z2354,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3149 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z953,Z4068,Z953,Z953⟩,Z1627,Z2379⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3443,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),Z4138,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1805,(R u57 Z2499 57)⟩,⟨⟨(R u76 Z574 76),Z3911,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1356,(R u71 Z2002 71),Z2678⟩,⟨⟨Z735,Z3983,Z735,Z735⟩,Z1512,(R u76 Z2253 76),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3210 u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1006,Z4085,Z1006,Z1006⟩,(R u1 Z1659 1),(R u63 Z2401 63)⟩,⟨⟨(R u1 Z386 1),Z3546,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1178,Z4158,Z1178,Z1178⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨Z613,Z3927,Z613,Z613⟩,Z1390,(R Z2059 u100 100),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z789,Z3999,Z789,Z789⟩,Z1532,(R (R Z2300 u61 61) u173 173),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3315 u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1057,(R Z4103 u100 100),Z1057,Z1057⟩,Z1718,Z2450⟩,⟨⟨Z457,Z3645,Z457,Z457⟩,(R u57 Z1229 57),(R u6 Z1920 6),Z2626⟩,⟨⟨(R u6 Z653 6),Z3947,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1433,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2766⟩,⟨⟨Z854,(R Z4034 u84 84),Z854,Z854⟩,Z1561,Z2336,Z2899⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1097 70),Z4120,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2473⟩,⟨⟨(R u76 Z506 76),Z3823,(R u76 Z506 76),(R u76 Z506 76)⟩,(R (R Z1295 u58 58) u154 154),Z1952,Z2654⟩,⟨⟨(R u7 Z695 7),Z3963,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2793⟩,⟨⟨Z900,(R Z4051 u100 100),Z900,Z900⟩,(R (R Z1611 u64 64) u160 160),Z2359,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3178,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z4072,Z958,Z958⟩,Z1634,Z2383⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3470,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),Z4143,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1820 u44 44) u164 164),(R u57 Z2506 57)⟩,⟨⟨(R u76 Z578 76),(R Z3915 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,(R (R Z1372 u89 89) u123 123),Z2011,(R (R Z2697 u84 84) u100 100)⟩,⟨⟨Z755,Z3987,Z755,Z755⟩,Z1517,Z2261,(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z88,Z3303,Z88,Z88⟩,⟨(R Z1025 u5 5),(R Z4090 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1679 65),Z2413⟩,⟨⟨(R u65 Z405 65),Z3582,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1191,Z4163,Z1191,Z1191⟩,Z1884,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3931,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1402,(R u57 Z2067 57),Z2753⟩,⟨⟨(R u1 Z802 1),Z4003,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1537,(R u125 Z2312 125),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3320,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1067 6),(R Z4107 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1736,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z466,Z3666,Z466,Z466⟩,(R u57 Z1235 57),(R u6 Z1925 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3951,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2771⟩,⟨⟨Z863,(R Z4038 u84 84),Z863,Z863⟩,Z1566,Z2341,Z2907⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),Z4125,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,Z2477⟩,⟨⟨Z516,Z3895,Z516,Z516⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1967 7),Z2658⟩,⟨⟨(R u7 Z704 7),Z3967,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1492,(R (R Z2196 u59 59) u171 171),Z2800⟩,⟨⟨Z907,Z4055,Z907,Z907⟩,Z1615,Z2363,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z965,Z4077,Z965,Z965⟩,Z1638,Z2389⟩,⟨⟨Z368,Z3495,Z368,Z368⟩,⟨Z1163,Z4148,Z1163,Z1163⟩,(R (R Z1824 u44 44) u164 164),Z2548⟩,⟨⟨Z596,Z3919,Z596,Z596⟩,Z1376,Z2022,Z2703⟩,⟨⟨Z769,(R Z3991 u100 100),Z769,Z769⟩,Z1522,(R Z2270 u100 100),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3307,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1035,Z4094,Z1035,Z1035⟩,Z1696,(R Z2429 u127 127)⟩,⟨⟨Z440,Z3603,Z440,Z440⟩,(R Z1210 u84 84),(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3935,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1408,(R u57 Z2076 57),Z2757⟩,⟨⟨(R u1 Z811 1),Z4007,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1544 63),(R Z2324 u105 105),Z2887⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3327,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1074 6),(R Z4111 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1744,Z2464⟩,⟨⟨Z487,Z3696,Z487,Z487⟩,Z1274,(R u70 Z1940 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),(R Z3955 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1454 u61 61) u157 157),Z2161,Z2781⟩,⟨⟨Z878,(R Z4042 u84 84),Z878,Z878⟩,(R Z1583 u127 127),Z2346,Z2911⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3417,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1116 7),Z4129,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,Z2484⟩,⟨⟨(R u76 Z556 76),Z3901,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1322,(R Z1979 u167 167),Z2662⟩,⟨⟨(R u71 Z720 71),Z3971,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1497,Z2214,Z2806⟩,⟨⟨Z935,Z4059,Z935,Z935⟩,Z1619,Z2368,(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z947 u84 84),(R Z4065 u100 100),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1624,Z2376⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),Z4135,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z566 76),Z3908,(R u76 Z566 76),(R u76 Z566 76)⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1997 71),Z2667⟩,⟨⟨(R u71 Z729 71),Z3976,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1509,(R (R Z2222 u105 105) u123 123),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 Z3193 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z976 u148 148),Z4082,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1650 1),(R u63 Z2396 63)⟩,⟨⟨(R u1 Z379 1),Z3521,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1172,Z4154,Z1172,Z1172⟩,Z1866,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z609,Z3924,Z609,Z609⟩,Z1384,Z2034,Z2719⟩,⟨⟨(R u76 Z778 76),Z3996,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1529,Z2294,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z3312 u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1054 u69 69),Z4099,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1707,Z2435⟩,⟨⟨(R u76 Z451 76),Z3641,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u57 Z1223 57),(R u6 Z1914 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z648 6),Z3942,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u76 Z1420 76),Z2117,Z2762⟩,⟨⟨Z845,Z4012,Z845,Z845⟩,(R u63 Z1550 63),Z2333,Z2896⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4117,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1749,Z2469⟩,⟨⟨(R u76 Z501 76),Z3765,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1949 70),Z2651⟩,⟨⟨(R u7 Z688 7),Z3960,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1484,(R Z2169 u122 122),Z2790⟩,⟨⟨(R Z895 u84 84),Z4048,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1599,Z2356,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4069,Z954,Z954⟩,Z1628,Z2380⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3445,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1148 71),Z4140,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1806,(R u57 Z2502 57)⟩,⟨⟨(R u76 Z575 76),Z3912,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1365,(R u71 Z2003 71),Z2684⟩,⟨⟨Z739,Z3984,Z739,Z739⟩,Z1513,Z2255,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z3231 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1013,Z4086,Z1013,Z1013⟩,(R Z1661 u161 161),Z2409⟩,⟨⟨(R Z391 u137 137),Z3548,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1181,Z4159,Z1181,Z1181⟩,Z1880,Z2580⟩,⟨⟨Z618,Z3928,Z618,Z618⟩,Z1393,(R Z2060 u100 100),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z792,Z4000,Z792,Z792⟩,Z1533,(R (R Z2301 u61 61) u173 173),Z2859⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3317,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1060 6),(R Z4104 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1724,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u76 Z459 76),Z3651,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u57 Z1231 57),(R u6 Z1921 6),Z2627⟩,⟨⟨(R u70 Z661 70),Z3948,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1434,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2767⟩,⟨⟨Z856,(R Z4035 u84 84),Z856,Z856⟩,Z1562,Z2337,Z2901⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3384,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1099 70),Z4121,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,Z2474⟩,⟨⟨(R u76 Z507 76),Z3854,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1306,Z1958,Z2655⟩,⟨⟨(R u7 Z697 7),Z3964,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2794⟩,⟨⟨Z902,Z4052,Z902,Z902⟩,(R (R Z1612 u64 64) u160 160),Z2360,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z4073,Z960,Z960⟩,Z1635,(R u63 Z2385 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3472,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),Z4144,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1821 u44 44) u164 164),Z2511⟩,⟨⟨(R u76 Z579 76),(R Z3916 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1373 u123 123),Z2016,(R (R Z2698 u84 84) u100 100)⟩,⟨⟨(R Z760 u12 12),Z3988,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1518,(R u76 Z2262 76),Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3304,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1027 u5 5),Z4091,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2415⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3583,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1193,Z4165,Z1193,Z1193⟩,Z1889,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3932,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u76 Z1404 76),(R u57 Z2070 57),Z2754⟩,⟨⟨(R u1 Z804 1),Z4004,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1538 63),(R u125 Z2316 125),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3321,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),(R Z4108 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1741 u100 100),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z472,Z3670,Z472,Z472⟩,Z1237,(R Z1926 u166 166),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3952,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1451 u61 61) u157 157),Z2154,Z2776⟩,⟨⟨Z866,(R Z4039 u84 84),Z866,Z866⟩,Z1571,Z2342,Z2908⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3412,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,Z4126,Z1105,Z1105⟩,Z1783,Z2478⟩,⟨⟨Z519,Z3896,Z519,Z519⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1971 7),Z2659⟩,⟨⟨(R Z709 u143 143),Z3968,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1493,Z2201,Z2801⟩,⟨⟨Z913,Z4056,Z913,Z913⟩,Z1616,Z2365,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 Z3186 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,(R Z4078 u100 100),Z966,Z966⟩,Z1639,(R u63 Z2390 63)⟩,⟨⟨(R u1 Z370 1),Z3498,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1164,Z4149,Z1164,Z1164⟩,(R (R Z1825 u44 44) u164 164),Z2554⟩,⟨⟨Z599,Z3920,Z599,Z599⟩,Z1377,Z2023,Z2704⟩,⟨⟨(R u76 Z771 76),(R Z3992 u100 100),(R u76 Z771 76),(R u76 Z771 76)⟩,Z1523,Z2276,Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3308,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,Z4095,Z1041,Z1041⟩,Z1698,(R Z2431 u127 127)⟩,⟨⟨(R Z442 u12 12),Z3613,(R Z442 u12 12),(R Z442 u12 12)⟩,(R Z1212 u84 84),(R Z1902 u69 69),Z2594⟩,⟨⟨(R u6 Z641 6),Z3936,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u76 Z1411 76),(R u57 Z2078 57),Z2758⟩,⟨⟨(R u65 Z821 65),Z4008,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1545,Z2329,Z2891⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3328,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1076 6),Z4113,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1745 u100 100),Z2465⟩,⟨⟨Z490,Z3743,Z490,Z490⟩,Z1275,(R u70 Z1941 70),Z2647⟩,⟨⟨(R u70 Z677 70),(R Z3956 u100 100),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1475 u89 89),(R (R Z2164 u105 105) u122 122),Z2782⟩,⟨⟨Z880,(R Z4043 u84 84),Z880,Z880⟩,(R Z1584 u127 127),Z2348,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3418,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1122 7),Z4130,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1794 u100 100),Z2485⟩,⟨⟨(R u76 Z557 76),Z3902,(R u76 Z557 76),(R u76 Z557 76)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1988 71),Z2663⟩,⟨⟨(R u71 Z721 71),Z3972,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,(R (R Z2217 u105 105) u123 123),Z2807⟩,⟨⟨Z937,Z4060,Z937,Z937⟩,Z1620,Z2369,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z949 u84 84),Z4066,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1625,Z2377⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),Z4136,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1802,(R u57 Z2496 57)⟩,⟨⟨(R u76 Z569 76),Z3909,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1353,(R u71 Z1999 71),Z2674⟩,⟨⟨(R u71 Z730 71),(R Z3981 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1510,Z2250,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 Z3194 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z977 u148 148),Z4083,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1655 1),(R u63 Z2398 63)⟩,⟨⟨(R u1 Z383 1),Z3522,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1174,Z4155,Z1174,Z1174⟩,Z1869,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z610,Z3925,Z610,Z610⟩,Z1386,Z2045,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z781,Z3997,Z781,Z781⟩,Z1530,(R (R Z2297 u61 61) u173 173),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3313 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1055 u69 69),Z4100,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1710,Z2437⟩,⟨⟨Z453,Z3642,Z453,Z453⟩,(R u57 Z1225 57),(R u6 Z1915 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),(R Z3945 u84 84),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1423 u84 84),Z2124,Z2764⟩,⟨⟨Z847,(R Z4032 u84 84),Z847,Z847⟩,(R u63 Z1552 63),Z2334,Z2897⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4118,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,Z2471⟩,⟨⟨(R u76 Z503 76),Z3816,(R u76 Z503 76),(R u76 Z503 76)⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1950 70),Z2652⟩,⟨⟨(R u7 Z691 7),Z3961,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1485,Z2170,Z2791⟩,⟨⟨(R Z897 u84 84),Z4049,(R Z897 u84 84),(R Z897 u84 84)⟩,(R (R Z1609 u64 64) u160 160),Z2357,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u125 Z3155 125) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z4070,Z956,Z956⟩,Z1629,Z2381⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1150 71),Z4141,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1811,(R u57 Z2503 57)⟩,⟨⟨(R u76 Z576 76),Z3913,(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2004 71),(R Z2694 u100 100)⟩,⟨⟨Z742,Z3985,Z742,Z742⟩,Z1514,(R u76 Z2256 76),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3301,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z4087,Z1019,Z1019⟩,(R u65 Z1670 65),Z2410⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1184,Z4160,Z1184,Z1184⟩,Z1881,Z2583⟩,⟨⟨Z619,Z3929,Z619,Z619⟩,(R Z1398 u12 12),(R Z2062 u100 100),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z795 1),Z4001,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,(R (R Z2302 u61 61) u173 173),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3318,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),(R Z4105 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u76 Z460 76),Z3661,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u57 Z1232 57),(R u6 Z1923 6),Z2630⟩,⟨⟨(R u70 Z664 70),Z3949,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1436,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2768⟩,⟨⟨Z858,(R (R Z4036 u84 84) u100 100),Z858,Z858⟩,Z1563,Z2339,Z2904⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3385,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),Z4123,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2475⟩,⟨⟨(R u76 Z510 76),Z3866,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1312,(R u7 Z1962 7),Z2656⟩,⟨⟨(R u7 Z700 7),Z3965,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2796⟩,⟨⟨Z903,Z4053,Z903,Z903⟩,(R (R Z1613 u64 64) u160 160),Z2361,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z4074,Z962,Z962⟩,Z1636,Z2387⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3488,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4145,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1822 u164 164),Z2541⟩,⟨⟨Z580,Z3917,Z580,Z580⟩,(R (R Z1374 u89 89) u123 123),Z2017,(R (R Z2699 u84 84) u100 100)⟩,⟨⟨(R Z761 u12 12),Z3989,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1519,(R u76 Z2265 76),Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3305,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1031,Z4092,Z1031,Z1031⟩,Z1693,Z2419⟩,⟨⟨Z421,Z3585,Z421,Z421⟩,Z1198,Z1890,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z633,Z3933,Z633,Z633⟩,Z1405,(R u57 Z2072 57),Z2755⟩,⟨⟨(R u1 Z806 1),Z4005,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1540,(R u125 Z2318 125),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1071 6),(R Z4109 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1742 u100 100),Z2462⟩,⟨⟨Z474,Z3689,Z474,Z474⟩,Z1269,(R u70 Z1935 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3953,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1452 u61 61) u157 157),Z2156,Z2779⟩,⟨⟨Z868,(R Z4040 u84 84),Z868,Z868⟩,Z1572,Z2343,Z2909⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3413,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1110,Z4127,Z1110,Z1110⟩,Z1784,Z2482⟩,⟨⟨Z526,Z3897,Z526,Z526⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1973 7),Z2660⟩,⟨⟨(R u71 Z714 71),Z3969,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1494,Z2203,Z2803⟩,⟨⟨Z916,Z4057,Z916,Z916⟩,Z1617,Z2366,Z3098⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3187 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z973 u148 148),Z4079,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1640,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z373 1),Z3505,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1167,Z4150,Z1167,Z1167⟩,Z1852,Z2560⟩,⟨⟨(R Z601 u5 5),Z3921,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1379,Z2025,Z2706⟩,⟨⟨(R u76 Z772 76),Z3993,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1525,Z2280,Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3309,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1043,Z4096,Z1043,Z1043⟩,Z1701,(R Z2432 u127 127)⟩,⟨⟨(R Z443 u12 12),Z3632,(R Z443 u12 12),(R Z443 u12 12)⟩,(R Z1214 u84 84),Z1905,Z2597⟩,⟨⟨(R u6 Z642 6),Z3939,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u76 Z1413 76),(R u57 Z2080 57),Z2759⟩,⟨⟨(R u65 Z824 65),Z4009,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1546,Z2330,Z2892⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z4114,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,Z2466⟩,⟨⟨Z493,Z3746,Z493,Z493⟩,Z1277,(R u70 Z1944 70),Z2648⟩,⟨⟨(R u70 Z679 70),Z3957,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R (R Z2166 u105 105) u122 122),Z2784⟩,⟨⟨Z889,(R Z4044 u84 84),Z889,Z889⟩,(R Z1585 u127 127),Z2351,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3420,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1124 7),Z4132,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1795 u100 100),Z2486⟩,⟨⟨(R u76 Z559 76),(R Z3905 u84 84),(R u76 Z559 76),(R u76 Z559 76)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1991 71),Z2664⟩,⟨⟨(R u71 Z723 71),Z3973,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,(R (R Z2219 u105 105) u123 123),(R u63 Z2808 63)⟩,⟨⟨Z939,Z4061,Z939,Z939⟩,Z1621,Z2371,(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z4067,Z952,Z952⟩,Z1626,Z2378⟩,⟨⟨Z315,Z3441,Z315,Z315⟩,⟨(R u71 Z1144 71),Z4137,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,(R u57 Z2497 57)⟩,⟨⟨(R u76 Z572 76),Z3910,(R u76 Z572 76),(R u76 Z572 76)⟩,Z1354,(R u71 Z2000 71),Z2675⟩,⟨⟨(R u71 Z732 71),(R Z3982 u84 84),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1511,Z2252,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3198,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,Z4084,Z1004,Z1004⟩,(R u1 Z1656 1),(R u63 Z2399 63)⟩,⟨⟨(R u1 Z385 1),Z3524,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1176,Z4156,Z1176,Z1176⟩,(R Z1874 u5 5),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z612,Z3926,Z612,Z612⟩,Z1388,Z2051,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u76 Z784 76),Z3998,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1531,(R (R Z2299 u61 61) u173 173),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3314 u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1056 u69 69),(R Z4102 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1716,Z2444⟩,⟨⟨Z454,Z3644,Z454,Z454⟩,(R u57 Z1226 57),(R u6 Z1918 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z651 6),(R Z3946 u84 84),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,Z2126,Z2765⟩,⟨⟨Z849,(R Z4033 u84 84),Z849,Z849⟩,(R u63 Z1553 63),Z2335,Z2898⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1095 70),Z4119,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,Z2472⟩,⟨⟨(R u76 Z504 76),Z3817,(R u76 Z504 76),(R u76 Z504 76)⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1951 70),Z2653⟩,⟨⟨(R u7 Z694 7),Z3962,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,Z2185,Z2792⟩,⟨⟨Z898,Z4050,Z898,Z898⟩,(R (R Z1610 u64 64) u160 160),Z2358,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3158,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z957,Z4071,Z957,Z957⟩,Z1632,Z2382⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3469,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),Z4142,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1812,(R u57 Z2505 57)⟩,⟨⟨(R u76 Z577 76),Z3914,(R u76 Z577 76),(R u76 Z577 76)⟩,(R (R Z1371 u89 89) u123 123),Z2005,(R (R Z2696 u84 84) u100 100)⟩,⟨⟨Z749,Z3986,Z749,Z749⟩,Z1516,(R u76 Z2259 76),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3302,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,Z4088,Z1022,Z1022⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨(R u65 Z399 65),Z3559,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1186,Z4162,Z1186,Z1186⟩,Z1883,Z2586⟩,⟨⟨Z625,Z3930,Z625,Z625⟩,(R Z1400 u12 12),(R Z2063 u100 100),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z798 1),Z4002,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1535,(R u125 Z2305 125),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3319,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1065 6),(R Z4106 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1727,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u76 Z463 76),Z3665,(R u76 Z463 76),(R u76 Z463 76)⟩,(R u57 Z1234 57),(R u6 Z1924 6),Z2639⟩,⟨⟨(R u70 Z667 70),Z3950,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1445,(R (R Z2142 u58 58) u170 170),Z2770⟩,⟨⟨Z860,(R Z4037 u84 84),Z860,Z860⟩,Z1565,Z2340,Z2906⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3386,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),Z4124,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2476⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1965 7),Z2657⟩,⟨⟨(R u7 Z701 7),Z3966,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2797⟩,⟨⟨Z905,Z4054,Z905,Z905⟩,Z1614,Z2362,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z4075,Z964,Z964⟩,Z1637,(R u63 Z2388 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3491,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1158,Z4147,Z1158,Z1158⟩,(R (R Z1823 u44 44) u164 164),Z2547⟩,⟨⟨Z590,Z3918,Z590,Z590⟩,Z1375,Z2019,Z2700⟩,⟨⟨(R u76 Z766 76),Z3990,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1520,(R u76 Z2268 76),Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3306,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z4093,Z1032,Z1032⟩,Z1695,Z2421⟩,⟨⟨Z431,Z3602,Z431,Z431⟩,Z1204,(R Z1900 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3934,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u76 Z1407 76),(R u57 Z2074 57),Z2756⟩,⟨⟨(R u1 Z808 1),Z4006,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u63 Z1541 63),(R u125 Z2322 125),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3325,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1073 6),(R Z4110 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1743 u100 100),Z2463⟩,⟨⟨Z486,Z3690,Z486,Z486⟩,Z1272,(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3954,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1453 u61 61) u157 157),Z2158,Z2780⟩,⟨⟨Z876,(R Z4041 u84 84),Z876,Z876⟩,(R Z1582 u127 127),Z2345,Z2910⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3415,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1113 7),Z4128,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1786,Z2483⟩,⟨⟨(R u76 Z554 76),Z3900,(R u76 Z554 76),(R u76 Z554 76)⟩,(R Z1321 u122 122),(R u7 Z1978 7),Z2661⟩,⟨⟨(R u71 Z717 71),Z3970,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1496,Z2205,Z2804⟩,⟨⟨Z921,Z4058,Z921,Z921⟩,Z1618,Z2367,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u125 Z3188 125),Z35,Z35⟩,⟨(R Z974 u148 148),Z4080,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u1 Z1644 1),(R u63 Z2394 63)⟩,⟨⟨(R u1 Z376 1),Z3517,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1168,Z4151,Z1168,Z1168⟩,Z1853,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),Z3922,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1380,Z2028,Z2707⟩,⟨⟨Z775,Z3994,Z775,Z775⟩,Z1526,Z2283,Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3310,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1051 u69 69),Z4097,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1704,(R Z2433 u127 127)⟩,⟨⟨(R u76 Z448 76),Z3633,(R u76 Z448 76),(R u76 Z448 76)⟩,(R Z1215 u84 84),(R u6 Z1909 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z3940,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1414,(R u57 Z2081 57),Z2760⟩,⟨⟨(R u65 Z830 65),Z4010,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1547 63),Z2331,Z2893⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1079 u150 150),Z4115,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1747,Z2467⟩,⟨⟨(R Z495 u12 12),Z3749,(R Z495 u12 12),(R Z495 u12 12)⟩,Z1281,(R u70 Z1946 70),Z2649⟩,⟨⟨Z682,Z3958,Z682,Z682⟩,Z1482,(R (R Z2167 u105 105) u122 122),Z2785⟩,⟨⟨(R Z892 u84 84),(R Z4045 u84 84),(R Z892 u84 84),(R Z892 u84 84)⟩,(R Z1586 u127 127),Z2353,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),Z4133,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1796 u100 100),Z2487⟩,⟨⟨(R u76 Z560 76),(R Z3906 u84 84),(R u76 Z560 76),(R u76 Z560 76)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1993 71),Z2665⟩,⟨⟨(R u71 Z726 71),Z3974,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1502,(R (R Z2220 u105 105) u123 123),Z2809⟩,⟨⟨Z942,Z4063,Z942,Z942⟩,Z1622,Z2372,(R Z3104 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473894 ok2473894)
