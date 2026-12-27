import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 129206509478091) (lf 876643)) (node (node (lf 954862087519248530) (lf 3424613) (lf 954862087519248530) (lf 954862087519248530)) (lf 3557187619) (lf 5704933395) (lf 68726792478821)) (node (node (lf 6241361941) (lf 1376296) (lf 6241361941) (lf 6241361941)) (lf 105015911276699) (lf 1117012018962530456) (lf 2023603)) (node (node (lf 15235113123) (lf 136354475212896) (lf 15235113123) (lf 15235113123)) (lf 5033730115) (lf 69825498701915) (lf 3416479))) (node (node (node (lf 1679533) (lf 3490115) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 7315529805) (lf 1603340847750594628)) (node (node (lf 31337759301653) (lf 3309933) (lf 31337759301653) (lf 31337759301653)) (lf 11363464596172608782372) (lf 8043744303020015894674) (lf 139104127639757)) (node (node (lf 2214846487) (lf 123157382692916) (lf 2214846487) (lf 2214846487)) (lf 11658617006051033448476) (lf 120410684874907) (lf 136905775456441)) (node (lf 125905692565667) (lf 1613893) (lf 123710025195735) (lf 3244303))) (node (node (node (lf 3422773267) (lf 3293521) (lf 3422773267) (lf 3422773267)) (lf 4228259887) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 119309428007061) (lf 3506553) (lf 119309428007061) (lf 119309428007061)) (lf 31339638497305) (lf 972894631594852500) (lf 8523735119)) (node (node (lf 12819095703) (lf 116560715481146) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 53332555767885) (lf 16980476092)) (node (lf 11275657378) (lf 125358017388738) (lf 8265145767599913156766) (lf 3162395))) (node (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 16040714443) (lf 61030076801099)) (node (node (lf 120409073885339) (lf 3506559) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 8191327264458147414166) (lf 15906709713)) (node (node (lf 1008894837821505688) (lf 139652204838996) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 12819341489) (lf 139103053766861) (lf 140204243271870)) (node (lf 8560081976655523119240) (lf 14362984647) (lf 123710025179297) (lf 3227943)))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 120410416439491) (lf 7181459491)) (node (node (lf 47830836387863) (lf 3359079) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 6107586627) (lf 68726792478765)) (node (node (lf 10537361557) (lf 119858042454056) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 51133398278171) (lf 135255098540210)) (node (node (lf 55528088969251) (lf 136354743648356) (lf 55528088969251) (lf 55528088969251)) (lf 5570617411) (lf 53332690001951) (lf 3547567))) (node (node (node (lf 1433759) (lf 3375433) (lf 1433759) (lf 1433759)) (lf 11611234469) (lf 14027432139) (lf 128108474425541)) (node (node (lf 10330428900450345598996) (lf 3359091) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608667668) (lf 46734814781461) (lf 15906676909)) (node (node (lf 4228112411) (lf 138550545711156) (lf 4228112411) (lf 4228112411)) (lf 16980091067) (lf 990912328639266970) (lf 136905708208312)) (node (lf 125906229469349) (lf 55530505150531) (lf 123710025162959) (lf 3178773))) (node (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (lf 7449468971) (lf 5302214727) (lf 196819964149798)) (node (node (lf 7969822190145161576584) (lf 3375485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1405189058262794264) (lf 1540282755446358086) (lf 16040943791)) (node (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 68725987057693) (lf 2089087)) (node (lf 31338833174565) (lf 1630279) (lf 53332690051153) (lf 3490077))) (node (node (node (lf 99516071190675) (lf 3277149) (lf 99516071190675) (lf 99516071190675)) (lf 167129056133164) (lf 8781650092566125297862) (lf 13355938164705535279146)) (node (node (lf 120409073868947) (lf 1245208) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115739) (lf 9076798001593970114710) (lf 130857723298000)) (node (node (lf 6644080675) (lf 128657222615126) (lf 6644080675) (lf 6644080675)) (lf 12819243169) (lf 123709890928797) (lf 70927023841401)) (node (lf 58827831877675) (lf 180324605132808) (lf 123709890896033) (lf 3457321)))) (node (node (node (node (lf 145138219417609) (lf 3178813) (lf 145138219417609) (lf 145138219417609)) (lf 1417261) (lf 981897982156300482) (lf 15772442819)) (node (node (lf 118207768879251) (lf 3506535) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 14698586323) (lf 13429788191944845393964)) (node (node (lf 12684894365) (lf 136350717116456) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 12765570287955624935450) (lf 139654621749462)) (node (node (lf 55528894308389) (lf 138554169589866) (lf 55528894308389) (lf 55528894308389)) (lf 13356277955) (lf 69825364451415) (lf 3178765))) (node (node (node (lf 1204243) (lf 3490121) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 14027432133) (lf 125909316706469)) (node (node (lf 101715094462613) (lf 3506547) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447573) (lf 1531274456545656852) (lf 139104127590573)) (node (node (lf 6375858207) (lf 1753174) (lf 6375858207) (lf 6375858207)) (lf 139100906021037) (lf 53332555817037) (lf 70926889492541)) (node (lf 1026919682362613922) (lf 6778691653) (lf 140202833862815) (lf 3162391))) (node (node (node (lf 7748434236364146507923) (lf 3490133) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 7449731143) (lf 15638241449)) (node (node (lf 50031738740763) (lf 3473789) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 12617996332616565440534) (lf 140203773485231)) (node (node (lf 1297089471455674396) (lf 139650460008506) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 12819325087) (lf 105181121531399715726917660) (lf 1720445434923434046)) (node (lf 10920724719606218145800) (lf 5839118407) (lf 12987084341976450695248) (lf 3277089))) (node (node (node (lf 117110136283283) (lf 3342687) (lf 117110136283283) (lf 117110136283283)) (lf 11879702697) (lf 1513262256791076940) (lf 131407411765419)) (node (node (lf 2214830107) (lf 119856968712216) (lf 2214830107) (lf 2214830107)) (lf 11584834534455803985946) (lf 136904298930391) (lf 130857454665904)) (node (node (lf 6644129827) (lf 123159932829786) (lf 6644129827) (lf 6644129827)) (lf 12416589985) (lf 139103053717661) (lf 3162371)) (node (lf 10994736874783114616866) (lf 58829040083011) (lf 1013431976714698912) (lf 3309867)))) (node (node (node (node (lf 630829) (lf 3309887) (lf 630829) (lf 630829)) (lf 7315234859) (lf 5167996997) (lf 59930162520133)) (node (node (lf 117658348617879) (lf 3457387) (lf 117658348617879) (lf 117658348617879)) (lf 33538661834773) (lf 14430134467) (lf 15906726061)) (node (node (lf 14832607389) (lf 102266661453876) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 122610379350219) (lf 206716776947768)) (node (node (lf 10773348927599370608674) (lf 139654889193596) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 15235342531) (lf 69825364418639) (lf 3293453))) (node (node (node (lf 5570207763) (lf 3293515) (lf 5570207763) (lf 5570207763)) (lf 15906349229) (lf 15906480325) (lf 1062977070778040516)) (node (node (lf 119309428007063) (lf 3408249) (lf 119309428007063) (lf 119309428007063)) (lf 828761849185206420) (lf 121510330671253) (lf 7449960527)) (node (node (lf 14966595743) (lf 1917034) (lf 14966595743) (lf 14966595743)) (lf 16980091061) (lf 68725718605909) (lf 1711438235534327868)) (node (lf 2751782947) (lf 125907840311491) (lf 140202699612367) (lf 3408153))) (node (node (node (lf 46732801122323) (lf 3424599) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 14966989007) (lf 1925227)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 16711622825) (lf 135804250415255) (lf 16040960177)) (node (node (lf 10805813401) (lf 125358553464916) (lf 10805813401) (lf 10805813401)) (lf 140200551866543) (lf 123709890977949) (lf 140204310388927)) (node (lf 128105521225897) (lf 5839118407) (lf 12987084341976316379168) (lf 3178789))) (node (node (node (lf 117110136348821) (lf 3490145) (lf 117110136348821) (lf 117110136348821)) (lf 1450157) (lf 1728595) (lf 1071986469458493610)) (node (node (lf 2214830101) (lf 136349643374616) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 123709622493337) (lf 679987)) (node (node (lf 15235063971) (lf 138553095848026) (lf 15235063971) (lf 15235063971)) (lf 104466222547104) (lf 9298154428528259072156) (lf 3227907)) (node (lf 129204361732267) (lf 12175256455500821782594) (lf 827491) (lf 3375413))))) (node (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (lf 129204361715875) (lf 120410282221763) (lf 811075)) (node (node (lf 954862087519273109) (lf 3457381) (lf 954862087519273109) (lf 954862087519273109)) (lf 3557187603) (lf 6107619411) (lf 59930565189709)) (node (node (lf 6241624093) (lf 102265856147496) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 1117015867454570648) (lf 1859795)) (node (node (lf 8338730055520019054755) (lf 138553498501216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5570601027) (lf 53332690034719) (lf 3449251))) (node (node (node (lf 13691617436) (lf 3178821) (lf 13691617436) (lf 13691617436)) (lf 7315365933) (lf 6241755205) (lf 1603340847750594596)) (node (node (lf 31338296188951) (lf 3342701) (lf 31338296188951) (lf 31338296188951)) (lf 11363464596172608782356) (lf 1744981) (lf 139104127639725)) (node (node (lf 4228128799) (lf 125356405981236) (lf 4228128799) (lf 4228128799)) (lf 12685107381) (lf 999920078253867210) (lf 136904835801273)) (node (lf 125906229436579) (lf 5704818755) (lf 123710025195727) (lf 3260687))) (node (node (node (lf 5570256915) (lf 3342673) (lf 5570256915) (lf 5570256915)) (lf 7449485359) (lf 5436465223) (lf 7449894983)) (node (node (lf 6789122479188201341064) (lf 3539321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119913) (lf 990909030104334484) (lf 8523735087)) (node (node (lf 14966579351) (lf 117660227125306) (lf 14966579351) (lf 14966579351)) (lf 9298010295745849426076) (lf 68725987057749) (lf 16980345020)) (node (lf 11678318759) (lf 125358554259650) (lf 9371954918370892693662) (lf 3195163))) (node (node (node (lf 10182836931263069331474) (lf 3391835) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040583343) (lf 14966972615) (lf 61030076801067)) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399019) (lf 9076798002144061571222) (lf 15906709681)) (node (node (lf 1335331) (lf 119861129461846) (lf 1335331) (lf 1335331)) (lf 12819341473) (lf 139103053766813) (lf 140204243140798)) (node (lf 8560118009301034123400) (lf 5436399685) (lf 123710025113761) (lf 3309863)))) (node (node (node (node (lf 1597603) (lf 3440955) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 129206509461699) (lf 15772459235)) (node (node (lf 1252017190694215698) (lf 3408231) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12148170915) (lf 6107586579) (lf 68726792429645)) (node (node (lf 12684861595) (lf 123156577386536) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 52232909905947) (lf 17114800375)) (node (node (lf 55528894275619) (lf 138553766936676) (lf 55528894275619) (lf 55528894275619)) (lf 6644359235) (lf 69825498701903) (lf 3383707))) (node (node (node (lf 1695903) (lf 3408201) (lf 1695903) (lf 1695903)) (lf 12684992683) (lf 13758980293) (lf 128108474425509)) (node (node (lf 10330428896601853558792) (lf 3391859) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103915996995733) (lf 1531274456545771588) (lf 16980484301)) (node (node (lf 6375596059) (lf 139650057355316) (lf 6375596059) (lf 6375596059)) (lf 103916399665325) (lf 999919527894007962) (lf 136904768684216)) (node (lf 125906229502117) (lf 55531042021443) (lf 140202833862871) (lf 3195157))) (node (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 6375989323) (lf 196819158614054)) (node (node (lf 7969822190145161560200) (lf 3391869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622761) (lf 1540282755446358038) (lf 17114718415)) (node (node (lf 53328528793625) (lf 128655343566906) (lf 53328528793625) (lf 53328528793625)) (lf 1432179320012783646) (lf 68725718556749) (lf 70927023726687)) (node (lf 31338833174537) (lf 5302181955) (lf 53332690051105) (lf 3178785))) (node (node (node (lf 117108257235091) (lf 3342685) (lf 117108257235091) (lf 117108257235091)) (lf 11879702701) (lf 1712209) (lf 13355938164155175485482)) (node (node (lf 837756402579759250) (lf 102264782405656) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576050203) (lf 123709622509781) (lf 130857723297968)) (node (node (lf 2886000675) (lf 136353804124246) (lf 2886000675) (lf 2886000675)) (lf 12685090993) (lf 139103322218701) (lf 70927023841377)) (node (lf 58827831894059) (lf 180325276237832) (lf 123709622460577) (lf 3522857)))) (node (node (node (node (lf 1245321) (lf 3277117) (lf 1245321) (lf 1245321)) (lf 3288703019) (lf 1053955576194228418) (lf 15772442787)) (node (node (lf 118208171548823) (lf 3359083) (lf 118208171548823) (lf 118208171548823)) (lf 837768498751226002) (lf 14295916739) (lf 15906726117)) (node (node (lf 14832378013) (lf 138549740404776) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 12765561280206010400794) (lf 2039929)) (node (node (lf 55528894341157) (lf 139653681234026) (lf 55528894341157) (lf 55528894341157)) (lf 13624713411) (lf 52232909938719) (lf 3195149))) (node (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 14832771277) (lf 130307766132933)) (node (node (lf 119307280507029) (lf 3539315) (lf 119307280507029) (lf 119307280507029)) (lf 103915996881045) (lf 117112149942421) (lf 9298226494919463764140)) (node (node (lf 10805829787) (lf 1785946) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 68725987057755) (lf 68726792364093)) (node (lf 1026919682631049378) (lf 55531042086981) (lf 122610245099727) (lf 3227927))) (node (node (node (lf 1220629) (lf 3539285) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 7449862223) (lf 136904835899561)) (node (node (lf 50031738707987) (lf 3506557) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 122610110881991) (lf 1144045712696787118)) (node (node (lf 123705863954589) (lf 117661971955796) (lf 123705863954589) (lf 123705863954589)) (lf 17114325179) (lf 123709890978005) (lf 1720445434923302974)) (node (lf 10920724719606218129416) (lf 647239) (lf 12987084341976450695200) (lf 3293473))) (node (node (node (lf 99516339658901) (lf 3375457) (lf 99516339658901) (lf 99516339658901)) (lf 1450159) (lf 15101206735) (lf 129207851638955)) (node (node (lf 1946378261) (lf 123155503644696) (lf 1946378261) (lf 1946378261)) (lf 11584825526706189451290) (lf 123709622509721) (lf 129757943038128)) (node (node (lf 87650737709102135901454371) (lf 125358956118106) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295642878112) (lf 9298167940976811344076) (lf 3187075)) (node (lf 10994736881380318609451) (lf 58829979623499) (lf 1013431976446263456) (lf 3522861)))) (node (node (node (node (lf 147339658756124) (lf 3350935) (lf 147339658756124) (lf 147339658756124)) (lf 3288703013) (lf 6241755211) (lf 59930162520101)) (node (node (lf 117658348609682) (lf 3178861) (lf 117658348609682) (lf 117658348609682)) (lf 29140480991253) (lf 14430134419) (lf 139104127639781)) (node (node (lf 8117414157133615939732) (lf 116560312827956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 122610379350171) (lf 25233924152)) (node (lf 95119098552483) (lf 14161633475) (lf 69825364418591) (lf 3326221))) (node (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 15906611405) (lf 1062977070778040484)) (node (node (lf 88520954912905) (lf 3424633) (lf 88520954912905) (lf 88520954912905)) (lf 846776247694688404) (lf 990910679573217476) (lf 7449960495)) (node (node (lf 10671579287) (lf 2031736) (lf 10671579287) (lf 10671579287)) (lf 16980091053) (lf 51133398294557) (lf 1711436585126035516)) (node (lf 3154452519) (lf 125908377182403) (lf 140202699612319) (lf 3424537))) (node (node (node (lf 29139004497941) (lf 3473751) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 16040730831) (lf 61030211084363)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 16711622809) (lf 135804653068487) (lf 16040927441)) (node (node (lf 123705863938201) (lf 128657088397396) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866527) (lf 121510733455565) (lf 140204310257855)) (node (lf 128105521160329) (lf 118211393151171) (lf 123710025212113) (lf 3195173))) (node (node (node (lf 810733705035423890) (lf 3514795) (lf 810733705035423890) (lf 810733705035423890)) (lf 1450153) (lf 5839167571) (lf 1062978719843958954)) (node (node (lf 4093911069) (lf 138548666662936) (lf 4093911069) (lf 4093911069)) (lf 103916399648939) (lf 136903762026649) (lf 203416228479026)) (node (node (lf 11476983971) (lf 139652607492186) (lf 11476983971) (lf 11476983971)) (lf 104465954111648) (lf 9298167940976408625308) (lf 3260675)) (node (lf 102815948431523) (lf 12175328513094859710530) (lf 7181475939) (lf 3391797))))) (node (node (node (node (node (lf 141841429446674) (lf 3227961) (lf 141841429446674) (lf 141841429446674)) (lf 129205167055019) (lf 129206375243971) (lf 811043)) (node (node (lf 1237015) (lf 3506533) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 5839151171) (lf 59930565189677)) (node (node (lf 85837127663781805736280084) (lf 116559507521576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 102816351084699) (lf 1117015867454554264) (lf 1859763)) (node (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (lf 6644342851) (lf 53332690001999) (lf 3482023))) (node (node (node (lf 385055) (lf 3195205) (lf 385055) (lf 385055)) (lf 90673421238059478307651620) (lf 7315497029) (lf 1603336999258325028)) (node (node (lf 31337759301641) (lf 3285391) (lf 31337759301641) (lf 31337759301641)) (lf 11363446580124630417428) (lf 51132995625029) (lf 16980484325)) (node (node (lf 6375612447) (lf 128654940913716) (lf 6375612447) (lf 6375612447)) (lf 12685107373) (lf 999920078253867162) (lf 136905708339416)) (node (lf 99517413531813) (lf 6778560579) (lf 140202833862875) (lf 3293455))) (node (node (node (lf 10134659219) (lf 3162451) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 6376005711) (lf 7449894951)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119897) (lf 990910679573102740) (lf 17114718443)) (node (node (lf 14966841503) (lf 119859250413626) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 53332555767837) (lf 139104060407996)) (node (lf 11678310562) (lf 1026937276964839618) (lf 9371950412022486253726) (lf 3244315))) (node (node (node (lf 10182981046451145187346) (lf 3440987) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 8781505959783715651750) (lf 16040714439) (lf 13355938164705535475786)) (node (node (lf 120407194820755) (lf 92369177608216) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399003) (lf 9076770979996205891734) (lf 15906513073)) (node (node (lf 2617548835) (lf 123159664394326) (lf 2617548835) (lf 2617548835)) (lf 12819308721) (lf 123709890928845) (lf 140203706269886)) (node (lf 8560118009301034107016) (lf 180325276237892) (lf 123709890961617) (lf 3375401)))) (node (node (node (node (lf 13020446866) (lf 3506491) (lf 13020446866) (lf 13020446866)) (lf 1053944579064430763) (lf 129207314800843) (lf 15369789635)) (node (node (lf 1252047977422446610) (lf 3424615) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12148170899) (lf 102157552558725185994768402) (lf 68726792429613)) (node (node (lf 14832345243) (lf 125355600674856) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 12765570287955625001034) (lf 16712130775)) (node (node (lf 29140078370853) (lf 139653278580836) (lf 29140078370853) (lf 29140078370853)) (lf 6644392003) (lf 69825498701855) (lf 3178761))) (node (node (node (lf 1695919) (lf 3424585) (lf 1695919) (lf 1695919)) (lf 15906218155) (lf 14832738507) (lf 130307497681093)) (node (node (lf 10330428900450345598984) (lf 3424627) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 99517816152213) (lf 1531274456545771540) (lf 16980484269)) (node (node (lf 4228112407) (lf 1523770) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 1810525) (lf 2072701)) (node (lf 810742502202319010) (lf 5704884293) (lf 123710025162911) (lf 3227925))) (node (node (node (lf 12013756563) (lf 3424597) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 7449731147) (lf 196819963920422)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 12416622745) (lf 1540278906820018198) (lf 17114718383)) (node (node (lf 53328528777241) (lf 136351925076026) (lf 53328528777241) (lf 53328528777241)) (lf 1432213954964602910) (lf 68725718556701) (lf 69826438225983)) (node (lf 10920724719606218145828) (lf 5839052867) (lf 53332555735073) (lf 3211553))) (node (node (node (lf 99516339626131) (lf 3293535) (lf 99516339626131) (lf 99516339626131)) (lf 11879702701) (lf 6510223439) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 116558433779736) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051498) (lf 136903762043093) (lf 1071986469257216176)) (node (node (lf 3422871587) (lf 138552827412566) (lf 3422871587) (lf 3422871587)) (lf 12685090977) (lf 139103322218653) (lf 70927023808609)) (node (lf 58827831861283) (lf 180325276221448) (lf 1013431976714764496) (lf 3162411)))) (node (node (node (node (lf 1376393) (lf 3162431) (lf 1376393) (lf 1376393)) (lf 3020251173) (lf 1679437) (lf 1053967672365564066)) (node (node (lf 86871620378770) (lf 3391851) (lf 86871620378770) (lf 86871620378770)) (lf 1482805) (lf 14295916691) (lf 16980484331)) (node (node (lf 12684861589) (lf 139649252048936) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 12765570287405265141786) (lf 25233981561)) (node (node (lf 10773132750418941878306) (lf 138555109113976) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 15235326147) (lf 69825364451407) (lf 3244301))) (node (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 15906513101) (lf 130307766132901)) (node (node (lf 101715631349911) (lf 3252619) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163571364) (lf 121510599237829) (lf 1957999)) (node (node (lf 10805829783) (lf 1835104) (lf 10805829783) (lf 10805829783)) (lf 12685058221) (lf 53332555816989) (lf 1711438235534458972)) (node (lf 1026919682631073957) (lf 11953940565911115702338) (lf 140202699612375) (lf 3277079))) (node (node (node (lf 29138736029715) (lf 3359063) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 14027448523) (lf 16712016041)) (node (node (lf 10404224882845128286226) (lf 3539325) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 135804653084887) (lf 16040960233)) (node (node (lf 10805829785) (lf 119860995244116) (lf 10805829785) (lf 10805829785)) (lf 17114325167) (lf 123709890977997) (lf 1720444884026638398)) (node (lf 128105521160359) (lf 712775) (lf 106390194929471084095471648) (lf 3359011))) (node (node (node (lf 117108525703317) (lf 3408225) (lf 117108525703317) (lf 117108525703317)) (lf 11879686313) (lf 15101206733) (lf 1071986469458690250)) (node (node (lf 4093878299) (lf 125354526933016) (lf 4093878299) (lf 4093878299)) (lf 11584834533905444192282) (lf 136903762043033) (lf 811091)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 104466222612656) (lf 8265136760400524181660) (lf 3195139)) (node (lf 96218878664867) (lf 58829979639883) (lf 1013430876934635680) (lf 3178801)))) (node (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 7315497035) (lf 55531981545509)) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (lf 33538930286629) (lf 14698569923) (lf 130307900350669)) (node (node (lf 1302559) (lf 117659824472116) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 121510733373595) (lf 206716776947768)) (node (lf 99517145063587) (lf 15235375299) (lf 105784551419033653416149022) (lf 3162383))) (node (node (node (lf 3422740499) (lf 3178833) (lf 3422740499) (lf 3422740499)) (lf 1433647) (lf 8707854109071898132676) (lf 1044961022799544484)) (node (node (lf 101715631349909) (lf 3449251) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163456660) (lf 8117540287063797563540) (lf 69826438324303)) (node (node (lf 12819095707) (lf 2064508) (lf 12819095707) (lf 12819095707)) (lf 16980091037) (lf 68725718605901) (lf 139104127525053)) (node (lf 1324083581899038754) (lf 125908377247941) (lf 140202699579599) (lf 3490073))) (node (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 13893198023) (lf 59930565173323)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 135804653068439) (lf 16040927409)) (node (node (lf 15100813469) (lf 136353669906516) (lf 15100813469) (lf 15100813469)) (lf 1144019321196232862) (lf 139103053766869) (lf 140203773386943)) (node (lf 6789194545579406164104) (lf 13826056386) (lf 123710025212065) (lf 3227941))) (node (node (node (lf 954848893111279762) (lf 3375461) (lf 954848893111279762) (lf 954848893111279762)) (lf 1466419) (lf 6107603027) (lf 1071985919098699946)) (node (node (lf 6241394717) (lf 139648178307096) (lf 6241394717) (lf 6241394717)) (lf 103916399648923) (lf 136904298930329) (lf 2023651)) (node (node (lf 12013854883) (lf 125359358771296) (lf 12013854883) (lf 12013854883)) (lf 103366442483872) (lf 1826911) (lf 3326211)) (node (lf 129204227498147) (lf 12175328519692063703115) (lf 6778806339) (lf 3424565))))) (node (node (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 129207314784459) (lf 7181459523)) (node (node (lf 47830433718291) (lf 3539301) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 5839151123) (lf 68726792478797)) (node (node (lf 10805813403) (lf 117659019165736) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 1794139) (lf 1728691)) (node (node (lf 29139809902627) (lf 128658162139236) (lf 29139809902627) (lf 29139809902627)) (lf 5033746499) (lf 69825498701911) (lf 3514795))) (node (node (node (lf 148439304618014) (lf 3293509) (lf 148439304618014) (lf 148439304618014)) (lf 11879686315) (lf 7315628109) (lf 1603340847750348836)) (node (node (lf 10330320810210796666888) (lf 3482023) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363464594523139899412) (lf 51132995624981) (lf 15906676941)) (node (node (lf 2080595991) (lf 136351522422836) (lf 2080595991) (lf 2080595991)) (lf 12685107357) (lf 999920078253801626) (lf 136905708339384)) (node (lf 125905692598437) (lf 46734412128323) (lf 123710025195679) (lf 3326223))) (node (node (node (lf 10403094675) (lf 3277139) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 7449747535) (lf 196819964149830)) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279021593) (lf 1761367) (lf 16040943823)) (node (node (lf 8191210140627843104918) (lf 123157785346106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 68725987057741) (lf 139104060407996)) (node (lf 1384489) (lf 125358554316997) (lf 1843297) (lf 3277083))) (node (node (node (lf 10182981059645553156114) (lf 3490139) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 26941189365801) (lf 16040845519) (lf 13355938164705535475754)) (node (node (lf 120409073901723) (lf 98966247473176) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487963) (lf 9076798002144061472918) (lf 15638077617)) (node (node (lf 2885984291) (lf 125358687682646) (lf 2885984291) (lf 2885984291)) (lf 12819308705) (lf 139103322218709) (lf 1148553160883421374)) (node (lf 1400875) (lf 1477224662940811272) (lf 123709890961569) (lf 3408169)))) (node (node (node (node (lf 2751668233) (lf 3522875) (lf 2751668233) (lf 2751668233)) (lf 1053944579064422562) (lf 129207314768067) (lf 15369789603)) (node (node (lf 87421443301523) (lf 3457383) (lf 87421443301523) (lf 87421443301523)) (lf 12550824099) (lf 14430150867) (lf 13429720636300764741676)) (node (node (lf 10805813397) (lf 128654135607336) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 12765570287955625000986) (lf 17114783959)) (node (node (lf 55528357437477) (lf 136355146301546) (lf 55528357437477) (lf 55528357437477)) (lf 97322144410151951708749891) (lf 52232909938767) (lf 3211529))) (node (node (node (lf 13825851550) (lf 3457353) (lf 13825851550) (lf 13825851550)) (lf 11879686309) (lf 15906480331) (lf 130307497681061)) (node (node (lf 10330428900450345582600) (lf 3473779) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916265447589) (lf 1531270608053633044) (lf 139104127590605)) (node (node (lf 6375596055) (lf 1736788) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 53332555817045) (lf 70926889492573)) (node (lf 1026915284316102818) (lf 6778626117) (lf 140202833862863) (lf 3277077))) (node (node (node (lf 14161240211) (lf 3473749) (lf 14161240211) (lf 14161240211)) (lf 7449600047) (lf 6375989319) (lf 16712016101)) (node (node (lf 50031738724379) (lf 3441021) (lf 50031738724379) (lf 50031738724379)) (lf 16711622837) (lf 1540282755446259734) (lf 140203773485263)) (node (node (lf 1297054836638056472) (lf 138550948364346) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 12819325103) (lf 105180088500219139439820828) (lf 1720445434923434078)) (node (lf 10920724715757726105608) (lf 581699) (lf 70925010214945) (lf 3244321))) (node (node (node (lf 117108525670547) (lf 3318163) (lf 117108525670547) (lf 117108525670547)) (lf 11879702697) (lf 6510223437) (lf 130307900137643)) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 119311441764505) (lf 130857723101360)) (node (node (lf 3422904355) (lf 139652339056726) (lf 3422904355) (lf 3422904355)) (lf 12685025441) (lf 139103053717709) (lf 70926889590881)) (node (lf 10994520702001000833058) (lf 1663051) (lf 1013431976714764448) (lf 3195179)))) (node (node (node (node (lf 630813) (lf 3277119) (lf 630813) (lf 630813)) (lf 4094009387) (lf 5436448843) (lf 1876069)) (node (node (lf 117657945956498) (lf 3441003) (lf 117657945956498) (lf 117657945956498)) (lf 33538661834789) (lf 14698602707) (lf 15906726093)) (node (node (lf 14832345237) (lf 1474612) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 122610379350227) (lf 206716776947768)) (node (node (lf 10773348923201055662114) (lf 139654620758136) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 13624729795) (lf 69825364451359) (lf 3260685))) (node (node (node (lf 3422724115) (lf 3244363) (lf 3422724115) (lf 3422724115)) (lf 15906218149) (lf 14832738501) (lf 128108474179749)) (node (node (lf 119307817394327) (lf 3375481) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163571348) (lf 119311307415701) (lf 8523735147)) (node (node (lf 12819112095) (lf 1867876) (lf 12819112095) (lf 12819112095)) (lf 12685058205) (lf 51133398294605) (lf 1711438235534458940)) (node (lf 1368103) (lf 117111747289283) (lf 122610245099679) (lf 3375385))) (node (node (node (lf 46730922074131) (lf 3408215) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 14027448519) (lf 136355080077480)) (node (node (lf 10404368998033204142098) (lf 3359103) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416524441) (lf 122610110881943) (lf 16040960209)) (node (node (lf 15100813471) (lf 123159530176596) (lf 15100813471) (lf 15100813471)) (lf 17114325151) (lf 139103322218715) (lf 140204310388959)) (node (lf 128105521160357) (lf 5839052867) (lf 12987084341976450596896) (lf 3457315))) (node (node (node (lf 117110136316053) (lf 3440993) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 123159329751244) (lf 1071986469458690218)) (node (node (lf 6241361947) (lf 128653061865496) (lf 6241361947) (lf 6241361947)) (lf 105016045559979) (lf 136904298930389) (lf 811059)) (node (node (lf 11476967587) (lf 136354072559706) (lf 11476967587) (lf 11476967587)) (lf 104466222612640) (lf 9298167940976811344028) (lf 3219847)) (node (lf 102816082665643) (lf 58829979607107) (lf 1859683) (lf 3211569)))) (node (node (node (node (lf 1679517) (lf 3391811) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 5436448837) (lf 59930162274341)) (node (node (lf 18143619768341) (lf 3244397) (lf 18143619768341) (lf 18143619768341)) (lf 33538661720085) (lf 14698569875) (lf 130307900350637)) (node (node (lf 2214846491) (lf 119858847760436) (lf 2214846491) (lf 2214846491)) (lf 68723570810909) (lf 122610245001371) (lf 136905775456473)) (node (lf 125905424130211) (lf 8338874188302428700867) (lf 105785658228184424664121374) (lf 3211535))) (node (node (node (lf 5570224147) (lf 3211601) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 1695823) (lf 1062975421309026468)) (node (node (lf 119307817394325) (lf 3473785) (lf 119307817394325) (lf 119307817394325)) (lf 1515577) (lf 990910679573217428) (lf 69826438324271)) (node (node (lf 14966579355) (lf 2080894) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 68725718605853) (lf 16980476124)) (node (lf 96218610196643) (lf 116561924366530) (lf 140202699579551) (lf 3522841))) (node (node (node (lf 46732801155093) (lf 3539287) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 14966972619) (lf 59930565173291)) (node (node (lf 120407060603027) (lf 3473791) (lf 120407060603027) (lf 120407060603027)) (lf 1116994424494424216) (lf 9076798002144061571270) (lf 16040730801)) (node (node (lf 15100813465) (lf 138552693194836) (lf 15100813465) (lf 15100813465)) (lf 12819341497) (lf 121510733455517) (lf 140204243271902)) (node (lf 8560118009301034123428) (lf 14362927298) (lf 123710025179345) (lf 3309861))) (node (node (node (lf 954862087250813074) (lf 3391845) (lf 954862087250813074) (lf 954862087250813074)) (lf 3959857203) (lf 5704933443) (lf 1941613)) (node (node (lf 4093878293) (lf 98967321215016) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 1008925627905638552) (lf 2023635)) (node (node (lf 15235080355) (lf 128657893703776) (lf 15235080355) (lf 15235080355)) (lf 4765294659) (lf 53332690034775) (lf 3350935)) (node (lf 129205167038635) (lf 120410416455883) (lf 6778806307) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa923c0c78111552dd646e888d917a22325b9c1910542291c5024b7180be2ca438d4b6f800e002430a4b6d90ae233445549c188f60f541d884c9138212aa4eacb59109727544254adb95b62d625b5c2c70e352da656c88b68f0f21743c3871a96cf1ad43764b658a5a17c25b1c47b09552d8635a864696bf1ad43af46a38d4621f25aec6b50ddd2d6e169872696b311ec256479180360fe4419879096af2bc43114b5593ae188a4cec6fb133a1c6a5a9c5570e852d462fd8622969f104c2954a3b8e1e28ea5a6c8b90e352d2e35b86469693161c3a7499f933e22025a3c6b70c912d161d7862096870e941e683e896831a0439b4b3f88fe12044d64b3d8bf61a0c1d986208eeb231c3ba49b7936e009a59dc66b0cce10741fc4b3980b60a8a543c05f150d2cde3c8801a966b0afc38d4b338afa17c2598c2c50e3126864d088ba965f11ec596c05f09591dce1d886208ee31dcc3b84b2b87aa1322594c8c110a212b23c1c8cf0f062c9e45d8718964b017c1514b2387622c863108b1f910612aa541c49715052c760f481ed0a1e143406780d307ee0fcc4d64833918a20ca58dc39308560f1258cc4910a4929f658b8a570d5629f258bc7430e8215c455c4b15854a0a9c15f831106f92aee23a8aba94af0cf452b4b13886a10c431c4b0f961e15ac357873e961f29fc5874b1182ba15b42f74b0f8e7e1d042b68a56961b277c2084b0b8ebe1d8c1ab89ec961310ec011856d0d652c1e21b83be960b25f42788966960710dc1e24aff95f61abc3588afe96032bec35686ab15ff26fc0118afd867a1d0a57dc73f0e820cec4df4af985822bde00780ae94e304d40a08378937f158c4df47fb88c2115437847e78fce1fea51bc4ef14e127564ea871a8fd316a42f64785839e1fa43c28a3695eb057c53249ab822610ec4d54af384f60dd2578c9d70e292bbe46e8a950e2920be453882e94c7298c3fd4a5594aa1c62576c67f0c712bae52688b88f0f1e1c4604ae9846a008a573c2d50e4d2b9652684b095c71cd4570ca3f11912b7e36289e28fcf23343f34add943e132242cc8bd10b12b6e4e084c895b3236442a4ad7940e21f240bc02706961e8c452881695ab1ab419f874095a70f543234aa58c161c22222c44515492b461658a78959f0b2c5324acd85120c8c15a4a7b859629ea3d3c8710eff009c3bf87a695970c5c1774ac98e0a19da54fc497153d2b1e37c84ae958b17341f64ac387220f72560c6c10e9d2afe35380228fd70ce43a147898f121faa55eca5314092aee35386f295731aac4d54ab7933e1ff255ac5f90c8d2ace2fc864a9563161c3a94aaf90fe1f9a556caa10f712aae12f802e955316ac3b14aa78bae2a96223874e95470b3c3944aa1919a1fea54fc5a109c52a7651f8750953720ac43fc8cd10fd2a6646087bd90f61ef254bc70d13e9287650e89e8952b1e0c45d47c1918a1f02549c75308a61d42548c02701ae1e7c3e1c8c70f85235e26484510e9d1e2e3c588d70ea52a3e36584730ddd2a362d789d89517193c3924a89877a008a543c47b095d2a163c287e8950716cc206852a95030edc25d4a7f8d62008a53ec56f0e7d29ee13d837294f309ec1bd4a778e7229d645c8a73919a232a538c48f09c929be16c8655149529b61a989a68f031e044454a6b8eda16043a94a698b6e13a2533c32f0e81299613d837c94bf124452f4a638f02298645c871894bf154c29248038f12200a52ec4f10e49296e16c872694b31b340174a578676008a52ac8b9119a1fec15248518f0e2142529c4af1107220c453884e94a30a94527c85110f62002526c8cd1095292e386872694930a943128a47939e1ffa522c4f114871c343924a41916e28fe46c88d6947b281c45b4a3b8b6a13a251cc5330e7128de45f871c946b0f4c3234a338bf21892518c82f114e22fa517c8d70f1628b645b87188fc322d43f04a2b8c9e1c9a514c2ed100f1e2c4034a278d4a1d02512c8c107d220c63c3883094471a6c3a04a2187b213242298646943f216450ec8bd11b9286e16787269433180437d4a178906163c1ec84c8942b14b42864a138f1622dc38d4a1193aa1fea507c0270f3a1dcc3fa8268941b0ce43a04a0b84fe0c5c1504a098ed21c5a503c8d9111128161d88624940717e43114a018e1613f439449ff877a12dc4fec2bb13f70cdc4fcc335004527de23e86fa93bf10b44ef49f5891e13b427149f39066231441149f18c7a18ec21c86a9004527be31e863b08720efa4f6c46513c927ae103867c93d31da43a849e78bf61a04332489391b2224a4f2c263005d278e385875e93c310bc116802293bf10bc39f49dd8e0e0bf429249db86b60d6401749d98d961d7a4ebc87f13ab233445c49d3914e223a4d2c9a5000927460748524939f1e1444149cd876212aa4e0c9c110a9272e21d867493930c243808760938f16ec4e2c5b9005d270e37e867493831e2c42449bf8ac2008a4dec3330d4126ee33b867d047210bc01149b98d8a19da4dbc79f136b006c3bbc7770f251dc63b8800493671844207867a93631844309800c935f01844d6c00500361dc4462879093571ab401146a38f160f5444486468d431a8c3508022935310342dc8522934f0a241918308934b009c3ba88c70f3d268e3cf802693431cd44cfc783119d267645488d9116d266e1ca83930ce9) (ReplayFast.packedGroup 6 0x18045a34c85990a32264c986811319321e09f80ea990b264c640898c990717e43408620990317ec3104c7f8052170a63ec61305161c22605c4930c221c225a4c14301352366145870902f20ad2466c2b7057a0a2c0d748c792fa14cc4b948c5926e22b448b48bd8982045c25d48b5851a125438448a98ab622a2459c2270ced229e003828d114d22c600f80ea915f18fc436c17710d922b60c88a0a915314642af886f0045229e03888a585720adc11a81ae913b124420784070a320f0425d487b881e0e7a437c675045a19f2436c2290359219e4cd860b077a104433a4863831e280a40dc76b1691006e40d801a800b206c002402790de009a420c86f108120e643788388fa721bc3e9486190de21b23cbc8a50f2d1df6452877c8ef722943bd4779916a1de2402c8b510091f7645a87dc8f6722d43d947ad916a1eb242ec8c7113920d646388348fdf231c3f747db918e1f6a3d5c8c70f551e9646287a4902b231440a47ed918a1fb23d8c8c50f611f5e45e87d6908f2334605438f919a0e3a422c8cd10c5202646688088fab23643ea479b91b21e6a40ec8d910c1089640e8224901f207440747bf903a1efa3d1c87b0f45041643d8104904321ec433481f90f621720b9c8a702e51bee45986fa8fe722c437d47d7915a1bea3eac8a90df51f2645786fa891b211c24647a5908a12321c7c81f071d1e8e410838e844b1fcc11241738fae05ca3cdc7d502e504163e48104804f1e9401347978f46009a00dc79b00351e563ca801a8efb1e5c00d40058efa00123bdc77b00091de63bc800493d7184c4f549f78bf627da5ebc5f917ad013e026804e96e30b145b84b4f893e2d3a608c5f91821296e3298a5a93eb1c344fa4c2b859e2b325ecc2cb18552c9e2158bd8943b28745934c7b881a148a63cc01303c607940ba81c4943317c42f6815f0a0122ae46688ab143131de34a874098eb0ca4639c9ab06f931c6206867498df05641be4c6d88ce11643784c6b8dd6116c3794899914e2262465c8cb0e3131a65178b4898a319bc29447fd917a1ff244ac8cd11291e7e08383768f27315435e80270f3e231c3c98c510d121a1c00d4c6783ee0992465c8cb1171319609f830898c7120c4a94c6188ea17c262fc055015126ae3a089ab0e85317634b86990045316e0ff83068f3b1e740134c59845a082a554c70f15512e1e1ea8b8698af1ad42be876486ff0fac1f6837f076931562a48c53863e1ce2628c7370e6a0c7c18e85470035313e2c68752989b016c18f82a2989704041514799803621bc3cc4c4989061322623c6f50c4131162998954988717ac3794c418dd610d43784c3f8e161c9a61ec13906f530ee5398856987305741bc4c378bf225623bac7750009209e43788268eef006c3bb87f695932b241834825918e209261ac3290e8102060238109010130ce0be817b060d30c6382860b0c1e082c1834c2f8a661cd2465c8cd11961cda616c229060d138637f84e0985706a45664c2986460dda613c133020e0582612c15701ce051a611c40b073d2e06241895493770c3c183810b13752afe3548abe809f013c5c04c21892215743a18b19183f148c11c8c1d8216277c01149f5828205144fa4c1b87aa1c545b484ce9793233c43b854917921ce260cc25d0415305e2b8856f004530562b5856d0045304e2c285d708861322608c717147a192a607c2b9056a045403e4c0d886a11da591c5f916452d6e32a8b5a964311f45904c0b91561bea604c19f0c752a6e54d83e897d71b145f54c0797be301636683590ec1300e5ff8c0197fa1d8c4ec8bf097ff1b341aa876097fb16fc2de802e97f725044a28bf988fa27325f9cbeb0d9a1b2c5f985bf005d2fde0c883b1179d2fd6327864097e71c3436586cd0ec62fc61ab802e97df195452d4bed892e14925f5c70d174a1d842de85bf17c52fa613f892c97cf123c27684be93ef0ec44fb8621139e22ba5f2c4330e7d2f8e1aa802e97c310cc3774bdf805e276c2df8762948f06445238b7e97bb1c2c387896a87371494293839b08252f6e0858528955f2abc0e7478187aa1bec3c086468f3b23143ce4a47948e0a825ecc39308252f5e3238ad70c412f5608a8ab896db1bec5b684c897a7009c04587a3114a1ed25e8c27f05412f3e25588830c492f36385872497971a0439a484d917a2132440c8bd11011eee45e87ba911f223c46f4b7d8bf22df2416c8bd10591e0e3c18734979303ec2e948bb917622f446e87508ce719cc1874bc7809a03aa5e2c6b50ced2f0e4e9885a9427191c444ca1311112f06520874e977f0a4c3844bbd96ea1d3a5ddc6b50ea12ee61448aa48c5718ac3844bb789062caa5dac71517672bac2554bb18e1e137a5d7c28d0e112eb62c0876d17572bbc3a74ba9891e137a5d3c3a109552e96387875e8943001c00584a08f431e8401349a193421c525d1c3d509992e8653a871490ab22dc46c885516552e7e1ea8b9d8992216c447c8a7111e191a5cdc0270f4622943e8814e90f321ec43c4b4f801203a45a74b9986221ce25cbc3170e712e563ab867497271cd435a867f0ddd2e461448308971f01dc0654b8d95c21ce25c5cae10e9d2e265398874970f18043234b85868a1d825b0c3c916c12e0e03882ba97032dbc3844b7f8322280a5bec1910c492dee35b874e96f319fc3104b7780be)) (q (ReplayFast.packedGroup 6 0x2cb2002c8e110f2236c42288dd109a09fc1708d0712ba25dc23e852f0b021f5c596850f0a1a17dc06780d301a20fbc0028989044a263c686869b0e821cfc33d8119045609742ba8209086e05dc31f4225871a236c42288e3163a18241f983f50cba1dd43b88b3713460c4c0c68267044900161c685fb0bfe1dd400287cd1076053c2ea841708820fea683c8dd1a0e16044aa8d1f12e6193c38687fd0f76213413f87250e4e13d415f88f100be0a941518af9030e063418a85cb165a12c46958d19875a2cda683cd1912aa347c4b98d2d1a0e25d2696c70d11c221e446e87fd04fe2a2c27a88f10582017c15282a3030e063418a8d29166e33f4695c47f09021dc2694c54119e5347e38688dd109a347c37a85fb12ea33342968b2d1a4f23c4690c4f519a5347e0c888dd1102281268cc70d11ba213468c8d1f1a4211f42978b2d1a4a13d447b8d0711e934963948d2385b623a2690c95912b6341e3278d069a3f09fc497847d19f9346638688dd109a346415f82c10e5213d44768d1d88fa14bc4e64d19832223743fe8bd1062217e446e88811a32188a68dc48b0ef1346633f87409a2f1a4400d88a29a2b32f44c34a4389da290a689c581126505ce38c88b902e622fa688c489108d07b60a785d882e7274c13f8601108e122c2448d0f0c921aec3d0877903da061c0b94d0f837606e44d2482382961e744114d0b89de12ea5e0cbc10e2d342653e893c8a6314c46794cf78e2a24ea679c46f0ba1338e31e8639046e06b266fcb1308ed332e189818d0541190e4198b368a6b14d4679893d195634243218997130a24544b7896112f6338c49546439a1232ac321895312d6241c4b1891d12ca11f429782c30e3222e445b88c1149a211451f8879095a143c3a9805f01a2332a321ccab1a12190c4908927123e33dc5d689250d6a3432321c27f1a16120c66f86431301342e4aa897708f6190e38a88b9116e211c56c8a3f0992190c3a74cdf84fe120c66f87530e9e0d241a386b519fa34346858d0f131d337e24188dd11c2213442c8a9510f2132438a895d0a5e337a687c7150a5e23045b8887901e13436305869b0cea1cfc682c74113be3412684ccab1a1225bc4b0892b08f609fc3278d071326180467c4d099262193c68489169a1725544ad848319f934266838cab1a1209fc4aa897508f633f2684c27f1a0e32ac2418cfd1271341e305869b0e7e1d0431c84371a0b04642ba4d038dd211ac1f24cfb80be14bc2564cf38a6a33cc49e893f19f6245a680c64f0c7533fe16d872a99f732ac4988cfb126533f630086b7108e236c3a74cfb99f617dc241864f0d4a18e41d083d50992216c40f882f11c20f943a7846b0d6a1ba267dc48304fe33e61ea8b6c99e732ac53e8979125226544b689131332120c13f82c30e3222e445b8847147e33ca67bc6b7175933d624983bb073d33ce161874f0dea1c6445b8ad90c861322678c483126514d629a8936928b18044c3453585c214d44a24cef8c46268c34189b499db0d24675c347136d33a616187188a6b32ac498853512651dde3bb82688a6b24d429a891699cf034c4d645358a6a29f448945358a6a09fc24185f9108e236c672c753127d336e27d8cd28a6b064413f84830946336c3ea87f3108e2db443987f9103e208446d84cb0a6a24fa65fc7ad0f2914d609683470e9e11443cb879d0f5e1f4429a850f0ba6033c65f453584fe14d42988b3706260a9c5e880330582019266dc93d0bf632f449c4cbf85ca053c1608bd0997b33342b8856f0d4232ee52b8740928b32ec4a4894512312fee5f48846928b17e45f48941128a11f44a3852f0faa21245fd4cbb997e32ec65e897d12ce15fc4b94cbd997a09fc672896312ca11f466d4ce5926a15fc4994ce3858611ec2978719117222dc4608a4d15b221e4670c4c919bf33742e84cd7921225dc0c882c30e32331445c4cbf99ae25644be892312ce25cc297827f08f6337c5268845108e12b4255850d071a016420c8ce109922b6443985d1088232fa670c52f095610642568059071a112465f4cdf88f609fc297885710ea13242e88cdf0faa212466e4cdf8a5e1744221838b19ba212440e850f0a1a034c20b8cbf8c0a180465f4cdd87c612aa66bc92f19ae258c48e896508fa09fc66dc52f139a212466cc5f90fa9335e4998935122e14bc23d827f0bf21fcc428847b1399335613f884699a70b6c3944cd18e161d8a659ccb301a9333e3428862999b1cfc3a1833d0d41332e1a380f09993211c46d4cc7829e1df43e84cc584fe29345508847054a2f442fe85ff00c201641898771166e330e2a08cc1876612aa65fc3fb106f1de441b4cbd9242247c2bf891c9977255c4aa857f12a532e62fc8846996f23cc07888f0996b1f2c0a740f188fa14bc2e885d3088a1e5c3e8814f01e203e428784ad109a2192659c7c3134532c646e8a95195f1c64656c9010586245a655ccab195a25c42c88964995b16042c38962995726144b7857f12f532a60fc8678994f13041c884e4994b26042998976994700341cc84e49943081c4dd4c9f80f20cdc15b4c9d92020b1c4744c9b8dfe12e41c98528993324e43408936992f0b1c00781d2992b04e40b04c93957e008c1de863e992309741308182991f081c62e8676991b317433a4c8b805a117c33e886f041102660a18098968f) (q (ReplayFast.packedGroup 6 0x151c62a8347069209fc18b8bd114a234640c389b50f320bcc4d187f10b1607c43c9874e9a9f2f445288187135900ee243803b099535361dd84ba9a3309fc52882a30efa00d4246c7c701ad000e000800309190e1646e88770f9a0e144d14ce194c62c7266ec8dd10ee1f1c3e087970f96162c1c2c445029e175a1a6c50704fe001418b8ce1130a24542a18b97119e2324469884d10b2201c43c8d1905860b044cb88fd04ce25bc23d8b6316b234fc3eb838500c20d3417782ed02e21de43e280d70b12047c2e9434d869a04c4609c1230ba50d365ac80611a7e11ec13f834d048e0bcc06b87c50f821ecc3e5808b029e133466e85d8869b0d3440c87d3004e053c6094d198a862e5c4678a950ffa213413f83170e322f446758a51054622b44cb818700b2017c4c688fd1a4a25bc23d8b630fae0e143b88d1899c300146708d4d1269352e13f83170f2e1e743e38d4b172e1cdc2a5854d166e28a6528821914521fe26a5c27f119e23243fe88071a960bba6a6c543172e232451f87530b1616343a8831704fe201c176824905de233c3fe884d0a0e34fc3cb89a30f8e035c03082a7095a059c6904d4b84fe33ac151805901ad34fe2408059095933860028d3f19c224d26a4c9d30f91351e2fc8b7291af166446b4d4588a2132256ec59915ba2b02670c901074e0b042a18b9711d2234c43c88cf10b221346a1858708f633826a1c267126134fe48083470692141c69f898105861c646a0c2c304fe0c5c45c88b714e62a844048b970e6e2c745e88ceb0546109c0c38059094e2cdc3ca87790faa1f043f6860701ae07c41794d3f874e34f6161893a9a77174c3a785d10292111c1bb837b0f3a08c43e5834301de053a1d3c543172e234c43c88c9147e233c3fe884d068e0d2413f831717a233ac52882a3030e01641d38d278b16349a1d3c79d074e268a69cc7430e821ac44df4d378bf22812665c79d1346332c69b8d21071934de02e8057074f2cdc1d387749a671adc4bf4d2188fe12043ba408d80760232562c8010f7a21443ff882f139e017c00783b11a662b1457c4afb9a421a8457d4d3588f625ba699c3b109561bd45024d31848609340e64d2f870a211a1d3c47f074e12aa696c4ab0bee0e8431f4d27888a17421f1c3e30bad34862b18afc9a3f125c2c1426785b61c341334d0d937e1cfa683c61303fa19da677c47b099533ae13f831500c20a8a66bc13906f1331615180f305dd3086333841d0cd51f0e3e187ef03e20bcc01a80d6983f182c34f863e97b7003c1f646838bf61a0c3334b298bf61afc6774a918322298c5e8484f8322189a002c005160224f22eac2491521160e3a1873f183e149229ac6a10e8111062ae87430e7e08e42488c2108821a6c35780230216045429484c308df117c59344418aba1d0c39f82390922308422081150046277c2948047190d110611c84910aba130c21c83c100460e4c5ed4005800a245a1c6cb290e3107b623e8719117222dc5268845147e12ac287850d0ea61d3c0688419089a33aa078c5371981001649a827f1a1214d40028915133225844bd847d0a5e03c44cb82c30e3222e44608a4d154221144238879165a12b42558b1d0bee018402c8385071a160c220898d08de2f441888a23132618243bd87710fa207b459b446f87420614352863e88830644662438d870a14342e8841908822cdc41987710c120fea078c9610a5e11f448a827f0e1a03c44c68d2511fa0b0402f8225165a0e340c2884910a615f43ea87bf0bee003c05580850c9e18f44f78499072213a21c6c52f08fa09fc1128b2d030e06344248a4d103a1f5443a850f0a1a174406780d3071a105c4d640f18e1a09fc0c885d51a4223f2002cd090a6a240400282c301e216042c6858b12aa25e442789730e3222e445b88c1149a2a8451f88791a0e268c3d0879d0f9611bc58e8ccb165a12ac2568061136a07b620f81ec999715142a089b4963b0b0c528c27f199511be4aa82c304fe11fc2408779030e0a945e8806100be129c189814f136a11bc2ec40f192020b0c4978719116e230451f88790e9e03c4427897312f21ad468686b712e9213e161871911722a8443f871304fe064466b87b9854a12a637a84a90c4903c63a98347069229440784005800a24f2133c4f50e51001613f800504ce16042c6858b12aa25dc3dc89731a0e268c3d0879d0f66349447882c100be347c58e85d5165a06344278853105e200c1518315166e003c1d6846f07d92c7602f82c10b9615142a08b370626063458e82a89a3f163423f84811a3d349638684f51515347e3ba818704fe131c160805f054a20043de800f011a02aa683c3470ea21ad435f8d0d12e929260c3818d167d1ee6386858104fe064452487b90baa349a3dcca490e1a16042e58d2703220b0402f8cc50f722be2524c70d0b0209fc5248d2703220b0402f82a51002214465bc3b10961292637a81910e1a172c25384a5196e23c427a8729057e292265bc19105820a9458ec8010cc31ef457c4267926624ec3a786b50ea60d1c1a4827f0e1a24bc23e852f04ce294469284f511ea32dc686887710ea23dc3eb88450cc21432528c52f08fa09fc160805f165a2124429881d1006143c17282a284cf1c340c8826709ea175465b88770762213425545d585820892133c729057e348c112c05f14a2) (ReplayFast.packedGroup 6 0x18e2679c63f19c321b433d4cdd931e17ec4c44cc7952a33a2662c6130e1132fe287841b0a2932d600783e896531af45944c5f827e14a22e5c00f0b950e2e0438775090a211c1c584c898970424023807a988b09fc6224b2983222ca2622c31518952ce60c382a4955b09fc18a8b3894530b0c38c8a1119d5238e1618ce08f770c6439b821905d917561a483471345172e222845107d50e9e3468862800b001448b40f98ea60d1c1a487390e6a17446938319084226da01dc42908ed001649f89010076001407c8935155a24ca07cc93501f20b0416182bf007600141d38c5f126614cc5cb88d310f2232451f834706920d1439682e11a750e9e1a38349068a0b843968249172e23244698a3f10f224cc2c08d3a8493150c62240f9920203e449a411f919e2a5450440f98076001407c87bb155a172c38c8977023e1fe44018a3f11aa238c3a9411f955a1eec12484a3115a25cc1d388f10baa1d4c46d8a73023d0e9e55683a7119228fc5588d2512c50e9e55684a3023d03e607c880311aa2e5c299893281f30d1c1a4827f062e2f4452882a3030e24cc2998581172e2324469881d147e21e407c8a2900aa0e9a07ccb9711a621e44648a3f1a4e174c3ce80f91969326e24784c0874f160469385d1134626d43ba841709121432124c27f062e0e9c55689550a862e5c4648807147e0bb43a88753152609242c68d4a955b14cc2c08b9715c21d4a1d3c3a7125d00ee01d893e90d311b41e883ea8fcf04a468c403b807624d20c6c27f062e2e5c39b8427031a153c07e8101189a2ab4057454f8a9e1df4434418d831a294410e87e703a50d3653182a2824f109c2a7886b00362944046c8031186282201dc34d000a0234480827f062e24bc09382bf05860b0462f875311ba236c3fe885910120bbc1768a7303ce0334248850704fe0c5c5cb8c550e6e14b42a38219127600ec39484bf09761bf4380870d193623a4029806b163214a4153800d08be06142e181830052070a01dc03b154d317e2c3893b154e2036394870d1261049e3dd8126823f047c3ddc27f062e317a093c50704fe0c5c09388cf11921ff44038a3f05460bbc3a980350b1a035c3e287ad0baa0192093c507023f09fc18b8b970e6e151c40688e30ea6237446d87bb0ffa202415182ef0efa00d468c87af024e047c032800f015900ee59b877d0f2a1f043d7803b00ca035c1538127030e133c26583890ef1317e62a88cf11921ff44038cc49453315455b8c4c8bab162c2c6827f062e238c46788c90ffa201c51f82a305de0bb43a880550ba9238e2c5858d04fe0c5c5cb87370a8e20344da879913462284471875111ba236c3fe88091a320bba471c27f062e1afc12482ed0d1e202c3fe88ac901b09fc51447c3997e01922e5c27f062e22e445b8a731542202451f8b9718aa0bbc3a985470b1a3462046c08d12010fc646988790ba507262a38cf28117133c264803f011502361a68005011a0fc4497849105820afc1a38349068a09fc18b872d05c223a427d8cdb1a861cac37e85870392233c46488d30ffa28fc43c8ac11a76268c29685470a9226d425f818d00a60a9a0e4c587058223a427d8491068e0d2413f8317172e315439b852d0a8e19fc25d84bf00a6172c3a788dd0ffa2234153818d039226d432683d91345172e35a8793127219d44cd864f080e0f021f8c005069a34f404643e780a612fa1e5c46d0bad02361e58507011a172c18b827f0ffa0a8c02a8c4d17a2061c52883470692203446888c911a622644038a3f10f20fc43a787c31a322cdc17987ed07ce1e723e1c74f068e0d2413f83170a8e349c4d186b70f850fc61a3834904fe0c5c2c5874d0f42268c3bc89b50f860fc434386070cc9203618b827f0ffa0a8c02a8c4d00a622b45288bd1068e0d245cb87370a8e346459b87991a9e1e74450858b101a0bcc40788e30e9e1e4c347480d8ffa31342a38b370fda14b40c383850fae12144978be71261172e3fe831704fe0a8c28385cb11a621e4406854901f2174c2c38d4311d12a9e27684fb11dd20362e588d310f2232451f88070ffa29441a38349101a162c69384450a8e331c2eb480d862e1ff45e8818704fe0a8c528879713461ebc3e18065007218043eb45cb862e1ff45e8818704fe0a8c528834706922e5c62a87370a8e346459b89b50efa1fb43e687af029e019401c879d0fae162c1c282f3101a203c43c88e3154d0e1632f81f0811b141c40588cf11ba35443ff87f910022a143de8385172e151c18b873718aa141c046874f0a0e2b042e54645880e11da2e5c34706921e5c4d187c70c8902361a3834904fe162c2c385cb0f2e268c3e387b5136a086417980d7011a317a1c2c5071aa21ffc54287f9119e2e5c2a3852d062e1cdc62a88dd10160d1c1a48cdd1aa60e143a78645972e151c18b873718aa0d2413f89b5031a086410e82f301ae010c3ea86450399354e1a3834904fe0c5c2be858b1346354c4974d51919e35421e5c3cb119e20b654a8d5487cf1af40f843cb972e315429685471aae1ff44168859152a09fc528877d0f5e0c5c1518053136a0d1c1a4871912ba12444d1858b097e130c1d0846d1ab201540078d4f07960f9a6acc95d00ca23e401c803309de132c4b54d578a0e354440188c31aab1c6449d4d53936a086417980cd1631354646e880b172e)))) (q (q (ReplayFast.packedGroup 6 0x464544411f993e27e2054c6350c6e10f2046c0a9000a023408f893b0b8e33a44718d4103da0634093411f9276047c2e5812799d222e455082c314e62e5c62283170e6e238c2e381cf09e613e44a981271a8221520e7cce9117229cc5cb83170e6e109c55082c3188a238c2e388ed09d63634093885511dd047e18b827f0586171c5088444811b02a418b81cf126e24ec05485cb05860f4400280a9002a24bc08f82c3011a2e5c18b852d058609fc1518053097e35fc24784950f62057c2f78b4901890f4600280a9062e0d1c1a4827f0b8e0b043e88a1100be2c943fc880110062b643de88d5172e14b429c854d12ee2be40a481510bde1f2c2be85a10f3a25ac1e88d3c8fa31f4449d45958b2a2b023e8c0050152171c22241cf839e24ea2e5c2c3062e0d1c1a4827f141222e44718a2914e62a844048b970e6e0a8c29c854b094e211c68c87e70cbe0bca0e7c2c31521063618b83470b8e0b043e884eb039e22b4528898912ce33a400788b91a8229cc42a818c888b0b0430b831719d2238c45c88bf116e29cc550882f147e2e5c39b8aad084e003c2e5874f088a0c5c67488b914e62e5c39b842711c633b22e5c00f0b961adc34788a1104e2104238837e8fd3061450541cf85820c5c13f87ff0ff2200c542880711aa230c5cb8737084e28244c4800f03222d0434681cf03a635743fa87f70fda26d407b8d6705e51f464ae8a9112b11ec647c88f111de164442a468388e61fa2330c4e508c62b0a175c591165502a600280a9127a0bac19e833b182a2ae439f456794fa24ba189c3a109750bae13f831305d60d1433085670e8d19866ba8b01144e19fc49b893313ee24e2175c27f160235d4499893908fa180435b8cfd0faa1f5c2ca85910ff2219444b85d5101a294467589b50a6e0fcc61082eb0a250c4e6b8892e815300140548661127a09fc189833d14fa2574587898903222c046ba8977131e11f42fd84418faa21f4502431386220d2413f82c319d2238c54888b9116e2a8456c82a10546061c1898a2900be01646b588f50676295c279815f182a105423a89670be22cdc2be87b08717305439f431386220b0c13f8ce911722a841508187116e28fc56c8a9105c235ac4ac84eb09f211044b388f512e60c4c1c5874e8cc324f41a287430acf179c1bc827918290c4e4ac897309d616444b340a9800a02a449d8313127a09fc161831114222a446b588f50676295c0af8c1508a311d42fa43158d4a1cfa189c2c306262a4449e8a27126d0c4e49e8313058609fc0c88717117221fc55082a5095232e2189c2e506260c54228857d144e35f45808b11157225cc3a3847d0b2a14b467683f30a26331c432448b84f20de2228c2c319d20b941a288b9108a1d0c296855702e625cc352845082e711f428740a98152265453e895c8153001416180a90afa34244af8b1102e62a44587895882e7257c161831506260b8c0b989590e2e22e444a874d160235d44aa895b0b2a1a0c676417385860d246b68aff12b625542ca817281530b0c1a2800501522a44684895f12b21a946b584518e8e305413c83790bd21bbc35a8bc087cf09e4377438b8906132c264838b08a21752054ccc719d20c44054892f11ba1d3c43282e506260c54161827f11722a842b383e70baa33b43d58cbf091612240328b390ee90f9e16186bd089a145428884790a5a19840c883e68cc324f43a386a51a29159e45c887f062224bc46e874f06260c541a485670cc22ca46c8893c8cc30c445a9893c815333a446e886505c60b941898315069209fc45b80a90cc217546768cbf0dea122c2448775030e343c3cd466191ba2b02054c74f062a0c441a383490b8e02a468f86c10f2e1f440a88d8f0cc136463a38b010d4a25ca330c6611181363e0298d909a3f257c4aa89530b42347a0e6c269039902a618a831105860d1c1a4827f0b8e363c2ea87970fa2054405480531b22257c58089549b23159c6bf874312f102a646087bd116e2b6445c8aa1054a02a40c3838a9b1f22fc41785cb0e9d159e2b3855312f10f9e1f382a49423017c5988a11054508560b3821503e105a60b481969b1b153c2ca8cec9a8322e45398b97062e1cdc2138aa1058631141a4834719da16546a0812683db0d1c1a482c311c633a45148d410a7207b26c5c8c9103a14326c4c80f11a9215624182c310aa28226c3c8510fe536160af85ee9b0711ec482480d857e20326c0c391078135fe2488553097d1e9e3d3859c96a735d45a989749afb35d44c34d7b949e12ba6bcc4f70e5135d6666856d1ae929fe02f8af88d5f1abc53f4d77891e12fa68fc5571a3d35d666685351ae70cec60a4d718ace1d0a6b7c1d3039e08fc1344d6d944635ae19e8b0e9ad3055c1bc4445888a113c1f54d6782d607c26b2c3d51ac7191c37a84c89ac315246afc31b0e712e2643b8bc903922cda121cb890e690746121824d03a13576134821d1ab70c6439b421b83a2073c10d82689ab31a2439b4d578726354e21583c087e30fc45cb4d5187aa0f926a5c47d0955350e1e68d4a8f631ec43b883cd01150e1602984c2848309040e8417182e20e123f3c7990fe20c5c13f87e6964b0b045924ab7956e0a8a3f3ca0b0fce350a447c6c107a6223c5604d4b890a13226a1c2f3030e07c269ec47b099134ee643852898bf317c2914d258d26) (ReplayFast.packedGroup 6 0x15de08480228ae715cc00f8576811b071c0464e318bf238c2222c27f08893af63a480049ae309fc6b84b5585862d52653c493194d322e2338c8a969718045a54ca38e06328a711c6131c4535e63858d789d771c2c49f4171843205c267ac60d19e9398622e8e609c5b18b47164ddb82ee376a0f6c04b03d929de53b871c9d7306b431f4eb7851e1c2275ac70f091e1c22759c7390ba6088c758c1251be93abe5268b629d5b2c9c2914ae795ce13fa755c64f14353aa63b587349d4f193c5e64ea58ede150c3c14ea38776130a750c0771d3f0b4415c4e9d80ee140a74dc3170e6d3a6616582b49d2f1c2c66d4e338bf238ca74ac47b16453a4e2fc86209d2305dc0d74e8f89623a3602982bc9d17081c33b4e8997421cda51dc4971475311e526887f188d3a1e3628e8586a61d82607c00702fa05d46074c47988e12aa741c8450a193a0614783069cff130c262848f0a0539f619487469cf7162c5604e798d8627a41258e689cef12ec2fc83a10c4139d65d087389ce7336c551807a9ce3099c04a4e6f971a1d42736c5430e6939ae21384210bb10f2e2c583ca9cd317e43244e678d0217ec5a086231ccb0c440c282b49cc705d40d74e61872e0f72175c48305d5397e00380ea9cbb1d4c09684ca9cb711ec5da4e598a9a1ce272bc54b075a12aa72ac5f90ee5394e1ea8b51105121c624e87088b3f1dfc438859e9a8b114c6a248d795b228fc46b49d1893e2742728c1a305752bb646e88db109a29cc57684aa9c9f01f415d4e4d881e148a725c3b11c892b1e1628a1100be2b1a724c14b0ba5391e1cc83dc9c8b1c544eb86249c8703a41864e418d02188a71fca3d0e31020e06080829c7b07140ee4e3b8a721cd271cc9d311be206a71bc47b173d0f161ca83c49c6b03a42944e338a8638c61d88621139e234439a4e2f872a0f02716c3951bc92ce61408b389c57124c6a64aed87422bb439a4e298192032c022809a9c4f01dc25f47e3804e1f8c0de4e2584f61baa6a9c99b1aa5388e103867a9c430a2415a8e1f86560cb40114e1d8516183c15c82b50c7618f408a84390472008a70dc28f1c330a440064e1786b2081436887671c271bf433b4e119c22148c292840d01ce00bc102830704c619da708ce11040a384c28f840d061238560a2802e9c2719d4294846701ce00ba708c30d0a3e19ea707c70106120c3c08c822b00452d465038ad91ac6132426786c10dea12142438b509ac7281c56c8d629c1b0c9c070811a965f0b3c6918b2f122d38262478e089c17183c31f4e0989da12ea703c49f1c0b12740064e03887604640114d1b8912346a700c3b1176937fe6fd856d182a2ae46fec3310e81145628a850d025203dc6594dfb8e861cfc1998ab89bf31a841a087429bef0f241ea893109d62ea25a2c68b168937d60e485d10ba611b407d89b6997f1c3465f4df38c1a183c0064df184f61bca548c553152137be00d88a30d1d2ba62488ae9163137b62a285d28093012403f4deb822a01ea6f4c2b90092303a6f3c119021a0c2a6f2c4390781378e1e084c29bc316443a74ddf885610426eec10b01d5376e11482089bb30ce408987429baf043c1bc4dd5822605826e9ca0310c6374a698c1bb1a6219220c7c18f1ba706244d64dd183160a041524aeb95d612ba6e7c47b14a7017c5294dcd8caa1caa6e5c00f17b636ac1f44bc38dae17c2529c3b114a62f0a6e4c3d5090615fc2644dc78112164c6774dc587aa0ec465a4db9801e36e26e1c5970ea5016e18f805b055137062cc8ac09b7f14e45da4bc383222f0c37b8a049b7b1adc3a84dbb874a17f43124db9879e0fa26dbc5910ea536d62a18b629b67148c6d8c4670ce9049609181250ea536be02f8da49b5b05b40b282a09b57110c2384da9874626b25afc3b116be1dca6d3c5390e71369623e85390959326e2778c9a9b47113c3234da1840a19f26cfc20506b20c3a6cec8b715b222fc41783d516560f942be846b0bd92b1602f8ac49b3711742744d998d7a1e72427c68b109e365e21187349b2b00d406a4d938922130a313c4270c4d364615c835f0575363e1c083f89b1b09cc1bc4d7188fa35c26bec6ff0ebd304e2c48c1290271df440983209af716ec2914d778b621d8a6b8c05f088935b63b787189acf1f5445b4d5d86460c1a627c349189d350608180ff16b1347e16b8c949a3316943b14d15840a19da684c483133933ee53987350c3329344238619095533a6241850c998f057c1bd4b5583222d5438b4cbf89e22a8a3eccd2b0fb2065265cc5fd0bfe1dc2562c191158a0a925e1c1910762281415286f51af5172e38087070b56172a5afc6f5095d2d4e1a9876296a3192c5a4c0891a1d2ca60308b1187660eac4d64b0f96be1932585c7d511912ba622f8528952313ac6bb469f83262d4234ec69f0d3a008a528c077056d293e00f801d0d6528a626689f99786192a471c3d707b2269246ac33f0682008a461c7410e7e18ec08c8ae8913b10e4011485588fa33ea420c0e10a51209e086830c901b0c24115830e848b09140b581ee900312446bf85531896149444e85288fcf06a434f869d056a0ae408a80228fa30c7434687368f9717fc14088468f6326d40e745cb9616137a222c3170a720a8c52784ac87a30b3456641ed827602520e7c44f0262268a0c6c05505060a8a093c4bf0982)) (q (ReplayFast.packedGroup 6 0xc0c7f4860f0c6e19447f74fe99fb62ba417c87450922002c1a283a11fd20f042158e231fb2148c2be85b30b46404c0c2893f127a40444a28881111a189480550138922148c2d985a30afa388c32a8ae905f21d141a28c2b127a24fc807901191ba1d4c3aa876b1a65403e440888d201640364a28ff0a017261c4b3900987aa2d2a7f8c625190624940c8890e9fd33f6c57482f90e8a3fa422f8e2307423fc42d190031fee15f41a2875311ba220454a87450742388c8018ff7200f1c544c7898919062652802c3650ddd3fde8028ff7132940163b4876d130529461668a509fd33f6c248800b1fd2148a801c997133226143b7871513ae32127ffc9451ffe3fe472286b7131d3fe635b89869fe3002c7ec8fe987fe0f027edc00b1fb6193c1e14fdb80160e84800860f077e10ac7118fdb1fd215f42d985a30e7e0a3c1a287110e1211e47f58ff112da3e0c4c84ff19ff21d4c46e884d152a1c544ae89810a8612aa7f5c997133225844c2876f1fd53fa6800800b077e10ac32886370c1e0a3c0168ff10a4d3f6e2dc86cb1fd23f6a800c00b07853ffe3a888dd11022a54312871513113ff60168fee9fb316e47ec4ffb930a265c4cc898d0ede39127fcc7691fef1dac4c04ff5931e320c4c44ff3933225b42c389829fc33f844b34ff186063fbe0e18182928b17e44a24fed92de26146da89609fd7150c5da4fe98016125c2918fe787fe0efa7f2c96b0b0e26027f1caef0ea53f862c3897c9fbf150c4be4fdd856a0aec168807c9fb7002c1df842b08620f7c2344fd98a463f5e24883c29fab038408a830c9fa716dc0174fd18046101c6464fcf851219dc34b8c5d1e1f387c787404b8276012c04d4fcd87aa11ec1f288310fe53f2e00f8021068538fe71f8e689f930a441874e4d893a39327e3c1a905960af27e2c2c50e353f0e0a585d3025e02b27e0c1bb0d7619220e6c1b903993efe2d685a9005d3b2e5028d3f09623b2c2554fbd89222ba459385289f773e2c15d4fb98dfa323462e8d529f6f2d8c255847d12c5139e01189fb09cd3ed618d873a9f670a1c3ea4fb18e0a0ae27d7cf5909de389a7d6c1a50579326e03b8c9a99cf033c6734fab949a12aa7d4c3171d3636241774fa7966e3e963e080d49f471b343b04fa1802607727cfc4c1117a01ea7cec26f03b93e6e12a86ee93cb119c0a289e49f331dc41d180669f2f1f743ca4f95881e3ca26d5c3e91b560fb27c9c023077a12ea54cca73185d1c76163800f0e3a2a640554785858e003c3c24f9189f23cb425f4f8f83460ae27c6c01501913c5e2d38f169f170a34145800c9f1311ec5b64de78876379c1bc837502260b6c011822d06160c1c61381330522155c0764de7887608cc011810d1bce0c24128828f0d2a082a0c0c6790cea06041044d998d7e36627c3c3570ec13e163b68ebc9f071adc3008b9e89cf01cc15b44e189c2139a289c5390a253e0623e852f07193df67be85249eff124458c8f7d8a4603847bdc40700453de638684ed175123563a0873f0ade23527bbc2cf1af12ef635b8bbd168d3dd60ce82b49ee7068c31f4f6b8dfe3dac36686cb1ee300bc6bbc3571aed3dbe365802e9edb080c0174f6b8dfe35f43b08f69828a16bc5f14f6786a61d843b186cb1ecb16c40174f63869e00ba7b0c327064a008a7afc3330662008a7aec331182d3d6e0858abe9eb3123c4984f5783f60c1a7aac2bf057232b27a9c6c71ea31b2401749b1936219d433d825d0d8e00ba7a7c9810a5e25da7a6c22310253d2e23d8d670e313d2634a86789e8f157c2ad80229c8317ec7204f45846a06ca7a1c10b01d93d062be857f17ba1d8a79fca2f1b6d3cf611c823705793cee03982cd11993ce62a18bca8d431a8433b4f378ed639b279ac4970a5628ec2918f33821a3b3a798cc6509c6123c24d807c98cb011404a4aaf828a3192411caaf1465175e1bf88230bad3cbe1e9846d07d53cb62b2856900453cae2ad85289e5319ec33a825d04113c8e33a8f230cf13c9e37e87590ce93c963628c8d0cf21d84791c6131e43096c1044f1f8ac2158c46a85349bf337e439f4f1d822e0ada78dc70b0e51373616c8dcc9e33002c205820a9e2f101c011855901b6149278ac28f00193806297847d1c013b3e09d8ece9e27088c6f74f1187620f92787c0e106193c3635b89249e17057c2f94d958a2614340958d949e1306dc7344f078bf62672782c35717c53c0e13c837c9e03295c3a34eff8282014277ec67f08d61ba277dc5431df3161c4e042438de21bac235867f0486174277bc45500753bd60ab802e9de7055c2f74ef1800a2462777c5e302ba3bb662e86ee9dd713c426f4ee987622f5a5c5cb8b179505be0b781f089a3166c3a9812d09a13b9e1ea86b717ad3b961d8847b0bf22cac77088569dc70ec423d85f907aa3b8442b888b16561d2c3234ee190fe2934310872f09553b7e1ea868117ad3b761d88edb87aa2f5a76cc42d08253b5e58587349dab25240c88902918b23144804ed38a56148c08680ea9da300742bd4ecf809603aa766c94100be23aa124c24912ae14e44b84ecb88fe062c4d74ec984020c1a763cb1b0a56148c08684370af53b162de8ec38d9e1d7a760c6d10ec13afe130802e811b0a540464ac585822b12222c47d088928461628a109d7b0a5475e469f8d0a1a7a651c6fd1945) (q (ReplayFast.packedGroup 6 0x40043148637204a38141dd902d211a2894006508d9efe2c640ff82f90cee421e36e823a9c0b38140a283c5009a40043149025210a421a520ca4113d138161e2804d210a3812845ce1f057540061e29001009a355c4f29076a003410c1e2804d1fb62c6c81187591c0a4004843d0772107119c01750778cea19e438183030a514006131899b0019381629185270e060c0c33d43c5878a38147ed902d009a18a4812900120ed41ee11386eea0ef409458c8c7b01d6007479086770d8a0d72702c04d078a18a48128fdb1c0a40f60a29001991600ba702c04d078a18a47ed8e4d1aa531ee24f8c7b005d354e8428e05077d0f166a98fdb009a0f14816835d1fb601341e2902d1aa61244756c9a9005d354e02682631aa632c21e2cb1b204632c40178e070a46322c23383c500423c8a702c0211e5132c61318ca91e4501367ed903d0c6e013465890771c0a289482c800d093a0ee4294830305f203840118279047538164e88e051c6b274482c8522996300b412d82551c0e2c9c3ac8529001a0be407083b920fd2896017845f0eb3127c71a404d8e7e40f4327903d0eb20ef424883bb009a41dc31b8fdb068a0e84328835d04c609540068ead0afa41bc80085a1206e12fc035893b1962418c5124cb1996224fa837c9fb17070a345c14eada0ee3ab41ae4a25932e2454495896f11fa0f547e2800f144940d6487896920f623da3acd03d0c9e1d627d4c27f1f512cd627484df09ea07b23acc04d20ee0d740168b271fb6381c12a8263207a18dc1a283a1166a1c042918529207e36443ac4b35809a41dc1ae825504c640f47ed83450742420c59a87598afa194480085a10dde11ac81a906f0eb241f63b4908b132140d649f8cc9196332c43a95001a02240d259acfdb207a420c2be804d20ee0d740168b271fb6381c131903d0c6e0d141d086512002421c15f82cd200a41342ef85a120fa24ec59a89911332422e4af896d211311ec7c14b358ed225844b7847b1b3a2cd2843c2bd207e14a2841ce070c5241223acc95d129a263c4b58759124d41be4a8899312c224ac4b7875984fe18047e64293a0de4042026d03d1fb6420c24883bd1f7a01343ac875b0a462c9c22a905901be41ca026d077207e40f431b86291fb6412438485b90eba1694026904d052627ec80282bca1070d543148e0721061d6c291908588560e4c1df5083a0ee27148245081929a249c13f82eea0ff08ec011507d8afa41e438b88bf116e20bc51f8753122a23f44b7907b87aa32d283cc997131e25ac6de83d516ea2d2a83bc02b164e408a664c95d129a263c4b5892704fe11ec3008cc91b79412638485250a46013482c503d9fb640f4248902d20923ef407480e120b2148c1a7835320da41bc83ac5c3001a119c22c83b720e70f9c0115071a0d241be2d1802ea0d315f4834506d8b6600ba835c5a120a941a61d0905ca0b30e4c0064ed59daa2462824d03d205a412482c835ca0cf26244c7899520cb25ac773c6811dcd418e3b4893ca0c326344cc896f19123b6a82fc02d04c6095482a505da022400c3a9900791ba220454a9006a0b3098c12a9059005a415481b8fbd207e35fa82dd03f1f79416681e8ead892200b47564ff58ed23fd282bc6b71321415682686eea09340f47de813d2092414e2dc875d0b4a41468268f9b005d413e16882b6a09b10c423b5049a07a410e2488d570a4540f639f8fdb207a412482183531636408c1a283a10caa0f0c1e3849d005e008429185b30b4606bc2be8c2b127a24fc80788dd0ea641163b5904512ad410e1a98b1b20460d141d0904d208600ba826cb1b0a4612741e1504b93ae320a824c26304aa4084377503d9fb640f458d902306ba2c6c01790478b72381c2914f8987aa3e22822c76b12fa3b944b250438afa168c8018ff70ea6237446d8a9514e61c544ae8989131e265479c8980a08337743a2503d96363f6c703903d0a5140fe0238fe6a07b00a4458503b893e003281cc98d12c226646448e33130940ae642899891630f0c1e380091161408621883c6a0030954131902f13f53f6e7ed9001205a00bc81090390c1e18dc81550399fb64004816802f04aa098c00583c1205f10c437750219fb64004816802f04b6098c24890210c1e0ef433b902f164e148c017826304aa40cc81bc5df0ddd40d649f87531482409a819c4770ddd40b60a2813d16314086810902ca05f1244003902ea06313dc2e1502f897e3f9c7de502d8052400400580070782007c0758fbca043184c81250019fb6002c81090010c1e18dc815802f01ce05142938b27080e0efa815c28f04be40a61008182a0433f6c8105027800a32bc4a6502584c6096c33b502180160f0c1df860f0c6e007c21590212047051409e8526a043001c0178aab01d6096c294870703053f9e08480ea9fb700ac7ed802d1fce0d72808cff7132e40444cc501f990a40343b5897c9fd324843b5892a9fcf3f9c2488fdb005a00ac00385b91352148c57483ff08c203ac00e820d1fd12b2e13f8aca9fd3002c1e086370c1e19447f787010ebd3f9e0058fe71fd140765758714a0371804324501988f624c280bc60112b5405624b8bb0a027250c23d89409fd300ac7ed802d1fd20d72808c76f13093fa67ed802b0016001c7f480eb003e0efa7efcfdf12b13fa62dc85269fb700b41478fdb15d2) (ReplayFast.packedGroup 6 0x35ec18141f185e60bbc12381f09af716ec015804d0ec61bfc6bd852508562c9c36290ae86070134181849121b6169429185a521ba43ae3628764a1cf358c45b50db8606124486d89a9209a06c431486c520aa19dc377827904e608223cfc10b0f3d436e0d8830309223ef4314804d21b616e482690e70eae1bbc13989c6a1cf1c245e3810b020e0de436e8760a1b7124486e85228607013486d86ff21ce16e418150e98e2a22dc56c90e9176a150c49a50e99656254a873c6ff0ec5375e08a8dd6a1cb037c00650e380be4072870c9650a86254a5cacb950a45437e1ba837905ae309a86ecb271fae16e43b250dba10a0efc29184310b724366017905f8d9a417a86bd01d02022ed286ac0450019434e16582b8a1a319d412e867aa19f0b1447450cd8da207e433b50cb81ca0032864c1a50569431e15b81d7057543168218fbd05f212fa7ebc461164d06c67eb81b0a18707e401750c1a0220012849c31705e541ee25f90bb081a415483d90bca0ab184c7b686768363424c0d88657213e007c010842b078641b429490bb18be321c0038f530cf2082425f802d04e240dc82a50af81b603948578022a17b008c037c06f001942ee29182f90a5142be683800c9feb40fc15d4b03965625b2351cbe9122d06c67eb81b085f304fc81f41b183622c0c39f41b185f241b485d85a10b46169c1d083c10862195c4a281b1215e09ec37786b5127a1da47fa86a312d506c6830802f0d6a06c2846d08d0e2d42ee17c90b3a0220e84857c93b0e2a423645c887f20ea24f2815c98d13262664815899f17953b7e4c4898f1dbe25aa83ad075126d420e4cb8af1205541d649c8c99190141b66ab83c1086e148a17ccfd705f12c0e2ae8b02a0bf09cc3775001984e0de23aec55316050c0e7d1802e85f3355c1e08657086210dc7ec8d7b005e1b340d8c2710ddd0136181864f0eba0c0c841804d20023d1c25c800b0caa0c9417c90710362271616782b685f301348008f470eba0c0c841849d1ffe42341c98391138a154c82f906d0abe002c004907505f127161ac90bb138a278c22d802ea117168c23450838606013421b8dfca0db41b47bc5071851242ca6fec64f07810c0e3ae804d060637f44df4ffb84b6095411d43039ff618dc3ae908b093a3ffc84683910726013421b90710ab2008c85782f9893a14ac18182f904761b9c85e50719ff6013421b875d21160e4c1c8849d1ffe42341dd90710ca218dc1a2857b2022038408b852b20a215f449f834f0ea600bc46e85b3152a32bc83c5071893a0d6485d802f08b211cc295810d0af53ffe1ca8393093a19ec812899b060614ac0a29082938b0d644e24ffba1160e541c9875d009a40047a390bf211640040268f470aba0e541c9849d0eba0d141d0908d06a6195c13b834f1ff641c4388852b06021c227fdcf47064a0d3c1a2855d0aa640444a2906d0a560c0c11d81851ffe3fea85fc1ff0cf542f611d8f9b0dba11a401750bb86b20d6c01785b90d9611a2845c04d086e422c84fc651078142564b4858712fd42360a2908ca117013484f855d0aa6422c8088f4709721d7421b8345212a18dc828832504f208ec0ff893f127642e665788b7147e42de6de8938a16b07b427050b3851e06c2845c3530eb940562da9014a0a30a24845503d828200ba702c2df06f934e64df8331866234e23aec04d20a218a47029025207a193c3ae503d801640f4512475d809a1d742488b068ebb013484f85530eb9429e25a8b068ebb1d7470290510c5218dc0268b07097215748538651202242c6002892ca14f41ac3808d908ebb38148288629009a429c28c875d0ce9429e702804d144a429c856c553160d429e0268e05144a427c7a38e0520a218a436286750cee10341139054944b1274512506b8e1231f48534a258012103c5125053800a2542702d0531c0a013483590aca15f168c2ed8f9b005d42b60a2908f06ba170c13182550bb61bba835ce05028a16cc017825504c641aa855c5590045414e702814520a542a64af847b12d9429e146800c9d6b256c6de89609c0b3ad424e83931c0a0132852c95d129a263c4b5892708f62d8c300827f1b0d426e4af8e5b12d9425e08b81190575423e015909a9d6b3ad4026909f0aba12e48288553092218dc21b83450ca2193c847906f1b220f141459096a11f4044002894b129e2534481895112321adc1618a1c9d6b01348288629213e124484684b50972157c2a98637074219443278eb5202a423c235904d08b61d7c3808d91127632b438d88bf105e3544498508f9e8e12441aa9091211d3ad624883df1cc23ad45e3852aa13f2c1c026436786ce17ca425c84b16c5425e82c852aa0a301348289097028a146465890952106266a84ec0510019414602690010aa63d1c828909d028a427c851c5c308b2119c1f350a193f60ada84fd09d0b6605140269001005e098c2a9904d07ce3d1a7cdc2631f354276800905109224274846835ca00f1ad48038750a13b01348008491005a2c9c7029094a13700b41ae509989c23b3c2955051809a40042a99097028a1d742dc9050a12f4004248804d212a00241c98a24a12b0134849c4370781424636583e6a11f00bc846c02b027a2c9c295502d8e2a25745b1896aa00301347edc437078d38160048a258a560f16086813d01d501367ed804d078a))))) (q (q (q (ReplayFast.packedGroup 6 0x194489390111fd628f48858f510e2a22e445b8a4d147e441c35b90491036254c5348bb4a24f12441df84310c6e1c1c37f8703009e01346bd87630b72094a616c6b7173d30a6595893083b3081c18741b1809e013414481b103b210dc25c8f471c3e30b482841d983621244027828903b2449c61484b70e461c7c1e082b90e1200840bc8655035d30a60d88491097e01c400681d9009e06c424891272252389c02684bf20da01e464a8c2902f230aa729c8f7121e394c81a4c2985121c243908c28a25306c40ec804d0922013c8938d57078241b462f80210b4644a432a81af185544a6144802f04023572893c2890c5218dc1de87090e423882528c28906462942892ce23001907660d8804f03b212dc89282891aae1d6432b800d033a434a892c637077a41420ecc1b1092212fc038800d009e06c4248804d1c4e12fc03c8071224a449c21585230026195c62f843105120674894846706460ad40ec86eea24f0a248935125851218a431b83bd1926387c8925129851206740178201037e09c418382b103b9449e70f8023224b0c1c891c1fb001906c658381b0947b26544cc896d13221c543008a3ca243168c129511d8dfe148a0d8c1b10785444e2a1895aa15b320c4cf8b4084a700bc7278c9104a61bba82cce79136d40a607385a70a4d393e814802e836318dc027804d03621d641df801f16370a2419183d11c9d1d763628fd083630a242158b1b1c3e18dc1838b9120a203a42bb81fb20b1013e3ae81b1215a124468c91131bfa355c00f8021086e446c276871f0a4614a462f8c870b86001c027802d0d8e447288fc76b126931fe0168c7ea23b082433c511b892242ec25f51198e021c8488c8235056d1d760d890ad09ee35fc68c875d0922355c85d51198e021c8415c5117892242ec7de8b27005640fa88ac4fd1545444e02681b10e161d8c877c7610b7616e452c50ad8786346632781b094d343844b64a378e0e14a462f8bc6841b1c2c68c41b1841a06c42ae8b068363083451b81b1215a40420d8ca37041a10dc0d886370ca22c1c25c855314d242c27ddcc131be929a64fd8fba946f083421b81b10c6e18a40268a37160e12442af84b91e8e194469a86cd0d8a1b2c53490dd0456271c3b1852b0e0200bc7f790caa09325944bf890b22262482534c27906f20dd45348a911fcb055416f4d3587ce1d9422c904c95231b347b74a6993fa0b343808c950ec528de856820d8e7e0832181cd0f0c95083618181b10c6e18a451b820d0ca229a449d83a1092234d4548901121620e842488d35152224fc80889390d6e131c1de8faf193a1c545e088bf0afa274c8248b4b13fe27f41e48c6509c134d649f8d351fee24ec38a88b7147e24e435b8df78e9e3f9449a4d35927624fc831893f0e2237dc8878cad1a6a24e26fbc93f0e22327438a88bf105e40d469ac715116e22fc4e98b4b0d6e43bc2be8df694d306c43288a37060618dc534893b1a6a42147aa9011092e430c2be85229a6b0e848428f552022265c8298f8b1a693d5624b85a10a4529a60d883bf003e42141818651041a28dc31b83a1127e24ec88a8ff722161c542be88b90a4e293481f8bc7220e3d54534511592760c0c51b893f077e10c488a907d0afa286288ac3030362194449f83bf086208340268a190afa168c01782730dde1ad45e082bf198e327269ac99912c226142a187151172293453984b11a6a1ce2889c6010586284e1ea8a12a2231b9c1bd4a3d8d6e28f4569510f89f2389a881c527220603aa885d10b0e2a44364c7895d211225aa885c8b9116e293451f874f22131adc883c99112d225fc6da895aa20b02344935103893e148a880c951132e264c48a8c69125609fc16190ff91562d3282dc46307b92a4682d8a90a0f727ec74c50498e020a2c8244d358622014c15d420d946e0c0c0d886370c5200ac5938651041a124462f4a698d6e24d47f28bc0841b00ac5938d3507ba41ac534802907420efc010820d038641ec00680e50a4e15f42d3901121fb3fac49d90c38e2a22dc51f90bd8e9e41fe35b8938a0f7060c3838c5e94d3125c534506b8dfe317a813c94f128e150c4a04feb98d23faa69ac1431a693f962c389309ea33f944cb4d539036251a69ac13b0a4d31a669a8960946f0c0c0d886370c5201343288d5309220ef46d98a371ea219dc82a90c3163242f482684911b66170c8088f510cee41ec26a87091f1642c251bc1b10c52354c24883bd0606194431b804d21f2404451b90af163216dc388906b216128de87c90110052070c2488c5f1b660f7435a86dd0ce228dc58c857d027216dc1bc837b13f60afc8138005116e43bc4a64a37a022039409d813320fe00341bd89fb03060afc16f80050e0228dc4a6894712a231a44a150bda17a0f9c115827921f7178c1bc50bd841242f41399037097d430e87290c3192543e62d38b19215e04cc874c6db0be1354e0d883030c5201341d09085077e354c33a867b08621b743638f6d21f243ec62f8479092e0c447f59011127a24ec8748715117229cc39c90e10b0e24d283fd0af01b619c483f50fb86f204e40998526a1f3169c29381330be143de18b8916a1eb01d47c84db3881a36ca879c1f904d709ac11d4db1881a36c2878c9470b0e250a877cbc112de0f546b150ed881a168c29150db8a4a14a42dc8b268607) (ReplayFast.packedGroup 6 0x41c411d472180463d8413c8e730e420dd23acc73f03620a4c3ac8393093a169c3278ee7116214a2773c4f722351d660d88393072a169c2d1802f21a216840268293041a1954327849d00160e8429480e11fea17843ac83c7004206bc2f1857d04e6057c61586ef0d6a41844a2893d1dce1be481a8ff110fa2b6449886f9165540d65cf89669dcf25148208ff110fa22143ea8831206a4064773504192b23e244b347598eb200241db84bf1ec239cc810c701060d3fd61c9849d0a5203842d385a3005e193c1ca8ff5204217d438f870905fa436a7fac655001613dc1db85f50046070437386db18cd37764fd8ddd05760ad406d82cd00f90a4e0d88393093a0a4c2914ddd9bba3fd2149c1b1072612740048293211a14a462f9040a13f0eec49f907da0fa4432846d08d052606c41c9849d001201342948c5f190e377484f810721b64042664d12d0b4e00bc13985a10afa436c1bd89fb057e440486c894d1992441448850d9a2021c545e088b715b242b635b9028a11b42342d285b9209a06c424e839318be4362846c3a1009a06c4149849d0726317c1ca82530a5200246ee8c87020e42b48468376a1b7168c3a250bd84e600ba846c2bf211a24ea856c3bb00120e4c24e8529190e041c62f8ddd074244b43a2cd8d005d0a4e6fd82928857246c0c88904852706c41c9839504a6127429480e118be10ac85e909f2022168414982730afa0e843a290210dde1ad4830907d20cd1d1685e909f052609cc02683b70cae008c7b08745215942f684f8637077242b4011509f8b72169484f50ad85263d84135442b836212741c9842b0b4a317c2dc909f805e420e826905ea0bb22dc56c8b02a063387c183502fa0e20c1a135c1f704d53b9e4af8ee712a540a64ad89691b6711ec59549b18e6612c23acc251136110ae3ac81b1072612742948c5f072a094c21580e10afa0e8432b90031b660c447fe9029005e41341389130a0530e848968d7b076e09dc0114db3874210ac32b80e1009a36cc01183b7225a00bc13890de9b6709dc6bd802f03ee1d1411d4d7b88b2119c377475983620e4c24e852918be0e54129842b0afa168c2d0802f03620e4c1ca8253093a14a4070804d0742195c138875913620c1c1888ffd215a44c42188f60936307dc12e902f00451d6632b827107420bf418290830e8a08ec01184312262419a3a2c1d706e910ae07083a10c6e0eec1dc8023225a00bc0fb826d064a08ea1e1c8dd0c0222345694253893a317c6d990d1005d06c681489b10856013c4d890291af611bc62f8f57009e40a44d881b10e8a1cfc6bd846f0eb20034147852901c2317c32786551bfa0f0c0108431036a094c2d18fef927a3e0e88f893e8e8b26c4814842b0e7e013c8148f8308de317c4d887451eaf16e471a802e9d9318a43844e358e1630123a2cf83009e06c481489b10e8a0c44890846f0a520bfc17e80e118be1d642be83a10c9e19546fe83c3215a008421881b504a600b42d98fef0dfa336c49e900f119e237439b874f1ff21a04729896884a7094c37e8cdb00f612fc5f390308e8b3e0c4d89029009e06c402687451d9238d4894828f1ead3b26237875918be41742dc800d051e3b24017505d88de317c2be83a10c9e1954885828f060e080401785b3127a417449f506596f6243a82ed00f11ba42f27c1c9b1205235ec215c523085637f26bdc04d009e41744d8864f009e355c88549b1809a013c6bd8f8313624176711851f03b119ce382851f0ce526c64d8909f0856442a7ecc27b0ddd26c632b8f831af640a4027804d1fb226c428f8e1b061126c63ac8c5f13613f663148f831af640a4027804d1fb210ac28f81d91c323f6428f830f03fe0c9c0114fd98a520bfc33d41d9851e07627c1d0290a4610ac84f8f831af6013c8148f7d03fe01341928307159241c48434f83809e35ec8148f7d03fe18a433b8637210e35ec0279029064a3df26bdc73f009e40a486d846f0a52038462f857d20ba3f64893828f02c635ec0d8804d074240442d185a1005e08041398307064a008c21886ef0d6a195c0e3906120ce1da44b6892913223e0c5c383d5090e121444889d30eea20c445f878f07d23f14008505d9af6417453e83c2a0bb40a402790db08de317c2be8fd9224e0a3c0b18d7b009a0e848978307040200bc2d985a32006417451e90650e2a3eec8995065931e41944c44fbb928a1c5445c88bf116e230443f89d3147e21e4805874f0c42320c127868d0e6625a47dd897ea25f44bc84f84311af63f6486d857d07420c4413d8ffd226242b2899c8b9117e22dc54a8a7313a62b6439b900b0d021a344b4897f1836350c5958b89007e1dc2898c6ef0d6a2eaa856c98d132642b44cc50db9af640a48364fd9a24e35ec814804f009a436c073912f1aae3f6401786cd040206fc1388264a25f35ec32b4ffd931e265485689889af718a431b91270ca235ec0279029051e1c247fe846f18be1c441478f550b6644aa896c57d0b66168c87e4d7b809e40a41478d7b1ffa16e42d2912ba09a094a7fec28f0a4644a459381fb1ff944a62918525085603840115127a052013c71a912188de442e3ac800ca05312441e1864f09220f0c31b849f221600340278491210a40a41df8431092e1c1c38191211431442e24f800d092e12440d8873f210a11e402783a11c46)) (q (ReplayFast.packedGroup 6 0x7dc0068d1987b6013a38fc235061506c65a5898e809f127401780e70a550136027804d1fb606c2314c70d09d1013602681b1086e013c63f42fd84561d02026cb01009902c62ac85e70916008a026c0b11a320e4c17e83910c523cd424e852b001206c408680eb0266013c21b86370a5a01341d090030ec61d9438086b50dba0dec6ee82bf214a1c6c45f89d31262212c5c3895a8c5302c468c8393093a0bf42958009036204340758133009e10dc0118391001618dc314804d0e3e266c4d986dd04560de238fc52b021a03ac014802b086e008c10786d31dbe09e411d89fb0e3d3b7e21b810d0af6008c76784e118cf17941f34a139dbe25a2198c70d1dd509b62f483788163013c17e81b1086e0134327865101620efc3b1800b1c1e3eec0e0810d01ce00bc01186cd04da319a058c04f05fa06c421b9085077e002424e83910a56043401180b10662284a058c63720a20a24710807d01823b2405884e10e21284e0279085036210dc17e83bf093a14ac086804d14253b7e4c78e5b12b537f6239908a942710dc2bd80230ca20a4e13c8f6106f20dd40af82de809f0bf4026804f19a2013c17e81b1086e193c6fe80091aae154c7a3855f092201342958293142603ac0158029209a1b4c1f34d35a0a20a241149030942709e47b0837906ea0b6c6134293809e193c6ab849105fa14ac0d884371c5e37f47a3804d133626cc86886c70dba08ac017813306f109ae2fc8ad2809f0a4c0d884b5086e013c6c090150aba154c7a384b90abe124417e852d009a1d8c380826b00120e4c29586571fd603ac0999003142606948694a13928a195c13b83a11a6a0dec1bc86b5057e0c447fe8edf132a284c4b64edf9dbe1dbc38d897d209625fa7fec9451ffa1c5445c88bf14e6274c39c8ad312d9400e362899a9fd7013417e81b1086e013c13583931e8e195c248852b0aa63faa7ddc6cb0ec909ae0d884370782013e0d883bb0aa60134149804f0c6e3d1c2af82fd086e1d8c70780e704d5329e300864a84d734d41358f6e852706c42a98f470abe12d424882fd086e013465382931b023eec1c9852b2132195c7f5c2771ec2437a7ddcca709220bf40d884b5086e0a4c6c084df0e023d1c026804f1c1e03a400681fb1ec20c1a149cca70362154c7a384b509220bf421b804d0c5218dc32883bb009e3eec29580e901ce0a4c380800d03f6060c0e1802d22553eee28e8e611c1e137a653c1b10aba329c2a990111e8e124417e852d009a0e847f583930a56195c801902b147a419c38a88b9117e22dc53989d3147e1cd4805868112fe25a42c38fbb1561400e13c89b30456437a7f5c1b11e8e10dc026804f1ec2386c184830701d2448a653c1b11e8e10dc02686370776013c6538d1f84f23d8411d4ca787763d1c248843703f60a4c70785dd81d2003217ec1b1086e177417e8c7f8c9e0f1a17ec5dd036210dc25a84b905fa1c342db8dfd001239c465342fd8bba013417e81b10aa63d1c28c8437009a347c63f82791c5e35ec82685c307ce04e43698379045619ea68fc1b10a3601341dd8f47208a013a5dfc3791a3e0dd22eecb010bba2efc7e981b1086e3fac2bd8119022601346c64db184a209743774cc9824637d25dfcfeb0bba36c42be900320220e8487e45dd836210dc7f585dd078d1c7e3888bbe8bbb41840d884371b6216942d085dd1fd615f402683a10ca21c7c84f8cc88e3f06c42ac90610e3e403a7f5c1b10aa6157425a9061077636c41c88feb202a42ca7fec927132a253418b8ffca05b3d841854feb8362154c7f590038b72420c4e34feba0c206c42a9855d077636c42be852d074241a47ddd011200628f48338fbb1ce936c68308395001606c428c84370742266c4d98db121a21ad48078fd3005e41c47f58f29003a08ac3a0857a9fd716ec2be852d03fe26fc8088feb0e9e23744268a952059423684d8994a0e341840d88519072a43446d8802f13663d1c113822b027201341bc5061836201340278437077e146c7a39045a08a38644065045851e07ec18742939c363b220d8c1b105260e4c24e8522a0833fd4494503589f6389a80fc4f70bdd34ee4a28d3a9fa716cc7e9500f8b46169c0174ff592be244c4c58983158a23ea7f8c9351eaf150c4974ee7a22625fa6e7c28906460b3c6434d3b91022234310900a990f0c1c12883748eb3243c4b4892512b6373c47b471f8c6e0ee4135cf6104d6008a17ec70b21dd0a4e0d8839305fa0a4c24e8009009a1c7a390c005129d1c7e327871f078e007c69d471fa2361c8c294879f190d0bf639f875905261954327857d03620e541c9849d009a0e842948c5f04a625147ab87211fe21c8c38f870904fa0a2417e893d1dce407c43e87d5223e3fd46344ee7927a1c8c81c8ee71feb13d461383769fe33fc4149864f0e4206c41c9849d18be3d5c2be83910012403c4b08999131a3b947fa896ea01f0a4c32781b10e423fc424e839318be1d641c880091fea15f4822893c9fe31d64149864f03620e4c1ca82530e42127462f8f570caa002c1e38021035e0e4400483a118563fc47fac70d1ce213927f8d0390afa24f4773c945201e23743a78ff91fe2221442891088e4306c4149849d0726317c7ab852901c21d641db80230e4213b4851472183620e4c24e852901c20edc1498009009a1c8425f48b185fa) (q (ReplayFast.packedGroup 6 0x1ce42e98211199102de05b857d0ca201340c385d70e62263c4b586b7170e274c46f874f0eaa404483e83450aa6168c2d38323092212ec2f087448e6315f4181901120fa154c2d185a70646124425d802f0bc218ae1a78d8c8baf061c05b857d0ca2013414984910bae24444ca898f124e25ac35b860107aa2e1c44589d31542225446f874f2022154c25d84c309f2014c5ce8c4b11f21be429482c105460fbc39886648baf15f418187691322244c494896d0d6e0b0c1ea90e70e350c0e2be8715117e22dc4e98a3f15b21d3c3a98ac10d6e25a44878d4307aa306c1818b2a852741f48868715052622da26ac31d1ab10a4e51f8ad9215a1d3a0c3c0b70afa194402685a12022175c1448293127615f438a88b9116e23045398a3f10f21d3c35b85a10afa125c4c8897f0c5612ec26184d500e2061a149c0b70afa16848088293127527767a687388baf24ec2ce86170946125c38a88b9117e22dc4608a9514e620bc51f87bd10f21d3c3a98ac1049e3c3435b8991121e25fc5e481c90c5612ec26184ef00a623dc38e800f15f204b42eb89a30b9a26d43cdc31d0e7118ae3a9874f049e14b47a387390ba60844758459d852625744888995131e249c4c085430d6e2ef43a781b911ba236c470884d111a29cc43c8d3f036239b462a8d29079e1a244d642938e2a22e445b88c114e628fc43c874f0d6e1d4c3a7824f1322256c4bf85431d6639b205bc93f0b3a02dc2488651009a0a4c3cd862b13ba2e4625d8e9d09851e6e8088a3d0f36263c4b5898107871adc1e1881a8f37404451e8715116e2b6451f88bf13a612445c8852307de1e6c4b4890f12fe2ac42c383d51b82306c5958d43060704b437a848706051e6e38a88b9112a180435b86650d121e6a5c8c715118221e445b8a3f117229cc54a852d1e8e1cd4108879b12d225fc55885871c0a304c6e08b8916371b0c3ce479b8e2a22dc51f88bf13a622e453986b716962d1c6de8687209238143a7824b123a31543d84293816e1244026879b0c56277458c85230526130a315c2890922001c07489d100e218ac2ad81ab20a127767a381ab1be618fa3cdc93b016e16748088651009a1c5445b8a3f127236f43cd8345052203a44e8880d1e8d1e6e45b8a3f117e274c2488b4b1b7a0f241a28df30c7e21b458d89dd09de12ec3cd8ba896372c6418582351e8d277662581ed098613a43cdc52d1fb5167605b8491009a154c52f89d10a4612ec26184f918960a4e6f9863f0356068c6cd8576830f37cc38440b78ca2013414980b706021c4449f8289030e127c7754301927e404451e8f550e2a22dc56c830112d225fc2c3902886031c5445b8a3f117e274c45c8a4d0d6e2d2c5a390491c0a1d3c2278a69120e254c48e858d1a7e0f3c68740b78526013424b80b7127e061e808893b030e2744291852501c2377458d41878e2a22dc51f8f35117e274c4d380e901c2147458d8df3034600341cf83c91fd502de05b893e8173061c14081b90f3502de49d849705264044328804d1722274429185251cc202dc6f9859c816f125c380830113ba137c2748505016e02e41bb459d8526404438a88bf13a6194424b804d1722149407380e10a46274445b8a3f11722254539859d0e111026204800c8b3b24f41f784c705c2141c7ed863f10da3ae401181ad07fe05d4017834f04e60c1c13283110d6a1cdc3a8874f026224d42ce91129d7321b411a81a1060e0d3c0068e4f881200ba5c8c52d0e2a22e4539893d0e720c4485c834517221c146f980e906112e466198b91051e3ae2619c0211da12e462968715117229cc49e873921720d141888309021a15ec20a8345195e22e4539852d0e720c44183886d0612039c28e80e9092e3ff46198e4f087e32bc45c88b7147e22fc4e9893512720d14539852d0e720c4418381e7112a1adc3008b4b168e1d3c335824b0b1a0e1c5c84ffd801a0e7c1e48caf117e274c7f5cb4b12713f6e37e87010c7e32bc43688b914e624f439c8311060e0d1485c4f5592ba263c4b58f512111381640d90488b3b3d5c2ce4b91912a141c18381e70cd60fe4430c77f107518ae295842d1c3e179e5c8830d04b6082a149cb4f0bce2744328862b143211d4239839b01c2008c14981ab163518ae2f389d10ca2013424b8f550a4a03847ed8861051238143158b1a90c33d5473084970a4a21840f684e890c31bf4380863f1276218449f4fdb89e63612430ccaf116e28fc49e88611e6b0d1485b4861995e22dc51f88bf13a622e444a8a7310da125c29280e71eaa0fbc26385c705c2141c1838311046a3d8439b81ad08520ffc0ba85f1005e0dbc13286b50ea21d3c09889390b3b18045a38b4b0cd61a2422782450b3a21843f84eeb9be61c2431f849d0346003276fc689136d381637e863f1bbb06ac0d180231b37100c00645e78bce2d3e49f90631275179e2aa8559004619442f38293051206ac71083d1163614040748b4f101a3466239836685270a4c1a29079217224fa2f3c5550ab2008c328804d092e34642f38289035627f458d80e9169e01146cd852a8bcf125c2aa8559004619442f384df1cc214ac0748df30e120c0414945e78aaa156401182791ec2179c2798e049a33125c2aa8f610ab2008c37e87010c7e06840d5886d05260c341a780e90a3a003468c839e83f7125c29580e903f6) (ReplayFast.packedGroup 6 0x191a178c3a70d1a0bc2736c34f0e89267e3458b8b05e3267c736416f90fe20241d38799136a1fc44d1812b05e205bc1775061816e195a7bfcf471efd414662a89b69fcf2c647268b4f1b2642bc7f3504d9c3e0a241a28fbaa09735846765047928e411618d8ceca063011c15d502b98ba41ca80ac6c904e60d3c7778378a007387c1448fbb86120c1c0708fba9ffb1a5c0268f6e90f7184443d4feb83761b0c7344fdb884e18827ddc1ff00453dbe34b84071eab155421e4d9794e621fc3458d971d253cd62fc88b910fe2e2c45b8a3f117e274c73c8a73149a1d340988647089e399c3d34e59863e39625bcc3a116f20132775c2291d21277679b8543179203e44ee4e678b36268c4da854d1a821ce25c5c3b30d161882321c44b1b1d11263a788db112a29cc46e8881171639046418b4113ce108c10f81030892190c6c74d559aaa1c1c6574d8d917222fc45b887f14e6274c51f8e4119062f2c5a08b4b1cf236f410f842302061ec26aac87f14e6399a6a7cb4b089e2d1c38b88b9116e21fc5508a3f0d3e2cf46de813104961ec40138ceb10320d2a665c2450cd533260c88e40995f22545398bcb1992279a5e2c47500452ebe35b894a816f2c0405b4b4f80e2364a405c2bf101632721cdc02b0b4e0e6a44cc89911bd1f9e0d4860b0fce18fa405c07305791376301864689b304342954303917229cc54a83171d3619fc40540b7927e24ec2ce8b4f06061a4c305863f035602dc0d186511e52103c26c871109b920b62488bc489bb381c5d7800c89b32404794840f080e136415f8c9d001a0a3427344d99e52101c011840f105a061449684d909b92f1603c8d8c905b125c8088af90b4200343c2c0df0a49137624b8f29080e008c2078185127a1c5c41688b9119e237452687510ea62a4c361857d21ca00347598525051a01b42968af900a21ce4048831911d224bc49a8785189e06e466544d9892e008c49e834706921da450489fb001a22e445b88c1051a037c0368a4d14e628fc43c8709056e014416684d909ba23a445e8525125e14b457c87850e7224d40dc83191a4e332a5a7cb4f12752ba63bf884315d1202e40588dd05da1d440f38bc4969f02dc18186930ca216748318b4e91770f5445f89d311762b4c3268347069218143f14c21862e09fc1764241837609025a7ccaf116e28fc496860b169e1d44480808d122d2d3e35a88af0ced0c0e5a7830295d30fa41f5841f08e128b63b4893a86070c0c49f46358922154c8874303860602dc328859d0c691c7618c831b05c63084676463592761c5445c88bf116e274c51f892d120224e435b8b4b168e36f45c383d3079e0d244988d0f050e22ac2408039007e24bc38e8c9b11d11676319804c860702dc3288b4f0a0e0c0c4cb895120a626644c98915125609fc18b85c705860d3438b88b914e62a844558b971d362c742538c45084e153a181c93d060616744c78911124e253404690c1062e41e46de84970b42236c2928809019a42022ceccaf116e28fc4968917127236f40468900860714b45a783028a4f1a1c6a74303927a0c0c657893a860722e4539873921ee24b2180cf7d0a4e1c1c337830c85270c941168306816f02dc31a867f0d26194435486a7157e1b8c37080e11ec20c041498289134e2abc1a2834f005e168c2d99011127e0c0c83c42939ec2038475c8145069e0a4c7a38ae9005d0a4e2be859d0b420a4c49f459da0221672180cf6101c20c0414490511c42425c4d3810f057e14941a285f1092e404449f90790f1628b2180c0e11d663554292849714320c026aac52d02262be41be9011057e355445c8a731da31cd449e4eb986ea0de40ac82de8b3b15f42ce893e9d673d1c58c4e9d965637ce23d892e9bbb0d4c37e87630b7216ec74e4409809a18fc6ee81a3035637cc05b83230512179c07480e10812008c703800d0e12100c1cf870f07c13776026863f0ca202dc6ee81ad10da0d4c0ba828f061e039c758802f0b723eea758c6cd04e609926eec651016e08bc11a81a106a63772204c409208d3776436832d060e377409f87011af63a76602802e9c8716e44ec4e058d961bba6f9c04d0c7e02dc6f981ab03460c8c14485e70a360d4c18387650d9a082a6f9c651016e21b46f981ad051e381408c802306a610cc187905f0a3638660738f6f0ec938161478353060d37ce32880b7046a06841a9886d065a146c6eec3070e021d8a05bc0b71a7334e439f478b947e1e2c6de90949b370a447214ae395c61d426c6cf470985350e24e8d158a4a148c07084030045332629683ef0a451c7e07489d1101a0c242958f4715f2046428bc42d0af50cb6436871f035902de66480b70c1619440268d43051218fc0d58d150b6e2abc1968e1f1fa2101c36d843d0e22145c3844d59859a139a6a1c60b1752175c45789b30cf6147c017814503b238641874cc9816e182c5d485d70ca2013401780e71ab20a2431f81ab0346350c24b85250a562a9478b8f47080e103c707857b001a05046644d598c16175c5d4802f0c7e039c43689b31ab206b41a881d89ab308d40d08e190619350e7038711154934563058ba90bae00ba664c11700a1304e23d8ba2977b0d1435a88ba97531b2468a4af98aaa42aa47cc4f31e151d161a8802e8e63398427445d7881a1b1c33a40b7816e24fa0c3c52d1e8e)))) (q (q (ReplayFast.packedGroup 6 0x38f645c8a731282251c8138e331c7a1ce274fd0610a42033445c8a731f2a15f42968e9f0e720a3418881d7a076101c011811703ae425a81dc28d093e14ac02390c683af075c15b4e8d830a3a327cac00b0c223e5274fc521117229cc296873920c20a54066819b0e6a38f418d868b04463a7c2c5858d1e1140ce145819d1fb93c2645b8a3f117e274c82c4e9f92ae00341d88b3702c634ac5da4e3d8d1622e452689411bd70ec42588de381fe3d320cdc04d0afa2dd457c802303361e1624f8784833715f457c8e4d009a2dd4011819b001a378c36d85ed0be2056c2804de38c26175c145819d20aa054c2f786718a0201cc74f42b1876217e46cb8e790b32391474982211ccd066e57c84970a4a042c0838ace81cb1b2482a40cd809a148432c857d016e41841088277019a262c4a480e512fa3f8438a88b914e63584158819b12462e5c74d85471bdd066e64d8013034a00844fd819b21e60b2c71e42b1816e25244c58fdf20662e5c49140e59292084432c80e512b21c5445c8a730562248c5cb8e9b1cb2152c6f742b181ca09dc010907913f6426c56740cd819a24f20fcd06f001903ae308840f073e2d8464640cd816e15f429080cd01ca013483081f916320ac407580471b2503ae58c8e4d04ee007402680eb001a04f4099819b06f60b5c6f58d9285631244291827700423f9c0d28b910d6a19c46c98c9b0e2a08ec1588013117e07744e98f0883f302dc2be8521019a039410890610a5a07e438a88b9117e22dc53989d3147e31ee39c87350d162e0c2c5858d08a60c6c82c4b83928e2e5c4904453a07624620fcc021034a27ec5c180b701ca124413b802113f6114c2078a2521be14aa072c4910042154c52f8e4d21f240fc6f140cd8a4215f4066893d20c21c5445b88b914e630cc726801d2066428c006849f0a4a148c76780e51cc23d4c63d81f90cee17dc37e86a30faa13a480cd019125d428e13b819b06223fc439c50339866393483082770042114c24f85250a4603942068f532065114e01089fb03360032066c5210afa418422990a317420332851c2110cb2071c4af894f0bf2392c38a88b9116e21fc77f9079113e24a4213827f03161a443ea909f9a56226a066c4530a42418438a909f0b8e0074108857d0a0e22e445b887f1012428c852849f0a4a148c87680cd1d9e03940178e611ea607e433b85f70dfa13a435187d5202642ac18882ef1e6a24ba855d0f3030a1894252892ea14b15f4726800d0c26341c2eb86db0d923bd42f850a39c9a09dc00e87390622066c006849f0a4a148c8768ecf01ca39840178f5303f243cc33b86a3030a17dc37e87d509d2404c5cb8e4b1235066e0cd81fd0475427e2be9079834a09dc00e8021059627ec840909521e60af463d807c88a70844290865920c2071c2968453113e2e8484f489f92be24a42fc83b11c961c545da818b117222fc240847f0ef234ac5268c47105e227c3c684b10d22017c83c509f8a5a09dc2be85070e720c4438a88b9117e22dc4e98a3f213e18442078a250bae434477a8378a13f09dc84d82770a5a1ce418885c70afa0de41be834503ae27a454990f30d460d7484786b5023a29c41ee86ef0bca13842fc8e79108e404c3d38b9708f6246a84dc1570bd242667a986eea12b0b5c844c15f06f9396e308840f10dd114e83081a504ee00844fd9095047618440fc85d7211104ae4af894f0bf20ec472587151cb62ed445c88bf0df220244e987d902ca059c734874d08a61b0c17a812b0f4d42560d28277004215f44fd823b03fa07e4006849f206214ac2069089805e42060ab8acea0630a348184f6f85960772290c57d016e148433f869918ba3dfc0708715117221fc53983011e2b3bfc4c543018cfe1cd439b852d06220c0277fce5512bd2ef60708af9060204442f845218afa02dc830908b1ede262c29084911efe1c5445c8a73177a14b44e88b190a4642540064521816e3dbc4c590610afa422c0268715117229cc2908fdf1fc21ce424b8311177a3df478a8207040a3bfa78acf151b3642242bd507d880e388a5dec02103fe4202290c8b7147e22e4539898b21162dd42908af9004627447be80e1177a0032290d08b03fe1484840852d13a21494876800d01ce41f2840c7390622347c6cd819b00193dbe83090811edd4256073840d20f942062be8f7f03fe0084840819b1a3d42062be8f7f03fe422c00683251b3540ee62a90589edf41842be90810e2a3dbc45b8a3f211642547be84971fe61484103903a8a431c1c38186770cf61ad429089e9068a0c3a84ac57d21164264103820520763bfe77f857b080e425277fc11701c214ac206800d0e3f0a4438f8eff005d42662be908b1e2a15ec2038e230cf61c0c84ac5dd0a553c560708119061a366c78a508b8c22103c2eb8ba9009d3c7678e8022a113101c892508381c214aa787c2891e1e008a7b7c27703fe00842fc8f6e977b1c0c5de5081809a2dd42be906121022be40118e4d13a23df407087030e2a00345dec20703b22ef433b50818bf22dd40ff82771edd41f63098ba9005d3dbe7b08f6f125d41e6008842107d93dbe11d81851c952dd623a8f6e88930cac13b81ff034a08ea0d8c98f0d6e11243a78b75036141c624b80e905221c7c541830f0b6e08140174ca18c260a3c650506985221c7a833c6c107b2) (q (ReplayFast.packedGroup 6 0x24946cb8e7900f60bd60b1858b0b1a414203dc92504ee007410884910afa071c2a989d1064a425403d88f7097a0b1427589690b32166c1ea87a10f3a2acc3f08b37063e36b40de42b1804206940cac28920f504ae06680b7128a141c0958ff9130e262c4ac8715117222fc45b8a73112a274c51f8b4716962e1c6de824b089e0f3c09881cf0f4e1fbc41a85431e6e1ce434486870e3a0fe4665412b819a02dc4a2812b0cfe075c0ca871483af2bc477f419591721fb443f8772825702dc066894520c2141c0eb812b0e2a22e445f88b7032a21fc4e98a3f1322257c4a78eff168e2d2c6de8e4b07622cf43428302832b25140e388b9117e1fb443f8a4d14e620bc0ca8945117221fc3f68b8b116e28fc45f89d314e60a541588e3d02c6162c2c68d611e6e1a3482c42b18b8e22e443f87ed128a392c1d88773030a08843ec8f3508ea401c7ec412b819a02dc4a29061038e1c5445c88bf116e04ac43f89d3147e26444af8eff168e2d2c6de8e4b07622cf4342878e825722e445f887f149a29cc41787ed0256065617a81950a8624943b987d10a4104ae45c887f0fda2e2c5398a4d05c20a5409581630a863cdc39c83b11bc626c20b1cd8d12fd04ae14a88b910fe0b84095854d02c60656340877282c722e443f8b8b0afa2be44e885c7116e28fc45f89d314e629342838e791c961dcc11087951e6a1f7454981951cce058c4b4800d092e34520ebc94504220ac40eb899112be253c72583b10e2a22e445f88b710fe274c51f8b3d168e2d2c6de83038496059422787b10f0a17520ebc211128a141c2468715117222fc45b89d3147e075c338897f0606255a0ebc715116e28fc45f89d3117229cc0108211052a069471e87d9065635840eb448d842225140e385070b8e22ec38a88b9117e123443f8a4d14e60bd441789d30a42188c74d8737053a252c6a789409177171c01082110a0e069438a87d9852a25140e388b906561f643f6cd8d12b51f6645c887f0ee6153445c887f171622dc51f88bf13a62024340873312962cdc3ca8f351cf228143f687dd042a065414282ec865729cc5268bcb13f6256c16583b11d1d0ac610889450afa0ac42e38c330e2a22e445f88b710fe274c51f832b0ce226444af8b47169636f459e8a0507621e3e12581650f62073c3c2cd2121ad19c617a854903ad0cae4e8801d05120cac0d28fdc8563141c15889910e2a28f445f88b7098e274c51f8b47169636f4125844f02621e9a158c211128a071c28382b10e2a22e445f887f149a29cc17a882f091a148439b86230c42040c14b8423108e12942a745218d021a2c399895b0762153456389b50f1e20fc0088daa891b22dc51f892512360c0e79a8dbc85eb21fc5268a7317961ce44ad8925140a0ec414f84b085630b8400e857d05120cac0d28715117204ac29689d11fb904ae14a8a4d14e62f2c39a873912b61a2c6f540cd8afa02dc066867f0dc21a6462e812b0562262c4ac819b0e2a25f445c8a731e6d04ae066869718ba1a64370867f0a4215f405b9061038e04ac158c4911e8e3acc29181091aae364a095c0ef0afa0f1c0cd8715117221fc539812b1dfe1cd474d902682571c5445c887f116e28fc45f89d314e604ac71e87370e6a0c640eb8e5512ad075e2c5858d0a8e41620cdcaf90bda17c40ad810717da1402066c5210afa03347ca819b09223d1c17a8eb28337148405b819b1292262c83080cd009a15f40e389590e2a22e445b8a7303ae248c13f8317172e28442968fdf11ea2dd4011815b0bde13cc4b3859908f61f542fb83030e9a22ea0ebc19b0a4203347ca857d20c202dc1588fe1092e075c29282f58a46101c01180db01be41e400641d7a0c202dc38a88b914e6262c7ca82b11fbe0b2c39c831105ea0a340eb42f59f2a00340ce82bd022e40ca158c04d16ea2be401182b10f0a0032158c19d051641e40a980db0bde149424b86708337033402685210cb215f483081c70562066c4af894f0bf2392c38a88b9116e21fc77f822102560a5413f818b113e1f54695842711361a42095c95f0bf2392c38a88b910fe3bfc11088bf13a6202452683b1129e1964283812b1306162c2c682f51986435c68b42f58df212043ec816502ce39a43a686c305ea0bb43cb80f5091904ae4af85f91c96088432c85070b8e2dd40958023084e03bc68b42b189223d1c7598523080e15dc6c9419b8e2a14840668f950afa41840e388b9117e22dc53989d3147e066c1588c7b0a5a409c7bd88b7147e22fc4e988b914e600343099079023a33642c58d610a86151c48d8e790f3a3a7e3e88b3699b322e4539850712ae41bc13f87d11e6a0c0a63dc7390e6a088c63d42b19f2a01342be8b7515f2008c3c280ef0b8e22dc51f88bf13a622e42be8e9f001a41e406d852508f2125c158827f19b10ac65398a4d10fe246c158891c9d3f22dc51f88bf13a622e453985071282246400687d11b2e39e483c8b371e6a0474549879c83370334290857d20c2066c74f8f091ef7127c292852301be3dea784c2951c7a22e47ca857d038e41bc2c3858b0b1a3c24534800d092e41e42928523027a04cc20389fb14f53c2645c8a73038e3e5414a906f1ac21ce439a82230d163c2283cc6130bae0396072802ea0df21fc4ab800d0bf2365c1d881630ee6281434681950fb21f7c81dd0d70f31) (ReplayFast.packedGroup 6 0x3f1402f8ae511710c0e16581a503b90a6e5b782910e1106c614d901c80f72c0403d40eb928e09fc49040b7826600ba03dc0b70a0e01ec0758303131206c44ca430381d601ec86141c987aa14b47a382110392237446d88e110b2223453988791aca133c39c85d30d8604846fa41c987aa17e4447874f0ea6313c36181d70f2e215c43a87b50392174c045814d19d9075e43f8a73168a18d20c3c0e9150639b2075c93b016e24dc57780eb03ae196403d8303071e1c5445c88c110f2061c45c887f092217e45bc8b91127a2b0445f89d3117229cc3a98d97097a18d448c89430fa2306c0968452871f0c0c075807b03ae418438a88b9118221e40c388b910fe1d4c1a2874f0d6a19642fc8b79071e24f456088b914e61d4c6cb84bd0c6a24b225ec9470ce224821c7c4c709223ebc6c98079217631742038fe713f6325453d41878e9e1d4c1278ac1127a3d1c108852d14e6365c0c390470e710c0e075807b03ae418438a893d117221fc1fc874f0d6a19642fc8ac116f209dc48b8671125909de2a984910976364c03c8c5d00463f9c13b903681d72bbc1c781d700f641842fc8715117222fc43f89d316f203ac3a787530d6a0d14650800d01d20a44838880d1e8e0c0a075c491081e03ac070855f0a510c0e248827b097a0c0c28182d71ec20dcc05f8d92897b1a5c2038f2b0cf20bfc86f438f83ae01ec05b906115de12442a984bd07f21d3c3a986b5068a0e3c18144bd809a355c4208c5c87fb3d847dd438f84f63d841bc85eb02ba40aa181c4910975075e0eb893a86030ec42fc887f14e628145c587d11cb2062c59b8795106634ac1fe884705061de41e7838e83af01ec05b9061038e0c0c18089370cb217e425e895f03ae253c4948e4b044209fc38a818b113e22e42138847213e1a4225ec5f90cb2223c25e894112361c54338c27f062e22e445b8a73154220246cb8a3f172e12343a985d519da1fbc08080f7054e062c0f844bd8bf2223c1d88e4b0e2a22e445b887f149a29cc6cb8a3f0ee61d4c3468671097a2462180c71d1316256438a88b9116e29cc51f8ad90e9e1d4c35a8345194236cc4b39071001a1844207886f191a19d433e80e1040a3f4c180471d8cb2071c2fc871d12be075c49483b11c96064c0c5889f084e1a4444d88a11a5640ea38ec71d0e2a22e445b88c1152a21e44978a3f1b2e29cc526887f0bf20ec47258773044219c44ee89208e3b0fe438a88b9116e28fc3a787530d6a24bc1a2887f0bf21dcc33f827b1ec21bbc564837908e6081477a46719cb2062c59b8d2b0faa148614d84ae8607196403d80b720c20c0c290898b12be075c4a785f9111e392c38a8221116e230451f88790ea60d142ea859910ba260c69486908a4301ec05b90610a420a544ac8715117222dc4608a9514e628fc43c8753068a16644be8d2913b916661fc84488a430c0c14a807b0bf2223c2908715117222dc4608a9514e6365c51f88790ea616644ab89410c6b123482545998ea6365c539887f0bf21dcc34689dd097a251a290c07b20c20fe45778753068a112225ecced089f15346af432b84ee0caa224c27b059627ec1ba43f988ea3ff2195c2cb066a0dd2181c0b70606257c38a88c110f222dc51f898b03ae17e472582210cb201ec447874f06561b0c4c18d290d22226c450879d0f3204946f6430380f602dc181829512b21c5445c88b711822a545398a3f10f21d4c1a29003082a1a5c0268b7513ba25f2181d061060624ba195c715117222dc43f8a3f16f21d4c5ba904c860717e41448e4b030a0c8c74c42f58a8e1a2c39a407b80f624ea0cdc6e10d32066c62e4271876217e42c5858d133e150c71982710d1a233c440884d1d9509c62fc87d11cb22cdc3ce86c3032a222c46d81cf9cd2092c3a84195876221fc5268eca82c712c42558061167d04ae34c8448819b162c2c68d6120962cdc58d875080f702dc83081c70a0e03344a2807b1ff204ac4c3407b819a02dc4a29061038e141c03d899120ae04ae38a88b9117e22dc44a89d3147e2d1c5a58dbd0496113c0e783cf02621e8441a87e1167605ac0de407b8256033405b90610e2a12444a2857d117221fc5398b7902c619fc37187350a5a01ec359842f0a4501ee45c8a730cfe1cdc43f8623030a0654181807b124a0c5c4a54195804206541954163917221fc5bc850704e20fe40b18d8d117229cc4a5848d04f60bd20b1cf47117220b40118303117229cc4a5848d04f6058a246c68d1ab5058e5a784910afa058c0ce800d0806148a1fcc8b910fe2de413888b7147e22545398507042209dc19582f50d0239045a08185062208ec0f386670e9a36f217ac8b7147e22fc4e988b914e6252c4928d971cf20bd445c8a73172e09fc18b8d9710122a8425185c70a9e311407b82bf058a0bbc47b8345198d0cae10888b9034a0c0c0b1c8b7147e22fc4e988b914e6252c6cb8e790656058c2c5858d1ac226da195c8bf13a6124431a8553002612ec275896907aa2acc0db8f6e84e322dc51f88bf13a622e453984910afa0c0c6cb8e7906563d1c75989d10a46345407080e7001a008c21483ff005e09c40df83f9124a1f4417a88bf13a615f437785ed0d6a13ac569896887f306746c9807700263dba195c8b906060ac403d4303892215f435b8cae80f7084445b8a3f117e274c45c8aa114e6))) (q (ReplayFast.packedGroup 6 0x2d647a58795166e204c14282870f5a3e621e2c6730b3a1c5449886a3042222e449c892f08f622aa108c6c50d262ea2107c1610b3a128c2488c510aa6157c7a3893d00f605842ce8abf18ae14b433986510e2a22e44608a73154221e439c8311042206ac31f8ffb0dfa183c3af820f210d0846296873906221cd455f8c5704222e0c13c835706aa1a8c498802f1c86424437e846b08aa18fc28d85d90a5606142c4814901f60f141be803105be02740a787cd0f5626d40328687162a249262bc6c51751314658c8d93027a40fa5dfc60f041d2ea630590250cee2de66ed863e95cb02fc509c0c106f5066e0cd8c5d01c22b920cdc2050d9a0d645d4819b0cf11366206873109b226a213bc69504ed146612d8f490a3233324eec6c50d2a09dc3af416182c224ea398cc5d0bad172609e875c82c324dc580807b0b922de433981611272169438a88b914e631442968a190db611d42398d7d10f61d94291835508251726580807b0e622de438a88b715b222fc4e988b914e619cc0b085c914260d4c4978db318ae2e1a2e4c715116e2b6445f882f0b911cc65808b7900f61c5445c88b70ce605844a289dd0e2a22e453988b715b222fc4e9887f0e6127765398a4d10fe256c4b4899112fe31ec883894b171611ec39a83ab1ac233ec346828513b92de649b8ca900f612445bc85a50aa6297c2918d57177e32be1a980e715221d925dfc07b0f2e19cc38a88b9117e32bc4e9896d19962e1a5bcc657195201ec3cb84910ce605844a2827b0e2a22e443f8a7316f22efc1a9893d17962d04296831106ea12ec16b8502977f1e5c49e807b02c2251438a88b910fe2de4539827b19522f2c5a0852d062232bc2dc85bb005e29641aa8b75177d32be5398bcb0a5a12446578ccb8d6a21ec3ae4cc3858622b2654c1611271284e4a989651e7225b22e4c98712fe256c4b4902907aa0ec478885c914251cc66288a691fe21cc44c14c7b9dce2642628cbcb12be0ec48464bed92b236cc4b3480d88f620325cac94320262caa5a7c26b12a5104e72784128ce7125c3394b3d8922154c52f85231aae130c81f813d026643a43b246738b6a1c3c0ed8e430ec61b3401785b5028204f4339852a8e63257c23d8a2113162cf478a8b0307aa2b4c1d886850b12192c12690d7136d19ce387873082c301ec36281610ce61b8c34a8b4f18b92da60ae85f0969f01ec43d867f169e16e45b4802f06aa1d8437f8715117229cc5ca831117ab1cdc49e4b9586ea0de475c810703aa14a4337826496eb124403d81db1bae12fc281865702b22dbe16b837a96d3044c08c8f0506f12d3e43d8d7d0eca0d54756810d0a5610340174ae59b3e1c04602486ba0861d762488525207e130a339c07b0d8a195c339827b0dde16643ae86458c8a16e423b4599803e00842cc46458d8a1d7c3b286fd1e4e175c322475d8d8a169454786a19e0a1d9213bc2771a19094e308840f04a519ce32b807b0d8a09ec1a98e870dde1d9437e85b90b4a191433a451b8ba22e0a17ec6770e0a0c3a13bc01d0d8a1bf417e86a083371bf4339876282c301ec362819b0922058462e86990d2e076c2af8079105a2b9425f8e2d1aae0f0432b867d0a52148c0058f21021616943b0875d0a05058603d819b0d8a013432b882d10f605847a3851b0b310586165882d004204ac0d2833504ee2b3c15e807702c120b600e882c833701ec362819b0cfe1b8c62e86990d2e1c5445c8a7310f60cdc43582cb159e0dd4087835513662c6e721802e93671c0415b486b8d8a21ec43589b31636398c0d781791d2219f4206802f167f0d547584b1b90f62c6c3b08e4317c52c6e37f870113fa04246eb875b0a4926ce2968ed08ebb1c04039904e83b716d45d2419b833601ec36281db10f641e432b827b0dde1d7400f84771c0e26a23aec6c510f61d742cc833513660584567487b86ae16ec3b2449d893a21ea3aec3531d0e400c37e86ff080e2e522ccc75d0b32008a4d9c6c51a0e069458d85d70cee19d4866822b081e26cc0064b1b85a218447d88b1780d200324d9c49f206200bc2dd85248a371b143ae80230dfa101c83b876083b7066c03d886b0d8a30cc28d89b30232044c56781db0cee19d428c87651e420d5c83c49b398661d742cc857a8a370d4c3b2851b134d0246048800c8b331bf42038f2483b71c1430981af212d066e03d86c50b4a0fe43b2875f0dfa1c040cd85d7204a19dc1a989fb1bb6195c15a81db0b3109660ff8259136600324dec9bd0e852bc66258fbc84b307fc6cd417b84b205ec0e24aef8df212b2572c0e118a23c3a435cf1f1bf106fe0df8f9c8aa3006c43585509527081c0c14a83821e044415b4a3d8072019201dc6ef007619e251bcb690e2928463a3837d02b22ae238ec701146e1494730871c93bb2cdc4d8cd2b1f661dc203dc07b127d22ee34b907c914341e4017800d040a366a44fc28f061921760a28cd6908339b4184483584b60c22406c27f0fa91fb61928f6115f231823dcc3ff0f7210f203dc07b12751f6613986c91ddd1ee636a84688b3309ec1fc8599159e4204555815d0606008a3dad09b06f91e5e2ae8b17199a1cfc55c8bd502163ef46c9478f89f236123c2c6ad0e7d1c7676784e88d2331743648ca88ce33d841a7837880f72c04831807a897b21fc55087b9108d114e003807c871f) (q (ReplayFast.packedGroup 6 0x409c77c40cd926a03344cf8655126a09c442b88d084e319542fc89351ac2123443f8271168a0bc42cc40cd8bf224d4445889113a621fc539887911be2d147f880cc933f233c42c899f1261234646d88d114d2267e2c38e9c91a3358424687350d1623422cccd83120d0bc646888dd10b20bc42c6859891a3313c48082f18bf23fac46883d3136d09c6526892f1fe227320cac4971ab6138a091c4130c9e105c56f865517ae00144818941128e409c48c8ed505e217e44cf83b104e206545028bcf111e21d444588db11021be42e98feb0ea62f24562812317352f5e24b870d059e31f45eb8e610a56148c0868c3318ba06bc7ca8f29001a011c7d84bd7892e1c3463e8ec70c522cd424e8ca90a4a43542038c330af6046446648d18c8e1b044db40cd9ac2123406680f8910b104c38ec64f126d105e49e8d17127e104c32786551a2e35a420b89370922251438e8885129625a44bf85870ed6223c0e48005206a1dac4b4858707aa243c47b8e5316a20ebc43e88c9074e18d46b08ab1166e237442c888d099e3fac044879c910b1adc209864f0caa345c6b48417126e2514248871d110a447c35b8005059e3554445826b126122164a18ad313a6237c6a9471d8e1a13b454b8f7907921c744a5897f0ed62a8c002471d89da1c3434086b717ae0e8445e84c1008a39ca20bc93d0826193c49b84130c9e195468b8d691a7624bc24b894507621c7449c83b10e1a1a0435b8c831dd221f444289cf07920f4c1e78a07112620c446884df168e279c3338f3709ea05ac4858947082e23ca38ec4970826193c68b865512a232246428985110a273c2a1885111a212c439d805306220c5c49582cf119a0adc00e8c330e3934ee0eb89451a7626344b38d411fc238da69dc3b11aa234ec4b4897f18f63be269dc6810d6e34ec76d88cf14d23aa44b24d519fda220c64241d7928a255c4a9894112b2258469c858710361dac44788db03ae35426c6c3b12019105e5ed89b1082e20f42384d85801202526b4cd170826193c54f8b151acb35944984b158922154c52f84f7203e2c5425f4d65928a24fc83f893d15a6222c43f9075125e357e1d88936953f1c342788497153e356e26f8e61195135464a28ad31116274c43f88df0ea23ad41d88c849a9f3c344954d419ff2263269cc95b0d6e2582694ce431e09345e2098d158e16390c7828cd09a1b0f543408ee899b308bc11a837899af1bf43af4b3d95f2145a209c07b08261a863628d7d09b31d7c37e84d90d4119ce362887b005d160e248855d0b05104e580841300f6037c49d8b3d0cae167433989ca970725b43b78964939733ec49e467397c61b6c5c144139276037c49e876f126a24e42e3807b12762cf432b859d0ce6058466b84130dba1b6c36a8a1915f2272c3518931125e240423d8cd8939727ec0d589ca882705846be887b082533661ea86010f921f544558b6d105e274c45b88571f82192c38d8a211746072c0978ae8967b336403d80df127624f43288b3d19f71dbc49a4be397c61d9266cc93d1276037c3b789350ca2251403d8673193224bc49889370ee63a541d888850a5a20c450c846b1aa1335e23a85551431332e23a89fa9953148c799852a98e306ac31f480d921e18044828907101a23fa62bc92f122e2cb44744c5188463f6a5f1c55318a12efe57c852497531b3c6384a9195f23c5c29147e785961f9a509c40d10dd272e60f863f177e08ea4e4c13702820322204c2cb21410f1620389ca82c31b341aa876481bf24ec0b0807b01be2a4450985b90b762ea41e284090d4e2afc36a80e1005e0d647b089c89753066c0174a918d4a34e2509c16101be01ec50983c508121b545484b998d962a461a987649427182c36286931c2e422c33b820f040e00bc416c35b001a191624f9068878b377403d420f8c16175a06fc16100f6037c2dc85bb0b4a083c352873f0e8226fc2b082310789083e03d80df02c216d42be859d041e1c5445b8ad90b333a74498451b8c161b1434985990c8a19dc82a83e720be0822107c93d092216942da85bb0b7215f438a88b9118229cc43c820f172220b47a3855b157e09e41e2c47715221bba107c49117c6083c2968d930976140c06080bf00ea0abe1bd837704f20d0a107c7350a3600bc33f846b20bd037e0b08aff02c219442ce807b01be1d8c37e86ff0e1e1d9436a86db0d9a1b74365863f041e24f43b286cb0d8a1b3435a870f0dfe0abc28b8af9078a08d46b445178a4a02dc2f842af830a1bfc38a88b914e6284c28b8311055e1ce41bd852d016e149228bc37906ea0b3461385250a56044c28b4a138e2a22e45508a730d4632b48248a130e720a842a1891a94270c445d4420f970624f431f820f0e2a22e45398b991632364c25d903f189604cc5094b998a5a2e645d4c02f06f23f941ba4b838aa6297c6c985f1162b04cc81f420f83563d1c5c840df927a01ec0b0859d0422083c33980df06ae0d547b58413878a2864291847508e6104a1e2caf90d5209e4547802e81bf083c03d867302c219442ce83c504220d5c1aa8b1b0dfe1c0458a85250a4640fc7278d910356068c00680df005e0ffc0114b158e021bfc14a8715117229cc2968c330e720c4458a82bf193a26cc273903f085a14aa58ac9310e2a22e453987350e72088c52689390d0e1804497884b1a82) (ReplayFast.packedGroup 6 0xd3c6e7480b901632b2654c0211a3d323e0108d34990b12e488b4b358e1a2cd2348c6011f810c0e00e869084eb09d418140b98c0a02e2641c27f212528965128e4c97ef12447954b3985862ce25ebc613191d190e20c8642979f0a2c7c74bbf805a3c625b9c4191b1d0e4e1c98dde96c708e47014b0b84fe150c5858b96962b359c38a4a9d8b0e2dea107c693041d2a4601a81f094bb25144234615873a1852040cb010101090e3798c6b08ed020606680810e1a2974121808101d60b641678a83927a3e0c858425792ae1dac4b040eb8e1a2e946688e430d9a03aa121c243010302040668a83059e095c08f8a1b0dfa1bfc3808a9113f615542919085085e18e2548c2b5056e06ac03e8bbe950f068c70e4257819a020454182cf187e286c12b86fd14d22afc2bd84370c712a0e0408a83127a03341788931125a24bc351891708f6033408f831711d224e402f86010df61f544018849164a0a9c5438901030a0e8452d86fd0c792a0e49e8081019a0bc43518d151506251c4a1901312a2252c3b5858719f92a0e49880cd01021a8c68a892f08f62a0c54882db0e4e1bf437f8b1504f62a7258acabd0a46149484287fb0c72337c55f86f10f3e2c0e13186d295232a4454ed11f00092a4652d827b05b21bf437f8abd0a4614943fd8c27164e0df47ad86389507261449589930a860c5c300899f0faa0e8442488c9165a1cec47e867f05b618e437e872685e30bc452542dd89fa0b72525c60b0d2618e431d908519c10b7616e872a87e3182c34986390c7642140d581a31e510bc6305869303c718e431d9085034e067c794416fa1a2376c33d4081810224f208fc4fd19fd020604080cd02de0afc49782cf05b20b6c52289370d46047c8098919120606cc475411f8bf2047c48e8a91120d075e23d81b38582294a0bac27b03c607940ba8f4503660df411b8c4282df24dc06680810e5613c40eb8d65125e24c408f86a314360bc437f816e841b09ec0f181e502ea0714130825f0de217ac1bd411f8bf2047a0ebc70b1a52083208fc47b1a920fc2040cd15010103ae24b802f027a050420b852a8103020412b80eb057e0b6416d89350d46047c8208543150503ae0408257019a090c0eb897d12ae251c490896501d617e423d8cd511160fc623d85f90f92273c1d8826b1f9a188435a8efc83af075c121c0cd1495075e066808104ae2a7437f85230486075c49e4243927a2a7c4a0896112a6246c121876b0b0e05241f84a9d819a1c9a0ebc543023e075c13d8407081a11dc379866d0de1090e4af894112c2254c08f83170ed6161c13d873904860dec46486b5068a2a7212bc0cd14360b3c37f870d0e56149429184ff160627ec203842f08520ffc37486f304ae1b4a03ec047021201f2581c9b3017e40fc09e837695bb0ec44cf4a9f927e24c477c8936810314b404082bf059e0b6416d86a3153d2af62738add0af5139e21d84e681030334393870d1aca0334040827b05b22af456ec11902260df255ecc5d0af6139e21986f28103033429684e70d46020438682670e4e0afc54fd041150625f44ab89471242242c2fc8a91862e2dca541d041023e2a0c4a889490ed6237a541c0050ed62a0c7f4898d1a8e2452541c3171fd1047e4af8941023e2582040c4e7019a005404082db09fe24b4392800515063fa44944a83925a00143518ff5223e3aea040cc330e561c9c27f86fd0dfe2a0c2bd87311fa210b4364852b195202dc04080c29507056408c811706ee0df4061908f04e640f2273c0cd059e139c3954a69866e045c4d944e7819a286c38687010dfe1bf41678c330a5a005427f84e7003e1a5c21683c50e6243442958ca90d6a02dc0618053125e24d4498847b16b2212451f8a0715b229a440d826b131929a67f98b02933f361c25548df8bf20014778894112063b544a388eb07622b1437c8bce819b2c0406648d1925624546348bf6914f2b544df87ea910b0b04474486b8e1a125c29285231cc22cd2314c25f0389105e730862888270b3c78d43018922154c0e4c4f7097506564fd8a8306ed05be00f8021080e15545489102823f1dac00240cd8826105c56f893f127a104c32789370826033458a911f0826033408f870d09da065208fc92d0826105c0668b1515be19543278005059e05bc49888a7092224d42c381c91c9a2c644358523001a309c09e84070516047c1bb416f8922336c03b84fb1c4e44647a340cd819a05bc209871d08262a7c4988ee3125d05be209871d082e03342fc8413153e0fe432c8655002a141c0b789431206250480983d515ba09c448c83011056215c6e284cd11d60214691815f09fa0322138c2cf13f609c20b7c413153e0fe432c82f10d461d3449885f90caa0f5449783b108f62b7444287d502de212454388fe8e9b195400a82db02be13f406485f31c520504888416f88f60ec42fc8dc5105620a443f8a4d140e2b645a2862116c609ac7f58b2b0a9a1ccc3a6816e910b239c472844184fe064422042f1859e27ec17889308b33057c27e80c91c5205041bb42f19be617e449782718762048c13e87d510fa21245028e8d095d048e1d882b7056a014c0c28abc819b104c327841715be195444285f9019a1dac4858957128e3b8c4b2870d17ae06547f480eb09ea0c5c5b982c111e503362098885024603344a18941128e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fe02780690e1a2fbc592864f1495020e02f82a6809f01a41cc8b01030e013c2be82670b6e125c3868083053602542d9893d126a356c0bf81c11fa60d3c139829104ca303417d8dd50ce210ec5f042fb869e1c3424b841705f60c141ba85290e4639842724417892e1c3414d87090c2a328c3918c8685230d3c35a825d05220c44800830a82ff0a3c0178709069e09cc100817f04ca0c1c35a8311052340e4597874e810701a41cc804f04ce16dc2d9870d092e2b6c3278eab0e4e1c9426b8051001a3f4c306834f04e6338c66f86f1077209743388c272059014614880e9005e014441a81150105013e5808187009e0e7649e892f126a356c56b404f80d2099c435870d092e193c393804f06ca0d441a784e7005e15ec3fd9082830f2c040348497030e0e7420b870d157a003220bc5b70b663d8c838418780d21c3424b8187157a105c34b908b0019105e0348497187a21aa1ccca6f00d1013e03484970e1a2b6c6198645009e025420b84e90a5600340708399072215ec21d8638809f00ac01480e7001a013c105842d2059061e0c39070987b15ec070852b081e003259acd3713152cbe5708afe95b7183c75b4835906a0c321cec611081e3f4c3648da087330e741cc8ada965b257c47d90411252262c48986f903652bfe39c873718f61a047ef4adb892e2cd42954ad7926e24d464c8e32957b0a3c6624ab795ae2d1a45dc49709be138c73088ba93b72afc31c48d18a563b6429248bb83da14aa450c49709be3984291449f88720f1a138c6ff0e4d01a6034893084b32adc39c41239b0e2cb2034c713027201a445d828918560c8c09183530e3e3bac1834123925e2c04034812312fa26144c185f904b22af44bf425980d225f4389813908f622ec615849f114206bc0108270824711ec45d82cf0e2604e41448323056e014c0348b0104b223442a18b59109228fc0918d411036263212cc3231856127c45081af0d320962468c98b024717e409148bb8e2604e44ed88bb160201a449788d112fa26144bf8983157b1adc68648d188f624f42a189371df6322459148bb925e24d40348b010e2604e449e8543114224dc2fc88bb0b0e234245dc54313812286580827b0caa0b6461e8727157a393437e86ff07e23df42928699064a039c450473d86a6083e39e8dfa80d31c4c09c8aff15b630ac19182cf034606ac3278eab0dfa33f403485e71b2e03a4353863907720032034c1ab0346083c6b3869311760034034802e95b71c4c09c89db15fe2b6c4978935127a150c3278939127e1adc3b5881b1b06237437e884d165e1c9a56dc64f0c16083c3498a4b0c9e09ec66f86f291770ee47ff90028e3f1c2c5ad461585fe381c29486150e11127e1448613040e36ac7e786c7005e039c18688bb1c3d023e23d8ada80d303a424f8289005601a404782b31b362abc6cf408f81d2127c02880990e3d01a6034808f00a136ae36482051f9d367e074849f05123df4322852b05ee101c78e4a938c160a240d18a929b2f387c01180e10bcd360e23d893d1272150c5768a9c9ad30a2470f8e21056e06ac039802289bb18fc026863a87af0f5c26e4d678c9e2c2a6b2c5bb1aab0d6c3b149db8e1638d472189db005e16ec668414d8a8a05342e9482d86b6039c0ec80290b7620b46a4c40f009d34963a9874f068a1ad465048718c2221c21f8c40d21061cc20cac0810b4e168c16785a50c9e1cac1f885e10bbe0654139837b04c61bc20cac6d306ba0652453c0810b46229c2d282cf0b4e00bc6b282730d921f641be89fb07f2310261dc9fb06f92e5627e8e28827304e449d4b0b8c16349209ccb0b02712c9632783f082732c9445381391279065632782cf14361ba438086a7032a2afa09cc13901022e542e1846708b20b3c61d864f1d561cac63686e90e0209e43538d5909fd30ee4978b95187504e64978b95114e0b3c040814502720ddc19b89fb1a9230ec49e4d498c9e3aac55f86fd0c72421421b906a987724d42a18a9e972b35540404b258102246458089291aaa3fa4002865518792c2e178893a8a3314647d142f19a920a545858b9505e217e43008d6885e3169c2be8d670dee17e4300892f052a35ac592864f05e224e2592c013052a262c4b388f5062e36cc42b8aa1164a30ec4864b959a9215f46c18b949b1f3aec3924d839a9215f4497827f1f1224c26b5c11f02be0b6c27e8655002a38a261dc65502eb0b640ba8dcc9617352458582950bf2180461d8d699292252c32782f0987717e43008d55160215f414a8c3b0c9e30f417880051322264c3b5897e9877262c4c68fdf12fa2fb418b876b18761ce261ec2d904f631b42e181451879359e57f8afb128930363788c0d0dd52c2e5858d4897f70d547604b0b8afa2c2c5cad013172a2fec42b4b0b960235544978931126a24f423d8b0b1ab71dac49f4d558b7216ec6a9c02f17ff1c2c5ff4d51802607926a4c0811275018603084ac81f31dac07c47938d7e1e4a68bc4911a2d351e3b68e009a771da46cb4d358b8e3e1239ec73d1869345619b8d148a2711f42894d298e1e3b1256acad5182a1faa68fcd6b144d18d63b586348f271dac3c94d17a18a12ea28dc20f0a351c7e074871e977b00745de408d8e9202323a6c74d023d321e1a78c868bcf0a242f340b18aaa02c239ec73d1bcd345600e8f3a99fb) (ReplayFast.packedGroup 6 0x307a060c9c7016e065436285a50b7616e40cd83550a3608341398bfb0dfa22a40eb8b7518b902fe6ab83c10cf210c412886ec816f02fc06084910aa6148c52f816101be033405b40df82c2297c1a98e188183065449d80bf0182160c4e540c183aa124405f85530a46297c0ca80df02c232bc05bc22d0d963f5c05b85170eba11d436f80db06ae008c1bc8335018108b624885530a462f8c3b28069164d07560ca81d5127507b62358b6683ab07542ae81ed017e03342ad8f470a5a09e449e82430cfe26820f6c19503aa156c7a380bf06a6037c13c87650ec61b2c380847705261bca0eac0bf0922148c2928e6103aa065406f81ed092202fc2928523045a012c1478c85164e43743fd84bf06ca09ec1b48503055f0054061428f892202fc292819517221724060c797092214943b286cb016e1d746c984bb01b6312c06082ae845b124405f8caf0a49068630781a10c7507b605f816083ab1c3c45084e909de07b205fc1950b72169405f855f1e8e156c23b89c704f208341aa905f16c62afc11683750cae075459f40bf938e16940ca828f0b7216d4366820d04e60d540eb80bf0b3a2afc6eb8d92817f124432b8b751a2e140c16b837b06ea02fc11c889d09850a3e4e387970b4a0d4c2dc85b5041a30141478701009a0a4c21c859d0d650a3e1a98195092209cc6c984bb15ca140a138c5bb0b72065406f802f041b1b341398c0c83f7231449641f79aae19e46ab8e2d0cf9075e60684910dde013423b84c3085242ea0cac1950e16390c6a941958b760d5c6684187971a1d3a074c1ff0d3219da058c9611256245447e81b31319020601d80b10b4a02043858b52816b0b5450040b1807601242d080810e1a168424b84f109c60cc4392872911423984327865515f214ac0fd88bb016a17cc23986e10dce391c4588708812f04dc2f9407f8c02199a024c03b0e2601241788917032a229a024c03b00920a246158323059e0adc03f8097002601f41868eeb0caa083204bc11f030e195400a407f859e01fc1a8832318563aac17d81a303561bfc03e8af90bce14a48428d6680ff0c8c4d3837702be01f2024c03b1bfe01241a8834f00fe014449e802f201e24bc23980970d8e134c1cd8068812f24fc83f80b080ff00ec327802f08e6168c0348461012e31ac3548abf15f205745e1406988e6168c378827906d22be42f84049807637fc03480291ad6012402881d7125e01fc35a86c90163251449b8d8d10fa281c569893080ff01a4024803b00a200b40148d6b1bfe24bc0eb83e104e601fc07480b10cfe24fc0fb8375057e0b7435b8271051e06dc0f3826483ef24fc33f8f6116c610bc0fb8265036e41fc138c271126e2adc6c6427192d23b744c341f784020bfc7038528816309cc37784751ec219c40ae85e30bd2008c0fb80b080ff09cc62086f11ec219c42f585e30bd21c940fb9020809309cc01d864f00922aec12e8f610ce20c1c0ae8701157e310c3924069807637fc03f86b504e2014400a893d060a403c1ce802f08e6118436380690daa1b740268f551ec20de41ba815d057e008c16e80b103ce24bc1cc828f928a185444b8c990ccd02c68178ca880d300ec6ff807f04e2014400a8305201e0e7401786c7128a1184239893d0d6a025c635867f051e0dd415f82dd00d2225c33381e7060e1c1c380852301621c92034c88d126e2d3c30a806885bb1d644c3428f8fda0db45b1911d0e4d09c601d864f023e004c1068a4b0da611cc2d18461012e2aec6358f6102eb30e455f409784f22be42f8852306e209c203fc03b1bfe0124028801500fe0b74182900f0c8a025c612802f073619fc3718a4f0b3205d47b0830706ea09f414782bf001a393c6fe83c9125e24fc4a283df12ce350420b43df8eb21adc7744175804215540ba439b88e60f9c0268af91a8617c41ef815d0f72008a182c74d0b4e0a4216ec3f907fa1c14383900f07e2013e027802e80ff00ec0248dff023e403c322807f012e309401784730de21ba413c8af90d6605d66a183ff09ad01fe807804f005e11cc26986e880a319540ba82dd0025012601d864f023e004c1068a4b009211d47b0807f0dd6014413c886d1d0206b203fc4751ec21aa455f86e515f205740708dd7023501463278bf5060a18ea024c6f10dd209e43538abf15f23d840ae80e1023617c42fa8377073601fc63280490b460142106c2d9041a37321e3c75315c21cda17ec7010dfa08144dd40e9840a0fe41e38c7f05fa03a424e43c78d2e31741e380e11f92127230ac881111a3634805449d99421274006459998b22784005802f09af0f7c6fe44d3977a317220bc47b0f01075e4b6895f131624a448981d711f50e76015804f0da50e666448068872b1bfc707852483ef274410081f71a860032182c395077d0bee08f82db02be13f4714865300290a4616d815f17290a36087837c830f0b6c2cc417f8c1607fc34e867a81d72be47be406992de3b744c6404f809e039c32281d90019013e014802b1a9100ee034803b0b6a03aa01dc03b16020e74034870d17de2c040278eab150500ee57d8069009e02042db85b30e1a125c0bf8bef04ce061c1678c7d14362a8c269802f00761c14146800d081e1274868843918fd00ee43888a50d9209cc006806d18ba325401d825b06f5061e35190411f06001481388df1291)) (q (ReplayFast.packedGroup 6 0x125c33b867d085e10424ebc49b0932003243ac5f91319185603a8119097d116e23e887710ea213453988450c2a395c7548da708b6143a2b9c0810ae60b641948c35087615d40898a6493a32c8c582429386120a4c0868022938f13dc4bc84bf1a9a01ba4ddcf61061126a65018958934311f46d284ab1cae017402b8da8913f081c44f43478d860d1c3a846038c0634424bccf2d1f25237e31d863903562a22468c079117715a425f4237846e06ba459c7071bd11d161a8830684b73c8412d8744883f0b2c64f89fb083d22c60348fec915314e47db48a78d2e11d437448a19ec20d441bc489d8caa13ec63c489792ba14e44bb488191de241c4a981b312cd21ee2d587648f87062c0008dd1054203fc3e148718a661bd453988451d52197632e850c90d71d3c1278752905b0b5c53c40d38fde1dd406981f08ff735dc5fd802f0b5e3b0a3f6c93f1bc224c234dc60b0d361ee639f8639086e230a3b3c4390975075e0eb84aa8ebb003c57447598d36182c6794723949a34b442346e194821c52367cd271736174a359ca770a5a1142350cfc500be2baa0adc52f1381031603a815b018919ce167872a8cd704642bc4661886210dc2f8465389f23532322c9610a86266230ac4d91a9625e2304c6f9058a0a8a2f3c339144d1726386874c8b873d6425f43f587ea1ae4332451389260eec2618b630c7d0fc638d89d71c8100de5398a4d08fa369c39a84ab044603fc2128b370efa006c3d788a3149a11f42558425108a0ec41d1868f07e2018c01b8035108e197428943f1949a12ac2128d3f07e21dc22e0c5870afe16ee49f85b9809e24ca2dac1430191169671c8ad28b3b13dc6bf45998622061a2c4ceaf10ad117643288cf11ba143428780f908b916164b2896d0a66258a2c1cff11279157626182ad0e11146e634804f09a7134c1cd89528a33326449e45179b4a12bc26cc3b11315135e52189ee89a70e6c5c0449d8b5a13c4271445d8e6a1ce420e845b81ea3d32221cd1312690ff61fe8c64885314b4704441fa192008a20bc4ed091e1c343308a9687fb00ac0a18ac31ef10116247870d09823e7c0228009152e416c27243f9849225e44c1852f12bd0fc63e582810d1e182442343d982860f5e2e0804f0b850e7613a802280f7013c03d439b88fa11ec4b143058012026a147c2c505060154152423390fe39040c5869f14e617ec5e58b4118a20a5c18f88470f2a346c2a7422d88b6119c2f941db859e327a066c47d12f502de4968e9b122d01a64b083b11319013e05b808100d2013c2d281db005a1b3c066828e83b7013c2d28069018219ca09cc69911661baa075c23304720de2066c40d0d9e013c2d289eb1c0e03ac2958e5b0bb901a649d81db009e169409c80cd00d104e609c804f0b4a0c14554822d005d0c1649c830512610e5645c8fc4860b076c02785a502723dc437f802f06ae055c43d83d9060a11ec43d86b5009e055c1ab811d0e3624b430088b9117e22dc45589d315b21a8c1438ad11202406c51083d71a1d0d0e0d389f0860b0afc1bd86df04f22cf213bc6870d121e52034c6cb00d21d920edc139009e16940ed8b99005d076e02785a506b6039c6b283950dfe1554292419b951a00ba09cc04f0b4a0582027c30502721b440ed804e82730c144e386a0809f02dc0278305033604e4182827713b90c1618285b50e1e2e943b18263045a2c6a182c0b70102013c58080b7060a0d0c09c439982aa2dba1a1c9c707350c160278b01016e0d54366827302c21d84380839d0686013c58083550d9a1d8438081610afa02dc09c8399126a0c1423d83f9127619443b78cad07e10fe61398c410dd63d843388abf106a056461343f1a0ba1c6a1cec39d0273272c09c439d8646269c643837901c20b3464a4343809e2c040b0857d016e0e6449a834306090e665c1896a8687272c4ca8ee513110c164ae876f12bd09c640f84cc809f0c14027870f04e22762182c04f0e1e09c4182802f06860e641ce8141105a28941ee8a3a873309c44ee834384e2013c182870f005e1d8c116c497028204f41168a3a809f0e641a18271060a013c367828f8ebe103437e86ff142619f4147800704110f7e06b816705e50f161ab90ea87330c145f8834304e243aa027c35306860f7c37e86ff0e02013c3678ba913522d8c1e28fba809f0e641388343060a013a1efc27106860e763628766873309c44ee8343816e0d0c1ce8138868724c41ce8b010a0e0f6449e89390e2a11ec45c88b7149a29cc44a893515b236d42a18b590e6a1ce4343868901fe26d400d883b0c0222ac1a1839917d22dcc4d18f4d03d61aec33543d9816e24ba1cdc35307350e761a9830504e20e6e3b187650dfe1b2c01780e7072a2344201852a873322dc56c85891b650e5e114820a86db06a416882b486870f642c28d3c8663255c1d8897c860b09c40b042fb93e2069c011409f8a8622e445b88c1152a293456c887917922d6469e8cef0ba2174c221809e84ef09dc368851885e30dd41bd8f6113f608e40888342813f048404f8b9a85ab09e437540bd86f202f41ba422d845a14aa0fdc8b9154207ec49e428f805610347694251a19e245a116c45d072e2342106c1a31c15075e211841f0ba1075631d86ed04a2376a060c3550da21d9205bc0c1016e124436284d8832b03a47bf40df8356) (q (ReplayFast.packedGroup 6 0x24020dac4970e1a2fbc2478933012a044c59683f908b2275c23c893501621dac2c084e7016234940da874e83672cb405881b3062e0a6c47541b5885635020d9c6a3026a06cc0028ecd04b106ce3b5825711e635c44a341359fd23bc204ac48f092e126c24c89d70e0e11e438684f1148a1ca415f82d90226193c0d9809507ba04d42d6802f0ae61a8c21781b5004210441818370885f1a8c01789d70e0e11e43818c91085e0dc64a286fb125a200c462413582262914278848f092e126c2708e71026a17bc2f984750dce19ac5384095891e125c24d802b0b5211cc04a84e10be617b4232837102ba15e421d86ee836723ec0d9895e8ae708041a7830f1e860c1a0d9c929122606cc4c5456f8b7a1b2c5d2428d851a25fa217c9d71eda10ba27fc0d9061d116622c85bf0b7a354a22ccd7d08b23342146c28d12b511663658f04851b23dc4ba88551249048e1ea89f91655044e2b387b902261954321828d02460d7a22bc4a308550d7e251820f885624da091c1230226195400a826705b60a4427e874d02861aba091c1230226190c1af826705b6083c39f852d08ad0d7e2b9828d09461ee4089865508550a3608986550c861e5a107c6ab0dc6295c639412382261954321812305b60a3439e870b17fe1b5401784a3151a1f245f987b9041d048e08986550e7a15bc3858bff0daa00bc365876109462a343aa89d908be17943e4845917e61ee427f872915460afc1af90050d4615cc3a1867f0a5a048a36acbf302261cf438584a30f723e1c6bb86d50f922834107c6a3041d1f262b786430bee251466686950d8a341433a47b98ace11f42b789328f2f0b3c146c339051a1d023c2c90908fa24123aac021003a15d43c2472b9b0211a2392ccf11261179634a8f228ae7190c49b456f8f2e0202215c917120224bc0d988e886d7220448e429b923225044a48a53120508c601580290da504664879009120d044e08c8ab902262bf2107c93512620f542e08b6c8227046414d86d902261c2c3b083650e4d044e14d827b0c86046434a86ad161226fc1078c1705362ae408b8113021a2d8c33f823114361c044e242318a5a08c44a28cab09a6211c42b8bed0f92273c56e842b135108c613e86a3106a0c24186836506a2082c3958007013608c2107c11905361ab460b86430d2a2c24386872714362fbc1b2820f0d460daa2b5c02f07ae1b344f142dd86ae0de214dc2dd05362fcc392872702321ab460b86430d2a2c2416d84fe8537046434a864305ba1c9c3568c171572044c5848b630a5a1aac33f82db0535115e54f893485370de422b908f0e4a0a6c27f44579606303214dc3790ce222840178c6d0ad611e414d809509d2115c4f686f08ad724dc591892e89cf23744268c5682471f244e78623024610aa1b7c95104fe24aa091c123124a27dc48f412386de243c47285fb02450dbe0c8822511e227dc47b436b922e24dc48089351a462b1449740cd819a258216ec1191572045c5b18701138a0dac37881190d5a305c4df870d0c861a54584870b1572044c0868b630cfe0dbc38582dd0da6098c1bc436f89a632ac32189450ae61a8c3f9881f18510dae08c86ad182e26fc321869516121c2c3808ab9022e044c0868b630d5619fc23b89c505ba15cc847837885bb0df4386870b19560b6c3858ebb057e1c3438082dd06f20d14847830d03ce1adc3aa889900fd046608c873f0e8232ec273856b0ac215bc506870d09a61c2c655852d0c8630d41b5827b06de1cac49b86a30e1a17e43f98851103e24bc256805312621c34265808504630abc27f41198e7e1d0408c87250f72008c11886f30bca090a3dcc72706d6139a321c64f0d4a190c3dc86fd0e4e0dac3a047b98d4a193c3dc46438d4a193c37986430d4a193c37986fd0e4a1cfc2f284e70485190e58988c283df1c2c7424027889607bc3f88839004e165c32149e184e60d541bd4875877618fa149c43b16c60a4a1c5c38b18291ac635a8e6e8d5f057c7c6438b86763c0a1a0c605108e05b4325417d82fa18a2146c33915721ab4371828d11990cfe358833f06821abc1c546b18e821d0c3588c1480db01b400648078b5e3d923fec46707ad1d6630586931a0109c64ef84370eb1019e13887f2806702b4057803300cd161678b8c5e8a17362c39a43a98eea0ea44da413d8d2a04f449e433185120c3209ec6c5127e1b1434a8c5d0d2619b436486c7005e1a5c1988137028a04f436c86b5068a0d441be82bf0b0a1a8c4968875119e23243fe8a3f100e1d544f489370bf21f5c23c852b118a0b6449389770a162b2a43ac67f10ea248c18b8e9b0e761dac2968bc312f921d615f86d70d6a19fc43a89e105b2249c18b8e9b0e763fdc2968b6893c319fc4f0867f11fe0c5c74d873b0ed614b45e1890a93c3245c4eec317148d21d63b48a1c8b0b1b6409b837d0d6a19fc1a282cf0b0a28b45714585826e051409e852d0236408c5e1807907f10cc609b81450db21b5435a867f16c6408c5e1811506220d144f0893d066e3d841af86a30e560cc44fa87271956227449686ff000a130c4f783a110ea1cec29985851db625f243ac8c9147e1d5449f433187f2277439d8257119e232442689ef08fa1f5425588750ed60cc24f7c9710ed625ea4f0c311068a40445ea88c9147e1d4449f49dd9cde24fa217c7030932) (ReplayFast.packedGroup 6 0x2d0c1f58775088e20fc2384225848a24dc0278113044a139c499893d1272146410989f7125d091638589a90d4508961aa8357005e201c0cd847306ce3c6a0cdc4f112621d2427884f70a3613f4122819b1056215c4458b2b0afa1c2c027892f126623a41ea85930b1e13340438a5b1202003c1f483a31a1e2c3a0cdc24509e2066c49682250e9213dc28d84fd125e23a413384291271099e02789331156099c351833f127910a6349860b204a201c56f4245926e13c427b804f02260914526892f126624f41d888a8848b044c3a4851b009e215c595857d15be24e4499892f085224f20cdc2250e160d641ad819a844b091411244298a720c061d886811f6e220c64042678a72293453988ab050a268418c86890e750896496822509ce13f427b870b009e044c133899112ea256c47b85390602193c39382bf1ae23aac4924301930e326474a4267844a13c427b84fd0b8e099a134c8f100be2552133c6010e92146c13382690d461c7c48042698fe6207c595857d0eca1ad43c0426782261c2c0278267022624f44748933125e14e43718a4d1f6e0ec438e872684cf18043a4851b009e0b3c35187d5109224bc49e89171a4636bc499422589ce1d2427884f70a3613f4385804f0b8e258c4a988ef04ce14e4112864f0e4e0afc122892d1ae23aac48e42459c6a0912133c4f1022625b2122c80719a1089664c89d08427099c64c8937127208941228213127d091627b8dcd12023ddc4e789dd1af1084e474822509ee3734480800f0d6e0c04498870d13ae1ca448b8045057e064466483a110fa221c41188930f12200c0dd807f03a622b4109824504d21fbc3fb43018d6e402476d88910742207c18082eb1265089649a85fb044a240432a82d904b2290c61f86b51262169449f4225926a10a442b8573127e1dac1124573809e1c2c4998dc9126213b42b989d70e52277649686a3122e0afc4ee4429926a17ec43f8845085239043108b7f199e2d143b5818503120e9448b893f13ae30ac0278931036a24b44998cf119ce14cc287422591b6222c1128a9d126110a649a85fb10fe29cc2148621168a1cd46178931036a0e942a489331ba6013c2438c2d127d1b8e00786e2885321fc53986210e6a0e8421446e391161b8a133c937127217ec74b829104ce24fc49a89310d6e16924f6c4830b26022426540378a7200da126c64b049a191a2b9ce350ade15ca4f1c04d0601275e38684ed1545273e3858e351ecd00f62bf8533117222dc4608a7315b221e439c8223108a120c265845b0ba6211c2878121007a2cdc1738fa48f631a245bd8dbd0f622d2a4e3c53f18a526fe36686570dd526a660288070ebd1b7e0ab86df08ea22824c5c47d076236fa48fc539011d095612a802e91cb1bac63586d291ab287c40d48c384f23cb223bc43308ed22d62cd8e5c913327ec1bb837502ba221613c80229103201c3b241c98dfe072216ec15705b92146785905f100d20e656086c11b451f261d886f51c8a1dcc0c88193031634ac3c68b37084e108425883ed00be00423dcc12502a11e5e38a8a751cb11d563608a348e9b057c416473d96b212ac69f8b288e2731f400646e38d22133a36ac4f115151b4627b8a8a8d5f183400644cf87aa120c4158857099a285c0448ae8852313dc6e68cdb002a0a4201fc859111a13242678ab3007e2d22337c18b097a1f2a1c6c54d00ba0e3224cc719117229cc2a58499084a1cd2313c6270955190e69d9058829f04940a745e58b1a04942e945c98b1a392201bca4d006e36922dfc28300b20a9225ec6f50df212f22dace9b1b1230822cec1570be1161627c84bf1c5601aa29ac5f9024502fe36480be892b1c4c04643f580e214d20c1c60107e903b614581828093013c0244071892603b2006c0710019037606e800c81c7038c006406b80d60032076c4950019011e023800c806300c40064009801203b2003c00701d9026e003809a8a6f11f429b83ad176904460888107113d099610282648ae71c2c5ef45719aaa00ba29ac569138d060e0d1818289cf1c2c66887610da2201a26bc8b518160032252caf90b090c3e33f840f0cde386c187830d068a0c441e3449b88f6235a24cc47b17661c62232c6f50e6a1294310409f916e027c51f886a88bb01dc3f582cd11aa3cf460b445b81f6040c2e944598dee0f5423e8857111636cc50b84cd15a6192c2c9803d049a2f4a148c70d05b6057c14885b50b91110e2a38734885f03444db43718e8615c429a430386a60dda14dc52f07622c8212fcd33130906ce0d9859c84b3195416c8dcd04f622740168c0c844b2dec5a5857d07923de20dac9350b8224c20d9c3010aa62bc20a6c30d106a082a09ac25f038502561338094816316ac5d24095812a125c247811307f211644eb84790e061c345f780b10c9e053448f8921123624ac4948fe90b022bb409a8b7b1a4a24920a6c113127a125c2478459012a02c424c87030c9e135c0c2870d0e4e0afc49f811307f2275c23c814d1f0624bc49a8aed036623c4475858116f6349447b41b395da0894351844316f6349449c414d8e1a2fbc7c180048163123c04a81130e1a2fbc596847908b202c424b83f9126606cc473892112363fa44918581000a2fe422d884d029a11720d9c4970e1a2fbc2478933012a044c23c845907f206d40d98257910a)))) (q (q (ReplayFast.packedGroup 6 0x26220a9c52d0d8a1b2c36686d7100e00bc2f88153157e2972066c4b50d961b340178357017e033455484f0819b10bc06642dd8d9a201c16e44f1809e1c92262c52712ed12d606680bf0162013c392842e88d31d947828a8f08e609e41b48f2d0be110be13f88aa84d31d847b4875e819b033449c80bf009e1d2401d884510122a8418b827f0d8a15c41f784690ec22aa48758881085e1bfc2be85af20be09cc15f83930bb6177c4df82a309760b5c28d8269108e14342fc853912b111a61a283551842201c0f38e130ebd10be36290eb11021f644f040cd852a03343f489388723182c4dc40cd817e03341ab8355005e201c54784730d9609e41b485f10be63cb41c88cd70c7d0e468539085072211a2066c0bf0e5a03340b0876505bb1b2c01784c505ba10bc31d42dd82ae198402786dd0db60b742f885f3096a19aa262c63f085f1bf43b140cd817e1d24550831704fe16ac2d788070d9a417c13985db0bbe178c1bd82bf0546014c066863f098a17dc27840cd817e013c01d8809062e09fc1d083930ae2263c4ba89690906367438d40bf8e5a00ec05f84f50076013c05f861b09f629cc18b82950ede14cc4c4873b0cfe0334217898f0fd3182c362867710da16f63288e24885f29cc18b803b009e02fc30d85330e761dbc13f86870d121fcc01d804f017e186c13f843f085e0d143f4442f9012308456581eb019e10ba066ca73062e00ec02780bf0c3614cc39d876f101209fc066898f0d0e1fcc21f85bd068a308456581eb019e034476f45bd8d961d942de85268fe73c143f4c7f30fd21d8a3f9c7f30d9a2ff4293c52712d51fce3b087e98a4e2f72066ca73062e00ec02780bf0c3614cc39d867f09f61dbc4c4860b019a1b1487586750f0b117c1c9863e8d03194413d84670c81186e4bb876f12e102fe05f85b88c07142468d8167190513ee2dc8617108a2024539831704fe02fc27d876f0a661cec33f8c990d8a15c41f780cd0ec23d046748bdc819b09fc18b88090d8a15c402783451e0a30842b7840b0802079c06686fd082115c633c867503ce1bf45c282ec89f71cb401d80bf09eb272c4c040bf94e60c5c51c8934807700ec53984f5009a0c5c39d8c990cfe1c2c04b88090d8a2fac066403b809a13ec27a8097118e1c2c01d8aa11d2e2fbc12b8a0b115a02fc29989088a4f120c455416984423e5c0b440cd8a4e1d7a01dca4d0076013427d80cd14e60c5c396809707f21cec64c8beb062e00ec0268a4d09f60334396809707f229cc39d867f19321c2c4048adf0d8a149e3b08345028a30841eb81e708be19e2066c97b12c2033429c8069095513ee02784f5807624fa026c03b0d020132233c3bd04850136499803b127e025c0268533126901365508317007624fc539873b0cfe01343278c3f0c760afc3f4404d88ce29cc18b873b0076013449f8aa104fe17dc306860f0c1600c427a825717e6180c42384830a362a9c4838969155a149a27ac4fb09ea13c628d884688cf00ec49f870b14b501362b8803b809a00ec27b8aa1062e09fc14a8dcd0522095c50582a3030a014c46284f70c9e2a2c37e86ff117627c205fc1850322186c485404d926a00ec3b5804d030a186c75e404d809a29cc18b876b0e7214b474d867f147200ec550827f054e014c4998d93077a193c121827b1d79013649b8a730ed60c5c51c893314e61dac74d8c99062e1ce4296867f00762a8413f82e10922094c27882a700a6130c5f3804d0782355c05f906d003e00843ba8bf718be119c72f820903ed13c601d81850322186c48044a9804a035a01dc081007624ca08fc64f023d00ee01d892f08fa33542fb847d0a7224dc53983170e7619fc526864f174e18e201dc74914e60c5c13f85f9108e134c3f9895509521e146e6803b09e227bc5cb44a9954221fc0c884a9054d1fce23e892e8c37373432a82d904f613ec6a841698c3605a23f7c3831a5d108e21284230e751ec629f8a768f3709cc0af908906f62d8c7cd478998160032186c5dd06191e06338802e86873d1c2af83428eef128c0404681809e24fa14cc29915dd1376305868109b91dd662f83d70a451ca62ff871d850a1f521b8c71d1eba0dc238ec9bd0e7d03ee2a980e70b4e2c62057c0fb01fe02ba371c06b09811abe34387b08d03067c0d3802321ca3aca2c4c9750a72256a11fcddb005a0e4a112c23f0d161a343bb412780ee049a022c4ed13ae01120a1c48f09da1c347bc84e502860892267c3d50ffe2a844e9824d099d15ce54d8a328ae3193c6c7451382ae2282208c6770cf6118420844e7955e00ba044c02d00521712043c089010e2692264c5891a790cfe27b8aa2849327cc1fd403b89e213b401d8248824f0ae40d5812709820adc1dd8f8a85730ae419f82bc888f01940008a908853163c2c987a086cf0fec286433f8e0a144c7c542d38c1e1aba154ca630551099e299879a848b201c2b8414d8c7a1904307860d157e1aa419380dd029908966328d85078213020cdc53f0f29025e385819b1516025a05ac0231e5a17b421884ba812f02d40cd8bcd044a334413186cb0db6025c0174225816a1b3440340b58e1602d42d5875e816b24dc0cd8225022624f40278931016a23a4385872905a624040078725135224b42e3875f0bf20f542be8b6d09922e74143828510ae216c43f882f168a) (q (ReplayFast.packedGroup 6 0x249c13f841506220ec42fc865905da1bbc4cb86b519aa1f5437d888b10fa203c3aa86470c9218941e781650326339c06985d505dd0bb619d8a5706521a54362905f13be0602164c11312ed0a9e49888e9125e24cc02f8591123d0a4e2a58cc084ef194412142458ca21a946f88be5197501560af82d70e9a42544f0805517e108862b28450843326a460286cb048908560128a6083e31d5c149842e83370ca43808dfb05261d020c6c30901af037401140cd81ae03320b8c33913562b3a0b4c52d08762d74737416788ea27841ab8807005e17c421d8e0481d7194455d40d79d42067403840cd80ee3a840d28f90817f1c5453a8b40811b432c2d38524810700941618a6080f73e2c20f4043859a422201dc2cb159900e631c863b077a067c0d383f5004500d655f86a921e9009605f893f007624ec4048aa114e60c5c13f87690e7200942a480f7188a0bbc1a28434804b29cc3b48e9b062e1ce421380350442202413f877d0f8e00e475e81c702d2211c06680250002059c17682f30692035a012c03514e63a6c11083170e72109c3cc87f10f2a1f743be87c7101209fc0cb8b4103e2010c06b8025025203aa01cc03514e61da474d83170e72109c1108b370072202413f82950b8e057c0418169011a211c656882d068a308456581670a1234ac2a7403980761cb40b88ff7042a3af40e38039019a29cc18b803b0e5a3fdc39c83f909463af40e38e9b084e00d41108809154209fc4788971058a31340c68b310efa1e540cd88b70f8e1f745a082c8807305c401d872d1fee085475e8a73062e1ce474d867f006a0614526850700f600e430b864107420a9c340803b0e5a3fdc75e81c714e63a6c18b8739084e00d41108809154209fc4ab88ed04323154162818d166209dc3be88b70fba1f1c164ca3f032e313c1ef40398a0e0854539831700761cb40b88ff70e723a6c01a8a4d1932196401c8fdf0c3e0864153c543158e23ca10ccaa1062e23b4162818d033500e6539803b0e5a05c47fb8e9b1932196428382151d7a071c18b8739084e00d41108809154209fc25190cf054631143be879902d21ebc3f88847088e00e40cdca731d360c5c39c8427006a08844048aa104fe0b14626877d0f32153c6f787c70fe22cc40c581f1116e035c51f8c4e82e300ec49d85c7154229cc18b87690e72020c8678c45011b09fc01a8a73062e1ce474d842702d2211c11085c715420a8c25380cd0a9d020e01a8a730ed23a6c11083170e72109c4048aa104fe330c24a82c315960a8c6228def0106129c04640cd806a29cc74d8221062e1ce421380cd033500d605f803b006a019449d415382be0154844408d8a12153a032c769127d01562398c6b0de231b45b18bc2806b2a8413f8317054e2f444048a731d361ce4213810100aa185c0a980650efa37bc3e387af042a0b14423865f05da0bcc094803502e2035a041ca731d3600ec404827f108e023432f8c2080cb2a8413f8317054e29cc39c81011d362f4405f803b101208643dd82f3025200d403285390106035c3e2880508720b244cb4439954209fc18b8a730e7220243dd80650a860d145e88435852a10d46564065954209fc18b82a7101229cc74d821905e600d43dd8129068a1ce40808bd1052a08541628cad00ca1ea43e080d7147210d649a874d219d0b2604682c8842b00ec49d4153954209fc18b82a714e61ce40808e9b17a200ec40484a70072054c10c87bb05e604a428480d70f8a1eb410a41538072129c08084270efa1ebc10a4055954209fc18b82a714e61ce40808bd100760154253803902a6085603282c51275054e53983170e723a6c21380bf101209fc3d487af0f821df43e882190f76263417983490a12035a02acaa104fe0c5c1538a730e72040474d842717a200ec4238153058a01544c48cb91d3d054e13f8a731d36326432c8aa1062e0a9c0a9893682e3369c032415394e60c5c39c81011d36109c404827f0fa21f2c3be87990f8e1ebc3f8844703e214e45398e59062e1ce474d880904fe129c02c884701ae04a46108acb095205c2066ca73062e1ce429f8e9b084e202413f8603019903ae10a8c20819b05a442340bf82a603ac5398317019a19fc39d852d017e013c01d872d04fe0a5417084390b56201c366835504e610d437884f5057e12d44bb848312d513d61ba8fcb05e112d637a84790cfe2a8443f82a300a6130c1d086330c42259c68489728873054c075847914e60c5c066867f0e7614b405f804f00762024550827f02c210bc3b2834506ae2b2c284843912ed10be0b0842e82a703ac5398317019a19fc39d852d017e1d2428d85ab02c2054c217c6cb1dea2f0a0a9c0bf0e9203ac058851a81d729cc18b80cd0cfe1cec05f827f02a602c413f80cd108e29cc18b867f0e76013c07586010bf2162434989590a7225ca075c27f019a10bc42382e1017e29cc18b867f0e76054c2968aa11ed603ac0b0876506ae10e2075cf6b0e5a0a542be880706aa10d413986f1096a0de407589e11f96008c15f8dd70e3622dc56c84c30c6613c659584c58bf2259a25ac7d902ba2afc4a24435900e0d5421a86e50bbe178c07580231bae3dac25f4439805e11cc2f684f9219e2da41518abf00a6130c6ab84390e5510be13f803b017e29cc18b867f0e76054c02780b1098a263c42386930bf2) (ReplayFast.packedGroup 6 0x21dc1824039880a1c344988039126a06d404489330e4a14cc02483ef0a1a04244324049807224d404489330a661c34392804d009224dc2fc808f04261c2c49f876b036a24c437e808d125a03ec0ff8205005e047406c8c8d00461ad420a881b030e237446d87d714e62114617850f0d1a010407a8fa681b3013404780490426023449680fb040a00bc10381ff007224d404489330a661c2c49f876b0e02036408787390622096c184410f807224d404489330e1a24c4467810990b2372207dc7010dfa19ec33e8c5d027a13fc7a9408d807224d404489330a66012404782130e1624fc3b5870d036a1c0437e80fb000a02340ed8c5d0cf503ee12c8dcd05b209ec364889c811b1c2c49f87010dfa001477581db059e323415a86b50b31022602489370e1624fc01c89350e1a24c404486b510362374446826a81130234024808f04261c2c49f8039126a1dac38086fd0cee19d4203840f0112008c6838229045607fc4968109057603ea084c92d127e24d43b5800d01f709640024089811e012410986fd011a19d42078677009a00e438680fb011224b207dc7010dfa065410383d900de0b22046c04d0092023c109870b127e00e449a876b0e1a06d437f8c5d0abe1dd43368089125a038418740898e1624fc01c89350ed6023c380825903b60012026c08f0092084c37f86fd0d8e01342eb87311426103434b855f0a52148c2bb80e11b26322c0058de4809b023c02482130d8e10fc49b85f90e1624fc01c89350ed61c340da89310dfa24cc3928533009a323433a80ef0cfe3aa476b88c9147e2074558886b0a1e0ba402081291965013601c8935126614cc3868725011e012410986c7087e24dc385893f0ed606d449887010dfa0fbc20584010a1a142c42288210d16236c4698ab10e720d1431a8311125a03a40d4818c80931c3401c81b5126a1c2c49f89310dfa012449c8693009a175c36389330e4a19d4175853307de3a0c42b404d809224e43498d67011e00e449a870d12621c2c49f87010dfa022402681db023d0226499886705d61ad446a404d811e012449c8d6707761a4c3ac864f0e1624fc01c89350ed61c0437e804d06863d1c002886d034208d4186892c809b023c02489391ace0eec1de86930eb21c2c49f8039126a1dac38687010dfe1bf43ba804d000a24b47b08e10809b1c0437f84dd034e067c1ec851f004601bc84e4049807224d438689310e160f0c49f4039811e1c2c49f870d12621c0437f84f7039200e40248abf0d2600d42b4893903660f5425f860112661c9408a810f0b2217bc2fa8b6d011211cc27386a2809300e40e4808f09ee1c2c38687010dfe084c62e86990ad222f425f8075022a043c2f785f508e61b5c6f288010b8a07dc0058089155e082201cc2250392245c047870d12621c2c49f86fd07aa03ec31c863b00720e841de83bb10da012449c86b7170e222c448804d106224b468186fd0c720ef41dd80490c7613dc385870d0e021bfc118808d1e5a25e425f8fd5021e111a046c70b0e0208d41178307069e2392024c70d0dfe1bf4208867700923d4c04681a1094903ee112808f0dfa084c08480fb114e04e401140fb926e023c109870d12620f540e4891709ee171c385893f0d6a3d4c55a888b004a24b407d89330e4a33fc6e681d2821313dc385870d0e021bfc37e801f003a15a445e84bf0782355c08a8109021e002c129899b1e520c2422381450bdd08960e489170b8e023c38689310e1624fc32a864f13c624dc49987250522074e2c883d50bf224040c8825711d2003c26785730a6a2db45a8805b075e0e94141887d0fca374c11281d28393023c27b870b127e1c3449886ff0dfa234408f8937042617e462e82a713c624cc392859105d62e7c42b86b5108a32347dc83ef142a0722153c08f09ee19ca08fc64f157e237a047c70d12621c2c49f808112661644497853909a61c0437e83d5138236cc04784c9126e215c42c805307420eb4539884511ba143c07982a7023e245c32789c50c721a9c4fd42a78b221ce439a8b7b1e25047e49780810e1a24c4385893f0ed624d41ea8ee3054e047c49b408f87aa023a24ac8591851111e11685c50bdd01262a9804888730c8c3a2442f827e1ff2202c11312790a6e4998937053624d21fcc179162e18340d74303809e0b34191828914da0d4c181879f02aa00240038b17056d0c0e1918302860b21ac5e486ce8557002c794409f8eda027a12ac52d1ce9031e0af8f8b0e020b341828269018e08b41558254860b1c042e58d77060909563808d7706fa09541bb43f58ec22e948128bfc87bf1c3c36281e59a523c143b041df8e1e0c8c1448b53190e2ff20d4c6c7194102ee0d482cb04f6194454381e503be0f7c7e38629002602ec53d43df859619440d4827b03ca2a1c19b89f10c1a3ec458b801285df1dac2998c2f0e7214342878223083a03d46f742ed8c1e183437142e58a1e0b943a942c99c0e439484e4165840e07fc07180d9080a008a069c0d30d2a283408989890e7e288c34d8a570ca209c2069c6950e82044c65e895d076217e434a8a0d124e0ca44a68b0104fe0b2423e816501a609ec3ea891110fa2df20b2c1130652253452b8b01059232f44ae847d0d2a2834493827f076217e423a8f4f133d034e0898329129a295c58082c9197a257423e8695141a))) (q (ReplayFast.packedGroup 6 0x24d40438051042624dc06e8901059e23a401f8045126100fe007876b0bf20f542e085a516a2223c35a86c310fa21cc3db8829074e2d145a18cb5007e0e8446e8bc917122ac4676879d068a24b42e48125025a328429680a700e20e12043c0dd12020b3c4748113127a021c49f80ad12620f5408a8935036a2d444148cb50742359c1e18938822b066c02840ad8c9e290c0284087822624f404b8935009e24cc299861700a2128c06e8901059e23a401c800f0c9e1c9c52182bf12621c940da83d51b92215c42d8845105e14344348cb5022a003c1ea8dc910b620bc1f5886910be1efc4e9885714e618045ce8123049a06e432d83f7185e021c2e780ac85b30e9431042cf85b201464978051080903e643b88cf11ba2f242e887350e7203e42108f4c85830d6c1ac802f0d961a5416789d908be0b0433c42cf8d2a1bf433b82c185ee1d0214dc70f0ade301a146c04f0d2a1b147c383f5005e18445868cb0846f11f4455423588e611d422489fb159e04dc0ae8aab073908a60128b4c844f0d541ab802f06c22d8c702420f8e0209a20efc35311021b2c01781570dbe17c4796856503b709e4450417985ae31ba0bac8c110f222dc51f85e4822f293437a9017095612b43f783ad0c0a016206ac27b21290256328827b02ea3892040c5470d0e3aa2028c1df01aa020411a805081030204107809503be1ddc499853902f2077c08b417992460c044924081894603540ef817909fa02044998937052a089a0bcc1df01aa00e45518777126605e40ed420f8946020406a81df041d089e23e8456841f32fc028893308fa32fc2518179041d077e06a80390daa025406a8097127e128c01c808112662a2c75584fd12620e6c2c88b2b10ae216c52689d31b4a40240e0c92500be23da04ac039012a3aac04a864f012a1a4c251860b0c7218ec84281c119c1025604a8117926e035465f8117012e24fc7718930812b035404a817989fa00e46694095894605e4040893308fa02542158922812b035404b893f02f21cb42518081126611f42e38039044e23d4486805f001e0b0428b8d711092214c4968ad90f7e0bac055836b160a021404a81df09ca138c24e8e610b523d4c6d0802e844f128c040893308fa10aa0bcc23500a2035208bc17900723aac08b41df8e06139427185a91c8d045e251817901aa0204499853908fa00e488a8b5b0e5a025c49f8a1b059e2a8c65f82270cfe32640ef8865119e23746d383110452233402981170a2e06bc42482b5185609f449687d505ca16442624229804209e444c8229068a08c65dd86ee822f01f41888097127e227c229892d02ba045c172837d0afa1b9c2f842298bd611d461d41df926614e423e81de844f14e423e8e3b119e077e4268d5f0955070e01784730b5223e20bcc0d5007205e40e180d500a21ddc49981db88fa0d7a0e1c0d500721b543bb89330a7211f406a8097127e24c42c88b2b10ae2164539884511ba369c1828734838300e452d417989fa334a09ac1c1038604d41308ca080c7033c031877b0f5d035606a8179094600e40ed81df1d4e193c57341df81aa013c11881db01aa05e438f804f094600e456f86c50ec205142b5822718ba08dc11481df191508de38286130c2208dc0368d90844f2b7c22f80390d8a1d8433a86791af6184c11381df1e41076e06a8beb01aa013c0ed8231928a326414d41db82f200e4755417981aa2fcc4988179036a24d42a189c1126d05e6118891711d206d406a804f126624d442a884915b224c4027893308fa2caa07ac581147e20743a9886b1cf6143c094881681ab128c0ed828d11c221e446e884d11b611f417e89350a8612ac3278543127e29cc754858108fa2114286841d0ed61ce4111850f01ea19fc30b83a1166e0bbc5fa86390f8221c40bc860d0fae00c417380d51c9200da146c935127e160423e850705fa1dac251854300720c3425583a11ace3aac17682db16f60a32186c93f0b0211f43b585431092213440e88cf1d521ce4182c2230a1e03d4286841d0ea61d3c4358129089a26da17ec935127e1dac2a18777126611f42c0893705fa17e47188849109a2f24447868b0d1a28fc40e89b50ea621ac287812913450bf65fc893685eb017c01b42ed807228aa174c9b11079076e04089328287224c3ea86650cce0a141fb83f303d226b2071c0e3061101160ed814300890b6601c8cda85170a2c728405980b226ba168c79d01b10b261ab8398854f0f6c61142918e060bb212dc2c30322295212cc1c502f61b2433b42578f661e8209dc133027603220f7c2fd1101077e1678097007229b45a981df085e07ba129c6ef08e611d4289802e84931dac17a41db9c12076c5f3423580722d6a06ec03917dd01be306860f0e062afc316806f01ba130c5b18308846300e416d8a2a845f0a246ae422b805a00a41eb4229894231f2112c7e7077a107a0fbc84510ad04561c08419049204520edc3fd082d07262318f30828710dc6c08142836721841fd41a985a23eb20cfc00d097d049e03b8127179e01c20cdc0390da106563058674831b01e41698c710045061e3818f7300e104f603a811a823f3e2c4ff411588320ed2087c19d00750426081854e81f7326439a40d98d121a1c59b408f930225ac7a8857f009e25da046ccad127502260d183d0809b0d4c0cd40498ed6) (q (ReplayFast.packedGroup 6 0x182c36286930cea3bdc0fb8097061a194400a90eb20be0f141f390050dde376c10483690c7e026c0649085096e030a0fbc0970c161b143498675061a013c22f822b07262de204bc60b012d023e30586c50d2619d406981e900720fbc027893312d6023c2418b2b03ee00e4027893312d6120c0478995194a1432187c09109d10c363498390860b251438b88b9112a199c487898716aa2492180c05f1f01038e70d80e285fb19dc06b867483df07bc10c42ad855a1e2217bc58b111d05de0bb839685df10ec3b342ed8c263a2a173ce6b08850b9637a861d20390b6e306887485a31d844ef89c285831b1434a874105821d847af83330dfa277c64642cf85061de2159c8b9116e29cc51f87930e9d01361948353009a1d8c3b087fd10ba1b6461a41638bf222e443f8a05032222fc4178aa1149a0ec40b18011058a438c55687c882c717e445c887f140a062c0c98773117e20bc52683b107da0fa421083cf02c601642a287c9095d0a361258816849f2e6c2ec40ff8cea3bdc37640178446204444d8321002e03fc65b868e844b0c8c14482bb056e0b2c0d7421d8a8e1a1c3c142138d120c6446541e98e1e300a0f2c33918ed077e3b68a9c82cb093c0b241dd891a190a0e9c6d70db21aac55c8a570ada05741bc89e50be106a66308f0081d709ec075419f8d2218043b488391b7a2dec098881682cb091c0cf40d7840a07fc0b2802f08022efc06b419f8cce19a4303841b08961e420cdc47308ea00bc4fd816106aa09cc87d416784f60b2c1ba414b843a283a0a1c68b1369048e03b80cd0e0e3e4419a81a8822b01c454080a4822706741598071097d04160af84f904422e3c4fd8acf002903760b389fa819f17e441c8642818303fc40940ad8ed21c6445b88d7093226da052c071033d028e460887902ea349c40b40a18696205c40c83cb0fa6053a024ca9502ea012203ac67f157e3aa461780b700ea05642968e0d126501460278933007e24e401c893b00a2171c27c84eb11d224c439280a101462b644f686010d762b646a28a0707aa192c3ea816d0fc62dac518875c8147013c3928931002623a42e38933007224ec43e88b710520f543008fc50d761ae448b8ad5127a2dac38d8901057e02ec13d89371c8206140ee81b70a6a28a42c980a515d1028602884eb126200fc49c80a110b6274c5c340a180a213ac49884f9007e24e406e8113018202b40278725126223a44998039127622dc5958ba31f8a2e1c2be891711222b5449e853f0e3605840ef80a3014224b4067831b0209044e027893111d224cc01c893b07e602b445b86011f8a2e1c48b888b15aa225449e86870cc9037649880ad009e1c9449888e9007224ec45b8b2b0c023f145c3857d122e222c56a8895127a1a240b081df0cce07a449640c1809e24cc02884f911d200e449d84eb12621c942e3801b1086030445b882907aa2e8c50b847107d6029438d40c180a200fc49c84eb126202b65038b86810f211c143814280a300e40288503007e24d40438a7d127a013c4998533007224ec38789390e2a22e45398c2f0e7203ec33f80ad0b7a1b3460040ad807224ec38a88c110f21ef445f89d3105e23a44808c9d001e1a4479780af1f860b42028c08709de0142043c039127629f44e54051836a013c3928051010d029e45c884514e614cc617865d0079021e01c8cf6807f00fc27c84ef126a029c0da8087197a24f2043c04f0e4a24c432c8933007224ec043849510ed021e29985310ba211b45d08533185e1ce4111845b1bde006c38a883b117200f442285fd06cd00fe0278933007224ec474803f126a029c28180ad0c1624dc38a88b911822a545398879010e24f42998c2f0d1a03042be8bfd0ba617445c4823d029611b43ce40978e1e025a056c0a7015a24d2060c6c5174902b601c893b0e2a22e4539870f009e24cc3628087127a30bc33f83f4814f00e449d8cbd139501067c584d6807f13ac01f801311d2240401c893b0ff61c04020881f11823f1438d8917057e327c362827b046a3bb2020c7fb0e0200e449d804f0e4a24c44748933165627b450b857d00823f1438d8917057e327c3628c5d08d101060608cbd127a1fec38083d5120222e445f89d3068201041128937008b17e4559824d0fc5010645c8917004a077c496403f807224ec02089370d8a1a4c053870f008a23a42818b6b116e2b6401f857d08d10116053870f1262071c027893309f224d40228dc8814f1b140e38039009e029c498872504d206d42818b2b008b207c4608044814f010449b860b012f1a4c36283f480831b14020870f03c9021e38786c506e234a414687608083013c39281c7008223a427c81b5008a014645b8ad91851011601c893b0e2a1c6c4e5845d1959010649880391276013c499809d16d6140c45f88b70b8e20bc4e98ad913da00fc2c785f907aa09343ae403f809e1c946144039859e23a406e890100a2021c49b85f9007e24fc0278097126624d4089893d0a6600e42768931036a1c941ea8dc90a6a003c5b6885710b606e4109887f108a20bc32c8b450a1a143c5a1886907f6010441b4039822624f4043803f127e025c02789370bf2014401c841304260f7c7438931036a1c943518cf8807f101401c803f010e014427b85c7042624dc06e82cf067e245c4008933008a24c439281d2807f) (ReplayFast.packedGroup 6 0x317439b8939053a39020b2c09704a20afc0ad803904f6422449a8149142224f429989370eda1c5445c8a730492245c3e88c55166e205401288b7147e225435a8f5313d21d3c49c8519026205941a54231926e025c12882bf02b600e413d9089126a1db438a88b9122e0524508893d004a24b44608879116e28fc1628a7318aa09243e889b50f9a053c1e58b37102a22fc4e982271fc621ac1a5812d16f6306c49c8931159207fc1028023080a0d6c12b4227812e16343214149812e094415f815b007209ec84489350eda1c544608879116e28fc45c8a730a5a058c0a485d908d62bcc04b825102b214b401c827b068a089c55c8230844f24f45c9875082c70afc0ad8a650071056e04b8937122e094418885f902b624d421a815f02c624fc0d4893d0ed2095404b876902be089c2be85ef0be21e3c2798473203239b43518b14844f025c3b484428353295c19e8329157235cc23a908f1f3638540d4416384a2057c12688071e0a11cc11385f082b7025c2e382ff065224b40b1876d127e16e453e81e9125e24c40da815a82c7025c38a88b9149a058c49f85b914fa34744974163812e1c5445b8a3f0bf2245c17b8c4f068e1e743c681630acd110e1a28fe285ff24f41888097122e171c3b78715017e22e449c8a73004a1ce439b892d0a5a3fc4299867f1ec20d0c1ad83df01ce0bfc7a9867887370c4404b852d07162d8c49e86eb0ed21ac209dc09302aa272409d839b028d10ee3558ab914ae05e2160c29505860b02076c00d11a203b40fa897888730f5c1ec442f9bfe24b2216c71d136110ae1b883910045106e239846116d241ca023c009008d10661b88391110a31ac3798e6d04d9105e23983970be1105610483768827194413d815715762282208c9fb08ea23e2033c60107aa019a185c27904e63cb4011880702ba17ba130c0d50ca209ec2de801311ca09840f043078ca209ec233863884bb194437988e50dd6098c12e830b060e03843828b1305f5103e1a1874f1b7a15f41a283d906120f147b0440d8c1e3022205c60d077618e21e0c48f1a150e761e0839c8813160407c439d873a008a198c331106a05da203c02902ee1d12202c39b06ca00ba201c7410e7e0e7452b42f984ae0be41ef43ff9a361e521fec84507fa0fdc28643fd908a211c0b9828519cd09be30086b91469021e45c8087116d093601c835504de0afc6638250814f1dbc24188b9014e1a1c54c40018c9609343f1800117a500f63b7803c87eb0a043e1409f8b0e027a1f9cfef0e4108763b7821c85fb0bb417e404d83d201320bfc01d02fd0fbe283857887d7141c2ba40078a0e001a004c50700110f7e294893287b3149449943d78bba24ca1e8d0e512650f162ad89328787157c49943c18ac624ca1dac51d1265036e06d893281c3038449940e781ce24ca1d7c40312650e762b08932873716dc49943998b4e24ca1cbc5a312650e4e2d089328723156449943858aae24ca1b8c55512650dae2a9893286cf103449943658b6624ca1b0c3ff12650d7e207893286b7101c49943599c0e24ca1abc49712650d0e248893282d310cc0b442dd9a3e0b720a6cb0b02990d063968afe867f092431a406d9f1601b219dc319208901be382806e86671da424c432d9fde414a17dc65105f50c861638af684071c54101404d9bfe0132082c2cd02090a9e30882a6861b0a2421c40c589f2031216fc4930ca503b630780ec85a3272c04b42c1995a083a12bc523126506be295893281171c541ea88b715b2358c04586c10d86095a046c93d1fe21cd2036c02300da27f420481ae807300e40464269807239fa11fc03919b9084601c8a18841f00e4488420980720b7a101c039132907ee01c850283ef00e428241ef807225720eac039124d04e601c8710821700e44c440b18072195a04dc87f1ced023e01c808f009e24ea047c6c505821a5466687410676295c168842d1e45013e04d808f007e07a402780b11265035e24189308163272c49b85f90e2a22e4539893d126230bc345803c813724d401fc039013600fc78284730d8a09a43ad8353011e35d437e80b10cae1ba437881390cfe31741b28b6914d214b4796808d01ae07ec38d40d7807225ac0ea895c813700e401f8f0508e61b14134875b016209ec5478c5d0d3205745b485f3044e3cb406a8500807f023c6ba86c504d21bfc37e820f016243ac0f788810afa1f642d7827313c20de404d867d0cea3234101867f16c60cdc6eb810b0d46035c24f803f097d035e01c82bf009e1d24261851b07c20e7c84e808501ae25ac4ca895d112e075674a898881af1c6c45c88b7108e2b6426584c481371b1444090eb0fb2278415f827306f216bc2be81ef011e09a437f80b1009e1d241c980d718ba2d8c19b8dd70d46130c04d40d7857e09cc2d8857d0e92417c81b819b0bb61a8c25d809b8a36025c38d88b9116e211c56c84f0812f00e449d408f8d8a013c3058693061a19d404785bd012e43ac440845f0b62417c1c9819b115d025e362808f04d2025c30586930cea08443ad84692109023e0478097861a1b1434982ed0c1619d406b804f06a616f453690eb065a1e12047c09b011e025c30586c50d2619d4186804f126607543288c9d0e3622dc56c8931090606d459541d58d26182c31d823f1615026e30586c50d2619d41868ef703aa))))) (q (q (q (ReplayFast.packedGroup 6 0x26720e9c137127d05e605b8a7d011e25844c689850a5e0bdc4e04137826e37fc09b8ad5016e24c41ce85910906074c351894519f104de04b8749016e04dc01c839d02f20b8453e892f126a24c42c8876d0a5e1c6479f8a2f10d6028a0bcc0b712621d2409b8039012e0e7449b86a303a6120c49c85fb108e22e438c876d126904de13d833905962b3c0b38dd918ea04dc55c817883a735d453e81e50cb2025c180839c832b057c0ca80d4816f09ec0f48171016e1a943288df103a61a9412184330629074e328869b0d4a074c2de40b794fa07a449f823904da02dc04b838120fe100c5d68934870309b411c81e901a60e041c58985131a258468e8a4d05190ff601c871a871708e4136838101a61964180c301125d0e0605b8402866306cc38a430180721c6c49a81b38eda06ca136c1e9127e09b404b892f00721c6c45c887f149a100c33f833084db08e404b892f00721c6c45c8a4d126e0c0468e8920847309b453e823884db057c05b82d709e60e2c2288f00847335d404b8945047200e438d88b910fe2934497826d0cfe0e02136ca4d08fa211c49b86a31cfa14b44e641d384f6074c4728df104c611d452b826d1e010e6e495896100d20e6c47e4301807224d4474876d06010e7620186ad15720e7457e43f79cda0de20bfc3bb07a1058e305816306ce05fa1f8c9ed102d0e064978331926e245c474805f16bd0cbe1ab825707b2398485a409981324272172c1030aa103ce23e8c6281e311f487f40d180b20b9415240878bf622e445b8a4d108a211c56c872901e212b4287828718920ff407980d10d0a021c35d88e283af1fac197828914ce2ae484b810d066106ce297858108fa22e445b88c102ea29344228a3f10f2075c255850d10d616541c081b287d70c4441a41d78a82075a1e6c3ad074610b459b436384de180423e83d506c636cc65385931a1d0ed61418b1107690a060c8847d0bf61c6c78388b905020a0c43f8a4d0d3e1894588806188fa14ec03043cb923a353c6f04385872e1b4a11cc38506ae0e4c11c428d80722d32073c0e707320f62098c131051905b60b681bc878321fc5268847076b1484502439b88fa1a821b9c399005d03c623e80f086d3081c071436387460fdc1e687a286ab0d6421c434b976e25a2167c281059d0cf6175896486530d6c1ef81eb83d6039c7a943179aae38bc33d42ff945e37843a7858112c90be61ef846f07b10bde2bf858112dd0bc608a8022853b302c38982ba84ab057c27c8220839306441f8402b8056072211cc73f0e8608e412b8c1d07b109461b38256822311cc0058e1b17ae27ac1038111064e117c41385f0849f07bc4ac8c3716ad09360ae83691dd9092e1b8842b13f609e434c87b484933e2c7ba800c84630d6c33d422d85160adc0388ea31f1507b615a87050e0e18fc84282f8827f0f7c12b813f178d07ae07081a917ae0f5a0d4c35f0c2219d20cac1a90e9905e61b1908f06ba1d1c23b8f9a82cb08b4129416383fe42fc73683b52059056e1b38e6c82b30d9c0bf8e2302b505563bf88a30f3a150c79b8223002e1a3c6b08b9b1cd5054e33a80e906b6008a06dc3430816103421c40bf8e9e07b42e840b784f610ea050cabf02b20c9c1bb407581b60f6201cc039057e025c48b8251058a02fc13d865100ea24fc2dc808f12720b24046867f0d4a2afc35382f101de0d141a98355125a00bc21f86cb0de211ac05081531269028649e85c705a214cc61788d30b6a3ea443c81eb01a2093a046c27b1c4a31ac52c4075816e171c03a8039017e194413d808d0d6a1bb477b86b7032a24e2046c097016e058c49e8769007202fc12882bf014202341a286e08143025c0b1893d0ed21b8404b825102aa02dc0b1893d0ed2245c1628165005e08f438a88b9116e23045398025147e21e462a80a10b1a1d3a0b2c075012e02dc0b1893d0ed2245c1628715175a22e445f88b7118229cc01289d3147e21e462a874f026202841258b470c9224e42fb86c706ce19d2046c93d04f60dcc04680970ed22eaa046c3110b8e025c49e8769122e06d438a88b914e6009439c892d0a5a3fc47b083bd078101d605b809702c624f43b480bf04a22e8433f85c7012e24f43b48075011902de04b8163127a1da401c80bf0ca209ec48b8251057e24d421a815f211203ac1a28f6107361a8c496802511b61d4c4f4857d0d6a17bc3c785bd09e619fc3499019016e16d449c88cf0cc61f5a0b1c749007202fc328827b012e245c12882bf0d4a1bac20186b502c624d421a815f035242220b1cbad012d056e2158359029f0d9c1cb825682930c941938978817f056c04b893704a2245c01c82bf04f642240a4893f011e0b2449c817906ea0d4c1aa892d005e1b2c0a7893d05a20c5c05f414f8b7242245088ab914fa1bbc21983ea8293058c04b8917058a094415f815b007209ec84489350eda1c540a48a11127a089c45c8a7302aa05640a78f5302ca03ea113c8b7147e16042998048829f245c49b809704a200e413d82bf02b605245089089126a1db438a88b914e624f43e88a4d029e11e41ab83430f9624c449785830e79053e49b809704a20afc0ad803904f6422449a876d0e2a22e448b8149142224f443f8a73049a230443c88b7147e0b1462a82490fa226d43e6814f079622fc4e98231044e110a126c9170cfe) (ReplayFast.packedGroup 6 0x3d8456441d78d1a1cdc10f862283ab282445b8a3f117e274c45c876903a60c6c3d841d394e61da424685f9107234ec3218ced1b85072607380591ea60f641ef8eef072e0d6c3c0410b89d631742b4815d064e042c2f7405b90fe280c0c5889503061a7c5398b451f8a072445f8283052e20bc02d853f0e75072655088ab189a0ffa04dc11700ca026a06ac0d504aa3d8204dc117193200040e4848f09d61e0c38b852d013622e20e4c117193225142e3800109461e0c38b88b9117e22dc43f8a7313a628fc56c8a0318a21cdc10f8109039224ac1198992839320e41e58171046625a2077c4eb06d60e4c3c7832e804f045c0328027127d020e05881ce804f045c48b802700021c5c45c8a730fa221fc45b8a3f117e274c2e384a3010617e441c8d3b03a602c40e7867f18ba1e0c501873701de153c0c5829703921e520e9c4eb14e61f4408e81570b5a190c2f789c706d5073e7a986e90dd611cc85e40838b8e17e40418011120d020e38b88b9117e2a1445b8a3f10fe34ec2fc89d3107200945398659094606445bf867f039e3d644a180b11b76020c1b581d2810706443e889c7166e26d441987f707f6020c6b741cf8b8e073a0e9c0e703d63d4c1ec86eb072e42f20e7c5f9002105c62fc8483108e0a0c0b841cb87e236da026c2d50045009e08b85c70002128c01381cb0ed201320e5cc99128a1c5c5aa88b90466243a013cc991256249447f8f0d0ed2282471f8bc1060a22e445b81bb037221fc5398895147e3a4c431873713ce1d4417180268393346c42341b5801e02ba0d8c8c110f222dc51f88b914e630bc299867f017d038e071802e826f3bcc01740838e2e22e443f8a73109e1f444e3877d0f8e1e544228aa1010606446dd800f059e0fd412d82a11a361ccc6ca410ba02a3efa03ac39900e903460ae80d280c3003c46087bd116e28fc4da87950f9a1eb43dc80328003025c4978039126e0004030891681470b24046406181a216e4047847d128a267401f85b9011e0184168813680c300fc23e898313221c6c29788b910fe29343e5869f00c2028c25540d1807e3fbc38c88b9149a29cc55081170fa204dc0688719117219bc08541378e3222e437b86f9026d034637a85ff0bfa0a4c06840018002025a0cac6c3039d04de43f8a4d14e619bc42387d11cb20ed2000c001125d016e00d8b3710861dc423883a5079e0f92008c7690e2a22fc4e988b7147e39e441c88b914e61f4441783d500b612142438ab30df205e4321879d15d2343c09b878d058a00420bcc59b1fc604b460d41718f9639e43b48a730fa234ec01288450b22271c6db8b370c8614543b8838709a104de18f8a7702020d3202dc7690e2a22fc4e988b7147e39e441c88b914e61f4456c8aa1162a1f2c45a828311c6190c266804517a60644161805a800324dc00085b9011e045c23e853900d332645914001800224da02cc0e118ba07aa000c917000204dc2fc81710ed201a4146887f149a0f045c58773140a11fc346872f031601642584171922e000409b87150bf222e408580390cdd04de01f84d907fa00fc2fc85c7117222fc43f8aa1078220bc59a877308fa120423f81910316064c1c987710f1a04dc47d801111f211ac1f6413788fa017c1c78609084e0b92000c1370bf205c43b4896f0a3601a41ea8ee50d420f044158857111622e41f48c1314422acc38d812f039600020b8c7150f2e22e445f887f149a20bc08587c90f9504de01f8999215213644b685f90782215c44588b9165609ac3a58202822f00fc49e410b8e2a22e453987d110fe1e5c5c58b371a562c541418b1103623912078c715006e22e2069c32707ed013601f8999131a24540e48992807f013468f804d15aa29f40268d75007d021e84d8378807f021c085823f073a07bc0ea847d007e083c0268441085d021e043839c816f39b4017815706ed021e01f8901126e24e401c8917050224ba026ca7d012e013419c803f073a079406980b70e921fac50681e9144e14b455c851b1a2a327449c8937125e24b449881b5010e1c6a05bc04d0bce0e7405b893e81a707940eb40b7926a24dc6a3892e809b013404b40a39a7e2c42026ca7d122e013409b86a5186a1a8c1ce8039007e028c0f4831501e614b405b871b117222dc5508847101a2c7408b40b7a1fe252a051c0a301a60132051c04d026e1a9461a86a3073a00e44ab80f112fd013653e839d007202dc07980a3009a023c12140a3927e028c49a40b7816e07a401c817112c21c6c297847d117201a47d54171816e07a4051c03f0eda001401c892f0eda160438c88b7147e21ac535852f014502de0f48039007e25f4485892112ae0a044bf8695186a02da069c1370d4a30d41ce803f01a504de01f8a23199a09c452b40d38582034c4c9836f01e22582069cd35175e2eb205bc2c1016e26344c2891512a20dbc4b0852f08fa1c6c45c8a4d15421f2c30c8c4700c234fc58e8b10816f19640698947016e0012069c76d1a6a0cc44a040b784fe0b043b6897d1216255c0c8871b117221fc5268aa1097a1f2c42382a5163a33ac2df85fd1622189c02c403f848a02dc0b88ad5126205c409b803902f2120c01f893f009a1a8c11c8096807f034c53e803f032a0e6a0bcc1370b7505c605b8171126204dc1ce8179090600e404b81d3009a090e3518239928a)) (q (ReplayFast.packedGroup 6 0x230443c861718aa016c45c8a4d14e6150c39c829900de08dc49c40db83621c6445c8a730a861ce47528223116e28fc46088791a4e05d452688bf13a62a1400289031232067c62a8def084a39ac25584b10dea017c14f8d311735000e0018096817f0d5c02c80a1113e0d9420282591cda1b241324003800624fa02dc6591bde108421285d1095615f423c847d0141000e49a81b10022038438c88b7147e016c49782e104f6000432880bf01b6027c001806f123902fe0d887191172230443c88b7147e29cc32c86930366045c02c85430e7202fc188857d113e0d6405040e18362016c008892f01c224d2071c05903b219dc33a8153035208141b3832701c5038600086510e32045c4608879116e28fc45c8a7305c209ec0018f370a860d5c33f8739017e0c442be80a1122e01be45c8a730a861ce445b8a3f118221e46938175149a225414c89390c021adc6de88ab00de205c23f8833048e2cea050c059035e0d7c1b38e1b1081016e0d8805b124204a410a894680b700440d880a100b6246c0ad8919124a35b42a18ea5117222dc54a80f904261a1c5398a3f0b1635846768dbc80b706c402d8215022d016e0d8819300b6252c6b68175117e22dc15989d3147e162c09840a180220004349860b0ca2078a008c011012d022e349860b0e9e03843a9408182720282037cc55010204f2008c011127d00f645c8a73007a30ba008c1b100221c6445b8a3f00de001400081ad011604a40a680da811706c40378005002224d40008719035a22dc51f814d0e3222dc45f89d3147e062c0cf896907aa05e42c38b510115062e48781df120d0536349814d0686006c0c581630786008a0e3c97f033e242a0d6c8b7147e43c44a1875310d62b040bc8816802324fc0d8806f000a07240e381290e3222fc45b89d3147e39ec008813102e100460d68010848722fc45b89d3147e067a0e4c719125a072411fc8bf116e274c51f81fb9272067c48041c9802224d40d6c001145e05362c086930c1629ac3a780e19a4a0d1435a80e905fa06b416d8c931c360c9c18440a18ca21a4c050840b1c35036e0d881c916f605c2037c06f122d0316109821d136901be08b827b0002194411f80c5027201bc1de83bb1c36028449f826904862afc1a180e0814319443498aa5081a01c2037c1b1018a1c6445b8001047e09ec3288b0b127e090c3c580a106860d140fd825300de12ec1e2826881430b5c3288b0b03621c6445b8139047e09ec121878b06860d1456d80a1081609a403583c509850316000848f018a036c49f81b10e320ef411f827b0ca209a455f825f01c303840a6426984f609da12fc1b104bd05361e182f881b724fc0d880010ca2091438c823f018a09ec12987050c1a183c0a68185034e18bc06d825f800624d206dc3d701b6096e1e183c50045036e13480db00a610141f582a884a71c6445b8a3f11722a8453980010c7218f433f81850e6a14b4134805318960a9449a893904fa000c35b840e848b123c2778291117a276a121c1b10e32000c12f82fe847f24b40d88214827b135459b41319b7a2dec0988b46818b182c349830680973cb40af82551ec2008c062804b027908e601686c704a508ce1b5801a810f3cb413c8325010d00060008096807f00fc1f7404f807e013a107c03f0a31080e01f864483e700fc2c141ef807e0b420f5c03f1865072601f8ff2838f00fc1f941bd807e415a0d8c03f1fdd064e01f9026832300fc1964171807e26420adc03f1251050e01f88fa825b00fc4af4129807e260a092c03f1331042e01f896c81eb00fc2bd40b9807e244a02dc03f129d0046247801100b239b41b2805a80631a340a1401b86860164008815b07bd00460c580591ec240b418481ff1c36008c1af83c307bd000e2c081b0800324dc0008011007e272a000c0010946004400185b9122e023c38b88b9022e29cc64c8c2f046625fa001c03f00223fbc08b8917127e1c5c45c80250bf221fc53981d7118221e445b8a3f117e274c4228aa1002200042518d3b107239e449a8c55019e1e543cc801b0efa2cdc2c681250f5a1f843f8883b0ea62dec0f9812d0252042c26380f5017224b40b88003006206f464c8c1107c63a4a0b8c4890a660fec2884031891e131c38b88b7147e1d4c1a284a3000601640c581bd1ec2304418483890e0a00c43d240b98df2096c05c8a3c81eb004438b88b910fe17e453981d7004a34ec45b8a3f117e274c73c893518aa033c2c68753025a042c3ca87e1108e0b3c07a8171038e05b41e78c1082e309f4000848f0ea60d14351817100b226ec0c5c3c50d2e0ca20b8cc9916aa419207ac53301e9042e60d89308173064405c8a33051e0e0c3b8409b80b20c2441a8e6d080a016e1b381ae80632f0469286b500620d7c33e81af040a1012013c405035d00460088001122e045c0f48b4d004e023c64c85f90b72171c43f8a73004a280c749809b108e120c4b4894300b60354477409b8316064c0478c990b720a0c14b873b084614fc59b82d90ee1009e0478c99169a21fc5bf8900802324fc04d802704f6045c2e38001141222e4085834306d603bc48b8025039217e40088942821717e43b48a09117221fc53981d7116e28fc45f89d310722b6413d81d5122e271c0b88643023a165c7a98753068a24c4496810b03cb1bbc1298475040a) (q (ReplayFast.packedGroup 6 0x194403a8035004a013201ac27b00a9004601e85c70096000c04785b900be24e400880058c021c6c45f88b7150a20bc4e98ad91262120c5108b2b0b2623a448083d50009004601e80010096000c48b80110d4613e47b5803510a209541858a8f02be023c49c85b90c023c141bc83110c2a008c66c82dd0eca176c25f805305461fe406b87d480bf00f4000804b0006245c04785b900be24e4012807581d619441a9821908263d84380808d03e20252012c6a321fe120c4a1802511dd017e13d86511ed600d4051403d822e000430b80030b72023c48b804b007a017a035c8b914e630bc49a403d926a1c6c300876f043a00f4498405f92fe25a4299876f0afe120c38c88b9152a29cc4228a991792099c286841d1bdd01364a5895b03821112025c1e9000500fe2bf80a6804b00941ca401b957e0132008c0d50172005402540038006025a002c75d001e06ec0e8864c800724fc05f80050036000c03a891c8007056c3b482e10006282445c8a7300220d4407c803f00bd00460ad8003141222e4539876905c20044035805f9236239c23e8da71c7614dc1c68f4c803702fc002800300be02ac3b4801b0e3222e445b8ad901020bac0928952810302ac3b4800108261c6445b8ad9147e22fc4e9801505c2012c05e83510826055c349808b010e042c599404b82ae09540ed804a8037001402f80ab0036001402f80ab017e000c000808100020b843b48719117e22dc4e98a3f15b2024405ec119033e25a42c8834a8123182c3498f53011602f407486750afa3cb4200841a810303ac040827b1ec2038c2b4815d0ce20242071c0eb157e008c0d38260812309ec32880eb005e02442398c6d16d102e627c80d502be095400a8f61009618ac354827902ca00ba02fc0bf000a000c2e380010c2e038c08e841306a216b407c803f01ca050c05c812d1f8a017c23e88b911822dc43508aa10f7a14ec1d18b3901ce29fa072c0010826055c17086170ed21c6445c88bf14e620bc4e3812501ca1964090810b16c9049652682f51b49048648288ed14ee1e0c18e8def084a10845ed410b86a2055c23a8f61082900fe2d6815709e6024c47c85ef028e11d4086803e81f316b40ab84eb044217bc46188a081c7038c08b40e782a2039c16787ce81c702fc002801100371da400d40bd9ea600bc736827301a22afc0f2406b89e6057c0e182730c5619c418886b2803701ac4974011898e000c0008f5909d6052400880bd0ad23cb455f8279141222dc51f80f901c617a437786b513d20d1400d40f982be42243158379005e3efc68c40bd898e3d6427581490d06170c0178e6d04e602f400d4011898e3d6427581490ca2035400886831c56170c7368e1b18960c22073c71b11821ef445c8aa100be1a845bb82a3075a087c4da87990f9a1f7c0a88a7f032d024655f865105f6182c472401189d63cb413c8569157e004437986eb18d6239404885e91d7e098c009837b19b2078410440919e5a09140d0840b0de631ac04885db15861382071c20906f903863b48a090f0629dc45f88b70636274c51f83470d5d02ae08580758f0e0baa037c943146e0baa035c71b00de22e200dc20906e9001604b80bf0036000c0008005125625842e380e3132601d4300891500d625bc28d871b117e22dc4e98ad90d2228846d9859f025e2e8a035c0e3132625842e380db11fa1c6c02f800f117222fc4608aa1105e274c3de8b390d2209bc53f80ab02422ba44d187a1079e348416788aa800b000400180bf01c601d400280e1111201aa070c2e101c10396096890512b6090c50440e38c161a4c02c81591cda038c0ec8f5306b2039c1b881630855001605f82e1000600040028075022e03863b4823f0e3101d6075865100ea3d841c88abf0831036e1c9815f11f213cc2f7847508e610ac7b08e6d091500163058693000902fe49f80bf012d034e5e08751068e0d243d340bf922e045c50488b9004a24b2035c10b037a2e1c0b8405b86d613ac1c9832e8037006c04b402787323d4a00dc1170002000c00d80270ed224ac114895080370dac00d8075017d009e00180ef0002009c05f89170e3222e4012895100d6016a05fc0ef06d60d0c07380bf005e09cc0688e6d157e04e456d858504120dec1ba81491ec217ac2f083bd087a0ebc1aa40bf86d60d0c239839716d2095c55f8361083501ae1b583430b8e08cc349814f017e13e43c782df097e0e64072806a817f1c6445c88bf116e0094542882f147e250c48188eb1b820f540bc800f0eba1b0c12089e8804f000c077836b0002009c38c88b900ea02fc4a88025125502fe02d891680eb09ec0758f6104ba2afc0ae841701a5016e45c88bf004a274c4a18baf170e252a013c65101d60dac1a1860b002201d417d40118d26073a001c003012d00161ab8059000a0c9c7b0815306b61b24013400586ae02fc05082730809000e00180110362000430b800512c204944c28203125624540c88d6d0f2e22e445f88c10f0629dc5268a8513a621e411183110532016c4c9821d11561a4406c89b51a5629243fb81cc800b001449a406f8a7211f45b88036800b045c0d88011000600144978719116e28fc45f89d3117229cc54a80010c2e150c752809f0e720c4406d806f11fe03e448e819f0afa16044928357014101be45c8a730a861ce41888223149a) (ReplayFast.packedGroup 6 0x21fc539889513a62b6449a8f6b020a24b449b8e93074200ac49884830e521f5414388e91272240400e869103060e9c29689ed13463ed41d4402b800204147b5870f0b5613ac01c8bb111a213040158f04807316ac275887b16c22ec2013c71b0002000c00d876f011e22e443f89351ed60414009801f1e5a007200fc00105960cd413a90c902fa0caa00ec051062641d200dc003011e32642dc87170f0622e4296853310fe24d47b589371d260e8402884ba802f0004349860b035219d47c5870906b242141064003822e24fc00b892d0ed2000c30b801d004e006c0798719117222dc5268a73147e01543f6892f0a72113c71d8da709560c642128def0d7a006200dc00100061c6445b8a3f02721fb435a801b003e0cdc03c8569051601c426183bb1f1627f431887088037000401c83bd0776006c7c5863713fa12cc764403980022afc0c3803905a6130c2608c671e5900e60008abf030e18fc0d58f2d0ab9009e3b48719152a016a00ec0010006005c4968769141222e445b8a73147e04e40408931007a24bc227847b093600e430580270d26007c00e80c5041a0d64794870906be3e2a013c0010c162afc052800b041a42141df8431086e19d40138210814b00043058359017e1c24011827d1f1606ac391835f0a5a04fa01cc47b06661da401c89390182084c35f80ac807b00041b5803d014a2afc054800b041a068c3078f8b077a324c4ff89fb04f208ec0fa80cf08e600bc1cc8ef2819f0f9c1c285ec815300041a1836b014a010455f80cf09860b4c05440cf80020ef41dd863703f102a6000836b068618fc261818d001a11d41d780a8814b00041b5834302ba0cdc03c811b09860a2c0bf404180022afc46f840b0e0a183c16980a5098618c44ff403d80020dac1a1860b18fa053c02083e1007903063b489e919da084c49c40818002005c09c8a09116e28fc00187691bee1ad435b89390c161a4c0d486750cee3e2c1ad870906b20d0c10681fd0189006618c8b371bde0cec6cc89e8802f005c00c8a09117229cc49687690006185c497844f0a72369c71d847d06322ed421280e11bdd005e0008a09116e1da449684c70102171c1c98357003228fc45f89d3105e000c05d8901068e005c47480d31272182c34980bd018227ec00e8391019e3ca41ec835f07a1034e35b826f01a503060008abf098e030401180df07420efc4cd8cb50d6a3d4c1e98bc1023a1e9a00bc39302be13cc00b85ef127214b407040cf8002002c0d1828b1f16425c03e83d881831a7405e40bf8042182c34e835b1e5102060008019000624b405d8a09118221e445b8a3f117e2a143b48347017e23a4040860b01821a4c05e801d018a18fc0c289011fe224d464b81751a4e052c3c140c5a10a0aac1df40c1800207dc55f80bd13f6008c07a81ab21e6101419740bf80020064001892d059a02043058693017a025400e80731ab22f3c7c5835f1e51020650488b7147e1da41a388b914e624d46b08080817b000401083570c160d6c8688f29080a002c1068b0704ad025600089fb004603d40d5800103da0af2040cc4f1cf6268c062893880332824001801901020246000848f09d623444bc8021066a06ac55f827905b608ec7c5817b13fa03b40c68fbf09721a0c09b4081952a1da402dc935006701d404040198006022c02d8003125a000404584a30c2e02ec474893500ea282445b8a3f0ed20d1c46087bd117e20bc54288b914e635846278e7b13461e743d587db104a1fd4480800f043600cc0dc809100320c641bf85cd14ed024603a81991add022e00082cd09de049a001c11700ca000a022c3190e75000e49b893f008a000c2fc8717117222fc45b887f14e6274c51f81d7107224b449880390c86113c4974045808a075449640458002022c1a1836b221e000c2fc8717117222fc45b88c110fe29cc40489d3147e1ef40eb8e79107224b449880390c861e8418d87e10e72040407b80fd11d20f54190864b008a05b40b582f28007045c0328117126e24fc0018091125a24bc2e38a09117234ec0ea809519320e4c45b88bf105e005c00988e9017217e41d88e4b120206246dc82e91b9502e60008c99059609ec11a824b0b3a029a055c0751b4e03046d2401780020e4c0af82cd09e6092c2f74003926e24fc38c88b7147e22fc4e988b914e621fc04885f903ae000c00b40a78cfe426464c40958e2e22e443f85f914e6075c45b87830e6e3a4c18d810907562cdc232842c802f01d40d88717116e28fc45f89d3117229cc5268941128e064c4a48e791e6e39ec53b8bcb002e05d43ce4091822e24fc04880ef012a24b2051c001034a067479682f0813f000413d8105059613ac247844902ce2b4423a856505de044c0ab86830dde3afc7d0409583aa24da048c08b022d0236539848d0005022e496893f126e06c438b88b914e6123445b8a3f117e274c001c0031269021e03a81b1131a25f4040c533081101d614a800080bf0c9462d40558692370a026cc2f0e6a14e44ab404b9262027c497403d86be33d201cc59b06921d4a000c039000100960e98011863614fc39c400394e6358462780ce8003025c08b804b0006245c00880010b7203cc012871b117222fc45b88c11156274c56c8283126200d649783631201009604789388003004401e804b0006245c04785b90002)))) (q (q (ReplayFast.packedGroup 6 0x204a009c00104f60c8c536835321bd002e000800303620c8c02c8005134e227c458834506b23f8c2be80a0800b00041ab83230512026a001c0030026327408b801d02be000c0098005125e002c2dc853908fa24b404e82bf011e07a44808931127218041ea80411b4a12ac02983a3055e02140338a29050e116414281bb0ef210a400b401d800a24bc005809d126a1dbc07885b8800b0004002800b00060afc0154005822e0014005892f0b7214e423e808f041e24dc49c83b1163e3202002c00b000a002c2dc89350ede14cc38a88b914e6013c07d4013800202ec00589370b72045c009892f0a7211f404780688027000405d800b0b72000c15f808f128a00f408b89371932013402a876f126a3dac009801f1e5a014400e893110fa120c031827d0fa9018e0008f2d193e107c05180b5022a06fc4034055800209ec7448b5700960c440c287070e02059c7d088d90c5101360f4800a809700047448e6516ad00f608b803d03de002c0478c99007a16e403587148093241416388ec807b048c0004037806e006601989568017002c08b401780ea2934422884716b205cc143828500c5002e0008003002e002c00c803d193a24fc04e8105007d01064248a4d08b21f5201fc7690e2a22dc56c80f105d6254a01ec0010032002c00b8003057e327449f815f0ed2005401a908906f60c444fd834502d211d45998fe2806b0004082827304f20094215803f19960842012c39706e50066000800b0176006449f89370ed201bc38a88b9117e22dc53989d3147e009200cc001002e02ec00c8035000624fc3b4827b00160afc0098715046a22e445f887f14e6274c39b8311159e059c0ab908f06ba2aac1318fa1049a06144a28623201500d6000827b002608d405c8399014d006600080bb04f6002c00b8003057e04143a68af5068a0c444fd837108ea08442be8399014e24fc3b483c68017000400b8003057e002c64e893f09e6057c3b480150192024c0e1827306fa0dec18889fb068a05a42284011922a0b1c47e400b8002005c00182bf017600f449f8769001600d438a88b9117e22dc53989d3147e00440e989368017000400c827b091e13ac46880a3013e3e8484786291556002c0ab822100f5006600084f302be1d3457a8019028a0d744fd84750f36114201ec0010176005c00182bf072600640778013017224fc0008017002608d405d827b00060afc3b48715117222dc5398a3f0e6a1cdc29683110be2059c0ab8345211e0d744f48aab04c63e841268185128a34e47258d40803300042088af4802f06c401e893f009200f4060804d0c2e06c40018c9d0e2a22e45398935118221e449f809d125a22dc51f8c4f1ac20d1c73d8b9b05ce37dc35a8139057e010400b8018808300041a18077057206ac12d8001009608b419b8040809b02fc49640498e2a22dc56c833d152a00ca00cc8b9116e28fc53981b11ac2313c02485870b16438400c4049916e28fc024874f0a8634e201ec1b10006030464e809d0e2a24fc49a8227036203040018c9d0e2a22e415f8a73011624b46b0803d0c2e22dc51f809d189e02042be858b009a3d5c39a80190d0e24e200cc73500321ce2026c0010006327415f86930c1602f404a89fb101601cc0d1816f136602b201ec1b10e2a22dc51f88bf13a622e4496803d12fa02344c2403d800203040018c9d03621c5445c80b1057e29cc0458357116e28fc04e892d127e02042be858b007a013435a80550dfa02a468a835b0046317413c80fe809b24dc026875080ab00041ab8055014a002c30983dd0152137c274835b012602cc4fd9055057a19fc0c28f37049d02961ab80ad014a02a2045c00106ae005404584ef1c4e326c68a813b0a5a0f146ab8e2f004603ec7a9886e8183000449680bb017f06c438a893f117222fc45b89d3147e24d45398d61189e24dc73d81dc815b0d5c1af8e61061d02a60d78257021a3232052c6111c8e0c3a040c8b7147e07cc024405586ae00b41b28367035e09440f5810d18ba0602026c58b067d00f664c81b11ac203ec39b82031dce151c18c8c4f166e33b401e404b8002130c25f86370776047a022c34519c900fe00082cd0086057c1398279082e0ddc01781410732030c1088073178900f66cc8750806b25044c58948804f00041ac819d1165006e49f804b1269001600084f900ee0b340af80c70196033400a4003822e000400d80bb0006023c2dc8027006a171c01e8005127100f60018035004e006c04785b901221c6c45c88b7149a29cc49688e9125e24e429c847d095612b430083a300ba10b41e680d9008900e607888ec806b000c0478039126a1c6c00185b9127200fc49840278002006c05d8003011e009c08289390e36180401a402780020b3404e801b0006009c015c051024d009e00185b919f603c4497401b8e36000c0478c990036009c0158945006b22fc45b88c113a600d201cc1e9000500d656c8003011e16e40f480f312721f54498892d050e00d2015c0030e360004015827b0596023c4a285b9117222fc45b887f13a62b6449b8a03030a3e840db86490d6a303c01c862902c221ec2be80f3185100e60008c0f038900ae000827b0596057c3a680dd15e9009e00d8003169a023c64c85b914e633ec026401b8e360004013801b0ede000c0478945193216e445c88bf116e) (q (ReplayFast.packedGroup 5 0x14cc29e853f004613ac4be890b130a23cc014c3a700c1009e07c80828047123c26380030976170c01f8c5d00462f5c103806f1ea5008e045802303fe0c5a00fc029004e000c005802b0042007c035807d0069009e014892f004e01944a28c9900060b8438a8e89117221fc539889501f615342a5804a804f007c001802100760104014892f0e2a22dc51f802700271c5445c8a730a72004c39a40278006002c00f8021004e0164050803d0afa0112025c06303ae085c4c689871ff201fa020c1b1008209ec05b815d18ba08e201dc34f040a01da009c47d0a72000c17087151cea2ed445c8223084a004a014c0030056008400f80790076013c033809300d2012c2dc806b06a6002403b802902ed012e032801f000600ac02a8069128a012c49b4069800600ac010801f00f2019c04980691816023c09c406980060a6c001802b00d206c400f803b009e01d2034c055000600ec0c28069128a2d5c49b40559932023c02a406780ce020203ac4eb0145015603a8c990006015403c803b010204e40464075993201a6247800300aa00ac010801f00f201a40408093076e0a9c736808880c301d40304001853a0002049c249000101b60368000811b0ab4000408b822a0002044c16700010216389800081030894000407b8336000203cc10f000101de117800080e70a2c000403b80760002037c30d000101ae5368000801b00340004069883e0002033c2b10001018e03a881280ab04ac0004053991e0002028c0751e99013e64f8000809b2294000404397b20002020cacf000100fe03c8000807b269c00040378576000201ac2b7000100ae144800080430c8c000401f8596000200bc139002d007600082890c1604d454984d6802f000400a8359177100560008059040e227c3098e1f0d2e08c2005c00100060c0c08b8001059a000c1918a51013a002c00a815f0c560ddc1a881c3007e24fa00ac1b10e2a22e454a801c80170004005800306460a241b682cd1ad20adc0448b170772008415a83f914a202741ac83af0e120e7c1e48139000a136c1ed840704ae00bc296823d01b6000c09c80050c2e06c438a88bf116e274c51f80151cea24fc03a88c110f222dc51f88bf13a622e45398a4d00060b840e381751a4e2d2c0aa401580060b844828961033e256c00281388027293453980aa8017045c000800300260c0c1668a510646027400a800b02be010c3158377127e24bc1a88769038603c401a4013822e00040018323059a2bd40098a51013a002e0d8871511722a545398a4d10fe000c1708017001600760d880f1006e258200bc075036203ec1a08fdf02063b9c2fd81d7168a) (ReplayFast.packedGroup 4 0x3c00a80110ed2004a008c00b003e258448a898d11fa00444b785391096275438d85f907660eac02e8057117222fc45b818f10fe2a144e98ad90c4634c46e38a170062268a009c00b00060b8438a8013117e22dc476896112b230dc4a989d3147e2b64833819503950056001801506b2002c000800f003e008401d80a1004a32740d8801b0e2d003e000801f0016000c002800f0ed225844c6801108fa17e438d88b907623b82007c7150006007c0008005004622e445f88b7118229cc4e98a3f0f7a1cd439c867f0446007c0008019001602c40098039039e01244b08959120a04742ca800f015e190a00cc71500262a5400c89608047000c002800b0a7214cc29e853f11da01244b08959120a1c5c45c887f00510006032800b003e000c64e803b004200ac0118139181600cc7a9802f004e1e0c33f82ed00e20034000804d01023bac02f867908aa4012013c003007600ac09c8c0b006600bc7a980270a6624d405881cf0222229c34c806c80670084037835106d1009e001802b18160084005834300b2005405080850131008e00f800b0006327400280230f0629dc33f80270016327438b8a95006a000c1708783010e1a2c02888c10f7a00f4019893e807b06d44794035922a00cc4854023800600140058c9d0e2e22e443f84a30a5a))) (q (ReplayFast.packedGroup 3 0x14e423e8da701e21e0c6a5838d084a0142007c00f002324fc001800100861c5c45b8a3f117e274c17081fa801f24bc000800f01220042007c0030086003a008c71700062a54002805b127d003e09c801c8003045c007801f0002000c005802b004201ac1a9807d00ee3bac01b400f803e0004007808f128a3264001802b00420d4c03b8eeb006e00fc001835300ee079c035800b011e32742dc871b19f6004435a8765110216c41008046802322e444a86671271003e000808f003e002c64e800f126d0006000801f0016327449b8065001f1c6c45c887f14e6251464c800305c21e0c74481d718a2040c03140018002) (q (ReplayFast.packedGroup 2 0x9cc315822b0bc6034455f905e800f0014047800306a601dc03585b90002002c00781070266309c55f8007001201ec6d8820b001a014a007c02100560de43158279186205dc01b803f1925001608b8065000a0004005800300863272002c011001e000c0008013000a005a009c717117229cc526800305c2) (ReplayFast.packedGroup 1 0x12e000c002835300ee01ac0108001001600ac04781e9000e01f4039803700a630640bb8765005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h51 h52 h58 h59 h61 h91 h100 h120 h122 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u96 := (R (R (R Z4064 u27 27) u32 32) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,Z1881,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z472 u66 66),Z3778,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1225 57),(R u57 Z2074 57),Z2758⟩,⟨⟨(R u6 Z651 6),(R (R Z4033 u27 27) u91 91),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1466,(R Z2273 u100 100),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z837 65),Z4144,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1647 1),Z2385,Z3331⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3629,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),(R u6 Z1921 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z530,Z3816,Z530,Z530⟩,(R Z1291 u58 58),Z2112,Z2787⟩,⟨⟨(R u7 Z691 7),Z4055,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1502 u32 32),Z2320,Z3087⟩,⟨Z878,Z1693,Z2409,Z3385⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3694,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1118 7),(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨Z569,Z3863,Z569,Z569⟩,Z1389,(R Z2167 u122 122),(R u51 Z2823 51)⟩,⟨⟨(R u71 Z729 71),Z4079,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1526,Z2340,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),(R (R Z1742 u66 66) u100 100),Z2430,Z3441⟩⟩,⟨⟨⟨Z440,Z3733,Z440,Z440⟩,(R u71 Z1155 71),(R u71 Z2000 71),Z2712⟩,⟨⟨Z616,Z3885,Z616,Z616⟩,Z1428,Z2218,(R u120 Z2897 120)⟩,⟨⟨(R Z787 u72 72),Z4122,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u96 Z1615 96),Z2363,(R (R Z3259 u125 125) u128 128)⟩,⟨Z1000,(R (R (R Z1797 u67 67) u100 100) u115 115),Z2468,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),Z1889,(R u57 Z2506 57)⟩,⟨⟨Z481,Z3784,Z481,Z481⟩,(R u121 Z1249 121),(R u57 Z2081 57),Z2762⟩,⟨⟨(R u70 Z664 70),Z4039,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),Z2283,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z849,Z4150,Z849,Z849⟩,(R u1 Z1655 1),Z2389,Z3339⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3652,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1089 70),(R u70 Z1935 70),Z2570⟩,⟨⟨(R Z550 u44 44),Z3833,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1295 u58 58),Z2126,(R u120 Z2792 120)⟩,⟨⟨(R u7 Z700 7),Z4061,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1511 96),(R Z2327 u125 125),(R (R Z3101 u122 122) u128 128)⟩,⟨Z886,Z1699,Z2413,Z3412⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3707,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1126 7),(R u7 Z1971 7),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z578,Z3873,Z578,Z578⟩,(R (R Z1400 u27 27) u32 32),(R (R Z2191 u44 44) u59 59),(R u120 Z2836 120)⟩,⟨⟨Z739,Z4083,Z739,Z739⟩,Z1550,Z2345,Z3211⟩,⟨Z953,Z1746,Z2437,Z3456⟩⟩,⟨⟨⟨Z450,Z3746,Z450,Z450⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z2005,(R Z2724 u61 61)⟩,⟨⟨Z625,(R (R Z4017 u27 27) u91 91),Z625,Z625⟩,Z1440,Z2222,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u1 Z802 1),Z4127,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1621 96),Z2368,Z3265⟩,⟨Z1013,(R (R (R u36 Z1823 36) u44 44) u52 52),Z2476,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3598,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1057,(R Z1900 u69 69),(R u121 Z2531 121)⟩,⟨⟨Z504,Z3791,Z504,Z504⟩,(R u121 Z1261 121),(R u121 Z2096 121),(R Z2777 u56 56)⟩,⟨⟨(R u70 Z673 70),Z4045,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,(R Z2300 u61 61),(R (R Z3050 u91 91) u115 115)⟩,⟨⟨Z860,Z4160,Z860,Z860⟩,(R u65 Z1670 65),Z2394,Z3372⟩⟩,⟨⟨⟨Z368,Z3658,Z368,Z368⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z2577⟩,⟨⟨Z556,Z3840,Z556,Z556⟩,Z1307,(R (R Z2143 u44 44) u58 58),Z2797⟩,⟨⟨(R u7 Z706 7),(R (R Z4067 u27 27) u91 91),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1516,Z2331,Z3173⟩,⟨(R Z895 u66 66),(R u36 Z1707 36),Z2418,Z3422⟩⟩,⟨⟨⟨Z417,Z3713,Z417,Z417⟩,(R u71 Z1139 71),(R u7 Z1977 7),(R u120 Z2686 120)⟩,⟨⟨Z596,Z3877,Z596,Z596⟩,Z1415,(R Z2196 u59 59),Z2847⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4089,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R u96 Z1563 96),Z2353,(R (R Z3233 u59 59) u61 61)⟩,⟨(R Z976 u52 52),(R u36 Z1751 36),(R Z2456 u44 44),Z3472⟩⟩,⟨⟨⟨Z457,Z3757,Z457,Z457⟩,(R u120 Z1196 120),(R (R Z2035 u8 8) u56 56),Z2742⟩,⟨⟨(R u6 Z635 6),Z4023,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1452 u61 61),Z2255,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u1 Z811 1),Z4132,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1630 96),Z2374,Z3317⟩,⟨(R Z1027 u5 5),Z1858,(R Z2485 u128 128),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3611,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1067 6),(R u6 Z1912 6),Z2547⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3806,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1275,(R u121 Z2104 121),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z679 70),Z4049,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2304,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨⟨(R Z870 u2 2),Z4167,(R Z870 u2 2),(R Z870 u2 2)⟩,(R u65 Z1682 65),Z2399,Z3378⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3668,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1103 70),(R u70 Z1950 70),(R Z2588 u122 122)⟩,⟨⟨Z563,Z3859,Z563,Z563⟩,(R Z1319 u122 122),Z2161,(R u51 Z2818 51)⟩,⟨⟨(R u71 Z721 71),(R (R Z4072 u27 27) u91 91),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1520 96),Z2335,(R (R Z3181 u58 58) u61 61)⟩,⟨(R u51 Z902 51),Z1725,Z2422,Z3433⟩⟩,⟨⟨⟨Z431,Z3719,Z431,Z431⟩,(R u71 Z1148 71),(R u71 Z1993 71),Z2700⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,(R u96 Z1419 96),Z2206,(R u120 Z2889 120)⟩,⟨⟨(R u96 Z777 96),Z4116,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1575,Z2359,Z3255⟩,⟨Z995,(R u51 Z1763 51),(R Z2461 u44 44),Z3488⟩⟩,⟨⟨⟨Z466,Z3762,Z466,Z466⟩,(R u120 (R u96 Z1204 96) 120),Z2064,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z644 6),Z4029,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,Z2262,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z828 65),Z4138,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R u96 Z1637 96) u128 128),Z2380,Z3321⟩,⟨Z1034,(R Z1874 u5 5),(R u57 (R u51 Z2490 51) 57),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1043,Z1883,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z473 u66 66),Z3780,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1226 57),(R u57 Z2076 57),Z2759⟩,⟨⟨(R u6 Z653 6),Z4034,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,(R Z2274 u100 100),(R u121 Z2942 121)⟩,⟨⟨Z840,Z4145,Z840,Z840⟩,(R u1 Z1649 1),Z2386,Z3333⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3632,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1077 6),(R u6 Z1923 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z533,Z3817,Z533,Z533⟩,(R Z1292 u58 58),Z2117,Z2788⟩,⟨⟨(R u7 Z694 7),Z4056,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1508 96),(R Z2323 u125 125),Z3098⟩,⟨Z880,(R u36 Z1695 36),Z2410,Z3386⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3696,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1120 7),(R u7 Z1965 7),(R u51 Z2606 51)⟩,⟨⟨Z574,Z3864,Z574,Z574⟩,Z1390,(R Z2168 u122 122),(R u51 Z2824 51)⟩,⟨⟨(R u71 Z730 71),Z4080,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1532,Z2341,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),(R (R Z1743 u66 66) u100 100),Z2433,Z3443⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3735,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1156 71),(R u71 Z2002 71),Z2713⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,Z1430,Z2219,(R u120 Z2898 120)⟩,⟨⟨Z792,Z4123,Z792,Z792⟩,(R u96 Z1616 96),Z2365,(R (R Z3260 u125 125) u128 128)⟩,⟨Z1002,(R u36 Z1800 36),Z2470,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3593,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),Z1890,(R u121 Z2519 121)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3786,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u121 Z1251 121),(R u57 Z2083 57),Z2770⟩,⟨⟨(R u70 Z667 70),Z4040,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),Z2289,(R u121 Z3026 121)⟩,⟨⟨Z854,Z4151,Z854,Z854⟩,(R u1 Z1656 1),Z2390,Z3341⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3653,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1091 70),(R u70 Z1938 70),Z2571⟩,⟨⟨(R Z551 u44 44),Z3835,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1301,(R (R Z2138 u44 44) u58 58),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z701 7),Z4062,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1512,(R Z2328 u125 125),(R (R Z3104 u122 122) u128 128)⟩,⟨Z889,Z1701,Z2414,Z3413⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3708,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),(R u7 Z1973 7),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z579,Z3874,Z579,Z579⟩,(R u96 Z1412 96),(R (R Z2193 u44 44) u59 59),(R u120 Z2840 120)⟩,⟨⟨Z746,Z4085,Z746,Z746⟩,(R (R Z1555 u27 27) u32 32),Z2346,Z3219⟩,⟨Z959,(R u36 Z1747 36),Z2439,Z3469⟩⟩,⟨⟨⟨Z451,Z3749,Z451,Z451⟩,(R u96 Z1191 96),Z2011,(R Z2726 u61 61)⟩,⟨⟨(R Z627 u69 69),Z4018,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1442,Z2250,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u1 Z804 1),Z4129,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1624 96),Z2369,Z3267⟩,⟨Z1019,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2479,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3602,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1060 6),(R Z1901 u69 69),(R u121 Z2532 121)⟩,⟨⟨Z507,Z3801,Z507,Z507⟩,(R Z1263 u91 91),(R u121 Z2098 121),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z674 70),Z4046,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,(R Z2301 u61 61),Z3052⟩,⟨⟨Z863,Z4161,Z863,Z863⟩,(R u65 Z1673 65),Z2395,Z3373⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3661,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1099 70),(R u70 Z1946 70),Z2579⟩,⟨⟨Z557,Z3841,Z557,Z557⟩,Z1312,Z2152,Z2804⟩,⟨⟨(R u71 Z714 71),(R (R Z4068 u27 27) u91 91),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,Z2332,Z3178⟩,⟨(R Z896 u66 66),Z1710,Z2419,Z3425⟩⟩,⟨⟨⟨Z421,Z3715,Z421,Z421⟩,(R u71 Z1142 71),(R u7 Z1978 7),Z2688⟩,⟨⟨Z599,Z3878,Z599,Z599⟩,Z1416,Z2201,(R Z2858 u115 115)⟩,⟨⟨Z769,Z4113,Z769,Z769⟩,(R u96 Z1564 96),Z2356,(R (R Z3234 u59 59) u61 61)⟩,⟨(R Z977 u52 52),(R u51 (R u36 Z1752 36) 51),(R Z2458 u44 44),Z3473⟩⟩,⟨⟨⟨Z459,Z3758,Z459,Z459⟩,(R u120 (R u96 Z1198 96) 120),(R u120 Z2045 120),Z2745⟩,⟨⟨(R u6 Z638 6),Z4024,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1453 u61 61),Z2256,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z814,Z4133,Z814,Z814⟩,(R u96 Z1634 96),Z2376,Z3318⟩,⟨(R Z1028 u5 5),Z1860,(R Z2486 u128 128),Z3534⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3613,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1069 6),(R u6 Z1914 6),Z2548⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3810,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1277,(R u121 Z2106 121),Z2784⟩,⟨⟨Z682,Z4052,Z682,Z682⟩,Z1491,Z2306,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z872,(R u65 Z1684 65),Z2401,Z3380⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3670,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1105,(R u70 Z1951 70),(R Z2589 u122 122)⟩,⟨⟨Z564,Z3860,Z564,Z564⟩,(R Z1320 u122 122),(R Z2164 u122 122),(R u51 Z2819 51)⟩,⟨⟨(R u71 Z723 71),(R (R Z4074 u27 27) u91 91),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1522 96),Z2336,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u51 Z905 51),Z1727,Z2424,Z3434⟩⟩,⟨⟨⟨Z433,Z3721,Z433,Z433⟩,(R u71 Z1150 71),(R u71 Z1994 71),Z2703⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,(R u96 Z1420 96),Z2213,(R u120 Z2891 120)⟩,⟨⟨Z778,Z4118,Z778,Z778⟩,Z1576,Z2360,Z3256⟩,⟨Z997,Z1783,Z2463,Z3489⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3763,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u120 (R u96 Z1207 96) 120),(R u57 Z2067 57),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z647 6),Z4030,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1459,Z2265,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4139,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u96 Z1638 96) u128 128),Z2381,Z3323⟩,⟨Z1035,(R Z1875 u5 5),(R u57 Z2493 57),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3583,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1045,Z1884,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z474,Z3782,Z474,Z474⟩,(R u57 Z1234 57),(R u57 Z2078 57),Z2760⟩,⟨⟨Z656,Z4037,Z656,Z656⟩,Z1471,(R Z2275 u100 100),(R u121 Z2943 121)⟩,⟨⟨Z845,Z4146,Z845,Z845⟩,(R u1 Z1650 1),Z2387,Z3335⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3633,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1079,(R u6 Z1924 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z535,Z3823,Z535,Z535⟩,(R Z1293 u58 58),Z2122,(R u120 Z2790 120)⟩,⟨⟨(R u7 Z695 7),Z4058,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1509 96),(R Z2325 u125 125),(R (R Z3099 u122 122) u128 128)⟩,⟨Z882,(R u36 Z1696 36),Z2411,Z3388⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3697,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),(R u7 Z1967 7),(R u51 Z2607 51)⟩,⟨⟨Z575,Z3866,Z575,Z575⟩,Z1391,(R Z2169 u122 122),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z732 71),Z4081,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,Z2342,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R Z1744 u66 66),Z2434,Z3445⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3737,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1158,(R u71 Z2003 71),(R Z2721 u61 61)⟩,⟨⟨Z619,Z4015,Z619,Z619⟩,Z1431,Z2220,(R u120 Z2901 120)⟩,⟨⟨(R u1 Z795 1),Z4124,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1618 96),Z2366,(R (R Z3261 u125 125) u128 128)⟩,⟨Z1003,(R (R (R u36 Z1820 36) u44 44) u52 52),Z2472,Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3595,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1054 u69 69),Z1892,(R u121 Z2522 121)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3787,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u121 Z1252 121),Z2086,Z2771⟩,⟨⟨(R u70 Z668 70),Z4041,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),(R Z2297 u61 61),(R u121 Z3028 121)⟩,⟨⟨Z856,Z4152,Z856,Z856⟩,(R u1 Z1659 1),Z2392,Z3351⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3654,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1093 70),(R u70 Z1940 70),Z2573⟩,⟨⟨(R Z552 u44 44),Z3837,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1303,(R (R Z2140 u44 44) u58 58),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z703 7),(R (R Z4063 u27 27) u91 91),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1513,Z2329,Z3158⟩,⟨(R Z892 u66 66),(R u36 Z1704 36),Z2415,Z3415⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3710,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1129 7),(R u7 Z1974 7),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,(R u96 Z1413 96),(R (R Z2194 u44 44) u59 59),(R u120 Z2841 120)⟩,⟨⟨Z752,Z4087,Z752,Z752⟩,(R (R Z1559 u27 27) u32 32),Z2348,Z3231⟩,⟨(R Z973 u52 52),(R u36 Z1748 36),Z2450,Z3470⟩⟩,⟨⟨⟨Z453,Z3755,Z453,Z453⟩,(R u120 Z1193 120),(R u36 Z2016 36),Z2729⟩,⟨⟨(R Z628 u69 69),Z4021,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1450 u61 61),Z2252,(R u120 Z2908 120)⟩,⟨⟨(R u1 Z806 1),Z4130,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1625 96),Z2371,Z3270⟩,⟨Z1022,(R (R (R u36 Z1825 36) u44 44) u52 52),(R Z2482 u128 128),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3606,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1063 6),Z1905,(R Z2537 u115 115)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3803,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1269,(R u121 Z2100 121),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z676 70),Z4047,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,(R Z2302 u61 61),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z866 u2 2),Z4165,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u65 Z1676 65),Z2396,Z3375⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3663,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1100 70),(R u70 Z1947 70),Z2580⟩,⟨⟨Z559,Z3854,Z559,Z559⟩,(R Z1317 u122 122),Z2154,Z2806⟩,⟨⟨(R u71 Z717 71),(R (R Z4069 u27 27) u91 91),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1518 96),Z2333,(R (R Z3179 u58 58) u61 61)⟩,⟨(R Z897 u66 66),(R Z1718 u2 2),Z2420,Z3427⟩⟩,⟨⟨⟨Z424,Z3716,Z424,Z424⟩,(R u71 Z1144 71),(R u71 Z1988 71),(R u120 Z2691 120)⟩,⟨⟨(R Z601 u5 5),Z3879,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,Z2202,(R u120 Z2886 120)⟩,⟨⟨(R u96 Z771 96),Z4114,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1569 96),Z2357,(R (R Z3237 u59 59) u61 61)⟩,⟨Z986,(R u51 (R u36 Z1754 36) 51),Z2459,Z3477⟩⟩,⟨⟨⟨Z460,Z3759,Z460,Z460⟩,(R u96 Z1200 96),(R u120 Z2051 120),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z641 6),Z4025,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1454 u61 61),Z2259,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u96 Z1635 96) u128 128),Z2377,Z3319⟩,⟨Z1031,Z1866,(R Z2487 u128 128),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3620,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),(R u6 Z1915 6),Z2551⟩,⟨⟨Z527,Z3811,Z527,Z527⟩,Z1280,(R u121 Z2107 121),Z2785⟩,⟨⟨Z686,Z4053,Z686,Z686⟩,Z1499,Z2311,(R (R (R Z3078 u44 44) u52 52) u58 58)⟩,⟨Z873,(R u65 Z1685 65),Z2404,Z3382⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3689,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1110,Z1952,(R Z2591 u122 122)⟩,⟨⟨Z565,Z3861,Z565,Z565⟩,(R Z1321 u122 122),Z2165,Z2820⟩,⟨⟨(R u71 Z726 71),(R (R Z4075 u27 27) u91 91),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1523 96),Z2337,Z3204⟩,⟨(R (R Z919 u3 3) u27 27),Z1736,Z2425,Z3437⟩⟩,⟨⟨⟨Z434,Z3722,Z434,Z434⟩,(R u71 Z1152 71),(R u71 Z1997 71),Z2706⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,Z1421,Z2215,(R u120 Z2892 120)⟩,⟨⟨(R u96 Z781 96),Z4120,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1586 u91 91),Z2361,Z3257⟩,⟨Z998,(R (R (R Z1795 u67 67) u100 100) u115 115),Z2465,Z3491⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3775,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1216,(R u57 Z2070 57),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z648 6),Z4031,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1460,Z2268,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z832 65),Z4140,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u96 Z1639 96) u128 128),Z2382,Z3327⟩,⟨Z1037,(R Z1876 u5 5),(R u57 Z2496 57),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z1886,(R u57 Z2505 57)⟩,⟨⟨Z478,Z3783,Z478,Z478⟩,(R u57 Z1235 57),(R u57 Z2080 57),Z2761⟩,⟨⟨(R u70 Z661 70),Z4038,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),Z2276,(R u121 Z2944 121)⟩,⟨⟨Z847,Z4148,Z847,Z847⟩,(R u1 Z1653 1),Z2388,Z3337⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3639,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1086 70),(R u6 Z1925 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z549 u44 44),Z3830,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1294 u58 58),Z2124,(R u120 Z2791 120)⟩,⟨⟨(R u7 Z697 7),Z4060,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1510 96),(R Z2326 u125 125),(R (R Z3100 u122 122) u128 128)⟩,⟨Z884,Z1698,Z2412,Z3390⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3703,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),(R u7 Z1968 7),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z576,Z3868,Z576,Z576⟩,Z1395,Z2170,(R u120 Z2835 120)⟩,⟨⟨Z735,Z4082,Z735,Z735⟩,Z1549,Z2343,(R (R Z3210 u122 122) u128 128)⟩,⟨Z951,(R (R Z1745 u66 66) u100 100),Z2435,Z3446⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3739,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1164,(R u71 Z2004 71),(R Z2722 u61 61)⟩,⟨⟨Z622,Z4016,Z622,Z622⟩,Z1434,Z2221,(R u120 Z2904 120)⟩,⟨⟨(R u1 Z798 1),Z4125,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1619 96),Z2367,(R Z3263 u125 125)⟩,⟨Z1004,(R (R u36 Z1821 36) u44 44),Z2474,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3596,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1056 u69 69),Z1895,(R u121 Z2523 121)⟩,⟨⟨Z501,Z3789,Z501,Z501⟩,(R u121 Z1260 121),(R u121 Z2093 121),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z670 70),Z4043,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),(R Z2299 u61 61),(R u121 Z3037 121)⟩,⟨⟨Z858,Z4159,Z858,Z858⟩,Z1661,Z2393,Z3352⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3656,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1095 70),(R u70 Z1941 70),Z2574⟩,⟨⟨(R Z553 u44 44),Z3839,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1306,(R (R Z2141 u44 44) u58 58),Z2796⟩,⟨⟨(R u7 Z704 7),(R (R Z4066 u27 27) u91 91),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1514,Z2330,Z3172⟩,⟨(R Z894 u66 66),(R u36 Z1705 36),Z2416,Z3417⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3712,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1130 7),(R u7 Z1976 7),(R u120 Z2684 120)⟩,⟨⟨Z590,Z3876,Z590,Z590⟩,(R u96 Z1414 96),(R (R Z2195 u44 44) u59 59),Z2846⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4088,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R u96 Z1562 96),Z2351,(R (R Z3232 u59 59) u61 61)⟩,⟨(R Z975 u52 52),(R u51 (R u36 Z1749 36) 51),Z2455,Z3471⟩⟩,⟨⟨⟨Z454,Z3756,Z454,Z454⟩,(R u96 Z1194 96),(R u36 Z2022 36),Z2736⟩,⟨⟨Z633,Z4022,Z633,Z633⟩,(R Z1451 u61 61),Z2253,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u1 Z809 1),Z4131,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u96 Z1627 96),Z2372,Z3276⟩,⟨(R Z1025 u5 5),Z1852,(R Z2484 u128 128),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3610,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1065 6),(R u6 Z1909 6),Z2541⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3805,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1274,(R u121 Z2102 121),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z677 70),(R (R Z4048 u27 27) u91 91),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2303,(R (R (R Z3074 u52 52) u58 58) u59 59)⟩,⟨⟨(R Z868 u2 2),Z4166,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u65 Z1679 65),Z2398,Z3376⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3665,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1102 70),(R u70 Z1949 70),Z2583⟩,⟨⟨Z560,Z3858,Z560,Z560⟩,(R Z1318 u122 122),Z2158,(R u51 Z2817 51)⟩,⟨⟨(R u71 Z720 71),(R (R Z4070 u27 27) u91 91),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1519 96),Z2334,(R (R Z3180 u58 58) u61 61)⟩,⟨Z898,Z1724,Z2421,Z3432⟩⟩,⟨⟨⟨Z425,Z3718,Z425,Z425⟩,(R u71 Z1146 71),(R u71 Z1991 71),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R Z602 u5 5),Z3880,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1418 96),Z2203,(R u120 Z2888 120)⟩,⟨⟨(R u96 Z775 96),Z4115,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1570 96),Z2358,Z3254⟩,⟨Z992,(R u51 Z1760 51),(R Z2460 u44 44),Z3483⟩⟩,⟨⟨⟨Z463,Z3760,Z463,Z463⟩,(R u120 Z1202 120),(R (R Z2059 u72 72) u100 100),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z642 6),Z4027,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1456,Z2261,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z824 65),Z4137,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u96 Z1636 96) u128 128),Z2378,Z3320⟩,⟨Z1032,Z1869,Z2488,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3623,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),(R u6 Z1918 6),Z2560⟩,⟨⟨Z528,Z3813,Z528,Z528⟩,Z1286,(R u121 Z2109 121),Z2786⟩,⟨⟨(R u7 Z688 7),Z4054,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1500,Z2317,Z3086⟩,⟨Z875,Z1687,Z2406,Z3384⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3690,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),Z1958,(R Z2592 u122 122)⟩,⟨⟨Z566,Z3862,Z566,Z566⟩,Z1375,(R Z2166 u122 122),Z2821⟩,⟨⟨(R u71 Z727 71),(R (R Z4076 u27 27) u91 91),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,Z2339,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z925,(R (R Z1741 u66 66) u100 100),Z2427,Z3439⟩⟩,⟨⟨⟨Z437,Z3724,Z437,Z437⟩,(R u71 Z1153 71),(R u71 Z1999 71),Z2707⟩,⟨⟨Z613,Z3884,Z613,Z613⟩,(R Z1425 u91 91),Z2217,(R u120 Z2895 120)⟩,⟨⟨(R u96 Z784 96),Z4121,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1614 96),Z2362,(R (R Z3258 u125 125) u128 128)⟩,⟨Z999,(R (R (R Z1796 u67 67) u100 100) u115 115),Z2466,Z3495⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3776,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 Z1223 57),(R u57 Z2072 57),Z2753⟩,⟨⟨(R u6 Z650 6),Z4032,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,(R Z2271 u100 100),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z834 65),Z4142,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1644 1),Z2383,Z3328⟩,⟨Z1039,Z1880,(R u57 Z2497 57),Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
