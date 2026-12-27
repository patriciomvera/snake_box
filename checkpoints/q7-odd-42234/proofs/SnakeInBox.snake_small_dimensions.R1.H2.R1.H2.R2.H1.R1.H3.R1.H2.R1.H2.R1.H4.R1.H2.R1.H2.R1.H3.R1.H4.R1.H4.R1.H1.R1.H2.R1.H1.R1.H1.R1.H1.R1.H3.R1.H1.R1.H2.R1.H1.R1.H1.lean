import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1144050661371723990) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 123156577386536) (lf 22542605918217) (lf 22542605918217)) (lf 117111747322053) (lf 69825498701911)) (node (node (lf 117110136283283) (lf 3178761) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992683) (lf 1835104) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443753096) (lf 7181475939)) (node (node (lf 102815008776339) (lf 3522871) (lf 102815008776339) (lf 102815008776339)) (lf 101716973740181) (lf 53331750412361) (lf 57731273498665)) (node (node (lf 123156108132504) (lf 3539301) (lf 123156108132504) (lf 123156108132504)) (lf 516155) (lf 119311441666201) (lf 69826438324327))) (node (node (node (lf 13423149193) (lf 136904835801273) (lf 13423149193) (lf 13423149193)) (node (lf 97318121808009) (lf 1474612) (lf 97318121808009) (lf 97318121808009)) (lf 56630687948871) (lf 140202833862875)) (node (node (lf 5838725143) (lf 3195157) (lf 5838725143) (lf 5838725143)) (node (lf 4228243495) (lf 2080894) (lf 4228243495) (lf 4228243495)) (lf 129207314800843) (lf 15772442819)) (node (node (lf 6241624093) (lf 3227973) (lf 6241624093) (lf 6241624093)) (lf 170428463366166) (lf 6107619411) (lf 136904835915945)) (node (node (lf 12013887651) (lf 3285391) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 9150593986187843141784) (lf 16040911023))) (node (node (node (lf 1543675923) (lf 141304358887647) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 125357748158536) (lf 58827831894059) (lf 58827831894059)) (lf 1035945575865450695) (lf 9371954918371161194654)) (node (node (lf 1261025489527668744) (lf 3211553) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3288703017) (lf 13758980293) (lf 130307766132901)) (node (node (lf 6375612447) (lf 3342673) (lf 6375612447) (lf 6375612447)) (lf 11584834533905444192282) (lf 121510330671253) (lf 61030076801067)) (node (node (lf 125905424130211) (lf 3506553) (lf 125905424130211) (lf 125905424130211)) (lf 4765294659) (lf 122060556427418) (lf 16040927441))) (node (node (node (lf 29138736029715) (lf 141304291852512) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064430763) (lf 123159664394326) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 114912455614601) (lf 123710025179297)) (node (node (lf 7969822190145161576596) (lf 3178801) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 6375989319) (lf 13208337187768711561254)) (node (node (lf 14966841503) (lf 3440987) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 135804653084887) (lf 1071986469458493610)) (node (node (lf 3154452519) (lf 116558433779736) (lf 3154452519) (lf 3154452519)) (lf 55530236715075) (lf 123709890977949) (lf 1153052362061512880)))) (node (node (node (node (lf 1335443) (lf 3080313) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331929636) (lf 136350717116456) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 954875284611965122) (lf 52232909938767)) (node (node (lf 117110136348821) (lf 3195149) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 136354743648356) (lf 15906250925) (lf 15906250925)) (lf 58829979639883) (lf 6913024067)) (node (node (lf 837756402579759250) (lf 3506491) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996881045) (lf 14027448525) (lf 66527500738633)) (node (node (lf 2885984291) (lf 3457383) (lf 2885984291) (lf 2885984291)) (lf 516143) (lf 123709622493337) (lf 69826438324271))) (node (node (node (lf 147339658756124) (lf 1121531562716496056) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222793) (lf 117660227125306) (lf 101716705222793) (lf 101716705222793)) (lf 118210990497987) (lf 123710025162911)) (node (node (lf 118208171548823) (lf 3211543) (lf 118208171548823) (lf 118208171548823)) (lf 11879702695) (lf 1053962173398221003) (lf 59930430972003)) (node (node (lf 14832345243) (lf 3342663) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 6107586579) (lf 15638241449)) (node (node (lf 29139809902627) (lf 3359091) (lf 29139809902627) (lf 29139809902627)) (lf 139650796044446) (lf 51133398212635) (lf 131407411994831))) (node (node (node (lf 1812127763) (lf 140204310388927) (lf 1812127763) (lf 1812127763)) (node (lf 96218878664867) (lf 1638472) (lf 96218878664867) (lf 96218878664867)) (lf 40136939708425) (lf 1843297)) (node (node (lf 101715631349911) (lf 3227941) (lf 101715631349911) (lf 101715631349911)) (lf 11879702697) (lf 14832771277) (lf 1062977070778040484)) (node (node (lf 4228112407) (lf 3424597) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 118761551593620) (lf 13355929156955920744490)) (node (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (lf 5033746499) (lf 1810525) (lf 17248919785))) (node (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 136353804124246) (lf 3288703019) (lf 3288703019)) (lf 128107132035269) (lf 141302345474257)) (node (node (lf 1269787) (lf 3309873) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 14027448519) (lf 128108608643239)) (node (node (lf 53328528793625) (lf 3318163) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504365) (lf 999917878962077846) (lf 59930565189709)) (node (node (lf 6912598055) (lf 125354526933016) (lf 6912598055) (lf 6912598055)) (lf 46734412161093) (lf 123709890928797) (lf 679987)))) (node (node (node (node (lf 1122313) (lf 141303956299993) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 109963242962996) (lf 97318121824421) (lf 97318121824421)) (lf 1026937276964864197) (lf 69825364451359)) (node (node (lf 954862087519248530) (lf 3326221) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8707709976289488486564) (lf 136354877866086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328519692063703115) (lf 106993846205060452603936802)) (node (node (lf 1946378261) (lf 3375425) (lf 1946378261) (lf 1946378261)) (lf 846776247694688404) (lf 14027432137) (lf 15638257893)) (node (node (lf 87650737709102135901454371) (lf 3391851) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341855) (lf 136904298930377) (lf 13503584176538449985582))) (node (node (node (lf 13691617436) (lf 69826438225983) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034123428) (lf 128655343566906) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023060679) (lf 140202699612375)) (node (node (lf 117658348617879) (lf 3408153) (lf 117658348617879) (lf 117658348617879)) (lf 12819226795) (lf 7315497035) (lf 13134568226422340206628)) (node (node (lf 12684861589) (lf 3457353) (lf 12684861589) (lf 12684861589)) (lf 136351858458776) (lf 46734814781461) (lf 16712016073)) (node (node (lf 55528894275619) (lf 3506547) (lf 55528894275619) (lf 55528894275619)) (lf 4228259873) (lf 12765570287955624935450) (lf 140203773452495))) (node (node (node (lf 10134659219) (lf 1153061708850118846) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 123159530176596) (lf 129204227498147) (lf 129204227498147)) (lf 12101532526851584983048) (lf 1585320401457348640)) (node (node (lf 119307817394325) (lf 3408169) (lf 119307817394325) (lf 119307817394325)) (lf 434227) (lf 15906611405) (lf 1892455)) (node (node (lf 10805829783) (lf 3359063) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 52232641470487) (lf 130307900334251)) (node (node (lf 810742502202319010) (lf 3441023) (lf 810742502202319010) (lf 810742502202319010)) (lf 13624713411) (lf 51133398294605) (lf 17248886993))) (node (node (node (lf 10182836931263069331474) (lf 3326211) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094042157) (lf 126458467762266) (lf 4094042157) (lf 4094042157)) (lf 128106595131529) (lf 9445746397716005191888)) (node (node (lf 10404224882845128286226) (lf 3473717) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 29140480991253) (lf 14966972619) (lf 9076870068535266394278)) (node (node (lf 6509830173) (lf 3440993) (lf 6509830173) (lf 6509830173)) (lf 11658617006051033448476) (lf 123709622509781) (lf 15906726093)) (node (node (lf 127005338443943) (lf 1245208) (lf 127005338443943) (lf 127005338443943)) (lf 11953868503918762827842) (lf 995415378645057692) (lf 1859763)))) (node (node (node (node (lf 145140367032329) (lf 136905775325369) (lf 145140367032329) (lf 145140367032329)) (node (lf 101716705222823) (lf 125356405981236) (lf 101716705222823) (lf 101716705222823)) (lf 47834058006599) (lf 105785658228184424664121374)) (node (node (lf 2080579607) (lf 3260687) (lf 2080579607) (lf 2080579607)) (node (lf 4228259887) (lf 1917034) (lf 4228259887) (lf 4228259887)) (lf 129206375243971) (lf 15369789603)) (node (node (lf 4093911069) (lf 3547567) (lf 4093911069) (lf 4093911069)) (lf 4228177943) (lf 5839167571) (lf 16712016103)) (node (node (lf 15235063971) (lf 3244397) (lf 15235063971) (lf 15235063971)) (lf 69823216705583) (lf 9150593986187843240136) (lf 16040943823))) (node (node (node (lf 1695903) (lf 1720444884026638398) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 116561655005256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023109831) (lf 140202699579599)) (node (node (lf 18143619751945) (lf 3195163) (lf 18143619751945) (lf 18143619751945)) (lf 16040583343) (lf 6241755205) (lf 128108474425541)) (node (node (lf 1302559) (lf 3260747) (lf 1302559) (lf 1302559)) (lf 94902964506261946789871642) (lf 1531274456545656852) (lf 9150634525732254580904)) (node (node (lf 55528894341157) (lf 3408249) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969645944864) (lf 122610379350171) (lf 17248936173))) (node (node (node (lf 12013723795) (lf 17249067257) (lf 12013723795) (lf 12013723795)) (node (lf 129205167055019) (lf 136353669906516) (lf 129205167055019) (lf 129205167055019)) (lf 119310502125765) (lf 123710025212113)) (node (node (lf 101715631349897) (lf 3195179) (lf 101715631349897) (lf 101715631349897)) (lf 483379) (lf 5436465223) (lf 56631493189671)) (node (node (lf 12819095707) (lf 3490135) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 1540282755446358038) (lf 131407411765419)) (node (node (lf 1026919682631073957) (lf 92369177608216) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 15235375299) (lf 12839366271999406604316) (lf 1153052362330144976))) (node (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 125359358771296) (lf 7315365933) (lf 7315365933)) (lf 7969930299079227113608) (lf 9445746397715736690848)) (node (node (lf 120407194837147) (lf 3408183) (lf 120407194837147) (lf 120407194837147)) (lf 1387137825643986964) (lf 16040845519) (lf 9076870067985174806694)) (node (node (lf 123705863954585) (lf 3375461) (lf 123705863954585) (lf 123705863954585)) (lf 103916332548252) (lf 123709622509769) (lf 15906676941)) (node (node (lf 126455515512999) (lf 109962437656616) (lf 126455515512999) (lf 126455515512999)) (lf 125907571876035) (lf 53332690034767) (lf 16712130775))))) (node (node (node (node (node (lf 548883) (lf 2039929) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 125355600674856) (lf 26940786663433) (lf 26940786663433)) (lf 125907840344261) (lf 53332690001951)) (node (node (lf 99516339658901) (lf 3211529) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 139653010145376) (lf 15906218155) (lf 15906218155)) (lf 1663051) (lf 6778806339)) (node (node (lf 120407194820755) (lf 3359035) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447589) (lf 53331750395977) (lf 66527500755017)) (node (node (lf 123156108116120) (lf 3359079) (lf 123156108116120) (lf 123156108116120)) (lf 4228341807) (lf 136903762043033) (lf 61030076833871))) (node (node (node (lf 368669) (lf 1153058410315186392) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 139650057355316) (lf 128104984289445) (lf 128104984289445)) (lf 12027664488512367419458) (lf 123710025195679)) (node (node (lf 10256777031044749778962) (lf 3227925) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 7449468967) (lf 129207314768067) (lf 15772442787)) (node (node (lf 10805813403) (lf 3342661) (lf 10805813403) (lf 10805813403)) (lf 1396149972701069334) (lf 5839151171) (lf 128108608430249)) (node (node (lf 15235113123) (lf 3309935) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 9150593986187708924056) (lf 17114718415))) (node (node (node (lf 1812111379) (lf 141304358887615) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 126457259802696) (lf 58827831861283) (lf 58827831861283)) (lf 1035945575865442498) (lf 9371954918371161129118)) (node (node (lf 88520954929301) (lf 3359011) (lf 88520954929301) (lf 88520954929301)) (lf 1369121227842879528) (lf 14832738507) (lf 128108474179749)) (node (node (lf 2080595991) (lf 3227987) (lf 2080595991) (lf 2080595991)) (lf 105016045559987) (lf 120960776315076) (lf 13355938164705535475786)) (node (node (lf 99517413499043) (lf 3539321) (lf 99517413499043) (lf 99517413499043)) (lf 5033730115) (lf 999920078253801626) (lf 16040927409))) (node (node (node (lf 46730922074131) (lf 3162371) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944578930204834) (lf 125358687682646) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128107668906183) (lf 141302345490641)) (node (node (lf 7969822186296669536392) (lf 3211569) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550840499) (lf 7449731143) (lf 13208364209916567142438)) (node (node (lf 8191210140627843104918) (lf 3277149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124085) (lf 119311441649815) (lf 1062978719843958954)) (node (node (lf 56628003282983) (lf 117657945423896) (lf 56628003282983) (lf 56628003282983)) (lf 46734412128323) (lf 121510733455565) (lf 1153051262549885104)))) (node (node (node (node (lf 1597587) (lf 25233924200) (lf 1597587) (lf 1597587)) (node (lf 10920940888539839889416) (lf 1376296) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1026932878649893058) (lf 69825364451415)) (node (node (lf 810733705035423890) (lf 3244301) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12684992677) (lf 1867876) (lf 12684992677) (lf 12684992677)) (lf 58829979607107) (lf 6913024035)) (node (node (lf 981871590655615122) (lf 3522875) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571364) (lf 14027448521) (lf 66527500738601)) (node (node (lf 3422855203) (lf 3506535) (lf 3422855203) (lf 3422855203)) (lf 516127) (lf 136903762026697) (lf 69826438291535))) (node (node (node (lf 1417373) (lf 9445854497302006923448) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 123157785346106) (lf 128105521225897) (lf 128105521225897)) (lf 127007083520195) (lf 140202833862863)) (node (node (lf 118208171532435) (lf 3227927) (lf 118208171532435) (lf 118208171532435)) (lf 12819243183) (lf 1679437) (lf 59930162520101)) (node (node (lf 10805813397) (lf 3375433) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 102157552558725185994768402) (lf 136904835899593)) (node (node (lf 55528088969251) (lf 3391859) (lf 55528088969251) (lf 55528088969251)) (lf 1144019321196232862) (lf 52232909905947) (lf 131407411994799))) (node (node (node (lf 3422740499) (lf 140204310257855) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (lf 57729796874311) (lf 53332690051153)) (node (node (lf 119307817394327) (lf 3309861) (lf 119307817394327) (lf 119307817394327)) (lf 11879686313) (lf 15906513101) (lf 1044961022799544484)) (node (node (lf 6375596055) (lf 3473749) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 120960574849172) (lf 13355938164155175485482)) (node (node (lf 125905692598437) (lf 3359103) (lf 125905692598437) (lf 125905692598437)) (lf 6644359235) (lf 53332555817045) (lf 15906709713))) (node (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 1753174) (lf 3020251173) (lf 3020251173)) (lf 114912455598217) (lf 123709890896033)) (node (node (lf 50031738724379) (lf 3375413) (lf 50031738724379) (lf 50031738724379)) (lf 12550824083) (lf 14966989007) (lf 135805726957799)) (node (node (lf 6509830175) (lf 3342687) (lf 6509830175) (lf 6509830175)) (lf 33539064504349) (lf 1108007568621101206) (lf 59930565189677)) (node (node (lf 10847144907794660253730) (lf 126454038577176) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 55530505183301) (lf 1008927827197329612) (lf 203416228479026)))) (node (node (node (node (lf 40134926082057) (lf 141303956299961) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 116560312827956) (lf 101716168335525) (lf 101716168335525)) (lf 1630279) (lf 69825364418639)) (node (node (lf 954862087519273109) (lf 3162383) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1433647) (lf 1884262) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 15504023779)) (node (node (lf 4093878299) (lf 3408193) (lf 4093878299) (lf 4093878299)) (lf 846777897163456660) (lf 15101206733) (lf 136904835916005)) (node (node (lf 11208532131) (lf 3539307) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 123709622395033) (lf 13503584176538181550126))) (node (node (node (lf 385055) (lf 210015244632158) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 136351925076026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211393151171) (lf 122610245099679)) (node (node (lf 117658348609682) (lf 3424537) (lf 117658348609682) (lf 117658348609682)) (lf 16040452267) (lf 5436448837) (lf 13134550210374361710628)) (node (node (lf 14832345237) (lf 3490121) (lf 14832345237) (lf 14832345237)) (lf 136351858360472) (lf 1531274456545771588) (lf 16712016041)) (node (node (lf 29140078370853) (lf 3539315) (lf 29140078370853) (lf 29140078370853)) (lf 4094042145) (lf 12765561280206010400794) (lf 140203773452463))) (node (node (node (lf 10403094675) (lf 1153061708849987774) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 125358553464916) (lf 129205167038635) (lf 129205167038635)) (lf 12101532530700077023240) (lf 12986944728738600452128)) (node (node (lf 101715094446217) (lf 3457321) (lf 101715094446217) (lf 101715094446217)) (lf 3959857203) (lf 8707854109071898132676) (lf 61029942616163)) (node (node (lf 12819112095) (lf 3408215) (lf 12819112095) (lf 12819112095)) (lf 102816351084699) (lf 47834326425623) (lf 130307900137643)) (node (node (lf 1026915284316102818) (lf 3473791) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 15235326147) (lf 51133398294557) (lf 17248886961))) (node (node (node (lf 10182981046451145187346) (lf 3350935) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315267629) (lf 136354072559706) (lf 7315267629) (lf 7315267629)) (lf 128107668971721) (lf 8302034753247350751392)) (node (node (lf 10404368998033204142098) (lf 3506485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661720085) (lf 16040714443) (lf 8781695141208057757862)) (node (node (lf 6509830169) (lf 3490145) (lf 6509830169) (lf 6509830169)) (lf 103916399665325) (lf 119311441764553) (lf 15906726061)) (node (node (lf 127005338427555) (lf 139648178307096) (lf 127005338427555) (lf 127005338427555)) (lf 11953940561512800755778) (lf 1008927826794610844) (lf 16510632114)))) (node (node (node (node (lf 110512261243017) (lf 141303956185305) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 126455917625396) (lf 101716168335497) (lf 101716168335497)) (lf 56630151028807) (lf 105785658223678075989245982)) (node (node (lf 47830836387863) (lf 3293455) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 139653681234026) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 15772475619)) (node (node (lf 6241394717) (lf 3457347) (lf 6241394717) (lf 6241394717)) (lf 170428463464486) (lf 6107603027) (lf 15638257865)) (node (node (lf 11476983971) (lf 3309933) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 8265118743802991411352) (lf 16040943791))) (node (node (node (lf 1695919) (lf 1720444884026638398) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 117661166649416) (lf 1400875) (lf 1400875)) (lf 963883583378350274) (lf 140202699579551)) (node (node (lf 1261025489527685140) (lf 3244315) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 8781505959783715651750) (lf 7315497029) (lf 130307497681093)) (node (node (lf 2214846491) (lf 3342667) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 121510599237829) (lf 1925227)) (node (node (lf 10773132750418941878306) (lf 3424633) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 175926021586976) (lf 121510733373595) (lf 16040960209))) (node (node (node (lf 12013756563) (lf 141304358969569) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022243) (lf 1736788) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147973) (lf 141302345490653)) (node (node (lf 119309428072601) (lf 3244331) (lf 119309428072601) (lf 119309428072601)) (lf 417827) (lf 6376005711) (lf 61029808136231)) (node (node (lf 14966579355) (lf 3539287) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 1540278906820018198) (lf 129207851638955)) (node (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (lf 1017924579749298371) (lf 12839366271999003951132) (lf 1153052362330144944))) (node (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (node (lf 90673421238059478307651620) (lf 126458870415456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8560226109437932765320) (lf 9445746396616225063072)) (node (node (lf 102814874558611) (lf 3424567) (lf 102814874558611) (lf 102814874558611)) (lf 1387141674136010772) (lf 8781650092566125297862) (lf 1908841)) (node (node (lf 123705863938201) (lf 3391845) (lf 123705863938201) (lf 123705863938201)) (lf 103916332482716) (lf 136904298930391) (lf 15906676909)) (node (node (lf 126455515504802) (lf 116559507521576) (lf 126455515504802) (lf 126455515504802)) (lf 117111747289283) (lf 69825498701915) (lf 17114783975))))) (node (node (node (node (node (lf 548899) (lf 25233924200) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 126455112319016) (lf 26940786647049) (lf 26940786647049)) (lf 125908377215173) (lf 69825498701903)) (node (node (lf 117108525703317) (lf 3227913) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 126459138850916) (lf 11879686309) (lf 11879686309)) (lf 50033081294923) (lf 6778806307)) (node (node (lf 120409073901723) (lf 3391803) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447573) (lf 1513254010252525640) (lf 66527500754985)) (node (node (lf 1335331) (lf 3408231) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 123709622493385) (lf 61030076833839))) (node (node (node (lf 630813) (lf 1153058410315186360) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 109963645616186) (lf 128105521160357) (lf 128105521160357)) (lf 12027736546106405347394) (lf 123710025162959)) (node (node (lf 87421443301523) (lf 3277077) (lf 87421443301523) (lf 87421443301523)) (lf 7449600047) (lf 981897982156300482) (lf 8634112179769926238370)) (node (node (lf 10537361557) (lf 3162439) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 5839151123) (lf 16712016101)) (node (node (lf 8338730055520019054755) (lf 3342703) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015844126878) (lf 1794139) (lf 17114718383))) (node (node (node (lf 3422724115) (lf 141304358756543) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 128656283091016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1646665) (lf 9371954918370892693662)) (node (node (lf 101715094462613) (lf 3391779) (lf 101715094462613) (lf 101715094462613)) (lf 97318524526761) (lf 15906480331) (lf 130307497435301)) (node (node (lf 4228112411) (lf 3375445) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 990910679573102740) (lf 13355938164705535475754)) (node (node (lf 125905692565667) (lf 3187075) (lf 125905692565667) (lf 125905692565667)) (lf 5570601027) (lf 120960977551514) (lf 17248936145))) (node (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944579064422562) (lf 126458199326806) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 119310502125705) (lf 123709890961617)) (node (node (lf 7969822190145161576584) (lf 3244337) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148170915) (lf 7449862223) (lf 13208364209366475784230)) (node (node (lf 1318945) (lf 3342685) (lf 1318945) (lf 1318945)) (lf 4094124077) (lf 122609976533143) (lf 1071985919098699946)) (node (node (lf 6912548903) (lf 119856968712216) (lf 6912548903) (lf 6912548903)) (lf 55530505150531) (lf 121510733455517) (lf 811091)))) (node (node (node (node (lf 1597603) (lf 25233924200) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331929608) (lf 139649252048936) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1026937276696404162) (lf 52232909938719)) (node (node (lf 954848893111279762) (lf 3260685) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906218149) (lf 139653278580836) (lf 15906218149) (lf 15906218149)) (lf 12175256455500821782594) (lf 7181459523)) (node (node (lf 1286173) (lf 3277117) (lf 1286173) (lf 1286173)) (lf 846777897163571348) (lf 15101206735) (lf 57731139051561)) (node (node (lf 2886000675) (lf 3539303) (lf 2886000675) (lf 2886000675)) (lf 1040447) (lf 119311307448473) (lf 69826438291503))) (node (node (node (lf 1679517) (lf 1153058409375531192) (lf 1679517) (lf 1679517)) (node (lf 128105521160329) (lf 125356808634426) (lf 128105521160329) (lf 128105521160329)) (lf 118211393167559) (lf 140202833862815)) (node (node (lf 86871620378770) (lf 3277079) (lf 86871620378770) (lf 86871620378770)) (lf 16040468655) (lf 5436448843) (lf 57731139018789)) (node (node (lf 12684894365) (lf 3408201) (lf 12684894365) (lf 12684894365)) (lf 101716906541208) (lf 1744981) (lf 136904835899561)) (node (node (lf 29140078338083) (lf 3424627) (lf 29140078338083) (lf 29140078338083)) (lf 139650795946142) (lf 12765570287955625001034) (lf 140203773485263))) (node (node (node (lf 5570224147) (lf 140203773386943) (lf 5570224147) (lf 5570224147)) (node (lf 129204361732267) (lf 117661971955796) (lf 129204361732267) (lf 129204361732267)) (lf 44535120453641) (lf 53332690051105)) (node (node (lf 119307280507017) (lf 3309863) (lf 119307280507017) (lf 119307280507017)) (lf 97318457409704) (lf 14832738501) (lf 1062975421309026468)) (node (node (lf 6375858207) (lf 3490133) (lf 6375858207) (lf 6375858207)) (lf 105015911276715) (lf 990910679573102740) (lf 131407546245323)) (node (node (lf 125906229469349) (lf 3383707) (lf 125906229469349) (lf 125906229469349)) (lf 97322144410151951708749891) (lf 53332555817037) (lf 17248919761))) (node (node (node (lf 46732801155093) (lf 3260675) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009387) (lf 139652339056726) (lf 4094009387) (lf 4094009387)) (lf 128107668906181) (lf 141302345474209)) (node (node (lf 50031738740763) (lf 3391797) (lf 50031738740763) (lf 50031738740763)) (lf 837768498751226002) (lf 16040730831) (lf 128108608413863)) (node (node (lf 2214830105) (lf 3375457) (lf 2214830105) (lf 2214830105)) (lf 4094074925) (lf 1108004270018969750) (lf 1639370194860736556)) (node (node (lf 96218610196643) (lf 128653061865496) (lf 96218610196643) (lf 96218610196643)) (lf 55531042054213) (lf 1008927827197329564) (lf 2023651)))) (node (node (node (node (lf 145138219417609) (lf 136905775456473) (lf 145138219417609) (lf 145138219417609)) (node (lf 92919941079177) (lf 117659824472116) (lf 92919941079177) (lf 92919941079177)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 1237015) (lf 3211535) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 139653412798566) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 15772459235)) (node (node (lf 6241361947) (lf 3440961) (lf 6241361947) (lf 6241361947)) (lf 4228276247) (lf 15101206729) (lf 128108608659657)) (node (node (lf 11476967587) (lf 3178861) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 136904298930329) (lf 16040943847))) (node (node (node (lf 148439304618014) (lf 210015244632126) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118005452542083208) (lf 1523770) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486173379) (lf 140202699612367)) (node (node (lf 1253401) (lf 3490073) (lf 1253401) (lf 1253401)) (lf 12819226791) (lf 6241787981) (lf 13134568224772871192612)) (node (node (lf 14832607389) (lf 3195211) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 1531274456545771540) (lf 15638012073)) (node (node (lf 55528357437477) (lf 3252619) (lf 55528357437477) (lf 55528357437477)) (lf 175926021685296) (lf 12765570287405265141786) (lf 9372022478413690945710))) (node (node (node (lf 12013707411) (lf 1153061708313116862) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 126458065109076) (lf 102816082649251) (lf 102816082649251)) (lf 12101532530700077006856) (lf 1585320401457250336)) (node (node (lf 119307280490633) (lf 3522857) (lf 119307280490633) (lf 119307280490633)) (lf 3557187619) (lf 1695823) (lf 61029942616103)) (node (node (lf 14966595743) (lf 3424599) (lf 14966595743) (lf 14966595743)) (lf 7010609527555859234970) (lf 52232641372183) (lf 131407411962059)) (node (node (lf 1026919682362613922) (lf 3506559) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 13624729795) (lf 53332555767885) (lf 15638077617))) (node (node (node (lf 10182981059645553156114) (lf 3416479) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4094009381) (lf 1785946) (lf 4094009381) (lf 4094009381)) (lf 119311039013001) (lf 9445746397716005191840)) (node (node (lf 87421711769747) (lf 3522869) (lf 87421711769747) (lf 87421711769747)) (lf 1387141674136125476) (lf 14966972615) (lf 9076843046387410583718)) (node (node (lf 10625756950164884652056) (lf 3514795) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 103916399665309) (lf 136903762043093) (lf 130307900350669)) (node (node (lf 95668787273890) (lf 98967321215016) (lf 95668787273890) (lf 95668787273890)) (lf 112713432342723) (lf 1826911) (lf 17114800375)))) (node (node (node (node (lf 11275534473) (lf 141303956185273) (lf 11275534473) (lf 11275534473)) (node (lf 128105521160359) (lf 128654940913716) (lf 128105521160359) (lf 128105521160359)) (lf 56630687899719) (lf 123710025195735)) (node (node (lf 5838675991) (lf 3326223) (lf 5838675991) (lf 5838675991)) (node (lf 3154468903) (lf 2031736) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 15504007363)) (node (node (lf 4093878293) (lf 3178821) (lf 4093878293) (lf 4093878293)) (lf 170428463464470) (lf 5704933443) (lf 15638257833)) (node (node (lf 12013854883) (lf 3342701) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 9150593986187843240088) (lf 17114718439))) (node (node (node (lf 13825851550) (lf 141304358953183) (lf 13825851550) (lf 13825851550)) (node (lf 58826892337187) (lf 119860189937736) (lf 58826892337187) (lf 58826892337187)) (lf 1035941177416278210) (lf 9371954918371161194702)) (node (node (lf 1261021641035644936) (lf 3277083) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1450033) (lf 7315628109) (lf 125909316706469)) (node (node (lf 2214846487) (lf 3178833) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 121510599237781) (lf 61030211084363)) (node (node (lf 95119098552483) (lf 3449251) (lf 95119098552483) (lf 95119098552483)) (lf 175925887369248) (lf 122610245001371) (lf 16040960177))) (node (node (node (lf 801725406134829203) (lf 17249067233) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 837765199746654370) (lf 139652204838996) (lf 837765199746654370) (lf 837765199746654370)) (lf 110514274869385) (lf 123710025179345)) (node (node (lf 6789122479188201341064) (lf 3309867) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 417811) (lf 7449747535) (lf 13208364209916567371846)) (node (node (lf 12819095703) (lf 3359067) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 1540282755446259734) (lf 1071986469458690250)) (node (node (lf 2751782947) (lf 102264782405656) (lf 2751782947) (lf 2751782947)) (lf 1613893) (lf 123709890978005) (lf 1071986469257216176))) (node (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 128657893703776) (lf 11879686315) (lf 11879686315)) (lf 8560262138234951729288) (lf 1859683)) (node (node (lf 120407060603027) (lf 3473719) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447603) (lf 1712209) (lf 66527500755045)) (node (node (lf 88521290514584) (lf 3424613) (lf 88521290514584) (lf 88521290514584)) (lf 103915929829532) (lf 123709622509721) (lf 1067481769849749676)) (node (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (lf 125907840311491) (lf 53332690034719) (lf 17114783959))))) (node (node (node (node (node (lf 141841429446674) (lf 25233924200) (lf 141841429446674) (lf 141841429446674)) (node (lf 57727649128485) (lf 128654135607336) (lf 57727649128485) (lf 57727649128485)) (lf 125908377247941) (lf 69825498701855)) (node (node (lf 117110136316053) (lf 3178765) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685025453) (lf 128658162139236) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 7181492323)) (node (node (lf 120409073868947) (lf 3440955) (lf 120409073868947) (lf 120409073868947)) (lf 101716973625493) (lf 1513262256791076940) (lf 57731273269289)) (node (node (lf 2617548835) (lf 3424615) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 136904298930389) (lf 69826438324303))) (node (node (node (lf 630829) (lf 1153058410315055288) (lf 630829) (lf 630829)) (node (lf 128104447385737) (lf 116560715481146) (lf 128104447385737) (lf 128104447385737)) (lf 113812943986883) (lf 140202833862871)) (node (node (lf 118207768879251) (lf 3162391) (lf 118207768879251) (lf 118207768879251)) (lf 11879702699) (lf 1053955576194228418) (lf 1876069)) (node (node (lf 12684861595) (lf 3227975) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 6107586627) (lf 15638241481)) (node (node (lf 1351717) (lf 3482023) (lf 1351717) (lf 1351717)) (lf 139650796044462) (lf 52233044189211) (lf 140203773485287))) (node (node (node (lf 5570207763) (lf 140204310388959) (lf 5570207763) (lf 5570207763)) (node (lf 10994736874783114616866) (lf 136352864600136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120453701) (lf 9371950412022486253726)) (node (node (lf 119307280507029) (lf 3178789) (lf 119307280507029) (lf 119307280507029)) (lf 11879702701) (lf 14027432133) (lf 1062977070778040516)) (node (node (lf 6375596059) (lf 3391829) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 120960776315028) (lf 109411845445267746617638954)) (node (node (lf 125906229436579) (lf 3219847) (lf 125906229436579) (lf 125906229436579)) (lf 6644342851) (lf 122060489179290) (lf 17248936113))) (node (node (node (lf 46732801122323) (lf 3195139) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 128657222615126) (lf 1417261) (lf 1417261)) (lf 119311039013061) (lf 123709890961569)) (node (node (lf 7969822190145161560200) (lf 3260721) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12148170899) (lf 14027448523) (lf 128108608643271)) (node (node (lf 2214846489) (lf 3277151) (lf 2214846489) (lf 2214846489)) (lf 4094124061) (lf 1108007568621101254) (lf 1941613)) (node (node (lf 6912532515) (lf 123155503644696) (lf 6912532515) (lf 6912532515)) (lf 55531042021443) (lf 123709890928845) (lf 811059)))) (node (node (node (node (lf 13020446866) (lf 141303956300009) (lf 13020446866) (lf 13020446866)) (node (lf 10920940892388331913224) (lf 102266661453876) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1026937276964839618) (lf 69825364451407)) (node (node (lf 954862087250813074) (lf 3293453) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 15906349229) (lf 128658296356966) (lf 15906349229) (lf 15906349229)) (lf 12175328513094859710530) (lf 7181459491)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (lf 828761849185206420) (lf 123709085556937) (lf 66527500509225)) (node (node (lf 3422871587) (lf 3359083) (lf 3422871587) (lf 3422871587)) (lf 8523341871) (lf 136903762026649) (lf 13503516619794991923246))) (node (node (node (lf 1679533) (lf 2089087) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 126456320278586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486189767) (lf 122610245099727)) (node (node (lf 117657945956498) (lf 3375385) (lf 117657945956498) (lf 117657945956498)) (lf 11745452199) (lf 5167996997) (lf 13134568226422340206660)) (node (node (lf 14832378013) (lf 3424585) (lf 14832378013) (lf 14832378013)) (lf 136351858458792) (lf 51132995624981) (lf 128108474212521)) (node (node (lf 55528357404707) (lf 3473779) (lf 55528357404707) (lf 55528357404707)) (lf 4228358193) (lf 12765570287955625000986) (lf 140203773485231))) (node (node (node (lf 3422773267) (lf 1153061708850118878) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (lf 12101532530700077023300) (lf 1585320401457348688)) (node (node (lf 119309428007063) (lf 3375401) (lf 119309428007063) (lf 119309428007063)) (lf 1466419) (lf 15906480325) (lf 1062977070777794724)) (node (node (lf 10805829787) (lf 3539285) (lf 10805829787) (lf 10805829787)) (lf 105015911276699) (lf 1761367) (lf 131407546245291)) (node (node (lf 125906229502117) (lf 3408255) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 53332555816989) (lf 17248919729))) (node (node (node (lf 46732801187861) (lf 3293443) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 123159932829786) (lf 3288703013) (lf 3288703013)) (lf 119310502109321) (lf 141302345441441)) (node (node (lf 50031738707987) (lf 3424565) (lf 50031738707987) (lf 50031738707987)) (lf 1482805) (lf 13893198023) (lf 9076870068535266394310)) (node (node (lf 53328528777241) (lf 3408225) (lf 53328528777241) (lf 53328528777241)) (lf 4094074909) (lf 1108007568553853078) (lf 15906726117)) (node (node (lf 127004935774371) (lf 136349643374616) (lf 127004935774371) (lf 127004935774371)) (lf 55531042086981) (lf 1008927827197264028) (lf 2023603)))) (node (node (node (node (lf 145140366901257) (lf 136905775456441) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104447402149) (lf 123157382692916) (lf 128104447402149) (lf 128104447402149)) (lf 56629748359235) (lf 105784551419033653416149022)) (node (node (lf 1677910035) (lf 3244303) (lf 1677910035) (lf 1677910035)) (node (lf 3288719399) (lf 136355146301546) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 15369789635)) (node (node (lf 2214830101) (lf 3522881) (lf 2214830101) (lf 2214830101)) (lf 3422871575) (lf 1008921229322191048) (lf 128108608659625)) (node (node (lf 12013838499) (lf 3195245) (lf 12013838499) (lf 12013838499)) (lf 8523341883) (lf 136903761928345) (lf 17114718443))) (node (node (node (lf 1433759) (lf 210015244501054) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 139650460008506) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023044291) (lf 140202699612319)) (node (node (lf 18143619768341) (lf 3522841) (lf 18143619768341) (lf 18143619768341)) (lf 16040452263) (lf 7315529805) (lf 13134568226422339960868)) (node (node (lf 8117414157133615939732) (lf 3244363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115739) (lf 1531270608053633044) (lf 136904835670185)) (node (node (lf 55528894308389) (lf 3375481) (lf 55528894308389) (lf 55528894308389)) (lf 175926021685280) (lf 122610379350219) (lf 16040960233))) (node (node (node (lf 10403111059) (lf 1148553160883421374) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 128657088397396) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614661) (lf 1585320401323032608)) (node (node (lf 119309428007061) (lf 3162411) (lf 119309428007061) (lf 119309428007061)) (lf 3557187603) (lf 5436465227) (lf 61029808365639)) (node (node (lf 10671579287) (lf 3473751) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 1540282755446358086) (lf 131407411962027)) (node (node (lf 1026919682631049378) (lf 3539327) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 15235342531) (lf 53332555767837) (lf 17248690353))) (node (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 139652607492186) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443769540) (lf 9445746397716005126304)) (node (node (lf 102815008792731) (lf 3359031) (lf 102815008792731) (lf 102815008792731)) (lf 1387141674136125460) (lf 16040714439) (lf 9076870068535266164902)) (node (node (lf 123705863954589) (lf 3309923) (lf 123705863954589) (lf 123705863954589)) (lf 103916332548268) (lf 119311441764505) (lf 130307900350637)) (node (node (lf 126455112851618) (lf 102265856147496) (lf 126455112851618) (lf 126455112851618)) (lf 117111478853827) (lf 53332690034775) (lf 16712130791)))) (node (node (node (node (lf 13423018121) (lf 141303956054201) (lf 13423018121) (lf 13423018121)) (node (lf 101716705222821) (lf 136351522422836) (lf 101716705222821) (lf 101716705222821)) (lf 56630687883331) (lf 123710025195727)) (node (node (lf 5838659603) (lf 3178773) (lf 5838659603) (lf 5838659603)) (node (lf 7449468971) (lf 139654620758136) (lf 7449468971) (lf 7449468971)) (lf 129206509461699) (lf 15504007331)) (node (node (lf 6241361941) (lf 3195205) (lf 6241361941) (lf 6241361941)) (lf 170427658059798) (lf 5704933395) (lf 136904835915977)) (node (node (lf 15235080355) (lf 3244399) (lf 15235080355) (lf 15235080355)) (lf 8523341855) (lf 9150562459341049888920) (lf 16040911055))) (node (node (node (lf 1204243) (lf 141304358953151) (lf 1204243) (lf 1204243)) (node (lf 58827831877675) (lf 123158724870216) (lf 58827831877675) (lf 58827831877675)) (lf 1035945575462789314) (lf 8265145767599913156766)) (node (node (lf 1261025489527685128) (lf 3178785) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3288719401) (lf 14027432139) (lf 130307766132933)) (node (node (lf 4228128799) (lf 3211601) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 119311307415701) (lf 61030211084331)) (node (node (lf 99517145063587) (lf 3473785) (lf 99517145063587) (lf 99517145063587)) (lf 1597507) (lf 122060556427466) (lf 17248936169))) (node (node (node (lf 1220629) (lf 17249018081) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 119861129461846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013063) (lf 141302345490649)) (node (node (lf 7969714099905612644488) (lf 3457325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 7449731147) (lf 13208364209916567371814)) (node (node (lf 14966579351) (lf 3391835) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 122610110881991) (lf 1071986469458690218)) (node (node (lf 56627600613411) (lf 109961363914776) (lf 56627600613411) (lf 56627600613411)) (lf 46734143692867) (lf 123709890977997) (lf 1153052362329948336))) (node (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 136354475212896) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769480) (lf 6913040483)) (node (node (lf 120409073885339) (lf 3506487) (lf 120409073885339) (lf 120409073885339)) (lf 101716973740197) (lf 53331750412365) (lf 57731273498697)) (node (node (lf 123156108132508) (lf 3457381) (lf 123156108132508) (lf 123156108132508)) (lf 1564735) (lf 136903762043081) (lf 1957999)) (node (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 125908377182403) (lf 53332690001999) (lf 16577781975))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e025a4c7fd169132965a686b09947002400586a50fe5245e4eb83b710fb21f448b4ca1894e171264fc7810db9327630088329937251461ec87f135231f258cc17318792b4e28d8b190a6e2b4c4d44c9985b20c7264bc6fd100932563c086de99270c6c0ff83b499231da41f586ae991f0f8420a8450991b027405e4c8b813a32261c0831c990f175c642c51d0a3e2b1a641cac106392dce1c68b7299031a043b483ef0d5d31fe47b89cd115d31f616c87ea98f70c6c47d8c7990ee274441a406982da01a405d4867938e219a444c889006931de209855a98eb02742ad4c7384ea09bc1de4c7185a20c72637c74b0e8a12c42464c6d8f023032635c16b07160eea4c1cb2d130531a603482f691a701b44694c6786c60eda632c2d306c60bd2443c8870051318e28c8c6180da14d2432c70907da1aba431c86510c5317e20e855698bb27045b2853498b721dc4dd880898b301b417b497f87da1abc4bf85328f1f00d43c7889b12d2268a1bcc3d10982103a1bbc37900560dda62bc87f13962ae25e8c51317a1315602c80ac98a7132c26386c698a31e84627c1f30de1307e21c8c1e989b13443be4c4b899a1022624c7ff001a10dc623c6ef188b1bd43d081f4988713342074c418f421f8261fc6930d9530f600980c0987730e4521870d140930e637f870113f130de2c98678986b10bc3774c338a2a19ea618c5770ad930be38d86f0985b145423f4c2b8fc630a615687d8984f26e44024c2583da08d2611c9d118432e8c4024931934e24c260fc79f0ddd307638e86f0983717dc3284c198702305e0ed831a982b0e5c5e54c1385360eea608cb5d137125364a68c0f900e21ec4e04c0d871a20d2605c4050a9130261948826980f0ca44124c058f2e2c02601c60117fd30064e6897897ff0e3441b4bfd8c022f2c5fdcb370aad2fe64de895497ef2b642ab4bf5939a25425f9c28b061d2fc6590897897df1fb45f6c1cd0e521b225f5c41d0db92fa634a87f297cf07343948be58d2a1dbc3644bb589b62ed244ec96b10e700d4439889c97c7260c4e6892a97c31fc43af4bbf977e14e24a3c947139225ba5efc3cf08792f763c5883297b70b4417c4bd9820e0d7a5ebc7790061235643e88d497ab1ccc4144bd3880a1b1a5e8c7790fc52f3e33f86dc979b19fc3704bcb8c0220da468c97b11a12f2631c8bc78f62213a5e2c4310ddd2f0e5aa896c97830ad401e4bbf9292195c5dec87712e12eee56989ca977323b44894bb78c0a19545dac4dd106523b64e488ec97671c0c4054bb18c3a15aa4bdc9c912f5233e55f88ce916b25d445a4baf8ff22c5a5d6c73110452eae3c086e49753179c5d3c4010a852e9647b89cd12212e8e43b89ba974326ec4de8914973f1cdc5ad4b9d906e139441a4b9b85c60d6244ac03501e6225445cc9c711712d5e4048b57106d2e662ab84e310652e5e43f89cb106d2e563d18b938a1a1f7a5c8c4070061234e28c853690f321e44694b8f8fd623ac4e689a8971b18bc5c5c4a10b8d2e261fd854296fb1ff45be4b878f3a21425bdc7f90af62dea5c2c71910452e0e3998b5a970317ec41b4b7f8bea15aa5bec57116f7189c2b54b2f965e082a5bcc6330add2dde18d8b75968223da5b9c9cb106921d643a88ec96e3128c2e34b6f8bba170247ac87d11e92db62bd8b2696d71e74427487590ea2da64dc880896cf26e44e488ed05f12d9643d894c96c714dc4bfc97f134e252a5b0c2f916bf25344ba88f296bb27244a34b5b864e20a2478cae111e12d6626885ee96af26dc5aac9cd13952d4e36e8b51964226da5a7c6b3169b2bd44054b4b8fe20c2a5a4c6310add2d1e20d86dc968b20d45a1c9cb168321fc59fc9b710112cf61b1833a920721fc4814b3188622cc2597cb2f11a52cee3898822926721ec4994b398842155c27286dc966f25544de89d0966b10c437a4927936a249a599c6870fd5182629086090842155a598c5730ad92cbe43c89bf10152cb643f8b2b936e202a594c80b15e72bcc4764b2790be208a592c7ff086215fc2b64b2385a2079417c86e111d62c864e68982963f0fb43594b1d8cfe1ac258dc7f510b616544134b198a361faa58bc5750ad52c5616889cb13a221fc43b88eb122223ec17b83b7016e0c72589c29504892c4636586c9099e1dec0184b0f8d961b242678408961b13dc5814b0b8f6613dc01e4b0984b61d92583c7950ec92c163fb87f2931f27344c74b03857200f2580c7f510b2213a57fc6810e952bf6262828300612bee1a485c095f3092c1ad4af78f46213a57ac97b15e727244dc4af18142027c5764aef91fa26264d3898895db079c0f48aaf955e001a575c1a70d992ba63fe83a30c76215a573c13506b12b961ac81610b812b8e08385c095c321e44bf4adf813a0c7256ec3ed0a652b6e0f2831a95b32b4c4a84ad790ea23b417b4ad590ea251c29a4ad390fe2512562c00703722b12568c75f0eca0a3c567c4c500612b363cb875e91132254434c02910d22222431c863000d2b2e35084a30ec52b260378ac7800e2b160148863138a221a561c31b158326dc55fc9cd11ed2af62508abb8c6a16fa55cc39710692ade2188566956b0fb451f4ab3884e2ac624e83da955f00d443389c711292ab644a8034955726a44e689b695530f4c1e8875c954f07bc37a4aa581021522551c0870a91) (q (ReplayFast.packedGroup 6 0x26d445548a3936a228a442c9b5110925664e38996926b271c49a48d9938e2362450c9c71141235e4e288d6914f271445348c3937a230a4a1c9c91af906464e48190923727244af49059392241244dc9cd113522464e68890923327344ae490b9232242a45bc919116d237e4ba8958879b269c1e6427b934e09ea3f5c9b30fd523164d887ea918726b43f5489b93521faa44cc9af0fd51a464bb86908a57250c29543cd92360f3213dc8df04f5064646281909123230c0c84035913600d2446c899006900a644880289117222c0144871911a00a2003c871000d21be437800690db21b4003486b90d6001a584c6a31611334e3868cd29ac719fc6b1497f8dfe25fa651c05b1945362633f8d889b871a546f24bab8d0e2eaa6dec32b1b8d20ae195882a970f1fec5c34d65865636f2676c70119d9314634f8c50960f1a6c5834ce18e56338263bc27f1b850ea63fc83a896631ffc5984b1384d22c4a4a8c4c11ac923de04e8809136e273447b895106420c740ed87e918ee1bda6ffc173076d37f609a85f31bf700bc1be4b33894216fa4d5c9c913562cca6fcc4a10eb937de27c84eb0fc137d63ed84ed0fc537ce00d847e9be3128427d4215842a11ea6f7c01b01cd307e3ff8c1e978b1ffc5e24ded8ea61712477c9bd11dd37ae3ff87f2932327244c84de984960aea6f3c4030d9d37963ba875d09821b1a6f1c15b06b137862908a4c9bbf1dc43b980309127224c01a4ddd8506097a6cbc41d1b2d376e3fe862710a533e620e8cf89bb30a94151831a9baf0e7c6eac607106d223e0148969111d374e3058dd18a42155a6e7c7e50d5d132e3ed84cb0fc13736168809d063e33342ae486790ce001a5f0cbe106ad24864da89209b970a6414b831a9b931fa465a491f938e247a6e3c7370b2e20b2415c7370b2e20aa6e2c053024a02426e1c19503ad370600d80dc9b7f06740cd83569b7b006c2cb80e49b7702744f04db98b2e20a26dbc27f06ad36d637a81db063d36ce0f3868b0dbd36c63c088329b5f17ec69c4dad84b60d5a6d5c4290ad936a639b882899c31fe46704da78ff220a26d2c2bd03b608da6d1c4290acd368631888569b3f22bc05f4d979b2e1b726cec72d1049366e24f83da9b3314845274d978fca156a6cac5150fc1364e3b8875c9b23100c3634d8f86be0d5c0938ad097af1dec5eb4925938a249258bc2d9072e0cf21d4c15d02c22c5a1d3c3a9006e0e9a6c6c703083a2014660855c9a9b0e7c30a883698f31f9c6a68834930f31e44c34d8b8566097a6c4c6fd100e2d443704d87861e0c2c098808c9b0b132c28b497f8cfe25fa6c1c2d91b030e0418d4d7f8e6632c26bec9ab0fd535ee0e086c89937326c2994d798f4a35de1d088509aeb0b243d287e095bb146c56e4d738ff215fc5d64d718e4a1b3a6b7c5750a8d359e0db8d6719d935b60ae856e9ad71fd43fe8a689ad3002c0068d3a999319fc3408a8e98fb31f46648cb491a323441054893938a224a6b3c8f105e935961e884a69ac71b745f886ae9ac31fac66485569abf06cc1b682d505e9357616982f49ab70b4456f4d598fea21644114d578f2a1bba4a4c9bd129135563d3884e92e725cc4ba89d517fd25f64de897c96e727345b948b3937a22ca6a6cd4d13a51d6e3ad85c6925f26f44974d458ae635126a9c77f18193546343878119b5240648c89009a9f0e345a24d4d93121b72654c00b00ae32a26a5c75b06bd352602d81089a8f1ffc0058437015a15ba6a2c7ff156d350e20e8d418aae1b7469fc98912ad34f661188369a770bb43f94d39984620ca69bc9d117fd2e163fb8b849a6b335c4194d3383de1bc2698c2e317d134be38986f09a5b217433c49cb93962032695c7fd0acd34a617387f29a4f1c9c5e94d258d26073438b86ca9a471ff44274d218e120fb468fc94d0a65347604e8cb5071a333418e4d1b8d021ac268cc7fb16d5345e18c86e29a2b0c74578831a912f225c01a4d13813a344620e855a96a72d4c4024d0f8e221b1a686c5210bee32d2685c77f0fbd2f0e5e18650965b2cb447b49bb82e619444dd880c9a1325443818b2c96eb0b445ba831c9a0f25d44b94d058016041c6544d038ffa15aa67fc173196a33fc3284d01812a017267fcbf512d933f637d880a99f7021c0734cf98d0e1b7267bc2d105e933d61bf88509973104c65c4cef80be33ba679c081062133c61978087066533be1ee854899db06dc58e4c01980223da675c38d10711d5e3ab835e99d3160c6044ce7968620ca672c7670d5d338e218871f0afe11fa670c57f1051337e0b9865099bb01b417c4cdb83ca1b7a66cc9d111f726f447d4cd793a233564de898699a706dc17a88f1163d33464ea8b650a65333e34d875c995717d46554ccd92b225d447f4ccb8012002c3524cc992a627244d54ad98a3210741f6855715b214ca5dec173101219444ddcbbd13752fde5fb8cae998f06dc17d4cc58a3215645a0cb4112a1330e19480e699832fd44db4cbf8e1e202a65eccb510f7256404e838105b221ec47f831c981f303c4ac495592aa0bda65dc5190a6532e63bf86dc92ab2fd447548778aae255443b8cb793a2300a65ac09d0ab132ce3848b4d163d32c61938824995f146429a416982d21952656c6fd15571fac555880a995720244e5c9b710ff21fc4e58bfe9953129c2e34ca7870e) (ReplayFast.packedGroup 6 0x12fc28b4f1d825e039a0a1c143009203ca78dc501089d3c6633f87010d653c5e477890690eb21d417b4f1580c23ac2789c5010ca93c4624d85169e1f10143674f0d880a150a785c1a9158d3c2629280490ab13c1e1ff85429e0b22f407947418e82091a781c51f00ce14d2780c98911312e663098b989dff138c2ab4bfb8c262fec5ee4bb58c0a2ed21f1c89307c62ab277ec7f70df13bee3408a1c9df301ac060406591262ab47548eed1d5a14cc1f783e7110e01944334ef78e362f121f1c88707c6219a77ac6850d06219a779c6011d953bc6349869514f61e0453e4eef9d523184776c51d0a3e219a775c6931cb610dc5874ee991262ab444b886b110e3aa41f14ee783360972772c86b028622ec0794ee391d623b45aa8bcb14d61fe42c18b7f91f2273c18e8837012a2dfa1e3c809137223b41c383c718c93b861b18bb89da7165c7694edf8a3229b276dc581086215b2752c3ed0e1a14cc3f28b1e90db0a6c15182088d2320244dc8b5d1db50f1e40489b716aa20dc3028607106a26e44768ec3120a2d740d482d310da24145ae81b3035206dc16985d51d523a944478aad12861e243c6829f0d220f1c19d82f30a6d21b676c886d0a3a14cc76ec3c7128521b6436886b117a225c079829f06813b6e4498897155a221c75483e310d63b6628f80671d590f8e28e83e30a653b5e1698ed711d62afc481831d1156012419e4ed785a63b0c17b806711563b5c47c48ab863a376445580a29daf241419e8eb106752ed65da864e9dab0fb429c4ed38e56208a491c59712453b4628e868d11852ee60368dff17720bda767c6a31d9b09443af4ecb8a321562764c3631d8f05ac1db4ec58086239e07988bd11ce0b0a742c5d71d093b0e169836b1d8301bc17b4e3f93ae21f44e7890513a223bc169838706c60cf419d82f7076a010c07982951c7d3ade5058eb715391d2e3a284b10e953aee349876f1d753afe00984549d7b1a4c75dc7110d913ade52d83871cca2f2c41a883714d613942fa86071d6e201c382870f152635145244eb990123ade4dc89c311da241443e810f85a60e1c1b1810e9d6b06dc3858b291ab93ace0db86b69ccb275c43e89cf120a274447782d3070e0d8c7324eb1853e2252087c2f7067a0ed46ff83b70086043c15f80731146225a757c4f112a13ab662e88089d571e2441a4e418ba23902754c5d70baa21a21b4c2d306d13a9e17c87e50a621aca752c1a903663212751c3ed129214ca5b0c06d16c23182750c51d0a3e218a653cb43194d3a7e2fa8e9d812a2eba74dc52910d53a663b6802913393a5e2ba87f910453a560db8cee9d271c3c5204cef92f623b43598cef05f13a4655085fb14e93a3e3c08ab89d1b1a34745c52712853a260f181df155d3a1e1b182f69d0b05c43284e838f0234e271dce3b100d3a062e685030c9d190e6a28b31178a13e40af86429cff1b2c363828d03a139f662985169cf7201c548436986d239e60d982f49cef14a429380ed155d0f2e28c89d113aa25245fc83cb118539d61c38e389ce707d4738c00d03262c3a737c06d0b9614d2736c87d13ad39ae28088889cd3079471c4e678e4a1b22732c2f7067a37fc1db810f008604ec0798073114622ea731c3970639398634387811286397e4e788329cbb13dc21d4e5b8d261c4c3fb86ee9cb30ffc1ed4e578e221bba72ac52107e5324e1698e0b13a2275c47788fb10fa0e1c1b18c931ab9394e1cd83991111394643a89a69c9f01cc726c86d1149248e3fb892284f706d41b282c1047e09ea725c9d105b2230a724c7191049248e38f8822888f0b444a1442594d62a042fb8a748797341c2ab83cb0c9d0fce44d8b3e800f0fcc003892287970f2c26c85350a66019c22384b30849391e1698942924b1fd4429491d9c7e03c213dc76b04f510961f9891d124a218c3458424915722ac44b4e459286273a721c5d51c830fbc2994e3f91722ab271ec8091c7726dc5aa8e0a934f0d8c4d34a7794ee38ec537860b14c138ee2fd860114bd29de5418a6d0bee29da71cc2d9063538de12687609c6b15241e7856c9c6718e431d803c9c6313ac27a847e9c5f096c6c74e2d88ce11b43ee4e2b813a1572714cbd70062101c3664e2785660adc0d24e2583e61be2711c25b1bbe1d7a710cddf0eb9387e39386c69c3b00ec2788e1b8eca25dc12e4e198e361bba70bc4f509e20f6a70ac15f0161384e0b986529c2313d42214c958d0e3252707c15b0211383634086ae9c170e5c41b4e09806e1912703c6a30c830b943f9463d8c8200e431e4e058f7e1f243ae4e038d421fca700c15f0165379634e86ee9b8f0b943f98199061535f6186831305ca074a6b3c1090b89312604e89e4939b27242f785429393152409985429367178c4d949c784fa1d7a4d8c00905ce26c24e2c02d021126f633f81e512861b842a9c553063d26d63668969832a25a24d9c5b70bca25dc01849b1810226be187830d0516074a4d6c4a3093616dc205854293531c7c41449a785a606dc17a49a189460f6a4cbc72b105125de3ae82830ec925d60b983bc92d309fc0e8495f836a2c724aec7011acd243e34e8c488053243c0144007921e001a01ac969006921be4b4886e911b26844464871934221c2436c9a110d924e64d0893891cf2684473452b936a14aa435c9b510d523264da88c89157))) (q (ReplayFast.packedGroup 6 0x416616e851f1285136626c8506a0af061c18d50558cae136c2824fe187da3f8443250538a320ec2828c3611bfd413e1f38532a09b1ff43f9504b90be2e1265bc8fb196d39e61b68e78a0930e841ab504786da0bd4822c26f0769410e3ce8856a0830dbc0b88feea07f15dc2a4503d89c21b7281dc2590ec940e615c83aca06f09641d0835ea06b0b441c580a106393c2e0d98f0a9d830dbc760503390ba213a5d0cba1076d3ffe1c682d11ffd319e1c08c66a0630544059502f8e4220a2816c837173a185a7b7c1b70e1a3dba815c7a1055e1bc2814c1f50df1409e3c38892873f0e7c18e814b106d409602180f0a0470e7c04c831ca04333042ad501f8e521b3a356c8c50fd6250c5b288f5137214dc17c86ad10154076438890ca037182c47f88df196940661e1848ca02f240418f501581421562809ccc11969404631b85be9d93226c4db4dd5870a3b221cdc39b1ba9403e1dd81190769403625984b51975402e80483b70236045c65750098242047465750078b0215aa802c62110a5400e0dc836d05e940061ce8fff9bb220d27fec2590ebd3fee1c6831a96e72dcc4db4ff98f2a3bda594cb2905e93fde3cf86f09feb1c2c0db8ca49fe705840ad835a9fe305cc7f7c3b718b62452685cea1118f231c0dd420d8cfe079471c88f911fa25ec43c893113121abc10684550dbe1d9c15e84fd1a153fb607380e3015205fa7f5c6830d0a218a7b7c3ed163e0be43f28f6e9fd30cac4134fe783ca08227f2c03908793f8e0db870116453f863f285369fbf19dc40d867292ab1464036895519692eb62c88bac9fbb0dfc56f4fdb81ce038c0a8817e9fb3251c3284fd780760e927eac6e101363a227e9c3ef07ce2b1a7e8c4f10b893f3e0aa817e9f9b15c42a34d1b8372346a3bbc7770eea00c27e5c1e50d120c7c04f886a9f930ca47e3c08706193f16016802b0ef93f0e2ad8fc19a7e1b825f1cbe308a50ec60f2809d083a1c1c0098c7512ae256c43c88b71202083405f83b106413efe39884809f7b107c2108aae9f77156c4a189529cdf146c7374fb981fe17127dbc3cf08853ed64a188f89f6704a41ae4ad795ae23e27d8c381146d3ebe3f7835906be0a041be429d86b20a041af418d853a06341224ddd97360d741588ddc9f5b07343644fab8d623ea63f382f4935b22742ee8f290b8226b42e24fa782aa05f2562c1b11589355e34d8d569f4b1a1416a89429f470bdc5af85349f43055c0564f9f89c205345564f9d863a0a8418f44158a4610542ad4f9b80c20b5c17b4f998a8e152409a8b909f2f006c23e4f958d821b0c2694e1b8fe2386a7c9c70b100d3e462008f149f1f183c5ee4f8d8f2a1bc27c5c52310cd3e262b684f517bd3e1e39286c69f0b101c6874f838c1e20ca7c0c51b0b5d3dfe29189429efb091c19d4f7b80da21d2579caf305ed091e0c4826b048d3de605f88b712b53dde5b288c49eeb116c1e7840a9ee73dcc556489d8bba151a30bc89d0c2d3dce77a889a96771fdc59d4f7187aa13bc21d4f6f96be14da7b6c41d14713dae57088989ed306dc1054f6787d2113a7b2c68111353d8e440801681d716d42d680ef01d617445634eb98d263ae255bc579156d3d8620e8f5f8dba1f942ab4f5d8fee1c644144ec79d8e2ab205bcbf912923b2c05b8cae9eb70a6c151820c9e973d2c5104f5982e60eea7abc68b03be1b7a7aac5431ea70f447a8c4c108153b363f68ecc9e9f3ca42a54f4d870e37fa7a5c10f15413d260b980729e8f146c2994c93882a324a7a2c4051e293d0e02f854a9e2b15cc2a14ee38082028a758c5770a8d38fe14c820c821f043c54049978b2e265a649c5230aad0f1e5fa892a821f282c1e382d3021e296c1c383631dc227c464985fb0c0e18143008a6b1dc61fe42c18ec31c7e2ae45bf89051d613ade2c18da69ccb14642ab49a98b2e26a219ec57f156d043e169852d021e29d42fd838706c620dc4e889cf13ae23bc482887d1aba0bdc1b4833b067a3ce41da81a901d603bc15f8073113e235c4318e8d048d043e1e3852d0b4a0e1c732852d05a620dc5e58b9d0bea181c53587f90aea2ebc04a8eb713e20c745bf8ee3157e2414488810e9d6f20dc3038b9d106a169416983631e723adc48a891311de241463482f71e2a0cea7a0c4ef094d3cbe79785be9e7f1dbc36348a3914601ca79ec2810ebd3cee4b48762878f0f1c54e4f39870e3cde1b18dfe878f2d0c1e38a809e6b1a8c3f943c7878e382a799c01308a13cc60ad805c9e5f056c2e24f2d8caa12d43284f29824a014c0454eb785a60d8c6ff833d120a244a1e3c5fb078e14b475b4ed78e0a07944038ac1958238e21e3c3c715013ae638a8bc49d630b4c17b833d0676019c0a38eb0878f3ae470585fb13fe293c1e38a729d733b5c70585c905a617d475c8a0913f6170407486050c0e0e1c41a8f291e57316c4834f2986820cf4136829f1e4f3aa45564f2586c60cf276bce0b05a6181c30286011d7228244fd8809072e2ae476c89b9136e2d744768abf115638e46ec806d18c22ab417c81871dd93ae630286071e4a18143038eb90c02181430385a5072e2ae41b18ed69d0f202403689b911da3a1a792cf251d7131a6169836b18d13c961c38ee185a63b8275cceb914b11066280841908a5398e16c8e629e4701fc09b4f2186760cfc17080f29e3f) (q (ReplayFast.packedGroup 6 0xbac8ebc2e9001d47563d98856a32b055c8ca51d38cea1f3433951d18cfe21928e7c12b02f9473638483ed089d472e07f835ca39310b42b351c78e6a11fa8c2c7352309471603d80a701c140962d985ad028e40928e1c1db227947063408aaaa37f02ac00751bd929232ea8ddc15d00b946e63b384fd0fb1451e8a38229003946de2738f1ea36b029400751b38fb646c613e82cca35f07bc11a51ad8af6159a8d5c28b06ad46a63c0913889bf2d5448c8837106616b415284df0f1d469e251843a9ac70fb420e86ff1ac5469628c897ea3471cc42c88476a3430b64507519f8986129a8ceca2d036e27da8cdc15d074946662e385bf025204228cbc02b0be5465602b8108a30f214c8c3884ea32714740d88ac89fb30de42e385bf025213342f94c6182e63f64630507380da41ca8c8c13106f9463e28c8d610fd6108420f89011a2946361d183631469462e31c87ad109d20ae5058a49105627c256bcad715bd462623e847f098e103a8c3c15d1619461600d82369dd70adc01e49bd8e0226f24aac2d112a9346e3898eea8def1dac68d46f3824a00c22f6c6f70de517ae2f5802d0bd903ae28d80eaa18b1f9c8624f6f8e1a3dba775ceb91dd53e163bc8f8492bf1c044af4e1d89f2387264fc687193d2f263fe8bc8a1a31e848684edb8ffe3b6a4d4c7f71351389634f8e24a1e71a8c87950a78f4e429a898c7f51541396634b8e589dcf0abc773510789de44c235dc6bb220d42a60ca90a89f43015c7d04c35986a00f28c1c42f1c31460603d805c9de7296c5508ef314d545fe00681d09e873d0c17c517d85b20c7a8bdc37f106945e62fd8650a2ef0e340f290c2a2eb0ba43f9517396ba32ea8b8c1930de945be4b48356a2db18145ee516b810e45a6192830e954f10ec55351678ff61fca8b2c38d2185458e38886f0a2c306740fa515f832607d280bd017131945760ce81faa2b706540e9501da03a0dc28acc58d0a8d455e12d875e9b9f2d744bd8dcea2ab00240485153864a16340438dee9f5725ec4768faaa2a317d460250bf85b242fa14cc3b7077a0a641614dcf9b9e14ca8a7c2d1063d453634281870d6130be3fd879d185d452e3c68835054244f2467c31f119e082a8a4c58f1eb9451e7df8fb708fd45161f78d1ea28709cc13c83bca28312f425b8656a27f09c41614f138c0a3c4a89ec67f0dbd44ee0c981d2a2730e3433f870103ca261c36f5137902a150a89ac7f90fe544ce2fd8bfea2630f5421e512f8aee15aa896c5210c16317a895c83702921562894c5191a3d449e0ed90c29fab1c4c412496b883a3f54495461990e625ac30c4eff89ca3bfa5cccbf516aa2e62892c1c70621448e1c7878d106944861c68adea23f128c2df511d85b2322288dc3d7087944661eb8442a22f09cc1da5115820e0d72889c5ad0e7a20ca888c07b0b41350e28c8d42a21f0f4c207510d820e1712885c1fb046544261e9840aa20f0f4c85b5105928623e456f51038a423914837510180b21fca87fc05f1d591bde3f686f6a1fb03940738051016543ee2828654a1f3021c2a350f78d661f9c17c50f588fe3edc240508d8ff642322a9c7e90aa53d465548f50a1e7096c3b150eb861e0c2c09890eaa1e30b8c18590ef86e60dd401850ed85ca1a64187830b0d921b2c09884cf21d70a3c01850e9874209643d790e790ae1fb43af50e58e422d6a871c7ef06b20d7c09a828100613f565908bf51ebe155c2ae878b0fca148c2928fd49ebf2c845fa8f5ea1c30c9c194801ca1bf166c00e847aa1bb1a6436650db8c66040c2e050d98aea150a86bc4d1026a00c274dc5271d3524763ff843116623bdc6f280a7028b1a7c00741158b6a16b40a281151239435628d8aaaa1a714542c28670a1a31c744c9c1f10de1242e6a28b3102be02b219fc6810ed608fc3a4833f1216264a7f7c64d1fdd433e17290cd85ce003a865c835173a418c14d8aaca193360451a50c78e3a07d2862d05905b621aa355c6ab1f513f467e885c0928f01bc7428947195d24e624789391179430e168831aa18304c404550bfa17a0c6c18e81e5013a27aa85eca651cd228a285dc46d18953bbe0368173212a42240608eef1106006285cc13502520d6a85bc4cf081542d63058832a167163406f50b189821292857c2bd046542b60938108a15717ec5ab50a984fe0972594c2d11651429e34d87fb0df142961868311064e074a851c5191a3942863ff86f8a13f18043274ac587de0f9c562509d82fa19da84dc67f2132425c436909aa12f2c744af9096a1373a24556820904e621a2436c1e310da1b7a84cc1b5212f06ac563509583620b5417c5093813a02ea608cc110a6d2d8e28c806d16c5424634d87ab1ff9423e0ed907ea11b1e9c4284ebf80263afc26c8450a1171eec33b4b638e1a0fb45b18f6ea1130db40dc82faa10f1074842c5210bee155a841c6330ad5420604d860d1d9541fe16081b5041141c6009907092bb0d8c169895ca0fb184c5ee50758a4241d27b7c1b71ede1f9c58f507b8f0220d283cc3e10d061aca83bc4fd08f541d63058558a0e705cc05d5071882e1142837c60b106d41b629085f70ab141ae42c8824a0d316fc833c4f90eb941963d6863510ad418e09f8141106d418642b87bf10a5417e16b8942a0b70a8482d505d831e061c17a505b852e0ed2666cccd0ab5) (ReplayFast.packedGroup 6 0x4cd69928a9c9acf10fc6b39339007a0ac415c93350d321014203875f12a216fc01e933b074d4cf62af843aa6770aac15c88450c42145c3ef533982c24cde0ac85c0a66b4cac01b8d6700124cd4236854726324ada99ac037001a0024205802d02124ada995c6a32645359e21f800d1ace4cac34c86c3266600f408281610b86254424d9300a6670ba415a933184aa0692997c3a1265b0e8c01e532b9ace10fc0068379081a16fc3988161007a0e84994c6fb06fe4c9e54e85f5264b34f4550531f94062a14543907b19ae35426b3d31f0e4e359a991c2b905621d7a6b3c00d081e0de40168d66a6430aac15c88450fbd4c7e0068409005a13046b3cd67263b05840ac85c29acf00246b3531b80760eaa98cc12502114c5e5508a991a6a2a4a21fc43f262b00ec01c83a4a62711b42a353118ff61be40cec19d0fe54c3e6088804a61b1a1c36f530b94ae1a1c52a53018e4e102221fc03b05d23f441a8843f0d321b0c394871125d510fe006843f0e62102c2609300a6132a849848cc912fa33543599306a613274441b5307950e298c5428a41083a327a678c805153910fe21f8cf125f14c165438781150933c67e880ff0072003431a8abb092613bc273840b08da11c439a8d2b19e24c0e42e867099e300c40bf854719e243f479481c321e14ba601d92fc887f4c0c97c87270c6a1e8c974843ea6070de4980cabb25f14bfe5a78a8aa5fb0b3497dc8610fbd4be601d92f780720eb297ac1e51a694bce193830a91ab2a2c5498a0b14420b4446a52f1954229ac3008a80a5cb4b9453152ef94f6180453252ed8d3e2c12975c1f9034933266648a870d0e2a12974c6c30d320ba401d800d0fe616fc2e087ff09260d4420481a50e5e07e2973ca690c0229fa972c60114f14b8e40087f2a5c30c2c188832501194b7e3408b4ea5bb0b44561443f8d861a64174800d0812130426385c309f60d4421f86ed03494b6e47c89b9100a27bc6ad8a68978f1fec5e352d9898e102296bc7ff0ad94b5663a8070a5a718cc01e52d189a21d72967c03109363882966c2e30ebe1dc46ef91cba1de472a965c15d02ae0d7a964c2b507594b1e0ab805701654b162f28d6ea587107428c844f126623124c1c6fd130644f2960c2eb06bd0e4e1c9839515594afe349856d0ad613d488d52bd83c64aee3c286dea5730fb44bd8b5d1902464e58f8f030a72464c29952b79fa225442e248758a96017c43a52b58fbe1f64153827d0e520b32959c7ed1c42377c7a852b1837e46ba61bc515186d4abe3949220a55b161494c52ab85c2226a954c7a710ad4a9e86787f2a54b1fc418752a38d261c5c0e08b0ea54315dc87c529f8b5a24644db529d810e40fa94dc6930e2e1bc248ec71b123949563499254a5331a4c38a91e4a39315cc8e4529791d20a6294ac5491392022a93ac03d086649d260ec79d18394a4e251875ca52310dc00740eb87be03aa947c69f25121be2946c4370df14a2e15587de960713e40b08b029df305b477c52898f3e1e8401e52878fc21f6414482cc919323244455285894647ca941c4390079136622884d908a94a0601884070a8549fe34f869d001d49f60098b2ea4f713a421d52798b1247f42a352778042166407152759c6615ba337c02101c603743378598a3bb188c8ee52738f3649c616487dca4df0b94007526d8a323582813c789204d3d9e8068f66a04314648108804a4d71f4c3e48290a4d3146c2e58eaca4cf17042df80ff093600c2932c8fb11861a2468a52638ff215d42b34fa78cf63e9c33852618b161cc46ac42618502098292fc1c10d9534d63c08d3519292e3e4d3867f171d39763788e5d0de949761c0833a84af095c01e525b8df21bc438a843aa4b31ecc42852578fa219d292ac7151869494e1858cf10621494641a8b9d0f1d445e13c9116a08b09d4822524f85b607747fd524d86a247a2925c7990f3600f2924c07b22b1491e9238a030e0a2a12923c6fd0e162812922ca8b0e16282a921c51907e5490628e851f15d92b0e38281e51586201a91fc2f505f21acc08e84bb111548f637e81b9163a09e417a523b8e361e7c21785eca47329d48378aa0a46f1e743fd8c2f0dde10bc5e052358cfe1bf435752338bca178c0185231810e48be0978546a45b0a2c0eb522b90ba376a914c28d0621489e31a92258c6e00f26afc8671abe21a2911c4cf09a2152a910c1cd1f5a1b2c26790eaa43f159470a521d96422afc8f187e7063d486e3f691e4a433217c6b95217968641ba90acfc7061e484e1459211826a0dea907c28f051a0c4a460c8a1118148362b3856f0b0202b2845c7b92115482e27992098b8e2d242df920782524652902c56b240701440564de382c2378a468c8d11e3123560f287010cfe06dc359897913022afc46a88f5063608241d782f4a4031fbc3f886f51bca0adc0fa51ff8a8e152c2c2840aa3fb179c2f48030a3f7431444551f9907247de66b913ca3eb178c2e251f38ec61d74159825ca3d71d748f58760a3e31fb4424875ca3df0e0468a51ed8f2e38843b0885123d71a8c8f4c2b104b9479e099830ca3cb101478686c70d962724268828d006140be3fb902ea3c7079438386e09a7f34fc2ae4f318fe2057c79851e189de0f5425251df801a127c12f51dd893600c42f080f90b81476e3fb87210de12cd63918b34a3b3)))) (q (q (ReplayFast.packedGroup 6 0x5740b08568a75748cc9d4c2e321de3d4413f81c3274f0d749cfc107001d4e769ce8729273d4e96318939b161a348a9cfc43f07563f5c9c783a3273a1ae420280210bba17940bf8541099a1b0c7a8832f01ce4e7c54e837f0df620349d1c9b7157e4e865358a211ab627c29cfc7fd0c62413462a856aa73b0eac9c785dd087e17941d1817f246615047eb84cd07ba3dd4205847127364e7c145827f0e6a4e74171830d06ba0ccc96390b2a73f3d449ce4df18c6a1eb46f8539d8e364dd29cdc6311a553d461718f50a71f0eac9c5d38b188542ee1a885c686870d341a182909fe320fc3f94fd78a7642ea21fc43f074d327664e8a28887f3f5c21f86b907564e3c3928ff0a71f16dc426875c9fe33f5c21f83ab264e3fc42ee938a9fe30eac7eb9327087e4e3c20285410a764e6c394939c845b0dfc1d2919b1fe2054c06f822d01c14e767eb843f0d724c8c1bf80211fe20cbc8cd80e2a7370eac7eb9327271e48cc2a0843f0d723f5c36187970ebe0a0418887ef219b1fcc70390cca64f002c25193269faf3f5c1d3465b8c3e196c32c928b00794d3e2f080309faf3f5c0b0934ea7334d14945539794b64d3628c8a6a9faf3f5c1e8934d07554e5652d912914d54e4e099813506214c6e01c931a9faf3f5c1d35391945202744ee4fd7875610fc35c938f2702177436193911fae4d129c8d2330bca4e041d2803b05720ac415589510fbe0a442e3883f06ee34a4084538f887e0eac9c5c727189510fe21f83ab271616dc9a1816107494e2e9c583a69fe328d45408a9d144227c41b18ff0a71b0174007538b875610fc9be879716021cd438d938986fe3b5e51a8a93153a3b5c5054e6991f62e8c4038a33141239a4548537d899a4df2945c2b9251510fe21f83a6a6fb3d4c9a6840a960715a48ca85c6887f0eac21f85dd26fa18d49a28b02a70f1cc4205537d87564df400583d1264d4df69c083ab099a102c9be83a4a70b2a749c1ca811fe227c29c0c03902b24dfe4a885c6a6fb0eac21f84690bca00ec01b82b9055625442e3810926fa1c6c651537d907e1f7a21fc3ab06f2359c621800b087e171c58183a6a6f30b64921534d80164c9e21f85c6a26b296c535912915392c0e0b08845109a18d49a6443f8252056408443ab887e44d41d58b030d721b0c991932707fe4ce49bc937ba6e2003a9bcd2670b82094c1a3875f26ef1f0c148532796061c9c9938161075644d458186b926464da49b2937389f200f29b3c34d17d14c9e58193670b7d3d46877831096074c9c99c83ab26e63d449b89135087e2c0c1fb800e96073d4c58193649ea30eac89a843f07ba0ae4158932321223d449b287f1020e126c7a9835d21de4dd639a88d4a6e710fc89a83ab15c6447c00753658ec20d442e24f5185722aa400743ab875610fc99c91350d724c8c7a8932316653d4670e803c96672ccc01e43ab9ea24ce41d5913526723d4455e803ca64316fc2e08f53267e4c4a7a8c43f226a4d9499c82b926863d4423684690a8e4cfc2e09321074d4b6e5448a1f0d6625ec96d536586f24c749a1803d0b7e387427c910f005e47aa9a1c2b91c6e47aa984ccd720f544d621f91350d864c249b29342a6bb2b8c9ad85bea6874d0c9ae83aca6cb00ec15882ab12a244342e2800f068e03fc1fe9364a6e300f4278910ca6874d741d0934326df18d401e534387424d74571935b268533ce1738cf2a6c329145038a8f14ce4d844f6536d95322a4c6a88a0aa6d715bc2b385831f414da626083d108114d9e26083d1260142f685e89fca6134c241d35365852200c29b1cee113e14d8620e8f32a6bf2a7c54b8a4714d22a4483d841d19ae327a984d309109a4d7431a8621268a211494583a4a6bb00e44a8931ca67728d4792c2d31e494cce3438e4520f54c262e085bf02b23f5c4a85135a64e4ccc21f92b7020e4d6c2df85f5068e0d3c07f835126720dfc1ee935d075a40e4964803b0556003c1e783f707f60f4c0188291226a4cec77e81a70df64c2299dc5f5267544d630e9345226a4bea9aec3a126854d6e1e8800ea33b46745075359953228845358a9313e21e046ad8cd910754cce993933926660eac15c82ab26b200ec9ad865f256e4cfc44e465f8cba197c3ef535ba68a19143ef88611ade4cfc95b535980764d5e4a885bea6ab0f3c21d535395321e045495351a68a1f7c40d8860a6674adc0ac9333269f18d442688450c424d149a6d28b00794d2e192830ca68b11a42638516a6674c9c95b8159267e16fc26083d12626102a993d333268a4c9c1bc931d1ace1cc4399840d082200f41e9802f0b8a16fc27c834f101e4d2616687dea64f4d241bf86fb264e0de42df534986f24c749a15345a6660de421f837f05720e8415585c50b7e041c1a79345001d4d1e47d8c70a68b0f4c6b385f50df61f7c99a880f901e1fca999d33306f24c741d5837926872aec01e5341883a49b2999c379266616fa99fc05326314cce15582b91ace1f7c42283a6a65728d451089a7141527162068411001627126b3c469098e104240ec02d005e0dea21fc43f267200f46b3933326562072999c6990d864cca40ecd67087e4ce401e92b7068e0ba415582b907ba4cfc976881d1b8f1ccc46a481d801a207439887df098e102a40ec81d101e371a99fcd67087e4ce401e83a112a24ca42df533b8df6) (q (ReplayFast.packedGroup 6 0xeaaa14c31106160ca404654278b8a3cbc6a450058fea216c8024e3b946a2a845358a810c0238eaa12c1e51b0549be173926ea7db1ff49cd8da109ee10f22b0c5610fe53a3e9b68cd71d1d3a0e40689bf13124db2734c09d1cc5241e4838a2f1cd24fb2483ce831462241c50354238c3a16faa10c14915592d463c08b5117d5507e2c490f89cf7507c73d8805152e291c52c8a690f021a1c6a1541f936e2d549a98832a78320dc9dd87812781507602b800ea5cf4b9c54f4edf9dbe2972a0dd2b50ebd327655c8c9d1455506631185c127be053c3df94178f8219daa0ac08524f141a62509068920f0b6448350678942419aa09d27906655046250861f0b7d503e2e085c50c6a2542a06c01f066208baa05ca65196a27aa808c637007240442e084c112a21e5c9ef5409807a03f4a03d3e30061501619780dca4df49bc1975403883a478a85eca29070242f2a00c0fd001d0eae1d593ff8e224ff63948ed6919323240dd53fba61e047c68f53f9807a38940074af395e6201a9fbc51927eb0b6468e53f380a2003a9f8c333135d4fbe3ae82b30ec54fb67058a2ea7d71ebc71b48d394d6296c51088d313e14fa60de81a4a7cf28d455c8aa0a7cb05fc85953e38f5e09343af53e18206003a954c7fb25514f6e42b93af0b7d4f660e4830aa7a718742b353ab861a089418846e98dd24adc9d58546a75f13cc4a8535185020c42734c3871cd22742483c39715851d5635182570ebd0eae48383ab07ba1bec9a884cd18861504919938708164e74234871b275e00dc9e9877f27b616ec3aa875927b243349ee87ef001e01744d780a506654f7617281c325d54f6e9ee800f0206171c2fa815f27b60b9c02e53dd8d4609443b153d3a75e21849ef87df04fa0a14143875f0fe24ecc18880951e964f4c51953af90c2492c3ef827d058e4ebc3b05351920e0eac9ee939d0e6a00b401784c1081a4efc2e293d51e5e383c004924b0ec209742a3803b0592197c9a853cf9e5e126c01b93df0b82057c311805d279e4bf29efc0f902064f3c01853dd87564f2c38d8ed6a7b73d2c5198d39146d4f667a58a33145a27dc8ce8a2f100e2bd478c53d780fe003a9eac5bf275617129e5cf530e721e5466749078756241c266834327964e7476b53d3a34220344dc89b712f62afc6448a2d13ee467478c8a2ea79f3b3c007490786860eac483873527963b5a9e6d33f06213c6e1c08ac2920f0d0c1d593cb0f2e0f7437d8f53081610349df87390eba1d842e290110bea1884318867d0fe208ec074933f0a8e168440e934b23424f3c5198a4714fe2a44534841d07024f346b089070a4623ec4978f1b1a294f3e40289b9120a4f3a9e8ca6b1526317c52453cfa34228d49e6c3810681468616891a0a7971c6c34d908d1ea638129d5c15b267d0eae1d593ab266b17d437d8aa1277a4cd29e4ca9d100a26dc5aa8e8ea063039c4d8903101c515462a889429d1f28d45498e8f15314f1e5168a31233a1a0435953c58ae22ec29e1c38714594f061c38a2ea7574eac9dfcf53081613342df53bd870e28d29ddc38714614ee6199830ca7571c6c9ccc7351dad196e0db8a208757196c39a834307554e1e2ee8c4287570eac76bca3507023b5a374c5bf264200e44a841a38d4a068c01e819f0f4a21443e982ba8cb70d0c1d58f530816103439c802d098e13348fa8abb202216fc084803d0f4a0b243ef883d194510fe5458a4915262a74535841d1b110eae38d87fb0f3a3d4c205840d10a2215c016802f23ea1f4c31b863502123524004803d04c60aec37487f28687196c392843f0cb64e1c1e983ab277248cc2ee937327020f3c1e893ab075a1ccc1559399101e07541a153ab87424eac9948b0109da00f29dcc65b075613349dbc73108214e3e30f84faa70f196c1d584cd1fad4b6e9c7926283ab0b8c0ea4fd78e4a4e1a421d329108613ea3e1c2b105560a4232dd2db0d8610fc7eb937327020f3c1e883ab099a4edc2f080310cb6171c1a8834705221f543e153b7a5b60eac266843f1fae0f441e7937327020ffc9db83a1275600f4275850d0b8e04a42f9537387a60f443b1932315520d442e3816126e54dbe3ff8566a6530e849b752db9fae0f4c1e8843f07564ca491993ad07564ca41ee843f1fae0f441e785dd0bca150429d923307ee4e0496d93b790c24e641d652db80160dfc37d83a127364eac01e817f01661f543e884eb178e171c39c8cc906a20d1c14881a7044e072406f92ff25b54eb61298762a6530eac26684110e3610fc7eb83d1079e359c9d5873508da0f4c1ee86fb26523f642e385e106a200c456593ac8f8749ac148928b0f864ec627d803ca75b0d3c1a383510fe620045508cc906fe4eb498f82ab0522069c359897916424db2994c43f1fae0f441e78d6726524eae1d083a3007a18d43d184fa9faf0eac2668fd7273b1ca439a840aa71f18bc01e538182c24e029bfc7ff1fcb47643f94fd787564e3c21f93ab0d861c4420286b90bba4e749198fd710c24e647f283ad100200e4082816127624dfa7f2d3ad1fca0eb29ccc03b27314ed67d08568a7570eac266840b0e3611a47ba939d271e48cc2a085dd1fae10fc430928b27564eb440083ad02ba04140b0938127661fcc9d881d585d207529d9c7f10d464e329d8c2530fe61d7c3e18342a75f128401e53ad875a) (ReplayFast.packedGroup 6 0x1d629e7d0f30b7a14fa3acc759287e352e3f885bd1a951d669bb84c128924ddc2de943b06be094c12c8759006204c400793cf26e151164b583ab068636b4a22544fa73a1304a1f4dad85d236b2a22ce2707560d0ca225449a6ea003a9bdc6c30d72389c4b583ab06864deca2282e904b636fc0d25445a87e16f4a1d8358a6f71ae4713896b07560d0c9bb84c10b7a14fc9bb85bd28760d7c9bd825302be003c018813100b950ee175800ea6f74ddc2de835f04b24dea9bbc5c506961d8a29fc2e90a7d4dd631b82eb020e40dc9b84e278b7e13049ce937512d60eac93382530b8204142df84a10686389c1ab8be103aa4dda713cae315f60a2c00786a31c5e389c01e50e78f2e439a9bac3ab12d6499c12986b90ebe1b0c9bb896b075616fc25085c1020a499c12986b90ebe3bac3618ae315f636dc00752ef83da0aea808cc9315e125ae1d593751d5e3cbc9af9011288a0ba41a186fb12d61cd4977835704aa00f43178b50a5df25ac9ce802f028a0eac9ba8eaf289a17124b5d2ef028a4d7c4b55375a6be4bbc0a283dd26ea4efa982c80d137225ec66493052357196c3595011a88a4bbc1d58343281e041480887351ea62aec01e87a504aa07b416482baa0230eaca2292ef26be05141a1873908d24044a0780ff05d2489c3d2825506ae0df416382bb0fbe067ca1d501187560ba41a193db288e1fb412791ab20214bbe9af86b90d865114394901107560ba43f994491d5e3cbc9778800a847187c97d52ef85d2508c317934510c24bbaa26c0ff06f940461d582e90fe64044a2486350c4220f4a25d34525dd512617485bf288e2544127803b25d5511e2df85c1098203fc018544587564d74757943fa21a003a9afd35f0e224f2aa15c10506bd4f2e38d871d27954d7e38886fb028a1c741ee8a9926be2a727c5caad0a4a3e2a9afca8b263f196c96f52fd8d3e45d297aca97150e287450381b7165139ee27a84f90df136de12781a496e72a545068a4b14da0ec44f94217842e0aea4b5c3dd0df6332454594410cb7196c50546eb96e620122b0c17313d514fe12d835e828b0eac1a182e31cf605142668541246643bc6db8f50828b39ec1d582e3028a1584375846d0a7e208440a840b061e1fcc01781990e66074a375c1450e3239ec2a3808121f20eac0a285610e623d4c20593bf23ea25ac375800e92d71fe4317843d1f4215b2375c14507ba0eac73d856121f20d0c39893bf0bea3d4c37590f30e661bec5508e83235225ac50592f5152525ae5228a8f13da281c4b593609d070e3498f46eb9e5e151c04082e30fea18d43f9800f0fea43cc0d1456185c61ae436184070fe6205c8784145875639ec0a2846d0a7e3a0c7a9840b277e443401784c726be50ac0078f2f05c61a7c2b087f322ce1684375864500764bf40df9168a8570b8c39c942b037e003aa15c7390bea1bec18791690456168431892fb15424e2e3bf8d3915394d7e73d814508da0eac29f8e83277e1bec3108aa10c4217d4992ca9d25d30e349924e838d8638a62038f50828b0eac73d83430a8e0224040942b1c521c44a228f5308164efc797802f098e051438e82e30fe6459c9bf86eb25d21912714ce7b0a8e020400783ab1cf60d0c87c8547011202047148e83098216fc2fa8401003e1ce4797944921e62aec3178aa10df6272c9af4e8385c64e2a714c2e30d721b0c2038e2921de3a0aa15ce7b0a8e020404490f907560d0ca1f94470e363d4c20593bf1e5e131c007861f28561f4c7d354478a8e50fc04090f9288e3d4c39c801f277e3cbc30f800f28930b8c0df803d04aa07b41648357060a08baa23c54701020224a22c2e308024e2aa1fc08101120b8c203938ba1de00c4741c357049e003a73dd38b1cf515862b085be96a32a745508a9314d62a6452488050d0e2d4273dce7b081a1cc473d840d0e363a0aa15c2e30d3e00f40f9825505761bac3f94e839cf60eac206834328561bec39a943f1d054c1654493051a713a0e886800f21e63a0a977c03d25de389c15487dea87f39ec1a183ab28561bec1ee910d001e43cc6648d67157640442df9441034e50fc3f681a2a8832a2c5a78a9ca87f00f43d282e325de0aa43ef943b907a1fca741caa11d062a728d4ca6513fa46a4533543194aa27ec8d48a56a663041431185c29cf71c943618ebd1cf54bbe998803c9cf71b0c35c83ab068650ac88682e30df61c9c3948409005e131ca1d943f288239ec2df862f25de1ed4713800ea5df218495a92fd0fbe50c40074e7b954239ec97392ef100a26dc5aa944398da2a62a20d10d21e6003aa1fc3ab05c60d0ca15943b0d72508c971535f871a4d7aa1dd0110e4e102426386c30d720eac88687f30b7e211c31a883d001e1f7c95a803d28630aa40d253038c424c0aa16c797259d50ae17184c106f243bc361835717363d4408386f3049e4d6a1d5c3ab0e3250ec1d5942d285650c43988fd71ea600b401784cd287a15d440a85bf0b8a3cbc70786450012328c01d8799287d382601d8e08a87f09743b0543da7aa151aa1cc7ef102e50e4145830ca8770eaca168587113a50ac9c387311ea64f52a1cc7ef102e0c3aa1bce8f154150d69ea92b712a200e499f5431868650c41d55433950a28144d38a1aa8631fd442c9061285f214431b86350f4a00f2a16c3ab28561cc4206542b8e4a))) (q (ReplayFast.packedGroup 6 0x50ba4b5c3ff246613341278469273e438a234c46905d625aa483c725276d0d2667c841d1a7d0bf617e80910b6e17d4266834307ba1bec39287310e661c647eb8f7522121044010800b0a7617942a085dd0692241c3fc863325b638d43f993ef28a632740568fcf198532766e38aa0869321641a4490781220bf439284cd0e62104491987330e3216e41a183dd0df6241ca1b94530539241e04882fd0e4a133439884110bba48cc2a0853b0e6600848848fd70e3216dc2fa85c907ba1bec5548acb20ce38143bf82530c8a057c0aa80df087e2a345258a95141a28dc7d889f30026083221fcc9d13a2275447d8bf919aa341c85e8561087e2a022b0ca2513f25094521443f9ec2158432842fd8122133417e843f0be604d4a2e85b906860f7437d938b0c62241c2088aa10e361cd49e48b9b11a9241e21f938b0c5e4d14a2e863125a6024426682fd0be604d42dc85f506861bec3948711120e18c41ad82a705664bea9c5c09105fa17241ee93358df644d2980c0df066510fe04882fd0b920f7437d861d22690bf621f80910a764c041e782fd27364cd217ec091087e4c041ff85dd246615042f2853b07ee0f4c006800b0bea172437d93350c6a489c9a287a5058e1f7c7e7883d0fe60bb4700942305fa03849c554238df6508c38e802101be4e2aa11c6fb0e720724189832527172a74992ca81137627c221fc0910a764c041e785f50df610fc9cd9324887f0d0c04885b924660a74171930107fe17742a085e50a760fdca2e800b07ba1bec700938b244e1e94163824b1f9e0aec1ad81db06c2508c38e843ea847008497a80df288a2a729c5d301068602442dc84cd21c60fdc1ff945d07a60f3c00685f50df62a84a11803716a21c7437d873903ea4e2c37c542381221774919864528460a1c430937aa84713e42758091068616e4919835b04fa508aa2ed301012216dc1e993ef20ce00f431b8aa90efe17d437d9441953a34e4550530181220d0c1d584cd28824c0420754418b7248cca17d42728760a72a13c2e9049e0d7a234d1d712d50246234809107a216fa936ca3514922a4c5358a8114b6107430082d924d94f3e2c790f8a78f161c92b535f811a26ba4e2ccc913894b4e31792d2a60f187c311803c9c1f0b8c3f949c592fa33543579306903729145038a67143a295c5b189ec86931fd4a17409188d20f441e98e270692271404887310e661c6439285f5001a002c1ee86fb10361044016802f103a509c70781d3281e2a84a148dc7a6be3d2c4e8897d278d206e1a1846907a202441e98e2706921c6439986fb1b8e206c40a942f286d371e048846907a20f4c71383490e4a1ba21fdcf4b14690d2604887190e4a11a41e983dd069220543f982e31b8d0d2604887250e620d24208802f08d20f44797945d0b8a0f4c4e28719079e0f741fd87f90ada3e846e382e3101e30221fdc7190e661c94322803b279e2354171880e869311a41e885c501fe0fec01883d301223cbca2e89c50e661c941e7834307ba0d24a20545d8c6a516e3ac803c86931fe496d87f3058e092c0eac34903aa0a42a20c7190e661c9432288d505c643bc407835704fa4dea4e2c46907a20f4c311861f007a4fbc048944107a2188c398872528b627142e2545b8e4a161c374544188d2188c30f803d01220f442e280ff068640141e993ef0e321c94664861d0e6617d400683dd0df65104a2d817d11aa0b8c19489af00be2a8474194312352146429b894516aa2fd444d8837062a3b2aa2dc3dd02fa507c46a54598fde0d5aa20c3d10b8a03fc38c86230c3e00f442f87330e4a0f4c1ee94411ace19ec40a87f328a70b8c46a544190be1c64399800d0b0e0fec33d803103ee1f543e08de8a7ff1a0454c409188d20f4404885be9c7738ec54e53cda15a4f329e0ca45140e49f44f65257a4ae19ca9cac29124d61f5433b52598ff64962048d3c10c4218d423483d11e5e00f4318800d07a6389c048800b0b8a383c0158263021a0f3c1df834307ba1bec9ff945307ee1c6c39a8cc928822a2c51a8a9d14b6282c5408a6b272a06d40d585d5110e218c1709242a8a71e94a29871d0592515e15d81db087d514e39c87fb0df2076c54e86fb100a26dc55f87f3059e4322a27c38114594f060489334920f2a844838a9ca6bf4f0441942c5a89e2912048c46907a2171407f83d31c4e4d7c31886211e5e18d401e934528ae0f3c005834307ba1bec3d28fcf058a1c6c38e87fb0df2076c15792c728a6459c2cc802105c6024406f8a9d288a2a62a29c71d170e0f442e280ff07a60fec01883f50692459aa22c805136e2afc98f8a6313d228648a7c09d229d0fd6a29926a858b515c2fa83d307ba1bec66482c52882069ca2283f5153a29ac52d88050a3226dc5fa93d0a88b1e94018824b058e1f7ca2c8290858b515c3d283d307ee0fec39c8031058a1f7ca229459907a0d243f9545787fa00c412586c30f4a0b1c3ef8291107a0d244b55455a1de0d5aa29c1d506ad51465228c0f289f295c5478a672893146462f54458496085c14853cf807a0b349bdc4eb09f21f7a9afc5f50df64c969928aa09c4f3cbc83493ef007925ae35c87f28eb31fd442c8d7888d311a40a283dd0e4a1ccc38c88d486a71d8c1a987f288d30d0c1d5896b1c4e4f3ca27944506860eac4b58e27279e4dec9af873908d2) (q (ReplayFast.packedGroup 6 0xec007844107b5396642e872912d239640e8923305d237f4a18cff106ad3966394896905160714a189115107e21141d083a3001e1fcc01e834f093a171a5cac0910d9a1ca49718b95039e071c72c90ef0992362ca2283a107460b34a2187dea88b0b8c1af85b9020a21543d294438f4600f272cc2e3221e03fc2dc80310fe6132472c83a110924d2272cc35710aa1e9412f4b958e524b8c4b48b951cb207449198dfd28830ba41ae835701fe0e849978031059a1e8c28487de9cb31ca44b492e3050a0a2c0e29197222a50c41d083a3001e00f43d1849d0fbe13a472c543192d210fc2dc942e972b1ca44b48621269e0a14145942f07420e8c5ca803ca85f0d5c3f79060a84725a43af4d5183ca35441688aef1ff55016174835f0576041401e511585d644529f6d2330a954f2e171810723522b8a9e4c42907b54f069f98548a76f17042df80ff092e00c29cec10715c60a741ac85c724664d3c09a84c30be52ace559800e88e719dc2398674a5c7371c34a8ffd266a1ca4048939d007a04140b086330a7e4edc17192e2a76f0584366843f92d210fc0e8539d9b8e1a547fe93350e52024401e8105276e0b8c36681cf038e17042e38be923ba48cc24d84a321c617cc007815d27394ede34a93351ffa00f436681050d2a25a45658763276e126c9338969276e074401882e9026a0d729dbc28b038a50ec1ae53ada66a00f29cec13300b94e2e28c8d10a70b1dfc7674ffd8f363ff29a7c5df269d4d866fe835aa68b441c2b7533589421e643ae531f8a86152c04385a0a60b0b8c004810715c602048d485e3039e3d4297fc29d24654bee24e800ea5bb127401e5197805e465a6c5cd8b2569371e37d8dc6a353171c26190ef221f2e6c1ae82b104bd3dd650381e527813a0e37d8d3e9c770d5c6b3c37f16072a4c5058a9d25ba288235cc28b06f911c62e38107049e092c0078433075510fe145835a86871a5c17ec699001d02460a28719028a0bf41a180910ff641821d5c03d020a171a048c14505fa02442388b03075613347ba83d10b8e04a48ca800b021210fc37d86b90bba38ea581cb0305fa051404884cd08e23dd429d936f0bba0d0c919854108d20f7437d93cb0e3a2a8454e8805136e2d54696931f153134b69728bfe960711c404884cd028a1ae638d841088e31c440a2443f8ffe2de20a2c1450122133448381450d720244266840f001610442368d6706f20bf47ec85c70bc210fc2388109029e34b2238c343012213340a286b905fa3f647ba843f06f2171c082847110ba00f4361c7a510a910fe04884cd028a1ae417e8fd90bc20de4208846d1eea17241ee843f16064cd221fc1450122133435c84110e6a10fc887837905fa3f642f08031275a17241ee86fb15422a747419431225246a221fc091099a051435c8379081e0bf47ec85e1006210442368f7506860f742b485c71f42003439a81f7087e1efc61b80c30d854bd63fc856e8d731ae404884cd028a241a973c3871f6146b601094048d731ae49fe4fd79fae299a5b9cedf16e546ae87782e3285137a63fc91ac8d73051417e8091099a0d0c39487270d724da42049061001a0f3c871847103ee04a4082803d00621e941638de88d73051404884cd0e4e4da417e85c702521ae401893ad0e521bec550936d19ae32725a8c1e513f510fe2e38105087e2d446f4803c9faf2a5c8948a5696a314349c7443f8faa0b1c9d8414585fa0d0c0a2843f0fea418221fc145012213343928733246615041a183dd0df610fca1b86c391aa11a67a882e304fe515221fc1450e4a1cc47a982fd0b8e02442668f7524c61ccc01091091fae177491985410bca14ec2e486fb15524fbc9d6877f0f3200f48ca814f01be2a045358aa10c0210fa132c67f17d5051623480910d86177491985410bca0bf41a190610fde0514005800d07a20fdc2e3873916a2042401b906704ca46ac0e4916906220d849c292db870228d28d5ccc90e720b2c1ee86fb06ee2a7414881a725fd419e3cb8aa896a30d0c17e8469012213343618f75028a0f44238923307ee1ce4165853b2736171c082803d0f4a092ca2b44718f4621543e884fa828b11a41a182fd20c21fbc3f680910a7613343618f752736177491985410bca0f7437d83ab028a102c9ce90e308e2041c2dd8105258e4eb40bf80df001e093c1ab836105162a7497a81a503b65112361c09107fe10142ee834308d214ec9f683ab0d861ae491985410bca0bf426683dd0df6418439487ef21c6008496381070b7604149d6817f01be003c12781a503b633c44df893113124d845358a49152610744b5c6870dc111a604892330bca14ec17e84cd0df625ac2348f750ace1fb45a883d116064eb46e3caa1153a34fe40289b716aa3276a218a9296a30244266846907ba05149ce88d488d325ac04885dd246614ec17e84cd06861ae436184050e520ffc1d58b510b8e041c08284690fde003c12781a503f2218401d944a96a316ec88390e30acd25ae04885dd24661bec4b583f716a20f4c1e88aa9275a1dfca2092e7101626dc5aa93e692d702444b585dd099a0d0c1ee86fb075605149ce8c9d19922a8454e9305101a4b944dc897b2355330e2e39427053a0bac9ad4c9da466094c64e87f10d464e7c14e496b81220d0c37d86b9080a0ffc1d5896b16a2327691987630b76) (ReplayFast.packedGroup 6 0xeb2a3dc25303920a42a3cc06b01754a4e717800f0d424a4aa3bc10705d64e745c6835f0c6651d612c803c9c5f1a8c1748e2ea8e70bac9ce41ff83fe2a720b4c02910d225040b454718f16108436e4169955a14140b44653955a14140b5865283ff082c0ff8a8aa8c348cc93353c98d42128c9e45313a46627dc044931283ff07fca364e8393ee00c2436c2e321de36b20ffc20b0e723a0c4368e8903fe2a4a744c7710936144420085e309a507fe741886d0bea1bec0ff877324664dc43798b4d0cfe05142a541ff94161bec61186fb100a024410587391d0621b42fa94710df651841c688351d121dfc1fd85f50a5a1cec2228aa3263217240ff53198b82447c6cb854b27be4c620ffca8113e2247c0ff5461871a3a0c43688350efe2c0c2fa90ef05c651ac571946124cd51ae919825328d61d82a38c5850bba2dbc86992572822447c3e487bf0246053c048817d0eaa1514a37c07b001d21b6436946d8df6272aa35c5bb06b9512e24d851109a5450602983109b5b0d641ab80ff28c9247e4e08d07137225ec0b991410cae12cc91a41ff8c0e26fc4c481e30cfe18145568959123e26e44bd89c310fa1db44349235163a05c41f883c10dba1b8441881ff077521b64368a92924f1dc4048945c90db282c37d880510da512c10589270e713396282865693431a844d049278df626fc4c4867f137225ec4e1887d136e2d5443c8b5d088a296c4938a8090db1bec402820b0e721454a25867f1d061bec4dc89bf12f626240a2886d28ba078c6d68ce483c7078c3c6913c9b5b0dfc9de82e321de0d5c6d6835904a6074c379831099cb19fc4dc897b138621f45ae85f51d123394535861314b629aca34861520162222744c9c310fa26e44bd8e88a8d3296c1f7913528cf12f4357546584a600c2a31c7670d6151861298ecf28bf2b2c007545d8ee2126c2ef84d290db1bec33f873b144221b452d544b84162a2aa22d425145951061c788349d8f126c2694ce58af251020a2c6fb07ba33940a2499b90d24074763497584fe456a493c6070c0a18044ba88350f1a225c493899b00ca3a2688b895e92eb181c3028831071e3d5c744889712be06d41398279110a083c4ba8016a88326dc55f89bf13120794370832120bf104c04a85689d13181c032499b800a077c21186e090db06dc40389b912f61acc1f38ff5097626fc4c4887910da270c43e89b716aa23b4744878b20be0e444cd505f912626543b68023247a0b5c84d499ba22e1db44ca899b1126223c831836f076d3a260db8807137225ec35983e7137e262443c886d100e26fc4c48f570dba1b7c4db8b55137234e441a84e1029a3e7c7448eed20bd50c60a793ed824605f27e5c5150af219c278dc5dd21a5371e04a80be892f125c0074d978102152a68bc6230b8134062e381290eed2a8e2c68aa288c715bc231856a941f04a42e348cf883a345c6cb420b95423c6c3b786950e4e1ca46e3942f0df6283c36681a7039e071c8f9849b094600c41058a09148e28cc00782e701fa01f43f9805d012a2a4440082d903ca029c4f78013119d082ea178a0f1e361dbc34a86cd039e371c0e387270e521bec8f9849b0062128c0d3820b100e26dc55f800f1cc60b9c07e807d1a0127de04493ec8417289451789f7001e0b9c07e807d03ca201c3f9805d137e200443c80a70416004c4ee4a0f941e2a72229c8731282114a507cdc71e361dbc394942f0df6283a0a0c14b028138fe3458fca95d7078c71f4a0f901a26dc5aa8aeb141e28ba575c69528622ae2507d1a1101a26e447689b7157e26fc4c4869513ee283c0f28ac3063e0e7457594318efe26d43af4aeb9a721b7c7ab86e31f3e1a24433804115d60be20a0c141017d114e22884530966141a78dcdc70e5250c451b8a95141a2a7c16c8f1aa863371c39486fb1d1d50be35f8144a807409c44352e38ea60d726e3d2e30ede371a9bdc08306654dc691985c0a5f71fb483087271ace1a6434b87f10e521bec31086310bea003c083829d26e24c7c97d5371a4664bee4208a9c9acf1ca46b387ed20c218d434b87f10686041c14e835906fa00b409a91a9894e44327cac697001d2106402944b28a119be7328a6a869719bc97180910d9a21040e3834b07420e8c6c58f75a6e22b8a6c5cabb00790d2e04886cd1082071c0e782e30cde1c9c9718f7521de362c3e884d306961fcc41e85c0869743bc24981c7020e04141a58f949b174b8c8d4835f1b1612fc2e251a9820e04141a58abb1f2b1ca40fb803d0f4a003c15d84970faa3e527bac2e3221e041c07f8abb0062003c3f9849707b61ff4220484181221b34337872925c625a442081d105d23dd435c80ff1ace0d7a829c2d11422500c4fa4ff181fe1ae27bac2e928625102420c72912d24b8c142828b038a44540fb8abb265e10fca178f7502b6210415d803c95774bec55d4f7592d210fc1ab942f02b61fbc9bd8e599af200f26b5c63515ed2e561ac85b920c119be393872925c6024437d86cd034e2e543df8e5905c6073c0e39233288a0c2418191a91fe20b8c1af85b910ae1ff4963866f1eea2a445048a4714b235ac82989ee9eeb20147ba944ba8962a4ca29ca49083a29aa7bacf75151d512e4df89891526282c524868723c546a6171834b0fe620f48d4544585c6443c08385bb0fe61ff441f835704be))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5ca508133026a35f4a52875f22b649bc18854a58fe21a8ca51c1d3272552868cb8c69285a0dec3f886a303a60c44a4fc079001d52760c6822b0e6a465c9f4949d26930b8c9c991970f2e50b42f987ed0a2235e49a4549d8e6a08ac8cb93e905c606343cb9393285a17cc3f686a309361d8412c924d269b41949129060a49b211492685c684570634310885d04d64d343e58ddf0ee608aa9a6c85d0f2e188442787ef0fda348c42a91f126461d7c251949b0b824d3452d549ba7be0d441d2534d8b924d3c140827f0622017c9a68eaca2b302148ac5499a7aa152a48bc91720f5525e3f48ec09cbf146472f549584a6445272fce471cbd524e2c68542a9231fa429a4ded81fe37b48e54def8b260c94041817b1bdd25964bb9460805300a44b285d8a91b096c0d24da38fde368c867421d92f62c7c0dc821ca90b011c03954818fbe3c7c3b0547b8b1a43e2955cea12556218aa36c413179950663b891c2a7d3074c0cc8195291933964438869112624fc0b58ce4a70b5094506418d831a2a826dbc2e91b6d4a4e6ef86daa50b0ba41ae51d185620d628c9c2d3113544f64808320a0a3092c1ab4fb98a2a11cc338814f0b2605f2753cddf0f3638da665c97b11da3a9c4a14c8799960bac3f9421d85a606c410e8c871285220e44194909f3f0d8c1da4c6f94520b4c50a418d831a2a72610ce2f2526003c3b98ddf094648cc7dc492795e21b8232fc5dd0a86152c0448ddf00624c64165865e831b0634a3644e18df63082178c2f10a6d09ae2898926831b063454e421d87da25ec5ae9192841714e4299806f190907fe3b9947a831b082c545821d041633240ff87350df616945498a9914924d4c40289b9137e26dc4bd899113122d5464a8c9f20f60a842708f9f082e236449a8c6f072e06343b5826b0d613c161b981c905c60c2a6e7cae300560b8c1b981c925c108761058a8b043a377c3b987670bea082c0ff87350df6373c91993710b7e04947a9854a9b9f20144dc897b23a108ae9a786770246170210ec20b15160874048822b0e7617d40ff873503fa1bec6e78a931492296c51a867f196620144dc89b712f6474413b8f0505de0b4c0d8899911363a8425e89950ed93c1652d8a49152619fc6598805137225ec8e88277137e26244828b5d07da28d439d85a520a22a0430286071e0a390c9fd8e989e0b1fa428f8d0b030e062489e88310f1a0d0419d888d02263c12828ca5b14922a4c33f8cb304ee1cec2d2864928ba4fa401884bd021a3a626e7d23326e216fc24d86f30a951b6e35193350db600f2112c133272608941864c69801a1a8494246db8f361d5210ec20b151600ac1338091045617d410581ff0e6a1bec10e8dcf1526292454092f10cfe18043028607100a26e44df89b7138623b4498898916aa2afc43e93e720a228849c2800f007e28d416993bd15720c6c455878d18d21b6c5768aad07c221a4281844ea70b3b3c3bf93bd106941460e4929d13e24e1400782e701020c449de9050a7cf1a8425183db197238829c2cecf0efe4f9a6e7c02f0bba2dbc88f9419267e47fa10ec02b045617d40ff87350df608748cb8805137226dc5aa8abf1526296c54092f1146a19fc30086050c0e17042df9195220e15a42d193bd016a0b6455c90591155087611585f503fe373c133873b0e6a07f437d8a931492296c51a867f196620144dc89b712f62d548e8821d1332288425e82d303621db444d8ea11329087651a911f043a2ae49c2800e843b072416585c12822014c081803d249609343af92a5043a0e9c15d4dcf84ce1cec0ff873503fa1bec2e4948513332a4c5248a5b144219fc1f68cb3100a347c0d889b9137e147c28e886b1d422d746e789311332220429c876d00da5202a48c01508a9523e35084a312ed52162d286fb03fe07f439a822b04ce192417793e99526292452d8a350cfe0fb465988052252347c4dc89bf0fd224144c48d0b030e062489e883109ca1e341a081470c2d45061739140845717d410581ff0e6a1bec11587670ee651849cec805137225ec8ebca8b23a32a4c52491d114b508ae105822b1515470e24d90f2930704cc018422b83fe1cd411591c3152617d4a308253130617d4a30947b0596094c017948b001e041c175939d222a171c14584a110c2145c94591bb00f607eca0651c38bea522c2ee8b6f28222b8c0829485001d08ae37d81ff0bea08ac40289bf1312470c93385f52916475c12d825927d217cc24d939f0b8d4fa609980ff0b8e128400791bb85d64e748dd803ca3af17d4a4591d727d217ca8ebc0ff026a0d7488a91d6a91b472c24d8762a9171a8425193351ffa0eaaa44c03121de04cc18951e7a3ce00c2a3fc0ff0b8d4fa624d87610f321e6c1d551cb85c6472c01851c3a32e447c5718a9304a6003c35182e91d9e4fa43bf91c284572a4c2fa81ff0e6a1bec115947f290f4d3c933547f8cfe17d412982cb159651fc571800f13071a8c0de82e91d9e06943bf81db1305521635194839ffa00f2a3fc2531596172413381fd1492296c5108cb307da51fc40281b11a3e0d844dc89bf0fd23a844768dcf12623b047bd8881110e520600a84b708a951fe148911528fb06f4007422b812208aca2ec51328b908aea3e8223045643c2a3dc373059651eaa3ec2e310da43bca3d8031269e03fc1ae82b1266e) (q (ReplayFast.packedGroup 6 0x8b611686350a2d08ae016802f045508b63cb884f10aa1fb48f893351e21089e0c68797044e4d245f08b8b0e6a089437d8805136e2fd44cc8a6b149208b42fa8e26845b1e5c9a487350b32213c42a87ed23e21d7c991849b09464d9493781330459266637d8b8b0e6a08940c68797044e2f840fe873b0c4209ac42788550fda47c43af932309460e949b291dd0b92099c4cc8a8a844f2e2c39a818d0df6217440289b717ea29241138b950bea18c45358e279526512452d4ded8d42128c7134b958f2e41843f687ef0ffa4cd43ae8a6b0936128c5ca85c127be502464c4b958946126c2dd85f3026604bc5ca809500ba058c64cc6db001d2e56549938b14b5089e37d8225031a21745f087d101221e5c41f8845172a3b1c88f822723da1b6a599c05f2282296a113c18d108a1bec1128b8b0e6a2f8442e87d3107e2e5488f87d101223b1c1bf8805136e2afc1bb94a71666003c01d82b1087a17048d08dc501fa4654018817f16920a445358599044e037c56f89f0972b0dfc40289b7157e1e5c8cb8b95264e003c8f591e9093616ec3af80310fe204cc02e809523420c725f0c225031a1e5c5f08c9910a221543f686350c6e520a64cc3a107464dec3f693ac97c31e5c42e8c991bda2f849a680ff26260964913926697c31e5c6fe8be104b2489c3cb8e2f29164936a39800e9bdb21741d083a3107e211436d948b1bda3dd40074ded9bfa003c17587f30eb7041c3ad9114972b1a8c3af81a10fe52e2e76b82251bda06343cb8b95269a03fc9268b8b0c6a470c0c68b8b0c6e18d43cb884528ea4c4e3af87f106bd49363f693351ffa517a5cac18d0f2e4d3c6fe9313172a35ac8e1d32f10a12e560c693130f2e4c64016849b238650b43b087f1249a2e5298cc18d262600c407f8b8b108a16dc6d687f11c092e2e0c6906117164cba989c7970fda1fbc99a875d265e130c6d64ded9b163b5a599d061266e2cca6c5c18d19331e5c129875f0ec21284997865f8fda352c8304225831a1e5c112865f0f92377c3b987712692179404489f7262637b42a386bb1ea6102c39c87650b8a16fc00691e9024e188442893890b41197e11286fb0122362c402865f13ef00ac4fb465f8e6a02440c6865f005e126c2f1934d2931197e3cb803103fe197c64c931f0c624c6264cc2cb03fe1e5c76789b7157e512c1408acb15a21d8400787f10b6e16ec040805d21ce02541bf8c991469512e0e48ecf052209340fd945728d60c44173944b1c3551ae0438081003e003c11783011c05515e3f687ef0eba0c4425193e98102003a6c5c2250e723a246c58f3da62600c26c5c18d044a1ce40488e890f2e3b3c6c58f3d27d2515c4278d6b28d54fa62a58d9728964f5279ec7ed1e7a4fa2a2bc18d0f2e3b3c048945720ca4184a35c63727d716dc9f5803ca8af1ce4551818d108a4c9c007833313614fa63f687ef0ebe09fc9294d8b9d9e0b8c43690ef292a51ac1d083a31b154e6e4db8abf064116763f7830c844b1bec1128805137225ec3b3859d0e6a475a9c4c7ef01064d2a9bdc3a329111676112859d1dad4d263188d228b3b1dc43b98ddf05c60dd48e5915b21d64dec188422ba85a4fa40184225844a06343cb86fb269208ac016802b18d2529439a8805136e2fd42ce86db0c6e47b69ef85c0a28314dc7b6ca4907da2a2a2cec00f00fa500400782e70b8201742fa8631012a29ac765855d1eda2952115d349044a02440c6822b285a00c43f6849b1d8e1f448f6422b831a08ac8a082250f2e4e243f6859d157a1cd40e482cb2236168c9cd94a120c218dc01e824d28ad52861bf94a7007a1f0c1b09382a7131e5c76794a08b3b1ce400e818d0f2e08ac9a480910fda1a849c4818d20c221446d08e110fa21672a53c637266d45069a48225031a52948a0942d00620dec3f8849b27aa4d2a8a0c7971d9e0724a5393350ebe1d749f182812281529e19286a1293e4a92a52d3491dad528699a875f0eba4f8c140827f2283128c007914128bf00f431b85c0a6cb212ca4d85c0a69308940c6879705c64d24016802b01fe21b48e5903707464d9412d8f752897128c0075349844a06349a681ff26914d360488797285a00c43f6849b1d8e4d943e88850a69308940488739289600c40c687971d9e094c1b9949528bd49be8cb942d27d217ca112ca5b0456465c0c6926f0e724d249a68c69294204d4a5282e50449529609a800f05ce0892a50d19718d21bec40289b916ba17243cb942d0be61fb43f886a3093647ac8308da10b72003c70a805d00be32bc535534d85c64d3409a8224a69b465c3cb942d0be61fb4351849b0ec209649a683a3249a52266b5803ca69b50b43f6934ca693465c192934918d252240998135025e0c4c0df822701ce03742cc949d814e003aa44d19718d250b41bd87f10d46527c9a5534985c64d24099813526954d261718325232e1e5ca1685f30fda1a8c350849b09921d849a4949f22d14d2611182270fbe49348308da10c6e3f3c2cc90fca4df08ac8cb818d0f2e1cd49379349291204cc09a94a50ebe456c1998312a913465c0c6942d0be652749f4c7ed093647b29a4c735232e06349f49349293a00b41999488a93b1f4439a801d232e02440c68797285a17cc3f686a30d42126c3b0924d20c23684708859d8b3a11e2937c73504560634a4e919718d2) (ReplayFast.packedGroup 6 0x1bec2e48d8b19fa26e44db8e2705de2a647c58a8b1f73296c52483ed22693e2e55f897b0ffa36841bf8a8b14b629248eb8b1f07da1dac68f87e920ae342a713ccc915162a644bd8a5b1492475c510876b2571362e39c87c901221f4c3df818d10ba00cc10b92330bc6362c67e89c1116a389c782c1c91e0a3d441928f7f80be3c465408a6b00ca27c2713ccc90df62a6454589b7157e26fc4c489b9152629245108df194d6099420e82d1206a1e0c3708dd59286148c2928aec9b17178c9198739031a2ba43fe8da106fe0e846c5929d03923d4429e92049b171ce437d8807136e2afc0c687fd14420b4418e90c3012a076c11d856b24ea171c2bb810728fa5032672c0390076194e3d183a510a9186e005800d07b234ea019d399006511ce31084730b82048c7dc4033831a00cc67286531b16188410b8cc90df620144dc89bf136e262455f8bf515262a2c51a8a5b149229ac28c8b3904ca1dfc30d46539bb61ff432993489b1706346728621006617745b78f1b0b7e3d4c2a5933f02b2053ca0b885499cb085c0198cc9031a1bec6728805137226fc4db897b13122fd45408a9912ce29ac9cc821c8ca735ac3294ce5a732085c6648a8b0df62a040c6803312ce29ac40289b912f605144e1887d136e2afc4df8989153228d45498739149210745f586e10efe1e0c3c28c3d14424c7c2e492330bc60b2c30d85f50c6a4c9428b8325010e483c3ef461b90aa0dfc30d4c3d91da0b4c1b18dd5128641747c54b95a88a280a4b3c6310ffa4d246b590610ca71e9401e863102ba056411d85c6806706340198631042e332467e89b9137e26dc4c48abf15324e6451a838112cd00ce10b8cc90ca633f44db8a3514b600cc5c5ca6b0a3230f210eca9314b6146459c8a8b190229248eb93d1083a2fac1f6876b0c061b8415193fb111100ce10b818d10ba194c67e89b912f600cc10e8cc90ffa17042df90610476056402b933f215a4e6452d8a8b0df61ce45249107163e159c0d385a3064a0c4a329c033043a06343e4809110ba27dc2e085bf0a96150c8ca808704764e642d0427ba84a280a032c173212500ce10b818d10ba332437d85c9006633f44dc89bf136e27044bd8b5d13122fd46838a93151628d45408a9914b632045c58a6b226a14641f683e711362ce452482df05c21cd49558867141624f495e827b0ca6180c0324b8b842e06342e4803310ba33f44dc8a9912f626fc4c4890516ba087466487fd20c20dfc9cc8a5b146a2a2c54982ef0df61ce452491d703fa0fb458f876b0a7214cc0d3805f0fd2342c0c382430dc20cec20983610ade159c18980cf0b4500ce10e818d19fa26dc55f8a3500661fbc3fe8ed714d60b641c08adf13e2021c19292148067085c0c685c9043a33f44dc8a9910ba2a0451a8a8b152626dc55f89bf131248cc13387c90122332441785a520c20dfc019896714d62a645408a351516270468389bf13121bec22287351546282c4f8932527064af42ff8367123e33924b3ca6b146a2a4c37d8a4917d61e0c30dc2d91efe3452019c9c310fa270468388b50a9e4a744f88bbd02e6247c1db83bb0cae0d9c26d887110d2259c471893f0c36141401982258282004c161421d831a1f2404887d310ba085c66486fb19fa26e44bd88ed044a239c5458a3514422a0454c8a5b134e320410e8a0b0e6a2922473ca35144221d61b182d310e908ee3fe84632689089648288ed12f60ddc37d85c9151628d45108a9906c6269c63282d30dee282c0d3873514924ae452d9233052208ec92e4217842e1dcc0c688e7044a1884a434225831a085c3e488e71bbe03fc5f087970ee608945c5922717292f8681b87ef1af12e5642792670b8e1fbc6fe92e29717085c6ef88e701fe06343cb87730bca518455e85c50c6e4dd4251803d13330e84717800e91cf239c10b87671331239e47382171bbe04340c687970f924d243b382250df62e2c2fa9399100a26e44db897b11da2fd45498a8b146a292451093d114d619fc652923505a648f4291852503620fac5634b8b8b8203e4990822691cf085c6ef87670df6179447349998df6239e9cc939c844f2f842e042179332063410b82270c6e188431a822b0f2e4e6439c85170fbe0f5e164803c844f063410b822b0f2e089c42788550fda4c8c8f8875f09464d942ee923304fa1f7c9cc822c842f089c0488225031a1e5c3e88b8b06ee2e5439c83d70c6a18dc42286db11ce37b4763803d001e085c0188c9980fe152a10bc7d31b16093410b48e78c6e18d49f5923287af2e2c3e88227012206343cb83d7223e17047638c9887af1bec5c58b95044a063442e8805137e26244dc88ed0e7207f41bb87d30fa2089c04887970b4a179491985e304ce3b3c71383d715262a2c51a8a21150219fc1b182d318ca4f9c17b81a7001e4f7c02f926b007e08ec6f88139138621f44db8abf137224141bf83b5076e0ce46e5817111cd37c683087ef00ba07ec052940c87af1e5c01e8df109424cd41eb87610b8e1fb4a4d90649c4f089c91986fb1716089440289b911da0ddc6c581a7146a31945104d8b849a49aa64cd3df17c34cfc2a54b95a7322e2e0c682270f2e2e2c31b88450db62e549ba8ded001d2e5691985b904a64c4a5c5c79728c243a4129876121ce12849964999844e06346c5923324ce4dd46f686371931))) (q (ReplayFast.packedGroup 6 0x286a6b3c5dd141d34063d68df899534d3c8ee85be98d313dc905405780ae32a42e384c30b81318e88f91970946447c6808c6897171d54a04800e95a312844bb4a8f85b247ba140cad105020dea4dac49b25a1210651a8b8b14b51b063fe91c88cbf296c5358c63144100ce0198a9c869710740c6d42515de478a019c0330e521c9c0c686fb151e1b042fa86350c6e18c41a588410cbe00f21a5c18d0c4218c431b86350e4e1ca4a1789b51ace39641a5877b17ae48cc4e4854b010a168272cc18d0fda39626b3c18d285e1f2442292fb06951b060198a8f031a41fc3608d671efe0d2c3db932f10a93dfe6b3818d0fda1a5c34c8d7920b9359e0c6942f0f920d2c34b869925f6415c1d0803c8d8306340198729151e41fc3d18d671ad621543f687ef06fe0d2c3608bd701fe17049c98b029acf3e2c0c687c910ba0d2c34b86991ace3dfc007507f8d2a1e5c3b790e929161d7c116825b20bb00f482bc3a324993ee6574803c9f1706347eb8f8b1f720d2a7ebc77b17ae03fc9b84fb9831a3e2c34b86991ace4c140074f8b8d2a1e5c3b7875f04a65182116c695266908ae34a87970ede08ac116941a936b188431886950f2e1dbc3af89b3263e26d27b0c14f00793c160a7933e9be3073c919931e9b43124c0184cfd8986171a610ca2716a238e25f0c7970ede26f2547d3fd0065283e2e0854b02b24cfa4dec69526461d7c85486cc8cbf197c3e48ddf01fe2f8232fc2590f4a0e847fe865f0ec1259691387a5074230849ba892785d6373a2a9c4a10476283c55e4473894225921fac381058b0b648c7423b9bbe4cd2019c033153908be3fe8da0843b0b644a1421785b2250c291852515e22bb43018d8c806700cc54541a3883e47ea019c18d006618840d1855312ce085c66486fb043a1ce423985c9269e099c40289b9137e26dc4e1897b16ba262455f887d1526296c5358a0b28d244d466d83e70efe21544de837f218a402c445421d87ea063401986490346154c4b3821719921bec2d28735058900ce0c681a30aa6259c10b8cc90df620144dc89bf136e27044bd898917ea341c10e873507ea00cc54585f514d62a4c52d8a81141651a428c8ecb1d0a4af479e8b3901422222019c3f5043a1cd42a981a3045e0bbc019821719922a2c0c686fb12ce0cd440289c310fa26dc5fa89bf131226e45ae897b14d62a4c52d8a81141651a428c92bd1e7a336c59c877f10aa0dfc805899a843b1bec10b818d0346259c2a98805137e24c44db8bf5047626244dc897b199208722a9c22f034600cc0c685530c4217745b78f1b283e16fc08280ff0e7205f433b87cb0f8212fc42a90ef00620d440e493948aa706340d18033045e0b8c4b3821719921bec1fa8cfd0bea249c39a8805137226fc4db8989157e2fd46f88a851406298c0f292bd0dc2154c4d5855905b60b7471349278df61ce440289b9137e26dc4e0897b13122fd445a8a8f124e2a1267ec3f5031a068c019822f05c6259c10b8cc90df633f439a88051be226e44df89b7150a280c5318989157e4af40f28cdb0dc21dfc2a9885513560dfc16d82dd0642389e0508fbc9be31bec40289b9138225ec45a814515460ccc7134cfd8df61ce440289b9138225ec45a8a8b151f051498f92330bc63c121fac21715310b16524880513723ee44bd8a5b23ae29aca3483ed0a321dac9fd802884772a1c5478a7d14ae291453382c5083a0fb48e6864b1fad08be37d822f0e6a06340d18967047508be37d818d0346259c10b8cc91be22a620d1c033066a085c664818d0df6217411785f50c6233f417781a3100a26e44df89b71382270c4bd898917ea341c43e83f50e6a2a645498a8b14b62a04535946914163a1428c8ecb257a2ce479e88692842266a79ec76b12bd0fd637d8805136e2fd44df8989137225ec664821d28a1068e171818d107a211431886370c6a1f2404887d110ba1fcc0d183d9007a373c98f84d30e6a3cf4877824b07e9373e2dc92fe99fb063411786310bea085c37d8cfd1b9e1cd411d4dcf99921bec6e78a98924f29045318beb083a324c6c68783124d373e4db8bf5157e26fc4c48a931492288453593d11ec2107481a8c930a4a1e0c6c5caed0dc11efe00584a6845f06343df885d0066085c664822f1b16373c67e8f8b15322a2c0c6885d1382341c4df898910f226e44bd87350df62a4c52d8a8114d651a450592bd03ca1b8483f841f2486416416d90c51f7a222c3018e849f172ba43fe8da1074200f4216920d00123dfe57191972795373e17187350f7e1f24048885d19fa2a8c4e08333116a26c46e78e279efe152c4d7830f038648ca6e7cae90ffa02b42314d8b831a085c01987bf045e1cd437d823b15d21ff46d0932f085a321c906423b901a26dc55f89bf131226e45458a93144229ac50582d1137908be0c680330f7e1f2404887d310ba085c66486fb0e72362c11d822f19fa373c4dc89bf136e25ec4c48bf51c4e2a6410eca6b043a2a0218bc6e1062e226a713cae90ffa36842e085bf07420d4401e8493239508be0c6822f263d08ee6c58739031a00cc3df87d3042e332437d8a991be208be5718ae90ffa36842e085bf07420d3c883823b007a1fcc2b380ad1576033c0668199033e08ba6f8ca8b1442201c4db8abf137e26244dc8a931be229226c5c73903fa06343df82171992) (q (ReplayFast.packedGroup 6 0x4d941a59345a68a3cea1a5ca3506c6146454c93830d0e27c41a5937b8b2a4dea44cc85f11314e760e68327273343b49cac239046a0b240fd538b8b2a0ca441653898fea401442d884f057228ac1d253878cee4fb42e14f3b8d2a1dbc36386c926d23cea9c1c2d318b223ac44d868715314dee195882ca6eb1fb42e085c7269e4da49b5c77b0d8d4d9642f85910a2a208c41686790ce21fb4780817b269e4d8e5888bd7050a1f8a44cc7f5200a30145808d6b0f4a2262772ca351526296c53585191dca2a8497893bd1c16274447d8bf90aae107c21082d91a293b9677282c516021e943d18a2b00793b9652d8a6b0a322a4c5408a35058a1a9c2d28a2105a64d8c55092f1277a382c4e889cf07962fe446189050bae3bcc344868b1e4a01247725363858a1fd46028b0110b21e943d18925113300f40ac8898a69b1a543b786c70d924da40e781c723e54d1634a876f0d8e1b249b481cb038247ca99bd3690d8d4c960e38b0ea6334fbc85487629cdb29445268a5d142627841c38f391cda2f2a4cbc329132d4bfe98a8856a5eb04dc0a98180a4db1fcc0cb86c8a4230cac4cb4a2b90b224943fa8b4b104a2c043d18c0502b24e042e085c70986129c34b87f305fe1b2a44cc5c10b8e130c253927514550b1616288990ff215ec5a58b269133296c5358a35058a2d2c44c8a6b15162a4c42f914714920b64415c5190cfe20aa8a3c85f0b2220b48a38f0091332a4c5458a5b146a0b145a587f510b6208c2ca889913e1322e16c8c8aa3f7104c27e8476a28f217c28a8c370ce203647df847f079e4e1a780c85f0a2a19e4338812f269e05f401c8037228e35f63f187e10ee61ed244cd00506fe0b6428c867f220920ae7808d7c858b0b1442c89250fea35ac58087a51696356472f837f180a332451a8a9314b62a2c535851905b222643f58989120235f456f942510553a3e16c8fb52849397e2bf803d02b205748fd85c686f72a8453592f11cbd0b165498a81058a3a3c1bd8a3514b62a2c55093bd242228841fd8ee19dc20cac4f852118cfe28d43fc832714161c04a1281e511fa26242e086e108264daa8dcc2d9128623e4890515b8a32382c72389ce9d1f2a4c1bd8e8f25e93e2e61c830d061e20747c5507f851600c2747cb4b0ff220a42bf925c9c9714646d1ce4b1c1535f628c867f11322b841f686ff04ca4b0c357877f237130e6029812501190dee549837b15011f36195882886f749b43fc8b4b06f620a46be926d0ff22d2c1bd88290ace465c61c9211064e43848f48da30852310c7df87cd0f8a13242f98133272642948ad81990ebe2a2c5508a0b0e023a3a1bdca3524da160c1bd932514410dee5508a8b187249b42bf858314b60bbc2e4867f149227c41f686ff05b23ddc1bd81fd176a25f447d86af163e3fec13b907e976b05cc1c3891512e227447a683bb176a195c1cd8ab906ca0d9c14d850311110dee2bf881f06f63a3a936d26d146a296c97f8aa0a4db4c6451a926d06520cac7a5526d9872465c2e48b4b10523f6499b8f4b24da006c7df847d0a161f5c2218239001a075a99bc7ef0fda465c9088b4b0b3a0c2c09985f309a2130c26490e90b8e4cfc01c8037029e42a407287630f6a1f7411082cca63328d42e493189afb28d452d8f4b065635f45505325946a296c990caa1277a4d8a982cad9149130e65a58a93260a0b146b987f91046160c51a8a8118720c9c52d8d7d1f6227cc7708a229afb0e1c4f88ee1144130e652d8aa11516282c52489f1187235f298cca5b154249b42cb92fea60b20943fc82c4a5ff29ac97893f713e149b652d8a9305b249b45468edf14964bee33f83ed1eed49b65498a8b0cfe49b2162ca35058a2a4a97aca35058b296c5458aa114d64bc433f93bd05894b4626892d0a5c7377c2f992d189921f8a95ec70714054ae64988454a557286c5098a19142a46945085275801634ec2e34bbb97763b527bbcf770a6549be7808beaa4bb1fe42e085bf220e4daa926c2b503f5485651a8a5b1542483e54089f11442482e9de8ee0a3f7441c97a465f8cbe27c2320c6990c8147ae2ee85870a852f8e5f186dca3bb4fcc4d751cd850a0a1c1884f058936177c2df4b4b952600cc8e68c05154200cc39987250e6228d452491eb1e0a4774535841d15022a2c33f8b4b141547ae0198725151619fc398873323f647ac903c34b14d547ee0198725151619fc3988a35239a30143998f4b24da1fe48f4882106f540c604383290b1e40c28f8ccd9064144f663a809d227a256a8f7c9fd142a0b4c6694d7d87da47ba60ac193001d2ff620e8bfc9697305466b91e286f71fe47038d7d220e171c2df8129232e377c1bd81d3169647ca8f4d1e90ad535f63fc8e071fb24bd49b589a121d217049f9849b232e17cc09a8d7ca3bb2ebc8ee9262a39b00cc8e687330df650da8f7c013072e08328f6c00b01593c162ee8b6f0b0e4f1c7828546a3d71fe42bd8bb123d3159c8eed10721d1475e27790e8a39b00cc39987250e6221644b391c9952629ac664834b946a29241a58a0aa26b0b6451a494d929a32ba6b3cd6710a943a62df92070b8d439e1c08ee091b7236c1234d3b89e6129a515c00d0d2e34ea4eeca2b145201944ee507f83ce342a82ec0390016127408485c69f170a2c09380309eff104c4d04e598972519a6fcca190cfe) (ReplayFast.packedGroup 6 0xbac9c28d6505a234744f854af853a097a9e1c80307ea4eec9e194ad93a233ae55092f119d552ae4408887002e06cc10754a98e4a3cfa9e1ca212786296c5fc88fb0a322a8497885570842107ca4154a7807a529631b94a18746214aa4dc2d118b105be0b7865082d305cc7968168a9070b441c68d14a8ff252445988ef1ddd51f61d1947c933326641758107206d51f6082853f006e18dca3490568f9b165c39b87cca8d3128c1d549998f5e09644cc86a109461d928c7ca212786463aa33c4a10f32380c584800ea8bf0bac6f1829d232201728c7ca8b152619fc8c78aa0a88b20dc419837f0efe38ba6dcc7311b71505e16888c2a787200c1fa93bb8fea1d6442c8d6b244a21643ac932d12494e66250947f0475463e5358a9314b64bc41c682d1231d4e1601b81050b82171c2618dfd232e17cc1ae813323764d34253800d04bd4d36251825b001d483e2c8872b105937e604f8aae953728d454d8df91526483c34382c50c3e1c94725934d1531483e162861f10be1c949c58e4b003e4e749034e4b90be164428a882d21c243d26fcca93153629aca348a5b058a18842fa85191c96217c90782d92716250c39988f927092a6e16286210c3e188c2fa8a1b142600f49cc867f0d0e37e454d8a1ca7330b143108a23142a17d47258a12a4cb07349cc43f587ea2a72849c173191631fc8494f3f8d2a3cfa8adc98523c50fd65498a3507ea456c16285f5277629ac3f387e525ce2a847058bfb24ca27429ddc687058a17d431a863727761a1c33e94692786517c53353c390b21fd43928c070fca19f401e9445197a27b29ddc67d1bf2517c50e43f5952628d41fa8a5aa68b227c03843f5858a17d41fa8a6aa2b72a74736d4171cda4d148ad4a9ba8ce2a6a9a2ca930bea188452d82ef0cfe1a1ca3e8a9b95364f0c39293452776299ca418a44a7874f0c5318a41290720dca24cb3728912a6e5468a9b0e4a4d12a3ec61f0c461a1ca3494750ede2a62a3acc2b007951a633f8a8aa8cf1dbc615515ba2b628d2a1ac32d105930ce2c88c32a2b7505c73686210bea456c52d4c2b90be1cc428a8c2aa6830b24a1a4e6da82e4d045498e6d14694c86854875e9cdb519c343867f0fca0bbc7368f4b0e664c846b28a8b268a2a62736ca27149a294452e8f4b1cda0e1c6b28bfd1471519ea3386370c6a17d451a88590fea19fca34803d0f4a51441558a8b0e4a3b4ca35c7e11b0b36143ed546994d627c41b18954a8cf18dc31a867f0cfa4c2c529945f807a51163fa944528a14d069a08a92a8af32d44f9545190b21e944284d658b2e006c39b8e310c8a057c0aa8d649b3b0cac6ce4e4f99ee0bdc0d88e4ea6834d0451a544b8d2a51163b79322a683505c52d85f52682456e535915b15414c869908a80a683505c52d82d30bea5114a1b9340a3df28ec1b191eea68329ac9a08a48a88b216431b86350fea0b4c54089f1007a0d8c5dc87a519e950de39885971ab150d639987da9be7164c28a8df2a85f1dbc42e879710aa1f643ae89bd0a2a4da21c2c3851e4950b628a85932605508603785d70a69506e0378534a82f0b1454e50978e02425a467c703119d210e24e8842a7cb006c9f24ad785a22b5a93ec70f24f9099637f8264a7671a849d9518b8ffa462a5e4c7a726921a6c8468bc90ffa213c31d803d05621d9499184c51782478437c4efd8f4e1fd442d884f0c421a6c315885102c22f0477e803d05621d9499184c523c1426e380909a841b1bfc10646e98dd2150a8ddc1072375210e1d18842a7bb1fb49ee50538fce414a468c70111a12fee2108bfaa21f0b8c88753118d3e4c4290ec1e52439251e2eb8946a0e31c1c8384ddd85c637722a9c6350aa5078e38081e288d300bc23453d38a8250d2951c00d254548060069200a41318c490452378e3648da8acc5e522b13a9e0158ea693331ebc4cc533d8ae24f4a993d327223d4ca60b09328983b1fec60e4ab78ffe2ada95fc7ed257d47563fd91d4a38b15dc8e251a38a2a468a59ac7ff1669388e3518e22a5cf0cd497351df89ea4cf2858c03b23bd406625790189f0b1a4c7c243d187a242c286bc28f21ad502603785d7195d4ff630193f782d619429f6c38f0f1a20e2656c67f19594fae3c281e9261936c63008db0845b1dbc11653e780da3ab29e3ccc9128541de2099076a713293464589e0a41f29b451b89f31dbe0b647da8c8a9dc313bc23f4e5f8fc637d428b4ba59e6e2e946ad4dbb85ee464c475434b9b762932162cb4b06961fe45b682c499c32bbc3714c639cbe208a162cce1241e207c77090e106961fe41628b4b10b24e24631906aa75b3364731520f86960b145a587f9104615fc6708ee1064e4d3472f8a93149250dc3838a0a9dc333847708b4b06961fe44118583242a397e3fc8d23124a35ac3d28e5e9dc3216451a8a5b1502288455083fb277a3b82835c56b0d2a1dbc3f986c900b2065c0074ce1a0d6483c1a582c51696369c2c18ce1003e4d349c4ca3515424d4c55c89d111f62a4c9ce9383a84a282a48bc173122d483e1a58b4b1b4e160c52d906b1542483c51a506b86962d2c3fc906aa1db071c8764ee591a612e40144ad780da2b5a1a5c2c516963b9452d8a6b0a320d2c9c48a6b1526217c9b2938b1492007c4f8939d11330ec4505434b9dca217c5108a6b14b62a4c1628b4b1132)))) (q (q (ReplayFast.packedGroup 6 0x17d43178633273a20ca5ddc9f114422a2c524935300da0e345dd88349da32a4c52d80790e663adc76885f50c5e18cc00f939d17fd3b46540873b00f249742e48ed09e6b0ba479a4ed193e228845458a4900da0b4433f83ed02e60e3437f8ed5177e2ee44a5850306da0dbc5708e990d5d2fc65458a4915321bfc58f8bf119292e7e55080790e663adc3fc8ed10afe2e7c78991390bea18bc3198bff15021ccc9ce8011295b27444598a5b13e228840b9806d01814e764e8838d14b623ec47789f1144200f416890c3059233740ed81a7046544e62b3856b1e6210b489c4f138ff252a45f483f923b13b4654980790e663adc00f939d06a63c4c4e889cf13aa341c47d8ed115013c4e03c835319393b1e2b3856b220e3b1a1a9c7f90d2a52a43b793691ffa0d4c96985c69da3292454c8a5b071a1a1c82c89f1144205cc16890c31e263b448118aeca8af05cc4f8541997ae1b1a75bc32b1d6d4eee1948eb6a6670e3418e53058e5a4e72979cc7114254b3654c8a2115263544505519f84be0d6a89ccfa121bf171c8cf85c09b8f371c2b750c588fa0f4c8c44f75a612327a48bc38d122d3cc62b3856b07aa3b1e7d085c683b30a2c0ec4d658ace441c2df4d4b851e0df268ec97506ad33ae2e38a0181fe17ca03cca6b10060fd49dd8078926f2a849a9937680f301e452d41a38fea21646bf4079952601e450085a51502332454581a30a322a849788a9918064d4c5fd8e6113a2273c4a48bf91322390c2ab8743083e1234862893683472a2c28c8aa125e22a646018e610ed61da44e889cf13aa2fe468385571d0a068a1a2c2dd10d501e640183f51a3a02f403c87f5133221646b28c04817b0b8c351825b296e4b343cc803d020a0d74a0c90ee80f3347440183f505c644e43f694b31b22382440183f51a3a0b8c50091390fda02f4a598079249636442fa8107075a00f47ba829d06b213ac2e490d7059a1f7452d8731068901e66c885f5020e0b8c09c80791bc6058479890ef1a96017c255910d0b92296c675851917ee32bc20e894517ea502a6c8c1070eb6437c2e340bda2721fb468e880307ea0b8c0ff94b3020e02f470482590b8e126c8e540bd90060fd468e82e3140244e43f694b3020e0c9c39988290d4202f492583ad007a3dd4436947306b2172462190d7095614242fa8e110fba296c7639395254a364400f805f088a32bc675894517ea4b8e0508eca9d8f088423d834595264c1454540bd90060fd468e82e322721fb4a598107064e1ccc41481ff007204e403c83452972166c9ca90f100be1114288846f002212ac3b8849b1d8e171c2e485f519d629741a589e1071a2e5c45780bc99d714646758bf7195e138c4a28b5d17ea25bca2b940b0f1a224c49e8505213e2a0289ccd1d1402200c1fa82e3296e4bcca568107266a479c3f9803900f252e403e913910264ccc40b949517360b349719338a2730b8ca5b93350072041c03c94b900fa017c878802f09364b3c886877f0b9233ac52a8a5314ba44e44fd4bf78a322fda9bbca9315162a8489c8a0aa5e7200c1fa8d1d296e0b8c19381ff295a041c99a803900f20d14a5c92f321e2017c098877109364b3c9bb877f0b92296c675ccaf128a2d546755335820e0eb401e8f7506b2435c99a4345820e0b8c01c807929720c2488a8de3068952e6083805d1c2a46ea03cc079014a0172a56c80307ea3474a5b800f295a146452d54b78f36096496654ad8946347440183f505c652dc01c8f2f075617d46f190ef136a13343bf89a10826155c5fc94aca96f00f41d6823b005a21b2a59ce03001d50fe4cc9373a8fa00f2999c10705c643bc182849b00ba38542e351e792ea074c1459114a1bf126c8774345820e0b8c93394730b8e0d1424d91e69b2301e4066805c9403200c1fa8d1d14021fd43ac88591ad6383c34b8699007a18dc82b4bab8ef236425a8c69505c6071ca464a0190060fd468e82e326e61c945008bab16a21a641a1810721be0a743bd81cf232e0dcc99c87c31ee9437e17193cb020e3854887830500b92d461718ef116a200340e38b11005a4e4c1ba80ff23962e6c12a83ad0072129c98e4b519de22d4463c4ef18056073c5884c79a1de00c407f910e9757280468e93730e4a200c1fa90ed175600bc5a887ed0d2e20a42cd94b3080614440e690df1c224f2c0074bab85c643bc878830d039e30e48874b518ef252da500cd1d26e61c9440183f506524d348768779140229545288a5d14ae300c4e88cd5287e1b1c36787ed039a265c5a88a39083a2eaa500caa10a32200c1fa8d1d269a1de4392832921da4dcc17194b70fda20a44cb94b9297629ec53e8ef1140228fc1c6841d0e0e31e499954bb952614641c68bfd149152e639281cd273a03548b454b78d8e50fe260943ea96b144423d54b3a1e252c63bc84031ae14dce40183f51a3a0b8c34a8725045a52a43b78ffd0d92071c0e794b110da43bc0189373075a378c007807d237552c624d943f87fa1334a1f534d86524d329e1c72d064e48829a6c2e321de43c418681cf010600c28c7c6cd01221b2268ecd1d14d51d2e122874a9a3b2a4c40183f5278634743fa877f0eb221645808d659ad6489268ec80307ea463c9e1877f14b614645108aa125e21c949a98dc30d2a52a43b7822d1ffa1b24554875d0ebe00f42048969269a) (q (ReplayFast.packedGroup 6 0xec1598eeb06be0d5c7f8823282d301e442f873326f605a41718327105a2f441d694731b0e07240df915da69e4e1a5e8c039020a17049a78665059635f20b4c07910be1ccc9bd801f02d20eb401e850d213a17849a782cb1bea0a0c1468d4b046645741ab41698e6601e442f8039020a05a40a98bd10f6a45dc98486770fb21f84144934ea613199468b5177820a1ccc42f92cd104617849a787ef05961f6c79dc2831a960d725e8c07917a230a63b9948697a301e40b4837f020a217c399937b17a21fbc654825312a92f4603c885f0e66208c5e882cb19512f4603c810510be1f8c33285c092ab0d741b0866794d6296c5108ad713e105a6082885f0e664deca3980af02c605dc7d788230cce345a047c07910be1c940b4861f0c46023c79d803d12aa30a481c82ab05622f443ed877b239530a68bb80ff18722f5c23480310a2630a45e8517785c62e6c1af90ef054e2f424aac6230e4a217c1969435104a19744aa903922df0aac3f04f3b811e01e40b486230c3e1c9442f85952716208c79d87ed007a255481c82ab0fc22f443ed865917ae03fc2e29369094e2f8e0068e7e92ab1fbc3f6895501fe2c4435c916e92ab1fbc3f68faf06be178412a85c526d239fa047c07902d2188c30f872510be4dec00f9305007a0b245e893350bc203fc4aa836120761fbc1758823011e198409b495580f205a4311861f10be1c949bd801f260a00f45f185f522ee29745368a2312aa27ca8bbc38d26b12f8e3b786951ff905a6392807910be05a45f1803b0a1a0eb4a399177270642742ef85e1269e2f5c9848df5065a09f41439459104945de286872510be4dec84e85e1269e2f5c1658df4a13b19dca1885c097c701e40b48be326ee4e0c9ba803d213a177c2f0934f1a0a4c2284ec85f15c642748bb81c7039e4e1a9cecae304aa092c9c3d3b7001d427687783750a2642729bad3830e4a217c196803d286a20943f687ef26ea03fc5eb8b110d8e1ae44b4936906ae16fc332928aa7070084392885f0b2a4e2c41187ed0fde4dd407f92c71b8a2f5c58880df0d8e1ae44b4936906ae16fc81c83ad055619ac3f0537780f21c9442f937b003e00f41648bd1266a178407f85c0a66b0b243928bd700624d040e58eeb04652f8e42f94a90ede4da4a458c4b0812144c3388595270d05a6392807910be00e401b810526ea208c5f181690f6a17843328bd70fb12f8ea548c6324ba4da4625931c926729ac52d8a9314922a649a9803d141627c428c841d0d0e0a4c3838013193e2f8c6a0898b09b618544998452a62f1a5412987770ec52b3e9b58acf0d8d4c260e791aaa5a7418c1db52cd820a345a44cca6b1526292444c89f0a4bb318c08294730a7e003a631c037007251a20b4c1050b8101e603c87f902d218c442c896718c547465498a0b03ca4c5a6d4ca2105a2288466e89f0973f1fe42bf8da882d305a416285f5173e474290fccd917fd474654990c595422ffc4e888fb1ae34e0c51a4b9f973e0bbc03c8169058a17d43fc81fd0e662d6c1a983270afe007c9328aa117fe43144e88cc912fa33545248a5b152628d49a98a8b122e35c46d186ff06ca36cc68550c594b6007c9328bff149227444be8e07272a069c6b8ca93151619fca5c4b9f80f205a490a83fb06a71ccc75b416986a61cc403c857f02d21fe44148b9f05c6438419487f31ae2431421684291b2224da8bbc2e3285203fc81d4d9185c61fcc79a800f020e3644319921f007a0174182903a9ae30ca4171857f0ff21a5432086972272003c3178633020e00f481d90ef060652c25cfc35300f215fc3fc8731105205a41968b9f126e1cc42bf87f91e6218bc3198d7122ea003c34b83f91cfd45d634c91749ae30bac08380a7007a017403b8bd7207637f435c910d12a235c281dd1d106b93f8e5498a2122ee282a798c56b0ace029c2148f13868645d40074b9f80f20d4c2bf87f90e6220a40b4832d1e263cd4798903b001e0bac08380a70fe615b402e867d0826017c5cf8a95141a288c7f18a8c973f1cec5cf503b8d42128c969879b20753cc67ec856b279252725cfca5b1526288450588d515160b440f283ef1ff623e44bd88ed19da3b0473c8e9886a72a841a9807902d22e7c3fc82e30fe619f45dd4dab8fc61f6415682cc97772a4c5058a4926a62a643838cdb17730e34984435380f205a45cf87f905c60d4c79a8e03273a18bc3199377001e00f43bf8259222a43bc3b8849b0ec12e7e5508169173e2a4c5058a490e0e4b325cfc07906a605a441cca5b151629241f688d482d32a840b48b9f00f21fe43998bbb0afe2d6c75b8c8722722a042fa862f0c661d6c174803d03da1fcc164819904660044a568bfe82d32e7c03c87f90e662eec2bf8b5b088a07f475b8f3502d22a023adc00f015a36aa0b4ca5b152627c45108a8b05a20e34a3f8bb912e227441b0836d06de1d6c2fa93ed10721e2c0b4475b8ad63cc400780ab28ee0bac3ad9335056244525ddcaa10e662e7c03c87f917760b8c1938eb724ba321c6c381c9037e31e4016808d061a0d8448bca93150227c448b8a98a4bb007c17187f31c0e380c92e54b98dfe2c7a9cec2e31c06381c3f98d91001d49760079477020e36445c68633178200f4768c2c9046d2eee5cf873300f23b4475b8a9314b6007c39980791776172454c925d0f02) (ReplayFast.packedGroup 6 0x3243fb8afd16e52fc62f9825f026a44525ecccfd1a092f460648af927092bf60828afc96e71f545e08b0d0de12bf60648af90b82171c6fe84c3094617cc007813305d640ec8dd4a9b81921c64a398afd24fe307c54d8b7185d24bb257ed47301921c643fb927f15fa1e7c3778435001e0ba45824877a5e22a0443b8a6a95fb51cc06487190fee2a6c00682e918a200f4082829d06b20d7c0ca819b0dea10ec57e81350b812bf61be8afd0652060e057818302c52bf66dc8d86953751cc06487190fee2a6c0078b1b15fa0f541d585c70f4203fc37885f30552134426487dc963716fc2e081050faa0f540074a9ba8e62a6c6ef800f01fe2dc257ed19701921c643fb86f50dde1e84775825f020a2be49b04ab1886a2ac257cc2e316092ace5298a6314f24b9450c83cb1a592a6e92e90910079241e215920090071bc40f9819b285600f23eac6f51dd61bba162c4f309de1bba064c0790192188416287f5200a216c6b5932e8f970ca458d44718b8e041c1a783430fe508a642f873326f507562778476819301e4046861d058a1fe430e857b0ad637a442f92191046209c6b291070e4a1ccc9a785c708e23b1c06486790a1a1f2c3ea911b03aa1fca0b4c2e9280a0d5c1af82872899023603c880302d201e4046859110be1cc428a882d120e08a4725938b0c3e3c02483ca870c4611060a986788453110403c808d0b221cc442f88230fde20b428a8907228e187c31190f515361cc4114803d0fc21f8c1598fc51a960d5a483c73110be4d9430f862328ea1dec5eb934f01fe30cc0968358888301e4046873110be14542208907228e188c543d03922de0eb2483c73126ca188c483444180f202342c8873110be208c41685150882241c8a3861f21ea2a1c54dd43501b230cc2ef85b921c52a1e3988229007a1e6c3f04907845a1dbca3a486d85064452333ca6b154228844f886671ab60dbc1b688f916ba3b9432f483985a23912333c38d0ccd206e6bd8ab30f870fe400744418c464972135c2eb17b1023603c8803011a05a67368a9a817b30ec6318a40811f206c543408d80f2217c047808d10720b8c05e879b05660ae41568cc906ae43bc28985df10da17d40b486fb16e505a642f826b0fc502f603c885f011e05a441c808d08820aac1588907017a2be428987cb21de472c3e181a71992296c5498aa1141607945f84af980f2023441c808f02d2217c22082b10556241c05e928b04d71d9c13549c5938a34da499c595286109ae550935317a102f6a5b80bd04d61a848779115001d241e26587db21de472c88a802b1851110601d844100f22bf4877851315f217d449986fb120e33245b9ca6b14b62a4c5508a4926a6350a499c07915fa43bc289885f271624ca57ec2e317360d5c07f810712ea50a2499cb730076110401b807910be19243f087d9054e2bf44994c63a57a2a124aac7ef0fda09646c7490784b209ac57e89072626041c4aa4afd8ee2377c20880ff2582255257cc85f10da4d3c12582c70fbe0aec86b8dbf03ed255671789a1001d02360b4808f00f2217c983808d10720b8c57c87c112aa0eb4a39886d0bbe17848778d1d235525563db80910f8200e44aa84410f6a054c05e826b13423f7c877800f292a4d3a57cc079011e05a441c9307011a2be4289850d007a43bc1718105259a0d742f0934f12ea094c682942895f30b8c42f8af915fa0eb4a398a4b10da1f7c2ef85e1269e30a614691aa95fb0b8c42f803915fa054c7ef86790bbe17849a78595104234148d581c326bd2bf608282e314962e6c14e835f0fbe0dd49a78afd26612be605e826b185243bc3ef948b059a5254007486da13a1654338408d82d2023c03c885f107202341d68039020a21b43da8c63017a103499c800f28ba4d3c877949490db0b8c943851321de0d748d9828315f1023603c885f10724e2c1718169011e51cc525886d12aa00f42868df50f3242747e2934f011a11a2436c2e309961f6c877886d0efa3f14146942896c729ac52d8a8b149228845058b6313e12f465358a5b15262a2c6b18a48907305a4047883894970b3413e828706ad255601c925d0f6905a603c885f0e664dec00f81690c3e188c01e82c912aa0c9c41682370cba0adc3f0495580f2217c399937b02d2187c311803d0592007c0478a4b06fe40e496482b126821f8426582330cba0a3441180310fde03fc4aa4a4b8592188c30f873310be292c411865d0fc21f8c7758bd104660ba47d7c28d03ad292e16487330fde2f449a084cb22ee1fbc7d7835f04b23f120b4c07910be1ccc9bd801f02d200dc1648a4b064e08dc11c92c903da0724a39915c95f74d3c9db4a4b82d20b2401b807910be1ccc9bd801f011e292c81c92c92682132c119828d15f34d3c933877c949705a41648037007601e442f873326f6007c047930910462be407f943115f6377c6a58a4b1dd6422c119828d269d292e3f084fd0cca4e741ab82bb059e076c52d8cc9266a2a545368a4b151a0fb437f92c2a66b33245358519128623e47fd4afb859200dc01d807910be1ccc9bd801f26821e6c7758bd104660b3c0d38cc914d6296c28c889b11d636a257ccafb0b824d3c86b8af895f70b24399885f26821f8c1598bd10cca2bec1ad530985921ccc3f78bd12682132c7f8917781fe00c46a590509fe3438c2e04bd1806e))) (q (q (ReplayFast.packedGroup 6 0x1fec6bb880320c2171c1a7916695631a74558803c982b16fc2e08ae301fe0d1c1a892dd007a003c2778493251e00c460a926a9aef200c3fd86350c6e361c6bb92330b6e477c01e89278742249c00751df8f3a1a749949227170e092c16387c90576024437683da9aef1fec31b86351b0e18844018d77007a08ac6bc800f0f920bac083910d012240ec253931f15f935de31088030e3a1c443fd822b26522e1c3e48091263e1a743f9854b059e017c8ef48038ff6200c9338f531aee18d431b8bd126aa1e743ea8de52212003c08391f4a4cf1a4c917c3ff22ea50ec3f94d779a5a4efc7a98ca10755200e3fd88031a5a1e7442b83a3007a32846bb85bf15c633f26bbc03d24664bf4436c00f020e171c27384ef0bda07d416587dd051e21b2650c7fb0d3a328267ec7fb058a1a7c55d48038ff608ac31a86370c42200c8e5879d1aee00f44228cfd240d489628b87dca40f4c7c2a5854300be168403d800f0d3a1fcc86882cf23bf2a7454591df24031c2438589f8a3bf20344dc88ed1442196c17c4cfda466178c2dc824b058e145c67e835aa397188431b86350ff608ac349936b0d961f546f881d1244e2c2c8e4c1f1253508ae930822aa37710ac23b5195a1d2129c86f802d23292f1e31a86371cd908ae11587f52376216438c879d178e35628b0c1f10bd92f1e5e3884f10a218dc1d282b522c22dca8ddc22b0fea21646b5879d294a35da8d9c171076d35de6bb803ca3570b8c7a8837304fe0d728d4c17313d1467e42b815921be171c1ea8de4a2ef1ec497f516f8d3a10ea724c7f510b239228b0c5ed0d3a477a8aec79d1601415e00582eb020e415c0588ae30a7a01720c1c3a3020a060a8a3cba521f9405e2a192951b9e51ca115c85904553fa631a87ad094211cc2e386a1273d2e960bf812b245d268634a91e492cf01ec2a4484d946a2a044f88a21174a29aa35dcf530d761d821ebc9a11b2e003a115c84d0fea35ac9308797180a18dc310822b0e660f5ca35422b8fea213460286371ad6516c4268c050c42498411587f50f2e21444b38d6b228e0ac415594810ee648cc35d85430a96017c2c7905d213a3f7e33f90168d773d4c35d8764909b1fd46b58fdf0fea529c4b3884d0b1e35643928cc90fea3fa4930901692cf259c74b484d9fbe1fd4a53884c94573bac3f483b0909b3f7c3fa91471456068c8b0861b874a21340ac85c70c36437a515cfdf228e1fd48ae8725104a0cb45159161a44a214a515c3a5109a28aa8aed2612391451e3fa8b0110a218dc1d24fdf9fbe1fd49308d790f4a51449a482ab28d61c9439991c8a13b29e44f48a2d2126298a82ec9eb14f629948498a2ea02f481c5495005a86628ba7efc5dd23d618849ab4f01a81e152a5e3c635178d3bae20e81e5013a405c8f14ee598760b142e3499385ce2c123d5c7ab132539b621d87d4867b1fdc19e4e45961e39fc0e8802f0811389616283d50fa937ee3d587649b7f171c2df812920b936e606487f7150e36e442c94a4985304141d18637006e2a6c17185c11852465c8cf4db9950e03243fb88590eb252226c3c00d007a10ec3d98e249ac70ca44d448038d3e0ba401e932f0f66200a6a1c7b3001e10ac6f24d2d87424752650c7b1086a1bba543c0c90b862c6c34e869f0d362a1c0828161194133f686b87dc950f2a1c064871916361a6c34f869d0fe2170c3fb927f020e341401d87a11c1240ec68e8d2d0bda2f0467e4d2d8aca157c02e83051051347657e8dfd23512a1e06487f70b861c64333885f0c3e2a1c68e803d04d60a9c6204d1d819249fc58d4d05875a2a6a67ec2af04d5328601b800f05d62a6a5e8cc5100792c6e2e180c90fee1c6461d8b1b001a0ba4628803d0c4604140b08de30a7e032457c8dfd15fa328258dc0c90fee170c38c85f515f22c6c3ca86f103b62a8467e8bfe9637032457c85c317a200dc31181051636003c68283d51e5e465c6fe825f1fe5341606485c30fee1c6457c85f50dde1bd43bf81db154220cc67ec9d111f6318e8b28a2097a31fdc38c8c3b16e62f44007803d205609aa5e8c7f70e3230ec005803d17a21e84499885f0cce1f8261dc4f509f21bba5e8c64525221f5258dc15f02c2517a54dd4af06bd24ce15682a90de1199e32e86631045170e06485c30d361a7c34e86671566003a333c0390076003c1d694728b872a6c06487f70cce1c6442f879f0a1a0b143f087d905124d3c33b86711266170a57dca631ab627a2333ca9b01921fdc38c8c3b0cce0034628803d020a437a333ca9b01921fdc38c8c3b1566003c57d8b1b17a20eac1ea866697a3217c38c87f7058e318c620466781921fdc38c8a9b18762acc5e88af90c92169437786f50f421fcc8b082290ccd318e332882298771e545f8d48717b3094c3b9875e97a34a446f4466795420e343334a9b81922a6c34f869b24fe041c5718ab30b8e465c01d849317e12ace0838bd915c52a6e064871915361fdc5598c5125ee03243fb871915660ba454d8bd116e530a66fe85c095fb00b46fd4ab381921c643fb8ab30f3e0b1437785c7086a4e7a559ca9b01921fdc38c8b7302ba041457e837f15f22f449c085c70b820b3c17585c9001e0f5437792010dea2de43bf8a5b18522a8441a8a6b1566274428c93ff118530a638c87f7187e1b1c10987b910492bf606487192732) (ReplayFast.packedGroup 6 0xe427385470b4239ac70287ed0fde3bc41318031059a03f43ee86c5279939ae06a84730b8203a461e4e05a62a4f6a6b2d33b144130f65108a3507023cac99d4c1584564c7c47380d582ae08ac01984730b8216fc07f80d51ea64d74a238bd701af1a640e286c881ab11cc2df86ed0b82041496e80ff15c6055c115803301aa0bf456740d584564c7c23985bf0dda170408280ff15c6055c019944301ae0dfc1a7803d0926139c55d803116060b2c0de87e1107e03520ecc6fd0e06290206ac54b0a861fcc794819f01aa08ca06bc22b08e616fc2e0810501fe2b8c0ab803310ae1fb43f7854b0a863ca406b80d5007a124c2738abb0062093c436835703b24baa376c15708e616fc88385c10dda211e3fe8d650ade15dc7d046ed82ae08ac01984730b7e00ec4a880370b824c7c11387a500760e8407f939d10ae1fbc1ab8d4b06fa2bf4163922488e708ac54e862108e648cc13385c90c6217d491382930dda2022239c22b153a055c1158033108e18c43108473187a4f4c95b83ff080e18dc31a8c150079085e3708783042d305631086350a2e18c42fa8e0517ae1b1407e800f182a049c1728310982b0a4c60a4e058f4a1f643ee883d058e00c407e834324da003a60aca93150229ac5248a99146a288420e87030d0e20244dc89bf136e270c4c48f5f10fa30543704c3d8a96150c9ea85a1010a01ec1a18ace95eb325c57a9234982b1e0c61e484784562a740ab822b006630542398847107a1fbc3f686210c6a39f43ec8bd701fe2f1c7804c15982a3abc886847307fe3c4a60ac157045600cc310863108e645d42a585430b42021403d8bd71f2a1b1a5e3c0ff026240ec91344738c62055c2fa847290db0b2c11c828d0fb91b9e174803d04aa4cbc1ab4473952629ac5248a9915161bf464b841d1b1a26dc7af8d8917ea1e0c8084263864a48820abc7fb04c618c40ab92a908e64c9c43686e70e222f8429d906a90db098c0ab8bc90d36154c42e8631255211cc993837f0f4e1fec11593bf10da179491985e31bbe145c3af8ecf264609f4007803d0fba34a40a986fb0e3a0cbc8e28a9d100a2da64e1887d13e22c2e5408a351e6e2882436ca0f25511b9e954869b0ff62af42e08a0f02b21afc5b944738f4e1a6c3188d2d08e63ee20abc2630c621fec0ab86930f3a1c441178c1f1c4a2dca0abc2630c621e741178157006e389438e8c1482af098c318886d0f3a08bc585937d0bc648cc0ab822b1c0a00f45e08517178e1b9c155869d24fe1f7486f8053051a0a3c81f8cf3281a2da2702c6310ff645da373c5e3178e1a7437384a724112f1e1178bc10bca18c43fd86f9086e437c6a4904c961721b4131879d045e18c42df8f53141d21b6131879d045e0dfc11586310ff634b4574803d087215bc2b380950aee351c7d09203015a17049b880090bc621b48d586fb153a20344db8abf18e22882401ca8b14423fd450547d18206437a0abc6310ff64f145b7933d02ae10e421b8b0b232a4cbc117426384c61f442ee862116de2af488f92a902b210ec5e090a68fa3098c3d3869b0fa21fec40192a9109e4c9c2a9843b214e1bbc5e082b50e3a1f240ac875f26e209440fa480384c61e9c34d87d10ff608ac31a8637244e26cc86887d310062f1a3e9c7a70d361f4c251843b214e2f04157908d0f921d7a3e9c69b1bf63814158908c84c71e743e982630fa238943fd885722ee39ac34e8b7296d32a743748b689cd71fec42b83a522ee0ad421d85ec9c4b1fec01c919e954f49fc553800e8fa71c443e94cf1991629aa35fc6bf01211f4e13187d10ff608ac3ce90610e3a213c3e48091141e172491982670fa60e9460ac7fb0072056486f85c7001a1a741ea90288fa71fec3ce884f10ba41841bf86fb0fa62a7440289b9136e2afc5358a99151628d434082d90aa20c72131c2630e223052131c22b0c4218dc31a85f504c600f41498d7719e2172491982670fa61bb44048a4715121c345044cf18c6e18d43ce8263007a08ac3108d770ff6361c3e88803087617b41549207081642dc26387dc90070084005869d1c4a37949ea85c5079e151408492c7263e0cbc2d0812301b9098e11586210c6a18dc2fa86fb04c617249198267007a1f4e1498cf10ddb27046838a49150229ac328864f27fa05c42818e6a8dd323b49958a8a84c718d431b803d04c61ba485b80908dd31fec31a86371b0e098c007822b0c421f4440186e884c708ac31b87d100161bb41318a9c8ddb024495b8fc50211098e37d822b0c4220144db8abf0d3a002c38e879d0ff618d431b8d870fa24c7c13188511c020ad437c83d527aa17142a281090b42048c8d642638d3a1e7431b87fb0fa6211413186f92342076c864426380160f5437685c50576042401582629aef1fec3d981f10de245bc2f64c158ff618d431b8d870d26472c1ff8bc6900744442a547d18fa21a6c3d38999244e11cc99692a88fa31fec11588030df61e74388871d1aee34b4830884f06fe0e8c42e87c90122305491985e304ce2ac48ef867d0d3e1f442dd84a7001e13549359041153949ae04091aaa08320144db8abf137225ec5408a6b14922a2c5108a0b2186196c3599041206a07841f58888a3eb2a2c510865b16511f4637387d12761477e3ce87fb1aee200c83083a31a5a1c7401e91df09de1be498881f4a3bf)) (q (ReplayFast.packedGroup 6 0x2704795c8b51e213c7e0df83329e270a3c1468cf28ddb1bb450c445b8c6e18d43fd87a727f2489c007845b145d33c66788a349e03435c9144bcf95162f3c5494e6b834e3d4229ec53d26e5386e2c689669c0b29ac4f8914f144137c601c84a12331285e198823093bb1cbc92f487590ea276e53f8a3314d2424c4f74875900a270445a89dd10ea285c4ed80651429371e00d81f49b871fec9ed9381074936fe38a869326d5363627783d521bd359ea49847299f3071c86e4c8f87424142646d39d2091313e06a85730b1a002482b4c158746041414e4beb8d26459a5c5c809138222d44dc88ed0e5e08c411b81a700220be450a8c8d13b52dbe87786e695f716e49199427124d28be3fd927f189d283e93f87c693770f5470844b3897212cc32749a395321a0454548478c9e2a023e3c42b07b51e4633e916719911bb6a278afa8a8b01ec2c68544844b1c8c11841578d921f7415390a881ab08ac54e822501aa055c2ee8b6f157a447c2df849b0f2e217407c884f0fda10643e3876f171510665ec946082af089406a815704561e5c01984190f221bb434a876f045a3cfc7788dc320ce2e2c9b84791807203e42f292330bc6377c76785170fba09f41438285159633cc00746ed88321bb406a8797044a1f1c2f292331bbe211c767803b094236fc00787611c360204854935088331bb40ab822b006603543cb8225134610641179327137610f43c8815d169126ee3cb8abd0942179491992091bbe13a426e479181aa08943cb822f0f2200f207cd11f0b7e170424d80f91bbe4f7a4d1c6950ede08b473e86c90ebe1f7485482c912d1211e3768157045600cc06a82250f8e17949198ddf007a03543cb82250f22215c3f693e28f8f447c9df82268f234c9c15593bf141e17942f18ddf2449106611580d50dda055c0198797152629245358703083a20144df8989083200dc3c886950ede4c84364479182ae2a4c5248703045600cc5458bcd0f8e00e406a822502ae2a4c3cb879103ca282a3e3c6ed01aa08943cb815901f2215c6ef92b30fda1d742dd88e68f23171c9b88f1f0ee60b2c3ee4419845603540ab8a9314921c0c40289c11a0e26dc55f89bf131224c44dc88ed0dda28d454080330f2e106454586950ede08b473e86c90ebe00f493989688833292420e87030e7620bc1328bcd03b60a8c20c803d09aa2af43c885c913464ff401a441994921c0c5108c65034e196c16482330022323c20c8a8e8ddb035411286c38f2e518429e8bd90fda4cbc42b453d8f5a12845848fe888e73d3c2e0422584562a7423983dd02ae18c42fa8a9314920894535447381aa18d4310879702ae08ac019853d0c6218dc98f847311cd14f62f292330bc616dc6ef851709bb1d8413e87dc89b7286c43a8a2e88e7266401e42258e0620144db8bf5137e2624498841d1b1a324c62f844f1ebe013405087e509ba362a06ac47302ae03542ee85bf220e08943fe933c844b08ac54e847301aa17742df815709b62d2c29e885d044a144c2868951094e27dc6b383d900621dfc77886ed101114f626d847301aa17742df8b6f10ba089428689511ace1e947b086750b123d3a26dc47309b60352295c38b15d9136e5b781050bba16fc42e82250a26143425392dd075f0e84361422590ba2dbc2ee93030cee1624a1840d58456035454e4217874a4f6a06ac21702ae1ff423983af23d215dc06a923304ce17243fe8a931502292454c8a3513e21a1c381880d02e626ec4df89c11386262445a8d0710fa195c26d8503089a1b743bf8785045e0dfc1db83bb06ce21a4471822515591136209844d1b8d0ebe10b83af05c6413406a85e321de1ff4919847302ae08ac019852b22124a74763853d1ea20c340e483328a573f5c8ba8dd5001e1a5c1ff936a875f11cc06a923302ae085c1158a9314922a645108703101626e44df89b711da21e44c48abf0f8e14ac0d38a8b19ee072c5818a0b075e3f9a295ca211492055c5498703101626dc55f89bf131226e4476897b0d0e153c133852d0b4a0b443e381a705f241e4652923f1286011c29547c782ae2a4c5248703144208ac01987fd0f8e0dfc58190c318e20b2c0ed8095225e50323e3c15715261a1c3fe822b045e214c3bf87c70dba4c3466d841303b6282c2b78567281a033c11842fd8596072411c421782ae0bf45498a4915321a1c3818a6b083a28d45408805137226fc4c4821717d50bf606a85e32466179411582fd0a76150442382e321de11a48d58f51061a0e8c96381c902fe0084980484781aa0bf4115923308e6055c0198c1506fe211c4048fd707fe26dc06b8abf19f137560838ab324ea171c27387dd04fa0a1c88a4cf994d628840078d5b18e20bac08389f1012a460260ac157045600cc2399473108e3f5c1ff80d7001d0bf611580d50bc648cc2f2847302ae00cc17e90ef182a3f5c6f886ce982b0b8c4048cc9137e26245498a6b14922a2c20e91e31b12282c0ed82cb27b207241198325003d0bf60ab822b006611cc4238fd726d61b3c34b86b904fe445417e48479012211c37649a5934a1e42423ccc9136e2afc4dc8a9314d6292454c8a2115161e0c81a841d05a237546c446ed937e26245498a6b14922a640ec8cf881ab11cc0ab85bf0b82441c42380d502ae08ac01986ed08e617042df8c1527a63d4c9d789510982) (ReplayFast.packedGroup 6 0x15c02d8183275e1e943d183aa8307035402b84010456016c37381830bca48cc2a0884b07b21a943c8835b04560cc406a8401109648cc1fb84050dce51cc66188570b761fbc3fd8249007a142c00784fb049e11744368a0884930cc400788e7049228221ecc0d504960e8401e86c1258e02cc1758f3b1ba9092ea39822f0165060e02d80d500ae10141ee822b0dce16fc2e08ae312a213bc67e850b0d82060c794824b06b70dfc54e93a31011092ea23935d049e0ba406a8357051e0a1c1ad41838b1a11fc00d88d480af015c0c181d5845605a602d85b880af05a491985e504560354373805717ae035c9b58e1b1f29015e06a858d0306015c02d822b0dce07543ce87a308ea11f400d84810f8a092c30d8852849708ac0c1805b0ffa092a0eac0d50306015c02d822b0dce075401c8e2508ea11f41ec8159124f36342e343d98456060c02d822f0497110c1ea85c701d221d20eac0d50b1a00f40ea8e1b2331060e02d8183045603543738fd71ace1b3c5e992330bc6071434b8dd5001d060e02b805b04560354373824b02d217943c8892707b21e8c0c1803c87b308ac06a86e700b605a4493824b0bc6015c42583d8924f0354627892687b30cc491985e50dce00f42858a0f07b24a52507c01d08f610bc213800f05d2093c504ca9d1fd20d8471d43d98a160b2c43687dd08ca352c14184fb0b764b74942800e8497015c02d822b01aa1b9c2c6824b0bc6249c1ec81050746212c2e390e310a636343e28476924f2acc08381d50b8d0f6602d80d504561b9c02b858d049617941ec484b820a0e8c871885687b316340bf803d0a16120423b801b082610bc1ec86c1065e017c05980e087b3332454e8a8b248e2884549865b1646282a125c5bf0b82041401e81d58a16075202bc22b00b6035401d803702d2179412583d90016015c86f933f0d4a16e62dc879181aa1ff42b991388d4b05fc2c6884a87b3092c0b485e30bca00dc01d805b045603543739199094e0f64567822b01aa1b9c3d2803b02d2178c01b805b0496466425385e502123634176847508fa02b45a485b9953a20244db8abf19e227c223ec58d1f2d11d657d8a9c85db1fec6f2424b82d248cc16385e500b61e9411580d50dce34b41d0824b10ae0aec3f687ef03b64dac647836121ae1ae43ee82ed0662405c23a82391fd22a72176c58d153a3fa400d847d1516104c824416980b6359c06a405b845603540b486350c6e00f417687a51d5e016c35285c90bea16e450746a588024adc886943d01fa00c41638f131c5916e60b4805b01020b9c11580d50c6a18dc01e87a50bea1b9ca3d85c924660b1c78085b880b708ac02d85c90bea283c02d85e51f9e05a400486350c6e00f4005892724660b1c17685410a76172406a84050f4a17d411586e70f221a9442580590fe620f45e387e08f231e4454e495d83e2211e00d82328f230b1c40489b9108e1ba427e81f100361f7414682328dcf1c6c019446d943e28cc5448a9112ba282202dc6350c6e05a401e80d505da100495b80fd00620b1c02d86e70456101475787a5287a1e44233846d1c5a1f843b38283108a20f415d8ca303e2200c54e45b9978e1f72176c1690c62035417682e71b2e020455185b90a8b385402e42ed82d20bb42e485f501aa08ac70d8a0e85db18d40b48637007a1b9c115863101aa05a42a2854b00be0bb2373c00b020e443417583a106b22bf425341698c6e18d401e80d50dce10041fb81690c6e18d431885f504561e9400782e516de4f4c6e785c90bca48cc1638f0101221f747e78e0108d642cc5074dcf8c6a18dc06a840107ee003c5b793d305ca08ac95b947b215a4f3478f830c987b1e7438d85ec8dcf05a406a8aa3045617d437385c9141d2f1e27e88471717202454e48479382341c4234a0f953a27c45de8a808dcf05a42a580d5154618c411581f285db3cdc4ed41f380be3ee20b4c6370c6a00f406a81f307ee10141158631001e05a42f292330b7215043738fcf05da0cc447386e911f226e44048a33208229a2473c2c70e6a07b40de82308dcf0e84a13416983e64adc07480d507ee003c11581690dce21d661e8a9c8dcf4adc79487a501aa18dc31a86e701fe352c1be82c706b738b42a3416983e64adc06a83f7001e3abc2c6816928790bb62c68e0104ab0384859801b065d05a606a858d0f4a18dc31a863104560e8437380ff04aa352c1be8fcf02d2024416381ed0fba0cbc23590fc83e718dc31a803d0c6a03540f98727068647945e986cb17564dac2c68bd72466152c79490c10b8a129c00681d12466152c11582ed11ce2a72176c2c91e52017c115863101aa0e845e3835b06620b3c1578b8b153907ce06a88750b6e07cc11580330c6248cc31a8a0f153a07cc16387a515f60bb41988e0503b640441bf884c95f7491c40686e91371212e9f2832f01c10bb62c68a8b1dae006c23e84131c224464824800d03b60bb411987f318ee212c15d41f3a4fe07ca507c87524660b1c2db87a501aa08ac1d0824b1b9e2bec15d87f1141e0f6c0ed841315162a74824cd891525410664589eea0531e941648237202211d44228d749c0b20244db8abf1c0940461188c7705753fa692391f483e71f1c61781f3001d21d63188fe889b7136c43a86fd21393fa62a5805f01aa150c2c68fe784563ee654e8f379012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43f40bf8123025600b409792770b8a1efc70041ad946628c45168a25233a1a04659419194b2289c5298a131ca227ea055c3a1065e2d8c010859921fa05fc091812b025a49dc055835883031c746bb414f870235843f584131202305c2f640f98a4a1fa42958d1481ab06bc65240ab80b23802052c0ab1f7a2ab411e80a4815710845ae8947206a027c7de8aad032206b4052cea910d24034327407f8e46458203dc4130bd9016e1e9840c80af035402b862110ba3c6a02bc0f92466015c3cb85e51bbe3b3ca47807f00b60354744807b014a053c00793df05ce020402e815d10ae1fb4140875f215233ca052c05700fe14f203dc0f92466015c3cb85e51bbe3b3ca47807f00b608ac06a86e71d121b0c0a7800f27be060403d87fd0ae602ac2b5407b814a215c1bf8153233621342c6807b04a902963f687ef0ebe07ec854827d014a0cc41188ed6814b02948c041818f2e1fec954869b1aae054c8cd8c2f0ebe07d4854827d0fba118411c833100f6093a0a7c05704560354373807f01f21e5c91985e51bbe00f428584a109b903f63fd869b186903e602b8abd00fe016c3cb80f9007901fe02d822b01aa1b9c02b8e890f2e00dc4cc810900fe17949198ddf02fe0924a478ea7058e1b6c3f687f10b761f74007885706fe053c07e808100ba07cc058414f8ae634ac2b58457278103f607e9181012a2e2c8d08c8281fb2a74058880900ba270402f8f2a80ff016c02b8797133200dc06a8e890456447c2e0933f00fe51ec1138547030203f4093800f1c0e0b942ce8f1f062101fe02b8999006e016c2e0933f01aa053c03f85730a8d053e1158a9c80ff035403f822b00b6170402b911f0f2e1b9c0848999080a0f7401b933f1d12053c2a38809030226e44db80fd12f62afc00786ed0db61d9c91a8a92821300dc01d87fb25521a6c5b9407f80ae266401b822700b718dc31a803d00ae01fc02b899900b608ac06a86e71d121e5c0848261011227dc2a3846708b21f846ba82a9214e3b5a084c05b01aa51ec115863100ae1b9c7448797107a381c08483f7001e0b9c0408547030203f42a241819bbe00c41638e2c8213381c4cc863101aa152c6cb83d727aa350c4dd405b80ae489c02d807fa46616dc753405b81aa08ac37380571d121e5c084826122b2015c3cb80d51d1208ac373810904c2016c1bb807f07ee101431b86350c620604198821708b6003c36d86a304ae1d9c3b285bd026e017c84e905d0cfe0a446ba82c903da11ac11b4291900611b2130cddf00620b1c3ed42499bbe501a0b4c7cf054e1d7a084c84500b60ddc06a807f07ee101431b86350c62015c3cb822b0212053c0c0816914fe28cc5348249042e003c22d86db04ae4bbc3b3846c849303541fb814f045627bc3cb8ddf1c5a151c02f909282d318dc06a805700fe0fdc0a7818100b60ddc0848845080a18c411586e70f2e05a410b845b001e1a8c12441698c62035402b863700fe0fdc0a7805b06ee10141ee8e890f2e377c0188e2d049a4f8c2a382910cfa1a6c02f81a7213a417437e8b4e829f49248ac9293001d042674487cf058e1b6c018800f22b2060410b407f8c6e18d402b807f246616dc753803c80ff489c03f805b0c6208ac06a86e700ae1e5c0a78109056a0aac3f087db0ece1dbc198854b0a86017c814845f214e05a2084d08d1e7e042203fd22700b618c406a80571d1208ac0a7807f1bbe00c49f1869b0d2a04262a5805f09b6276a03fc63700ae03547448109108a01fa124c33106ee20244e088b51e22017c09b85bd0eca0abc8088ed6842f03f4791407f80ae053c02d86370c6a18c411580d50dce1e5c79f854b00be4f5403f84a3001e1b6c12b8a2f25de1d9c0b4c4db08d9053ea4980d482131f3c16386db1bda00c464c800e80b7259402bc05b00ae042491985e301aa05a41fb8541275208ac2dc805b00ae042491985e301aa05a41fb8541275208ac0a7879d275e1e943d185c71ec207ce8a98ed683ab491c403414f80b6015c08492330bc603540b483f70a824ea411586e7029e142c98a88570fde3c048e687dc829f016c02b81092466178c06a816907ee15049d4822b0dce437c0ea803727023894081814f001e215c8a982e503864f74130831083ab0fdc8ca90df0a8248cc2f2817f1a9200f48598f01058e11ac3ee41698456075406a8057154605a20eac0d500ae2a8c08485e32466016c11586e705c643bc60a8c8f0f2200f43d182e321de323c01e850b03e63d4478082850fb9042602b805b0456035437385bf0b8251ec0ea8951007200ec12493d30a8e11bc1ad821727a6254401c80d50802101411587ef02120ccc2ce89b1215904264a8803b0072042407e935b037e4f32084c03102120724165800922150d6e2df89510076370a124c22b00ae0354a3d805b0b7e07544a886c108020b8c9ae944721de070c0f9831083ab015c2a5805f01aa3c54a3d8fe683070b8c9ce8c8d05924bbc24b90ee80af035402b840500b608ac0c193d304921e749d787a50f46171c8748f6108ea0754127c01b216509260c181d500ae09242f2818327a603541fb805b0456093c42b9381262a4654352424f80ae14ec2f2818327a603541fb840500b608ac37387fb08ea006c12780390a161a948eb847e849f437c8ca86a5029e42ca124c22b00b6170407488750307) (q (ReplayFast.packedGroup 6 0x23c3ce885707460cd40848a81100a26e45ae89c310fa26dc5fa8abf12f614641bf89a3151600f411e8c8109aa402c1d58d1f169e383498782771d5221c4556890d0376372c1da82f306e106ee44788cb05b60b4411381ba875700f41bf879d0ff60f741f68a490dce48dc91d842f0a1623dc34f847b1b8e27c21bbc27f04bd0d6e343937884571084115433985a2490a115c5ff1cc9089e4cd901d057e0ed210bc69f03de3fda0c8c3ed261d061e03289e08307294455a8a788213023c02b810901921ecc580410982122a720bfc00b030504260c387af02fe29ac117944b1012023c0c881870f5e05fc535822f1a4604245498a35136e2afc4dc897b0f5e08bc691810916964c9c15582b506fe1ff401d8a8b1dae0b6433f86fd063a02545a4856b087a119422f823324e6069ca3141098d3604243e49322830f20240c8808f030e1e940bf8a6b045e0aac1bf8a35056a085c4db8abf16961ff401b803b1dae0b6418e8095169215ac113843d08ca160411b8233039a0cc210bc80900ae023c01d8a351992296c54987fd006e26e44df89b713122afc54c8a8b05b21bf44a190c9063a02545a4856b0826089c21e85810dba27c43c180992481061e02b808f02fe064453587a5045e0ad41bf803b0ffa00dc10b919521be2d24074841308620a4c52d818714921c245454187946a20144dc89bf136e270c4828931157e21f45248a8b2676268c1f682d9045632cc4a184512192061c1008d0a85271a4c8b14227801607ca0c8c17f07421e941178a6a830710a4906417f953a05fc02b85a50306296c54985190a9e0a4c5408a3505b20e0440489b9136e270c5ae8905157e2fd443e8c8b1b020c7411e900b03ce027c7de81910bfe224c4468227117a221c15dc14304550a0613189f0830705fc02b803b011e26641d080a50f4a00cc42b87ed03060a0414886c712a21334675429197ae1de407f8ff0850300ec2e085bf01fe09d64a88ace8307060c135ca9304c31bf4545418393322a644cc8cc91526146440289b717ea26fc4c48b3913722d744bd83a1011e1e9401b824b28e60a4c5408a8b047a21cc55688931282095451082570b923aa42df8f3d0306282a12bc805137225ec5458c8116ba270468385191a3e32bc1f6805f1492141432b816502e205cc44389f11e7a282c1928dc084ab320437b940910d1093e40289b916ba4024443827904ea3292124cb11039600c211ec603202905fe02b854f006e00ec04787fb23aa34b43d982b5042e05fc11e814f171508f68ea82b5006e00ec34d8109185e1f4a115c365076a09a419c4227911a229440489b911da2d7401385d51d5a0f8c038818718c908961b28868842f002c34e86f903e70f548cc417f8d26496a06ac7130d261f52047c6370c6a023c01e400785b612cc003408f811e03543fa817f28a1075e34d87210f5505fe02b80c90d361fd43d786370c6a18c415a82b116e6429c3b2871f234d035602b863101aa17d4047899907ea296c5358a3515260644210841f101226dc55f8a8e81ab2a7404780d5082618c42fa81910149035634d87fb0f5e18dc31a86311aae38643e940a580ae296a047c63500ae1e9404780c90fea514442c8719056a0aac5c285ed28d6117c620408f811e18c402b80a507ea02ae40489b715262a643438840814b2a743188a6b00ae02ac04780330bea02940bf880914b626e44db89c112f62fd46838e651d9633241498a9915262a045458e850dfa320437e8421013e02845568fbd10d21dac06a417f82fe18dc31a834317563bc45b78c78814b202404780570bea296c4dc8b5d136e2fd473289c11a0e2a047658abf015611141498a9914422a4c34389470842107c0eb809f01422bc405241d7883e108416b82d51f7a218c9fe816b127a175487d41af83b2290c3848a8481572a743188a6b1012015c2fa8631011e02ac4db8bf50c6217d428c93d0815729645268a572616295451c8703083a20244df89b713122afc5fa8f5f0dc2317c649878301f1023e318808f0e221fec34980570c6a18dc3ea84130bea296c0f98b8a811f1fec02b86310bea023c05586e718a2350c0bf8a5b153a1fec3d281af03ad07ce4db8bf50cdd075e0c884131c3219f49228805108226da0d7c07f082606465358181968239920bfc7a50742041c1358b9b054e43bc28887dd21ae131488640ab80ae18d4318818101562a2c54e9201100a053e4db89a3108102ae545863114d6015c318808f0c6a06041d087fb14b618dc6c387a5029e05fc54e9201015505fe9aa805b0fa9053e02b8631011e18d41d087fb14b635e431b8d870f4a1bec3e48091153a02ae28c82e30bea20144db8bf51d96399404a84130156041c02e805f261e0fb452440aba4fe003c37c83db055e16f41af408f8ff618d431885f500ae023c3738c511a8602ac0bf81910f4a46840d78a8b03ae053c54b8a1d1ca2281a0a7c681029d075e5348a151ca227f20a7c519029d06be8d08191146628c45148a2d035b1a04921417f8ff6314416481f102fe2574198822482ff1e9463b81d705760a3442287da8157002c02b810705d6347481d408f80ae18c431b8635030202ac02b8191035a18c42fa91a1065e05fc04781af1512286474389e8835f1a040d791ef142906be28c924318fa27ba0bfc0210c62015c2cc86370c6a) (ReplayFast.packedGroup 6 0x53c54586fd192e0aec4a689b70826107c02f8abf271e34542dd82d1235628820a7c77b029e0a143ef42bb8a321bf464b9129137e26dc1f3898917ea1b84578855a81b735ac00386210f46215428684d504c2015c52d85bf0b824c0c33b849301fe0d1c0be80d1006250b406d859d04ce29245108703083a0b4440589b9137e26dc5ae88ed1262262455f8ec11ece4fac81a888884c3001c31083a3020a52947f885df0b81092e00386211a3108d66ed82b91a4502960038621045e092c02b8235153a2a4c3d29349014a29aa125c7fb0f66213a11ac22f000e18841d7422f90ba001a0ddc693254d053e3f6918e8213090c19d408f8e4e145a003c08f000e015c083d15d0191040e1ea843a819f2934513834b199a4e22003c0071539031e3bd87dc806724146b24007811e001c08181bb020600cc11680070066040c06387fd011e11c48ba849d049503363498e568067040c00387fd00661eb42508b8d20ca2c2407f810706a2003c6ef8aca818f1e8c117403382061e8c003808f0ffa04242b38b49020600e41308c87015a031c06780cd045e348c1bf8033029e0ba43f98199033e08d41878b02829f015c0078abb093a210c2e385091401042613080570206135400387fd0212023c209842d09ee13bc21984e9045e16fc2e3837f0066465c07f8107069e0d1c12585f3095613443ee82bd059a33243f9819925c220244dc89bf13862a4c4bd88ed131221f40ec814f0dc20eec80782a3150205ac5568a8b144221a4168923c84c3015c003808f1fb2040c01c810908721ec45589311049704240478057001e2b8c8cb825f279637f488a41bb98d24c541174103800e1ff40478109007a040c0dd815d28fa4c9c1258b49087a089c02b880902b217044f885c7093617cc09989c310fa0982148c1db215e0eea130c15902ba4ecc993837f219a2c2a125c103011e042400387fd007a51f402b92a90f4e1a6c1bf932702ba054c0ac8ef70ad6171c2e085a3093617cc09990cd0495095e0f78c1c8497095c8d681db1839089e0549006829f07645a94103800e023c08487fd007a08ac1178853029e1f141138b4b00ae040c9048b790ace4ebc04a80a90b46202423d89c1002222d44f880bf02e62a02081c08f000e04243fe803d0456214c117814f044e1ee45a5877f0826092c1308429232a437c2b5810308b2003c36781c11dad0986209824b04ab446c5ef86c684972a4c664826116a5053e003808f021200f40a7822b82ba05644938b48800f2a7411580070496095212ec4a10fda2b443b28df10012097212ad31520ca1fb42a9422b80ae092c2d28a6b14b60954549822b15010a0616c8cac845728d428c8809137226dc4e18b5d120a2afc5fa887d045608f416c83811b02402c18e81e903ce2ab404f88b905763ba212ac24b000e042404787fb25521e9c34d884f06fe4c9c12a86f103b628d4560880884af46845bb42558d361e9c38d871d0f9210ec3af90a7049f066c0fa424b800e023c12582550fda212412784a121761d9212ac007011e093c25085530b8e1fc40839466849f092c1d181090079092e003824b0fda1fbc12787ad1a022af486b89b51b59093e04780070212497401e424b811e001c0ddc79710ad06160c981fa800f001c54e414f8ff6410a055c69f135d001e02b814f000e02aa052ca5b146a0d6c54c400794d6053c01980a5049620244db8abf0d4e0cd404785a515022a64549824f04aa1c143818a0b149206ec1bf80070b922b8c55d8343030a0ba412b81e921860c84510809d0501095e3538809136e2fd45408703000e1c1450586870a3208f411589b916ba270c43e89c1116a2afc4c88aad04ae236449a8ea91e2214dc80c911705e6098c3a38a210daa430a003c687101226e45ae89c11a0e26dc55f89bf131214647568cbb04ae07a43c286e506420c6c20f8555013e001a12bc80913722d744e1887d201626dc5fa8519047a08ac55688a104ad06ee3d1947310ae0d0c0dd42558d0e20244db8bf50a322a0411e822b13722d744e1887d137e26244c88335011e16949f58aad11b224d412a837f052232bc98785c91d5240645718abb222e06143a482f3962609b41da4291901226e45ae89c310fa402c4db8bf50456146411e89bf13124fac55688a10d0e095e40489b9136e2fd428c924320b20b6c1688fbd25a909563d1947310ae0d0c14886c707ba347c2e48ea904ce511a127c109011e015c01e8c29020a0e8c174869906be0d642e08195026a2c42125c809136e2fd44dc8b5d138621f44df898912f62a4c6648519066a023c5408a99151608ac11e86fd19024fac556889304aa093c51082270f46092c1bf900b076a266c137876b1949092e01c893d15161bf454c824b04ae172475485c10b7e099c07f8da0844f04240478057007a30a4082800d21bd06ee148881a829f015c3fd81bb0f3a28d416c8809136e053c55f8c19052506ee53587fb011e1e7442b83a306fe015c08481bb0df600f465082f324aa0a4c40489b7157e089a179c1090f3a1fec0478857074600f437d87fb011e1e7442b837f00ae2a2c92288f70e1227c4524801b085e142c7ec847a83772a6402b8805136e2afc05287fb011e1e7442b83a306fe04240dd871124aa0a4c01e8ca1044f076c34988f7218627c451091d904c64c940fa41bb8ff6))) (q (ReplayFast.packedGroup 6 0x217c6588b6d104616441aa81f305521e743bf8825060e0bfc18189751aae161c9c581d3188e00bc8e6828d0cfa34ec3f186670cca16fc23884ab069611d451a44ab86ba0d5c0ac903888e30dfc1ab847a85531bbc2f6869f03ea44ec154828d0fb50d5621d927b00760d520f9c7190fee217c41185870b2232c45b6938b030e355c0f98c470fe212ac6dc83470a12132c3bf879f0f4211c454d8d0506fe0574007805d00be0d2c8a0894516aa20d4550434b949a29741a58a4f20ea2cdc41a4471987250c4188847121ae422c0ad8646899717b40fa82a9056a0abc26594548a131c643ce875903ea17b2255c7f70e32217c255879d160221442f6862d056a0e92255c7f70e32217c65881f3188e19f4411858716da4e2c51a8a5b08eb2a84535851908e90d1e3018347149911d623d82d90fd6230c48089d108ea076c6a985ec88f70e347d844759c724e44190447186223d441b985131b5507ce17292ec830f1c643fb869303e600340e38ebd030e03343dc882308e216442c38b0e88e31fdc0c380cd0f3a1c640f990ed0d2600340e38ebd0f7211d43bf877906520b9423d8aa108e2017c1c692f11e222e5c45744759d2e35cc587447186223d44606836113ae21f426e4187882611c442f818688e31a4c38c81f3038e1b2c17293c30fee3144006882308b22c3c74b927b08760d563cf9286830f07cc0e38ebd0ef21c6487683290d262c4417293930fee31440068859103e1ee414981db0336061c68d80891add061e9c981870112151a0c3c6930d960f743fb8b0f24aa2a84540850916363d4407b844314ee017c1aa837f106e27444ea89491166341c29c81870b6d07ce2558471086e12ac23883cf1a4a1fdc2ce86930e321b1c3dc829303ea076c42c84130b72217c0f98f5d0652382423a85c30aa614262a28a6a88eb2a842aa8a6a88e31a4c38c87f7019a11d428441f38b3a217c3fb8719095617fc2dc859b103e216400586931a4a1b1c284802117ae1de43dc8083269a0a4c0fa80371c1202cc06e816503e6110c53b8a810ca211c44b64603868e36622ffc3f90856349428445b98b3a217c42c84ab0d261c647788f8507fe00c436389c9011227dc55087b90aea163c2a58a771cb617242098bff13a227545fc8d070b6e155c2ae8521189116de4f18cdf14c1167634984ab0fee1c646588509104a0f3c61f82ff160915562aa8a4f13ca0d1c1c6913c8aab182c290855717f234da2a9ca6d1dbe27cc7d8913c8a8b27c452d93bd0a3244f229ed2e71c7114ae4998c408a131a4c62280cc89bb27c47a68a3489b700ec16640d58fee03343cf80d489571a4c24bc993001d0d561ba835488f729843fb80cd0f3a2a0c38c869308ea1bd40ed87a10efe0e340fa90ed0652279c04e91f1106911d66bf87b91f5911b642f8a80853b0a748c8835888d72ffc1c6934713a1022e5508a8113e2288451a846b1e7101462ba87f900a2151c2a484cd0816002c1e78e35015a057c2b340518aea11b42fa9263175e014494a808b079e00b4205446d88da23ac238cb5517fe2a82236c05f08da2a84510801f150227c40b982d1071a0be41dd81a7057a08cc0ed921f1ff511b6550887f122111ae4888b55122a23ec5ff8e9f26651186230920288cf15d43fc8f89175d118601c815f17be498a22fc58f12cd116e38488068837105c20d8aae82df173c0b7444394ea2a042e58a5a88430b4438490d487eb1a3c4a140659ab631fc03243e38fee1c8441243d987aa0f5e16284a687a7057c1ad43af88560fe423d43ab8fe20f6a1c1ca5b14d629d42e58c1a86e319fc652435b8c7e001c322434f8c7234aa1a3c51b0a32297a1a1c00d037e43b4612803d016610b48c4425d8bee097215dc2bf07063d62030c2d700c20be212ec9b9136e27045ae8bf51a0e32ec842864f07ba41da11ac4ed09f219e2117c72b0b16486a115c4051391039e04483290b1e48c4073413d827e1b1c01d82ad027a1f6209fc6c71bea1f8c09ec4671cf9041e34a87770d9a073c0e391f3098600c2052c6931bd5015e09f813d0639001e02b80070c42041c0038621014a08bc01d87ad04560974819422f80ae0aec52c80a5000e1884117824b152208d453483430fda0d1c5198b4b05b21e5ca1782f310aa2a24654882b007a291c1558d94868708bc0038621068602921a3d43f01490aee05280070c4208bc15d803b0f5a08ac12e884e86871e5c42742f38ee6271c3ed42bb800e1884052822f0496015c15d8b4b046a192441785a514b62a4c51a8a6b1dae1e5c28c82d9109e215440487ed264e26fc4db942f0886262455f8bf51516322c64490c90cfe1bf44f880a103d22ce46f9861927a10aee00386210f2e213c3f68bf084c3073c3644235800e18843fe8ddb046a00f40ae815917622d242e38579220d092e3fd8d54845712843d680070c422c24a4385c7291e4e7a0a7c7171f5902960528a9c81b7072c58840a5814a001c310822f01b6376c691822b007a2c3427993a51692171c2be8fa081b708bc05280070c42036c0a780390ca5053e11780db146a029402b824b000e188454c8a930d0e296c5358519007a210416c89b7128623e4645880b13e21c0c0bc8c371491036e1178a99014a015c1258a930d0e29ac52d80070c42098401e84d50a1a35ac3d1885506fe036c2e485df269e) (q (ReplayFast.packedGroup 6 0x11b2032c71906020c9c3fb80650aea2db46ac808b0aea1fdc3f9937f00aa242c94a83ff00a1022e51082d101150196180832714421fdc02f869d0d3e1a4c9f980650aea2db45988d5900a10196032846d9ab22e142b2846c80cb29ac4f887f70b0e207c540856500ca1e7467a4301860202041964301a4fe1fdc19683010fe516761688aa1071a17246018bfd13a2275429188fb1a0e3454280909e8b3715942c78a6b15421804324859b0b3a1cdc0c2c58f003636f41959147007200dc87a87d7230a061411c459d954232dc7f1459b810e15242cd8d6315260ca404383f70802003c1728fc9061e43bc0df90c48b370ca404382e72492117c7e4830f099a04d483f45658c920c1a2aac1350be10d0e2c0801b064a02a40538343001d154e7b68f4714e9151689a90c8846f51ac11b92868a7b02a40538bd1001d14ae29589330f423612297c7ff0aca057c3ea450980d614d2281c7f919d113762ba832901ce021c7f644cb8fee1a4c6228e5a892f1fa417b448993a220ea225d0f5007238c41dcc6710cf204bc0be43658ff21fdc2c8872b0a2a217c725920f0076438494384f708fd0d2e24487830e850cfe1ff854b21ae1b32083cd290c82383c00783ff020e3c1a17fc6bf23d50aee26685ee84df161c44e42378a2e00bc166420385c6002404082030a92151c85284cd005617ba101d1e719e503ce0f98e4905762a047488e491542132c11b871904060d2c0c3844b03e63d7415d8a81277615fc00f8a5b0bea181c3028a8b13e229247b689a3153228d4137833f05fe0d9451a93bd1daa14cc55c80f30fd2273c55689050483090419d436598ae251217fcf8b146a29241b082ff155a0904186805f0a7225144c78aff0906171a19fc71903e639241a5844b150205cc51a93bd059e060c24b8ab885ff28d41b2836713e205cc434850301e62efa137c9f102e628d49de8a490c0a181c3c49027155a23840798bbf0a72140c4a5894f15c222dc43e82ff03fa09bc1dc822586ce0892137c2c304e609bc35a40f3917227c40b98a35277a1694031806b01e6326c49a87e90a3a3bb412183411212341c32b850310d212341b2833e846f1c643fb8236899739240f992f10575112e15d834b1c9207cc6dc8e9115010aee1a58a5b0576061c1a587191eba392410181f315022a8453593bb0afe27c47b681730ca225c44b6894916aa14cc705851b146a36e453a42bb830e0d2c38c87f71c92080c0f9854f0576358c5408a5b15422a2c9cb8a491eda32ec4a2894b16ba2d545fa891915c225bc7058e650c9e28d4209844b1b72355c53a89a3153220cc2d6873d0d5d11d68b98952857739240f9854f05750d2e7ae8575229239240f9830685ff27c45058a811632292211bcd57086e0d2a101c1f304060c9c3fb871916b60bfc2ba84431b7228d416c81a308f63adc2bf801f05fa17244f88a8114b62a840b985d50bae125c41a8dd70efe08dc0ed8ee7063623ec23a8a990696128c58342378e3208dc8ed85ed059249fc21c90db0079125e4e889d711f621f48648da5077511d648a89d11e9a20d41b2940285ff1fdc101871916b6068c0f9818708ea163c2218db9146a2a849cb887725e2104c17f447583e6080c0d1830794d60aee4f88aa125e2125a101c1f30e320aec10180071c92216493083291d2e27c45058a8114ea292453581731a1a004c04e8f788407172415d81f30e3211d47ae8329060e27c450584cb154205cc1c692f114d62e5c04e8bcb122222bc4e883bb017e23ec1018320892f0e3441b89d111f62fe424b43c78d3a0f1a265c90f219e35bc04092ed001d11d60f982bb0b1e15d42c58474892f3724890447593e2282c5408aa125e229ac524838d02e6004c04e8b971b3d0f1e1e78c46857707cc0c180070885060e38c8183277607cc18382bb06ab110c4f88aa114ea05cc2fd8bc322650aee1838719030e060c9dd890f1b720aec1a5835513a227c45508a3517fe17d45da833d14910d5647d892f13e2282c52d8aa1151628d44d1924f05b2230c731853d20463bb404a81e1164a2ab45248f6d0a02004c386845486971fdc34d8e07092d0aee38c8db9060e060c9dd8a35057622cc47d892f060e1c643fb818703064eec4f88a0b14b62a8454581731cc602545928a491eda004c386845108aa0304209864b0a5e0bfe6ab89a31b450aee23d891513a2296c55089f114160aec26e8dd706ca2e74793418383e6061c17f8db914ee110c1a5835514c22a0c4f38a511ac62ffc0c191bd13a10d561a582ff1b72061c0f98443068e29dc1aa8a63149a278c5368d6317fe28ec75189d086ab0bfc6dc81f314ee0d2c5508c0313e2275468389d117f225240f98443030e0d1c1948d6300421564328809502ca2ccc06e434b85fe36e40f98443068e29dc1a581730ca225b45aa8cff17fe29b21a5c1f305fe36e41a38a7714c22a0c537838d196a2fe44e8906e85ff4e5c17f430783e62a0217fc1f3030e1c643fb8aa114d62a0423d8601179627445fc85570826355c4d18da314690aa676f8007068d07ce38c87f710be208c2c38b6d272e1c643fb885f1046161c65881f3001a1a74623841327162db40c38591149227c45058a5b14d62a2c7b6801318ea1c341e3845083e71c643fb885f104616446588b6d06aa07cc154869f22e10aa63fb8719030e) (ReplayFast.packedGroup 6 0x1d7a03ac0bf0182010403a42eb9fee1bd472e935517c508c643383e510d107ee39a865282b31dbc6ef876706fe1dfc3cd874f0f321e543db87b90f7a1d343cb803d02b20c2c5458a93115e28841d387d706ba07ec7d787ef05d622cc0078a0b046221fc1d5882291670b446768c0115b522be1d3846f85c60d72232caef19b50eae1958233003e119423783aa913b0b647da8e3890ff2a8454e88350dfa308a185c15302c21ee43db877f21ae4c74845837f06162a8453a8a8115162a4c2fd883b0cfe273c1d689430b730b641688a3506ea28821d6c5210a3629ac74b8a5a86172a8453a8a9d15022a2c54985fb0dfa34e20e9c2e303a60c2c34d8b0483a71fe4171803b04b240ec1ab82b91f420eb4188830d1e6a1fcc2dc81d30e7a1a842ba802f1c6e36e4252481f8ebe1d9426284a48b7300ec1718f350fe615b40e9873d0d42364401784a51c6d0eb6171903b0ff2014c7018f35001d0c2e17183ad06160c344ba835706ba056443f803c875b1fe4171889d12ea096c18887f30d42003c9f9805306b20eb401e81610b721b9a1d6c7f90072207c1d6489d8ff20d5c1ae884102b23e8401e881f8c72462c40f856a90ff1fe402981251872042c2ba862f240920e641c8bfe860b43bc1828547099a152243ac085026a151a436c58f0652021c071484b8ff210e461d926290872e7c00f484186ba0d5c0ac83ac89af4ff432780f109ae24e241ec51b18c120ae2f280c89037161c3bb85471e0e4f5a3ebc25b25090e663c6839910691f4e3448e8a8f8710144ee47bf88560fdc23b47b38d3a10dc3d6d36f0c4a1e4696b852f26dd1dde8fe92808eb71b2436381cf17211d2e04485e90a8d1d1e01e81f51cf51cf614681d28df330ec3ea46db8d3613148f086da8ddb15bc2b584310b451b9e0b08d6c8dcb2a7c4f78a73146629a4305852127e91b8e4db8b55247229aa36dc74d0ddd1b5603681b705a233744788f6e8d87165482546a58c1629d2346c69b1f1919be340867f13da3bf44f546678d363882332c6390c7610c403f803c8ca7211c50b464b85b228a2322c089006119060ed8c7a8c7f26dc5aa89b91236444a31bc85d0c4e215211dc593003608ea31ac1db052518c68378b3720e91886919947a868710a41a1461b90ce3bb41e0853684c70c9400d872f039a098c8769265187e0b9c3e14619a4665262152c833054a20da301d38b283e021ca1c91fc8bff23ec461867f1729170e98a885109f2214a2dcc56b0afe446a2cec52119fd166e2a18547099e1bca2b2c4b30a651216009845288db1fa43f2870519b620c4561445d936e2afc0f289bf13121c1436f87e7063e0c6c0a486890dc63d5c5fa8879119e027404f8fbd10c63d8c575443d8e2e1a4c37a43c9a3261c2459541158a42182c08a85570792123a1d4c5cb0a362d821aac6871d910c065d9806d182108ee28a91c684070b4c5c7419994561f941d841458a36334489940f38b221cc4616408b8a461a344a14081864e03ca028ca810aca1fe4028806501922a1c90a90e500a20194543921503060322032c3551501014602880810e323d7403283010a8d014654085650ff22e0c0288a810aca1fe44f8817315420e34510808b05a20cd43928da7065a07f42368a93028a23ec6318c7103ce07a404a8baf0bea066454c9353122e2ffc3438b7f06da0dbc4eb899110fa0eec16188e111c6235c3a5886883331c94a5489a108cd051654987f913e20e3448a89d11bfe44cc83d836114ea2a641d485b880a30144549902f065611b2028ca8b14420b445408aa1071a1b4433f80510fda1fe453585650b36440c5248a750dfe10747ba8a990b3a151c2a180851ea608ec2df8f2f0c890146028810786562f52028ca8b0cfe1b4451082d115022a841c689f10aca05cc045833500a2076c0f381e9090a170c54c8917190e41ec5bf8361252a275c4bd8107079e051443e8203001e10f41dd82e908ba0af43f98199046512161688aa1071a29d4748913316fe250c2358b151236013474d809906da0dbc45d8897111603c42e684850b61170e79a8a8b0cfe1b4451082d1071a0ea42dc836115fa48b41db891512fa23bc47d82f718e2017c04a8549258a15b4233814508ba00c4143823287530ea4319925c8b73041c1018f35007a096488a92950eb602b4233420389ea10b476340519502159404589f115420e3463188fb122a27446ff913320f60d8453a8a990e663cd402881070852003c88a947704b20ea41d641078ace15b4319862f1f4200f462a903a81032a4c54085650aea1fe44f88aa1141607940408a21065a3f8c41488fd0df61cc4392887914922a2c0098f6881032a042b285750ff20204101869517d2433c08383ff1391080e549857515422a6434387250b862eea040ca930aea1fe454589370b720b8c79a8e030406003c0408549099a35ba2e1d1e50d2e1a642028aa5001d16e6505870103ca43146b885f511fa498c4c4946c840715d43fc90ef1e6a080c0074065950215943fc8575105227c42e48aa108da019400e832d121e15240c384cd0816351467185f509fa25cc709446d8e321fdc1938a2108da15d45b680651ab21524550808b0b72499c02845b99662351404a85f508d511b61938a2105a227c4535846d0b0e207c5408565000e29d4686895b12023f745c3446d8e32)))) (q (q (ReplayFast.packedGroup 6 0x27e2552ca3519620e049d04aa38da21fd446288df089217d442a877f104a1bec399926f13f11d6651a882f05521a1c747460d90b61d643064a9f8af629aa54bc85b24b218361d589248ab3217c2c3882c81371484306809b0ab12a563fe8e330d82089c01e45f3864a17ca548c805083a26fc4db898917ea0c5c6884a8fa09a13348844a8d8dc20a8c36e4a8787224b4a4d0c8590eb224dc4d04a83805a144c2668fa6812302448f54a7fa3fa434a539c521155529be9cf938c94db2174530cd790756213a52ec2c3077529563ce8ae88c4b1894314803c94a34a245e085ec8a7b310c33843f585b60fd2053c7ff25ae159c05480a70df110e621b84390ffe14f2527d2890fb9290e30a912a946f110c56c488387562152023c0471e912196266840a8f172f743c5903c896b009c25e84b504623acc441445587da1c243f28b4f10ca06dc0dc81b11d42220444384bd096e14e422a806d002928ce168839e8c2318441c888368b872f242e14a31865640ba517c6c90eb6073c0e3881a945b381c9f44a298b0e412a511c58714331c945934a178d2e4fa2509c2d125f520a62c788288db31f9c36c831e941f216474b4a0d836223347d24a098e6a35d2503c6271a55280672c914493f7139414d889293e7017c9c649ef8c0e418c32849e785ae019c17c48cd8fca1fa466541eb919a07aa118cef50d621abc0d8823093c71a7434f93f2872715cc8f2424185b221ac4338897072609024c7c5890a8e3c1ca3748b18cfe243207cc52301f121de41788768ccf01ac45844498a9e263a1e3c70d08910d2e00683c6855b433c8ee41838d0e0d2a07ec7a701f905a615681688217188c65441018f2a199a040c08103050236003808c81f71e9c667400f81f6003a07ac0f5001d02b6080800e80ef01dc007405580aa003a02cc059001d014e029800e807f00fc007400b8016042a004c00901592786505927d149127760b2867293b7172c9fb43e98a3617441f48d1e938f02142f484050a9926ee30692e2936b47645f449b19b52296a096c12d02461f5a4d7c34714ea4e844f8901b14d526a61c68aa093431fd44cdce331333528401e4993a8ae2a02057d101015d263ea05855918be02744ef481b8bd2206a4bec12d02560c423d7c85b0fea249442887af075525ce69494b292e314645cc496787f246ea385c70b238121b679690fa89bb26fc4db845d13122afc5fa921d23c602843f287e71c7e3bfc6ec889688bf182ca24906e85cf1a1c4d5915a81cf02142f285468167021c194858f0042039c67d886d02a2117c26e80b320620b9c2038fc720fe0c3a26ec4dd0a05117e43683290b1e33ec0a8845f253a02ca4b2c2d10cfe1c0474a471f8cfe41bc88189d105b60b7447d8cd50642389c5e644358fee2cec6ce87130d263b4c2c78c07086a39c4175466d8fee3f5227cc71f1db613e4053c0a724fd1376194858321f213743368cfa924f10dc3c844cb801a10dc26546418fee1c7c2188bc50dea1dfc32047d182c22dca2f9c0871fb5017639980330b0e217c416803306560c9c02e430ba51217b210bc21700660c2c00385750927161c18343e5871a288a1bdc7d10b8e4d6c94a43238a1611fa10bc03312ca0c2c003805100bb09bc8f585dd1e524ada019c0c912ce0cac4d4896701920dec0198721007607c48ed85ed0d3a0f9421d403392e2032439087f7000e2a1c01e8081234200cc2fa8c3b0c5e19f45508bff13a24e5c4614033800e2a1c064872112ce25c401e897d010246843fb821708f60dec7ec8ab1001e263c3f883e5006603a42e385c1124e124c2f685f303b604cc4b9805d13a2025447d8322931f001c60f8ee501d200ca4bec32b0b2a40ba4b8c00701921fdc4b3896d0e422a1c0408aa112e217d44d18a35272e368a4b9c973154100ce550847b0066273c4b9d2f117fd25c601c87d124fe35a4553437b92ce03243fb8007150e1dfc114808125120dec4b6c5830152420a27cc4f91789259e0038a870192259c4b687210fee2db490a496d800e2a1c4b68aa092df1644825496d92da27c210cc6f104321f824b6c9a3146a4e5c8dc8a6a8fa3002c01c87d086f7268c52d8a3506f628824b3c081019125963fb90e492a310dc6f243e386560f8a4a3c35d2076097a4a2c2b503f124e63138d2291633be42e98ad5116124de31c87a31a4524be4f88a211502296c8738a34924703dc1af48438e5a3adc98283271085245e0f78b348b87423412581610b860d6a486c41d1f82317a485c9ff0a3627ea484c7e90fca148451e89ff13ca3bac538444991fa262443c88f912f619fc0f291e3036e3da42248f188407288c5468a37141a080c54a41458b96051247bc5cb1eed23c601c80370f69239e77d8a18833f17b4377819f03e917fe8d088ef0bfe401209ec13f027a1b2227cc57f0e3e10c419e84f90f21238e3938baa91af0ffc366418f8d16250c0c786e0919f020c78e48cb801a1a6499243fd87fa00c245bc16106b522ce3968cb0827b04f414282cc915f1a4c687487f859a1f72008c011018101f603e800e8f6f314c6d5479988ae4b621d5c62b075510d63498e7f0fee209419689230996391421a93548e9f1fd442d88228e9b1a543b78e668c5b17dc65e43e58e423ada1d5c62d00790c2e1959148817f1dbc34a86c70d924c644b483d109e6) (q (ReplayFast.packedGroup 6 0x194250ac25306b9281e91987b4940b16145d449f9806247f45d3481b8d8e1b2420381c10396206c01842bb8a9221d415d49f597ae1deca0a49ed87ba15324efc695231d276e33f8a6293331a545664987879e13ea4c2c4050a951f4661d87d0925b2b6c0f28ce092334eb4705485b8d36216a485d06708150f161e28edc920f00bc01585f087f30fe470f40dba466179406d490383962f5c36746ed8ffe1bb23f1cd451662057c004444b8ae64a7478a8549139200749f480310852112a287c6950a1e463a3dacf2f06b616fa310c5fd13b50b7e34282df1135046608c811d018117fea3785488aab0a2c09880308a1f07040e5803128024dc227bc79b0ebe093496741e383c61e341c789868807143c201848089e742a401d83d0891332ec1ee864f23f63992182c907219d074e18281d288f30ca40648621010e2fcc7e3444b899211e21b2c7190d190d1e0e28030867f021c19f415580be055406f420381020322075c5750ff2498c2b6815f01d503663af876309e61292069c73110be145424480d3005e133c6d540d38912034c1b285910e62217c4168515040630cc33880d902f205ec71880f3007a0f3c6158bd7081d080e24480d30b221cc442f836527161454062904b24322eb406487ed0fde15542f8802b02f636ac33c82030ede240c94382350f69080e0158dab081e3f14101800d1c3a00ec6fb92f91495080e2fa83470c8e00dc6f1928704061dfc22544f5805e13446d54489a346217c28a85910e6220b41b28fbf01b219e427a85f50cf6034c9c580c5209648645d680c91c2244643f79131068e191c006803702c2056c73f92870efe1ed422587e30ee2438a225c47b0bfe1222069c3650b221cc442f882d0a2a112c2a480d31f7d112e42f8bad0fda1cc474b8a2906ca16444168515018a0fdc200844b01e6034c06c826f24f219e427b8903807600dc32344f7a50e08d42528d7d0f6a1ef413e876288973edc01d84f7250d0d9628a885f0e62164400e80f309020f3c5418365081e28a474b844a86cb217c398859114320d94a1a47e38a2a217c6158a4b0fc501ee03d855a91e700ec01b835b1a5911d623a8e6491cf162c94c48c5a93e4e32055c7f10d3e1a749f480aa913b19946a2459d8bee1672442c0e9271921ee34e869f27d11c4e2c78ba528de037a265c7130995216e3ca875e8f970f9c35947af8f5e40ec2e085c509e200f23d7c10515c91d663088893204e3e0a3a7cf2905390cfe18781cf1f32152418683ff219d0c3e187833f062519be73f86cb0d8e064c3dc8d2e8cdb47645f5433f8fe20cfc86746358d32285a27fc5f90b9a13fc327419d88621a4c3ff87150dea0674623460d8efe18d22d3c69f0fe511965a1913288931ff46918851074238ca220c3ab13310cb62bd87f91bd215b431480eba40647b42058548818b1fd40758a19018a03ac42d874f065a249415c87a30f82110401e432d818a1e941d5423f9526282c33f84652849031642d87f5047e1124062885b0fea03ac41383270f962984545832d03e6169a2d4ccbd13e1169e51a82d9000e29c453289eb0a42322c47c8cbd22a24f1a196c6d11fbd0b9e2909104847f189c42740c5847e2a4c545867f0892216c3fa80eb0e9e298451a80c514221ccc4fa818d082610745038a14818b03ac3a787331516112442d87f501d6209c173823f14c20cb40628fdf0c4e18dc5bd8c0506fe02549e388f90639031600387f510b6298451a85a901d6209c28d85210b4e189c31b8b7b1a5633941bf80c517be1524610890b078e28e22d4ca3d13fe0f1ca1245a7947642f41e389fc889303ac398874e85cf1fd442d8a61234108fe82580eb847e07cc07542b5934644144f840eb8eb208fc77e860d06fe20bc2bd85870552164400382b50cfa0b9c8d08a35220a28ec52f8a4d01d6299a173c59513e10ad6173823f0eb228d4306837f105e15ec2c382a90b2a1fd43ce87190de2076c15a89e90cde227215ac60d0fea08fc38c879d0de20ad4377841305ce1d648d08efd105e15ec2c382a90b2a033c1d2844906fe463456b8a6a88932854473809d0f5d0b9e11f87590c1a15ec2c8859510b619b498a832d04871a4c389879d183a396c1099355187d08fe2bd82e714d503ae50a8c6f00da0d8c62c88eb11e6240c48c8b651e4a0cec29a85370b4e16a411f824301d50b9e3ac860d06fe15ec2c385910b2a216c3fa82e7089223e44a9887b11664e8243dc82f055221ec4fc89d91a26281243dd0bf146911262248a928fd70d8c56b444985ce1d6451a860d105e15ec2c382a90b22165422482d912861a1c3f5887b13d911263b7869526460eac60242e78af61d6451a882f0b0e0aa42c8859505ce290454289e9083a21ec63a42e78c9215ec2c385950b221d6451a8a9305ce19fc41782a905b2231452293c685cf20bc15488f9125a254c4c284490bea30143f582e71916277a173c4490cfe107437f855b151a2ce40a5889708a6221420e82d905ce31d400a4a45980a17d422448c592a61d6451a882f0af6161c154821c8eb3183442d87f507420e8c1d58af7007918363068758904339cc17547eb948a344c4f647af8fd63eec48084131b691d663d78a990eb22a5c5494759953e15ec2c385910b2a216c343882f05521fd43ac9135118a1fac55188df1202208455289d91a26) (ReplayFast.packedGroup 6 0x1763fc87f7011a1fd43f787ed027a057c13791eb0b0e02fc95b93d3020a02443b3859b051e0a34141835700ba3c1c02992c9034901768f583dd154201744a28db7273e4d741fb85f5017a2712048c7f90fee023409e91eb02be02fc95b858704de1fd404880f300ba034c7a980bd0b7e17d48e840f3824a3c1c3bb80d700a502fe09e87f90fee02342c391eb02be1fb405f876f05fe3c1c203874d103628bc4b4810a817f1fe43fb808d0b0e02fc11487330ab217fc19389ac817f1fe43fb808d0b0e47ac07980e704f602fc95940f38ff21fdc04691eb02be50447db85870fda007407989ad1ea61d2c797924b1c4104f63fb87f9027a05643fa87ef027d05663fb87f90fea023409e81590e6e06120acc7f90fee02340e89233038a1fd47a58a3504a620ac3f787ed1bbe2f640ac8ffd1596492c25585bb03f24b2c35c8db7271a51bc18341d18ff21fdc046813d0b16151c0e2822f0fea1fbc7a58a350832492c08293390539071609e87310ff21fdc046858b045e1fd455087ef15264bc454593531066273c09f8a2112ca282c0c2c185060d04fe23c8306827b099409e877b04ca1fb47c3813f027a09943f6918f039600840e28285039e00bc0e887f90fee02343f786bf07fe14ec2a0827f271a397c409828b1c2a0dec058428b8ff246d48a3427f8ff21fdc046826507fe04f43f6918f039607140e787f5273e0fea09fc13d04ca1fb48c781c5050a07443fc87f7011a09fc35f92b707fe014c2a38811027d04f60e882650ff21fdc04687ed24660a2c8c7827f0d7e4adc20383ff00621bcca0085470382204409e428b83a21fe43fb808d24660a2c95b859b0b1e0c663fa87f9060d0a2e13281d105161fe43fb808d24661fd43f7854b0a86163c2398f291c1217147e8803d098a129c0b0800d153611ec426428b8ff21fdc046923305160c642e292b7098a3a0a18cc7f90fee023491987ed0b36205440c90ed063227dc2a58acf00a61ed470b85be86331fbc20386c521d50a2e3fc87f7011a1fb48c781c704fe1afc95b83ff28021d6a13fc7ed226e1b1a0e8c2650ff21fdc04687ef0fda1dbc4ef827f246637b483487b5093600c40e88089038e2a34a0083d326e107463fc87f7011a09943b787ed04fe48cc83487b5093637b44ef842300621fd40e883fb28c203fc45b853e84ff09943b789df0fea1fbc0e581cf04fe07141458acb274e0fea132c3190efe1fd455087f90fee2a4c53592f1151629244198cd704c90c6618c87f90fee02343f684190c0248cc2de87b50b7e1d7430c850f1c3916f63f683190c024b3c3fc87f7011a48cc3fa8aa1083228d41cb8f530b7a27dc042884c8c031fbc3f6877312ee1d7c8db827d0fbe203c3ee44198ff21fdc04687ef0fda10645ec89b3259e03fc2e287af026216f218cc7f70fea2a841a4831914f628fc53c8a7d083a1bfc1c68f7486931fe453543198fea2a843fc87f70c022a4c5458a4926a62a64a2986ff069234d418c8f7482b31fbc3f687630eca377c0ac8923249516f62a585470b163d4a287c00d216d108e3f7850f039607041e985bd00624f5c9c6410b8ff21fdc3f680d90ebe057c925842301ae042a05fc7f7017e492a238c72517ae1d6a13dc22901a508d620e8bf681cb282c54980e51491056e42f8725286a02fc3fc80c504f608d4323815a84f71fb4335812f09ea4d8c018415b90be1c94a1a80bf0fda08d433c803d0f760acc36386c902b6241c8bf8c4a82b7031452487f90efe1fbc8fe828b095611c48d08a0b15260396a298707125902fe2ca802110be1fe4062877f0fda00e44788179156a039440b80bf0cf219d43dd815f02b61d34363896907a21d8a0afc5dd0119056e0628aa115161fe45358a490efe2a4c132898913a6303205fc8010b2a00840bc8aa10fde17d4311816102be056c06f829d08f628d441d89d111de23ec66a90bd0ac202fc802826504f503960bc885f0b2a03943e0882c956b05e442f859506524e2c07287c18f82057c33c4a03a4023a4c501494d9516296c4d18f6d0d6508fe11f8a8a8c8b47f432291fe89bb107426e880a8e8347f47e643418d3a1a7c8df426d920a0b6455c8e0b072e398c800839f09ca22ac01a804d009223744a18b17068209b43a0414394d6253452d411386760d040898142948b433c2c6808714892ace6118b8088ef0f742c08476954f1c8c552c4310b02029a551c8511a464c8c7194a9f8ae6302a2ffc85f0192177413785870a2a30cc0958fa689db1a6434b85fe88ef1c543498431178a11dc2768790868b0b6c1a24a978e3631041558b86813f2fd4765809f16aa25c441b82a5062a3dca546d40127192a1612d8253015a03dc24c80308d4b1a945354877a72e21da0ebc1d7065639223d3c6cb079e2c3a23ac44314d6109452d8f6d08e9075e390869b0f4e1fdc0eb86f1150a076c3778413018a001c4f88a6b150229d42128521151a32f45108af914692a362fb8dcc950b38cc8ae4a83813a0e343184a6d8ff61102115c5730455110642e8a6d1af21e8c2204a67801e00c2530c58924f202143bb4a5f810e45ac0e4927894970fdc2a1485b900a172c28d8c5c85e71dbc42d42cd8ebe1f6c17982a7059929161fb854889c72a849a98bce88474f8468b42618d2a09820efcf5703be2f34271842294771a6c7fc4a17a0aa))) (q (q (ReplayFast.packedGroup 6 0x3d2c51a8db914ea3a441f6851b10722a4c33e8640818b017406280d5030e068c35381d701824bc45408a2105a2296c5508a6b18063d2c0c783ca83af030402e9211060d068e47380d4831f110c6dc8a3481d736e49058a3481ab2a4c0608aa100ba03542cb87cd132e282c51081e504f60b44540828b14ea01e40738bd70a750356060805d060e03162c88a18818303040628007031e27c406a857f0b1629ac22180ea81ab03546ac418fa86e03020c6c2af049d03ae0628a81000e167453a40d58e6203060628a49018229ac0038a750a42109442c805d01d6063406a81a31516063c54993d128a61bfc33f882512b6350419589010efe33d49d0418f831a068c51080d5000e29d40608a6b0a4221645c381d706fe0f8c16882b4831b03ac06280c114d6001c53a8521084a063454993d112a6255c4988989113223b45ae80c114d6216402e88231492282c3839453000e29d429080c5084a301c510858f0886296c829818f1cf21f4c11a8f670ac50636062879d22ba0d6c20e40eb818a29240608a6b000e29d429084250df61ccc392871914162a2c54981e51161030642c83a901821dfc3d187a5007a38cc49283a3146a03ac37d87330e4a08fa075ca3507522a4c060879715321a1c42c800714ea031474b83ad0886296c7478a0b01aa3db489a8f7681830ea454988591492031402e8b01126e2144224863b1c660dfc51a82ab28d61ccc3928a0b1ae22a2c47f83c70cfe22d4510818d0a06104c4f8899301d6004c0608e8f14b614c410643a990b21c643ce8b8507522c0449b863b0abe29421d4c859170d086600383a104b242e43b084c30bdd03562d380d5030e288206ac72d08e23adc4f885a70d26001c53a821914b6146c0628a81088601b416883a91f46069c1b187a7146a295406a45a78e5a11c475b89f10432296c0628007150229d44218a211cde253c47a89a1146a0d8ca4d4471800e29d410c8a5b0a360314221805d084a169c9e8895316ba068c42c8d9d0cbd086639685bb0432001c53a85bb14d6148406284250e5a11e402e93d11526254c42c88b314420b442d48a3508e226ac54c45bb8e5a283a2d3c72d0431166e34b85878ffa383a172c2e5224915b646c8aac8ac7019c56442618ee609820f5c86f03d515669f58fbc8a8326e44db87d3157e3452219c4331b3514fe6a287ff086218cc37c453b880a13b4693452f836e2d9c7c945178e6a1444240447d8e6a11f2091c0df02464e32287c01b064a233c2f944eb911e23a2191c42f0645136e38d879d152e4a1a262c955110512ae38c87950fb505664a48bf902b112263998478884743642118d6e88f30174195882888e747dc41a44718d2a0174396876f245e1b1a233c87313490d6e01d803706b502463f48b2117ea0242230c179236a037a22fcef71a8a2cc438d879f0a5d108e230846681d701742ba80eb134215b4017881d0012480c62a90a4883b2164580823709d64a1a19fc58f06520cfa18cc319091d106631c86c087db079414543d380761e8c43f4383839a407a1bdc2e50b4d0d269f48546865f00ec01b8e6c864f46d49c64319926a2ab217fc087064a073418742bb9b56397c26d8516853b158c9c641d1880e0742147c05d14450a2e8998cd91ff5090e02e882310be356402842198d26017472488590f3a090c06684e904310a1601580c7050a2c4213fc69300ba19ba13bd49d01bd09be54085a514d610949e890850f3a104c06642658e4e3c3a117c1731742203210dca6b0ae22a020f1c6970d32527a0e8c7790d9d0716877903a820f2a849788a21060e26a454588370b1e27442a488ef00be0be4083865a830b26a45ab8aa081c3038406f821b065d003600680372466097c2a591911fe5057e8df938c82b716d42d88e9b0b9e222a09fd49d0ad504f64db8bf5137e2624048c3170ab502363f78bef039a2f5c9c9897d0ced01763fb87f90fea2a8402e809114ee0d2409f8a93150229d44d48c030a422ff44e889d5149225245fc8d070b2e02342218a5b1de60e0c6578489012a059402f881701c102363fb8a9301222a041a4805d14ea14843fa8aa113522ff45248c0313a204f4117808c82b3341c244413d827e163c048805d0fde04f209fc091063104f67e4808705764f3a085c96511f1034e1b791b2817f276c53240918fea2a841c680bf0122164442f873101a60c9c41640918fea2a8405f809100ba1fe413d89ae81e70fb458f86af04ee232205fc7f900ba02443fa8aa10fee2a4c53589a914ea292422f8a5a817b4d4c072409180ba1fdc3f6858710be02441178725017a02fc11489f514c21b1c36480d707fe0a14a3787db02b6151a05fc0bd01221c9442f858700ba1fd455087f90fee1fbc3f6943510361dbc5eb85e90a8e04c4095867b23a614342fa86471bc611ec9ac40bd8122161c3f6874b08e1024642f805d0fea2a843fc87f70122180c05e8a6514e22a0c4f540bd812202f439983270ab102f642f80910c0601743fa8aa10ff202f44fe89ff1506276205ec0d310be024430187f9017a298c4f48199148102f60f287f701a602f442f80910c061fd402e8aa1069203cc05f8a3c81e719fc0f28909083a478c4c588df18ea279405fc38d03c61c7a048c7f500ba2a843fc87f714d61a941c6883713a202365498a8b14ea288433f8521282d) (ReplayFast.packedGroup 6 0x2a047488a5b14ea146c03c8a8b152619fc55080d5118627444d4883681ab0b44019873114424eec0c740b793aa341c4e8803300a2296c06286510b2e02dc4f840c593a205644ea40bd815a0d62059c3ef0ba232ea032ca5b08862b72019c051018202f4064808100a202f46dc8a35016601942ca803301823d2a05ec0b300ca1654060858325e201449cb8a6b00f22a2c524803314161c3452d805d088611d456c84131526020438c8a210cb6355c168810a80cb01e45458a490066282c05980c100a2296c4f886d5144201942bd8a6b272e0ec40408a9280cb01e45458a4900a2296c0198a0b13e21b5451080c104060144062403380a2030405e803300ca014405e803301aa03046dc8081125d00ce06a80bd016601e402880c1154201742bd80e514ea00cc6dc869b146a1fcc16c89f114d602749cb8a5b1eda447485188f911fe17d45ae88df1e0a234c63a84111efe433a072c9f114d602740608aa1135218c206ac0bd0166014406480e50af6035453540e580a20324062c0c100c902f60598a4900a2296c03c8a8b018216542c18a6b25e202f454980c9146d02f605985950b06014403c8a5b1eda1c84028939701822a8402e808114420b4405e8d57082621da05ec05114b601e410b89a308863dda059c0b3017a03145188a0a818b02f40608aa100f2014452d8f6d14922a2c38680c505a206dc07280e71b7229d40a28a810216017442f87190d1a076c083410b93463dac4a6410780f22a2c0db82d101822a847fd88f911fa25ec4a188791d66268c1048767057a12aa073c0c5017a28d403c8a8b05a229240608aa100a2296c02e8363134e334c47589a3157e39d40ed836481cb01e454581b700a2296c3f2851b0d6629d44c08db911ea269c51a40c5817a014406080c4817b02cc02e80bd141603945c18a2081cb014452d80c914ea146c03c8a8b1526292416892fb0452110a05ec05114b601e40598f6d03fa23540608051019229d403c8a5b1eda2a8402e8c0910be051454040b380f2014452d8f6d14922a2c06089f1135202f454980c90cfe1bfc53a851b01660b74072801303ca2344073866721321744299897f129612dc95c40e7a0e2105c4958b2123c5039603c805114b63db44f880bd01ca288402e8b83141502ce03c805114b63db452480e50182032453a851b15162a4c37f867f154202cc4a192fb113601ac47c85d112f23fec56d81e701e503960288a5b00da0b4405940d5818229d44f88a83154102f60608051017a03160408a20817b27c4524805114b601e454586d514161c8412140b380a2296c03c8a8b1526032433f8ad314e9014602880b30b161cc4121405181662924062857504861ccc03c8a49018a02cc2ba80c1017a108c02885e7065a104c02e885f104e26a41218a9315161bfc33f8aa11416079407280d505b228d40e991e326a626348fc89010bea3a7419040e5817a2a4c0f280b314920314211857500f22a2c33f80c1154201447fd85e711fa0cb44c4841323c5031603c8a8b017a2a4c33f80b313e229ac0628a2b1415031605980c10e66124c12140bd94521c6405980c1048615d418340b38912031405e80d50e6202ca06aca0b152607940608aa100f22a2c51091650e620f1c52440c58e3202f6505858f00f22a2c0608aa100ba20a44d483291442196c16880bd14d6031454984f914921c345bf88ed19de269c33e8a351fca212c49340c585a2031205ec05d10520ca451082d100f2163c06089a914162a2c05e8a93018b042c56d40bd80ba20a4194858f01822a8403c882310be3d2c51a8a0b135228841688a81017a29d42a792f116e2041c235834b012a4764a378a6e817b0fb4881828b1526268c0ed868c80f302f414780c11352031405e86c313e207cc5108a5b00f229ac06a8db90fd628d206ac0bd018a1b0c0f98079018226bc55040c5817a03045508079018a01744d48a19051e16549cb80c9003e226498289ae817b01e4060830701821c9403c92f115022a8453580c5149201741c680d5144202f45058479272e2ffc43b8bfd107227442098a930cfa23ec89386f481ab0304540807914d603145248aa1067e4e5c0c38bfd152502f60fe8725150201e406280c11542017451082d1017a2a4c349843505d609fc0ed834b05160cbc53a882122be163c0738b10817b288416881fd01822a841c68079018a1b4407280bd0efe1a543b794230e9901e603c818701aa27c4510805d0e4a2db454081a302aa03ae0608aa101d6296a0d1c0c100ba1c945b680d513e201e40c38a21150229d474881a314b6110c41e41a381aa1c940aac5750485035603c81871442031406a802100ba1c945b68a8101822a842c18b8504fe0b441ee81a314ea3a44899828b08d627440ed809511de0a4c94487b91d7a05140d38a5b05f205545d741a38996160c3928693183e061c010805d16da25b43c88bd108721c4c722407981aa282c02e872516da2a040628a4901822a8454987070346160c9dd8a2105a235441f68a9914ea1a543b7822d00f2039c4b684f70079068e392818e81ab1c941a980d5031f01745b680c1048615d4064806481ab030402e872516da0d4c0c382430aea24bc6dc8064818b0174062872b16da03042bf89a90486035420284ed23c9035602e899714420b443e68a0b01822a8454080c514b6)) (q (ReplayFast.packedGroup 6 0x1dbc3ae8449000e055c393834d8d9213cc79f41578d2a1e5c3b7875d089246dc0ab86fb0f2e1a543b7875d034211341f1834d100a26dc5fa846a88e31484535446b800e29d4535852127a10d36003842483431e5c34a87fd089211ac42b81a1069a41320d0c7fd0f2e11ac42b944b0ede1a543ae844921521b243668ebb0e4e06849b4446b8ede1e5c34a87fd15460f8c3ae8449000e38cc31c825902d20abc1e881f708d61c9c79f446ba36e1f7437d8729100a26dc55f8d71152511363fd80cd0e220312224c76f133110f60038a7514b6110c7c040bda3b202f221ac75f04261d72211c077271910768368a6a882f21742628440882300cc54e8a6b25e2155c6608c9687f72a044c9886c87df4a7426682e922d643bc90943ed96d220241f1c03315390dde0038a7482b7056c2e685b0832b06541bb43d9a93a4afa1e5c69b04b2424436d8dfa878f0f0c25784d686a71fc41a943b9a3b21d5c7f243b38eba2aa424c89c900610ec62a189cd09a2130c3ae43ad89a2130c3b043a9894a0f44261854a86cb02c49c640db8d46036a0d4c1a910cd0d4e3508751001e0d721a5c48b090e2b1a19fc6811382341c4dc8991133e222c27f8769090e1e4c3a1427f9c5e0b8c6c7876f04fe1d741098b9a867b1dbc34a875f1a4e1d748db92b4865f1a8c8ab42339f7a0b5c119432d89763a62026c04d11550cae05a9073012a1bb2038c2a3113e0304038811d2365030602280c08547229c4498ee305460c82136c7e904d90ca6756949104db147c4554269870e432c1d988b910d209a47904001973a0b64136800111550c1631a86bd1c510bae0b98bbd0cae17d422642e9810e4d2a12bc69f04ad0b1634b88d6856f1b642ad42b585ae21aa0bfc17f29390a7e22488451c66096410c90b916b10a568009250851f059c04c80ba851714542bc83b884ff43bc20386cd0612152a13dc6811921098e188830d039a504a072c72f01c9093e28a885d09b5090e5258348847f1c1440542358fb6198c3ee42338a4a250a06cd46501b108a67319023012e2bb210ac5150e4e1f62109c25904a62a1401e84952162299a103cb89069106ee2c6850f28f505760e6818704c5051e7788daa82770e2c5564125a29a0b6c18d40f586c60b4c48a891311de241417b833b1e4a0a7c0a3804302222252070c36305a627444e789d711de2e8c482887d18ca0bdc403833b1e4a0edc82383b5040e045c14a813b1d890376345886a81b70ba4a4640af8f3a02ba067c4310add02be3fd87150d261bbc21581bb0ff64a6c38a86930dde472492a815d02a600345e280af00361fec908842b03de1c5434987f300aa0374070821308b230fa057c7fb0dde104c1d1882f05520dfc0678a2114d627c48c68ad6801b1c543498bd30ede1c5434991e50b1a4ab41c98bd317ae08fc05787ef0ff603d40068a7701b60d6410a40db825204944c2400d8e2a1a4c5e980af0ff64ab48f2823317ae101469282290b1a0e4c6df80db1ace26142fa8e0927ae2ac40068215946a29ac4f88aa1013a246207ac7150d262f4c05787fb0fde2f5c7c282330452101469291e50b1a162c1c98dbf187e0dfc07a898527ae10ac3e3821514a212a40b08d66842b4c6c858823481eb17943718b8a815f1c543498bd304662f5c8f2858b080a3e14114858d255a0e4c6df87f321a208541678243082610bc21583d9015e4f5c07a91d9140e26142e4812f049e1e7431e86e502c620241bf86e2849f0a4c0ed827b06fe093c18d427b82c617d413d9391049e360a13dc31f11fe237c683855d0b6d093e48089c3171508561198715080a30fc3498bd3019a10f43dd821484874a2492a423f8262435c4c242338e2a1a4c8f2858d255a101461f8bd31f0a2f5c11981c7032a064c0cb8c2f07f608d611a854b21ae3eca11acf290aaa0d72119c7150d262f4c5eb91e50b1a162c2028e7f060a02242a590d7277108b6944829284531a643e1421783821c5c8d7420d8f2a1f72104c01b046625740f7803d28de1182101d2590755068682687fd10ae1d7c1a6875f0eba26f40d0910707fe01642b741f9a19e25ca0fbc7fb052507ce2c6853a83af1ff449b8d791335074e2188c3c839707a41c4831a8347270c43e89b7157e0e2c02b83b6831f1c140f2939b100d061e0f192a482b30b444dc88ed05ee270c43e89b7157e411c6388dff111601044514155871a2d0c7f78bfe821f0b447ce410b8e4e10142c28515020e12040e5801c820f16148fe8f0c8207020c0f18b1081d7270468389b716aa27ba073c6fd222e41141b840d58e9e151c06a854881cb072c78740d5899a17bc0948ae6819318447c78892818b0b1408140c180820c7205bc75f23621f7a040c1f703f2251415b8e2e80f33934038405d915217e42fe8aad01463e72028c043022203c2019c033016e25bc019805d019227c402880810f9a01e2040c0b7006603042fa833d25e1014605b803300a213e49cb4079806603244f8859701822a845408051016e0204510873114b601e4535810f146a36e422180c480f303045508051016e0204510803300f228ec4d18838818b03145ff40c981822a0402880b70102288452d80eb14ea110c748883c816f00cc02e80b710be2eb205bc05101aa29ac06480c115023a4422180330e622a8405b89a91795035602880c90182) (ReplayFast.packedGroup 6 0xdc3aa87fd017a00b403b800706fe0e8499182ab26861fc435084a5103a12fc94587dd108a1ce4231949d27e60ccc18683ec81f700cc3fe80bd0f2e38cc42b80fb01fa4cbc76b40fd806602f406c80770f2e10b427784e90e721d843ee827d07a503ee01987fd0f2e38cc42b837f017a036403b80fb01fa0cbc997856f025a1fc435093f3293a4fc4581412d81b21e5c3ae8bd9025903f63fe879701f904b627383d281f71e5c05e807701f503f671988570dce0e9207dc0330e721ff4719885706fe118c04a83e31526063c50540bd81b21e5c00387fb026a0cbc84880bd15d24a0c07e812c817b03643cb8135065e1a6c84880fb0ff602f40628f7101fb1c740fa90a6817b036409a90910f2e0cbc07d869b0ff6001c8c1871b1c3203f4215932f23c2476405e897315f9031606286ee826b036407d87970d361d7c3fd8007026a3b9c157819b005e47848638d56826b00cc06c80fb0d3601dc61790a7183a0f54277843b153a28d45458a491416116c4dc88ed134e2884867904c81b300b40038773026a062c3fd80d90f921b6c3468ee7160d062e09a8077000e29d40c583e3146a29ac29080b0831700cc09a8ddf0ece01dc0c58a9d016a04340038a75146a2a2c54981a10162325c57a852d0a52149c4dc83dd05b223b494e8a2106c6393a0d0ca3514b6146c058418b826a1d9c0168077027b001c53a92db07c620244dc89b713862afc43e8a3515162a4c4c9854501ce1bf433f81e705b2319c0be8370825b1a6c0964135826a075c3e487971bbe2ba43fe83e3021a1d9c0168077000e2a04545813d031604b4549418b8a9e0cd40038a7502c2161c510417d92861f4c56d852910c6231a0b0c6fd100e26e44bd92350cfe1ac44e1887d136e2afc48d82d11fea06c40dc89430fa6072c2948e9b10ce22ec472888b0586173448f84af18d6017407885b0827b00cc09a81d70f9e377c1f187710ece01dc33e87f10d461a8434d875106a6003c1af90ef026248b49268803271a07eca4e940c826b0f8c6ef800714ea04d43f886a30d421a6c3a88353001e0d7c1bf932f09aa20245358a930b72150209ac3e3005a377c086876700ee001c53a813515022a2c535842515262bd4290867f0dfa325c09e8371155626dc4e089c3083e062c16e8bf51a0e21f4431906d09660c540738886826b0f8c0168797000e29d43fd88f3026a1bbc2098161265e215c2fa8b411ba229aa0b0c797000e1fec01688f3026a1bbc20983e300ee29d48c18157950229ac524908511be270422d8a8a826b1fec3cb871d0f92213c8e1885102c213c45848746825b0f2c60f803c81b31fec2e140d587de4a82068c6fd01970b4455540b195260a04545402d8f2e01dc42e8939005a105c5c38a931106001c53a8a3514d62a2c1c085210cfe02c474785151412282a016c02d019629b454940cb805a1e5c42e93151526001c34d824b02c20eac5e082b1214e37ec1ea881e805b0dfc016932f146a1e5c42e893914d61e5c03b885d06fe00b499780b11272001c53a852105b214543688a8b0cfe3a3c8828a0b13e202fe39a801b0b2643d2058c939016102de33f8a72816300cc0038a75153a076405b8471016102de0ec86d10fce02fc40289b70a822fd430440b181622a44512821d184d02c63258aaa805b00cc3cb885d127201dc01c862b0a1a339442787ef016e19c433b80b1019605f42cf91cf005a152c8ff8f53130d032e3cb885d0c56213c3f787ed19ca05ec06580d11c46377c7108435093e4e32058c0390b2602c40be9431239e04b49c6849f084e13ea05bc79710ba18ac672884f0fda2f643f7850d09aa00e449c8077000e29d441791fd05520364099812f025204d433c87d7016e1d7427d876701aa30dc213836481ab00cc09a81330b92167c06a934b2945035606a81d90da24aac40589b90da20b442a080bf128502de019850d0c5621746728797109e1fb45ec91fd01b204a43f7813506ba1f5c099882f12720aa42e4803b007201dc003849f0ea64e343ef87d9016e025405886fb0e6a088c8b48157148e29645448a13143d055e40589b9136e2d7455f855325e503663cb80070be2130c71040d5806629a45238a59234a2a2203bc07710ba1a543cb876f0eba112400392b50a1a0f4406a944b007a0e8c5f040d5806601dc42e87970ede112495a850d0d2a1d740038513094a24e410a844d082e215444185f50cba09341a683b30df61ca454e882f0552202c4db8abf17ea158485e8c5f152501de0ab844904b21e5c3b786950eba01dc1d1803d093e139c95a883f1fc901de019815701aa11243cb876f065e1a543ae8213034201dc79f86cd0e4e1ca4010843f17360c0c87783750612130c7ed827f0b3101de0ab80d508921e5c3b7832f0d2a1d7410983e30342001c53a90670982476406c8077271a202404a89b717ea0ec620e8a8081ab0f8c0d086950f2e1dbc3ae8483000e29d441780d50552110c40489b9123610942d640d5806611ac3f784490f2e1dbc0ab832f0d2a1d7410981a1000e349c19e85a1107e0ec41ac80d5098243ba235c0330f2e1dbc0ab869517b206842358d270b420ecc4da446b8f2e055c224846b26ce215a235c007088620bc0d082a907c61a543cb876f0eba120c53a85f509e216b41e8896109c23cfa1a6c76f0d2a0d320abc6950f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c7e942658f620334274814f0e223bc41e9421984c627c20c0ca6b07c6060452d42038ff6080c429417d8636079c822817c83e71a1c82d92ba82171a1c3c18b46820f041c10c8bd703e5041e08581070ef609921e8c703152108b65e0822c851b0b4c6dd42098e362a920dec23b085e006c28a87bf0596082414681bd0fba51bc2309288879707c418541918e1206421e3c17b064619ca1d9c6a107650016380800481231f9c04843b18a3645021d7c32f086908763ff821c875b00ac98b43a98b4a17ba1d2c5a50be1002e2d2800a8743169425443718b8a29d21b2c5bf14e90d762e08a7486a74f8453a4351a73e29d21a7c49d14e90d362f18a748693179453a40ff81fe29d2082c10514e90cee3198a748667188c53a43318c3e29d2195c61d14e90c8e2f08a74862f177c53a43158bba29d2184c4a114e90c0e3178a748563128c53a42af893629d20efc4b9096902de37f80b6800b00140ef429f8d4e253214ecb21062d0a062c08f30827b04f41f140b181620f8a01dc03b0a5501962d2806484ff14fc321414382860f8a131c9e107c5097640183e284b316144fc42498e520922126c6fd06e1092e26484f4844700bc8d5421f8e360c8a10ec69d251902ae34980aa843316344e342158e2a259a109c715075d07ee34d87aa82bb0c940ae41f78f3a07da0ecc69f122d072e3ff8950829f1a4c0a741a1a48a0f8a0cdc3cf0f31055e2e38a74829307cc202858d13922f5a097c0490fb10436a4e8422806700cc19540fd8066098a078c03327e103a601986ec81b300cc32940bd80662c0a059c033263d01f6019925280ef00cc199405b80660cc2024c03310c100b60198800800f00cc03b802d017a016c024807d153a001c2218a7515022a2c5358a9314b604f40788c970e6a006c12e407d80662a740038a75248e20144dc89bf136e27044bd8b5d123621e44c48bf51a0e2a045458a6b084a2a4c52d843d14161884842860901663a14784841f2135012605e805b01b200b403b87970e76012435090670eba120c1ea83e301d2001c5358a7515162a4c09e86fd00fa11f407840e9800e29d45458a6b084a2a4c290929f192d0126019805b017a036401680770f2e2a4c02480fd153a001c53a873b248e20244dc89c112f6246c3748d07066a0cbc01f80e915022a2c53584250cb6194433f85210b5a16bc3598171078d03a60038a750e7603a207ec077005a02f402d8a9301fa00cc54e8809136e2fd40038a7500ee00b405e805b152603643cb813d00361634097875d0d4651bc086412f8e6a04bc2608516825f12942738ee0821b163400d800714ea151c2a484010bde04bc06f8095076101260038a7500ee00b405e805b152601241f1810d037604f6a298156821b00b403b805b017a2a4c07ec3e301f729ac078c00714ea1484545842513e2404c64b404980662a740038a7515261cec923804901d329ac03ec805136e2fd43048521138621f44df898910f226e44bd8a811516282c2e785cd210a41b433f841f1556012c84d90970292445c74c4049a48e20144dc897b1382341c4db8bf5137e262443c891b000e29d45498a81151629ac2128a0b0ca219fc2909085167241b49fe864f02e216b42d7841f009212b484d405da7d2066a02dc0bd00b603c4549405b80ba1e5c06c813d07c600b403e805b0d42419c219407d85c62ba43fe932f007a215c81b85f501d210f462d896080b700cc3cb80d9027a0cbc3fe802d0c72016c28584e91a5615bca4e85a280b71e5c01680d9027a017407d80070bd618e419787fd00ee016c1a7856b085a13bc9f9840d09a603f202dc639000e00b42f580fb027a01740ff879701b20cbc3fe80771fca016c018807d01fb43bc1718f51061a4eac10f87dc80b7125426984fb08b2016a078c13d00ba0b8c3cb80d9065e2ba43fe802d00ee380c51680f1033603f42a5840b1ea61aec26382591c6600f40d0885681fb04f403b879701b20cbc02e82e30ffa380c516802d01e2066c1f181d901fa25cc33e80fb03fe2ba4003873b0b920a7c10c8857007a0dfc08684c309920eb40d0c4fb06a20a72086c807138621f44e08d07137225ec17190ef00623d4418693ab021a069c10f87dd09fa068435980e7065a0dc20d0ca792352195a0cdc34910ca1522078cae9065e15cc20c8243043200f202ec13d066a0f8c07d81fd0a9e02f40168077000e29d439d8a8115162a4c51086fd0cfe0b4440389b9136e270c4bd88ed1236250c3e98abf10fa48f429481cb03160dbc0b08e990b9a247c25884bb0d6606c474d88671176239402e82c302b631ac078418b8a52146c1688b2903623a6c472829902e205cc727413d87c602f403b800714ea1cec09e91a1146a2a2c54992db14420d8c37e867f100e2ca44dc89b7036224144a18abf1d360cec0e588da827b00b403b80bd01f60f8c0038a75151620244dc8a930cfe270c43e89b7157e07f451a92db05b20c6c4a181cb03ce146c74d8a5b11ca03f409e8993222e297207ec0fb01b200b403b92a103764a74266890a81f700cc3fe80bd01b200b403b8797000e29d407d803b006e1d5407e88570bea062c12c875f0ec21fc43508483206e03a402983a9088616c44b08ba303aa2a720c5c0bd025904d60198a9d146a2a2c7288a0a825b00cc76b40fd806603ec01d80d90f2e) (q (ReplayFast.packedGroup 6 0x26e44bd8b5d11da320437b8ed50052526a2c1c32b156d16061f1857f944229ac4f8809d13522dd22bdc09d20e913ce340880b137225ec4768a0d09e6391a1c4c06d0d590d2e30287871a71056e293852910ce39dc1a5838902b515d618c88048acb0ffc7a743d587aa11322b0c8971d36185a2afc3030935157643d8dea8a3317241ae409f8a322d546eb809e8aaf0ac40ab449b89360d74082803c81d3153c4db8b551c7a2ae41cb85f501d115561b2835d220e4ed22a9c897155a21ac43485d11e0500a609080288a832fd44dd453f8a36378229dcf7106c9015e2fe80570ca1043e4548aad0146043a028c38900a103763e980dd128514ce0dc836d19ed0e262fc83888a273e849f98223221d13f634384fc80c70fb403143198b9603ae2fd851b137226dc4e080eb16ba246c5aa84df1a0e144c29985ad054a3e3c1e183188a6322b405144e5955a0f044334295871a26e44db89430cfe0a520b9c809138621f43028607248205ca233c4e508cd06ae27b867f0dfa20244db8b55137e26244dc897b0f1628340d588970d220ad40dc87ca86cf05c41b383b6849b232474c824c835719fc37e8809136e2d544dc916d141a2aac7768aac82e71814303888d006a22b447484d502e619347718eac82d71814303816a800b00140d58cb28a571fa482783448a2717542b240518a362d74028450f8ffe1382285c8e109a914265a18c6c8a0b1c6c21885ec8a071dac63986b089ff270c43e89b912f613fa280d01d111e4a5a27fc76b18e62c7227ec9b9128626fc4c489b7012241641fa8558836b1a043b581b480a3246c29a80511f0113164db8b55054a1d6449e88330f0e270468389b912f6195479685050e1213120dac1b50d6113ee16883f282d700d40b588e909a903a64dc89b716aa2afc7318001012a02d407444f98ed6411435844f7a92e508227ac2d306c63df4632411580960452279cc810dee3b0c64244f1836e146c340880b0e1626e416a82d712f62d7437b86b31fa613a628d85d3283509ce37e8f74844b146c40589b716aa18444dc8b5d02b2202c4db82df16aa2e7441a89c310fa26e44bd86810f12409c5558897155a0b84435822507ce0ed49fd8e0d04e6221a14acb55157e184414a44e7936e13865aa8abf181a183418d44db94ae1a0452944d7820a0ccc1ae4277803609da26ac3bb227e0eda269cec116be402a224c43100fe189455b438587ce2aba159c4310af22adc0ec87230c5218943d992d700fe4764a0e82b320720d7a178c8870052182c224424192f62d744a182f1163d068e199803c82b3146c72040a18c2a028466240f38fce0b4416d8e5901e504261ef82b480830e041b18809008226e44e081a302b214a429389051a0e13fc084824085ef476482642b585aa0ad2076c0ed0709011e0b8804680830d8c40489b9136e27040d1815911da24141fa8e8d157e341c27f82f718e2010412044cb82e2173c60d44c5854a20cc22486f70f0e221c0b585cf0ca1130e2e6891e89831a044db82d1113626e44bd86f7138621f455f83bb01a6049486143d38ffe4dbc2b5843707a6527225fc16f110d12d6157837108e711cc082924a8967152c7a9837089431ff42b88627094112be7a991090ec504c67aa8364824f04c409384a50a9512b628085f90ca912ae3ff837a89532d3435b44a586e23abc1ae446b90f6117a1edc7e90b650e8e1d1800a87430f6c1d0803909e2351a1a7c2e31ea20ba439e4297869e11aa092c297136e2afc4dc897b067e3a6c09281dd0ed213ac16144a3840e00c2250cd03230e34aa24fc44713710e262fe8aac82770e2409d4159938621f40698158866f1fa419b85ae893b21c44b1449b86120d9224cc3e310b62a02246c7490e8a1e1c2464495855e1d8a239c0ff073a388c1a8439d85621a843ae41e9873a1e340f4847288b31a7c699441b9b66106c344886a883736cc36f86dd03d2106a212c693084a4cdc1b2413f8afa189422c87ff027d11d69f7803d06660d921d6c309075a11d2241c69b0f52120a249ce2309161fb4350813e89171d745ec82af006110962128427057112265aa89711a9a2ab2243c7ff014e10e42b5448386121d7223ec693183d11e601880ff06b911d621f8471861211ae198836488c71ddc042874088b315f43d94457855e0d92226c0ff06e10ae61a8835c828f2fb428a8727028d0aae15582b90469066e0cd88ae889700bc01583a488930a943ac44438e1a3cca1edc69d086e0f6a21fc317064600c221dd369159d1066388830a87fb03fc1fe835084fb09f4163884087ab0f547a04265a53a0ffc8678577253a43e426683a9272604a40e3810c83eb0c3418881cd00ed053e0a786930ff61c4475e81f70f3a1b1c0e381f5019a099449987dd08ae39f21ebc15706ba130c1eb433ba3b200f45e8902b083104be2fa833b0c9e4a2427e812e886b1c5c34987a103e20b242f687dd03361b1a219c729084d031e16580c6884f1a646bd44258d2e0ffc36343058e520c12211c013142d0c160e68bed060a1b3a20ec573080a3c5467c89c9089600bc1d44227810e4134182903e82ff15ac113817e88330d441af42c5858a4fa20cac46f2076065220bcdd7173a2ab2206cdd70817409c41a430386760c0c01e43ed8bae14221e9c69f26fd0d6e1ad835c82d705c40b5888880c7) (ReplayFast.packedGroup 6 0xa6c4fd88e10586008c01390471e2e09a2069c12f14d501a6545803f02423d2c00a8a210342282c32d8a35100e26e44bd88ed026e01a412e8eb30fce268c1ee82f901b605a2034c1a1100e270c43e89c11a0e26dc55f8b55137223b44bd81211e9628d4540865b14160054510876700d2292483c816915321da44d48bdb1ffe030420b80d31abd05a634d87952122122c1a4855e80d301a45404137807e048409ad2f10309048600a81210b0604c61958571062a04c2061c0c324ad01be34d87950ebe1c6c28a806f0fba05a48d84121802a0c5451081a11416196c5358807026a26e40d1825d1f5612a43f389a306c20f74297812100be377c2a680ff026e19841ae41a38342201c4db8b55157e288409a89b9002a0c543b38121134604be4d482d117fe154463841218f2a120c1ce9091065e068c15c411b93462a6435886af0dee0d2c0d883e107d62ab446c8935048a123208bc71d08be35142188b3106820f2c18140db80be377c1a4854a80d31c6c2b9827f1a8a2cc44f1812f0b92151a01fca8b007e2a82030d1b70eb9010e5fa8b550a42182c85a8b9914860a943c7403f8086288400a811b10121c744dc89b713822d5455f88b5024229ac01f870914922a940658a3b1a8a264c5408a990bea131201fc03f22662a0201fc7ff0c2223b44bd871d0ae21ecc4e585f50c1e121c2b589f1012a01a408b8fff155a08c416b852900c23e6c01f8943034e0d8c0f789a301b628d208bc8ed12f60db408b412196aa26a4837411b8086288400a880902362a044db8b55023f26a45c0411b82361c243548a49019629ac290860b1071046e324871d0da2201c4dc89bf136e2704476893116aa22d430885330236047c535821b0ffe032c52489cb0bea159c243856b082627c404a8069035612ec25b844e823712f408d40cb8e3a161428a87bf03b2032c224411f936e1484305863f09bd046e4e1887d136e2d540d5836f023626a41db404380862a2a039c02303660b0473c82fb077a0b5c0ba88c100e5010e0218aa0822f099c0dc908923fa3ea402f89ed0d69010e02181a104ba201c3f287e70d020a52021ca21002a14b40d08a0b0cb6201c09a89b9136e27044e1833512f623b448d8b551a0e21f40218117035604440b8811f22f1045e4d491168087009425d84bd09621acc87b87e50d0a1a0c81285b31176010c4354111900e26dc5aa8611138621f44dc891b11da25ec09081ab06de1aac66382f50d66011408881170fd20b541ed83b70b5e0f0c1c7860f155d06ae3088e99110e409ca208758824306ac08fc11f02420bea0d5c49d0bb504662c285150e3a006c0de84810802505401840cb966246fc944406f8a2a1c6c3ec401587c6296c545801500de288440489bf126226e44768b5d12f629247b68a810e1213dc50684550322390c12087e70d06400c2b1409f9502027c550406f94b62a2c5108809137201bc1bb80070a36268c223406f802a28840378809136e2d544dc88ed16ba2a845498a812246375c0d5406f802a20244e088b5137223b45ae8a21088a2a04168806f019607f45538eef13e1032e5408aa1101226dc04fd2f1013e29aa037c809137223b44df887916ba2a040d08a0b0cb6283429782f51996337446689e700de1a0c7218feb295609c42b14015802a0f8a00bcc9f192a41ec1508fbc802b296c545801715261bf400a8007002e33241bb851b0196288200ac0151515043e1ae80a781fe377c23940298ce650c41ae4015802e288401481af0c9229247b68a930cfe201465989b9137e06dc0d881b912f62d7412089310fd211547508025110224f410584d902423dec00a40299442005c01480a715422a4c33f86fd0a9e02d440389b9137e26dc506898916aa2afc3c582d11286147c7768a33021d029e00b8a930cfe4e5c0688a2080531114510801713e22a4c03686fd0cfe325c16889b913820e24665897b16ba23b45069059116a147424b8ea1036e06e44358881003204644458ac51cb214e200bc3e30052005c1bb8a21000e29b43ce885d014e077c51c8a5309b6289c38482d314e624e452641df8052005c0538a2114da001c1bb851b1516268c51a83c91491029e42e879d000e1c6c2c98515152e1f843ec83ab05123134338401794b628840538029002e08240fd8a03101626e44768b5d12f62a2c5248f6d141a077a0fdc7ff0f2a1c740fd8459027d077e505865b1ede3acc58f8ea520f23ea425e82790ac5005e5108029016a29ac545939705a2005c5248f6d0e12116c89489b9137e25ec5ae88ed1f4a250c49885370d0601bc03381df0ac606e47d482790d6d005e0538a2115421e5434d8029016a111438d85930a2a005c00d823b090210ac1bc8d93081d005e1688a8b0342282c32d880b137226dc476894313ce3fac77a8881002e2cbc0f08488814f00a451083390afa1ffc54c8a8b13460d4c38e8aa7014e292421c842109e30cac2b54353951615f40d08a0b09e613c451a832b07a50ce65108a6b13460ce2014c3e30052296c1bb851b14da001c5108a8b134627c451a806d05a61ab2014c3e314b62a2c2c08029144228ec3ca87ff13e23db4524806d0daa116c50589b90e3a07ec22c8b5d1aae072c31283b10a724a0c1a9851880532a2c51085810c922a644d189f105a201b41c4851b06562adc524870908b6))) (q (ReplayFast.packedGroup 6 0xc5408385711f9a0cac08c803306ca00ec231910701ae030c2b44119862a15c41958554821f003c00a81070c92043c4048a21138621f44db8b55137e24c44dc88ed152629245358a35277a009ca2983991a9a3e7c381907d18ca0814229411193ea10cc4c7410f801e0c5400a81070ae23f341958033007610cc096403b97ae04ac8e94033862a15c4195898f0aa9003e1f18a8115421194550800f101226dc5aa8033002a04d402487110d261ffc60f819d135200ec41a877f046d00ce5508135001e043c51081fd004e20244db8b551bae296c4e088b5157e005438886930a9e1ffc60f90d1007a0c0c082835d135217245ce883505a23b6401988aa821f2a8400a800f1f0a1a4c124834903fa288401380ff19560d7205ec2f312d23aea007c00f00c326a405e400f87c62a84540800f14b62a4c40489b716aa03940fe806081cb300c5354061901226dc5aa912314422afc2a789a9106e0b4418d817318e1003e1f18aa11502003c7a58a35002a202402489b716aa327419e877f0f3620cc41a85f50bf60dfc24d80f9014e438c2ab83b8801f04d45108015009203943948aa115022a4c5248bb3137226dc476890516aa45b48918dd7006a237406989a918da044454c876f01ca101c1ff800f0e52397c165803108ca043a007d1d90e521a543b780610492109c925800f27ae057a072c729080a15cc7a2822b17ae039478780310a2e088496841119e7e2a645a1907a821f03fc1a484a481a31ca45eb8249084e0f6205cc349069a00c2034c57709da2724a0c4015802a0f8a026c85d094100fe3e28672802b00545454025862a0d92011caed083620c418d4015807e2a4c00a80070cfe1bf4510837700d2201c4dc89bf138625ec476898910fa2a0454c849f0dee1fa4011836f02e207cc17a83bd036e06c405c82c280470ddc37e88070cfe001c24f85210fd226e44bd8a990dee270c43e89bf1312264448d88ed136e008c0b0876911163a6c0d881e71b661cfc44840238dfa0d8c63281f30362056c74d81830ed2222a00ac03f152601a400a8aa114421bf440389b716aa26fc4c4914b0cfe1e2c5fa89b911da25ec5408dd7155a008c0268a6b01a236c429185250222219a011c6fd100e26dc5aa89bf1312452c33f878b1bae224c4708aad12b2225c4e1887d137223b44bd8023004a0dbc0b88299036e33b478c82f50eda0ad41e08c9e809b1bf440389b716aa26fc4c4914b0cfe1e2c6eb8aad1142270c43e89b911da25ec296804d06da06e491e90891f560b5c7a49142809b1bf440389b716aa26fc4c4914b0cfe1e2c6eb8aad137225ec4348e59123e153c37e8807136e2d544df89890cfe1e2c55f89b9088e1fa41c68835009a31c2069d3bd20f6034a07cc34d0ee212d2068c67f12863e9416b8aa114d610445218fbc80d301a442e8015007e288454984a10cfe0ddc535852101a101ce27584d480d300fc549867f0dfa2a84510807303fa192400a8807137e26dc4c48b55229601a439d86fd100e26dc5aa89bf131226e4476897b1442044407c8a6b02320c54195810f004d046633f86fd0f16452c5108611112e3a6c22340f98cfe1bf440389b716aa26fc4c4878b2296353407c41118cfe1bf416a81b1212a400c17a8b1d0d66047419640f98dfa201c4db8abf137219fc1198d8905a203e44a1406995262a8440389b716aa26fc4c4878b13724d4c2718d39106a053444b81110c2e0b446d98068822336cc11940db8fd20b845218fbd10e62ab46e9893b10ce12441e640b99d362392039c03f152619fc550865b141628849238649002a14b40ea825d137226fc4db89c312f623b443c898916aa21f406d873b1526282c32d8f19097619fc3c5914b0ece2884324852d022228d40398d4d0c2229ac18a832b08e60d72039c873133a1db41b682c12286422403980b9041d044608c83691d31036e549897b1e3212ec33f8aa10f16452c9a984e3153234e441a8f571e7a053411981110c2d00fe01f8a8a808f0b4c59e403f807e28841bb80150f3a001c4d180db025e04c40238a8103fa001c54c879d06ee201c4dc89c312f623b443e86af0d621bdc0d882d11d1a250c2908e9b031629ac1b7889d11160fac524404795021e741bb852d008e04c63848a4905a2227472a8a6a808f001c54c876b0ed207f41bb882f0da2201c4dc89c1138625ec4768d0710fa0b44746894303160dbc438888b10d222944908e9b03624254359804707e21304256813a825f001c4d1837714da28d408d852123262cfa08dc85d094229aa06dc03f1442196c0d080db06de2ca208cc36b1d69036e0d08a21000e268c32d8a0b1f2626e44bd86b311da26dc54c825d0ed61da41bb80150a5a21c444588a512420b445ed8e8d113652141f88e9b03ba49f2069ca35277a13d2034ce9b128500fe550803f1515018603087d880530c54014403f80d21c7401f8a21002a034c54080db1492116c4db8abf026a1ffc08c868d03b6459208cc45b136e2d546eb89c310fa2afc4dc899112f61c240fe8027066a2a6437b8119023604861c78eaa823307f43b489a917fe3ffc0b540db822e04d2069ca21007e01a400a80db14921c2440389b9136e2d5455f81310da229ac0698d4d13521a047ff925081b7046408b857e804f28d49de82d306c6038455c8e0b173a03d47cf8a87076e) (q (ReplayFast.packedGroup 6 0x3af403f91d28073029438887ff08fa2f4494485710f661a4c02a80590e823f342b586590509008e1f18019004602fc0118019001e00545108aa1020e14fc5498a6b14b6182c90b8bfb0302339c1c78391083e1b5c44b82b52485008e5508a211526008c063803b0272006400780151492296c381851b07d220244dc89b713862d744768b5510fa13a47c791230192225c45f88e1110e0db401c89f10186018201cc30102123162011c0c70072003c00a85710046286c50883e50e06201c4db8b5520f620d450e877f0d2a1dbc1978bd9012d008e5498061001e00ec0638139003200540338a49135227c43818bb3137226fc4db8d3d13122d5455f860f2246008c44b40c79526003c00a81070e4e145401d80191442018452d851b0272031c4f8880927ce0b444dc89b70ba63dec4a187d316ba2d541b6868b1f1e448c2a940c78af218a40bc80a9003619cc22584031306037a01dcaa1144200ec03040978e821ddc1d993d680772a4c01d8019001e00545248703100e26e44df89b7138623b44c48b55157e21f47c791230c22032444b88bf11c2030c4f880238c223e3c4d48c71106e0b4404b87d30045030e0fe8649016a019c4d48a5b09aa0b44760817480cf15f4394811100d2179c2f483ff01a100ee510800f002a006454980610076041c52d8a991012146c023c687093d00ee2bc87270a2a1a543b780c3249649cc3ae87dd007a13bc110847e80730f8c550803b0272006451a8a2115264ef4169803914921c0c40389b9136e23b448287d316aa3194023933b07323e3c0c480ef155d00e65108a3506c60b4c9de8a93007600640078015020e296c28d8f7b018e00e44f886290af20ed41db81790152019c3828a0b00360e9c06f8dc502c5031e5358387242d031631485790cf100ee1f1801900762a845108a9314921c0c51a8807137226dc476890516aa0e647c780d30c2215b203fc5e9162100ee00c807f1542003c2bc8015020e1c9c01d801914422a4c51a8a5b05a6146c9de836300720edc1da8f7b02ca0af44f880670e0a282c11d801b085a10a4201803d074a04cc13b81ed0382211a033c51b05a6201c57989b9136e019c72387d316aa1a2c43390ca81871c9c5f240bf954202f65498a6b14923424896403b94422a8401d8019152628d49de8a4905a61c0c40389b9136e24145aa8d6501da3e3c1cc8e0b0b5603bc06e8896807700ec00c807f954229ac9de9216807728845508015001e15e400c8a3505a6041c393851515264ef452d83630a3600e47cf83b7057a059433985f51cc22a643b7924b046900e648a89111746230c5aa88070da62ae200cc01907c500ce388853b0bd9009e2fa89dc8033005400c87110d26003c013803900760ccc082803309ae055c18a80d880670054019800d101226e45ae84d70b92197a01dc0390e224a2401d807f062a0c8c21f8bd701ea046401e407f8076007c94480330e221a4c03f803d018e016c05f80bd0186043c07f844d024e03143f7903a81870d741b280ff04e902fe0f88ed080ff1c44349850d0662035c1ae8f8501fe0a14018403ba5121c44349851501c2145494487110d2600ec00e821311c602f4142803101fe1134061835c80770034944803b007a10d403f876f17ae1de41ea403ba4760cc414b81ef057100e63888693007602fc19981050072135c0ab80d9864610ea01cc179020a0ccc01c87110a2a164c10a83c70ce647645eb8317087e036410684a702ad02fe01d8711251202fc07a803d018e0c8c21f8bd702330b1c3ed86690fb9031e94486930e2200f4063803301ae043c07f844d018a3dc43f785ed14a206341af410f8e221a4c5eb8235055624cc16382a70fde0df41ab40f58e221a4c286833101ae0386142843e81b30a1c13e40d78d260d741b280ff0875031e94480330e22031c01e81f1086a0c2c5eb8f7106461132063c7110a1a0cc406b80c7087d035e388842506ba03fc5eb40bfa51200ec38886930a2a164c10a80bf11c60a1405e843f00620f1c22680c38662129a05fc5930a2a1c4411d801b085e120401e81f1086a0b2436280d880671c4434987ff0656307c019890f017e041426b83d706461e543b7848a817f1c44349822d067500ce38880330d26307c19585830ffe434401e810509ae055c191843f26d2240a019c7ff062a15c49338542804f2a8451080190da2003c00a803314d628d49de802706c603847058ab91a9a0b4c5ce80f51f3e0edc15f89fb2196494445f80bf13e220244dc88ed011635747cd81a8817f29ac32480b5007605d42698a5a80773e1418a858913ea151c75e898f010a0d1a019c00f0032005438886930b0600cc4f88a35004e29241b182d30e1e3dec5798a5b00be0c547e640338ffe15f43d6843909e100661f18aa114422a4c00c850915310066549800f002a1dbc01d83ad0d2a3ff401e8139018600cc3248a5b14d64e5c4048bfb137226fc4db89c116ba24c45aa8abf116a448c44688731126258c4a0888100322924a2987031ece141c22783df290500660078015075a01842228a5b0c9207f405f801913e2197c4698ef90972176205fc515017d030e053869506560d7418b83230492018201dcaa107c6288401381fd00c100ce1f18aa1001e00540878033101226dc5aa8315005a2ffc8ba85f5131e0d742b282b88067) (ReplayFast.packedGroup 6 0x1c54c8687105e00fc0334097952601cc5058705003e00040038a990d0e28d41bb8d711d1e23f428d85211312296c5358097015d01ce00f8a930002001c54c8687146a0ddc03980990e524b6c16c80b114921c0c05b80c514e629aa062c85d0ffa189c67280c4816f296c063880a816327c41bb803f05ce29aa04cc9f1000e2a641bb8a8b0dfa02c401f8a4905b20e0440589b9137e26dc4d58e8d13122afc294810b013102c654586fd13e2001c54c8687105e019e0338a6a80e7003c5498001000e2a643438377064a01cc0ae81cd0e520bfc524818702060c4c5888a5b0b7202c2039c01f152600040038a990d0e28d41bb8a8b05b201cc52480b714d602bc52d80b18a363b245d94073801e0c9442e85150e6a164c11d801b141212041e782fd075629fc29e4025936e2afc6b8401f825a003c5408a93000202c44c98073039a1ca40128a49003e1c0c40689b713862afc43e92db05221512012c72913e2001c54c8a3506ee0b64066802514d6148431640cd94b62024063c51b06a901ce058899313e207f45408001000e2a6454983771516202437e89bf1386130c27f898910fa28d496d93eb06ce01ca058c00f15022a4c000800715321a1c1bb83250162073439482ff030e040c8b486cb14b60b3c1ee851b11ed02c6007804d152600040038a990d0e28d41bb8a8b0dfa201c4dc89b713862d7455f887d0162292409e806525424a741f783dd059e4b7c96d817c8163003c0dd8a5b0a3602c204cc2d91c720c7404c8aec818b003c2b885670e962f5c12a40c3a55e003a01fc62710ba00fa057c00f0b1221743fe8627253a159c6728bde812f003c5228515010e21749508a950e82025c780928a815b26ec27e40978c4e15c431b8cb91a55024e20984848003003c5508001025a2f9c9a98d4e810b296c5508a810aea1e046d7407fa93e038a012c00f072618d454f4017801e3d14268841c800300045498a3515422a2c535867f0dfa201c4dc89bf136e25ec5aa8bf51c162ae401185f525e21dfc9a9802514b64e5c92182df002d00960078315004a0ac4157864523fe1dcc5168ecd27d101b61e88a4880d32cb473440178dfa19fc4c4947105c2290c5008399002e0e1406d406785b2027440589b9137e26dc4a18989157e2fd4292852315be45f47ce839503ce2bb47de86dd1c561e0c2334061801e1614121405b872e0b645aa8abf1c1640045ce839f0c2d00060008a9315422a2c33f86fd146a19242a78807137226fc4db898916aa2afc1cc878b05b2382c73a839f1286079c2b04035801e07240df91fd094500062a78a93146a2a845458a81277a1bf433f82d903d2201c4dc89b7120a2d5455f8b81106a2e7483d839b1cea398c01a888d000208a446e88bd078a044c1238b4e80af0d347c8404d85de003a00cc3170d2a1dd415783ad08e90056195843f08ae11e2008c4d708e200f2007c3e30022006400780150d261c4442e879d008f1fec10187d1109d01063ce885d049e14540578a9711050066020800f1442001c00c4041801e004442e87fd0c4e2dac0078a21002221740eb8a3506c60b440038a990c4e0ddc00a8a930d0e010452d851b093e464c1468bb311d601b452482f513e21c9c7e58c37034e112c0bd80548083003c0268010807f145414580c502a648aa008c00f06ee0054008879d0ff60334209803f101226dc5fa8a6b210a2a0201fc015001e00440fb81db0e221e740e58809136e2afc33685448023003c510800700220066404837714d62a645498521008d00460078a21000e0ddc00a87fd00322a644c98a81152627c43438809093e26e44df89c10fd2146c294852711da262445a8a5b00b6010451a91750022007c52487030216015c2e485cd0b9e00fc0308a0b03ca3c2c93e40618e524e5201fc1a7007e3d0a02bc7031012270468388b5136e2afc4df898900ae0bac6c5403f87fe1af417b4011953e00fc02f8010807f1c9c2b98a9f080a3d1409984810a220ea200cc00f0ffa28840038377007e2a645498a0b05a21a1c38281e5047e127c4df89b70a36262455f8a5b003225aa01fc00f1442001c1bb801515322a045498687007e296c28d84fa807f0b440038a990e521ff41bb852d029215dc034840707fe0344020802b010a21d451a8eb123b204a401f405597ae379c018403fa2ea251a00cc31f08260254618400f95420f8c0078019007329ac4d4921680474ef48378a6a801f0f8c00a800f004600e402a803f0ffe18a4388890f156e00dc3498809136e2d5455080590efe1bc48af8b0e80b326a441a403f87c600540078023003200e402a803f0e2218a455b801f00b2016c10b8693101226e44db88ed16aa019c3b78bd70ef205dc03f877f0f7a018411c86c5074101fe07b8809136e2afc3ff81cb0de246fc0ed816306fe430c51040679d7a069c4d84061a3b246fc056938d012604ac550917b02c5016600a80230e220f8c55087ff0d2620244db8b55157e354c37881db08f6468418d403f8c5200dc38887ff0d2608242be8179015204fc2b492a30f4e00840c980df05264554099803f0ce9015600a871108fa1ffc3499289007a1f545e88eb90396434449980150e221a4c02a8779081239fa02ac01500771c440cd87dc80731c443ff86930ae21ecc01c86290ad605448df803b032e1fca01dc7110d26)))) (q (q (ReplayFast.packedGroup 6 0x5542ea8a9301ce407201ec00f1516006c5058f93136e2d544dc897b154206840008087007a022c2c4806f135241bc41a8a6b0a8e1dfc94e87410bce0f747a89109034e2f644d186b28117003c01e80871516006c5058f93136e2d544df8989154206840008a8113522acc5e58835106e29ac3bf85f5253a4a842bb83d31ea60d241a6936d1612124c877834e807b003c0438a8b0036282c7c989b716aa26fc4c48aa1034200042c6803d011626a48378835106e29ac3bf85f501a21d043a5936d17b2388c3f6817e8117000401e8a8b0036282c7c989b716aa01fe550811f150101be0078315283d019e877825308dd004600782e3014e004201ec00f010e1634a3d854906920d341fb80311ea2070c1a882228037003c05a800105c607f40338a8b154201bc52f8a5b0a36006c5248f6d0e1234849fd930f100a26e44db897b16aa2afc30889a9242e20d45ce80c101e622aa00dc00f00020b8c0378a5f15422a2c033832500361cd42c985151bde08ec01e82fd090200c41e78a9900720de426790f3068601fa037ca811542019c4d490aa80cf003c00082e315162a84037864914be016c52d8a99134600f45248f6d0e1220144dc89b712f62d5464086af0ed626a483d8a9300ce4e5c5358d2127f60bc201ecaa1007a08ec4d48a93082609ca037c00f009a2a8405a800105c60cd4540806f14921c2422d89b9136e270c4bd8b5d16aa2afc43e8dd7135234f45e58835173a4bc4038800d14b63f8419484bd222e175c80e815480df003c0268a811542000405a81bb14b626a440489b9136e270c5ae8b55157e027c43e8bff1bae2f2c41a8b9d154e17d403893530652029c28c40678e3a0cac2be848680b7003c17181ff014e10fc008c37100220abc0e24047801e029c12d87d70d4643bc3b8849480830b14007403f8ae21dda00bc01700ad00f6007871d1bde00f46ef806e8067003c26484c7016500963ff80a9087252749448de480471d743af82cd055e0c2404792b4801b03540074001804a29ac019800d06ee148400080230d261fec3ce81f70e22076c2a288ff11be011c1374033801a00945358023000220244db8bf50d261fec1bb879d1c32104c842804115010096000800d0046003c3ce87110396433c0524023946a000400682d915160ddc41786d1000e2a644d1802314921c24539880714d626e44db89c312f6250c55f887d0a36296c0128a0b036a151496d911d03c2077404a8e9b16fa2a041b3833e804b003c1bb8007134628d416c89b91286146c52d89c310fa26dc55f897b14d62a643ce8a8b105e1b4438e82570396046c2a2805d15024b6c27c857706ce04944c983ba8047001c4d183f3001e1e741bb851b0a42296c535891d113a009477b400d954228d40008023001a4ef416c803910121ffc273400d8002008c006871100e62a8451a93bd05b220244db8e3d16aa2afc27085f5157215143ff877f03b64bc421f8032801b000401187110d262a8451a93bd001a485c53587ff08623ae437a877f03b62ae44e888fb0a8900360118001001a296c5508a350da20b6401f858314d6202405092431c7a26e44db861316aa2afc04c90011cc6022c3478df8807f28d40008aa100460b649de88091c7a26dc28792f080472a8451a80010da22a2c9de803f14921c2440389b716aa2afc0118a5b00b6089404c405b800228d45508a8b007e2924384802314b6019c3248807136e2afc5aa86d105b202640d6805a80d3004c0a08f5b2059019e5508807136e2d547058a8125e2375c0744023801e28d45508a8b007e29243848807136e2d5470585f5138621f44dc897b277a0004033806900461ffc2b88567086e12ac02e4069801e192451a8a8b14921c2440389b7062a507c03489f080cf2a845ce8e0b15162a0497885fb1bae0d9c04b8a99134613e413d80b0807f2a849de8a350002031c01f8a5b0a36031490b8a6b1476268c55b85f51b4500fe0638aa1277a28d400080cd05b203445359103134600fc03340d1801e161438d85150f7e433c23580cb04121f8c07840cd9542329c54040c795422a2c51a80010da2031c0668583272e20244db8b55157e0b647b28098819b2a8451a8001101226dc5aa8abf1572382c3bf92f10a0a076c2a240c7946a000406380350051031e55080c725e238f2063c00f08be082408b8024818b146c5458a810bf6172c4048b4301d626e45c0868112360cdc4a1406980d2016a058c8871ca6102a023c85d008d02be02487b7057502ae0ed84130831026616c839720020e7c9284097801e1ffc3ca869b1c0e07e410e81cb05621c740c68b0680e7003c3498ef080df003c28a859302ba0c9400d82fd0902133c3be403d801e145438d8593064a006c11d92b1043e10ac01e949f08c100a600785150e3616143df90cf062a1d2c030941f0a8609640e180770052100403e90eb06660a1c5274067801e16143a58ddf00dd00f69449271007900d600785150e3616143df90cf14be0c5401485470e960184199887b006a09640f79289034a0b2c1418234807f003c28a871b0b0a1efc867803f00c24fa48fe91cd1e02083201fc00f0d36433c00681ef037e28140d282510c89009603b80aa803f202c4dc89b712862afc5fa82b68003025c54980731416007c0008a35007e29240128cbe807f27c45498a0b0e0a) (q (ReplayFast.packedGroup 6 0x11c1a492f48033022405c84b2802300b43f9400d80020044003800d1532022c42e844114da00640eb87ed15264e5c535803d0d0e01b2045c001005a003404580110142033454981f70e2223cc061915f0ef202c403e40cd80220ddc0508a6b0a422a042fb8001005a00340458a0b000e2a64382868703ca203448689bf136e1174524898917ea1e0c3c281490dc208f444b80b7083e0d12050ca81000200b4006808b141600440038a9906ee033452d851b0b9620244dc89bf13822d741fa89891a0e3d1c3108051014a2a4a028c705016e1a1c9f581e519b60b74370878309c900f62c9851501ae238c5eb8067007a05ec050867b02520142026c04d0a01037e026824c801f144c00740dd8aba003a06dc195001d036667c800e81af051c00740d5860a003a069c383001d0336113800e818f12ac00740c583ea003a061c14f001d017602e800e818325cc00740bd97ce003a05ac207001d02ce121800e8163040c00740af8b36003a046c08d001d02a61bd800e814703c400740a185ca003a04fc30f001d02669f4800e812f1d2c0074075809a01d2047c46f001d0226111800e810f2d440074085855a003a041c1ff001d01f67a8800e80f301f4007406f809a4072033d0ef001d0196878800e80a3377400740499736003a023c089001d00f6041800e80770c440074033861a003a016c2e3001d00ae1b9800e804b0dd40074023839e003a010c1c7001d006e0e6800e801b0004008800706ee20bc006885d14da075c00c82a914b62a2c54c8a9314d61bf464b84fd0a8226da00cc00f088221741718087283e49e47808469239a4cbc4248b92801b003c0008011000e0ddc1718a8b1532268c540800d14d620242fb8521137226fc4db89c112860fd44bd891b13122fd468382dd20da421411e84cb012a104c00a8a930ff61e74479801b04ae1c7400c82ed087a527c442401b8bee2a2c50581a1033e06d438d8a4919263a045634019801e021c3ce82e3037645ac174871d21de17b4911803304221f7200ac6fd0ab100360078a810022001c4d1800115322a2c1bb82e3001a2a4c1048a4908b626e45ae801500c9003600083350dfa201c4dc89bf138225ec5ae89891a0e4fac0068a5b0a36172c82c8d1f15560fd431083e70a56219c45d8050801b003c00082e3010e0034758903f14160f742668e6b1e3100560438eb1151e40fa008c00f00020b8c00d808b1542006400880150e22026401c82090042232c012401580222a8400a80bd001e2a4c0088aa100020b8c00d808b141602d42a7823f136e2d5430891231f1e223445689a9031e2b0c16e80a2802b003c00082e30036022c5058a930e0a004400c8aa10a2a00e411f89bf13124db43b780788023003c00c801b000201bc00a86930e2200ac7788010802b003c00c8aa100020b8c00d808b14162a4c382823f137e26240118a49002a13745354015801e0b8c045801526d9008e0078aa105c6022c023936d005a023a00cc00f15420004171801b0116282c54080190bf6008c524870f25d1008e007801b00020b8c0458a0b0032008c5498a811542052452d803908ee0512011c00f15021c14042814904ca2924535880d1982421a00cc00f00020b8c00d808b007a025c00c86930e2201cc0574019801e0004171801b0116282c01e8a490e1e20344db8b55137e262404b8049154226a49b688350d2a1dfc01140119196004200ac00f0032029c03380148023025c21f88af00220ff42524025801e1c4434982e30116307c2be87ff121e04fc0128791293e1e84499812317ae00ea04cc00f0d261c4477882e3010e3e1487780fc812f003c3b78bd706ea03fc04182e51bb9023e698800e8117003c19281cd030e030a03cc00f0e4e0574171869504c2020403c88e307f22d44925803101ee043203cc00f0ede1a547fe826110fd00ae393869300e600ac038c43f0021011e00785150b261c9c19583c705021fb44718ef1006100f6007804902ba0b8c01e876f0d2a011c05383f90046527c193924a807b003c024872702ba0b8c01586970d32078c1a88223271a443c8da949d21de3414125835a8057003c39388e31de243bc01880ff01060b94887401b809a02d400d8a0b151606845508f93137226dc4e18b5d16aa2afc43e803d14b601e47b6807113522e7441a802b0c22146c1d8921727f6030415193448057296c5248a0b1f2626dc5aa89b912f6022c5058f93136e2d5441b85f5106a1dfc5248abf137e262449889b912f600042be802b0ffe4dbc2b58413086e0254a4e84510642011c100829e805700049b6808f00560052045d39714d634849fd809680e3013452d8a49157e2d5455080b51502375c4d48bcb173a20d4038826d032101e601e8a5b1516006c5058f93136e2d544dc8aa1034202d404589a9173a20dc03c86110072182c1048a93224619fc0c7888d20b214c203cc04d14163e4c4db8b55106e17d441a877f157e493c28a859314b6270c43e89bf131226e45ae897b016a0f1c047820914d6402c04b8143197603041f38078812f192400085c900222a6464081b505e1023e0078a0b00020b8c549936d031e011c6ef80a7073a0254462408b809a00f452d8a8b0036282c7c989c310fa26dc55f8b5513722d7455080b500020cd45408dd713522f2c5ce8835013e01c419482090bae) (ReplayFast.packedGroup 6 0xefc4f9401f800600545498aa100060034000800500ee007c5498001000a282c0f2800d0d2a1dbc0408d27010e08640d38041013d007e54c8bb926d900663bf81db00f500560068001005a1c440028f8500e601dc0338031008e00ca009c00d000200b40b3838b051e0edc1b0801180be0312007c571012e00fa004c02f00460192002c01b0e5203540e88bd7008e01f2001c003000a29aa001c00d13e2002452d80010006001c40589b717ea2a641bb851b210213f46868a9314da2a02002c00d13e2002452d80010006001c40589c310fa0ddc28d8a9913720fd45ae897b13462a2c3fe84411502264c24c85cb0a06018c7a340039516002452d800d13e220244dc897b00062a646408015141606d4008888700d6003c28d8004802300645508809136e2d540018a99204e0162007c00d002a282c00780110012296c4f88809138621f44e088b513722d7477c80131492160c53589a92015006600a8a0b001e1924008800d13e220244e088b5136e2d544df8879154218441c88d4d106a20dc53580690b06292200acaa10012296c00689f1101226dc5aa80031532048454589b912f632044d189c310fa270445a8001066a07f44d48b9d106e13e400a889311c2221c0b684d4802b059c0a59479009900465508809136e2d540018c9c801f2a840048a5b001a27c440489b716aa000c54c8121151626e44bd8c811346270c43e89c11a0e22d454089931bae0d2c281800f1416224c556893d110e3aa42118ef8801f2a840fe89a9106a20dc3c4816a800b174c75640038e76002452d800d13e220244df893110f226e45ae89b715422a2c00080110c92003c28d81590006010c5498a6b0d361e5451d8a491eda4fec0028a0b08863afc209893f2142423c43440058012296c0088001001e146c0018a930e7620244db8aa1008629ac51d8f6d27f62a2c5248d2116aa184455f89b912f607f44d4925101e64002001c00914b600344f8880913722d7454580110002003c0ac851b154226dc5aa86110e76270c43e89c1116a2fd44df8989123625ec33f914b0f160324439889715562654494893b003229ac00a8a0b000a000c435838d07ce039c3b692348007146c00180450096013c2478535076202ec2da85c90af2145401340158002003c39d81fd002900660008335242e045483a4015901226e45ae8159138621f44d482db0a56039c2e980de801f01c4015800e8023000439d800914b6003440489c310fa26dc5aa8aa11502264c18c8dd7014e0044549801506fe01240338025055e040200ac83518264942008caa10012296c00689f11012270468389b716aa2a044c98bb71bae270c43e89bf131226e45ae897b151619fc8a580e5112621cc556854f11c224a40088a0b000a3bb41f68e43110e450c4af401183fa26a426a400f805a029c50a807080132a2c00689f1000200b419a80191532268c0048011002a1fec3ce8a6d1502264c40589b9136e27044e1897b17ea341c43e8d0d14d6413452a80dd01521a7405181fd0a06007c2fa8d2d10ae4a0c1bf856f076e0d84007401f82de3cb4026401580222a8401c801915320044550800d13e2201c4dc897b151600244db8b55002a282c0da801f0c9218444df89310ae226a406886eb17fe2e7452487890bea024c9b7401f801a27c440389b716aa18444e08d071502264c02d85fb1e5a409c25f401595421c744d4906f170220d4535821b15021dfc3ff81cb0196116402e40118012006454c800d13e20ddc0088aa114d620144db8b55157e2fd46a680151416007c4d480290dd602749279121173a29243c482dd082a2aba00fc3770269005600689f1001200640088a6b100a26dc5fa8abf06ee2a843688a9903fa26a418386eb013a448419080350f120b6c16e8a49082a07aa004c01913462a64545800d00022a4c02b803d002a29ac3fe84411502264c404806109fe26fc50580771312079466d8d890efe1e0c2098ae9003e17d42b7800923da021200fc9c11a0e00344f88a8b0986000419a816f10d201bc09d822e802b2a2c00689f10a42027464b801f137e26dc16d809105ba26245fa809b00290186000801900ae00f400689f11526268c54c8807137226fc4db898917ea4fac030885d03ae29ac290809d01362aac1fa855b05ba3ef2030c0010032015c01e8a93153200344f88807137e26249f589c310fa270468388b503fa2a2c19a8a8101f6264c26187fd09fe01342e7816f0bea17f42fc889311c224f426a8a1706fe0bac42b877f179d016e6d78a8080af00641bb803d9a7e2a8200cc00d13e200040168007154200f400c808914d6303c2bd4019807a001c550852d151600344f88a930cfe201c4df89b7138226245aa8bf5116a341c8a5878b0192227c49e80191416015c02d857b14d5016e5508a8b0ae226a45ff81e5031e17d482f8d8880af27c454089930bf605bc1fd801300e90066003803d15420004041807f23fa006453580bf0c16511403040198002020c8fe8007154215c44d48543012e20d46ef877f065e016a008c001001a1ffc00c80c700222cc402b869d00ce003a01ec001007a01b200cc7ff005a004406e80c70d3a0d4400c40898d361ffc05480c080db00b407c80a700ce023c4ba807880b702d4059803104a612ba01ec001001a00b402d808301f2029c033803106b2))) (q (q (ReplayFast.packedGroup 4 0xc01680a4800f002452d801f06ee000c0068001005a001c0078a6b0ffa002c2208bd7093200460128010801f002452d801f101626dc5fa8a9906ee146c0568a92801700344f8800914b6000400f80071016270c43e89c1116a26fc4c489b916ba2a645498377016e0b6c00187fd08822a0400985cb1e8e0f7402880d31415002600080231526000c00680051416002403b81e500ce00ac203877901b2003c0058a6a801f000c0008023000a002403384071526007c50581e5001a007454c868713e20ddc290809d03323f0c52484130e4e52d2005c00d13e2007c0018001015e003c00b809904c6069c04f40098002000c00f800d00ee00241bb802d018a01e402380210016036c1d1805280170ddc016835706b2097c02980370015008e003801f801a007c40589b716aa000c011869315421c444d48bff106a17d43bf8027226600e454087ff156e072c1498b0f03b6069c00d8218804f000c00f8023001a27c452d880b136e26a43888073157e000401680a514d60c1c04e843f0642408426b80aa804700344f8801f14b6202c4e1887d138222d44db8abf16aa26fc4c489b916ba2a4c5508003000200b44d4912318da2ffc0098835173a225c5568a990efe1a543b780bd075e0cbc505924f1586063c23687e705ba0d1404a829d0c36) (ReplayFast.packedGroup 3 0x1c002800303422a2c3848a4913522a8400689f10df600d42c18a6b00134e5c404809d136e2d5455f8bf5106a00641904007800a000c0d08a8b0e1229244d481fd154200344c98307150228ec4048a99136e270c5aa887d081a0484285400580060034000802d000e002c1bb8a930e0a1c0c5058a49000a006c52d80090076003c61c85cb20762a041d5844110ba1454046400f80160ddc28d80070002006c016800921fe00ea005c00700062a4c5508705141602f49a989a91689002600186fb000200ac0128054800f09ac001c00d0002007c1bb80070ff627c440589b717ea000c5358d0d08822a02001c001000e)) (q (ReplayFast.packedGroup 2 0xe0008007000a29b4540800d0f3a1fec1bb89f10006068454588090e1226dc5248abf17ea343453581d30cca033c0ed8857012a0dfc1904009802a0012003c00d000a001c55089f100061bec000802d014a29ac4d480150011001e5508005000600040d08a8b13521c2452480070016485c1598a6a8017) (ReplayFast.packedGroup 0 0xf8c0068005000200b4003837714da2a0400180090186296c5eb801124d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h27 h28 h32 h44 h58 h59 h61 h62 h64 h91 h105 h120 h122 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3050 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,Z4040,Z954,Z954⟩,Z1730,Z2388⟩,⟨⟨Z457,Z3351,Z457,Z457⟩,⟨(R u70 Z1091 70),(R (R Z4145 u62 62) u126 126),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1851,(R u57 Z2493 57)⟩,⟨⟨Z618,Z3579,Z618,Z618⟩,Z1298,Z2016,Z2651⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3783,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u32 (R u27 Z1535 27) 32),Z2258,Z2817⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3098,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z989,(R (R Z4061 u62 62) u126 126),Z989,Z989⟩,Z1763,Z2411⟩,⟨⟨(R u27 Z493 27),Z3413,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u7 Z1127 7),(R (R Z4167 u62 62) u126 126),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1892,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z653 6),Z3635,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u57 Z2076 57),Z2682⟩,⟨⟨(R u65 Z835 65),Z3823,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1575,Z2274,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3245,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z4106,Z1019,Z1019⟩,(R Z1797 u67 67),Z2431⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3470,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u32 Z1174 32),(R u70 Z1938 70),Z2580⟩,⟨⟨(R u7 Z695 7),Z3696,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u61 61),Z2161,Z2713⟩,⟨⟨Z875,Z3863,Z875,Z875⟩,(R u1 Z1644 1),(R (R Z2325 u105 105) u125 125),(R u120 Z2891 120)⟩⟩,⟨⟨⟨Z424,(R (R Z3313 u96 96) u126 126),Z424,Z424⟩,⟨(R Z1054 u69 69),Z4124,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1832,Z2468⟩,⟨⟨Z576,Z3545,Z576,Z576⟩,(R u57 Z1235 57),(R u7 Z1976 7),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3737,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2202,(R Z2750 u125 125)⟩,⟨⟨(R u27 Z903 27),Z4021,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1696,Z2359,(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z973 u28 28),Z4045,(R Z973 u28 28),(R Z973 u28 28)⟩,(R Z1741 u66 66),Z2393⟩,⟨⟨Z466,Z3373,Z466,Z466⟩,⟨(R u70 Z1099 70),Z4150,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1866,(R u57 Z2502 57)⟩,⟨⟨(R Z627 u69 69),Z3595,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1312,(R u120 Z2040 120),Z2661⟩,⟨⟨(R u1 Z798 1),Z3789,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u27 Z1539 27) 32),Z2262,Z2821⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z3102 u122 122),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z994,Z4080,Z994,Z994⟩,Z1774,Z2415⟩,⟨⟨Z507,Z3424,Z507,Z507⟩,(R u71 Z1142 71),(R Z1902 u69 69),Z2542⟩,⟨⟨(R u70 Z668 70),Z3651,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,(R u57 Z2083 57),(R u120 Z2686 120)⟩,⟨⟨Z847,Z3833,Z847,Z847⟩,(R (R Z1583 u91 91) u96 96),Z2285,Z2844⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3255,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1031,(R (R Z4111 u62 62) u126 126),Z1031,Z1031⟩,Z1803,Z2435⟩,⟨⟨Z559,Z3491,Z559,Z559⟩,(R u120 Z1196 120),(R u70 Z1946 70),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3710,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R (R Z2167 u105 105) u122 122),(R Z2725 u61 61)⟩,⟨⟨Z882,Z3875,Z882,Z882⟩,(R u1 Z1653 1),Z2329,(R u120 Z2896 120)⟩⟩,⟨⟨⟨Z433,Z3320,Z433,Z433⟩,⟨(R u6 Z1060 6),Z4129,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1837,Z2475⟩,⟨⟨Z580,Z3550,Z580,Z580⟩,(R u121 Z1260 121),(R u71 Z1991 71),Z2624⟩,⟨⟨Z746,Z3756,Z746,Z746⟩,Z1486,(R Z2218 u105 105),Z2759⟩,⟨⟨(R u27 Z916 27),Z4025,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1704,Z2368,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3084,Z141,Z141⟩,⟨Z978,Z4051,Z978,Z978⟩,(R Z1745 u66 66),Z2398⟩,⟨⟨(R Z472 u66 66),Z3380,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1105,Z4155,Z1105,Z1105⟩,(R Z1876 u5 5),Z2511⟩,⟨⟨(R u6 Z638 6),Z3614,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1320 u122 122),(R u120 Z2049 120),(R u120 Z2674 120)⟩,⟨⟨Z814,Z3803,Z814,Z814⟩,(R u32 Z1544 32),Z2266,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3231,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z999,Z4085,Z999,Z999⟩,Z1780,Z2420⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3433,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u71 Z1150 71),(R u6 Z1915 6),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3656,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1424 u91 91) u96 96),Z2126,(R u120 Z2690 120)⟩,⟨⟨Z854,Z3840,Z854,Z854⟩,(R u32 Z1595 32),(R Z2300 u61 61),Z2849⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3259 u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z4115,Z1037,Z1037⟩,(R Z1823 u44 44),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z566,Z3509,Z566,Z566⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1951 70),Z2594⟩,⟨⟨(R u71 Z717 71),Z3716,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,Z2183,Z2733⟩,⟨⟨(R Z892 u66 66),Z3883,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1673 65),Z2334,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3327,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1071 6),Z4134,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1841,Z2482⟩,⟨⟨(R Z601 u5 5),Z3568,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1277,(R u71 Z1999 71),Z2642⟩,⟨⟨(R u32 Z755 32),Z3760,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1506 u62 62),Z2250,(R u120 Z2782 120)⟩,⟨⟨Z931,(R (R Z4030 u62 62) u126 126),Z931,Z931⟩,(R Z1715 u2 2),(R Z2380 u126 126),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3088,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z982,Z4056,Z982,Z982⟩,Z1751,Z2406⟩,⟨⟨(R u27 Z480 27),Z3386,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1118 7),(R (R Z4160 u62 62) u126 126),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1884,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z647 6),Z3620,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1339 27),(R u57 Z2067 57),(R u120 Z2678 120)⟩,⟨⟨(R u65 Z828 65),Z3813,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1549,Z2270,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3236 u59 59) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4102,Z1003,Z1003⟩,Z1789,Z2425⟩,⟨⟨Z538,Z3443,Z538,Z538⟩,(R u71 Z1156 71),(R u6 Z1923 6),Z2570⟩,⟨⟨Z686,Z3666,Z686,Z686⟩,Z1449,(R (R Z2143 u44 44) u58 58),Z2697⟩,⟨⟨Z863,Z3859,Z863,Z863⟩,(R (R u32 Z1611 32) u64 64),Z2306,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u120 Z3295 120),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1045,Z4120,Z1045,Z1045⟩,Z1827,Z2463⟩,⟨⟨Z570,Z3519,Z570,Z570⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1965 7),Z2610⟩,⟨⟨(R u71 Z726 71),Z3722,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),(R (R Z2193 u44 44) u59 59),Z2742⟩,⟨⟨(R Z897 u66 66),Z4015,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u65 Z1685 65),(R Z2353 u62 62),(R u120 Z2906 120)⟩⟩,⟨⟨⟨Z450,Z3335,Z450,Z450⟩,⟨(R u6 Z1077 6),Z4140,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1847,Z2486⟩,⟨⟨Z610,Z3574,Z610,Z610⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z2004 71),Z2646⟩,⟨⟨Z772,Z3775,Z772,Z772⟩,(R (R Z1530 u96 96) u126 126),Z2254,(R u120 Z2791 120)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4036,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1722,Z2384,(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3052,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z957,Z4041,Z957,Z957⟩,Z1731,Z2389⟩,⟨⟨Z459,Z3352,Z459,Z459⟩,⟨(R u70 Z1093 70),Z4146,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1852,(R u57 Z2496 57)⟩,⟨⟨Z619,Z3589,Z619,Z619⟩,Z1306,Z2022,Z2655⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3784,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R u32 Z1536 32),Z2259,Z2818⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3099 u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,Z4062,Z990,Z990⟩,(R Z1768 u3 3),Z2412⟩,⟨⟨(R Z496 u3 3),Z3415,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u7 Z1129 7),Z1895,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z661 70),Z3641,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2078 57),Z2683⟩,⟨⟨(R u65 Z837 65),Z3824,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1576,Z2275,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3246,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z4107,Z1022,Z1022⟩,(R Z1798 u67 67),Z2432⟩,⟨⟨Z554,Z3477,Z554,Z554⟩,(R (R Z1186 u8 8) u56 56),(R u70 Z1940 70),Z2583⟩,⟨⟨(R u7 Z697 7),Z3701,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1455,(R (R Z2164 u105 105) u122 122),(R Z2721 u61 61)⟩,⟨⟨Z876,Z3864,Z876,Z876⟩,(R u1 Z1647 1),(R Z2326 u125 125),(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z425,Z3317,Z425,Z425⟩,⟨(R Z1055 u69 69),Z4125,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1833,Z2469⟩,⟨⟨Z577,Z3546,Z577,Z577⟩,(R u121 Z1249 121),(R u7 Z1977 7),(R Z2619 u59 59)⟩,⟨⟨Z735,Z3746,Z735,Z735⟩,(R u32 Z1482 32),Z2205,(R Z2751 u125 125)⟩,⟨⟨Z905,Z4022,Z905,Z905⟩,Z1698,Z2360,(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z975 u28 28),(R (R Z4046 u62 62) u126 126),(R Z975 u28 28),(R Z975 u28 28)⟩,(R Z1742 u66 66),Z2394⟩,⟨⟨(R Z468 u66 66),Z3375,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1100 70),(R (R Z4151 u62 62) u126 126),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1869,(R u57 Z2503 57)⟩,⟨⟨(R Z628 u69 69),Z3596,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1317 u122 122),(R u120 Z2043 120),Z2662⟩,⟨⟨(R u1 Z800 1),Z3791,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 (R u27 Z1540 27) 32),Z2263,Z2823⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3103,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z4082,Z995,Z995⟩,Z1775,Z2416⟩,⟨⟨Z513,Z3425,Z513,Z513⟩,(R u71 Z1144 71),Z1905,Z2548⟩,⟨⟨(R u70 Z670 70),Z3652,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,Z2086,Z2687⟩,⟨⟨Z849,Z3835,Z849,Z849⟩,(R Z1584 u96 96),Z2289,Z2845⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3256,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z4112,Z1032,Z1032⟩,Z1805,Z2437⟩,⟨⟨Z560,Z3495,Z560,Z560⟩,(R u120 Z1202 120),(R u70 Z1947 70),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3712,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R (R Z2168 u105 105) u122 122),(R Z2726 u61 61)⟩,⟨⟨Z884,Z3880,Z884,Z884⟩,(R u1 Z1656 1),Z2330,(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R u6 Z1063 6),(R (R Z4130 u62 62) u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1838,Z2476⟩,⟨⟨Z590,Z3563,Z590,Z590⟩,(R u121 Z1261 121),(R u71 Z1993 71),Z2625⟩,⟨⟨(R u32 Z749 32),Z3757,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1487,(R Z2219 u105 105),Z2760⟩,⟨⟨(R Z921 u3 3),Z4026,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1705,(R Z2376 u126 126),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3085,Z161,Z161⟩,⟨Z979,Z4052,Z979,Z979⟩,Z1746,Z2399⟩,⟨⟨(R Z473 u66 66),Z3382,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1110,(R (R Z4156 u62 62) u126 126),Z1110,Z1110⟩,Z1880,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z641 6),Z3615,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1321 u122 122),(R u120 Z2051 120),Z2675⟩,⟨⟨(R u65 Z821 65),Z3809,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1545 27),Z2267,(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4087,Z1000,Z1000⟩,Z1783,Z2421⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3434,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u71 Z1152 71),(R u6 Z1918 6),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3658,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2138 u44 44) u58 58),(R u120 Z2691 120)⟩,⟨⟨Z856,Z3841,Z856,Z856⟩,(R u32 Z1601 32),(R Z2301 u61 61),Z2850⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3260 u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z4116,Z1039,Z1039⟩,(R Z1824 u44 44),(R Z2459 u64 64)⟩,⟨⟨Z567,Z3512,Z567,Z567⟩,(R u57 Z1223 57),Z1952,Z2595⟩,⟨⟨(R u71 Z720 71),Z3718,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1471,Z2185,Z2736⟩,⟨⟨(R Z894 u66 66),Z3884,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u65 Z1676 65),Z2336,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3328,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1073 6),Z4137,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1842,Z2483⟩,⟨⟨(R Z602 u5 5),Z3569,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1286,(R u71 Z2000 71),Z2643⟩,⟨⟨(R u32 Z758 32),Z3762,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1512,Z2251,(R u120 Z2783 120)⟩,⟨⟨Z937,Z4031,Z937,Z937⟩,(R Z1716 u2 2),(R Z2381 u126 126),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3095,Z187,Z187⟩,⟨Z985,Z4057,Z985,Z985⟩,Z1752,Z2408⟩,⟨⟨Z481,Z3388,Z481,Z481⟩,⟨(R u7 Z1120 7),Z4161,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z648 6),Z3627,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 Z2070 57),(R u120 Z2679 120)⟩,⟨⟨(R u65 Z830 65),Z3816,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2271,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3237 u59 59) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4103,Z1004,Z1004⟩,(R Z1794 u67 67),Z2427⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3445,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1158,(R u6 Z1924 6),Z2573⟩,⟨⟨(R u7 Z688 7),Z3670,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),Z2154,Z2700⟩,⟨⟨(R Z866 u2 2),Z3860,(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2311,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3296,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1048,(R (R Z4121 u62 62) u126 126),Z1048,Z1048⟩,Z1828,Z2464⟩,⟨⟨Z572,Z3521,Z572,Z572⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1967 7),Z2613⟩,⟨⟨(R u71 Z727 71),Z3724,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R (R Z2194 u44 44) u59 59),Z2745⟩,⟨⟨Z898,Z4016,Z898,Z898⟩,(R Z1687 u105 105),(R Z2355 u62 62),(R u120 Z2907 120)⟩⟩,⟨⟨⟨Z451,Z3337,Z451,Z451⟩,⟨Z1079,Z4141,Z1079,Z1079⟩,Z1848,Z2487⟩,⟨⟨Z612,Z3575,Z612,Z612⟩,(R (R Z1295 u28 28) u58 58),Z2005,Z2647⟩,⟨⟨Z778,Z3776,Z778,Z778⟩,(R (R Z1531 u96 96) u126 126),Z2255,(R u120 Z2792 120)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4037,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1724,Z2385,(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z963,Z4042,Z963,Z963⟩,Z1733,Z2390⟩,⟨⟨Z460,Z3353,Z460,Z460⟩,⟨(R u70 Z1095 70),Z4147,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1854,(R u57 Z2497 57)⟩,⟨⟨Z622,Z3591,Z622,Z622⟩,Z1307,(R (R Z2034 u8 8) u56 56),Z2656⟩,⟨⟨Z792,Z3786,Z792,Z792⟩,(R u32 Z1537 32),Z2260,Z2819⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3100 u122 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z4078,Z992,Z992⟩,(R Z1769 u3 3),Z2413⟩,⟨⟨Z501,Z3417,Z501,Z501⟩,(R u7 Z1130 7),(R Z1900 u69 69),Z2537⟩,⟨⟨(R u70 Z664 70),Z3642,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,(R u57 Z2080 57),(R u120 Z2684 120)⟩,⟨⟨Z840,Z3825,Z840,Z840⟩,(R (R Z1581 u91 91) u96 96),Z2276,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3247,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),Z4108,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1799,Z2433⟩,⟨⟨Z556,Z3479,Z556,Z556⟩,Z1190,(R u70 Z1941 70),Z2586⟩,⟨⟨(R u7 Z700 7),Z3707,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,(R Z2165 u105 105),(R Z2722 u61 61)⟩,⟨⟨Z878,Z3866,Z878,Z878⟩,(R u1 Z1649 1),(R (R Z2327 u105 105) u125 125),(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z428,Z3318,Z428,Z428⟩,⟨(R Z1056 u69 69),Z4126,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1834,Z2472⟩,⟨⟨Z578,Z3547,Z578,Z578⟩,(R u121 Z1251 121),(R u7 Z1978 7),(R Z2620 u59 59)⟩,⟨⟨Z739,Z3749,Z739,Z739⟩,(R u32 Z1483 32),Z2214,(R Z2752 u125 125)⟩,⟨⟨(R u27 Z907 27),Z4023,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1699,Z2362,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z976 u28 28),Z4047,(R Z976 u28 28),(R Z976 u28 28)⟩,(R Z1743 u66 66),Z2395⟩,⟨⟨(R Z469 u66 66),Z3376,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1102 70),Z4152,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1874 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z633,Z3602,Z633,Z633⟩,(R Z1318 u122 122),(R u120 Z2045 120),Z2663⟩,⟨⟨(R u1 Z804 1),Z3792,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R u27 Z1541 27) 32),Z2264,Z2824⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3104 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z997,Z4083,Z997,Z997⟩,Z1777,Z2418⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3427,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u71 Z1146 71),(R u6 Z1909 6),Z2557⟩,⟨⟨(R u70 Z673 70),Z3653,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1422 u91 91) u96 96),Z2117,Z2688⟩,⟨⟨Z850,Z3837,Z850,Z850⟩,(R (R Z1585 u91 91) u96 96),(R Z2297 u61 61),Z2846⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3257,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1034,Z4113,Z1034,Z1034⟩,Z1806,Z2439⟩,⟨⟨Z562,Z3505,Z562,Z562⟩,(R (R Z1210 u72 72) u96 96),(R u70 Z1949 70),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3713,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1465,(R Z2169 u122 122),Z2729⟩,⟨⟨Z886,Z3881,Z886,Z886⟩,Z1661,Z2331,(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z437,Z3323,Z437,Z437⟩,⟨(R u6 Z1065 6),Z4131,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1839,Z2477⟩,⟨⟨Z596,Z3564,Z596,Z596⟩,(R Z1263 u91 91),(R u71 Z1994 71),Z2630⟩,⟨⟨(R u32 Z751 32),Z3758,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1492 32),(R Z2220 u105 105),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z925,Z4027,Z925,Z925⟩,Z1707,(R Z2378 u126 126),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3086,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z980,Z4053,Z980,Z980⟩,Z1748,Z2401⟩,⟨⟨Z474,Z3384,Z474,Z474⟩,⟨(R u7 Z1113 7),Z4157,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z642 6),Z3616,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1334 27),(R u120 Z2054 120),Z2676⟩,⟨⟨(R u65 Z824 65),Z3810,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1546 27),Z2268,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1001,(R (R Z4088 u62 62) u126 126),Z1001,Z1001⟩,Z1784,Z2422⟩,⟨⟨Z527,Z3437,Z527,Z527⟩,(R u71 Z1153 71),(R u6 Z1920 6),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3663,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,(R (R Z2140 u44 44) u58 58),(R u120 Z2692 120)⟩,⟨⟨Z858,Z3854,Z858,Z858⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2302 u61 61),Z2858⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z3261 u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1041,Z4117,Z1041,Z1041⟩,(R Z1825 u44 44),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z568,Z3515,Z568,Z568⟩,(R u57 Z1225 57),Z1958,Z2601⟩,⟨⟨(R u71 Z721 71),Z3719,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1475,Z2188,Z2738⟩,⟨⟨(R Z895 u66 66),Z3885,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u65 Z1679 65),Z2340,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3331,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1074 6),(R (R Z4138 u62 62) u126 126),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1843,Z2484⟩,⟨⟨Z607,Z3570,Z607,Z607⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z2002 71),Z2644⟩,⟨⟨(R Z761 u8 8),Z3763,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1513,Z2252,Z2785⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4032,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1720,Z2382,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3096,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z986,Z4058,Z986,Z986⟩,Z1754,Z2409⟩,⟨⟨(R u27 Z484 27),Z3390,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1122 7),(R (R Z4165 u62 62) u126 126),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z650 6),Z3632,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 Z2072 57),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z832 65),Z3817,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1552 27),Z2272,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3243,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1011,Z4104,Z1011,Z1011⟩,(R Z1795 u67 67),Z2429⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3446,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1163,(R u6 Z1925 6),Z2577⟩,⟨⟨(R u7 Z691 7),Z3689,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),Z2156,Z2703⟩,⟨⟨Z872,Z3861,Z872,Z872⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2317,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R Z417 u105 105),(R u120 Z3298 120),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1051 u69 69),Z4122,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1829,Z2466⟩,⟨⟨Z574,Z3524,Z574,Z574⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1968 7),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3733,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),(R (R Z2195 u44 44) u59 59),(R Z2747 u125 125)⟩,⟨⟨(R u27 Z900 27),Z4018,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1693,Z2356,(R u120 Z2908 120)⟩⟩,⟨⟨⟨Z453,Z3339,Z453,Z453⟩,⟨(R u70 Z1086 70),Z4142,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1849,Z2488⟩,⟨⟨Z613,Z3577,Z613,Z613⟩,Z1296,Z2011,Z2649⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3778,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R (R Z1533 u96 96) u126 126),Z2256,(R Z2804 u126 126)⟩,⟨⟨Z951,Z4038,Z951,Z951⟩,Z1725,Z2386,(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z964,Z4043,Z964,Z964⟩,Z1736,Z2392⟩,⟨⟨Z463,Z3372,Z463,Z463⟩,⟨(R u70 Z1097 70),Z4148,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,(R u57 Z2499 57)⟩,⟨⟨Z625,Z3593,Z625,Z625⟩,Z1309,(R (R Z2035 u8 8) u56 56),Z2657⟩,⟨⟨(R u1 Z795 1),Z3787,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1538 32),Z2261,Z2820⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3101 u122 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z993,Z4079,Z993,Z993⟩,Z1773,Z2414⟩,⟨⟨Z504,Z3422,Z504,Z504⟩,(R u71 Z1139 71),(R Z1901 u69 69),Z2541⟩,⟨⟨(R u70 Z667 70),Z3645,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,(R u57 Z2081 57),(R u120 Z2685 120)⟩,⟨⟨Z845,Z3830,Z845,Z845⟩,(R (R Z1582 u91 91) u96 96),Z2280,Z2843⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3254,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1027 u5 5),Z4110,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1800,Z2434⟩,⟨⟨Z557,Z3488,Z557,Z557⟩,(R u120 Z1193 120),(R u70 Z1944 70),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3708,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,(R (R Z2166 u105 105) u122 122),Z2723⟩,⟨⟨Z880,Z3868,Z880,Z880⟩,(R u1 Z1650 1),(R (R Z2328 u105 105) u125 125),(R u120 Z2894 120)⟩⟩,⟨⟨⟨Z431,Z3319,Z431,Z431⟩,⟨Z1057,Z4127,Z1057,Z1057⟩,Z1836,Z2474⟩,⟨⟨Z579,Z3548,Z579,Z579⟩,(R u121 Z1252 121),(R u71 Z1988 71),Z2623⟩,⟨⟨(R u32 Z745 32),Z3754,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1484 32),(R Z2217 u105 105),Z2753⟩,⟨⟨(R u27 Z913 27),Z4024,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1701,Z2366,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3083,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z977 u28 28),Z4049,(R Z977 u28 28),(R Z977 u28 28)⟩,(R Z1744 u66 66),Z2396⟩,⟨⟨(R Z471 u66 66),Z3378,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1103 70),Z4153,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1875 u5 5),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z635 6),Z3613,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1319 u122 122),Z2048,Z2667⟩,⟨⟨(R u1 Z806 1),Z3801,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1543 32),Z2265,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3211,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4084,Z998,Z998⟩,Z1778,Z2419⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3432,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u71 Z1148 71),(R u6 Z1912 6),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3654,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1423 u91 91) u96 96),Z2124,Z2689⟩,⟨⟨Z852,Z3839,Z852,Z852⟩,(R u32 Z1589 32),(R Z2299 u61 61),Z2847⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z3258 u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z4114,Z1035,Z1035⟩,(R Z1820 u44 44),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z563,Z3508,Z563,Z563⟩,Z1216,(R u70 Z1950 70),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3715,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1466,Z2170,Z2730⟩,⟨⟨Z889,Z3882,Z889,Z889⟩,(R u65 Z1670 65),Z2333,(R u120 Z2900 120)⟩⟩,⟨⟨⟨Z440,Z3325,Z440,Z440⟩,⟨(R u6 Z1069 6),Z4132,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1840,Z2480⟩,⟨⟨Z599,Z3566,Z599,Z599⟩,Z1269,(R u71 Z1997 71),Z2641⟩,⟨⟨Z752,Z3759,Z752,Z752⟩,(R u32 Z1493 32),(R Z2222 u105 105),(R u120 Z2780 120)⟩,⟨⟨Z928,Z4029,Z928,Z928⟩,Z1710,(R Z2379 u126 126),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3087,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z981,Z4055,Z981,Z981⟩,Z1749,Z2404⟩,⟨⟨(R u27 Z477 27),Z3385,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1116 7),Z4159,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z644 6),Z3619,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1336 27),(R Z2059 u72 72),Z2677⟩,⟨⟨(R u65 Z826 65),Z3811,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1547 27),Z2269,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4089,Z1002,Z1002⟩,Z1786,Z2424⟩,⟨⟨Z528,Z3439,Z528,Z528⟩,(R u71 Z1155 71),(R u6 Z1921 6),(R Z2567 u58 58)⟩,⟨⟨Z682,Z3665,Z682,Z682⟩,Z1440,(R (R Z2141 u44 44) u58 58),Z2693⟩,⟨⟨Z860,Z3858,Z860,Z860⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2304,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z3263 u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z4118,Z1043,Z1043⟩,Z1826,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z569,Z3517,Z569,Z569⟩,(R u57 Z1226 57),(R u7 Z1962 7),Z2606⟩,⟨⟨(R u71 Z723 71),Z3721,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),(R (R Z2191 u44 44) u59 59),Z2739⟩,⟨⟨(R Z896 u66 66),Z3886,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u65 Z1682 65),Z2342,(R u120 Z2905 120)⟩⟩,⟨⟨⟨Z448,Z3333,Z448,Z448⟩,⟨(R u6 Z1076 6),Z4139,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1846,Z2485⟩,⟨⟨Z609,Z3572,Z609,Z609⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z2003 71),Z2645⟩,⟨⟨Z769,Z3773,Z769,Z769⟩,(R (R Z1529 u96 96) u126 126),Z2253,Z2786⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4034,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1721,Z2383,(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3097,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z988,Z4060,Z988,Z988⟩,Z1760,Z2410⟩,⟨⟨(R u27 Z490 27),Z3412,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u7 Z1126 7),Z4166,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1890,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z651 6),Z3633,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u57 Z2074 57),Z2681⟩,⟨⟨(R u65 Z834 65),Z3821,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1553 27),Z2273,(R u120 Z2838 120)⟩⟩,⟨⟨⟨Z368,Z3244,Z368,Z368⟩,⟨Z1013,Z4105,Z1013,Z1013⟩,(R Z1796 u67 67),Z2430⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3469,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u32 Z1168 32),(R u70 Z1935 70),Z2579⟩,⟨⟨(R u7 Z694 7),Z3690,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1452 u61 61),Z2158,Z2704⟩,⟨⟨Z873,Z3862,Z873,Z873⟩,Z1640,(R (R Z2323 u105 105) u125 125),(R u120 Z2890 120)⟩⟩,⟨⟨⟨Z421,(R u120 Z3307 120),Z421,Z421⟩,⟨(R Z1053 u69 69),Z4123,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1830,Z2467⟩,⟨⟨Z575,Z3531,Z575,Z575⟩,(R u57 Z1234 57),(R u7 Z1974 7),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3735,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),Z2201,(R Z2748 u125 125)⟩,⟨⟨Z902,Z4020,Z902,Z902⟩,Z1695,Z2357,(R u120 Z2909 120)⟩⟩,⟨⟨⟨Z454,Z3341,Z454,Z454⟩,⟨(R u70 Z1089 70),Z4144,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1850,(R u57 Z2490 57)⟩,⟨⟨Z616,Z3578,Z616,Z616⟩,Z1297,Z2013,Z2650⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3780,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1534,Z2257,Z2806⟩,⟨⟨Z952,Z4039,Z952,Z952⟩,Z1727,Z2387,(R u121 Z3039 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
