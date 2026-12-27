import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1144045712696983758) (lf 286739) (lf 286739)) (node (lf 89462576903014139050622984) (lf 3473779) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808194401632412) (lf 136903762026649)) (node (node (lf 99516339658901) (lf 1153061708850118846) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 128654940913716) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545760) (lf 140202833862815)) (node (node (lf 981886983818403986) (lf 3490077) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 29140480991253) (lf 1867876) (lf 29140480991253) (lf 29140480991253)) (lf 57729796874309) (lf 128108474425509)) (node (node (lf 1335331) (lf 3211591) (lf 1335331) (lf 1335331)) (lf 1116998273120665752) (lf 6376005711) (lf 1049465172316979368))) (node (node (node (lf 630813) (lf 139654621749478) (lf 630813) (lf 630813)) (node (lf 97318121808009) (lf 3441021) (lf 97318121808009) (lf 97318121808009)) (lf 69823216705567) (lf 14967070923)) (node (node (lf 10604445847) (lf 1157564758855778496) (lf 10604445847) (lf 10604445847)) (node (lf 4228243495) (lf 139650460008506) (lf 4228243495) (lf 4228243495)) (lf 15235342531) (lf 15101321377)) (node (node (lf 12684861589) (lf 3309863) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163456660) (lf 138555109113976) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107668906121) (lf 61029808365639)) (node (node (lf 12013887651) (lf 3375445) (lf 12013887651) (lf 12013887651)) (lf 103916399583387) (lf 16040714439) (lf 131407411962027))) (node (node (node (lf 1543675923) (lf 1153058410315186360) (lf 1543675923) (lf 1543675923)) (node (lf 58827026571307) (lf 116558433779736) (lf 58827026571307) (lf 58827026571307)) (lf 1144019321196232862) (lf 15101239453)) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (node (lf 26941189365801) (lf 126457259802696) (lf 26941189365801) (lf 26941189365801)) (lf 125907571876035) (lf 7181475939)) (node (node (lf 12819112095) (lf 3309873) (lf 12819112095) (lf 12819112095)) (lf 3825639449) (lf 129206509478091) (lf 135805726941351)) (node (node (lf 99517413499043) (lf 3318163) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 6107603027) (lf 13429720636300764741676))) (node (node (node (lf 1220629) (lf 2089087) (lf 1220629) (lf 1220629)) (node (lf 129205167022243) (lf 123156577386536) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744829) (lf 8523620447)) (node (node (lf 50031738740763) (lf 3490067) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187619) (lf 125358956118106) (lf 3557187619) (lf 3557187619)) (lf 56630151028807) (lf 15772442787)) (node (node (lf 10625612834976808796184) (lf 3522875) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 66524816023577) (lf 5436448837) (lf 66527500738633)) (node (node (lf 3154452519) (lf 3457383) (lf 3154452519) (lf 3154452519)) (lf 139101174472891) (lf 119311307415701) (lf 69826438324327)))) (node (node (node (node (lf 1597587) (lf 1144045712428351662) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 3375481) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356244527) (lf 136903761928345)) (node (node (lf 810733705035423890) (lf 141304359002361) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685025453) (lf 139650057355316) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 1008928926708908190)) (node (node (lf 4093878299) (lf 3277089) (lf 4093878299) (lf 4093878299)) (node (lf 11363464594523139899412) (lf 128658296356966) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12101532530700077006856) (lf 130307766132901)) (node (node (lf 2886000675) (lf 3408201) (lf 2886000675) (lf 2886000675)) (lf 34638576115739) (lf 7449731147) (lf 61030211084387))) (node (node (node (lf 1679517) (lf 25233924152) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 3359103) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405487) (lf 122060489179290)) (node (node (lf 18143619768329) (lf 3195139) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (lf 46734143692867) (lf 141302345490593)) (node (node (lf 2214846491) (lf 3522857) (lf 2214846491) (lf 2214846491)) (lf 4228276263) (lf 8560262138234951729288) (lf 13208364209916567371846)) (node (node (lf 55528088969251) (lf 3490133) (lf 55528088969251) (lf 55528088969251)) (lf 102816351084699) (lf 53331750412365) (lf 1071986469458690218))) (node (node (node (lf 1812127763) (lf 2072701) (lf 1812127763) (lf 1812127763)) (node (lf 58827831894059) (lf 126454038577176) (lf 58827831894059) (lf 58827831894059)) (lf 35738356260897) (lf 16980287645)) (node (node (lf 119309428007061) (lf 3178765) (lf 119309428007061) (lf 119309428007061)) (node (lf 1369121227842879528) (lf 138551887888456) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 117111747322053) (lf 6913024067)) (node (node (lf 14966579355) (lf 3473717) (lf 14966579355) (lf 14966579355)) (lf 8120705081) (lf 120410416439491) (lf 9076870068535266394278)) (node (node (lf 125905692598437) (lf 3440993) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977629) (lf 680003) (lf 130307900350637))) (node (node (node (lf 46732801122323) (lf 210015244501054) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 1376296) (lf 1417261) (lf 1417261)) (lf 106115691323553) (lf 6376087631)) (node (node (lf 10404369013426501156891) (lf 3227925) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 417811) (lf 136354072559706) (lf 417811) (lf 417811)) (lf 6912860231) (lf 57731139264549)) (node (node (lf 123705863954589) (lf 3244351) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184565) (lf 13758980293) (lf 136904835916005)) (node (node (lf 6912598055) (lf 3457387) (lf 6912598055) (lf 6912598055)) (lf 139100906021037) (lf 5570617367) (lf 69826438324271)))) (node (node (node (node (lf 40134926082057) (lf 203416228479026) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 3473785) (lf 92919941079177) (lf 92919941079177)) (lf 4362592287) (lf 1117015867454455960)) (node (node (lf 1237015) (lf 141304358969537) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 5033746499) (lf 1843297)) (node (node (lf 10478020867438799962132) (lf 3457315) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 99517816152213) (lf 139653412798566) (lf 99517816152213) (lf 99517816152213)) (lf 128107668906183) (lf 1062977070778040484)) (node (node (lf 87650737709102135901454371) (lf 3244363) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11584834534455804051482) (lf 14027448523) (lf 61030076801099))) (node (node (node (lf 647199) (lf 141303956299961) (lf 647199) (lf 647199)) (node (lf 128105521160329) (lf 3473791) (lf 128105521160329) (lf 128105521160329)) (lf 140200686117023) (lf 15101288605)) (node (node (lf 10330428900450345598984) (lf 3293443) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11745452199) (lf 1572928) (lf 11745452199) (lf 11745452199)) (lf 46734412161093) (lf 17248821457)) (node (node (lf 2080595991) (lf 3260715) (lf 2080595991) (lf 2080595991)) (lf 1396149973103820838) (lf 50033081294923) (lf 13208364209366475784230)) (node (node (lf 55528894308389) (lf 3424599) (lf 55528894308389) (lf 55528894308389)) (lf 846779546229620890) (lf 1513262256791076940) (lf 1941613))) (node (node (node (lf 82814444134824463330082835) (lf 208915598770236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816082665643) (lf 138548666662936) (lf 102816082665643) (lf 102816082665643)) (lf 96716463925156082222497824) (lf 1135030266031079580)) (node (node (lf 7969714099905612644488) (lf 3293453) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751783081) (lf 125358553464916) (lf 106114751783081) (lf 106114751783081)) (lf 954875284611965122) (lf 15504023779)) (node (node (lf 8191210140627843104918) (lf 3408183) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953542185) (lf 981897982156300482) (lf 9076870067985174806694)) (node (node (lf 1026915284316102818) (lf 3391845) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570810925) (lf 1744981) (lf 139104127590573))) (node (node (node (lf 46732801187861) (lf 141304358953151) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (lf 106115557171361) (lf 69825364451359)) (node (node (lf 120407060603027) (lf 3408153) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170915) (lf 126458870415456) (lf 12148170915) (lf 12148170915)) (lf 127007486189767) (lf 59930430971973)) (node (node (lf 106113677893785) (lf 3440961) (lf 106113677893785) (lf 106113677893785)) (lf 106115288604825) (lf 1712333) (lf 136904835915945)) (node (node (lf 127005338443943) (lf 3162479) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472885) (lf 188021991850006) (lf 13503584176538449985582)))) (node (node (node (node (lf 110512261243017) (lf 16510632114) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 3219847) (lf 101716168335497) (lf 101716168335497)) (lf 4228341807) (lf 1558297154224275482)) (node (node (lf 188435) (lf 141304224555201) (lf 188435) (lf 188435)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 13356277955) (lf 1585320401457250336)) (node (node (lf 1286299) (lf 3309861) (lf 1286299) (lf 1286299)) (node (lf 846777897163571364) (lf 139653681234026) (lf 846777897163571364) (lf 846777897163571364)) (lf 128107668906181) (lf 1892455)) (node (node (lf 15235063971) (lf 3211601) (lf 15235063971) (lf 15235063971)) (lf 105016045559979) (lf 13893198023) (lf 131407546245291))) (node (node (node (lf 1695903) (lf 141303956185273) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 98966247473176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1144019871287689390) (lf 16980336845)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (lf 11953868503918762827842) (lf 141302345375905)) (node (node (lf 6375596055) (lf 3440943) (lf 6375596055) (lf 6375596055)) (lf 1396149972701069334) (lf 12175328513094859710530) (lf 131407277777063)) (node (node (lf 10773348927599370608674) (lf 3359067) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 35738222026797) (lf 114912791199944) (lf 68726792478797))) (node (node (node (lf 10403111059) (lf 141304224653501) (lf 10403111059) (lf 10403111059)) (node (lf 129205167038635) (lf 105564391079976) (lf 129205167038635) (lf 129205167038635)) (lf 11806208974138999439392) (lf 53332690034767)) (node (node (lf 7969822190145161560200) (lf 3244303) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105564995961000) (lf 136353669906516) (lf 105564995961000) (lf 105564995961000)) (lf 1026937276964864197) (lf 15772475619)) (node (node (lf 35736342732825) (lf 3522871) (lf 35736342732825) (lf 35736342732825)) (lf 66524279119913) (lf 1679437) (lf 57731273498665)) (node (node (lf 1368103) (lf 3539301) (lf 1368103) (lf 1368103)) (lf 95509714816837451367415836) (lf 1531270608053633044) (lf 1135037413930401964))) (node (node (node (lf 117108257235091) (lf 140204310388927) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 119858847760436) (lf 7315234853) (lf 7315234853)) (lf 141300197728417) (lf 123710025195727)) (node (node (lf 120409073901723) (lf 3162395) (lf 120409073901723) (lf 120409073901723)) (node (lf 837768498751226002) (lf 138553498501216) (lf 837768498751226002) (lf 837768498751226002)) (lf 126457663258823) (lf 13134550210374361710628)) (node (node (lf 864779649745649816) (lf 3178821) (lf 864779649745649816) (lf 864779649745649816)) (lf 864792845361676440) (lf 1941709) (lf 128108474212521)) (node (node (lf 126455515512999) (lf 3482023) (lf 126455515512999) (lf 126455515512999)) (lf 139100905971869) (lf 136904298930389) (lf 140203773485263))))) (node (node (node (node (node (lf 548883) (lf 1144045712696983726) (lf 548883) (lf 548883)) (node (lf 89464347826477860678582308) (lf 3506547) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298023808193998979228) (lf 136904298930377)) (node (node (lf 117108525703317) (lf 1153061708849987774) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992683) (lf 1474612) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595480224) (lf 140202699612367)) (node (node (lf 1286173) (lf 3178785) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608782372) (lf 136354743648356) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12101532530700077023300) (lf 130307497681093)) (node (node (lf 2617548835) (lf 3227975) (lf 2617548835) (lf 2617548835)) (lf 1531963) (lf 7449747535) (lf 1117020816129196200))) (node (node (node (lf 630829) (lf 2039929) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 3473789) (lf 128104984289445) (lf 128104984289445)) (lf 8523341871) (lf 14967070875)) (node (node (lf 10604437650) (lf 1157563659344150720) (lf 10604437650) (lf 10604437650)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (lf 15235375299) (lf 141302345490649)) (node (node (lf 1286293) (lf 3408169) (lf 1286293) (lf 1286293)) (node (lf 3825623063) (lf 139654620758136) (lf 3825623063) (lf 3825623063)) (lf 8560262142083443769540) (lf 61029808365607)) (node (node (lf 8338730055520019054755) (lf 3391829) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276715) (lf 16040845519) (lf 131407411765419))) (node (node (node (lf 1812111379) (lf 1153058410315055288) (lf 1812111379) (lf 1812111379)) (node (lf 58826892337187) (lf 119856968712216) (lf 58826892337187) (lf 58826892337187)) (lf 1581121) (lf 16980385997)) (node (node (lf 119307817394325) (lf 3178761) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737416622125) (lf 128656283091016) (lf 35737416622125) (lf 35737416622125)) (lf 117111747289283) (lf 6778806339)) (node (node (lf 14966595743) (lf 3375413) (lf 14966595743) (lf 14966595743)) (lf 8120639541) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 125905692565667) (lf 3342687) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860077) (lf 5704933443) (lf 13429788191944845393964))) (node (node (node (lf 15944596496403) (lf 69826438225983) (lf 15944596496403) (lf 15944596496403)) (node (lf 837765199746654370) (lf 125355600674856) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691389105) (lf 6510338079)) (node (node (lf 50031738707987) (lf 3522835) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557187603) (lf 126458467762266) (lf 3557187603) (lf 3557187603)) (lf 6912811079) (lf 8634112179769926238370)) (node (node (lf 10625756950164884652056) (lf 3178813) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 66524279021593) (lf 7315529805) (lf 66527500738601)) (node (node (lf 56628003282983) (lf 3506535) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665325) (lf 14295802005) (lf 61030076833871)))) (node (node (node (node (lf 1597603) (lf 811091) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 3408249) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356244511) (lf 1117015867454554312)) (node (node (lf 954848893111279762) (lf 141304359002337) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906250925) (lf 105565599039546) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 1144037465621479582)) (node (node (lf 2214830101) (lf 3293473) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608667668) (lf 1884262) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 119310502125765) (lf 128108474179749)) (node (node (lf 3422871587) (lf 3457353) (lf 3422871587) (lf 3422871587)) (lf 32439015923739) (lf 6375989319) (lf 61030211084331))) (node (node (node (lf 1679533) (lf 206716307046456) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 3383707) (lf 101716705222793) (lf 101716705222793)) (lf 106115691405471) (lf 15101288661)) (node (node (lf 31338296188951) (lf 3219847) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 55530236715075) (lf 15101272273)) (node (node (lf 2214846487) (lf 3162411) (lf 2214846487) (lf 2214846487)) (lf 4228276247) (lf 8560262142083443769480) (lf 13208364209916567371814)) (node (node (lf 55528894275619) (lf 3539285) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844221098) (lf 53331750412361) (lf 1071986469458493610))) (node (node (node (lf 3422740499) (lf 25502392428) (lf 3422740499) (lf 3422740499)) (node (lf 58827831861283) (lf 128653061865496) (lf 58827831861283) (lf 58827831861283)) (lf 35738356228129) (lf 1135030266031145164)) (node (node (lf 101715631349897) (lf 3195149) (lf 101715631349897) (lf 101715631349897)) (node (lf 1369129474381430828) (lf 139651399532616) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 125907840344261) (lf 6913024035)) (node (node (lf 12819095703) (lf 3506485) (lf 12819095703) (lf 12819095703)) (lf 3825541145) (lf 129206509461699) (lf 8781695141208057757862)) (node (node (lf 125906229469349) (lf 3490145) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311925) (lf 679955) (lf 139104127639757))) (node (node (node (lf 29139004497941) (lf 1720444884026638398) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 136350717116456) (lf 3288703019) (lf 3288703019)) (lf 141300197744817) (lf 8523604059)) (node (node (lf 102815008792731) (lf 3277077) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840803) (lf 138553095848026) (lf 3959840803) (lf 3959840803)) (lf 12027736546106405347394) (lf 59930162520133)) (node (node (lf 106113677910169) (lf 3350935) (lf 106113677910169) (lf 106113677910169)) (lf 101716973658265) (lf 1679563) (lf 128108608659657)) (node (node (lf 10847144907794660253730) (lf 3178861) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 139100906021021) (lf 6375923735) (lf 69826438291535)))) (node (node (node (node (lf 145138219417609) (lf 2023651) (lf 145138219417609) (lf 145138219417609)) (node (lf 128104447402149) (lf 3506553) (lf 128104447402149) (lf 128104447402149)) (lf 8523358271) (lf 1794139)) (node (node (lf 1677910035) (lf 141304358772929) (lf 1677910035) (lf 1677910035)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644359235) (lf 193520556818512)) (node (node (lf 10805813403) (lf 3522851) (lf 10805813403) (lf 10805813403)) (node (lf 103916265447573) (lf 1917034) (lf 103916265447573) (lf 103916265447573)) (lf 119310502125705) (lf 1044961022799544484)) (node (node (lf 11208532131) (lf 3260747) (lf 11208532131) (lf 11208532131)) (lf 11584825526706189451290) (lf 14027448519) (lf 61030076801067))) (node (node (node (lf 647215) (lf 136905775456473) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 3506559) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 14698586317)) (node (node (lf 10330428900450345582600) (lf 3326211) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (lf 55530505183301) (lf 15101206689)) (node (node (lf 4228112411) (lf 3309867) (lf 4228112411) (lf 4228112411)) (lf 1396149973103820822) (lf 58829979623499) (lf 131407277777123)) (node (node (lf 55528894341157) (lf 3473751) (lf 55528894341157) (lf 55528894341157)) (lf 855786745484361882) (lf 114912858317001) (lf 68726792478821))) (node (node (node (lf 10134659219) (lf 208915598770236) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 139648178307096) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238779568176) (lf 1135030265628426396)) (node (node (lf 7969822190145161576596) (lf 3326221) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751766697) (lf 126458065109076) (lf 106114751766697) (lf 106114751766697)) (lf 1026932878649893058) (lf 15772459235)) (node (node (lf 1318945) (lf 3424567) (lf 1318945) (lf 1318945)) (lf 35737953542169) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 1026919682362613922) (lf 3424613) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 68723570810909) (lf 46734814781461) (lf 1135037413930598604))) (node (node (node (lf 10182836931263069331474) (lf 141304358887647) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094042157) (lf 105565196386356) (lf 4094042157) (lf 4094042157)) (lf 141300197728441) (lf 8523604047)) (node (node (lf 120409073885339) (lf 3424537) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148170899) (lf 128657893703776) (lf 12148170899) (lf 12148170899)) (lf 127007486173379) (lf 57731139018789)) (node (node (lf 123705863938201) (lf 3522881) (lf 123705863938201) (lf 123705863938201)) (lf 136902151184553) (lf 15906513101) (lf 128108608430249)) (node (node (lf 127005338427555) (lf 3285391) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472877) (lf 188022797156374) (lf 140203773485287)))) (node (node (node (node (lf 11275534473) (lf 17114800375) (lf 11275534473) (lf 11275534473)) (node (lf 128105521160359) (lf 3375485) (lf 128105521160359) (lf 128105521160359)) (lf 4228341791) (lf 1558297154224209946)) (node (node (lf 253975) (lf 141303956119745) (lf 253975) (lf 253975)) (node (lf 4228259887) (lf 1523770) (lf 4228259887) (lf 4228259887)) (lf 13624713411) (lf 193520556703776)) (node (node (lf 10805813397) (lf 3162407) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163571348) (lf 2031736) (lf 846777897163571348) (lf 846777897163571348)) (lf 119310502109321) (lf 61029942616135)) (node (node (lf 11476983971) (lf 3244369) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 14966972619) (lf 130307900334251))) (node (node (node (lf 1695919) (lf 141303956054201) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 102264782405656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1144019871287689374) (lf 16980336797)) (node (node (lf 119307280507017) (lf 3482023) (lf 119307280507017) (lf 119307280507017)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (lf 11953940561512800755778) (lf 9445746397715736690848)) (node (node (lf 6375858207) (lf 3178801) (lf 6375858207) (lf 6375858207)) (lf 1515577) (lf 12175328519692063703115) (lf 135805324288167)) (node (node (lf 95119098552483) (lf 3391835) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311931) (lf 123159329751244) (lf 68726792478765))) (node (node (node (lf 12013723795) (lf 17249050813) (lf 12013723795) (lf 12013723795)) (node (lf 102816082649251) (lf 109962437656616) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421881) (lf 69825498701915)) (node (node (lf 1269787) (lf 3260687) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (lf 1630279) (lf 15504007363)) (node (node (lf 53328528777241) (lf 3359035) (lf 53328528777241) (lf 53328528777241)) (lf 66524279119897) (lf 5436448843) (lf 66527500755017)) (node (node (lf 25841275035683) (lf 3359079) (lf 25841275035683) (lf 25841275035683)) (lf 106115557187765) (lf 186922681532436) (lf 9298226494919463764140))) (node (node (node (lf 99516339626131) (lf 140204310257855) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 123157382692916) (lf 7315365933) (lf 7315365933)) (lf 141300197630113) (lf 140202833862875)) (node (node (lf 120409073868947) (lf 3195163) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482805) (lf 139653010145376) (lf 1482805) (lf 1482805)) (lf 126457663250626) (lf 13134568224772871192612)) (node (node (lf 1008894837821505688) (lf 3195205) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1116998273120764072) (lf 1695823) (lf 136904835670185)) (node (node (lf 126455515504802) (lf 3359091) (lf 126455515504802) (lf 126455515504802)) (lf 7084401006900703232156) (lf 123709622493337) (lf 140203773485231))))) (node (node (node (node (node (lf 141841429446674) (lf 1076488969238724782) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347790445215167578120) (lf 3539315) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1564735) (lf 123709622395033)) (node (node (lf 117110136316053) (lf 1153061708313116862) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 136351522422836) (lf 15906218155) (lf 15906218155)) (lf 9445602264933327044768) (lf 140202699612319)) (node (node (lf 2214830107) (lf 3211553) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608782356) (lf 138553766936676) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12101532526851584983048) (lf 130307497681061)) (node (node (lf 2885984291) (lf 3342663) (lf 2885984291) (lf 2885984291)) (lf 34638710399003) (lf 5302214727) (lf 1117020815994978472))) (node (node (node (lf 147339658756124) (lf 25233924200) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716168319113) (lf 3506557) (lf 101716168319113) (lf 101716168319113)) (lf 8523341855) (lf 14698504347)) (node (node (lf 1253401) (lf 3162371) (lf 1253401) (lf 1253401)) (node (lf 7449600047) (lf 116561118134336) (lf 7449600047) (lf 7449600047)) (lf 1017924579749298371) (lf 123710025179297)) (node (node (lf 1548445) (lf 3424553) (lf 1548445) (lf 1548445)) (node (lf 4228325399) (lf 139654889193596) (lf 4228325399) (lf 4228325399)) (lf 7969930299079227113608) (lf 56631493189671)) (node (node (lf 1351717) (lf 3424597) (lf 1351717) (lf 1351717)) (lf 105015911276699) (lf 8781650092566125297862) (lf 129207851638955))) (node (node (node (lf 3422724115) (lf 1121531562716496056) (lf 3422724115) (lf 3422724115)) (node (lf 58827831877675) (lf 123155503644696) (lf 58827831877675) (lf 58827831877675)) (lf 35738356260921) (lf 16980385949)) (node (node (lf 101715094446217) (lf 3211529) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416622121) (lf 1638472) (lf 35737416622121) (lf 35737416622121)) (lf 125907840311491) (lf 6778806307)) (node (node (lf 10671579287) (lf 3391797) (lf 10671579287) (lf 10671579287)) (lf 4362543145) (lf 129206375243971) (lf 135805189808295)) (node (node (lf 125906229436579) (lf 3375457) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860061) (lf 5704933395) (lf 139104127639781))) (node (node (node (lf 29138736029715) (lf 210015244632158) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 126455112319016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691389089) (lf 69825498701903)) (node (node (lf 10404224882845128286226) (lf 3178773) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 483379) (lf 128657491050586) (lf 483379) (lf 483379)) (lf 5302181955) (lf 1876069)) (node (node (lf 10625756967207516225564) (lf 3277117) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115288703145) (lf 7315497029) (lf 57731139051561)) (node (node (lf 6912548903) (lf 3539303) (lf 6912548903) (lf 6912548903)) (lf 103916399665309) (lf 118761551593620) (lf 61030076833839)))) (node (node (node (node (lf 13020446866) (lf 811059) (lf 13020446866) (lf 13020446866)) (node (lf 97318121824421) (lf 3424633) (lf 97318121824421) (lf 97318121824421)) (lf 69823350956091) (lf 1008925627771322520)) (node (node (lf 954862087519248530) (lf 141304359002305) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992677) (lf 109963645616186) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 1144037465621381278)) (node (node (lf 4093911069) (lf 3326241) (lf 4093911069) (lf 4093911069)) (node (lf 101716973740181) (lf 136354877866086) (lf 101716973740181) (lf 101716973740181)) (lf 128106595147973) (lf 130307497435301)) (node (node (lf 6644097059) (lf 3490121) (lf 6644097059) (lf 6644097059)) (lf 94902964506261946789871642) (lf 7449731143) (lf 59930565173323))) (node (node (node (lf 13691617436) (lf 206716307046456) (lf 13691617436) (lf 13691617436)) (node (lf 128105521225897) (lf 3408255) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117051) (lf 15101288653)) (node (node (lf 10330428900450345598996) (lf 3227907) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (lf 46734412128323) (lf 17248821465)) (node (node (lf 4228128799) (lf 3195179) (lf 4228128799) (lf 4228128799)) (lf 3422871575) (lf 8560262142083443753096) (lf 13208337187768711561254)) (node (node (lf 29140078370853) (lf 3359063) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844221082) (lf 53331750395977) (lf 1062978719843958954))) (node (node (node (lf 3422773267) (lf 208915598770236) (lf 3422773267) (lf 3422773267)) (node (lf 10994736874783114616866) (lf 1245208) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356162593) (lf 1008926177527169180)) (node (node (lf 119307817394313) (lf 3244301) (lf 119307817394313) (lf 119307817394313)) (node (lf 97318524526761) (lf 119860995244116) (lf 97318524526761) (lf 97318524526761)) (lf 125908377215173) (lf 7181459523)) (node (node (lf 14966579351) (lf 3522869) (lf 14966579351) (lf 14966579351)) (lf 8120639529) (lf 129207314800843) (lf 9076843046387410583718)) (node (node (lf 125906229502117) (lf 3514795) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311917) (lf 6107586627) (lf 139104127639725))) (node (node (node (lf 46731190542357) (lf 1720444884026638398) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 138549740404776) (lf 3020251173) (lf 3020251173)) (lf 141300197744801) (lf 6376087583)) (node (node (lf 120407194837147) (lf 3326229) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (lf 113812943986883) (lf 59930162520101)) (node (node (lf 123705863954585) (lf 3375425) (lf 123705863954585) (lf 123705863954585)) (lf 136901614280873) (lf 15906480331) (lf 128108608659625)) (node (node (lf 96218610196643) (lf 3195245) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138605) (lf 188022797254726) (lf 69826438291503)))) (node (node (node (node (lf 145140366901257) (lf 2023603) (lf 145140366901257) (lf 145140366901257)) (node (lf 97318121824393) (lf 3539321) (lf 97318121824393) (lf 97318121824393)) (lf 69823350956079) (lf 52232909905947)) (node (node (lf 2080579607) (lf 141304224751841) (lf 2080579607) (lf 2080579607)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 6644392003) (lf 193520556818464)) (node (node (lf 10537361557) (lf 3178789) (lf 10537361557) (lf 10537361557)) (node (lf 101716973625493) (lf 136355146301546) (lf 101716973625493) (lf 101716973625493)) (lf 128106595147913) (lf 1062975421309026468)) (node (node (lf 11476967587) (lf 3342667) (lf 11476967587) (lf 11476967587)) (lf 11584834533905444192282) (lf 14966989007) (lf 13355938164705535475786))) (node (node (node (lf 148439304618014) (lf 136905775456441) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034123428) (lf 3539327) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866527) (lf 16980336853)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040452267) (lf 138551351017536) (lf 16040452267) (lf 16040452267)) (lf 55531042054213) (lf 17248821409)) (node (node (lf 6375596059) (lf 3440941) (lf 6375596059) (lf 6375596059)) (lf 1396146674166186006) (lf 58829979639883) (lf 135805726957799)) (node (node (lf 10773132750418941878306) (lf 3490135) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1548349) (lf 123709085573321) (lf 59930565189709))) (node (node (node (lf 10403094675) (lf 208915598770236) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 98967321215016) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568160) (lf 1826911)) (node (node (lf 7969822186296669536392) (lf 3162383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97318457409704) (lf 128657088397396) (lf 97318457409704) (lf 97318457409704)) (lf 1026937276696404162) (lf 15369789635)) (node (node (lf 53328528793625) (lf 3473719) (lf 53328528793625) (lf 53328528793625)) (lf 66524816023605) (lf 1053962173398221003) (lf 66527500755045)) (node (node (lf 1026919682631049378) (lf 3457381) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 95507501207548606221221916) (lf 186922681647172) (lf 1135037413930598572))) (node (node (node (lf 10182981046451145187346) (lf 141304358887615) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315267629) (lf 109963242962996) (lf 7315267629) (lf 7315267629)) (lf 106115557105825) (lf 8523603999)) (node (node (lf 102815008776339) (lf 3490073) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824099) (lf 1835104) (lf 12550824099) (lf 12550824099)) (lf 113263121064130) (lf 13134568226422340206660)) (node (node (lf 123708011454621) (lf 3547567) (lf 123708011454621) (lf 123708011454621)) (lf 136902151184537) (lf 1679557) (lf 136904835899593)) (node (node (lf 95668787273890) (lf 3309935) (lf 95668787273890) (lf 95668787273890)) (lf 139101174472861) (lf 1540282755110715414) (lf 131407411994831)))) (node (node (node (node (lf 13423018121) (lf 16712130791) (lf 13423018121) (lf 13423018121)) (node (lf 128104447402121) (lf 3391869) (lf 128104447402121) (lf 128104447402121)) (lf 8523341883) (lf 1558295504352788506)) (node (node (lf 87421443301523) (lf 1157564759124410592) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (lf 15235326147) (lf 15101321425)) (node (node (lf 12684894365) (lf 3211559) (lf 12684894365) (lf 12684894365)) (node (lf 828761849185206420) (lf 2064508) (lf 828761849185206420) (lf 828761849185206420)) (lf 128106595131529) (lf 61029942616103)) (node (node (lf 12013854883) (lf 3260753) (lf 12013854883) (lf 12013854883)) (lf 103916399648939) (lf 16040714443) (lf 130307900137643))) (node (node (node (lf 13825851550) (lf 136904835801273) (lf 13825851550) (lf 13825851550)) (node (lf 8560118009301034107016) (lf 105563317338136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 15101239501)) (node (node (lf 119309428007063) (lf 3514795) (lf 119309428007063) (lf 119309428007063)) (node (lf 8781505959783715651750) (lf 123158724870216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 112713432342723) (lf 1859683)) (node (node (lf 10805829787) (lf 3244337) (lf 10805829787) (lf 10805829787)) (lf 4362543157) (lf 113813212455107) (lf 128108608413863)) (node (node (lf 99517145063587) (lf 3440987) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504365) (lf 123159329734856) (lf 68726792429645))) (node (node (node (lf 12013756563) (lf 16980484285) (lf 12013756563) (lf 12013756563)) (node (lf 129204361715875) (lf 116559507521576) (lf 129204361715875) (lf 129204361715875)) (lf 106115691421873) (lf 53332690034719)) (node (node (lf 50029725442067) (lf 3293455) (lf 50029725442067) (lf 50029725442067)) (node (lf 434227) (lf 139652204838996) (lf 434227) (lf 434227)) (lf 4899528771) (lf 15504007331)) (node (node (lf 53330676293661) (lf 3391803) (lf 53330676293661) (lf 53330676293661)) (lf 35737953443865) (lf 5167996997) (lf 66527500754985)) (node (node (lf 2751782947) (lf 3408231) (lf 2751782947) (lf 2751782947)) (lf 106115557187757) (lf 14564368581) (lf 1135037413527748780))) (node (node (node (lf 117108525670547) (lf 140203773386943) (lf 117108525670547) (lf 117108525670547)) (node (lf 90673421238059478307651620) (lf 125356405981236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7121298999747529801888) (lf 123710025195679)) (node (node (lf 837756402579759250) (lf 3244315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661834789) (lf 126459138850916) (lf 33538661834789) (lf 33538661834789)) (lf 1646665) (lf 13134568226422339960868)) (node (node (lf 1008911880453079196) (lf 3342661) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1116998273120764056) (lf 5436465227) (lf 1117020816129425608)) (node (node (lf 1384489) (lf 3391859) (lf 1384489) (lf 1384489)) (lf 9298023808194401697964) (lf 136903762026697) (lf 140203773452495))))) (node (node (node (node (node (lf 1335443) (lf 1144045712696787118) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 3252619) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4362592315) (lf 136904298930329)) (node (node (lf 117110136348821) (lf 1148553160883421374) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 138550545711156) (lf 11879686309) (lf 11879686309)) (lf 9445602263833815416992) (lf 1144037465621479630)) (node (node (lf 1946378261) (lf 3244321) (lf 1946378261) (lf 1946378261)) (node (lf 11363446580124630417428) (lf 139653278580836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12101532530700077023240) (lf 130307766132933)) (node (node (lf 6644080675) (lf 3375433) (lf 6644080675) (lf 6644080675)) (lf 33539064487963) (lf 6375989323) (lf 1925227))) (node (node (node (lf 1417373) (lf 206716307046456) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 3539325) (lf 128105521160357) (lf 128105521160357)) (lf 96114251527134608856825886) (lf 122610245001371)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (node (lf 91277957943850287122169894) (lf 119859653066816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1613893) (lf 123710025113761)) (node (node (lf 1302559) (lf 3457321) (lf 1302559) (lf 1302559)) (lf 3825524759) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 29139809902627) (lf 3473749) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 1712209) (lf 1071986469458690250))) (node (node (node (lf 5570207763) (lf 1153058409375531192) (lf 5570207763) (lf 5570207763)) (node (lf 58827026554915) (lf 125354526933016) (lf 58827026554915) (lf 58827026554915)) (lf 35738356260913) (lf 16980287693)) (node (node (lf 119307280490633) (lf 3227913) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737416605737) (lf 136352864600136) (lf 35737416605737) (lf 35737416605737)) (lf 125908377182403) (lf 7181492323)) (node (node (lf 12819095707) (lf 3424565) (lf 12819095707) (lf 12819095707)) (lf 4362543129) (lf 129207314784459) (lf 9076870068535266394310)) (node (node (lf 99517413531813) (lf 3408225) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977645) (lf 745555) (lf 130307900350669))) (node (node (node (lf 46730922074131) (lf 210015244632126) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 128654135607336) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744825) (lf 69825498701855)) (node (node (lf 10404368998033204142098) (lf 3195157) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 417827) (lf 1785946) (lf 417827) (lf 417827)) (lf 6912794691) (lf 59930430972003)) (node (node (lf 106113677910173) (lf 3309885) (lf 106113677910173) (lf 106113677910173)) (lf 106115288703129) (lf 14027432139) (lf 66527500509225)) (node (node (lf 6912532515) (lf 3391851) (lf 6912532515) (lf 6912532515)) (lf 139100906021045) (lf 6376022039) (lf 69826438324303)))) (node (node (node (node (lf 1122313) (lf 679987) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 3449251) (lf 101716168335525) (lf 101716168335525)) (lf 4362592303) (lf 1117015867454554264)) (node (node (lf 954862087519273109) (lf 141304358969569) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (lf 6644342851) (lf 1144036915530023070)) (node (node (lf 4093878293) (lf 3391779) (lf 4093878293) (lf 4093878293)) (node (lf 103915996995733) (lf 138553901154406) (lf 103915996995733) (lf 103915996995733)) (lf 110514274869385) (lf 1062977070778040516)) (node (node (lf 6644129827) (lf 3195211) (lf 6644129827) (lf 6644129827)) (lf 11584834534455804051498) (lf 7449862223) (lf 59930565173291))) (node (node (node (lf 385055) (lf 141303956300009) (lf 385055) (lf 385055)) (node (lf 128104984289417) (lf 3441023) (lf 128104984289417) (lf 128104984289417)) (lf 140200686117039) (lf 16980386011)) (node (node (lf 10330428896601853558792) (lf 3260675) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (lf 55531042021443) (lf 15101272225)) (node (node (lf 6375612447) (lf 3244331) (lf 6375612447) (lf 6375612447)) (lf 4228177943) (lf 1663051) (lf 13208364209916567142438)) (node (node (lf 55528357437477) (lf 3408215) (lf 55528357437477) (lf 55528357437477)) (lf 855787295844155546) (lf 1513254010252525640) (lf 1071985919098699946))) (node (node (node (lf 5570256915) (lf 25502392380) (lf 5570256915) (lf 5570256915)) (node (lf 10994736881380318609451) (lf 136349643374616) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738222010401) (lf 1135030266031145116)) (node (node (lf 6789122479188201341064) (lf 3260685) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783085) (lf 123159530176596) (lf 106114751783085) (lf 106114751783085)) (lf 125908377247941) (lf 7181459491)) (node (node (lf 14966841503) (lf 3359031) (lf 14966841503) (lf 14966841503)) (lf 8120639513) (lf 129207314768067) (lf 9076870068535266164902)) (node (node (lf 810742502202319010) (lf 3375461) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723839311901) (lf 6107586579) (lf 139104127590605))) (node (node (node (lf 46732801155093) (lf 141304358953199) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 139649252048936) (lf 7315234859) (lf 7315234859)) (lf 106115557171377) (lf 69825364451407)) (node (node (lf 102814874558611) (lf 3375385) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550840499) (lf 125359358771296) (lf 12550840499) (lf 12550840499)) (lf 127007083520195) (lf 55531981545509)) (node (node (lf 123708011454623) (lf 3408193) (lf 123708011454623) (lf 123708011454623)) (lf 136901614280857) (lf 14027432133) (lf 136904835915977)) (node (node (lf 127004935774371) (lf 3342701) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138589) (lf 188022797254678) (lf 13503516619794991923246)))) (node (node (node (node (lf 145140367032329) (lf 1859763) (lf 145140367032329) (lf 145140367032329)) (node (lf 128104984289447) (lf 3187075) (lf 128104984289447) (lf 128104984289447)) (lf 69823350956063) (lf 1558297154224275530)) (node (node (lf 204823) (lf 141304224751809) (lf 204823) (lf 204823)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 97322144410151951708749891) (lf 1585320401457250336)) (node (node (lf 12684861595) (lf 3227941) (lf 12684861595) (lf 12684861595)) (node (lf 103915996881045) (lf 138554169589866) (lf 103915996881045) (lf 103915996881045)) (lf 128107132035269) (lf 1062977070777794724)) (node (node (lf 12013838499) (lf 3178833) (lf 12013838499) (lf 12013838499)) (lf 105016045559987) (lf 16040730831) (lf 131407546245323))) (node (node (node (lf 1433759) (lf 141303956185305) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 864796144299262110) (lf 14698586269)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226791) (lf 139650862661696) (lf 12819226791) (lf 12819226791)) (lf 55531042086981) (lf 141302345441441)) (node (node (lf 4228112407) (lf 3457325) (lf 4228112407) (lf 4228112407)) (lf 1396149973103722518) (lf 58829979607107) (lf 131407277777095)) (node (node (lf 10773348923201055662114) (lf 3539287) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738222026805) (lf 123709085556937) (lf 59930565189677))) (node (node (node (lf 12013707411) (lf 17249050861) (lf 12013707411) (lf 12013707411)) (node (lf 129204227498147) (lf 102265856147496) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238511067168) (lf 6510338139)) (node (node (lf 7969822190145161576584) (lf 3211535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105564995961004) (lf 1736788) (lf 105564995961004) (lf 105564995961004)) (lf 1026937276964839618) (lf 15369789603)) (node (node (lf 53330676293663) (lf 3506487) (lf 53330676293663) (lf 53330676293663)) (lf 31339638497305) (lf 1053962173263995074) (lf 57731273498697)) (node (node (lf 1026919682631073957) (lf 3506533) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 95509714830349899919622172) (lf 186922681647124) (lf 1067481769849749676))) (node (node (node (lf 99516071190675) (lf 141304358756543) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 116560312827956) (lf 4094009381) (lf 4094009381)) (lf 141300197728433) (lf 105785658228184424664121374)) (node (node (lf 120407194820755) (lf 3522841) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550824083) (lf 136354475212896) (lf 12550824083) (lf 12550824083)) (lf 126457260597442) (lf 13134568226422340206628)) (node (node (lf 123708011454617) (lf 3490115) (lf 123708011454617) (lf 123708011454617)) (lf 136901614182553) (lf 15906480325) (lf 136904835899561)) (node (node (lf 126455112851618) (lf 3342703) (lf 126455112851618) (lf 126455112851618)) (lf 139100905971885) (lf 123709622493385) (lf 131407411994799)))) (node (node (node (node (lf 13423149193) (lf 17114783975) (lf 13423149193) (lf 13423149193)) (node (lf 101716705222821) (lf 3416479) (lf 101716705222821) (lf 101716705222821)) (lf 69823216705583) (lf 12765570287405265141786)) (node (node (lf 10201784466) (lf 1157564759124213952) (lf 10201784466) (lf 10201784466)) (node (lf 7449468971) (lf 138550948364346) (lf 7449468971) (lf 7449468971)) (lf 13624729795) (lf 17248821471)) (node (node (lf 1319069) (lf 3227943) (lf 1319069) (lf 1319069)) (node (lf 846776247694688404) (lf 2080894) (lf 846776247694688404) (lf 846776247694688404)) (lf 128107132035209) (lf 57731273252903)) (node (node (lf 15235080355) (lf 3342673) (lf 15235080355) (lf 15235080355)) (lf 103916399648923) (lf 14966972615) (lf 131407411962059))) (node (node (node (lf 1204243) (lf 1153058410315186392) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (lf 1144019871287591070) (lf 16980386005)) (node (node (lf 88520954912905) (lf 3547567) (lf 88520954912905) (lf 88520954912905)) (node (lf 1450033) (lf 125357748158536) (lf 1450033) (lf 1450033)) (lf 117111478853827) (lf 6913040483)) (node (node (lf 10805829783) (lf 3260721) (lf 10805829783) (lf 10805829783)) (lf 3825639465) (lf 120410416455883) (lf 135805726941383)) (node (node (lf 125905424130211) (lf 3490139) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504349) (lf 696403) (lf 68726792429613))) (node (node (node (lf 801725406134829203) (lf 140754468831420) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129205167055019) (lf 119858042454056) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421857) (lf 6510338127)) (node (node (lf 50031738724379) (lf 3326223) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959857203) (lf 123159932829786) (lf 3959857203) (lf 3959857203)) (lf 5302198343) (lf 15772442819)) (node (node (lf 53330676293657) (lf 3440955) (lf 53330676293657) (lf 53330676293657)) (lf 66524816023593) (lf 7315497035) (lf 57731273269289)) (node (node (lf 56627600613411) (lf 3424615) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187741) (lf 14564368533) (lf 1957999))) (node (node (node (lf 117110136283283) (lf 1153061708850118878) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 126455917625396) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545776) (lf 140202833862863)) (node (node (lf 981871590655615122) (lf 3277083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661834773) (lf 128658162139236) (lf 33538661834773) (lf 33538661834773)) (lf 44535120453701) (lf 128108474425541)) (node (node (lf 1008911880453062808) (lf 3162439) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1116994424494424216) (lf 5436465223) (lf 1117020816129425576)) (node (node (lf 26940786663461) (lf 3424627) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401697948) (lf 119311307448473) (lf 140203773452463))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b043da84b70de9350e4a78a2b11dd350640d88189a7f0b944084d3d882634ee1988be512a522a650c88a896d72dac01a4d39812e17c269bc097066934d616e83329a671ecc5a94d318fc232fa697c06b060931060378c409a5b0edc22a4d2b8bbe0c7a694c35505be0edc1814d278ee61d1a692c8c90049348e1a188289a430d6c4144d1f87960d5468ecd13109d2d1e5a38a0c9a3716fc68cc06f0bad2da660786f4914f229c5b44d1789c617b268aca131826175a689ca21117322e450688289a2301bc1824d0f896a343637a89d50ba9342e01a87ef11ba27044fa4245848a092c30c861701be038c684c5370a662d921ffc49b0ad2135a1fec3ff004e0ff2683c8c114522d5260cc3f5183134160f987489a07190c61c885f0c8a3062680c56b0aa133fe43f888308622ef23edc579005a19143ed4cfd8aea134267dc57509ad33e65348ac50ebe33945854cef99de2c0267bccf119eb1f445be4cf38da21c4a678c85f07e62df2677cac50eca29a2676c13f0296120a5bec63b16f933ae1b8817701ad33a61f8831a99cf13c43a34ce58ffa00f2671c40708a933861aa882899bf2eac4124cdd838e336e169823c99b3282c5984cd79416209266aca2f19a7315c412498b93f2262a5fdcbfb104922ee282898b117628444124cd18f621c3a667c6bd03b21d42666c6570d29332e26d8750999307641984cc7883a31ba662c29d08ad330e6028a0a917b26a441388bd14253306146802c997f104c4334cbd86de210a65dc36f108132e660285da996f23044d685ec996b0cec4204cb3909632c65fb8a1a995f215c3874cad918228a46374cab8cc23292654ca2b139d329e1e5884e994b104c4344ca38cc231bc650cbe70bd9327e50789b0993b2e442f64c9b945626b264cc28d0639325e5e889ce992b0fdc42f4c9389c61ca2648c6d31031323e03f80fb00bd160e2c08582991b178c18f48df85de0f6c18c48b5806a22d446f4c8b87820e42644c5c70cae1862643c8170f51321607d86289347268c50f89c699071fac4324c8181f60eca494c8bf12512496507892498ff2fdc4e74c7d98ee213a63dcc0f179931e6266870e98ef2d144a34c75968a2692639c6bf0e5131c635f872c98df19844344c6d8ffa21fa635cbf7138931a615b803c98cf22e44e44c65970228a2631c94512dd160e2c1886498c3258c1eb4c5f86d2210a4a2ca1f128931763ad882a93a3287c4e84c5b942623d64e688f497cb2f944334c598fc21cc24b6c94f145625b262bc8b9141923e650b88f898ab2834507897098a71dec6014c5190d2163c4334c4f85de0eb2626c03501ce235c47dca1911f5312e5fc8868989317b42c68864988f23045148868988b0f9c1d64c43899e00b2620c5bf0bb130fe1dd884e924f22ec4934c3d9022250c51589fa987715343144c398fa200b261bc771186b0dcc4204c33909e30c65058c2f943e287245bc8b7143a213a616c89b107d30ae5fb894298530da44204c2796ba250a612c42d16ad308e45b89dc9843196c4344c1f87ce217a60ec54f0c51253645f894c9837282c4144c1987e600b260bc82b1416287c4a28306982b1764609c8bd1351304644b8842981f17644eac9d513f2269a606c307181726a4604c9cd1295301e4c48c05943e268a601c36d108930065cc894897ff0d945fec1cb04692fee4338bf994122fde5158a2897eb2f445044bf3945223045048828923f281c48f495b9182256a5f8c769107d263645e898c97df1f1442f4bed8bfa20fa5f5c4e90bda163c3944be990da2f9e4d88be5941e28ba4c1ca0713052f8e363881097c3171c33484e90bd92f7e4608a0910552f764158ba9975225125edc88d07e2217a5ecc8ff126327cc4984bd785be0f041814bd585ba0cfc0f283070e5a2f4e4a18bd19456276a5e7c57500592f3625a86f897971afc37b4bc99036223c3038842978f0c7c5e2c3ef17870fb40164bc18b8220425dfc7130e2215dc2684bbd8b422eba5ddc7ff1773168401e4bb784c21eba5dac1ef0ee21d325d9c81d10312ec636087b30f292ebe15d803c975b09441d74bab93a22ea650f8a0a974f026c04c8ba2974b25544f0c9f913c12e8e0f381e916972d2c0024ba180c2175a5cfc1a50e292e7602d8818973710ac1d64b99917627525cbc09706652e5625a85d4972707941984b91970226b25c7c5790f4d2e363cc887310bd2e2e1d6881511012e263428b878d0600f25c2c8b7128a0c125c1c81f0db220625c0c8c113412dfe38a870f0eee073a5b1c00503662d8a5bec63900592dee1f58b5896f30fac1f4802c96ef0bd45bac2f700192dce3d487af05222dc62b6802c96df0adc0d14b6d903622244414b6b91ae22ae01288ab11952da6452800496cf1b7c2a787ac96cb00145b1c025114a285c4644b6186622d7e5048b5d9456253a5adc8d5142e265a5acc7cd0f9600b25abc2ef07b60eb25aac41d10cd2d4e1e5884c96a312d455e4b4f89da2d362a484a4969700d44548a1911ad2d2646b8034968f212c5a2c8b914412d0e4fd8a2b14112d0624e849b0f4d2cfe1a48ab0967b07bc3a64b3b80fe179259cc4c70bc92cde0de831c966b02142f24b3395622cc61a48828965f072c3894b2d96562cb41a6834903962962596c33b06322cae1a1834914e52ca658d8b010eaa2c2a593c1150059) (ReplayFast.packedGroup 6 0x1f1c3d385690e1d3c5e50e8a0a9e2b04641d64f1382920eb2788c2590755235646a80349e1f0a141324f0d89c63ae26ecc4e31bb13c2e13c83029e130f4c4274f07854a0a8c1984f05884a3c0e33388689e0301ac1e983049dff06541d548d1804a27044684efd8cd6171c2f64efb9036210277cc2dd012e0d0419a8da70be53bde4278ef5985e26ba779c47f09020a2c2bc8ef1823e00b2777c6bf15a122a64548004990f321c1d54eed901e35fa4bdca1912f53bae1f0885e9dd31dec773c609108d3b963bd88409dc31f7c4318ee09dc7015408a808c9dc317cc26d874a9dbf06540ea4edd8032033a76dc19d03360eaa76cc0190c12035a76bc09714813b560ec8234943b287c50e884c9da70a041d54ed18e9a076419a4ecf83ce1b2c3954ecd8ada1f62765c7e110c93b262d78b5b96b600d271bc65b1c6d3b1e13083aa9d8b0bbc1d54ec38ef62112760c1cb11bd3afe09e811302f53ae675c87289d7b1ddc4204ebb8b8e2b3275cc80b0be13ade265870e8fab0ecc1d5811716e51f4e3e9802b0fa925fe50b897e9d6b00a401387d69d6715ac016443b8cae29e221cc43b006e10e2758c75b09c620946ca85f29d5f28844e48e55109d3ab62128be58cea21a24efcbe513bd3aae4148ba906053aa6324864700593a9e321864500593a9632f86990afe17b2751c02900560fea5fac755104e2fd43964ea1863a0c64090808a9d3f2a641dd8aae9a1f1afc6874e9d868a3a6e1728e99880e0cc2686c5c11a193a5e4fe88109d2b13fc3494e93837e1c42748c3451d1f079473987289d1b10cc4404e8b856e07d2744ca8f151a2a44743c5c117293a160d884b51ced2f0625a8bc10dea2e645004e8183623a046544e838012002c71c4da18d7e1b045844d3f9a7e36846bf48d5942e2352740cc01060539fe24d85529cfb2ba42fe8aba992f1ca464b86f49cf720446d085ec9b8f221c43f842d1145232601287ef119227c650b89f0935b26b45158dc69cf30b7c1814e778baa275437c4e7597be17b2739cba5066139c6444881b10fd39be6598d649cdb1ecc4254e6b8f62212a734c9af1a71399e4d08097145626b42f84e65912210da4d2ca0f1349398e1d488189cc31fcc43f4e5f968a1bda4e9ca0f13a539764da89cd14662192479ca0f11e539367268a309cb722444214e598f4a18a272bc2dd194e0cf47284e55821a1a52729c6c70fc23572728ca2112a60cca727c07f063525664ba89589c9b27843944e4b801201646b44e49839608ca723c05d01f939163ef87a89c870dc423e4e4183620c1a71fc4e31c7b17b43948bdf93c226ca4edcbdf13b538ee5fc8864945328a44344e3985f2206271bccd510c938d66db88649363212c5108a0f136217b2719cc57105938c60f787489c5f30c44134e2d85de3242715c7690e9138a64128e2799861752712c2f3103136261f88d8898131b440e5876d0e2526a64d48c090609388e25385d49c4310344334e1f96ba268270ec3b510bd386e36086f69c331db43874e17865e1cba70ac333174e0cc246cc8d90069384e5a388249c23025c707c4e30be1383661888249c1728bc50789b11afd382640f887e94532f7c5144e07907a1212702ca2b135a380e2e386571afd31ae63586949c03107417288691b720cca506c15f0d2a283441649cb939a272a6ffc00901f635a26fec54f16ce0ea43144dfb898e37e63878737094937de2e38d7e9beb057c6bf8deb9bd61a526f9c7b10e2137c61e0884e9bdf1e9c40b83ac9bdb344c4254deb993627126f4c3cb1bc5379e42781b1144e25341814de5810a03626f1ccb1109d37864258ddf996221926eec3cb0d2a213c6edcc2f138d376636387289baf0b741814dcf80c2373a6eac4050fbe22026e9c07f063d112622486949ba30dec04283809b9f129c2f24dcd9b4a2062654c1b11795253e654894e9b97129c2924dc98f420eca6e3ca0910493716209886a9b871ec437a4dc197a226826dfc15f0d2936f603783069b771afc6ae4c2383ca20443958c2313f936e65178953941e254a6dbca2f1b6b283c4ef4db39466304c2ea4db1883a21b26d7c06f1a2a20aa6d6c6d90f4d36ae1b088289b53042c34a4da7936a27344ab49fb9a7e0cc44fe8a1f12a1230646089fb1021369600380090dc5368e69f8da1935e287c4fe4d9f8b7e138c25a85ed172217526c0cd6b0b7e36045044d9d86c2057c6cdc82918cf1a54506cc67141936661da884e993b32746bc4d978b7e36460378d909b2b326c5044d938ece20aa6c8cd8b1af1363e2df8d7e9b1b0b741824d8b9b0226826c2cd85060936261f384369b0f16fc2ea4d859936250a6c0c8c11b01360e3ef887e9b0326b46bfc0970bdd337e3b08cdf179935f61a1882a9af70db44204d798b7e175a6bbc1550d3135d6505882a9ae7337c37b4d7197561bda5a1c811168620aa6b7c829141235b64608a29194935ae1a788289ad3154c3144c21881a30824b9c6e3103122fe45f89729acf1f843944d658cc221926b1c5bf0bae31d44294d61918227ec69f4b818b822f042ec8b8113f5357e17283329abb07943954b45968a274a6adc755104935663a988249aaf1f843954d558ec60d344154d53866207fc2294d5189661bd26a7c4ab09ba14126a6c5c9114d352e04b8d49880e0cca671c15f19c5351e3d9884c9a8b)) (q (ReplayFast.packedGroup 6 0x38dc44287df1b762b645358b0315d22a7454285c105be220c40f8b0d0d7e1d646114dbb9c6e22143ef8fad1f1a295c54a8a7106b21d8c41488831422207c4f08dbb152d3e367c68ad114ba2b3453b83590b8e0b7c41488831416207c4b086bf15a53e367c68a5514fa1d8c412888314162844504881f13c22d747d58a7f05ca3a027c6c2df1f1a17047e28a6115de0d644418829103e282c7e18af09f8b170416f8fc514c60d644418829103e282c5048a1315fa30144ae89611936272c36586c70d9235e42ea861717c21a4c03485610a7222b44c84fc585be3f04441881f1f5620a45328a0b1f871afc4b04fc185be0d643b181b1105238a450584b7095e30144a289611af20c0c362807100d23efa7c6cae114be3e343b18cd69f5b38dc7de8fad1526195c5484fad9f5a3ede21d8a7a9f5b0b7c7db8a0b1f593ef6567865715993ede4428f8d0b8225847db865715dd3ede35f86c10cae3e5657887f315e53e3657085bf1106258440f86bf15c538de7d38f951c6e2b6457b8a6b16062ba454e8a850b820b7c6158f8d145e28b451989a5120225744e58fbd1af138de7ca8fa71f822a4c5478a57152a29c454887630b82209471b8a0b1412284c602895d19362fdc4e58d790c32185c2f788690d2601c40348fb69f833e547d38fae9f2b3e9c5918b0714de2a847ca8add15da2a240d885c7104a0d6416f8a0b1c5230144a2895d12c212dc25785d7060618643628043020e3efe1de8b649f7b1b0c36286190d2a010c083806f114e03847ddc90302c13ee62e086930d2a160c467890902c2041408586190bae26944de4c2b881a281461588689f6f04c4072857d054a3ed647d8b489f67171c2f74fb19f620d7c1aa8a549f6329641ac8a729f5f3dcc5178c571f5b20a47d5c34d06862952502c3b714093e9e7d38fa98cc219ac56f4fa795f6195c5764fa585ca0cc27d1c2530f553e862ca859f0a553e7e13087d49f3b2a64557840707213e6e04383ef06353e6604b85f29f2f0d3c1a68a369f2b2c1c3b18a6e9f27050c0bd4f91856a0ae40d14f8f83e61d427c6ca9d1ee62c8a7c5c03b0b363e263d789f304c53e1e2cf859b09493e160a680a09f073dcc51d4f818b3e13ea6abc6c71aad3de67b98f789efb3df47bfcb190f662c1a7becb191eee2c1a7bdcda10f661bd27bccca515153dde36086f49eeb2c4c3d98b009ee710744344f718b4620247b7c0370d193db6370868b85e22062343c68b00721a1a7b5c6df10313da66d383349ecf12fc2924f65829a028a7b1c6db0e8d3d86178881903320c627afc31b06420bc40e84f5d868a0d1c51b4f5b856200f27acc09714853d5e36f86e100193d563288f538246179250fc633143d3d0e16a828b04fe1ea274bc49b0986338a50cc00705e62862740c6bf03ca340e4b0872d0bd317a419a4ce38f4e27cc3ee49ed832a27b25dac33b06de338c5264a2b83622f5a50fc6210c6e27cc0164a1980fe285e18e831b051a0742507c5fd140f1dbc4224a0585be0d440d8830294071b4c2638a018a9e12924ffc5fd13f31dd442249f38f4e0a143d749ed8502073a4e6c2e5080e0d140f28331138325b422949bf96821b4c26785510f4d26ee0d78bca93731d6474049b59132340a4cec81d176925ae1548f42804b25ac012400592d60012486c96b121923b64b588ec806b270401a48b1938222c2485c9c11215233e4f988ce916727cc45948af93e622ba4c9c9f31339263e4f98992927f27cc49f48ad940e22b248bca07122d23a650388e8918f281c4634977943227b24baca19131d24b650c892c91cf2864473492b942e24aa48dca1712352406507890092c3287c74b48dd943e23724aeca1f137524e650f895c926f28ac4dc48db92ea236a028c97500a124d64ba896091ef25d447b4497939a125a088c9cd0221234e4e688d2922727344df4911939a26d213ec9f904f906464fc819090232814408490f94062042480c9ff1021238e5008810892f25dc24b42a792720a9a13ec93704f9238649a827c832324440c848dd921e064246dc91303210446480811080a3238c02848d391c2014201ac8dd0069233e46d8034804b234c01248cd919a0092459c8cf004900164598004916322c400248af915e0012456c8ad00093d463a9875d14d2072c3ad8ac5099a1c4c36a86d7001a01fc40b831f024a1c5c1488f4f8af200b25dbc6e1176d3d363608bc09bf71b6c6fd4c978d7e325a687c7571a1d37e636d8df89e9720a457b4dcd80ba37326d7c35b1b5d2fd635f8bf49e331b4c78c4c598d8e3162774c3771dd130d63bb8c349db30ddc76c4c4585de3112654c75919512ed636e8bb49dbf0a0476f4eeb912e3baa7a4c36911bd3b061b28ec09cff15a473f4f478eee21127a2c6bf0d921b2c452c005036e229450b89149e8709fc16b4f4182be0d4c22a4f3f824a194c01584029e7b006406b4be38a9a1eb24feca1f13fa2f8a79dc54d0f4d3ce614584869e6f153436c87f50f4d3cd62a685a49e670d045cb4f3189321d324f4c9f913d13cbe78b88289e5b344c6a34f2b8846219a794c01901b13c9e0e4823c986f207461b4f258606251e50789469e47171c6504f218cd62b324f3ca1f13cd3c7e10687489e3b207c44048d790362202465cf090fce00d446b8a191196212c3dd87b900493c6e26587169e33) (ReplayFast.packedGroup 6 0x2bcc1c5c6c11fa90e26324864716b2306442f427d871210146dd827d15262a3c52b8a9514e22a4454f85c10cae0e2c54e83590ec620a47148a0b141212d42578c051936175c03880691327257430c8fdf0c2d0e2e738838b151e2a442e089931d130b744b04e098c12210a4c9ce7107162a445498657151e17044d789c70bda17bc349869505ba15fc5478a910b82230448789a112263a242ea861909fa12dc65a88ff132616ba1c5c6bf0d822a5c3f98a9884fb09f47de8b9507163edc70485bf1f8138262e086571fcd2e56577865715c10e2e7db82df080a16fc5ca865714be2bac0d8838a972b0b7c2028af914c22e5473881b112a23e5446089a1128617542578fc484fb09f47048ad11606298c5778a7d1fd30d6416f85bf1052282c5048a13180a258464d8fcb939617b47dfcfd90d2538267df8a5d159a29dc56c85c705be0d644148a0b12c21afc7c68e0915a53efe2df8fe71f7e29545428a790ec620945058a091426301464d89cb0bda3f2c2f74fbf8b7e3efc7e0ca5f1f822ba27dfc2df0b7e3efc5358fe9118228246914fe99f7e1afc7f48e090b7e2c347e08a649fcf298457b8a7b06b20b7c4148a0b12c21afc7ca8e0915e109f613e8b009fcb12ec002897c9fb3124c2bf85d70baa01a427f85611fb109f613e8ad69f1b1afc3608ad30fe62b5213ec4050b7e09f452f8a7915d606c416f838b9ce20e2c46088111342250c2ea84af067e3e340ee895906610e2e35f86c115c61fcc572427d8b7e206c2028fe51fce29545438e710fbe3fb413e82c185ca258213ec5bf135e271c4ee85ed0bde1a4c34a857f02563fac4d089a7182624dc30c861701be038c248855b121e0bac1c3838b115222b45a48991119a14e416081af04f93fb635f86c114fe1fcc5404feb8bae175402080a7021612d42578a3900e629d430488e5107e25fc45387531d9e13aa7f3c5bf10360b7c7df8a6d1ce23fa44b0890f1cf625444e38c130d2615fc7f34fe98d7e1b0453287f314cd3f9e2df85d70baa01bc25a84af146e296c3048843107e0cec3b78e1514c93f962df840515f2298453d8e7103620b7c5ca8951135e17b47ca890f1022304c489894d0c2e12447e2c33f066207747c64f958d7e1b047ca4dbb9b763f127e5c95d0bae185c2ea869502160104248855d096a3f2c7eb8a551fc70b7c4b04fc59f4e2a3c5508a9514e22a444348fc50b8228bc602895d193e3a246c38d790c32185c27e84af00e201a47ef4dbb9f4e36ec56e8ad114ba2b3453b88690362171c16f8fdb945e28b44e98c9f1202257435f86c30d8a1b047e8c6190c2e038c45689911fa217b26ddcfa71b753f261ba88429b7716fc6dd8aed15c2297c53c8869036228b419f8fac9b7716fc6dd8aef14fa2c1c16f8869145e28b451989a5193e24044ae89cb0baa35e42f684930c2e1a4c2ae84ff00d23f6a6ddc5bf1b762a2452a8a7b10d228bc5168a33134a327c4ae89cb0baa35e42f685ef0c2e1a5425a84b7095e042c0208fca9b7736ec4348afb1f7e29ba6ddc2df0b7e28bc51689a5193e24044ae85ed0c2e16147e44b9594c206c45ca43899b760e247f0c81b11050e267d3838915262a3c5508a9514e22a442e08fc5180a257474485d51af2186430b84fd095e01c40348fdf1222326c51989c510d2219434a812d0b120a947da80e49fbf17b42f78fd70262258407282e11fbb22b447e4fc5951e2a4c54885c1135e271c51685ed0bde1a4c34a886910ca15fc09582a5116a233c4cf88ff196a18644de89a51d12175427e84b70b5d32d60958049020a039213ec7b704f90e267d38cb5151229dc52a8a7d14f217047e28c0512ba175430c8617096a12dc25780e101be038c7e585ed122228cc4348865083e0e242c48b4912c21b144544fcb93a216147eb896105d622b47e58991119a1d6429c87b713753f5e35f86c51f9532d616f8fa7196a2b745688a5d03622b342e38fc513a225744b086bf0d861b1436086190c2e038407188a9115a26447e885ed122228cc4348865083e16245a44fd18b0a3f2c29c87650966157c37e4cb585be3e9c65a8aef160e2b842e38fc5180a25744b085d51af2186430b848f00de01a4070855d1fae17b47e88fdb8b0a3f6625d897912fe229c36584ea9faf244464d8a33138a21a420f840d1f713f462f684ff0d2627147e3cbf71ee532d616f8fa71f8e17047e88a6f1f8a30144b085d50d7e12d43778a6514b63eb440e876f19693f567b98fd392c228b27e8c1b10b823e9c7df8afb172a3f127e6c56b0aea12925cac2df180a25144b086bf0d861b14578881d1f1a0cec420876f172a2af27c6c2df060e3e3473c4fbf8b823f344d789c70bda17bc349869502560cfc2bf81b10b823f4436186c51f9226844d58937129a186430b8e7901be038c2ad8fbe9f931b1436186bf0baa35e425a80691f913f460d885c105be24044878811137a304c4a686190c2e35e45028e7901be156c03783bd1f9f058445989089f9b170416f8c05128a25744b085d51af2281430c86170d7e1b0c36286c1096a12dc038806f00d203847e585ed1936271434986950afa058429c898f12113f2e2c28fc989d600144c24fc79f4e2bb452f833f0b7e06c47d68fc5945a3dca7d6c2df180a25144b083071cf21b0c3628f8d80e201a41de88a71a4a38de25b85d49b77))) (q (q (ReplayFast.packedGroup 6 0x171c16f85ed0bde136c7e0874d0fbe0ae44328a2f1202124c0fa82b90da206040c980990e2222a43e28981100e15ec27550018b8e3dcc8008ca0a0133fdc2e386e50bda136c80086d1103a3f043a682b9200f07d4802c00b03262efa800c2df15a640047b94fb995062b9c57a85c70eea3ebc7dc90030bd93ee64d78911180a28cc434840d1f72346456b500389c62b12800ca2f1466269448089cb1f7d3ee64888c9b146627144348421083e3ee456b4faf8ed22c2a0c7c1911f5e063c58e4fff98de3d047fec8bf14693fee7b9841d067e07947fe418f963e3e9c0c78a5514f63fec53c4ffd9b723e927fdc5c71ff629cc2068c6f145e28cc4a98c9f139617b47fe8fff103a29fc0f282e5068a0cc27ffc83f0c0236fc51c4ffd8ed21dd453f84e314e93fee1c48a811ee60b945178ff5193e29fc6bf881d081228e20c7c18f15e93fb63ba8ac49c170dd4423418f9f4e0b7c2e8818f14be382c553840d06a20edc6378a2f145a28d44a38939117e39f618283911e82115408280430252039c03a88e911f9382e1c48ae51ee628bc4a98c9f1b6a382c4058e7d15c61da440e884108120cec7ac8fe7883a0cca73eca5f0fc23f9c73e81e518b139f641184db09c62aec73e8fec9fcf1d4c3ba872909c62aea705cff50bde2b8c40e84091eb1063e16f85d10b8e3f9c7058a59081a0edc6378a2f145a28d44a38c9f120224e445f85ed071e0e447a08493031e037c07188a711ca01d419e83049c170e245338ff514ca20742048a371c163dca7fac6c70fc2258451688649fcf171c16f85d11fce10341a883b718de28bc5168a35128e327c4808939117e39e418285ed0bde0e447a081a70082124c06f82a69fd7239403a4fe79fd63f9c3b4881d107e18047fa4ff98b4213d27fac5c71fea17b47fbc91114663dca7fac5c709b63f043ef88651fe728bc64f8ff19afe29327f3cfe71fdf1b1c5854fed899a211c294837500353f9e2e382df1cf6258426d8a2d10ca1f7c7e08fe71fd72c4c1c48ab09fcf1f845854fc18da21da440e87469f5f2a0c58f8fa71f823ebc5354fc19f4e3ede7b98a2f18ae36ec58d4f95898e12926a9cae90f6b0d6430fc82909233f1c504427d8da21c3a0c8cfa70d0e0e0c13e8191160a298c53e8b0715c20b7c2e3849116063dcc5178a35128e254c64f8901117e187c555840d06a20edc3c8cd531cf1187e1c48aff0d8e2bf440e84091afe291a248c5c705be2bbc5318dbb14162824509894512ba258464d8bf7139617b42f7886910ca16342498137083e103446c8aab1f6e0e240d38aff115a1e4430f41918d0e0e0c13e8fa7032212445758af9150e2c845368b250b8e36ec0d88c2b1f2912465418fa705be12447e08aed14be2ba40d88c2b06b21d8c6dd8aa7141628241c489d1128a2fdc57286f7060621a443287e70f6a1edc1df8fdb8842107c5b54fc185be171c4608a091f822c8c6dd8a6e9f830b7c2e38fd49b770d64414449189223e9c3608fc11b76297c572838918562a9a7e0cb2314de3f045028ba919c136ee3608dbb14d6299c1c48fb114b220a42068fd1995a28226ddc80b036230ac6dd8ab306b220a47caca0b1412284c4a2895d19362fdc4e585ed0bde3edc4344dbb8d823e541ac882917f236ea7cac389162936ee61581b10d82202c1c48869162a0d644148a0b1412284c4a2895d1936272c2f68fb70bdd124616f8fa715f6298456f8af71856171c1ac8aa910520e245058af3070b1b044b041919f4e17440c88aed14be29e45758c2b03620b7c553838915ca1b047b98a2f128e254c48085c90b96107419f8331066639e418381dd012e0efc153c075115e23aa0edc81d1f2906462e38dbb054e10140c88a8714da2c9416f81b11fb5064654184050b8e0b7c1c288c1121e25844718e7b138a250c4888913145a17bc4348a6f036228147e08ea90c2e1a5430c824504d214d424885330256037c07188ab119a22b45a481db032124be6bf8a52870b24bc1c28a6e925f1b0436286c305be10147e88fc1140a0d441db8943128a256c4b78391071e114c07182c5058e22b4497824c9fa306c42028fd118dd0a9e1538a829fbf10746378a2f05ca2402153c2a714d10e1616f85d10d7e1b0c36286c114ca299c40e838914b210341db8c6f145e28b451a8947127222fc1c88f4101be038c51b88a70c022394421807506760c12153c2df0b8e06c41c282a7164a3f6e7ed8c6e854f0b7c2e38fdf1182243c4b089011cf627144a1891112262544516895f0d261a5450285ef0c32185c434857f0ab6054c0958ab701be038c2488fc1048a0e3c1da83bd0902120c692833b057e23544538f0703b60a9a7efc1b10b8e1af436086491fa221a47e08b191d5228145ac894310be24dc14186170a5e1eb27e8c6c10d8a1b0c35f85c7145e28b44e98c9f12ba3f42204c6011f910e1616f85c7081223044878943122606c42e38619070a0cfc73c4fc591d223327dbc137083e21942c688cf1212186434a80df1f6d1026204841d164910263608409128a281420e8fc196320e2455b4fb7870a05841ab8e788c3f012430f44098d821b1436186bf0b8e26bc4e38a2d0bda17bc09b86930afe3edc58c8389156e28142048943169224dc45480490c313ede20f8d0b10c93e563b7883e9b772bec57c8a6114f630ac16f8aa90712) (ReplayFast.packedGroup 6 0x421a847ccb110d10126098804901cd42366898df0806700cc58f508b8276197c5a44cad8d7e1d6437c403395ea00cc20e8caca1130d0451b508790d242165169083985e37c2656cdf1195a286a840cfc500e941fe02085cb0bdd41f6455901b169141ee3698714a0f3133438b5077834e2d9283ac5cb009217ba839c6650b0641c60b08698a0df04b434a506d91f234923c9c793049941ae16f902d060a01a407350698b8a01a42eb506793c2238a832c84320c71dd43064c498ce63122830c58d0bd9417e3398ca11905406e332901a806700cc541505d903a1d4282dc6c11501416667a885ea0af1b1436188a8a0ab198481d403395ea00cc58e50538b8617144545045894e1c4a3dac6d30e2112b646a88d9115a12b4692418f8336098a019c7b50066063a81fc8c703be005410350358c762d64678403380662c7a631c3b718c53eb63049044840326a46bc41899182273c37b403394d200cc7d6903480673eb43098033088629a481f8b1b083a0b7c4148a0b128a0c1c03780691f7240b450989cb14122fdc50889271272219c43486670cca414c7e388d51692230c481893b1a4a23ec0b080e70d360e542d68189002a0b2c1005053853a0a7c1518201072a080c073876711fa231c00a5051804216ba827c4b50eca17544058bcca0970a741518202a07f184c0d881a7035a413c4148a0b1412284c4a28bf7139640b481f904b10c6108420f901b1f8f20a45058c051f8d412e4148a0917ee21a4332866710ce282c4a2902d127230140d382df2066412c2e185d5091e2582825c8af115a23fc46c80e72095413e67b8b02a0970a7c1ca503f9052282c4a2902d14122fdc602886510ce199c332841f1f8f235446c8d25095a40cc45640339f5a00cc3308fc6a06717140349024895b170c25685d49f8f184c7e39048a037160c3494fc7945e315c7e3882915653f1e51789471f7240b416f8a35117e28b449c840d076e3ed42298391071e39e418282c5030a01a4073893191fa23fc4568931189b40fc126403385be184c5358a59081a0edc019882910ce21a450586670cca251449c902d060a0e441c7806918993eb6534833f14d2406c8258661206629a47e38f730f620b7c5178a2d13a6251c7d683069f8f217c1da8e791f8e250a825c66114d2406c8258a2f1ee5413625a86fca097251c73c83b715614126434840d1561406e80d8cc697b3039c5ec824ca03706c48198a35117e28bc80d8ab0a08b1dd441f4fad80de411437b880b1f59411e1ba8ee6a08b1b943ac8cef149a2c2c821c60903b541067e78694a037251c4a9901aa07f170c81ec6cd1201318e0378f4118c60c12136c6e104ae1ea2019ca35117e28b449c8a2f128e0edc20686131cf23ed41368032a07716fc2f74fb5876e0ef60ab845484db0ef416f81b304da298c1c78cf7081a296249fc097146d00ce5178947205a28d445f8a2d12720b7c20683b71f6a114c1c883050066010c07388ff127e0b22816c2df077e3fee03883049f6b28d445f8a2d127228bc4a382df081a0edc1c8838f060a114c02180e7052e3ed23dac18f1ff640b43da8b24a073050c24147b58cc229b43da8b20a06f1b4c3e48714a06b0d6458d503399ee2c02818c1b10ec62f7473c502f83621bf27fdc18f0c2640b4592866114da0cfc7b98adb05be28bc4a98e7d156a10747fd8333161e2074204809714a139f651a88bf145a24e4517894705be10341db8e7ca05b18d456b4c4d853e3132815c07511d22362814cb5910bd409e45389970b5d409668a8828a0471fa4433502186b23ee616f8fb88ba70c1c40585d30df1309e6138a04980330041834c0d80de303468c501f8b861714453501d8b9e22b2514c40d06be28a23e1c7c3004a27ba80dc40d076e40662298e7903fe3e9280bc1dd11b940560d8901393a2251437c8dcf060d341e6838a08a0231f845aa500f8d9a40362e68960a017078c0ef8b4a9c7738ec41350098fa2217a800c5ad0d253fa6389870f051e073a7e5ca2f18ae3efe4128b1a9f730ef47a5c1ad0605354e4bf8978996f196c57a419183223aa2248c5cf0b9a03845a541918fa21b4c42f828d05061c543d487ad098e1674680418f9f4e0644372818f09222b6c57c8a87164a0b7c7b984938b7e28bc51989a5193e3f2c48044918dca3e9c249849116462bec5378add1fd22a22248c4931f4e124452a8a851ee628bc62b834d105112467d384931aa632dc5308af706b212447a54d539aa6297a65bc2df0dca3dcc2e38a2f1466269464f8c571202272c2f68cb710520d647df8a5c996f3efc56c4981996e28223c8c85f0ad62602249c493163d13fe4af89bd048a0e3a249c6e51f4e3ee47fb8493150229dc53d8a790b7e3dcc5178a2d1466269464f895d1396175c2ea85ed0bde185c30c86930d2a0104245853301be13fc05384bb00e623b44be449385be3fdc7d387910b8e124c5798ff515e21b4440e88411ee628bc4a98c9f0bda136c3a681d906762b9620e8fa48f230b7c5668a5f15ca16fc7fa8ae3103a210419d8791148601bc7b98a2f134a251c2ec8307094e0694679479186760b7c1c18375154e3de420e83b7145e28d44a38953117e1e42249c2df1fee3e9c2e384931fea3fec5334ff78da61f1442f870f0aea2606092864c89273e9c80484fd1fee1b94800881d0da2)) (q (ReplayFast.packedGroup 6 0x108c7838866a31f097c3d4518d88260cc28c5cc2f2316212a6b8c7631ae1462e60289610dd617525eecbdd060535c61ac81b10d8235c44135189829e05241d751878296033a8c2c0d92307035409f80a2a303057c22a897118ae36aa8bfc89b18bd45f636186c5114d45ee11c823d05560b5a1fac4b5179a0c1c40583f4a2f326a42ed517786ee210a883d107015d45d64888d389b0b16fc0378d851afd45ce06c80d522e304fc0be50bd8a5242f4296516f82be346c8b6c9a30d2945ae3b784f4a2d310b48b3c8911105459639680952015458e25b84af16c945864608a1aa2bf1b1c71e515d8fea3e228adc147086d45660a1817c9c3706cc70d51578f921f1c016515583ca1b2419a80991159454e1b79151810a0c6a8a7c3b5063d45362f8844d97be1cb2104c1e5012e138c3af80111a7226cc4db892711ee256410480b1089a0cda4c3c4e3002234e44c38506a297139c2748b4aa2930fdc1fc802c979f217c1fb83f9179d451e42f8711024a330289cd139066545162f8914392c226ba8a0c5c11a3144fe2df806f1352176289ec49909f544ee32f8f98a27325844a85137812e294a89ac9dd0e552e165c28950a2672adc2038aa0a26320541d683b30506100a897c3ad05060eca896cc4f07620acc787512b83961c42728c41305ba39445a9512993a6251c37b9127901a0c0a87fd0ff0de944960e591238f921f1c18c831d024200b25b1c1ab16c544861e887bf1099447e36282e112c144564559114a23b0f04605c3051816175a88dc36711bd446636d91178dba003288ac58b02762d22889c33305420cd226ec5c909ba17c2888c5e5024a310a5e1cf9b1785443e3bc80190a513e2640b8f88a21b1d8c413510b82ee0362337c66f190540c61ac9030a21319bc432503d8b8218627dcc29f14d131360378d2117532ea4182438b8b7e17bc6ca8828853f0e2c14f90c49857226c204429f9856107481e833f07820b7c6f88a211436251c4ad8bf717ae0c147dc838f0722219c62881a700d204d414f88d9006a22b44998c4c8f17257c517878aa07b0cfc56b83c105be37c45108a1b128e256c5fb8bd7060a3ee41c7839110ce31440d38043026a0a7c46c8035115a18ac4998ae7049a185481e510791ee26da3c5c38f0f16219a882ca1b126e185a49ac935144d0e2e1c58a68a1e7304c4874d1186a634421c5d0c521e60e2a881c66b15cd4406286849909a530865a4905711812fc640e8bf087170e2c6104fb7893e166427a4c2198422ac21c5cfb707164312875c6cf11590fd660585d887172c7444d90fd16260b7c87583f507162c027f9c5f910850fd644d90eb07ea2c4c7fa8b0b103a1da442083751fe63dca7dbcfb714d143f632290fca1ff2e644714c398362081a3e7c7cf187126d632289b49f6f43148798fb6a1fb40a487dc3f31d4d43e646a90f791860052879d0f3163943d6105820705320b2a879c66b21e318bc57350ef804a267a1facbef07ea26d2876c16f090543ae2df85c715ae43a631a8ae6a1cf138c872c729101617b2871c3c5109d43864e48eaf2002349286fcc9f134a40ec0538d78a1bb09e442650db8786213286cc7bb1099435e0f28fa483bf1b2c0ef872aa1ab126c2b484d2a18b431454150d39156055c1628b48a1a317f46ed50cf9156422a866c8c71199432e2e085d4a19313746dd50c782ba1a52862c033163d430e3688782a17f0a6c104403380662bd285cc60913f141ae6178950a0331c4438a877509a13ed61ab8d1098ef31dc1824e7980c21792726c7eb09c239346414ddb899a17926ddc5c90bd900ce330803298c737c46ed8692930f326c4c34033806630ae8428f7292570d4c6314033806629a2122c5c712c100ce6dd80331256091458e4c2186a210341db8869145e28d44a38953117e4062498c5bf0bd9091644b893105be2b5c5738ab11842196c2e0840d076e28b461589611272257458086bd071e091430b823f162614bc3e287ac9263184c85c8a2f145a28d449c88bf1261281e3048a069263251c16f8ad7156210341db83511f6a114c1828e7907220e3c7dc82c50086069c498906aa1732ac42068c6e9cfb215c3d3492b9cfa24ac58e4a0f903a283a495c5d11b7600cc44b90bf217228bc5168a35128e22fc49c82df15ce2ac420683b706a2115422983051cf20e441c78fb902ba0b1402181a700ea239449588a7201e093285cc033217236ea610cae718422ac2860c40d10d142fe0198dbb112e42e451a88bf21622ac285ec5930b7542e685e90a110d139f658e90b9006636ec44b86130ba231bc73e8ab0a17300cc85c8dbaa17b103485dc897156142e62068ab1112e2c7285bc8e900e942d638a89ed0f5942ce58a86c1160542c620690af876e3d026ddd0a31b762c6a73ec3511cf936ee5348a2f18ae36ea856c6e1103142ae06f86189997076466550a980221412853c161119e2422852c11500aa02225afc75d03ca209c5af8fa4a147331c57a50a18cb62b9a84fc7c50e2934be16f83bf1a5d318e16f8c62a13b08fc3d4403380662a0a137c3c3109a09bc1c7509b8b56137c28350998f7e26ea7f3c2e51fcd425e434841f0842213c425869320360f0c2b18b6a96c31d740f28b61104d42561dd815f08a9421e20e9086a12725345138df09f7723540858fbaa123047c06c50878cb6) (q (ReplayFast.packedGroup 6 0x277e20986bf0eb207944ef872aa657025c5178c9f20754ca632d8ca4a3d7327c8f553278cc22e5c6d38f989b1b0f2c6c653258b8e19ac68b4e97898e3a5a991c869264304dc2f7531f880a219a98ec5bf1c514c6e1e7884ea63312c42ea531786920cda98ac70f0e2a089c3c153138ed22102988d18b09754c3e1a3806f07960b745c292f8a61b4a0422a530b916a270c33b5309812a19d42f750618b1e4182624cc9b17ee3122983c1c5063d4c1620a87ed10cd4c0e5178a2d134a30bc66885d4a60331d48d452ff8776213297ec08b063d4bee1e68452a5f3104c5cb52f7802e02ca0aac1550d294bd625084faa5e709d422952f1904a2eac37c52ef81f60ec2976c7b30ded0326064808ea5d7171c74452e983f608ca717ce2f10954b9e1e58304a5cb042c877d0ef0b5d28c64f08a311ac94b8e32a92e18b7e38fa96fc15f18d54b7624e84d6a5b72e64511884aa5b3127426952d7893a49ba96ac96125a725445cb52d18b8e3f4c91152cf9db607d2966c06120494b2e1e58f2ea59307643a64cd1894e3344425474f90261d3a963c40510d14b1606b80d900a6028a961c5af0d314b06295913d0a594afe27d84a1093e1e9a95ec7c7098a4aee3d385a109494ae63b687dca56f0f9c7624c0f903e303a2f4c80f0bd14ad65508e5315314ace0918cfd2563002404552af84c21eb2953c31d0632048495352ad85de0c64955c3e307ca00b2954c2f10dae0c7418c87110e2604842bb92a7852200b2952c66110ca17b42c684ea96df1b843cb828f16de1f52951c25f07560aec3d452a18ee2300a8b2c815075a0ecc0928283005943965e88c9b21ca17b42f987eb101617242e59164a1cb2f4464d90e4a53f0db41b7801aa53b006c293529b922628ca94cc2bb088200e440352978af24a56092802ca03b173480e529385de454282bc95d0c2e40f443485890266010c08382a5119e23645a488ff115a415c07282eb12c14a461f4885ea51f17045a1528d83e21d226a8c7bd1aa14a2e80086930d2a16ac0868b6aa51313bc3a652878862220a942c88d0ffe10bc4405283912230da940c86718a204bc14e8b48a4ff0bcc36c881505e200341778f890ada126c24f875103ea30243ee527da4260b9c456527b804a27bc3e052798dda449a93bc07f010e03fa4d1c071218e268c6bc498f8a72263c47f51bf85ba46fa93ac2dd067a0cc2939c3310666079404b8a489b77146467e448b891636ea938c12502320eba937c57709a549b63358864a4d717fc06852698ad215428cdc2832335499e14482d6a4cb0d848c052638d8e2402930ca2f069222e292fc28104c54976140831ea4b7046c2415259823e05ea92bc11901fd2f761a182dd17b939261b28e48a4ab1b6440f8750a4a70c6c18f836d03a14946330869296c712dc2578b6293771afc92789bb20964942926c5f10b1617ba4ddcbcb13764932928d00b1692080c13a88aaa097078c825872aa1fb226487e524f835e49360d48b64a49706ac1708306a493025c05652478c06076a661ccc30bb149162df924380de0fd2849d09317ad463e36c87f7231d303e3f9888087eb1d9425a8c0f07e94906301883ea47f138c91ec5c70cae17b291dc0950cda40ea91cc2c7035e080a91bc67110d148d63398c82a45f171c91743f583620fd44068bcca4671f84433523189561b0c37c522f8cd617ba916c15f015948ae4618012a45347844078d18a44f17e44478842a44b105c5b552238cd621a2910c5c70cae17ba90fc5a11109487644b8840a437168c3d352198ff21a0c443412f825a04bc4345217855a0b5a14cc2a1053148560c5818306050a6614c8452a13f1b4c84f521385d217144b052118afe16c22c0c69b0b0216ba907c4a916c948364a8920b980a361a904ca2f012e254c19b520787ce0c7a902c097066d480e4a991eb945e32aa7a5c09123d50f1e1e38f4aa4030f1c181827184e2114a028c06900a147fe4448402a19b433400951fd8b161ca28fdc2bb087d47e612f8433076547de1e5841305ba0cf45178a3523eb251c4a988bf06060cc40ff91f0a3e719ac8478ca6a3e30f2c22951ef85ba0cf4208809b066541de0d690769ff70f247fd4c559052315422a51ed8ce6137c2f651eb82a60342696c33d080e34b28f4c7711089479e25788aca3cb30c459851e38d8e243a8f0c3cb23bb01bc8ee49a980de26a468d51df908620fc3bb8378a3bb0c144a391db9442329a6c5c5c11a3619ac6c551d9935e327c617895d145e213c1da91c0a26b079489a51d783ca47562718ef887eb06c43b283f4a3a731dc42651d183ea1d228e7c1f50ea147363f388d4a3971094199813910d147263de884aa38f010c07251c59052470e6ca85f08de7243c40889611826253450585d9060e1bcc41551c18cb621a430c840501b60eb24b2c8b312c946fe35f8e7aa217181c88551bd863a116c18f51bb868642328dcc959066945d626d917512ad44762e0911ca36f0dd45e4506f8cc641ba8dac09b0bdd46ce5ae8334a36322cc4b283d4a23b01bc88e51af918228228d6c3db075546ae15782d49e07108478151a98b82175a8d3c457021a114a8d2c88b10fd468e2b08d86a343467c22a810b1af1467e0878d78a33b1f7c435519b873a098a8ccc815085a224c8cbc67b110546561e08f2ea32706cc1e38302a323) (ReplayFast.packedGroup 6 0x3fe43a654a180361492a4fc25d007952763448886a9370fdc18f54998ea21d243b584f4a92f1ffc44054958762051c07f549387560ec421a80fea9230f7c1ee802ca91f1dac673548d87d61f3aa45c53316d5522618c8dd1063d521e4338c511a154bce13d92f284e309dc1385485868a0b9c0ee918ca90703fc016814707d209541d554818b4600f2a3fc33b063a3eaaa3ed47d14c61d7457e547d8eaa1d8c532547b960a1d8c536547984f646c292bc3b10756051c92b54778b7e46bc41454758b8617145d154738eaa06cc5e5947184f60c0aa37c4f10e9551b65759223164951ae35f87550de951a631b86330059519e0de800c978702145e152ed8d824bb2a32c28d03a9518e8a4885f051e0c7aa30c6850079517e45488ab05c20f1aa2ecea90fb1516e0e5912b0e2615dc9535459963e515e2098ab0a8ab2f445ae9421101a0cd2a29c1e515e151464099424a89f1aec2b885b8a89b2fcc9114bc3a2a20c745e1828d28970494200544985220a3c190544781020d9c7af5445904a284c4e58a0917ee282c61786610b7e359478486951b5e406c434812f054a429aa21c693218e43ba825c76f0a4e148c304801a9e272d643d44c6182324f1a494c43307560ad444344e1829e3c4a223c4e10b56141a139c33f03ca1d6435f81b10df2273c4ec8bd116ba24a44a693310e5a0cc419a904b04060c0c183858d026e09cc223810f11aa3182a20c815102e1d347b1943f857207d2a1ec63d2877190401654398f5a1e9c15a8262a8631e9ca1887aaa86f204c43c87a6a86b101ca19c3491c2950c6370942f8566098aa16c6390c7650ae8a49028a853048c18d5427912e40d2a12c4cd0e1e1c4c7a994238af20a3c01651e9903a47a272dc81b1cb550860f2875f0e59507e5ef85f2a83b166424f8550a83720743b88748a8330bd400654178ffe221a9e3c145278d50560d28292a8271dac3a4541181e60ec2a07c2590f5150363f08a809237246c48a540b8136471248cc1b511622462a04c1770d75501e00c860ea38f187430b8135238d501611f8292a8071b045a1540188624ffe217803ca7fb0b948d753fb944226946c353f98296017a9fbc6611b3e16fc5178a2d1466269464f8c2f1396361c6bc85ed1096213c92884b7021e13a43df90ee845708ac00d53f586ee3ca29f9ca2d16a94fc620e82e506714fbe4258cb11949013602680e4a7db388465892fea7d707bc11c53e992c228b443653e79bbe39b29f2c67510d204dc2fa4c978fc2325a5b7c54f0a8e03cc07d802d16de00329f1d2ff27c332c486053df97ee24dc43488650c2e0a942c48d0aa7bb153c27a53db89c61d5c64b4d0f8b7e343a9ecc2e514e14f5e2b58552a7ab195c3494d49867a35229e9c5bf27a3458442553cf952a06c452b53cd829610da9e5c629023203f29e4c0270ca54f1e02c80fca78b29cc51c8a71269b0d1c9a653c38eae2b129e0c6bf0e524efe3ac8a68a77b198c80553bba76e18a408c93b98ae2194a9dbc5910ace16ea9dac3ff0c5204642ba8652a767057c8b68d18a45b01bc1a9922ca763048420153af8b7e39ec40884e909ce256470a53ad8ff221fa9d5c7fb11014ea615d8804815b0cf416e809700de057c5cb8d4301594e9e16e85bf00de0d045cb8951180a175a5c2cb85172d4e9661e8a04a74713ec9d0c5290a5615bc26b539f8f621e9c7ba52f9803208f28f0c01904753f6615c803c9d031d647404fb990163f6214fc1fd053d31361ad8c4c9ef721847dc403385f600ca70dc6df23c136161a392f890070b746c248018f0e3dea3a7c7b71c351d2e3a7874a8c9f200401d88028c97192c014864e9327171c4c9527d901a49f214fc861053d08261a282089f730bec7dc403390c200ca95ec75b1c7d478629e92bca23b0b7c88e4e51867a39426c2c3411b093a5e24e8e96941b0d845064fd786a647821e3c351078d125624a8fd69f17168c7c54d678d8e359a84cc7592131281e40e8a069f1f1b747c752af8dc24aba913c81b244d49563f99254a5af206c58f4f958daa3e520c7c2b1031d1c0e38192d6a33706848cd525f832a497a9cec5290b2614b2673cce700794e6e3f987a8a73330cc416539795b6415459253959442213a9c9c65f0bd94e461728334a71f0b944fe538d800e0714750538b8796375e19e8dd6a71301842ed4f319e6213429c3c2f510314e1632d8692a707001c04453818e4235929bfc3431bd94df61e091d2a6f701bc1a08304a6f30d046de53778cca320a9bac08526e70dac18e4b3d89ea2cf29b8c3c110994dbe0e5936d86ca0c629b5c81f10314da60ce81f4a6cf07d49b2c19d10314d8e2f48d7ea6c3064c0fa535fa37227929aecbe71f314d6e3b4881d10894d6640d8891081125960ca81d087b325941ec53578bfe14929aac06106414d4e13087a8a6a3021418f4f179e2e20926afc4071abd4d3e1b585ff010a3ca29a6c40721294d2e274913a8593115422c829b05914d262168880a68f1dec29653458016135a9a1c2dd06694d0616e8a2112a60cd299fc2f507554cf63f6886705424cc2600c33f18013cce16e8f32a677102462f8088a673002404453379bc6219a4d8c6610b7e26c213ac27504f6116299ac5630d354cce13982c8a6631afc395522986a648a2997c7b30d82351c37b83b5034a0c62996c35f2219))))) (q (q (q (ReplayFast.packedGroup 6 0x5624afcca0b2bef30bcafac84b163957ce08c814701f957c61d18818abdf130400655eda5560c7aaf5c4bf001957a65348ab123ee2a0aaf3c76f101157960a78f8b007950c615d8fa32861578e07d800ca42b48540ff55c19646570441355e1978a374e1798dd2a1532b0c5338b092152292aaefcb17161e394c5364e8f963e2c4c54d8b0b14d22a0c80182df0d8e1f8419f8e8eabbb571c58f54eb85be53aa6beca83163e21a45178c571afa2c6a95aca97256a295aabccaa105ca55e22b4c5690936134214fca9f164a29b414f8a86abb72094aecca9d16463dec54255d7a1e6361aaeaca9d150a0b7c1c855d394122fdc4348b1ea153138c8544ac796462c545638b0d2466138c6db8d66aba3557c6bf8a3aab9f0eec55855cd85be0edc1c855cb95ba2a8458c8ab716222a2459182df06aa57263639476ab8f2a0c7bd8a9aab8b431455055c3893600329e7d3cf14e15036a068a7eab830d0c54455bf80fe0032adec50d2b7156ee54d937d150556e624c84f4ab473dd45898a9b16022ac4ad192ecab6f2a0c16e8a9b163a3dd4a7555b586d60c6aad9c679007956c60e98292ab5f1dc440e91ceab5b2cac19e8ab2aa571954a9555ab905e2062ad4c4e3298154aea958b1eaaeb0154aba55a79032210c16d833b1562569c57e93af15a1569e37a90ff1732557c51192feab4b3dd442655a3968a4bfaad0ccd52afd3df67be8b24ab3f145c2b784d8ab3b00a4015840089ab143424c84d4ab2b1b5c3859594ab372aac1e58a7cab3320e44178f60ab2f28bc62b9550a3af2a0c5858a69158a475c526559585ea0adcac9c25b03455646219958f886a00f2ac6c6552a5a2c7cac38869145e274c37a958b9eea2c72ac4d4b7104d561e5318afd15fe48ccac2cdb71ca5560e5859233162556068629551153955fea9b8868aafb0b747d89549060a285445f95692afa01bc5b08a5caafb2d8451b4c4d953a2a3c6268a3aaaf70aec15987a8aaf329bc5918a8906b229bc5888b61164555de9788b00aaeb045407e55738eee55c68628a9a99170b7c64548bb801e2c6c5858ac509c622ea9b2c81f26ca1d42661ccc3104955beab38ad6aadb035406b811b011955ae363872aaad32bc454b8aad14fe42bc524556795362ac45418af512562932ab2c5bf15ad558e56a86c715a555865058c052ac1514ea298a60aac32b5c5418c411499557e2df8a8eaabb28bc434555b807600e421f5555aa5a5552aaccaff15fa2afcaabc4e31acd555637c88012aa72a040d88a66aaa33eac413554f86ce4542aa6c8672a972bfc3f08afcaa933ec44165547964638a456e5445961e2bc45868ad314fe1114a225545807600e418f808b223610faaa1cc97163955061b694a2aa7f0db418c4c979eea2c7c5858b131602400c64b553d960a2c3c5368a8704e70b74139553b964a198457c55398cc22bc2a9bcb1f0cc22bd2a9ac6dd176554ce58f8b0b1626400c3f0915e9c6b2c7c5858e35162554c62f69003a0062c2aa97c1f9034554b66d08aff0d8e2bf2a95cfcb10d154a60d1877903f131fe58f8af50cc231faa93c66115ed35c65898a6916022c6c6b88a82aa4b3354434551d8dba0704a8e4c7f963e2c4c58086c110d231fc37a55238cc22bbaa90c8211031547e18c831f06d6022aa8ec1a30e762062a8dc6dd103154664a88a0b104a3ccc5274c6d903e31b2a8bc56328f1545613d8b6aa8234aaca084145828a0164051551389c616fc281898d121d276e3aa89db2661544620c841b1691543e0e58365064154361ad8c5caa17078c3f2872aa40f0bbc9035363935e25449b14567897a149c2b384a4aa1300b45e28448a7d706f49f555078032181406c55058bee53b2a81c2ed118154063f98886a9ff531440c54fd80c20362a7dc8170639537636881ef29b953e636887470ea21db40fa54f7837e2efaa7ac1c7064153ce3a8874b0da21e12a78c6d10eda1d22a77c3ff0a4d523e368948ea9db1b443b59424a9d70f049b894e9926a0e42a73c8f901c953962f28f530111538e3b9946ea34b19fc8d254e185a208caa37c7fd28dd537e1e58454a9bb1db43a654db8ad615525d7c5a3029e2eba105c271058e082aa6cc9171199535e2a79438a9ab228c44150958776425445b896ea423048c04545098a0a484428454d3847608e414382d6a9a31b6c00654cf985e212a62dc363002220b462d80aea99b0a1c16a54cb986230faa64c7ff0079531e0e692a70e291ade06a80cf022605f435b887ea98b0bcca61c2f1001953062df8e7aa57b0aac16a51cd8af2225c8e6848308fe047c1ba802d050a0ebc1d58ebf027a0bdc31780fea39b15e4145802d238749c415482d49de30dcc23f848105a63bc2635c7e92399113e3f086c72579112e2df91c310491126040831a888b1984225884f088a20a45048a1317ee272c2248c6e888b1984222844f18d631ba225c6611442286c5128c5717ee272c4148c6f08961a5248dc5c1204907fe1e5829908a60c0c90081ff03d6246c0db54b188261c8ca5854bf92a624043648e14a97b1ebc4f9818ea97732ec65e86090f0152e61f48f10a96f0d3c1a48a3ca96b217ca59c647229152c66f48866a95f0fc440a831910be52b614794ab8af21f5aa54c81d0ede4872a53c1bf0e2538d63f08e351aad529644b8388a94706f418c4ff98e92) (ReplayFast.packedGroup 6 0x53c20284a70cf621dc43d88192cce18ecb299059179e45641da961300b6015c1bd8a83019e55f2b09c40501460dec541956d2afb54644a2957d2c25599e58d965f104a282c6028c2f298a5974b0ecd8715b522eeb0e88baaccb2b1c706965f2b9659766f88a82abb3576458f965f1ef64c7453b5179953a2a141e09178aca32b6c98e8b20ab4f269462b95a6ac272b6454e8b15161a2a142df8d872c1b1b1c16f90f2a2f32b6454e8a6b149e2a14037835705be45e2ae5d31d15b531360918125063d22ee26a870b189a18ac2f188bb2ca210e4b2e95729ccb00e4b0648bb989a18dc26a86ff2c2222ec40d88191c8e18a473f859d0076399443f48bbac2651a431a85e309aa1334315870b0aea101425387530f06572c21796151636209445d82d3141628246178b5d163a213c1da829304ce066c119833b06e22a0c16e8df10666025c51d5615978a543aae5d611080a10dcae582b3055a205414983b507fa0c741b596151635584eb0894690c6a18ac26a870b0dfe207c3b488192b9610bcb098c6d08d6118414981a104cd572e45184372af30aec43f4c4d89aa1c2c37f8575080a129c3a98cfd1b76406428e85170ed61de4626957916fa18bcae58cf7183211ac23382932cc60c6415982f104cd598eaec90c52cbf2a3caaf8e28ab9722845e795cb2afe28bc62b9549163555e62ba84050872597c09186532cc255e45e2831900ae530ab30c46508ce1aeab2fc439080a5974abcd5c72af159768de94312985596e5478add1ef629dab2ccb1d2caf2094b2aca0b2c1730bca3fca831be22a6a626c575203251fc5be862f0c76594c6269611086e55d401d960aaca7223467b4c4dac2210140be843700760acc1568e7f052618a41da914901b64f1c54180d105ba31341c889392a3122f645e8d86ac6f38a456b547f8aea4064b2986312c6e51faa04c893281158deb0895750c5239fc2ce803b086e224c35d887f02ee119422f88150632023aa3fc5752ca618c40169611080a129c58e9657086e224c35d846502ee11a422f83210526099c0d0947f15b22a149d38a4ea8ff51fcaa8965514163014b1b5657ac22101401d82b3055a10bc73f82930c520ed41fe80fd00ba595419d831cacab213c86b8a20aca715d425386531636048c08c8125163a20945058c05185e213cb1b831f05e20bccb20d5c30c5158de6c3960195060f04547543185e646f226ac4d52c021884a18814f0882053c5c3560189aa56dc28c851d2c0218ac2f19469097e58dcb28877b2c8200e401b814b028e579c136800d00be0bccab85641887251a422082bb2af609b4409964106ea102423692c4aca318acb27c4050ea6592eb258fbeac9b2be46638b24ac9728245fb9643aafe2c7a5f1c257007a1b845f15641ac861102b1bc4d52b6e580425f85e30a2e147428c857522025904218842f2c6e59163fc803cac831d4cb20881b0ef6591415d8875086e4f344218141028e03441bc86291eda1e7cb24ce250019591640d94690c6a18dc315840504da21fc41c96450296051c006805f1432205c16d87a9047e2c745418a9b0782591e6f88935071d59160be843701b2590eabd9431001a028440b862500bd5906a3486350c561014451963b057621e421b93cd0282051c06886290f3e4994b1fce251eda0032932d63f153e2be455a8b21150e29441db9264ac7f58fc5498a8b14762a7453883cb24c958feb1e884f2c2a30bca8c8a84ac7b0f041dd8a72ac7709b443f8813102a50dcabd8625279a58e602f800cac6f3cd401e56359f623d745595629953e2c3c5908b5f14d957fe54a8c3f1555435e4a98c57104e2a7453590d7161956de2ba95fe89ab135431595b72c52583e0a7960eac672f1418d5631978a0c82b17c3212c5b07040065629ab6e58a4b088440abff4354aff84d2ac5300ec73f95ff2c5158aeaa68b1cac531354315803b1cfe00dc2ba86370bba56dca34863509a6586c3bd84392c5258ac41a862901fa2864ab8562b98be55c2b14c439055a0acc2308467052655c40e08a19001956de26a86352b6e053c43e887b0d0656f4634961f094e1d4c58e9627ab16212cb12ca2113a6588e37a8b00ac432064b118e2500b65882b11c00d01460bc4b10c0d106f1587e35e87512a5956deadb961d8012126cafe55b789aa584431a86370aea134cadb96132c36206c3b78437112221fc2ce86291b9a03f2b0dc7532c332c6c66bccd72c2f562cafb5615904a282c617884f15f22ad49328a50ac2700f4b08c039028e582e73f8628ab6f135428e94690c6a18dc315803b006e0aec15b82b3055a10bc73f862901b603f4adb887f1b9a1dbc45155b7880a207c40d877f2b6e071c1498233076a0cec58d958b1e5e2c7226ac57507fe33ec96e80092be613543178629029e582cb07c68d2c1b00ec220560b8016002443b887b2c0e217ab04c5bf1ced581e8a48e38ac0b2b4498e8b02ac07275c5cc8c131422569e4128d8715b113562ba84d90a3a146496e8cfb09aa0ffc25395a72c022c7432a84052b16212c847d08f163d58061ff8cfb2bff0024afed5f30c5157ee35d846510855536a96884b1442286c4e98bf71efa1bd4aa655a7801257cc20287530c5219540a7887710fa21ec341867b18d200f43298751085e028c091811f2a5a0344ac595fb2b4e2c72afdd58b1636)) (q (ReplayFast.packedGroup 6 0x18941d883b5255654f458f8de32afd54ae3d582bb2bce168c642cc8500193ebe21984352b4131fe2ba83970872101463f86ff0e161ddc80c862b0bc651a4b089437117654ac21f83dd16ee3ebc3128a8307622c7c12a957f001a28bc02f895301220b74199833f14d13ebe20287690eee2ddca34843f07ba18ac3ba85bd09ee2a0caa2862307620954006805f01222c7cabf8a2f12a60b7419c8faf03ca29a2aa2c64f0b4a00f2a95c439072e15d463f86ff0e161ddc80c9469117618acaca4d7d874a18a245dc433085a206c16c88bb103131fe2ba839708720e0c253875309ae134c2f1863528d21dec3b7958b18fe54f4425952d2c4931fe17792ab286e0c6c0e0883512e5312e1779646872f10e42ba84050ea6576424d84992902584463f870b09820e5c5be862f07d24164b27803d0b7a312c450846b05260e9ca958628989759c443a85a4872f576463f84c709821c2c21c94812c22127424c849b0aea129c3a98d7d0c6200b4b3c8b1b1896208440c83a5072e18a4b2795b2989700240518631005a1d4c3b6801f1896593c01e843f0cf259cc31486ab074e0e94149954508c655b4ab056738cf218a42d283a52ce5593e15982ad0525312e202839b255618a47d595510caa312cb275561aac25542b3cc63100121d4c219842d2ce200f431483a707360e94149881905b208bc43c951f0b4a028c541808d0d561acc0688b1b2b12315c58e9677a3b62ac26bec4050ca603cc0918629286e1954b388d7caceb18a408c865298ff10e4aec94812c22126424d8575080a129c3a98dbb0c5618d425f958b0b7a1df4b3a8c7ea903127424d87ad2af62d041d38629029e5202b3ac433007a1a0c3fe85a4ace71cd440c56058dea2e645118b1d1cda2c4ab01d58b2c061bd4b02567188662e1ab37c6292cdb0e9440c566b868629f2b34caab194e29f2b33c2590f59593e45e8adcabb336ec31595d92c9d598e3308af2ac9b10fcb08c14f2c21565601d80372b2a1a346ff800cac8f0bd40e9563b902e1b84b1c55d99b7618d42f184390aea10b4aec870b286e1d4c58d9637904a282cb1acc2f163a583e54195ed994e2ac2af2ca871e662942aeccdbb087218d42ba910109a6145c21a84330ea65864ad0c03d2b031a0c3fc8f34aa3303ec7ab543785de57b2a04c2550019482eabd82590f521eb48dec54d1011435e1d386289b771d4c43848bb87460e5c1494871894e135658d843daaca58da21cc57509aa1bfc385843d2af621c486b8dbb11761da43bb87752032007c31585e3087211040a58141237a034486291d59526295c5508a71151a2a5c51d81e50cc2475286bc00b2bca21ea45dd0d70c5622ea86bc871087a135437f84a70ea633f43b58779104258fcaec4fd18c421e9c2d188089b7717746dd48bb90e210f426a86ff2af61c2c20287531176178c31a9469087239942208141237a3f443b682d3101222743d490d70506121c1b89519185e482c5178c57104a45e4590520ba41655fc550520b9be259327e8d0c52b022a4c7e88aa0a37b58fc40a91bca1af2a24ad08a8491771bfc253875319fa1dac3bc9663104258fa438c43d09aa1bfcabd870b0aea22ec43d88710eee406440d86370c6a51a440c82db21ae482c218960ea41710141fe82d9052608fc5418a9b163a58f4b2350d7903658fa45dc62110fa1e9a438c43d09aa1c2c37f8575094e1d4c43d88bb0c6218ac3178cfd1b76147428b876b0ef255ec20288712812052c0a0843106f6035cb1a90d72c5145e654e8df11509435eb1a90d7144245e4aa8965f241630fc5525409aaf650dc21b487190e210dca048bc52cc2499618c832105e6022a438c1412c7e21c435d48bb887a21ec26a86ff2af622ec26686370bc6177431a963b2cce1e0c9328431286f583c40c94370a9a5002619cc331049583e723960ea4cb10143a98437279a49940a080d10462034ab33c6ff103e3cdc3b68b830fe656f49b48750ac7710f443d88bb28d218d42f184d5099a1bfc2ba93ff0f065854451963f10f258ea9ffc81f29fd22ee21e84d50dfe1c2c2ba8cfd1b7614743bc88bb2af615d49ff84312ca6194cb32c1192c1f18a42a6803ca7ff10141bd8437279a050406b956e917722ecb1f4e8f869a2d8245dc81510e23134a16865290f700242a795fc887b13543858575080a1d4c45d814f27fe130443d843d0ed21ddcb0786790c6200f401682b3055a0a4c7478bc50871588644b8cf6958f2bec56e8a89156e4ecc529443d90f613549ff84c70982002c45d814f0e1615d42539621158e2df4317868d007610f41338cf7183211ac1494ac7829e10143a987832cca2b1c58f8439088256841b28bc5055a1a7c3508486ac4321ec26a93ff098e22ec3858575094e1d4c3b695d9029e10e47328441178a1a3415982ad05265486318802c90f713549ff84c70982126445d814f0caa1bfc253887d10f61a0c634875115ae16fc6c389a1193654c2905d20b14154ffe9ff95210c56583c45d53ffaa4218d42ee85e30c6e1354266862b1176053c37f887710f61a0c40c96670eee210c00f93ff029e4564b10566790f61d4cabe95dbacb22c6aae9ca0b185e51fc58e557d9c4a530aa90c8bb09aa1c2c37f85750ea633f46dd90190a3a1dac3bc957d0caa10143a995212ba6576aa90d4c52a41584e2df8adaaafb) (ReplayFast.packedGroup 6 0x553458e877b15362c2c5349713ae262ac2b8ccf6d2b7d55f621e951d2afa206c38584cf11225c641cb88830caa4d643ba877723ad5c6662f8369178a1784190557d887a206c37f88190eee55f454d8b1d16165c465348ab12e2251fab8bc65523ad5c2e2038aacaa3b465c67d531d836258228cbc43d0eea33f28c0c31f06320dbc0454a299036223c8cb443d8ea64604385843d0c6a33f43bc8a29163618bcab8862f0c6a15d42538bcf2e162282514d181087a18d467e87790ed61c2c25387531636594c5be86352e0e597c4128a291f624f6498e8ad314ba5a945b04a2987ee28a40308a0b141230145ae85db15a62f1e74e8a5c9453531418f443d963654748c0843d0ed633f431585e30eda15d43858a292ae25784a618bc6945318ac3b687532dfe28a2b8aca0b2d8f30bcb7e551d96360e5c21e91810ed633f43a9862b2d8e51a42f185750e165964af0951d00195b1e40f88a31106220434296c6ae2730fcb88ca2112a63a729f0d3e1187d5c3e617917894532a7c5928a6d156a2be43308a28acab5954aa8570bae160184b86c825141630142ed8ad6ae1753145e35709a9962092b83d31d154910f621e8b1a9d3b079474e570582d60dfa8bcc84f2c7a29c46538a8a887b460421e9179099a178c2ba87530f065c14b0a9658ae0b2094b81ca0b185e572ab66d63d2d9629c2ae5d6fd163945e62ba870b094e1d4c32995cb16422b646c389a514425c048bc55cbacbe2094ae58a0b180a30bc6f896cd2e035314626443d8ea610f458d51b3a366268221ec62b094e10f2719ca211f6238cab7fce0d2dfb2a6c61f8ab0889f2ab42278aa2adf71d4cb745011abbe36dc80856f9812e3f9a227c661089d5bde546840d15455bd66c38ad4a90321a4a4087e12dd511be18e846f063d5bce5aa964710cd5bc61a18a82addf2f149b656ed97ee2d5495a5547adca551ab75ca97081a2ab2b74d58d104a2824b73cbf72dbd549ea938b22adcb16fc56e5625ac4a38846b28a92adc71fdc01e56e1abc20032b6fcb5515355a5e19d969716355b760898e46adb70b3c149521b8a9a486ab6cc66115255b5e08b8e46adab1bfc40c4c6598ca361a1c9c5c907255b4e595882d141624e454d8a832d5e573455856d19afe2922b67ca4d200634e2b66cd8714ed5b2e1e58a8aad6b220cb5a8880ad935abc54d56c78d065322b62c9e128415b0e1bd80cead83138ca10439387220e4c20c841b04962d2ab5fc4e30d8e5af61728e7aad772b4c68b8ab8a4b7048492d56b980f62f1ab5bd49f2d6e560401656b781e20032b5ac7fb17115ace3fd803cad6311fc24183711d7d53664278b1c836b53640da56af880e2ac2b56d1af10495aae01e8f8f001946068479180ad5307a4b53c09922952ea65d4882680a7014c00656a5880e2a92b51c381142d5a861b2831cad3f20945048bf72a6e21928c0cfaf230149763d382b50f5946063a991810caa497458d882514122fdc58f969d9ee62a6ab4dcf73152d5a5e71d8b1ead0f094cb4b800cab035a3401e525dac364974b43877d2302143428b958119f61a14a348621007a5a663fd8fa2ad2f07b40d1569595060d0c1825181a4ba5a1c58d877d276a13243a985e328d2576ca629180ad2706ec0d15691a4d603541b8817cad1f00dc4045181838e0c7c18e8bc7076a0cec1b59589141630bc4278a9f156a2be4528840723015a363fd82530f515a2e07b800cad131afc58556878ee6553292ed61b072e1e143bf850d19f6178ca34925d1eb73d6ca80525d8efe1b64ab8951d001a0bcc71287350f520a0c92e5501903e54027adc6d91e6e303c342887324aa3d6c3d456858ffe07c43a856839eee2c4ab40c1c7063159fe168847eab5b56b4541567d883a2a6aa8ec2f12a3a0704b39567b8b3a39fab3cd5371c7559ce141831eacdf19f4ad9564788262a2ab15c3c10725527e370949f0f5158a637082570f59276e0f289daac4b2adc6b28aa8a7b30b749ec55e795e6520463755d9883a2a7a8c1c0d91432460a7becb0716322c947be8b451cd9404654f8b0f20222c5aad0ca95081a2aaaaa6c57509a5520654c840d155d4f160d88a86a11f18d467d4faf8c5633ea6beca9f164229b455a834d080e58a263fc4071555118eaff884f1cda3a7a21cd3c514f50e5e25387530aea10e41cb8c7f0936126424e94812c2235f438584c1098e1da43bb8faf0c9e007caa68027211e00f421f8eeb07ba194c33c86290b4a0e9c2d386ab0d660a4c23192c5130f2c2c5628a692aca261c526559596162b146ec8b12ab1b2c2c3f08b12a11f1014b2783b507360fa43148655163a423c427554d880a00b40798629163e19544348a2f134a54ae6c38ad69afb10e463f94812c22127424c849b00160e5c20284a70ea654ac31a958b1f5e553401e962b103a56bc40c85a31af95536ac584050ea60aec15b905d2c5555161b4831aaa5710e463f94812c22127424d83970aea129c26c877b0ede1d4c7d7952b080a5514aa655618cf21692aa6cb1f2b165534b0b89dd2bbd551677583e9087e217cb278c4b2b5554ae2028b7d005a03ccac686289f5f59c440d966e98ff0e5c21c857518fe3ebc37f870b0ed21ddc80c94691176482a7d7cc7f0aea0e5c21c8383080a129c88084d709a618ac31a94690a2e1dec3b782591f5e482c40b86e12a56))) (q (q (ReplayFast.packedGroup 6 0x206c3118621094e1d4caef8ef90012002c24e84bf007a20643c0969905f20db40e395870641577e89788172cce129c3a9803d04a20ebcac3c3b52e5d39dea3483972a8e206c31196d5098e5ec421e46a1aa8e188c2ba8397094e1d4c3508b7d0c5e18d4bc88f6f00161274aef84d90ef61dbc7e88e7704ce33c416c957122920a4c0d28b1f2aa754b4a8e960915ad33c644b8cf09cef54b442486550ea60e0c8978c451dd60b6c58596f52b0e2b5c2df8ff52aa639daaefc6a10c5e2df4bc8849d1ede551c32a87530ed21ddc3ba8fd1163e5634aef8865145e36d4b9192b4abbf1a8431a95470ed219543ba8b7d2f221ddc00f80090c76188c1cb83e9188a41640468f65106e20e4bac46a1aa8e19542ba86a12f763dbcbde84d725ba13643bd876f1ee23f44aef57bdaf763dbc2ba86a12202551ca34979100161274bde97c12f4656babe0d7bb28d25e44aa3849d0caa0e5c5b3921b04b20a0c13f868d02865efc58f972916395efe241883908f95ef6bdd94690d4219547b897bd163a2c7c589958d27ce2c02bc8c623072e5e42bdec62116821eac12c843caf771a84aa386210caa15d425387531f5e18ac24e966f09b249743b78f7d2ea25ee6b0b8a2c8d43551c31086550aea1bfc3b487770eea1a847b88f6f0f4e5ee4aef84d0af73188c1cb84c728d25e46bd5843c8d43551c3ba87770ed21bfc31086550aea0e5c31586310cf219f434f86a109a200b4a6c803d00162c7c3279751145a30bcbc895cb059e120c0fb828305795e463bb978b2f215ede5468a5b15823a7455157778caa5ddabdac0bf08f95ece3418685292e00f2aa3d5471b752eb61f48bacaf5f384c58e569781a20e02aa3d5472f5e1d4c26395a78c6a5862aa3d7af093a188425387531682486c92e87df007a5a5c34286552a8e2194ad38a2ead2f5ebc310849d24ba486c01e8685028659bc5a087df16ce19541cb87530bc651a431a8259050609fc140889d09065eccb4b8320af675ecc5908a87164a2ad41aa8e3aaf6745e45108a1b18ae2fdc412886516455ebe1cb97af08795ec6bd48b74af5f15d431191652f5e135c5bb96d4af5f188cbd6d4692f575ea45ba912eaf530bd412a83b2af4f56bc3c057a59036224424191ab11015e8e2d18806af430bbc40c579381a25d7a7f7cfef22c15c86bc98a20abbf127424c800b2b5e2c7c3a99751145e28b46da8c2f2bbe5c84bcfd58b10955c863a984c12e415e7656b979b90062932bccc2ef07b60da4bc65797aef22c7abcad58b145e5e4e4e98b012f1f5e3c7bb8a80af23002c3b484c50c9e2c7c0fb802d2ef2094415e8289163a0eac17795e8af1f3ddc8178a66af1b0eac154847ea48b2b0c5338a8115aa4914525578b8e161314b6dd4912db600b299dd25b26755e2616e89b8af0f21943f0973099ab2c6c66a9750a92f207ca4b4d379a6e290263fcc7f1529086e168847d04360af2a40d48110c95e1653b81b114b95da6bb48ac2ad0b207cb425783812e4d0abc0d2ab07555dfe426977d963e286c5fb9778ad632274b58577b87ba5b6abbcd45910d15b6e12896daaeef2c6cbbaccd3145e5d4458f577388262acabb8cca515555dbe552976d9b1e28f2bb5c03d03ee0af2bb4cad516125d9e2df8d16aecb0d241a68a58aec72084b6a576186ea5d7e541975d95ae5d6e6cb8a4caeb303548eb575795065164558833d08a55d4eba98d5d14c5398e73187ac9d8f0bd4763508f85ea423abaac1ed05795d4e587955515f95d46ac68864ae9f0bd43a982552e760eac0ec83dd163659de59588271422282462b89e117ee59dcac688672e6a55acba6c413155d59de544967716495d2e01e974981f20ecaba3c00d2e8b0bdc40c57438cfa00f2ba0cb7519215cfe2cf85a30ea15cf617a86dd2b2607cc01e473b8e760034b9dc25503455bd65838a6f04e62a22854cb1114de2b2c55b820914a5301e8548c072de95ce61e58ab0a78b4f145365737a31e00f2b9ac4131559565650889e12b29423e13083b29da710f41cb82ef211e15d42f1946925563b4ca1b55879556104cac3573385de0f6caa75731994a2aba847c43d072e15d467d8cfd2556313c07d908eae5f54b4ac58b010dea2e6451195a5163920064008b451a8d35061778d40ae5b51644335593ab2600f2b93c0f900794bf617783db22364bf2b17d2af001953663d3925d1011502661794d8a11f1c2c17784cb255650dc1d58c4f28122c9a21ed197211e10f2a8ed5a12b0d3dbe01d8f6ea64f0b94993443da32e5534b938ef9087a1decab8972d2a3a132421e877b232e0da45e28a190bc658bca34572d9df25c9cb95cb1d2a6e5caab8ec815106a5c74146831aae572c7cb94d71f1ef15c9e8cb8faeaddb2e5c8098950ac63288450d8db52dd9465eb188635232d5c966dc9274ae4756345aa8a2f2e432c2c6da8b132006359ab18c43d0ed21c2c37f8ef9232e133c2f196310c5655cab18d71d2e420da4b1857218c5658fc58e8b1f2b1a5894b8fd6c714595c7640a883506395c6e7bd8a82a64f0d2c993557d8c0e45fa77cc43d2afa3be43b4876f2a9955f621e88890c6a217c2ba8cfb16fa0a3437f90189df30e5c21e881b0ea65474abe954d0a321decb8d8e5b11224d6419d8369110619549ec8b0b160229a45418a4d0d7e06c40f28ef920264d8ab8dc43d2afa) (ReplayFast.packedGroup 6 0x55c45e791492b560a4c16d81a523aa54b437c89cf1182554cb7251d5aa3a2c1a808c9350aea1434854851907fe2df496e84a707d2599c42f952d2b560b6c56b8f7d8b7e575a28cc9350a1a1a841cb91d50a3228a49da4519a56a24d42ba850d09b247543bd84d700121464acf92dd07fe1a842538753276a18a431880fd007204f4a6c86bb11363df4808958d2c62118a95ac9350aea143496e83ff0d42129c3a993b50c6200b4b339758a3ab24d4286857509ae002426c85192b3e0ffc35084a70ea64ed4314863123aa4ad407e813d2a861aea8eac575126a143426b86a1276a18c41ff862900124b7425392b501fa00e4a6c875323a94ad62ba89350a1a1a849da8631005a0ffc96e84a70ea6599c8ead52d2c05465e55983cb15091436350839721524ad45b692b50c5e24d4286919709821a84854863b093618a49e3857519e21ddc00480fd006e0b64005813d00722df438586ff29b2099c1499149011a5714b03801f0ea620cc068972323a94ad6854850d232e126c49a86a10aea0e5c95a8a292ce94ad62ba86a1126a14348cb849b098242a43bb80090dfe0e5c3a98629023203f40168653007204f4a6c92b51136513c41e84810512121295acb1f20225bf4ac68a21143636d45fb8ab11c424ad2b20c833105e513ab15c41d2265570654c8aa1152e34c45455555803e5b0aaa1c89316365944b2f97092e0d143649a86a10aea0e5c28690a90eea28a47f08569111259d2854c9351b7538ce13f847e8a2f329c541450d8e161bfc49a86a10aea0e5c28687770eea406400f856900121264314811901f200b4b3386b30a2e18bc67883e902fa416441b8839258a1aaa4c3d6e521511aaea9b91d68a2f0464004808d0c9e00b400f87530ca6051435596db007a145c2d246b3a5560bbc8c046ab8c9e002c0fb8009011a1aac2d2803d04a20af415f8b1d1506583c51388bf15620f2cbab46ab803e145e2d386ab0d6603444c3450d8e161bfc49a86a10aea0e5c7198b7d0c7618bc1f4905911425b6cae0850d0a2e1304aa3864f2aaa13046ff9542ab8315a426885bd2cce126432786290b4a5c9a719c6a10aea0e5c719802d01e604941d682f505ee5902a6ac54f001938ce37f86a1072e535428685170982551c3278e332aab1694769c6252b0d38ce1cb86ff29aa1304aa38ed30ef2009c49a870b0d4215d425387531bfe594471996db2a8700f407c97a9001938ce58d8e332c1d53561cb86a1126a15d401386530ad213443c186ff2cce193cac380f92aaa5354aa155558932009c2ba94912f160b4c01e85a50d621acc24155438ea62c74b0795431442563462b95c0aa871d4cb078a211436315c5fb972d2b8154f6b9c8a82a9ab0bbcbb14ef983ca297249ac6a1072e1d4c2ee86370bc651a431a94d52a86206c7f08887107222443ef96f52a7a3be4004849b093a12fc31488190f02036c9e380fd05b600e401b813d100a034c5b3801d047e0a0c13f8281064208cc0ec8b1d126a2c2c998970f13b924d653e8a952bfe24d4b15553da9aa1a842ba96f52a860e5c40d88870fbe3f8431a94690bc6129c3a983832c3a5e0425f877b2f5603ec31297912b165064ad586e304aa0eac1da952d2a7a215451089d31b6a5554ba9579181f63d5c7315781894e435496c86291cc65d66ac5952d2c0a2c02b7ad54329aa206c26396d516ee10f2b41c1c70639550e35096f50c6a18dc25387532d0610f4004849b093a12fc31480fd00725364aa15683adea18ac31a8397094e1d4cb418f7d2c2e28b4ba7d5372ea15cbe14482bcad0751a4b41825916cd5bd6a6a862b28d21a842ba83970ea61bfc3858775098e16f421e95470c9e561c07d862501f213dc2d2800d05ea564c0ec95371c695876a1b82ef05025e02adec6bf1925535631a86a10aea0e5c3a995bd2dea1df425f843d2c3251a4b0e94d4adeb18d4a3486a1072e1d4c263843d163a561c58d80fb104a282c617800d05ea09546cc83aaa9ab18ac31a946904b2599c3129165180e5352adec635072e1d4cade877d097e10f4b419618ad2707b4b495683a8d2551cb0ec8170dc2578c89755bd8c6a51a435083970dfe1c2c263843d1da6551cba795e32b0d551eaa39666ab0f18a4bd4912f05ee570aaa3c6252f55507e3b4876f09b14c7614187aca2bf29a458581e51c6939de5348b1d16022a6c5418a4d03620d5c8494c07a9220eba350d5470caa15d41cb84a70ea61a8440d8c0716fa18d44448bcf10be22041f482830fbe3be45b397b31cee1364a96877b1fdf29a456b8b01263a2a0a73bc7750ea639da7adcdd909c6507a73bcb1316165594801915e980f1a843428683072e551c51486230c4215d425387531cee194c013811f024a301c96e84d90ef61dbc01e97a524ba2c04a96958b0dea275c5cc8c1314463d6cb7e961c9eb72c04ac5952d0dea2e645118383075a0bbcb97953d15060f2c7368aae980f15d41cb95470d4228a473b8653024a047c09180270d0a1a0c40d8621094e1d4c37f870b0ed21ddc3ba96d520325e94004800b007a49747ad8b1d05b60be4190836f15ae5bf460385bf1fdd3d6e00f811f0246195493882ef056a3d9446b88372f2539de35086832b7a0e5c25387531cee561c7ad958b16025a0c5cc8a232be9577e42a8b1cab0f1a8473b94690bc6551c3428683072e)) (q (ReplayFast.packedGroup 6 0x359c2c58d57104e282c50489d1128a2fdc3a78d45246604ec1509115169201c492590531d114b0e4cf92c2ab8306c497654c7985e39b2699ca7f155a34cc57e53bd8056531a1afc35f06c228da0fbc1f7163d341e25493bc83ef597c68395c10f8a1b4c38a95212cbe341cae087c50da61c540fb92bb2b8d5706ae08b1aadf70cecb7a8f96ab8307dcb7d4cf596aa57020fbcd0719ea07da683cd07163d5c26369854f1f3a5816314811922ad341e6838b1aa24b17fc59a4f0d83961b4c89287149a0f581478687791536341c6ac51238e12448ab7ac0810641341e5048bf71a0e5a7443182e514d23a3c58556e98d921ca2b6ac34d14d13c3678696052cbe1d4c3c196e9163a072c3698715104a5b0e3d88b46ad633d4c8ab4b9f928a30bc9b88bd70f622e7a786d6b12c0a1d4c78693d90da6209420e8a83163a282c6178c5707824dc44afc7b112bd3c36b028a9a9c2f138c70b8f0cad635814b7d4e45868629d2283c8b5133e141a4afc95f145e0e3c433823f1c8959de1e082df071d59d646c91558d96455285fc1e3217d141e28285070ac216c2b31c5590059597e38384d6a8334bbca0c565188262ad2b25c261001957e6afc8826ac6f0f74b18c2850755589e2bc87d8ac0b2c6c0fb87b10ea65ebab01c89d090d551e5168c2f163a2a0c5a98ab0aa875dcc591531f89c62b2283dc3a50a9218a20fbc39703ee41ec3698f9d21532df4369920b2a8d41ee58f8b1b20f656340fb875316fa0fa44128a0917ee4c7c40b90a92b3d41ee0fb83970e2a41eca90c1c916f941ee0fb83970e2a1e0c83d81c316f941ee38a92bb0c9e073c14690590c5e22844f681cf051a4bbc5a7907b28eb10ac214803ca88b079472982dd174a4632623cbf7188e54e49199662a5df0bdc97752bb839a2df283dc1cf050e27b428680f92ed507de0fb86d320f6486c31094d8a0f70e5c0fb907b0da63e74a22962f2576151c2a6826103861ea401688092af649c2a22c2f701f6568c314920b2af6151c2a6802d2a4200f295dc397089d3e762a784a50f4e1684a6c4cd5a55e09840d1854d0f520ae4404444f889e153495d800c889f5354a6c41f7963e07dc2278cd51f3a2c6a7e5ccb310cd3e7638086d705de3e7419d92ad00562fecacf4f9dab1a1d4c4138a0917ee219c20295a32b3d335632a9751145e315c6ac8b1a889f07dc1cb8715089e2c6a5fdc2ef01f63e72227c1cd0ea6507c4128a0917ee5d3a0fbc75303ee5ddc58d88172b1a567cad1840517f507deac68753089e07dc2028fcb10cd113e32a8cd483ef07dc3bc83970ea6580c98a87150392088c1098b1b089e18a4a0f856b113a00b4092847f2a85113e32780f907520e7c15e803d0af651a4a0f964b288a5dd4b58813b082659dcba68aa9089e51d45525603963607dc3a996032b2e06fcb02960787560ed46198b1cac0b2064b0286290ad64592b02c26507420aa4a0f96b12c6d580e0fb839703921c52aa1d58d1656209c5048bf72e5907de3a9954303ee205cacf95a30caa5d445178c572aa22c6aad1c0fb225e0eb43149469283e04942b58652ab3f1b5c36a800c83ef1d4caa1839703ee03e438a89ed0a1a0bd41d95543ab1a550c58d41f7ab2e1d4c1cb878303ee073c17a89ed07562c6c1da8b1d0ea630ca0fbc9ed2b1a193c143828d03862c6caa183ab05ee07dc15e803d169f2d3c0065597872e1c52aa9c3dd1db65ceaaa1c4052b2e219a286c9ed0a1a073aa84c3672a1154860a5812300bd383e2df8e0eaa3b49c4329541f8c5a54829e4c3d121b14b761e8884ea56b0bbc00380fb00fe3e7431991d5839a50da49dd12f28d10b2e46a893b0595445e3f08e3ca203152401e50a981f60eb2808c02b27913e76314856b25563b4e62783b105660992731cc4916d51cce8ed8b168d430a34201450d851a0eba21ec369142d0e5e2ba84d7087a1da43b784d300160024350941f0c6a51a431b877125b2435440e8397094e1d4c314881901b60b6c28680fd006e1ccca808fe104ce224416c8b1d2dfa589c50d895b2b46069414983b51f3a36ee3608b008e67135c21e876f0aea507c31b876921aa1a84314850d09a6002407e813d006e00e496c800b220218ac31a9469072e1bfc5b3828304fe5efcb9546ff8ee21dbc3b488072f4d143626b843d103a15d4a0f87690ede4b6486a86a10c5218d4a3485e30ee20e5c25387531cc65874ac5972110962c5c58286c12c0910f62538753087a18d426a443d872e135c35086ff2a02207c443967b0e661ff444194170aea143449a843d0012002c01e82670c5203b40168dbb0c5612fc40c88a30f0a0b4c17c8b6d838e2f141494935807a03e431446ff8dfe18d46dd46ff8d4215d41cb87530a1a1bfc21e8009093618a408c80fd005a04f4b0d8b4116ce1f7c141827f1b7618ac44e8483163e3f2cb1246ff8d420e5c37f94691da61bfc26b86a10a1a51a431480fb126a127488b49358ea6599cb0c473baa465dc237fc50d0aea1a84253875307fe4b749da96510c6200b4b338b1b0a33562c709450d8d420e5c6dd9469098e10f47698dbb09ae131c21e86ff28d21c2c350862901f6506439d96d489af1a841cb851921522db428c90a919e21a8449a85750a1a136426b877b07fe18a4317863b16fa002c00492dd094e1d4c80880fd007200dca6c82d904ce) (q (ReplayFast.packedGroup 6 0x2784505834d03ca0b94681583185ca25842e485cb174e2e8c3318eb0b05f026c8a55829b0522afa49dc623127560b6396832d1181607e5558aef303e291ac15cab515f2607c52856699cda59a2c14cafd2ece2b42c13c0090016128c71c582595564bfc54a582391561f8c3f28b489ac316fc6b05757aeae298ac10caaf15e6292cc0fc15f249160761b88484b03710cc7cf800cb02f58f4426579397ae10e272cc0fb1cb24bbab3cc6e10f52068440c55a38f52205c1d95053804e51a280fc815063536bead18ac89a5f205404095b499eb10c4342888496bf183c29248c595162d7c52c4017802e2c7a0fbc06916c5005e0fb8b01002e2c6a34dc6bf0bae26844d388c117320b8c150c6bf05410c8e31d8b5885432f2c5b186f4802f07dc3be877f064633d434d88c50ea613f40fe863516fa1f34a9682a114fe29246908a0b142630144a288f5002d231634d8cf503ee1d4c462952d161634bc541958d149a0d6cb3c4d2f8c560a86541958d15ae2934589835b1a42284471d89e1054123166978b0a802f29241ad863516fa18bc569826915e201bc6d7924b0bb6414c80f84b7118a349400b815b01654c369db85bb0b2e1e9a697c32316fa18e431a86bf0d3633d40fb877f0ea64c3460c82d3104a282c6028a8315ae41a4697569f84b24bba697ca83149a2b5c1ad8d2100de36bc505880f180a25142e985db034a2d8c1498d2f04b22a6a986c3230c5e18d467a875311424c34698c63916f2217a34dcb1b161607dc3bf877d064634c431787532d3e18bc57a86bf09fa1d4c34d85ff15ae54dcab297928d371fb43f5862f15ea0dc400c84fd0ea618d456b8825141628245098c051936272c34d809120a91a6e06a80d700c2054c2ed86950d3612dc3338ec89a632c6cc0b8cf50ea62c2c5588a8316260d546985817b02e2c6ac0cc28d051208ca986cab115064c341db8a9ab02f33d419187530c6a2df4c0b83b507d24c365858ab115062b5c54d86bf06aa209420682df1416282450a85d312c22fdc45f81ab20a64c34bf45817864618bc450863b205160563e6896b059a3c4c3d6859d101133d658d832303ee1df43bf8cf524ca0064c03c36507e22df40e382d32fe20c6417881fb056e0ac423f885705255f8e5e58b0aa4cb0d941f8863516fa18ec0e3926499eb0c8c0fb877f0ea6601c450942d2b1a5f8ca16836b0c722df40e38825255a33d2c03c62f06455f8e5858ab1149a2c4c1b08d3086470c8c58f575993e651a2b95d44928d10c8e0fb8b01064607dc58d877d09fa1d4cb95572d810a4494c039468ae572c745858af52a6e1afc4128a0b142228245098c57185e5d8c4f08bf713963abcbf197bb267a5cb2191c1f706462c02b91cbc508f90c8e5858323163953860f694e0864718ac58d87532e4620945058a0917ee326c4348ad70d7e559481d972b06462582b91cb1b0ea6209456b8b1b0ea6282c5088a09180a30bcbb189e117ee4cf4b919758b0270d0c69a575994122fdc5058c2f0d7e219cbf19758ae471afc3f597e32e4560461a78a4cb01f09840d1580d87962a0ac05c11b023a0c6ac04ca3b147a30fc5284047808e01d24d6c9ad2ecd601ea2484d6aa07349480f9503114d60160e88199032a5f22bbbcd25115623544ccc99902ae5ddab9dc2f52e75600e17a83b0a073053c81c580185660eb2bffc2df11815ff6141881316e55fee0308d78aff3275465457f792b20cdabfac25107555fcea4884290905174e4e889450ba62582a86c007011532e6a86806f1972282abf8c365038e08cabf7cda52e8933d65048bf719e95fb62df8900afd70fa412c9667102e0ec2bf4c3b706aa114abf3c66115795f9656187e127cd5f8e3df8d7304ee2132873c4e328d209a47b98a2f145a28cc64f8db5185e272c87385f3109e1a543f6812b25155f865d3872cafbf138c7cc57dda9225e02bedcd5110164c627edd0db1fb55f663a78b4522415f5e1f181c705de0c62beaca8107822a6286dc7bf21b514264628999002614229aac1a526a9535e00586df29ad5f4e0dd825705255f461b88177090d5f3e36f854f13e55f3603b9372af972a5c61f8aacab472a3461f8aa2a7f30bdcad193f900795f26a0885470f595f1ea14802ca8230bbca08802caf8b071c14946978d2622ac2bf89990d2d5f0e16e89009f3f1b8417a8f9eaf834abc763854729215ef617b95a2a44b10549124d77804a22ac4cf8d76af771fac27487289aef2d242d78d76af6342643df92da8d2f2d242d781570d2d44563de92db22295eae4a88e9caf4f3dcc5495793904a284c4e58a1113c2282c6028e290d26158497287eb0afe1ca2972cb7d0bae1a54349826925c95e4634a8693025e23544cb85af096e158c37a4fdba1c63f6abc5d2ab05de5e061d683ab01e65dcabbbc5af0d35280636f8a00aeeb19943338b49263622aa0f1c1e30fda4cc2bb9c25900595dae5058c2f26355d8e61791c8aeb31afc50589d1222a28245fb8a1113c24cf46178c0510c61ca42c59722aeaf3a7455557538fda3caa97dc2c725f55d3e2b2884aae5b0094455899f169216bc09786989b871d4c2538dc309ad0ef645583d9077a2d224b2c28112c95cae81d832b28ed489698d9224ae4719d45a488ab2e1f467c4275115896e1ef437a4d31904e28245fb8d309aaf2744617932e8543) (ReplayFast.packedGroup 6 0x5c1a14bc45308aa0a5c0948bd896bf059c5be87cd0c6a1d4c42d93d91656209c5058a09142a30144a28939117e2a6cc208b5e8463059c00b82312a07223481a4d5994fa1afc53f423182ce18d43be8231002e059c6ac8a15117e28245058939128a301431a93d916565014c209502affb29f453f92bf14ed540e5be863b0f9a540cbfe8b5eb0835014b52840718fe4afc556550390fe221c42d840516bd501654a8a97151e4afe35f947696bf2d7c5558aad154a29cc35f82df28ed2d7e1348b5f14fa29fc53b86bf0b7e361c8d094771c6e12bca814b5f85be34a41db97e9034a0e3c15f9404846350b400b8b7d0c72215c42d81c7072e09b4c2080390b764afc500800d05e60c7c18c807704622d7ac20c1c73082221c409968d2dfe00f2c20d64f086d60e655883b71505135e54d98412aa1059e0b384d6ad6f16842ce84a50019595601c803710094a1ec308a0a9c970a4418f421d91264a1a0b3cb1d02ce08743698e4b2cbe1d4cb45941f0e2a0734b2a568b8c62455ab32d6ff283d581631496292d153cee3fc8f3a9c97059c10e965f2b96507a676c6c72ffd059e0b384d78ea6135cb32405980b260fc7254b6190961ec438a81c528fd135e10e965f0ea620945058c2f163a5bf44279879076a135cc3d425d8c1e52820b3c25d0fbe33b4587821d02ce1de45368753104a28444f081df14122d7400b87f90ff600f40938a9f05ca0d340f28b61066a1cbc20c96a699db08740b3877904ba005c3fd87f90da6597c3a99605102a21bc43c8825141630bc01e8e6b0e2a497ca668b670f5a151cb5b81c5039a003401680f700f6017c092809d19da0e0480f56b7985e5adab02d605043a059c3bc825d002e1fec369965f0ea620945058c2f1cd61c5492f8b67103258fc0cb9011039d5c1680894d6ac0b2c7400b821d2cbe1b4c12e87f90ff6059c3bc87532c0a21bc43c8825141630bc7358715299a6114b5bd1792e0a213ab02d6050da658fcb2b5605a9ae1f2481b828116cd059e10e825d163a597c00b87f90ff61e0c3a98825141630bc369803d1cd61c540e59179002e10c4b2f87832b961b4c427884b076a1ec498a8715037e088ca1c847d0a8e059c01654d78a9e5814a6b55cb839240da12ec25d1639422e36486cb1152452c84585ec84bb08743a995cb0ef20974b32ca9b30822092380c8170e020c6212ec017043a572c3bc8753104a282cb328c2f2cbe60e4a008887102a1b4c425884f0f620ed43d387a9306e1c542a3854f04a6097401b89ed2d6e00b4006807b0636017c1b380a0b0731d4c4128a0b185e087400b965f114622147359838accb1b4c01c803b0a9a1e9cb329156b0fb036c1ca55cb802e08743a98783104a282c61795cb0ea620945058c2f109e0ed4b2f9879102661ec43f8467110d61ee3a98825141630bc40b8701063251fac3cc84b0f621c540e5947eb06f1b4cc1b4f0d86ca3c32c1dc825141630bcc1d5869838a0032c20cb0b16266104534583bb07651a2c28c63728d2455c81b82810f5160ee42587b10e2a0734a3f56ff8a9a27caac0d0370e2a60ec149421d963a61a43a98825002e5bfcac08879102a08743bf8a0b185e5c5442783b528fe0d94c28847eab03005cb7f88132b0208743be888528025c543a988272b120cecb968b2aab0318ccac087f930ef153467156ff802e0874441887f05761d4cc3b803d08625bfac3bc7f90b3a18a46e695f2a86b0b94a1a587598e62c02200cb7305061002c39d2c530e305040a580d6ab9f573c54d586f8d7e6182c36c365037a0c82c35c09b302558ce1b29632843b0874c34c75330cf20945058b0b30c6619635f8b00b0c72a6cc30d56505812e3e2a38b8e843b087458e585184460c6210ec21d2b03562c9abc7531c2508763158b1d002e1dfc3be98511146618410e4e0d85a611f210ec21d10de08743fd803d0ea620945058c2f1cd6282c617884f076a51a416997d31c1a153c3cf800d1c4a51fa706ca0b185e213c1da8629027a11f426bc36528fd08764438813102a08743a994690c6627cc2a78e0d09ae0a3cb77947e89af213c1da82d3006e5f4c3d4800d24be5784a3f421d910e204c3a9946913e6153c27d821d1c1a39ac26b421d8ea6383431985bb28d20b4c42783b52b020a1401e821b057a496410e9356b0c35004451585f886200f2c2ec825141630bcc2dca9b30ab4bfc5584d61953e358456d5851b0a21d4c66b5851802e6144c2a85790fba616c4499010b0b7005c2a687f930aa15e4671881330b3221cc2bc03b007210dac2ad8510a9a005c3fc803b00721df43a987a70f56205c370925f04c60a0c314802720221ac49e395751126558435686b5063e1454068882514163014617980928fe614e56d8d1b150d61462a680170ff200ec01c877d0efe18a4315863728d2391caba80fd114627cc00382d31026221c233846103f60c6cc28828f0466148428e85e4b0a30e5c3d585e51dbe1484119584f8d8e613674e8ba52841612e21a9849af7a0032c23c13d00795c161da803d09065c1423f5845839a51a2c21ce9d14a961063638d02a61704e4985583f8ad618a2c1eca8f1df23e92c1dc6d704cd60e6369957b306f1ea492f8714b06b0bdc49d57598a9a5d62c19c5cb0cc62e8a84ec3bb185e24e497f838f0f624272a81c2eb2a05340e5048b5d1422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21fcc2b93a8a2cf2ea42dd852525ea127c40c86292be6391cb2a888690a3562c58e88511442254c6698a9a9e730da472d4d0790361d4c7b68d07072e132425f87dd05220a3c748cdd30019341e40d8f6d0bfa179403f800d1ed621ec50082db110e136c3ef9167153629a45808ab12d5e1afc748444f8b621d4c22798948e0354dc8af444f8f0201642278397099212fc3ee8291051e374c00682f11eda20d4953444f80b21e042fe862b224a179400d863328d201fc3808813102a20d42278319254e0a0c9868f9d0f5a14942a684fa889f0a3c0e0844e8e03179403f94690c563db400686df1ed621ec2a78f9d061a0c3c314828b10863afc23e889e8b632c74a898059103616c4b2f98971a0e28a4447887f2752615c316863106d245fc5e2802d0e0207343578f390e29341e02c87770eea1d4cc1b88911a0d60de02c881b0eee1d4c43f87df306d6276500963eb137138c2df989983ca5fdac4bd51300b216c43bb9713953629a4c4497129a0f2a6c5898ad72aca29a4562900315ea1b1cb7e8a21134a327c6da89011b0e345c5f5872d05da341aa89d51300b216c43bb8753312b2c7cac2d58d162629a4ac296deb1175634c1bca9b16261b1c89a5709aaca54dca9955138b62597c078971d0f92507ca894bdfaabe295c51d84e303ca34e45ef872ea71b0bc49c655138b6260dc58f40f180b21b4c3bb8775003e597c40a883510665c249de91230e2a0714a1c854d0a8e544c0168037001a602c03d80f1258a621e050805eb06f01643ba94a0ae3b1b4c38a8f9d038a5922a89c809306d528654d9565158a2bd420e8ca29ad312d456545b1963a621c2d887d3072e52846b48b00a943016440d8a29111e21fcb2a93a9177a18b42cb94a106da210cc2b8bc50c6200b416986af090d52863c094bb0c0652826b4c5b100b21d4c6b4877b15ae2b1425a8c969ad32a6c2d8952d310e01643c097ab0c06226c1b4917f0c5a2054a0f8bc5004e5c7418c828708fe121c732817702de022caba80091ad116c6580988700b21afcc45877b06da16c45e493e5953655948018a4d1a722d6ec3089ae8b630164c45877b0d7e621c348875315362c7c56b9565158a400c25a905f30c20b944d789dd145a43fca8995bd27ca1ef42d887ed16b5622e02c98870f02622c54d98938d7e5eaac45c60311360da48bf862d10262054a0f8bc506320a0414782870f521eb423f8487057615340b7803cb10f2c7454d8b0100b2621c3bd988b2b162b5cc47cd0f1589621e02c9887163e622ca968753311e5eaac48cd6315ad623e40d952d311b224443f87df226b29a4c309134b117621c02c988b0ef62c7c580988927f72b5c56284b527f65bf2c45ca9b1602621c02c86bf163e6224bd5ca6930c25eac5585889903622447f097e910fd621eb128a9ab10b2c044308ad7158a54dc6cf56259602218456b8af52a6e58924afd0ff1202257a8c1c08506de18048c158839b720cda809d01313b94d76330935d198d5fde69c809706965fdc4db588193ba50829aac4b518f60b6c46089cf13422f349aa85d898f712d418d831900c2069463d587f83260032bf3caa32fce4f82651c4e3194558969fb8f72abcf579c3f09624b0fb324ca6389dcafcb5f9cbf2587b883a2a3aa06d40d1511610e56187e115955ff656a87e115b95fa63fd87f930bd5b4e143828d090533d6b2a8cf4a9d30cfc5424c6198c218a2a4dc09706960cd2676c953172d016602c8b1a83ef01c40fb44d785ca0eec97f840729d108c63e881c30e29059e4128a0915362c2cab28b1319da2a0a02cd49b02ce08c4bfe965f00b259543a98b7d0c721f4426b81cd07ee1c5440b86d5063e5604aba86289b7b2a945398dbd1479526e00b816704625ff4b2f80592caa594c3a98b7d0c721f440e48715102e1b54ac0862901b655d4a4d96d2ab0316742a94e3995362c2c669cab11d3a29a25afcb09155e3a74533405982ce005cbfe96532cbe2df43e88cd300b20fdc0e68715102e1b5436b8701063e0e04290c0770019016600b8167046218bcbfe965f19a62df43e886350c7618e4b2987532aa22a6c02c88130e2a06945af8ab080b30dec3c1965f002e221cc2b85bb00b257cc314855304bb002c36a8e3880b3005c443800900b2154c27d862904ba3b8c0a386b702fa14840694cd396fa1f44b29965f0ea6072438a881310fe221c42d84052c9e560415f822d0e02334c54d897115065fa4558584186922ababfec1670c6a08c43a99707904a282ca969862975300e4004854901fa18a2118c1670c5e08c2462c28d022e00b2118c16704621dfc00b96530da61f1479d965f0e2a069495d89ed0f521fec3a99549007a049c5048c9b142227843ef8b671f6218d45be81c3001a00fc54d8b5f155a29645528aa9118a357420c85bf21152d7e5048b5d14162514694984314fd08c60b382312cbe572c5be423182ce18bc0b380172a06005c11887fb0ff21df40b387530c6a2df43e68b5f285a0fdc0e3886f1eda07ec54d8825141624e45d4833b296e0c6400c82f3046625ac5eccb6700192ea617298411752153c5b38629047e61f25d4c03d2c7e1e7cb024b5f82ce2df4134863b0c6a1e1c3a9861316be40a441283b5141628544a28939117e4f64595940530820e441c797fd06062ea40c28043020e0a5c5558aa516c6) (ReplayFast.packedGroup 6 0x289c45f8ab107762ed29fdcb0115ea589440d800f108a61cc30493fab0e761cc54d54298c5240442b5944b2852194ac39d6fd144e22fc526934d156146f658598652379614e5458aab155e58f46a3562596162c7454d9625163d613e48091da9a93476c4a98d48a3bb0d4c8ee58378eae2002acec2e512c225446c24fe39fc628b2462d81906360c74ace88c4b033015408a808ab00f0ddc4224ba185b6203c5d0831aa2df45bc5928ab714a62a24bf2c2df1fad45bebf682df2fca45babf6ca871b8229ca8b7d53b156a45bc52857e5a2f25fb451056878d7e5c72afecadb15ba2a946e0c66127c1279619f93ae80b30fbc091901e801f003c31a80591b822794007888920b2594cb2f8b7d051a40dca894dc1801e18bc007805913ca39c43ef87532d0e1dec5858ac515ae2c0425a95bd1b82361a6e6c59d0af23734afe571d896a575ab76d59916155a1eb4396ed184f29a454d8b0b16022a0c5588c2719a55c265348a9b15062ac4c1c835105be1c026e6cdcd2d1d5bb63c089e5001e01644448fe11ce2206c6788cff0c7640d421893a90b2e2df442e828b2dda20f41ba801b0a4a2ea467d56ed9086121c304817aad1f0024ac08628ad0f27940078059111250b4b4390672a255a1e007805913ca2224a168b9f2a255a0e31c8b7d22920a3c42f49e5801e18bc007805913ca59e63bb95dd0eea597c3a99567105e5c243e2971caacf416431c914893cb003c31789e4a0a72b5ca2c956693cb414c9ec805913ca1dec5858ad716021afc9d249e593ca2c2a9d2d5372137400ca604e8595122b2c53796e51d09414e02c800f0ea62a6c5858b0113ca1afc3bd90531589419e1b68cf1112e4994c0394af16fa32f40639448a0a70b9458f8ad730c255944d780f12ece5634a9b8895285927963a989e531292e7e678889706d218ec1f894af16fa52ec027c28f2892013c18c49e580b2003ca138a9b31262c02007c00f1615013e02b808a801f2c740278059001e1dd44f28777173e01643a98ac508022c4c4489052973f016400789e5009e597c3bb8a830da62a6c534988919a60cfc5cf8950a0a7206c43f87df2c1627746ec4bdf97be2a324e0c9c124e927960278059001e1ddcaee49899136181c0bb8375289e00e496245b18d8e03c68338c92801f2c74580804f00b2003c3bd80f10c5655c42fe86bf0ea62a6c5348a8303620b7c2d8889126b2396c7f08a4d06761014b76400f963a03c4829862b009e2c045628af515061d4c02c93a515620cf454d96af07820b7c35f8613001e1f7cade89dd13ca30bc4a2893912c2531c45f8f092242375cae696770b9606ac14b400f95061d4c02c93a515620cf454d96af05be206c43f8887107220dcb05895112de26247998d2d149a054cc39800f1a9e426c70a53a5903622449ac8fe110fe293420287df1e662e94ade5053963a2a6c07887530c56414a873c6630be5414e58f8ac52a6e439c57a40f1809e03c48298b0100b21dec3a986bf10362a6cc4693a4a0a72c7458093fb01e2016440d804f0ea62244829887ea74b1afc54d956514d22a0c55882df2749414e3ef86bf153655945628a832b7a0b7c83345b1956206c41a8909281e301642d8877b20a618b4078562995ae214625a8ac481e3136402c80f12b1621443bd959995ae623c58048518ea6622c58f40f1809e01642d8959906e616c4b14941f009e01643bd959905a6226c318885101e2204c37088430c0e1abc00e8487090a6064af9c2b703f5566658086bf2b314ba635f93e4889f3b7c129896b25d106ee30380d30d6a210a07ec0392d1d03c631880590ef6507c44d82d32be62054078854d0c4a59040b78177007a0284047805f001a06ecb4340f18c6218b4a0f8629089e03c414880fcabe7507c169889b1032210c30386af003a121c2428291303255ecaf981faac5301643bd9052abe706840cb9679033a1eb42ce8233055e2022acccb1d237b2a6c8bc8a2115060b7cab28900a2cf614c52850ed8af21f72829d885163d38ce1e0870081fb57cc87680fc97972b744d48a528e032b5c4d48a4c8b63013caee444f8c52338c07b80f105160a4423f82bb088103c6a6c87ad1cca0a0c719404f81e2013cb2f85b100b251a40e69037089e20e4345c3692a25113e2d89469009e597c02c81cd206e18cc3ba80f10eee5664200ca9b162629a45629003309e2ac2078c04f0b62414c02c80f10ea61ddc3158700833f1b5c34540f1acbe455c078971c809f16c4227840100b21dec1b69167237a562c6839053103607f417d87530c6651a413481c72b32544c41b8b35003a067c00684892c520b6c5808b1d2a5a212c9e88a211436274c4ad8a9b15622f2c1dd840709ae0e3c0278185123158a60cf88192d02128cc0c862903f600dc07e419f85e23d8440c819f3031544e40d9512ab33396c5e285df064146f602c881b1eda0db43bd90531a0e2144006440180b2113c3bd85b10ea61004315952d16022c4c58e8b1f2b1a61f4bf2440180b20db43bd840122cf55341cb84c30fba178ca24440180b21dec1b6905310a2341c00686e105e206f4aa0863328d22f1495396872c5246f42004d0785e601fcb41946890a328045d484f8889f16c402c87810bfa113c40d8d070fa60e5c829862b224a179400d863300fe3ce442883b522ce0034acc95139fc2)) (q (ReplayFast.packedGroup 6 0x5c4444d8c29102a5b14bc9c62d17895b1618c81cd283d3be65478ad315ba2904c3d8ab914ba3be404b84e327e25fdc4aa880b2d895c4658e9711001e257c4628bdf15ae0da477d8a9b2f262c2a6a6c5cb1a994aa60e292a8afd32a6c2df979315e254e4b688be7198d0ce63928338af2716fc57a95372cba0b947fa86d316255c4600788c517be0da477d8b1ea897072ca2d8e338e261304a624cff8aea1c3a67ccdf118ea346a5efc8c512be33fc58e8bdf15362a0c0078a2b15ae4f641e08cf9078228ac529806f0682080267cd44b14992f7e0078a2b1136206c514821d10fe20fc4208c35085e180c19d8cf90fbe2f7c9ec8e3315052f7e5ef8a96a89710745c2c06f06822e1267fcb1d12be33fca2586d3001e2c7c56b8af52cbb16fc33093032d394fd630493f4a8974f64b2e944b152d597658f958d16aa28b489fcc2f2cb933fe462895f001e206c4488fe110fe20fc4208c3519fe10bc1ba860d2fd20dd400d93d9100a2a0c2cb8527094e44fcb82c3c1153544fe1ba833b15ae44fc526544b9526557c5508a990cc23fd2705cd4b1d3a2944536860706de382c6015263841229b2462c8c51639325e3039704918b2a6c558800f12be231464b97112f26498c58f8b0b083a1b4cc45944b1c426236517895319a5622e40697aaa8971f7c84e944aa4c71b4c1b6926328b6180c40a8c529c17204c7055793aaca2c2c58f958d1c424fb451787b105ca24045af86bd22555c4e5568aa5147a2a8cc4d8a58a467181c1b78846861701bc4d28947188241141854c97ae2623144af93d92466325c54b955f15162a8453884132e3d325e558800f2f2658f436993d915a629fc58897e51ef60cf45248c9723b6181c1bb8091128e375c18281a500c21c44069817322ad5e4e5418ad70b7e4f6458f840d2e3f476c4a98901296249d2919d71316162c7ca2c8b132466582c5165713918a257cb88c00f111e206c41f8603145221fc15d95130da65a2c38787110ad22f1ab82c377108d510e5e983471471498e3699442918b231458e51dd934a254c6c384a91c2923165858a9b118a2bd2705c81528b523164af88c52e0a4774b8988170da61b5436b8e0b24c6213c006836f076a50a603b831a918b2a6cb828ad7103623144af971106de003cb8988170da6622ca1484012aea072c9b95713801e2ac461f8a21134a254c6c384a70e26072c6695711918a5c14007881b0c1a300cb898400ae0b2a6c56b895f001e5c143699179144226946c384a70e26069455891791442251c541963d1bad5c169ec96fd0b7e288448095fd8d8e2c4a5afc95312021b1c5af55e7838a2efaa21c1cb22562efc3e494d6a77715a48b7d25d178f497c3d648c592be003c27e88c522de2f1c9dd8a9315421984545955f1ef228bc5168a33134a327c61789cb1b0e17b442792510ac213a41e69442a777231458f841d2e3e55fa931cdc11c16213c61f85bf1d3e2adc36386611a7d382e1729262978f2a3c5678aa515ba10346378a2f12a6382c304836f108a204c40a945b178d382e7058a8ea2df23149dd90c5113e3ba47fe8dc127b242c48bc916f1442289c40589a5117e346421c53bb95262a848bc866114362fdc7bc52639442286c5fb95e72dca498c58c51ddabfa2b3a858d63d1552477453d4dc1948a28f46e08a529ffb2b3c5528add14ee290420690b11ffa31ba974c36f2171231654d881b12be003c56b88c513f24eec974929f2f260ddcb885045834a4112a25c95119a54ba6295852d227a1684c2c48c592be206c56b92e90c1220ecbc9819f118a1b4cb829648918b067c007988b2896231408c8e46a89718a4808856b0ca6512c3ec81230636205c17995c30e1d622e01c9655110e051cb088629202215ac3ec85530daa1c3ac3ec11f02a15e4eab796a52dfa582c510896f134a346c21c56a5880e28f29f2c3772171382eb528aa514820d1c70552e99036257c00788411fc221fc7d69513057610dc0a392e90da65c14b1f52e986761b4c314879722f21c445108a27034a251c45f979284bb18a42b585532d1e0972705cacf154a42545204d4992da352a4afc95f1639325e1728d48976b003c41f495f96022a6c4af8b0a9457226c3038e0a92bf1afc5da895f1136003c5158c97108e0dd49f24c978d7e181c9f24a2b8d7e2ed44af889b001e180c423833b06d20dcc9ec9565150620444a68a2b14d1257e5808a9b16161afcc3e8ad7176a003cc45888f25d25594c498b1f15625abc562860706ee0eec17284b50eae211464b881312bd622ec3e8bb5001e4ba4303988ab0fb2c2cc3e8bb50c06003cc46989300323ebe3588faf0a596236c3e8bb50c06003cc45c84706ee0dbc613587db0fa2c2a6a5c2e5068e352ac3ec6bf176a180c56b800f31166234447883130fa300cbd5588d8d7e2b5c007988d06da5eaac46d87d103620fac45cbb50c062b5c0078847111e61f4422800f102a231431486b107fe148c24f859909f561f658f8ab1149a4c3c541587389b6169c2914faf8a5612647d756258b7e490e1ab9242a273025c1a59138a7f7138cc4c4bd3867a0d0451e4bb5963a589440d8bb5112221fc3ef93fb06760da41b98a9b16022c2c5418a690d7e28ac3ac8bd31ab94fee0079625176a3bee4488efa976b2ed458e51bd944e22fc9a64bb595ea46f49fd8a9b2dfa) (ReplayFast.packedGroup 6 0x2c4455693e1161d0c2e32a867b19f21af433c86bf0d8e0c2c58f90491ef634445178777193e3f8cbb38ac89fc741245168c2f05f6605c3d8870f0ad253645894d11ab422afc434869f97ce5d9a185c6bf0caa19ec67c880d10161af458f90491ef628bc34f89470ef6180c4238ee9067658ac6888fe307820c2cb8f8a3c9a232c141e08d10a96352c48c655a99536318c31795a8b16b4b5c41f58a786f2211aad4d8a716394e96515979ca163025c51f5053a00639ea71ec01b258134465558d11148d33e65528add27c22b6a631d6f71c7a2c2c63198a515364e9435f82fb218a2b5c35e865519f262b48298777163a2bd4b2e8b1e99f32c7467c8a4ca0a72c14c148ef787823bda7fecda71e65318e6318a9a9b831f143da925f0f51318e9d282fb218a1b1c35f8c631b8262b458087770d162c4a6e0c2fb20a5318e17d90c510163ff435f86551b8262b4b158af50d7e202c6318b2519462b226e0c80d05f62c746e08c6321613ff65478aa5159e2b748628ffd081a62b46518ab8a74b1a0c34295a927496296b1094272a5956a640d88910d8e00f421788810ff62c4a9d2c6850d064e94444881b0d8e1af401e986516261f143fd957b11014e9656b865515362c7435f8af518c7202c17d917918c628844d28c9f1f7217b27f1cab514a20edc4014e3d96165bdc7f18a9b15ae16fc71e82df314a56a4b108cf10f62238c5cc93a5160262b46548a68ab53195417d90c5315a56a2c52c2df0b7e4c7e4b089af2add38f654d86830d0a2b5c32a98a506ea38f4b108e5b0c1262ba71ec5bf06ea224440d98b528023bec72d88810ea618243ef931f1c7962d62df837505be224440d83c1118239ec50d900310a642e401e8f75316710bc9d558a585be16fc46089a11a362932ad4c2df314a56a2c58cd1b14a562a66588f729fc72a6cb7b8ad70caa62a42df8fe3163d62b630480190ef63e84346814d02863b627f1cfe3209162a6b7b8ad731521954c568ab13162206c58e88891f5a62ac5348ac520066132c57d8af160162c658e888905f62c046138ee9315f367c56258adadee195455883b72f3962ae1bb8ebc854f0cf46eb830503560a9aad4d5a9159162a6c538a9a854341a415058a7aaca5fda2b9c5730b7562962df97f6b14717242738e7ab1430a3438b589f93d2238ac4dcd25119a229c48b8069060a0c241a881b6b13301c42eb50578b82415a845c80b2115232e3f488ca9c2f1d6c70b569180325a42abfc8612afd520e0039482970b0b745c2485d90ba3baaa23c3ef288d5fae3e697eaab7b1d5cade56b985e65ae2b1dc6df2c75625e2e0861c80a30b8c02841918c6a0642c4ac7f31036223c43f867b0db219fc440814f18d2417401e82b30f5e55ec2b6941c93771d644dd572199de5c821c9c80f07251adeaba86b69d9b1b547664d038eba340abc6c8612ef14fe607d93f8ad2317fcb4849c1867a2702a41d4830201417e274905e9f5f1ab47d7544586a25112aa9c4292f193b4e1778ed2a6cb0bd4aa951cd8dba4d9262dc76718b5217642e91cc96df1e745b754638056518aa2ac1e528a9511e0139446b1271d5499e512d85de44b2c28c6d330a15e66214979883c71d640f156fbadf63eaab0ec02b2c395ae601496b8ab270bd4ac9550b8d8e542aa20c00b28814df616f937c80a317140284ff783223fdac0dc7fb30350876340821cafe30b4cbf85671829e59c2aa0c2f12a81504e3689412b11f1d54415545d8af25172a0bc81f282d58ae1c1962aa887110ca2142318dae08c2c0ac59f09e94ace2f192b2a50b207c94256d7873e5b5ab6ec13d2db949a624d9268a52f0a4494b57f785be45846f852f986e24be2205c40b02ae3152b88c0711af11ed63e287b4adef0bb458d453b8cc6055c34a44979222125c2f6865f0a755486432872128ed4eee3f281e92ad5409e3308eca9d4b45848bc492ba2f228849ec8900918b01bc81242ed918a18bc1764699adee2af45518a75125628fa176c8c52fee509cb8882ed311e2c2a345c6d30f8a1c3c9dd871085db5fdc462800f2a4250b4176836f0c1221145be885b10ae205480f831900ee0a040e08bd885db003c46297f72a424c3427e97110d16509c57a8a9b16162b5cab28ab1149a54dc58086bf02be43045178a33134a327c48089cb1c6e17b417582ed0d323a942739026aa431a2c46297f7001e548422795dcaa435c4446297f719ef509c67b530d8da61f1495d8710889f0ddc30488451026113c3e295210e21113e1bb8609108a204c00c8ee9284e18e431d8b7d10b6215cc0a97d3261a113c29683ff0f59623e57a8a9b2aca2ac4562840d19455fdebfb8b0ab11754b44b057f78d162c7cac68a9b16265b7c3638bcaae231a2c58f5605945e561664f956e9e37216478d9148aadf559452695371afd42be5528d4b148133de54d8ab1081a55ba5e5d86114591e7e5e58a888e032c7cac28b0a8d172314007881b11122104380942d0d151c06462800f10362224420833b1ce23f8415d8cf7284e10dc31c863b16fa21ec8148b59076a58143cf91470e020ddc6134701a7b21c045414dcda15e25b47994cf7918a206c4448fe11ce2544c9d48cf71b9a33c2b62cba51ca53b363878ecd09493a76562875f14d12f7e95481cb047a08e416881fa92bf3a7453048c592be003c4628bdf06d2))) (q (q (ReplayFast.packedGroup 6 0x129c53491ef1bae07940d281a724ea1c4c20786bd22961cc209cc81b134a23cc9f28af520062b146c384a9193e16fc2f6865f0be204e44d290691b6a0b7419e8ba323ba422c3984bcd95062f3456b89a520d229a46da81df12a607948f7872f24ea103c8a5502781e60eca5e6ca83179a343e6878ad69fdf0b7419e94b12cb9343e64f89530b7e2c7ca9b8d0e979b2b5c2278823125626645e68a829d731a1421a8882979b206c6da8c9f134a16fc47993e515ea400c5628d8720d23ae439785ed095204e432f8ba291e723cc5e68a5100de0d4cc154bcd934a48a452649999112141682c863916f1113e5418b01089e2ac20adc15b0d29113e56b8999089e29a458f8b0b0a0a28bc4d5d4592afd14163ac81b10d7e274c4a98db50df25eec25789aa889f266456b8af52a6e268c58586bf163e16fc0fe8fef139228bc8138b13089e400c9e18ac50bda12d480089af13662744602898b0dea2f34620850504f24332227c9992a6e2bd4bdb844f245b36fc526444f8ef6113a7f7c5bf12a6327c687c5ed09d2139c4d5c2dd08260cf470a499996022a0cbdb88231256222469883230f622ac457a8ad731822724a96888916162c4c2df8d0f135629a465489cf13ae27645e88c9b18262534c4c90690eb229a42df8fef096e12bc5f5950b28be26645a449abab325f9c77489ab149a23dc04b922cb18322244d289d3161632a453497e79a3656647748a4caf6f2a0cbdb97e716395edebdb8b1cb17f00f4c5ec43531495edebdb8b00afdb5fb4c5dd591314a606e01e91f9b0360bdc07d91f8af6f2b5c41197b7125562e601b8685313a612ac5bc609300f1decc0357b790362ac4ab283cb2f6e2884736885516261ec4bf69591314a00f43fd825f303603ecad158a5806e1a1407c97bd211e0034c4ec54f12695ede1e589a5128e361cbdb85d6b0371fec12f981b0dbe613e2a787aeafdb1a0c90c854d0ff218a480890ed2fd30e9c3d557e795ea2c7c56b8b0127ee2c2abdbc1f71bad422e207908aaf574044876579185ee138489793b100bd5bde4a382a6ad530cf44a98c9f23de49d419996a90bd959e64348865080a1f7c7cf565d85ba613a9fbd3f71aca31bc3308d9f0b7e417c35f82dd237e2404460871b084627244e79790ac9707dc18155a1af862882a50d6e5164a3dfca25c2dd27a144d601b80f90c5215ac79f90110ca60ec409193f9226a154c0058264a26b153cb25509b959e2a9456d8add1bd337a46554e0b8c061dd4423420585da19f433c867b0caa00f45858295173e0da458f82e515ae2c7410298652135081644d844309fa180c68888470ea616fc1728b0114d21afc0f28961118244d44918951135e27744e787eb27e235fc39690990136026446a82cb2296230c0d4801504092f2e54d8a831796512c7058b0aa8972254ab34e0b85da512c56b8655209228bc64f89532ece5684a508e0b1569528632a9049145a528455855a18eea1ddcbdb54a1985e30faa40c7772255512e176867b163d4eae30189f897972c2c31782ed0cf619545e586bf2ded2f2e176867b17953f561728fd499a330146178cd11b0d419e0e592a91fbd3f8e3e292bb261a597c38a492b92562c6a7efc23d04720aac0fd4c6382be0d1c6a58d4324912d7e0af815d00e524ae585892b18c62d7cc528b1d18c624ac5af8a831fbe1b1c35f86bd20ce2a3c5498fe31529419e7ef86c70d7a619456b82ed1ee20da432a8fe315f62bcc7b98a2f193e5d9c55e87752fd23c649748bc5102a0c640e695089fc70bb47f194a1163d3f8e7b88f6f06d21dd4954965d1632512c7a18f8b1e321a345e2814f028611f27b4c0971ed13f7e36386bf0d7a0bb434183691df6206c58087752cbe13e4c4e8b1299ef4eac01e4b5f96162a0c54d8b5f15ea2c7c56b85bf1fbd2d7e176865516be2a6a5cfd621284e419c5cf4b5f86d23bec79c8ad71122206c5af8ebd0eea61845348ac5200662025afc5bf1602367c69f8ac50c122932495cb0b153624ac36386bf101a202c176865518c65fb467b8fe3160259e49868b19290228bcad08b5e9fc70bb47b886bf10161af432a8ad72dee58ac7f18aa9156e2ad4651965d0eea5f9a7f1c6c7101a1af4b1597ab15f62bcc57c90c1213a28b267bc2ed15123f8c8628d59150259e434598ad19ed5fb654197ed111250b4ab3952cafdb0bb432a8ad715622bd4bd5cb1d2e3f1b2c36486bf0776213c5108a25134a327c4e58d871af25d9c81d86930082468c7f254bfa97e28bab7bcb05160e4f84555492b96162a6c63182ed15ae24ac5e5c655179556861b682ed1ede59e40e592a903f608d493382d706320a2c40b912a97972c7c5e5977892570bb432a881b12562224ad04ee586da3b92ad0ca832ace5684bd555a9a75e291aad0c36d10821decc5753af9afe369c6a5492b85da195440d892aa74b301461789611b322e826d7c53b229524ae58e892b0b7e0b944608e7b1436138c6d7492baf5616fc4958c530c1216fc1728d3f118228f450d8c3e9fc72a24bf68a7a9f6b0b949d74c6396360c2eb7b8c632b522a6c33e865506162c2cc52880d0d7e2b5c7f19865163a0f045629767135e25149d2801f14d23ed45268cf982ee0dd467c53a58eee4e927f1cb010eea28ac58e83c12f3934461b9877b108d33e630392c4861718bc33d86550616) (ReplayFast.packedGroup 6 0xbfc2494daf8cc216fc5438b1705ba3fd2390c139104624ac390881b112210b48fc8eb919ab486401e472195ae2c2c58f8af51b5e04e4369882312563fb420287212f8242e4847472182721b4c6d78fed080a208c495922929225e0416d82f70e421ec466a800c8e4319849e989b10e4237827f6c5bf2afe328c7f69302a17303cc8ab4f7186ea42e26d7c1392c422c7266ac54f1bfa3dc43d34999934a2404435c5d505370ba417391e682732b5c14d8cd51332208c495813910d65eecac5952d16022c2c5588af5163a2c4c5348e6d0eb207945108a2527a636d44e582e905ce542c6d7872caa7f624458e429b82722b5ca9f829b2a8154fe09c836d19aa2664411892b10d65eecac582ef053654fc18d81c72ace3b4c01480f9028a60640be8ed92dd90a6e57a8823125604e466a89992a5a21ac40d97bb2b160ed42df8b0b15622c74b76885518a618245108a25144e4f4c5268c9f139622fc17482e7068e025c0af853b0be2116422a829b22955f1e17488acaf770bbc1f3888910be3ad45be9683050a4bbc8c0486b99aa2664435964d95ea2c7cac5958d0cc257de43295f7145921ae4358823125604e417783e7000e18ec5be81c1230121ae66a899910d632b6ac58af5163a212c50d8bf7163e1984bbc486b99aa2664411892b02720bbc1f38cad1b4a1b8c250964d2f8e03e4079918112ca074495b802b051e101442f8ad7087e2bd401d85bb2f76285c0308d7913422fdc58f866110d55eee57a8b0115ae16fc1b7929f107620e4585852b163e5c4cac689df1946296ab26c8231256593409c553195ae16fca984cad904624ac09c83e719aa0bbc65680fb25de2064769912d0502217c4188318995b208c495813907ce33544cc82ef2f762b5cbe380f3230206944b281d1256e0a3c202885f001a189417788191062285c03095371af232744d089a709b62fdc5cc84a5094e21ac5888b07195a29ba435d58d10d55f1e1778ed3076200ac01389650d655eee411892b2c9b0f9c1778d412a7d482607d8e59281218a264ec5bf1939358e03b809d00bd33564cc8823125604e466a881b1ac65fb27e8c36d0ef6534a6b1c889285933564cc8823125604e41778cd510261b7c3708d63113e003456b80fb1fa252ec7f892092c9a39646278f6f09c210fab26c0fb05de4aac189854700be3e1431452098b7e53ec95680610a8e35e431489a10caa2fdc64d9779125d3fc64b281d1051a4bba7e8cee5163e62145854d6387ce2df4b4f800c99ab2664411892b02720bbc7e882611fe2482466a81a31ac607e415b82b90fa9358e56b87b1104624ac177953f06da0ed418e80611ac54826411892b027226647e88ff1037a070487698049fe3098400382ef07ce4adcaa083b101e62d648c0920b30093f46411892b02720bbc7f892092c9a0c6418f836f30320ec4627825904be10fc7e88039001a202403d8b8f0059593695583e30a8e3f4400680fb21da18a490d94d8a413208c49582ef241207444b2828f051a482c1d55209904624ac177836d038e3f4400690ed2f92482490d868d29b21384a04c5472555482607d82ef2f7a18a41cc85472f8d3f46876854f1f3a49747e893b49fe30bbc1f3942d1fe20c6441888189fe30bbc6a081d1051e482ca5c4d41838e2df25fdc685309526669048823125604e44cc964d1a821b5ca048ad72b3e5eecacf86d705de53ec18c806100ee0f8c5fd86550b7e35e44d08c9b1fe15026a048ad6af770dbc8089598a813350436b8823125604e4904964d1332567c0e6882312560bbc07d8bfb1da619541da831700be024481d9409135d3506411892b0272350490456e980525ba26b1cd6316395ede38887130aee1accb74c0270fb1593640d8e2cab330bbc5fd80fb1f0a3b4c189805eaacf4aac01680f31da5517e17792ab255a0c6c0e698191da5514e9d28a2ca413514c411892b0272266458f82ef113e517cacc95671552104c7ae9208ab330db48ee881320c9559ea2f866129635814bc65065a0ca2102a2fc36f163a2c7c56b8af50b7e56346b28a2d16162c4c36393a4a8a704e4411892b05de1b4c8ee92292f1610149ca945f06764824a588ad6a4132beca298a45241255faa58cab1163e16fc3308df51499517e95582ef255a0c6c0e69411824600b29cac36f219948a636987c70a8e4974a6c8fd11c3618a407d962ea3bb1ddc1b6945aa19b0bbc95592ad06360734040802c9dcf1dd4773508b8f8e50424ccc2ef2ace0f9c4cc908b10ae18e431d8b7d2576460495680fb25de20e462282512153593438b508b8da61f1495d8b7f8e2a0e5c38849c18c4a0eba09cc1391615113e90c98a5007904e657a8ab1104624ac227813916fe2b5c2df908b10c22c7454183cb05ba2704854865f0cc622d44fb87f10d8e458442749c1853a0a9415189c0a1530b741e585bf272a327c2f687211201422e8458b1f1bd22a0a845c8231256113c09c8b1d16ff1f7c4cc8b1f2b1a1b4c3e2908b0f4e1ea42b4825904c22dfa09cc1391561422e3e286d313321dd438784c1215104e609c8af49a1f44bc13241399506113c09c8a2f1442208c4958d0f133237166538b1c9a1f359458f4bcd8cc2371209cc139156123ce27396e882732a0c6878bcd15ae113c411892b13322a0c09c8b1d134a2a0c3a98db512a6251c1e58d8720d2)) (q (ReplayFast.packedGroup 6 0x1eb2c84d79d1505641e3039177320b1e0441f590395ae5de451785bf15060b744809901b0ca2c2aad1c89506452dbe4a18dd68117030c3178b6f0116517eac596ec81172dbc061808b0c5a507cc7d801f1312517cad198fb86e61ddc16981c91456007411e4b71b1ca2dc438758af86ea05dc30380d2a8bf0da49c6945eab47559458f8b0b2b1a5eec54182dd162616c45624b6f8116030c3178b6f0c5a507ca48969f2b4663ec37098aeb1f7482cc73c7b12dd9568ea0f969f1d8e62ba9bdc2dd26f52dbe061808b24521b4c318941f22ae096490596670c4a301a045c0c30c5e022cad198fb163a639c40a88130c5a507c12c98ff23f610fc90598f116de338ac7fc81510265e048b292970c4a1eb2c7dd5a3102a204c04580c30c5e63ecc7f800901f65ef4314843f0c5a00ec2a958ff818618bc04595a310262054c7d80c30c5a18c4a0f98fd2c6a2c7ac7ec1cd0d6558d6b1a94592b0563ee06198fb087e5a2cabd58fba452030cbde97812f166124006908f01e6455c3509018b093153ca0f92972ccd568e061862f30922c74c738b1d215a62bc17b80fb2f7a20642028e5924120ed4ad1806100be02444278a2112a663e65418d35156162be00686df0a9e18b426c8ce314025adc27c5849818618b4c24808b31f210fc01d8dff283e18bc9c3800d0daa206417783a5315e18a43bb856931c958d6b1a8a2cb1f3030ca0f98490c5e5ef49c3800d0daa206417798af0eee072438887b1163e5164c7958af963e5164c5758f7ab1a63d2c57d58d315e63d6af48866b1e75634aa38866b093030c31786d30c62507c8ab966724164e1c2a798488117030c317803901f2022c40988150c5218b4a0f91650ad20504b2098e5163a63c4c73d58b31cd63c69058259252e0ec2c72c713051e1c3a045c0c30c5e022c58e98e51eea639e58f98e7109563be16e8a82b1cf286c5fb8ab1197f563465f58e5807200dc061862f31d263943168631283e42b412c800d25de4fe4955808eb1cb030c31798e9163a00e401b941f215a096400692ef27f201dcb89c3b500c2568e5588a83130f0b7419e8c7a8117030c317803931ca568cc7798f1080a639c4c397132b1a022ac73c0f900721ddc316941f0392639ac78c0f92f7a027c3578150b1df63a4ba0d0ad2e81498e5878ac924c62942c75d8e901f25ef4847800cb1d300dc01c989cab47030c31798e50072568cc7489872b1a63ac20297130117219c5168c2f163a18b4318941f194e213c6ff808b15060ed417798ed839a0c7ac75c62f01f25ef4acf809f02a2206435a82ef23bd63a607c80390eee20fc35a862d283e37fc0e4809f02a2639e31496110aa61b5438958e58072030c303816d2b46638c00f98e530e2052c1b780d1024602343168dfeb1cb030c303803902da513c07c862f2f7a567c30398e3003e18a440c93870c6215a4177808d1fd220e406c58e386ee3d1aad1c039006e202407c86d30c62507c8ab82592416568ac70c42d1105637e01c9134b1bb1d4c8af58db86d20dccaee58d995360f0454158d78052009c3ee57fdaffa2b4a064c2f701f600f402f980102420322c6ac01925f208ec76f819328ca0eaac69ca8705ba2a1c9bc8a50b1a307ec11d58cf807200dc07c893504ca15ac60358cd9b723de2be5d7cb161d257e549895f1551632e0799800b19313047f453878dae4e1ac00d80107615026a0487aab15f2c3c55a8a6d15921d7cc5750ad85ea42b27ebc2dd1fad631e29585290ade16eac62c9531c71630e5528347148163063bb836d20cd1a6634c8a8cb15f2c5c5438b0f288a29b2c52c265075d4f5e9eb8628a743169431c85bc893b14a424e93a0b1232c7c5588b012b1a2c2cc42c9df14d1601619e834514a934d619e8d34afdb048404757e78b3218a2bddce9d16155e9631d8b7d0f9e5d860e48710aeb70a340eb5621abd25de2a08c28f03ad4fde3bd883ea3cf378cbbc50b98522100a832c29121d934c62bb84d886470c8c69849c19382599a63dcc77109d2e7e8798d1893cb25941d547218d7e1d5c63d4139af8628ba061c139104624ac3908f4907b60da40618891085a3becbcc847f04465332061c0c302721c8456b8af506d2208c49582ef07b60c6c03082fb08860e0c4f28d79134a2884580884b0f7a54dc510884f10963abca3c49e582721c845cf8b1c8e43030c09c882312561c844f2881b112210b44418cf511021a0c40282af20ca224440d842d11061954bb0958b112210b472d847f090a0f7c0bd86092dd94196216889107c218e4829cef110b9279606187212c9a2bd456b8139104624ac6788b7d051618ec39080c3163e19844f283751fdb5d6c54149e5912e0f84a96847f090e1014215817b16162a0c33098af05ba3ba44f28a688e43030c09c88231256509c390881b2fd91c860618139284e2bd456b8b1d163e2c2c58093f71505030e09c872106d2208c49582ef07b60c6c7a481cd1d823fb440d88911e7210b4bd280c320c93fb656b8139104624ac3908f49039a0da417783db06363fb40308af51af226845fb8b1f0cc25d427f6d229282136be1ba860c8e432b5c58581390e4236bc40d8891104624ac21688830caa16fc58986c715065d7c16e8f7120a536be5858ad7027258843908af5163e1b94ac6866110ca28bc51689a5185e36bc4278a831af2) (q (ReplayFast.packedGroup 6 0x3ec89795989f5f0bbc5c2d59f1031096e914978a83f305a417780c30116180c3bd8c5306da204c42391dd112a2b5c0fc840504b62c7458f952d2b0616fca29425b85de3a4c12d82bb055a0adc15982350f5e071c2a387dc84b710fc07c98f1283d07e60b480c3011607e412d8b1f0ef6180c1b68847112a0bbc629881323ba562ca2c8cb32b05096e061862d2f1507e6301877b06da211c44a8b1c82d3030c0b48405170a096c31781f884b7030c045816920d6096c5c295a315ae2c7458f85bf289654f45418ab116a60b741e58a21128e254c4808dd71f5e1afc0d88a64aa7b1ec4abd86bd15625974541544b8b7e2c7c21f803901f2052c404941f04b2512c4258a831562288416e9805079626944a3895323a60c0c6c381f71f5d512e3d887a9102e58ecb8983b0a0d705a420280c30c5e1ad4a9e906a970b05a420280c30c5e2e1458e8b1f31ee4c263699308970b030c317808b02d2101412d86b52896558456e8ab71512294c1e58b84aac3560c5168c2f2c1d5066a0c9800a8971b4c061816926135a2c7495267909a28844a98f35950649d45584e93a416507a35aca8714a23ccc4a88c0522cd096e301801906ee61c421f803b1d2507e658f958b31e505a606181690c5e1ad412d81f915ae05a414a8b1f0b7e3cd4a968a4d28b2025cac18a2f145a327c4809213261249342f882e716162d2427388a89e6b07e4061808b0c5e2b5c58f906b076a16fc3bd816904be3cd432a8ec725de5de40068a2f145a2d9c64f8c2f0f6235fcb178a509e6b030c04581f90c5e5ef40b4825f0c0641ac1da8ec70756003416d88151bfa21143d8833b1e6a2ad452891671c3e3612835cad7149a51645c28a8283f305a401b803b0116030c0fc8e930d6b2c7458f945920d6195435a98f6a0d7588458e4faf95562bf47f78a7c8d6b097cbde86b51d8e0eac00688170a9e37f43d787b10fbe3f2a35ad7bd04be18b494b98ff16ce1ad2749c6030ef6006464b837725821ae496241f98c5e030a0b4c25b0116030c31781690ef607e20b4c0c301163a4c317825b1f5e193c0b4803d0cf25ef4813800d05ea41ac1d58255283d41aeac5952d076a41acb728b2528962a22835d58d1e86516499b4f43956a104c7a150278b6a13b4880956082d318bc0b44faf81863a4c31786a9007a19e42a697bd1f5e0034763908f32064aba7d7c54d0186022c31786030dbe6124316941f2f02599c16d88150f62211419d8b1d1e6b2934a2c884b20d62e5a749c25b0116030c3178e9303f307e458e8b1f28b263dc16c86a9007a19e4bde8f3505ea3b1c13086e1204e068a79ac5b50cf200340e984ed0dbe3cd4c24941f0fbe096414988670f6232ca749c0c30ef600647d78c968d6b42b4006425b8186022c301877504b63a4c00d98a70d6a00ec35892c08d6b3a4c12d80c30c5e022c3ba926703f21ad401e86792f7a561a933c0c30c5e499a749c25b0186022c3ba8e93006e0284ac982f701f6017cb9dd7ed3001564eacf803700765cec00681ed037e564ab9dc4c131ca507a401ca890796200ab17d76d16a6363c51c4e938116030c12d862f0eea499c35a803d0cf25ef4acf91311d2606fcb7490b90e263b6c265973b00593a4e7499130a1735ba485c5131abde2d3a35ac62f0eea05a6301867d01f25ef404f815102d244c435a883ea4cf1aa4c8a803c8d5319f4c75425b818618bc04587750d52499c12d82f701f644bca0f425bab3e58bc17a825b07560ecc81380f321721c42640c2f7190158beaf78fe8a4cf1dd4317926703f2645c01e8fad0cf2204c40a97bd2b0e18bc914803d2f0219e42a69849252e5ef4b17591783f21dd444a9267007a19e4bde9587322b1534318990b283d561eacf9915322e4cfc26084cb0e1a561c006533f8e263fa44f6933eb22f1c3c38884c113da2ddc1d55915b22a1c4c38796e90d41645626084cb16ee003481387112b0f5cec3ec502793da409c35052678cfa03e4bde959f283e561cc7246a98eea030c3018019192e0ddc44a9267006e4b1435497bd014655b2933d4d303f606fc76d92670479644e55f8afd2d82298a922d24515fd64461778c4f075603cc07d89652301643e4348cb11099643640a881304be1f52c81c0f321711ace14786b2acdf025c51e538d806e00ec15a8fd907660eac11b80f30d413d0e56d8a87170a294277cc00b1fd1200e56e8a891006294a045c0c31046022c1858bcb15063be4102c20515353be6061882306162f2c541836911360bb433e86790caa643400e938d31825eec77c8f430b7e54ca7a1c6d32c6a3d0cb3782ad2af6121c0ba9156acdf1b4c240847f02ea0abc15491570f513d0e22088091e8611fab1ac6d3178a0fb42a387c72871310616797f28117030c04586790cfa58d444d86552cde00f456b84292f3216fcc818a4d1afe26bc60289451506310416e806f0682258418386ef1601640e44d8a2b06ea05dc30392c50f0208bc242566f818658d444d808b0cfa1954b3797990852643444d990323ae59fe1b9967eb21b28ac1ba81770c0e4b143bb801eb2070ed4c81877714566422c81c01f19f2475ab1ac0c3011619f433c86550c4618bcb1a803d163a2c7c8f39903076a0bbcc005635818618bca0f808b0c6218b431086230cfa19e4c858b1f2c6a0bbc95598010079642e369825922ae) (ReplayFast.packedGroup 6 0x562c00698cf007a42a44ce87710ede2c745808cad10952676ac5881d2812136c2778b1f133a2c745808e6d158a28844e981d5236633bcb9092ed096a5e128d9c37303e20b4411a4eff903a1da4388870f281212642ba8b77001a524477f5167811606fc88091672f5652328b3d101291a455c07992710f3a18a2880c85d1efb225c61b4e6f95e639bc58b4e5f963a2c04ac583b507b6213c656d6292e41267656a8af313622c5a39dc2f52a6906fe04581bf102e1b6c36e800d01f65ef48978b7c837f459c01d8039037e022c40e8cad0ede13c467385970e765ef472f800b133a33ec8254e5fa76a2d3a39dc08b22ce207401d8039195a1dbc67387f50fbe38f40ec8e9309e206fc31d8e5f02fa267440c8629028a0b6c17b82ef1db22d3c253873b15ba2adc5298d872886025c8d9473ba2021cec3608d3d1efa2a9269ed4431a791cee5688aef2a4629f4249873aa2032b545798aaf2e9a2a040568a4a995b459c0df808b2a7a32b4045803b0072207431c84d910320bd417b8b772d6e13cc88093a0aa7b3cdc4e097aaa09b41345615167837e459cbd5953d1959426e84d8a76aa7b022ca46d8eb2e6d50263a687470572201a984c4f52dc65aaa8b3c08b2412459c045881d10322ddc984876f267f13bca205309938206fc8b3863916f2644456b8a8319de29a45808b13158a06c436084b52c113a1658386c11d0948a63a481f303365d2a8f0c81d20ba5aac0cd9748a2cf022c904916701161dc440e881913822ddc27791e10e9a07c449a49c18c722de45be863b16b209644e04bcd979a2c1a905d53732112f363308bcca2cf022c8b392098db2446431c8dfea2cf022c3b881bf103a18ec31c84d910320bd417b800d1bfa459c8f0cb7d093e18943a38bad100d459e0458771103a24d425281f109b61d243ef8ab12aca2bd4a9b8b1f179b32845e64dfd96b237f2898c74d1fb21d1a176c4f5133a00320dfc08b0ed21b4440e82ed113e5ef442081bf007200ec71e916709e23eb48988ce7133a064c3fa97b706f1459e0458769103a21045f8860d06de62ac79f92ce837f022c3b4881d05da227c42097bd0da226a47d681bf06f242a61778bb2a0d71da436898692f6d06fe176889f01162074bde89a90ed21b4477290111e7e41acb1387110e1e06fcaf7506baf7a3b1c006902789de130450049a981161da440e884117e21b44306836f315626a40058fe9103213145e549a98da213d44d48bbe85db022c3b486d1103a0bb471e803b0196397a749c59d0b321d1a72fc63916f24b3a71ec7490b421d32705d33f291a1c3a176c08b05da1da4368881d16fa63942608c4196ee2062176c2ed01161da4368881d0c722df440c98e517971344adc9440935361fc3a642ed81161da4065c6d12f49022e04580c30cf60bb451484351036223c43f8bbd22d218bc4d48603107e210c3ba95910b6a1fe435d87d30c620e5c0bc80cb0a4926a6061808b0cf60bb431789a91036223c43f8a29179656425ecd58b2a5a215472f8b0097971fe4a2f4b8586de2f224d4c0c3011619ec1768a291036223c43f95910b3a1ace31480fb074a2e1234dc59d270e18a407d959f2d6d0c2e219803c84b71dec1bb91e0840b138c8df41f9b0862b020b4c5990a45022e0618823011605a41858bcb1506226c1b48e0b040905a606181691136022c3018d1103f20bbc7a483db06d25e64a668e0b090e0c6c4b2817730320ec20fcc0c302d2226c317808b0c0634440fc842b0852096c01e86790b6a1aecb30941f02ee210c42388130ea61a6c3d8920b2b151a6e54182dd0d36193e1a08a4c84b710a4215889b0c06382cad98429085659842da803c83f3030c0b4889b011607e433c867d007a1acc40a825b0c9e20d4aa986a78c5a5242327c89b0c0634445158e3c84b716dc35394911882632c01641f982d2030c44d808b0c06344442e81f904b61f4c32797bd0c5a52443598813102a45941d580f901e63b7c01693652ef60034813803c8d6705a4061808b0c06226c688885d03f2096cac58a8305ba20fc421875317b1096e0b480c31136022c3018d1110ba2a0c56b86a90d66195433c803d04be320412d80a3102a0eac1d983b51dc662bcbcd425b82d2030c44d808b0c06344442e81f90d521acc33c803d04be26a43d8825b0ea62a0c16e884317b30cec1ba869a93533204be08bd88d67030c045816904b61d4c301889b1a2221740fc8a8305ba5ef431694912fba3b1c40a800d108637f419d83750f621a6e56b86b3149a2c2c4d4806f0b7e2c041e9869a8d672c3c5828a6d2ff2459a12dc89b0c0620fc40a862d2fb907e606181690116180c44d8775107e20544098d110c5a52448b2933f075603cc26089ed005a58dc80c416982d207e412d86b3312205a412d86b30116030c3178e932dd241ac95587d931fa0a14977506b8c5a030a749c77505de48a440986d72b3e4ba49d580fb2b320f8c0e6980121511ace06195a326123a4c31692ab0fba009cb4f86b29d270bbc74986e10dbe003407d92090cf219f401e91fb05665024c00425b83f205a4061825b32223ebe31692aa84b707e40b480c30116180c3ba862f04b63ebc4099229289616dc265852d20d6006aa25c2ef255658c43ec52298e221c3c0e281cd0996559a835c0c30c5a4e527d7c2ef01864ba49d58faf000e))))) (q (q (q (ReplayFast.packedGroup 6 0x34de5448f3314a51aa63548a828dff562c5169795185e12d45a98aa2811b559c04646a995ae5594112cb01149a29a49218ac4837716d48d9408d811606fc0468225007618bc0dd86a90ed21f4c1cb8b4d001a03ec314859d20f51aa601d808b103a38f474986290c5a507c07d9491001a13cc25287470b2e1aa426c86b331f64b3a354ca2b1136180c2958d11003506ee045808d037e0894317881d03761da43e98397169a31020ddc1bf0c5e022c04690a9007600e440e8e3d1d2618a4316941f01f63b8c00684f3094a1d1c2cb81f5103a129c0ec80a3103206ec16d879f0d52007426c81c90e221ec4145884b047a288419d89a512a6361c69b46a98c0614ac10c88448603274c37d8301120116e6c588adc844b1fd4b32408d837e022c2dc808d0016089444d8c370d521da43b784f51db600f4b9e97992eb61bfa76dc2f50016001c01b842b100e4782354c81d281220fc30184f4844b023417a800b0b72022c112876f09ea1aa437f973d006e03e440383b10336417237fc2f50326065437f905c8d530234005808b044a1dbc27a85b9037e18bc3b4958b05ea001c1da86a92e7a00dc40391e120ba10140ec8b1d109a28844a98faf1e691aa61da808b044a1dbc0df862f0b721da4ac58753034a2c74354884c844b023417a85b9011620741128edb2e7a00dc07c88070762066c3a44edb85ea064c0ca87490dff3b6c1d54225811620740df808d001616e4a0484f50c06211431786ff1f5e562c1da881d05ea0894bad973d006e201c9148749080a07649338b1c844b0bd40f7941b100e0abc7c88edb044a4e3237fc1bf0016001c317808b20d642e438881c3283d1aa651089d315ae2c04350d2ed209902360df862f0b72022c04687690fa61dc485481d30d42507cbbd83dd007a03e435446a1837e18bc04585b9011a1dc43b490a903a61f4cac586a122ce2c7435483a9283e212c1498a27057e22fca2c8a83156229a41a291f08d5337fc00687710ed242a40e9862f0fa618a424f941f0dfe0944b2783ae8d4306fc317808b215216e43b4958b0ede1dc43a9948c811b16e40df862f01162074a0490a91bfe003424c849f09de18b4318941f126a18a4046803724165284c7287d30d42226cbbd94911de2074a350c1bf0c5e1f4cac5808b103a1d2415787df283e094431890a90d420eac14982db034a074c0a281bb003a08ec19d86a90f3e212c5108947301a36f23cfcb25156a104c35a46a98f3e3d0c42793371442251c2098dbc83770ddc0dd46a1811620743a487df006e42a4b6b86a10d520abc9c6823506ee0072a50c25121520aac0f88fe92b161f4c0e98cef052652361da8b1d109e28844e98b012c525e3a354cb1d28b21aa22dcc08b0e7616e2354d8f5163d16e6045948d0ede1da40df862f0c5a507c2dc86a929425a7c01e9297231d5286b71800d0a9e338a354d41f004e022c854862f006e63a4354800d27f2050417b808f2b56181c35d548d837e18bc045881d0c5a507ca50920b2f7a523400687c90a9e00f43fb8ce2a94306fc317941f004e0964c7486a9001a1014b4f83b516e61f7c58e8dfda66e2c7a5e6caab179a2bba4ceca8916322c1c36094a0837f022c4ce803b1bfa1b6c36e86d9001a03ec314856b037e5666808865304ca049497741bf933a37f404586dd0db6003407d86290ad61b6401d8039037e2de49778f0f1dd610faac9c1b114d1561e1ba8a06a4131534904556785ea54d40455561ab162c7ca9ecb1d2a3b212ca08ca1b17ee55fa9d0c84b261328844d288510ba948263fa8bb69bfb37f417a91679766022a89ac255076141ee2cc95ae9bfb06fc4ce808b103a5d1440c907b001926760458dfd0db226746ffc0fb307e37fa6fec1bf28ea37f404592090ed21dbc0df916705ea002c0038405103a44d476d958b163e2c7427a96ab20ba03e40cd83b1076a54dcc875135811648243b4877122ce37f417a808b215244d401e973d2822463a904c1bf22ce0bd46fe808b103a482c2159135811642a489a5167837e51d404581bf103a59b404581bf24124c2476d86290ad6154c24f91670dfd4c26045876f0ed237f40df881d274203e407d83a726125eac5b353a181161da46fe81bf0c5215ac2a797ab0ca655ec09193f9001948266fe81bf011620749059209281203e404590a931be18a424f8b76a41303e4904520ba26231a45de8748a413022c85486291e7e15ac2a78653001a048c17b980127f137f60459209037e022c39d8dfc9db70aec4034dfd903a5d1476d8819074a18a431d8dfd001a127c37f82bb22cf0adc82e4dfd9bfa003276dc81d001a20641d2863b0c5237f424f9408995b027c0bf815083af3cfc1d741bf811606fc88097bd133a207480881d7007200ec656953d22ce0bd476d8e3d0ee21dbc16a8e5f2f7e49641ba95ab08fd3b6e0058cfb22023b6c0f794910ae2397c8d9c4f12095459e4ce808b001a4ed45a6c4f3169932b601d9011103a1da471e8cad2c4e1c4438781930aea0994a8e4cad8fea3e7c7e084f30019267688c808a83af022c0df910120225ef48b396271dfe267400582f503ae1dc43b784f51cbe47841d582b5100d075e17a800b0116440480896271dfe2074a04922909ea1d0c40382af1f220ad41d583b507b6075c12d920a933b459c04581bf22025ef480896271dfe) (ReplayFast.packedGroup 6 0x3cfc0ca819b07ca32b4503836f09ea0c743a680610ed23b6a0ebc0f9086a00dc68782ef1e7e4044c5240c981920234045881d112210b48b49497170d0326046808b103a032429f868303ae1dc43b4876f1d0a397c17b80fb007a3fc4c00843323f2525c1da888910723bfc79f4e85801600f427a87ff1f1d397e046853f0146022c0eb876f0ee2007c3418655007a10cc00694970db620dc41c90a92ada5d7a0ebc08d0a7e1a0c064808b103a36bc0eb800905ee03ec01e98010ffe10cc8fc9497076a320444482b110063cfc3a586d109ea397c503c36f140d397eac580fb05ee028402f80612a7d36be36e82f5007a56443ff922883af023429f86830116075c444803d19e310cca4b41d78192023429f8cf101461a0c32a808b103a00f43ff8433001a220436d8749100642a40f8801f03ae5d7c0798ee31cbe45647424cf1811a14fc341808b103a00f45a2c7ff001a13bc7b1453f81920234045881d1e3e14fc67887530ee21da43b7801f1f220bd401e87fd18da48247388887106e20e4ac580a320ca36bc75080d716022d1456b4ea1b01605f25a2c08b24120bd475081a5032a0ec41da8b1d0d422d1442a4daf803e36ba832c01f01e60e6c0be80d730320c6c3544f9181161da4064853f29a2032429f808b011a3c7c01e808d01161ff40068b4d1ce24ed229fc08b011a3c7c00380fb007a18a43fe854d0a7e39c4acc4f1f8866505a678d56719e13bfe18e80611db7562ca9f4e859076033a72fc0f31dc605f40684dafaada1aa2678c08d01162074a68830a933b15c42dd430b801a06ec9059417007906ee3fe84f30e8d0326046808b111e19ec5148c6d06150236045808d03761b6c36e86d9019203e40a786fe8193022c064899d03761b4436c86dd0db6205c0468f6f001a03ec68784052ac233c41f08f0f25dd03264ce808b03761b4436e8817011a19e444d8c3701921dbc00f8cf90142446407d8ff1007a017c7a4973a819306ec0468679133a226c04586dd0db620745158841107e30a405080c90019267604581bb133a446407d86d90dba205c0468f6f1b5d36f64a98d34933b023433c808b0376205c88c80fb007a6004046808b03761b4436c8655076a18bcac5899c9b5f10fc6874d698562320237fc0371b7908566d788408377023437f814f01f2397c847808b0376440433e881d042a1da43b7881905ee00342a78edb0e6e404487687a6842b02340dd86ff029e03e472f908f16ae050c0a6867d011620746b48c9105ee00342a79027042a1264389870f1fd2455c94b837324e211f43cc8f1e842b440440e874d288212941b984c51e8e5244329860d08fa048c10a80ce9ad3023437f81bb1cbe022c0a791010cfa00e432a8e851dfe136c27a849f202243b43d387df1ad13bfe04686ff1d0a06ec0a780f91cbe423c04591010caa20743a387df1db6003417b84e1076a2c746f18b1e9db7153c26c84a49bc7378c4324d69963e35a443244d98aea1362742c08d0dfe022c0dd814f01f22d5c32a95872ebd397e04686ff029e06ec0458e5f006e00e4403881d00160bd476d916b2451397e04581bb011a1bfc0a79101028600dc74287710ed21dbc72f91892f7e09fc1324e85811a1bfc0458037029e03e46878b7705ee06ec88080390cfa2074a0484ef15ae4044b138eff2b162c74580956527411bfe045873b01161bfc3b8808d103a3a147c8504dac522c027c8c68d1ede3cd60fa973e9d0b06ec04590a90dfe1da43b78771003e33e435446ff8116207404681bf241600f415581bb0d1a226c37f84830d4a20fa37fc6a7037506fe2cf85a30e8d06ee045873b011606fc0dd808d0caa42a437f8037029e27044038f912b5e1d4c3b887690ede136c79a8add1d0a2c627c8c08d0376022c40e86552812136c58f8f35af1a35a65178bcd993e26a6ab285ec8dff0234317868c837f022c39d808b215206ec04681bf0ed22f3437f89a9007a03e47c8800d0a9e5eac3d383970e6e28025e6c08b037e1da40dd808d0dfe5d0c4d4d18f0fee097c3d786270a9e4194a0c46ff811a022c0df876f0ed21dc43a990a90caa2a0c58e977d2b4a566cac58b53154a2adc37f978c933b5dfc58e41bf8376022c40e81bf113e267440c82f7001a26a427784c1140250224cec1bf03760234346899d037e022c854808d01f2053c7c8800d0a9e5eac79f87a7075a1f7c045865521363cd426d84ef0b7e17b45e689af193e301451785d510ca35a279ac08b1e6a51027c8c14d029e5e4279ac655140215d426c98ad2ebd267604590a9011a19544ce97b92f1936f65bb8d0f9a1e0eca3cfd58b2be906fe04590a90376023440e867d2262482cba18f35100636f4640800d1032126416d8fe90e261c3c0d287b1037e1e7c351c60731c506fe32a8f910c0e1a8c0df88409f233d1cc7181bf867606fa79ac7f704be1ebc64094d49b7b562c046865513135df4afa42ab855e0aac3a4480385620ad43a441bf837e200c55b41bfaf1a28bc5168947193e30bc6de962f16a629da0ddc08d0116207401d973f0b3e168c3a3877126cd02360df808b011a1b6436886dd0db6205c79a889b186e3d0c0458039001a03ec7f8863119f63d240dd801f1312023cc434f358116023436c86dd0db63cd47a1cdff00193cd60df862f0116023436e86db007200ec006843f2f79)) (q (ReplayFast.packedGroup 6 0x395c3594dcd953e2ad457c8a511b9a2a1a359c31310fa022434284371f0a206c1598e4b1c0e19ec3598ecd8c46287c2ef88170dbe58e2359c6351086188419d87ab0f621acc2f2806118c71c0c54f8ab515f2318c52847038e062a2c9be8a728e071c0c9ec8a21144e251c45f92e70871392e3708a1e9c0f280c189881b06da35ec421800f0d061a147038cf694070c4c40d8a031d7247e466a83131406206c704d67110fe2ed63fc95909407206c50185f90cf62ed2501c31310365ad440d80891406392c007831310fa38245f68c269c9720fc420860106f1382672586011c1220fa725c379108238263c0965f30a1280e189881b2d6a392c501929f1c12006a725c31310360224c2b8a030bfa20fc007868510fa10dc15994690c66188450f85bb0f56205c97a8525191b4a5c1478c8c94070224c2b831310363db427c8e4b0da6280cb244e4b8626022440d8781107e381c43f887b0ff610dc9e6963f028e177cb1d4e0781121a1443e8437056651a43108a1f0bbe1eac40b8bbd851e392a381d81716a629c2359d0d50e061eba189c08910360c4c01c803b0d063f8443f8635080a2ef42cb859d0c5251a470386b3074a0e6c1d3958b0fa620647668f6720d641ee3009176a0d72ac458e8a830796510c5a98a21144e251c45f84531bae0afca0a4f6786da5f5a766c6350fa60b64149819903a61b8ca5d801b1d9a17f47b34ecd96162ac4a968ac5149a36945344e0786261a0c04495128627206c189880528c221fa4b6c33312da537a6d2cff1101e0822696c43710fa051c314982727ad0c4e315831297af25c4510843916a6614a18ac703072d0c4e01b808910363b34440843318d218d41898601108632f4703833b27b22a0c0308b1d18f658f4b654313855a10cc044881b0626206418a85fd107e210c703877b061a0de218ac08924121002189c40508660ab45eb86350112206cacf87d31a5a17f441f88431c0e1dec1bc8313062a593ca344d2d811234b42004bd78c6a022440d907b1b4a2fb458e8a9b080200743bb8ebd318208dc19d8a832c7a06945eb894512de2ac457a8f4114993b3640d87df05760ad44418ecd0c6a1804703807910860314030833b197a20fc8bb906b10320b6c8b48fad2b161f4c58e83970c66188c2dd852509b63e0400582f9075e0ed458088551442251c6da8305278229fa8b4c4f90f02597c3108f95001a0bd40cb8a830e2a2a6c58e87b126f941ae97a959f0fa61e041cb94690a4a00ac2dd4e07907e18d42f28e0721353b3615a82af006e3f6415d881b20d618d48b488191d9a17f45f6883f10861f4c1cb94e5061a1792766d169006e0aec7ec82af056a41ac27c801d1036206431a88830112478490482ef05ea003476687d324b60e5ca7284a5107a189c1199465075d496e00e823728ca188c1d7522987960c0a766c777098e639476652098c6a34b28f0c65508020bbc8eb5169806e0aec7ec82af056a41ac31a881b110602248b48e57006e0aec7ec82af056a41ac31a80891036220c40b9169127634b600e8d2d06da08cc8bcc1c728d134b60448d2ca2d34bd400d959f0fa645a42fe98c7072e26742925169902e24ec200506b90360224640863520d641ee7128d2c9caf17f49fb4d2d95362c74b1e8a8322f2289c45f8ab11a5a261c2038e57014e2932835c0890c6a206c6d28bed003a41ac3bb8ebd046e630454d8b1d067606945418bd7128a2ac45268af512de4d32835c81b1b4a2fb404484009c0f20fcb2f85e48803100458540899122022470390658d0631b2703c8910112047461dcf910079152603080ae823b10bca4b4089a6b2224440d80890d7a04743419169001e30a477d883f06e617f458593d914d229347f88ac4823b152404486350c563e449ac8891103600f421798b3023a220c4408da50caa0abc61d8bed8eea2fb261dd07b1c0e01fc8eb45499f22224440d85490d0645a461d45498a92022431a862b1f224d64448881b007a10bc08e88831102006c32a82af25ea419400686d720d617f4c63933b1c0d41ae3c0907aa0cb0224448881b26b23e4401e842f11064bd432a862b023a419483545499eae02267c88891103620642a4800705ea022401e8683187721fc2ce93ca8113206c4488f910a9230ec40c863505e2001c9ac842f1452220c440811d0caa0abc8f0925b011130eec59803d0d064eb22a4c81b10323e44448854900ba30ec904868310fe18ccb475209903622447c885491032017461d863500ae38940049359007a4f5c21786550cf6220408e82af23c3381c41f85fd23ad381e703965f21371f4c1cb4e078bca49647034c3bb16600f43418c3a8a933e4440d909b0d0600342a49169279546ce7f884e3101634e284dcf9126b2426c1b99227007a04761b98891103610bcb3f82d11106121408e8f92a137206c7c89359112200f4217800d1106195483284f920d741ac83dcc2923ad41ae3c086211f2941969ac84bf0bfa3ce4a724ff189c607941a5809726be50827c8c8910d0a10c47f04f3f85e62eca3fbc7f725193bfe27a91309dc72efc7f481cf0056134276dc895107d3a86749849f2261397e2a793ca970f1ec4387958a8a7f3e9454d41d78c5204645d440c98116207404680c900721a1421a80f91d7245a4a808a2911125ef40eb800b0dba0bd41d683b3076a) (ReplayFast.packedGroup 6 0x22431a807d067601ac914836d29ca5ef4202896d14a22a1c7998d433055323e6478a7aa4cf057422a52298e760de4854807f29a148260358f1f00fa206c41d9208861b01ac03e881b245218d42f28061061a2cd493396712f65499e311958b0d0a1a0c03e833b00d6206c41c8877127600f440b82db10060ebc1da95df1442251c1828a82861b188ca3485e500d6022440d830d0ee20db441f94e510ee60d2186c379061a496e1f19801171148a6342868300d6206c41d8e8da9923a3401e51ff85de50dc1f18281076101f6035807d23fe17749ad509b8c6a426a8ffc07d0bba206c42188451112426a867c7fd30b1404e36d84f4995b18d44b7407da02601f49138635117702244b7430b85f2003436d881880fb01ac03e86d10ed2074ec72946880fb404c18590cf00d61a0c34288bb0e76489c6568f850d0a1a0c03580891036074c17b80fb007a017cc0087ff086601f4440912f23fd074e035873b03a61954044881b171210cca4b800d111220dc36d880305561f4cac5946905260ed458e8855144a272c558922d15e9433e40d884310ee24ec17b82ef29c922ee40d8771108221cc01e81f128361d2c36d98148617404c00e90cf061601ac39d9227117632b68548a1929a122ee035873b011251a4914888923a622243e980271036074c65694d1117532b678f88870ffa32b401e522980d63c7c40d9209a0ca478675c803c861701ac78f92270112206c3b888411112534c0f791d30c6e0c2a8e9c00905ee03ecc25913d814244a62ef805e8617003436d830b086a32b607c8caca19f01ac8f490cf2152286488c50cf8bca018431a80891f45323e16e83cb191d404e044881b0c022cd431a85e500c23e8e4b68b1c9edb20049624f4b84ce56c272bd3bf1615373e89e98c698ef179450f80790dbe00325fdc351146d0c4e16f8a9a80d70c4c444806b163925b655888f195060c061e58986852f0f2c5a982dd067a31da0b4c4992a9901ae14b8313111e01ac18085fd0eea1334a128f6d0d06567c07d8629276e05a2180c81b052e01ac9c383131112113c5858313111e01ac1808a8301122ac440d8bfb1c120b7419e8af5158a400c5898a4d02be025c4b6840f0822395c3dc87bb11e225444ab8c2f12223c248678f9891e3025c16e934303ce3d2c47889af249201946e74f4b985e27f47848d4d1a49373e04b8dce9caf025c19e82dd02be25b420883cb16a6474c510806512a6327c6e7c4dd1b9d382630098e29b9f025c89d8ba326852fee0358301150602245fd8ab09aaf01847a54c8f98ee2d4a5fdc3cb158a400c5898a690d8e508445b89dc8603206c14b9387062622241778b3510321b545fd959f0142323a035c089156201ac14b83131112223c40d8d570bfa562c1808b35300e2c2cc028b01150629a41e5978886035fbc3e985fd1b9e539425f8397108a0cecac594e5094e54b45858a4d15ea2c04541800d02be025c1e582dd030225b45a991d3081e1044510806512a6327c180914b2686172489d8ba29b9f280c7ae952d161629345808b1314d2025c0f28759298e25444ee8335066e542c39682e908220b9c8a5406b811201ac55842c78d061fe42a697590c521b7caf1406b8626222440d806b058e0c4c44482971036355e856844f889e47e401e89cd8d061fe42a697592a3218a2400c11f02f9113e01c98b888031afc16e94210362404a163cb350c02562c54183cb16162c04589833d05ba4f0c4008dcf23a501ae14b83131112223c40d82c700d610048fc8a4d15ea2a0c0af8347012e0b744b68405089d10067b3946880d72c2c18988892b161004a218a8307960b74a968a4d158a2c0458993c32fb220046a391d3096628840359129120234940d58d4c88030c4c44782c7052e0bbc1b68a4d15ea2b148018b011626025c9e18d57135e27742f885f309ba44ecc198c70858f2c2c5268ac5160229a435f8da4852f02245588a9b1c12395c007881b0c0221141bb8313111e02244448b3515062c7457a8c271f460cec9ec861307962c2c20096af14d238e43c389cd12a2254c1638945127225c418182970609322e3699424852f0f2ca6f9677191605740c28043052d3e8e2fe8e57001e0c4c4478089103613347b694250c66179401c98570da6567caba968f110d395e1898889111e022440d86830d0a21cc7048b1d15622cd43008e57300e309c3ba8f6c9caf478472b8a9b0c4219547d151f180f217927d1cb3527b202942e88b0b20062a0c58086bf237e628c2e591f10f6200f47d19468a3e30cf41dd937123a6135c51081072ded478659a8a830796478259ac08506de5cac300836f166a0e5c42251e18c0210041bb98e3108a1f4c1cb8b350bca2a0c0308986a2d328846178c9f26c63e62835c3bb143a25427b6c5fd099a509431992f50b76148a704c0890626223c703c88912dd352654f84071b9925be58e896f1561280e2fe8c5292df293457a8a9b0d6735249a643138d66206c1898eb923f2335440d8e0906251ace40d8a0320f60c4c04486351c0e1acc7f0887f001e10143fd883f108210dc2fc833b028e18a4a348dcd0f2e1e8c55883fd12de0afc14981a528fe4f645108a27128e22fc914843892df33dcb05896e99ef47c421c46b390360c4c341868519ee206c501907b062621f43598e578da6287a359c81b1406))) (q (q (ReplayFast.packedGroup 6 0x18d440f81690da2206412e80c500fa01ac67b89e90c5218dca34805d1c8e639401c84c72b722cf49b4874c93d31b447498e7f0e1e5ba45b841698c5605a217cd4b7105105a612e80c500fa207c03594690c6618d44f490d502d25534adb92d90c521d3400581d71106505c40c984704ce228c58d94410fa60be45e28d4293d301ac31a807d0c6651a4062881f1a921f7c3fe87ff163600f4ac589e908622db467797ae96db1f4c1698bb12b02002c1338b6d1a852ec631498471a860d94b9149e980d62c6c4518883028e18a42978c63163a282c2318829144661044f48bb11601352631a946904ba031403e8d489c8b207c44390cf1c8a1b6c9054e45903e221c21b90cf056e13d43a54d49903e221c43f806b0fa633dc451843108c2119c2358439007a352472293cb001a1b747494e45800e28647a54d499c8a3a4c40b96811a9139169e58d071a932c6c6a1cb1d28fe288462b88251a8620a259ed119167a00326a1ce450ec259aa17cc2d308fa083c149425d818a01f440f806b0ea6350c368876d1032390c31b86350c5635243fe946910323e8c3d88715308a070c12e805d05f13e8e58d8e9f8c6a5eba6a4c06b19ee207c4438d4926d200f472397e729e53a366a58ab49c871c1c1cb4d49903e00e40a393d70c52002c36d849f239d350e03586352c3533de40f87ff282e31fe43f842f1145318eac58c2f13ce2c74ad28e9f176260924add26f072d0316035868312b6031431a961919de2e245ebc81f0ffe07c43a488bba0261d2a062c81f0d061a1474286d1018a131c45d4bbb9d362aa24adc06b0ea618d403e96190da21db440f86830d0a3a1440c895b001a0bcc5a6cb1b2ba655424add619098e2c6cb0c983b1639086e440821b114501f603e86d90fe647e45c497592b1e540249ac07f23fd10e636d8b4d00790c362199835001901f6186881f00d601f478f84390da24e1c3b6881905ee51a431986350c56371c3fe800d10320bbc9c3806b098e00f475c843501f2228c2868c07050a1c5221cc30d213618ac186806b0f0a01f440f84390c6a371c3fe8dff27ae03e4742800c887301f478f881f00d6002400586db169a24d401e85431d7210d407c8d0f28d218d417788a329220b4c21c46fb87ba0b3c23e4393a8d218cc31a862304a2301c451430d903e0e4c400830d0df5200636884c7270e5d1a37dcf1f2a9a43540dd8934861b0e4c40f86830d0a56e489886d1061906ee40f86db03750e4e315839288b31b4438798e528b90e4e31a806b00fa3c7c40f8dc70ffa0e4c21684592e4e2d5a22cc07d072610b403e806b103e371c3fe8dff1e3e51a431983dd007a03e460393d70c5244bc13f849f288210e61fe861129c90ff60b58e42872701ac40f8dc70ffa3c7c45191e0858f531c505419d962a2c0c3d98b20818b1a14341881f0da263943899131308a073c5c48bbb011307c4a78407d80fa10b4a3486330c46301c1288b8880fb01ac31a881f0d061a1433d88a31d1901ae40d807d0bfa01ac3b7883f1112223c04482c7018a1b643f98b830e8e1d2427784f1033a003402b805b0bca143c50f950118d205041fe40c5858e01ac044881b0df6433c37d807d00d617f4a76881b0ede20fc444958b058e223c5078089018a12fc2f193d706160e4c07b803d10021ffca0b8c690e96143c1fec0d112dd0e4e2fe876f141e53b4ac580c50bc651a425f93d701b60c2c73f87d306763e8c9e586dd2a6a06840cb819d027a0b6c178874d07fa136c287829301a20afc21c8a8b15522ad45558aaf147a29ccc29963d0e062f5c360806514364f4464f895b22760e4a21ccaf51a9251fc51388bf087233dc1e5845902be5a9451d46fb80fa01ac2fe94ed10361dbc41f88892b160b1c4478a0f01121a0c3428873018a12fc37d800d0dba54d40ce87488df717f43b78a0f29da562c06285e30c4620042fe84a729da562c3b78a0f0676318c35e881700be02447c28a07300e2c74a3f8a2113a6254c55893d90666101c63f93cf0df5318e01e881922621d24712805b0a1e07c49358378818b0cec2fe85e50c6601842dd852d253e031463142c7903601f42fe806b0ede20fc4478a0f0e760b1c6a18f1f241200e43fe84f128de339c7b181f5102e0034c03821901f6028429485e300bd48266ff8fa3abd618cc00685bb09de148a6a1c06b0e76206c03e85fd0ede20fc341868510ee00f4c1a8b44861731842a993d700524f1a03ec06b011201f4163830b12db1fcc36c881b2a02433c43d84f524aa1d1c8e682b72b5d0c2e03e806b05db1fcc36c8a1e858f01ac5c1881b215a47e417b82c7001a2e24c4e407d80d6022440d807d0da21da440c830b03a6131c45d90cf27ae56e477f805d0e9a00dc176936891771a0c3428efe8617206c03586d110321da439d82f7001a131c0e9407d91760c2c03e806b1036426c0b4954d0012002c36d881928820db417c48bb86164354035881b213622ec78f954d0db606ec49a48bb861601ac40d86830d0a56e4186c6330c6a4b643e9839722610c2e186807d00d6022440d896d0c6a17943e9946911762cd41bb807907fa0c2ca9a81a1032e0a4c16c803b006e3a1245dc635061a18ac45d4cad83e21d2a4b6c30d0c5602243008cac861b022440d830d241218d42f2806112da2cd47d1496d8c560c3490485e500c2) (ReplayFast.packedGroup 6 0xe4c26686850d060c34288851524b200f421782cf2ba620944148753067611f494b98a08a2b0c3431a807d072613342ff85e500f2567ca1287532cb11446186806b0c6a1884311946900fa0e4c26685150a222cac17c8b611416284c0308c2f11ea51fcc154b619f0a0be402f8a0b102e30bcc72947f0ef21dac6be4511899a5394266959f31ca1d4c3bc876b0a2255247ca8a0b001a30bc5b08d7c8a2b0c3431a807d072613342ff85e500f2567ca1287530ef2574caa4430d8c4618cca34807d07261334186842d180e24ec1408285102e1c52186d46900fa0e4c26686850d06145401e843304a23204a72862128d201f426684332b3e0c34c7285111f2914561c986850d0600f403e84cd0bfe179403c86210d0a01ac219959f061a50947ca87790a2a37447b65363961e29b454f86c71a054d7e368936aa69b636458e4d05903e1dac4f44c1b8ed633cca0981930ed61b44a09948f03e23fa21c9c06b16361a14341803d00d60e4c3ff8bc2861b188ca3497a906192f0e31a8cd687271a14341803d266e18d4311863307263414179807f00be3e145e1833b2c2e306a682c635266e01acac587d328d201f49a684bf0bc60e5c00682f10382341418e8b29067657e29a6c635266e01acac5862100fa4d3459497aea69b207c98ad119262a4ceea618818a66f18d4ac58b1d26fe2a0a682c81f22323412967c81f259d4c5688c928c8727188c319806b08660e4c8b28880a5cf158434952cf8ee607c45a286dd0e914a7658b86c116094a3627784a4a4531af49b5952ca2772c745418343183630bcb8295a4a0571dfc94e4fa3a2324daa2d6c47308f24b12281c42f0ff6221203ec07d00d62c6a03ec62b00f9075e136803b0a9a075c00687ab1f1201fc92f9672889f073481b41578862228a03ec07d02ae111e7938b0a82af48a40ab902b089e01f400791cf1f462b143c384470da6140c25398450e25140e37288251422262c5058c2f15ea2a6c80190e30a0616b4427884b078649ea223c8251422262c5048c9b13c2282c57a8a9b20062c0463886bf05ca60c40f281e712c2111c89d8d4d245549ae36998e4a453113c31a807d16162c747939656a41335344b04e9faba620a2227c15728d218d474f842d07ba3b1c2274e9f8c6a3a7c03588a302ae18d490487f9317d48260ab902b0c6a01ac6e38885102610d4bac803c9d3f40ac0ab807d00d61fec904842f110e204ca34968d0f921ec45948e9ea41301ac0ab87fb205647e403e863511462c2c43f8885102655ec3d891cf1e4e61728e7c635163940ae035902b1635439e36498a2a0df22341c4502b8d0a1a0c01e8fa31e4e055c31a8b1d0ff620945058c2f28d2188442582530f621eaa7d1c07d16153d2e4078390967b1d5c17286c709c60f044298a2113a6327c6da89011bb21cb42e485cb0fc62e9c8738b3c9e4f1d6c5624df39562352c5264c3188222e8a0abc62b00d6055c58d4b3d8eae4bb4ade81ab0fca1f8c5a54aff85a63c9a0abcaff0c6630c431a815700fa2cf4007806b28d22f1458e8df31096288462b882510525eec594833b2a1e419c042801c9be71ec4ac581cd2bc2567c3884c3182ae18d46914aff8c6a055c5d88b1c82af01ac31a863328d201f40ab842d07ba2bfca2582ef2c3a0eac2f182812dde1e0cbdd88250e2e282c508952d13c2644c6188b1c95ff01ac03e8b3d28d2055c31a842d2f7a2bfa28ccb290a312bfe66b8b1d15062bfcacf98e5098e00340e1936495ff0d0c4148a13139628245ae8a0b05ba09a43a98aff30260cc45898c2f109e2c2c5628af513fa07a404d85e725152bfe1a188291422284c4e589e1141630bc589884f10960f4c5858ac515ea1ee46ec906f3045055e31994690c6e01ac7a585dd0bc6055c17792ab2c3a47fca1b831b086a05140e3817d003e5a5a0abc63500fa174457f8405086610d40ab4aff80fa18d4558806b11463d2ca348b3d2f7a221444187df10262cac4148a0b15fe30bc72184c7163a2a0c0068b53038637ca699c9f70fe12bfe50889e1141630bc7d18d332cd22b0cade8afe9f472c3c5648b171f4637627a5c06b28d218d43198b3d00fa17444518ab1239e1014219843502ae0bbc9558cd7165a40ac95a88131e9540ae9de98e5262a1d4c3d895f89e972064acf8cd79652335a0abcab116563d2c4148a0b141228544a28b5d117e2bd458e8a8316160f2ca6f82dd1a6a00f40f483051e82042c0ab80410af640aa8e7cb3d00fa221444197bd102620548e792ab0756094412a96b71009473e5958829141630bc28b8b1ca137007c06750138dae070c3884fa38eaa1d6c55f4f4b905228245ae9275150535261da95a49a8702141904bab975651aa618d4c7186134ce6998b0898632c2456196c114cd2dc6ac883aa967b01ac03e868309f22cf4a3486330c6a18847ca8b1b16e22c746a18813102a348c61885e317622f14c764c31b1ca1d4c3c18825186261e26a1cb1b1a862ec40cf8bc5039a3a426a1cb1b1a472ac4b818b3097632a0ca3f8a2118ae348a5b8c62328d21a0c5b895912f512dc603e868309f22cf43108f950d0a0c3401e4b6d86d6516a59ec07d00d62ca4ad3425daa5a209450589d12c45031607b93d680fb18ac03e80c502d31fcc40f887f2a021b6403594690c6a5bfc67b985f11450316176807d8c56)) (q (ReplayFast.packedGroup 6 0x32343ee49cd85220a3c6e947038c6a01ac02f807d099a0bb40b481d304ba1c0a0abc15710fd07b6035805f094e01f4266863505da05a40e98b1b16521fec1298813161627343d881ed16012736b4694688c431d8c53442ed80be129c03e84cd03a61a0c342803d00d60bb45948b1b16162c040f687b128d21884b4c437d939a086a0b4c16903a507b65d5882480bf074c03e806b00be51a4319863502d207b4892837d00120bcc03f8a19001e49ac5948bbd169e2dc43fc81d696e316ec27d902a969f01fc17981c72c66374c1da8b4f104a2bdc54e8b21149e2acc8de884e969f282c5048c2f16ba213cc048e8d153d28668fc89cd27f10df603e81ed224a074c02f81690c6651a40358a19001e086c93585bb169e1f7c1be85230bbe2dc21becb2909b62c6c1be882496e349ac5008527205600340e386e105e2095c18e821903452d865828c73161d2d3ea3486372f9e003427d86e105e2070412b852316e634aa50cc63503a609768fc825c83db074c02f816928d207b4007926b03a6017c0f6806b02d218d4381cb292bb50df650889e130ea2c2a0f6c1d300be07b431a825d939a62fa10dc0390a9a4f2a0f6c1d302d218d4319946900fa01ac01d803723f21fec2dd800f30a2086c0f6800904a6204c40a89f3014213ec31291290a45094e63f888683db074c01d803723f2086c00782530ff601f40358e5f001a527c27d828f051640acbaa81ed085e0df411a421b801e01f42ff85e50a4601e472f84fa80bf074c341868504ba18cc31085bb0436017c01e807d224a074c310821b28d21a0c3fd9699143e4a5c14786d90dbe4bd46e98a18843751a431b86d330a2455c81b87fb178d017e5a7806b0c6a1a0c31985bb0c42188ca34825d0d0a074c03e925917121fec1299699143e1ec494b8813102e1b6436f86e125ea00348158f8500be2d840308523043610142178dcd2b5a1c0a5b0c7fb1c963b325a7c1d300fa17fc5c487fb143e1b8463b4a198d0a1a0c0e9807d00d640ac01e800d04a61b8417896928df71de4a53451594a2465451d4439961e29fc8ca8a96861b0d0c1a78a3884bb1a14341981b03a718ac03581d3163508ae75f847c83a701ac03e81d3099a0c341158515087218d42538b2904b910e6035807d099a132431a8cf7103e1f4c1cb85e3097e18dc2ee8439276e1894b3d8e7f0df6166444390cf28de570c2959431042207d221cc81f0c5210e407b9119267510e6314881f00fa4f2c01e8e47000e433ca37963303e9099e179831a83a71454115830d0c6a099c03e8439001e286440981d29433003c0cf9469039a639438b86d5252e3a4221cc81f1a0a1b440cf928d2c91099e133806b1785099e03586350fa608ac28a807d224a0c3440f8cf728d218cc21c87fd007a28641f6843111062d3c31286fb2c2e5a3c1338a0b013e20a40a88f9708f65f125a7c62901ee4c5250cc06b0c6a0c3467b822b0a2a10e43fe803d0fbe01f440f912511460be44418a0b028e318c2978628887301ac67b881f10fe221c451843108ce118421c8f61001a341c50c451580d62c6c28a807d0c6a1334115913a8a2b01ac58d830d00fa2d84a34822b126a003cc7286d70daa003440b863500d61454314859927ae4edc29180390bfe44f228ad8e50dae204c49a80550bca17fc75f851503921c5c94b828b169e3a7c19d8b2b090e21d423e4b4f90fe221c4518467085e07ec11a45159f5620a45058c2f28fe145249ac76b0da263922ccc599093e4f5a37dc00b0aa656042cc91cc8a2359540a3888686ff5bc441442d986e23cf2115c30d06fe08ac95a8d7d05de51a41f1851110aa3db401e422b80d62c6c1bf807d045612fc26494690bc647fca1b80fb2c5908ae1bf82ef00fa449431a87d328d218cc288822b0df603ec49a422b85de0f8c42a8255038200f41d58293255a50dc21682d90456177c116939c8df70dfc177946907c62154288863300d618d418686fb165201f4892803d169e003440984a1104a371c5058a130b2e23d481581c72fae5bbca1b833b00c260acc1094c7303d215621997f48df70bbc035881f26d61b7436d86351b8e1ff47a1437f80d62c6c1868b611afa01f4266946906fe179437d8f6d01f601e431493b70b32148c292877900351bee03e8b61099a0dfc2f28061061a51a46ff86fb0f622a0c1a182dd2b3e639438a8753034a305a37dc37f16c201f48e794690df62054a2885110ea61de4aa89591141630bc42a83b50756094401e46fb861a37fc5b0807d099a473ca349387001a1b54c7287530ef22d1caa8437f861a2d846be807d099a18d4a34863700d617fc8e98f6d0df60dfc3d88813102a31e438a877913da0a345b851d380fa17fc00391d29edb00ec03e84cd2b3e2d3cc7281c304aa0bd4a9446fb80fa17fc1868b61099a01ac31a91cf1afa51a431b8dff06fe204c9ab98e486ff371cb2a88052752567c0bd888331ca228c3bc837f0df535f603e8459899a1dac22c4b6180d64cdc58d4511886a03e4897425dab160972186c06b061a2c6a1c9c15f068e4922186c07d0726133432a94690c6618d41869125039a14445b0959f2bc2374c94b87170ea620945058c2f2dfa602457c8a0d15692d860e698e50e2a1d4c3bc876b0f6220945058c2f109614569b18b168a23188ca3482ef24b50c36a34863500fa) (q (ReplayFast.packedGroup 6 0x2ae55880fb00be195414a805723f224ac4128a09193602ac5ae8b0b2d5e13a4273834905ca385212ecaf109d2139ca1a40fb80be195402b91f904ba24aa055d55f15162a5c2f685ef0692026404d914b0d960b9ca3b407daeca20a202dcb1b00ae1b6440f805b105220943a987f72ec9016e02b805f23f219545048b5d19362ac454d89a909b649540ec96af069214fa02bc05f00ae016c04588910239016e58d805b00ae110c14a865500fa13f45a780fb15ea2c4c58e8b0b0d8e0df4594875d14d2188c4d789c7141640ec49886950d2620a4274812b015622d4853899f20a1188e2df8c05185e27f46bc884f00c20ed417f950f15050df62df8825141628445048a1318ae30144f08c9b13963abc6bc8beb2076029c34a40fb80ae017c02d9653165254b44128a0b30c610bc1be407d80b6017c32a8ad7158a2c2c3ad89ac80b72c6c5a7805b00ae4a143ff881f085e03ec3118829104a0cec5ad807d282607c47d5407d8ea6562c6b882d103e201f2311c057250a1ffc40f86850d06195402f8a0b141230bc64d893109b6188c47391310d7a1b44bcf862691cf4a143b5958b10964a7431340fb969e016c02f86830caa239c41488250ea62d6c5eb8faa80b72c6c02b842f0ffe207c342868300b620a4412833b0ea636bc5d58b45190203ec15882a916ae504c03e8faa97571d4c5eb8cef1f562dc6177935e80b72d3c02f8057250a1ffc40f842f0caa282464d893109b63e3c473805b168a35a43a5405b8caa282464d893109b6188c3b587d32b160e5c6b88f8f05de2d5c07d805a91cf284c4e58a091936282c6028af50d2f1c0c6c340a78256029c8534627a8f620946b08a088a1f2b6456a8ad11e5a2b6a07bce951261016e88c800d0ea2129415886270765015e07b805700be0324045865515ae55945898ab116022a6c360805b0a1e281c69f8a4c8a1f1dbc5898b010d821ffc32a8a8305be239c3ff86550c46136c73d405b958a12d417295d680af017c04587ff10361a1434187690da23f0434b920b0e92525c0f881f311123fa4adc850f0a1620645a284cb26b6016c02b837901a2047c32949cd8d8234fa4bdc5bf12a6327c480833112621af466548e7880e601473d881109b62564664874a8d2f017c04587ff10361a1434187690da227347e0920b2b72525c38798e51112589a15ec77117ad03de58d82bd0d2e03dc02f82950caa239c3a98ad716163c9c3ae8a6903962c2c2df8b331412326c2f789311afe026c04c8a4d22960dac00c81811fbd239e58982bd0dca1a5c07b82fb00be0a5432a8ad715ea55945588b0b104a1b1c5088a091426278464d89cb17d617bc4988d17218e139c4128a131396282464d8d7f013602645a488e712f601cc66192e709752d362e5880f069230c470a42bd96261a5c594805f104a282464d865515ae282c60285bf057a13f450989cb1422278461789d12a5a2bd45858b011cda2fac6a292e516391a5e58d80f70d2e2d345adcb4f0ea6207c34286830caa017c5898a9b16b62c044e68ac517ae1d9c5344b5b8ffe1d843608763158a29a431184db16b624c25a7c05f15ad2d3602f80f70d2e20945048c9b16ba282c3ff881f0caa2b5c5588a9b1262136cb57986106920b94667833094332eec54949cd8da21dac89884ef29fd1a5e3ff881f08660bbc44088a3188a03ec7d140f7963603dc5898ab115062c2c6708a0b05ba1b1c02f956512c1059e4128a0919362d7450889e1141630144e8952d052a2b5cab28b1315622a0c5808b0b2e2238dc5f5874f1a4a47bc46a40f796361a5c3ff881f02ce017c34286830caa27343b594130da207640f881f322624f64595837b01ee2d145048b5d1936306c40c850f0a16015c02d833101aa5744203976e939b2a0cab28b1315622c0454d8ce10d825ffc504469782ce273434b8b1a939b207c34286830ed636bc5a282f726bd1a5e21987ff103e059c02f86850d06195434b8753150636bc5a28c8105621d2c26d8ab113523654670469780be059c27e82950caa20945058a09142627446028c9b13962b5c57a956516262ac45418b01135238dcc4c874f0d2d188e3b98cac82cf017c31189cd1256111c0b349cd8c46017c34286830caa207c3ff89cd0da228644518881056e482ca788753169928663688683103e1a14742805f0c7618e48ac881914321b445eb8bcb1fd1286602f86850c161db400f837b258a5c224e6cb1b139a1d4c5eb8cee939b209426a8a091426326c4e58af50e072b1474a89a88c47195402f86230ffe1c0a311c65500be188c40f870395062b5c58d8ab105ba2cc45058a090b7e326c58589fd2ed1188e219888111460df65be862317590bb66bc8ace857b20945048c9b2a6109764128a09193626a20f6c0370076207ca8086d92415030624180c108fd075ea3e882683a716643144169803208da07bcfb1105101f611a8edf057901ae1a9937c80bf18ac0e9807d00d6017c26684c90e060bb40b48b2906fa0bcc31a825d001e27340f681d7007203dca348d630bba373c5a7801a83af00f43fc81d728d127364e687dc86fb01f402f82ed02d21c0c26484bf03a60df431a8a1916e262f400694690dc20bc412b81c12a5e5bbc9ba896e96e3017c38182ed1432074c1be803c9433074c03e84bf099218d41be84cd006e1fec006949f05e2) (ReplayFast.packedGroup 6 0x2c045348a831656209481286c1096e07dc81980711416349480b88a68d6f0ffca2044d7903e015c44387fd1106005415e93870da200f407c86ff0c522df424d885710b61c5414083ae857b017c15e846396360c2e580876115890af682684d483db2b3c5a88aee802b015c01b805f002a022c3ff80c91036505c15b856100760af40f6916b24a90af601d805f002a022c3ff8057282e0adc40d8037019215841be8e712b1610bc18593d701b60af43b7920b0e961af426d846315ae1adc26b8b1c8d6f2ad417293d288c7557c54f93d108c64f645108a07193e34e451d42bd806e00ec3ff9417103621fc738842f057a391400f88390d6e25ba1ffc3ff276e0e34a038522969b2a4c2038aa8858f2ca458082c71049005600a8b1a8c472c8458a86c70b7e2c0c0ce8e6d27a6288417482e7193e266413588d922964e4a129c01920cd060e6178c3f271e2aba073c0490305005602f8057002a039c3118ad7169a003c5858b5b0ff61b4c1298815163a2a6c8dd8cd11506282c41288290eba0ceca2d8a6896b7017c02b801501ce188c0078b4d15ae2c2c2df803700762d6c7ec82af163a2a6c58989ad0d8e209441497f70eba0cec5418bfd14d12d6e58582531026205458e8cd114162094414875d06760d0c534945b1505239e4738aac969b039c311805f0c4f2ca4c334623969e00548fc80e719ae189c585875d163a2c4c5348b4d1562188c7608a0b06fd2d3602b801501ce47e421997bd19ae189cacf8b0b0eba29a458e87530886347c4518a83110a0bbc89582b5252e0eaa313c01501ce47e45a78627162620945058c2f161630142df8383163a27f44278d791096467c17f87b928f1189e00a80570866110c4518883110a205415a96068a1f0cb4396426b8cc646d2073c01500ae33da028cadb151e2a941dd834916620b942878a0b0db2427200ac051002a594c5584015802a017c073892b00a22ca44128ab11536540c4d640e780ae01445588433111a0f84441881504d50146221801500be014449580e70c4e2d1654d8b33135b2c4c58586c700be4a1a313c6d30c4d039e5a7801500be014449585bf052a21843098b29104a28245ae8c9b04ba2c2c54d834905ca3a644bd80e70bd925ee32f8407286a000c0114497980a16fc54a86bf1c6e0d24a02921305ce49f48a584af092d200e00c836b047509762df88251412326c5ae8a1113c22bc45498aef04ba1afc2f6844b17d64c2a0b3cb292e0d014658d8433002a015c0b38803056a3204acf805101d32c2c793875d041629a2028c1670866015c40182b51902567c95b87df169e47e41c18015052a184c4128a0b1422285460289e112f62c2c4798af516262a0c331865f0d8e55ac6ec9711119e1ca456288ff0bd6082c0748051201629a24bdc015169e16fc4128a0919362d7450889e102ce10cc02b8803056a4adc3ef91f9052a17bc2f68b0b12f6039cab5497b950247bc76796a6900714142198887102a216c1354167886647e4221801500be2ca440182b5256e059a401d1f90866110c02b805f110e205413583e702cd1a161a4882d142228244f08b5d11e650d2341c885110e204c73e438da76e53ba135c85516f9082e3bc97a481cf139c2748b4d174e17ba00ad2851562207c3ff8057282e0adc01b8f1f0ac22d3c57a86831636197c3318405052a184c00a803f0047197c33185bf069220a45058a09142a301449c8b5d117e468446788d511fe039c54d82e51f4a060c6a580231a49060e1dc845304d60e32011c8cf11d620a45058945180a008c81284ad00e6060c69440158076207c3ff82b706fa101438c8295006e446400687512416060474284db0ea613f4967844b104a285445f8a0916ba28444938a0b180a16fc1a48099012e468401a8b4911b2248446380150d0a3e940f5820b09591a1654a8a571c6e082c455456180121b6c2b087508d072d3c02b9417056e1ffc78f881f00be00ec341800906fa2c6c3ff881f069220a45058a09193624c426d92552c3e618a341c5bf282e0adc3ff881f006e00ec88c87512416136c3a985ed1222284c7df4561893e4f2a1bec6d1293102ae3b486d12261015e02b8b8880b716fc1a48d9d1a3e2cc48128a0b1412284c62b8c05185e326c4e58eaf1b0e213c83f869300e615841e68fc480af0df402f865500ae47e402d808b0156303c4488b4f15362ac402f808b10360b3c3fd8a692d5e30fc172834512f628821bec05700b6017c04580ab181e222458e42cf8db21dc43fb40ab80be022c36c881b0ff61a1434182b70566482c92a87af0ede4f7202dcb4f00ae47e402f80ab1256016ca81842f0ff6195457a8443052a2c74053882510521d4c594833b06860d3c3698a832552334478c9635135e271c498903b0d261a5404d857f02a6429c23e8103059e00b2053ca0b1412284c62b8c051936272c7578d79126240ec34986950afe029a055cb1b00ae1b6440f87fb0156209441487530fee200c7d587af0a9e53fa055cb4f00ae1b6402d95030ff619545058a09185e326c49884db24aa0ac43d487b12be9016e02f805b0156195402b91f906fa24aa473d1e52f950df65858ad715ea2ac454d96af163a5c7c1a48fb48157015c02d8b4f06fa1b4c59480aa86fb015c02d837d1652189e3e2968d16f90df65a7805b015503ee3e295970f69))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a400788e701ce33445058b3281cf2be455a80e7153d07a602d802300ae207c3f988a310fd055e0ab805f015a189a073c3490b7e20a45058a09142a301449c8b5d193622fc0be826b05ca101c74c91a1066607a40f38b49013223ec07384ac86472b6c54786b71549055e011805b002a015c40f95010fe6055c01e425d833607d2011c05b00461fe402b80ad2a061534c2b86828047016c02b80ad00be008c3f9800f04ba594c36987c51fc61c3c59584a71052282c602952a84bb016ca81805b00461fcc594805f015a125c3ef878710c2184c558882504ba0c8c2df8a09193609ac1de43238b7e20945048c9b04d62d7450889e11426282c54b8a8b152a05f4479933106462e8c1749432892f017c4128a1113c21fcc3ef8a8f15a62b447c6872909d21a14a818aa4804702b402d801500ae125c5a78023001e198c3698dc08cc7016ca818ab10c26218402f80ad00b6540c594825d002a10dc093878715360ef61de8b0a84bb20945048b5d04ba2bc2011c05b169e015c24b80ad10f61014a818ab10db2207c1a4882914122d74011874903b249d47d2963f14e1008e1a488291412326c5ae86d9103e184c57a8a9b05ca3a6419981d901321d4426d84f512621dcc01181e114d1125e02d95031562184c430805f015a016c02b95032a02003c4438813002a00f40938ad71b822ca44128a0916ba2c2c12e878715360ef61a488251412326c0be8a0b16ba284c1918fa50d0a07a4393897b12610c8e203840f169223644ba849684bb2a4c5548b4d04ba0b941a481e9066102b602d8057077a02b440988790646153486b87ae815b02b402d805706461fe46e3432386460ef228cc01500790ef602d83bd1026205428c87f91e764a5c5c797808a3302b402b805b002a63ac01e43bd815a015c02d98eb002a3352056c0ad00b50c8e00a958e815b005402b80ad0ff2564401e98e901f2423c191800d10b639644e040ad802a015c1de80ad007a204c2a68e7d064502b602b8015077a221c43f803d0a9a18a442b97e880b72c6c331805700b6003c056805f0a311c7697c819303f5146656b8a9b0b7e2c74585816715ea2c4c36382e512562eac9e895d70f621c74b6a405b80be015c056805b0cc62b5c21697bd002a2c74216805f12560f6c1778b57075603cc28c92fd038a073413246638f6e2d3c02f80ad0cc62ec4ab28af516262a6c1728b890da22eac1a68b5b14d12eae172882928ee282c50486cd0d9e30bc5ae8c9b109e212c871826b07861ee40744b899626562c58086c127a52d6e3b68c0922565ba42bb86528cc71edc5a7805700b6207c05680151b8e1ff449583db05de198c01e492b96265bc44954b518e1e6394b13492b8b7e20a48128a0b185e2a0c42582dd206601c43dc87bb28ee233436690ea87b30d0c1ec47b7815a2c72074c8cd1a4a22b415e80992225016e58d805f015a03a402d471d894e072c38b466381f210d41d6405b95ae2bd45588b1316162c743638b330692016ca3b8a0b1422282432f866305d20b9c6028c2f13c22d74427931b10960f3425687b9119a07a420787e5041503a605680e91a451c6e54d86b786920eec68e40e9815a228c02b881f18da00548f040ad80be015c05680e92ca61adc0b3892a8d6f223421683e11106217c40a963716f91a6e140826481d303a458d450583960dac18c40e9962602b4074850489af2cac26b450596162cfc363805f1052618c50544d7a7b251da074cb3f00ae02b458586c7169e2bd44148a0b141230145ae8c9b0d361d743ad8ab1158a29a4594871b01d2141426b840510ea07a435b833689af0054585875b0eba1d4c4148a09193605f42df826b1416301450a88bf16ba28444f08945158a29a446c80e9080a468410581d903ce1c7c2f8832d012e293400c94d306d6135c541420b8e620cc4273927c81d32ca400a805704162014074471b8eb61d742df87df0e3a1c6c2f886b7812e1d4c5628a691652293400c80e9080a49d4541836b20cd03a65948887102603a234dc829142227849dd85bf1052282464d826b1422278436395c905d20b9c8a5850f8a1e17c226bd2011f8d05f6274817c8417082c4438d87094e1a6a105c81304150f6616e9476877b03e421a88870c724592056c057103e02b4446888318da5002056c0ad00be184c56b8b1b15362ac458996af2aca0b941a4882928ee282c5048a150d9a1b3c602893916ba22fc6a583332342026445688a711fa239402495cd00e6409215ec8d5114e0264926417d8cbe24c2056c81f002a017c26b8405086a0af428286d110ea523c1de97a106f605f456b8af515622a0c0568a4c82fb007c30592c50c7605f21dec76d01950af602f801509ae101421a82bd15ae13f41c188490d6e2bd458d8ab116262c04534958f06921b0499687630af6282c50a89d1180a22fc6a291a1077a1d8c9968a0b13a2351450989cb14122d743a7927503c25dda1dec3bd0f6e09c46b943bd877a0f6416284528d6f207c00a805700be1dcc01e81bb09e218841ff8c848c431b740f78e3c8b332c6c3108b0089af207c02b88870ffa37fc26b8599270e1dac36897a1041600342608e0a8b33135c40f8057110e1ff46ff888300be005467280f9223218a462293d70b32216c5be881909120ebc13482db047e1adc3a9877309aa2b5c58d8b132aca) (ReplayFast.packedGroup 6 0x19ec447805f011641942b08c3a858f27a4314405180a22c6a10dc347149d014602880150cf60b1c237803b0ff20cb410d887e88df01441638677002a19ec27a850306fa017c56b8b0b007a62f410e843102de2a6c409881505ca18b4a0f846f09ae5b4c54184ad06864afc580467780a21a0c33b871b156119de27a98ba89af0a2c148848288df005433d941f02de140c1be805f178a120c24082d3050e09fc145846f06ce54bc5b380533032054221bc1cd0e210df640f8e60858f014400a867b11260b1c01c803b0ff20cb410d843724310cb62a687f9002a19ec5db941f0c525f3caf142c7802a222c44980513176348a105c76d2255014658d8b13002a19ec163820b0d6e0144832800f0c5a017c5858a9b2aca1b1cc3082e512a226bc505832d06860d341a78a8314d229345e297d105a6507a196c01510562ca43ae8f2714d218c401682d303924be45268097066a1c7c2f842c784161adc028906516890146589820b065a014435b82c706f911ae51d937b14e10df602f80150cf6003c1be8815102611ac67a803c88d72a2c5528aad05ca16fc363947713fa135c19d97651416516c6ad8aaa86fb201443f432d858e0054028881f1562087401e42c784160b1c02f844306f90b1e341805f0d6e082c00a867b103e220c2028b3114162a6c617893930c20eec172872725fd082e589820b00a21a0c35b846b002a19ec558842d2332220c163862d283e5244b1b83ab050212b2105c0510d06017c35b846b002a1a1434888610c2600f42bd8ad71662282c5088a0913c22d7464d8c2f2aca2c2c4fe86c706920cb493e84e70cee47144e1809b065622d43f2820a865b4c6c42587b90f762332105c5bf24fa082c273832d238911ae342846a8d6f2c4c00a88930d6e2ac21b1ca5906c628f235bc6830d6e0d2400a805f15360eec44988291e5e282c49c8a9b30c65abc17287278f1e0e3a33bc9a9281619da35bc683169e005444985bf0c5a507c59f8849105240945058061185e212c4278ab12b160f2c8ea8a828d4f058c22b4685802a10d407c8eb90c5a4592235d0650079014658d8b1300be005433d80510d0611ac2b0800f16160df4217888515360abc15c89ad058e2094414875d068629a45ff8a8288d72c6c02880150cf610cc44282b5110620541d586a700a2005433d8433110a0ad444188150756017c2b08ad716263ebc235468389ea2c722b0c81f0ffe21fa27ac62f0029094636894fe80a32c6c028805f002a224c128837d96162c4c5998a0b0d8e618a128c05f002a224c445805115ae0944437867b06fa10ccbde959f2f422c4c235cb2b1052282c58585bf31de27f21becb29104a282c5048c2f2a5a16fc58e837d1a9224a21bec2db118109461be8433002a19ec443881504a20ac41d5846b252e12b64098b7e88d70054a0f828d10a90df61be8051165220945058c2f160210cc00a867b110e205412882b107560ed46a38b1284a310cc00a867b110e2054a0f885504a25cba1bec01511162c72028c05f002a222c4498037007619ec40f8f1f0ffe505c20282b70ac20df4ac5805115b22c5454e8b2115662c0c2df805785ca4bfc360916080a301442df958b163a015c076c2e51535015eae795a51e5e2884c20834912021b04555402382d6607200ac023095a206c02f808b0ed203b43f986d90e92005402b93691705015e02f8023011603b43f984ad1f82032402b950110f61a0c27a881b10fe224423598b712dd12b602f80230192022c076881b0fe611ac36c84ad0ede1d2480897ab031e1ea2256c05f0046206c02b808b01da1fcc43f8891019225b20ffc1ff24e903b602b80230d06005401e805f0046022c40d846b095a1da44f486d100ae18a4808962701da33fc01646839036017c064808b20ca224486746638ee235ea313c2e50d824f42256c46b0046017c0648ad715360b942564519989a460228ac49f09e912b65c48b1c88d7017c011808b111211ac3b486d120b218e494b914688d7015c01188891fc211ac0a38f9100be022c73887f30fbe31b440d80c9002a34b49eb862916fa18ecb4180090a5e0fdc8c0885f05b61ec4580956516261b04c4f8794892f1b04aeb446b80be008c0458057111231b428c4439868231ea1dec0f927ad0c8e177831a83d3129c2ed4157ae1655a2073c95f15e102b65a683328047008c58d405b980a2514b2585d48047015c02d80ad0046039c0ab87f9002a086c43f921908d6119c0f4800f080a153402f83230da65bfc79d87af0f62497c0c7942f046a4aa47d5882908721c4c5058a09094e30145ae8d8730790c8e02f805b015a008c073805702ae07a400a87f90436486443f8467163a15345948825141630bc5858b4f0b7e2a6c425986f1be24e7c53e86bd2749086e2a688132dfe1ebc10d800704c507a602b805b015a008c07381570a9a1fe401c805f002a207ca8086d91e6e419420296ff0f5e1ec42bc846708c211b492f818f285e61dc0168749282653c400381a12df6182c00f80a3224620a406b93d914122d745cb85151471055e3fc985711462212073c05f00b602b4011815701ce2c7402b801503d2003c56b8b0b15361b4c8dd83230eba2a0c7938a692256072c1b291570e264aa4b5c95ee864720946688a0a83d3617ca8040e780b6055c369805f004602b402b86130646)) (q (ReplayFast.packedGroup 6 0x282c5048c67180a326c6bc8acd0bd648f212dcad915d235e432b916c82cf06f4a70803c81831a2400a868c802f00641b8809d01aa01dc04280b708d20034675844b09de030400a80c316fa005c0e38fde8183027400c837101aa01dc04280b708d2003416c816b09da00f416884ef07e20304634846d0852392412d902902ce2c6a060c09d05b200641b880d500ee021405b8469001a05ac276803d05a2128427783f10182223444b882109aa15be188881889ab00641b8809d01aa01dc04280b708d2003467582d902d613b401e82d107e203044468fa709de128424f92f904661d4c0ec82b905621ebc71a444b80320dc404e80d500ee021405b8469001a0fc4675856f005a071cbf882d325f21dcc0fd82b1052600640fd803b0ae6372c97c87530ef61352220c5790c9902de1b8808102e23ca204ec0b7013a4d3c042816b0bca028c2ba8744813b0274220877b090a1d4c05b809106e2006422592c502a605dc311caf50c462ba432b8deb2441188e41286231411121600a8016889711043bd8753016e02441b8801902d63ca4040848509b6112a311cc9b12bd12160a580b9090a014c2b7c4bd0add12160a580b90ef212142b7c5710a4912160058cfa88d306f417883f12a3d110604e80b706e20064220803902d62f7c9a7846900164e8a234c0b706e211040b58f290102027400c803925823f7c0e385710059110604e80b701220dc400c856f1e520144242892b02ee05c46298441007a3e842d08593014614b40038fdf03f6071c11d802d08f611a4264888510e1110605b8485013a0dc400c82d125f208ec0de8440813b02dc1b880190ee626b404e803d09e212142b7c077014502763b9837100324fac05b809d029605ac0068f2909de020429585290ade02e65e28e0d005902de1b8801911ce1dcc9f580b70072188c4028bc4816f00641b888e70ee626b449480b700a202e43028609007a13c44e08bc513860c84106874d102e58ca4e1cbc501460bcc67496029383239c3b980190aea25ea4d6c1f105a208ea402c09d001a44644024623816e239c3b9805106e200649f580b90642188c01e809d0296003488c847d09de08343a6497b89e225c62d9852692db25c4b0a4929816e18140488371002a24a419083b507e225b24b8c4cb181124a63028929076a0fc400a809112db2c744278a21193e257e573922115e924a64738773016e01441b8801927d602e43118929041a257c23e4929a8de00f404e800d22324a22473c8e7125225b42168145189d25b61b886090bfe00644958b2930ce2c6a4afc43104ce028a494c8e7002a00641b8892b0c0a182404883b507e22ca47df8a0b141230bc64d884f15f2488457548e780320dc405b892b0bfe1814304809111ce0c841da83f1125124ae3bc8bde92532ca457a8b1b104a282c5048c2f1936213c9cb48e78122182430285ff039621c65948ad7163616fc4128a09193654dc2f7474585e658ca311c03b006e0b4411d8c6908f912161b880191e5214ac29481710ade11765e294f5005911060fd803b006e239a028c3710032407c028823b08ee3ba4220882100320dc480f8051047611d406782d1102a204ca2d9633063a06f422e84771dd24d3c2208485007a028c00488711f02487a242c09110260274006856709b62ca4225cb1b08962b5a220c371203e0064028823b08ea3ca430280cf269e0b4440a831d037a0f6c1da963319d2204ca2d881f163e110401e809d100a0032220c4f1071a1d2c3ef85a318c23e9c1ffcde3163901461b88815063a06f480f83db2c6633a4409945b0032083402893f51e5218141ff881f03e21d142b3800d10e6110444e848487ff0dc440a831d037a188a028c371102a0c740de901f02ee05ac22f84791dd201440fd803b0572208400a8689110901461b888152c660c740de817702d6407c23c892907de5a44674881328b63ba41f683db031e0ed440f81f10e821d1458f803d16e60ffc2d9958b0b4a195434380512cfa643a494c019017224a40f88745007a16cc295492983f600ecc6388e789f621e600480a28c470dc480f83ed07b6063c1f7881519d2204c9fa934f1e5218140fd829505722dcc66b8ad9161a188c57b487186e221cc80f88151026516c00c82d108ee11d401e8ee9269e16cc59488710a4d21ce04e816b1db9201627785668f6f1b443b5870e8f1f165c2d186ba8e4f01140878b648e3f1dd42fe94508cbf2bb42e3865e8e37021c1b7860121211ade2e08aec8d0b0fc444b885e8d07225433dc85f0c87190c8a4465f8d223e9c6fa44e583d6247449088a9006a172432f84e50bd919de5448d3714a6254c4b88f408a070f2c2098ca723b647d451344f59b0a135e4a991da88df21cc43a8150865b205400a87af03423e24a17803b006e5272163c6d322ae1c540e681c51d6650e2096c1d90e95017e096812b0665014658d8b1d00a218d4580805f0ec629a45808b130d82005458f8ad70caa55947ea8a9b07b22a0c1b28d4111bd017e58986c1002a2c7c32a882514122fdc4348c9b2aca17bc19588c080af1094c3540518caa005458f8b1b15620d246b74015865a017c028808b002a223c33d8561019262543178a291036456c02b8769058d015e02f801500a2022c19686832aca0324c4a862f1536562c5898ab100ae2c02196c051002a) (ReplayFast.packedGroup 6 0x10fc6274dcb85de0f9c6e54dd391122c7a6e7cd791599373600c93469b97525495b4dc79f42631a6e0c2ef07ce217c5f787cf0fa2046462681c51da536f654693af147d36be44483690d0a0fc479c8dbd1b5e26d430187809b7b0fc434283691112206ca5d87cf0e125bd26d7cdaf09023f8408f8f929b5f10c42179259090e0a2c16a4da58f72212a6bed2e70ba935ce1a681e515c935c664187eb0b161cba6b7d1cb22aa48d446c467b911619ea6b4c7c50da642d220cc34d14122d740f28fa50832106c1728c9b17c259d468141df94122d740f2834d142227843ae872b101a0cd419881370d921cbc0ef8c9b124e385c04b80992296229c87b90be9ac71db4368874c90e721cc3114d619196219c43284230cca23526a4d01b1a8f429c34a4d459c0a2822606c5c1181935060e596a09a5b20ac695c6c7235d348e16e8343168534563bb87c50d121a2a683ce750e5d3416917866b1cb933fe04b91eb20a908266d2880b041113d616e84f499ef17046d9932899eb079419f82dd012e46cc675cda7268527fe38f89fe99af1f7c3a54cd5804e09647894ccf90261f24a074ccb8b921b344b04cc9a0023abc83e4c75913e45da34ccaa314ea28fc34c801511122aec564914118ea329a34ccacb14ea2a8c2e88691147e1a640468abb0b82196c9d94cad8d0a3ad42204c8da0ae2192640c81d0da23f0463fd43f0e9931de40a881306ca516a639c575063e31342f1864c98cf28ac0bb8cf900725902631c6bb18c3047c0bc4c3b80c20214618c5d715b91e5629a87e30f29306e44d86031a2116ce94b81250dbe16ca4f7d297024a1b7c38a85b38aea126c98e802c8b5b131c94b871485ff0d94beb4003985e30142e0884f1096175413d810f0aca3494459802511d625f44f78c1b000601cc17f85ad0b662582001c003008a4c4260dcc050b8217542b2895d096a12a43e085ad00e6011402189610f1a625a2d6cc050baa159483485ad114d305e0018043312e40f42c3c5870a712ffe0a680d6946328c46494bfd8aea19425efc0270ca12f5e1da8de2979b380c523424984920e3a5e5c0c91f4d2f0e5288ab5164a54ec5e18ca4978f19846558bc3945e254c64f8bbb9dda36125d8c66118de2f9c4984bab98ea30fa5c7c66b12612e26b72801516292d6e56e8ed7159a48bc5f38866969f28b4b794b45a26658acb234b339efe2c92595c413154d2c562df8eba961b58ac7d24ad9a606219a527d12f27620eb2514ca21137a3dcc2e386190c2e212c427855f021251e24e1cca5082636f451749c18d2a2bd24d6d801087d25c653d8971155125eea2c98f892e3104c69a496d85ea44d2495d681005924a630091f091cf180406c80d5023e45c2439c7cd1d4d21c62fc8eda900b064c7fc47458c0244da162c26b013222b446c840f03c20b1491c871da34e2332344c8950c47217c1f48ea68b6745f436687c08b5b447c17087c10aa71b3c4b044eda2a211d694b94b488db20743b8884088bf216c8a9444b8c1218045628e8715ad0e36749855284cf0534060425b979a55720eac23b04720b4c0ea416789de1304293409d805a1f3c75b4051802e17fc225825b08da00b404e816700320dc43b989ad0c0a13b4179807710e600f44b68edd00a216cc278897b071a15dc23a823b04ce0ed41ed845f08f2063c2d687ab0b4a19544408b1d163e56942f5ccb12d3916b613383db076a00640b3877306e226b4276807710e600f44b6844b0fbe1ff43fa8b1f163a5694295d6e71435099e1b884ed00ee099a23ac475063513b612d846d005a059c1b880190ee64fac29584ed09de0032295c4bd001913b60b3837100321dcc9f5800d002e00640b387730bfe1814604838d09ab1b6c946444b84b611b4016816706e200643b993eb135a15c42258077001a13bc25e852688db059c3b9846c8943205c252447b911a10c4240444b87e202741b8801919d23b74c3682f302d6112a0b3c01906e2059c030892b002e18245948605013a3b740a9847b002a2c6c57a88251426272ca9b869488f700641b8816700c224ac00b86091652181404e8edd02a62bd458d88251426272c23d449d999a2baa23dc6950cae2b9a225c44b001911a635f8d72889712f401e84ed12e10b6657a882514122fdc54d8cc7163d096e04e8371010205c476e416786e2006449580170bfe18245948ad7163620942df8d14816f0dc400c871d0475005e04e83710032035467582d900c202140a9844b002e059c05b80c3090a631a0b3c44b013a0b640b5801906e21dcc4d6803c816f631c3bc877b04b5005e04e801906e2035403b82d902d6112c0b3801702a6021403080b719d60034277847b093a1dec234449d813a0b6400c837101aa01dc67580b7010a005c225816b02ce0034277847b09b6054c0308bdf04b63bec7d38c9d15ad11ee061848527724b02225c47b00320dc404e80d5010a02dc675844b0186121424e82d3005a16cc2ba852c893b11ec04e801919d60dc406a80850186121403b80b704764be40c9800d0396071c276849d0ace00b223dc0b700321dcc278852b0b6600b4236c1c705a64be2225c03b013a0b640b583710032112c3bd8ee90b5a11ecaa098d08897027416c815300320dc406a808500c233ac2348bdf04b72bd4594825b0896188a234c7530c462bd412d844b904a))) (q (q (ReplayFast.packedGroup 6 0x134c59d800c900f1c4438781cd18851a7667d869d0a491f7679a803c8e87294cc878a508e6f1db466d456f8db21fcc0c7925485a31b642b6941d1f2108ce11986d9017e08e479f857924223e3a11ac65b159d08ce94b81f0842f202c66141f186ca24ac03b81f1001a0bc4a5141f1817e096c8ab81f1051e43b20f8c217017e096c8ab836503e21cdc3a1823505a643b20f8c36518d2085c49586d903e21d2418c849f09e6002c36c80bf06ca0bbc3d789f31f12201c11982d12f6907c610b849f001607c49b682ef1f11085e49580770472014405f825b22ae34c436c8365042e1fd43ee8c690ea207bc006854b09420c6210bc92b00ee08e402880bf04b6455c69886d906ca1ec42b787dd18d21d1c3a887530ee207c40f7800d042e00f4500840508622c6c188882498d3205418c47dd851e06f43ee800d0ada12922b7c92b00ee08e402880bf04b6455c69886d906ca1e5c2b78815094a519c18c456f8db20d942b78319094258fa2b7c6d90add2a7621583aa92570d9405f825b22ae3dfa109c74704261d42403d42f056610ac01e425b8052009c1f780812a1e1f7205fc36507e2096c05f87cb16b21f340b88d2f01025424190986d05de0bcc0068857090e120416882230442461c6c040bf90ae02fa10bc1f1042e0ff401e40bf84b608e405f83f1002a15e440381232a1e3ad2403c02d0c9a0b4cbe840bf84b60fc41b288070eda3ad449582ef0af2117401682d3090e11fc05f816b1cca31a4bf8492b900e1db41b283f1295a0c62403c25b100e0a3c0e594aa900f0fc41b28321010215e401682d3047a02fc243425b87e20d947d1825a88f71d2471e880684b724ac11c885707e20d947d294490642543c18d901f30da205c177800d0af24994753845d023e121c2408eb505a2088c10684051b021d3423d84db1f4e2c6c12d8a9c9f4b08e49084fa385e633a418c807b28453e863608b129f3760444144f8d9412326cab74ea1adbe2c7a6e9c865163d360636c803d1d42457266dc6d128b52a765298d8115b924ae40e87710e7908e611c85790e711cf644b8c2886170c2c412473986ca3e6c5e2892a84731ce411c881505e60bc440b800d06ca1cf46048eb50af21f5c22e828f010a1f5c169823d046a00740f884ef251a1d1c7498807002a155239ec365098e15dc75a87d708ba0a3c0428cda8e730d943b9876d0e7a15dc39c8a9d1d6a117404292b2953b374c7c647398ee61db42bb84d30fa64ae474b8f8d0e72021400e97f08e7b15e454e42338eda1f4c1b2873d0e6e08cc168927e953b1db43b982f305de0bc41b28bc5153a1f4c75a87d7001a11741698085003a5fc439e873909423e847d192650aa93e8e01c8e6508fa11fc44c817a9f43205440b8015111a15547c3887e953b2f143b887730ea60bcc17782f1102a0d943d88f8d010e02145ac802d003a0b4cbf881f10e7a003450084a10a9600f4328816f043a11f42028311104a2c845748a9d1646212c33598a88623282c5048c2f17ee212ca3642399f1a0c441788815010e2d64042807f0db20d940068cdb047200b4169823d003a13bc9468f918f2e1d1a66dc577097e00b400e8cda8473205436c87f7005615b493f84a5251a1d0c00e82389f1b3e342bc8f8f86ca5124b0a87dc9f1b0d947c0d4491d513dfea2490ec9edb212c5924d2f805245246974f61a0d62c327a1c3b509c1098e01b82631e7b5244215848297232e242dc8b91125d3cee3358aea9e6f2a5c5568d4b149137765738a83149a2bd458e865702be3772798c89302393cb613f82d493b72c2c4ed8a689e53196c7828f279d3e4a2a2f3cbf716ba3dcc2f38fe69e470b9c17488ad1e3314dc30b4eed812e2e5c76ecda7245d2f9e9118be7245d2e967298ba51ae500060d5800124960c0c08790809da72adc00a8aa6831f063c3d74ecd86d600643bc81cb16da4aa48338cf305e657ba75fc76110491e363c686169d77005475d87a90f4e50bc015941c9d7700543e387c9283a50bc3d74eb98cd63c8a75bc81510853a7e43282a510d13a663bb8efa9d231de463c4e8d8b8e03c2742c81b043a223cc598e7d807a39d633f93ac9cdb10b442e4e61903636bc61446238c46397e32287ce9cbb19ac88b4e5986d2226c42346b18eea27fc266871f17da4a7c358852c9c97218444798b4841f1c44387820f0bba15d47984e498da61f14722c70f1c6b15d48a34e17958a29347748a689c1719148144a95955656a454a4e05b0ae22042d188829bb30da460845198a3222544448dd91012381485d4dd98a3222246ec4e059f4e2bd45738a4d1beb171c6fa4dff9466272c9164df19f4e52c26e9c08716b114666e985191bc700546ecc6350119374e1f3885f0af2370417780071ba640a4016912d00aa518a6e9c0270246494a28cc3e710be15e46e082ef24ae0a14754802d0a32048c0ca925290130bbc1f3836f25260c6418d80c9010201dc6e58281005a20246e7c57910bd202617783e706de0c6c03b8319252603240408dcb032a0034140802d112a225c4448dd31f4e376401b826516b2151436f87a70fbe219451789a505de0f9c1b7831b01024a4c06480771b960c640ca8281112e22246ec803704ca2d6400686df005a15d401c85450f4e20246f188370e1e01846e7844b1601378e8f4935b12c9376617780ff3002) (ReplayFast.packedGroup 6 0x5594ace43fb86da2cda18bc08d2bb90486090828d062e0fea8d7cb1f2a6e025c4e151a786ee11b22b0cfe118da1584ac74f8f9dd610b42bc8f8ea34362dcc8351999d521f449484dd595622a0c5348b13300a0b744fe81e5288a1b1c4a889dd163e2e4c39588891ba9465644a8622a30f20fc6b487808a070b741a88502a303226c57a51618eee45828bdd301194d45c65738a4d1506447454d4c6198c21e3a0bcc17917f70504a27435d86ba28f45fd8a3886bb0d741ab835314b10d76539835d14a945b67bd8a3a82f3513c85f8178a2d71fe4b594e1f9c3e2e4a8b0c6d729ed2f4ea218bd314e534665248d1914fd14d629a948aa2bb303c1be814f22b738140604e3fa81a38fa8a4c2df121d1136271844d1a2d451e52f866b14dd44f620389fa846b08d4566513b901e202c2e38abb14be290c7f88ae2a26f171c5765135b0f62b727acc5c704091f0ec4c87c280b712dc0d883c71ff60c1c02d806912463d62162d001058927362e389cca2674074466512994ce555c52d512592a65572235c46b151d416e82d8a7c825b136c09651239102053c43f51178862120a35bc6b715b9441e1b6831aa137426c30651058cd62b8a87bc66b15c143ae54795631a7d435e33593aea19f206c4489348822b0bbc1f392070762015408a8dcaa17f047ca2750bbb0be220a85ac4c70e293cd62bc92971e69062e365896103161cb2639cb1f15362b9c33590c081f71b4c84f80fb18e531fe63f87469fdb0bc47f64fc586d65bd2710c7df1c411106220885e8b2b0fe42ca4f5f912e0fc434290290f9a3d7a705ce0b252e1a0a21dc43b0cc200545444da7812e0d2c6bf8da71fcd325e44a8c969ad335a47e25091903622247d650818da20db40e5820b047a0a2c840508f81024242840c1cb22f541ae00586d72bcd419694d8616a0b31dd49748813102a414404e83f90891216636881cb04161f3c42c96f4a0af22543418e5f07f21f3a808c7771af50ae626d836f2552225c801881d0da24d6c7e0874d20a20ae416b8c810416072c11e88592021414e36b81ce9b83217c3e787091899190e321888b1cbd2f3e76b85f0858f37043e28bef179e04941634e5f9cbe217a03dc07b001941463e8843696eb19fc5ba4ee38da23fa440e884106f2410c6408ee309e656e2826d819063540fe1b7860726b540ce444902b9fc22204b2a90198b46030280bc897186940460638320a01b226c6144fed85de0bccae1943888930dbc224451b8eee419c7a387130a3600727f1c11b1f9b120424382ad05a93d7e091836900b23b947af4fc78cae4eba7e2c6d30f8a2fbc092802d051a27bc80c4d698ad615d46b4409d8eea02725bac68100790686a0c980103422dd27dfc00b0dba3fe27dac5fd19153ec6934859d0f513ebe36990ad19223fa417b84c700193e8e4008fe89df338f43a68ff92b723be27acc759119a40fc8b14f1d8a5e35a210ac769042a2fc2778ca4d012e2f9a75ec66b27dd39467ac8e51154d253e19f82dd1952253c5c94e1d85de0ec24fdc2e513f537fe3d4859d0f5915b63d487af0ada154209cc139194936462ba85e499f718041b7808501a92fa61ba8c1097230db45c84bcb8c86382a5c8c5f90c0e20dc753864507ee013c64a4b8d963e17bcac68be8958f2b147438b0083770324325851915062b5c064864b037622247d38b9107062bd44d1cab115ce188458f499d87620eac0a3843e931f2674960457d8a761a4c072857d131d188616e932919ee268c4e18a2f145a124c2578099193e12d44c942cf94e6365c51e42bba5be4ca2150c911244106ee56b82bb0192192c28c81bb059e2c545418ee906ee1884562405b980a0a8402d8d788c43188458084b51b0e268464d8d171615188675e87771036392458582dd163e3fd458942cf95ae0aec064864b0a323fb202dc7b11c3a016a150c9d1180a0a8210ccb8d231106ee56b82bb172203243258519103a1dc4236883f06ee183456382cf03763c747f087fd0182052439d864b0dfe1b6c277874d1f9a08643268b790b76059c2caceb510bd06ee21a8433007a1ff431094e318da167c2ca81bb29f2086467d8526859f1dc440e87f306fa0b3c36c8c0f029e339a5caca7b1b222912563c0c9162a2b1c5ca8bcb14f6362c5224bcb956237fc6524b9594f22a9c56f93b314850aee0648fbd0caa032432585191796206c43f8883057610d401e87fd0ff22bd458a843b1f463bc45ca865714852e5658a8ee931562e542ea84b50cae2aea778cb151de13e8e68c8ef198263bc27c8ca831de32c2c58982dd23c52e460648ae715ea032432588971dd615e41f08ef1085a3e9c56b8f91014a03243258519112e30dc775857907c23bc4202842d16163ebc5178fa317222a227d1c5c11f461afc54182dd173d3ebe4d28fa5a2822a0a7c8ca4d15ae03243258897186e3bac2bc83e11de210142168b0b1dd23e9c7c88a2f158a367c58f8fa390da2c045f7958c9f23146464f8f911f465d9c53a4fa38b825f0a7c8c8970d7e1b1cc148bef247e2b0a7c7d491112e414a7bfc65b1bc13cfe31b808a9e6b0eb4b1b81190059399616e93789b03400c6384d31a20e40ea697d301109505eec05817a99b717048d485d5263201b4033920e98870984c01441f8fda107c4334b3ba20a212a500c6c920191bee26686fa9257)) (q (ReplayFast.packedGroup 6 0x31244e38eaf1d5a3a7c6a3444b83fe0dd440e8c110c0e54dc8d38a69243a1d4ca5484092aca2b5c4788b1f08962c0456284b51dd620246f187b115062b9c56389d5205d112e5808ac5096a207454d82e5083a112c36c942715ce2b1c4d08bf7193624dc43685ed0c2e1f7c26d852f297a1d42225c497162507fe40e801515ce171c0ff85a7163a469c8218ac509fe0dd49ac8e6d236e08546088ad715362bd458084b50cae112c4d08c9b126e185c29785ed05ca136caeb8ed91f4113fe0ff85a7163a469c7718b01156229a400a8ae70b8e20743b287b110be0ed45db8b130d822dbc5418cbd170a202457a8a9b0cae112cb5782e5134a13fa5b7c2dd036223045b7476583fe469c821801f1dc633bc5808ac514d2005457385c7176e2c4c36081891506460c3b28ad683130b740d88188976f207436c87f3181e62541be915d224610cc3ee80c10b362eda76cc81d0db21fccc5992550f5e1d1c0cd95ae8b4f0054573884903fe171c40e85a70c0e625465e8bf11626562c5418b010d8246dc5d5cab12b422d4a2d3caf517562ac49ac81ff06ea23c4580801515ce195c42485c7103a029458c89af138e48844d4826b0d2a1a4c04c85a7234e210c420958714d23b642258753158a269c4d290c920022e64757924f02c21be48be8902975707fc2218bab1dc720745f898ab0ed21b447d6860119763b8c8028ef897572c045d5833b06ee0dbc5348de715052eae0ff8015103a3a9456b8bab1dbf18243b788469d4b18044214bab95ce21242e88ac717563a92478c81d262507fe00a88911112223c55881ff1dbe0e0c5738b1d15ea3a947928a21144a327c4e586570b8e48842f6809109b623c2792cca7109e2a0c1da836f252523c60658a69068a1a5434981530b4e23c400f904b140e13345418b011bcf0f2c16e8de691e3034467d806111e13b6626d84a71d2a412c5624ea595ce2c7457a86570b8e029456b8b19135e271c91089a904d6431c34a86930122026426d81530b4e3a946c384a70e063b648254ea59342269449b8a210c2e1864427855b1d493b7e0ff8383002a2b9c4448b1d111e2bd432b88911562171c05286090c022b1456b8b19135e271c910870304d6431c80080991b0e26844d28937144218644278ea581ca0f348364b1995ae2b9c58e8697980a000c6bc41ff802a2b9c4448b1d111e2bd432b889115622a6c0ff86090c022b5c61f8a21144a269464f89cb0d2d07fe4448b1d11222ac454d83bb002a2b9c4478af5103a1c6476f82df194e2884513894712a622fc58c8b0126b6638c19d8a6921265abc0d381fe963300545738889163a2244558888f15ea2a6c1dd8edf194e28844a389a505be0bec2e38a0514d2032c56b8e871b0e2c643758ea49dbf2c7432b8a83140e46cc1b7801f26b6213c5108a252306269464f89cb0e0654aa63ecc7d0605393e8ed83cb1e4934360a7920a8ecb12d43b28d0c963300545738ac5109628844d28b1910361dec42280150d220bec4248d3d86ee0dcc5d4cddd15612c6630485fd149a450456b496b8e661e0245dc08522e51d16a968b1f2b1a2b145188b0a8e670a24399801500ba5932399c62b00d51ab6a2c9739321d193e02e8b1c851301ac02e8015103a1dc406586ad0bfa17e400e82891af60db444f864f22f208f233bca1b17ee54dcb4e464f85a651a2166c8171c9e4462144c06b0d5a20743b885fd019600741448373059a076402e8b1d002a2c7c541864f0bf22bd42fc8a4d002a5e0c4a88953185e28bc78282d7962654dc4658864859b3efc0ea428980d6032c35685fd0bf21dc440e805d0cee3efc00e8289046e3b7ca3282cd002a2f0c3a487df163e562ca2c8fca859b4464977896e85130a2416b803b055e22ec155428992d60054166828908f6205c4ce896e8cef1ab403580cb03b217e400a867714e62ea45444677802a01742fc8bc317a619dc3998ab7155e28f45548661012e45a49a188cb12a628bc75647338bf2017400a874512a2254c6178a2f07962c644268ca50e661ecca91474585ba4d0c8c687448cef005402e85f90cee3dbc69e8b2516321d149a04d3d85ba34f451e8aa9012e35946dc93429edf29cc2098a888cef19dc69d82dd14e62ea651c8bc714f519de55b8a89164a2bec1e5867696332adc5448b3316a5031606286292b865392356c06b0ee2207441f91e906e6017400a838d8c56227a065c60106ee47a2035c06b06ee022c8de860723d101ae065805d2b161ab400a808d163a2a0c56b8a4d00de2ac40358a9a81971ab400a808d00ba2ea444d838d16324a7454f80cb14a12c6658c97d4975330dc04540c5801200e40624b19a7b20e34ac58b010d824f4cb0046ad811646cc40e87711af61ab400a8b1f00ba562c00a808d2b0a189a065d53b0195189e5108a2f2d3a212ca9d438dab160e3458c8aa1160e2e243138b24871b54dcb4e8a2f145a327c61795d12b4a4a7452880cbac2634fa02ec05d0c6a473a02ec6390c5e18ec5be86350116207400a808d0ed21b443e8870f2026032c40c8f6f002a017424c8ba9281101761c6800d00ba18a27b7cf6f2f4647428e9c48708fe050492c51cf8c5e46f600a808d163e00548de51c5963e270c54151bd95362c048ddcb132a6e55943608fd4a36b005458f4b37966e2ac28d9c81d25412cde58f8a9b149a) (q (ReplayFast.packedGroup 6 0x309c6ea83830f0e09cc25b805b1292252c5cc8927182632a491c87c286a32a0c16e918d12a225844fe86bf162635a458042d7805e0b1454180332aca2ac45858889112a2c7ca9b905f28b25de416e833d297d0b16558802f1616416440482c516022a6c44488950d7e2c7ca9b90c1145e28b44a982d708be618216bc02f16162054c5b8cd2858b00bc585905916021afc4048a9b06de18247748eb71c7225442769860811b171c573403380662c0417d8ab109fa00bc58580a5011a3ba470b8635184e1d6457385c7057a2c4c6ea944525ad0af606a82b987d23aa206ac6492051023616e802f161600cc58086bf11122c7ca2c92d121d100ce5588609005e2c2c38f877531c6424476d8a6928b22c7ca9b81e52e4a21a2017c2c503fe035401982bd011a227c2218375005d023601982bd0ba20b1444b86b906a22c02019c1ff01aa54dc57a8033180a271c4d08bf7134a0b1458f80a515ae559415c8a8305ae2c7444b8ab121822a6c046932915cd0b5e64d905514422fdc7578c6f1d3e312465382d68573035457a81ff163e00cc4d08c9b15ae4154ab29537180a271c5fb89a5058a02945038ac523da0ae458e889f1d5e31bc74f844305af1a5409b90a6857307fc06a9537006626845fb82c5163e225c4048f7881ab00cc4d28a21134e2e644d08bf7058a07fc58f87191136181c44a8ab1163a0354ab282b906de40fc8d98a07160233bc16b808d05de2b9c997866b2446105c9ef42d7934a2884b7e42b99562288428b40d5858a225458e8607113603542d38a8281ab032c01989a1193607fc58f881d140e0dbc59a8085003e2b9c34580d4806700cc5418a0706de0ae4303903f23d2007c8c180331506281c1b782b90c0e47a400f903f16022b1456b9565096a176403080d901aa05b4051800705e6285a15cc033058a07fc57a82bd15ae12cc41b82d716020ae444f86211b0d0ae615e8ad71506281c16281ff163e225c4048ab11536103415c8bb08d17024491742d780660af456b8a83140e0b5c56244b380660af456b8a83140e2b141b7935b16020b5e25a8d86857b2a0c06bc36f140e1804065935b003e460a019c2c50066110c1ba889711361a2c017c60126b62c040658a0f19de2b1400f81ff163e2c74534953715ea1c6416b80d71392271c4e282bd13a630bc5fb802f006257048e491211e1223246b240d7a6b62c040ff953715ea2c7c38c90010d2a1d940a980d6857b06c44e489c7138a274c64f8c2f17ee48c437c91c922423c2474f880b0d8a0af469240d7a6b62c040d881ff2a6e036406b8061012217bc405880f18021be216bc60126b62c040658a690362283c6778ac5003e2c740ff8b1f05f6571ca9b8af50e32129c25989290eca24944e38a2d0d2a31bc0a9812f080a036406b82dd067e018404880a3029a0c1c4af98eb128e288416b4925814a1c640ff8b1f019629a4300935b141e33bc5808ac509661d942538929003e17444e88c2f128a57048908f091a4a22ac4f88905124a1a544e28bf71aca3a7c3f782dd067e47b40008d4c924b02940a9816101ae049c0514703805e1c0a3b2c9af193e274461789c9145e3abcae091211aca3a7c692907d13e21c0e01887ee8d1700cc56b8d870c422c0425a958715891886162889711362b5c0ff953715ea2c7440e8f710ed21b4466889af138e1c0a019c2fb03fe2c7c40e8ab100662c043b486b90d162b9c31086071db62c74a2c91f28c432c7c573866b15ae2ac457a8765070618823b2cae7163e19ac54d8c7305be124a345c769058a07fc58f881d011a571c1bb8f4727ca181c44f868b00b91d4633591f324462c7444a849315e91ae63b48ab105f607fc58f881d0c02032ca2c82dd0d722bd476d8b1d2bd218ac9118ae68d734d6c19d86b903b2480c8c646b98da21da440e94251df100ce019835183fe0b1456b85a7163a2254a9b8af51562032c534835103622c7c05282dd28b21ae41e4863515ce4ca496889c3145e1b0c3628099128e229c7f583068d7306c46eb8d6d1285169e55880cb058a07fc58f82fb1092227c3158ae70cd657a4652444b80c20c02019cab105f60b140ff8b1f0ba2361c25384b5158a18240198b1d113e0fd4573808d2b8e0ddc6e680190d7253f418043f5882647ca019c5d105f60b140ff8b1f103a2254c5b8af52a6e571c019808d13450b160ff83f515623b8c580844b06760ddc1b78a6915060b740d88e4f163a410c5628cef058a169c54d8b1f15622a0c16e81b11c9e2c74502894912862e645ae8c9b246225eca428b0d23de026445681e111b2137c33991ed1352171c87445a79bc61a244398ae70f622c4c27fc5c70d820622162cb1f28b22ac454182dd14d206c47278b1d15ea54dcae38de315ce171c9689223238a1b0c3628a2f146628d44928c9f139622fc8f682c488970fd47718b01156207fc58f881d1d4a3b7c56b8ac5096a112c58e91a71086181c57a8cf715ce01746f1942d2b8d112e1fa8ee3160220747528ad71dbe2b1425a8ab103fe2c7c225860715ea3194655444b903a0fd47718b01156232f44238a830ee20b7419e8a690362393a1fac1ff163e2074052844306ea10244788ad72aca2c042258edf158a12d427f860722fe28ac541877114d2007c19f910b00c20fd227fcb1d15ae2bd46c384978cc2268460289a517ee) (ReplayFast.packedGroup 6 0x2b9c57a97bf0cb610144348a2f03ab327c91f41a780662c749ac8b1f06ea00bc5858b010d7e005c56287570c0228ac4228af52a6e204c5188e4d09c61d143ef87ed031224a42f281a7010a46fc54141a78b8e17242e58ae728d25f3c006818104da22b43d888d9109632c47564189a1aa0622019d359163e0dd40178b0b16021afc00b8ac50eae180444b8c11071218d4ac694af15ce63bc746400f802e00bc3c083750c02003c0428d9108b9003e9ac8b1f005e2c2c58086bf002e2b143ab8a8305ba00cc40984e3001e2bd43158ae70cd6171c9688961135e27742fa832f1b01003e9ac8b1f005e2c2c58086bf002e2b143ab81a70cc228c410287df0b8e2b9c0ea863328d2287c67197cf001e1894006949112d908361cb8e9724dd0756004895b125100ce9ac8b1f002e00bc6158af5034e00cc0ea8ae710323d5c18a892883ab30ac57a8a8326b22c7c5808017158a00bc585865b1eb1069e58e896b2b1656347bf8ae6806700bc00b9359150630ac01941899d2e49bc3d3403395ea2c7c5858b010d7e2b143ab95370e8a28c410287df0b8e2b9c0c490ad05ee00cc0064189902e287c0074033af9e51a200bc033002e2b9c017808b0c6e0dd44ff8b01034e2a0c58586bf0ba2182427e80a505ba0624617894512c209cc5348e170ef662dc44b8815163a3c242e485cb22420b2c0ea91c91199075600c8a83014a23a4456807503020c240ea8fdf2be64d3410698d4859706940d592f9115a0b4cb3188cc84e70b7435f833f0eb240520c4c033002e2b9c017808b034e2a0c16e8188834f0dd4a348b35010a0fb480f4189945a00cc1ba802f002e2b9c04589ff1602005458f84fd1616029417d818914d2306c00c877b316e1ccc57a95372afe3594b4e84050fbe59e4c8681fb03a9062651689dd12a2248c0f2833f0eb20b5c0f18d71239643e200bc03306ea110c30484fd005e2c2c052801705ba396c58f81a71c2e3b9c423833f16021d4c35f81b10b8e20444b08189129a51c410141a780660dd430480a5005e2c2c00b8e5b163e0b743098443112e226c58e8af50cb60b2c5808f710eea27fc4098ad7034e5594668809b0926271c82f8695092e09cc6bc42cb8066225c58e801706ea1824052802f1616396c58f82dd08861afc2248a69067e1d640d88c7d07a20f4c1018c2f128a25842e991c9000244ca101c75903ca248c4a889dd145a080c8e581e31ae20b2a224c02f16161afc372803311362bd41ba8609002e396c58f865b05ba0bec3bd98b7102a171c968896112023f542028a2d137a2a6cc6a847723810b5e0f2833f0eb230e2164cf5f295d0b161ed88df2f325334243401780660dd43048e5b163e0b1433585c710262a0c3098443005e2c2c05280170eea41644ff8a2b163a2b5c0d38af519a2125c04d89c7145a417c6bc869504e73a7c7dd401780660dd43048e5b163e19ac0178b0b1506005c58086bf04e50b1601983750c12396c58f8a83002e00bc58589f922fe2c0457a86bf0cb609ce1648a9b05de0f6ca23861304e62594a1482c485930b9420e92d0858b0f6c70e8a9d01fd09ce88d831d153602147ea81b38b822b5a0d3caf515ae415403bcb19135d00ce03b877b00323ba41bb8ab10c1200bc0d38ae700661b94c71906713fe206c5418ad7163e516416e87508067069c5738077003200cc558802f16162c0435f81b3150662dc409881510362c7ca2c92d10cd60b949f791e715361ec47ba83b5254655040fd8fd0836700bc5858b010d7e00cc0d38ae700ee07f455883cb05ba0cf4653898718fa28845138061036606ac48088bf27ea40740a9893d0591069e03b8ee9006621240178015071a022a03bca69005e2c2c0d38b010eb200cc5588077081e10442028273002a2b9c162881b03ca0b5c541836f05de135c56b85c10892213c1da89e50631112635f8405002a2b9c4308a21143636d44808937266231c43ef858d110e22d446c865513ee3c8c3f841a7956201dc2078411006609cc00a8ae7103629a41a282c5070600bc58586e525d22a0c1e582dd130e329c63e80611442286c0d681a721a2251c49b8ad70b823fec03489010d92626c45688fd11b214c48e34077806629a40178b0b03ca2ac403b845f150501de0198273002a206c1628a69156218240178b0b06de4ba41778b85108a2c0457a87530b4e4aac956831b089201da2d3c2ef002a00a42ac85a7076a0c6c18c807780ee2594a4945a78d7e07941a2884f1442289c4e98db5117e42646ae8c7108aa114c2c6815d21a5135e304836f108a1d4c17792e91092454404283b52556285c18e85790ad606949578bd884e729a40178b0b03ca2ac41628033163e5164139877508be2a0c1b792e9272a27fc40984cb01161c3c57387b11d79117e26b927484e751640198b1f14d200bc58581e515620d14580875913be1fb416b8a8306de169c139845f15cd176601b899c8b4f2ac40198a69163e51645808849005e2c2c4ef87ed0eb207941a28609108e227c22f8ae7096718ac045445f8d7e488c9688a2f05ce0ba44a98db5066e60bc63842d7868a379a162c02f1c72254461796fd006509ceb96808a80b72c7c58594592ef236e45c94033963a2ac430484fd005e2c2c05282c5150600cc56b956505ae3ba470b833d05ba07941a88b1f316a206c84887531602))))) (q (q (q (ReplayFast.packedGroup 6 0x3014017805b01162b9c56b8b1d0b8202940784003805e016c0458ae715ae2c742e08017158a2c2c0528753000604fc40684e30b8226bc4ee850e8007016c56b8017158a00bc58584e300061d4c0458ae7163a1704b438b010eee29a403b8b85236e223c5e48a8315620cec1e5820100e207544a889dd156229a458581e524ea1cbc20287df11ad07561e585c12d0e30144a2896114024c641e386cb313501de02d8017158a00bc585808b15ce029457a8077247d05b61a285c107960b74653917b18fa28840388069134a240498c86c920ed000e017805b01162b9c56b8b1d002e2b1458580a5163e138c3358b8f193a000c4d7413f980a03c600185d681475164335869f2445016e00b802f1616028c5418121001e2ac402d8ae70c6e03c41cb965f160225ac35f8dc316b2274c8ed8b1c81e318040178b0b01462a0c0078ab100b62b9c315801528b203c458e889f08be211c0f2837714d103c6874805b81462a0c0078ab1067a0b740178b0b0c0203c409f8af51c962c7c2e3866b2ef2016c5178a6912a6325c7f78b1c827f03c40518a83001e2ac43008017158a00bc585923f135e327c6178a2f26522c7cc5a88891b8903c60078ab101462a0c3008017158a00bc58580f1163e206c09f837722ee2f244448af503aa2c7209fc0f1163e1d4c0078ab10242028c5418017158a00bc5858a690f021c1c0b68af5027e2c4c1068957122248fa106cb0b03ca184c19e82dd158a49d4208840f09c6171c32b844d1a0e45543ef88d90af626fa0b6c88f02d904fe5348b0b05ba04fc562416d8242206c83d8a690c26028c54182dd0c02005c562802f161650f40b68b13027f138c2e3813e82db39d4934969916ea00f40b6944e827f1b1c4fe988081e3003c051802f1562104c4308a83067a0b7458585c70cd6488c02d8a2d14d21ddc7e18b00801f04840518a8305ba00bc5858601002e2b141ba9359163e03c44228c2b0ea62bd400787772cbe29a4573833f0cb6079427185c7247e341c22689b7193e1fb44ac8a2f1add03c609f8b1d26b22c7c09080a3150600bc5858017158a20540788a2b15ea003c267820d15ce171c91f9087135e327c1178a9a841b04841ba80f1001e131c2679359145654dc57a8017158a00bc58584e301462c7c31b802d041a0a3c145915716265634ba886c7145e28c46da8e9d1daa3162106c4ad20260a340e48281001a4bbcae340f1827e04842538017158a00bc58580f115ce0e5cb2f87b116021f4c10687df27b503c640a80a3150604fc9ac8b1f02420b740178b0b0c02005c56285c701e21afc5808777003e08142678af5247e571c4d78c9f045f52444ae8a2f238108161ba826c81e31d4c5628b0b09c6204c07889610fbe56344ee818928421ddc534413fa6b22c7c1ba80a315060b743008017158a00bc5858897071218d44238b132b1a2b9c3a985c70b61048600b8ac5005e2c2c09f8e9d040a2c7431a8ae702424d6444b8389163e2c4c27185c70d8e3972090c601040a2c7431a8ae701462a0c09f8a69067e005c00f892905ba00bc117918501060b2c42388430f02204c3e791990e2a048442f42cb912a222457a8b1f0cb6016a117c205163a04fc0518a830c02005c01782cb12a2251411742cb956229a419f8b0b03ca0b7471c9275231a516496b888923326412117c205163a028c541813f14d20cfc16e86011ea617940308305060e60e40d281b115362c048cc87cf10721c5a102c6011cf204fc0518a83002e007c4948601040a46141ba81a6840b08bc0518a83027e29a419f802f1616079400b8e9d05ba020c102881b26b22ac41e583051292250c4f08b5d24ea101444087df20061cba136c17719f22ffc63342058c0208bc0178b0b01462a0c58f8301156210241ba8eb7027e0814534833f002e007c74e892905ba2b14ae382cb18f633e47a18c66845f04fc10280a31506005c00f802f16163a744948601158a08bc41c882f04da4614030808305960c046158ab085972c2c53481e5150654dc271915f1eae455c38a81a513da2f543d4880b0fbe341a136c22f1072028c5418017027e007c5e4935911ce112c558422f81462a0c3008017158a00bc585822f002a392c9ac8ae715ea2ac40eacca703aa2882117c13f040a29a400b802f16163a740518a830c022c7c2818ab106ea226c42295371026457cb58870e840b028c541802f161629a400b8e9d0c022b14580833f09c6100209fc0a31506180400b8ac5005e2c2c7a985e500c208bc580813f22ee206c1368205163909b6271863f0c6a54dc57385c7237d04fe0518a830c023d4c1178b01005e2c2c35f85e500c20b741028b1d0c6a04fc573422f8c021ddcc71881331ca3d3c3874229802a2b9a102c0a31506003c0d3c301156104fe44b8889163e516496840a38c0202142f280170066028c042836f0c022b140178b0b094e04fc40a82f11d6e300c0068575034e0c841da885b0b662c7458998371e8e2c020d3c1c704521c6c016413f810a0dbc9ba915107f6071c00684c32529028e300800700120bcc49497cd039615d44954033810a0dbc300801f0e36379467d813f0066028c8c182f3099e4544660831c806733ec1b786011bca04fc49480a2801f180400b8ac5005e2c2c1ba9359163e00cc0d38781001e009c041817101b218dca1e8125045e) (ReplayFast.packedGroup 6 0x2c6c18487c522ae0b5c3d88dec853f0a7c18a8aa115ba294c5378a8906ae01bc9be4315a18a596c1368a71109601bc51089a5128e176c8228e64831f15343fa818f1c79062e3fb818a861300543e2968b040e1ec458e8b1f15362a0c33b937085ef1074a75419f833e003216bc34d14d20d241a78ab104b62932165c4a7221d09b68b68a38845f16fc4c08828840f1f2410394690191081e58d8207150608343d8937e841b1f1458e4207a2ae03cc3e4820d0f3a18a43e4820d0f32455c07987c725560bbcc00801509c200f4103859f19223b0402c8c4d26c20da4384874b10410836369908b2f91081e369801524361f1caad978a840316fc62441e18b7e389c414418b807a1fd4673407f82463aa431a807f0502372a0bec3f110be048cb4187cf051e2d642bc87db28ba19320b0c6910cae08a4a9b413f8ec6500a098c6d913e615ba053d4dd29f1005e00b85ff2aca2b5c27e8443014a04c45058a091426301464d89cb04d6029c00a8ae70cae4f5491e8d790d2a468c2bf85af02160584486899e814f005c2ff8ad70262282464d956504d6029c50989cb17ee282c602813f09fa1a4422180a5163e54dc7b98a9b02fa062c541989903ab24c46c386950d26122c0b0857f120625fc275418b80062c6c1b382ef259a33a20bec6912a6e04c45048bf7163e3dcc54d80170bfe2b5c0018b1b193624c40c580992aca09ac0538a1313962d7450889271416301427e8443014a05f42738ba303aa2a0c028911b14d206943ae81df040e1fb487c41d58d2254dc58f82dd313238542118d4683171a4482a91b512bd04c600b800302622c6a09fc0170bfe000c58d80a5027e005458c8a0b026104fe34880170bfe2c7456b80031636110c58f953700ae04c6053882881c30ab4a6640a780062c6c1a6834314d2014454140579412029c5fb8e9e802f000c58d869108860294562860b0ba2005c5348767069a20b45058a091426315c617894517ee326c4e58057163a04c400a8b1f2a6e3dcc7568e9f15363324070973315060b740d6830682631a440528ae712be195c800884b01363abc427869501e309ec7e7405794d2000c58d834d0ece20b450989cb1412326c5ae8bf7141625142e8869108862124078888d163e54dc7b98a9b2e662a0c16e805681e3110c1c480a3109229a40018b1b069a1d9c4168a131396282464d8b5d17ee282c4a285d10d222a0c16e80f1163e54dc862805681e30b74589834d0ece20b45048c9b16ba282c348801515ce257c2e3923d201e026c04c96ad09be1b3c36088ad11522c0446c919903c22a6ca888330814702141b38f812969016e415834d142228240ef89e116ba326ca2a94210136202c406915520c200be78388d8802f000c348860b005e2c7c00b800300b6331c5178c57014502fe368876d017e44aa02dc05b0d2200bca9b8b1f002e17440018b1b08862a6cb998a8306860b740518a0b1412284c4a28bf716ba326c4e5805780ae000c58d8a83014a3a7c0709695060e09dc72a83d712c6259c46a890b20e5038674f907f1b5201d447288e911aa241c839405b8d2200bca9b8b1f002e2b140018b1b0146282c5048a1318ae25145fb89cb1d5e3ab474f8f73200241f454d973315060d0c16e83d11e163cba017c017158a000c3488443014a005457385c70cae00bc58e80a3141628245098c5700b630bc4ae8c9b1396212c427861912be1a5413d8cb511f24382051cb1b104a20a423183430da22a0c03bc2390415016e32b85c7141628245098c57185e326c4e58eaf109e09ac800869507863f3a017c81f002a000c58d888d20de00bc5898a8306860b744148ae70b8e1a445058a0912c2332c5ae8c9b0d7a1b3c360923d12be2c0426d84df01321db48cc874d11522a6c0ec95110a7d00be05f94b4802f2b14801800316362c2c3ad8691104a282464d923f15ce005458f95370eb6345c86485f3101639344128a1113c25f82001c0a5005e2c2c00b8ac500b62b5c0458ae70b82000c3038af509c648f432b89af193e367c60289c91602361c03b837516321a4c44b850101461ddc74c8ff72a65028e5348b0b1d3a110c56b8ac501162b9c271923d135e30146c384b10952327c4e489b313c2257432b8c9d0b8240f430b818b020e010c45388ad1206264405180f10a7204cc09880e10f0e3d6c54d8b8d0fbe433a051c0310b5641c203bc05b15ae005c56280030c0e2bd4017808b15ce2c2c271923d135e30146c384b10952195c6cf8b01193e28bc4e4895d193a02945588077163e206c05198ab1d3a29a456b8af515ce138c91e89af180a361c25884a90cae327c4e489b313c23274349853b0b5603c64ae85c1207a185c0c58043115a402c4c888d90e5e1f9429c40a391122c6203bc6570b8240f430b90c71d964124021857c800701dc58f8003005e016c0458ae715ae005c5628b0b01e2225c05140f180ee2c7c001805b15ae00bc0458ae70b822c2c078884706760ddc1b7837514d22ac40f2835081e300bc02d808b15ce01dc58f800315ae170400b8ac516161d4c992866b2a6626bc602895d1b0e2b1c30b84a70eee0b1c78e40778006016c56b802f01162b9c2e080171616206c444883f108645dc65e875306ea461c6ea4003800600bc02d808b15ce005c5628b0b00ee26bc2719325247a2c7c7258af480ef)) (q (ReplayFast.packedGroup 6 0x171c69f468d9112235a345ce3f14fd19de3308a288cbf21848f34621aa4208ba0abc157152d182e40691548b7300547ce45b3978e197a288c1490a2104c63f981308b6325ac24245ab801645822d3c75d174915f636387948a7703d437f43d785e20f5a080c7f31b5903bea13805c801b03bc00640f581ea003203cc0790019015602a800c807f00fc00640098012040207fc00901fd027e004809e800f001c07f44d793fa2c4a235c82705e71d74534429f831e455c3e387c50f6202ec06682f3053e15ec58e800308d6306c08d446b88d6226c08d446b8a7608342028b1509ae0dcc0ba8481076a52444268a21128e1074235453b962a14ec588457b8f621f140c780bb019a0bcc14f87771c963a141e383fb0c0e2f4c20286b52d9a2134510894712a611ac8b890ae8a772a245658a530b72138c733429f8a060dcc74c826d163a212c56b8fa71442437c14f453180de2a0a28dd8d315b50bce00191570c8202ec0c787c517521f140c780cd06e63a6458e8fa70f622b9c4258a21193e0bcc89b892e85e70334179850f96164c9456244d789ae19ac7288a7889af5de4239ca2f06bb327c11a42f38eee3ed2136c003149905ce03091a8819b05cc0c780bb22ae03343208b0b00062a0c5348a4d15ae2b9c19f806f05ba387c8d440cd8f8a2c7406681730f622c7c1368cb310d109b60c78fa682e7033405d826d000605cc355429f944a272c4e0417386ba000c1368173080a0bcc06680bb031e455c3e2889b02ea11cc89a9297053e3bca239c7c90f8e1b4ca488ec709063fa416a91ab055215a43d7435d800609b420282f3019a02ec3e491570f8e5774a4886ab02ea470cbdf43159a322b4a14fc33b053e45c4592429fa2e25762136c173080a0bcc06680bb031e1f143d886d30eea0a7c1368a2b062909b605d82f3080a1dd414f8173019a063c3e287b10da609b43018314853f1f1c36994911d8e11cc1ae881884db1dd40b9840505e6033405d818f053e11cc89a92d72e3609b45388d8b15210c5618a95c488e720548ab87c70da6524476383ad1fd203bcaf7429f8eea1f143d886d313f220fc239889b053e3b1c200cc9106bb63245bb4315862a2c720b9c17322ae190406680bb00061aaa179c7c5019a02eca2c8b1d15622c2c5418a6903ca117a0b6d6511649046e58e8003150629345588fd715ad033605d881b05e6135c17987c5031e033408d80bb0f6205b472d988906ea10020b6c7750006206c8ef8b1d16160d7456b850f0d322a0c5348ab102da2b9a287ca7b148a2aa40378c8e8a07000c5d444d7908a20fc448832f80060de2179c32f023602ec30482f33112100632a975e85e71824179432f82360334196c0030c190bce06680bb031e1f145d4411b823605ce3ba8fb48237046c44880cd0176063c3e2800302e50ace5ce809e82e737745518aad14e628f467a8a588237033440d80bb22ae2fb400f811b1fc2220432a87f92032099c0a191d701061804068411b90362fb405d811b02e662cc218803d0ff25c5c43f4235ada217bc68b90b082e7046c06687c512de206c36995910ff221fc2cd95f10f5d046e40d91570c0220fc3838f52819b455c32083fb078e3a14447881b031e455c3e386d31c0a03340b986071f5a007c85f8b750d0221f409182b30f5e034443c8550819b02ec1fd83c7080a3a14447881b0f8a1ec419691de8177455c3e287b10da6046c40d840105de02ec11a8e85170a0f1c20286411036223c702886117120cb47258775217e0e5c32a8dbd05e60334510432d90c22e243018397065e0bce931885307762a6a066c953193e345c79b40bb88020bbc08d881b0f92455c36982f306da63040e5851b1e8e4f948088777019a02ec06383211c121c4c08b8569065a11263fd87f908de00f2179c40105e20bcc00682ef02361f248ab87c50892021c26385e50c024a5c08f896f095b0da44488fcc8893000c3e2840105de112408d445d9eba28f41a58a5888972c7457a8a9b149a2ac4b5790948893206c4b788911e72418c61444018236206c64843fb9036223c1e38435086639f21ebc1c503450f1e447881b1fc222043fd8b74872f2ab451e8a5927f62a8a16bce251ed6003208dc2d702361f1c9ca818f06a3516410642d78da6046c17791dd0f8e4e5495587c5031e1f248ab87b106d23d24c05831b01c22c9c44d83ad080a0bbc8ee8fa72a7a2c447b68a6f14a607941a5916882371f140c791570f62046c58f86411f4e2c74659969c82370b5c3e287b10da6046c1cb877706a10e5e1e3889f20220e5c42043c786a208d61b681cb0a36181c7a3411b8f8a2c743e38bc506d20b5c0c787c922ae1ec436983c70eee1c24190806102363f3444d8234878f0da4420889b062a2c7a11ac84b1442269411a86b7186108d64258a1b17ee28844d2969d046a46a4573439786d20d4658e884b065f631451042d7831e455c40a929702460b5c18d43159f4e2c54a8e969d260644d2070c48701c21202184cb1f033f000c0cf42d786de0da4119cb45041b2c7c0cfcef115cd063e8ab820d1e7e0834184968b040e00543e491570da620743b494691c4a063c0cf823306d24d6c954800d204e535c306801f1eca1a340a18123019d067e3e48309041a2074a3486d31c4a1da400a87c52d16227c771883f0c1a409c0cf420d841a) (ReplayFast.packedGroup 6 0x2c0419d820e8867171c96a420f802a2a6cb57820f14b22a9c55681e50b8e1afc4fd420f95ce29a458585c70d7e270a0ffcb01041e223c40d81ff0412005421991a1011a26cc54d446d910a615c0bc4433841e045c72581ff0f01083e447881b03fe082445d820f0d1a4694891803d085e309a107c8bb022e223c40d8843041e3a14197420f9176045c725888f1036210c19d8753041e07fc580952d2b1629a4541820903621bdc4ec894d269a0c0a1cbc8bb022e392c3a98b01002a2a0c573958b2a5a171c46089cf2b261bda107c81b111e4f64104c88110fe10cc5ba41ff83fe045c725877114d107fe0fe8117111e206c43f884316ea3cc40ff8378822f223c40d801510c217e430386031712045c202820915360e5cc4a820f0cc611b43418a4714c60b9404b834b06664b544ab86bd122234e46bf84db0caa31b426c8bb28d07223c2fc8607022e10141048a9b072e625440d820f0cc611b435a87b30d061ec44308b890c0609b467782e513aa1b045618a67096a0d2c9068b9693ab4b5487f834b096a296a3d9c86117122b545208a5d15a21b0417291388d6b0e5c301888f103611b4c4a82090bf22b5c3d98b1c89b3531426c94db094911b61cb820f312a082408b86030bf2223c40d88f10ed21b44321836913ca615cadc8b50841f083c1048397312a045c20288610bf22e243018607111e11b435e86b527b2275461b8bd325a91ad63038a4c88db083c1cb85f90c06181c44786b508da1aa24eac9d506960d0452a49d5a48a2e5c96a895120b61b046028d1b15a11ad6107820927b20e5cc4a88610bf22e24303881b067620f45268b131602025c36089de841f0e5cc4a8209022e101443085f91712180c303888f1036005410789d50d69083e1cb86d10ed2223c47886030c0e206c4da83791d4e1f4410746c98d7e12d4334cc1522910e5e1048a9b022e101443085f91712180c303888f103600544fb89f112a226bc11a8655140a0b9450f9011186a2f4caf28f37215e0e5c4f98a430cd2385436484a92bad287e4308b89143e296c51b8e1114c9287e54d82e524e60d2c1364a058412045c30185f9111e206c43f89b51c0a4ea468a82c693e32c2c4fb82091536045c20288610bf22e243018607111e206c50289f0858f0b1c6b449f185ca258436389f1149626dc04b895906660e5c1a58c3514cd281643085f91712180c30396cf022e27dc2fc8861171208243038e8515361014301888f103626dc4ac826d072f352c7998397202229ca4fbc209153621842fc8b890c06181c4fb8abf15fa291c27182e51a7226bc4db988b12b2352c7428aaa93ef082454d88610bf22e24301860713672c2cb6786bf1b4508264d988610bf22e243018607041226fe4f189112d9d082608b8433111e206c5ba887f0fbe10b44d984050c06181c2fc8ab116162b5c5268ac504124e9cade8a691506404458046e3a02229a208bc5f90c06181c447881b002a0f1c4df89b311023f843ef96550caa2dd415a8ad713ee0bbc1d983ab022e03fc00388190d7a1b8c80897bb158a4b8458549f79fc219544308b89046a24447c841f3867e0d2c51c40ab9df227dc01d803703e63bfc05589f989323fa24fbd0071df127ce55d8a751572447451f49f19586384452549e58cc641ac63f49df902245144ac84db1da126fe54d888f13be26fc58549d5949a2b5c54d87b30da223c43b489d5067620348b8866306d241acb578c7f22ea2e5a3d9c849158a2c4c7ba8b01096a1ecc6c38cef134a198c510934d10a527565268ad715361b444788769067645c4331906b18fe0b9404b84db22891ece25a87b31b0e27547bb49df8c062b142fc8ad7078e2c4c44787190d8e277c580875728be1a347f087df25c5277e1e38b130c062b143038a4d002a2b9c2fc8ad710c22e244f289fd13be0b7c58e90571505279656284e31cd1277e6028c2f13fa0bac4e2ccdb078643624e1c1e52279270644789bfa92e2dd47f049b3911e15846788b749177180c3bd8e4a8cdb28845178f05119502562e3866d012a17ba1c3c36b11750a8e39682a30e5104ae16e81b104e6080a025c657141628245098c2f1936272c427827b12ba171c2f78e550d2a258430c812b009634941c394e69353171c5a149a785ba30f49bd49a3abc658e24c8c0f916ad0ab6156803c930f20a45fc926c93030dd477d497f9b72331a2a9c2e70aa525ae34b8a0a92b719d4991494b85ca0d3409f416f82de445a4a4cc830fd647f249ec12f02c924be3b6848492570d0c16e91ca8ce319c420b88689253136c91e4925912a491a490c5f9185924365038032921717f40ed41938326073a483c89b248d23f65c9880d1ab916ee26685730b7631e438b802b20a5239e38f8bec91af1b54adf44758cae37ac91f40d588ea0352464c369295d20e64d085d6905f18245f448099036223cc8347eda2de2dfa3f2c60110891c96406872506691f6e5fb8f048f87163c14e88d48063170430c8617182e039401885388f2b0dc4a83406d80da40920f0c829141630bcba781e08ecb4c6c6d28d25244a31ac4334763aec6624c5b54751882e2f9238dc667025e1a520aac66702a91c1e1718069060d1bfe49081ea8d73455c40346b7847244aa124c2e5115a22a446c951104911aae91380c08d3f0054573826d06da489c57a869982c2))) (q (q (ReplayFast.packedGroup 6 0x12b4558847510362224049805d1b5e0db48088cad0d0a41ec0d444ad963e024c3ef881b00c622248918e7101821a34202805d0886615c255c51908e911961368ae708ca2bd221ec76f0ed21dc403187df163e1a34202881b1112448c738809300ba030421e847584da2b9c57a8a8308cb3ff4701443d90362224049805d0a3210f40198cad1c0911362e3834105ba4b520d4cea9252e06a221ec03b1036222404985190b2a36247028f9310be12b41b481a98516474a088cac51616113457340af8eea2c02031c063236a2c4c13685b5158a11d43b88a690022018c58e876916021d4c0888a9b019218ac57a873b178e0d2c04b8ab10352275c4e988f50cda02bc54181af80c20bbc21e41a9ab824bb454181a51e910446589826d0b6a2b1423a877114d2004403180150fce1da45808b1d0d82562c3a983832b8e04443158af52a6e4f8c558836908ca4bb46a881a9035e17ac36090e31fb64cbc692886905b635347e94465939e275c5cc8bf71396288c63790011fb504463608ad72aca12d45b48f7721fe275c5cc82eb1826263451193191a9e213486d872680c72c4c58e84750ed236ec031811104da1f7c573809315ea433c34c8a9a8223018c23a87692b161dc440e85b50ea62c043608b1f0fd21f9c1368ac514d22b9c08892db2b823ddc54184b502b345fc2fc8ad682232c04ac58af51096196c27d85ad144a274c0d789cb1aa205540ad8b6a81bb17e48bf4063963a2ac423a87690b76024c58087530b6a1dc458986c12b1609b45628a6915ce2c7c3f487e71096288450d8a2513a62fdc9768f771aa219c423281a9035e12ac46c8d25115a0f3c0ac80dd00c604422ddc4750ed2562c1368b1d15622bd40af884b144a272c0b08694889b171c226447584da16d4562958d163e024c57a801515ce2c2c2dd8ab102be11d22ddcb0b0b6a2b14ac68b1f01262bd458e801515ce2c4c36387530fbe433c54d82e50b7629a43bb958b16022f0456b869f167a2a0a2ddc7df2b1a2c7c8678a9b05ca2c2c58986c7158a3fc413645b58ede1dd4ac68b1d2b162c7c00a809315ce2bd4136884b1442327c70145adab162c4c58e92db25d916a62cd87ae8af72254439452587824dea13ec76904f913ee4e48a21145e213c425827b02aa196c79344d980f658e225ec3d121ba449a236c75d1a591196338845191aa31ac88443fb819218ac00a8ab1235e09b21f4ccef0e890c7611881cd2222179418d84c7298908c618e823106410f7e32b86611da50f1e26687750bfa14b429485930b750e5e335978c856b025c26d92c927e10abe5bb935e8463205c2d694c484133aa41fb8208844f1b5c46b42098c923aa43e781cd04120c7c107c817216a5312104cea9039a19243e785e30e2a08c446b41ff8cb216a434941f795ce3e9413641db839208da0bcc285075d024e0018092822f0edc4a68959117e0c146af8d5708a1024e0bc81db1d0a223c40d81170126210c5f8887f1fc24ea4232878e83b7045c0498179103645fc4478e4b0eee1dd45f8971682f3024c08b8e4b0eea223c5f881db07f60f1c2bd86d330ae55ec5ba817883b7223c08b809317e22c2c5588093022e392c3bb8a690126045c7258775158a076c04981171c961ddc3ba8753111e2fc440d801503ee2a6c104913b0fbe26fc64941f789c661340edc88f022e024c5f895fd1615024e08b888f103607fc04981db22fe2e140fb87ff0ffa2dd40bc888283ef076c447881b022e210c1b68e4b01261e020edc09303fe045c44781db0ffe1ff44e08b75007a00e45fd41db911e076c7f0888f1036045c4218e4b012607fc404878106e605e401c8c6083b7024c0ff8b7510121a04447881b022e210c7258781044e1feca9682b5055e21f419d87531602076cac587d3163a5bb4a1e8293076a214c51089d3128e1bd454184a705ba39e418241db83fe0ad40498b01002a21243228ea70d6a26cc54d83e9175a0eac0bac0ff16ed024e0ba888f1036045c421833b1176024c0ff81db16ea1ffc1074175911e206c08b884303fe076c5ba82b50ffe21f433f8681002a07dc0ba929f05de0eac1d983e501fe13ec34e41f783ee07fc0ed8b75056a21f454182ef07560f8ca1e41f785f605d6447881b022e210c45d832f0127223c08b8d11103645fc0ff81db16ea1fec3ff952d160200547258843236e1d4c19d817510923e3c31f86b515364f644608ad712862a0c81680930f6243ec42f409391c62e6448790ff0dee07dc0d88b6314be28dc071809311a505d60ff81db16ea1ffc08b888f1036392c3a991b71a2245fc3fd82b5055e21f434087df002a2184ac587d302ea4f641cb4175803654b41ef82db16ee312c236802902ea5fca236c0ff26725b6c1d785b7097a0ed429285e509b62e2447188c113c2286c4298b6087bf0eac1d983df01fe001c4b941db83fe045c447881b08da622442181db110659842da93a888db045c447846d09b2564421a85b50006318a26cc88f1036045c421833b1176076c107c20f160111b64478fe083ff13640ff888f1036045c421836d1c962e148bf820915362c0400a8781312a11b432a8683154e28f44e68aae8d6b005458a863f0b8e2baa341c88f022e206c10481ff09b245fc5c2801508da195454d808d275e09b226cc88f1036082408b81ff22fe392c421836d0ede) (ReplayFast.packedGroup 6 0x2b5c58a81af04d90b2603d836902fa211430482c901162b5c5268b15035f3e9c58f8d7f135e327c6028a2f1af25a74b3c81ae859305f44ab86d9176505f658f817b00f605f416480c91536189ca9d850b27e5189e58f817b2f72374a285cc2f2f3d0b2658f807b2b1605ec7d395f682fb0da439e8897059101ee58f8775041a01ec001817d0a16189c43e8fa72c0a5d4243ec6031cb1189e106817d06d2142c58a8775255201ec58f817b120e3e9c640886509b63282285c77502fa08341b492a9013a01ec0018b1f01160324368890726b62a6c64084db0a162e1c58e862713622974520987b264d189e5308a4505ca1074313834b19d905f658f817d019a2c7a200c26d15ae362c57340cd819a2b9a03dc20d00f6100404580c910fa2a6a200c20d00f61002066c26d15ae362c541407b8da61dd41b492a911760334388870f039a132c2608fed178a01ec01648bb8eea0da4954895726b63204277850b11761eda200c233041a2074369877510fa2a6c9c3840090fb431443e924684671dd40668232841b0834001809d0eea2c7c54183791ef62a6c064898d04660a7c40e88f12756227a119c6d30e2208cc387498d813a083400183790eea2c7c0bd8df12756204c56b898d15cd08360018b1f041a05ec45b80c915362d544d9ca2f12a637ca4c6cb1d0b82516456c48b780060d4218bc66b165508363ba88b7168a000c18b89570da6459c10648b7862e1b4c85443178da603343ba87110e1e07340e288b7099600b4260955b062e4aac0068c4e862f027418b48b7811649a4a6c431795362c7455883bb1c7222dc4a8423393da132c2608872813b2c7c04e823315ae1dd418b898d02f62bd44d989a503ed26ce51790a110c9263636987b50f8a27b43878fb10f5925ee6c384a70d2661cc4984973962a3e9c404ca691b4e293218bc775112a26d44044233813a0c5a0bec0c92b8d02763ba809d261a017204ec5190eea257c04e88130da21cf458f817b15365bccc468b0a813b1dd4828809d02fa1c4c260970082fb1dd4828809d07f205f428c9059046505f61b4873d112e05f480f495f8da61ed43e2916f0e1e49a426584c10076497c4394957a67e531246bc36f011651a40428c9922a1234e042831c91771f1c8ab8bc500f701ecaa2488f999e50f2162c60318be20541b48f4907b60b144b295451c3a2a740bb98190c5649da442c2ef05ae09845b98c4290fb226c86248738f521eb42ce855090e319ac5534809a48e12cc40448538006629a404c093163e024c3019247108e0cec136945914d22c2c573809724460794c4147ff913630d23e9c36d1e8d1ece47389ff113e0da41b9801b078d1c9e01d803701823c7a35ac81d1ce23434346469f95be29ec2268a448d3b1b4489546998b3e39c2341d5bf06350ade1ba87e480c7018c589817b163e1a0c3ef82b7163a0054573809315ea09b40018ba90cae171c8678a9b269a380c69f89af0f122872341c06302f62c7c1c68ab10d030054573853f81262bd4292826c8a6336fc55845258cae37d21c6c3691df50ade40d8093111239c489182b70e7a14648ad42b78d1a1014049801508e905ee031958d103a09b40968b1d00ba2b9c04b866b0b8e17bc4db895902f62b5c4388af5178e2ac490e873d06762a0c7f38f3315361014880417b825a2c7402e8ae70cd621842e3826d012e17bc4db89592b1a2074031817b15ea249444a8ac510820adc19d8a691fce004454d8d310a3214c215bc81d1af630dc4bd417b825a2c7402e8ae70cd6171c13680970bde26bc602958d103a018c67f81f70e7a2ac2096c12d15ae09b40bd8a8300de2c4c16e82b701922b9c2e08d2f23521e2487942b784da0d0416e806f10922a6c9a695bb0a4a10744a3878a8557268464d922e82f704b44308b130006563440e87df0d021b4471581d902f62ac4a2c82ab01920832155c26d068e2184a2c8a9b0a7e0b947b083bb12a61e2a0bdc7df2b1a207403186810da238ac0ec812d04da000c8068369108a4aa41c694c528b629a40fa834b006e0aac15b817b08fa0ed41ed884f15362884172841d12a60cc2340c26d012e04b458088492b16563440e80630cda0324573922f1dea212a336cb130d82000c4308a9b166e40348dd438dab1a1f7c7e0800309de1832096d58d103a018c1c68ab1124204b41b4866d193e09b443095372b1a207403187df012e3e644af84db0e8e3d8c7e088170dba1cccadf8a168cdb018cac6881d071a2ac4096836910c22484a9b8a2f2d3a16d61ed82ef09f70b345d9412d84da2184031958d103a0e34558892115ea54dc589812d150512b6ae08a68825b1f7c3368341012e254c64f9343025a17ca1c6c8610886018c25694592b1a2074422833b04da1f7c04b838d15ce171c3359223145e254c64f8337025a17d21c6c8611092110cac6881d00c612b41c6883e895b09b42fc85b4887b1b6c36e95be80c709b421e958d00c6017457384fb095a16ec558877114d218fc57a865b1b4e2a6c28c91010cff2a0c338c40508c916ee27d84ad00c618fc2dd45eb8cd6369a2ddc43d04da16d65e38af489f7018c02e808c895b13ec03184ad0b5b2a0c28c80ec89f72c4c21e8ad72b1a1da4580876f0d825c7456244ad887a56343b887690ede2b5c0018224887b10f403187df163e1a34202809300ba)) (q (ReplayFast.packedGroup 6 0x5cc04085ff28d20fb43c7408181020c3c1b380a509fa2c7c14388291426272c5048a0b185e315c22182ed06560b941308829141630145d0832b905228245ae8bf7141630bc60291cb23220cac57c820103c2213c425970f2a290cae4148a0917ee2d748c891cb1426272c80d88d512f2282c602947724a216fc6c38661091e468c19584ba85db2fdc5678adb0fb619840ea4287861e02040b98b1f09fa0fc44148a0b141230145fb8287206a215c5be82ed072a2b3c6638a8e872b2d745fb83f106ce2e848e591912146326c5fb955f152631242ea8661116a122c2f68621130a13aa176c2ef223609640e08b6713190a1e5899565061e02040b98b1f00a220a45048bf714160d9c411828700c233a416d82ef12c25a7436086c72a4654e445b8956850f409456b41d59d3e3abc6a4417381020c3c02884fd02e60fb40ea85ff0f1d07561b380a508860754176828711bd05ce040830f00a2029422184fd02e620a40ea82ed14160b5421482a9256e2c62176cfa706ce02942218b151052282c5048c05185e25745fb839507e207541778ce900c230ec176902523822b320eac8291426272c5048c9b141625746028b151f4e11dc5378afb15da2b7455090ab04d610640ea44778c3e2a6a1cac823113a2c7c30f8869080a11fc130c3b507b609820b9c5ff010a285ca84814589921792040c29502e616dc2ac80810c0a05dc187836705f6110c411863d0aea20a45058145180a30bc1c183950a46136c23b884f10962b4456b4395870620a4505895d185e30142218753072a2c7458a9399109619e47908acd28f2042430c467995b24e621cacb2515ba3db45689398852b226435d41738c0a2f143c7808102ee0c3c1b38b1f105228245058c0515ae2b9c64d922f012205cc069414594122fdc5058c05163e051404880d300c20a5489a922315990a565fb829523522a4214ad1031ee5051664d8b5d1fce48bc54840818c0a05dc316830f105228245fb814501023ab458f414582ee19e4302829500a20c3c315862d178a18bc1ca8829141630bc6028367219a0514030867d1af22b6a0a2c2ef0642034c4b28145076119f6a0f803d10961ec47ba854d17c6281c6424395978a049c04082ef117502064148a0914162a6c5ae8bf71272184c1b382e5163e3f9c8c8841d15ca02045aa4295861e05dc302862d163e0d9c5e28b27052a20a45048b5d17ee282c49c861315360b947f38ae5083a2d548e580818122314406988cf006a179c04088ff12662304016818d04d21e4c024c38f072a0424024467986ce19e433e803d02ee19541878b1f105228245fb8f7316560f6c54d4b2b95362c9e2148ec5055211f256cc829141630140f08ad1a33e51e23c7ca172a9d1aee1f8805106ce05dc568469d911a110442f8171090d0c3e1a6869c855b05dca62881506ce2b644eb80d30f1e0c3c156451f8a3e1aea42cd4c50bfe2162586c96b10492b6640a821d10f12b4642f8487890e0a2c7e64a17a98a21660428a16855b2054449821d090e0ab4240469d80a229a22b7c36f26b61da440e8cbb207e1b445b6908118121a740e5885905de031c2b48577289229c444f856f0fb12b2e83c81c91d512b0e425884f0c2e186413d855f021249ea438c6d70daa21c255dc2e72f8d0cae64d903b01322fdc10088691d3e0cac610447796422b6c5928f3b045d09864278a9e81d710d41d583ad01d63b1c07a86df04c22d643d3885f10de206221dc43b14f50aae3a9870f16510986130825901ea03ac2a2802c847b41a404c82aa847711dc11d823d03de519255cc2c901925bca538c71309322efa29fc0150a7e2b9a52fc4052a0114fe941853f15611ad60498af48d3320743a386990d6929765418a0315891ede4458e350f6d296e3bc81cb0632205c7194a4387c22054518cf3510bd28a66958828944f282cc474a23a6ea071ca1e4a1f8cb65d4250ec7b5257641443e2870f22de257c7548568942f12fc2f249f993f2510221bc6d3086d16062c08694940f1b7c2a79667283d28161b288de93ff1b4c0c788b718f127de427884b079e1ef446849f3912a21024f8c70f0e22133c0e4943a93cb17940928bfc89bb138c04b834116ba326c9a18d3909ba5f7c9a59832819f033c0698605003d276644998b313b1277e449881f0fe6275a4ecc89313ae0874b2249d7910221fc2178b7493ab303cc4489cf837e34324e0c3731e8d263e17d81f3211116161a08e00892b123c30b89310aba12542c284bb1aa613aa05bc77b003202dc01d898e937f12fc99c85e493630eec9cc498dabc60ec2483c4a7271122ee07c8b9a8b731b7c2a7928d0b7122de3b5848485d71b1417588c090fb2fbc724909f13de1de467e40b3821a043c059487180f21792336c00b0dc221ca0bdc17b2b162c049f38e6e82fb055403d8b1f02fa20743b78a0716022ac458e835128b2032454d8b370cda37cc17286bd12a2254c84e8a2f1c41189e20992228a1721c4bb742c990ca0c5c43341e3a1ee363c523417d82aa022c45b415580f62c7c0aa889b120e022c58a82c51536440c58f8003101105561b4807b163e05f43a9876f01160b2456b8af51f522c745348b0104da2b9c58597b10b821afc88a93a5138e2774516815502b6078c9bb8b6a85930fc444b8f5f035f1654220417d80f605f4164881d0116) (q (ReplayFast.packedGroup 6 0x21a4b4e84051e920f6cbcc94cd08fd081610283088a93148c40d80330612147c05b8b15163e207440a881323ba15248828ac115fa12d46c389a11936000c11a4549902620548ee8523103600cc184851f06d202dc58a8b1f158a440c2719767135e30142dc8a9b07b615222dcd8652d791526409881523ba02dc883872100c246a4570452380662b5a102c6070409147e60d817c891702dc57343fba3b6254c7f7430990362c7ca2b80b710360c22095c75f02550f5e2098be68653104c04b930f17ce29e2139c34511f904ae27181e5012e0d2c69c914d136e20348dc4111961e2c145758a870d7e171cbe14033816e206c58f881d022200cc31f910315625de45168c2f04e60ca40958111103618fc58f80b70066440cbbc8a2d185e2ac4a1e85e3163a02dc40d8b1f10265bf49f7961d1eea556c9349666865304ac088881b0c7e207458f80b70066440cbbc8a2d185e28bc4a98ab10bf2205440985e5287a09cc0428a4d1a962a6c1f18b1d27de3dd418ec25925462672139c41315060b746538b0f160a2bac35f92d08257044440d863f163e02dc88187b113110486799826c806718fc08880b710362c7c40e8815102600cc3bb91dd13e21ec414f80632a8e0b22019c81d0222206c05b85f9163e04ac0198a83163a0484001871f103a5eec40d80b7163e0fec53440338222206c05b871f0bf22c7c40a88130c8200cc18e943d08ba00ac9de81cd098e17ac95683192b7e201c54d8b4505060f5c1728ab110e607642dd8d3a82571c7c40e97bb0222206c05b85f9163e204c41888350256190491986b914d2018c1629103065104ae41a883110a50486b9a8aad14ca2b8c8fb922282232074088836906e60484585871f14d22a0c1368cf515890486088837314d204441b4881d150617e419d8375149a025c58582dd03ca048419a4111903a206c58f80b7220604ac2fc889b108e1d4c0888c1b22bd0446139812b0c7e17e444d88470ea6206c05b881d163e440cba88a2f1b6a28b43c08b1d2ab20444a638b0884e704ac03185f91136211c40d80b7163e207438f8777003e0814162827314d10b165718a49012e3412139c5f91136211c38f8777003e0814291412b84e617e444d88470c7e02dc40d881d1026152431e86210916338c573881d10362c7c05b863f220607f43c0889b088617e42e38b1d160209b435f85b906963f543df8a9b02560b14541448b83ca2c7c88181fd0f021d4c44d87df01fa21942458a2f12a636d4395872f0c9e29340bb851f19f1193e04b834b0e49188640e8b0a8b7314bc59d454984e607f440d80b7113617e458f881d0e3e007c102852315c64414524913b012e369c6828a9b0fbe223a291c8470ea602dc40d8b1f07f7440c38f81fd10362c7c40e826d158a475c801809706960044872831d11de1522194c1e510ca28bc64f8db50e56202c11a427394d217e444d88471a221ddc139411190362c7c40e85f9113634444238777158a138c3a980b716022b9c13686bf0b8e025c5f3811106524512139c81b163e20745628b0b09c602dc57385c70cd62c0435f96bd237e2a6c5418f67287904864a88273160102de40e84b3103a206c58f8815016e048446b81c395ea0fec5584121903a022c31a81c3016e048440d8b1f15ea227c5588ee907f72f1c52643df978e28e20e1c0b71036431454d83fb150502de0e1881d0116048431983df01de1c7c40d80b7218a2a6ca48881511765e04214803d0a9a101458f881328d25bfcb338a830fbe1ec47e58b0f160a253c53640b787be207404581210bfa18cc0e1881b163e20544098a8315ea1984a3482d3016e293404b85851536524445d9781080a10a4799803d12a65bfc517919c87bf20740458633102a1ce440e808b02421c7c57a881511ae29340e185231536206c58f83df145e254cb7c8559869629a2291c81d01161c7c40a83db1e9255144b294690bc60ec414781c10b72578a1efc81b163e198440a88132afe5a746b284051e921f7c4b287d485ef0f7c55441c38c9e206c58f881d00ba022c090871f15ea1984ac580631bc1048640e808b102a204c2ac852300ba188409087b105220a141478b1d03860c6418f88350bc663920e1c06310362c7c40a8a8303860ec454d908516a9070e40d8a83163e036c0e182f71535070e40d8063163e20541d584051f9504863108559103a022c40d881510262dfc0e68281051a070c38788332ae617941d881212149070e310855910262dfc0e4828d0502073440d8b1f102a070c1d895c6838720740458559098e18844098b7f0392070c0e6881b2bc655c2310c81d28d2022a2f5c815099e1c3495345b79b6e56f22acc81b103a2bd4291873307d1148e57a8ac510362c7c330881d0116205431984eb198e2a6cbbc92c72fb913ae5178c9f16165f7c136448b8b461a3a02dc4e32eca016a243c26d14d22b9c2e385ea883309b47e38af4872b052480c432bad362c420d7c01507e222340d7418b8ee61b640c5432386ca296a187c9db16010bcea628322852b4d140e841998332148436a81d0828b0fc47e68487192902060288367010200540a282f307e20a5434e42f3861e02040a280a505e50c8e290831a85e720a4505801516310bb61548f2c850f0f6c191426185e62c2a0b9ca69221a2c020a2c0850bfe1e3c0a28bc48103) (ReplayFast.packedGroup 6 0x101405b8b1f215a58e403080791786213c50d8bf710d20bdc1808cab14f505e65bb8039077a053c49d414181f20dec0a097ad02f2081c24ecb6709170964a344179898e1b54005837b028203e401b8d0f05de51a4c72892f02f10dee1bd9468890b4e1cba0853a86f702dc07c837b098e2ddcba09611225d0dee05b938701f20dec897881705de63943bb81798a1a1c54148817886f7005458f80b70c5600e4202814f0856127431a876901fa61441de8b1d188e1b5450d97a12c1d05060a7946906f6145c24e8485029e03e4a34837b0a2e127449785e50856122c0a581410c5624d4aaa84f48a2f03e4a34814b1c865844263820716ee404cb1c44f58bba24d4308437b81f210ac0a794690916177c2f1849d090a1dac27a892f003e0decc3844f581f251a42f1849d0bbe18dc9c19339018a5d0439a9850893b00e4c72926b0daa0ef2245c63323fe07349568dd10bc6089c497871287e70d0c75543d78f761ee4692433995ee549c32b801515d1061e7d594e914d505560e2911a822322342168a42805f20345048b5d069a077c305802e811b282464d8a1113c2003ec1685f0800b207440d8b1f016e00147d38155001e061c0468b0f15f22ad4575816d1956171c6518a2f14662b244d28c9f139618240888adb272e12746bc897b0122054c030883501a504460aa808d103a2c3c0028af9016e2bac2e3881b163e003c0b68ca315922ad46558a2f07ae1c7c088408d801e001405b881b163e20740468adf15e22aa42e3833907ae0fec53d4339816e00140aa864a811b061c05280051036003c05b8fa7163e207419c8aa7155a171c0468aa5092e124c8d48a7300c20dbc80f83b50cbd0236007833907ae29cc16e808c8673206c58f8cab145a30bc19c851707af061c3008155000a02dc40a83f28673206c58f8cab145a30bc51789a5030e001405b8fa727c24fbc4278ca7076a0f341e7833914f22b341b797fb203d0ce6002881b001e02dc5168c2f109e0ed454d8b1512ba3e9c40a86190c2e036c2af83ad300210fc093833920da039219cc0b7162a28bc64f8a2d10362c7c40e82e90132258482a833915a5061e002881b001e05545e180b71f4e2c7c40e8a4d09160f5c0c38a7b09ea2aa20c3c5b3155a061c53943d785f6001440d800f016e2c7c04b848b07ae16cc9108c9f0a1728bc33b43d7812e0f5c554448b95be16cc55343f3a2a602144f2400f82aa003c58e40758ba217f43008a3f00ea2912007c00f04d90ce62e3881b016e00147d38b1f067226bc51693810be90ce62e3881b016e00147d38b1f102a30bc4ae884f0c320ed406d91c1075a28bc2028953193e0ce2007c00f07e6122c16e881b016e00147d38b1f012e0d042e385ef1a0a26bc4db896112b21c8c19a418785ba171c7fa8e030a3626bc35f8c2f12ba2b0a007c3f30916171c40d80b7000a3e9c58f881d102a2bc48438a9b001e47646bf400f903a142c0078a4880eb01d44d78c9f185e2724517884f25ba3ca203ac2dd0a36171c86491ed244209ac03a8a2d146630bc4e58f0925ba4004820407581320b746378e9f03aa0c9446c894711d222b40c39127060e0f4c03a41d593920752249c23d0b8e417c16e90e70a361b2c35f8493115a3ab474f88d88a37171c9688961120210944d789c7145a380c0ea450b816e0fcc40d851e87e7122c00285c715060fcc57a84ed9c0609b21f9c005103602dc7d38b1f102a26bc64f895d145e5a7457a83db238105560aa82dd0b59067e28c8a8282ab206c05b80051f4e2c7c40e81552f1a28bc4d28c9f07e62c54480819f0bde000c04b850b062a28e420986cb2d51067e40d8b1f016e14645a2819e87e7055440d80b7000a3e9c58f978d07e628bc4a98519153637cc40a836f22a6216c27643f382aa023640d80b7000a3e9c58f881d2f1a28bc0468901193e0fcc20997350d7e345c555871f15450fce05b800508e90ce619c85f487932e4c7a242058792499a0aac0b7000a08140aa83f3162910062e38a7887e711d444b8033294a23220aac005040a055403194a510360fcc4878911000655ba1f9c0b7000a225c102815500c65294184881d32010c267fb8777058d081644b881b163e101420e8a431535055640d80b7000a3e9c58f93e910da28bc64f81551b1e09b20aac81d02aa54b4a5281e39dde2b4a0aac897103602dc0028fa7103a00ccb5d95630eea3fda019c6471d5230648044005816e206c58f881d00662c54184800521fa26d41028c1b02aa0fcc56b81e304d90fce0198309040a306c40d815531dd078e052952d121e20445418911129a078c73281b1228e363a102c81d061200144da889b00663a9c1f998e710bd07ce0fe91d6800b000c2918549000a079410280b710362c7c0f991031506293404b8ceb1b1d00160198ad7040a02dc019881b163e00142008a78800b08141848033016e206c58f80051836100452a4005840a2a0c562881b163e19ac16e8549040a02dc1848033162a207440984e32ece46fca6090e7135e1b1c3658945000a2c1458b8a6d053e1ddc3888a2b034a146a002cc0512ba19ac84191a9263208f40388005115e265447f80308a93081440d80b700662c7c40e840114fd147e2008b1e840b206c05b8b1f2206207440d8b1f016e152401983090a3e007c102889b162a08d464f8a2f06d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x403458a872b06d200148bf88950ffe1abc0a2472b8006024c58f8a4721ee369c5c88a628cd303bc57380050cd203748bf900d162a024c58f8a9b000619ac5c888088cd318fc54d8ad70006293456280ef15ce170437290fd112a12d43958c372a5a2a0c03786688e572a0cb128a688e47000c58e8721800a180c76d877b01262c7c3908723080a2174b3e4723924a180c04980051db61dec44a884306761c846ec90fd16161d4c58f8b1314d22a0c72981e505ba39ca390c093124a2254002860310863b6c3bd8753163e0de428c8e0b15362c2c5898cd32d8a29a238fc6bf18451bfe4d78c9f180a28bc6c385d7095e3232365c4b71b0d160e2c18ec88d7725fc7f346ab800a17f4761469d800a226c920468f8aa21eaa158c0150db21fcc3a4874709e213bc2b6825d8562097233eca4d15ea2a0c77b8e028cf3002c279881f29f10bc617893068cef001417783db2f42089caa2466d8e76001436887691f45197ea62887b183a5b74240406980d201c45b2464f802a227a325c8b10dfd19060028d828c4315847d34327a28a27741938c70804710c401141df8eba077c415438986ce350a08ac38905de18d4754825929720454233807f19d1143ea528b1b0c4219044128a09193618d42878ae68c8341bc58f4621a94a1d4c23185f58da61f143da870f099e131c31a887305023aa22d5c6471d5218d45bc948312d9095e3238ea90c6a095c336438780320dac84783868adf23444a04275879a09d4797439590be3ad42204131b11222441c683691e720df42fe8781181e10c409886aa86fb22440498005184a63841ca90ce840706c416e833f060626e44a287bf0405031e44b836907e2051408f8440817700143bb85ab06da072c3e9837d003a031c2b7937329f60c84a6294810e260a4426280bb0fb10df60e5877706da42047ef43098bea0df208ec769071a001461a811d061207d49b495348c1700144ea45f5939e303a184c0050da21da477c419183220c222f5c8b51a65178e2508b768a230bbc8d64175802a044460383ab0a2205d2098c59b0b3e04c21fcc12307f20c6a007c80f17a2326c00745e18da2201438845bb9e1a133c39c45b982c22bd22d9ca3f157a1acc55145ad912e10222c9c09712a6327c6c2922f154d14b64c188d88a531334294852d0b264bd4a124549800a40aa1b7c60106de234a1bbc3770a710f8e0028093206622241f193a9224514ee3bc86490f9e2b2a292c02b17bd148e0c787ec8a371b4c35c451785e2546a286c36b29e913d601d80371dfd128e44b837888f72f3457043df87be29ca232ca45012e25c21f1c005018200f4abc8fe0877b2a0cb57846486f7395c580437792ea2d22180c08506d6072c11841db949a149457341d39492149457141c38516076a0d6c1ef1f7d05e60e591b306da30242f0823082db1c54861871682a7072c3bc9078829f1b4c8b787148287217c3238c1882831b5436b852081a7001480b40d1835a0f445ee40c5837a281205ec09718b502de00a803701f218ac0a08179001602f40a980b705de343c0a794690c5218d431983e3094647fc70e8819010a0a040028c6906762f0c7ba819d16462acc19c93ee816f18d40a980bd02f2002c0a0862b01f200dc00a80c5016e070c32a814f0286053468782db0602074c5168c2f03462f0c0b684bf0bc603440698377003d0c060a981c3002a031432a8b1f017a18ac0a086011786068c50d829797ee5e320e1c0f902a6031400a8b1f016e02f4315814102f200e431486371cfe128c40c82db038605b47ba82970c0205fc0a8840500c63f2a14bc0150346286c5fb8f75163e179403081d305ee32ac14b8a7a83a70054bcb416d963e54ec5438bc302da2ad45828869067a180451785e5128e01841838c752789070e04f8601016a227c75b40c5818a054e0bc98e90a9e1b7ca3482592cce0a448c440c5802a18ac0a080bd018a56b409381532a76067668981a282a703140ce8f7502a50676543816d156a2c944348bf919c1054e06295ad17e6054c54492cb156d054ead688652e6221a47b78829141630bc46540c596460ce4590819d2a86465cc8740bd82f2002c0a0862b01f200dc00a842b1322070c6878817102a0c04a3481d30c6a18cc1ee8c0704fe02f40b580c502a611fc44e80150bfa20dc399837a82a7054c19d83bd06e617f441e837b98fe0dea1dec3bd034628845128c57139620a457b83390d290ef6590953b1b362be205ec42b01f20c043198c0728d209fc0e180390c5239fc1ee8179001600dc6878815102e054423e82b3016b02f405a85e4860300540bc800b0386050c21580f9006e343c40a881713220504315863528d218dc31983dd180e09fc79e847d077a0c049b4837311390ef641d889c8603050c23e8015006e0c0444e97bf08f50c0600a830106ea0dcc4df837b87d22bd2180c0151139081ea3e8e2e838710ac07c863328d2096460341a39eea212a0bcc0f928d200545bb912f085605e412c85d9051a4a5c10381c310261ea418081a30e822082180c17901f251a412c801516ee44bc21585d9252e070c40987a90fbe18d41da862b02961014b1c8079002a37f45e141c381f218ac5bb9469225e10ac00a8179029642b4b1c807903862c7a103c0f90c6a51a400a8b77225e10ac0bc82590bb20f8c1da862b0296) (ReplayFast.packedGroup 6 0x91e368872a8487174406480af000a1ffc54d8107031e024c58f8063227e2d3a0fcc61303f229cc1948a3883f3362c1fa8a3c820f21242e880af0126180c0838a8303f2090c54d8003149a5f9455842439092174405780930c06041c0fc8a9b18362a0c534826d210625440578093163e0d5cb7c41f9815e180c04985d1109203240838a83015e024c2e8851e82fb06c47324107800a314c0be40af83f20a1c08388490b72090c54d801515ce17042e88b0b000629344b78d3f071a3ce435f80af0c19090e0fc8107002a2bd41be8003044908ce00a8ae70b82292451c8a37131e124c52381e505ba439c4b088111202230473d95d7135e26f44d084e3046a09ac30b9069313208cc2ae8fe520ee292c46d8247048614d2249c2dd21ce1afc8df81b112c2238c40888c12bae13a449189af13ba2e644a689a1096e09ac383989913750a1e0fc8003020e1744143838d1e721dbc30642878006041c00a8af5044b076c55841f9800617442dc975e833724c47dc93d4826714c4136412995ce170411241078b721744094810715ce022c3b480c915361b440998b1e831f022c36880c9031d04ce7b985bf2605041e09485c1020e04cc3b486d1260504ce57a8b1f020e28b4617884b0cb617044ae86170abe213c13d8619021228cc4e58a2f1b6a04a43728133091a00944be84bb1d2a4e145858ac30a02359a099c107145e2694865410795ea2c7c32d85c10252066c08391a90baa01842538b1f10ca1f7cbbc97512d3a1b4c14f870f0e2a1ea43bb89ed06d20a1a083caf50252066c2e081070f62388c13e4107963e196c74f886510d217044258b3b1436162449b861902662d2447d8f730bae010e021810701c9066e58f865b0b8226844d289371442212c427817b84f6186408486170abe21a44328e9f026616245b5412982f604a42498ae70a262bd458f865b0b82110c0cd8a2f145a2694617895d1096068c42786170c32157c3c3810904f649ec7438ac111a21afc4b389011faa0b741ea419b95ea2c7c32d85c110d221947b984050fbe2a6c0cd89a1134a24dc51086170c32212c25481a283372c7c57a865b1ee62a6c43287df10d210142e081f9033626f451086170c32212c254c84f0a5e036c3d883b51bdd066e57a8b1f0cb621940fc87871e0a3a7c2e0819b157e2bf498c93770baa2d24254897512ee14e430b8b3b12261f04512827b109d066e782865b1d3e17047438ac10d7e4ddc0cd41f983f23a1caa5451395ea124c573817b0e322c7c32d85c10a26125c3c38ac713423c149ef4513945e2694563449780c6377c0d144938ba2124c06482cf9536428c58f412995ea2c7c2e8817b02522b9c0648b45059e55fa094c2cf163e170432d9771092e3a1c4d08c05134a24dc4e38a210c321a54425884f025209ec7934497a6522a8a167ca2d185e125c1678ae6892f174406496fc859f2c7c5168c2f03461e1c427884b04f6257451789a50b82196c30b86190abe042493d823b9d0e2b120cdc99911b105ee11d817b03350aee0378696833717440458ae7109201ec0be8a8300060b742e08a4d131e01bc5cf8c0d1a5e1bb4580417b859e0aec3b7823b163e21242e880050b7205ec0be86d92b8e03240cd84f109de124c43296790fbe1d242b6825f03e9124e001862e83371b6463f87470e9a0bd40cd87df0fea3f645eb8a9c859f08ec2e8807a857708ec58f88490ba216e4b94817d0192140a11dc00505760b3c2498af5163e174433480c915ce196c15d82fb0a461dec002837302f61b640c598b710822114215862f10ca59e43ef874709de144c5bb80f504760eb20bdc84902f5124e57a8b1f0ba219a40648ae70cb6170415d85230ef61a2422182dd1b16124c24b8a4d15fa182437f918b138e25ea344c2bb000a0b3ec5b82ce8cd32a6c15d8b1f210628b485142bb8a46174458f8005316e0aec0648a9b0b7216fc3348f83148e0b948c58a2c8cd34cac7b942bb800a62dc57a8b1f0ba22b9c32d82bb0c5e21a420286890cd25d7a344cb1f0cb65a72334cb5707b60bbcc0c95448c5f1744b0242bb95ce0014c5b877b15ea2c7c42482bb113e35ea15dc65b14720aec53942cf85f62c7c57a85b9059d148e00293e510922c7c57a8523113e3b942dc83df059f37a41674523800a4f943bd8b1f0ba20dcc2dc862f01162c5433486892606148c760969c8d131af4369975128a62a0a334c5d10116147a317c5d12ebe15ee52d8c0909962f12291ca3919a226bc6c74233802a08ca0c7c18f0a4615a413e4487a562009c7f143538a322a6c2e0841886830d4c04983410af62a6c58e88951506382c2438ad704da017457385c121ae2c7a243c8951c1601740498b1f000a17e4421836d090d0d4e2bd8a9b06822c743178ae70c7e09b41a983b705be2b5c2e0806f181515ee58e87230a3215ec6f191950c7e2b9c54182dd16022c4c1368ac515ae12d4360806f17010d0658e872306821464c778de30c7e2c5428c8a83232a18fc2bd8ad71bc62b9c34487b10cd22b140018895000a1abc3a98cef13e60dcc55846698126378c5739195000619a458f46af97823d34a968aaf149630dc9218a668cd3362c5234341963a1c8c54d8ab10cd21abc04980ef15ce000c58f89b514fa291c1a096f9012e3b72395c0050ffe1da449080aa8d5f03bc00280dd22fe)) (q (ReplayFast.packedGroup 6 0x19a678790b9075d199e36c87f30d31197e75c922288833c54220462f945e26940fbc1f715ad183636f879b001a0ec2304c0bb1639181e1aa91928c0749d40ec92548be31b849a944e9a2960b8c274411ba66a212a022c045023516ae628876524f5164640586ef198509368b18e28809309340244589810a56d22b9c6d5216915b615e88570a73321c12c8ea88a6b1c942f8453385c622b2298c6670e062192295c42d2a0108664469285103e31b485d411187c22234216811131c2220410c901882eb0f84837888d085a217c75486470c920a140ba4033911a00ca1eac27b12c6265c4f583d50042043c086852b0f8107461ed82ef063e0c6c1b281d08a57176c25a85808a4f353448a45238f7238ba28fcc6b16a904f609e84828a2b19242d5451397ee2d74284d191290d140627184f191aa48ac283412d8ef204b222fc3cb08be0b7490a44e98b962582260c2dd23210236046882a89771ef4455416580be059210ec81f11263cc410e8ce513ad12de1b2857a816720a450988f501664e621f6c085287a0fb428644a991561422251c6bf12921d8a242c051070f17fc1c3445983960504766441188222d221a8cb751145094e1b5877904a50c4608791b085a31de4645421f81360ccc09d838a842320a45048c4903c22daa0c9c4c129fd059e3b586d118f213343d88cf32a0a50942fe85ff0326302424984590f8a455c0b38211080a0c4440f87f3055e3aec109421182ce1dac3688c79032611648ab92970f8e1f142668c09284a17fc2fe950519e61ec4108889d043d059e3b586d118f21164266928d0f2e059a10fc119023e0c4410f8b4522ca5d02108c76b0da231e422c94250bfa27fc0c98493103e2e0c3f982d10112523c0b384851f11059e0c9876b099a33cc277816704221d2a10fc481043e120a188c6371f4e0c441a8884b04c7288450d895317ee21a469b4197a8d23e9a0c9c4cd126a3aa43b586d1284a17fc00d81670bfa5414266893519e631e40c98957038a11645c186b90f8e22740439297023e046418d9639032e128c176838104c602820cbce8b257a120c1c04167aa0a13343b586d118f2059c94685910ae5064e3b586d1284a17fc00d84cd126a33cc63c81931fd227b4005819728ba128e3b586d1284a17f4a8284cd18f227fc251874b09e215b2251c7f5103215cc39f852684870d9412144938dae1bea0eacc5702f60752243c6d10d6e0c04a5b4473a92e2dd21fdca0b12ba30bc425878d00950fd6a6282d686131b6440f830887c738141f143c780360d8e3ba85fd0a510d7e424834104120f1a1aeca0f0946242a1abc9c9144228bc75786931096213c84b951686a32c846b58a5086530d7c1b14287942a22fc5048b5d0822017c22a4243839644aca2d87130aee5314b0a84c1256505060a094fa83f30d2416e8a0b128a0c1450a88bf14122d7490098131e82233402090b683930b7488940838f9e020c2f2418f8a66185a0bdca13139628245fb871a825b072483c41298b962e8a083cb392e8103865588b0b012602ec3158b1f15ce171c1fd40cd812632fc58f40bb80d62b5a057ce930a2901ae00180e1160202bc08380bb019a04a457385d101922a6c36c80e100d6024c58f812d1eea1af40fc817b13a6214437a417b94426152094c0e11602038405d80cd0db23dd44258a21134a04a2035c0af01262c7c05d80cd0db204b407081070ba233bc0358ae704862c02066c5d1011603340578093031e05ec1b48350831f03842e8808b031e2b9a0bdc0af01262c7c2e8808b15ce170406680bb0d7a4e945168817109e0ed418d8061303246a44d088c105ca2a6c6278405244503862e880bb0da2022c57385c1015e024c58f86d3025a041c335847324d902ee0668107015e024c58f85d1000a02ec1b4957d11360384478808b15ce2c540bd8a21193e19ac11a417b909e174406680af01760da444d80e111e2022c58a8ae70126041c002957d163e19ac1ae817a81c32c0400280af019a02ec8068753020e55f41b485d101262c7c0708ae7162a090c03187872612213c1da8a4d158a12d49aa866b0baa1afc37f89a124764f7a121c5d1162a2b1425a8db324d9038605d80cd015e024c58f85d101c204b40fc40e19136022c61b80c9000a45fcabe83692f2608ec07086a50cbe459a0fcc5d101920334057889b011630dc002900d0ea655f41b4810701262c7c7ba81f913a61a840d2823b076a14ac426423b86420c6424394c483f317440648a9b015e024c58f8a2f16a9063e51089a5160204a6083823a8237010419940bb815e024c05d85d1163e000c5808a4d156251641a883470192025c54d8b371fce0b94360895112a62c4c84e8a2f0fbe2ae205dc0cd020e02bc0498b1f0ba2212405d811b207e1da48358c8109b62934558945906a25594064818f1a722a6c0968b13193e0b941dd878b27d9046e00180af012617440458350819b02bc002811b11360ca4057811b1136024c58f85d1025230dc04580cc825302bc0fc81070ba2024c58f8a831ef62a6c0648128823721242e8811a82f717040578093163e26f45108a2f02f6212a0fcc24315ce0a1c0578093163e00143ff86a303f10a1e12181070ba202ac14343298c0e3f22143cae7020e02bc0498b1f0cd6000c8eb4243820e1744045824301571b443b480050155) (ReplayFast.packedGroup 6 0xe7c1d480530fbe04143d892710af22d64016828b0242041c315889b027a03fa090cb1d020e024c3158b1f1bc20c5c7e54107963a16e43288de1236901e6029810500f21e6494b83ae80f30014082805302423dac083818900f217940a885f9034d05460a882bc80f3130c03c802c834f17f4002849d15ce16e47b580530fbe177432885450bc6136c2d084f90fe62c7c75c88648313001408280530242041c7b582ef00064ce20a8c85b1d5209641d7414d800a3dac02987df140e2b9c0498b1f0cd605344a18bf710c90536177814d02a20cf45414151829a0d041778d8d150505360028c2b06820bbc16d8a7301c2032c3368a5915560cfc72041078246041a0a3d18d2cde0cd2083c10500a6041c3d19270820f0014082805302423dac08385fd028e04043fc84f90bba12820a3c005020a014c09086df020e180415985f90f5a122c7b5925d0d0e051a03ac0751a09051e2ee811f0bc605445dc4107800a041402981210dbe1eb4245925d004e3dac17787df1ea6041c25f8ea9287a047c2dc8147029a2c7c3438151007a1fd443284eb15890536002810122d611bc75b883f1a7a1e020a3c0051ed60bbc5738053012221e40a681473112140a0a3c7df1a0a2c7a090cb771b92310203cc81716ee126cb3340538242014c1ce8b7705de205c082848b04b2051c03c87a7168215140168f530bf214e428140798242014c1ce81050ada014c5bb81890932048412f81a7007a0ea41ce82ef102e00140828f9f09160964a1e857900f200b42fe8601023e13e415981510d0e2e2c29f90ed106e27e20c4c1210f3a014c5bb88171f2a128425f818900a604841ce81050ad9069e0908053073a04142b681210f62051c0298b7705de205c002810509162c7474b8f87110e2c7c88186ad1505051e0028053102e0414090825909162ddca1e81470c020acc86786870752097c0d387a70a8a152c016987d0079069e08281a7000a014c40b812104b2122c5bb943d028e180415990cf0d0e52941d4825f0f3a15e42f1802d023e054401e84f3053e43b20d3c05316ee529474b4147a94a3a5c03ccf550af215ac3d340758bf2025c03a8a3880a704140a383ad076a00147cf8f6b0242122c57382591d5250f458e807900a658e40488267110e2c7c350884e8343171c8a185ee80a7048412f8079007a00140828f9f091609647548147075a50f47b5971900a6177c52790cf03421a1c0a841a1800a11c423c884280f300140828f9f024209647548b1d028e0eb4092802d076a3dac01c81a100c25c6403c8a83149a0b7421c41a18c6a58e20a3c121000a04147cf88190db21e946488f6b0916097c12c800d00aa0e8407a802d24a600f4754943d0aea15c42f285fd09ee169434390cf0a0504860828f9f000a04840a38817309e2dda0a3cf6b2bc60eca090c12100c204140029271028e00b40d0829116b20eac1d78b1d0ca2205c17790a501261ebc6158b1f034e3dbc21f41a19f3e321c3d492ab16f2524440b86df00aa293a090c121028f15e42b587aa824304149388121294a524432883ab0bf22ddc74b85e4824300140908c411e263a5c2f285f90ca10486082802d2c3a205c36c94b908561942082c005020a0e941d381471ed605c4af1800d024218640d0844d16b2191caad868e834304141d38171000a0e947b581470242186400695e30342556c04986510a8215e43d541a1824204141d38005074a3dac0b895e300aa00340a38619163a206436c839b2b222c7c68087ab0f6215e4016828f063e10ac5418fa90d5904860028105074a05c440c86bd1ed6578c573805507361014aa28a8305ba171c4088959024105c600290ac820b0014856839903421014082863f08e9041600284031ed60e8c36f8171080a2c7408287af0f5a1f7c30c87b1086a3f2c58f4105963a00142018f6b07461b7c0b8839903422b9c202849b0a96564458f81050bca018421fc52f15ce069c200866b20ca488a082cb1f163a0e0c2fc86010b7221a41318a2f1096254c3d884650f520f7c3ef92dd0209100e0b88399034200145bb8c41087e1e941d8846108b6100a230c85b0579116e0498502887f068421f844d012605c41cc8502889b222415e443f88065fac754440382e2001462086d90d7a0e640d08405163a10ac2018b1f0b721a7c13195ed07bd100e5bb80792c7214940a58403135910ae2d88b1c82e30e640d08ae7080a00142158c4102e21af4230845b1d4a10fa215c42d163e529458e947503422b9c0028f6b0dbe152c1d187af0f5a1f7c5d785970f623dfc57a85f9113657ea0b8c1a1294a10ac1cc800516ee5d0462083b10d7a096422696390c6a00b4050800506ea180461587e502e23d5406c851d09a518d605086011b211136573840500f210fe541844d14990e6600282ef1ed60e641ed97192a890e6600282ef1ed642b4bd08e2d2e3258e40a5843f0c3218d412c839924a518d670e87ab0af24aaa30cd16b23f510fe3d28e1d0ad64aaa0d0c1a128ea153431994690c52524412c8baf0762205cb7f41a1816e0054202843f23f606822d8c0e11505068600a8b1f0c6a2c7431594692f9e06841da9411109d156e3bb87710b61100e0928402820b196c2e3926d1466244c30b86191396341434a8693020a32d42ad906c8d43288464f922e8d132bd458f865b092d))) (q (q (ReplayFast.packedGroup 6 0x104c0508a2f12a6327c05b8147001a3dd41b78053003a630422e80632f76041c2dc8078828f00347ba806b0826218402980c915a62c547908fef14ee5aec00680532ffa032400292e916b5041e31585f91b6a254c2098053001a00141b787d30d620b141399128816f104c65980a180a60034ac14079993e254c20982351776203c51b8b9314910196006810680a7019405080b70f6201e40298769000a059c13e84c70da2178477c84f503e901e60a380b70f6202840068f75163a0d04775807910bd051e00680b7028e3dd458e82b900a501e60018078828f02dc3d880a100ca014c00286d102ce1da413e8711098e0a342f081ce816f02dc02980a100ca19b209ec2dd054d02de00680b700ba02840328053027a000c1ae413d95ce04866778104816f02dc0068b1d0b72048400a81468243014c090890b016e2c742dc800d027a22440a3c497163d04f605b80a10a050486050800d00ca33bc090801501e9048603280b7163a16e400680a100c62c7c4328a2f13a633bc5898a83095a2c02083c689163903d60828ae6816f014c2fc80a100ca02dc0b38247065e4d6a05bc0f515ce00340508065016e1d4c082ca6916262a0c27f8b00816f014c2fc80a100ca00144228921065d028602980a1016e03063158ae6816f001402980a101ba024c58f80b72f1a28bc64f895315622eec13640b78142024c3358b1e8143014c17780a107b60da427d40a180ca014c48682ef15ea030457380b717661cec21e86db0142268a060c61300a601944868224813b380c51e408f8b7237da032c053001a0014065877100ca146417791b302f20db45018b1d0bf23dd4144801d0b72023c58f837d0e4e4daca6982cd156207641da81db148a21341a39168811f014c0328519236617e43b880051af60db443085b5113d01963b8805301960014032844312423df41b99283141e47a458f801d011e2bfca348075801a2c742dc806300e9023e0298065000a1dc41b99283163e00347be8b1d124216e403191e90886032c144807580ea2b9a032c00d00ca0a240298771000a027441f85f9011d019603280530ee2001404e883f0bf216e448581ad019600344f480c1020a2c7a060c6d100a6001441f85f9001a1c9c2b08801139e06fc060827d029219a2082c6d1003a2f4cbc68a2f12a611941ef82dd028e0764a788ff91bf6070cb13409d80a6032c5e98771001a02740498b1f00c603d41648a2f12a60414368816713e20074a1e81c303b2051c16e8a391ede4812082c09d01262c7c006806301ea0b245168c2f00ca1e7a07ac62b00a50276032864f011f014c0658ba900cb014c0658bd30ee20034002805d0c7e018c0328889163e0b24517895308ca0f7c16e814703b201e436881671ac638f4adc8cae80f3222458f800d00c601741648a2f12a611941ef82dd193e2b9c23d85c71c0624043608a4a80cb003402e80530c7e032c5e9919900f2023c04e85611506014c16e88610ee2003402e8ae70c7e07f438c838304da025c70181a1136e1af491488f712b21a645bb833303924d0c80c8489031a049c0f5891d123e22a44b480650726109a04ec00d00ba018c58f82c907be28bc16e859304d9023e32a862080f32b9c0068af314f62bbc52282dd0d82025c34f81a1080a19547f08fa680a72b5c0358341037601e456b806b163a22242b083411f1e003428c80c900a60e541f5800322b200141bc8f85011e2104421876f213501e656b806b163a0d04064800d000a03d403c889707c20e5404e821480f32ac456b806b163a2c7c00680630a32032403c40f5963e2b5c0358b1d1efa2ac456b80c900d62c7428c800d00c601e6209862f10cd014e771837911e10036029800d0681014e0298b1d001b01ac0068ad680a700340dd80f5001a032403c805311122c2c3c8810080a700340648519163e014c209847480a700340648ae7163e067c16e8079020e2c5407a8eeb02e20e0c5528aad14b208f436c918f020a26bc5168b8f1572136c3ef8052820b2744602895d12c2361cc4c8617094e123c2ae827d20ee2aac82786ff132501e6083800d019203d4775851915060b7403c888910be0ed40824107801a032400286551f4e39c44448bb5110501e638c8ae7163e01e45008a2d2f1904162dc80032f3903d628c800d01922dec08280f50cfe110207ac00d019203d45ac811916f61e641d78405095503d65bb848905b62d640828119001a06ec0b88b7b020e146406480f5024201e45c58e71074616a4ac8412196ee21741d194750a961eba07acb7702e22dec00681bb16b2046409081070a32032482e849f0f5e097c1d191010d1a03d2090c25d1d160eba083c8170c1904160068897111214640648b1f1f5218bcbc640f589122c7c57380f531de01e207ac05309b6515c32f40799f4e2c5458f80032f1a2f4c51789a512a6327c18a81470bde417c5d34053800a56bc3a3400d80a61f7c0828005215a01e40838b771882003402a95e301ea1b643d0916b0756048431f943d07ba58742154121876a2c7c7d381210c8e0ffa090cb790ca1041e03c8105000a3dac1d4927100f200147b583a90dbe041c3d685450a5e127406d812115ce014c3ef8651089a2c7c7d3861b25362192090c079000a3dac1d486df020e1eb424d82ef0bf21794030814d2671041e03c80051ed6) (ReplayFast.packedGroup 6 0x19458f807900f6003454d841d00ba1dd434e80051ee20dcc80b8b1d00d616e45208ed717ce16145738a770af6030a03cc06500f2022c58e80650175022e58f806500ba003454d800501de24944178f7d12e501e602e80050c1220bc390990101162c540068a9b05ca4c7a03ac08b162a003454d8a4103c634fa032c05d001a2a6c002806500ea2af40498341113630ac06e85f9163e210c51f93d914ea107419d908325a501d602e800d00ea242c507889131b501d62fe805d00ea0dcc1ba801b06c61ad402e85fd00ea00341b4837308862a6c58f8af506822a0c5858a690782080c580407580ba00148c0884280cb058402e800d153601949ac8b1f083a21a45168c2f158a017400282b70b5a2c7430093590d2200343bd95711b321e3a032c69100ba003454d800500ea2b142fe807901de529444b8dd912160384202841d00c90386348847480f317f402e800d15361a4458e8079002a2b9c79c867c816f1afc5244079801a2a6c58f8a4d012e156435d407580ba0dcc3558ac480cb40cc58f405d956201740068a9b00ea01940708b1e80cb02dc03c800d15360edc032826c81c300541de407980ba2a0a033c0671fc901962068ffe80bb000c03c80e100ba2c74032810680bb003454d80b701c204cc03c80f500ba0074c608f7500ea16cc2dc952d09c62ac442482e5080e0eec3598e7b0e8605362e3822882672ab43598a4881eb038405b80f5002a04cc0e98aac826701d4070807900ba04cc58e800d153603d400a85b9227608d40c189ae826701e4070806501eb003403c805d01c25eec380405d81ea01743ba800506da280c7728a5b03963c6c0a840f58036017403c80e101ea0d7c032820c81eb117403a800d089501760708b0b00f20174573813300d62c7403185c101c254b40068a9b000a0b944808a2f01ea3b944448b55163d03d602e8ae70266170403c80e12a5a003454d82e51022256471c405d80f2017407a41338c2601e40708075001a00140998a0314822c547de90ea826729a40068a9b2d5e11740068a9b05ca01e40708b9312aa2784a96806306f6357203cc14d15ae03840a6808b15ce05c403c800302a20564002818d1dca022c0a8837b15ce06342e0800d15360b940ca81330caa1904585818915561c7c52c41339616170405b800d15360b940bc89c9026506560068a9b05ca2b9c05b8b1f168a196c4348b0b02f228ba0c6c5c1016e003454d8889163e196cc808fd482e303840a6808b00f2000c0a8815915ce01d40068a9b000a630c22e85c11dca222458f8fa71faa2a5437f86bf2da101e60b88003003a0534070808b02a201d4c6082c711123e9c03c417181c205340458ae702e217040068a9b05ca06345568aa32d0e2aaa0c6c07501c2000c0a6808b15ce05c41a98150831364044e18a6882f3254c48086bf2ead05c60a68ad682b300343ba895e82a32c7403a806b001a2a6c5528c3f144a272c05b8a4102be16e434a414d800603d400180d51112041e0068a9b163e01d45a289b32afd01e658f800d168a1174c66807881eb01d4006896e81c3038403a80f5162a2b9c0068a9b08322ac207ac00301c2005458f8075016e05840068a9b2c0a4122070c0e1002a2c7c00680d7016e058454d89b320910386070800d01ae02dc54d80f501aa222458f89b3198d03d600680d700ea25ba070c0d701c22b9c2e38075001a2a6c04b8419147903860068ae7016e01d40029221193e28bc070866300c649b47038b1e81c32b9c05b9221136e25640068a9b08ba357c55840b780ea2bd203cc00d15360b94939893f1fcd01d6001800d15360d046f996c712a10196006800511120f8a029c1dd1695003607080f5163a00340298079016e16e405d807500ca0bec8af800314d2475c58587590f662c0207ac07900ea0384032800d00ba19c442e407980f22ac203ac0e10376038403282fb00f2003407a86010bfa00740838ab106e602dc58f80750e66156c57f9468820f03d430080e100f22ac41b9889703523baa07ac0e100f2014c006800515620dcc4e08e5b108a1aac57a87530e8903860328053000a0d04070806b113603d456b83731fe503d60a3862b000a014c1a0806501c2051c490875305f600340838f7501e9041e5738053068201940708147020e226c0498b1f05f6239c534866b03e5051e05d8340820f01941a0806b00a603840028c2b15ad019603c8ab100ca2a0c1a0806b000a0562066cc9f2fbd019603c8ab1033e02dc0068a831e9203340e580650e662b9a066c369000a033442280530b72003405b98dc819b2c7403580b700a600340668ad715ea17f41f440cd963a01ac33b8ad68193065434d40b780a60034448842d0a9101e603c80c9016e01ac1a08146816f2b5c03cc0b700f2110c029800d000a018c083814d0682038406685b714b9053603c86e5001a041c399814795ea000c0ed4107801a018c05b8079020e024cc428b1e820f014c03c8e57001a018c05b8da115ea16e4534826d22be357404b801515ce0a844f140b780a62c2a03cc0790d022c7a050c67f206501e600680790682104c58e851900ba11d203cc413014228bc51a894712a622fc03c8a8305ba0cf48fb92752716480422f81e71fde149c0db4079882602845178953193e02dc0a3800d1eea014c002836f00f2280c1e340798886)) (q (ReplayFast.packedGroup 6 0x13a0eec5c1031d076e3aa8468807700ec33c41d3903e0ac20e7ca9d0bb102e61b280b8839300ac8ff40778da201da0e1c6d3143905be449816e837f0fc46e741bba52e3bca051c88d014506de36c87f6835b0dac22c41a7967e01720cfc2f50a2906563e4843683231b44105418d9f5604aa0c4c62915cd000e00195ac830f000c0c34183800616620bcc003067105b6001816c82e3000cb51415980060aaa0a8c0032165051e0018462826b000caea413380065222098c003070104ae0018a6a8243000c57b411d80062aca083c003114103d6001860e81df000c44e40e18006228a06ec0030c21035e0018a8481a7000c41040cd80061e0a065c0030ef9031e0018b028187000c3c240bb80061dfa05bc0031651013630b861d026a0132057d14b1746103c19b40ab9416012ca67407989ce01e447940a1815e1d1a049cfb724a902364b08a011726173c48c408b8ec212d4714407b8eaa348a03cc2a30fe101d636186c501d1019635f85c71352138c032406b858235d2033c4e3011901964b0832680c7000ca5b821b156501760018b1a802b000c60783512a0100360018b212a7617b46ca8d5a800b17fc294400380ba019427e8067000601ac0318005163e2244941811d0261001602e8003002a2b9c033800d00d6035c03a800501ba2a6c20e8869145e327c03d8075001a2a6c20e8869145e327c00a84ed15cd018e031800d002a2b9c03a8a9b04da2c4c4e68b0080c7022c031801515ce019c035800500ba024c3b48b1d071a2c7c12880791efd00560338003000a017406e8af500ba019c001801500ca13f458f800d00d6035c00e8369153609b4a3480970d760d2c534877119b901e603580030f623dd4263827c80d72c2c032806b04da01e48da8ae70b8e04aa03cc00500ba019c00180dd0b7201e2049c0030412019a045c00500ba019c00180dd15e901e60068079145e5a7203cc065000a0174033800301ba16e4066826c80d709b4035806700ba000c0a68b1f000a0374032800d1536138c9ae8af480eb001402e8067000603742dc406b801a2a6c03a8b1f083a01aa03ac00500ba019c44880750d7e1b8c580407580ca138c002805d00ce000c06e85b9001a5af454d406b800a0174033800301ba2bd465180648007000c02e806706d2001456b806b163a225c39e83f100ea034c11d87090d0901d65808067000a017456b806b163a1cf40778ae70b8201943a983f106d24d5435f805d01de051c0338b0b1efa031a033c075028e017404580ef00ce2c7c00680791535022e03a860880cf019c02e928300ea019427e80ab01160dd4354408b80ba01d403284fd065a396a03dc08f148901e620e847480eb01d4033805d001a2a6c002807b01961dc49418f7d12422c7c9ec8b1d083a01e42dc826310d21af436c95a5145a258414483c1080101ee03a805d001a571c58f801515ce224403d94a502861ec403a806509fa048203dc00d000639da03ac06700ba1da4368806509fa091c00282b700ea225c58e8891163e01e62dc8067001a2a6c0028f73145e28b44a98c9f210628e415a8f9880eb019427e806700ba091c0028769056e23c419d800d27b230d43688ef903b201d403c8a9b0116254403d90830caa3e9c10c8b1c8117019427e806700ba00143b488f10676003461a86d11df2076454d8ae5023a2c7a03dc05d001a2a6c4a88953210628bc58e94a50066018c6d88b1e80f310ec2008a391ed235fa03ac00500ba019c3b48c3500ca13f43688ef903b223c419d8247001a2a6c00a8b1f083a2b942dc912480cf01d4259806680eb019c2dc8a83002a01740778b1d163e003454d9083145a5a72033c06700ea1a4403c8a77001a2a6c16f8ad300ca017458a8fbd1a2e26bc4fe896121062b540f18b1d112e064203cc0750d220174002807b163e01e4a5280a080f301e458e407b801a2a6c20e80e100e901e603a8ae7161601940068a9b247e3bdc541407580ce2b9c032805d000a01ec03a8af501262c7c03c8a7714fe2a04200866b12421b1c3a9868a80f7460402e407580ea2a0c03cc093163e0d040338ae700ca13f402e800d1536001484189af0b8e19ac03c8ad3081208d203ccae701262c7c0068a9b0682420c4d7932500c901d60338ae700ca01740068a9b159e29ec57894a50b8e2c742dc9083135e345a033cae700ba01ac58e88970ba200140338b01186a0b1c2e88ae70b82003454d8b0b03ee2a0cb068b1280cf01942e0800d15362c2c1368a8300de1b22032cac500ce017403c889101260194002807b0ef61dbc0458e6129762c7403585b900e9022e032807910c22e24033807b0ede1dec02e800d15360014304882f0176022c51c8d591a7d022e04980bb00ea365c05b8a4480f70174448808b017601ea045d04700b901ee0458861171201741c688910126005403d8b1d01860e541da979c81870174002809310c22e241c6807b163a48741b9808b0cce01d45ca80b79b2e08cc05b8a46811721845c4805d071a2244049800d153610ec4c08a391a7e1af482d860b1ab1019e02e807901260054573886100ca003454d80050dca3dc43ba838d171201ec58e815915ae02ec0458a39150234fc6c786cf0d9a26bc602895d1b0e175c0c780668177024c2dc408b95ae365c136407b801a2a6c03585b9148229dc77b8d7e80f3) (q (ReplayFast.packedGroup 6 0x5c62c68d0a81cf041c15e40d5994a2aa205acf6f24450026a598008813b488c58f401d96022a6c5898a4d05ca1b04219400980ba069c00e809d001202142ff885904120c7c2c481a5046e18fc75481c10bca2e0c25384bf030608a44168a0b141225745ae8c9b016a039c9108091033d02d60c182730d7a55da04fca4d0b722832004c09d01aa215c12b863f0c9205fc10486471d5243a400e805d034e09541c98171102e2054a628009016a027c2248f130f4e0a0424f83210262349c13e4255813a035442b82571d520174adf86df046e09cc1bc825484e70bbc075916b19a9027600e805d046e082431f809d010a17fc42c848526a2069491485e5094e060cabb409d813a08dc104801d00ba069c7548647073205c440a94c5097e09cc26a827d816e0dea139c2730451027611b863f0c8e0824114801d00ba095464d827d016e2bd415a809c84fb08a440f843d0a2e4dacadf82ef06b209ce139859b0b3a616212aca0905f108de00e805d034e08dc42c858926a208244b290e904aa513458f4255880a4adc5a241cf84aa25b40e78006846f017417c8a0917ee01fc87441fb85f228245fb807f872e2c7a00ec05d034e3aa4104807f0f9a0e540a3801d010a0d8c061882d14122d740fd8817102a0bbc1b78e3883f701740d38209072a051c03f8ea9003a20b45048b5d010a0d8c5c18e391d5200749a88281072a01fc02e81a70412051c3e6882d1416257404290e901d607248b580db0f5614bc2e3861c816b18fc08380d480ff08241ca801d010a3aa41b180c30c8e18fc2de81470c9243a402e81a7105a282c504895d16ba326c57a807f1c72207c28b80b5102e24a463f40b5903e145c042915126d64b6436d80b5033f58e4065c0db191101fe17781c92c3a518cac8843510ea21dc07f827d1252169200ec01d041201740d3839906f900761ca805d034e08240a3882d14122d7400e83730412192475490e905de067c42a807f2b7e0da409980cb03f608dc13f8e1d256e0e6e21a80fe82e30c7c0e08170873308243238ea9033e0e4a1cac20906eb43a402e81a706e905c60b8831e87270bbca1b8171838e05c21bac375163d0e3655f923f15f90e06801923c811b2a6cb5782e501190df60a3837b905a28241bccb5d06e5002e005912d01fe00dc78781ce86eb051c4168a0917ee0e5a1b9cdf315350dbe08087f301410db67b59719063d0da61779207087a4daa1b1c3f70a1904ae095976502390cde3398336827704ec990435f8cb638ea18bc3171d510d7632e8b4886ab103c20841f986aa285445f820503f10d6625f84d484fb15ac13e4353902e1b8436f8682841f072c10785ba86a30f6c113918f28ea00f407c8c4e869b1b7471842d185a200121a5c3471bfe08f21a3c8170dbe099c1d8423d84b2599ca3a823d180d0d163688e188687097c3fd87a8868305dc1a0947506660f747064341842a0a7c19942278db21fd4113433fa14e4cd219ec20b005906d637a86fd0d8a09dc0da43398846109483e433789be17ca189d47508fd0a4616982912fa1089e10a87a6832f060c1a1834f15061214526418d8b8e49b474f895b254a4184296415385f60d640c640058a760012096d6f100b900163bc8339284a017419c8ddb00c2124c40b86d500aa0cf4002943d025a0a1414887b10762054c58e8a83062656ea002c16702a60cdc02e8005044e20a40968196867b054cb78433982a60cdc0b380050bee0174113812d06fe065e58f8a0917ee065cba8422780ba03bc3d89627252e0a2c113882900060cec8e94227963e282c5048c2f17ee212ca9d975082a71de42668153165e205c1138bbd2c4d0cde11483390b8e0cda19cc16716150cde02e833715060b745148b12866f0014186805c800b1de40b3801900090cce10d822500590ab607f805482db222c72f8ea7051a00ac15686d1103e0c5c0b68e8309a10cbe18d831f039604c20a4d199103e08a4324864710b60abc01d8573098e564413989ed075e37e407f8149110d0cb60f2949a864f1b54263870e862f1b443b69760858f091c163431586360c64187d81905890bd6a8682f085931b5440c42c7846600b2162ce1d3002032215cc0370192073a125c6c1049606ac0f388da856f257449c90ab01be3d2a15aca4d0b722bd4506805c8567022c58042b194d21d9c56241b791160ac200ac81f036e0052158c81f08e6220a156c76b0da21eda0fac25d03ea1ea43d7800b0f96166c136408d8662079c138808c80cf1d6c03342ab8ef21c5a153c2db27b20f8451842a38b8e282c1fd87b9299d04ae1a48345025501d640580748337195c0cd411785ba045a000c2e100010136407804c801f203400740578cc2015a150c76d090d06a631f81a8814f224c156404f804e013a01dc7fd0075022604480a6828722340a141bf911a06fa14fc02732150a26309864c8013184c00440078c26001a07fc61301fd09f6309855684e7184c2aa426d8c261542133d5e315cd098e3198ae684a318dc57342478c762b9a11ec62515cd03ce0798ae681f303e4573423b8a862b9a119c63915cd08963188ae6843718b457342158a9a2b9a106c54f15cd082e2a38ae680eb203403a4117867a045a032c75700c9080e1a184c083ef20341e441df869a077a0f9c30f00b907aeb4a805c8353215c0d4404f8522) (ReplayFast.packedGroup 6 0x2dc401a413d806a02343218af481cf00d40468643045221840048ad5159e2a941a48829142a22fc50989cb1412326c505895d18ae2e242a9865704d648f491080e719121a4c30b80990afe14dc68488a9115e2d241aa92f304e2090447f82c311c20ee4072408d960205340a482fb00122b5c558803504522bd41a48b311426272c5058c05142a22fc5048c9b16ba28444f0817f0e321afc046813c82ff0d242e08c050baa175c4ae808b02f3170454d85b905ca41fc24a9476829b2c0455880b5006a053411485c105f605fc5988a0b142228245098c0513c2272c2eb8061240e06940bc813d816e17042ea85d70d96022c0c286eb1616326c2e086571c064f540738beb20fe04f20c2c1db161505fe0a48af482f300d41778b82829b2c040a482fb006a08a40048af515622b5c58981a716621704360891b1416284c0458c050aa6484c4b089cb0d9617540a684af133622bc2c088eb16bd05265808035045200244458bcb15ae17042ca815d153619ec58981a72d920524360894b13f625445058a6903b220ac3a980b7028e06dc0bc87d705160a3c0b4837282f300ac90b880306e505260a48b1282bb19ec11483e705de3a9c1428bbd256e387421a80070559055e32d85c114162824509817b180a25745fb93df139635f42ea86171d3e19bc246837682a3163c2f5414d901e21aa021c5c1180a010a0a4c6c1058104f62d7807311da267a021c95d0bae010c81e4139812e4c5a01ac03500b904963e28bef024a1b4c3d487a705063aca01ac035156104d61238233285500d69308035024326ac58f410783621704360882b027e282c17082e313a230143a786f922c61704c4c40e98f5a09b414689ee81c70cec096945b0255031e335861e816b002456b409f88ae4ccc22a4035963e00d402e409b8aca361a01ad0f1034e5164a26400b87ce0bbc75390f1177a073c00585210069011e33a809b071501165628ad7160212d40a388bc8083087c7838d0a806b5434c0c912c8013017455880e9006a010436987c5008e027c0048a830452000c2e88a9b05be0edc4148a0b141228544a2893916ba22fc1828303034a427c2b984cf016a2c2cb648044816b08a43f981010f5209b411f859b14be0e3a020c09f0012011c54180030ba203a49ec82292d922a6c58985c70081027e00480470c7e000c01a80b5018e059c3e286d3099a056484f81a51506209c8cc80df10de2bd4505894519220b6c18380611bb617fc04f40c781d200d402380b502ce13f4004822900063aa41348b0b1052284c4e58a091936282c4ae86570b8e039c5f086931626063c8774083899a17fc04140b5806a002402380b501be1fcc06340df8da6335475440b5958a00240018047016a03a44148a09193608a491f8b0a816b011c0048035016a00d442b9198818f1b4c8cc8ea9018e3354066886f1f5d031e36987c504523aa43238259053e572c6ff84c704d902d615784c7068a0522023c0470c7e002455b80b51552000c4148a0917ee43a432d8f78816b18fc01a8107233102b61708532808f18fc01a8b1f020e466454d840d001218fc0018bf32c8500d602e8035160101160239201008a07da023c3b705be251449c8a0112c234a418295cd071e173c30a80df030a367445788eb008d00d655880c700124f64056863f000600d454182290ba202dc4138a0b142a251449c88bf15ea02d40718960816b1afc3618a9702ae5c2c1db80a5040a02d208ecaf1169a2f845008e14815b2c0401a814d015903a631f8af4815b0024063803527b21c6431f8003150608a40568ab10e3208a44148a15117e282464d8b5d0b722a6c7d983b7081640c41758e9b01320a6427240ad9052285445f8a0916ba282c5548a93048a02b450c911f076e40c436180990532192a020c3b71052282c5048a13050e07e44a289390aa6403c5ae89cb03fe0c1469a80410491038e2e685cf1416251450a88bf15365b24c1c82051e8204f206bd2550fe607bc0618746818f031c02e40d583564bc2063c63f0012000c4148a09193600d411480c71506035c57a8a131396282c55880e7160208a42e385ed09fa0e0c06a80b716161afc27396ad05c6264a06acb0109b61c9c07180d51625038e40f822901c61fcc36c92551a4e07d2071cb832a022ddc1ac854b2b21035e02e8ab11602002431f80350006051c57a80d7104e282464d83810451035e31f80350012000c0a380c715ea2a0c071881f104e284c4e58a0919362d74505894513a208a42e392210276447c07380d717061b6462082db0912181c4b08099081e01d445481ff1691039e0ae8ccc81c7209c50a88bf1426272c5048c9b16ba282c10289d10452171c91e911f09b6180c06bc2290b8e2b1458990c920021d3c16e91ef01d1031e31f85b8806b00d458f40b5ab9a038c09e4035801200d406b811d016a2a6c1db840d05be18fc09080c70ba205e48608fff145e28b44a38939026a43a496882b701c61b0c09e40b5816a2c7a06ac6c11d1102d631f80e7006a054400480d721d2171c31f81790272047201ad0e9001218fc001882914122fdc91180d50012000c4148a0917ee488c93682a510c6326c505895d06ea13f405a97710b8e3bf409d911f189200d44fa818d0f0e05fc3f7418daf0e5cc42e38f19031903565fb926d10c603520bfc6bf09d1))))) (q (q (q (ReplayFast.packedGroup 6 0x452029d0e9008b002c0228af515ae014c58985c10cb62a0c09688290c3e0b74505817b0aa6403c01a405380162bd40228ad70f0e055c1bf40459506014c005804315ea054c06f8003026a005c32d82dd008a059c04184cd22be21c40ac40458016010c57a80df162629a432d8ac50562364c71d9525141628243f487e7084a403c64d88d9008a171c2a988ac80a7002c57a804300a604b44148a0917ee02d450f4135801629341a7815b008608240058af521d204765268a831a8a348206fc0530bea08243a995c721d2037c3ef835e822b1b4c11e8215053d02d602183170fa25172029c6d30f8a000c74883170a1d010e00580030086014c58080b501022b1409f8ebe816b0514029c04300062c040298b130d8202d4040911b2e662b140d28cdf15ad02d6580805316261b040968a8305ba02d4a3b8ad6816b2a0c58990e905ba2c0436080b51051014e58080430006014c0408367022a0bbc88d8147158a2b5c67481a5096a018410b8cde80a72c040968a8305ba04d4874811d048e2b5c0c1955114d2014c50581b116161afc2e941358f0e002c541812d15ea261c41485c7141628240748bf716ba1f6c62487190406342a029cb5900061b641138233047a00b2021c05300863e5c005813c80a7010c7cb8135162629340c18a691602002c6aa8af514122fdc7828c9b16ba55fc21181611c763e646bf87e70bd217242e58052826b002c0a7814902ba32dc09a415d8086060c0a48825141625140ae414f8086060c0a48825141625140a7813502bb2c045348ad7150605f4526413580060f841778135048e08cc016825929723874233904c829f010c0c1800b029220945048bf70f0e59e4434840502ba053c56b415d80060bbc5ab94b9303207420a4c0030086060c00581152aa2282464d90e9011f023c5264043801616e40218a4d15360d3c30f4043800605741b2800b00862b5c177814919d20184c0c8b57080a04742e08cb710d228bc4d285d682bb010c005812d02b73e34414414f825a20a40ab8af48293000c1f882ef11be0c3c674411d80060f84123823316b200b412c82d32fa60d2a021d0e9023a010c0058149145e315c5f9814d832e20920a4c00b02550516005812d027904fe5048bf7019104ae65b969c823b000c08e82ff1d510476021800b025a047454188291412326c5ae8bf7149a16e404b93431f325d4443281d909b61dcc66b411da1d204b44148a0917ee000c1f0811c8193428c54d40438192010c005812d105228245fb812b027b16e423b412b80060f84874811da4da488c3ef84050ad9010e00180c907e20d9408a90e91d525a0416d8a4d069e010a064c0c9001604b44148a13139628245ae8bf7141627440a38b0116262a0c5268ac515ea24ac3a7820321d2406c32d8b4902b6400445540c980060d941f8800b16022b1475f8a0917ee55fc202841d153628142888c4501920aa4115411780060d9c0a2410386ce05dc0a240fb96262c2c2d38a688017000c4da800a817f02fc00140e995062c2c16e8fc2813319ac56b8987289a08bc1c582a50b1a04dc685401da1fa000a005c01d001604b431f800315ae2c04ab28a8305ba026487e8b12813304fc3608a690de601840378a4d02ee1e5200ec00b0c7e0072022c099245d00760968044801703a400190fd0c7e0204878800b003903a600190fd07e218fc878800b028e2b5c5808b132aca007456286c106ce4d52005c645000643f444c800b183d02d61228a0a803b604400e4043963e2a6c526841d1dd900fe2e3813e803b2c7c54d841d0039000e001805c806b301402190691fb9002626b8b0a800700d401f8a830006002407d8229020602d2004cab115ea002401f80351506000c07d82291116188c72f93d9076a3a8c05a8a9b2d92045c58987c50da6049475387f9050603a208bcb0b0b821b1c23689fd2ffe44f440889a714d2282c4a181d9149a20ac1818753088e06940b4860500320afc08b405f8cba017c34a4009806a08a401f8a83000602d407d8009020720a45058a131396282464d86e505ba30142e0819b12c1002657a8035111603ec311803f1cbe002494b816c81f7017401f8035001208a40d98a8315ae000c5588b011052282c744880d1052282c4a28c050d96181c88f86c301ef01a418386e90b2103ae0f189608197222c2ca815c811b19641ae407385de04c418a403f80ba00d411480b50b82023406587c501da190c01f81c30ea620945058a0912ba2d7464d80731c52129c0a7852f0cae185a039caa915260d24172811c807f00d411480b50b82023406587c50c861b4c17d838307ce0bbc1a1827301d62cb407d916b007a20a40e290250f4e152c2a08a0b007e0184297802d12ba0cbc08180a500e6239447c91c681db1b4c40f87f3020206443d4825d24aa504c7db40e795e62bc49c78a928197052401a822901ce17040468643019603b45578a8b05ee2ab436382e51a7e5afca3b8a3d1546094c09540ed819604f401a822901ce02343218b311426272c5058a0919360d2407b8b131416170407689fc819704f4073808d006a08a41f382ef165a246c41480611416481c4ae80cb058905265588035011a190c073813d029208a466c87190b8230142ea84a7181201f40958a091426326c4e580f78b8230142eb85d512ba16e407b81788293) (ReplayFast.packedGroup 6 0x1d4c0a380d50b8e035c36c87f303161d1c01c84ef0c7a09b467140d796261b0410e8baa81ab207c11487b11eea040436c87f31d261d1c277863d04d9032e5418229104e282c6178945298e2c4c4ef8ab107962d4c93c92ea8193060c02c8083103e2a0c1148827141628244e88c2f12ba420c64d91211e1229a454d95c12392212c5898d25194e1ec436c87f311f22ac4080918f0be214ac29786550fba186c09380bfa0ea0392041c083163d02ee5418003163a347c55840b5844e5cda051c4152045020e58080831506028c02c8af50b7220a45058a091426315c6178bf713963abc89091c9067221a2051c0c100a5023617e920881072c0458f882915060b745048a0b0106171c1c240838e3201c664d8bf70b8e19ac9368c4912b63a7c685404b809620a2034c41d23961422029c05d15ae04b45808a831052282c4a28c2f180a0164890805307b101660018b1c80a7203440586c50d8638dc07b404f87a601c460540138eaa209450889e114122fdcc498949141630bc890898b09c601ec2e485cb18e2010c3b188d50a0e402c01a88c306b6004a021c6752a4a04dc75840338b92172c019403587a64e62019c0251a4a25f445384b901a9009e2588cb880471afc4a4892b0ec500864148a0919362fdc4ad8210803b25ac414401ba25e0cca005c097245d000e02e800300162184446801d0046006c10e89b51796032c31f952d15362e240818f9727fa05ca00dc0230006002c00e81bf07e22234114886100420a24013811f1f9a0cec5c480350066006c5348b0b08da2c4a00dc0330006002c010801d006a06bc011888d037e08a4144811f022e03d44308b8900360fc40138fcd067604646128bdb05b63704626870d217a0ac44158a0b1412039c64d8657046900ce00e800b00062f6c0df822900420a2401a81af0066048c1f882f1004e008c44692850432207c16a90390fb900d600e80230006002c44681bf04520084144811f022e03d44308b8900360fc40138fcd06762f6c3d887c500a6060c0b980bb141628244e88c9b006a0b6c4068c4d034a0a5485e86f7007f0e345774035980a03d407585d5094e42f411a865703d900ce40b870518990086011800300160074104906f00420cec01981752a5a2c045348b0b1536340c886403380062f6c754828f05160fc444692850432207c28b90390fba205c21e831e8047000c005801d037e2f6c446822906ca00840118289005a0a4402740238006002c00e888d17b60d940dd842f086200f421683f100b20fe409188172a1e61b475a8f8b22d621fa010c00317b6028c0d4401d8006002c44688611506007401980210046054c5c4803514d22c2c23681df16261f7c09240238042002c001801d136a00cc5418861171200d457a8b0b15ae16e46cb8a4d002e008c58986c71cf6575c26d82cb2005008e0018033111a3924092916b10fa088c0114035800622349ec842d054d0086005801d0042000c10c8655006621845c489b50da2207c9428a83111a08a4096803f0086049c21882a714d22c4c56b8035135e282c2f6882b09b61d4c9b3874c806b30144a2895d0aa6403c6bc81dd00d2408401a4043903e00f480c87dd0b3e473201fc0030016086432a801d00661b4440f8a83111a1db44e7803f03760dc4bae403f800622347224021800622343f98124803b002c541802102a608a4021801d160229a458982dd007d010e0058a830042054c0c180030452020c046800b150600840a98183000604449ec8b012d12010a046c00b150600840a98183000608a4029808381061ec40a18ad7160229a40838b128107060c0824053903e000c10c9285111a08a43f986d9224607d4b9f803c8043002c5418229025a2c0416e8021016e2c2c35f80830c7e002c114812d15060b7401080b716022c2c35f805301074a3c56b405395ea04b40058a8305ba008405b8b0116161afc0218b13000608a40a181750f622a6c41586bf05ba282c5088a1513a2251449c895d13ce258480789e1049651cc2be85cf277622a42489511011a186c1c883bf1a11010e005800310c241bc5c48b428043002c54182dd160204b40018229043a08640108af502c22c4c2e386c112c239ec0d08a0b09b6025c4158a4d0ea6051c00c80171b8d008640f800304324a1410e888d0fe60c2436c811122461dcc01e859f01ae3e2a005cb1f008604d4010800b000602040298083056220945048bf7016a032400183670466433205ac00306ce0fc4095815505de446c86682c519d20ae401482ac810704d4001802101020fc4021936f017e072ca878301102e111c7e28061104a1f3c56b8a0b0e2a30140f44053826a000c010808106ce0fc4021800b0f0e1f141048053056220945048bf7016a020c163844f19fa2d043ef96de816b0ac441280b502ae2b5a05aca0917ee282c6028acf0b82175c030831b05de19acbd340538412000c1f886d30f8a4dbc05f81cb1d8253147e2909f0ad213145a094d9051203f42d180459c8e0622010c135014a002c0018443025a2bd454188291412284c5fb8b5d13963c14101804509fa16e480d86930d2a160c01090a6808b014c56b800b15ea2a0c0968829141628245fb8f05008a251450989cb16ba080c163901b11aa09a456285b915060b7480086951a4a01c408681ea81071f1400182c70466)) (q (ReplayFast.packedGroup 6 0x13c5058a0907b2011c617894517ee2d7425e9191042100be5418b1f005e01bc41480d19412326c005c00b149901be000804b0eda1b4400e8a4d1052282c5048c2f128a2fdc5ae8c9b05ba025c4958f3304063c04068934303b23b844328673169222ac0f080c115ad00be5418b1f00021c644148a0b141230bc5fb8b5d005e00c60818070805f0004025882914122fdc5ae908d1536080c5058c2f180a007408e8b132792030456b956500435c3c01040278b0e00c200ec059003a2a0c1148001004e04b402586e51052282c6178f091426272c57a8ac50b724b744259001020a49ea013c01d150608a4000812d0096059c4148a0b021a2b5a00ec12d1506000400e8af5163e1c644148a0919362d745fb8a4d0b720b748c8892b01d63e640b88864803b2bd44148b1f0886029408c400180b22c2c541800102a611ac505801d15ae5594086822901fa2c7a00ecb0b1506054c2358a091936282c534801d01822f842e382dd1d1e258409d802e800304b40fe8b0b003a1a442218117023e2b5c5418829141604341148b1f185e3c245268a0916ba2fdc50889e100021b9416e975312560344037875b004e04a45b5406f9052282c4a28e6514122fdc5ae892b2ea60b746178f0900de284c47a8a1113c2049464187eb0b16231440585c50b861cc40f388a48253252440588c4824b233c46c8909118e059497b411f822e20a45048c9b0002007408f8b1f0452171cb6785f705a1047e08b8a4d1052282464d800b0182007208bca831052282c8418a9b003a02940bb8371022e2c7c1148893085a1a5c2408ad707ba50f208bca831052282c8418a9b00022c2c00e811715ae043416e811d162655944fe411d86e20d0208bc0a5150620a45048b5d17ee28444c5800103fa2c2c00e86910bf60b442238ac52ea624ac91a900309e1044633a842110d1007657a81110452007408e411195062c7c00e8af5061a20a45048c9b16ba2fdc5858a4d0b724ddc16e80971e0a35fc8738129066903461e8884d04f20fca01acc89244232d4666401d80b22bd4221801d1506029408b8229030e00043728b0b14d211ac3ae80d1142638bc01a89cb0b720444349856324f5045e58f8af51506061c5858a6908d61d7416e81e51d1e282c5088a091426034401a8425084630bc4f08bf7139635c48538b49023622aa00ec05915ea045c114812d000202945858829003a282456b8c9b002e0b4491f8ac4822f01645418af50886029408b8b1e823328245fb85b903a9045e0968d1d07a220a45048bf71426272c80d817b141630bc4258f0900021b9458580eb2ea60cfc93d4115985e438c78184a2822320ac36385230155041632b82a282073c240828102821b301415d91a8820f20a45048b5d2df10416101892b08a1040e1eb884a81fb20a45048c9b17ee256c5058c2f1e122514ba983d9097a0842075ca0b141230bc5fb8f092792369407540f784a203d6131802c81d703ac69240ef98d63cac46a40eb9e0a3582001c0032f9503a600198d681cf000c12d40e580062e1a070c0032b15037e0018ce281af000c07740d580060382065c00314a102fe0018ada815b000c587408d80062c92029c0031591010e00186528067000c582402380062a7a009c7bf09750006580804b1616000c58e87550096209c5058001001a1e1c54182290eaa209c5058c2f1e121afc4e88083210628245ae8a1113c2032446688d1126603a4407901d0356079c767833111ba0a94127400d985e068a000c0030026014c00680bf0eaa1afc4138a0b13a230bc041804300462bec78480c91a4a000459986f7109a06ac046400191a227d469288cd0eaa209c5048c9b1422278450589450d7e17443c380ad0066353426e8000815b25845f58079015903263de8e2e80471d544138a1113c228245fb8a0b0d7e2744617808316ba00d40114043801a02fc3aa8013104e282c50989cb14122fdc50889e118ae2a243aa86bf12925d8c53d89d1185e020c21d8eaf094600940978043258502fe006804b1622014c2e8804b002629fc57895391052282c5048a1318ae30bc4a28bf713963abc8e491211d3e349405f8d4d000203243b0901b1aed032640788291416251462b8eaf185e44848e48d251a9a06ac181880b11a227d45048bf71d3e284c4e589d100664bb4298928a817f326c5fb895b1cc50036001801300962a1c5878003164a1d544138a1113c228245fb933d0d7e252464d8b5d141600342e485cb1d5a2e8c2f48bf4801b1afc4b0911f05c6000c592800d12b6452a009c04b1616289c009804b0452171c07440138096014c02c8a83163e2c2c2e880b70d2200d44138a0b2ec630bc8908012813f1d544138a0917ee28444f0933d14165d8c35f89d1185e020c50a88bf017e04bc20b976b0ade027a05fc75509460f3c9cc40838f7e213413b86f6809b1d544138a0917ee28444f08a0b009a01ee1e29398809b30bc86d87550d7e25243b1841d246d004e35f8013006601ea025c04b16010056001881f0ee6062c21a80148097020c02c80c9009a37b457a82290f7a1b9c025404d819201640418a830452209c5058a09142630bc4ae908316ba326c4e591211e122a6c57a884b194e068c3d887bd15620404692852b0a5e23e432a861b009a017c05f40c98006032402c8083103e2a0c11480530196) (q (ReplayFast.packedGroup 6 0x28404880770562209c0618a0919360214047409382021fcc3d4825d0125019600080c30122028400180770562209c22180648193000406180910142000c03b82b1104e110c19380650142000c00086d127fd031e9458ac48187000404880a1000601dc158882714122fdc11482ce817700bc4138a0b180a4e6418885da801b003450540a18122051c05080a79eea38ba050c0910142051c07540a1812202ec06180030db2029c40f87f306de02842bc80de8177024406380bb0b8e2b141598ad6817700040018091028e031c36c8239014e207c3f989df02021ea405d8fb72d0a084c5c1919b0711031e11480a78122051c413806994121e1c001871915362c7c5ae8bf705ca01a2048c82901225c52038c071163d024600080a7000602440b3876b096e02040e98829141628246028c2f1936212c00082290b8e1b4440f87b101ca1c4425381c518fe136c2ea8bce814f00040018091010208a40538183043a02ee01f8826814f0244001819d00021dcc40f86d90fe6349c1a684ef07e9027617a80008133282464d800b80162c7a048c0bb1536027458f407b81322c7a032cc5700932c7c03d8af48043453c797400994a6331c522400380b200240018048803f013411440098012111c0108229003e013605280668013000c004804995362ac40648a4c8073282c34b8ad68013000401c81ad00062c2c54d96c9018e29a2001c0010042007c01c8003045221845858a9b15ae29342e082e500121d4c3ae8a6903960d9412186bd29f6230403088388013025c415804914122d7464d8534800700040108003017605dc1b38039003e08a45858a9b15ae2b142e08c5d05ca282c5048009180a326c4ec91a9102a01847078d410122033a01cc0b7003e00841148b0116162a6c56b86bf0071007e000804d003e2c2c54d8ab11ea226c2026c0fb003f0004001802100ca2c2c7a8804d1056282c5048b5d003d0136000806516163d4454d80030042218406680d9149a2c4c3638048803f007c1148a9b014e0b9402685c70011036600084cd089e50f2053cb0b1536293453482e50659019601080fd00c9007e00085fb010a0d9c0bb80a701b2288c00f406584522c045858a9b158a0b9403240fd8002020405b802110c22c045858a9b149a1afc0244003804208a40018829007f282464d808e8007016401f80fd00065c5423540cd800202142ff8dda807f029401082290176111c03380010176111c4138a0b185e03f40668367007e0004954884b109e1ec41da832705e5040e562810315e900fe01080fd03ae282c61782292dfa02ec01f40fd81fa111c4138a0b185e5bf400080fd020a0c0400080210452111c4138a0b185e213c1da950f00c2246c56b410581fa008401f822880cf2c3456b403f888e209c5048c9b007e2b1458586bf00cd040e5048c9b247d03f60008051035a03ee05b80ebae2a209a064d4cb1b55000e6898002818f0b9474740bb81020002059cc2f180a17042a989c480d700bc4158a0b185e2a6451d8a8d14ae148c427884b002202cca3c40678b8e019a01cc5c100d5008602c8b1f1616000401c8ab100422a6c4d884470eba29a4129809d820e293201ccb1f153600e44148a0917ee107404e4045805650f201cc13d0436000409e8bc5008a089401c404580422a6c05d8001064603ea01cc001004200b40e68bc5027a034c06086d322ae065481b8753104e28245fb969d0caa031c066856926de536401c8044818f000401681cd206e1b4c0c940bb888e5634aca8826815b00040e582aa811b000426784c70e165b82041c3c31a4a147c93d407b805e142a026c00106ca072c118808722ae083a011c3d52ea62352010c0590042008c5888aa1160e2adc3aa89b0804700840118829141630bcaff40238042008c54b8aad2dd60eec4148c551e5e282450a976b00262fdc45f928108a5008e3aa882714122fdc35f8a1113c2282c4e88c2f01062a6c088807b0945008601080ad0046023401986bf0eaa012e1728827141628242f3896080930b9404b882b14162844504896113c22d7464d85cb0b922e5c9c891130836079c5d1914b0e523e643f1815080432c0458f804900422a5c569804705ca1074414947714121b04289402180921afc3aa88271416284450489d1180a30bc4f08bf70106624c4a4804b2abe00845474049809201340638a96809b01240268a9a80930304024404b8222438c3b140498002012c1b28a9b105228245fb804900df54e41954049905228245fb8b55141630bc86d8a1113c2034c3aa87e100920454579404f805e213c18891a880972a6c58f947d03ae282c5048b5d17ee28444f0804b15fa35cc531404b985e436c0258af1065603248718f0305ca013a025cc2f21b604546b98a6080931e1c4138a0b14122d745fb8939185e012c57e8aef083e4ddc78182e515ca3f9c20e8b4903ce09bc47d892d0091012e000882714122d745fb8a0b185e436c9cc83b5078a0d4c40c82db00962bc419580c91e06013e332919116d5012e4138a0b185e436c5048b5d17ee28444f091cb094500c6bba8694805f0bec000c05d000202ea00ec3dd1e21000602e802f003a0874000402f80b204b45418b1f00de00bc000804b0e32013c0b382b1104e282c5048c2f17ee2d74018406f95062c7c00e80c1009f0b74ab2882915ae) (ReplayFast.packedGroup 6 0x2ce5fb8229024101a604080090006019408080b301f602340348262822f000c0328117021a0ed42238c32825b02dc02640738dc20d1a000c073000100be01781b482570b14000412986a20002092c36d0001047e1978000823b0b5c0004119a6a2000208bc505000104562c4800082230504000410d835a0002083c1d100010416017835682071cdc00040c5818a0002080c301000103f6288800081f70e1c00040f194460002076ca05000103ae442800081cf309400040e58a36000206fd5bf00010376166800081b308e400040cf83220002065c7390001032617f8000818f5e8400040c38392000205fcb6d000102f6b0e80008177313400040b9a6e60002059d5b5000102a6a1b8000814304cc0004091805e51e2046d2ab0001022e956800081133b040004087989e0002042c8df0001020e043800081030214000407796ae0002037c31f0001019e18d800080cb0bbc000405787ca0002029c3db000101460e68000809f07140004049838e000201ec1cb000100ee0de800080670d94000402986d6000200fc001010a17fc2f2825104c612fc01694370382099c0e440098002000c17783db06ce002486681550a0a0c6c0148521003e08a4612842d01fe14440b582ed08f9007e000836700060bbc1ed8009063601842829733003e020415888251416008e60291a915ad007e000836700060024866821b00020d9c00182ef07b6002418d81550a42433411d850500560c640cc84c5094a2c7c06b8fcd2aa602040b594cd0562209401e847f141213cc70d8405188d002602c8b010002007c00180812e662b5c562818308865b54004401f80b20004001973300a2029400f8229028e019a010cc05185e013a00fc00100a2051c0019733014a019c00080510616282c61781a300020144001973300420c2c5048c9b17ee28444c58691028e2b5c0fe80a5003e2b142df8b1f1892256c58584e32ea613c2010c00100a2000c221830b1416315c61781a30042012400f40218002000c221973300a2051c1858a0b185e068c3c38a13139628245fb8c05163e2b5c57a884b02f630cc017901b00060e0c0118b0a803f00041ed81f106a100269cc8e2f04f6000c1c187bd096a02ea001c0650042000cc0880590002002402b803300060cec0e58141003e00040e580510ea6111c63b8b2f0e2229c45df80e70aee00ec5e2802d22620b4c21883fc806700040288057001208a40378033017e014c2e0808a80df000402880a500ae051c00480670451015e000800300ae0c04c084057800660440008443014a014402b8059028e209450989cb1412326c5058c2f15362b14004822915ea16e4871884b109e171c666826b200203c2034cb0b016e040c4124009801201960d3800280130024010d6d50005002600198110002019401080090d2207f4052805102ee01a4037805880d3000402886d100961db40c88c09039629c440a806901ce15dc0449299017101be54d830b14163014508898b185e27440a38ac516022b5c25a97db21b6438c254402180066044052800900ca0084037869103fa2c7c5858447104a28445048bf719362a6c4c5841f158a3a84ab287eb12b61402037c00106462f142659297015900860328a9b15ae008402c40658012000cc08805787da0002010c0b7104a28444f08a0b185e3014504970f163e02dc5fb8c2f02222c2c03b8b0080130004001833b01ae01bc00486d1096e012c150876d032230240e58bbf0042205403480e70aee12640168bc501120b4c94c847e801300240a382d88013000458f84430006020404880650012023402b8f9a801300040018081163e05345048bf72d3a2c7c00180092db101be001981100022c7c0288447104a28245fb957f00de10740414009869e0022049c4d9000102461a780ca811b0d3c520408380065b645469525064a3ac203bd0db094501961a78a44809700041b28736804300043b682428007000c02c401780021db460481cb0a36131c04380208007344c001801730b5000e00080170142024400187b103220ac40754021a98a008200bc065002e028404880031052282c617804b13be212c00082290f622a6c0c882b100ed012e4148a0b185e39ac02540698002455c1f786d10eda07c4121404b80020244050800303220ac44138a0b185e212c00080910142000c0c882b1104e28245ae8bf70e322c7c54d969d16aa0b94756804b0ce63c1c3c48d0a80cb000400b8003014202444148a0b00ca08a46f687b103222a6c158806900ef019c5628b1301662b5a034c0ed000101964148a0b185e39ac00080910142000c0c882b11c5e2c7c4148a0917ee282c61780a10dca019457a80c71536213c78190e3010501960348828802f000c00b821d00c901ae5628a69017a2932032c0010142005c0358003012201dc158882b1412326c005806480d700041b385fb11a50196060801780020244050800300ee0ac400b805f8f6238ba00bc001012202840018077056238bc000802f00ca030c04880a1000601dc15888271426272c5048b5d1422249c5058c2f08861b44372809315ea213c1da827b018e005c0c081c5071201ac1e282e5119a017c48b81b90cae02a200bc09101422bd4064808d019e179400b80dc818f1ee458940a984f623444a08695018e3f3c88980a921ea29a2067c0010006)))) (q (q (ReplayFast.packedGroup 6 0x7a020c825141630bc0d18009104a282464d800b104a282c617884b0006003c01d80210012004c03180650f6202cc8c780f927320ed44ce84e1075a09640c4814b0666082c1068093008500ee36c8065007607bcc074021801e004c4128a0b185e110c56b8021034600c6001801f9cd604a2009c0130012007a009c0310012004c7cb80a6802700c400180130012016a018c0310f0e003c38c882500e2282201ccf971c5d00c60078003003a384a013c0d90251007636c80650f6204a41318251011a0c74016400f801e002400e8f751f2e081a00ec02704521e1c0128003001e00240328825141628244e88c2f16ba0074018884d076a00d40d2896507565f8c2028a4714c62bf455581e5027100d603280a08063003c013801d00120ca44128a0b142a22fc5048b5d1422278443080b4803b003c00488251412326c00180270452019402980e7085a00d4763801d020e0b5404180df01fe05bc0474027801e009c7ba96d5040d00960128ad6804f009c004800f1f2e02640eb40278072003c004882514122fdc0018031141630bc50989cb142a22fc19480c1004d00c6032805301a6031c092896500e5009e5588009149a2bd458f815f04ea009c9828b0a804f046c018400f801e01040268009004e016e03180a6804f0104114878700b600962e08003070620940108c331c52282c1e783cd180a30bc4ae91a91096159401288b3132a23fc8e3848d004d016e0078ad6809b000c004806500a600cc073981900cd0106007803995ae20945058c2f180a5c3c2df8a0917ee28444f080030706212c6198b1f013602443a88c4900fd00360068824804320945058c2f0042212a01ac42904be03f2010c5c100060e0c4128c331c52282c13d85650041006ea5b8e2e801f384c7ba87870012006c4308229149a2c2c58087bf0f7a1afc41285c71416284450480ab12c230bc4f08b5d19362bd45f08095006a2ac41b089f713ea01e404b82e705d202bc007403580060324a1e402f8192041a00dc0090036007e58f80d11049006e0fe800900062c2c5808b1f002652dc04f8ab08027019413180ca8013016400980090101004e00f801b0ea6004c01a8009014a000c032802f0da202fc01c402f803e006c00980350e3200240018183028e03840d38787002a01ea00fc01b003e000c03280f103060334158401b8026013400d801f0012000c03280f100b500a6335977080371ec40098035003e00240018065156201340789765104e28245fb8627163e207c00c80e10da2031a00cc81f00ca1b643f985f10239004e00980190306007c3a980350da2006c00496c300f9006e38880510665006600d86e5003e0304004801300fa282c50a88bf14122fdc617976504522c7c5588ad728b200640f092f326363ab42d5401b803e0304004801300fa282c50a88bf1412326c5ae8bf7185e5d941148b1f15622b5c53494592aca2c0400c81e112b64bcc98d948500ea484c12640198026002402d4013806a000c03280290206004c0a380190012007c30281a71052282c617884b00ca02cc07c98710035004e009803500060194014810303fa007c06082290e32002458f8ab115ae51640d38b01104a011ca92976b03c23c5c5058a090ce60f344e88c2f17ee2d74466802f0eca219c14d80408027000c01a80650052040c059812704522c7c00f80c115ae1a4400480a5156251640d3956516022094bb587bf0026282450a8211120a2fdc45f8163198a219a02dd7651c5d00d601a805b1c2500d601a80b680b7016c026805b015208a4004807d1416285445f8a0917ee30bcbb28b1f15622b5c5348b0b28b2559498d8751260a4bec108405b815201a4066800914d22c2c02d8ac4815301a43d8800300ca00a4080803d022202e438a8061094e5c32034c0a910c201a4004976503ae282c5088a09142a27845ae88bf016b30bc070878716022ac45348b0b03e61efc3de89f71d021afc0f289f50e5a163427387f115760a74152871c815302a40348009163e19acbb28827052e2822054c01f001208a40608ad7163e20945588a0b1422282461789e117ee080498d875100ff2c0458587bf0ec501a600f800300ca03c456b8069045202945864069803e000c03280f115ae1a4400480a5163e20945588413141228541a4976b2a4a2fdc45f81e1008e219c9798d2511661f0c48486a6806b111c0868260803f00240018065006a01fc36880a9003e01a403f8035001202943d880cf007102a6709884b0ea6288407188b880ff002403f8081834e37b203fc01f00d200d438c800901aa03843c3807f0ea6069c184807a80ff007c0268068803f002405a976501020334158882714122fdc00f8035000601949af807e8103002405a97650306209c5058c2f1096000c0048035016a060c03287b101c21b648c78c33076a04644b2939b1339007e0408003003e098c12880a900a200b200fc009016a5d94001801f0562209c5058c2f010200d406180f90166212a061c0c301ed02d601a800900060194014810301f604540a383b5186502ce3d880b501c100d600480a5006a01a40598039807201f2059c117006a04b4034c22900122c7c57a8445156100d600480692eca20a450480b31426272c64d8a0b12ba30bc57a80030706212c6448035109e195c2e3810911fe09ec30b855f1165) (ReplayFast.packedGroup 5 0xed43d88c0500de241c0564005800e0004005800d088e0014130400d800e00043a980090006019402080e48017001c000800301120982003c0b70003002c000800300ca4d7c02c8003001608a40068007001256245058c2f109e0ed40008065023e0184011400d801a001c001800b00020024ac480210022006c00282291412326c2e396ce8043002c00380092b12282464d808f0451006e001800100160024098801b0452019408f80a10106013c010812b07360152010c22900ca0eac1d6826500aa00dc07f400d800e0004004800300ca0034008811f010601140729157005a014412c801b052608b401a4011808a0232006c00b0452002401f8824800f0004003800d001608a42218010800f00040018089001610b407e82ed01ce014c1148021112605bc2418113000e03fc06f80bd287900860048001000602240058f9701ce036c1148827141625746448af4801701640058001003f2cfc006c003001202247cb400b963e002c00480d1104d002e58f800d0002002c4138a1311ea28245fb8a0b185e301400b804d2f1a1a4400f87510ce62c4c05188272ed6009200fc00917ee000c0328aa5155e28f4100970f008e03bc1eb8903109a24f41da801f2491005e06085b92f19003658f800b001a209c5048bf7141630bc6028b1315ae3ab4100970f01de0082006c03900060004032804b0886002c4138a1311ea282464d8bf718ae059c00b869100122c4c5348ac500d6293404b8ead0019005e2dc810515e9002e00088270072002c00b80090131005e0048003002e010c098801b066601360048f8c8087019401e80cf0176455a00bc0030012019400b8131003603d4020c0570106047a00bc0170f62033a005c0390012209c5048c9b0016000c02f81288073209c5048bf700020024001806500722c7cac19751080a516406980530cc219ac57a807701e6030404e82c904cd00e6000800300ca034c648401180222b5a015c08d00ca021c1d580f32ee5009646a802187ae38ba00fc061023d006e0158051011500464138a0b185e301400183830b82213c5868e2f219601b4007c565012100060008058801b004419b80b101de042c481893c80030034007800104521e1c012400f8006003c00080131eea002400d80030002003c0098f75001200e400cc05300ca00cc06e936a8027207c11480650db200643f9811d01d23e7c0758435000d00060048013104a282c617801f2b4a0ed402080030042000200fc0130f0e00944128a0b185e212c020801f001204c4194800f000601943d880b3231e03e49cc83b5133a138412c80670312048c19e401f8006003c4128a0b185e)) (q (ReplayFast.packedGroup 3 0x2417c8a0917ee005c58f400f8002051c00287530006019402980c9018a00cc07680cb005e0374a1e80df01ae13bc1ac85670a7a0884189400d800200240068ad71f36282c5048c05185e2fdc0078b1f0022212c86586f1005100465058c2f00060194026821b0666212c046802b04b201243d8964f1339003e0018383088600448d4884f1096432c087800e802300c4002400d8002051c004800d03f6000c002803b00ca032c01784c901be151426a400d80060014004801d004e002e5a382f8800f000c029800900ca021403398190255001602c80070002098401e800515ae111c0018065003e20a468e8ded1416) (q (ReplayFast.packedGroup 2 0x59c15840078006060c0004003800a000c032800d26be003400081470016003c0038010801f001440f800300ca00540c5805309c214aa005c00d000a000c004801300323dd4005400d800a0024001800d0112033cb6182f8801b00340078011967e0672007c00f001a001e0198006801f002400781fb001e) (ReplayFast.packedGroup 1 0x17402c8009000a001c0018f971052002c50586d100021d4c668400b95ae001c00180050002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h56 h58 h59 h61 h64 h91 h105 h107 h110 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2853 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,Z3839,Z972,Z972⟩,Z1531,Z2265⟩,⟨⟨Z459,(R Z3259 u125 125),Z459,Z459⟩,⟨(R u70 Z1089 70),Z4058,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1636,Z2418⟩,⟨⟨(R Z631 u69 69),Z3456,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1277,(R (R Z4149 u56 56) u120 120),Z1277,Z1277⟩,Z1811,Z2571⟩,⟨⟨Z792,Z3644,Z792,Z792⟩,(R Z1426 u91 91),(R u7 Z1967 7),(R Z2696 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3050 u91 91) u107 107),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z989,Z3876,Z989,Z989⟩,Z1550,(R u110 Z2304 110)⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),(R Z3315 u120 120),(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,⟨(R u7 Z1127 7),Z4089,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1682 65),(R u110 Z2465 110)⟩,⟨⟨(R u70 Z676 70),Z3505,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1321 u122 122),Z4165,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1845,Z2606⟩,⟨⟨(R u65 Z835 65),Z3707,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1462,(R u71 Z2003 71),Z2739⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z3100 u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1008,Z4021,Z1008,Z1008⟩,(R Z1586 u91 91),(R u110 Z2368 110)⟩,⟨⟨Z565,Z3341,Z565,Z565⟩,⟨Z1164,Z4107,Z1164,Z1164⟩,Z1722,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z720 71),Z3550,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1378 27),Z1881,Z2638⟩,⟨⟨Z876,Z3756,Z876,Z876⟩,Z1488,(R u57 Z2070 57),(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z421,Z3211,Z421,Z421⟩,⟨Z1048,Z4040,Z1048,Z1048⟩,Z1617,(R u43 Z2388 43)⟩,⟨⟨Z596,Z3408,Z596,Z596⟩,⟨(R u57 Z1225 57),Z4133,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1752,(R u121 Z2532 121)⟩,⟨⟨(R Z760 u8 8),Z3596,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1394,(R u6 Z1918 6),Z2661⟩,⟨⟨(R u27 Z903 27),Z3789,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1511,Z2158,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2857 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z3858,Z976,Z976⟩,Z1536,Z2269⟩,⟨⟨(R Z468 u66 66),Z3291,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1097 70),Z4062,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,(R Z2430 u107 107)⟩,⟨⟨(R u6 Z641 6),Z3472,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1294 u58 58),Z4153,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1825 u44 44),Z2580⟩,⟨⟨(R u1 Z804 1),Z3653,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1440,(R u7 Z1974 7),Z2701⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z3880,Z993,Z993⟩,Z1562,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z532,Z3319,Z532,Z532⟩,⟨(R u71 Z1139 71),Z4094,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1695,Z2471⟩,⟨⟨(R u7 Z688 7),Z3515,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1333 27),Z1849,(R Z2615 u59 59)⟩,⟨⟨Z849,Z3713,Z849,Z849⟩,Z1471,Z2013,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3158,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1019,Z4026,Z1019,Z1019⟩,Z1590,(R u110 Z2374 110)⟩,⟨⟨Z569,Z3372,Z569,Z569⟩,⟨(R (R Z1186 u8 8) u56 56),Z4111,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1730,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z727 71),Z3568,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1382 27),Z1889,Z2642⟩,⟨⟨Z884,Z3760,Z884,Z884⟩,Z1493,(R u57 (R u43 Z2078 43) 57),Z2786⟩⟩,⟨⟨⟨Z431,(R (R (R Z3234 u59 59) u61 61) u64 64),Z431,Z431⟩,⟨Z1057,(R (R Z4044 u56 56) u120 120),Z1057,Z1057⟩,Z1621,(R u43 Z2393 43)⟩,⟨⟨(R Z604 u5 5),Z3415,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4137,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u43 Z1763 43),Z2545⟩,⟨⟨Z769,Z3609,Z769,Z769⟩,Z1414,(R u70 Z1938 70),Z2675⟩,⟨⟨(R u27 Z916 27),Z3806,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1516,(R u43 Z2185 43),Z2821⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z161,Z161⟩,⟨Z980,Z3862,Z980,Z980⟩,(R u27 Z1540 27),(R Z2274 u107 107)⟩,⟨⟨Z474,Z3297,Z474,Z474⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1653 1),Z2435⟩,⟨⟨(R Z656 u46 46),Z3483,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1303,Z4157,Z1303,Z1303⟩,Z1833,(R Z2589 u122 122)⟩,⟨⟨Z814,Z3665,Z814,Z814⟩,(R Z1451 u61 61),(R u71 Z1988 71),Z2712⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3085,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z997,Z3884,Z997,Z997⟩,Z1570,(R u110 Z2359 110)⟩,⟨⟨(R Z552 u44 44),Z3325,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1148 71),(R (R Z4098 u56 56) u120 120),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1704,(R u110 Z2475 110)⟩,⟨⟨(R u7 Z697 7),Z3522,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R u27 Z1344 27) u59 59),Z1854,(R Z2620 u59 59)⟩,⟨⟨Z860,Z3719,Z860,Z860⟩,(R Z1479 u125 125),(R (R Z2035 u8 8) u56 56),Z2753⟩⟩,⟨⟨⟨Z391,(R (R (R Z3182 u46 46) u61 61) u64 64),Z391,Z391⟩,⟨Z1032,Z4030,Z1032,Z1032⟩,Z1608,(R u110 Z2379 110)⟩,⟨⟨Z575,Z3378,Z575,Z575⟩,⟨Z1194,Z4116,Z1194,Z1194⟩,(R Z1741 u66 66),(R u121 Z2516 121)⟩,⟨⟨Z735,Z3574,Z735,Z735⟩,Z1386,(R Z1900 u69 69),Z2646⟩,⟨⟨(R Z894 u66 66),Z3776,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1499,Z2117,Z2797⟩⟩,⟨⟨⟨Z440,Z3244,Z440,Z440⟩,⟨(R u6 Z1069 6),Z4049,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1625,Z2398⟩,⟨⟨Z613,Z3433,Z613,Z613⟩,⟨(R u121 Z1251 121),Z4141,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1778,Z2553⟩,⟨⟨Z777,Z3616,Z777,Z777⟩,Z1418,(R u110 (R u70 Z1946 70) 110),Z2682⟩,⟨⟨Z931,Z3818,Z931,Z931⟩,Z1520,(R (R (R u43 Z2194 43) u44 44) u59 59),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z187,Z187⟩,⟨Z985,Z3868,Z985,Z985⟩,(R u27 Z1545 27),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3306,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1670 65),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3495,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R Z1317 u122 122),Z4161,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1839,Z2594⟩,⟨⟨(R u65 Z828 65),Z3690,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1456,(R u71 Z1997 71),Z2730⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3096,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z4016,Z1001,Z1001⟩,(R Z1582 u91 91),(R u110 Z2363 110)⟩,⟨⟨Z560,Z3333,Z560,Z560⟩,⟨(R u71 Z1155 71),Z4102,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1715 u2 2),Z2481⟩,⟨⟨(R u7 Z704 7),Z3539,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R u27 Z1348 27) u59 59),(R Z1875 u5 5),Z2627⟩,⟨⟨(R Z870 u2 2),Z3733,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1483,(R (R Z2060 u72 72) u120 120),Z2761⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3199,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1039,Z4035,Z1039,Z1039⟩,(R Z1613 u64 64),Z2384⟩,⟨⟨Z579,Z3385,Z579,Z579⟩,⟨(R (R Z1214 u72 72) u120 120),Z4120,(R (R Z1214 u72 72) u120 120),(R (R Z1214 u72 72) u120 120)⟩,(R Z1745 u66 66),(R u121 Z2525 121)⟩,⟨⟨Z751,Z3579,Z751,Z751⟩,Z1390,Z1905,Z2651⟩,⟨⟨Z898,Z3783,Z898,Z898⟩,Z1506,(R (R Z2141 u44 44) u58 58),(R Z2803 u120 120)⟩⟩,⟨⟨⟨Z451,Z3255,Z451,Z451⟩,⟨(R u6 Z1076 6),Z4054,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1629,Z2410⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨(R Z1263 u91 91),Z4145,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R (R Z1797 u67 67) u107 107),(R Z2565 u58 58)⟩,⟨⟨(R Z786 u72 72),Z3632,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1422 u91 91),(R u110 (R u70 Z1951 70) 110),Z2689⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3830,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1526,Z2261,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2854 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,Z3840,Z973,Z973⟩,Z1533,Z2266⟩,⟨⟨Z460,(R Z3260 u125 125),Z460,Z460⟩,⟨(R u70 Z1091 70),(R (R Z4059 u56 56) u120 120),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1637,Z2422⟩,⟨⟨Z633,Z3469,Z633,Z633⟩,⟨(R Z1291 u58 58),Z4150,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1820 u44 44),Z2573⟩,⟨⟨(R u1 Z795 1),Z3645,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1428,(R u7 Z1968 7),(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3052,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z3877,Z990,Z990⟩,(R u27 Z1552 27),(R u110 Z2306 110)⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),(R Z3316 u120 120),(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,⟨(R u7 Z1129 7),Z4090,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1685 65),Z2467⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3509,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨(R u27 Z1325 27),Z4166,(R u27 Z1325 27),(R u27 Z1325 27)⟩,Z1846,Z2607⟩,⟨⟨Z840,Z3708,Z840,Z840⟩,Z1465,(R u71 Z2004 71),Z2742⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3101 u122 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1011,Z4023,Z1011,Z1011⟩,Z1587,(R u110 Z2369 110)⟩,⟨⟨Z566,Z3351,Z566,Z566⟩,⟨Z1165,Z4108,Z1165,Z1165⟩,Z1724,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z721 71),Z3563,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1379 27),Z1883,Z2639⟩,⟨⟨Z878,Z3757,Z878,Z878⟩,Z1490,(R u57 Z2072 57),(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z422,Z3231,Z422,Z422⟩,⟨(R Z1051 u69 69),Z4041,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1618,(R u43 Z2389 43)⟩,⟨⟨Z599,Z3410,Z599,Z599⟩,⟨(R u57 Z1226 57),Z4134,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u43 Z1754 43),Z2537⟩,⟨⟨(R Z761 u8 8),Z3598,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1395,(R u6 Z1921 6),Z2662⟩,⟨⟨Z905,Z3791,Z905,Z905⟩,Z1512,(R u110 Z2161 110),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2926 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z3859,Z977,Z977⟩,Z1537,(R Z2270 u107 107)⟩,⟨⟨(R Z469 u66 66),Z3293,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1099 70),Z4077,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),(R Z2431 u107 107)⟩,⟨⟨(R u6 Z644 6),Z3473,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1295 u58 58),(R (R Z4154 u56 56) u120 120),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1827,Z2583⟩,⟨⟨(R u1 Z806 1),Z3656,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1445,(R u7 Z1976 7),Z2704⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z3881,Z994,Z994⟩,Z1563,(R u110 Z2356 110)⟩,⟨⟨Z533,Z3320,Z533,Z533⟩,⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1696,(R u110 Z2472 110)⟩,⟨⟨(R u7 Z691 7),Z3517,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1334 27),Z1850,(R Z2616 u59 59)⟩,⟨⟨Z854,Z3715,Z854,Z854⟩,(R Z1476 u125 125),Z2016,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1022,Z4027,Z1022,Z1022⟩,Z1593,(R u110 Z2376 110)⟩,⟨⟨Z570,Z3373,Z570,Z570⟩,⟨(R (R Z1187 u8 8) u56 56),Z4112,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,Z1731,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z729 71),Z3569,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1383 27),Z1890,Z2643⟩,⟨⟨Z886,Z3762,Z886,Z886⟩,Z1494,(R u57 (R u43 Z2080 43) 57),Z2787⟩⟩,⟨⟨⟨Z433,(R (R Z3236 u59 59) u64 64),Z433,Z433⟩,⟨(R u6 Z1060 6),Z4045,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1622,(R u43 Z2394 43)⟩,⟨⟨Z609,Z3417,Z609,Z609⟩,⟨(R u57 Z1234 57),Z4138,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1769 u3 3),Z2547⟩,⟨⟨Z771,Z3613,Z771,Z771⟩,Z1415,(R u110 (R u70 Z1940 70) 110),Z2676⟩,⟨⟨(R Z921 u3 3),Z3810,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1517,(R u43 Z2188 43),Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u121 Z2936 121),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z981,Z3863,Z981,Z981⟩,(R u27 Z1541 27),Z2276⟩,⟨⟨(R u43 Z478 43),Z3300,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1105,Z4082,Z1105,Z1105⟩,(R u1 Z1656 1),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3486,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1307,(R (R Z4158 u56 56) u120 120),Z1307,Z1307⟩,Z1834,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3666,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1453 u61 61),(R u71 Z1991 71),Z2713⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3086,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3885,Z998,Z998⟩,Z1575,(R u110 Z2360 110)⟩,⟨⟨(R Z553 u44 44),Z3327,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1150 71),Z4099,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1705,(R u110 Z2476 110)⟩,⟨⟨(R u7 Z700 7),Z3524,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R u27 Z1345 27) u59 59),Z1860,Z2621⟩,⟨⟨Z863,Z3721,Z863,Z863⟩,(R Z1480 u125 125),Z2038,Z2758⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1034,Z4031,Z1034,Z1034⟩,(R Z1609 u64 64),(R u110 Z2381 110)⟩,⟨⟨Z576,Z3380,Z576,Z576⟩,⟨Z1200,Z4117,Z1200,Z1200⟩,(R Z1742 u66 66),(R u121 Z2519 121)⟩,⟨⟨Z739,Z3575,Z739,Z739⟩,Z1387,(R Z1901 u69 69),Z2647⟩,⟨⟨(R Z895 u66 66),Z3778,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1500,Z2126,(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3245,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1071 6),Z4050,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1626,(R u43 Z2399 43)⟩,⟨⟨Z616,Z3434,Z616,Z616⟩,⟨(R u121 Z1252 121),Z4142,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1784,Z2557⟩,⟨⟨Z778,Z3619,Z778,Z778⟩,Z1419,(R u70 Z1947 70),Z2683⟩,⟨⟨Z937,Z3823,Z937,Z937⟩,Z1522,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2843⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u121 Z3026 121),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z986,Z3873,Z986,Z986⟩,(R u27 Z1546 27),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3309,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨(R u7 Z1118 7),(R (R Z4086 u56 56) u120 120),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1673 65),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3498,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1318 u122 122),(R (R Z4162 u56 56) u120 120),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1840,Z2600⟩,⟨⟨(R u65 Z830 65),Z3691,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,(R u71 Z1999 71),Z2733⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3097,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z4018,Z1002,Z1002⟩,(R Z1583 u91 91),(R u110 Z2365 110)⟩,⟨⟨Z562,Z3335,Z562,Z562⟩,⟨(R u71 Z1156 71),Z4104,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1716 u2 2),Z2486⟩,⟨⟨(R u7 Z706 7),Z3545,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1375,(R Z1876 u5 5),Z2629⟩,⟨⟨Z872,Z3735,Z872,Z872⟩,Z1485,(R (R Z2061 u72 72) u120 120),Z2762⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u110 Z3200 110),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1041,Z4036,Z1041,Z1041⟩,Z1614,Z2385⟩,⟨⟨Z580,Z3386,Z580,Z580⟩,⟨Z1216,Z4121,Z1216,Z1216⟩,Z1746,(R u121 Z2528 121)⟩,⟨⟨Z752,Z3589,Z752,Z752⟩,Z1391,(R u6 Z1909 6),Z2655⟩,⟨⟨Z899,Z3784,Z899,Z899⟩,Z1508,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2804⟩⟩,⟨⟨⟨Z453,Z3256,Z453,Z453⟩,⟨(R u6 Z1077 6),Z4055,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1633,Z2411⟩,⟨⟨Z625,Z3443,Z625,Z625⟩,⟨Z1269,Z4146,Z1269,Z1269⟩,(R (R Z1798 u67 67) u107 107),(R Z2566 u58 58)⟩,⟨⟨(R Z787 u72 72),Z3633,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1423 u91 91),Z1958,Z2693⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3833,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1528,Z2262,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2855 u120 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z974,Z3841,Z974,Z974⟩,Z1534,Z2267⟩,⟨⟨Z463,(R Z3261 u125 125),Z463,Z463⟩,⟨(R u70 Z1093 70),Z4060,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1638,Z2424⟩,⟨⟨(R u6 Z635 6),Z3470,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1292 u58 58),Z4151,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1823 u44 44),Z2574⟩,⟨⟨(R u1 Z798 1),Z3651,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1431,(R u7 Z1971 7),(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z991,Z3878,Z991,Z991⟩,(R u27 Z1553 27),(R u110 Z2311 110)⟩,⟨⟨Z527,Z3317,Z527,Z527⟩,⟨(R u7 Z1130 7),Z4091,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1687 u105 105),Z2468⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3510,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨(R u27 Z1328 27),Z4167,(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z1847,Z2610⟩,⟨⟨Z845,Z3710,Z845,Z845⟩,Z1466,Z2005,Z2745⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z3102 u122 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1013,Z4024,Z1013,Z1013⟩,Z1588,(R u110 Z2371 110)⟩,⟨⟨Z567,Z3352,Z567,Z567⟩,⟨Z1168,(R (R Z4109 u56 56) u120 120),Z1168,Z1168⟩,Z1725,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z723 71),Z3564,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1380 27),Z1884,Z2640⟩,⟨⟨Z880,Z3758,Z880,Z880⟩,Z1491,(R u57 Z2074 57),Z2784⟩⟩,⟨⟨⟨Z424,(R (R (R Z3232 u59 59) u61 61) u64 64),Z424,Z424⟩,⟨(R Z1053 u69 69),Z4042,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1619,Z2390⟩,⟨⟨(R Z601 u5 5),Z3412,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4135,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u43 Z1757 43),Z2541⟩,⟨⟨(R Z763 u8 8),Z3602,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1412,(R u6 Z1924 6),Z2663⟩,⟨⟨(R u27 Z907 27),Z3792,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1513,(R (R Z2167 u105 105) u122 122),Z2819⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z978,Z3860,Z978,Z978⟩,Z1538,(R Z2271 u107 107)⟩,⟨⟨(R Z472 u66 66),Z3294,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1100 70),Z4078,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),(R Z2433 u107 107)⟩,⟨⟨(R u6 Z647 6),Z3475,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1298,Z4155,Z1298,Z1298⟩,Z1828,Z2586⟩,⟨⟨(R u1 Z808 1),Z3658,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1449,(R u7 Z1977 7),Z2706⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z995,Z3882,Z995,Z995⟩,Z1564,(R u110 Z2357 110)⟩,⟨⟨(R Z550 u44 44),Z3321,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1144 71),Z4096,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1698,(R u110 Z2473 110)⟩,⟨⟨(R u7 Z694 7),Z3519,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1336 27),Z1851,(R Z2618 u59 59)⟩,⟨⟨Z856,Z3716,Z856,Z856⟩,(R Z1477 u125 125),Z2022,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1027 u5 5),(R (R Z4028 u56 56) u120 120),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1595,(R u110 Z2377 110)⟩,⟨⟨Z571,Z3375,Z571,Z571⟩,⟨Z1190,Z4114,Z1190,Z1190⟩,Z1733,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z730 71),Z3570,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1384 27),Z1892,Z2644⟩,⟨⟨Z889,Z3763,Z889,Z889⟩,Z1496,(R u57 Z2081 57),Z2788⟩⟩,⟨⟨⟨Z434,(R (R Z3237 u59 59) u61 61),Z434,Z434⟩,⟨(R u6 Z1063 6),Z4046,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1623,(R u43 Z2395 43)⟩,⟨⟨Z610,Z3420,Z610,Z610⟩,⟨(R u57 Z1235 57),Z4139,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1773,Z2548⟩,⟨⟨Z772,Z3614,Z772,Z772⟩,Z1416,(R u70 Z1941 70),Z2677⟩,⟨⟨Z925,Z3811,Z925,Z925⟩,Z1518,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u121 Z2938 121),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z983,Z3864,Z983,Z983⟩,Z1543,Z2289⟩,⟨⟨(R u43 Z481 43),Z3302,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,(R u1 Z1659 1),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3488,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1309,Z4159,Z1309,Z1309⟩,Z1835,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3670,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1454 u61 61),(R u71 Z1993 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3087,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z999,Z3886,Z999,Z999⟩,Z1576,(R u110 Z2361 110)⟩,⟨⟨Z556,Z3328,Z556,Z556⟩,⟨(R u71 Z1152 71),Z4100,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1707,(R u110 Z2477 110)⟩,⟨⟨(R u7 Z701 7),Z3530,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R u27 Z1346 27) u59 59),Z1866,Z2625⟩,⟨⟨(R Z866 u2 2),Z3722,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1481,Z2042,Z2759⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1035,Z4032,Z1035,Z1035⟩,(R Z1610 u64 64),Z2382⟩,⟨⟨Z577,Z3382,Z577,Z577⟩,⟨(R (R Z1212 u72 72) u120 120),Z4118,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,(R Z1743 u66 66),(R u121 Z2522 121)⟩,⟨⟨Z746,Z3577,Z746,Z746⟩,Z1388,(R Z1902 u69 69),Z2649⟩,⟨⟨(R Z896 u66 66),Z3780,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1502,(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3246,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1073 6),Z4051,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1627,(R u43 Z2401 43)⟩,⟨⟨Z618,Z3437,Z618,Z618⟩,⟨(R u121 Z1260 121),(R (R Z4143 u56 56) u120 120),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1794 u67 67) u107 107),(R Z2562 u58 58)⟩,⟨⟨Z781,Z3620,Z781,Z781⟩,Z1420,(R u110 (R u70 Z1949 70) 110),Z2687⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3824,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1523,(R (R u43 Z2196 43) u59 59),Z2844⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u121 Z3027 121),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z987,Z3874,Z987,Z987⟩,(R u27 Z1547 27),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨Z501,(R Z3311 u120 120),Z501,Z501⟩,⟨(R u7 Z1120 7),Z4087,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1676 65),(R u110 Z2463 110)⟩,⟨⟨(R u70 Z673 70),Z3500,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1319 u122 122),(R (R Z4163 u56 56) u120 120),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1841,Z2601⟩,⟨⟨(R u65 Z832 65),Z3692,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1459,(R u71 Z2000 71),Z2736⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3098,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1003,Z4019,Z1003,Z1003⟩,Z1584,(R u110 Z2366 110)⟩,⟨⟨Z563,Z3337,Z563,Z563⟩,⟨Z1158,Z4105,Z1158,Z1158⟩,Z1720,Z2488⟩,⟨⟨(R u71 Z714 71),Z3547,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1376 27),Z1879,Z2630⟩,⟨⟨Z873,Z3737,Z873,Z873⟩,Z1486,(R (R Z2063 u72 72) u120 120),Z2770⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u110 Z3204 110),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1043,Z4037,Z1043,Z1043⟩,Z1615,Z2386⟩,⟨⟨Z587,Z3388,Z587,Z587⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4122,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u43 Z1748 43),(R u121 Z2529 121)⟩,⟨⟨Z755,Z3591,Z755,Z755⟩,Z1392,(R u6 Z1912 6),Z2656⟩,⟨⟨(R u27 Z900 27),Z3786,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1509,(R u110 Z2154 110),(R Z2805 u120 120)⟩⟩,⟨⟨⟨Z454,Z3257,Z454,Z454⟩,⟨Z1079,Z4056,Z1079,Z1079⟩,Z1634,Z2412⟩,⟨⟨(R Z627 u69 69),Z3445,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1274,Z4147,Z1274,Z1274⟩,Z1799,(R Z2567 u58 58)⟩,⟨⟨(R Z789 u72 72),Z3641,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1424 u91 91),(R u7 Z1962 7),(R Z2694 u120 120)⟩,⟨⟨Z951,Z3835,Z951,Z951⟩,Z1529,Z2263,Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z2856 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z3854,Z975,Z975⟩,(R u27 Z1535 27),Z2268⟩,⟨⟨Z466,(R Z3263 u125 125),Z466,Z466⟩,⟨(R u70 Z1095 70),Z4061,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1639,(R Z2429 u107 107)⟩,⟨⟨(R u6 Z638 6),Z3471,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1293 u58 58),Z4152,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1824 u44 44),Z2579⟩,⟨⟨(R u1 Z802 1),Z3652,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1434,(R u7 Z1973 7),Z2700⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3879,Z992,Z992⟩,Z1558,Z2317⟩,⟨⟨Z528,Z3318,Z528,Z528⟩,⟨Z1132,Z4093,Z1132,Z1132⟩,Z1693,Z2470⟩,⟨⟨Z686,Z3512,Z686,Z686⟩,(R u27 Z1330 27),Z1848,Z2613⟩,⟨⟨Z847,Z3712,Z847,Z847⟩,Z1468,Z2011,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R Z3104 u122 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1017,Z4025,Z1017,Z1017⟩,Z1589,(R u110 Z2372 110)⟩,⟨⟨Z568,Z3353,Z568,Z568⟩,⟨Z1174,Z4110,Z1174,Z1174⟩,Z1727,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z726 71),Z3566,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1381 27),Z1886,Z2641⟩,⟨⟨Z882,Z3759,Z882,Z882⟩,Z1492,(R u57 (R u43 Z2076 43) 57),Z2785⟩⟩,⟨⟨⟨Z425,(R (R (R Z3233 u59 59) u61 61) u64 64),Z425,Z425⟩,⟨(R Z1056 u69 69),Z4043,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1620,Z2392⟩,⟨⟨(R Z602 u5 5),Z3413,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R (R Z4136 u56 56) u120 120),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u43 Z1760 43),Z2542⟩,⟨⟨Z768,Z3603,Z768,Z768⟩,Z1413,(R u70 Z1935 70),Z2667⟩,⟨⟨(R u27 Z913 27),Z3803,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1514,(R u43 Z2183 43),Z2820⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z2928 57),Z141,Z141⟩,⟨Z979,Z3861,Z979,Z979⟩,(R u27 Z1539 27),(R Z2272 u107 107)⟩,⟨⟨(R Z473 u66 66),Z3296,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1102 70),Z4079,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1650 1),(R Z2434 u107 107)⟩,⟨⟨(R u6 Z650 6),Z3479,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1301,Z4156,Z1301,Z1301⟩,Z1829,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3663,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1450 u61 61),(R u7 Z1978 7),Z2707⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3083,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z996,Z3883,Z996,Z996⟩,Z1569,(R u110 Z2358 110)⟩,⟨⟨(R Z551 u44 44),Z3323,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1146 71),Z4097,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1701,(R u110 Z2474 110)⟩,⟨⟨(R u7 Z695 7),Z3521,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1339 27),Z1852,(R Z2619 u59 59)⟩,⟨⟨Z858,Z3718,Z858,Z858⟩,(R Z1478 u125 125),(R (R Z2034 u8 8) u56 56),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1028 u5 5),Z4029,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1599,(R u110 Z2378 110)⟩,⟨⟨Z574,Z3376,Z574,Z574⟩,⟨Z1191,Z4115,Z1191,Z1191⟩,Z1736,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z732 71),Z3572,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1385 27),Z1895,Z2645⟩,⟨⟨(R Z892 u66 66),Z3775,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1497,(R u57 Z2083 57),Z2796⟩⟩,⟨⟨⟨Z437,Z3242,Z437,Z437⟩,⟨(R u6 Z1067 6),Z4047,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1624,Z2396⟩,⟨⟨Z612,Z3432,Z612,Z612⟩,⟨(R u121 Z1249 121),Z4140,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1775,Z2551⟩,⟨⟨Z775,Z3615,Z775,Z775⟩,Z1417,(R u70 Z1944 70),Z2681⟩,⟨⟨Z928,Z3817,Z928,Z928⟩,Z1519,(R (R (R u43 Z2193 43) u44 44) u59 59),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u121 Z2943 121),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z984,Z3866,Z984,Z984⟩,Z1544,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3303,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1661,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3491,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1312,Z4160,Z1312,Z1312⟩,Z1837,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z826 65),Z3689,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1455,(R u71 Z1994 71),Z2729⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3095,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,(R Z1581 u91 91),(R u110 Z2362 110)⟩,⟨⟨Z557,Z3331,Z557,Z557⟩,⟨(R u71 Z1153 71),Z4101,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1710,Z2480⟩,⟨⟨(R u7 Z703 7),Z3531,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R u27 Z1347 27) u59 59),Z1869,Z2626⟩,⟨⟨(R Z868 u2 2),Z3724,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1482,Z2048,Z2760⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u110 Z3198 110),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1037,Z4034,Z1037,Z1037⟩,(R Z1612 u64 64),(R u43 Z2383 43)⟩,⟨⟨Z578,Z3384,Z578,Z578⟩,⟨(R (R Z1213 u72 72) u120 120),(R (R Z4119 u56 56) u120 120),(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,(R Z1744 u66 66),(R u121 Z2523 121)⟩,⟨⟨Z749,Z3578,Z749,Z749⟩,Z1389,(R Z1903 u69 69),Z2650⟩,⟨⟨(R Z897 u66 66),Z3782,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1505,(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z450,Z3247,Z450,Z450⟩,⟨(R u6 Z1074 6),Z4052,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1628,Z2406⟩,⟨⟨Z619,Z3439,Z619,Z619⟩,⟨(R u121 Z1261 121),Z4144,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R Z1796 u67 67) u107 107),(R Z2563 u58 58)⟩,⟨⟨Z784,Z3629,Z784,Z784⟩,Z1421,(R u70 Z1950 70),Z2688⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3825,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1525,Z2260,Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u121 Z3036 121),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z988,Z3875,Z988,Z988⟩,Z1549,(R Z2302 u61 61)⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),(R Z3314 u120 120),(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,⟨(R u7 Z1126 7),Z4088,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1679 65),(R u110 Z2464 110)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3501,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R Z1320 u122 122),(R (R Z4164 u56 56) u120 120),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1844,Z2604⟩,⟨⟨(R u65 Z834 65),Z3696,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1460,(R u71 Z2002 71),Z2738⟩⟩,⟨⟨⟨Z368,(R Z3099 u122 122),Z368,Z368⟩,⟨Z1004,Z4020,Z1004,Z1004⟩,(R Z1585 u91 91),(R u110 Z2367 110)⟩,⟨⟨Z564,Z3339,Z564,Z564⟩,⟨Z1163,Z4106,Z1163,Z1163⟩,Z1721,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z717 71),Z3548,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u27 Z1377 27),Z1880,Z2637⟩,⟨⟨Z875,Z3739,Z875,Z875⟩,Z1487,(R u57 (R u43 Z2067 43) 57),Z2771⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z3206 u122 122) u125 125),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1045,Z4039,Z1045,Z1045⟩,Z1616,(R u43 Z2387 43)⟩,⟨⟨Z590,Z3390,Z590,Z590⟩,⟨(R u57 Z1223 57),Z4132,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u43 Z1751 43),(R u121 Z2531 121)⟩,⟨⟨Z758,Z3593,Z758,Z758⟩,Z1393,(R u6 Z1915 6),Z2657⟩,⟨⟨Z902,Z3787,Z902,Z902⟩,Z1510,(R u110 Z2156 110),Z2806⟩⟩,⟨⟨⟨Z457,(R Z3258 u125 125),Z457,Z457⟩,⟨(R u70 Z1086 70),Z4057,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1635,Z2416⟩,⟨⟨(R Z628 u69 69),Z3446,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1275,Z4148,Z1275,Z1275⟩,Z1800,Z2570⟩,⟨⟨(R Z791 u72 72),Z3642,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1425 u91 91),(R u7 Z1965 7),(R Z2695 u120 120)⟩,⟨⟨Z952,Z3837,Z952,Z952⟩,Z1530,Z2264,Z2850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
