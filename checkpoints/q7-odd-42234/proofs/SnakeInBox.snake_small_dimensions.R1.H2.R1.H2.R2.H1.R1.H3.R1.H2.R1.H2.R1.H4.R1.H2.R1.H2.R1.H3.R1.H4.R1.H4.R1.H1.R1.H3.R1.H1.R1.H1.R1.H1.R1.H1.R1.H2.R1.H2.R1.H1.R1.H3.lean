import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2434502 : Store4 := (node (node (node (node (node (lf 286739) (lf 7449468971) (lf 7315628109) (lf 7449960527)) (node (lf 10671562903) (lf 3825639465) (lf 1630359) (lf 3178773)) (node (lf 6375596059) (lf 9298023808194401632412) (lf 8265136760400524181660) (lf 3375461)) (node (lf 319523) (lf 11953940565911115702338) (lf 129757943210148) (lf 116560715481146))) (node (node (lf 1417373) (lf 1369129474381430828) (lf 7449731143) (lf 2072701)) (node (lf 7969714099905612644488) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 3162411)) (node (lf 53328528777241) (lf 106115691405471) (lf 15101321375) (lf 3424627)) (node (lf 8560118009301034123428) (lf 1630279) (lf 7047258185) (lf 125357748158536))) (node (node (lf 10134659219) (lf 1482805) (lf 123709085556937) (lf 210014103650366)) (node (lf 120409073868947) (lf 68723570860085) (lf 53332555816989) (lf 3522875)) (node (lf 6644080675) (lf 141300197744817) (lf 141302345474257) (lf 3441021)) (node (lf 129205167022243) (lf 128107132035269) (lf 131407411765419) (lf 138553498501216))) (node (node (lf 117108257235091) (lf 1396149973103820838) (lf 1531270608053633044) (lf 3547567)) (node (lf 12684861595) (lf 139101174472891) (lf 123709890977997) (lf 3342667)) (node (lf 95119098552483) (lf 6644342851) (lf 7181459491) (lf 102265856147496)) (node (lf 11611234469) (lf 129207314784459) (lf 13429788191944442740780) (lf 11611234469)))) (node (node (node (lf 1335443) (lf 11879702699) (lf 15906480331) (lf 16040935630)) (node (lf 10330428900450345598996) (lf 3825541145) (lf 14564368537) (lf 3211543)) (node (lf 10805829787) (lf 4362592315) (lf 9298167940976408625308) (lf 3539301)) (node (lf 11275657378) (lf 117111747289283) (lf 7449944103) (lf 128655343566906))) (node (node (lf 647199) (lf 106114751766697) (lf 16040730831) (lf 141304224653533)) (node (lf 7969822190145161560200) (lf 105016045559963) (lf 122610379350219) (lf 3178801)) (node (lf 10625756967207516225564) (lf 105015844126878) (lf 1843297) (lf 3375481)) (node (lf 8560118009301034107016) (lf 113812943986883) (lf 15638233288) (lf 123159530176596))) (node (node (lf 1220629) (lf 31339638464533) (lf 6107603027) (lf 17248813248)) (node (lf 981886983818403986) (lf 35738221977629) (lf 68725718605901) (lf 3309885)) (node (lf 11476983971) (lf 141300197728433) (lf 9445746397716005191840) (lf 3441023)) (node (lf 1417261) (lf 8560262142083443769540) (lf 129758144315562) (lf 1917034))) (node (node (lf 99516339658901) (lf 1396149972701069334) (lf 121510599237781) (lf 3195149)) (node (lf 14832378013) (lf 139100906021037) (lf 139103053766869) (lf 3391829)) (node (lf 125905692565667) (lf 13624729795) (lf 59930162520101) (lf 125355600674856)) (node (lf 12685025453) (lf 129207314768067) (lf 139104127639757) (lf 12685025453)))) (node (node (node (lf 40134926082057) (lf 11745452199) (lf 14832738501) (lf 811059)) (node (lf 84122774184073) (lf 106115288604825) (lf 123709622493385) (lf 3195163)) (node (lf 12819095707) (lf 4362592303) (lf 6510338079) (lf 3391851)) (node (lf 57727649128485) (lf 125907840344261) (lf 1612349146718060582) (lf 116561118134336))) (node (node (lf 1695919) (lf 434227) (lf 14966972615) (lf 140754468831420)) (node (lf 10404224882845128286226) (lf 104466222637210) (lf 122060556427418) (lf 3391797)) (node (lf 123705863938201) (lf 11806208975238779568176) (lf 1585320401457348640) (lf 3473785)) (node (lf 102816082665643) (lf 113263121064130) (lf 59930565173323) (lf 138552693194836))) (node (node (lf 29139004497941) (lf 11363464596172608667668) (lf 6107586579) (lf 3219847)) (node (lf 2214830101) (lf 68723570810925) (lf 53332555767837) (lf 3547567)) (node (lf 55528088969251) (lf 9445602264933595545776) (lf 827491) (lf 102264782405656)) (node (lf 7315234859) (lf 8560262142083443769480) (lf 59930565189709) (lf 7315234859))) (node (node (lf 810733705035423890) (lf 3825639449) (lf 120960776315028) (lf 3326221)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 123709890928845) (lf 3391835)) (node (lf 125906229469349) (lf 55530236715075) (lf 13134568226422340206628) (lf 105565196386356)) (node (lf 15906349229) (lf 1679437) (lf 1135037413930598604) (lf 15906349229)))) (node (node (node (lf 11275534473) (lf 16040452263) (lf 6376005711) (lf 25233784888)) (node (lf 88520954912905) (lf 105565532782744) (lf 1008925627771322520) (lf 3227941)) (node (lf 14966841503) (lf 4228341791) (lf 15101321435) (lf 3285391)) (node (lf 128104447402121) (lf 1026932878649893058) (lf 7047258153) (lf 1572928))) (node (node (lf 3422724115) (lf 483379) (lf 53331750395977) (lf 7449862207)) (node (lf 120407060603027) (lf 1548349) (lf 1810525) (lf 3424567)) (node (lf 1008911880453079196) (lf 106115691421881) (lf 141302345490653) (lf 3219847)) (node (lf 129205167038635) (lf 12101532530700077006856) (lf 13355929156955920744490) (lf 138553095848026))) (node (node (lf 10182836931263069331474) (lf 103366442524820) (lf 51132995624981) (lf 3350935)) (node (lf 6241361941) (lf 95509714816837451367415836) (lf 68725718556701) (lf 3342663)) (node (lf 55528894308389) (lf 1597507) (lf 876643) (lf 128653061865496)) (node (lf 4094009381) (lf 12175328513094859710530) (lf 68726792429645) (lf 4094009381))) (node (node (lf 1677910035) (lf 532537) (lf 1777863) (lf 3260687)) (node (lf 4228128799) (lf 139100905971869) (lf 139103322218653) (lf 3342687)) (node (lf 1026919682631049378) (lf 55530505183301) (lf 130307766132901) (lf 1474612)) (node (lf 4228259887) (lf 6241787981) (lf 9298226494919463764140) (lf 4228259887))))) (node (node (node (node (lf 548883) (lf 4228243495) (lf 14027432139) (lf 7449960495)) (node (lf 86871620378770) (lf 3825639449) (lf 122060287819926) (lf 3277077)) (node (lf 4228112407) (lf 9298010295745849426076) (lf 9298167940976811344028) (lf 3391845)) (node (lf 385063) (lf 112713432342723) (lf 127558718357668) (lf 119859250413626))) (node (node (lf 1679517) (lf 97318524526761) (lf 7449862223) (lf 208915598770268)) (node (lf 7969822190145161576596) (lf 11584834534455803985946) (lf 12765570287955625000986) (lf 3195179)) (node (lf 53330676293661) (lf 105565935583406) (lf 14967070927) (lf 3506547)) (node (lf 8560081976655523119240) (lf 4899528771) (lf 7047258153) (lf 128656283091016))) (node (node (lf 10403094675) (lf 33538661834789) (lf 114912791199944) (lf 141304224555201)) (node (lf 837756402579759250) (lf 68723570860077) (lf 51133398294605) (lf 3178813)) (node (lf 2886000675) (lf 141300197744801) (lf 123709890896033) (lf 3359103)) (node (lf 837765199746654370) (lf 128107668906181) (lf 130857723322570) (lf 128658162139236))) (node (node (lf 99516339626131) (lf 1396149973103820822) (lf 12544200348022960848916) (lf 3383707)) (node (lf 14832345243) (lf 103916399665325) (lf 139103322218715) (lf 3178833)) (node (lf 99517145063587) (lf 5033746499) (lf 1876069) (lf 105564391079976)) (node (lf 12684992683) (lf 120410416439491) (lf 139104127639781) (lf 12684992683)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 14027432133) (lf 16040935598)) (node (lf 10330428900450345598984) (lf 106115288703145) (lf 15101272265) (lf 3227927)) (node (lf 10805829783) (lf 4362592315) (lf 1826911) (lf 3359079)) (node (lf 11678318759) (lf 125907840311491) (lf 1612349146718289990) (lf 1523770))) (node (node (lf 148439304618014) (lf 97318457409704) (lf 13893198023) (lf 141304224653501)) (node (lf 1269787) (lf 103916399583387) (lf 121510733373595) (lf 3211569)) (node (lf 106113677910169) (lf 1581121) (lf 53332690051153) (lf 3408249)) (node (lf 1400875) (lf 13490512067) (lf 15638233256) (lf 125358553464916))) (node (node (lf 29138736029715) (lf 11363464596172608782372) (lf 5704933443) (lf 3162371)) (node (lf 1286173) (lf 68723839311925) (lf 68725718605853) (lf 3350935)) (node (lf 93469629776035) (lf 141300197728417) (lf 9445746397716005126304) (lf 3539327)) (node (lf 3288703019) (lf 7969930299079227113608) (lf 130857655943338) (lf 138554169589866))) (node (node (lf 117108525703317) (lf 1515577) (lf 119311307415701) (lf 3244301)) (node (lf 12684861589) (lf 139100906021021) (lf 121510733455517) (lf 3473749)) (node (lf 125906229436579) (lf 111063963566275) (lf 55531981545509) (lf 1376296)) (node (lf 15906250925) (lf 981897982156300482) (lf 139104127639725) (lf 15906250925)))) (node (node (node (lf 145138219417609) (lf 12819226795) (lf 15906480325) (lf 679987)) (node (lf 101715094462613) (lf 105565532881064) (lf 123709622493337) (lf 3277083)) (node (lf 14966579355) (lf 4362592287) (lf 6376087631) (lf 3178861)) (node (lf 89464347826477860678582308) (lf 125908377215173) (lf 1612349146315407398) (lf 123158187999296))) (node (node (lf 13825851550) (lf 3959857203) (lf 16040714439) (lf 140754468700348)) (node (lf 10404368998033204142098) (lf 855787295844155546) (lf 999920078253801626) (lf 3424565)) (node (lf 123708011454617) (lf 11806208975238779568160) (lf 1585320401457250336) (lf 3506553)) (node (lf 129204361732267) (lf 1646665) (lf 61030076801067) (lf 123159932829786))) (node (node (lf 46731190542357) (lf 101716973625493) (lf 12470404363979179180050) (lf 3227907)) (node (lf 4093911069) (lf 68723570810909) (lf 68725987057741) (lf 3227973)) (node (lf 55528894275619) (lf 9445602264933595545760) (lf 7181475939) (lf 105563317338136)) (node (lf 3288703013) (lf 8560262142083443753096) (lf 59930565189677) (lf 3288703013))) (node (node (lf 954848893111279762) (lf 466997) (lf 118761551593620) (lf 3162383)) (node (lf 1302559) (lf 139101174472877) (lf 139103322218709) (lf 3277149)) (node (lf 125906229502117) (lf 46734412128323) (lf 13134550210374361710628) (lf 109963242962996)) (node (lf 8707709976289488486564) (lf 5167996997) (lf 1135037413930598572) (lf 8707709976289488486564)))) (node (node (node (lf 13423018121) (lf 16040583343) (lf 7449747535) (lf 3080248)) (node (lf 101715631349909) (lf 1531963) (lf 1794139) (lf 3309861)) (node (lf 1318945) (lf 516143) (lf 123710025195727) (lf 3482023)) (node (lf 128104984289445) (lf 1026937276696404162) (lf 860233) (lf 138551351017536))) (node (node (lf 1812127763) (lf 417827) (lf 1513254010252525640) (lf 25636487262)) (node (lf 120409073885339) (lf 35738222026805) (lf 53332555817045) (lf 3473719)) (node (lf 1335331) (lf 141300197744829) (lf 141302345490649) (lf 3375485)) (node (lf 102816082649251) (lf 128106595147973) (lf 13355938164155175485482) (lf 125359358771296))) (node (node (lf 10182981046451145187346) (lf 101167217803412) (lf 46734814781461) (lf 3449251)) (node (lf 6241624093) (lf 106115557187765) (lf 105180088500219139439820828) (lf 3457353)) (node (lf 55528894341157) (lf 4765294659) (lf 811075) (lf 1245208)) (node (lf 7315234853) (lf 120410416455883) (lf 68726792429613) (lf 7315234853))) (node (node (lf 2080579607) (lf 466985) (lf 1777815) (lf 3293455)) (node (lf 6375612447) (lf 7084401006900703232156) (lf 139103053717709) (lf 3440993)) (node (lf 1368103) (lf 55531042054213) (lf 128108474179749) (lf 138550545711156)) (node (lf 7449485359) (lf 7315529805) (lf 1135037413527748780) (lf 7449485359))))) (node (node (node (node (lf 548899) (lf 7449468967) (lf 13758980293) (lf 909391)) (node (lf 1253401) (lf 4362543145) (lf 15101272277) (lf 3293461)) (node (lf 6375596055) (lf 9298023808193998979228) (lf 9298167940976811278492) (lf 3424613)) (node (lf 96218610196643) (lf 117111478853827) (lf 129757741613220) (lf 123157785346106))) (node (node (lf 1679533) (lf 106114751783085) (lf 14027448523) (lf 208915598770236)) (node (lf 7969822186296669536392) (lf 11584825526706189451290) (lf 12765570287955624935450) (lf 3244331)) (node (lf 53330676293657) (lf 105565935583390) (lf 14967070879) (lf 3539315)) (node (lf 8560118005452542083208) (lf 5302198343) (lf 7047028777) (lf 1638472))) (node (node (lf 10403111059) (lf 33538661834773) (lf 123159329751244) (lf 17249042656)) (node (lf 981871590655615122) (lf 68723570860061) (lf 68725718605909) (lf 3195197)) (node (lf 11208532131) (lf 141300197728441) (lf 9445746397716005191888) (lf 3383707)) (node (lf 1053937981860438178) (lf 128106595131529) (lf 130857723322538) (lf 1867876))) (node (node (lf 117108525670547) (lf 1396146674166186006) (lf 1531274456545656852) (lf 3227913)) (node (lf 10805813397) (lf 103916399665309) (lf 123709890977949) (lf 3342673)) (node (lf 125905424130211) (lf 13356277955) (lf 57731139264549) (lf 116559507521576)) (node (lf 15906218155) (lf 129206509461699) (lf 130307900350669) (lf 15906218155)))) (node (node (node (lf 1597603) (lf 12819243183) (lf 14832771277) (lf 16040706222)) (node (lf 10330428900450345582600) (lf 106115288703129) (lf 15101272217) (lf 3277079)) (node (lf 14966595743) (lf 4362592287) (lf 6510338139) (lf 3424615)) (node (lf 11678310562) (lf 125908377182403) (lf 1612349146718289958) (lf 138550948364346))) (node (node (lf 1433759) (lf 105564995961004) (lf 14966972619) (lf 141304224522429)) (node (lf 50031738724379) (lf 105015911211163) (lf 122610245001371) (lf 3260721)) (node (lf 123705863954585) (lf 35738356260913) (lf 53332690051105) (lf 3424633)) (node (lf 10994520702001000833058) (lf 13893181639) (lf 15638003880) (lf 128657088397396))) (node (node (lf 46730922074131) (lf 11363464596172608782356) (lf 5704933395) (lf 3187075)) (node (lf 1946378261) (lf 68723839311917) (lf 53332555767885) (lf 3440961)) (node (lf 1351717) (lf 141300197630113) (lf 9445746397715736690848) (lf 92369177608216)) (node (lf 3020251173) (lf 8560226109437932765320) (lf 1941613) (lf 2064508))) (node (node (lf 117110136316053) (lf 4362543157) (lf 121510330671253) (lf 3260685)) (node (lf 14832345237) (lf 106115557138605) (lf 139103053766861) (lf 3490133)) (node (lf 99517413531813) (lf 1613893) (lf 57731139018789) (lf 138549740404776)) (node (lf 12684992677) (lf 1053955576194228418) (lf 139104127590605) (lf 12684992677)))) (node (node (node (lf 145140367032329) (lf 16040452267) (lf 15906611405) (lf 203416228479026)) (node (lf 88520954929289) (lf 105565532881048) (lf 119311307448473) (lf 3277089)) (node (lf 12819095703) (lf 516155) (lf 6376087583) (lf 3309933)) (node (lf 89464347826477860678582280) (lf 125908377247941) (lf 1908841) (lf 125357211287616))) (node (node (lf 1543675923) (lf 3557187619) (lf 16040845519) (lf 139104060407996)) (node (lf 102815008792731) (lf 103366643761306) (lf 120960977551514) (lf 3522869)) (node (lf 864779649745649816) (lf 11806208975238511067168) (lf 1585320401323032608) (lf 3539321)) (node (lf 102815948431523) (lf 12101532530700077023300) (lf 13355938164705535475786) (lf 125358956118106))) (node (node (lf 46732801155093) (lf 103915996881045) (lf 1744981) (lf 3260675)) (node (lf 6241394717) (lf 95507501207548606221221916) (lf 68725987057693) (lf 3342661)) (node (lf 29140078370853) (lf 9445602264933595480224) (lf 6778806339) (lf 116558433779736)) (node (lf 4094042157) (lf 1663051) (lf 68726792478797) (lf 4094042157))) (node (node (lf 954862087519248530) (lf 4362543145) (lf 120960574849172) (lf 3211535)) (node (lf 2214846491) (lf 139101174472861) (lf 123709890928797) (lf 3342685)) (node (lf 810742502202319010) (lf 55531042021443) (lf 13134568226422339960868) (lf 116560312827956)) (node (lf 1433647) (lf 7315497035) (lf 1067481769849749676) (lf 1433647)))) (node (node (node (lf 630813) (lf 8781505959783715651750) (lf 6375989323) (lf 25233784888)) (node (lf 119307817394325) (lf 34638710399003) (lf 51133398278171) (lf 3457321)) (node (lf 35736342749209) (lf 516127) (lf 123710025195679) (lf 3359091)) (node (lf 128105521225897) (lf 1026937276964839618) (lf 860201) (lf 116561655005256))) (node (node (lf 5570224147) (lf 417811) (lf 114912858317001) (lf 25636487230)) (node (lf 120407194820755) (lf 68723839311931) (lf 53332555817037) (lf 3391803)) (node (lf 2885984291) (lf 106115691389089) (lf 141302345490641) (lf 3391869)) (node (lf 129204361715875) (lf 110514274869385) (lf 131407546245323) (lf 128657893703776))) (node (node (lf 86321931657363) (lf 103366241058964) (lf 1531274456545771588) (lf 3482023)) (node (lf 10805813403) (lf 106115557187757) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 10773132750418941878306) (lf 5033730115) (lf 811043) (lf 138548666662936)) (node (lf 7315365933) (lf 120410282221763) (lf 13429720636300764741676) (lf 7315365933))) (node (node (lf 1252017190694215698) (lf 466969) (lf 1827015) (lf 3326223)) (node (lf 2080595991) (lf 9298023808194401697964) (lf 139103053717661) (lf 3490145)) (node (lf 3154452519) (lf 55531042086981) (lf 130307497435301) (lf 105565599039546)) (node (lf 3154468903) (lf 6241755205) (lf 1957999) (lf 3154468903))))) (node (node (node (node (lf 141841429446674) (lf 7449600047) (lf 14832738507) (lf 909359)) (node (lf 18143619768329) (lf 4362543129) (lf 14564368585) (lf 3162391)) (node (lf 6375858207) (lf 1564735) (lf 9298154428528259072156) (lf 3457381)) (node (lf 95668787273890) (lf 125907571876035) (lf 1062977070777794724) (lf 125356808634426))) (node (node (lf 13691617436) (lf 106114751783081) (lf 14966989007) (lf 208915598639164)) (node (lf 7969822190145161576584) (lf 11584834533905444192282) (lf 12765561280206010400794) (lf 3309867)) (node (lf 10625612834976808796184) (lf 105565935485086) (lf 1008928926708908190) (lf 3252619)) (node (lf 8560118009301034123400) (lf 1468216364308684866) (lf 128108474212521) (lf 119860995244116))) (node (node (lf 84672462880915) (lf 29140480991253) (lf 123159329734856) (lf 17249042624)) (node (lf 981886983952629915) (lf 35738221977645) (lf 51133398294557) (lf 3277117)) (node (lf 11476967587) (lf 106115557105825) (lf 8302034753247350751392) (lf 3408255)) (node (lf 1053944579064422562) (lf 128107668971721) (lf 1071986469458493610) (lf 138553766936676))) (node (node (lf 117110136283283) (lf 1396149973103722518) (lf 121510599237829) (lf 3178765)) (node (lf 12684894365) (lf 139100906021045) (lf 121510733455565) (lf 3227987)) (node (lf 99517413499043) (lf 13624713411) (lf 59930162520133) (lf 123156577386536)) (node (lf 11879686309) (lf 129207314800843) (lf 130307900350637) (lf 11879686309)))) (node (node (node (lf 13020446866) (lf 16040468655) (lf 15906513101) (lf 811091)) (node (lf 88520954929301) (lf 101716973658265) (lf 14564270233) (lf 3490073)) (node (lf 10671579287) (lf 532543) (lf 6510338127) (lf 3457383)) (node (lf 1384489) (lf 117111747322053) (lf 1612345847780524070) (lf 109964048269376))) (node (node (lf 1695903) (lf 105564995944616) (lf 16040714443) (lf 140754468831452)) (node (lf 50031738707987) (lf 104466222637226) (lf 122060556427466) (lf 3309873)) (node (lf 106113677893785) (lf 35738221944865) (lf 1585320401457348688) (lf 3449251)) (node (lf 10994736874783114616866) (lf 13893165251) (lf 1925227) (lf 1736788))) (node (node (lf 46732801122323) (lf 11363446580124630417428) (lf 6107586627) (lf 3195139)) (node (lf 4093878299) (lf 68723839311901) (lf 68725987057749) (lf 3522881)) (node (lf 29139809902627) (lf 7121298999747529801888) (lf 9445746396616225063072) (lf 98966247473176)) (node (lf 4094009387) (lf 8560262138234951729288) (lf 68726792478821) (lf 4094009387))) (node (node (lf 117110136348821) (lf 3825639465) (lf 120960776315076) (lf 3293453)) (node (lf 14832607389) (lf 106115557138589) (lf 139103053766813) (lf 3359067)) (node (lf 125905692598437) (lf 46734143692867) (lf 13134568226422340206660) (lf 102266661453876)) (node (lf 15906218149) (lf 1053962173398221003) (lf 139104127590573) (lf 15906218149)))) (node (node (node (lf 110512261243017) (lf 12819226791) (lf 8707854109071898132676) (lf 3080296)) (node (lf 101715631349911) (lf 101716906541208) (lf 123709622395033) (lf 3178789)) (node (lf 14966579351) (lf 4228341807) (lf 12913153249393756454942) (lf 3342701)) (node (lf 128104447402149) (lf 954875284611965122) (lf 860261) (lf 128655746220096))) (node (node (lf 1812111379) (lf 3557187603) (lf 8781650092566125297862) (lf 1153060608667254972)) (node (lf 120407194837147) (lf 104466155389082) (lf 122060489179290) (lf 3359031)) (node (lf 1008894837821505688) (lf 11806208974138999439392) (lf 123710025212113) (lf 3187075)) (node (lf 129204227498147) (lf 12101532530700077023240) (lf 13355938164705535475754) (lf 1785946))) (node (node (lf 46732801187861) (lf 103366442524836) (lf 51132995625029) (lf 3326211)) (node (lf 4093878293) (lf 95509714830349899919622172) (lf 68725718556749) (lf 3227975)) (node (lf 55528357437477) (lf 9445602263833815416992) (lf 6778806307) (lf 125354526933016)) (node (lf 7315267629) (lf 12175256455500821782594) (lf 68726792478765) (lf 7315267629))) (node (node (lf 1237015) (lf 4362543129) (lf 1827033) (lf 3244303)) (node (lf 2214846487) (lf 139100905971885) (lf 139103322218701) (lf 3318163)) (node (lf 1026915284316102818) (lf 46734412161093) (lf 130307766132933) (lf 123157382692916)) (node (lf 3288719403) (lf 5436448837) (lf 1135037413930401964) (lf 3288719403)))) (node (node (node (lf 147339658756124) (lf 1369121227842879528) (lf 6375989319) (lf 25233784888)) (node (lf 119309428007061) (lf 11584834534455804051498) (lf 52232909905947) (lf 3522857)) (node (lf 53328528793625) (lf 106115691405487) (lf 15101321423) (lf 3391859)) (node (lf 6789194545579406164104) (lf 1026937276964864197) (lf 7047028777) (lf 123158724870216))) (node (node (lf 82814444134824463330082835) (lf 3959840787) (lf 123709085573321) (lf 25636356158)) (node (lf 120409073901723) (lf 33539064504349) (lf 68725987057755) (lf 3440955)) (node (lf 3422855203) (lf 141300197744825) (lf 141302345474265) (lf 3416479)) (node (lf 129205167055019) (lf 128107132035271) (lf 130307900137643) (lf 1835104))) (node (node (lf 99516071190675) (lf 846777897163456660) (lf 1531274456545771540) (lf 3514795)) (node (lf 10537361557) (lf 106115557187741) (lf 123709890978005) (lf 3195211)) (node (lf 10773348923201055662114) (lf 5570601027) (lf 7181459523) (lf 98967321215016)) (node (lf 11879686315) (lf 129206375243971) (lf 13429788191944845393964) (lf 11879686315))) (node (node (lf 10268893331) (lf 4362543157) (lf 1826967) (lf 3358995)) (node (lf 4228112411) (lf 9298023808194401697948) (lf 9298167940976811344076) (lf 3514795)) (node (lf 335911) (lf 11953940561512800755778) (lf 129757943210180) (lf 109963645616186)) (node (lf 4228243499) (lf 7315497029) (lf 909419) (lf 4228243499))))))
set_option maxRecDepth 524288 in
private def p2434502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a329c653000d258e2ca859d0ed605c42cd87a50726160a43cc28310f121062a88840928b07844a24931851624c248cc40512311a5e2a8855b0aba192e003815f0c961cdc34b422d83be08b24b0c5e50b01257e00b80a692bb10f41e5495b8a4612ba4acc73d0c35255e18d863c929f005c05447118b7e12d2359c72f0d6519d639f87108cd3254c300802b0cea1ce4334894f0bae175400f473d8e7a1caa4aac113056119ce0dc82ae877319cc01543b783ca07121c0c3b707720d6c1c0495389aa25461698626929f189431182d305a2134c00f494d840e0814130494b863a2526288863e80a30144169824c928f0364126466f803e1bdc33747a781da151a355c4bf0f4d193e32780068ca3007c32886aa8da71c9c3694945828e05e24a1c149055d250625f86228e7b1cfc39e8624927f0784157493d821a04da49dc1810aba163249cc5ff0c751fce21d87f3005524262868908926f070415749358a162422499c92f069d24c60b8867c925f042406e8136925b0f941b5480b872215fa2f9c2b7055e038440545f18be200942f9492b847224a618a82a0924f008c01085f4924b12c425781f112470384192c81d004d0c8e192802d0645244e3a086fb09aa244c31349218c362064125491f89fa13ec01344f789ee13e4013491d8046009417d48418b2e1864420858e84eb09d411c830904c11c7e38f8614923705942c046738e6e19ca48cc36707d9245e119824a922b173c31147058e5e1c12489c0d30a6124462ac85ff11b9243e03b88c8921b17f42e2483385220d3a385c8330e15242e423863a9213227c31d49078e1a18ea429c8530c31241618788c89207185c44d845c92030c2c31e48ff857608cc12648fd8aa615c233bc6770055210e3f286168dff210c30b46b790661ada37ec6ff0df9238600580c111c123ee160862691f322dc31148f78c1a170a47ac04911e90a4e149806d053123d61b6847291e70c3c32048f18b9a15ba477c055049d1ae639786b88e1b1d24397870c90f3015445c861c8e3b0a1c30d46638cc61c7430a472d850e049430d853110f21cb2476c2b90c4d22962d088a5105523ae139861c91d3047c29948e78e561872472c8a50ae1238e40d85708fc318543f0861c91c30fb425b46cf8616213a330c6610d9d237e2ff858a91bb05fc2c647e38fc61c1246dc5970c2d236613c861c91af165430b48d58bfe1632469c5a304f61872468c3790add233e2678622919b173c31248cb889611343fe45d18aa617441be856e906b098441a86b88c9f1ce43274805900a00aa464c23104c5231e2ff8896918b014412648c384fe08cc15d824a8ccf199c00f48c18506186a45fc8b70c4d1f963f2872c917b015422f48bb8b420dec2b74801860e0aba326c64d100122e6399865f08bd22de3a0865b8cb61cb430d48b58596189a36ec7370db90bfe1b3840507390bf617f802105f91d0e33187430fd91bb617a86ec916322c4459c4f70bda18ba458c8570c5e18c427c86ec8bf3105401384f90bf122be2088396915b10441ce48ab821604541aa480f89de203a454c2910266029a453c2f104b1229640d861691471cac30b48a1830a069244fc7490e3721b430b46db8e361b6a44ec8490c2d226e374872a913307b40134897861e18f244ac6e908c9224e187863e8d8b1ce4362489185ee18c2447c4e90c6921d620c88748cfb0b6c12b46598056196433e488d8c0a18ea445c231049d2226285863e910f0b9c31a488585e218ca34fc6610d3d220e42287008dd71bac4154881872615fa43fc5510b1521f62a8858e90f7085c01948798cb61bea43bc50f0a6621d620d863a90e71b0c16b46b18e7e1ac2438c59b0c391c0e39f87028d1f1bfc3474835906a18f2437c38f08dd21b632d872c90d71cb439786cc90d3046419348678c7e108c31e4865805602cc33a86918e721a42431c8470c7d218617382b090bf09542c2485d872a009a34ec2bd0c4d197632e869c90b7148c1f384b690b30e2423748578bde009a42ac62710a71cac428c73f0e79213e286863e909b0b9c318484b89be12c235ac6610d691c1e395861a8ddb0bcc013465f8cbe1bb2375c4610e0e1c6c37546e98e7e1ba2424c63d108f1ca4422c7450e85210e2c58841905e1ca241fc4bf0c4d20f61d2858a907718f441cc7430cc61ca430d48378bc618c241ac72f0e911b5e39386d69067198c394861c9063187440cc8190d6120be3a2870a905b1044013482b86f615ca414c5510ae1209e12e882585de0bb4013481d880e2072411c1c10b9520860a6825c903f154c2e785b4903b1024317481b8e06206639f872a8d771aec387c71b0e1d205e0c081830fd31fa40034815856204642584813818212c2408c32105611fee003815b0ff5203e2768026901b0bac3f8480b8b8a172c0f888098812009a403c2170295201633a8803803e194632886689003192c00347ff87d217223fec0070ff7007c32587370ccd1fe613087f78e521fd63a286b68fe719cc39b86e28fe317ac2f480268fdf0b6c15847ed862a18f23f5c2cb0c490ea61d483e306d51fa6015864f0e7219d23f3c67500551f9631187e38cb61d023f0c71d0e8a1ca23efc3670b851f7613c87988fb701b423947d98f321f5e13c861a8fab05c42c147d384e609e43b847d18b2e1f123e7c0df004d) (ReplayFast.packedGroup 6 0x1124262845e858f0b1c12581d383a60cc253ec4cf11f529ee244847294f3107c2c54a7784360c9a53ac2cb066126d616489b490d7186c435833294e718fc433851694e318041dc4a6f863a098c536c1050c7d19e61fe86228cbf00dc0584615863a01ec131456d8cf21854368865f0d6a1cac230824f0ada1872535c50d0c7e128c18380ab05611b1e16b86570d8d0ce612d833904b90f5e1ae83d694d3195c36382d494cf198c3944a6585c20aba531c2db055d0c6618c894894c3112422f4a5f866a034c1984a5d8c8618ca52dc31b129a18f252cc50b0e5d159e42885670c45238e2d188e28acf1ba4368856708b9295e0908534906320c412548e3850205642a988e30c31295608c81130565294e09283330d9a21b438e4a518aaa155c3264a4f805e0ec2526c0a9014a042c09c4a4b885a12d2524c10d0271291e242847091fb056c47e4a458bce17940134a4380da0962520c2f705f2009a416c6310c5e0bdc17c882c913318c4317858101de22624c6c449131928fe0f282b4947b0ac40f182b683fb04242a341ad83fa050c0d64a3b85620ad410983b6947305c42c04a37821a04d251ac1710bce179412b825b01d6009a3fdc1530ff528ce16885db0c4928c62ab82350da128be4018a26945b1fd4331826304c2156c03c807b102d28ae146867c9453043c0414a27883e041c3f34a2584c6080c1324a23809608dc1264a2188e211cc077885c943f15e42bd8416943b0e3c4f94a1b8a26223250cc4490945285e02a88c11033206412641cd827a07340d741418282057a056c0af015a016a50ac3bb06ca0e62509c4df08e1282e27c863292f725ec27c8a0a9423148428f803290af17b442b4a0f81ca153a506c4f308e1282e4bd89b305e613da504c4e30a321522503c48b09e6274a502c4d514070b1431344398df6244c21c866694030b0c31241958bae1892043c087032927fe23789fd86ce10141cc49fb93c21de24fcc6650cd527de224845c93eb0e4c4f9c48708dd27c601a807c93df1224238403f820600fa4f6c39308e527ae185863e93cf279c25749e98b0a1bbc2e449e7822612d2093c1270cda1a521fcc53307f214c24f2c0df008601c24f1c7f10c6927863b589858502261439487f513bf0c540bf896a840308cc12682a1053e013c080820093bb178c31a49db8802200a0a7c14f049d27662f18584918b08cc15f88c483a30b0c31281d1053d1b9e2ed86e6931708e44c542a38c7e0c5c18c86270c4614bc4e082c307f6201211fc29f054608fc05947f98b3a05fc3fc861893af0af409283328d57133c35549d581d202a207ec0fd007602ca379c5510b3215ca26dc4db0cae1bca4bac14b005a062a21cc4d3087121d640187e70a1e270443a84d312ea14ca4e9c39308dd27461c6846e8b6716cc0d749cf889a013c22f49c18a1e27024e6c6330c6217bc40749cb8aae155432746f98bfe1ef228bc6590df2145a4e4c44b089a193a4e3c1fb040a064a1b9c61b0e561ba41b9436186c21b424d4c3b90fce199c4d4837d08c90dce1dc86770fce199c4d483730ca62716226804f13590dce225837308b925de131894d12ee01f24e1c45d06da16124e0c8750a5d26fe05584b0937b0dec2ba49bb8c7e26e61858798936f06dc2e246ad806e02cc34986ad043d26d602b824c802300440ca48658bce1612100c20110c9249631989250c5d26ce3f88630936310b448c467b8cf60a824d7c50d0e4526b645c861a9357156c2ae87e88cf719ec3a549a989a21334401445b849e183c22d8572934f112c226864c934b114432949a38bbe007c38b49a18b2e186247ac7030d6215cc47a824e8e871d0c394499f8abe267622786d093371224237490b9216186225ec4bd087126662ce876a887310e42974997913e18fa4bcc9790c2d26563db89938a1a1efa4c8c91f0c5d18de15c8636931f0c544b5498d80aa12ec22f498b862a098a4c4c61b12f325e4394498786320c5c40249858502186a4c1c97b09fa13ec3f886ed0c61260611886d0800f0dfc00386d492ff08e4368497d84661b424bdc62f0c660bd617a87f092f3211439149778d1619da4bac1270cae1a524b9c4cd12e30df422e496f8aa21b423afc96f050a09fc3af496f8ec60a043b8496d84f609cc3af496b847209824b4c42708620f424b3c1c10be5259603782ef04b1235613e827b0e9922c610a821902951bc6018842d0b961bc40e14745886210b41b5473f8ab22352397c7230e5d1ce608980c28e6f15442e7856e8e5f224c3be47278aa615ba392c7c90b9e1f12391c3150c7d1c8623980ed08dd1c7e11581eb03be171238cc5c30de217ea377c1470ddd1bde12d825903da05da378c5c303ca172a377c1e102e91b9e0ab88288d97190c458422d841208b200fc6cb003d001e365800680571bdc01546858dee1a12336c7190cd9195e38c86568cab1c6432a46ad8e321ab2229c72708a5194e39386528d331c9c34c468b8e4e1a2a332c7270cc91b7e39c86de8d471ce435146a18e6e1a82343c7370d0d19c639786708da31cfc38f46c18e7e1bc235ec73f0d7900fe3a2803e8cff1d14377467b8da21b0230ac7250c2919e639186148ce31c8430a44538dce114a01fc67f007d00ae33d802a8cdb19e4015401f8ce2007a335c66b003d195e336801e800f195c00346558caa)) (q (ReplayFast.packedGroup 6 0x2eb63af861e832708c40c94907920e1f225d3c5510ab21f0a0b0c02f02c215ec5d38a4b07260e5415682a90176052c0138b9b03e62eae11485ac974f148c5d3816097532adc2818436974f15ec018800d095e12c41ed82ad072e052c2d3818a82c3292c15682a9174e0f6c05d8161004d238e3e4876b0f8a238c3bc4161806200bc2d5832702c208a40f94ba794960aa431a836d156e12bc3e683070a16165439288838f921f142a9863f110615ba5d2c6350c5e0b843244ba3899e1efa516c4cf0f7526ae12b825d051e01ca331ca2d0cc60c6c4d54ba187f62d4a5cfc52500652e7605f80329737085c193470b8b2e1c2c5784a0b82e20a2c12f46cb8c86282c3654871850621c25ccca4b123212d21e6c383079a2e5e201836a972b009c4128b76972710444124b91802e125c0544b8f89122b025c6c489171201b42388411123e29045c5c16d04bd2e260368a7a970f1abc0fc4b85844e067a5c1c6990cd52e06013839508dd2dfe0f3822a96fb124c5a2847096f705cc2f9858496f30eb42414a718c0629c25bbc06904b129d626284a693b7112425d89ac8d9b12c425780bb07c2009a0ebc2cb0d9a1d043a48a7506661fac45a81d7154a03544ed4b7585d219ca5b9c27d04f21d4a51bc54f146e15125b8c6310c5e13ec5204b6f82ca160a483c5ff120e1cfa5b6c16304ad2dae0de803296d3215c31a4b67856a04440624b65826a151a5b1c2df05ba009a5b0c63516bf0bac5aec2e9004d2d6e319862f05d6215a149c25705260972567c1dd159d074e0ec81d296b31d1c35e892a96af165c2ce876896ab1f1c2d1876c96a707745344b518896113440b424b8b2e056c41481dd04952d3e2a885970add2d3629c84fe969713ac27380269693096c563c163001d28e62a98ac692f707b40bc495583de0972439c91f0bed20be0b88a390b06104c2f94709861e1e6235ac1ed01de0c0234fc069065b0a3412c426f8fe21712041c0410105075608c8954832709bc0bf85990aa205642b987010e1220bc3fa869f0d6a2bc42c7826104ca25ec0c9824b049e108408181d5065a035c1dc8872968f11c423a849107312d1627884f5004d2d0e3868af0838717242e1821503852d0627684ef167f29044d94aa7954e18ba390c39313a615fc2c18721082a07bc013442b88560da41f54aab8b2e12ec2248aaa8f67043c3d94b3d81ca04d259dc11916750ed62d0837b07692cee08884b08cbf06e42e24101894e1284080865e8fc3154c3f04269862a08e41344aad821e01145564b3984721dba59bc78702b21d8259ac0210a111ece02280c2866f09dc19b46ab8d561ea426287b2966701fc03a80a896632cbc25b84af01c610342844b2f884a100c2224b2d85fe12dc25780e308221422595c3cf07a2102c1ce4a17802e06a247ec2190065182e0c789fa8c130a0c50b45d38ba623f2281c6090062182a27fc4ff0046140a378c4350de1237e2ac88de8dcf16643734a0d890a2832575c42b15d5271e0a389c6945301145144b2980c2011a593c4cf164b215430f4b2382ea1612590c2e10c652c7e2ca857e963b01242324b1b8a1a12fc2974b19923212ba58bc00900e123e626788f884e30154138824c962b09c44774b138a1e2232588c06d161f0a3c12d4b0d85821892585c1710516095a584c14702ed2c1615c8b04960f01b412e4b058e7a185a4ebc00900e90cde18489d683f30ccc19b81f9043d2c0e006839c960308c41324aff859a189257ec6070c7a080c5784afb8e0615ba57cc00b00e10946358825095ef075c0ee833695eb10041fd853495e7075410f4af18aa21632577c5cf0aa623342b882b9029a095a576c1a9034e05140bc4aeb86d20ec2574c0d506652b9e183863c95cb0b3c571c4d90c4d2b8626b837708b92b7e05480a7008201d256ec27904cd159e2b3837e95b72a941994ad982d6097256bc3110c0e18f256ac2bd0c492b4e039825c95a30fa4257408d802a023208fc11f0a612b3e0eb8330959b185c40d8572959712142374ac981820ad2563c5cf0ae1214e4298622958b13143114943818212d20c3c943030d2b0e02489ac829f08d40a74ac180da11c255fc5c308660daa55ec2e7055d2aee4888788957303b4457800b00e52ade0e085c88be7096c12b80eb0be52ad612b82e585c60b94013480784b6095c2c0858301d6104c2f9c1f1004d16f62de81ef100e17ca559c1bf055e086c2e24ab185620adc07781e3004d2abe20a80ef004d269622789a4955b03740614aab8a1a185c39587290e66242448186c1108a1bf41be837b143218fc4e0852f01fe081c3f94aa985d218c2553c7f105f218ca468c5d911a121ae26f8a468a5b22dc313852d10d52a9631e8867150a07ec3f34aa3803e1c5c2ee4a4b949612c2136c23104da0982550c3c3115d2a7e07780e305652a762098398953712540384a99880a0faa32dc65b0d992a5e07080c2952b1d2413c865a838f071c0f9446981da140423684690795271e0f081c2906303a409b47fb84e608c4418437586fa0dd43fd497b82fa271c2c641578c8625ea0a8c15702a21ff2549c153046a093a44dc89b08c12a4628a863e951f19141a94a8d8bfe18f2545c31310092a262578a87886a170a542c0f901f618fa11ec23d089a1b4220cc535083210ea541c2e704b92a06262862694ff) (q (ReplayFast.packedGroup 6 0x1c164fe8399082212ba1a0c4e911590ab649783548553137c456421b895e2ef4017891882c317fc3e440e984360584183859501d20d9c382857b0552203c27182e9139a19241a081f3055a2f9425b42a981d21c141c683870af6086c4878bb106ce05842088595149e139415480269653084c10681f28553146425b82ad055207cc1068bab064d293e1838509017603b425b8c070a162ff2382c21b01d2243c5f08704921f0d9c2e48bc90fbe0ab425b811918191c160b08be901d20d941b3821b17621c14281890f063e00cc2918436921f203c17484e30c9218c2382c16109720c1c1b685950e0920c60dc85c881d3086c0b08411060e165423380e909be11b42748b4b17e61914610857b07262a846038be7149e0c8416e822903e60ab40da8bcb031a243c1ab819f10620254594800e921f09ac30c8729132e1fd42858779121e120a5f3c21b02c210440188be7001e0304023847f11c130860b080e904360db42ca84e9169612e41838aa10e092fce07485ab072616b25d8c11917612f2e575847d096d293e5e58a4f064d2f3e514848297970c9c08a811909052cee30b872b10a21f34191c779116a1e62074c16108ce086c208836d0b2a22b4457857b078a0eec1e085a701d213940138aa106452b7e0da800e95432f240dc85c50b920cf61f3860c8647138c27284b9060e0c8c3e6896d17662fcc39587290dd2214442287790c4e308431f850b067a2a840998ade95431194122805517950c8e27182e5156a302412e833d0c8e0c8c14c40e9915a10441b68b3b01d22f245508bcf07ce172415684b681d312e418380e9101e0ba44e68649063e0c84613807717b6120a613c96d184d03a6183896d0972142432287cd004203b407480ef17e6309c18f80770456028414b8356984f2ecc39488450fea3084481861304c52fce5d9872b0e5221444228779116a2fca59dc411181e2ad4284882d067e1922378c1b903e50c8e04d854c843705841918bc916760034378821a984704640194b3b86462f2459d811906512a8625485c3086a1832233c46715412cee1918b3b17920584611839308ce2f041948115184b0ec42414c23915e2a841dd8bcd0651215642a86168ff309ec3fc421b80160fa410d4bd389ca009a191cbd30645302628c8c0f0a110c8e0b08c090645308654687ac983f3074313878d0f621dec3ae82330c11307638d874098371864395872910a221144768a8d0f95303e07680ef04b90c8e59d81610646119c275839317820ec46074bc1805e2f0219cc82514150c8e59d857b02c222bc55083bb0782169c19184ef181d0c8e2088323067203b4284833d177e30664128256867b0cf419f854c86730c8c19c8bbe982f052c00747758f0227843ba4c158f9a185c47dc72b10a21de447d878a98270b0415e87709823011c0074b3b96760584608811909522ffc1944c11967605842088a1518220f0c241811517920ca2608c411073e27f4275846718152cee5e981611676104450a84eb08ce303e6058483123204545e04c0b89061ecc25b4c0980160d9c10d48a391460cee5eb833a976300bc0888919096d2cee183859517ca2cea382c7cd0e4a1c1259dc16105fe22b4005821b843612da382cba70c461d0439d8705108a15bc5d84ad18e560cee42886230f99086e0718111018505860b0833b1812086c5e48ad1071a2cec5e38c01001d2b4619d821b179230240b08ad1023230046058387001d302e568811918120cec5e48bfb1815301e172825c8437086c59d8c0915a2301c600833b02c2303c1c2800e981f2cec4fe8c0a978f204c0074ad182c20cec604881315a2003a10dcc090676058417f8bc7128612bc10d8c0b9816303621a80329817171c15684b48437086c3ef800e8de30464378803298072fec60183969813301c59d8328977b12bc25889fd17da2ef2603cbc90675301613e8756980700940e14bff8436170a5fccb9917ef0304007433b82c20cec2bd8bff17f22fdc01985231026220c2574bf98062084c1068919128612d400782a901760e2c5fc4c01806610b44a14bff97ee0ca4018891906460cec2bd8307095e12d42858bed067216545fec7790c7e1d2443688ea95772aec3b04bfb880a0d9c1cb460b8f1a182c3b64bf983e6009a5fbc02f12322f1a5fac23305760a825f9ca8d0f2d2f6e291803286772f6c19d8161173203040078be1870a16a258ccbe10e91220e1b3800e8677220c31a862f06760c8a441cb3b060e0ca458c850b17ae0db42ca8882966f2cdc3b74b1980622c625f8c28f04b12fbe07087b297db010c5e14bb7974e185c395870310a21f343928bb697d71c943124be98782102c1cf4bd980460094180439b87760d941cd416182c22cec0198bc917b12f9e2bd8bde97b3058448c8bd897cb142c4cb4be38e9221b45d94be18e0a15ca5efc21717bb06ec0a54bdb85fe2f665e984ae97af1c943e64bd596e618625e9c50b060e16544cb470d8ed21f0c546870d12212f4654687c8979f2f240198bcd822a120a5e5c7f90e992f2610d82130b892f1e08c811109652f160b380269787037c0614161805e05845e0c03106512efe4fd878a977b0f0c238489b9136185a5ddc5590b192ee63768634976f15bc3118a2d945a1eaa5dac031005e0c9a5d9c96d0c31290e1468a42976318f45d7c5ff0f85) (ReplayFast.packedGroup 6 0x201247dc8ab030a00ca47bc7090c7922ae5ee803289670104074860b186911fe16d8a2b15a5066602088870af603a430589430b2a1c142d683971262008c20589ab0966220c0b084af096a11fc2858a490556242c1358b73014e066460b4883956e003a3bac5c3042a1832382c57b07220b9460382af05622b7c3e7460b880a0bfc172857b055e0ac460380c10f9e06d444141938f0e064c3b0446797fa11c214bc3150e1907f65fe8b99123206760178bec812f085414b88f680cb1ebc5d187cc808316540fe857b00ca010427488af0b4e2efc27184e9082212e41b6882d0c921dd4413404180ca119c25c81fd0af603a42ca8041115e16b4275846d1696137c32280970452067415c87cd0b2a21520cec19d06a20a4409b893d005e22ac6124097812e153630b872b10a21c143e6409784ba2c3c0f18bd510da292c3a087490b8a23b42fe8a528083119c20884b90af616541dd83930b4e025c3058c09104a153424180ed0082095c04980728c17182c47d8bb28a9b1044413409787820eec2338411097216543238a971812025c24180ed00821424039808f0a992a5e3af86190e562144382860a812f0f041dd8467082230242418c0f04b6142414c80970a991dd602486170e561ba423287ae84eb05fc13a47058c4e304c3b788b50ef91a763c5869d0f31019654381fd00ca18d454b8705072a18bc31a86ed0c920a5c3ba4a978b4e0e445208bbe9513124c560406580ca2a1e2ca83009497058417e44b38c8e14642598545091a2eaa4dcc2730ef1256e59e8548808b011400747398f1a1e1426787808603058430b82fd8e52211405ec7ed0f15019617e81fd0af602f42d68705072a0a5c032419d951e06741aa4065964e019418045c180d611c2032c9b908ee00cc238821500ca309c01385c1041e07ca180cb27096226e401980b9060102f605e829787ce2a2205ec0e903fa15ec17e85a712b62a1c3228391017a292c23f89b90066085425680470e3e009c39c805d01ca0a5c547471f8366043611281f2817b00bc01680bd0c1a1c7c1aa810d09612a1e28c8a4f1497292c0fe495b950e0f9c4ad4a8783fa0e442d38b2705fa15ec5df825704ba0a64034805f004e00cc0d9892e94970e4459383bb078615ec2588483008a26e24bccb6b029523f61f38a8686070c2c3c54301804e06cc11181f285fb0bf40fe857b0b2a0c042d68705072a292c4bc8825057212bc25883e7015602f40708bed00660c0c23881f5044e07240f185c5091217f447e801b033e09ac59c86170e561ca442886bd108a1fd45d88a9712152ec63c68be105412a5e3128627080218f40838a9709aa143c4024a9797621e12525ca4f0eeb0ec43ba486b8ff61de23bac519090a2ef2382cbfb072e300c2e185c9042a008c0048705005e1832180c2fd03fa0f0c1dd87750a322ef217ecbd903fa15ec2b18bef072e21ac17e8bd9057216bc5938a4b00ce11c423b84b101c20c040e481e30b8a17f43ec872b0e5221444228a530f7e1894313840109aa2a8a525ca97149626e2435c2fd17b2293c53389b900ce21aa5f7cbd903fa15ec2ca83c30776169c5938bbd0a46142c17e89b908fe00cc10a84ad008e03ac02f830117de078c4864bef91aa242a5dec4b117de120a593c02f017a14942584775857216541c985a7072220943ba89fb0c161d843c2876f05022c9a533ca4f0a3a02f42584a4f87ce146c25749b9925e2dac007492f8b8a23f460b41ff854a0a840ff81ae903326e43c5473980c6209a1e2c0b9001d0d061a88355052224ba0aecb8302b9086e533861683fb086c1a083c5005e279c48c83e113fa18d437683c3078218bc324851d03fa12c229dc8190c310f1610d83410b2a293c39c8c390c6a18bc5de853b0a16146c5098bfd01d60f844fe8027078a07a40f681e30b5609bc2fe88fd033e09ac4854c398e72086c1a08c3785fe30d628c84ae8e73293c10d83410b521ce41c78b598c5e2ee4324473986820bfc39c84ae8def0a6437b4a4f84360d04527850b0c6a2e6415c80ab0f162d64391470581862dac21a84b28437086c1548c350a3a1c1425883c3078207f261ac59512f230d2613c21507c2309c2e281b3181908562e182150b9130d610d82a9095e2ef417f4c338fda1e1a10dc595043625e62858978985f1ca44228c2d8e461e2a60ac7d30c312fce0d98863001d1ce6456839d05fe008c01284b50e7200240e14863830a052a184c77904e6093210dc21b0b5616a4596838f0786165443184b908da2d2c1848c1494a71fb43c640bd805a183405e4863895e0f9c2388bbd17e61d76016860c861305b412e825b104e0ae4135828f17aa1cac42886270f1a1e6c3e0875d0612294a10dc595185a0db4617821b0a16218a618c16d04ad2eae323854b021204d2431c7cd0b2a185c3958bab10c530be2ca82ff095e14643d787cd1746228a4bcc9790f1530b625c88a298570b041524c298082003a613cb6b0b892f9e0db85c8817b02dc05e8be7004d30863af890a981b009c032800e97fb12bc08984b497e712c43e7804317cf26dc0074b3984622ce2089c11317d92eae3818baa97cb235430c4be1862a1e325d5c31517552f2e1e183c10a892eae5d58786976308e418a892b0fda29bc0e88867058a25344024bab8e6e1e22527c4af04360bfa487cbaf0fd9)))) (q (q (ReplayFast.packedGroup 6 0x30c02388fd022e2f24611411791fa1dd41f484a907c2045c56940478082030c2c28199008e220c0c383e107ce07040b485c50d9a009c3068bc9153d011e060839f102612dc5508bc907c20f9c01380470065061e020818683330fa41b585c308661dd20c3c18707ce2afc007418783321dd2061c9e7018601042c281610b2a0d040b8816b073e05cc0c384b1095e02ec01383dd001d061e1cf8187095616b4007854b87560daa061c1610b2a2edc0618341860e2272155c4b1095e02ec1ee80268187030c2ca869d0a96059415582b7055e030405d82b9004e003c1a087cc85570e7c15584b1096e101c558434187ba12bc25c8854855702ec01381c50556003c10483dd095e12e4182834116751a76061804102de16121acc7a50f92003c2ac873f11be0d6411e83a5102d150e30c88f70e510e7e0608813147a0ac425b8b4b060a03bc20385088187165406183478a16241a061c59501c2010406180bf0b0a1bbc15b40e182c20e7a061c54b0b2a01042d6869d02ea002437782af056e038406180270e7a0ae40ba81450dde16b42818543006608741a483470d521cea39ecb4b08ea2a6c237473b8f9a165430b872b10a2019431346a9860a111a34ec6ef02c207b41cf82ae8a9b00cc1d4c3a9001d152e02085848a8710f41ed83ad1751111e2a583c70a910e7e1838be30c79027e377809f02e90c8e1468b94808f04540768046860b13845e942b389be11ba0cac2d10329088e0b98c0684430ee43548220838f0f8c0194197804a2cd20c3c4b7080e0b94074c2b1056a084c0e240c383da0c1204fc1ed05650106451804105fe1cf42088bb1013e13bc1cf83c3142a302c451804105fe1cf42088bb1013e12dc4078be9142a03a41748831017e16ac28184370066088c0cb409f8e7a1044451804117622cb427282ff073e0f0c50a8c0b0e7a1044451804105fe2ec459684e5004e20c425b80bf17d2285425c80e90b2a16ac281833b086e1cac01986190446065c1718b630fa5010639e84110af6027c020800d06ce0e1c0c3880f001613bc5d884b7018600bc01681c70156138c1b288a3181612641918446838f1bb42d687750452071a223cb390b2a1dd432486310572185c39587290d7a211449483558f12231c3be4323948229220c3c09f00820d9c5d884b700161cf407180c3005e228c1c383650af603a42ca85ad0eea104407185090186042401387b30972120c246853f1572061c1148355104e0ae460f41878a9a26ac12d826b183a1a745f08c1a821b21b45ea409f8af6228c5d8873d082203a404f880f09de138c17489cd0c92043422383bb07822f6c281832311c2169c1c3857b001e061c49f444797f60e5c223883106ca140c25b84371739027e39e841101d2027c01380bb01de0ac20ccc3e9001d027e5d8873d01d2027c1dd83c117b6140c0cc832397b210da0ccc0e90e7a027c1c38bdb03322ec420884b911c2169c1c38595001e1f340da82af05722d8c5d68626813f03a439e8bb111461044010850917f60e5c2d688310a0628f405f854300160d9404f84b90645150e1b2802108222d8c54b8229006610dc2a0854306a90c8e3e6816106461cec47bc84511ed027e2bd8c07156a01cc04f809309052eb63a0886d1759228e39e84e9097203a42ca8bdd0b520e1402088a317b62d2a5eec73d169603a42bd838d008206645ed8b2717ee28f25edc83117b312ac51e4bbd83c61722483c76b02fe241a5ddcb6305652ede285871a9763279c39e84a9042a2e7e2918b9e8f5b1eb43de4351855e08241a84a978af60e2c086cb63021a009a39ec73d06ce2a5c2574b5d8c6a0e245ae4bab8a16185c3948ba3908a2ada1a0c64506812ade384863e821b06c40864a978e7a0d9c04b89e78a16165438dc71b0e922b7a449c8930f2924be01981890439065e0d8819703e522ae13c827b0ec51cf639e804101d222ac49780e900821cf44558ab7152e03a402089e711552ade55b84ad0c1524be4978405022f24bc256860b056e06e40df802701d6003c08b8c0095a71dd44f3c4ad056124be25a82ab0b91045e08b804691571cf402080e9095e12c436683e703720abc0dc80bf102607b4497473d808203a40cc88ab15a61cf44d889e7174614645d24ba38a161f345d18beb05720abc0dd8bda97471cec5b5c84515bf058431d473d8b2a2dac0da82af05720ba416e87d317ae1f3439e861891570104569819901d215ec56f8b2716d626c44f38ba30a4622aa5d1c18517b52dae25784b1080a02ec0134b278b2a06d449f82af02f60b743e986190e621ca4387884502c218f45dd8797861e1e5a56fc57b0b2a16b41c88adf0a1626c425a80bb004e06d415782dd02c2308256fc4af0962246405d8031004e062c49f4ad397f2010254bc943001d24fe0da814a832f065c10e460b83820ada0ccc04101d20664305841108da2d2c386c2e5127e301a382c795061e1c32305c0410332182c1e1846b0e0a16a2456c2db14851c162bd8395180d182e0748041033211c4382806700de16a41c7860a8e0b019c03783950c170b940138adf055d066602080e90332104445688af05ca0ac40608704833303a4020860b0332294e23b84ae9493097404f82568f5b133c3d644b390a22faa0ccc4b30332010444380e90c16250c1b68595001e2adc5db493d95fa) (q (ReplayFast.packedGroup 6 0x154431d863f0f32181c3e684210e7503ee02387c502121ebc2ca80470b520c1429486470b56063c24d848b0a8a0efc1d487d300ee186439488450fea2adc07d879b120a1dea182c4b91675042602381090f89039607280e704b104260848647008e16a42ca833d060a185a19ec48b088e15141df83a9155a12c2182c72b10a2126c2ca80470b5614a408487af073e12e4182816d06790e7e3948845031e09ac39787cd01f703ec3cc433d84ae23b43e642ab82da24a43f185f300122f9c4db8bf30679042602387c50aa2011c2ca85ab0b52191c30b872b0e061e24394884509160424155881317a20b9455a8c07060e0a3c1cf82b1017601ca155c16d02c60c141558bc6902713842208544821324a450f8813088e12c43668a4f001e0424171816d00662f7c49b4a1f89ca138418282e502da06e456489aa942b1cac38187890565280e24a8ac08427084c1584a0183620aba128c2510e55116e38186b108b61b424f3c00900e521c64388055112b225439549cd851605b40cf4957809214ea45ac2bb04fe0cc20fcc78504661dda06ac0d503f110862ed88e503b2189220dc76f13d61dc2165c2cb11690ed6210841b0769250e468860f15c122d645a831309b600ac06a8b86927f091c23048cb88ca117402b88ca927b04b45f6492f85c630c2474c5db14011f8e007805f161d0ade4a9893c818303041cf885b056e14940df80328dcb007c40186e50fce10ec47446e78dce1f8c470492987d2152a486c7230f091cb646d82870e5a1cac3948733121613542698851108a1bf4302860711c214ca47ec72b0e621ca442886790e1e21144708afd114523de520863491e31364501473b90a219e439d47db8fb618f207dc6190e522114398870f15fa1cd4330872b0cf2214457288e10fb619bc40188670d5e1f9c10f80fb066923862ed8afe91af143c28884cf077221d431386e301a610ec29a48a38a1e14443f3880309aa0b3c313417d82fa181c578489d880215ba441c7350cc21cac42882cf15d2189a33cc8510e06176433c8b4e8fb7154439488450e621c3c57e8639020e1f6c2c548438c0e255a3f5c3e1082d1f6e20f85168f3b0b4c5714533803e200c37287e708762a1429942b389220aca3c4c59506da23c4020473f83c22c2239ec8cf099e244c1518b530c4d1cee5728a8a8e6f0e8403b84828e230e9c2c746bf86fa17642b746a9883a0f5a34ec6190e52211446345f78e561cc4394870310a21c3c4228a390e6e245446688df15fa2a340ec83fd01b628ba2a6c70310a22bba06ec0dd0269080e46f841f0e7e186439587290e061ac442285d30ba22a340838203145e1f9c02b8a931392260223fc3ab001d059639f87c8822f0a14143874c80e317dc34e4047822e01c423f85e30b0a053402385950a9a05c40b2816f0386203c1f08bb90ef21e6413f86190e561ac4461878a8a9b045c038847f0bc61614023854d177e0bc434ec173101e27722a6c5e30a9a2efc2fbc1ed0bc605ac52083e1038515e60b9880f0c69153631a89cd09c6192223fc047150d10ce0b080bc86ab1fb41aa404780e2011c42b84ef0176178c2ca889f15be142c25843a98a32122c2414359892a1f6a0c3c171146a1612038c071030e169c3c588d70e5221143a18c2d0c7208e43fc876a845f09ec3b54187845e01c408b85950b5a0c043c587cd02e221942c286170bca1734395872910a221143118ad5097230b43cc850b030e0ce2117c35900e216541d48b390c2e0c543bc87cd0e56214443682c1161a173411743a980e21e2a1acc071150d0d1e0b08742845f1afc3a4829f0c7a06ac486408b820a03ec045419989be2a220c3c7cf0961045e2bb804080e3011c2bc80710bca291408b80bb05ca303c38882b4822f011c0388a450bce179405d85cd0b2a06645b181170d9a12d42df83e7177629540c341178b2a12e430b872b10a2188c08b82730ef506662e687d3033218643948845156e142c36641998972045e568861880e301c402385790aee165411785a7022e0d1c2fb8023081210544a1819908fd0d1e16d81e502ea2b24190831f031624fc2a6422f80e2011c2bb85950b5a24c408bc1170bee102420a8bab095d0666529846e822f00945bd82e303ca09ac157830701c3187c394884517a101c60238071022e16542d380e102ea17dc2048415068e12ba0bac2dd03ca0aba038c9e7008e01c42fb840902d310542574071822e0b7402381e5159207ac01085ad0aee17342ca817500e205a43e6407188ea11bc038829109260274322835682eb011c0f281170af21ebc16e8ac90b2a058430b8849060e2c9c0b0872b0e622124387831d06b105a625c8842822f011c2e68595022e1f343bc87eb0f31045e3a0886d1829027e3ce84cf0f3d011e0208047013e16140cc8117101e2774175802707c2250c441411783da2a845ed89dc813f011c0208585013e05940b7880f0c5e2e9431a82eb004e045c00785191025045e15583dd0a7a287a04fc0470082161406181610a0616542d686ef013e05a40a2880f0c5e2e9431a864305d61d7c11780270c3211043948417108a0f6c5738116813f1614061850302ea07b431a89cd09c61924377817503da2b241d4809f06830c840c3c31f0065045e15b821d1739030e4438173101d027e0ba81e70dde027c05f892e808f) (ReplayFast.packedGroup 6 0x2e45dc83e1012d03763bc875b0f7e1ebc3c588c105060154119872b0ada116c29d86e9089611340a9815b057e194c1ba866b099a119205cc0470b5200540cc80a70172192431740b9808224a405c85190916299c25880dd0a8e0efc07d41fd965e111421485c28333005440784ed09d212e42a880a70116011c2d5859503321bb411486170e561ba43bc87af139e1de43ad87af0506230402a88790e56184c37486b108b611940a6837503e623140dc878a8333005427184e90116165432482b709da2d7c3184175842205240c640a7808e16a424780470b5616a400a808b0332029c3e487790aa2165410087af09d211c4237806b071e07f43c48701108a2a340208027060e05d2100c5510c2e1cc4394870f108a24e41398202814f0a4405382e10dda0bd427683e10082105c1e3862f17fa0d2c4a740a7891e029c10085510522005c2ca83c10bd21fc409780a901be185c39587310e061c3c3c4858b07420f2c42d84448783165402086350aa213b440782290c2e1cc43878af10b1605ec1d0819f0796251459784450852171a053c48f0c0e18142fe82010f7e1de42a88291002e0ecc2ca80a70c6a17343f880cb025e02a4024806b0f5e185c472872b0e521ccc0ad87030dd2211437e89a9169e14441be8532814f0ecc2ca84b909d2203c3d785eb136e185c020872b0e661ba437e80a712520e7e03f800e814f0294053804902361194298853506fa14443f942018c8604cc24b8a0883330664045859504010d56309845e84031e643bc87c904fe1a720ccc2010332022c00a80470b5216543cc87790aa209fc30c872b0e521c0c35e88450f120d54324862f0fe220340758475056d0d5624b83550c561fc440681310f1615241acc50b13750d563cc82b901722d7c3c5830b046626ec150850b137d08060cc801504020cf63248632856f1e643bc82b705970aec3c542018332022c00a859509361e643bc827f0c321cac39486b10d7a21144f180cb05961e2c18582bb046624044dd88670542080428580ab10961eba165c0210a321b320ccc08b002a1654274880f03320ae417482b78f321de43d7878b0aa209fc30b830b04661cac394873508b61b44422866102a6272456d88b483330054271864909de26ca09cc42f0c19022e00a808b05e2011c2d5828b0b2a04e431a85cd03ca05340cc41e58c2e1cac381882883330bc412b413985160bc4618880e817311043f5408b802a011c2d485ab011600543248595027202e40b08199124a142c5b9890a833302e40b084ed101e290431881e517aa1ca44228bd106aa0c1c55e4139802a192402385a90b560a3c00b848f033202e4492862f0c66149449382e7148204e440e8bfd0151066614784ed101e290461840b996822a9a045c59509c630d428c84b103320bfc04580b9174d06660cc82b3077603ee51483a88117146427184b1186a0bfc04580fa8173146427184b1186a24a41f08a4111ee17ac3f887cf01722b1c12e40fb8f321d6c14380fb0d3a1f2207dc3e1148223dc2e685eb11ca1f3c410408b811603ea155c16d004d03ee3cc87c904f21a72045c28f0a32138c2588c3507c2290415587cf17e1005602387c5002a03ec02385a905961efc3bc87cd0b2a0adc47585510f9a1cac394870310a219e442287891466254c31d8adf0c7e22344c385fd12520c1c045878a856f143c28882730c321cac398872910a219e4387884514660ada165c2cb076616543e687bf0aa20cf43ad88db0e561cc4394873310da214433c870f108a1bf4489842115fa2234372433d8b2a227c19585950c2e1544120872b0e6621b438188510cf21bf43c4873d17121eba165c3b30b2a0b2c3e687bf0eb61544287851111b61cac39887290e66214433c870f108a1bf42108afd07721b8c333843b09aa295a165c32b0b2a227c1d985950f7e185c39882cb0e1e2bf2182cb8914062e4c52142cb8aa21f3404285950e561ccc38188510cf21bf43c48b890f5e108446b4015808e1f1400a87cc830b06145c240f3803e030637a84dc802b011c2d48595002a185c2a88a14802b011c2d48595002a185c2a8872b0e521c0c42287890c762b7c31f83070bfa24a4616808b92ce030400740158b2a185c3d785510a5203ec02385a90b56165424d872b0e621ca439985f70e06214433c870f108a1fd434787c90f122bf404586050c7200543bc8517020a09cc464408b8e5221143ed40158aa217f430286390a52126c494851701e6041454280150116052e13e875a8117122c1458133002e22a4054807f1852058c045878b178609a442d817b12f1022e41183e711f5005608283b3031e052c3ad808b0112108400a805313f1052e245828b0266005c45480a91852262c13381630f1605ec084c1c1029503ee02385a901f604243e287cd0b2a1e643df82cb0ef209fc30c872b0e621ca443688fd10a219e4387884503ae2234470895315fa2a2a165c5950c2e15441d985950e5623f4381872d0f120d643ad410981f6011c3e285950f5e1f343cc87bf0c2e1cac39488fd108a223408440fb8c8e011c2d485ab01f60c14285833d0f8a1154294818f0b2a126c3e687990ef209fc30c890b0e561cd443686050c0e214433c866103ae2384165433d8922137c0cc8a1308de01bc1e08a36860b137c5e582b281f7146407d410990a2))) (q (ReplayFast.packedGroup 6 0x30c4013433b87460e943f4412189820482155c51f16f108d6528855f0bb9066e51882350bba06162b086d080ff14d45b8405f891e01fc1488017014a207402f812b03360aac0c2847f09050aae0cd807f16f1066e03f8017052202940368049033625a421884270b2a00541e5836d1141066e03f881d0256005c14880a500be061423f8017052201fc40e812b030a22a446b819b055506160b1818500650aae00b829100fe0294113c05f001d066e0068527002a06941e682aa80ff0a4400b848f0a66169c00a830500fe235c19d82f10b9e003c1d588a704ae023c0b6819b004e0d3c1c1822707de0f2a1cdc4150a010cee43d833b044f020403f8533002a123c46b80c50522005c1cd8227042e067c2f98163004e003c1c183df0a950e6e0198329075a0b6c15a81b90382009c007838312b90cee43d848f0a66169c182808100fe00542ca8291002e17c4470800f087a058c5f4839b05fe06140198503086e147c30b872b06761aae35587cc91c3123c46b83050a6600542d38017001a0eac1f783cb07062094013816d0be62ca40c648d7852201a4464c12f129d0fbe5f4836b080610941f7487b810201fc2478291002e232421e83ab07962e5c247829110f6253c09788c490f70a44034808f10f510f60078163030a00cc1d683cb087a3062464c08100fe0a4400b88c9011e04bc46b8033118a0e0c00781630309235e0188b49001a0e0c0c685f3004d2326182853306da00542ca848f0522253c02488a18f5e226c22487b68b9f058c17889aa8a67020424785cf119214cc1d680328a67123c46482270a66058c03f847e8b9f123c148801700da01a404788a11852173c1d583ce914300340b18417114200cc1d68b2a8b9f30a41c18825004e08a42e7487b904a02e401345cf8b9e069e018802d044e069c43d834e91930a4400b894f07a20f3c097840b118b20945c5802691770a0c11b804b049d090e3818a3902a6174c4288553122a2334100824305a61b4433589a509b522ce522858502e605ac0e18407004d2126187884911b11c6e048848281f31c6c07c87290c2e186c2ca826b04e609f413d87790eb61dac20b8171034a005c40340f98a162daa07bc0f901ee098a38dc50b0fa21c6a44ec1730b011d4e3b182890ea5225e1b68464838b07840e2487982e20a3c12b48738f8a1e942a9837b0b42229444d814d10d70124541486586f6226a42fc7a511761f1242dc2310a75212e5ab8618906714d44aa48238b4e2dba3a7c27304fa1d3a410c9b90c352076148895e902705ac2c243fd83be0d3a1fbc3fd07ee14ba404c17310c908461088616900f166c3d247a18b2e166c3d047f390ae009c31a81ed0b011fae036825e8fc7236c40d8b4e8fb70a3c41747cb829a21aa259c4b30e551e8e5b9861a8ebf1d7c29d479b85ba08941a74797825620ca3c4cb63055d1dee09183328edf25ac3c5473d8f8a28e439e475d836a0ad239ec9bd0f45071e018802f038e12ba39dc39116bd16de2ac85b682f307bc0bc472d837229142e447198b0620242bf4271846209c2386ca850665160e2c181ef0afd1c0642286f58f32058444b45cf831a069a109c2130569029e3138625014e173c51646b987a20f3c205844484071d2435c82028dd7074c4d146e58dca24e43cb41ab860e06ac55e46e582c21902366c16b0211030e1728ab504b205cc03480268083178c061858500821602365c4d10243048429846c987420f22105c63f0c760c1c2fe896683530d5c1068352834b06a40d2820b03191aa6114816f0a6504b624b812d0a9119a602b84d108bd180e30186688d3f0bbc34f469d851e2e32315c44914e914fe32186cb11661bb2154c53f05510d4618f83508b7b07042de45998b2e2bf20bec59902f917de012870c8be708a44e645eb846630aa2e3c41510e5053e140814e87e70fcc35443d787e60f5a2cfc46d157115061b38a988a6b07c455745338522285a26ec5e30b01135601b81fe888f01544d643c78bc615fc1e38580887710242fa44218f4a167c3b5441782d6201a1e3cbfb078308544e385c8855315041e983d106ca0aa2039c04301be01ca1dfc4ed101e29040f7863086fb00bc3ae4375882a17ea0f4c1e703d209721a5c37b04b2095c024814d0dd50a5e14b878685eb0c543c042b782de07ca159c1730b0909d642f863484231ca43fa82038f161e6413a876a84030ff444e41998f320aec3bc4187880e12c207dc19709610376145818681830f9c38c40b984520d3a053c7ad0f95011e3fd876e802b011c00a87c4812f184c4da408b901a18ca00ac595008e16a400a808b014e025c07d80c10b2a1de42a880b904022e641e189e508e1030606080470b52005404580a7012e17343bc85510b2a03ec3ad88c10e561c0c3c48b4f13e617343ad88e502b6230439586b105061fc406586210f5e03741be8375053620343378a230c661b24324832b05ad030602385a9002a022c05380970b9a1fc406587790a521544310859509361d6c14186190e561c0c374878910522d3c159815b0f5e0df41ba801f0182273a07dc4e9101e17ac5d380fa812f029c04580470b5216540208097174e06643bc820193e602e60b080b88333025c0238ba7014e022c00a859509d203ee0b0877901731ebc3ad87c905062304398890b0e1e080a04bc199002a) (q (ReplayFast.packedGroup 6 0x112436086e914410a760ee8449120626b41ff80d7100629a414e85150a261f9a14ec4a3053a18fa229c7810f1a2a043c144198b2a15fc3e8436189ae25c2160c0b30e0d0a961c2846e80e3185c25d84491171010626e804112aa178c2bf83c10a8210145fd891f11ed01060208070850302cc14088e68493106429841ff851619f20a0c027168a21ba059c851058212743588233048226141b080b30f7e05043ce845904920c220a0c24110a22c341608627080212740ed86b10466136c06c8308816726141b0824110a22c341608627080212740ed80b3010a1af4358823314fa254c32b866b0cde050434186a70da207fc46684d5061107fe34c81db02be000400284528167127435e86b110a20b04119875b130a2c343138361050618240288a2303b6100432b866b09b607fc3498699118223340af8729027a21141528319016507fe4288b0d0582189c200849d03b61af435882330506014432b866f09b62a8c34986a71182054c0ff87290166211418c44598466127442882c10c4e2c3420081410da2076c29486b1049a116426d8361893a214458681db0582189c200836112a1127635882c104e6245a1b0c8510582189c2658b0d08021af4119836102821b421b0c49d134a04f42f5414183b62e0c2b4814086bf0d7c1b04a3589962c92518c6431305141e01280210a0d288640183f507fe118e0808462943f0af459241c786da2c720cbc197038d204605f881087a7123c00a83d2848b178c41b87e913b218bc12285a7115d022e045862e942f195c33586930ca60d7408049c7801a284a46fc5d511bd150626e85e3078215fc2a08391070e00c44e38a12942b11c4237806b0fe22d724fcc06d13f11836559860c942717142e4842f07d522c6458860c941f21445404815902a084c25884b5085a00ca40ac0bf102928261d988d693f3096c0b98a2104b1135602d800109a909d613a857d923e0bdc4fc427584ea215c03782f908ea15f412e4275941e282413a4a0f88ea28261ca88f693f3247c0b9825d123e05cc27e885708da16124bcc0250bda2c8a086c10d0e912546265866a92930a3c4bc493986262522386c3130e19237e2eb8939151a28bc46f423b899625420cdc4c50335061611d818493d313140cd872a821f08e413d85a281ff03fc08789bc81ff011408780c4807f211431f8207077203fc01f49df911a181453c498784e608c4537483d8c0a20f24a3c23104e60b4c4a38b2492b71454189863e80ff261c03f8aa6805f110c017842712b51c860a98721146110c62748b588053112425184a1086202c401483d893ab05bc27b49d38b4220bc40dc81b0e4d27361488b9093871364029c053135926fe33c859910091d7e2888a850a61047e288811e83371ba40cd8a7e8e43183c309845a8d77291442e40c9890e1c8203ac2410ebd019e2ce86ba801f019c007405d80ba003a030c061001d010e021800e8017002c03a40c580160312004c009019126f600480c4936f0eb42478482935715ec1e54885933218623f0c43f075a0f22261c44909860ddc4814353898a1eba106c357041a0d4a301c30706a517e609984970a8d0aae24582aa8b8f143456f40ed81da247c274806703c2180a1dfc2f1110a18c407683bf10ae07bc3f884150bf2171c28044578c1e188c22b856e8b47168c3f0464186362534320420d841a2dfa4d1c06b09d611c24cec4d30c4505160a28188932300b4088480d930e0ba44068990930f18cc27e89b292f301b4526425581d607b412a82fa8bdf2d6c48f85ef1551085e10b818a92d71edc286890683ab143449c40b5816a07545e682b092bf0b9c54182b50086037c301495d8266125c2a7439b8c660e6c31848b380d22752416c0e90bc62a9c41b882d01de22ca031c063001d25562f7889c928b01cc12c492f86a60d5c106822a8d6f165c35b43278b8a10bc2e44111856a0abc0888326925308c458a40e581ca04da492c1c105690c5e30383170c7924162ad899c91fb2d145c0410b8216151a42ec5810afe05cc42e44f580de13d423848fb83de05da476c50d0f3d1ed63dd850d0f6923ae307889a91c30c8415745fb804600841778069141617ea46ecc050c35235e3d08616874b0a2c4b28825074922a60bf884083bf077c11548a180de009a44cc49113a51d8e2ce8762910320e4397487b941e28da35dc9110d7616c23edc5a70fb520be2d08616840f18ec103863e903b169c44047e98bc618bc2bf84111131197e209846e8c5711bc23884130f9d180e1738b67157917c64b486b881d30b9c3188633106e215c2f780e3181e05ac07445cf8baa188a1fbc3f708b916c613d89de8b232234302841f0b21159e309860f0b3a237431c87f88ac31674488455f8bc627a22a5c6e9138514d6301863d0c760c6c28783b88a67270409385308a07123c40e44c1804206e4137447f8bce197a21ec49313a110de0378a0c86df0a2c41742458a6a03bc2c2841106ce2ef40134235851624ba0cdc8510dd21124540862308ba077406b83ff0cce195c00f86830daa1c5c1b7843700b209140cd82350da110de00180390acd0dbe374844908ba0ffc360837b06de17740cd8059007200dc36885b10c55066e374845d07fe273c0cd864c8863000c01b862b1432107620e83d887df0ad4157811114ed0f365af82b0874b) (ReplayFast.packedGroup 6 0x3e430c87290fea03fc1c1878b007a1cdc4c5412d89aa04cc247830500be0a340d4812c81ff123c29b853d025903e64128133091e017c146859516ae105c0c383870b06065a022c0070266123c02f828d01f216545ab8169008903e613d8305000e135404a8825051a1864617850b0bf2141c0cb4095800e04cc247827b00be0a3422080950a8e142c04c80c1985e186204ccb570722011204ac27b060a001c26a813308821f34012848f00be0a3404284b90822011459282b9125e2d341c185ab0d9200f2022c48f0b2a2d5c20b83c90756061a003c30504f6017c1d980f9012a011415c882505b60fc404c8563000e167425140078d561864592872b0f721ec43e0878d13b6112411c89050da2240c060855d006a001a04cc2b901fe1864395885108a608e404c40ff8f7e1edc5aa88b7107d030630c872b0e5221443fa862704ca05fc3b640998d562d5c30c872b10a2189c3dc87b10f8e11244b74045851a095c022802501f2123c02f828d018205dc1c888b907560dac20183cb04b20264322820c8183053402280f904f6017c146816b028e03fc196847d16ae142c24786190e5221140a285ab079e026406041458c321cac381836d082610142e48ba70ae62ebc485413b8256020405140ff851a09640a3816b001a01140118095060a09ec02f80ff137a0ad42478085007a0e8424180910b562caa07fc48f010a02044708483074200f207dcb570f9a2f5c4294045812a123c14680fb028a0114095852712d2026412c4045828a0254247828d008a028c0348257004e079c0f08167069e061c08c80c5043a149a022c1450376025407d80f9060a13fc247805f051a02042938969084e02441e4825f01fe009c09d80f1082e0e1c02240ff851a097c04a802103ce078407f834f043b0ad45e041458376025407d8305091e09ec02f828d028a120c040825904ae0c8c0348091029a07840f7817303ce03fc1e78b57069e0ad41b682ff0c320ca45ff872b174e1c0c2b98296837703ec07c848f04f6017c14683a107560eb40dd812f004e09642bc825683770a340428187082e00f40dd808100660c7c54741bb814601a45e2825682d3105c1c3818682772c0c0bb40fb80be0a3412b832302e616aa060c6450c0618fa04ac015051a02540b48825091e03e408d82fd0182061c09d80330d320c1411280fa832f2ddc01340fb85fa2094146825906462fb407d413b860a148c0cb83228183123c07c809502d2209408d830504f6017c1468085001a04ec20b839d079206ec10e80c108890bf604085250905030621480c0843b2d5c30c87290fea2114398870f0e5600ec55d41bb8d322e7c598411b891e09ec02f828d010a0e841d58015030e105c01e8811023505a604a80f9091e09ec02f828d010a00943228225125e0b6c0b483a1075600f40c38015082d061e113839f014505a6011848318161ecc0c3403d96ae18643958729108a1fd401e82390fda1c8c18a803b14de108c000c00112ed00f63c388a90ec100ee35e82390fda1c8c18a898b14b629bc2118977005600f401d86a70da224ac15381cf0b6505162478483011e096208dc2db07560eb4019831f04260abc0dd8bf6812b04ac07c8305051a19141128b31012a0eb408d821d006502562478483002a02541e8411b851a09ec07c812b028a0894097811b060a017c042832b075a005401981f505fa096441283910e3205a42bf42fd913e2d5c3d787bf0f1618642888239062a1f3439587290e6623e442886bd108a1bf457a8a0503a221d2112cb9f0a1603e4322827b051a08920a2c645060a0a3404c808f028a142c5cf822593121e2c10ec2db06a1051600a848f09062cc41d583d3044e105c59640f984f6017c14682f105fa03e4097812b114e02640478015044a26dc12b8033077e15a40a28343069a1cfc5ab82af04390896247847d0be103e614688a705e209ec146806901f2095c2b482250c6a1a7c25781ef08750896178828d04ae017c03485690e7e0d5c407862903ce059c1a78227060e1ffc5ab80e081f30bc414680f9173e1a7c3f8880f095208945ff834e85fb101c178848f00be0a3445382570132023c17e83ad136e25a421383cb0af616aa17ec407051a229c04782f104ae04ac097805f060a123c13d85270066120c1cd83ab06860d340a2822702d6051c5ab8abd043b087430c85fd05f9101e203805f051a0d5c314869f0b9a0bc413d88a704ae01a442b814d16ae2e9c30c872b0e521c0c42285710f6a2b7a203c05f060a0bc41468635114e095c0348501081a104420388910f7e017c20c877512d5224624783ad07920f2c04889b70b5605ac3a2822686af0bc44978357112122e6113825883bf08240ef469f85e21a7c4f14533840e244c299489f93121e2a3c1c00d0385135632184d48e0f0a7c15380cf01f91a6618f85eb855e08241a744d585e2017c146813309a909ee13d84a28af3059c113456990ae15e22a0c44109c2151a1c1c49702660a3412b825902e605ac113832307060eac220836b080e151a26dc9e90c2d1356318835786ae07ac49741a98a0e24ba096c133051a1524096895d0a3e110401988250351128e02f876a893b227c427412d8a4204b222cc48713d90a7628985150c321cac4288ac5150207742628729108a1b043f38459059e1e7414e44598d22))))) (q (q (q (ReplayFast.packedGroup 6 0x9fe02e8c10838b2e2420882a316221a7417286b4805f191c01741478afa18ca072c1470389027604e80e484cf10d421485468497105432f41e5923e079211fc28308e108de2438470840b165c2a8827f049604e40ad82370c722b34327835b10fd035e48983f90ccd016657a899c80730814340803500b2035c3bd4035807200d2102c687077227c41028266839726b41aa844d12ed00ee1858aa5065e1a4440181cb047d00064338239000200ea154c65b066d0a96307856b11350a8e0368bf0853b18d415781b9123d092603c866281a7077436186e30e260b5400e80d701a609242ee417785b6097412c828b02ed0926232837b04910a5e26985d510a50a3e2eb82c312b10a260dc84f6850b047403d808883cb0a940f2425f854a097a141ca1500c109ee4c5861500f2205a131c23114b504a62ec880281ef03dc094409589e2009404a846f080a1722129c06d16fa0bb413d421990b2097a10bc55113be26fa0c8c05f092a0a3c50140f581ae29a2068c2bb046609fc3a487470e961acc43686bd0cc2230c1268619053e2fd419982c70662064406881f701ea1ab2107c55d0ca507962378471071e303208dc86d0276046a0f0c47108de01ac1ca87f283a71bec3a08749122614bc311862705462e8208bc6910181031e08b87528007000c06341b38e6a198439487f5061a03dc19941a18d1601f20cdc2850b3a05fc30c87f715b900461448010831708c4512418990ae01ac239414996be27744ea84dc82771ccc37e8729108a1d7a09cc597159e074c0f2413789a6173a08cc95b14360ee201ac03504c5002e005839e81db056449440cd8312062c10b821912cd031e14e837e818300dc06680b0814b01540cd40a3908a19fc535405795f22a72017c87b081600ba027c6530d49011e4ad82070fcd00fe02780570ff900564c18015007e18a42f187f10bd201bc0238475073200341d288fa808f01bc413403f802a00f417880a51462223c31a82ff123e00fc0f081b3031a011c00d85f3132a30b43a4886d17c9011e14687ea807f00541788635123e13f401e888f014a28c4521803f008e229c13589950181011e2e285c906fa10bc09b80330e3e083c129834e807f17142e48bc9027100f61788a31130600f401f8ba5123e06e45ba895f067e03b4453403f9306178c3f885e912ca01bc1d2833f15061cfc55e401594620294047801505c200f430b8729108a1ccc37e803f0972247c0e487a50f7e1d6c4ca87b7014612f408f8a1b0242181c402403f9462029400a82e10c2e1de439986fd0e5221143958703007a2e944f189dd0b9a032c3db87a50f7e26543e284bd111a1f8c414836d06e2054c0ad84750cce19ac024864d134a08dc01f403d89d2278c05d8814802b28c405280150c2e1ca4422803c802b023c00d80a5146213a400a89dd13c618d406585cd0f161de430b872b0e061ca442286b104661e943df875b0f8a0c645898283062e1f8c12583b906f2199a00ac9830572005418280c713f62cdc02340c785e60d241a28aec814b165418287a081471efc48487b6811f260c244822b0146031c48f84fb09d218b404781b91062130450983e50c19028e4c18489045628c40528ba505c2247c27d84e905fe06e408c8061073e0abc1a1833f014504662448385075604ec53d81fd052e1c6c1e540a5891202943c540c7930608ac5188ba5011f2efc1488983011e18d4237847106921bb41c48395080a01842e483c1029216a40d0408f85220c84518898309fa247c27d82ff0c5a08a4063846d00c204ec08c80330a4e2f2410a80b90856023c241411981021e5c08c82a9090504ee1d7892c818f08a41488a7b0276031c17e838d06ce17241e085a902ea068217ec39f1821029614d8321146227ec148801705fa1fc405289e3143a1bb2052c4fb05fe07f41918a7b014a0e141cf432380c20eac23442fd80d60bf2190c4e91346119c4f183e10dd90c1651885e309ba15fc1ca838d0dda10c450989dd03c2247a128c2510c310bfe27d891f09d206dc4e342fd85222322147c017051e22cc4a442c9859a2bdc4ac42b3968618f2154c369075e1dd206ec0dd072a0e9214ec01f0da9083610683d8852f2954293427b851e2e2a12fc00f08e108ae31485c10fe108961788a5c843b2ca4500420d8dbe1f9a0f3c06d051e05c412d40a1873e02820ddc06f0566009a0d4c2550b0905560aa82d10ff5065e0b181fe830f236c46e417d96ae214a0b4c7250c4505161398920825b05ac515411b8df614ca07fc6550d2503ee164877a81f30dec415856f03b6057204ccab3022102565a2865f004d02465a288a1168d01165a28a46807b26546164007851a001c099848f060a017c01e8519002a1504412838302360ea412c8257012208341e782a9186d00f6146800709aa04cc182848f04f6017c01e82db025a011425c85070a720e0c5ab85ab06ea1864394884501f62acc115834f060e0c8431e80330bfa1f8417f85c2808b001c146803d05b604cc247827b00be025422080990a8e186439488450089025600384d5051a00f414d8133060a09ec02f80c316ae1ebc30c87310e521c3c42280950f9a2d5c3b587b70f8a05f414e409585b60a3431f8307032e0ff415740458a16148428f8adf0c7e00cc0df8800807b001c247827b00be021404a8825008a) (ReplayFast.packedGroup 6 0xc42798a0d13ea01244f280eb00fe2ce44dc87d102171de43cc82cb0a7503ae01889f5065226e43bc80b5167220643c58bd10e921acc0cc824c816b2d7c2078a3f0c69020e238807f93ca01fc07582e9162e079203fc9e3124a00840f2407593ca10a202bc4f300fe015c506848508de01d44ee85e313a20e54075802703c6172419383c880eb012400d8031052a1e845ea8729108a020c15c80eb162e25ec2d481a50ef208c403a4083806211bc1b6801b052a18844f18635153a00341b281790b5206943bc8ab713c2142c0c98483016a020a02bc4f300ae2834242846f072a042c0758b5f10321fcc2ca810c8217015c0188a0d13ca042c40c88070219042e279848508de0e544e883cd176a084c0854057806226e427987a1141a1214024846f00ae1de431a82b910b5015e493805680ff00c42798a0d06d227941e040318062290427d8b8f00fd048e185878480771cac39487350d7a21143308331066618fc31e8867150a07ec28b8125024600ec3a8407f826a051c324807e826b00c452083290062051c52085e909f606a417c82e7141a095409a4147894600c41738a4109f606a40a388190339044e0898470833b0ca43d082fd0c3e211c24b41478062051c17c82f70281051e01882e71032290427d81a909461e84070403180620edc0f5803180620674036849506860a8c58381470e7e053411b839908e60db41258b57075a2d5c5d3884f16321c12125c307157a206211bcb8f033b00c40ce8343028e08dc125891e846f067411b803088530f144d883c0868713cc2488470833b06741a18399028e128c3e88161082a0eb21a1c33d033b01bc0188329004e121c279825f033a0aac0188a0710321f44086c10d17a10aae0da875d06860f2a0cec4f313e60ca4013848706d2044c3ae832114520aac48c41138226067423743b780fe13cc324424b84ba059c1254031894600c427983990afa0bf21d6c7930df2212217ec7a10c3e1ca44228993156d092e12e816d0ded00c601881eb80fe192421b89e2805b003451d80c5005a0edc1a1418d875a10a2018c33d171e12a4242846f141a01bc00d84a30c6a092c54e840f001a07bc0f582930b52068c0c682fd006200b4285843f16c912a6506806f16d1051e32481468353290417385ed072a06a423a42678432009a09ac48508de08644fe85c311620df409a826689472dcc34e88aa893716844cb44158a1a242a128c57f0b0a16540a68250806b00d402d440f8bea009c48f847101d618d2179c6ed05e6103c17880df0e9221b4410440f89f6124c3218133082a103c31740df909e0e6424b80df0dda18fc31e850b064209cc0b0442d873218d44f185e90176103421683410799037e31f884f0a16037a16ac9fd08e9037e1cc863507820c845e889e313ba0d1406f82d4892f0e64324888903e318bc31981f10642248c1e0448f869e0c82159cb6d001d09a613985c88343205c33b81a104d1060e18d860703060aca23ec2730ee911b6193839c88d3123c00b8b330a050e760dc883106820e745dd446789a21334363433b92760cec2ad8652867724ec2c6858b03060cea15bc22905ba06e415b4453826610ac1a0845305ba02e2229c133035a11141398b6300ba009a222c21500660dd4190442b869e0f4421544418cb21c5c1dc84cf119e077406985dd140a10d60938af481530e6431a400b886a002a040c56f0aea155c0ec815c80bb02ec49280f100ba0d141e2400b891e005c2818081015200cc00580eb034d02060408502887f103c2214435802e169c21f8497129e25a43d34431804e10be05d83c0885706b41a7842986e20c82022c8fd00d60112213c2dd05be23f220bc2730641002e4eb800a882b190c27b854e881b02ec1e243d5848225b2064c5a701910ec61a082b0821728441d884430066042c24143cf897229841ad438d877e0f020d6c35706ce009a0a1c0c50085013e307844d08960c841ea85bb035a050c027427f86b6221a071cb89071a12245c48ac108220f3c60780e302d609fa14cc25904ba05c414c4407830209a2202cb5b0c620dfc5af43e9873e0fa21fec07307cd074e28681d287f3279c56c43eb87aa0c821f4c37f004d0f9e15a821301c90de601680e506850d361bc834d0065044e1908113078906764d88919033a0f021f2c49510dd0f8e16187c487c3169c2c343db87b6185a1eec57f0b0a169c37743db898a1f921e9c5a110c90f46010872c879f126c2824009893600221e5c49b1379031624d80c48793126c1f543c5896a1eda1e0c4b10f6d0efe5fb87b687670f143db43ad87c61eda1d5c4e70f6d0ea627587b6873f13bc3db439d89561eda1cdc4ad0f6d02de05b87b6817702ec3db40bf817e1eda1ccc4e90f6d0e0e1ee87b686ff13b43db43798a4a1eda1bac51d0f6d0dc628d87b686d314643db436789ca1eda1adc4e30f6d0d5e27087b686ab137c3db434f87ce1eda1a6c5230f6d0d261ed87b6868b0fa43db427387c21eda014c4c50051098e1398262814f1884053414189220502142c5a5002109de13b8284868723844c843378b4e1aa2197c28b11890cb618f879a865313ec50e43238bce2272190c4af0f6d0bfe25b87b685fb05843e8890a84ff0e7c13f42ed82c6218a16ac47108ea121c54e42c38b420dec48141c5838a2e3a141c36d15f5)) (q (ReplayFast.packedGroup 6 0x243cc87c90f5e1c243bc85590c7a08c43a487470e9620d435986710cea1984163844906b60da4027411580b6122c035810b0f3205843b5859d1091042e17380090b4e1f6c0b8829900e6218415a8213176a21a411681750066068c08a8483077a208c51d858681e7178c2d3880b029103ae2f184c10b8a13dc1ee873b13b901ae3ee87c50f321f4430c806b0e520c0c422886700121ebc30c80e18e561ca442287f50aa202ae3c5876f047229bc070406b816e01ac3e8861901561ca42898ba28157150c3e887090f8a00243d7805b091602dc31086190e621ca43878845015603cc075876a820f0cd4579833281e7066c0bf807710fa2adc1d0850b090503ae30c87350cc21ca43fa872b0e120a6c0c786070aa204e43f3802b0d8a1abc10f833114be0b64136823101c32d4436840b78f3205843e88848805b0b9c27b835b10660aac0168227008502be173888705120262056c7030dd21b4449f882a80b7016c3cc407f86ea00ca02dc05b001202b43c5807f0bc60f1c2ca86170e561ca43588845120217f42e18bfb13b205344618779012f05c42d6407f815a0c0c3c5800900b616bc29486210f4a1ebc46b8729108a219c48087350cc21fd439587030f42265c3e287dd131601fc0828096815b1c2402d80090fba186c3948845015a178c31e85fd0b8602bc5fd8b1e8113178c215835b011211141398b5e815f178c26085c309ee2fec4ee888713b20ae43e540ad8f5e186c39488450c7a1f143d087a50c361cd433087290fea211439886db0e561c0c2d785290c4201fc05583b5012d02ae4ad806b86d20d6c03583c104e602ec5af89e280ff1f143d281fb129a297c308861300fe0b0a04bc37b0c361cd43308729108a1cac381802b0e2a2d3c09c85df098629ca03fc7c50f421e94452885f04021baa02dc05b00fd02261ad863480a7131c029407f8f320c0c0b0863d0e9201d643687d880d70da41ad832080b7002402d806b100e1ebc3bc87990f4a1f4c30d8729108a256c39a86610e561ac43e484c30f321c2431e823114e20b1c4da866680d700243d7805b08921f2443988070c2e1cac39486e90cea211403588870b9a05845e881ab0b6d016e3d280090f5e1f243cc85290c420da41ad8321078202ec05f80750ef21f4c30d87310e521c3c422805b10ae18d45af83490066201c5e88adf03ea156441e81070a2d016e3d287af0c361cac35886e90e061f243d087c506f6154c2e987210ba2232c02d809701e501d63d2827f00ea17343d087c514120dec40d407580ae09fa035c4f7079e05cc435405b8f42086c3d288a5048e0f4a021c9e700e628ea01bc393092a0622018c4c1123e178c31a82b916be0e5423a804904a1002601b80090062010c3c987d30c361ca4422805b0a1a1cba02dc03700861df401887d30c361ca44228399001219241ac81f08087002402186490bdd012e0258079011100de01880090fa6010c2b184550c9217bc3c5830b00d608cc15d89850f7e037c3a487470e961acc43686bd0cc2230c12682c70e3a2fd414f80fb027a057c01b869b0d0a016a035c03100121f4c3bb883901bd010e03a803100121f4c021806b00fe1e54070872e80ff00c40048075008601ac03f87d308aa02dc3a487470e961acc43686bd0cc2186438e80ab04660c2c15d88c317ea22d4126829f027a02bc0fb80ad0d021a84326899f039902de018800900ea010c035872e80ff1f4c41c841a80d71f4c28681f90f261eec3c2877700d6165c0854043808601fc243839908e200c43e9807514b21d24359886d0c3202dc2cb8794816f00c43e98619009201d43bc88ff0157165c3c3404380fe0e644f98385090e11c403a8113065200c400483c101562fb402187cf016e06dc19e8b39103209bc15c85fd0f1619ec3f640b58c7e0c1c14e407580621f4c41c8075016a143455b40e18e9221b44d040b5801203843dd8597075901d603f800900620e6407080b5090e27cc03a8470816b0f945af833c80ff01fc05a803100121f4c44087d30a1a07e43c987bb0f0a1ddc03580eb02170aec30c872b0e521cd435e88450cc20a8445a8333015e127c55289cb12f901fe01889b9073201fc28580b5021626243c3410b816a2064018839900fe142c085878f0ee61dfc06889ea821700c405a839900fe142c40c849a816b02d400480e081d71eec2d0879e816b00c43e98839156e002405a850d11da1eec2d083ac816b002405a80e18c92203205ac031073201fc28587d30c361ca442286e4812b10ec5d2407f826a0f04190848913ca0b52035c1230f250186237838f00fe279405a40578176215a004c09500ae002427989ef13e60e14030806b0652009c24980e10fe206dc2e485c5064e0f241b483c106fa2fb2004c05709e627bc04a89f3070a018403580490652124c0858113001203aa085c02716be06d415582af06d22ed41f6832081c320341f2822b16c1025602b849309e600c44f7899b00d603844f187f1012a247417d81e3021610f42e483270792110c1b48547127a0f02085c9fd0b91038602b849309e6064c40c803113de01244dc810b03c21654070410b967226e43d0810a832713cc02b8493006226e408687a102f318640a3c7010e5104d64ff8320812b13cc4f18b5f092608fc0e08094821b11bc0f083950aee2d8202bc0570922) (q (ReplayFast.packedGroup 6 0x1f14004829101c20e6431a85cd01da0db420989d30bea1e9411481ef002e067c0bd81610e1503b61cc899a81c31f143df87d1015b14341188553010a1864485872b0e5218044cf86d1108a1fd4228894b01de12240a988f4807b1f140308009015a001c146803d14561e843d287af114e05341bd804911d62292056c061015a26e42d7802d0f7e002404787af0976022c30d40df869a02fa041c03f0f150186041806101a31dac3c58239062a1fe2041c06116ae020c3e287c90ed6234c398870f1221020e01680d10106037c4c980ae81bf01845ab80830c2e1cac35880de81a301845ab80830c2e1cac35880d1015e037e3e2876b0f5e1de4076875a815f002417080af00ce0e7c1bf802703722dd415a833f128903460308b57005a020c30b8729108a16bc105863f060e037c06887ae81bf00243f78b7500e605da041c083016f0e640334083801200f40308b5717661ca442280830029018605b802d00c2037c3e287af0eb61efc3c5831504fa143c070861a81bf02dc3ad878b04fa262205bc009016e0a2c0168061018a229c03987ef060e02b44c987d1132d02de06f8061005a26e430d87330dfa1ca43fa88450e561ac437487af0f7e03ec288850f0d6226e43e287c90ef21d6c2a9823100aa1b441318a93016d03ee4dc87c50f921de43ad82310c820154304861511de1b2c31d81d90c0226a206fc02d00c2037c59c87bf01f614443d780c19372186c39487f5108a1f143bc8263018103ee06f89b9113d03ce0ec846681cb1ca4422809481bf16bc030802d0f5e034405640bf891e0f0405f803281a326e430d80d10f7d031600482f10cfa0ff445340b586420f045758bce815b019c004839f06fe1fc401381b908d9019e00482e10c6a278c206834f0b7e0d04532406180ce0184004832907490186030802d1372186c394884500e102564c98c2c80c300b400482e100c20a2c01e823503fe065c453891f012a0f9c1bc800f12ca03143e88161126a0c82030c067015a02d41cc8060816b00b44dc861b0e5221142e387be80c3121c0308470815b002417080ad073210b421789e2815b26e430d8729108a019c041c00913060b840168487010618a44c980b480e31efc3c5831501bd019e004801500ce00b44dc861b0e661bf439487f5108a1cac38187a10f8a1f243bc875b0f4a1efc4c385d304c6037c18383150f1601c425c8399138214343f38121097a200a038c00905c21e845d285cd0e4e0db423a89e50561019e004828b05e200b43e287a50f7e20bc394884501be0c1c18a878b03fe298c43080e5041224ca027c00905e22c2a01fc7c900ce1daa016c0090a7e03fc0b08ba70fa203cc00487af0f8a1f2401689b90ef22684118872b0e62116c05687030d6219d411e87210e1e056c224844b0ba219340b2803f0cce0d6c1b4804f057e0c22016c7c901e61ebc00482f1021600b4224878b00e2043c395876b13420a2c13e834b0eb6001c3d240ad8f8a154c07d80ac805b0024321802d1641042e004835b044902b63d087a50c3a0dec056872a81ff055c00440fb8b46154c3b5856d009201543ad8133139900b627c800902ae190c016884c81e7002429f80f30012190c2798b21167226e4242846f06da283402487c50fa2187439587030d622d3c18485cd0c6d03ce00484f30449011e3748047139e03fa077c64f0d121f9c03e818a81d7241410786d081cf00fc1278565054901c603887c881a312ec045c50d08921cac394873302761ba436088450dfa022c22e84a1040e286c1ae820c818315442cb861b0e5221143958b130e42086c05bc9c90fcd02865378a72811713341fb404788921ba40234089844e096a038c55312fd011e360845f01822862020ca951125002605080410c92002402385e3105a20dc3f4862f0fa603bc2ca80890bfa01c43c98771082a01ac3be82fb13c207b41224071808219240508047011217f43f48595105a1f4c30c8729108a1efc20a890100e102262f1862f106e03bc2e285c303c60c92023c7990082002402387d301121efc3e886190e561cd43308729108a1cc438787af0f8a1de447985510dfe1ac437487030e4218f456b8a27139208143348973145d022602380410ef200243d780a10fa61efc3e886190e561cd43308729108a19243e28aab011226ec3c5808b073e0dfc5af89b28113181c30285110c721c8407d813906e5011e3e880a10082192400480890f5e2a9c25c86170e521ccc42286fd1382011a038c06b0f15011e30b872b0d822a9c05784b912721b3c28680711432045c02340af954e0e7c1bf8b3e81431e643eb87990e52211405b804102c2192448080890f921e2c0ea806a811301043df406b96b610141cf885680b702fc1ba83c0808302240208bbf0082022459c805b00d602bc2f1848b0012169c48d812309ba1fa42bf82b9123a18b412a83870fe6039c05087af0ef218243ad40a1802e0282020c05b00d6022405780410b2a169c10840af8112206400480eb015e1ebc3bc81610c7a1d1c3cc87c90f161564068844912f903ae40c8161040618f2057c05b00d6022440c87db16e6058441d408980d6016c08585e3015e03ac1be8a7701e6022408a89dd16ea13da08acb5f05d60e444bc83cb0c15042e02d848b00d604544dc810b1155048e31a89d50b0104560b081150536) (ReplayFast.packedGroup 6 0x186c395885112a61ccc37e8729108a1cc436d8563010a1e9458982311296210c33b83b9024e199436980130236016443a838105a214ac45f4035846226e40168563006a0984184888b03020b440af411b8c361ca4422886d010a046c21c84b905a2255c4f74119937200b4042832b01921ebc08bc9b9099e22fc168861b0e52211439986fd138204ec3958851119e254c016856301c6210c21a8aa2822b1de402789b905821e2a089c851140a0c6410b410f87fe0b34551410d8b9a214a030c0610fce0ffc1fa869108c5029637480a514fd042e42886750c4616d425c83ea820f0c2c39481b3108a0c5c53940ff86aa12141b480b481f715843a640f385fe0d3c1d840e38e561ca4428884512a6038a078c3a9004d038e0ca813701c503be0c081ae81db0a3c14b880281c7199c4a5853480130024071402f801200ba074c0090bf50196004806481cf002439c40e180122f5a06cc00917c1035600486468197002432240c580121ec2060c0090f8102f60048508816f00243e340af80121db2056c0090f1902a62ed8128805b00b43e2406b80121f1c4a087ba80cf0d541904031902e0cec31c8260805b002401887790f9a1f4430c8729108a1cc4387872b0fea21443df8a3312a600b2018c03100d6063c027877901461e6422a85290fa21864395824301661e2c39487f5108a1cc438787c900ce0d541b480df064206fc18f82730f11019e3e888511466019a051c5970c321ca442287310e1e2bf439586790aa21c0c42880950e6a19840518a850626220c32881068147165c2a889df15fa085c01582cf0d5e035459240958bb618940ec85708117145418e863e8107165c30c8729108a1cc4387872b00fa0b1451a407d90a223a42cb855113be26fc038c315152101ae018804f0ef2212c39587030ed60564379836d0e521fd442287310e1e1214035835508dd01ae4288a3316ae019e11d802c80c3186439488450232199c1678a3480af1e6438481d680631ebc3e2804f13721de43e88030809f00243e640318c361cac37486b110a228cc01886110c1e155c2aa836101cd011e1698b2501b214ea01bc4d706ee21c2018c6190e561c0c42887210d7e28cc3ce8667134e2602016c55113be261c4df401d93d2186a00bc321068a0e3200acbaf0e86061a004c017003a00540168009000e00c401b84210c2e1ca442280470106002414680c30bda0dfc5d2404780120a341788095025a28ac06183e7114e0de40118142806f002400a82f11616005a018c01d00120054003828d05e2005c01685af0bc6277413a84b9009e108430b8729108a00c401b83e9101222bc3ef85fd017900c621086170062022c3d740318e561ba43d4844908be012412c4015802a00c400e8085002e00b400489b9008e1efc3bc87af0c361cac39887290e661ac438788450fea1bf44a5826300ce01ac02b84b907d218a44e289c10cee1a2c030876b00fa05fc580406182de0cdc2a5880716a2059202bc7bf12960214004832b174a018442b89c10196049c298850b00ad019e4a5878b017a0c5400040618ef208c43df89b900120cac310829b05c22e9442b812f017603c4024830901e6093a023c9b9006200740428017005a00dc3c587bf062a186c4c4872b0e52144442287f5000202f201bc5e30012019c1f4837f015900560188017002a007405483990912043200ac399001200544ee86ed072a09cc2af4031805a00c43df87af006e1f2425d84490a1a1de44dc861b131208c4395813b030a267c0234037805a1efc01887af097616bc045882080631de4030802d002e1efc1ea8031003a14340388037072610644834071805a005c3df80310a1a10844834061805a1efc00b80151372186c39488450b8d007600b802d0f7e1d6c13e80710f5e186c394884500c200743bc80a3018210ca051c00905e2211404a84490976028a00ec02d0f7e09f430d8729108a1f244a587330dfa1fd439586750d621ba43d780170ac609c44948263003a05843f6401d83b201544c680090656188423388bd139e2704232860f08960ee433b86590d861c4c32986e105ae04f41eb801d0bc216e2030c071005a1d6c13e861b0e521fd439586b10dd21ebc3df8017001216bc030877905e2013c4ee876b0972022c05785b10f15018602a827112520ae40304071802e09d401680170f7e1d6c13e80310ef22304394884500e202dc1cc80570a162b7a05bc75b0ef22304394884504fa171c018c009002a0c1413a85950ef22efc05b80310bfa1052060c00905e203a4062833f056201cc05d85f710ae0fa45d240ad873a0d3c1e8406193ba053425c889713b100562f18009103a005202bc00905c20f0402b8634807b19dc4d28516802f00b40048061010a00f43e287bf0f160c5400b80070f421e94417872b0e52265c42287f50a22143c03887af011f08e42a88317043608f422581a0802f00f43c58239005a1efc4dc80ad011e00b401e89b90f160c543df806100120bcc00b408f805a00f44dc878b04721efc0308009011e02b63d789890a220302054c3990912044a01ec06100121f1401e87c90aa602a40038a2b115a1e940a688a50f5d02a601e802d0f7e0024170806113721de411880170f5e186c39488451296030200bc7790f9200b43df87c5002e2d5c47180ad0b9a02a200bc7c9005a)))) (q (q (ReplayFast.packedGroup 6 0x165c30c872b0e621ca4428870f108a1fd4474804b022600ea023c8190efa165c02386190dce066c39587310e52220c387884514da085a015c015015a02dc01580c50aa2165c29482390c321cac39486d1089200ea01bc0370a52019c3c3861b0e561ca442287f5009600ee18a8239108a1fd43918a5b10ce00ea033c0370a5200542a885970c321cac39887290e1e21143fa859913be1e2c0418067062a02aa033c2f50472028201ec035150203d453f4037806a0cac00a861b0e561ca439986e910a221143fa86fd006e1eec3c38c330f5628b418b894b162608e44c7898b0bfe189c2208b51049100de30d87290fea2114398870f0e56214438180150aa2165c2cc809513be00dc0418113121a08e401dca6f0a2d00de01a86190e661bf439488450e621c3c39588510dd21e043c280e70f0e16644678b13164a2454069813b0771005601b8015015a02dc05786b70b61005601b8b570c321cac39487f5108a005401d804b0f1500ee0018729108a1cac3818b57090a0d541b4847108de0db43c5803b00ce105c4fe83450782024412f8bed02ce06dc4ba4037802a00dc05b85510b2e02b429486190e561cc4394870f108a1fd418b89df04721c8c4c78a6f0da2060401e407b800605b40b18b4504cd00de3e886190e561ca43fa88450f1600dc025c0710106286c6198239062a263c000890504f500de00a878b0fa2186439587290e6a1c0c4228661090a0d54237836d0a5200ec01b82bd13d61c34480830b0662108c0fd851680771c945d3856f121d00de001835506d2105c1d28798802b00ac00a878b16ae212c39587290fea2114398870f006e16c43b4403790a223a408985b10ecd00ae05680b7018203642cb85510472060c30c872b0e521af442287f5109e18f44338a8d0632263c4c5802b0cda000413d86a70d260d7c38381cd159900560c78015008e0af401d804b006d00ee00187a10322165c3dd82a90ead00de00182bd0656206430c8a1f0e5612e44288b8f15aa100401d40158f1600dc00a87d10c321ca44228083135e1eea00ac003002a1e841d280518756287200ac00300ee0a2c30c872b0e621ca43878015074a00941d5827300ba105c1e2821508ee18aa00acba7002a21140284077800601b45c783a907560cba02ec3ab069a105a02bc8a30772035a02ac4bf03a5014600188510e0615343de80950225012e30c8b250e561cc439484bf09961c3c422807d0f75011e0518786806f1e543be87930b2e236c39587310e522144387884511d2044a01ac2410007000c3e9804f0ef2186c436800300ad00b616e867280170da4014802507a2179c1a2834f0682002a014c369035a105c218401d883a00a2009c01d0f5d000e001804e80170b741ce89370719000e005875b0ef2000c1ea88850e521fd442287310e1e1cac358876b0b3a004c3d78055029e08c40bf861510862c042c887e700f22724331401380161d6c3bc800307aa221439487f5108a1cc4387865d0ed61674395802d00260cac018823102fe05544828b0100f601e450d88430cc619dc110860f0dae0a14388403186aa226407f400b810a1de400183d5110a1ca43fa88450e621c3c39586b10ed61674016811700261234118817f02aa1fe44a38b01060e01dc081800b0f5e02941b48483108616441d0866d0fce163c34688030c1e27c426b89ac8017123402284270ce60592001c9b9031e004c294832b001600c43d787790c361cac428879d0eb61ca43fa88450e621c3c358802d0ac608c4421898701e6000c2cd8037008e2012001c61b0e561ac44948729108a1fd44c38843046221443ce80550e661a3c398870f006a2234302841f0006183c226844b0b26060432540038c361cac428879d00aa1ba422384610da2135c0018696808f18144ef893b0c1e156c02384d7088d00d633686770d2a199407b808c8063002c3ad87790c361cac05987330d1e1ca43fa88450e621c3c36086b110a200b40098529065603241188843130e201c3d2805101e603fc50d89050cda19dc3f386930d2a200c07b84c90096214c01880b107ea1292005c013005a1de430d872b01661e2c01a87af014a01743e4855902c21ca4422884310a21e74398870f06d2002c40388df02150176148813308a6179c52281ad05be0172005c2910266002a01ac7790c361cac059878b0e521fd442286b1005a004c0648807128e1de44c38843092611541488133010a063c0438a1b008a109c015866d01721a6c34183070069002e2d3800b08d1021e1b4813306aa011402d854706420cb421280328027004c02740478cde19ac34d80e280271efc3bc804700260cac3a7876b0eb61674442823102aa1cc4394873310da197438786fd02fe1fd4132807900f621143fc859d0b220c6c33183b90442159c04380d681c7057c45d8652808f1de43df811500261d3c30d872b10a2254c39986fd0e5221140168843162608c4071894b0f921f9c079880309a6188c1fd8b1b008d03ce168862503b60512023c3f109a62d8c31185cd07f60adc29780270a1602ec0794013809e0cac00980850f7e1de44b6876b110a1674118817f0ff21cac39887290e660554023831d0636214438788450dfa164409387e700b2200a08bc78b0ed616741404013809e1de43df818f010a0cac08c81170f5e26e40168455100e) (q (ReplayFast.packedGroup 6 0x1e6201dc009010e03dc07982b9100e019442a4009810e001c075806d007600244f788ab084216b41d484b910a6173406c40898fa2012a043c0810fa2001c3d787bf0f32133c30b813b0e561ca439987350dd221143fa86fd0cc2270401cc08504f20c3c31e803903950206003800100da021c4f78a7b011210442e680e1016202dc39f8098806b00d404040038566000a07ec29900050026004800281f30bb4001409d813a000a01cc035007103de43c800281eb086400140f38fb6000a078c177000503be3ea800281db065c00140eb83ce000a074ca630005030e061800281cf07fc00140e58646000a007c00f0005038e113800281bb13d400140d990ba000a06bc3a50005034e11a800281a300d40ae40c583d2000a060c6cd000502f601a8a68817317dc00140b7980e000a05ac293000502ce01a8b5281630b9400140af92ca000a056c931000501be037800280db01b400140ab8fde000a053c25d00050296171800281430b6c001409f82e6000a04bc167000502460b68002811f05c4001408d8516000a044c00300da001c04389ef115612e40be4045800612340368b89008a0e541114079861e1d8a030c59d0ec9017e30c872b10a22b94394884512b62b1454081dd0892131437486c100020a6c1888a1b00c100de1b48320800f013c001828d00020b6c01b8259009221e4456805f000e108430b872b0dd229fc3d7405f80060a3400082db006e096409682270186017c099835700b606341a085eb0065017e001828d00020b6c01b8259025a089c061838310f200941c5836b019624bc1a8812b075e00ca01bc04f0f8a000c01b8001000e22b43d788d70e561e945ab832b00be1364374870312861dac117837b0e0605fc2a886f3108208f41d1815080bf08bc03c4037806e013a01ec6e910a200f201bc00300be1e8400088ad010a00dc001803500be1e8400088ad0f5e0cac14d88d70e561c0c42880890e4a05a45f584d909ae29a40ec873c811300040448003051a0b6c61880288113000c000829b065622b402f87a111ae1cac3818851011216bc39986fd0e52211437487af0f7e133c467813b10aa019e01a84cf1382000414d806680f32c9442981dd00020a6c2ec837b00f1022601a8169014e28b404f80db0f5a154c04a88d114d100364038036800300343ee8000801b00340684077890a23f2006c001029600040068077011a09ac044880706010226001848d02e204cc04785e50b0a102c208838b0a8e022450881bd05d9023e00188251615023600185a706dd01de001808d001a14a40c780010f16052c3d7805f0f4a013c3e88035141201dc39488450e460c54395885111e21fd438183170f8a29cc2a88679020a101c07c408d801a00040a58253000501de262844907c50036000800d029501a602a804e801b000c02f880700ee185c525800d01d22912006c00300be201c03b81e70c2e0cac027806914961ca44228c2d0a1605c42c28bfb011a00341be82ff17da0ce2046c8070c2e170c52540778006017c40380850f161efc18a8617132e127439587290a1e144403b88450fea1ebc04787c4810f0714001407f86e201fa041c5d50f9101f60018809037603c423a4079806a186439586e9164a03d4232402f800612145c78a47005e11ba038c3f9000501a6436806380aa1efa025c085006d00fe25986188077000c036849513d900de26d87ae804712e4429401586da2b2a000c04f000600dc00080150ac61e643c582bd0046258c3d784c5117d00de001800110321e6400a85630f1600dc15e8239100e16743b587db0eb61c74154810680470c2c01b40018002013a00cc003090a13d435d8019008216b200cc395004a17940a080188043000c0b883e08033000c42e80970b0900063c580010c361ca442287f50fda16244c740018f1618643958729108a1fd401f801900e230b4289823914b6262c00087af0cee01e422480ea80331864394878b003214a401d4019800600fc30c8729108a1e2c00a8c2d0a16012c5258069004600841778083010e1734585801900c601f42d6857e810f01944294083800605ac56c8c0f00e60f02031c003004607f401081c3068a0d3c03183b3104e304423d848113561ae2034ca4500d2003424c80bd016901a60018a4500d20e44409808280d3000c01380bd064620241e083bb07862f3a025c00301960a340038347009600841778069025e282c497404b809629140064083804a291413981c280fb2fec3c1839680031ca43fa88450e560c5400087ec801b000c0128273042a070c1a6800d102622bc190404b80062094013817304ae000a01fc0030c321e2c00a804b01ca121427a88fd004a010400186190e5201f42d686bb007d0106001839313ea010422c407d908a020c2194055806a0152025c0150096011c07f878b00fa1efa041c0dd000501f630c8729108a0c5c3958851140a0c6458987e70d221a8c07687290fea1cac35e8851131603f411c8315131e0a9c0e880ee80cf034c42183b88097000c146848913f1011e001839313ea11640288041837612e408640378c32287c39587290e6a00dc42888450cc22b545468acf08022a8a01bc30b110500ae001849104bd005600a802b006e206402387950f0e1eac15e82390082186c3958a0f020d01063ca852d0081011e0158037008e) (ReplayFast.packedGroup 6 0x4c42886e90f321ebc57284c515022b1408789f68027002c30c8729108a003c55b850d0006000438487bf0c7a00442fe847e801f002c1958013001e1eba009c003000202b4195800b0c3221b400c80628017186439a86610e661bf43478729108a1cac428886d0006002c003875b0f321c2400f8ad7002a29ca005c013000600042d786190656006c00580df0972214c59287330dfa1ca4422872b0dd21efc09d80668027005c3d78003000e000400981bf003a02c407e8ab300de291200ec5e504d1005e000801b0f5e004e00080df0972214c2e68003000e011c02e80130b3e01f200ac007023a0c3413b83330572012407e4011890a037403b400f8c321cac42886e900020a6c26284491502136c42989f713860ffc059400d8e621c3c00380fb0eb1000e001804e801311240294005842601fc1e040038006000414d80050e4a2e9c3e2822f007e05f442580db0e561cc4394870310a219d43878845012a15bc10080bd0cce1b740b08adf001a0fcc40f87c8800b16bc0078009000a1eba004c003000e0044063884b0e561cd433087330dfa1ca4422885110da0004011848501ba033400484b9005e00ac01d81408023003c1958003000e2354425886d0e561c0c00a84850e522114398865d0d8221443ad808b1436210c3e286590db21f9c2a8806b012a1dac11080a902fe132c4208011117e0e9c067844f06c6129a00ac0690f7d003e00380010006185c39587290e661cd44368851108a1bf4330800f018e008c0148369007202940dc817d0972026406f80370b7a005a007c0150f5e185c39587330dfa1ca442288510dd200042d7801b01be12e442a86230b9a00740078028803b001c311832b0eb61efc08f8066802b000c0038001002a031c06a884b0e561ca4399873510da214442286fd0cc2008c1aa84850039008e3cc80070eb61efc00fc12512720b2443b8ad700b2015a00ec369148e152402d8b3c802b000400d802300ba037c2e683a9004e003e01681b9064e0d02006c95b042d00260018007018e00040be8b250b9a0ae455981110e7e02d2002c449098a000414d8617002a2154481872b059e0b3437488510d8229fc31183ff003e195c370869302020d7400e4003800a2e9c392800f0006063c0038b7317aa214c39587290e061ba442888450c4a018401980db08ae0d8404a88e5001a086a002c5af001e000c003800105361d6c5b987af0c321cac39486e910a21b044228009098a112453f80151502188c4fb89c3009a0b341ff801f0cae017c50b86e10d26219c00283d902010026007800716e618643958729108a1cc4387885100061ebc00080090c4612e426780df0f7e06fc1b480f9002d002642887af000200e43cc8ab70f7e2b94288850f001100ce00387550f22012c3d540158c2e1cac42884c5002a188a007c32b00061ebc0078033000e052a019cba70e4a000414d861910a61cac26c84d70e06214433a8625017a02540e787c3175e16da007c0030f5e003c1ed80238002006c00380df0296008a00dc31f037e03a2007c0030f5e0cac007801588921314000829b0c2e2154481872b03ba0ffc01e400f8002173400a85af00061ebc19580070eb6052c30c872b0e521ccc37488450dfa00a400740158142024411486f0801f1efc032811f00ce22fa001c007001e000c5b981788007003c5d38033000e0004050808d01da035c0738045029a000c0a5885300aa12e4028838301ea0de400d85a901fe0c8404e81a70699003e3e280010066001c0a588530972186439588510c4a003c06d8703031e01b425f84c90f7e005401a406d90a2189415c84b90002037c10981bf07de172c07c839b002d003e07680d7008a003c07a846b07be11e41b5406b90a6186425c872b050611ba030c795118e1f0a02ac8530c3212e439580f50e062144242857100d5011606980f0806700cc02287c480970a1c0514045800e063c000814b0c32028c436879900aa023407380af0f7e121403d40338e4a17340c7800700021f140198b7301461e62019c0a1011a03b406b80d301e20eac001847d156602fc1c48744800f001c027400d827e0342004c7c50bb626fa003c061000e201c0798998800f00040048061001a0114003804b1156214c30c84b90e56214431282b906a612341b48033006e0f0406a8549081202ec06180270136027c053404b801a018458280f6801b00344cc8001000e002403085cd00660114025400d8002001c00480610b9a00cc022808501e60032019c48d06d203540198357035a02c4061809f043a02dc0888093036a120c2c2836501c500ce1b4848d006e0f0402d85490a8a02ec20184250162030c01380330136027c0d880c503e501860308081011101860008007001200e43e880610fba214a030c0090fa2001c06a83690002123425c803700b615242a28131080610940588027006606c41578b9b0f32236439488450dea005c01dc097021100e62e680e1005206e4052809880270eac1d480b7013e009a004c007010a002401d80391156004a01cc03b000e22ac01c861900da051a01cc007007600243df807900c21d8c3eb84cf0e561ca439a813b0dd221143fa866110ce00e2036c001010e00ec06680c1000e22ac00486190e561ca439a86e9108a1fd43308ab70a16005c25c87af0f7e001c4a5850f0072))) (q (ReplayFast.packedGroup 3 0x2664047800d0f5e201c3df84cf0016186c45f88f90e560ae42e686e9014e071c010400f8006002400080ad133100360048003100e03244cc40098fa2000e02780090006002e3ee8001000e02b446a40098016186439488450e562144001800105362f441838709065602b4007800d00221ebc5408ac50012020c05940118006000400586190e5221145e88709015a0c1c00785c70f7e0cac39588510536121400880dd0392009402085ad01b2173442986250996132405e400f8002001c05080ad01d202ac0ef80bb001e00c4039807101720efc0d68027070600da007c0cb0559002e2d786190e56000c2b1800b001e) (q (ReplayFast.packedGroup 2 0x1124262800100ea1d2437a400180061654003800112c22dcc56180b6800b003400480031332023c3d78807001e001c000800b0022001425c835706ce02c405b8043009200843d1836d11290016000808f000e004c05880b700e60012009c0030b2a0e4407740118012000c2ca800101ca00a2005c0090006) (ReplayFast.packedGroup 0 0x9e0024001800d001e26643d7808f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434502 : (runProg 6 (evenMask 217) (s2434502,get4 s2434502 0) p2434502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h27 h44 h56 h58 h59 h61 h64 h91 h105 h107 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u51 := (R (R (R Z4154 u56 56) u115 115) u120 120)
  have u60 := (R (R (R Z4162 u56 56) u120 120) u124 124)
  have u63 := (R (R (R Z4164 u56 56) u120 120) u127 127)
  have good : Claims4 f s2434502 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1126 7),(R u6 Z1925 6),(R u63 Z2820 63)⟩,⟨(R u107 Z507 107),(R u60 Z1390 60),(R u123 (R u107 Z2216 107) 123),Z3412⟩,⟨(R u7 Z701 7),Z1531,Z2377,Z3775⟩,⟨(R u51 (R u27 Z913 27) 51),(R Z1718 u2 2),(R (R Z2589 u113 113) u122 122),Z4079⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1187 u8 8) u56 56),(R u7 Z1977 7),Z3158⟩,⟨Z575,(R Z1451 u61 61),(R Z2297 u61 61),Z3517⟩,⟨Z752,Z1563,(R u107 Z2415 107),Z3837⟩,⟨Z999,Z1746,(R u60 Z2661 60),Z4106⟩⟩,⟨⟨(R u65 Z396 65),Z1269,Z2048,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z625,Z1488,Z2333,Z3596⟩,⟨(R u1 Z802 1),Z1622,Z2475,Z3876⟩,⟨Z1048,Z1837,Z2742,Z4145⟩⟩,⟨⟨Z451,(R (R u27 Z1344 27) u59 59),(R (R Z2141 u44 44) u58 58),Z3339⟩,⟨(R u70 Z667 70),Z1511,Z2357,Z3670⟩,⟨Z872,(R u1 Z1650 1),(R u57 Z2506 57),Z4034⟩,⟨(R u70 Z1089 70),Z1886,(R Z2779 u56 56),(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1139 71),(R u70 Z1941 70),(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨(R Z550 u44 44),(R u60 Z1395 60),(R u107 Z2253 107),Z3424⟩,⟨(R u71 Z714 71),(R u27 Z1535 27),Z2381,Z3783⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1724,(R u51 Z2601 51),Z4085⟩⟩,⟨⟨(R u7 Z296 7),Z1200,(R u71 Z1994 71),Z3198⟩,⟨Z579,Z1457,Z2304,Z3545⟩,⟨(R Z763 u8 8),(R (R Z1586 u91 91) u127 127),Z2435,Z3858⟩,⟨Z1003,Z1773,(R (R (R Z2694 u115 115) u120 120) u124 124),Z4115⟩⟩,⟨⟨Z421,Z1283,(R u57 Z2070 57),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨(R Z631 u69 69),Z1493,Z2337,Z3603⟩,⟨(R u65 Z830 65),Z1628,Z2484,Z3883⟩,⟨Z1057,Z1846,(R (R Z2751 u113 113) u125 125),(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨Z459,(R (R u27 Z1348 27) u59 59),Z2156,Z3373⟩,⟨(R u70 Z674 70),Z1516,Z2361,Z3708⟩,⟨Z878,(R u65 Z1679 65),Z2548,Z4041⟩,⟨(R u70 Z1097 70),Z1895,Z2787,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨Z161,(R u71 Z1148 71),(R u70 Z1949 70),(R u57 Z2927 57)⟩,⟨Z555,Z1418,Z2260,Z3443⟩,⟨(R u71 Z726 71),(R u63 Z1543 63),(R u63 Z2392 63),Z3803⟩,⟨Z964,Z1731,(R (R u51 Z2619 51) u59 59),Z4091⟩⟩,⟨⟨(R u71 Z313 71),(R u57 (R u27 Z1220 27) 57),(R u71 Z2002 71),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z601 u5 5),(R (R Z1477 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3564⟩,⟨Z778,(R Z1609 u64 64),(R (R Z2458 u44 44) u64 64),Z3862⟩,⟨Z1032,(R (R Z1795 u67 67) u115 115),Z2706,Z4121⟩⟩,⟨⟨Z433,(R Z1295 u58 58),(R u57 Z2083 57),Z3320⟩,⟨(R u6 Z644 6),Z1499,Z2342,Z3620⟩,⟨Z849,Z1635,(R u57 (R u51 Z2490 51) 57),Z4018⟩,⟨(R u6 Z1067 6),Z1850,Z2759,(R u6 Z1067 6)⟩⟩,⟨⟨(R Z468 u66 66),(R u27 Z1378 27),(R (R Z2166 u105 105) u122 122),Z3380⟩,⟨Z682,Z1520,Z2366,Z3735⟩,⟨Z886,Z1696,(R Z2563 u58 58),Z4050⟩,⟨(R u70 Z1103 70),Z1905,(R Z2800 u120 120),(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u71 Z1155 71),(R u7 Z1967 7),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64)⟩,⟨Z564,(R (R Z1426 u91 91) u124 124),(R Z2275 u124 124),Z3491⟩,⟨(R u71 Z732 71),(R u63 Z1550 63),(R u107 Z2409 107),Z3823⟩,⟨Z987,(R Z1742 u66 66),(R u51 Z2651 51),(R (R Z4098 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z376 1),(R u57 (R u27 Z1229 27) 57),Z2022,(R u63 Z3231 63)⟩,⟨Z613,Z1481,Z2329,Z3575⟩,⟨(R Z789 u72 72),Z1614,Z2464,Z3868⟩,⟨Z1039,(R Z1825 u44 44),(R Z2725 u61 61),Z4138⟩⟩,⟨⟨(R Z442 u2 2),(R (R Z1318 u89 89) u122 122),Z2124,Z3328⟩,⟨(R u6 Z651 6),Z1506,Z2348,Z3651⟩,⟨Z860,Z1640,(R u57 (R u51 Z2499 51) 57),Z4027⟩,⟨(R u6 Z1074 6),(R Z1875 u5 5),Z2770,(R u6 Z1074 6)⟩⟩,⟨⟨(R u27 Z477 27),(R u60 (R u27 Z1382 27) 60),(R u123 (R u107 Z2204 107) 123),Z3386⟩,⟨(R u7 Z694 7),Z1526,Z2371,Z3757⟩,⟨(R Z896 u66 66),Z1705,Z2580,(R (R Z4059 u56 56) u120 120)⟩,⟨(R u7 Z1118 7),(R u6 Z1920 6),Z2804,(R u7 Z1118 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1127 7),(R u70 Z1935 70),(R u63 Z2821 63)⟩,⟨(R (R Z521 u67 67) u91 91),(R u60 Z1391 60),(R u107 (R Z2218 u105 105) 107),Z3417⟩,⟨(R u7 Z703 7),Z1532,Z2378,Z3776⟩,⟨(R u51 (R u27 Z916 27) 51),Z1720,(R (R Z2591 u113 113) u122 122),Z4081⟩⟩,⟨⟨(R u70 Z278 70),Z1190,(R u7 Z1978 7),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z576,(R Z1452 u61 61),(R Z2299 u61 61),Z3519⟩,⟨Z755,(R (R Z1582 u91 91) u127 127),(R u107 Z2419 107),Z3840⟩,⟨Z1000,(R u51 Z1749 51),(R u60 Z2662 60),Z4108⟩⟩,⟨⟨(R u65 Z399 65),Z1274,(R (R Z2060 u72 72) u120 120),Z3306⟩,⟨(R Z627 u69 69),Z1490,Z2334,Z3598⟩,⟨(R u1 Z804 1),Z1623,Z2476,Z3880⟩,⟨(R Z1051 u69 69),Z1839,(R (R Z2747 u113 113) u125 125),Z4148⟩⟩,⟨⟨Z453,(R (R u27 Z1345 27) u59 59),(R Z2142 u58 58),Z3341⟩,⟨(R u70 Z668 70),Z1512,Z2358,Z3689⟩,⟨Z873,(R u1 Z1653 1),Z2541,Z4035⟩,⟨(R u70 Z1091 70),Z1889,Z2784,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1142 71),(R u70 Z1944 70),(R (R (R Z2854 u115 115) u120 120) u127 127)⟩,⟨(R Z552 u44 44),Z1412,(R u107 Z2254 107),Z3425⟩,⟨(R u71 Z717 71),(R u63 Z1538 63),Z2382,Z3784⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1725,(R (R u51 Z2615 51) u59 59),(R (R Z4086 u56 56) u120 120)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1212 u72 72) u120 120),(R u71 Z1997 71),Z3199⟩,⟨Z580,Z1462,Z2311,Z3546⟩,⟨Z771,Z1587,Z2437,Z3859⟩,⟨Z1004,(R u107 Z1774 107),(R (R (R Z2695 u115 115) u120 120) u124 124),Z4116⟩⟩,⟨⟨Z424,(R Z1291 u58 58),(R u57 Z2072 57),Z3317⟩,⟨Z633,Z1494,Z2339,Z3613⟩,⟨(R (R Z840 u89 89) u113 113),Z1629,Z2485,Z3886⟩,⟨(R u6 Z1060 6),Z1847,(R (R Z2752 u113 113) u125 125),Z4160⟩⟩,⟨⟨Z460,Z1375,Z2158,Z3375⟩,⟨(R u70 Z676 70),Z1517,Z2362,Z3712⟩,⟨Z880,(R (R Z1687 u105 105) u113 113),Z2551,(R (R Z4044 u56 56) u120 120)⟩,⟨(R u70 Z1099 70),(R Z1900 u69 69),Z2788,(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u71 Z1150 71),(R u70 Z1950 70),(R u57 Z2928 57)⟩,⟨Z556,(R (R Z1423 u91 91) u124 124),Z2262,Z3446⟩,⟨(R u71 Z727 71),(R u63 Z1544 63),(R u63 Z2396 63),Z3810⟩,⟨Z973,Z1733,(R (R u51 Z2620 51) u59 59),Z4094⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z1223 57),(R u71 Z2003 71),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z602 u5 5),(R Z1478 u125 125),(R Z2326 u125 125),Z3566⟩,⟨Z784,(R Z1610 u64 64),(R (R Z2460 u44 44) u64 64),Z3863⟩,⟨Z1034,Z1799,Z2713,Z4132⟩⟩,⟨⟨Z434,Z1309,(R Z2086 u43 43),Z3321⟩,⟨(R u6 Z647 6),Z1500,Z2343,Z3635⟩,⟨Z854,Z1636,(R u57 Z2493 57),Z4019⟩,⟨(R u6 Z1069 6),Z1851,Z2760,(R u6 Z1069 6)⟩⟩,⟨⟨(R Z469 u66 66),(R u60 (R u27 Z1379 27) 60),(R (R Z2167 u105 105) u122 122),Z3382⟩,⟨Z686,Z1522,Z2367,Z3746⟩,⟨Z889,Z1698,(R Z2565 u58 58),Z4051⟩,⟨Z1105,(R u6 Z1912 6),(R Z2801 u120 120),Z1105⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u71 Z1156 71),(R u7 Z1968 7),(R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨Z565,Z1428,Z2276,Z3495⟩,⟨Z739,(R u63 (R u27 Z1552 27) 63),Z2410,Z3830⟩,⟨Z990,(R Z1743 u66 66),(R u60 (R u51 Z2655 51) 60),Z4100⟩⟩,⟨⟨(R u1 Z379 1),(R u57 (R u27 Z1231 27) 57),(R (R Z2034 u8 8) u56 56),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z616,Z1482,Z2330,Z3577⟩,⟨Z792,Z1617,Z2467,Z3873⟩,⟨Z1041,Z1828,(R Z2726 u61 61),Z4140⟩⟩,⟨⟨(R Z443 u2 2),(R (R Z1319 u89 89) u122 122),Z2126,Z3333⟩,⟨(R u6 Z653 6),Z1508,Z2351,Z3656⟩,⟨Z863,(R u1 Z1644 1),(R u57 (R u51 Z2502 51) 57),(R (R Z4028 u56 56) u120 120)⟩,⟨(R u6 Z1076 6),Z1880,Z2771,(R u6 Z1076 6)⟩⟩,⟨⟨(R u27 Z480 27),(R u60 (R u27 Z1384 27) 60),(R u123 (R u107 Z2206 107) 123),Z3388⟩,⟨(R u7 Z695 7),Z1528,Z2372,Z3760⟩,⟨Z898,Z1707,Z2583,Z4061⟩,⟨(R u7 Z1120 7),(R u6 Z1921 6),(R Z2805 u120 120),(R u7 Z1120 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u7 Z1129 7),(R u70 Z1938 70),(R u63 (R u51 Z2823 51) 63)⟩,⟨Z527,(R u60 Z1393 60),(R u107 Z2250 107),Z3418⟩,⟨(R u7 Z704 7),Z1533,Z2379,Z3778⟩,⟨Z925,Z1721,(R (R Z2592 u113 113) u122 122),Z4082⟩⟩,⟨⟨(R u70 Z279 70),Z1191,(R u71 Z1988 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z577,(R Z1453 u61 61),(R Z2300 u61 61),Z3521⟩,⟨Z758,(R (R Z1583 u91 91) u127 127),(R u107 Z2421 107),Z3841⟩,⟨Z1001,(R u51 Z1752 51),(R u60 Z2667 60),(R (R Z4109 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z405 65),Z1275,(R (R Z2061 u72 72) u120 120),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨(R Z628 u69 69),Z1491,Z2335,Z3599⟩,⟨(R u65 Z821 65),Z1626,Z2482,Z3881⟩,⟨(R Z1053 u69 69),Z1841,(R (R Z2748 u113 113) u125 125),(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨Z454,(R (R u27 Z1346 27) u59 59),(R (R Z2143 u44 44) u58 58),Z3353⟩,⟨(R u70 Z670 70),Z1513,Z2359,Z3696⟩,⟨Z875,(R u65 Z1670 65),Z2545,Z4037⟩,⟨(R u70 Z1093 70),Z1890,Z2785,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1144 71),(R u70 Z1946 70),(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨(R Z553 u44 44),Z1413,(R u107 Z2256 107),Z3427⟩,⟨(R u71 Z721 71),(R u27 Z1540 27),(R u63 Z2385 63),Z3787⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1727,(R (R u51 Z2616 51) u59 59),Z4088⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1213 u72 72) u120 120),(R u71 Z1999 71),Z3200⟩,⟨Z590,Z1468,Z2317,Z3548⟩,⟨Z772,Z1589,Z2439,Z3860⟩,⟨(R Z1025 u5 5),(R u107 Z1777 107),(R (R (R Z2698 u115 115) u120 120) u124 124),Z4118⟩⟩,⟨⟨Z425,(R Z1292 u58 58),(R u57 Z2074 57),Z3318⟩,⟨(R u6 Z638 6),Z1496,Z2340,Z3616⟩,⟨Z845,Z1633,Z2486,Z4015⟩,⟨(R u6 Z1063 6),Z1848,Z2753,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z463,(R u27 Z1376 27),Z2161,Z3376⟩,⟨(R u70 Z677 70),Z1518,Z2363,Z3713⟩,⟨Z882,Z1693,Z2557,Z4046⟩,⟨(R u70 Z1100 70),(R Z1901 u69 69),Z2796,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u71 Z1152 71),(R u70 Z1951 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z558,(R (R Z1424 u91 91) u124 124),Z2264,Z3472⟩,⟨(R u71 Z729 71),(R u63 (R u27 Z1547 27) 63),(R u63 Z2398 63),Z3816⟩,⟨Z976,Z1736,Z2647,Z4095⟩⟩,⟨⟨(R u1 Z370 1),(R u57 Z1225 57),(R u71 Z2004 71),(R (R Z3209 u122 122) u125 125)⟩,⟨Z609,(R (R Z1479 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),Z3570⟩,⟨(R Z786 u72 72),(R Z1612 u64 64),(R (R Z2461 u44 44) u64 64),Z3864⟩,⟨Z1035,(R Z1820 u44 44),(R Z2721 u61 61),Z4133⟩⟩,⟨⟨Z437,Z1312,Z2117,Z3323⟩,⟨(R u6 Z648 6),Z1502,Z2345,Z3641⟩,⟨Z856,Z1637,(R u57 Z2496 57),Z4021⟩,⟨(R u6 Z1071 6),Z1852,Z2761,(R u6 Z1071 6)⟩⟩,⟨⟨(R Z472 u66 66),(R u27 Z1380 27),(R (R Z2168 u105 105) u122 122),Z3384⟩,⟨(R u7 Z688 7),Z1523,Z2368,Z3749⟩,⟨(R Z892 u66 66),Z1701,(R Z2567 u58 58),Z4052⟩,⟨Z1110,(R u6 Z1915 6),(R Z2802 u120 120),Z1110⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1158,(R u7 Z1973 7),(R u60 (R (R (R Z3076 u44 44) u58 58) u59 59) 60)⟩,⟨Z566,Z1431,Z2283,Z3512⟩,⟨Z745,(R u63 (R u27 Z1553 27) 63),Z2412,Z3833⟩,⟨Z995,(R Z1744 u66 66),(R u60 (R u51 Z2656 51) 60),Z4102⟩⟩,⟨⟨(R u1 Z383 1),(R u57 (R u27 Z1232 27) 57),Z2038,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z619,Z1485,Z2331,Z3591⟩,⟨(R u1 Z798 1),Z1619,Z2469,Z3874⟩,⟨Z1043,Z1829,Z2729,Z4142⟩⟩,⟨⟨Z448,(R (R Z1320 u89 89) u122 122),(R (R Z2138 u44 44) u58 58),Z3335⟩,⟨(R u70 Z661 70),Z1509,Z2353,Z3661⟩,⟨(R Z866 u2 2),(R u1 Z1647 1),(R u57 (R u51 Z2503 51) 57),Z4030⟩,⟨(R u6 Z1077 6),Z1883,(R Z2776 u56 56),(R u6 Z1077 6)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u60 (R u27 Z1385 27) 60),(R u123 (R u107 Z2213 107) 123),Z3390⟩,⟨(R u7 Z697 7),Z1529,Z2374,Z3762⟩,⟨(R u51 Z905 51),Z1710,Z2586,Z4077⟩,⟨(R u7 Z1122 7),(R u6 Z1923 6),Z2806,(R u7 Z1122 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u7 Z1130 7),(R u70 Z1940 70),(R u63 (R u51 Z2824 51) 63)⟩,⟨Z532,(R u60 Z1394 60),(R u107 Z2251 107),Z3422⟩,⟨(R u7 Z706 7),Z1534,Z2380,Z3780⟩,⟨(R (R Z945 u67 67) u91 91),Z1722,(R Z2593 u122 122),Z4083⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1194,(R u71 Z1993 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z578,(R Z1454 u61 61),(R Z2301 u61 61),Z3524⟩,⟨(R Z760 u8 8),(R (R Z1585 u91 91) u127 127),(R Z2432 u127 127),Z3854⟩,⟨Z1002,(R (R Z1768 u3 3) u43 43),Z2689,Z4114⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1277,(R (R Z2063 u72 72) u120 120),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨(R Z630 u69 69),Z1492,Z2336,Z3602⟩,⟨(R u65 Z824 65),Z1627,Z2483,Z3882⟩,⟨(R Z1056 u69 69),Z1842,(R Z2750 u125 125),Z4151⟩⟩,⟨⟨Z457,(R (R u27 Z1347 27) u59 59),Z2154,Z3372⟩,⟨(R u70 Z673 70),Z1514,Z2360,Z3701⟩,⟨Z876,(R u65 Z1673 65),Z2547,Z4040⟩,⟨(R u70 Z1095 70),Z1892,Z2786,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u71 Z1146 71),(R u70 Z1947 70),(R u57 Z2926 57)⟩,⟨Z554,Z1415,(R u107 Z2258 107),Z3437⟩,⟨(R u71 Z723 71),(R u63 (R u27 Z1541 27) 63),(R u63 Z2390 63),Z3789⟩,⟨Z951,Z1730,(R (R u51 Z2618 51) u59 59),Z4090⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1215 u72 72) u120 120),(R u71 Z2000 71),(R (R Z3205 u122 122) u125 125)⟩,⟨Z599,(R (R Z1476 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),Z3550⟩,⟨Z777,Z1601,(R (R Z2456 u44 44) u64 64),Z3861⟩,⟨(R Z1027 u5 5),(R u107 Z1783 107),Z2700,(R (R Z4119 u56 56) u120 120)⟩⟩,⟨⟨Z431,(R Z1293 u58 58),(R u57 Z2081 57),Z3319⟩,⟨(R u6 Z641 6),Z1497,Z2341,Z3619⟩,⟨Z847,Z1634,Z2487,Z4016⟩,⟨(R u6 Z1065 6),Z1849,Z2758,(R u6 Z1065 6)⟩⟩,⟨⟨Z466,(R u27 Z1377 27),(R (R Z2164 u105 105) u122 122),Z3378⟩,⟨(R u70 Z679 70),Z1519,Z2365,Z3733⟩,⟨Z884,Z1695,(R Z2562 u58 58),Z4049⟩,⟨(R u70 Z1102 70),(R Z1902 u69 69),Z2797,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨Z187,(R u71 Z1153 71),Z1952,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨Z559,(R (R Z1425 u91 91) u124 124),Z2267,Z3488⟩,⟨(R u71 Z730 71),(R u63 Z1549 63),(R Z2404 u43 43),Z3817⟩,⟨Z981,(R Z1741 u66 66),(R u60 (R u51 Z2649 51) 60),Z4097⟩⟩,⟨⟨(R u1 Z373 1),(R u57 Z1226 57),Z2005,(R Z3210 u122 122)⟩,⟨Z610,(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3572⟩,⟨(R Z787 u72 72),(R Z1613 u64 64),Z2463,Z3866⟩,⟨Z1037,(R Z1824 u44 44),(R Z2722 u61 61),(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨Z440,(R (R Z1317 u89 89) u122 122),Z2122,Z3327⟩,⟨(R u6 Z650 6),Z1505,Z2346,Z3645⟩,⟨Z858,Z1639,(R u57 Z2497 57),Z4025⟩,⟨(R u6 Z1073 6),(R Z1874 u5 5),Z2762,(R u6 Z1073 6)⟩⟩,⟨⟨Z474,(R u27 Z1381 27),(R u123 (R u107 Z2202 107) 123),Z3385⟩,⟨(R u7 Z691 7),Z1525,Z2369,Z3756⟩,⟨(R Z894 u66 66),Z1704,Z2579,Z4055⟩,⟨(R u7 Z1113 7),(R u6 Z1918 6),(R Z2803 u120 120),(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1186 u8 8) u56 56),(R u7 Z1976 7),(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩,⟨Z569,(R Z1450 u61 61),Z2289,Z3515⟩,⟨Z746,Z1562,(R u107 Z2413 107),Z3835⟩,⟨Z998,(R Z1745 u66 66),(R u51 Z2657 51),Z4105⟩⟩,⟨⟨Z391,(R u57 Z1235 57),Z2042,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z622,Z1487,Z2332,Z3593⟩,⟨(R u1 Z800 1),Z1620,Z2473,Z3875⟩,⟨Z1045,Z1831,Z2736,(R (R Z4143 u56 56) u120 120)⟩⟩,⟨⟨Z450,(R Z1321 u122 122),(R (R Z2140 u44 44) u58 58),Z3337⟩,⟨(R u70 Z664 70),Z1510,Z2356,Z3663⟩,⟨(R Z868 u2 2),(R u1 Z1649 1),(R u57 Z2505 57),Z4032⟩,⟨(R u70 Z1086 70),Z1884,(R Z2777 u56 56),(R u70 Z1086 70)⟩⟩,⟨⟨(R u107 Z504 107),(R u60 Z1388 60),(R u123 (R u107 Z2215 107) 123),Z3401⟩,⟨(R u7 Z700 7),Z1530,Z2376,Z3763⟩,⟨(R u51 (R u27 Z907 27) 51),(R Z1716 u2 2),(R (R Z2588 u113 113) u122 122),Z4078⟩,⟨(R u7 Z1124 7),(R u6 Z1924 6),(R u63 (R u51 Z2817 51) 63),(R u7 Z1124 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434502 ok2434502)
