import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304224751857) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 12215001142) (lf 95119098552483) (lf 95119098552483)) (lf 6644342851) (lf 8523604059)) (node (node (lf 647199) (lf 3309873) (lf 647199) (lf 647199)) (node (lf 7315365933) (lf 116560447045686) (lf 7315365933) (lf 7315365933)) (lf 13893214411) (lf 130857454854342)) (node (node (lf 84022336846697872777953286) (lf 3457381) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 837769598262853778) (lf 131955422757008) (lf 16175177901)) (node (node (lf 14832345243) (lf 12214902838) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 972895731106496662) (lf 9445818464106941382832))) (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 16107315312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042021443) (lf 140202699612319)) (node (node (lf 663569) (lf 3178821) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 136351925076026) (lf 4228259887) (lf 4228259887)) (lf 6241755205) (lf 62129454227529)) (node (node (lf 1677910037) (lf 3408241) (lf 1677910037) (lf 1677910037)) (lf 105015642841239) (lf 14698602707) (lf 62129856897103)) (node (node (lf 4228112407) (lf 16107217008) (lf 4228112407) (lf 4228112407)) (lf 8389107741) (lf 104576584816600607743361050) (lf 17181909208))) (node (node (node (lf 1237127) (lf 3260687) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 126454038577176) (lf 2751782949) (lf 2751782949)) (lf 1026937276964839556) (lf 6913040483)) (node (node (lf 12013707411) (lf 3342667) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 131955623329876) (lf 16040583343) (lf 16040583343)) (lf 5436465227) (lf 132506789388457)) (node (node (lf 50031738707987) (lf 3506553) (lf 50031738707987) (lf 50031738707987)) (lf 8120623129) (lf 119311307530389) (lf 17114718439)) (node (node (lf 2214846489) (lf 1105972) (lf 2214846489) (lf 2214846489)) (lf 8523341871) (lf 999919527894007962) (lf 14020088513050138345532))) (node (node (node (lf 1286289) (lf 3490077) (lf 1286289) (lf 1286289)) (node (lf 12550774955) (lf 138549740404776) (lf 12550774955) (lf 12550774955)) (lf 963883583311200390) (lf 128108474179749)) (node (node (lf 83417800140907063963435012) (lf 3490135) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961228892078224) (lf 139652607492186) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 16040714443) (lf 15839346858)) (node (node (lf 981886983952621714) (lf 3506559) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550665770) (lf 1540282755446358086) (lf 13577312605488242360368)) (node (node (lf 6644129827) (lf 15436144742) (lf 6644129827) (lf 6644129827)) (lf 1144019321196232862) (lf 68725718556701) (lf 1720444884831944766)))) (node (node (node (node (lf 548883) (lf 141304157634800) (lf 548883) (lf 548883)) (node (lf 774711505958748292) (lf 1187912) (lf 774711505958748292) (lf 774711505958748292)) (lf 6644392003) (lf 6376054815)) (node (node (lf 1695889) (lf 3408183) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 126456051843126) (lf 12684992683) (lf 12684992683)) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 118208171548823) (lf 3424615) (lf 118208171548823) (lf 118208171548823)) (lf 29140480991253) (lf 5704933443) (lf 16980484301)) (node (node (lf 12684861589) (lf 1089608) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 119311441764505) (lf 1007667))) (node (node (node (lf 303109) (lf 3178761) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 16912621692) (lf 100617059377319) (lf 100617059377319)) (lf 55531042086981) (lf 1004422578034032798)) (node (node (lf 1712273) (lf 3162439) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 14362001480) (lf 4228243495) (lf 4228243495)) (lf 14027432139) (lf 57731139051561)) (node (node (lf 10330320810210796666888) (lf 3506545) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465887019158) (lf 14698569875) (lf 69826438291535)) (node (node (lf 10805829787) (lf 16912523388) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 122610379350171) (lf 8389615707))) (node (node (node (lf 40134926082057) (lf 3195157) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 139648178307096) (lf 128104447385737) (lf 128104447385737)) (lf 47834058006599) (lf 6913024035)) (node (node (lf 14161207443) (lf 3342673) (lf 14161207443) (lf 14161207443)) (node (lf 7583703087) (lf 119861129461846) (lf 7583703087) (lf 7583703087)) (lf 5302214727) (lf 9150666052579048063144)) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (lf 3557105689) (lf 119311307415701) (lf 17114718383)) (node (node (lf 270361) (lf 12483354682) (lf 270361) (lf 270361)) (lf 69823216705567) (lf 8389369947) (lf 141304224522429))) (node (node (node (lf 1417349) (lf 3227941) (lf 1417349) (lf 1417349)) (node (lf 12550758563) (lf 589876) (lf 12550758563) (lf 12550758563)) (lf 44535120453701) (lf 129757741613220)) (node (node (lf 117108525670547) (lf 3490139) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 138553766936676) (lf 3557187619) (lf 3557187619)) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 4093878299) (lf 1089543) (lf 4093878299) (lf 4093878299)) (lf 94905178124557991190806554) (lf 1540282755446259734) (lf 141303419363561)) (node (node (lf 12013838499) (lf 16644104312) (lf 12013838499) (lf 12013838499)) (lf 4228358177) (lf 139103053766861) (lf 141304358887647)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 14362484822) (lf 1368103) (lf 1368103)) (lf 14161584323) (lf 69825364451407)) (node (node (lf 1433759) (lf 3440955) (lf 1433759) (lf 1433759)) (node (lf 15906250925) (lf 139650191573046) (lf 15906250925) (lf 15906250925)) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 118209782145171) (lf 3195245) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 5839151123) (lf 132507057823917)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 119311374647448) (lf 1666398938913718322))) (node (node (node (lf 1351813) (lf 3195149) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 10200973336) (lf 127005338427555) (lf 127005338427555)) (lf 117111747289283) (lf 6376104017)) (node (node (lf 3422724115) (lf 3408201) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 16107044936) (lf 11879702695) (lf 11879702695)) (lf 14027432133) (lf 66527500509225)) (node (node (lf 7969714099905612644488) (lf 3473779) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 450613) (lf 46734814781461) (lf 17114734831)) (node (node (lf 10671579287) (lf 1187847) (lf 10671579287) (lf 10671579287)) (lf 1135011022429847708) (lf 122610245066955) (lf 8255135803))) (node (node (node (lf 237585) (lf 3227927) (lf 237585) (lf 237585)) (node (lf 1044928033423917192) (lf 11274879016) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 56630687948871) (lf 59930430971941)) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 136353804124246) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7449731143) (lf 1117024664621449384)) (node (node (lf 120409073885339) (lf 3473789) (lf 120409073885339) (lf 120409073885339)) (lf 991273) (lf 990910679573217428) (lf 1974385)) (node (node (lf 88521156264080) (lf 14228185172) (lf 88521156264080) (lf 88521156264080)) (lf 140200551866551) (lf 51133398294557) (lf 140754468700348))) (node (node (node (lf 1679533) (lf 3227943) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 15301640244) (lf 3020251173) (lf 3020251173)) (lf 12101424440460528091144) (lf 13208364209916567371814)) (node (node (lf 954848892909928580) (lf 3440993) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691405331) (lf 138553901154406) (lf 3691405331) (lf 3691405331)) (lf 7583965263) (lf 68726792429645)) (node (node (lf 6241394717) (lf 1187973) (lf 6241394717) (lf 6241394717)) (lf 103916399648939) (lf 119311441748119) (lf 141303419347153)) (node (node (lf 801734203301724323) (lf 17046757502) (lf 801734203301724323) (lf 801734203301724323)) (lf 499745) (lf 1135028616763703500) (lf 140754603065566)))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 15302008932) (lf 56628003266595) (lf 56628003266595)) (lf 945866985711370435) (lf 122610245099727)) (node (node (lf 1187857) (lf 3408193) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497035) (lf 62129454243881)) (node (node (lf 7896026202252887867526) (lf 3162479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34638307680279) (lf 14430150867) (lf 139104127590573)) (node (node (lf 6375612447) (lf 15301910628) (lf 6375612447) (lf 6375612447)) (lf 68723570860061) (lf 51133398278171) (lf 25233924200))) (node (node (node (lf 188423) (lf 3326221) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 116558433779736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 954875284410613892) (lf 193520355475488)) (node (node (lf 3422773267) (lf 3162443) (lf 3422773267) (lf 3422773267)) (node (lf 12819226795) (lf 117661971955796) (lf 12819226795) (lf 12819226795)) (lf 15906480325) (lf 136905372803303)) (node (node (lf 972865490711117960) (lf 3408249) (lf 972865490711117960) (lf 972865490711117960)) (lf 450601) (lf 12544200348022960848916) (lf 132507192058063)) (node (node (lf 14966579351) (lf 10201653272) (lf 14966579351) (lf 14966579351)) (lf 4228341807) (lf 999920078253867210) (lf 1711436586065690716))) (node (node (node (lf 368669) (lf 3195163) (lf 368669) (lf 368669)) (node (lf 1342097980676988962) (lf 125355600674856) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 118211393151171) (lf 13134550210374361710628)) (node (node (lf 29139004497941) (lf 3359063) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833321) (lf 126458467762266) (lf 132503030833321) (lf 132503030833321)) (lf 14966989007) (lf 16040681643)) (node (node (lf 120409073868947) (lf 3383707) (lf 120409073868947) (lf 120409073868947)) (lf 33539064487963) (lf 1761367) (lf 62129856913489)) (node (node (lf 3422855203) (lf 14630838362) (lf 3422855203) (lf 3422855203)) (lf 140200551833759) (lf 6241820701) (lf 69827243663455))) (node (node (node (lf 647185) (lf 3244331) (lf 647185) (lf 647185)) (node (lf 4094042157) (lf 16912449588) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 131407277777095)) (node (node (lf 47832447000599) (lf 3539297) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 139654083887216) (lf 12282388643) (lf 12282388643)) (lf 7583965257) (lf 13429788191944442740780)) (node (node (lf 85837127663781805736280084) (lf 11275378728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911276699) (lf 122609976631447) (lf 9445818464107210014928)) (node (node (lf 55528894308389) (lf 11275477032) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 1135028616360984732) (lf 140203706269886))))) (node (node (node (node (node (lf 286727) (lf 141304291885304) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 12482723857) (lf 125905424130211) (lf 125905424130211)) (lf 5033746499) (lf 6376087583)) (node (node (lf 9961593105864873607174) (lf 3391797) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 90673421238059478307651620) (lf 117659958689846) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 120410282221763) (lf 130857454854310)) (node (node (lf 100615582834835) (lf 3506533) (lf 100615582834835) (lf 100615582834835)) (lf 3557187621) (lf 1728595) (lf 16980484325)) (node (node (lf 10805813397) (lf 12482723845) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 999917878962077846) (lf 9445818463007429755056))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 16643981329) (lf 96218610196643) (lf 96218610196643)) (lf 46734412161093) (lf 140202699579599)) (node (node (lf 1187977) (lf 3195205) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 7315497029) (lf 62129454227497)) (node (node (lf 18143619768329) (lf 3441009) (lf 18143619768329) (lf 18143619768329)) (lf 100617327796375) (lf 14430134467) (lf 62129856897071)) (node (node (lf 6375596055) (lf 16643981317) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 104576584825607806998102042) (lf 16712007896))) (node (node (node (lf 1368199) (lf 3293455) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 131951596797976) (lf 26940786663433) (lf 26940786663433)) (lf 1630279) (lf 6778806339)) (node (node (lf 14161191059) (lf 3440973) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 136353669906516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436465223) (lf 136904835899561)) (node (node (lf 10404224882845128286226) (lf 3187075) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 434217) (lf 121510330785989) (lf 16040911055)) (node (node (lf 270367) (lf 12214255623) (lf 270367) (lf 270367)) (lf 8523341855) (lf 1810525) (lf 1711436585126035516))) (node (node (node (lf 1417361) (lf 3522847) (lf 1417361) (lf 1417361)) (node (lf 102816082649251) (lf 139649252048936) (lf 102816082649251) (lf 102816082649251)) (lf 1035941177349128326) (lf 129757943210180)) (node (node (lf 83418980732527781374738436) (lf 3359067) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (lf 14966972615) (lf 15973564586)) (node (node (lf 1286173) (lf 3539327) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 12617996332616565440534) (lf 13577312604388730732592)) (node (node (lf 87650737709102135901454371) (lf 16107044871) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019320927797406) (lf 121510733455565) (lf 14093884496544365527102)))) (node (node (node (node (lf 548899) (lf 3162371) (lf 548899) (lf 548899)) (node (lf 1026913085091496068) (lf 14227767313) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 97322144410151951708749891) (lf 8523604047)) (node (node (lf 1302663) (lf 3424567) (lf 1302663) (lf 1302663)) (node (lf 15906218155) (lf 131953610063926) (lf 15906218155) (lf 15906218155)) (lf 13893198019) (lf 1908841)) (node (node (lf 118209782161559) (lf 3457383) (lf 118209782161559) (lf 118209782161559)) (lf 4094074917) (lf 5704933395) (lf 16980484269)) (node (node (lf 14832345237) (lf 14227767301) (lf 14832345237) (lf 14832345237)) (lf 4094124085) (lf 136903762043033) (lf 811091))) (node (node (node (lf 565253) (lf 3211529) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 17046683665) (lf 127005338443943) (lf 127005338443943)) (lf 97926090784102505085681668) (lf 1144036915530088606)) (node (node (lf 1204243) (lf 3211591) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 14630469704) (lf 7449468967) (lf 7449468967)) (lf 13758980293) (lf 66528037642313)) (node (node (lf 119307280507017) (lf 3359091) (lf 119307280507017) (lf 119307280507017)) (lf 100617260679318) (lf 8043744303020015894674) (lf 69826438291503)) (node (node (lf 10805829783) (lf 17046683653) (lf 10805829783) (lf 10805829783)) (lf 103916332482716) (lf 121510733439179) (lf 8389615675))) (node (node (node (lf 79790579942186610048679940) (lf 3227925) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792726454291169416) (lf 11274715176) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630151028807) (lf 1876069)) (node (node (lf 12013756563) (lf 3277139) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 125358687682646) (lf 62125695672361) (lf 62125695672361)) (lf 6375989323) (lf 1080992019110461608)) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (lf 8120606761) (lf 121510330671253) (lf 140203773452495)) (node (node (lf 88521357631641) (lf 589831) (lf 88521357631641) (lf 88521357631641)) (lf 69823216672799) (lf 6241869853) (lf 139104127525053))) (node (node (node (lf 1679493) (lf 3309861) (lf 1679493) (lf 1679493)) (node (lf 837765199746654370) (lf 14227767348) (lf 837765199746654370) (lf 837765199746654370)) (lf 57729796874311) (lf 1062977070777794724)) (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 139653278580836) (lf 3557187603) (lf 3557187603)) (lf 1712209) (lf 62129722662957)) (node (node (lf 6241361947) (lf 1106053) (lf 6241361947) (lf 6241361947)) (lf 105016045559987) (lf 12617996332616565440534) (lf 132507192074449)) (node (node (lf 11476983971) (lf 16912449543) (lf 11476983971) (lf 11476983971)) (lf 516145) (lf 139103053766813) (lf 141304358887615)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 14630469649) (lf 56627600613411) (lf 56627600613411)) (lf 13624729795) (lf 69825364451359)) (node (node (lf 1695903) (lf 3506491) (lf 1695903) (lf 1695903)) (node (lf 12684992677) (lf 12482838586) (lf 12684992677) (lf 12684992677)) (lf 1679437) (lf 57731273498665)) (node (node (lf 118209782210711) (lf 3244397) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 6107586627) (lf 139104396091597)) (node (node (lf 2214846491) (lf 14630469637) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 136354006220952) (lf 1728691))) (node (node (node (lf 1613957) (lf 3244301) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 100065759117336) (lf 127005875298467) (lf 127005875298467)) (lf 125907840311491) (lf 6376005665)) (node (node (lf 5570207763) (lf 3424585) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 16643981384) (lf 12819243183) (lf 12819243183)) (lf 14832771277) (lf 132506789404901)) (node (node (lf 972865490711134356) (lf 3506547) (lf 972865490711134356) (lf 972865490711134356)) (lf 3691421737) (lf 1531274456545771588) (lf 16175194319)) (node (node (lf 12819095707) (lf 1105937) (lf 12819095707) (lf 12819095707)) (lf 138551150084252) (lf 122610245066907) (lf 13946306041455445753914))) (node (node (node (lf 368657) (lf 3277079) (lf 368657) (lf 368657)) (node (lf 1044931881915957384) (lf 116559507521576) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 98530627489893313900199942) (lf 59930162274341)) (node (node (lf 29138736029715) (lf 3424597) (lf 29138736029715) (lf 29138736029715)) (node (lf 97318524526761) (lf 138552827412566) (lf 97318524526761) (lf 97318524526761)) (lf 7449862223) (lf 16040960203)) (node (node (lf 102815008776339) (lf 3506557) (lf 102815008776339) (lf 102815008776339)) (lf 991257) (lf 972894631594852500) (lf 62129856946281)) (node (node (lf 1335331) (lf 14362001415) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 68725718605853) (lf 139104060407996))) (node (node (node (lf 918828892453732484) (lf 3309863) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009387) (lf 15435874356) (lf 4094009387) (lf 4094009387)) (lf 12101532526851584983048) (lf 13208337187768711561254)) (node (node (lf 1237015) (lf 3473761) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 139653412798566) (lf 3959840803) (lf 3959840803)) (lf 5436448841) (lf 68726792429613)) (node (node (lf 4093878293) (lf 10200743941) (lf 4093878293) (lf 4093878293)) (lf 103916399648923) (lf 122610110881991) (lf 141303419347121)) (node (node (lf 1351717) (lf 10200743953) (lf 1351717) (lf 1351717)) (lf 4094042145) (lf 995415378645057692) (lf 140754603065534)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 15435874321) (lf 56628540137507) (lf 56628540137507)) (lf 1613893) (lf 140202699612375)) (node (node (lf 139273) (lf 3522881) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 5436448837) (lf 66527500755017)) (node (node (lf 7896026205551422750854) (lf 3285391) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 30239992635415) (lf 14698586323) (lf 9298240007367613317292)) (node (node (lf 2080595991) (lf 15435874309) (lf 2080595991) (lf 2080595991)) (lf 4094074925) (lf 104576584825608357357961290) (lf 141303956185305))) (node (node (node (lf 319495) (lf 3162383) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 117657945423896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1026932878448541828) (lf 1585318752055590944)) (node (node (lf 5570256915) (lf 3195211) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (lf 15906611405) (lf 132506789404841)) (node (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (lf 450585) (lf 1531274456545656852) (lf 132507192058031)) (node (node (lf 14966841503) (lf 11274616839) (lf 14966841503) (lf 14966841503)) (lf 4228341791) (lf 999920078253867162) (lf 1711436586065690684))) (node (node (node (lf 630813) (lf 3244315) (lf 630813) (lf 630813)) (node (lf 11745468587) (lf 126455112319016) (lf 11745468587) (lf 11745468587)) (lf 127007486173379) (lf 13134568226422339960868)) (node (node (lf 46731190542357) (lf 3408215) (lf 46731190542357) (lf 46731190542357)) (node (lf 797232803100295312) (lf 131956025983066) (lf 797232803100295312) (lf 797232803100295312)) (lf 16040730831) (lf 15973843146)) (node (node (lf 837756402579759250) (lf 3408255) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115739) (lf 52232641470535) (lf 13577312605488510992464)) (node (node (lf 6644080675) (lf 15301640199) (lf 6644080675) (lf 6644080675)) (lf 860289795624386718) (lf 8389369933) (lf 69826438225983))) (node (node (node (lf 385031) (lf 3309867) (lf 385031) (lf 385031)) (node (lf 7315267629) (lf 17046683700) (lf 7315267629) (lf 7315267629)) (lf 1486230763086635074) (lf 131407277777063)) (node (node (lf 47830836371475) (lf 3375461) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388627) (lf 138555109113976) (lf 12282388627) (lf 12282388627)) (lf 101553901283135817486237712) (lf 16175177957)) (node (node (lf 10805813403) (lf 425989) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 122609976533143) (lf 9445818464107210014896)) (node (node (lf 55528894341157) (lf 426001) (lf 55528894341157) (lf 55528894341157)) (lf 4765294659) (lf 1826911) (lf 141304359002361))))) (node (node (node (node (node (lf 548871) (lf 141304291885296) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 12483436602) (lf 125905692565667) (lf 125905692565667)) (lf 5570617411) (lf 6376054863)) (node (node (lf 1302673) (lf 3424565) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 119858981978166) (lf 11879686315) (lf 11879686315)) (lf 13758980291) (lf 1071984270166769830)) (node (node (lf 118207768879251) (lf 3359079) (lf 118207768879251) (lf 118207768879251)) (lf 3557187605) (lf 5839167571) (lf 15906676941)) (node (node (lf 12684894365) (lf 12483338298) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 999917328870719638) (lf 1007715))) (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 16644186232) (lf 100616656707747) (lf 100616656707747)) (lf 55530505183301) (lf 140202699579551)) (node (node (lf 1319057) (lf 3227973) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (lf 7315628109) (lf 66527500738633)) (node (node (lf 2214797335) (lf 3457393) (lf 2214797335) (lf 2214797335)) (lf 105015642742935) (lf 14430134419) (lf 69826572574799)) (node (node (lf 6375858207) (lf 16644087928) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 122610379350227) (lf 140754200363224))) (node (node (node (lf 1630343) (lf 3326223) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 136349643374616) (lf 128104447402149) (lf 128104447402149)) (lf 47833655337027) (lf 6778806307)) (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (lf 6376005711) (lf 136905372803241)) (node (node (lf 10404368998033204142098) (lf 3195259) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 434201) (lf 121510599237829) (lf 16040911023)) (node (node (lf 2214830105) (lf 12214919222) (lf 2214830105) (lf 2214830105)) (lf 69823216705591) (lf 6241869909) (lf 141304224653533))) (node (node (node (lf 1679505) (lf 3391779) (lf 1679505) (lf 1679505)) (node (lf 11745452195) (lf 12214255668) (lf 11745452195) (lf 11745452195)) (lf 1035945575395639430) (lf 129757943210148)) (node (node (lf 83418980840616371454885892) (lf 3391835) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3691421747) (lf 131956697071716) (lf 3691421747) (lf 3691421747)) (lf 16040714439) (lf 1941613)) (node (node (lf 2214830107) (lf 57349) (lf 2214830107) (lf 2214830107)) (lf 94905178124558541550600218) (lf 1540282755446358038) (lf 132507192107241)) (node (node (lf 11208532131) (lf 16107233392) (lf 11208532131) (lf 11208532131)) (lf 516157) (lf 139103053766869) (lf 1720444884026638398)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026915284114751620) (lf 14228267092) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13356277955) (lf 8523603999)) (node (node (lf 1433735) (lf 3359035) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 136351656640566) (lf 11879686309) (lf 11879686309)) (lf 14698537163) (lf 62129454243941)) (node (node (lf 100615985488019) (lf 3506535) (lf 100615985488019) (lf 100615985488019)) (lf 3557072917) (lf 6107619411) (lf 139104396091621)) (node (node (lf 14832607389) (lf 14228168788) (lf 14832607389) (lf 14832607389)) (lf 4094124077) (lf 136903762026649) (lf 811059))) (node (node (node (lf 1122437) (lf 3227913) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 17046839422) (lf 127005875314855) (lf 127005875314855)) (lf 97926681079912863791333380) (lf 1144036915530023070)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 15301640264) (lf 7449600047) (lf 7449600047)) (lf 14832738507) (lf 66528037642281)) (node (node (lf 119307280490633) (lf 3391859) (lf 119307280490633) (lf 119307280490633)) (lf 104465886920854) (lf 1744981) (lf 13503521126143398363182)) (node (node (lf 12819112095) (lf 17046741118) (lf 12819112095) (lf 12819112095)) (lf 138551150198956) (lf 121510733439131) (lf 8523833435))) (node (node (node (lf 684626317392527492) (lf 3277077) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1044931881915957412) (lf 100066832859176) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 56630687899719) (lf 59930162520133)) (node (node (lf 14161240211) (lf 3342675) (lf 14161240211) (lf 14161240211)) (node (lf 7583703085) (lf 126458199326806) (lf 7583703085) (lf 7583703085)) (lf 7449731147) (lf 1117020816129425576)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (lf 8120606745) (lf 990910679573217476) (lf 140203773452463)) (node (node (lf 88521290514576) (lf 1105992) (lf 88521290514576) (lf 88521290514576)) (lf 105015911309487) (lf 51133398294605) (lf 140754468831452))) (node (node (node (lf 1417373) (lf 3162407) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 14362001460) (lf 1417261) (lf 1417261)) (lf 57729796874309) (lf 1892455)) (node (node (lf 702645114753925252) (lf 3375457) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (lf 5436465225) (lf 68727060930637)) (node (node (lf 2214830101) (lf 1187845) (lf 2214830101) (lf 2214830101)) (lf 105016045559979) (lf 122610110882003) (lf 132507192074417)) (node (node (lf 12013854883) (lf 16912539772) (lf 12013854883) (lf 12013854883)) (lf 516129) (lf 139103053717709) (lf 141304358756543)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 14630920282) (lf 56628003282983) (lf 56628003282983)) (lf 14161600707) (lf 69825364418639)) (node (node (lf 1695919) (lf 3522875) (lf 1695919) (lf 1695919)) (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (lf 5436448843) (lf 66528037642343)) (node (node (lf 6715326495144419672198) (lf 3309933) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691307031) (lf 6107586579) (lf 139104396091565)) (node (node (lf 2214846487) (lf 14630821978) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 136354006204568) (lf 1720498))) (node (node (node (lf 1105927) (lf 3260685) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 102264782405656) (lf 127005875364007) (lf 127005875364007)) (lf 125908377182403) (lf 6241787937)) (node (node (lf 1812127763) (lf 3457353) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 16912449608) (lf 16040468655) (lf 16040468655)) (lf 15906513101) (lf 136904835916005)) (node (node (lf 972861642219094152) (lf 3252619) (lf 972861642219094152) (lf 972861642219094152)) (lf 3691421721) (lf 1531274456545771540) (lf 16175194287)) (node (node (lf 14966579355) (lf 1187975) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 122610245001371) (lf 2072701))) (node (node (node (lf 630801) (lf 3424537) (lf 630801) (lf 630801)) (node (lf 1044931881915941000) (lf 117659019165736) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 98531217785703672605851654) (lf 13134568226422340206660)) (node (node (lf 46730922074131) (lf 3473749) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030849709) (lf 139652339056726) (lf 132503030849709) (lf 132503030849709)) (lf 14027448523) (lf 16040960171)) (node (node (lf 120407194820755) (lf 3539325) (lf 120407194820755) (lf 120407194820755)) (lf 8120508441) (lf 990909030104334484) (lf 62129856946257)) (node (node (lf 2617548835) (lf 14362402902) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 6241820749) (lf 1153060608667254972))) (node (node (node (lf 253969) (lf 3162411) (lf 253969) (lf 253969)) (node (lf 7315234859) (lf 16107044916) (lf 7315234859) (lf 7315234859)) (lf 12101532530700077023240) (lf 13208364209916567142438)) (node (node (lf 47830433718291) (lf 3490145) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840787) (lf 136355548954736) (lf 3959840787) (lf 3959840787)) (lf 62127843418185) (lf 13429734148748914294828)) (node (node (lf 6241361941) (lf 10201636888) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 122610110881943) (lf 141303419314385)) (node (node (lf 55528894275619) (lf 10201735192) (lf 55528894275619) (lf 55528894275619)) (lf 401441) (lf 1135028616763703452) (lf 140754602934462)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 15436226662) (lf 56628540203047) (lf 56628540203047)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 6241787981) (lf 57731273269289)) (node (node (lf 1253401) (lf 3309935) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 14295916739) (lf 1957999)) (node (node (lf 4228112411) (lf 15436128358) (lf 4228112411) (lf 4228112411)) (lf 8389107765) (lf 104576584825608357357961242) (lf 140754200363224))) (node (node (node (lf 581639) (lf 3211535) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 1026937276495052932) (lf 193520355377184)) (node (node (lf 10134659219) (lf 3244363) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (lf 8707854109071898132676) (lf 136904835915945)) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (lf 991287) (lf 121510599237843) (lf 140203907735759)) (node (node (lf 8191210140627843104918) (lf 11275395112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341883) (lf 999920078253801626) (lf 1711436586065559612))) (node (node (node (lf 630829) (lf 3277083) (lf 630829) (lf 630829)) (node (lf 102815948431523) (lf 131952670539816) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 130307766132933)) (node (node (lf 46732801155093) (lf 3424599) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026328720) (lf 136354072559706) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 13893198023) (lf 15973843114)) (node (node (lf 981871590655615122) (lf 3441023) (lf 981871590655615122) (lf 981871590655615122)) (lf 32439015923739) (lf 47834326425623) (lf 13577312605488510992432)) (node (node (lf 2886000675) (lf 15301927012) (lf 2886000675) (lf 2886000675)) (lf 1144019321196298414) (lf 8389369885) (lf 1720444884832075870))) (node (node (node (lf 647175) (lf 3440941) (lf 647175) (lf 647175)) (node (lf 4094009381) (lf 102266795671606) (lf 4094009381) (lf 4094009381)) (lf 1486237360290627659) (lf 128108608413863)) (node (node (lf 47832446984211) (lf 3391845) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824099) (lf 139654620758136) (lf 12550824099) (lf 12550824099)) (lf 114912791199888) (lf 16980517101)) (node (node (lf 10537361557) (lf 1089588) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 999917878962176198) (lf 8892402629997261095088)) (node (node (lf 88253503491431971867082756) (lf 1187892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5033730115) (lf 6376087639) (lf 141304359002353))))) (node (node (node (node (node (lf 286739) (lf 141304291852528) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 589841) (lf 125905692598437) (lf 125905692598437)) (lf 6644359235) (lf 8523604055)) (node (node (lf 1433745) (lf 3506485) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 125356540198966) (lf 11611234469) (lf 11611234469)) (lf 14698520779) (lf 127558852591782)) (node (node (lf 100615985504407) (lf 3408231) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834773) (lf 6107603027) (lf 15906676909)) (node (node (lf 14832378013) (lf 589829) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 136903762043093) (lf 1007699))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 16912449553) (lf 127004935774371) (lf 127004935774371)) (lf 55531042054213) (lf 1144036915530088654)) (node (node (lf 1450129) (lf 3342661) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 14227767368) (lf 7449468971) (lf 7449468971)) (lf 100344827939109294114947140) (lf 66527500738601)) (node (node (lf 18143619751945) (lf 3482023) (lf 18143619751945) (lf 18143619751945)) (lf 104465887019174) (lf 14698569923) (lf 69826572574767)) (node (node (lf 86441664369572614550798358) (lf 16912449541) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021037) (lf 122610379350219) (lf 8523849851))) (node (node (node (lf 1122313) (lf 3178773) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 138548666662936) (lf 128104447402121) (lf 128104447402121)) (lf 56629748359235) (lf 6913024067)) (node (node (lf 12013723795) (lf 3211601) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688745) (lf 139652204838996) (lf 62125695688745) (lf 62125695688745)) (lf 7449747535) (lf 1117024664621465828)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (lf 991285) (lf 121510599237781) (lf 17114718415)) (node (node (lf 270365) (lf 12482723847) (lf 270365) (lf 270365)) (lf 69823216705583) (lf 6241869901) (lf 141304224653501))) (node (node (node (lf 1286277) (lf 3178789) (lf 1286277) (lf 1286277)) (node (lf 12550791339) (lf 12482723892) (lf 12550791339) (lf 12550791339)) (lf 1035945575865442438) (lf 127558718357668)) (node (node (lf 117108257235091) (lf 3440987) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 136354743648356) (lf 3959857203) (lf 3959857203)) (lf 16040845519) (lf 68727060930661)) (node (node (lf 1946378261) (lf 1105925) (lf 1946378261) (lf 1946378261)) (lf 94905178115550791936065562) (lf 1540278906820018198) (lf 141303419363565)) (node (node (lf 11476967587) (lf 16643981319) (lf 11476967587) (lf 11476967587)) (lf 4228358193) (lf 121510733455517) (lf 14093884496544365527102)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 1026915284316102788) (lf 14362001425) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 13624713411) (lf 69825364451415)) (node (node (lf 1695879) (lf 3391803) (lf 1695879) (lf 1695879)) (node (lf 12685025453) (lf 138550679928886) (lf 12685025453) (lf 12685025453)) (lf 14698504387) (lf 66527500755045)) (node (node (lf 118208171532435) (lf 3178861) (lf 118208171532435) (lf 118208171532435)) (lf 33538661720085) (lf 5839151171) (lf 132507057823949)) (node (node (lf 8117414157133615939732) (lf 14362001413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107771) (lf 136354006221012) (lf 679987))) (node (node (node (lf 1220741) (lf 3178765) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 92369177608216) (lf 100617059360931) (lf 100617059360931)) (lf 97926681115943859833552900) (lf 1144036915261587614)) (node (node (lf 1812111379) (lf 3375433) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 15435874376) (lf 11879702699) (lf 11879702699)) (lf 15906480331) (lf 62129453998121)) (node (node (lf 720660063086346376) (lf 3424627) (lf 720660063086346376) (lf 720660063086346376)) (lf 855784546461073558) (lf 51132995624981) (lf 16175194343)) (node (node (lf 14966595743) (lf 139271) (lf 14966595743) (lf 14966595743)) (lf 138551150198940) (lf 121510733373595) (lf 8523833403))) (node (node (node (lf 756683911430455428) (lf 3211543) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560081976655523119240) (lf 102265856147496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 59930162520101)) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703081) (lf 131955757547606) (lf 7583703081) (lf 7583703081)) (lf 6375989319) (lf 1117024664621465768)) (node (node (lf 120407060603027) (lf 3441021) (lf 120407060603027) (lf 120407060603027)) (lf 335897) (lf 8117540287063797563540) (lf 9372026984762097385646)) (node (node (lf 88521290481808) (lf 14227767303) (lf 88521290481808) (lf 88521290481808)) (lf 105015911309471) (lf 68725718605909) (lf 140754468831420))) (node (node (node (lf 1679517) (lf 3211559) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 14630469684) (lf 3288703019) (lf 3288703019)) (lf 12101532530700077023300) (lf 13208364209916567371846)) (node (node (lf 954846693886673028) (lf 3408225) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691405347) (lf 136354877866086) (lf 3691405347) (lf 3691405347)) (lf 62127843434569) (lf 68727060930605)) (node (node (lf 4093911069) (lf 1089553) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 119311441748167) (lf 141303419347177)) (node (node (lf 12013887651) (lf 17046683655) (lf 12013887651) (lf 12013887651)) (lf 4228259873) (lf 139103053717661) (lf 140203773386943)))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 15301640209) (lf 56628540153895) (lf 56628540153895)) (lf 14161633475) (lf 69825364418591)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906349229) (lf 117660227125306) (lf 15906349229) (lf 15906349229)) (lf 5167996997) (lf 62129454243913)) (node (node (lf 7895918115861830975622) (lf 3342701) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307680295) (lf 102157552558725185994768402) (lf 139104127590605)) (node (node (lf 4228128799) (lf 15301640197) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 1794139) (lf 2039929))) (node (node (node (lf 73735) (lf 3293453) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 10201137176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125908377247941) (lf 193520355475536)) (node (node (lf 5570224147) (lf 3490121) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 17046683720) (lf 11745452199) (lf 11745452199)) (lf 14832738501) (lf 128108608659625)) (node (node (lf 972865490711134344) (lf 3375481) (lf 972865490711134344) (lf 972865490711134344)) (lf 8120623157) (lf 1531270608053633044) (lf 140203907735783)) (node (node (lf 12819095703) (lf 10200743943) (lf 12819095703) (lf 12819095703)) (lf 4228341815) (lf 120410684874907) (lf 68727732019261))) (node (node (node (lf 368645) (lf 3162395) (lf 368645) (lf 368645)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 98531217821735768159698950) (lf 13134568226422340206628)) (node (node (lf 46732801122323) (lf 3490133) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849705) (lf 125358956118106) (lf 132503030849705) (lf 132503030849705)) (lf 14027448519) (lf 15906463915)) (node (node (lf 120409073901723) (lf 3359103) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 990910679573102740) (lf 62129856946225)) (node (node (lf 2885984291) (lf 14630469639) (lf 2885984291) (lf 2885984291)) (lf 140200551833775) (lf 8389369941) (lf 2089087))) (node (node (node (lf 385041) (lf 3195179) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 16643981364) (lf 3288703013) (lf 3288703013)) (lf 12101532530700077006856) (lf 13208364209366475784230)) (node (node (lf 47830836387863) (lf 3514795) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550856883) (lf 138554572243056) (lf 12550856883) (lf 12550856883)) (lf 7583965261) (lf 13429788193594314162220)) (node (node (lf 6241624093) (lf 11274616837) (lf 6241624093) (lf 6241624093)) (lf 105015911276715) (lf 122609976631495) (lf 141303419314353)) (node (node (lf 55528357437477) (lf 11274616849) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969645944864) (lf 1135028616763637916) (lf 1153061708313116862)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 16107044881) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55530236715075) (lf 140202699612367)) (node (node (lf 401425) (lf 3391811) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 131953878499386) (lf 3288719399) (lf 3288719399)) (lf 7315529805) (lf 66528037642341)) (node (node (lf 18143619768341) (lf 3375473) (lf 18143619768341) (lf 18143619768341)) (lf 105015642841255) (lf 14295916691) (lf 69826572574823)) (node (node (lf 6375596059) (lf 16107044869) (lf 6375596059) (lf 6375596059)) (lf 8389107757) (lf 104576584825608357357895706) (lf 17181909224))) (node (node (node (lf 1122439) (lf 3244303) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 125354526933016) (lf 26940786663461) (lf 26940786663461)) (lf 8412670172895966150788) (lf 193520221159456)) (node (node (lf 10403094675) (lf 3260747) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 126458065109076) (lf 16040452263) (lf 16040452263)) (lf 1695823) (lf 136905372803301)) (node (node (lf 50031738740763) (lf 3473785) (lf 50031738740763) (lf 50031738740763)) (lf 8120623145) (lf 119311307530437) (lf 140203907735727)) (node (node (lf 1318945) (lf 425991) (lf 1318945) (lf 1318945)) (lf 8523341879) (lf 990912328639266970) (lf 14020088513050138345532))) (node (node (node (lf 9887797121271134814212) (lf 3440925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11611234467) (lf 136350717116456) (lf 11611234467) (lf 11611234467)) (lf 127008023109831) (lf 130307766132901)) (node (node (lf 46732801187861) (lf 3473751) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026295952) (lf 138553095848026) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14966972619) (lf 130857723052202)) (node (node (lf 981886983818403986) (lf 3473791) (lf 981886983818403986) (lf 981886983818403986)) (lf 94902964506261946789871642) (lf 52232641372183) (lf 13577312605488510795824)) (node (node (lf 3422871587) (lf 15435874311) (lf 3422871587) (lf 3422871587)) (lf 1144019321196298398) (lf 68725718556749) (lf 1720444884832075838))) (node (node (node (lf 385055) (lf 3457325) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 12214403126) (lf 7315234853) (lf 7315234853)) (lf 113813212455107) (lf 131407143297191)) (node (node (lf 47832447049751) (lf 3424613) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 139654889193596) (lf 12550824083) (lf 12550824083)) (lf 131955422773392) (lf 16175177933)) (node (node (lf 12684861595) (lf 12214255621) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 999917878962176150) (lf 9445818464107209818288)) (node (node (lf 88255274378863047984037892) (lf 12214255633) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5570601027) (lf 6376087631) (lf 141304358969585))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bba649c7a70f7a25244138957165932460638114991f08b41294c8d896a12c43314c8b8e7608c43414c8996ee124260fc45f183d321e25b8438990b12dc21f4c7d98fa321452886a31559321635786a114b1320e565868d1599320639b8a1c98ff2adc3548aea98fb2b9455886a914b931ee63d8aaf0d52296a63dc6910d26294263cc5210b8216e42c280c50bd6056a5a4c5eb16912f362c48bcc98ef1cbc3404c7596de1e62639c7ad18c931c640e88ef0c7131be112832a98db257462bcbf90f31314649388b4983f1ce43404be78dca198a5dfc2330655235e1e28c1690432ee449c455f852601ca1f5c8d712e6268c41089a307d61e140158029004a25ec1a189770abe1a2c36186c5132e261c5df899e8abf03cc4d183eb12f60cc44bf834312ee1e1c46b897318a2263c3d1855f183e261c4d588cf0f5e181c413898311b20bdc2b08be70655157e1f587870056009c46b8973134616344c5853711a22074458858b131e261c01287fb0ffe269c4cf8c5709f2157c23843eb93460fac46b897310431e7c41087a0989f19cc411c21106552086345802b004a16342c5898b130e263c4108be887d7268c4bd88230d160d0c4bb86c30d7a1b144cb899b130e267c5d488fd11fe207440f8921129e2cac4d387fb13561c7c27c876107d6313a629cc6b0f71208e46b897318a2263c3d1858d183e262c4c388d1103a23bc41189a710021fec4cf89ab09f2314c30383ed0c79208e1ce882298d72ecc4a44c5191ae25cc600c58b0f45240662886729043234446a881d104222c44808c0108ed307e2c68c1e98d31cc45bd4c67904e255c60b4c4b8c0e3192600cc4b180131961df87e098c7181c60b8c619732158262fc93d11b931765ad856098b7256446c4c59969e1f7262bc58d1316261c5f485d718ab13e44698c070c6d314e2c6898b17d22d3c60b4c51972a23ea625c68b0d721afc625899a989f1a2c36186bd132e266c5d4871f12021f7c410895e989b06fc09b4c4b9752265a624c2110ce9311e37e87cc988b11343374c0384ae1b725ecc4c518052116015802717b1206e041881b1089310e1ca8362988313e431e4c3f8a361e5261ec905187725644574c0b981614ea61cc8d1186f25344774bb78056009427c8697176d30d62068462986705641c34c318e1e01ca617c6fb0ef930b639487dc975300ac0148ba897fb1c4c5fe4c2b85ee0e02411c5d710462fa2614cb1b11a5309e38f8c258c8219ba611c44d184319043394c1f97d2262a60ec6410e3e1a343384c1b845a1a0a60cc2f707a20e0260bc6070fc130563118c138e961fc2608c7dd181f2ecc4764c0d857a025a605c8d3181318fc603c81f11e1235e1a2897a9047235c3de882312a52d3e5a78956980b172431c4c03898e1f72441c94d1105300627c899e97ff253447e4bfd8e2a01ca5fdcb9511d92fe640f893a90af250c42b4bf78fc2134c3ef4859928e21625fac6e70d1a2e425f9c48f0b7d2fc62b084d10fb92fbe39287dc97db209c4ab87e097d70bdc1944be98056009c5f14be7889a08b44cd4be58e8e1fc25f1c5050a6d2f861c787bc97bf18645eec48d0b812f6e38c807297b3175c29d4bd78e6e1fca5eac7bd12722f4e4a6894a97a3161c3d14bcf8b0e1e825cbc02b004e2e5a5e6c5190b012f2e30087e0979318742c24bc78e621fc25e2c48f0b812f0e41389570fbd2f0641188d6977f13e423b88b1103a23f432c4bbd9202249c46a488791ae23dc4434bbb91622ee64a688d0976f1c7c23b87df176622ba5dac937176725644ab4bb18cde2e5449b4baf8c3616125d6c5c90f792eae225866e9753190432c4ba7916a249c49f4ba585f60be40104871926a21c25d1c72f0d052236413888c97431ad43ce4b9f904622da5cec7030f9d2e6e228856109a619ba5ccc8dd127a25725cbc5070a6d2e564ac89049727109c32c4b918c82195a5c7c18d0bee12b425d86e0971b1bb4377805e96ef12b45bb4b8b8a32161c2bf4b898cce199425c871100e52e1e3338665097210e25bec4e516f92e163a684e5012d2e0e13486e29703089c35e868696ff1cbc3714b7d8582025a5bdc7ff0fe12de625785be96ef12bc3e64b758f260dcc2dd4b738e7a2dc63fe87f096df23f44a6893896db03fc07e8b2496d7249c4854b69818e1e525b3c3d50c4a1fe25b2c1590b752d8e410890096c31e1c5afc4270a652d7607c80dd0aca14d45adcb4f11b12d6625d86da96af0df43ca4b5586ee1e525a9c80f00192d4606b8534969f209c4674b4d8cd2198c3618208966b00340fd8b34969714a42938020969317a40394b4787522cc25a2c2fd05fe00825a1c6dd0dc60a5c257807296831fec3fa4b3f890e01ca41ec83d167b017c40888309017202c0064b3b891e1b8259cc0df166f003459ac05f1016250c4174b33920a19ba598c70b0e1201ca597c48d0c3e16e2596c3c50fbd2cae3738b29873a1eea593c48908312c9610d821d16470034041880f128e20f2590c811163f20f40414b1d8f722c6e40f894e9633103c36d4b17826e27d258ac2270d0d2c4e0858580962308b43434b0f886a154a586c33d15152c2e34a879896130d445264b07867a0d1c5324b05960a2b9c577868d15e92c165828ae30d2a2b92582c68f0d3e2bb2581c15b001e01ca580c02f017e05f40ad808500e5) (ReplayFast.packedGroup 6 0x1cc43fc48278e62202240ecdb314023634413806300c20ecc40e8a0518320bdc2d4881f99ee1e5240ec8271452207c51085fb0b862f844a5881d11de350a6dac34313f136ce19889fc9b63140c3ca4daf8f0e15926d6c06500c217da6d3c51d0f292f863d58be0903f363440f87ff1a5d368e3d58ca29b271eac502481f904e28a46c685c30152029c6d38a011b5a289447e868b0d721afc3628a1d143227e46c98da3129e207c47f87310efe1b9467d89fc9b27209c6c98a2891fb02a405388fc9b5b28a439880a9014e1e046d28939103a252c6d1838f140a36ae1e887f29b4f170c6c68827145202a40538da7144a1cc43c08da5127220744a58d931b45369e3988da69b53316c4764da78152029c3c086c5067227e26d2c68b0f31368e05480a70f86368637287310efd367e40e894b0f7123f63988780904f209c47e8089010a17943144d8d904e0224042862e9b0b1c7c3ee4d758f4e02a40538d8c9a972e544a448279b0a352c6ba85fb0b86209a6cec4f90e3e1f743ad8d9b92ae36664ac891e904f209c5144d978e9e1b6a413ca01145a1e9c6328957104e25246cac7bd1b270e744fe4d8591fa36146c8cd771449363e63587bc9b1b1e0c3c086e50e3a362e3dc8d8998d61f726c3cc6d0fb936166a58d7511fa161c69389f50f461e8440286c51a31360e0e48d81873a35fe31c87bd1afb2f4c4774d7b900a1e72693c0a50146349a6bac8fd011202142f2862c9a9735d4510806100ca186c2fb88fd0bf6170c6a587fb179d35e609d859c99cf110c6734cf18ff61d8c3b086e50e3a33c26bbc0a501460cf41a98a0113ea042c2c481369aeb0184032861b0bee35b63fe8cee9acf042c5e64cfb83f22e4247ec06500c233ec47e861b0be523f66838cfb0bf601940308a2d0be614842d388fd1442359c6b64d7383f219626b6c0a701521bf43bf871d1aca170c6b6882712ae1f941de8d71877e28146b7cd49140135b634588ed126e1e645128639039227d46b5c58b0f4135a641389370f31359e6b286fd0ed21b6a6b2c6fd0152029c3c188011a5d358e3ee87e50f5e0ed41df8c2b940a30ac5004d618152029c3c087c50ef9357e05480a71002351e35c878091fb28b467d8d0700ca01842f985210b4e170c6a38a010bf6283447e8a089abb1c743ee4d5b97d628126abc08700c6007c371879505ee09aa6a9c23f0eb923f669f88ed11de209c40e895711a223f46a98d571432109c35085330f161f7432a871d1ab31b9436d4d57810e018c38186e10f2a0bdc6aac2f904d5354e3d78a051a930bdc3ca4d47945a1d4450685fb0112021c6a387871a9228945048d3f11de207446885330836109c50c87030cc61b6c6a8c6b50e9d353e37286549a9b2e544674d4b944a35265048c078d5634fc60387989a8f282469f8d3311d935164ab882711da350e69f8a089a8334244fa4d3f89f218da445c93d111534f64ae8d3b927a242269cc961178214ca69bc59b0fba11e469ac71d0db534c66988d2a9a67209c4ab8c649a630294051835313ea349e08581369a0f019403085f899f70224042862f00ca01842fc8085011218a42d38d070bf633ec6938d2f9a062892696c337144934ae4fe8d29866e2802693ca0d014a028c04289b500c225c4693801b05f203c408d812f0b21349e3fd879f142214142e18d27143234a43a08d1b143934a604380630fe61b8c1bb826a9a4f28442e186b50d7e28745048a211a4b1134691c4f90ac2236441388ed0c6d3486031897103d2082267dccfb0f29347e46d894d125931c663888d09a3b28745068a111432346e68b8a089a330d3c4fc4d178a0a1134213856116b614ca68ac7fb0d1a33bc5104c07980e24ea689c3890f79317662e8caa9a2303e40e485651a1f236441388ed0c71343606e8cab1a17234440e88ef1a13072431c4d078112021403280610c5e17e46818a251a0b1fec3d04d03868e27f2680c7410fe533fe62d893699fb0d4c4fa4cfb8b4a019403085f299f30d4c5124cf7810a0184066815c99eb03e42b24cf380c225c406180f099e3022404380630fe61f3c36e836d04d607bc64fcc9f0db533be05480a70e6233b637e877e99d70b3c3ae4ce98a0a14ca673c71d0cdd339605380a3191d338e294815a99c31c743f84cdf87121f4a655c5050a690d0605380a3068232aa66ec2330d11151e03280610a8d336e0e48c408a8f151c2f94cd9877a2f2a66bc7fd0f9d226e3fe87cc904b209444d4cd58c0e1f7258dcb1b11fd334e27c875a99a313e43b14ccf814e028c12a4ccd8d1e1e62665c44d0ce533263388a1c998f109432a4cc5883e11142394cc38a1e202a660c41b0aa932fe2ec8cbd8a12142c59b4cbb8d7232e6400879e996f161c5048427141932d638e868096a70034437880f928e203a408c81108422d4a41ec83d010532ce61e846e9667113427c875b123e25645994be381ba2f8a658c1c90c7932be417805e995b07e45c94b1d963a24ea655c253045a2802654c505194f037429a4b218d4a20c62138654901b2c84418480b901a202a652c44d0ac1328e1ce87bc9943109c32a8bbd0a652f7e2908bde923b020c396884311d6247264fc795082e32242d587cc993b0ef43f14c9b928622e21d7c40f095610fa1d6c3af00da0eb264cc51b0b75325e3e887cf0bde2ff264ac6410e5e)) (q (ReplayFast.packedGroup 6 0x30263418c091bdd387e6cf8c2f144214f440f881d010e0214031806112e226d403285c30f6a17e428d8795141223d451687410fe21fe43408db91c3e0f6a617c0a9014e1cbc61748f58f4e181c69f88ef11ea253447b894b12c21ee471887dc9c4b1b9c21387b91c4730a429948d3927a234a6cfc6b514321ae45108e2314521b9c03180650e362824345853d010e01844b889b50b8613e42fc851b1bde1c743a0875b145a24843d38d9e9c47282435a8a190d72207c29e881d0b8617945068505084e14cc468894d11de31e465bc7fb0a8d31e65108a2d0c0e34fa61dcbbd0ca930260f28b4a968b24f447f481f8a7a20740428971136a28442908e23144a38ec720858b103e16143ca8c791921207e71d853d1422148440e808712e226d4044879518121704714837906fa2d1440f845d0dc62cec37e874e9813207429e8a110a4238ec7118a250f2a387c50084431c8228242c589f50bca021c0318971136a022403285c30826118c5a284391c4a281451084f9187637bc3818a19196e1a842378c09116530ee5048a2109f226d4044841308c6110c38e86790e821b4c51686630f5e28645968cb70d42255c61d846e9c8314f45088521103a15f47218e1f0f29215649e88549c3f387c7208ba49c87207429e8a111c7614842bf85e5014a028c042806112e226d472187949c5b38b44af4e43818e324407881389c83104c2e04e3b9c76370271fc331140138f66dc83da9c7728447118a250a7a148440e806112e201942fc8587171615f4693811101da154c2068e209c731afc3d14d738c821a4c6b94e378f4e1b9c6138d4b0f7138d649e88b29c6705bc31c4e318dca1c746f74e239c4634aa5d8cbb1199938be3318a189bdf1e5436d86dd091e07bc6f74e258a7a1484043806312e226d422e8795168a1bf439786dd03de09aa711c53d1422148440e8e2f0b0a388c29e8521103a26d40448e2508c538be508810b19f92ec63208bb09c5b2dac3374d618e5e358270acbe11c2938ae12989f8903f207440f87f49c5302140308e278196056a712c4130b82387c3ca4e2388ba38865d28794974f2e9c2374ba592e226d45d24e1f810a018417b82fb02b531e6290858502220bdc17c8c79091e008270ec5210f2920c632086e71061386e38e86dc9c331c743ad4e17884e14ea70acdb9140914f603080650be614f46974d878f5a361a6f0c44d1b5b15843378c2b96d6237a29ecc2b0a7a1e8245ac0a9014e22d26bbc68d184e34f43f04c2b9b5a28543fd8a2d0c021eb44008a210f8a1f246bb8a190a7a20742e18de11422143450484f90c6e23bc47a894d11ee23944b0859d182e04ec6154de18a3237842be87a30d16110c50a86010f5a022403287e112ba24f44848c27143a117433c8e1389221b6a708c9f91c1f0d0c4fe4e0d98ae253a705c13113e9382635e82270d0535de03080651aee17da703c94d1296328a702c3b5064d380e35a86829c031ad43d14c2b876a0efc1de8c2a9bff1b046f54dfd883637b26bbcd771a5d37861da808500c20efc1de8a01140a0bdc1c0815d19ee03142bf4d779aee37826fdc95f1bf31d846fbc927124937d620d8a091be71a5c6f8c44d1bcf13e42374de180c625c404480650e061b6c248801f081e2d326bbc53d010e018c0308971136a02240328de11aee28943818d050e9e1ad433186651bce17cc21a854309221e543708def968a09aa6f6c799104214ca6f5c35113f135de03080650be6378450a85c31aed37a628685fd1a4935de5048a21180e17f46bb8a109bcf0224032801f03ce12443704de18e3a2854398872f145a28746f28de11449379638680a9014e20046f1c6bf0f05378630087ad0fba257449e893b1bbf1e646eec69b1411376e28c857c9bb30ef43ef4d158fe21c743a08a1d089a34546124dd7929a095c44783609bab1c7c2268dc998c21f72295c01b003e14aa6afc6b70cc520fe41f8082963b2c743cc4d5d889a159a6abcbb10f31355624b847a9a831acc3314ced81e604ba45cc943117211ea2a3c7410fe114f650a80a50146018403285f30bee151c6a0812f0a7911ae2358636916b1c74676453d8a7a20742e189f51b9228942c38a09142214342fe88b5145a1eb46aa8d57100202a40538a1d089a158447088f712c233b46ae8a2c9aaf1cbc6af4d55945a1eb42fe850d010e018c4b889b5144213e431b88f111de23d449e894d11ee2374472896119ea166c3ee8a0108f21c746ab87950dc62d146aa48b58b0e284450487fb0fe21c743988a2109f2374c3cf8741143a11342b088df124e22d448584750cde012432089f90d8628626e9c68b0f3d37463868cd69b9f13e46e6c1c90c7d372e3fe8bc69b931e5c6bb85929b8f1b044fc4dc58c720fb460b4dc391b225644768d089b23303c31c4d418b8635042c38d9098130724604434186aa0d044fc4d41942214342fe8a1101e6159446c895911da35042c68d2e9b7f23dc47a4db980ca01842fb881f103a26d4032806112e217e428d8795168a0de45e2481f903a01940308db9103e1fec3fc85f70bf2146c40e8dbf06fe0bdc6e0cdb3140136fe4da89710daa1e546de8b44903f36e46df8381103e16b43ca4dbf944a0bdc6954dbd8f26123c59d837d0b8136ee3318679083136e603180610f920eca6dbc269070d363637386549a87) (ReplayFast.packedGroup 6 0xcc33344b5896a13f2650c641194138c6362879e925b24b43c84e1588d218da705c2030cc930360218c0c9beb1cfc1e987f29bdf00bc01985529b732a545498a991b2b141c5af4d7587b21fd26b4c28f0755359617382e514f9358e28c85870aa135861ec86250fe935164f480969a3f06dc2c24d1d82fe16fa41dc9431075341e017818917f933c63c88d1f0ac123d601780330aa920be50e882f145a2374091881d11ea1d044a5c8090fe123d647a8a1d105e28b446e8a290246289440e85c30e6e1fc43cc8939129a252c70a48f5943a20bc51688dd1432048c512881d0152029c04380850d161a7c3538a2113f21cdc3c087f90d0608b471e482f91ba28a43d38123144a286440f809912da170c30388f50f3224e449d894d127a252c478895d0f7a1ee431b863919aa305c0b782810dce1bc45ec82ad00be1cb441789199286246247aca29144a1f5c345869f1442200c6ba48dd8246289450c88f5143a2374345869f1ac2288246ec123144a14f440f85e5141a14142e188dc9813020c08088411236214a4abcd6911b123d62e1881f024614f42f288f5144924262998bbd0cb123d650c8a0d0d1e141446ec8dd1bd923461e8832e91671a3421383f388de2eec29941238246255c29e83f31442170c40f85e5141a141445989071212253449e88d119e2286429988dd884e2822459c3f3144214f409189570ff6207447a8a1d1812207c2f28a0d0a0a341c49e88dd1166345671785609a0f33c450c86410d1a38bc3374cf192461fec3cf868b0d8628244fc84f9059e33c2459c53d0246207440f88f5143a179450683f31442255c3fd8c090c0a282446e88b30ff61fd428289b10132018c030896d09f2113434b8d1508de159c33a8a19083a2db43818a010f9e327e1e883aa92af170c40f88f502460fcc5108087011228b43a7860712ae1f243e28d4511ea28741f98a210e3e14f440f86071ac616bc36d4957903e23d450e85c307e628b43038a210e3e255c3ee8c9f0f5e28124abc95712b223b47184c9f903e23d450e812307e628b404480870e9e181c510871f0fca0efc50082f7193e28b447a853d0246207c30385c30bca15643818d1c99df1fec3f843f382462004677853d024617945068de51432207c47a8a1d0b8628b43038d1a8247048c5108d07103e20742e183f30b1a27d45148c69145a1e9c30381c90c7223bc4a6894b1b290fce0918a210a7a341c47a881f103a170c1f986bf1aca28b46cfc7ff0f3935960918a210b86207429e881f11ea341c1f986bf143a28242268a290152029c05280a30c0e1bec3be871d19aa25744ab8663127a25642a588dd11da15a431c80f30392382a1f9ca29143222dc50e8641141211341f9866f121224f44ae8cd518d228b266ac7a719a930de3d387b887e728641f988b7943a1a4450443f38e3a2dec51686070f4e286450e86410152029c1f9877d14121b9422687b9129e252449e895911ba24244ab85690ce6312c60b80f3042230dc50043f38e3a146c043806312e226d46f7876f0f41048e29e8d070a3623d4043806312e226d40328751024639041f9871d116e254449389250f46359438d8dee9b2708443394d658a36021c0318971136a1b0c5048def13f213e43728c79859e1d8a45bca29103a23d450e83f318121c7c5168db9140a170c5f043f3903e23d46838e410a7a146c50e8a0909f2113445b8a1907e624144ac891f115e1d6c6fa8d6487e723d450e881f1412113445b8a190b8628a4683853d0246390428d866f0f0a31e44a6894b0f720fcc6cf86e50d861e54690866898f3236c63c48b794521b9c47a8a1d0c82170c720866f1c6e241c516894d129622dc3dc8db91b25390650e8697141131e605280a30cde1e2c50484f918f2159c4fa8e3b81e604da717c44d141138ae3468654916f048c3d043f38f7a37d450488b7116613e434b88f7127a24a4478876107e618fa70fc91f12170b3c3b041239452341c40f88f5143a20742e185450b1a27d450484f9089a1a5c09187870f16242c604866f120a25644768dcc92171a5c05380a30f36242c4a7893d1166242423a867300920844715490b8f721b943738e2e824723d450e8d0714121a5c40f844d0a7a13e42c689f50a8a28a428d881d0b8631e44a6894b0246242c3cd8d9f0cde1c7c70a8a2c9b3f1e1432087b917ce2862485c697089a30246cf866e824724144858959124e23b445788df0245367e3c2864114321ee46b2c6e50cd2198c3618d210f2931e645888db11de048e23a8567024618fa61bc3b50659302638e871f0fe228b247fc93d083623fc32a4b4b8b561e5247ac81d11ea32dc29e88f518121e4c4b889b5169616ac2d687cb140a207c6cf85c3145a181c6b28a210f5e351446b87e114020ed411983268f9709a437087cb0709302629e88f50bca30246cf881f103a170c3ca8c37091e17047148dbd0f8a1e7a61bca19141a14142ac89b50112282423084270d0214cc397874111a230dc63c48f59812367c29e881f103a018403285c3145217e428d87951c3e1564043806312e226d40448a0908c21a043978741144223d45164e1f80c6019424785c11c520df46de8b7f0e3530266cf8c2f0a7a207c043806312e226d42e18e1f145217943818a0d0cc61994282841b0a6623444a688ef18121d04718cc791411))) (q (q (ReplayFast.packedGroup 6 0x26a24eec111065127663dd83950b9229ba4eac7a90f562a624e8c5c911c127362078431137927263d58da30f721b9c53849c586020104021832c938301140218688937b1b6c145871a937307ac19349b58cd225360f3894c93671a3452d49a98b4e179c1458072932b146c24784870b4e10ec2a64945928a2a643d487b892d729fc17c82fb1235259e28d843512b3123c20c428b8db60a2c371494d850e08224a3cb19086e384a4a2c5c91531249631d89250ec51f2e17e87ca92871a34613402193420082499c991126524c64c68930925f2604497492d935224b2495c9a51255249e4d689269237262448d491192fa244247bc97511ed23ae4ce88ea91d3266447448e592f22392471c98511c523864ca88e0812f25c404b48cd92e22332465c96f119500fe016803e806b25a401a48978046225a49ec0311d0124d61578ec4809f00b4027404d805a0132025c09b006e012a04bc96b012d006600c8096802f005c04b4015802a025a010c9e5004124ce4ea802092632744010492f938a0082496c9ed004124ae4f48020924f27c4010491b939a0082488c9c1004123de4dc802091d7278401048e993ba0082472c9bd0041238e4e4802091c3276401048cd936a0082465c9b30041023604680208117022c0104045808a0082021c043004100fe01f8020806b00d4010489792ce0082047c08f00410106020802080bf225c02f400d912e0032041c8eb0105205e4758816906b246c41a48199236206240ac91b102922fe48d88be902724d44094869926a21a2428c93510a1212e49a884a905b24d441647b3928e1eca461c947122122ee4a388ba90ef251c43b4849928e212243ac94310e921b64a1886c90c724f4431489f929a24b2205c94d0815078e4a681e2913b2534472488f929a223a430c95910c122564ac88e2834f22740d3487f913a22520bcc8f702f121f647b88e890cb23dc4704283924e0a0a3d9c9450f651e46499879090c724bc3c8486192561e4242fc9310f21145e46585169087233428b44a79186129a205c89f08150a0e43f8282908321f414141e390ca078a0d3c863034d05e643081789073217c0bc40839086020a41ac8410105017e41c805e906720cc02f4819906a017a006c8190019205e40b800c902b2054006481390260032650c69119412db601c8b6c964b00ec5924e45808a3912418c697106132763d78c9c91af1ebc46b4e43808a390a729c2f91ca533ee3498cfa970b01145c242d1813e0b42071c02701c5039601380e4965b1ebc59641fd805207f20ffc02903fd040601c8100844300ec110421f8076087a229c03d08a5115e01e845688ab00f422a442d805610b2215c02b085510be015842e8097009402544fb814213ea070c02701c13b363d38b289d971e9c3ef4e81850e3a02762c0a71d8912d605484b49a4f162c6934c2f8d6630ba61ac0451869321e0198c869d931af46724c8580663212648c041192113fe05484fe88c301142304465808a1192233c04508cd118e0228462887b00cc21e404f807e013a280c0a90a0113f605484fc81db00bc07640ef805e03ba078c02f01e10b6e05382da85bf029c16f42e1814e0b820e7c0a5039d074605281d0809b00fc0264b7d808a2df208ac0410229045e02081168233010408c4237808608da08dc041023510e6019843885bb029c16e420f8062083a0e6c0a5039908ee021823a8473010c11c443f806610fa21dc033087511060198440841b00c4106420b8062082a104c03104110ebe01983ae9d8f1b0c3d14ec5850a0b72761c2f71cb13b060c685f91d7f01c41d94ebd891a16e275dc48d0dc13ae624686da89b71dec26d87829d6f11a43ad4eb58d4a315a759c48d0e861b6a758c48d09d13abe290857c9d5b303c31e4885927a2212755c7dd0a1a3182754c2070cc93a9e38286db0956198a752c18107013a8e0da83809d431bfc38080729d2f2cc43e74b8d84c20dfa406c7a70e4a1c9c5c683cb101a3a5a41dc83b01052e363d383cb1d322e3274fc4810db53a76226893a9d3712dc3344e998bba0e943de4e978f761ee41d283a30bb6017a1e5c3cb1d2b18343f04b8d901a2e3241bc05f11d620da749c60f1d2314342b04e8f8f161952746c5c915752496492892711e53a2e5e988da9cbf397c3ad4e898f4e1eea743c64115793a16415880f901e0032452c93511493a0e133837e9147251c4514e8183ce083273fc7410d0539f60f681eb06fd39ee38e84430d0118d631a87629cf31ea42e487b89cef1d043fc4e7591b21e62739c21b0c9219c26c3c6011b0d39c6134837e9cdf17ec2be4e6d8c361fe2735c2c51cd30844125493b927619ba733c6c30f3d39963738e609b331d6c482cd991209398e24584189b5f143455d493b8f16159a46cc93712b2236449d893d12ba36bc3ee4e618eba397e3dd8e5d97a6248272dc38706fe05fc5a14c318e061b72388c711186122a64a188a89cb308b41934e578d4633aa72ac2ed078a0d8a729c233065d394628d85e50fa23264727c5b9052e05fc5bb80729c9b170c2f286390bfa29ba1efc1b703762e2a1eec3df01220f72725c69b089a1e6467f85689c67253c47885dd1c661ef2724c6170fc1391e3c4878d1c5a1f7a722c46109ae13943be4e43879e2df2720c5ef0bda01ca71ec06f00e20eaa5c3cb871c6f) (ReplayFast.packedGroup 6 0xb8c17680f30652299272bc0f3065139364fd89bf13fa25ec4be850d0f1a190c32283bd182e25744ad895f12c2317c447889d1bee36fc2b08e570b863934720859b0c6e16740e3826d092a3d960a08b369caf27ec4df897b0fa21f341c486e50dfa0d8c1b08a75027e050472b881309a20a9c41f4f6386863d561a28a2f1e8716343d04f41901e3c7e42781009b8713e423a4db9876e2a425cbc0a1013a18f20b2cf41076a05945cb8a4f1536299c5518db906962a826dcca95153217146dc8cef1b862a6454b85fd152a141c0fc85c511b623bc2b0879f0d162a4c70a8908917f217445f847a9b8719043a08a9c972f2e5c7908f2f1b863c8c7aa85fd15a20d2c52a4dc39e3e1ec452b8dc315bd3cbe56585fd15ad3c7e79182e71e862b4c5648cef0a0e171478f8861119e3cba7a1c5fd1e592e5e5cb87b114ae29bc56f8f431b8733bc1608747142a0f6419c8a84942b285400c8015002e23825cbcdc3172e2b9c52c834b14e13d866df85611ebf3c7431b4b97972e294c535834b15852e5e5cb8f5d95a229541a58a6c972f14147988a4b14ee29bc3538799127224dc5dc8c5b0ac22e5c2b24f5594ae3d0e1a58adc9e630d0c1a38a5e9b87370c55e8ae9132e276c5388acb15ae33bc2e282e70a0a3d0c5dc889d113e14d4299859b0812035c24b8f550ac2316c476863709823cc27abc42d001a229a7aac5c50a66125c29a80d70812276c4cb84c91e613d0e28282e70b8a236c47785610c6e130c7a188610f22233c43e85330b360fec234849b1e9b10b445c88a09e87171431b84c313b6265c2038f1d119e22542ce859b02821254798cf310c923c9a798c74115c53c7620384c30a6a14cc06b846909363d326e1cf451b862b4c5648a6d19de141c17385c51e5e233c43086411e39370e7a785050b8a3cc44bd89bf14f233bc7ae8f431772227444f85350a6616742cd82f305ea109c2148421027a202c7ab88470ac2370c0704f43937e25ec2e2850511b623bc2b0863709863d0c4678bc1112a16742cd8141080612547aa87909ebb19043a08a729e8714cc2138a689e63171428282e7068629846778f430f222f047984f438c821d0452d4f318a0a3d0a0b2cf3102c92e5e44e8b970b8a14d42cd8533015a100c24b8427007a3d5a7adc2e7113d059677f81649e633cc47a2ca53068629aa798cf531dfe3d145658ad515921f8428385c51e62256a7a2cf531e8a3d3e52b834314dd3d162828f45132e276c5388aeb0b8a0b9c3f0895d12b625844698c5f10c622746df853319561584203859b0c6e125c23480d71e9d3d162828f4514f625ec4df87e10b8a25744ad88d318be22742998cab0ac215942cd8427085210840568f569e8b3d143f08f598686298a7a2c2e70a0a25744ad88d318be218c44e8b970ac217142cd84c91e693d063fa8eff1e82059654a8aa515362a6454b85c502ca36e65dc8db891cf204c42d4165952a2a642838f050b8a280c4e388db11de256c2b085650c6e18e43f087dd09860654156883510ba05942ce88e711a636e20b2c195016a05940a14f419ea63bfc7a28a7b14d629c44bd89bf13f629bc53685c50a0e3d045dc889d0a6616742cd84270852108409f81411eae158443289610fc21f741e3835b099a2c7c44f8645101d3d5e2648f37113e3d561798f269e6f19043228f369ea71ebc3d88ae09e8b3d147a8c34314a53d161738eff1e8a265c4ed8a1715d62b2c56b85c50a1a3d045dc889d113e14cc655859d0b36100406e80d7027e125c7a585611e923d3e2648f4d885a2284454880b0c9211527a5c86512c23b627a4c5610aca1324234863711da2ecc3f08ed3078e30227a3c851107d3d1677f8f2d0a0e0d0c53185c51e822ee47a1c533084e29427a0c95b1db13cfe17c82389e7b3b4c79dc89f12b53ce637287cc9e6b19143218641007a14cc655842701ae3cd279bc03d09923cd622a8f33801a22b2798cbb91e5f14cc2138aa89e5b0d0c52b4f2b8baa3ca621485329e4f11ec40988bc9e4b17f454b4f2394de17f45364f21957617f455c4f1f8c8217f478ec74115993c6e7858f1994be0d0c53b4f1795fa298c1a58a7a9e2b216458f4f138b8a24e44a08bb9113a227c6df85350b3a166c32186450c6e02bc2608b229e232c7c787c8bb08f53c3628685649e170d44784c34714953c1e783833f06962992783ca4b066e2932782c7af0f5a2a62781c7af1da93bfe77f8f018c02181c5644eff95aa17f45704efd84b61b7a77dc553081a160277cc5c915b93bde311862500313bd61348e5a9de713dc278883c9de303e42b44eef8b922b82776c71100e610dc3344eeb85760afc0f84ee984621a22773c2691d421b72772cea10db53b8e04a84df1dc31b8c145826a9dbf138c26f84189dbb011402085809db7290c63c8a2e9dab3b5476cc3bd0fc13b5e0da815a9dab319453e4e37806238da4f2c01313522792769c3c50fc13b4627c804908e93b3e31384e70c5a02440dc874f0cf21602762c4e70e9e18ae048862e8c4f18ac04986269d03023c045862e9c271da43b786da984f1eac3d38aa4960306e408b49f18372046a027c0a3009d27b64f48a4d067628ba4f4c34f067228ca4f2c51b086a123c2aa86db051616fc3828b0093b3007c0f784910dc525164ea894513b21ee24f0c553031615324d4c81d0bc6)) (q (ReplayFast.packedGroup 6 0x15940f084d1080e3f22137c26f07921f744ad888f12ba317c1c8c2e707160d141b18a2f03361e842c58a55061714142b2426f8fba257c6fb895b111e25e44fc82e7061609b41c88b490f9a3f5c13787030dfa31f2137c6e504de1d7437e8a5c9faf0ef41b0430b8fba25846df830b1e3f176478f4fd58a0a218a78fc1c70c710c2e3ee8597061625846df895b111e2574442897713ee0b9c1de838b06c60c44057814510ba20647e08a5086171f744ad888f12ba317c469897713ee0b9c186830b077a0d141988363145e1e842c58a550a0a32ac2b28fcd016a3c7a7e7c7af1eb13e6e00c801500853e06333866303ca3e027a9c6fb1ea53e6638386689edf012423b4f538d661992789c70315d5394637484f70eb5393e0fc865a850705941418f629a3b2bdc38f8af085070a0c7a8435b8fa21f3472785ba85070d5c14181f78bca1f3438181f6850717943e887cd052e0d5c03083aa83ef17943e887cd052e146c47a8e5103ee06240398b770b7e02fc76b41f7852e146c2f288f50aaa12e421d8073081e34720b2cf531ede059453d8a6b149625ec4df89fb14f229bc0fb8a77050629c41ad835d8f321ac4534435b94de18047cd42838b8a141c30086a70f3224e449b889d176616743f0813f078e0d6c78941f794d629bc2e2860103ee29c41ae89611b7e0a0c3cf435d94de18047cc42838d7e29a469f8a7483ef18044fd89bf12f63f3c76c82f505e61714283895d12b6257c4b088d3113a36fc299859d0b3618dc2108429084e0d7409e83590982202c4628caf09f607dc37582cb05053f3e30089bf12f63b64794c5c50a0e25744ad896111a6218c44e8dbf0a66190c322859d0b3618dc214814109823c9a2e6c5cd1e513eee43f896282cb05947dd8a631f9e0d2c57e4fd38e0619a27e7cfcf14c53f461a48a489f9f0d246b58a489f773dbc0b28f5306863eea7e6c5d90baa2cf2298c78b0a6219627e5c34914793f2658f80b5101d3f1e2c0857f08ba116431680910471242e27c890a9f8b170c69f4fc38a12142c4054fc18baa3e8a7dfcd3f14852d7e28385c516bd3ef669f8aa69f77294c52b85070b8a18047dc8a5f19b225744b088d317f236fc29987990c6e11b45284fb9868a35ac5174f6f82ca3dbc5258bcf06a229da28ac51510253dbe1a18f6e9f6f17bc5984fb58dee017c48b4fb387f6115a7b7c165068a28bc2c487a11edd3ec62c3879c9f5f286c4ef883c9f5b14642c48fab821615fa7d4c21504262c8a7d3c5890a993e962e38fa389e618da7d0c41b1f3f199c3318f81852a0822646cc8d09f93d86085832899131c0c6448e410f993d7e27c895f1bee242a691c5150a2604fc5914c898e321f3c14982890cd21b74370843509c232220b2cf531dfe05943258f811a462b1456f8a7913d6269c5698aff0b8a0b9c76c8f5d8a0a25744b088d318be3d844314d239a463c5c6918f5d1a463bfc7a98f5f1f253e7661c85329f1336fc31b4f5f8d163d7c53b8a6f1f12361a7afcf5f0d162b743cc8f9b926e2ecc7cc4f5f85ce1a2c3258f990a1a25744b088d318be2fe44318dbf0ac215943cc803d07d62b0c2e28f5e9f331f747c4c71d0e061b6c3e687cf16ee3e42691ceff1a462b5456385051f123e4a691ceff1ea6348c55c8ac90b8a3e4c35f86b5159e2b345548f978e3e3e566088d3e9a473bfc7a98d231f271c0c3e687cf0cc612dc7c8c18d0be53d2640a88529a471afc7a48a6b14de3e1c53a8a690a0a17146914f859b5234fa7a4c6b50d7e3d2455d8aab15b62b642828dd49e972e643ee4f498a1a0b9c35f87970c963d247a585610aca0fac7c24f8d81ba171429a4f858a1a00f42268aa71562171438f87dd12ba258446988631b7e3d7a7a4c50d0d6a1afc55f8f8515da286c4ef85c51a7e23c447788d318be227429a85330b3a166c06e80d7027e3d227c0c1651dfe3d4c78d8f8115be29e45698aff0a1a3e343ce858d1f1f0d145234f8d8d7e1ad457b8af11f17375455a4f819dfe3e0456a8ae10a1a28b44d68f890e0619943e687cf052639027c4c6bf0d6a2be45798ab7089a158462d88ed1a7e1c0c2e187cc9f033bfc7a98f8114de29b428683bd182e257462f85610f3e3e1e35a8a73089a29a27c2c6b5155d3e0677f8f81068629527c0cf531f023cb27c1c84b10b53e06173850d068625dc4dd83bd0716305c4ae895b18be218c44785610aca0d841b18345080e078409f81411eff2054429833102013df644f8f7b92b61f727bcc4e508c13dde35a86809eeb3c2c53b4f73859e3342726c51d086a10620b2c165117b29641a18a70858f0b1c3b041658c4e0d5c0b288bd1ed63db477f8f531e6229ec525897b137e27ec53b8a6f0d4e143472687991b0e24e449b889d113e316c5d982f305ea15842b287e109a206841e3835b107e168c20188129ee30f241e3883c9edf3c2c52f48bd9dfe22f47b6ca55068629b245ec8bd1e9d3d9e35c879e917b3d4c7b388bd1ed729e47b1c34314c122f61da850d1ec629ec525897b137e305c726895d12b6257c4b0896318be218c44e8dbf104a158417982f51ed6204c45e8f6d0b3618dc264849508f53db66fb86349ed7111453446358b861f443e683890dca1bf453a86a3059e18d41fb4f69902621e412c4f678a1a3d4c7b18a7b149629e472683bd182e257462f88630aca) (ReplayFast.packedGroup 6 0x358c0eb9016a0f710e433450799516290c56d8bf1159d40268048abaa0ef146428d8efe9c5b1ca42258e2d185941d6287856085970b2c377875ca0e71724838cda31afa18da837c5c91b453bce0508ef2a0db245437a4f2998b622ba626cf31068629846268a531e5217ec300860714ae29541a28a2f17e241ae1988a4c9e530e2c1de89bb12ee1ebc17387e112b6223c44e836104ae41ac52b85070b8a166c23c86e10e063ca452c506b8f5e0ef43f08345145e0b9c1c5895b111e0d841b1895d137625dc7bf8a550b160cc45268bf1021618740278fc7826a04dc0c181cc9eff317c17385050ac240141858863080e066c0f08f7e989b3cc41a18a6106ae31342fd86010c0e295c52a851b0bca161c5c585bb0aa206c4062902701d6056a626c34301ca3cc453083bd100229744bc87af06ae1f844ae896118be36fc1a28a2f0b1a41ac52b8331149a013c52884f9189a295428c8fad1f8e042c2c083df209141ae1a28a2f0b1a0b9c3d7838b077a256c44783630276146c2f285bf0aa21534198840f01ce293481e88e4a0d314142b0506789f21c7c3ad5065821a0ca2831c10b0b1604da830c6db20bf1f142dc4c4d8a1a159431e80f3189941762fd8c98a0b7358c82cd027193140fe81f85b8a0af1bec33150558686297a829c66920a32534370504fa0460d8a826c52905f61e52821c4f92085412e359870d0cc9411e2e59046a093138c316417189f234fc0b8863ca08f04f42ce5045913a168a821c6af1edd410681385bea07f06d42df503d85f21e5281dc63d093a18e281cc2350d1140de1178326a0671a04566502782fa02fc0764fb382fa15526e1c04908ea3ecc23b4cd9807a00dc6e189ca928b1c0c3e948559f9a2c7a328c38b06c50d761998a8c8487090c33a4359809611d2163c93f16d619d20b2c7af1db10396328816506ae309c53d835914d6292c1ae8cd912ba256c4af896310aa38d462f8d3b17a637dc81385db0bba251407241a79e8628c2094c3970f7609d41b040e594d627ec4df897b1e8628c43cf87a10d16161c5368a69009240bc8198b3d1066212c81a82c7163e03dc0e081a70252401407242c78d1640dc53a84f90e4e0b1a81bc68b0d7e1ae45388a73089a1cac612503587920f1c58f5033872e1eec37986ef14e21afc53a502f89da112423a4cd98ca205941ab8c2714f60d741ac8a6b1db225163038bcf14d90d76328894512ba2fe453b835d149525163288a7702ca0d5c6138a7b128a0d545254945946229dc1ac8a6b1db217ec3038a6d1f5a3c1a1acc9fb12f60d5c2eb902f14de18042838cd912ba256c4b08bd3113a36fc4a287bd0b3a166c140849907320d6402f88631182102423d84c10c6d336666c8a6ea05f292c1a78f0b149640bc818c33914c940be5188a770bae0ef4817902712b540be60b87e114da17ec5f844a9895213f2816c9fd002a006400b8910a05724e4813cbd317c119467ac865106ae05946138343204d40a65e98da29f8f1464085832d06520be417d8fc713893a362eb8e8ca04f295c1de90258b9218046d18ffb98d61f824d7c47b1182017c4d7800c8ca33fec3288a63158e0d2c1a48afd1e862922811c19b016a051280fc6410d2619627aac2a504b119467fd82e702ca0e541ab8c27077a0d0c52989f712ee407c3f0895d12b622145fc8bd3111e368c74c87bb06c60d842ed82751066212c43486511eaa297a328c34d0ca21e62810c01711c9194613a902101c60c440eb8650a043001c05783110ca319440ff501f8c0e295480f8bcf14bd407e783834d203228ba80ec01712554036546900d1489406e35a8fb09f47176c7d1427183ae09c412c500f8b12403a05bc5690ac202dc08050198bf6181c7d68a54a02f0344188501596361eea809c0ad0a221592808c4ed0c79403e0858329179a0cb417c82fb0a9a1034021500d8bf6181c7d68ad0a017161c2c68a3aa0132a0451c8bf11571401e561851b0aa1401628880b50ac9400e21a854ca00321740a24ffb9ff63d627ffc1970c713fee0b28357184e0ef47fd4ffd90ae32ba7fdc5d71b4625245d987e10c1618343ef839505ce22341b082a706c6253c44288d30b2e21145a8834313ee26ec41a8b1f10ba051406f83110a6a075c7f54f8781be0c425f8c5210b163eaa5a8c50b16a12f6630a8bf08c6b18546308c2c84df182c5ec416586ae05941378a7b13fa29e431a81f714d518d653c87af14963c2c53b83bd1f0e29c41a78a311ad629b42828c1714d225744af8963084e234c6fb88250c6a14ca7fcca750e3e29ca7c3c7af069e28c43cf8d6b14da181c2828c171f0e31827fbc7d10f9e1c645a44ff5884e11ca7f9cfeb1bd93fc63228643101d3fbe303830a84df09bc7b14fed8692291a7f5c5090a16203a7f4c41b0ccd3f3e0f5826a8507204c0cd885b028909be14181651f9e09ba6fec5c31bf909be1378f589fcf1c0c3324fe58a0a2b527f1c14506c53f8617c82fb124d09be1378f309fbf04ec2dd4fdd90762c7c6578fcd085214ea5eccbd90c6d09be1a1826e9fb723bc69f4d27940227d46938a109fb3109c32d4fd78e0626627e4c7030f993ee635f879e84df09bc3038fb914a90e4612f86dc84df26ec4bb89f705ce09bc1de838b0fc225744ad8c5f111e0d8c1b08345054e28bc1c887a10b16295428288630ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x3c17b8911130a1ebc1c583bd182e0d144ae895b111e0d847bf8362a1fb06fc31c50fb89be16fa87cc06900ce1fec3e890f705ee0eaa87bc0130022003c4c08331122143ae03380130022003c87590f111ed43d60d983daa1e71d243f950f186762602875c7fb0f4200bc016800f21d6162c4f8812f21df06bc0e650ed839a04ba875ccef0fea0b041ed81b7035a04ba874c6071e05439e379839f0f854396383870500e5438e2b38c2b985619ca870cc3d08e9437e22784511645157e3e787cd0cca06342af50dd83ee17943e887cd074e0ea425c8072a1b7141c7c6509d82a216fa75bc38105120e1a59acbff1241258e1e8837e920b109c28388a3a13a1952215c64505d2218a1f3c1f516690c5e1d186f30f750a8632282e9113d09e63d386e70c821a3438f89050fbe09e433789071a762f4c49187bb07ce1d7213cc71f0f4e24143ef82a1076a1f7434686410dce00f413c84cf12c6248c4908b451a762f4c5c88655175230743dc87bb07f60844250817704fa11a421588ab08a6156c18b442b894208440ea83b51146203c215850b062f218c1718317064e27fa234c03d08d1258e3d3871f120a1f742678279007a1f7c15081a50d1a19043738f870eb6206c45689630caa2d8c4a886310f71258e26783fb0c0e114a482c71f0d1a19043d386e712ba256c4af8b451a762f4c6fb8b910caa2ea460e89630f721eec7c3827d03aa12840bb883710d63b340fe42798e3e1a3432087a70dce09e43ee895d12be2d146fb8eb70ca909e622684430e3e1a342fd82791f0e283c4918601168a2fe450988310a42282c3cc8a230b0e15f213cc71f0d1a1e9c37389050eba09e45d488fb16c62ecc4a887df07ce1eea482c03d0e3e1a3432087a70dce248c490891f168a2f4c5d98b910caa2ea43dc87bb0fbe09f42128177054211a659e90d484f300f438f868d0c821e9c373875b0eba13d4234865511f62d8c5d989510fbe1ee43dd82a121aa05dc13c8b3c85431c7c34686e705520a8460e89050eb94366311874b0ff1435e0d88114a1ab133c0d28b1ea1a708b412850d1802e006402050cf8b02138c61a50cd89ca30d2865c41b0a99350621b8d40a193028404d8477140d431e3078acaa18b141c2ce50c3868a038a6e4c725089237220edc1db03fd43063558798a17f2f0c4a450bd8dce1d6a85dc83720d942e64a488950b3542de43f8954a16b14dc859cbc10f2142c62828a52a15f103421d50ad9fe22182855c41309ba1182854cd3b214f317c8504887910e14da852c44d154d428e06b8ff0a13b2d8c42f508b9bee1d6a7c3c0a1013e1d825edc71717b53dd6211846e967f00c40198fd2872700f401c856685c3017c464424185ce0e4c7c340e5a11629ec52582e11eea039412085fb0c02181c5378a6d069e28c45f8903084830ef41c787af14961f844ae895b168a34ec5e98be10f76170c2eb85c90dca29ac537851b14d20d3c518858d0a9a154420d80e701d62cfc84e909b14e61e8c35f824114e14286226909f8cde1e2c2b0509d93fa25f434586a914e2199421a8437122208140394b3f9462170c28d858d0aa203ac073854d13fa25f438e8b1912221b7436d825f167d426e35c87a28483190480f82410ce1039617087b5100a039284cc5dd07321ef281bc2f9206d425e21788a5106537ee4788e331f4632ba6a9c39719bf1bbc3dd411f98be234c185811f1955258e60e86e71aa62e42170d08b14f61ebc52580e506ae29e47ba880114ea0ef416789630bf618043038a6f14d21abc27c82e11bf61f7a170c801149629b4290871d20c21e54246848f069e28c45f8858b07ba15fc0638109122240b40f781ed05861b7414882e092c7292c16783bd0f5e27ec4df87e112ba256c4af896112c6317c4478df71b7e20941a78a310672299453486af09f2013c66887610dca1c7439387250dba095c66f81bf03860fc4831883f06c229b4428878f05ea04042b24cdf8c760fdc2e18cdea12b1bac3ae42138c92084c3384f75a1163dd2849c40f212312ac21d508f8b7642368138554a11708847ac5089889a11ba843c82d1065421627c844d0ac23ca6794846ea10318dc0cc863e9d373a6c840508389ee128c3ad50818cd219943b4907f963210e283ec5070a6541ae2229074a033071c0ba8638a02f03442aa4f318c822bca626c5890aa1222628d85e50aa120360f0825884431ebc1738c4d0f6a0e541a189f71376088452985d71b46253c4a488d3111a2ecc1de902506c60d843f08c1717ee1f7c0cf82a70bf6295458f885914ae148409d8a530b76170425685f902c62d440a24221868631343da8f310f5e03941ab83bd204a088452e83ad101a1f841a28a2f203241aa406ca570a3625e44fc83950f5e0b9c4ae895b110a2f4c44783451b461eec1b18361145e170c372813b04ae16342a8854d0f4603440758777062207cc14c8073095616fa110c7af204a295c28d89bb12ee27dc17390170fc2305c5fb87df0bf6183452a87270e3e161c6ed8b8b107e296c22e80f310e21e5406388e503a60be41108a4d063a20345e98888a02f295c28d897713ee0e54173895d12b622145e9888f1b463a643dd836306c204a42e185db0dca1b9c09d82571066206441b886910ba21ec36e8c990b7e138480b8145000e02bc0ff8310a02f064403f862f04b2) (ReplayFast.packedGroup 6 0xb40188ccd133a460c4bc822d1b4a09428c1c03313321a9c3cc51818a0a159a8bfc6470c92204a8bec5b922f7139c36d51798e8e187c3fc4199832e06643f0516d8e821a228aac3250b09440e15982dc9c6f08e415f9154967f1fe43b487f480672cfc01949a1857a08e2019c011001e004c8b789a5122224b44d089ad22da00cc0108e3722061a2c36186b511ca23ac8bac71f1cc126868b789a522ea26848bbc7ff1f713986167839d1cc145d6007801100261d448b789a512220d0c4bc86c31bdd45ce2d88490a2e309ac371516d8026004400787a722d933b66768566a2df0044007801321d945b659f892ca2d70bc4285889ea2d3107459b5167884e2634590497d889a13ea019c033006225f28b2c5cf22c71ea43de51618a0e173c29a515f89f21d828aec5d71b45456e2eb90fea2b31aec3415087a10e012a8abc86903fd455615b86dca2a7099c371515185820f8a8a7c26707a60e1a8a6c615089215828a5c6bd0f4545262108812a28f099c1c351458bfa33d28a1c60520213ce679c8654a2831b9c3e1513f9fd62c7a89ec2370d11337e057814287470e8c66f513b89ea20f267fccff0acd44e62f291378a36155289ac6010f5a1f842ce83b5226704ec1c051318bbe1ee27ffc6091ffd44be07f8564a25b218449b512b8686244274ac7af07923a5224ec49b093a33a20bbc17702e632aa894c9411b7e24fc6fb876107de18fa893c7250c161f72892c1f51fd5448e1b8826a9b9318546e45121871e1eea88fc5fd1a7d447627c863ea23738343dd5103806600c48815119925e0ef417b88e2a22f099c36e511585721b8a6ecc7af1bb119365e987b91772227c3268532a1ff1e9c65150f1925643b61a38910a1d706ec0da838280d700440078013122201ac7ebc34712553e5607981bf025d25f637d866880d701ac4be48679f86219c0fe49759c6a11da035c06b068a25d42c58067005e00b409c813502120732788c6430c8a202a6f7c069005a00c4128825505620b72692c34311c931263d3871f1cc12d764908bd316070e743e149f1868a23da4c6c78b0a6d26163218645166d26065b18e4e91eb1a043438745046d01ae4c8879300ce00cc017802d0026004400788f50b8626144968b0300d6154c4c689111a1a25d40d5c139026a025e0d581cc80d7264404b89ad001e00440098985125a2c0c47a85c313e226342828c49004234944ce89891a7e23c44698c5f0ac2110c5ae806b130226625aece3716ba2d844cc4d25802600440078021131a2c0c48d8cc58a0a3492624c98d160620043cf806b133226044c449f1812e26b44c8800f0022004c4c2892d160623d42e185e50b1a23844c488f70f5a14344f88c4911d6329446d8c5f113a23c44ae859b08f234fc3ee89a10e3a1bf436d4c498a1a1eb4581896f12d2004c008800f16ba1a2c35a86b90d7a266401088e509f234fc6e4804911e223bc4768e3518be22745d98f6f198a15942cd8c170fba109407b82ad1e212d7658180130022003c3cf868110021c747ca802093e3003c009801111ee118404a84dd09ca43c417b8ee0930314140098011001e345c213899d0a661ae45dc8fdb004101ae009806b0062192c7eb907a92e3109c0fc8908812f264404b82f7130223d4007801100262614496897113e224443fd8b030f422d742c6833511ed2d7617b89810022003c00989110b86019c017802d00d626342f98b5d0c4243b44ba4097801e00440098985125a1fec04b87f30e82003c0088013130a24b43fd80970fe61c744c888f512e22c0c3c9806700d623ac8758621037223842f9850d1bde163447b90f11312329446f8b6b089a1e7c196868b189143ae4c88013001e004447a8985125a25c43fd80970fe6139c87f4097932223d400780110026261449689710376445404b83d721d544563f780111dc5442e18f868892e333bc3a0910b19de2c0c2e180130022003c475897111c214344c48ca518be23c469f87311341442e3fd87f519de0b041ea8747012d2c0e3c980130022003c2fd86070bfa26b447087fb19de1fd4160897107aa0de4885809692e333bc3fd87f505821e4c4b8806900ce01ac87583d9012e2c0c885c4e10b81261647a85c313221e4c0338013002201ac00787b50bf237bc2c6898911ee26144cc910b0bf6181c4d680130022003c634802112221b9c889c4f90392443e1ce863f1afa1f0a885c8f50b86019c03587b50f2617e46f78013001e00442c688f72222443c3d5910b11c544464a98dbf1a11443e0098011001e44366518910a2170bdc488833513013dfe69f88f111de317c5e985610f0e1ee24c2c0330026004400780310cce19a435a86c30d161afc3cd86e511d62394010844d009213e423a8c511c6a23cc4918d3f0eb617ec303871d0fe226b247ac9910f26004c008800f11ea26342828f7f125a261487b51078dce00824c2c2f7130a00440078013131a175c5f0894f12a2234c6fb8533220e2664213891aa20f00cc0188667220e1afc4d051098852108459b51078066004c008806b001e00c483d86670dca1a2c361898919a2441616788e4a2071b943738669133144064308948a1ff1d2404b4b5d8a0a2d727bfc0130022003c4888f7f0662260287cc793039a06a487785ba9eff264487c89ad0c0e1e4c47a898d05c625a400980110046)) (q (ReplayFast.packedGroup 6 0x10cc36d84e50831468635b91a0a1232c64848519d97a62ee43c385d70a662d4406f919d0f85268619589a1065146ee13486e0a3730bf417f892ea36f1ee43de86ed073232ba84fcb9518b6427a8dac64f0de946ce43e8960a35f14648d751b18a5218740aa85baa35f161c2a651ad8a52149c49751ab8976063403945158a2614527f8c89d0f5a166c86287e1099a06740578167055a20d441f8b1f10ba204c7f8814305e6227a8d4c3a70f9d469e3e887cd07522fea8d2c6bb198f08ac34144ed8de2331a0b7cfa30c6e18e4276816f1079468e5008017002a006449751a18d761c6a8cfc02b0052196a4b9c97313e620da8cec27f07ce128c85d50fb8a3643ec64c519781be3c7c61c8caaa32b0324580519393ea005c00c801511ed461e27b85d521ed45ce3c98327065606dc08b5105818603ba818d0311495439610886c314321af450e8a090d8a288434590e502461e6c362806300ca1b0c38d87d10d7a021c0448cef0fe6327c11d801f03da07ac37191730f29327e0318061193d439637286410e3a19c469d892319a54376166883ca0eb0fec83a50d1810e021404485030a3615842fe8a14a01f1d04340400f801e43727fbc00f21a12f6e0078bda9f6f003c8724e97801e3a5a2afc00f0abd0d6e007835a9f37003c7fb4ef5801e403a776c00f1f353b9e0078eec9913003c6444ee5801e3b9a76ec00f1de90236007808c9d03003c7404ea1801e3b924d4c00f1351022e007808a8083003c02049c5801e2712047c00f011d010e00780429cb7003c76e4045801e01124e0c00f138139060078e408e23003c3884e19801e396a64bc00f1d412ff60078c9697f7003c5fe4b49801e2d225c4c00f17112d360078b4c80e7003c0394b43801e2d0a598c00f16612d1e0078b46903b1e4c2df881d0b811f8e0c6818107051c4e0078043008a1c4c34388eb230e44144748fb7123638643e887e3125644642c688010ff624cc47b8021124e113427c81c90c0e250c5fd863c8fc7003c7db8e190fa21f8c8828043008a1c4c34388eb11d2246c34886e5011a00fc666893917fe2e440f9919300da244467d88e5049e1dcc16e5193801e1f8c4668b309c33003c3c98fb70fc644146838555119a3862389d187220a3edc3f187930e2616343cd8d07232a1f4270cc18916611c4e7db8e190fa244143f186e5119a1c4c8c951958aaa06240764d07897210ea389c7930e26341c21d8554a327003c48d892b0d16010c02280210d8e13e434487990e3a422c49f4e19801e24ac34591050fc61b9402180450ede1e64010893f1bee246c36384f91c321a228c3c7e30f263edc2a684b90876441638187e29faf1eb430787dc9f6f003c3f188cd1f6d1f8e0078793008201147eb80210fc6170c882892b230e1e644a08dbf232a24cc2c285fb23254656882892b1fae00848c387e30f3225046df85e511c2170c2fe91939a7e246a882d119220a24ca88cc00f0f264652882c91b001e1f8c2f288e10bfa14342e18fd70042010c02284f91a7e23c44798c5f1bee329447586870d121a2c35e871d220a1d823f1c00f1fae00843c98041008a1f348c988e121e21fec493919722de44643d685850c021f8c499895d12c2143462f8dbf1236158400780430082011401f844d09f223ac31e8687037e07243cd813711ed466e2558490a2470a248915199851e0b728c3c00f008601143458695230d464e007808b0fa6464c3e68fd7232e1fec8785197801e1e4c045808f100e18bc8cac5871db93f5e7eb87cd100243c28c9c7930b762dd40bf815aa2330efc88c4fd79fae003c04785ed0bca12444668e4123230a243704fd7801e24444668c9710023f5a8c7cbf916154636143826aa2df003c8b751878d0e23aa8c1c34f11ed45be38e871f138223aa895c33d125d440e30b83c30fc943de303863687cf10a421083e69043208429b4f3982260ca23d2c6c50f4937be3a29116935b1ff43f949a58362045a4cec44d133314344c8c5fd0ac1262630e857e92f3118c2c2496f81e60cba4b4c5c3194506ae089832e80d71854616406984f20082019c50d0065019e07988228067183c2b240318b863ce2017c7ff005b1cc46d54023878620f2009c7ad0c1e1f82008c50d0bfa1592007c0130022003c011893121e2004c008800f122227c4033802f005a16340d540238046253c5fc899d134a01a401880130022003c4b78979230623ac019898880d30044007801313e22442011c0130022003c48889f10046236c8b789a500d200c6008800f0026244487b8067005e00b41a189791bde00c2034c011001e004c48890f700d60ca4079810b13220d0c4bc9183230e23aa018c069005a00c412582510d8a440a019c03313321a4432090f700d60ca419380f3021608444c88505089a438a011d16f134a25a44d68011001e004c488834312f2008c895518b884e46262eb8ce89bdf0c9409781ad039925a6008800f00262444692916f134a008c4b48deea30f14140098011001e159c226891aa2571e7c3ff8dee92df00440078013225525a60098011001e1e7c488880122b624b2011c0331332004c0078011230623ac3208bb917fe25bc4b480230d161b140108989084e2e4c32a827f0dd224440fa830d0a7632fc29b51858bb232ba8c1d0f7005a00c4869c6bd21a52676019899921ee) (ReplayFast.packedGroup 6 0x48dc13483870b6e1b845c186fd0e9e3b241199251841e07c2923ca111a4e0724923524f942a493630087dc9373370417b879505ee146c28f851d19ee23344dc8386a47f021c04280890f5a1e5482cc51b1429383e7078a1d247e284430390590fc948fe91f8a251b820c4c2ac92491a4d492e2eb8ca2a4930d144fe5247810e021404485210a32285450686010b8a18e2922c087010a02243d787ad140a48f450a523f9b82021c0428089247d383e6e08087010a022470789f91d92289491fc799126e2ecc91f524398da3b2a920c2f701ca281291fc7df0fca37643d68607140a2854508923d85ee387291dc6eb195d22d638f8a21100222d291cc6fd0fa548de2948527119948d612a825303ca0832919c08500c248cc00d826902b548ce0438063119a05641354c738c0231ca918c41308c548be05480a70f021df437e8802a45b14943ca522b9002311a914cc5f12ba312a913cfcd10554896476863ca44703043ca4e218a7e10d47105221a152257290fc2ab163d4876286860f1949486e04480650a36147c28e8491170623324e6c4351399486613592178e9e1b7290ac7e103421592909c5051bd948461d0920f8bc21ef2906c5df084614ca905c0a50146018409c8137017a03c2904ce011431481e4d8809912da481616490dca4071bbc166875c9e7f0ca479f832ca4030f445f54ced889a33b28ffc6fb143147f6068812e9a8f02a405387371a8d1936326842ca3f71ae463b51f987c607ac1c351f78a4e1e528fac0f70c2e15925eccc5b17662f625b2c52916c947ce4d8809907820f0c58f51f18df630ba8f7c95d12b6234c5e983550a652f9e20d8be6a3db30a48b051eb8a4216ec2dc848f1c521e528f4c7a70fb938a60658e2923cf0bf446651218f564482262c4c509a61d6a8f2c48f0b71478e3938b1ea3c31adc58851df8d6a1e7a8eec4110f29476e1a3902ca3b3306c4fc51d79f9e1b728eac3f519a12dbe352842716dd474e13f8fb48383070431c47578eae0fda5b7c79916de19628e8c32b140114f62f2853ca39f05641c251cd814a028c09781031a55472e3738a20a38f039c2c942e185c213ea46ec6e711ba19528e2cd3b0cdd470e5b5895f19a947062fd90ad8a0a378282cc95d18be34ec8508a08a0071f345144fc5868a40b279dc69719a538ee0ac85be966b13e4213875b166a19526eecc5b194936862eb8b1696d302a40538da0962f109c65086550f0e23765b189510f7123662868f3b002520be73e8236868303245b4412191ba28741a080f311b2048435b89f9014a028c58b455d98b62ecc8a6872506331e1c3ee412191b21a2c1a08a0911ba286441786070f3224e449b8bff17722ecc0908a0d1c7631941a083190aba237450e88d90d1628643cc8937176620bc303893917fe28245dc8c5b0242283471d87e10fba0ab40d08087010a02248168fc50e4a288435d8ddc9f8b26c404c883f10a20d3405b431991ba287446c868b14321e6449b8bb3105e181c49c8bff14120d045dc8c5b0242283471d87e10fba0ab438e81a1136202640438085011245342b08b1f08860c645008689205a08b46ee4319936225b407e83192159048607980a501461414213853701a204c409089f491b3237450e834101e6236271dca19010e021404480650f0a1eb43d387af142a28a4502851b0a9a106c21d8655081e1b942df86e106ea1f4a6efcb1f073e2cf26e3c51d200532d62308680985f106c3314c0784221a1a46cc0a50146371a358c139026e02f408d435588362f9c3dc434186aa237450e8607180e15a42218341196a23621a0ca0911ba28742ac80a7014a028c04287990d620d046ef89f904a627d400e822d023604da603ca0911ba287443289410f321a943558a19185e28821aaca0911ba28743458e3b0d6628841aa9059141a301c2a686070a063f12865c70314514166345850520b10d561aa868b20b3181c7e2c9570ac9301e2e18607180d0d5630388dd143a1a2c3cc89411b7e38ec2828a0d086a140c32e86b314421adc50488d90e3a1b741aa8fc50aa10d564fc905906aa27d282cc7d701ce03944668269140938ee34588dd00ca286441786070f32236449c89370e3a2ffc62d85650616140c3c58a0d0a9a106c21d8d4f16312c5e1aa8b169bbf029c05280a3010e0214044834113ea04dc09c80bd02362334119902d04a637761a589f89b8f04dc1a089f491bb37743038ddf127e24dc5b588dd1412316c5d989b10152029c04c896d089a32942b4909f0f0e1e2c288850f0e3a1c7c39487e10ce628840d086fb1f52371c3be48dd943238ec2e188dd238228a271dc60714320294051905913ea38ec666893718b638bc2b450599432333449b8c5b0fae156404280890c5e471c8e191c5219641628e4cc991429416608e8ccd12722ffc3478641010e021404486592392416450a51c9999a24dc62d8bb312721a3c32089b1013225b43d6850d002600cc6c3889f0ac20ab407b80f503b2437a8e3ca0d0a0a34528e2ca190aa2470e666893718b62ecc34789b10132021c042896d0112140c28f851b0a3a43442b288cd142a03dc07a81d30026361c15690dea383181c3d389b1013225b46668939126e25045fc8bd3176636fc7198c3719aa01ac60b86f30de21cac7ff883c849f089c12751bf810621cc10f51bd8e0a))) (q (q (ReplayFast.packedGroup 6 0x286435b8089049e1184807424f9c22093c46685410ab2207c5c08b1514492e069118d62962b38442358b15045a34aa58ac0b714321adc73f424f816e286435b80a70146080c1274541816e286435b80890a3e14644668461162911ae7088089145a15042818d470a3a147c28c846b119a11845c08a248a8328b470880b714321adc043808501121e548168e29003a007c2a08ce5060133ee1a689f48a8302dc50c8a2d0f2a022404380851c2240b435b82f7140215048088cfb1a5915060448087010a1502808c7a71a6734cc4a45003810e021404485fb0c0e180440f91c89c532e947148a012006281417f91e6a0071e9c043808501123a3c1e28949204a2ecc50a8c170fc2207c82e4e8f872a1eea6dac0b7143202240918db50aaa10d44668e2f88c22e026dac0611b6a16340764db5816e48226d0c58d0f4511ae508860714121e9c3dc894f12a6317c5fc8dbf0f3211ac2b04d6d85fe1e5267dc60717a2284258ec087010a022428d8b1d0f52285258ecd47163930ee28d8d4896d307b411b48fd83da1e522a0cecd205902de0438085011240b46da8cfb12a237dc4a78b451a5e23f405b8a2d0a821fec51487ff144230ec325806300ca1c6c5b48123014e028c04387a30d161af45048a1d09f219045c886550eb607cc20d871d0496153490d91d699f7022404380851a5e40b405b8a2d0a821fec5148b691d1e38bc5814cc98c82368247ec0b7145a34bc2a087fb14521ffc5108c3b1ad915065b48d2f249227d405b8a2d010e02140448541145240b48018cc911fa1b1450e89f9141233ec4818bc1202216342c58a0d23162842808c7a11a5d400e2a08a291a5e288461d87a09adb492490589f498772da4697924913ea16342c58a0d142228242eb85050d42109c71285330f0a30ea2a0c0b7145a35b46978e8f0f2a400c2a087a0a007400c05b8a2d1a5e048c3258e8f0f2a1f4492489f5014a028c04287a10f3e04bc2c580c90d96046c64f8d00a00702dc5168d2f02461f3474787950fa249244fa80a5014602143d0879f025e162c87280c90236327c1934b699a5e048c372901116d2400a808cd2f016e28b43fd87ff239628a27eec4131dc13a3e0448087010a40b471f864b014e028c03182f905f6083474783230496384276cc7ab16553a3e697924913ea02940518061026e04bc2c680f099e703cc00845418a8233ca742c2690db939d61c4911a9c5f351c3ca4baf8a422eba68ccbb917fe34626e0c225064d364e02580d71d09356e19a8a0096d302dc51686e716d228826a3c087010a02242eb85c920b2283247ec0b711fa28b2698c5250a46233268dc5d70dce346674785329a2b109c2eb88dc999f1fec3cf4cc98ffe351a5a9c64503aa195a4dcc01f08c125f65a9821e92031cac76582a91b0d22de69d8d92916b007407648519a7a1f92090cd8f0fbd02de05480a71b8222dc38e80b70242284466488511d92287438f8641116a288451486c50efa333c37281f30cae1e8c5b1858712a22834464c5d7186d21464fc8dc1062602dc09086a7869e349a090c12113ea346450480b7116e1c746e080a9014e028c7648a1d0e3e1904348844d14421b14667877d04a607cc37282111202195a090cdc1016e048450e8ec91c21048605b8607116e1c7c45a8a211452048450685d71a3504860438085011216343d1902d0d8a36d205bca251372284409080b7023a164a05bc9b91422181c51286a7143a1a3c3cc89411b7e370418988b70e521cac38f893718b6356c698863d176602dc1e18c170f0e345205bc9b1013220fc40d8851119225f405b4d31936202646984d5b8d1e1e644a08dbf126e316c4d88099207634c60e481c3107e214471780b699fb021c04280890bf6180450a8e750b7526e651289b919f933e6252849f0c7d26e65128d311b82042c51286a7143a1a3c3cc89411b7e24e45ff88b70e561ca4320809912da16245048a0d16de2c847ee827f0fb647cc78f8fc116791a9e51289b9142234c44dc8a11144a370445b871d0d4e282467c89f5021616245068ed91fba0ed41de8d5a9fbb109c3cc8937176624e45dc8bff136202644b6901122ce14ec29b85d90f0e1e2c3f08bf71726183413f8fdca023029405191fc9db3289445b871d0fae1c9c510922f0d7637aa707c60b202126e65128dc1116e1c743538799128236fc49b8c5b0c96181c09089b914421c943938a091442156418989b1013213e42c9863d023a070c41f8851016e110c3408689045a1b424dcca25024215646e088b70e3a1f5c91786bb2482163c3038dc1116e1c743538799126e2ecc91f8ed9140a486c3ca46a78d161a9c8ec48b79b8226e434588b7144a1a9c347869f13f22874510872f183522de6e089b9116e3b244fc86a9141122de45b89b899931a2c05380a319922894353868f13f2323c50e4cc994121a443548a1d1d9227e24dccdc11c1e0ed41de8a0505ee26e45128799127e2dac49b8bb31992352273ac48f2465361e32086709993021c0428089248a021c04280890c0e39d43ee8d8701e61e1450a832f246e08447298cc89373383c1de8a051b820bdc1da83130c9626e45068795249e25744b08c5f1b7e491c72b8feea49f0bdc3ca8087010a0224929924594224914290924ea4a70bdc3eb8087010a018c044860719aa1f7451487ad142a) (ReplayFast.packedGroup 6 0x3fbc56940858f0a1f72032c96f0acd018650489fd00ca28946d98085145201844d88c9f0ffe28b43d380a7015202dc50c86bf0efa1c741a287a313ea349c2c68cd5141a175c28291ee80cb021403089b10152029c3cb80650d16021c401878280cb01844d880b7143202a405380a50112048c508808514521e6449b8bb300ca028c031879700c226c405480a7145a200c3d3877f0e3a1f7c6ec8d7082470214514879700c226c405480a7024628b4401877f0f061c743458c6d19a9048e05b8a1900c2029c4d880a9011202966ff877c81131cc4030408780c226c405480a70d161a6c640877c810b02dc50c80611bca34ba031c4110a3210e2030c0b71432028c0428435076221540318061010e14f43e987cd100e022435a8665014a1e540f483ab05fe2332052c5190149022604283b1145a288427c80a30836287434b871f011214640cc8a10811328841d88a2d143a1c7c34b8089014630d405b8a1910aa021c042853d0f9a201c3e9843509f2106c0cc8a110b0e048c6b141998c0e1134237909f115d048e03180610b021e5405e91e70755026617e8794810f28a41d88805016e28640518085086a2154043808900ca066424889471a6a1d3c04c8123144a14fc5d04199944228a412786ef0dda0ec440280b71432028c0428435145a215427c851b02461c7438f86dd143a48cc8018243144a43045fc8198848702dc50c80890d6a3ddc7d8846082470ec45168085144228a4402885509f2026451281230f4e1f744b08dbf0c7a07247a189f48247048c05b8a19145a181c121901b14210266510824f0dde1bb41d88a2d09f2028c20d809912da1aac8609243127e2fe41e0912918a206642ee846908dd021604280870112028c20d8a2109f20ec45168a0d10aa019421c840f140a2854208801f00c61b84135879506fa2072502c6010a0e17147ce863687632154051841b010e0214031808900ca340c512812319da28a41d88a0d0872175c00f8411081e1e54370826b06fa16fc8168a15073a141c7119164876321546818a2519da02dc50c8a2109f2028c03180610112019421a8ba50a36147c24888cd23760ec45024ba5816e286405184350112021c0428795174a38fc816444b88962c7a502c01f010e021404480650a32146c2a18a11142a12443e985fd237628a48169073140933de651902c99db048c3fd87cc993f02dc50c80a9014e378a4fcc5190f291a9e30085c90c6d197e5dc8ce88487021c0448a2d0e9e1b7467e86da814b022428f851d08c223340f286868147028c05b8a1910aa198a051cd03144a1a9c50880b71432327c34580b714321b0c4fc86b5143a1134031865f1a42253410481e51b62028c5ca8c5b0ace03cc36e871d0cea085c8e840a3816e286435a8a1d089a1a2c35f8a210d8627e40448087010a34846d8865f00c6082400d894d09f202940518061115e11d402489f50486243443285610ace17f40798a150f2a146c078812e8487113427c88af08ea247c36e871d04861d82672d09f1c3d327e3348855816e215450c4c5785ee0f441934b158ad22e6460b46a7816e28643538a210d7e1b046f58a249403042c19549b1816e47fa42ac6e5049e432a40fc72310a91a9e40f8a25016e286436189f9067227e42ac86a6903f1a2c62b879709f21d442ac881f162a1b944d88a2d100e1f3451486ed0dde33924d8cb150dca156440f80b71432021c042806300c202244d887d30cd233b43c985211a6233dc0f3902d07560cdc1c38c9f140133b6043808500c60184044902d07560cdc6b749b189f22c5449188f10f2e1d442ac881f1452202437689b11a7e18f42eb8d47039228347d389f49363156440f868b010e021404485fb0fe21c743b089b10b9217fc301863f038e481a672c559103e021c0428089033217ec30089b1a3d628520ccc95d0f4e449c47889b1013225b4719863d0fba2cf40cc91e2962b248c27c868b049e1d6c51480b714321c742ac881f00c6018438186dd128a19a40f383ab06e22c52660c94d0db92c768f78cd4962b34c43ca446b8f4e312a127c24f141a175c05280a3010e0214044902d1a5e0d0c1988b03068a27e4500894f13ea349c76488d318be14146558a1d14120344676424f816e2864043808500c20224708846b144a048c58a824f0f521eac50a8a050a361e5417e82ff119a03b421a8554849f02dc50c846b144a048c58e8e111ac628441278a1d1412113466085550aa22c544fa8089010e02148168e211ab533060448087010a40b46a390d11703381c46d4b1d88d628947088b1500c203b428f9222962b02dc50c89678d863682235c087010a0224816846b19f515063058c2c88d702dc50c85411c2211ac10188cd01ce4732235c089010e021481685411c22029c051846b01ce233412582251a5111ae0448087010a40b41278a1d1c2202dc50c80a7014a028c09c82550b121a2c3608a1114122c743cc8a21089a24e449f84f917a63144237846b1981150605b8a1900c2007421a851d0a82156440f854d0aaa16240764541816e2864508824f143a021c04280891412119c34d8e4d0f3211e449c889d12ce28543d485c90a1a17f42cd446b8b862c0a127ce11016e2864127801d086a14742358a250112021c04280b7143240b435b8ce51a5111ae09191af1b69093e2358e11016e)) (q (ReplayFast.packedGroup 6 0x1d0c6a952a78f021de414882da90d321a4419467f8c4a044c1ec80911ca619fc94785850a4a022a952c48f23b14a8e22e845f002a0112950c019002a005c499529f8b9235fa94ec623252d4a6e40487f49fbf2f841b185c31fbd4a661298251051a0b7294bc7470ff14a565e98e78a52708d41eb8326a5231d2c3a68d52a51f3bdc2918584a51b0f443fc528b8e6a0b5c3be4c11982218ea7bac50519e1127624e8f7499ff141467f87989b8b08b419543e58f4e175c6e287bd0c0e0f941f88d91182d37162eb87a70c0e25244a98bb31b7e3712944c3ed0c714a1e2e785a0a50b1ddc3b78298a507358c8d78189097201ca93fd27f0b754a0628d8c9924ff16e40a8927d890e01ca93dc5270a5223aa93cc5871bb52e361d38b8ca4ef0d4c19e8a32a2e745cc11280429f3b17142138f9d1cfd49d61eb912886cb0da41b282f305ea0e641cb8b36a4e71c1435a8f770d0646f40f586e2a4e312ac370526f8d063de4343526d9a7e2aa2935c265002d49a63a687f2a4cf08cc11286ce8a8719a421b854324cb1f4c931c3a924c30e9c039525f8fa21f341d48bdaa4bb0efc541525b97061b745a38297095e1c6a92cc26903e1495e1a38a6c923b1f7c5fb891ca4ab057403981b3074e09741bf525396621f4a927c37b239149263998735002946ae36d86e105761ccc8104bad8b2e27545d6406180c246aa8d3c061234d003e030800e9fef01847fb4bdb80c22f6a7dbc0611f6d3a5e0308e968abf01842af435b80c20d6a7cdc0611f3507de03081f69dcf01847734c8980c23222772c0611dc93b760308edc9d430184750401780c2005a00ac0610029006603080189def018477b4e4180c23902388c0610e21390e0308e429c33018470c4c9780c2325a5fec06117f92fee0308bfa969301845a44b8580c22e125c4c06117110136030804c96fb01845be407380c201ca5a1c06116852cc60308b30968f01845a3524780c2022400a8019002e011434252458c821a3c32a52438dfa1b7a920c2c9054e1d7a91fc0610bce178c039501d80c2006480e4d4580c2187c3108d44a46f018491b86250c46005291bc0610c4a188c00b8ef7125548ce1df8af8a463018459886dc86df01841d483a706de01cc5a484870b7940860308019204133f6030832b0d0e33f4341522f9cba1d6a911c4e1243714842e08baf0b72482e0c08de4a41302f408a4ea383763a8a903cf290acd214638f8851183947fe2f185bea3fb0efc3f251f3a3d614a4293892d0f4e249a8f5d1e715fe1ea457051e78f4e1eb456f51e395ee1e9c57c51d98dc21b6c15d826aa12b0b3484a51d7867628d28e8c061002e005400c88e2a39b331455551cb80c21cc475051c9857209aa18ccb6b12be2434432871f0c0e0c6465251bd89ba104c24851a58d7a1a0a8cec111065d46361018eeaa3170bfc17e8910a2cf007408b51298e9a1fe26f2c1b11bc9448e1bd86e0a237190459050f38c1a2c7a872c2c105721b7286fc1bb2131435e3598682a1ab173c61b50d18d4a109c23750cb81ce04140995099836616ea82ec3d907ae40b282cc4f5084a11ba823c0e9019d40ee39e87f0a04b08446c3501b89be1b6a808c10f0115403e4a788d319d1400e0db80ce85c3175c3038d170a0a1e9c4ae895b12c2234c62f8bd31b7e33a46558561186e1ef487b842902e6114437982e089ab13542544fcf878a0bb418e4faf8a0a38926c5c7a71b153ea60728a669a671e9c6998c369e6f09e453a4f358c4240b278ec5050a0e29b430d8a6e9e0734644774efb9bb23bd663591209ddb0a4c1bf4ee3a2423b4e63581649d932ecc44a87e10fba166c15684cd12393a6e24784609d1f299c1768a649cff17f431b4e558c82175c3738e3f8a0a38ce88087b89c53293c1998a7c9c432a6c0fc8a4e9c3f0cc41a18a4c9c2306dc1ed4e078b8216e40c0815a9bff01b42fc4deb953e1b9c54d4de78f721eac5818a669bcb03140ad4de394ca36d619d8a309b672abc6d8c6a11ae3109c6f34d6f8d221a345584d5b94ea29ac539883114d1354e03080151fed351e3208e2a9a8330345394d35929e38d42374b398a1207d459c4d3189ca1b6a697c3af0b8216e40c084b70bf134b60e48c71194d34ae11483269a5306241d94d2787ae43ca5f2c62317c93486282868d089a109c27c8f29194934560308017003200544964d038566094a67ec1b716f933ee15f808899db0d145194cc9868a28ea044c0610111327e74687b899030d0c52d4c0d868a2902516c30f14592e963c58f1c966b141479a4a298d2228a258bc6911991277617d89dc8beb01840be80728be317c403785f4945b009c8ce4a298c822c5a512c6a1166928863508d1487cf00a41f34a1d807a437a094c7ab0251286637d8e9a94231eac81242218fae0882506c03b1f5111fe23f91bc9413147477d4a0593363eba4fec3571e0527d63d590988e1f1c3c6a049b18f56354a4d2c5191de925be3d890468813102479b496d89ce3b8a4b1c7ab1d1d251e39d91a4919b00f486a48558f5e3b4a40ec7af1ca9203617b89628a7b09d44064469856e3f3a1d8c4dd2461093e0f7912283cf079c8c64243818a435a091c061002e005400c88ea816f03144d240a980c2005400c80171381029e52f822d15dd029607380ce814701846064089802e3bb2043cac515fe) (q (ReplayFast.packedGroup 6 0xbec04752ad8f3224e45e987bd24e30d4c5234b5596aa1702891c799158633a45684b55830212c60d9815a84e70ed434592ad04e6448c8728d51096210d428d935b256649c49cd808f125a249c3d393190d7e1ad43a78b54a567146c93887ef16ab2d5436e52718a3632641bc87949aa325141d383a906da49c403944b1896206ec89190e5269e4ab41da868b271a1b6c27392b3003234543d38d5126314d3e13984b10fde1b6c36e85b116a912c613991230cc24794258848720f5448e9a782730a36424c89185bea75f0cc453853a595160cc453a53a3a6de29da9a7c273255a0ebc9a78e3b09624e8c36d84e7003210f29d1c2c116320232258d1230b7909ce956841b274643949d7843526b609cc9d293a3275e10d4956935b21ca106c139896d002a24b425883e0a633005498c44b1a75e4d6c9d190e5255a106c21a827312da47443d580151236011401a88cb112e028c2fd851b076a1a2c3f687ef0c3645b436e89330f2a12c4091825704d61134171826d050a1dfc01084f908de22c44578c51111e316c84f88f306d215a439087231f4605c40cd883c84e7146c872868b19324eb409d815b11c6058c036817f23921f4c36e892d04e60f826a8c6bf1aa109ce3d5871d275a246c0208043008a00d446588970b7212341da8baf22da1cc4499812300421e5422682e309f211bc45888af1c6a223c5ca909f12460da41b186750c0a18243ad82a304e620ec3768caea75f439495693af037625b400c93a0a74b4e943e6537b8a424dea9ccc015203a0064498861b273224ca9d7d2ad23ca4e829d6c5291d7a00529d5c1b3011614a42dd53a1a71a4e8421c53a9a71a16e29d2c7ed07c14e8e9d292ad27464d6c1f092ad27464e9c3f79091a1221b6a9d3c51b212616e29d2c2c121224e7a9d1c3af269e4e7c9d1936912da16e29d1c3af003210fc9d0c07123b14e7e16086daa633249c2fd931912554e764959319124d4e6e00a84df1c7714a471d53998a0a4c7a9cbd37d15f94e5617392daa72716142be858b04854e467838f18a71f1404274538d8956103c21c538b953a1c7c54f5389954229dc1738362a70f2a5c1108a6ca70b3e3c53c465185ce19429c1cc6d26a54e0604a83daa6ff200c3bf86c69c433884533537d95220cdc53d537b8c32006400a8e5aa6f329641a78a3ea6ef1034230537589621dfc3cd8802896312c427e513d8d7a44f29b9c01500414dc61a3936f86622a329b6c33d15014dae30f85b926d3149c294808ea6cf05fc6f25347817e4d1a9b2c95122414d8e293852901194d8658d9120a6bf2d1432a5317873a29c2956d2ad262e4d6c8728016a6bb2a2c19a8a428ae715cc230535b837606cc64c534d900a1e8298bd2ad003e4d3498b866126b6005c0ab81bb0b7a121c21c535b85fa0af49acc26303e14d5e1e983d5002d4c5e98b934da55a4d329aacc270f5e2a8a9a9c7e10fbe4c9438f9328a6a3223c621534d803e10f421c866100de12ac9a6934f837606cc2de534d8036005c051815b057216fc3c981f0a63b0f641eb8016a55b4c7428d848d0db64ab42dc534b81ca2a8a9a4c0e5154a2a6c54e8279153d4d1e0be815aa2f7137c8bd4ccb95aa2bcc6658ab6a68b0b9c62148fd91fa1a2298ec48d263920864108798a68704d409b818301e14d0653a933f868a290a99dcac10a0a2b3a98ed31d0126025499d83e0a67b2a5c2828a94a6774c74049801f00364cdc0ad806f08714ce62eb8abca66f187c2de53358bae14ca999cafd15fe4c7c56343e595e22afc1f28acca6632984997ca8f066629e2996caff0c0e2b4a995c60715954ca63038acca64f298c53d833315214c9657c8607159d4c8e576844d15614c8656a9189158d4c7e2eb8deca63b12348dd531b8c0e2b4298ccc6d0fc14c5e1d791baa62b24e43cc8a8d066a2912989c3a900e54c4619b832b23454c3e37287b8a61b4ac48d18123002a345480e88e9112e232c01a87a70d1e1e6449c893f126e2f4c5b58bb30f721ef45fb83cb12021bc4140883c80d301a4474530b80e6121c7505309836e06c41c353078362031408d53058bce358a981caf10b9e2b62980c44d0a0a11bc5cf8790a5ff04e4763804ea3cb149c8f252b1802e4ac297ecb9316732d4429d8b390a654bee2f28fc8a5f31ccc39a8d52a5ef1dfc3bc82af050a1b0416d52f599d214cc2838ac8a5e7055c64c52f185ea2182977c6810d121adc11b410f8a4a043c2c252ed8d6e4bae1018b8697cf37dc628875b17ce11ba974c57d0afe117c0848d52a5cf071c0e49086a5cb1adc3414f65827a3d92971c2bd046d4b86312862301111be602f89170df14b7e17d82f90e25405e2e19016a57b189431192df046a4af417c92bf0d114af611a832f257a15ec77452df85f6005411a919ca5bb254459452db872a258c96cd0b706c54b5e17c808aa5ab055c09149ad8e7e26b2969c3d707b20062968c55313c203b2967cef7259b08a419652cb8032116494752c98b8a34b2963c3d9021a0cba962c3d92587041c19651598e6e4562960c48f0db54afe22e8044a523044c94852bd83560cbc8ce9291256e01020d5c3d903554ace95692b2a57733ec34352b98d6e1a1a95bc45d0d114ad6159877ea56706ec27382c12563005400c8926a55f06e495452ad89ce06ec1608016a5570cac34492a98e8a) (ReplayFast.packedGroup 6 0x28e41a78a529eab0d9c7aa8362a8e31e146224bbb89f211348c48bbb08dd50ae3d5942aa8372a5ca328da2996732cc33a50f1a1e21884139941b25354f2e78393caa8371884a0d546f802a053ca208072974f0084499892b123623ac3cc84f9089a2e9aa36d01d263f0cf48d150f1a1e24c7c28d8b2f04e61a2c404946aa11329fc54184f9211151ae68087f50fe617ec30d871d0e9200546a280172542048c48d8799089a427c49b50f1875e1cc498f851b165e4ef436093910f2a0bec878539994fe3294544508994fe4224544531f84e6106c34593990a0614a48bc931f0e924ef49b1531fa03a005c68a931f126108be3c9822f065d518655f8ab9194a2a9a9cccb2f28c220249cc53a981ba20829cccb2f04e6106c34587f327521d2400b93991a2951a652f946786722a32a32c5d71571518e9c693a128aa005aa30c731277a4e820fec86903f9517e41081751bd951763ae82cf14b1516e1768a8ca8b302a477489c0a86302f402043afa8620ebaa2bc15b24d6139c2de53c1957a4f0456254558db60aec370509195362cb454343afa1220ebc3634f319e621c7c5458855153d3cc654e8855151101a600a80689b1b2bac7988d8c80d33454091801700d24ac290cc0172431513663a944ca8a71d2477e5451951e0cdc53c544d802a5132a27d3bd0119513668a8123002e23a401086e72489512e10081f0a89302443a79426a88f02443a754458f861ef43d58deaa8872a7c6d18a74a8831d2412d86dca87f055404552d785f64b5a1d7ceb3075e424c21d94050db647fc0378745036a4efaa1dd43b1ced50f61c88072a8773acc68086210fd245b436e82b7015150e6527834b14cd0ebe7598c85087e0ebc03886e1207e49ac8ec4ff79a563fdaa1ac74d04561a22a0fca8704f22a2a9e0cac104f22afa848d091278250d4a0f93f500de12aca0285bf207e3b5c92486daa86f223c1af54358a36311c1d78e12a8670efc53e5091a12250c628d843ca85f3eec1b0542d954a2bfc53d8c2728570e541b354298b0202f472d53bda4d61b72848d3bd21214dd612f86e0a1234244a0f93f500de01c4255843d280a16fca10903f1dae006c92486df04d6154404a82d726e9509e0a581552833506403954258362055419781eb0115508e0728f0b154150862dc94110b7d507e84986cd0e5e1b6aa0ec469065d506e1398b3ea8330e44045512ba25624aa848c7312121505e5698af1194a2ad2747c33d14f935966b28e8ea82b0ca41938041045e354aa09c3c5150150460da9346a81f34f43f34ff7802a3fdc044832ea81b186430e858113ba354c81b8e5aa8170cf49b88a64a8132a8c1e28a8ea80f0ef454d5405a12610ec25b85b8a7ef0ef455153c18bca32129dfc01502b50f7657d8a61067e2a3a139c3dd278209ca364c5fb0b8109ce36483dd04e612dca0093bf0cc21ad4361907b0a3648fc9fb93eea8070d3c8c9476d8a3649e43b68580a7ef0f4c9fb54018d7e10ea364c3dd27821b229ffc5c1030217e29e0c40f0a4e1b848728b1906f617040dd93c0a7fb0f4c30f8018a7b32a1c19b8a70a7af098437046c987ba09cc25b93d7247e4f6436493f5277e1adc9f74d8d95d62be46c68afea7eb1b0421d476d8c32354a364c76d04e64f5c91f851b07ba1b2433086cf1bde4fda9f4c79505fe0bf472d46c987ba4f5c9ec876d1876146c3648def07c61e5417f82fd01151db613993d707ba4efc330923f0a3609843ca86dd0eda4fa29ecc27327ae48fc2f2854b0bce4ab41ee84b707a60f540e693bf27ea1adc360850110124ff42328ebb27f200549ec53fd8c364fc45be87f0a7eb4f5c9df866107ba0f4c139923f0a364fdc13993d707ba4fd491f53fb94f22a3c19a8a46a7f3187c3a38eb0a7ef0b7c9f48794a7eb09849f9c7310db94fc630d8eaea7df439413086dd0dc212343a753ed86f617029f5cb49074e3e6a9f4c37706d60a621eec27321ca4f941ee53e781ca475c53e53e5803e2d544b681bb00310f7613983dd0a36321a9c3d38715a94ee62d386db09ce1d3a956c545190d0f769568273190e152c1ee90e527720f829f1ccd5152d4eee01f824aa76f03948e852ada77643943308273096e170c9ef8b55255a1afc361907b0a36179491f879505c64f841da83ad05be4edc14c53e185f20bec692cd2512214f7e2d387ef0db54f6e5508da314ed4ab61398b5521ca170c9eb851b0bce152c2a285e5247e4f6c9564bd597aa1e629eecbdd00294ab634583db1c224ab40d68132a7b743941ec81cd1d761e5495982fb27b3407401f813906a6464a5aac52716a94f5e6438272a7ab04dc4f64b55803a123c5aa4fd194c63f4453d53d381ca2a929e8cac714f634b452453cf958a141456953cd952a2b1c1108a6aa797297c522834914ed4f264a7894917f22ecc3cc87df15f94d3e231809309ae4d3a9e3c2c10fe14f1678c80e527872a5499e8deca77709cc9dd81bb0b4e4e7c9df8b192783139c00c53bf84e64ef625b843aa77712c41394ebb84be3aec00b53b9a07a06dc0d9808b05f6033a9dbc257266240c471493b5872a368c3d590b706c14ab695693b3a4e22bea956d2ad262b28d41a98aa0a55b1eac1c787bd255a2f4c98a8a76a7632f8454d44b1896e1104849843b0a36179c2e0801d09614d3e1f08803256b0b0495a52b385f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc25b851b179a1e521eec3af0ff607dc3e687cf096e32145a4829320f50b7e13983af07ba0b7c9df54bb9c52299a9dfc51b212610eca02806f096e47fc310861f28424efc2a887490f361fcaa50ca5b06722a22a4bca5d1c4f0ce45454d2594b20ce454346c9a6ba29d216fc3af07ba146c3ca86c30d7e1984139841b0d160eb469285c3255a179c91f93f105be1b245498aa3153a2a7c5338a97089a13e41ce846f116222bc5e98b95292e51549ba871d1dc11b2636494a126611b263648a5d06722a2c17c82fb00411b2636493750602032c2e086210c3e510400a46c986260be417d92d712d6244471384f90d9241c216fc5a70ff21d2436c82df053134961d783dd0a361b0c3ca82732976146c6928550a987293ca60c34314cd52fe52e834314e952f652d834314e552ee3cd87f50fe6188430f87492916005400b83009a4b3494a5cce1f206152b652a83391505349606082f91a490f761ee843ca83b141448443dd8d16106c13983af0d7e321c9c6866120f601bc5e687950a421b0c5dd850300e252b41ee4bbb95262a8c54e8a95153e2eec54b43dda96e14cc529941d07b952de46a88d318a2253ca4d87ab293952d6a588abea95b0ebc36194ad29695196a328ad2a96b4cc42eb94a4a95b0ebc330907b00de09cc35f8c87271a2f343ca85210a0601c420d868b295a50765538abf15822ae422684f9240e03cca0e86e0a95b106ca5894ad2967175c57b54b18bae2bc2a56c5d7156a2b4c22684f91cae481a5e6c7930b7e40fc71343af979a0ebc2f28c86a94b294c1eec33915010ebe1d783dd0d6e3c641d783dd0d6e3c2a1eec3dd179a170c1d7868b294a1b0464394ad1542297c57e8afb1da60ce41a7900c9da73b4c5f054ad8b8652b2a57cc270f7952b63cc893917a651aca55c35114c152961ee8bcd294a2bbc57e8af50e3e2bec55085c3294d52a655094a797c231ac6ec54a587ba2f342e1868b0f3224e449b8bd3176651ac5518aff15e22bdca51c71f1bb151ae61387bd071e2a9487f8a66a8cf4f0c815879887bb09cc5e692ad075e321c9f8851b0b86106c1ee8ad128d61b0452f9467167e1e546a282f905f60232a35caef1566113457d868b15ea13e423788b117a64f6a1eecbcd075e321c28d85c30d1651ac360949f07ba1e54a50c2f905f624b2a4fc79912722f4ca44d49d0f565222a4ec7bd071e328c533546b84e62f3495693f1096e1a2ca3553f1a7e239b42728462a8d71404404846527f21fd4310946aa9372bc45698af71be22ad2a4cc38f073a299aa4bc7bd0f0a1eac5498a9d188a2a5aa17d00f17c1484e0838d52a10b2b149098ad2979b50bc1d786b3210a2f34a4ac8070f994b7e96f8794a9273f843ca542f875e42145e687cd285e1b0440354918e3a3762a17c7cd0fa60e2433086cf0ed2384c36e938d04ae0a2428d8ee702fe16ec2fd8f0b15422bf453b87af077a0b9ca178164a91f0d1451a548d877a2a4aa45c0891aa60cb2a40c4e308c551fe54f822114e951c60628040a8db2e7c4944db99b722a925e4c5211791518e55185d715294cce7f29332a8930ef454e54238372508aa12d31b15f9508e0d885bc9fcb3f9456354199e621f729f1d2d70f294e4697b86dc9dd737649f18aa2858f2bf45798ab715aa1e6422682c6979b0ebc5e686c1210a508a5e6c3af1dd62f3435b9390a743063c03952199bb250cc3ef4bcda10a3bac1d683af0cc2106c34586cf28ae146c21b917d2432118c9d0862f187e506406080c7002a52045e681cea833146c180946d03de07b49de82b5053251ec039858901d615429d0c4632432146c64c93470aa24e842c482430b094e8609d879501960c049de871d28162a8457d8a77072a51c290cd479281652328bec48d22f93bae7759085075e09cc35b92190a3651d290cceb3271a4e84a3186e105f2394ca1281b90b793bae1d69085075e1984139841b0d161b3ca2b851b086e522c2a48eeb243245eca0c895d0f2a2fe417c82fb0f3224aaa0cc5fb0c5e51fc2c481cf29014866049809125ae06bc0dc81b50e9e033c0c794189dd7515c28d8c990b721234a248eeb243201b49df4eeb84520cb4062804105f23bac9de548b8a361544a10848d0762521464c85fb281a522ca46cab315de2bf457a8ad109f21c7c0cc548b8f3224dc5d9948b1546059457f548b984e521c9c183bd29130d1c5335487868e29eaa42d449268d5206a2a85b5031e01cc12d82d3053151fe8e881652561515e9c6843927421b6c370945500de006ca2b80930e9d51e62908093289218742dd54758f2a3f84878c2f905f6238c1108910a10b51e487887d307121f3444d827308361a2c597947f0bf6188430d87e926ee1e549de86dd28760b8c12b824f011a0bec84287872902502c5508ab315de2b4454684f9089a0edc237947506c151f6a3e8a6ca9070d840ce8144a10b4214a40d40b15e94216a058ab315de4214568547fa8f22cbc87887d30712226c139841b0d1616ec73b85b9027605fc2558de500e6510414493bf24621c743ca92d708c62ebca05947195422acc5778ad115ea2a3427c844d076e11bc45888af111e2e54a389388a8fb29a46f88a72a8f701341254cf5959a33d4520422f8f260cbc044822f008551e6878851b0fa638f421c547786be51d644688ae84f71d8413d875aa8e7) (ReplayFast.packedGroup 6 0x169c58c86df04c20f72a6dc76d2246003c2d386b51d8a1b6a910c3dd23d23adc17f8e808edb448c00785a7096e09cc35f9401215e11042a294db24421874a2a876ca9b71ffca6d5221801e448c35f84b70882179491f86c528021ae42fd868b16322cec38e826124414cce528833914fd48869e980e51dd62a4c54b9221153946ae15d82b70d1144ae15b91aa832f065c0b75123a256007c00785a7096e106c3458b19167645eca2a871d2a02006431095092246476403682890bf24ccc220880717394cce70987cea24718842fd85c304c22d2499990850f4e1f744ae88d317f2448a842d08515f55426895800f0b4e51548bd80190c42179459d923f04c22c6438e85fb0b861a2ca81d5032a0f2beca82c34714f1540e613946b129e25245fc8bb30f321f7457e51e985fa09741c3512b801e09cc1ee91e92a060bfc89555038b4a1e527f6cfed14f1540630c861d003153de30e85870ed93fb67f68a60a9df175c54054db8c3e18843f9873f003150ee30f83750031003e007840f13e149863e9843124c146b6a1a86d0a3570ac414c50f9877e2a3273ecc65150d38a611482c2974f141465249f18a4e40fc8be87d5a8aa00621bac7ff1be9003e8d683dd13e253dc4f887d5235a0f7413991e9001e0ea41d387cd00e61fec3cd84ab1c76536a007c27307ba47a400785fb13e20e243ea91ad08361a2c1ba943b0c3653f44758933004224b4a7788e90c821b9c32a88fb16c6316c4a887bb0f0e10f6652891a86eb0f748d68e29212609cc1ee91e90faa46b435a917d242e1e52007c9f10faa46b41ee86bf212610f42df83750dbe1da40078ba693e31f548d683dd04e639c473e91ab16ca16e42dd927f12220104046808b007e023c022815104c20dfc36e82f70b0a4c443fa90f90f361ac44f853118e9e1ad484951ab8bf639f413983dd1ce21f548d691ab2876186ca7e88eb12660084a779310a9f30df437054ef88361a2c36187951a92239448d91b909f2113410b846f115e2e54a26cc5b2a0a19ca8d5c3dd235a46ac988d0930b7e2d5e5ab86e0a35739f413983dd1ce21f548d686b522fa35246cb85b507020e0c17f8267011653ba73ec27307ba39c43e98ba78faa1afc1ee90931c7623a436288e50d7223ac20d891103f2407c47d8bb3125a023c04691ad280a17ec81f940100e201bc73e47d5a62246b41ee82730d1653e45d391ab0faa106c71484ab24c647a4a7f94fd28991f569888ba7235609cc1ee94f923d246b420d868b22fa540471d94d30db61fa43ea944caa034c445d391ab04e60f74a7c91e908361a2c2da87d307020bfca2651ab84e60f74a7c91e923562e9c98886cca3d346ec2da8db6a3574fd42558e3b2a0139f6a6b930b25621c748f44e7185fa39c25d3d4f9262246b41ee827308361a2c330917d23561b0473e8e29095638a42da8db7174e53fe71485b51b6e45f490b838704c2099c03981892a0253fc9cd5501925653d6a7a8910a42f0bfc1b8808d242d39f673e94fb174f186ca7e8ba6a9f7534c2da838105fe53ea8d5c66129f246b41ee82732a02540c8d58e7d85fa09a473e81f0a35746ac2da94e9070146ae71d903f235624ac1a58910aa0b1e2c6525503a6221b3aa80d4f9235a0f741398e290b6a36dc3ca94e985fe0bdca744e299c5216fa6dbc2fd1b6d53fe0dc80cea9fb188417f8159229e4e6aa7dd18b29ea24aaa7cc3dd235a49fc1308b6504e653dc1bf82fd22570bdc89554f796ea1e52111c223058553d60208043066e0cb4497531187ba09cc7598def26220bf4134801729e7055c1c354eb874e1f4a988d4eb07ba37bc75991ad087a424c21d91ff1c7640fc370892b1222010c020837d262153c61a588e4a8773acc139943b0e8239b423054eba35a0f7404c91ad07ba352435b94eaa9df40b4a76c331234553ae3ca82ff29d33c1c49554e789c6139c34454dd85fa4d641188016a35b146c21e851b29ba539c29485210f260f74139841b0d161afc361938d23761b6c021891b008249ec499802111ca1c74197844d235a13e4659c2171965539e35a843ca9cb091416154e3866e46b2919d2331515537628d94dd0a42163aa70c3bf1511537ea598ac0a9bb146c294843900de03c4281841b0d165374495803f12622444020808b104203740e6813111ed53761ee827323761e4c2db8db6a9b7396c740544d92560234047808b28995366480883ca6b34d6400b54d78e624c2aa6ad1bb011e534e36d94550e9d53462de8e2986ea1b82642d03101ca38a21eec3af190a0f72a67c0e52985533623486dc990b424c642843a8c57025431554cb8a365326a108550a98f0234047808b00d1531613c8a9aa77f08d419352ad94c60d0c53d43dd887a0ebe1d786c3255a0f7428d85e525f61e543cd855101821c4c17c94b8a55b0ebc35f82df277e4ab49a65485a7a64e1c0728a93149e2a7454f8a7d089a0c6410b871f0ce951d61988a7ca77f0f7421b83af0d861ad435f866105be4efca2bc58726994efe28d9475277e16349f353bf8a3651d48be83ad0d161544a428c990bf630fc060830103de1b7438e874f056a0a6403980eb277e27a64f48a60a77f309c9c393271daa25749df8a9321522a729dfc2212061365ea2a917d1b2d0f761d786b50d7e0b7c643945685bf0ebc1ee82df0d6a424c21d843d190b)) (q (ReplayFast.packedGroup 6 0x120e29385bb0b72054424180729e2f05645b28eb70702170491f818d095a17e210bc6c11e2e3bb461e86c1001e085c8958df902ae06ec6db81bb0cd206a64a681a9041144ae10b86c1001e3bb461e89b516761b842da912b037636dca748386a257005c00a94f12059085e360800f042e44aa21fc1b7087d44ae61e8eed1bf219a40ab894d167644ac1048db7079e51a2895c293040a0e1417f892a9bf3005480e443f8316033a10bceed187a1b04007868b1bf21e64334893f16d6253459d86dd0dc21c7489183b5042e10fc0ab8793070d448e49b8bb3127e2dac3ef8ecb0f0a542221fc487129a085c0ab85bb087e1f8c2fc4217929a048c00b801525420824472891b089a0a4c33a837f042e421617b91b89ddb1cd488b4e83a1ca3a0a6fcc6c11bf13bae2c281090b2937fe77682089bf348f47834cb3876216124bcc0191aa625e261ec48d0e661b6a0cbc5c3247e1ef431c826d032d2d06395883a8edb3adc91f443f99320e0c149923e87bb01c46ff4273902621e20d4c2930705003e16f843f04e639dc16f83dd0d7a013c00784b70eda179c28d86b5212610fc2e08b411bca152c2a2843b003a056c0d481310f2a0b8c09d90af24f2179435c85c316322cec38e82572a164c949968c272a1e3bac4ad8bd30f721b9c9d84b4185be0f7400784b70eda146c35a9093087e53da1eec2df087e09cc73b83dc8f6f149c00c81570b810f7600787b70bca12dc220800f0f6e179416f8b4107ba10342f58527087e103c2e08de5003a056c5e485c308361a2c35b93c49683003c3db8b490bca32ca50ccab722be2be23dbc43f001e12dc2e1868b143242bc3db83dd003a149c20785c1030237940ad8bc927ea2c623dbca1921261edc00793d7247d286616f800f04e61adc91087b7887e003c25b85c308361a2c9c68439003a149c20685c103021edc6f2815b179242121f9ca77068a29121afc4b708810b7e00784b705be0d7c22043af873a29da1afc43f04e60d7c1d78b4107e50ebe61e83af081e149c16f843f001e12dc9ff45a5a25608e21f9c00f096e10fc16f8c3d075e149c207835f0b4a00742e081812a190d7e61e83af081a103c29382df087e003c2e1827308361a2c2e0813b1432486c90b87f90f2a1c7417191231676095c1af8aef15862acc568844d09f214141f9435fa7861e6449c893f1282223c6288dbf28fa0e2c1af83670f0e37e46f683ef216e18fa50ccc3d075e007400794010bd6103c293843f0b82056c04994d305be003ca008c3d075e19845a48a191676544e14487ceaa230ef46dc5467809e04baa00cc3d075e103420782df087e003c2e194012436106c3459085a10a519ca17cac3154250bc5685401987a0ebc2078527087e170400782df081a170c20d868b16321c74a00908528ce52a6a548afca80306046f285848b5b1e4c2d68eb6a2472bd4560933b1bd937e63cc8ded127e37e485bc4f9154d32ce9c693d6987b0b7c00784b7271a10fc21c85270b8206043dbd3d700e50b7e21f800f096e170c139841b0d16146c2a285e70a9648fc2f2912328022cfc3fc871d196642bc93c951105be007420785c10f2a1b2c09d8de502b60b8c0d481331676013412b8285050e092c10887b715a62ad45788ae929b630f4a4d47b7aa261edc5768a73153a0e7485b91408f6f19046c3890717fe2f4c32a94450f6e5272a89ca7115364ec485bd0b72855544621f8cb30a36424ca7bcb570b8132ce21f940104e6448c3fc871d167e003c2a2851b08361a2c36184350f2a4fc41ee82fd05ee0bfc8dc80211266246c47588e509f211346595401887e003ca0085e70a3653dc1ee801d081e1704a86c15b0126534aa7bc00f280209cc91f94f704c22ceaa00d1230d7e424c21f800f096e42bc93c86c52802179491f85c316324f5c38e950ca9b719046224eeb9dd6536aa87cc27295e25245d9888d1dd60d9c552550da6964f4c613949d18d63baaa84cad3156a311457852178e622c62891d123001e10fc13992170bca4a6a90bc273224610fc59f5123a246485c36354f7a3d248fa90bd123001e48fc139843507ba47a69eb82610b5e12348f48eb7242e0e0a891c00f0a8a146c21f84b7224653dc857857ca9ef448c007923f0a8a146c21f843507ba53dc9eb5503808a01042c154f7876215f2891c00f0bca48fc2e1868b2246103c58c93d727eb1c749fa54db871e2a929fad503284a1e6449c893717a62ecca358eeb15fd448e00784b704e60f749fa9122a44310d41ee9123a24648fc37085af23d253a475b512384c248fa3b6c6b50881169635f8440887f169421f86190c36448c3b6800f0b4e12dc22086b529a516960079123087e169c25b85a5215e5154a7b45a5801e48fc30c91230b52169413986b50f2a10d461a83dd29ee47a417f808c8fab2a4c54a8cc5153910fe91086210c3e003c2d384b729b654243ea843eaa13003c25b922129b6188430f85a70cc21f5483d54dba442003c91f86210c3e169c9eb82df28a60062910c00f096e48842f294db0881488600784b729b61104007923f2442448ca8486bd009e152c2a294db0eda17ec2e18b19167645ec38e82610c5e06e40d781312a173f44775895b12c22f4c6df93552a162ad469f8af6aa171ee47698deaaa13003c91f876d1d8a5422910c00f0b5209cc9105509801e) (ReplayFast.packedGroup 6 0x1b72a84c939127e24dc5e9924516d62ecca1c8901285948e69319238a9ff039454d5021802a4082a7dc4c30cdd4c4ea708b8d262553de6168f710fc153c64fa8f70a9d30abc36f54e187020dfc0a8941498932f4c9228c48a5ab01ac3664e838dfa4c5413083a7167610fc47582fd187a3a0c96a8384a8f30ed4a24947929c152561da83bd077e2a54540947985ee2e3498a54398de60e7c744542d8f4e182c3068b1f167a17741d087bc842b08543958d86a82b0984039524597a62ffc3789245094230da9cec03d007619ca9c1c6fd262a09841d38b3b087e23a417e8e71187a3bb41c281b3002d4c565a4927ea41f0f043ef4e73890e12f21d2c3a5241d3836345841b1a9e0b7a624d2110045156e21486f10ca90b1e7e68249838e18fa10bc4cf0ab61014229406b80d60616a438afc80d701ac1f282c70e0619a40c28f19040e2d24a4a418587ca01ac3818669058e488410b868b1e16080c103824923b22d24243894500e606240c2817f281631b47068c490f5e238c98a8103025d38361a38ff898931f743ef85fb076a16ec29494f492d32d243e943379bb2299a10bc06b0e06085a163c06b07ca1c3433489690f9a3e6c1498b4880d70cdc7398aff00d62a943d58c4915f22bf457989ef135628ac1f2868b14f60b9c7068b0b127224fc49b8bd3111e2dac4d889631b461b9437692211fc20b1c38e87230e421b7412b942d1c3206740b5883c858f316c55b8af315aa0b1c0338e9ca2fb03cc1954e0d80d6312419b8afd14f639cc57f868b1c1a148455283e512c61b9491094929ce70cdc9cb45df8bc2177c6574337866e2acc7398aef18922bd438f806b26aa1a2c8be8ad1089a4e744ae895b18be34ec5e9888f188a19d4324821127060ed419680f31d3949f637286ef0dda19a459e8203040e058c93e91d8a2fb39cc290833714ee01ac5508afb18920f949ce895b17a6258c9ed86e50b8648846cb917d090e51e46fc90e5206e27744e29414a78b17040c08fb6a73b0cdc624806b15422bbca518af49ce70cdc5778c4915ea1c7c0358aa126aa1a2c54683c5165a25744ad8d3b17a6223c739938395422bec57a8a23134629dc9ed89b112c64d1470c84a50dca05ac12b86dd0dc220dc246887b0e9e0a6c12c530f820601028dfc6470cdd44ee49c8e7597a62322421c00d108534763728ecc866f1a2c3cc806b18921b3c19b8e7526aa0ef449b8bb30fbe34741738ff8a24706042e04e75847a4d541f2868b15462a4c3cc8a9f153a1c7c50189c7062624e449f893717a62dac5d987df0fba06942fd8e75152e113462286150cea192415491be9ceb14843ca82f905f6238c8f292170b864c3a19bcc4900d61a2c73a833686b320b41ac4e759aca4d543cc83bd1a3b24dc5d987df1ff2347449c8bd317f20e544b186e51ce90cde0358a7d00d60cdc533508da78648fc84650bf8a521e52845c14f0b75312603586c1189203945504e75912225741b087df04ae386a624c06b0d82312270cc39505ce0d82624c0e528710f9632e82de80d71a2c10b93c51f6e42fc91e82f702c61b941f28e191346279c5118aef15ea2bf457d8ab314ee2b441d7871f0f4e3b34624895112920b341648df717661d6c881806b22753866a43950502a21b943d38e190bf639d41c286d7273938660a885bd0da61b5c70c83b527050f9617b8151031a179c1c083b507ca2bbc57a8afd15f62acc38f908a87cb1e64a43912307ca4e0c38f91e2a17f085c9e290bea9c729eca3ec331152142fe372940b15de2bd457e8afb14ee1c7c57e87a721f242fc766508b8b8630dc4a884f921154e7671d85bf0f26149c1c2838104d20ed48f9939ca80349fc2de87930dae0e129ffc337151d4fd69f591e30f4e2bc4547871f23f94fae3f087dd24661c7ca7053c58df6085a87cd0f915f94f0e91f8c98a3d3473c55a433f87aa0f441e98015067d473e2eb8aa6a03b4e6c5b2433f87a60f548d1901d067e40828dcc61f207545ee55a844d15a536961bc84890b81085e00782170cd2249c4b492211b4a2d244a283a900e6121c71d94d49b4b0a4c9f791e9128925a636087691981249e9f587cc8b630f3c1e68016887f0bfc8e74217801e085c8dc8da512d248844938529087e45ec2d890e503764ac2910c527242d36966d2917b0b6243940dd8df8a3730bf48dd82692372121c24686dd040a01cc3a7815121ca36da6d2cda50a4e14a44954da5a42e10fc4954969842e1a2c4b4917b29a6123c2d883b521ca06ec00b8d150f4e4c622d8d17b29a6123c2da85b10b4e121c6db94ff29f525a610b800f0d16369449f896916d61e148f187a715e21c7c33882112442149c29491f329aa09a424685b72789488690b843f29aa24b4243848d05fa09a491081f092d3085c0078937176619a49e19217087e25a449694d515e22bdc1348205090e1c7c93f80730fbe0ed43f153c38a4e14a4a6a848d0b6e4f0c13493c59b6e1b74872874ea787149c29487931222010447580210e3e1f7c1da832929c525a600782170cd224e45e99217087e53544b48487091a09a4910c2050dba49fc039874f21ca1f8a21fc2ff02b23c5c5b285c127de4394243848d00e610fc00a4969801e485c488808f011a1d3c36e826112d249fa90bc48f08321b6c27294d2a37346ec13481f1091a1b74895c2bf0e9d))) (q (q (ReplayFast.packedGroup 6 0x146c3d38aef1446279c4d185fb27925364546900d1f5a03640e2804d062205e40f9813b049617045ef8229044a02241d8810f1255536617383950f4e0f14649881d1c321cac0b38083062221ec13853518c1629dc55082e70f4e288c4f389a30bf64f6c2e185db193253c45a0813b26a2256a9f6ca770bf64a0438093ed26e14f266578f7110761cac9e452fd8bb61bc461b4365884e1904a8685d7162e1bcc97e8b41129e25245a288d31a7622341b252fd884e19044ae895b168a234c69d888f06cb2e4c29987a710ce14240ea81d71b0e1f6c2698365033e0da289dc03515862bec559806b15ce2bbc51189e713461a2c53b902b884e1904305860d2a1a175c58b902b0de6253c5a288d325f940ae3d38641062e0e94657883b0e564004483895b1b0e0aa43ef5001884e2ffc5dc92fc997b14ec29980df19792d063d3860b0c1a27d4a788caf16821f7a63ac261087e080449548978a3615321cbc6f3072e3a2214ccc75112d00d62fd806b0d160a643728701192e00d48158ae9157a44ec3cc40358532325c38086e5006a4d542fd806b25aa08f434590012057146c91f93c30b7205f48499136a003058c3cc893917fe2f4c8008897204b1ee44b19462a0031e6449c8bff233e24dc5d9893f16d62f4c80090251d121ee41cb860b0c1a175c2ed8abf139e282ca6c4299806a17ec035829922b640aca84851b247e548c9e15509a05600d4a8455238b72121c039814b029e344c474550980d61a2ca48c79912722f4c5749339276140ae14c800f006a4d542fd92d5047a1d4434594912056269c4f58af1156a2b14551864116de1e6449c893717fe225c13f900105ce07d424f88611f86129448786f6a0032b1455a8af10c822dbc3cc893917fe225c13f893f16d6223c5dc84271546289c4f589a70ea2165c305860d06d23caca2f8fb486d31e3c285886703aa075c6c387db0e560da41b0883502d24002a48c51b27ff48fc9e185b9090e17d489b502b8d1640ac3cc534f862e32ba815c0350d16409481585d7157e273c505898b2a11344e61e8d13002d4a96a2f8836a2b7007c95250259306271c50195091539344e39a93bc853300d403587510d1609b414c8997142e2ba454d879912722f4c4fa8a711b46258c2ed90ba853301b4007803526aa17ec96a868b1a26146c14c8af1265a19043cc893f126e2dac5d98ce714f2409449693ff02220bec2c2934f065140961c88c3d0e3a1cd43ef8d15076a502496b8dc099cf123c20c8ce71d410a662fd80351a26003c9aa92d50d16409464c8799126e0a6405f91368533479416c806d05320eb41005025806a09b49aa868b0b861e6449c893f126e2f4c5b58bb3295e30dc378860b0c1a40946d1839914e627ec4bd89bf29b140964c18a67138e280c8128a9c9a2701b401a85fb07ba344c99685210b7616e46f28cb29a271a2c3cc8937176624e45e983dd23ca4b5416c807100d6344c29485bb0b720554246924922b5344e9aa8d1328c64c34a4883909a27344c100911a92273f0c48742999222022c47188eb05ce056c32088610a0616ea100c20104be0a6224fc9a713d62bc455a8ac514f219042138b6f0f3237b40fa8939127e142c28488131f862ee468c8c51122620a429d86f701ba127aa7ac735002d51ee247828aa8032f8454e52b597c22a4a88dcbe111c500d62fd806b0d1600d43728701192e4a040a8879912722ffc5e9910d112e2ba2886c6e5186e3a242e183892801225e5788ab522362b1201ac5fb00d61a2ca93803515d21e9c886851b14e21e6449c8bd31946170c5b28c990b72225c474510d80d600d457487a70d161e6449c8bd314e24ce46514f17890e46ea298c487031601ca01ac5fb2a4e4b5434585310a3600d45788a730f4e1e6449c8bd31946170c5b28c990b7223ac44bc157091a548a01ac5fb25020984a9285fb25020b64130807104da146ca93803502b20bfc78b843f0b820a4c246880309fa1dfc95a924920060f3c073823b28f500d64888035112e232c496860b0c1a1e9c3cc8939127e24dc5e9924516d62ecc812ce9929b13b2e1878a728a631a2c96a806b0bf61e6449c8bff17722f4c49f8b6b0a6224dc5d99527204a2d9493f8521265a3b2c134910d261b175c4984ecb8f261b74370871d0b6e3b2c1da8386a04b1e6449c8bd30bf6549c2e1902504d2099c886930d0bf2121c2e08159249e53d2886c5210a5247cc886932ca61b062c0a885c30b821234801891121fe24b2801c2ff1e2e400c00a50258bf6549c98690250bf14c362e1816302a206343f18385087e0ed417e82f7187a3bb4045930caa4f123c61e8eed0f6d512e0a885c0a2b713f49bf5025890e1b82298c3dd23ca2d948128aaf157e2bc4a588a73084e2d8429987bd0a760c3c298502584c2456c17e839128961c74812515b922224b48ad8930aa4b080417e81f1044a502aa91ceed002d54862d593d6893f012c24f8476aa3f0d1c535551d853210fc0f9820116de246aa87c8c72a1d4fb617b851b27da546496087330e6a37e40ab8eb727854b0676e92c112554fb61e783cd1bf2123439993ed0dbd546e290815905fe3c5c5ef83870c3a099c00a4edd85fa3b72a8cc2ff1e2d545e6c38211064d54561e783cd1bf1543e58f84fb038618eaa86c6f10ab62c6c4645281a47e4a02a85d23f04c2) (ReplayFast.packedGroup 6 0x2ea44a08dbf18a22ee42138b6f164237b429d86f70a163fac02d84f319f207d423b812701c1065e2fd8641006a24fc5b5939d1272223c49b8a07154e2a4c305860d032e29a41738861038a1f6c1e3866f103622b410b41c58b7604ec3284197952624dc5d98b49032e52343ef419784da18343058a070c8224fc5b5939d12722ffc5d489370f6a1d44395881b163e22b448b8a6905ce218410b8feb184207545a9865909461bda087c33d14fd00d637e9527262a0e9c16c82610402547421f8930801700d4035868b032e268c4f38a2315de2b9c5598afb0c821e9c71682991542002c568844d02ca25744ad8b4518be34ec5e9888f038a13b48508569072e27d43958b3d14ee2c7c0cd93448017065c14c8aa10d162acc01a8afb0f4e2bbc0358ae70c8238b451189e71346043c29685970ab205944ae895b168a2f4c44781c509da0e5c4fa8837103221ec53b885d05ce4d1470c88630176051428b807f00160962475c2f91b8107165ff8bd309da071224fc5c31da50a660cb868b25aa2acc01a8afb0f4e2bbc0358ae70c8238b451189e71346043c14c895d12b62d1462f8d3b17a63834276849f18da23ac56890a1194a41ac53b872b0a223a6418b8833195e204c41d81d3032224ac80e862b16c923ae345810f032e2bbc0358ae70c820a644ae8d3b168a383424f88eb2a3624ac4808c4891d74b54035810f032e2bec3d3829912b62f4c3458aef15ce19044ae8d3b168a383424f8c6d11d61ccc39a8df903764bca475c3b525aa01ac087819715f61e9c14c895b17a61a2c5778ae70c82257469d8b451c1a127c63688eb125605645b291b11c762f7c98c848709fa0b5c9bf8d1d14ed31b62e1923f0f7a1c0416c838918e90a660cb8afb0f4e043c28d803500d61f743f0871d076a31240ac82ff2a32546c75b862b247e407414c81b9014a164c44b4c499dba146c960892b0e02325c247923f2139065e035819712330d1c53841978d1631b40cb491382ca2a720cbc197006a21de1a384c782ca299a0cbc68b18da043c01a868b032e2bc43208799127224fc49b8bff16d6316c706849f098e1e1ca0b88772a3624b476e89019b6e1d940ab8d1290ef065c01a868b0f3224dc62d92d5021e2bc4320893917fe383449f8b6b093e131c3c39417128236fc1da87e50e3a21dc475892d16ca46c49cd83cd281523ae1348b8305fa3b9436e848d00da1b949408b910c3a07cc051935890ef01ac2e1923f0c6e1c0416c84eb26fd131e28d87dd0fc21c741da8edd125a056417f95192a363adc1c0862b247e40740dc90470765127e28d848f19ce05442f385be832f0994087851b006a01ac34587a70fba1c743cc8939127e25045fc8b6b1b7e127c14c84c7032e1cb61a38a72832f1e9c3ee871d0fc20ed45e9849f17fe3b74156864117520d1c1da851b032e29b40ac82ff1c76392c75b848701e6411c03944c78f4e1f7438e87e1076a127c76e951b098e23ac24791e522a65402263c7a70fc20ed4a8d87dd0e3a2f4c5cb8bff1dba0ab4345864117524e746168197062e1e9c6fd83c31075127e91f87012a15065e9ce8b970a3624440cb848f213a339a23ec0a10136283c226847485bf1134778429985be424c84e8c9684cb0d1c534410f806a01ac3458597021e268c4f38a2315de2b9c5598afb158619043d38e2d14ee099446d895b0fba1f8438e82990817059455043998452022214cc3b515862bec5598b17174e1b94568951b25810996213864117fe2f4c5c9855b062e0e940fa8caf1066326c7e1847d113e0bac40984470815043e01a806b25aa08f43a8868b098e0994a489355098e190408789a713d62ad45628299154629e45b7827f05ce1e640fa849f1272129444f89130ded043e32093550e5a38b408789cf1416262c54a8a6b0f320b9c1ca8939126e2f4c441888f248a2ecc6d183970fc240d47b8887702ea05ac18881f51ea9043e32093551c5a109c5b78799005224e449f893717fe2ee45e9924518a22dac5d98b2121924e743f086f30732043c533472d930e272c5038a93154e29a43cc8939126e2f4c9228bb3072e0e94a7b44c79436266c5578ae3157e2bc453987a70f3224e449f893717fe2ee45e98c5117660c5c1d287dd0fc20ab44808caf12321cb426884c721a12406276878b241909963458265155a2ba455e87a70f3224e449b8bd31766316c3ee87e10e3a0ed476e8ba71596546c474848f05163a8436d86e302a2099ca80910c84cb08f43a8868b0c8209944d389eb144e2ad4562829914f2109c5b781fb03ea127c25286f7121e24547e192a484cb1e9c320868b0f3224e449f893718a22dac5d98901185a1f84132939d2a3e2ffc5d487a70c82109c5b78b21219209fc6244399874a07d46578fc310c20c2429b4265954e29a450389cb130e1e9c5e983171891036606c8a9a84472ecc0b241c5872e53c20bcc1651529043e7b885e1073252ba06ccc6d02c900d601a8afb0f4e17ec96a913b0a3629dc9f68aa105ce036491f93c323ca16e409d8487091a01cc0a5814f1bf224ac39a82d704ca088c68983b50dca4b6a06ccaa114ee146c3d3806b15ce2bbc32092d51566288c4f389a30d1609b4036870105b2003c305860d26a2253c5a28d3b09da339c06c85dd279103664a4888d129e22144a9860d0c16509413682e7072a)) (q (ReplayFast.packedGroup 6 0x62409d807319ce0d149b8839112562914a1882fb014905e65a284271726195413f89e713460b9c0fa88631f86243c7e086f682db049c20540d98bca03645614035a5aa008c559806b15ce2bbc02d800b0d160694561803515421ebc06c840b12ba256c62f888f174e2b4429085bb027629dc1de865081b3109c51189a30f6a1d442e18b4904da05944ae895b12c2234c68c8dbf0a763f0431c816d1f6900d637e9527042e2d245b281c51255008e02d800b00d61a2c01a802301b2049e37e800f018a48e403780711ce61dac98540c59692169c9eb40238e5a1a2c06286fd001e008c3e987cd226e1dd40c48799126e2ecc7398073074e21da011c6410f6a1d44345812700461e1c3d7898314062a4c54a8799084e2dbc49c945f1bda2ffc14c8b208047049c3458799126e2ecc0118178824f190434580c50dfa003c3cc8939127e24dc4a08bff17722dac5d98c5b1b7e2e5c093878705525184290861d1a260da4187873524925404498436980de121c6738e3b12610c3e36d848f12624e6c1339263087d0aa609387870d162ea432087b50ea23cac1328b6116422e4c2ec91d2824f1bf400787dd0fc21c741da81272626121c25e87750f99049e36e83710fa5031637e85c3169217942d38799127224dc5dc8bb327ae049c3ee871d051500d602d800b25aa01ac34581a5006a2b8c5568abd0f3224dc5d98c5b174e2b2c290938302ca2a6a01ac1a50d16031401a8799126e2ecc48986fd1d0649ec0e2c7cd04d21da436e40358d16069406287b50ea219043cc8939126e25045ff8c5b1b7e2ea45cb82a90f0e1ebc01a8a93152a109c5908b6f1f82071201ac1a50dfa1f343e9876906de00d2154c799126e316c5d989390c8203143ee87e10e3a0ed401a82a90a061484a30889f291a2e9c2138b6f14da0c2441042a98f3224dc62d8bb30fba1c743f083b5006a5254011c799126e2ecc3f087dd0e5630b44a08dbf0c8224fc5b5939d12722ffc5d4816515262c845b7827f004500d632091e5006a2d9476e85030a4210f449940c58b861e6449c893717722ecc0628aaf157e109c5b08ded0fc2140ca3c40c58f3225046df8937176624fc5b5893917722ffc2e1864117524e741cb80c5024f1ebc5498b61152903165a4826d0fba1f84616872b291a0594011cb97152a3f0478f802280b7049c98d806b024e2b9c577800b0bf61bf496a852100b647942dd85b9090e0ec46238769284e344c49580c50b09016e55985fb034a2b0c2138a2313ce268c11e868b0b2e170c5a4826d0c16183410b8aa100b60ef43d786410fbe25744ad8b4511a634ec44786590a7614cc6c380b30f1e14241b481d5102a0c3c06f885d1fc5016e2fd8b49042e2a843d781a515862acc306860b04da170c32084271446279c4d187b5047a1d4434587db0e5620d440d8083163e2174426891710f6220416882a91122224c5a288d31b7e196432a853b0a661bdc0598feb00b633e40fa81c901c10aa610b8aa104da2acc0d28ac3084e279c4d1868b0b2e29dc173838b05520d8444c8259000e107e1c5865107ee071c0a242a997fe227c8928658842f0b6437e9527074e31d2093c06b00164b5448c85fb024e069637e800f0a36179464c85b90fa647943e69137090e1da42fa9427074e4d1a093c68b0dfa003c0d293290d161e6449f8b6b18a224e45dc8bff0f6a1d443208ba9032e11f409387870fb2536c55c842716de2c8479581c5a8be474a093c6410d161e6449c86fd038a049c28187cd0fa6227c3b48e130dba121c14480730752181c54b82e714d9065e3038aa8824f1e6449c8bff1752190449b8bb3127e2dac62885fb0f6a1d4409381970fbe19bc6c3847d29b652541548a6d16de23340fd88491186085a0e2c6fd001e1a2c5a481c50b56384ca8986e0838b181c0e2439796921bf4a908034834b17ec29081a50bca32642a691370b12409a0d2c799127e31442ac81a513be266c5578abf084e182c1cb878b0c8620846f6863121a2115c45590a314e50e5e306860b084e14842fd8e83153a1ebc4cd89df14361e6449b8bb31272223c5dc8bff0dfa1d445b78b2104fe0e5c3ef903514e63f340fa8ff2872f1ebc4ef8a1b0a4217ec38e87db123a0a6c153839723ca16ec2dc8487091a509c09143978b8637b429d878f1d960d820d2c5fb0f3224e45dc8bff0a421ed43a88641175200d40d287870f5e2a4c54a8a03084e2dbc5b08b2128be0a6625291d2834b17ec29086410f3224fc5b5939d12722ffc5d48937176631442ac8197038a049c3ef866f1b0e06941549495099e109c5b78b212192075413f8b1f1fd63f346f641278bf61e640cb8641006a24fc5b5939d12722ffc5d48c51111e1ed43a887db09a61cac3068299084e2dbc59090c904fe20d440d8b1f1f9a213448b8126853316ec09d8a950ca229aa10bcfcd024d07163cc81970bf6190401a893f16d64e7449c8bff175224dc5d98c510b8617ac67381c50fbe19bc6c381a50552133ca4a842716de43246f681d5227d07165a485c30f3225046df86fd0e3a134c39583910c1a0714100c0a1013a18fa0e2cb4904da170c3208799127e2dac9ce893917fe314449b87b50ea2165c41a881b163e213448b8127152a24c40558a6b05ce218428b841f088e195423784f30ded049e3208799127e2dac9ce893917fe) (ReplayFast.packedGroup 6 0x2cba21ec48d08791dde0058b4b03ba0f4c1ea8df90ede30f20eecb4b001607743bb8dcb135a35123bbcb4b001607743fe87771a8a2f1e3f788c78572490c2d38c468eef372c00544b189624e9a139cc97187907765a58aa115f60e3c3d58aef15ce19044f389a30ea2002c34581dd1586175c3de894f1292254c5a288d318be34ec6df855b0eee428c56891890a0a32ac213842110c22e6c05882f305da203c54688c704e62f1a3bbc68b15f62b0c3208aa10f560e3c2eb87bd129e2d142ad89531b7e34ec62f88d31292279c4d187510ed21ddc7368ad1231214146558427084221845cd80b105e6203c4638bc789f62cfc2fd86368eef1a2c57d8ac315420e3c51189e713460ed455981c58c821eac2eb87bd129e2d142ad8949111a234c2138b93162e14cc29d86f30f1e14241b1836102ce075c0e2427387b20f5c8dc8df883bb2d2c550800b0e6207745e382730fe51dd61c787ab17a6223c89083610d9b1b9460142739696002c6a285fb21462b445738aef0d160f5c546827311b6241c559844d18420c542b442739696002c6a282b90566187c3988afb17a64484372821683bb002c5a5873115de2b9c3b79153120e0774310861b0fda351468986cd15a21ddc3b7868b1566113461082110586096c91f915b1fe507760058d4316962bec3b7800b15ce454c8b98907001e1dd43988aef04e62b44320868b15661134a6d8c2105560772139c9f11ce63faa0eecaa114ee0b9c1da87ab13ce268c2e1923f16aa4f6c9da826d072224ac4a781dd0156218c12c850f04e545ce5a58a77068a29147d6936ea2a71dbc00787750e622a8457d8bd317c2170c4f88e7322a618843f68d451a263c647f9c7750ede003c73983ad1fe5454e4f8800f0e623fae7f58c98a27f286c23e8a06a277005c00c88e8a24b446c556476d8b521db218dc6730636218288dcae3157a2e9c5654127954e2aa45348505024d443654e8a9715264cf465250d1957e2ae4a6d8aa6a147148430d8ce323722cfc39f903512f142061ec8d14a06b186c7bdc1b7036632cc2e04b4b80162d2c3b790351bea1cc437e86e50d1642043cc893917a61fc430f86211ef653f400c8d15205a005c9868b029ef7188430f85a70fe62e0c1e993fd1ef542065a58c97206a054400587310e02146c2f39281165e16fc31094fd091e476c823c3d31dba023281acb4b00161cc43b78ce30dfa1b9434587f10bf61e64a828f3392722f4c8908a93126e316c49c8bd3153a299c54b8f33165140069d38f718a3616ec9a385549697002c5a58f710c42187c48987310d9a13f43bf82d723b53dc60058bc716972d2c007800b0e621a2c3fe87751ee20eb436690010c3e18843f68d130f3224e45e9903513e239cc8ed8ff3811a3fcc03980e9226d3fce3bb8ff304b6539281ac6210c3e170c91f85a728a63bf2800cf710eea2d2c28d800f00161cc480091e50b7639cc7f5500180161ff4a82868b1ee2170ca4f4efd802a006477e4ff384b64a127f5d427268e44da7b8c00b16961cc47b886211a26542ca7e89f121d93dc66a183d128153a0e5e3861f09f9244e037891296973c2c005873116963a0c8dc889b169217a416c84fd0efd3a0e00587311696338c7418f0b0d161e6449c893717a6316c65f8ecb178e17ec30f86211fc6344c7b885c313e231b400a82d70efe085c27e825b00de535a5a5ce8300161a2c3fe8799127224dc5e98c5b1d962d2c59f85fb0c3632fc7f18f710bae547a7f1caf1174e2b127b8d401293a3cce3c38ca493e3123c4f84b4b80162d2c68983d928152d2e00587ed0d163a0c3fe8b4b0f3224e45e98f711e652d2e39883dd1696472436e4f7187ae502a741c00b0e621a2c7b88799126e316c3f9873107a60f546898e829ee33dc43988edd0dba099c59f861f0c4200647bdc01521d93dc61ea87ed1a26549c8768f5b8a5235b25a5c6dd0db607bc5a54f33a3ca2cfc63693ab27593bf688d892c9d972ad48f492b49d070f5467187f1237217ec9fe80152542048c4988ba7123537b63f991b9263934763e187bb0f56518a673d12128c5338e30d87f092b3149c4ac4cbf95a6519463acbe1152d31b64968c2da61a446a5b7c3d526ae0064590c0151261247608280409227121c8e5490f8fda493c2e0490196d637dc3918d87053e1d72466c7230eaa420458f48c381ae0f9a455d421226d114e799845290ef190443b4899966217ac449cb470fa121de5c883e70ca9212628286f68fb7098421f47d98bd2498c3e7476b856e07ac11d46f78f5e145c7bd46319a7a250a28bc7af1eb513ce2f487cc89a7123c04644cf85260a3c12544a98c0e47f2223c70b126a0b4c91886e109c21d3a035c52100d510f6145928088171b948dd439793ba23aca63406b8a4e14a48b9400b801601ac3634369868e29d2187caf729462a8a154ca352946290a14ccac104f22b120c2cacf04f22b4a005c00b0309085e3bf84a90dbd07166578fc325e2202a0d2c2fd070905e6011865882db0ae41c0412785ce218206cc5b919c616f2052c5e5188d016e2828a80806b325c39a8efc80470b9c0fa9001197e227a005c00b0f6a1d44035868b0dfa003c02d802315de2b9c5598641006a049c55087af01b205b44ae895b12c234ec4478dbf14ee0b9c431850302f22b0c3e98e3d0f9a44dc1de86510ed2)))) (q (q (q (ReplayFast.packedGroup 6 0x2b9450b8abd15362ab45388acb26724ec428287ab089a0b9c662894f0c12234c71a8c5f10c632ac24e95218ace191c9d54e6ba93e39ac80786e7287e546658b8a92a87f1b9c32091210f56253c4a48b451062049a807ca9f0f56403a735ce6b15290e5e1cb9521287d0e5e1cb9518a87f504c07f868b287e547629085bb0b720ec49c95519a3ca504c345951d1c3a50fea8c94c523d2537c613943f26722b1c3208a20aa5351fc57c4397872e5482a92caf70e3e2bfaa91cae50e3e2baa9b0d36115f1511e0499446aa4303fc2e194130d16546438b858b270a51bca35894f168a356c9a0936128f30cc45434397a8f2504c3458396aa3b0be417d94c6872f170c1ee95192a3614848ad83970f2a439496b92b312f1356e6ad8a70aa3712ec38d5519a98a309ca1f8af9158e2bac55b8faf15a912264ac848908cd544e19c8a54a1c34384337550b81e62682a84c71f1df553de69d8c5f1572181c85050358a4203fc38b879b0fea1fc481a8be5058225e2a78c427156d539619d8a3ea6c31b9c13c8ac726c22adaa6cd22f0f7151bea378aa4a98b2ba4562881f95a614143208af7144e27ac4d38ab5084e113427c8d21293622cc3028609116222bc5ff8b9517261954a6d827f103d52be2138bbaa277005489d549f959e2aa455c94958dce2c5a9b0d3611061403e55894df084e403c8914e6b95822a9c27c86e7089a44844a78951168a38d469d8df717ea11d46108cd103e6011c73554918e8e4742a3cd4130d9551bea628a9ea87f50fc5568ae5157a4ce49958cc5159550fe3eb8185053209e4a598ab1264a345aa18cce918525002a17d3291da5504e07f8c690d8a533a9ffca55069e28ea9f8c5870e2d4fb6528834314d14f8e19c8a4ea7b7079402153c9a6563b4a8e7d1cf032e3b4a9e2c38f077a318c4c78a0f13a6071455c4c63889a318a9d6ca97152a2a4ca31929aa16342c452a539181ca4e0a38bc5210e2e15fa94dc6071a2d4a1600e8114a417504c54a47178afa0ec422544f38e2e13ca363d3910aa5112e2dc920b0b8103fe36383e501fe077422586cf0e0619a491c82031692456c49591d90a52121c7fb51d38cd20794193444ba78a03fc22585270a5224ac2908ad10f262a8457d87ab0d8e0f94577800b0d16080c5598669089a474c38e87470e921b546fc81f1250a08444a78d3b0ce9112e36383e501fe002c8e987470e9237e422591e50b7616e40aa814b090e24ac03982051f31112e00581dd01fe1b1c1f28afb23a61d1c3a48df908962bd457793ad03ba002c81a929a8897112c61693e328d14f160ee86cea75b2b0c56885050b862a841c787ab0f7a253c62f88d31446279c4d18597156650bc226841d0846159c2b08cab034629dc9d5c0ad0a0a0e3c3d587bd129e234c4a482e71952037c43086491026203c42d8833109e051437792d902014e9e5a485ab0e164dd29cdd1e5287e16ea461c53501be230a71fc5d71c7d4b6617687ab071e44841db92d89fab3f545684e6585921c8c7325395953e33ac5275391a68e17029c1d48f14cd4e0619c8a5ca6ff2f6c3e9866926b30a4c1d54f718bca3dc29a8c093270143b61eb87f88913024c00e848902b6170207fc0ff1e153fde4a285bb052605fc03940ff81fe1b1c1f28703247219a45a4915b040625141d5817f0b7614a48764dc18e8e370459886d30b7a052c0bf8ff70fd61f426e0c7cd0fd60ca46e08040a6330d1c97852f3950229946538a32a5e329c43208a72a5ab0edc8d152c1868e4172952c38b14e93ae63a38eb8a44713949114eeba3ca395e1ee927c985b146c93e87071f320a7e1438b3a81ff002c36383e503ba1b3c225868b0f3224dc62d893f16d608f48e987490e8e1c7491c8eeb08ce256414f8ad301fe2bc468a8ab5151e3a741ec92d71cad0a7e1f2800b0e8e1d240ee86cf089648e4775846712b21a2c3cc893917a61c7414f8c2d250a19a4101808b0a5205542dd85c329394a163728fb70da61ee40a585c30b794266a4e87f50b86426214fc7ab053e06448e84eeb801614844bc903524fa118c77593f0a4fb123c8f293c522b5112e28d923927fd0a7e3c287ab1306271c54e8a9f14062a4c3cc84f9127e37dc5b587610eb619bc338829f24fa112a07fcab515e22b4c2268af709f2289c4f589a7158a1e6467f893f126e03fc07c80fd18a22dac62d949b08ea3f8c20e804b0c0a2c9441486730c92202a927d3bd28de0232616c017002a30b2135c095091a491437186db04d607bc382801f0a024fe470e8464a493179c91f8fb71f320a1c36e5245891a0a2a921cfb7167d48e61038f988d8f077436350818fea0b0484051d383ba252c00551cb891a26f28e2c451089e2db28b9d2d7064d454e0d681b7026d448e3dc87bd071e37aa883c015002e441c47450a395da2b8c54e94b50dce3fce3d587b896b3121c5ac4feb8f564e5206cc06f09760362741c3d5011626d6294951883bb002c0ee89b512271cc437d89131d064e424dac1dd0d820f943b78769136a1b7270cc7310df62cfa624c7ab1c312d2e64c913703664d1a59fd0e50eef1b740f386688e2b2d2438a91a883bb07745a5800b0eee3514776876f1be91db66a2873f07a63124a7e82ff0ed91dde0058777167d39ce8e2894e8eef2d2c00581dd07a60f546fc87772371350e24682732246) (ReplayFast.packedGroup 6 0x42043208a25032f2a4c5548197109142065538ab90632434283cc0e51539405e07f900f0d8a2b045728a7515da190454f8af90f5e0b9c07f83130b2e3dd42ac834520f13dd6567932526463dd2807d4bd1df603fc5f893909f2b42cc2994efb81fe09ac365880129fe311c2e18efa9ed329ec55b8a631fca25c277dd3d301ca2a5c54a929b15250c567f7863d01a2011c7ca42c58c820b1456a8ab71fca2b1c5488427089a13e46b89207115e2e5418a8cca858b1c7c77d8a97058a2a4a77dc71f0c821ebc6ec895d168a38d462f8d3b227e4e74868866f0ce22ea477d8197155229fc8e2830a9df738d45a284271726422432a827f03aa0bb443388629d632a6c5568aeb280e2af456587af1c8f1414631450f8c0e3482162c31929b509ae07f826b058a1b0ca5e42c59c8e0b141358af128262bb454e868b15c61b9c539896312a2254c6fb8dbf155e13e43ad871d0ff2143c2e18e69a3aa18fa723c0ff04d62a745798e470d8608845394e47a82609ac5788af3058a2bb454e80ff15c61b9c539896312922ecc9f8932902c90b1613580ff14e60b143618c809a370cc45444985955e2afc57894b51f5d178606b8984858b09aca098af1157e2bb43458ae32146253c5a288d3155e109c68d426b81fe0b142f080ff058a0f9413586c30d9b146c61693e10f2909ae07f82c504d6178636194b884d7504c07f82c50bc21b343618a611b3209ac4bb4d99869e291a4bbd0810fe11b36a0980ff0bc20b1481a86c30d9a25dc6cc826b291d36663fa87f11a4e0f64a484977a82603fc16286c30bc240d4366886f0b2e1eac1738d9912ee26ec4fb8a532162294452a844d0bae4574662894f0c12234c62f886319564834a904d9981fe504c16286c30bc240d41a186cc97bb0d148c9426b81fe1e6c361826b0e921fac3a38f3f020e522a135c0ff0d86013c3fc826b07ae0f644becd53002a4d0a437c34314b91b360278a6714ea292c5358a6914da175c27c844d0a0a2f844a7895311a6317c6df8cab0ace18fc1a780d101e606fc0978a308bc303fc2f093f10d9a03fc16286c319091b362f0852101fe0b143618fa90d9a0884775879505f20bec47146cd9dd6524a2f0c0ff058a1b0c1f294130d16178428d948527a630b487887948bc303fc16286c31ed6504c07f82c50d861a2c9e69529270e178436686c301c91b361a18a4e8bc314146138a6714f63fe45258a6912f626fc4fd838f29460ef477d94a7089a25744ad8e470dde1bb42f08c5f1a76218c44788330ace084c3238363016a204a1cbd46d08e90b1607f839727e20b121ffc34314b10b161628a7907fe12c61988a8e87ff0b1455a941315ee0e5c27c8ad3154629e4173844d15d2190451389a70d9608f428d868b07160ffca6d90e1120e243469d8bff11062e7c6df89231c1a526c82c875b04f6194c9738311202e18fa1ffd413058a0e5c807871d0ff20f5c1ec850f1a2a178c5aa848d0a02119427442c5872e403ca09897d058a29c4a3c8aad09f22b2c2268a710d9608f428d868b07fe12c4366867504221e543a482f905f623a48f2848f27ca112e225832c8d9b13e454d87ab142e276c4cb868b120e243469d8bd3173e36fc49193b11d3226c423784750ec2420c2e18b3d25ce0b24800914303222c7a258ca9b14e20b9c3d5868b0ff20ed428785c329b21b349da43ff8e3a1fe41eb83d90a1e178c5aa850108ca3ac4a9842c592fa0e5c80794130d9614b434585970c821b9c2588d65058a2a5c4c789d314da2a0c3d583950f76253c5a2886325b22fd432a83ff017607d442142c5858a1b1e53e833114cd143e9ad9000858b1eac6b286e70c821a2c890894f12a234ec4318901273a143c28882c529b6134653f833114d10b164a78b4517ea1b9c345919f1292223438e87f9076a0b1462481f503f63da2258c97d0dce190407f8397201e504c365851b0d1612c454b8aa9224213e44a78951168a37dc706875b0e3a1fc43fc879b07ae0f642a992a1268e2f72258c3130dce1a2c12c8a9309f212c46cc94da8963146c38e87f10ff21e6c1eb83d923a212c424686c684b31b9c320823d0f5644844a7895112922d1469d8901111a467c5fa939d058a0b9c0fa81fb10c6143c2888813101e21e4437821f0ce619c422684d104b2281c41f83bb18910b164a78b4517ea07cc4a88df71a7638d4373864114d213e4668844d08ea0b1433980471cd125f68079413159e25f49d254c586622a2a4bed41315ca190453a93231562278c4cf8a9f01fe0e5c365823d0a361a2c4be94db120e2ffc5e98e0d2886170c64c854d226e1634813497d86260e5417386410f56146c345871d0fe21fe43cd83b5096215342a985c301a252749da894f054e221469d8863062219cc287851103ea25f2807d413201e2bdc5748ab515fe2b4c853c44d0632250a807d4130d16403c5728aad15d62b2c995952319aa0c64853895ca01f03fc1cb9413100a3d0c8078279295f29eca1fc3451491403e53a88051e864cfa1cbc397206a504c34594c52a5a403c9d7d3af150d403ea9694130d16403ca1f8a95295e2a4aa1fd43f2a6b29aca99c3311501403e567900f158154b61cb94130b2e54b4a9550818e8e4202a98d31d2a5f0054474552d8a4203fc38b879b0fea349c5f283d912f154ae34586cb298a39ae735899713b6)) (q (ReplayFast.packedGroup 6 0x3fc9adc5910f454b6e402879e9fd307cc7f44e239c46527296ad3510ff121fe07f92db0a52149c08c887f076a4eec3fc91790e924b54045935b0cca3edc369814b0b7a061c0de535b84060d14818487f8f560e3c96d91050a4e14a443f8d65075a0d841b1825702764d6c3fc91790e924eb47e2cfc523254eb66b2887f0f560e3c1b1813b023203fc0de808b03a2061c2de86d30cca198c101841b206233242eb9189185252729adc7eb0dc61b742d58fb7031e06b40e752dba5b60ed43fc935b275a45e43a492d4a7770edc51953ad81fe052c0aa8eeb1f6e022c3ca81e90cc94d6e1da87f90b76170425685f909c2061c3a4879525aa06f40638118a5b721fc6b2838f0f560d8c09d92da90ff1eac43f89550bae527296dc7ab0b76170ca4e894f11a6378c664850506624bca95ad00f150139ae37386c89ab70cec545465394e6296c1a48a4086cb194c188430986122ba4562836501fe1e8c9c2881f95e22bdc346858b103d310e27c8aae86130c2438b858b1a820c241b287170b16310c42485d71ab6253ca2194952569356e5a28d5b068a290c4188a3698870c245358c43268d0c261b28309153a2bb45718acd0f562612184c36506121eac54a8a9b1bd65462184c3650612190497883ff15ca165c735869715590c261b2935b0bae52744a788d3168a4b6c3c793ad153e2a6c5338bf5061214d29d6c2e71ab54d6e2cb8abd15823d143468e6aa68f0d1451c52db8bae52744a788630a0a527c5654f7b8a423dec4bc436598d20d92672c80521c12886510878b1c49310e07f8c0085330a6455e436599ca0d94539834514822fc468d436599ca03fc1b28b4194f20d146008a4686cb33941b28a7b068a29245f8947c86cb3394290836501fe2d043d18c270bae52744a788d30b162114424902b137e27ec5338a69077a4d1a5a0cc27152a262c50589cf157a29ac17383bd0b7604ec62192db111e21fc37886f312b625545a0816499cb33947e4d4b51f9133966728aa3158a2ba457f8ad3265a29e432090838a0a413e0b2851712b533962cb8ce5184e2a945638aeb1fca29ec17385d7194619048804ce5a09e175c672504f984e2a5455e8ab9202e0e3c30385dd0bb63b8c3798d4d9316282c6578857158e5194303816512b6223c4ae8c5f077a51948f49461089a1e3c827856899cb309c67290830f1e42221b2c36501fe170c7e48c011a810d9607f87a31a9a170c2c58365153640ac53343659a9a162c2e18597109240ac86880e514d229ec53c897b137e27ec11e869106ca3b4a9a3c38f03894a6ea728a86a39f0cec54741c58d2207128e2ca1d0ac143c60f386e09eeb29b47ba8a789a9b35342e1901721060b9c5368a7114f64a6c5345089a39e4f2434893c4a02f405c54a502ba91e43447c78c27293a253c4698845068a26dc51b89f30d2229248158ed2a107405c844901726aa43c45749407210543c680b90f1233f2b4c9968d17156943c61de9082a1c303fc3cf50d194720d1453550b38676291a858c33b1475422657f8aeb1fca2adc6138f958c82109c7ca5083a39e4f2432084270d223e541c78505131e283c4e981c4a02f2b145638f7515713f2654e8af1285e2bca7ccc2e108d53dd63038ed29d630d3c51c4d4d954a33969d68a9a86b71a7452c426ba65a505a07fc0ff04d6065c28d81f70bca1e6c2a88c990a9a05f4598800e832f09ac07f819706b633943fd8fc899cb03fc1ad819704d61fec7cd83e519c90d6e13580ff032e33bc3fd87f505821c743458eb10d8a40d41ad83db03663dd42e18f991a363534a3c9533202e14148415017a02e420e1988a82a02f37041988a7e9a9b2b3c5588ac115ca109ca6d8d4d19d13e665398a7514d629c45368a691d7714146e0c44d09f222ca1adc0ff04d61fec6778ebb06b61e4c29485271b813aee07f826b0ff61fd41ec86c519de2d242f582c10e8e2d545988e971d76022400a919905264eea758ceb10d953dd63fd8cef0f9a1b4c2de4eb184d6372c0cbc26b01fe065c1f284cf0a421c5c3cd8f9b06b633965a482931f31208e08889a0899f1afc361868b2a5241e49e9871f01ca2a5c5278a93089a181c27c8ce48553427c48f8760832f065c13580ff0b2e3ac42ac8f750d8a547438b85c316921e6c2c593411092350426788230552403e535833514713dd60cb8c849d63065c07f868b1d6208f436282c51c8f2a241988a72858b359477d82c515362ab45758abd15962a1c3d783c51c8d0b16162817928f93bee54f8af915da2b0457287af0c823dd2758cefb2979065e07f900f202e0c4c1358597032e15642908bf10e2e1e6c1ad85c31692133c424ca71068a28fa267c823099e3502411ca7b156e2b1c524850f884e13e406e81c91815133e0cc82a9809a0aa419bca69062b0d1451b42a98e3e19043a88427144a1b943e784cf042230744838b6b1772257c29d833701ba0aa20ccca6b068a40220cbc1971d622b8a0cbd0170d16065c54e8abf15e629cc5669329155e141421384f902ca0d144ae89611482234c71a8c5f1b7e14dc18a8476832f1a2c320817915aa2adc7f28ac7089a109c27c8d711166481c45785c301e62e548f28ccb1fc2208a0bcc6410e3e42042878849032e1bac374842709f2066454b898f141e274c3d78dd912ba256c5a281788a1f29b42878a689093) (ReplayFast.packedGroup 6 0x30f25fdcbfb14e629dc53c8a7b0bae1eac398949d129e2fe46668a7128161bec61e905d0ff12fee1a382e701fe2bbc5688afb0a0a175c8ae87ab1c46253c20d8fd50c82415c5734bb7aa3e2b0a433c0af1ea90b16880949c83330d1c51840b581fe02d45fd82c50a421c5c5dd858b1092313c9a08199153a2a5451a8a6715261c7c32084f9039203742138a2518161b942e185b90b761f4c9b38cb283330b1438b858b1a82219c1898bfb016a03fc16287170b16313c9a08bbb109215642cb819900470cdc1de871f0c82289437584f90d1a1ebc3ef8bb70046257c4b089bf13f628c46fb8dbf03921d8431f863d1c1e0b247e690f280471c7c3208a250dd21bac213868d0f5e1f7c5db895d12b62d1471a8b9321923364011486797f602d407f8fc9058a1c5c2c58c4f26822eec42485590b2e547407285c3169208f41368d411aca1ebc38f86410d1a37644ae895f168a234c69d88631bee2ea460e939d1f0e35c419b8427172619540ea86e9197a219a6b8d00f0331313e7e482c50e2e162ca5742c597f602d47e482c501fe2eec9ad811d189e3fa40bc8a9d1336277c55f8a7328924ca45578ae30f5e14141a1935309f2109c350895d11a638d462f842b0a6e11dc8358d9282f33fa438f8179157a4cac5568a710a0a375454d87850ded05e66b78178989f3bec53a4bbb8e06198c9e48664858b3f2405a80ff27a60b143818bba858b3f245fd8af927a62adc27c8ad515e6113434b823d1fca2b1c5758dc1058a19042138d710b86481c45791e501e62e547f08c4e9f770ef46ec8fbb0ca141463c985290a4e405c9ed820300820caa80bc527170d3fa65668c8302f22b2a77dca9f05ce3bea6e0cac715f22bac56a8af31fca370455b4f7b94860d2452e4bfb816a03fc65c478390023dea26dc5e90bd62d245fd87cf051e1e0c26d84fc9f9302d407f8cce9ef713cc386855e9ec7215c0a24f478d3a298278ac7f10fea46e439f8f7a9dd714842bf86fb0f2a199406381e92a050c26184869d0d2e2972184cab10d32294205ac30901fe1e7c78a8f47061202d42908eeb209a1e5417c89c5256602347bd4f47816a0c2429080ff1dd61e545c381e90602032c0638bdf1e83118c5d74f15883e2012661c511198538fe38f869729ed107e71f841e9b6b0cc4519441f8df6198c3328283a71a41420d1c3311b69049e372875a816b049c5628ad30a0a2bc44f589a715460c24325859714f20b9c0d18aff265a4d549fb816512ba256c7ae8c5f10c6223c2ec80870c8e192432880b50505068e0938aa314f22b145698af1144e27ac4d3830901fe31a457b8f1506262ad40d185c323ca2e1c826892d04063d8a0d1c69709f20d1407f8cc50c0a18240d187851e8223c4491863f038e107c20d84230cc61b943ad8cd10e4643727a0c697089a14144698c5f1a762d442b38c4502021c8c7a341a38d2e13e41a2838b05ce068c44888f1124618fc7a083b507de1fe438e87609e8313e41c582e706c2095c1fa91d50ec21b9470d41a391a6068c7f48ce89e2b049c672c4b114f1107ea5b8ce8824f0c2407f8597024e2afca5a8acd2802254c6df8aaf19ca2bb469f84f90c0a1824566940112a636fc31f894f11a625544128949111a25446fb943108362a743d58a1b13be29cc1738b510cc61b941f683f5276a107c9208f1499cb049c6348fc89807214c0804127824e33940938d4d061203fc6014d4da8c62a5c552946b0c0e253c62f910c9807165c6a685d71e8229b456a82e7077a529c9da871d0df6300a7a0c5d728d6253c4698e69a3e246226a6c38f184e2ae45638a6b202e0ef430385dd0bb6353460b8ee304ea256c4478c489c7f1bec5ddc6630cca4e34103820323b1049e07f8309285e4f1409389831406518c54b8a6715262a7c22684f90d2e2eec20d84230cc61b94581894f12a2254c71a8df71b7e11d4668819f0c7d068e2268505110a317c4318311174e159c323864901ae068c7a0487f889a14143d5949d1c46253c211841d11a6317c6558ba70ace068c9d5412781fe0c2443f942f278a4eb408e87ab0bae52744a98dbf129e317c71a88d3129225441c7831301fe165c0938a6d1c7e14a42938933170e0d0c1018a549c7f1e5477582f905f624ca093c8451bee175c325850523120e4c20d86630dca3edc0b18e3f2826049a0cfcc791cd1049e422888d0bae1eac534812705ce2d443238649102a003440b885d114e21ec216805d09363d54838819f028938fe2828393231221142eb87ab14ea2ac499182e716a22e9c20e85671c7e18247a4c1010c923d22a17c7ff0f3d504e22684f90d2e483423a8c790ec618fc89f8e69859a4b9a43fc6c7278a0c2407f887f023a31a4734940795064eee1988a6c9cd31eac2eb949d129e234c28291890836198c37287ab293a253c62f839312a636fc4a88df7277629d453484f90d2e39a29ddc33113fe29fc54584f9277521fe9e283090b2221fc3d053c595720c2407f9535275a1e7c3ff8ac1154e1a5c85b811d14d6113454a87ab139e282c9dd85c323ca2e1c9e2894f16521b949f0c66327934e34878d45521e14f160f982e7071e221471a831108de0d0c068841b14a6198c1018fb7126214a408182fb029e033a9ddc697089a1eaca4e9071129e254430286091c6a2f9c23a8723107620a41a1804aa75b))) (q (q (ReplayFast.packedGroup 6 0x317c5d28560a107188430f87ff0c82420c39f877b07ae0acc93686bf096949b63209478a1071ffc00a8019002e244c4744fe98c42187c320878b0f0a17ec55e8b210e923fa456287fb0e06420a7f4cb211fd22b043a48ab9216e2a9ca30844d0d2e236c46f8bd318a22ca423786e508364ef4a208b4c9fd334d43bd4031832e00c45668abf0a0a2a742fd8fe9209e2bca7f4cacd0c42187c7f48abea1071fcc9ef87cc9fd32a742828fe115e23e3e3fd81231a4e346a590c01500324eaa4d6cacf28ca49b465f477b8ffe1cfc3f94031832e1dec4d6803115462c842678aa502f22a7a590caa30c3e18843fd91d10662349c53e4031832e26b4590877b0bf600c48418f8f159e2b542678fe89f1f14148278af9156e348457584cf899e2eea018c197135a2c843bd85fb0c3e18847c7803115a61fec95083311a4e2a0a018c5050b2e00c49e28c6d0ff61e7c733868b279211346d6871d0fe60f5c1a1902098db119c57b8d15156a505c1eb869711b6237c81b8bd318a2526c826841b12b231b29e2c50509621fec7338309266611346d6871d0fe61c0c87283da903f0ce45284031a78a207c3fd879f0d1600c49e48025974e317c47888df18a237dc2268d2109f2331450b85c30baa1f3423a863d0dca009466853c99a4e246e00a8019002e246a018cae51562109c5d38d170062236a40fcae92a56207c3d153c5a98a0cc45438d2114fd3e3e0cb877b1f1e1fec9bd53b59a4e464a9d6c33119d92c862fd8ac116422b1c0b2895d1c7f38fc5534b218ef62b1455c85fb0ff62c8485b8aa7089a1a5c7338a53294a0b3c3cf83e505521c743f983d70e061dda590c7fb0c42187c2338b210f9a1c2422089592a66349c00a93ab802e24c2590c6210c3e17a42f585a716921104598945326ea256459049ad832e1dec2fd89ad152e2a8c54a88010f062a6c8868a9311b6109c3488d1700632ffc0184d358df643924d6c1971a6a1dec2fd89ad01ca1b1465c908395a6420c57f49ad8ffe3ee40cb877b0ffe188430f8d350bf626b43c08f6d0bf61dec69a861f0c421ffc4d683ff0ffe311c2e18d171a9f0d0c52849ad95a634545748ab50e7e109c3488ba70fe6236c15982b917fe353c10b48c7918e26b29bdc5910f414c462e18c46851f0a3c3bf4d358ef634d456247838d7e1e0a6f6c78101c934d67a88781900238c23bdc77b0f022a5c3da87d5a8c617ec3ea8a9e90ef2d4443b47818bf61e043bd87b50bf634d46f68acf28ca506c936c9531b7e49b26f6c7ab05ce1ed42828861113e252446d8ba71d9534d630f87ab05ce1dec2fd8ac1157242dc2338aa720e2113434b85c319e2140c3ca9533209a0be449889f112b21b9420d8d352241353600e801f06012ede31e8d7d22411dee3da877b1a9a187c31087ff23a21cfc3f983d728e91dee2fd877b0f031e045db87b528ca3b4c56a47818f560b9c2fd8597158e282c55c898b1da6059477183bd0b8612942ee895d12b6218c5e9888f0a0614448e28129027632bc2df885709be05140c8862e8ef7187c310877b0ffe1cc43f98913076a0e3c7f08505141e263c4e98acb038a2aa23bdc7ff0e621fcc6f683db056612d436294a4896b1dec25a87809bdb1cc46938ded25a62c825dbc5051fc121fe4ad8dd887770eec3284197816a2bbc98886411542279c51189a315a22b0c0cb859717f62acc9a287d70f6a175c5db887f15e94d9e06f85d90a694d6e7959353167a3f349aac0df0a694d4e37581fb17214c4605a8ad1158614145508fe1016a2bbc5688ab3089a2b0c282819715f64c4457a8697268a109c6d888b117fe2ee45c9830d0a6d4d1657d8bbb15cd4c462cb80b51542372c5fd4ec98a0e3b228dbc9b1236d49563eb93529d5f49547574d518e0635420afc01b02bd23663d688d89047006c41152ed8c3a4dea943c09d250d4a0e1eb9282a5cf1c2c9eb52c78d22536a90dc5072435467617d92c6a32b01848ca4ff185f64672644d2fb1911338e3a08ce31a0230543f8862501461a2405482b90dc6439425791bc9d93009c7f84633813a18ca0cfc7ad1d9105be5cb816e804b00940cf51b78f5646da801c15920053e762828f9c974b00f45d24d1d8f6a347292ac5212819057e92a815e8abb18542ae463588a218d27ddc7af1f75208e17d88229ccb1a3473249018d1a240295ec4e1262101a600c8068a50f009497352838e9a4af292dc26924b5465e2ec91969b2719246c951078032441a6a1c61f1a8508563498214a483007c9764bcb8f5a2f2a90dc7a9250d4166350905891eb007c47a4e7f8b8a39fa903c61b243543a61ab90e89f2732247c9403580da00d2823c749208d47fea7e8b64a3e30b9ca154b5596aa47928e2c7ab2689466e0dd93fca32b0a5c941512d8a3647fa865c589219543ce1ab9510912f179444b457389c615ca86ec7d726a915e62bc9194a193103c8cd4061852e0182807cb3d195e2c7c6c9880a9fc30b9c2eb87ab2202368a7eac4f10c6d3f26475822507ae4a62319c1c30c66471277dc6091b83070c31c4d938e4608643384d718e422c7a627c3c10e561f9261ec641225a33325fdc9a313ce2bbc5618ad114ee2bf4a12850505ce0e2c3d783bd02ca25744ad896118be218c4478dbf1fde191c32493891e3e408c80288e685a30b441fb4bb7816a2fec5db4c0b8df6) (ReplayFast.packedGroup 6 0x253c69d83311502315c10890a5184118ce32085050d1a36b422888f1124625748c38c4f220620ec84a8cae830b230c3d393c10bae0614571932b2a46362487f41858f4e0614566898515d90616319818491872bcc56389ef14563f945758af90bae0e74373868d0f86253c5a288d31b1a230c5fa4811861a2fd238ac2e5220112fe1ee951a85c31e5c01282e108d7200438a91a685c31d443cb80251f1631b425f89fb12f629cc5368a6b14e229e453d82e10f4e11ac60b8a65076a0bdc2468f991c7605647608380897f31b47c584bf15d22b14578809501261e5c01284b105ee3fec8cf44bf9f163da43d384bf131e283c4e9946516722ae225fcf8b1ed21e9c6368c67261a12fc3a888109ff7170c80e8f99891a1ccc8fb8b83011d204628287a70bae328c4a7894911a610ac5d9881098cf3e2c7b487a718da1e5c0129533091a1ccc17b8b8323ee023c71d81590b863b04651838112920ed46334c6d9f161d443cb802518da18bc0dc81bb17d63fec53289fb12f629cc5368a6b14e229e47cc8a7a9ff71e5c0128f8b18da18bc0dc81bb17d617ec7fd84b0a0e30bfc7518eb71a52033a7fdcf690f4e3feca328ca312922ecc6328beb15053fee3d3875120e249b428287a71ff541c65f5953298db3e2c3a88797004a31b44fd897b14e629b45358a7114f229ec17087a708d6305c66a8a65076a1c7417b89b51fd33b748fb891098db3e2c3cb802518da2bc45628ae906622a3c17b919f23ee170c5b2892d0b623b747f48db698db3e2c7b487a718da41c44c78a0f13a6519459ccacd1596328c320894f168a234c55484270d222c5c27686590de62ce2838cc6d1f163da43d39071261b4cac936d3391946253c844cc5f224941c628287a70ea23fee31994b51946253c4a488d308562ecc5ec8811a3122d4460b8427078220427f4c15729e93e3e3f087dd076a1c7476e46338c0e175c28287a71946253c4a4895311a6317c2158bb31b7e21145a88c4f0c6e18cc31c4c6d9f163da43d38797004a2ae455f8abd0c8231b417b91f71f1e256c5e98b2919461b942e18b65261a344c13483cf29e53e3e3d38c1719aa0ed438e89b51dba24c2636cab90c0e1e9c5408c6d05ca11ac1df85c312ba3dd45b291e510c61b9498685031a260bf478e4f6995e62b1c56a8aeb0bae19047c78ab7089a109c3488b61283a3da446788d503e61b145ca8c51199611cc108804704a13e3e56385d71946253c46994f126413e2e3cb802506ea1ffc8dc8c690bf61884a1d8d15002a048c5908017254223a49868d1712353dd63d38ffb16513cf6246944b04e5204630385d70a0a43fc4a7895311a6317c6df8f2b23122fa41c98b971022543a78ec09102ae16ec2e084ad1d8217e41c2818b2006388e2478269011531b655c8ac515022b1c2358c6b21fd2fee0c28aca943b507c547429985322b1a4d6c7ab0f5e2bfa473caff26c22baa42dc33914c50d563d782ed1e79065e2eb8bb917a60d548c44025832e009453b481d969216ea267c25504a20ac411d44c38b4e2d243e29452832f00940cb8a72871b19147888813195e216c1c690231039065e0128a67032e00942618a6b11ce133c97844c3816a17ec30f862112f627ec5368a6b25e240b414d84c314f21fec63644c38c921e2c3c2838f0bae1ef44a7895311a6317c6df8cab0616158477d80ad1439065e0128a73004a299c012819714da130c2828a7b0f5e0ef46318a688987130c05a89ad0bf6187c31087fb17f6349c8164bfb94da29d453283391496399c5348d2114e126b653c80b50bf6130c4d680b50bf6175c28287ab17c2253c4a988d318be218c6df8be9231232ac1c9907505ea0bcc78f86391016072442380e0978f35f469f44c3898637b4473ca7b14f2175c7ba44c3816a187c31087ff098640b45e3877a898702d4310861f0985231e1eb877a89873c748168a790ef61eac2eb905d1aca0b120cbca6b004b009457784c30c822b9c5508ac315a2065c2fd859717f6187c3108d450e92231c5508e2315f5130e0128ac315a2141455081970b2e2fec7f0861f0c42351457d84c30e92231e38193bd2882456c495904d26dd130e0128ac315a22a840cb8aef0b2e2fec2828fe115f6130c57a85fb15ce348455944c39a8a101e39f87fd118d07865cc8ba680631a5c6224025832e17ec2cb80310f0a1e2c3c6802513be2afc4cd8acd153a130c1c58f8b15e651240b2919712ba256c62f888f1fde15841b18361080e401481181e111cd3e2e30f86211f1d130e0128acd157e17ec57894b1153a266c3c587851946253c8388e2311a6317c2b084c3166905e63c5878515fe3e2c57b4025804a19043c587850bf605e454b8aa51536107c54f8dd51525107e35f841e8fab1c0c7f381e70db905e60128fe901ca19043ea817921071b0c5dd417995d605e457247d581ca1e143c58641100a399c3ea4fe9804a19043c587851fd21e0c3c094fe9fd30394362841f0fab2ba4575933921110096310861f0c8217ec7f490830faa1fec0128acb18da4a82012c7fb0c8249b463687fb0c822b943cf8aad0d160092936c0150032005c01088e90e06246c3e685c3198931b6381874921ca1fca3ead0831fd2188430f85fb18da1f5454b4c6d935a1e2c9368c6d096149b63208e238f161e142eb949d1c4641c44a7802b11a6)) (q (ReplayFast.packedGroup 6 0x29fa58ec8d30bae2d442828c5f072646241a288450f2e009469d8f4908e610047b4844d066219d458e821118ad3da63258f5704262942200c44f080219ba7a4c8d316a21e5c01286c306623e6c58ec50518be0e4c69d939914fe18246228e9d083a3d22135d0891ed20b840438797004a2c74852808704d60b82852c7b50d16234c28285d72312106c8288f9f23c62be499291ef1f1d2c768448b1c84d7317c282826aa12b08447fd50899ed20b840438797004a2d7471f9089212a1a2ca178af6a12b234c8c4841b20a20c22844cc5f0a0a399c3ff93230ace03cc1989081a4022a2a7b4c8d305c2021c7b48a750f0629e480ed08123113da6170908918be14140438f6904d7407462f826a9ed3234c3da839d0bae462420d905123c62be47b487bca1131e5c0128e3f0f2e00940438d3b18be45dc1988a8b05ee0f44194932301e624ea840c41b20a31afc82b504794f6181c6528a68963b021c1708c5f0a0a2c7480ec783264a429258ecc5f0a0a09ac36188d30a0a175c8c4841b20ae478c58e8af89c7f29d41ba87ff237240b4656c62119030f543fa4be785ca218a170c0870f2e009455f8a6b05c22f9c4788923129e257471f87210e3e2b1c5ae8c81158a2c0c65685db0bba273c505898b154e42dc66892050386182431e4e3f85c238fc5298699059e42dc3b04c8196ba320271fce3f158e32b45ae8c81216e1d6a71fccd51c7e2b125f3c797004a021c55f82e114d638d45f38cad1ea21e5c01286c3157e1c7c5638d890ea22a9c85b844d08ea11bc023841b2532199c0f2823b1f3741446a44e3f8c0e42525f3c0870f2e009455f82e117ce38fc5634be785c229ac5ae8ac5190232b45f34ccb8bba176c9024be79a763d443618aa7216e11346228be70f0a4b72656c697154d01ae0358d4899031b946c48eb9130a36345904b5d8ff613ce7cd84f324c511ce37684f70bb62d743ad42e194d62b04170871d0df6302c77686db0dba2c8471183310a520ffe6a48a8085c33d445608783158a0b845638cd512b62f4c87f85c31d9a1afc3728331150227c48268665040624c2170c3750ffe46e44c28b210c421fd2043c797004a0b84823808713f626fc4bd8a7314da29ac53892f114ea29ec34685051ff2181c6d683ff11e23c7c31943ff889e11444bd89fb18be34ec7f78c1d01e608445b68ffb14c9021e1709047010e1e5c012847315d62b8c995952307fe42244ae91fd0fca2a1c1da82f7171a4c4c47591f706520c9c5a4848711d2508c80e40fb81f6204a239d08105c2411c239898f141e274c5668ad5159e1904346871f190213e451286e90dd60b1c5a28cad19950b1e47889230ec20b241f7860d0c162c7c163920487df257449188f107de18f2665c42709f21a343208b4511a638d45c9847703ea32f47e6882b068a012a640c47315512f8e2438f171c7624ca239d081208e11cc6658be3190144060e1863c97c72bcc303919713be266c11e8aaf09f21a845f188f1124625748c3863d03860fbc3938725140a0b343758cd087df1f941f7876097c7109c2828b4511a638d462f8be30a6e11dc83580d7009620a4788880b03ea2e4a124c2491679332e32090810a0a11cc3468811208e1e5c012910111e2332c303871f232e34845cb89870c65332e32085050d1a20444d58a2b156e348487186050c1222c44578bff17722e549ad8ccb243e4b1a880c68d0c8214145a28e3518be34ec5d4913f1736438c55b8fef12863074079844f04222db47fd8a7ea1c711346d8447385c211cc4375087876a48cc17b8b8d262647dc5a48709090e3c5c71d802088e70b848239081264a465c5768641143e267c282823d21c623c49918d6f156215842138fc111b6237c5ff8bb918a219545c98be308e609fc843501d84524072871c50518be42966528ab0a1030b848238abf157a2b1c560868d0e3e420284ad1fd0fca2a041da82f7171a4c4c8fb832911d62d242438e3b0081411e0438797004a22663fd87d991321f62408c03d007200ec87147d98fb21f32043c2e10f2e00940438a7314e229e453a827914f636246368185918640b2043c2e10f2e0094408818515a62bc456289a713d6289ca928ae915ee2bfc99685050c821a348cb8dad0c6611442278c5f1a76021c60e80f316da084450e8ffb85ee0caa7c5d0ff1ed331ac66a481185c21e5c012881118da362468a88c387aa3632408c2e10f2e00944088c6d1186363489d8d899b120bfc0ac914e9b1b055c6db8e8291870f4c9ab83d5003254ba408c2e111861e5c0128811159a52d4576839d0dce1f0c4a788d32312109c55748119b1a1b9c408894f0bae2c0a741c0910c421edc7414811a93e175c4698b450a0a204429a4d8d959e52cc1ce8d8d129e1f0c3728c6d1ed23e2c8838f998e92445a7c5c0910c42055c4da8db700421ede24787b69ed30f4c1ea91069b1b234c8c48b6f884e2ac2461c797004a2af4560839d18da2614461894f2282170c8ff8d89164218840ab91e516dd36263a48267208e2ce624786e291871e5c0128abf11861e1c34686e70c822d1462f8d3b1c56106c59c4c6d8c3e45e4246874717064da49b585c107ba546c633c37b0dbd2ce655f8797004a261459c87f9136a1c743a4866f1642110c0ab895916df36dc4984b398bf651824c2c3d316dd230e3468ab91656) (q (ReplayFast.packedGroup 6 0x11b66c491791b1a4a82170c06b14da2b340438797004a2b54170849d0e3a1c7c2368ace893b2b4c55c946521fe253c469894917661e9c4e98a0f131e1f743ef85fb0c1a182c1da83bf078226d458f8a8316a22aa46a485030a4e14cc499841d03a6203a170c06b010e1e5c01287830e060b8449387c908fb2d2413093d727de10062d7838285c31c0c4a289f117c6498a0c2c69722bd01ae0438797004a0b840358a73030a2d746c4826b07aa048c30f8747248a12343f886e3170649ec487426b9b1245e46c68122830b14143cb802515e609ac0c28af1296a1e9c651894917662f6460b82ad0951061638e87030db61b742438261030909ae579826b15e252d47c5426b8f060cc454482f70e061e548fb904d29aa16ac243926483430ba47ab406b8f2e0094043806b04d61c74170840108fa068471f8331093a187c3108d890963022400c8d5323464214468449d96f64a3454541a18f2e009438e81a10662362424e861f1e6912766c487f90fe20f548169245091a08620d0c797004a1c740d08a6505ee0f448268fe88343175c282849d11a638d41a28b510342028404e910f0ea644fa0d0c49d18be0e4c39087230e3a06842b285670bf611349468a7e83430e7460481c31df6068447788f917a620943ab8b02893b1c84391871d11e2253c77d8b0319461d543a986ef0dda1e1431f8637102202740e385fb163e4a344bf8b3c88fb29e438e847d09610d666288359107d11f617b83d1209a47dc76e892c88030b843cb8025010e01ac135840108fa16dc53d8af9066212744a788d3203916de38e87290e5612a47fc86fb1816414477686db0dba40b458c8e23231642fa254c7a70c0e175c28290ff1a1a253c4a4895311a6317c5d98dbf16a20e4c7f78c651df62e5c604447d8f2e0094043806b04d61c74a92846d8d7e3a9c82886fb20fd10063a8871f100a29ec7338f5884d71c7438186db0dba4e341308269169908665c181e38dc64da44874185a4c625a2035c797004a021c2368b5d00d609ac49181e3149638fc34c8ceb0dca362475c818483c71e5c012808708da2d74035826b129e248c47882e108020cc40f1868b285e0c220f1c44d0a0a12a41ce85d716061ef477d87850f1220448568c45068a1814483890d17722e7c4328be926ce48348c48b51195611f42b38b1d083a0404516884f10a62cf4407883504ea08640f144a994c2242c8bb8af688db09ac4ae80870f2e00942368a7b0c0e33543f284a914f20ed4532870305ee413498991f71e2e2442236c08700d60b84135895d12461e5c012840108da3d6466a8f4710e5127657f8a91073a175c58182f70f7a1b943ca91f3237612342db85b11b6d11b63c1849d061213e44398761059e298a200cd4f00d70b84135895d124623c40438797004a01ac4fd89bf12f629a42008b5d1c7e29e434b84f90bae1d6c31f8efb1a7e1bb40e38605163910065348a7b19aa21cc53c8697093901ae043826b12ba23c41708797004a01ac200869708da0cc4452493b8dca2c0a452c6c31cce1ffc7cd8a8a88db1a5c24e83310a0a22946528b5b08d9229636186071f362a42236c8a50bae46242368636914b1b0c7cd8a8e893b1e0c57c9325210e1f92200c26b129e021c3cb80250802021c135895d1d3a1e5c0128a7f0d863e6a035c08705c209ac4ae894f124601ac2268797004a22945ae8e670ffe127446788d5172a316c84f8c511ed219d4823893b0c0a11f41f58b6c893b0cc4282936717d21134823890d173e219423e849d07262e9c2b386050c1203cc8408b1d89f22c72823c44d188a19d43c2821118ae492c54744db89b6469a452c87328fa1b0c3cb8f9b004921ce3038085215901ae1708087047a09ac4ae894f11e21e5c012806b023a100445288cf172a316c55b85050726181c7f791030ac21f745cb8c4f0fca11443c283bf10e522963cb8025010e0b8413588f1129e257403584011d3a2adc30387dd0fca1e141da88a511be2dac338821114fe3d2617b8326914b1e5c0128401156e181c6279103023a141432583931e9224345cf913f1fde1584228844f106a20fc42988a50202035c5a885370baa10b27a4c5050726047411e8e9d156e181c7f791030ac21f745cb8c4f08a21e14439c083106a19c44398853043e001c0804e9d89522ada58ed2050ec1283657f932d23f910063618b5d156a47a458186e51b123ae4332891b04063a0a035c06b275909ae62f82e10a0a1004823826b141a1a5c34c8a5104d6283434b868b010e1e5c7a48024941b34ec7b482e10802317c71a88d30f2e00945f48a0d1a9e11345d38e9d08fa19d4302860716393da622791be941b0b844698be9080234ec62f8e350f2e0094506844d174e311474e847d0cea18143038647163b03cc1088b6d1ff62a42506c797004a021c3618f48880309ac17080870f2e009458e84010d2e29a2200c8d316ba29e48c485d7195625ec4fd8d3b18be10047b48a4b14d211345d38e9d0cea181430480ad14193b462268ed09ed334ec4698b5d14f2462420d85d70d8629a427c8c450f0a198c37294d8963b1e5c012808716ba09ac3a882e1163a3da434b8ab49ed3289c4d38d3b18be38d42828ab5282e526c2268e9d0c0a100433a8b6d0422315c5474b1d84d6021c1708797004a1d4458e868b0d2e0c247a4c3311f36) (ReplayFast.packedGroup 6 0x285c41e4849808a01042c24399a3062392170c10b121e3d82078c3e12915020e16b822904a500d65788ae90c8203c2011c06b010602d42fd802305c200d41cc8c85083f1b146004399a95e4e1486e8ed512b62f4ca3585d721a100d60358083016a187430c8023100232e462386c51692169c01a93b685c3107c0358083016a008c4be839901064d2c035804f05c235044248fa9279a175c81543998c3a186436283990f4525f640086fd188e1f3c5a485a72321107e041841f00450b862c58bf682db05b41c2408381060b845ad89ec85c3008c235806b0106013c1708a290c3218742c587a30f4225f43b78eec945301ac2c585212a3a15f42bf83dd0762042497c85c102a24c2a26dc1131aa5020e01186c5010601ac60094ae843714849c985c081e31a445c9408396b6086c01186c500d630046a086c500d6300495a806b0d8a300426d823d0ea228a42fd93850bae020c4ad896117a636fc0784a298ea201ac290951d0b864e14041895b17a630dc372952721fe462c3ca4083909219046378b570d2228a4a8686f3068a27ec4df897b01062992637cdb51461136e40084da96b748f40354b57868a29a2440c94f194503c60788638843701ac011852120a21bec9c68eed16ae17042df9501190d03c60e48a3121fe291a062ca8f19462992034c68d1ca2190427c8185084e2e4c13d84770c7a08fc9434023804601a499380f1018a01a401180b50bf6086c4af8df72a523504184871f01ca3172078c02300d24c9c011806b01e211f63658c0081e301a40628023016a17ec10d933312c236fc027806b2a52529469f80f10bae4cc2078c58b09f234fc2e1863d037e04e409b810501e206244a2421b9e6227f4a1987e48047031410d847d1102086c03580c5016a17ec03488e708fa0a6411e93f512b62f4c0118eca880b428c5784023880a4d046a086a10045239e4028d6a91032a944738af2880b2b8ca918ae5110228fa10dc0c52106086c05a823d00d217ec2024a2d86762922440caad2122072427c8eac880b52bc95a8849268235046b780238046101210dc0c5016a01a42fd806b0b163004763821a90870cc4535421b8d16047411e85590b2e086a202c71f15262a6c53e842709f219048fe83ef144a258471a86e90dd636fc5ad84768437538c4408abf1316273c9058abd15822a045358a950c82214438f87af209e086c7dd8d77080a02ec42148819c8e4e9438f8a2d13fa25744af89611c6a37dc6df8f87110229a4538842709f23f0423b827b16b74a1c31e488186621c7c54389c312fe220453f4a2d8e3e260c4e38a031526299c54d88818c822202034c06b145a162c03480c5272128b6516934c80d328b4402806b018a02d430e86191cce01a41148b5b0aea1e8262eca931216293a5fbc10b17e3208c9a14b5981124a62516c0c500d628b45ac86cb18024e425f1ca4f16f30d3c51a4b5980d6031405a861d0c322d641ccc57507322d6e195832d05f20bec1f082b905822ce40464b5980d6031451680b50bf614844b487a316b22124a5793411a822d6c34585210e3e19043ee895d168a34ec706866f088625642c0879506423aba5adc7af27052d6608592cd0b020ae416083b10dc528b605a86190e062eec70e94d307ca0be42d38669169a0a4c4a24a0d86122bb452d86af155d25a630c861d002e4bb2493c2f7079a34aa408c331097b0ce452544478fa612f493143ff8cc61f4c2199262843317ac5a48bdb1d51031603585210432031414c8811088e294c19c83fe92230a4c107446d852a083a062c0c504321ed40358521124e11b404c891092ab0ad412949118a4235b4a63446d8f6a1484247846d0dca12fc8f285bf0bf654040a882670dc60b04499837f05ee2444a574933852e0eca24ec2970939249e06287b5100a35ac03549118f6a23244a48bb327e922960858c6e888312e422040c580d622940628f6a85c30bdc5f8810b1ec218642d889a0818b1f642908795018a0bfc17e82e12109229610c806b114a4e14223c4470fb1133e3e49263090e38ea223c06b043248f4290879505fa0f2c3cd804d099e24f4106806d0e164f5c2239231091a44ac129490f81460caa468c04100860caa452c23d023a20445748af114f2269c57f8a2713d62bdc320868d2a4a2ad4440c42709f2289437486eb058e2d144698e35172611dc0fa804b244e32f2408c58b0f4238741e5c52105fa0bfc72d80c5891e031459887c5213903164f880c51b79086610c880500d648f440883cb10e74eb46f143cb8a421e5417f82fd0b16013c3ce8e5b07ca123c20c922107963edc0c38151031617042bd81309023086423ec8051ccd0f2e6cb83cb0b7d086610c870324c611f43e9440188024f5a3c1caeb2a463352177c48d26d216fa10cc2ef04310f2e0a88fb684331c14243821926d2534a177c7051e2d0b4646988630a660bc4177914881070efc3d387df17ee0f2c632872b285a2c7c0418955167a220441281c707420b423abc7ff1c6116de3ee87a70b6d1d4e2828c5c8b6f2834547429985322afa2d7cb5900e5127638d951b16f111b6293848f1b2e485ca2a93b91a5d0b8619c88e484331c14243945529a6365c9dc847f0b820564a6a40878cd2003c332406b8f2e0094043806b05c22d746c4846d07aa4a8430f8eb9091a1d1c3f887070431))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x33f472c4e8195262a7c3578a4e9b1f20bc209821a99171d14371426380d60314131862107aa39da619c737248d098e062806b04c6186c30f8ce51866322a672c01f002e11843a68ee899170314131806b0c3e362400c8089008a45b2619cd890029098e062806b18f6322c619826300d61ad4645806b018a31ec6728d2f8e8202a2672c0c500d61d2c9b4808f164e33bc6974c8b80d6031463d852902b24f7263dc3d3225130ce61980171d5e01aa619c0c500d63b2c5f98e9d225200625f9c74b08b61a0224ec7a71b1e1f72235c6e71efd098e7578016818b086403582630d720f2c0628c8b18f6005a062c06b0432098c35c83cb08d617ec776872f18ee26d4221930b02a2127430e8f351d96123c81f86db0b863b043728ea305ee031456a8fe514f62bfc2b08e8b1605031606287a719c90316062895d12b6317c5e985b30f722d72062cbf317a631940624bf391b631942d9ca8300b6158224ece9d1866491a1e5c4e309ce1a02131c21900d63afc1e5801f05fa1e5470e85b304c50f2e7ad82190796149c2908e80879712747ad8ebf04320f2c0ab81bb011610045f94f3d95f22bac3508ab68cf32b3c99d8560879701ac3ca8f5b04323cf43ec862f0f360f2a24ecebf043201ac24e87930a4e14842d98f4704c719e400b8263070e0b042308ee89e8f127429085290a4e3a0410c449d8132127263dc1570cf306ec6db449d80d63afc10c92db0d161af435a849d18f6055c79a808b091e40fc25f86db001e19e44ac4c7b802a00647a3449d9bde1d1413386e30b6a123c24e8c7a9e8f40b405492b11a2a4084010871d0f4e441c7304f3d8c5e4afc10d4f35837206ec8384f1d8f7a1b9c98b4c338e8a099c3718c33091e0112158c2b505621a0a78ac2b705761a0a75fc21900d6539c75f809501261e4c9b485b3046647e275fc06b1d5e01ac10c84e309ce1a0404a8d49227926d613087010db911b64e0848f13790dbe0378ebe843326d417e836f08d601ac35c8219076a1cbc1348ee51d5e1a0c36e81510b62089c37286fb070a11b41c48521264e33946358607280d2d761988a78936b0dbc10c846b00d61ae44da93691e790dbe1b7806b16ba3abe24687431705369627084dd19b9097612e838496bb08641b793691eb61e546d2808e86df01ac78a86b50d7a3abc17e801f00360dbc134846d0a422d740ab838524b619ec48881f088db0bf40358f1d002e53742368dee9e2b0dbc96d40c5951e53bc0624eaf9e2a0dbc79a85270a5214840458eae9e6b01ac35a836f04323d1c0ab815906f63cd48f284bf16753d1e03586b506de08642e085bb095a123c25f85f921ca062c801808b1e6b21245ae4f1586de08644dac06b136a3a72776c5270a523b2a4dac157016a022c29489b49d3b086c0518b7d0d0526d603585bb0b823b04256848f0bf23b2c0c582ff07ff05b4801436f84320ffc17e879505fa0dbc9d382690fa60e140a88b3087ff3d6c1ff87930a4e4d8c020804301160cac1f143ff9eb61e546a483790b7617ac1bb83ff2462022c8a84219843211ac4da806b0d723a7439c868108b63bb275ed32d15a62a3c91485609d3b01ac35c8ebd05fa1cbc74e4ebd88d601ac35c8ebc9d97010c02286869d7b26d444c8ecb0e5e325c05489c102a24d8c5e24b2788b62c9a757c52700d6011475786b516b9086603582191d7a3c5479a84bf1d6601ac75e8f3504323c5425f89b50a4222646f78f378032005c4244f3580d63af42008f158a422d942dd87951a920bf495f93929d7b3af410c806b1e2a3acc20084be9e2b3af478a806a9e6329c41728a869e2b2d943a191e51ddb3b740474ecb936a22646f78019002e01147574ebd84322dd475e84bf136a086403588991bde00645ae4ebd96ea26d410c806b113247945ae4eafa57651625aec46128b21d1400b8b2112364ac49508d15227600842eb8b5c9d3b1a0c11881eb29e6491a5bacb75080317a49318b490bd62cc4130840096eb2dd43c993130e12121ca6887d296eb1e5498a8b750b5b1c2c3e943ff966236f210dc68719f61a0210cc06b0432148491e80990f2a0bfc42492bf091e086a10cc06b0d6a4b6c03586b507fe120c4178095043216b474e482f89c2137434045ad8bd22d2493185ad1a9220ba74ecb650b72149c9ed901689071a0c27286868433490410c93691d790ffe03586b507fe0a0e3818fe70506198a1ffc06b0d6a490410c8b651d3a120c38c83fe9d3b118402186869c8f40b42588335232538fe1ea83d31c5740b419884b09c4702dc1944db58d3233aa63dc16d087e0bf40464bbd8c822ef47154c3385fe30ca1adcc7b155a0d6c5714c6b8f4e1f846358e889b2f387c53241218f4e048214ac2950419363600f8f9e9aef468c6b6c3392041353e1308fb70dc134ae6428663095e01ca02dc05b15052fee5fd8acc9a1b29045218279147d321633382950cc52d763d38fae943b2a4450e8a88913302d40ab89b51b6e022a05ac09101261eda035c06b0046186c05a87ff1e2902d603580230c3602d45ae889918da01ac011861b016a226464285211b1225e2642c09311852d7603580230c3602d42908b5d013236245fb8e8312f12fde290879522f20de45ef4b5b81263a0a4e4c9c928852d5e5398a7b14f23cdc5384a2981ba0c424bec06f00da1c6a487c99713b6) (ReplayFast.packedGroup 6 0x45b434080a3057a1aec3b781b307b21b749e1825f046d1fbe73b8b4b08db1d043f880430bca20220adc7410f6e010c30f8621138226a42368947138a056c3f749c58e822714247846122da028c15b8d010ede1b724e2cc8b1c260ae4680446d8c3e18846728741135227043db80430a362d6423089c5003a123c23685bf00de3b5a5acd1ad04352716230840d138a225a355c6ab15592c9e3508ae68a9f1974007417b8e9a252a0adc04f0a3600746c786810d0650842df840d046a153c0ad93070b2605ec0974b018ffa0292190c61f0c42339419084350fdd271628d8573081a104ca1091389383187c31080a8932b2c9c00c48f7a38e1532463ca7519a229a2269c4fd0ef90c86310861f190a199c3f7821b0412332c5c2822b25c909ae167826b12463344559834b14d109ae5a286571e0e07e453b40438086146c135861b171649e422f87410f2a39dc1ef832101464694a5c426b8086146c1358741118e23dc30f862109a602a49bb91ab1eee3d5a47bc7411cee12245aa846122da1a0447e82bd2279134e46380430a361e543a0861f0c4226a467280a90aaa508406084d2918f010c3dbc51b0f2a1d0404c8d8905fe32b44e08ccb0f6d1fbe30f86211dd11b365e989548cd71a8466945b5839228fa2d2c4130d0112263a592d487331ffc7b342d38e6e2dea135c0430a3640f43a0904d1a9227042478ee10516349c463923f0ff62734455420b845a4a62021c0430c3616d428d8d4927e1010e2da826b0ff6146c0218b5b207a082c6bb904d125a3fb421a8b011859082e021826b0ff616d41698fed16021fba021c20b1aee01342da904d0a361e5481e826b0ff62edc02183990fda1fa44f289c4873309ac3ff8a0d0a361e5417185b5209a40f43fd8bb706261b3420d8435138a25ac01088e511ee238c1da87eb09f23dbc3ba88b0808716d413587ff0d862c043358435011a010c94c420b85a6146c2da903d04d61fec5db87ff132a1e8c24485fb0c3e1fb43f48b0108ce082c8498545139a16fc1cc80b705f62682105c3ad041625641cc82fb13420c9c07980bd226e170c91f85a50dca379c4a78c5f297a3db42b4844d27d9122613587ff0b6a146c3fd8bb705a626543d1903d16b21fbc715806d091241341cc47ef84d61ffc2da851b0ff62edc16989950f461fbc5acc51b280a15148f247ef8b6a09ac3ff851b0ff62edc1698995009a3f24715807100da1404244846527f22d643f792d720ca022a5acc3d907ae2d624cac6cb160203fa169c51b04d61fec2da8bb70ffe16343d186cb01fe187c31087ed0fd22654a4594cb04520b4c91f4bb786260f446c4809922f22eda335ce2b040e0954148866a9c57146c8464d778b6a09ac28d858d0f460f942a6855301ce352407f861f0c421fb42d384672916393481b808c9603187c31087ed291608a4196832705f62c02665c61f0c4200625adc51b1b1202645ad8cad1a2916d628d85b5013209ac3fd8d8916b632b42588331199535b65a28bf49a07163436587a299972d6c6c4902d195b187c3a3843c98df07340c181870aa12ede74184b092ab13e44778921228618f431f8cd10c12332a49accaf03ea330a2dac5b501fe3684439492f803a007c1808da68fdf1fe407f91790fb32d6467d89548d634d441ed80a31a0516d613587ff0ff6186c30f86210fda1fa42da87d90b1a34549988ec70f462654a6585e7247e43bc16982470d610b4e12d82d305851f662c6851b0fb21e544d4855101ce03ac1808fb727791f662c685fb0a3626543f78a97153a2a7c5498deb089a1f623f7c58d132a1fbc6ac89950a364b6409d89a90b7d244e07385528fdf16345448a8b14fe2a0c22687ef1d8e365a3f7ca7f0bf6146c4ca8a870dce1f667bf85c3299116d613587fb27f609ac3ff861b0d9217ec3f7826b0ffe186c364851b0ff617ec30f86210fd2244c4d4804d0f2a27940e787d90dca4ef436e86db126a121c2da892f06760ce48c98a2f056e1b0c129492f8c42187c8d1892f28820eb406093a092274fec3648d6d0fde1f663ec8c6e8fdf2a5c54e8a7d15263bc451a47d98676072453f84f9176d09ae48987ef04d607dc7158d770626349c733879f0d1603fc30f86211a2a048c00a80192542474400b913b04b20082135cf431226146c65687d91b12026472387f50fe645e413585fb0c361c7400a9193123600640e492a100421a5c27c90a911e218f2723c51b013236246568f4312263d6c3f887471c8d3d6e2fd861b0c3e466c2588123002a464c950891b00423bc60e4844d09f23bc4735cda90c7935de7a188729adb39ac94d47ef8fde0c4c6938d6d195a0f448bc84b09adb1fbc6938f431ada1fd48bc8621280640826b6cd2721c20f6430f8fc48fdf1fbc6568d891aee45e46b684b08553113427c82a89aef1fbc6bb87f11e8f1d1c71f4d778c3e38fa3f7cd770f3e03fc48987ef0a3627b42c6879d0d960f94924854c9c57186c9f84d778fea1fcc8bc86210e9235da489ce3118d218848dc891306ea38aa489c7310fe631a431091b912263d0c9da834520b9244e48987310fe646e428d8f4705720acc10b8701247e3d5c2a6858d13d93d5e84986e29e8f2dec3f9862107b53b4634c8ed098671ae46194cc78e8a331a79ac74323953ba6230821a9d832e1c7cf820900e210e275fc22d19fb)) (q (ReplayFast.packedGroup 6 0x11b40aa87310e22056c07f851b040a024c5a585e7247e178c53b8c9709fa1df416c9054840b010c0ee846d02aa1cc4388815b01fe08142f3923f0bc6325c19f82d51bf1081623687112001055602181dd0e22056c23680ff0a361db4048825f02aa179c91f8fb7040a32143328435040e24ac53b8a5f047246741ae4155a3ca16e42dd8487029605540398fb7040a24aa12fc04303ba2acc57a84f902b62bbc34b8711154211b4573825f0b86179457d87ab0dce25dca6c425f82b6010c0ee8aef15ce19043b6809315662bd427c86970e222a84236851b23ca16e43ba940515a2113453b82e704be1c743698b33258e1b9c483890d15f6220c5cf91390fa611bc068838906c9097e0ee846d23ca010c28d85bb02aa24ac2dc8487029601cc12f81b30fee48c4404476d8a361db45978747248a48fa3b6c15b00860774388846d01fe37e43a4876c8e23077423680432502362465689350d3b230c6fc44d7956a2b4c6118ae889a74794a02871087232a4c54d92c7152d0cfe1c88095091a3b820eec69d067e056c02181dd0e6211b44f288f71cda2d5426b846309a606dc5d744d78e62146c597848d0bce48fc9038c9709ae2eda269c46d0e6239b40ad851b09a625e247bc69d0e6211b447b87f8969747942dc85bb090e052c64b942691ef1a74398815b0086077419f89e511ee0f6458349e58df6302c64686650dba27063be81e705ae253247bc9c10d3a0cfc28d88f713521e6449c8bd313ca2cbc2e1948893cb1a7447b89a90f3224e45e9833f02b6010c0ee846d1b961cc480085c30bce48fc64b83911dfa1cc423687f909a7146c5aa82b3280a2d2c2f385e3192e134a47bc9c1008611b434e833f02b6146c5578a73153a2b8c352879912722f4c6d189630b861b9459791e50246501447b49c188da1a746e59504867f056c02181dd08da1cc49408cad00e21c0427e877d05b20cfc3fc49778e3a252a3bad1e50b76118c0d88bae8e23146c847469d93ca1c44236815b008620245ac8747185a1a743fa8b55036e118c5e4469d84ca010c0ad846d0eea2794388880916b21d1c5ad89c10f3224fc628913f12722f4c61681910e3a146c4bb869d0f56426234ec799127e2dac6fb893917a6260c4e38a97153e299c34e8c4508e618143c28e99163925de23689e50e22010c404897728a130b63ba8b590e8e476a5adc1231aea2c025acc9e50e22010c404846d0fe12c0619e8a888e23056c23680ff0a361794388939b207a2c1a4f2c46d250224d43ba89e50e8e230c19e84b093cb11b494089350086252a49ac5e50e1653aa3bac04302b611b46c480ff0e9202443b6c94b0e23146c2f28f7123ca501421b8ff71fcd1a763cc89411b7e24dc62d893f16d624e45e98983138e2a5c54f8a671f461134725909f194a41ac0b884f90e421e1c3c585110c7a0e8c0ca900e8b4f1e3c1b1446d8086187c4f2873102b607743888d450eda2c0457d85a70c3618842fd81dd15de1a745598ad1089a2a842338a770eea11b234ecab30d3a1a4452f8ae705ae1bec646877c8eeb106c5508a7705ce2bbc55981dd126a2d6c4798b5908de18f445883ed0ee92d6e628846f09d61df4157c2af0db924d637286fb26ca2b9c5b186410ca911b617387ab15662b442268a2313ce268c4ac846d15ce19043488cf111ee1b9449a936516c613b249ac6e5192e4d940b18b630cae07ec49a4b5989d64a2c82a47118e22106c30f89e502b6010c0ee8b010c3618842fd8b5b0e5a54148ed82650d361e6479992570dca1a6c3cc893f18a2113423784eb25163c2a388c61f13ca1cc40ad804303ba169c580861b0c4217ec5ac87108b4f179c91f85e30b4e325c27e8bb78dbe0a143be48f79a2623da388c1dd0e221cb44d4879908ce2564a828f330dca344c8ed88f7811a146c47b913693cb010c30d815b0c3e119c2fd89e51346279c5118ab31a8a2bbc5688af5053636243a4844d0d2e13e45b6846f08362edc4048d2727452db627c8697089a22bc6288b9518b6427c4798ca520d615a4390863d0f1614440ca81c90ce62db46044bb78bca146c89c889712b250842c9848701ce03ac0468b312879279602189e50c3e18844048b071a4e476a5adc6210c3e2d666c491da93cb146c2f289e525f61f343e88b3102fe06242df9093227127960ad85fb0c361fb4132872d160e495c34d8799126e316c49f8b6b089a392c65280f30f1619cc108832c93831a5434d8ab0840b081433249a98d1e1a6c55647ef97b601cc3e982930cc90b5616a84d28f6f070c90247118a3644dc2a694210b2603ac695446d8a3644dc2a6859301d61c44331443d94e60e54578432187ae4b320adc15b0c3639dc1908b55087a11b43db86b31c321514775446d82b610f428d8d430c3639dc1908b550e82501423685e7247e178c64b84fd0dba0e448728285109202a43be83d9035a1aec86589ec88db2d2c73b443d82b60c8430d843d08da1ede73b851b165e16ec5a581b30a9e3a7221ec15b0c3639dc1908b550a3650143f743218e82186c63d843d16ce02a20adc74102b60c843db85e7249211b4139937713511ede3db83211cee2d543a0851b165e2d2c23089a98a9e1a02190c51b0f2a1d043db861f0c4226a419089e508c251642a780c1226d056e3a087b70a36056c73b87f116aa50143f78d4308c2) (ReplayFast.packedGroup 6 0x1ac43a38985164202d40ab8db7011610045b246b18456043c02186790ff21fc4590848d17064da49b585c10f8a319a0f1ce770e820f543f880a9091a3abc92281e28d5705141b3469f87b24b4c00a88d08d1f175465743b788a20eda33cc3d50ff118861ec931d25a64dca30dd1e1045a156c9628b848ab708b49724405807a00e48c089d2876f181483442bd807a00e467f89d285374a1c23b426b82ee2bd412fcae50d4a2ac20bbc177164e2aca0e2cab3084e2b9a087c22b0086043c035826322521d3415c8b7b19de1fc40e285210936439437186b50f3612fc257871b0afe16ec0368de4838b08ac0488043021e01ac3a6826322520af412f809508c245b2087c29b0086043c5618afb045609ac1e98aa1071e0b044a587f1076a288c4f389a3080a34d45778ae7038a2aca135c7f50ff21cfc404410f845616cc087829b15a21d24736826b0e064392135c29b15ce08ac0878ad10cf22bd46c48aa1151a0bb41db855b15de190458280ff00861d247368b550122025438b84630b2a2ebc095810500821ac49de8a5f0dca09aa2adcae700861d2473682b9057a2a842908ac3093645b491890e50d16110c2f586e5156616ec53b84271b6204ec1c588b117fe223c32a878506c5130e2218db0880b126c3b790e485b30e3c7ef429b84561d248768b0682f729a46d88a7082ef1a7c355410f808615640bd810f1b120092087c17b0086130c1158d8901fe05dc30d82d90e7e43b4580945105361e6434d810e853724e45dc8e6882ef05ec1158d89098618840bb873f21da2c04a28829b0d1e4f6214dc7991272175c5e98be11d1d05de310817b0456362402184c305362c143cc893917722f4c5f484050e9243b4a2885d7288a05dc9ec85d70a0a1e6449b8c5b072625046df893f16d624e45e98bff0c82156c5cd838f21ce3bec501883c8c4308ac02182d90e7e188216cc4c304560b623bdcb89040e01ca30fc609225d05ee2618559045605ec0488095138a126a261c22b0cf2130c1158d8901fe187c04880950e921c0c75393bd2882456c92793631039187e261855900863624012822b0e9243b458680430ab2130c30f8d8904560094582874921da2c043cc893f18a20cf454390e314fd19e639f8b708c4343b49b6461f80862b0c115861ba6da16ce3a490ec89871d341159129057a024463d825f05721fc426180950ab20244672808c84bf007412f8688898714a436e92310f8a422a12fc5270826381a115c0430c3e18841158ccb0112005400b804504be45b403544078d6a086a12fc22b1a8a187c31091da845708ac261804300d6101c68087fb0ef61d246c486210c3e186c11a90390d061ad4230904d2526123ca3d825f28aa546c5e644c38cf2010c2fd861b0c3e188414d8d890e9208ac03584070ef634043fd85b30986010c035858f292e010c035858f0bae2f844a98dbf1a7e4cca3b9c0391811130e4e38a03153e2a5ca318773088641a446d8c5f17722f4c4788fd509851dce54f8f7704362a6c6f5868b1526109c7818d3e8cf308ac021806b0b1e101c68087fb266116ce115804300d63d142c7c6bd198d101e021806b0e92187c30d82bd057245b474d86e28457010c30d822b1b12009492b80430c3608ac6c480250e5a101c3cc869b04c9101e02185fb0c3636241158025160e163c49b8c5b06160f5c203458f8086186c6c4951f0049130e5f48a9f1546518c78f91891df618dc0ad8ef30fee1bbc68e440781e64b34785422b8086186c3a48d890c42187c2fd822b080e130c5688ac315422bec28285d717c2252433c8235138a1a0a261c58f0886101c4a387491b12186c2fd804309861edc3cc868b067a1a0c11a8b088b1f188430f861b138a31da261c94700860d44529422b8086186c6c486210c3e17ec11588091a020af474e90e522da1a2c372844309861e645688ac315422bec2828561071e3a2c68e44c392721edc5e98ac522422a52115c5b315ea23dc69384c31e3208d43a48689088636240218ac30c362b44310861f0bf608ac53b88af18a2163c6728ab308c2316c479936309f2123c1a287730c7a508452280f3037e04ca47bc0431586186c56885050e9217ec5468679115e0ce452f9435088608ae11592e515ce1ab66d88ab28cf3316c5688a8d0ac2110ca1a833914bd16ce2d987990d16331c78545b38d5a010c30d87490bf624dc62d85b30cf2110c81c8b0c8b6724dc62d80430c3617ec47b83d7057a45b4221833d0b6523de49f8c510c361d2430f8d01098624d419e8a83046a1a2447b8443159636c45544935926e316c3a485fb20d2110c81c94351e0d1ab60218ac100861ab43cc8979088625dc1eb89348d5b1a2c3568cc714a525e63a4903926d925de2fd893718b6010c30d8ab90ad203cc49a92cd1e8924d6021936c91ef1c0c4f884608fef175c78f8efb1bbd1ede49c893717a6316c8348cbe8ee714142b1476d89f2112466887b70c791c465588e150cf1128685b8ac08937024404a8e9d1ced0abe3b982ae85af0b5c714446d8dce29d221ec6e70c8239cc3dc436595d23094578435d9a96308219fc093091a381a16cc74912950b569b88b0714ed097e037806d137a1c6c247944e840b10f454e415b8942126c31b41559c7a1f4a021c1550e62056c236871101fe279402141dd93821992021c04303ba))) (q (q (ReplayFast.packedGroup 6 0x2e1c82693da8477010c131848900d5087635e879e83c7104c23040a980860224035822b196d0226044822b049a043c0f182bd047637e40548baf036e087211dc5210086024c3a3848d17be2cbc19f814f0bf2036436d40a9821e078c6fc80a9049a0af40448521045608ec1428731169608749f28462850b02a422181e300862b0c1268afb0bae0af455087ab0456252c38e82ec8477078c15e810f1bf202a4126808904560a1411d42ed95ea2bbc5738b05087902a60f180431586093457d85d7057a2a843d580890a42043c11585971cee1d04671845f076a02a42678809032206dc5468be1071e2d2c2bf82ed129e25241ee859511a62234a6b811d06c60d840b182570dba1bec0e2853b015e0cc40a28f8301c109360f182bd1542010c56180890a4208ac3da8dcb15ea09348bc8747091a2f945ef8b2f076a481c09d87c514ee110c22f86df07160b9c81a93451566095ca3b8db0849b0af40f18089021e08ac0218df90802133c07f8bbb15ce14841ec8e6d0fea09340898baf08862bbc0218ac31b962bd45508ab30eea0ec427c8db10b8617043708e1d116622c453b813b04ae0b8c3c3888f0d6110066fc8401175e04241f9440195422a34176840101fe010c5dd8a8d1542110c176840115de372c57a804315862b9c582864108ca1c74337890d173e1ab2232caa1151a0bb42008e6d16aa118a200cdf91b962bd455080431586148473b8741076a06dc86f8401175e170c2f5864b088648c40e28ab304ae29dc6d8838b11622ee444785330f0e0d8215ec1e3021e08ac15e84650e2e1a72232c2bd03c6022408780430d3a1d1c2468bdf22f231b45c1815102b20dec2a7892a857b078c087822b0579078e04485210456078c23285df244618844a545df88ca078c11585df0e2f1d1c605894a8cf31acc34045df88ca078c04480430e8e12345ef917918da2e0c0a8815906f6023c2a7cc97167511960f180890a4208ac232923d24461fc4246906088cb078c044822b17ee488c9a88e6c887f2abc4858a5a850b230c290804302122ebc3ba8e5708c508ee02185950e2d078e0f180890a4208ac087843f043a230c5aa854f036e3d020f1c08904561484087843f047606dc0f18b550a9e3d0211dc22b021e02240f1854f01fe010c5dd822b021e02240f1854f1cda1c746e58b050a4210fc11d8113175e110c0218799127e2dac2ef828518a224e444787f5049a0ec42e086e10276095c3ca82e30cf211943c292f10d630e2c1b3467995da36cc571423b84560224290810f087e08ec5e4810924ed0a1654d8bb1153908ee2a7822b1b962c1411d8798849b1b4c82f423b80860224736871d0456372c5828443127e2dac2ef8c510fea043c0f180ff0a4210fc1d884630eea007c5a487c504761b840f38285049a525c9998db11a49177e55f8c251579153e115810f099e2c1a232c9a91aad10fe00a8f3683c7148498a870b04c20e9c21f8b3b03c639c442441e387aa4d5c00c88488113043c115804303c602240128e770e821fc4232848d1d6649142ef86e315ea11a434484431566202424686e304ae0ed45508043158610043e28db114ee4cdc45882e7071604eca1b446583c608ac0218089004a043c26793a288031004573408983c608ac044854f0e8e45e43f88b551012177c75c877108ca4fe2310c48d0e8e0cfc2e0814f1d41177e2468b7f248a384c23486828a9f08ac0878b07011208741ec91da89e726c42ef91b689630bb461e444b83d608da044c08908961c0c75c444b8456372c021844b160a547c92b822b1b960da43cc872d127e31441a38a7121c629a2225d25701121d1c11581e3091a1fe49a887f116aa4acc92286e320c24724234850319ba1a0c221868b0f3224dc62d917d0acd022692b822b03c6010c0878b07099e03fc5dd8b07258208ac6e5810f160e133c5828799089624fc5b58c5103c613cc38e854f0962022448c92d70e3a545a044c313021e354c00a8089002e44ec197802121c625aa258c799127e2dac28284cf0962110c98c866e8a9f08ac08784cf0e59112e021822b1b96043c58384cf160a1e6449f8b6b03c613cc38e8b21157e2af41ec8d87042245cc293848f089513ce115810f099e03fc6e580430ff22d54310931d07b2048c585893f18a21f5400a8b2111d2438c48d44cf9cee1d041ec80a8896347946fe895888031c0c59f854f0fa9078e087822b0086078c15e869d0e8e12345c1936926d617041ee81510b5d0af615e84011bf1078e087822b03c6133c18983d122f2226425844cf83c608ac2678747091a252c5c193691a85133e26783d50f6d133e0f1822b043b1fe441387f483c7043c115821d057a078c950840187aa2dd215ec7470d621fc210ec31307a20bdc8bc8b8d262612c45a4848702ae16f20f1c22b0cf2078c27987eb16e9078e33c87470e3a10041158dcb0f6a043c0f183570fae165c5828799057a24e449f893716d6316c26783d5043a048a267c22b0f6a043c0f183570fae165c3fa87db043a02d40ab8db7011614a4267421d9ed22ee45f485052346005400c801722760edc30f88cb0c82361c10e8b25163e1ecc8b547db824602d40ab8db724f6022c267d315099e1f6a33cc22b0cf21fc43db86b1891a2e0c9b486b08f6f043c98f46b1a6d64c543e282610dbd1006087822b0086) (ReplayFast.packedGroup 6 0x2f7201fc017003200540228d530b0630b472d8521142a234449885c50bf600fc3d087fb1a2a30cc31c81bf039204dc8c94c338f5217144778bd319ed30b600a8017003201146a985831cb614843164c238a0e34e463940f181e240b2605c6bf197103c607894ec97f70b944308949194503c681680f117b923462c38bfa81e3006400b801501e2010c61987ff142a048c3cf8f431ad6246c35f8931254217142fe8d1711d103c600c8017002a234417b80f097f7146472d489b8e1a226a5fbc06d04c248c25f9d26312892f363d087a30d8a20125e4c553096e358a510cac70bae2bfa27ec96b20fa2b7a25ac4b509fa4a9a48bcc2919451ece3d68ec90fb91bd655d8adf0fb647ac51044dba3c2117411686b70906156c7f88ecb05f2394c8c684da8c9b2b8456a8eff1cd62672183c061031a19a425b840f232201ca058ca13008628aa004cbd317721ea428391650f7214cc1408173094632bc40c805f109a229c48b86f50012038418387b3113d002600480b10c991bd65dc85070a66128c21386f489971ea400480af24364314265847a976f181c2fe8a9100862a1249ac5870a4246bc2a888f7126a482430e8dda97632a445cd8601175f3e244b04b9b95122a4438f86010f5a1f7213bc2771da12e463d3871f0d2e2e143038b898f1637525c2d1c3188913f627e807105b52dd603685f6857b0af451f4b718c023b4a5adcaff0c022b7a5acca3f22224ec25a9cfff0ab241a48c484051c2a0efc22a465f8cbe236a597c7bd07d21f822d2c5a5105e32d2593c34f14c12c9651e8b21869e295a586ceef15fd2c2e56985c915912c262938eed046649ba580c5270a523b2c113926e93cb2a144ecc33b1479271671a8f6e9383181c60b8b9920d126c67f28043129525e61c2837f036645424a5c94b0bf22ae24bbcdb921e650ca4b5cab5084e2ba24acc3bf1509252e2fc8dae928f342451d493591ee30d40499208925747ac57f95250fb9244e75b8d290701230e3008a849167161c07687a28803080c7f3415591964822082ca9f1536250c54e40ed979e1fec2c385190d861af4076810502163eb420088f709c6278444b90ef0c5a418c1ef8247065904162c38519020a39048d78d6301d6039c03984b90862396c04c8154820b1fec2c38519118616042be8105021201b459888b3001e225a459c06d166218b426f92e71165230e03883b1215e209c8d787c527ae230a12ec2fd04b9230e03890af235e1f142c383b11167146449793751cb503b607686bd0b0e02f2076c6bd11ee1b0c4618111116649e4857806f0bda03b46b148b38a32161c361909312261af447b88c302262f3c3fd88b31d9e18b404a892b0aa217b43e28b19087524ae088804d01da01bc036843b05ba007c106824b06461e52489c8890bca410247bc5870a32433c5c548c38b0e146446188cb812606e461a92789187482408a8551003a17b421d48b38d8a20047d840bd8a32154c96880bd003a2e2ca408580915b1b143d148498b922f1c73c48278b1a147c48945578f9e1f443858e40812f163409c81350aae061c04b45e195d6178475a8afc8d1f1ba491d45e184762b1c57588d30bc2209c0fc81f503f6298c4248ac7145627bc4d58fe50a0e3f0c57084650b16292406e8e170bb21a3a413c8d315d62b1c11d85e1104e22145a28b9318fe1a445318af310921e3c7f2850715c2098c2328aa50b162924514839519762bfa424c5330bae1e0457f48278f1614cc2e185d724562bfa2f0c23b15d62be479e8b45158e38d44698a2b13de26ac27c882708ee2bcc4248fd917261ba4375878b26ce178429b4849808e234c5a28a2b13de26ac0f981f903ea07ec53190d31522212432a878b26ce14dc79585e09093234c51589ef13561ba465e8fcd10560cd40254827958e234c5a28a2b13de26ac33686411a8e4d4c0358b930dd22b840fa85c5197920764028fb09037267457047f782164d0a13bc8af18b6267211fcb910eba2d4c13b823f03f91f6e7468adf0b8a2b123eac7ed259d1ede5388ad70a0e4b223d9cf110de91dd62e285fd15da345c55847178d7a3afa358d14b045a371435e812b25311ab60798dc48d3b165c2c68ab11582109c2e292f48c53366c6ec4455903622b4282830b0ac23024004845488331e4c20c46218c52010c31745f3897617ca005c0430015177e2fc85df0a6917e628385051591177e74685c515bd16565fd8ad48237007408d454f869e298a267cad51dfe331225fc50715c1122646a8bb918a223bc23b92870c7d11968a5806a8803162458943db83de276436e84af0dc50cfe54c896314dd0bb60f6879309061a0c3a286d3207e005a15ec50d22890a7e3f487eb03790a162be85810c46189406380411aa61d244ec424d853e456a11dcac729e22baa115c1c51585043e1e887f481531bb48984089871e299a021c0430456043c044806b04c639dc054824d099e384411d85210afe03662c5887281530224115804300d61d043f88e7705a602a4131810f01b243d470882bd0a4216ec2bf82850f361a0a15ec0430112098c087822b00d602a416980d904750a161ee84bf2999036673b84cf07b2123475980d91e6908ee0218089045601ac3a087f104c639dc5aa810f047638441ed8461035a1a0435e879b009e4f52126c04300d61ad45f984830476)) (q (ReplayFast.packedGroup 6 0x25744698ca90f02290a287cfd700260ed41df8d2d0a1e290c761871f148123964a58a3114de0cec0e48a6511c718e417b88e48d63098c2f8839b0ff63bfc40085c30d6229d45378a6d14f6238c6398fd700262994607cff917370ed476148e392c236fc45fcd3f14d121064208aa887c70e141bf81b307c521066078de68d63098c4a585f107361fec77f87c91002170c42082f7124e22fc35888e304c617c41cd87c510022b6c567877515ca1b0c33187950822321a471ceff06ae238c5cd8ac915aa2aa43d68de7181e23a25cdd1cd198a2adc3c08a198e3e3f5a471ceff06ae2b645668aaf15e6447c3c088ef113a44d245fcac11b721c5c55f484184c617c41cd87fb1dfe20042e1884115762b045408ac718e625846df8fbc9083098c2f8839b0ff6252c77f87c51002170c1ab833115162a145418a910f022e6c63f86bd0e3a1b6c34084ad23791e063d6919712ba256c4b088d318be22746df8ce916a241d4862859b230e130677d86370286130445f45719a5a28ea1cdc2630be21e041cd450f950a29944208a328737098c2f8839b1ad615c42878dda9083141c69647b78f6e210419b47b78f6e28fa420c84114ea238c5374841884e0f9c52188e114790f9e06e81c918e214ea1cdc21d0ae2143c13185c307362b645768acd155e13e47ce8de48737098c4a58ddf0ae2143c2e18df9140e272c4c38ab1155629fc5348aa905ee399c3cf8aad0d160e6c47888ef11da234c62f8bb3195614cc008842101e61ecc19483d1156d0e6e8cb8d2d05ee3bec73f84f709e248141cd88cf11aa2ecc62d8b631bee00449a980f31de60ca43918c4f07a228621cdce7f09e23bec27b92050c822d44299842107ce21049a98b450735210659e900f109e2434080886500210e6e49193530dd60e6c42088fb0eba0a9c62d8c09002137e66fc8d171bcb399c6f24df99592379c4788e6711a636545654ddf8ae2143c2e1821d1bbe35ac1988a7314ea29a46628a6c9bcf34fc5674de595962b946628ae29bbf15c428782630be2376e2e18ddb068a29d45378a6911c61edc361855e9bb7290c51e8a371a7e23c44698d95147e1b0c7c9487797fe2ee443b4dcb94de34b451e4c15982a38fc4c2cc15130915c610e8570930b1fd49348625003115c6131850f09422a9c56085c3157e15c454089851b732a9c55d8ab91296447c6d48ca4930b098c2878abb0b863ef44768bb318e62b1c5f289850fea1fcc6d9c749195915c61318abb0f4218dc47888ed18be2ecc4ce8ab90ae20ed41e88a15158d15c617b83290ae23522287c2630bf6143c55d86010bfa2b1c55c87f517ca2612287c5fb0a1e1fc47a387f49b5f29d45188dcf14d1143e1318eff0a1e29ec6b5943e9b37373c57c450f84c6170c3008eff14de2aac7188d6b1cce2b6c51e850f1a5d363e5348ba714d93626074808a96cb47945b2808a9b0309e49918c20925b2774496808a925724ac5784d7798be234c4a585df28c135d65638abb09421a9a06dc50722c214cc90680db01aa45a25e2c5271789069613481a49aa7172485c8e788fb34a6404887d8858752a457d4231803208c493587450585352e00c823729cd35163a08cbb22d9350e04a874322e1347625791bd1a3934e63008ab69a5f2bac3008ad69a57128431b4d298e861d1400c4d25a57e1a240bb80a29a3f14a4630c5270115097e2e28a8482ef06ec68f408d8a1a3182045c08b0119023e3cc817704bd0236047808d0031347636986809a2b052c2df4d13845a1aec5d1473b9586173c56e47398e761ce400c427397be123430c85210b7206043a18eb3051609cc598951a99ff010c5644cf78d7608da672cadb159e29d45218af70bfa07242e487a91b012d665748f2f16b105be646816e9997079411b4cbf80262e640194c618c1e31840094cbb88d21b8a65bc8951291136e2ad84db045a47845be81b70656117496b46a58d4a1e6265ac043196a1b7436d91c900e246f265ac0430e0a1c1c8de91c90dc532b63128623003122ae91f88aa991b1f7415687e0990b13e42e494d898ff2a447eb8a828abf1c0c3e68663096e157a636c3d90031319e9a887f309ce1fd2622c161039e063a25cc4b90a9930f604a83e29867109c51b4a158fca28543f04bed97da23b2616c33b15092e26313938e942b1eb438f8ada93a335bc33845f58a9a154425c85f4928309847204931a3ba198a496c5230f29246e27c8f9c91d3361456648e591de23b444e8bb32269238e2e288e19a7e1c4e61c8d94880f49bc20a8686824f1b9c73c41238c020592078c70320a5011614882dc807f21944a08ccc803300548ed8df8802f00cc3078f4a802b246c01f92a1002e005400c80f1004201140918697024e4ac4303871f063231143c28b88824f005c00a801901e2008402281230d2e13e401f86212542010c50a85fd133a237c62f8df711e218dc2e189d1125a1fec67787cd0e3a049a022c017002a006402288e50d7a3b2a022cd2f256200fc9508607002e006400a88e312620114203803f254203c4010916f11d233543ee892d0f5a1c4c61f88e091d3005c00a801901e2008447486a11ebd238e00b8015003203c40108045080e23a435084f9007e4a842968f9d11c2010c06292b111c6181c8b787af1ebe1f725eec6e90911234647888d321b500fe816803f0b16) (ReplayFast.packedGroup 6 0x20045bc91a717fa2af45538abb157e2ae42fe8641089a36b438e86fd1d0601c45bb84b30efe53a416d4b79805a32e436288011956293c54a8f4316f132ae0168cb90d8a3d140528cb90d8a3d3c65c86b90d8a52f46058cb90d8a3c9c3d88d0b1eda20047a18ded19561cfc5b985fb194a21945178efd14e20d2452c4efd8c823774768c34f149537761738790945f28bc1a18a30985711346158ca49a17342c65c40339f2a29a2016c033100200b429686fd014a20046b9c7cf1c7a3a0a34fd31d0d3d00b60168f32806732e40198d0b8d8a4fb21f3c52d0b8a36544678bb318b6048c886403399721b1460588bd100200cc6b580a519721ae4362865307ce2c92202cfcb14dd0f9e65c8f270d8a20040198d6b1fa21eb42138641080a292c51780dd0a6e233c4308efd234e170c30083e6880b32e43628801006635ac7e88343146217143008d0b1b2900ce79380a519721ae43628c0b080a00cc956440595ae2b2452b8ad914de109c0fc901f11f63bfc6ee403399721ae479983131e4e0294362868b1816200479191a71dfe170c45e84270a66233c46a8c5b16c631442028f35227e35cc68b8033023a194a6b9cacd1ae629b2019c7ad084e14cc4678895218a316c5d9914d006640140cd8ed09e4732e435c86c5181620047b6860f29fe3c8ca5e4f27814a3c9c78180a51e4e20044a58d6b1e8232e436283491e8d3d6e3008aba9e972b642838abe9e8f295c2838a529e8328e42838a3c9e4f3c9c2c38f409e4f029465c86c51e4e3db27a0c8010f413cf6541850d15093cde56a850d15c13cd65288a55194a296a799cf3319721b148184f3399721b1470f4f278a1a3d3a791d3111a2d029665c86b9100202940354f079e0e2a12655c7311de12ff64008cab17f9308e2e28c229e0f295c1998a6e9e0729bc2838a6a9dfb293c1738a4a9deb0ef454c40cf819e022a778c7f303761fc239fc0190c421cfc5bd4eef954a0b9c53d410d83761fca020c10d008112fe25f8ac69ddb519c2c84eeb959a183c56c4ee9a18e2b5a76bc6bd1621231e167875114d21abc4634ed1991a3022765c649113e077c3394c33986628e2764c34f149d3ae657c8a9f15b62b3c30781648be71f442f987ce975f2ebc0b24d6197ca349c6b080189d6b29b479186071cd3010c53d44b7896e39a274cc4431d313ace2fe8cc49d5f46cc2ce46298d5e18a2750c6011f2d3a6e8d9859a9263040c498808a9d331c747bb4e8f83761882741c7cd1f221f3a739c52b0131242e357890a9cdb139c3104e698e062e743e6818d00e60a4c183907a9cb71b84878894d24c60e6c4a246298c52242a72bc6bd180112de38487cd16ee12dc07849c5938a23c217fc2ff0115391e27181b9003133f611686bb19f938ae00f926e9c532bfc5708b0d1cf235f488f4e178406199c29f8ec69b1b432427086dc8e6b120c343926f26ee3632399c7330e6a0062709d0f10cd138466ed87949c0f1a3439094fb0eb530f60498c3c9bfb0cc45424df99dea1f7a6f3c6dd09c21b826f2c5230a4212be36e86e3095e12426efc4dd0dc5376e2928523011534463f887f31bea06ec00c4cbd879a451a655d263100217b48d3464d95f22adc579864d158e133e03584cf19531714570464d95aa2adc579844d15f21a5c27c8a2b13de26ac2c687a31d8e2bac3208cab112e32a45708eff0c9a140c4ce81c3038e36b446d88df0e461c845ff8c51163e4d4c82c8b3c99572bcc320844d083611bc45888af17fe316c706899915c132a656a88970a9a2b8477f85c318ff3e144ce4c718c821084214802b1a76141c3d68c1d0e3e250c431939d0fba077c4ad889d218a166c05c84c91e4d08fe34693530dd608fa111c5971e0a36547cb88cf04462a7a627c33b146d303e4698b5e8d630bfc916450f84c6143c3008a6e8a1f098c287457195622ad45568279155d143e5378a750f5a22fc4768bb318ca29943ee8c0f0fc10e6e13185c30be20e6c40087fb0f92143c5358a7514de29ec28387ad0c0222fc47788ed113a2ecc632857114c9143e35882630be20e6c3fd88010b86143ca1f890911ca141c6278d2d1485313e13185c30be20e6c40087c50d62143c3fd943f1212141c62787b70a661b0c6174c4f97723046477892d9a7e0cda484c60111cb0d1451e450f8d62143c13185f107361fec40085c3047a162c6008ec722961a2c2298d2f121218044c98a1313ae2b6c5558ad90e3e13e42138641144a1bac37482c709122d14472490995c22be455b8af30476141c6ca84f90c82242465081fb17b9114e131845315f22adc2f088f11a7d114e34584531326284c4eb8adb15562b6456b871f09f2109c3208a2507de1bac3748b4511a6239669d8cbd1726075460e44538ab21eb422988e3142a4fac1da8f8f05ee24b2471caed155e2384571445392ba234c22987819562365457244538a0e1eb44ad889d0b3625846df895d1a7634fc4e58987155a2abc32089430542218c264840305d6114a358c50f04c617c41cd87fb1002170c4e78a0b13162aec5608ac70f5a18049a3858b18022a9c2508ec722961a2c55e8abf0c821c7c7168c110fba070c0e3895f1bee394458e457185ee44d2287c2630be20e6c3e487fb1002170c77f894b0d624f44472850f15762ae451c8d110392238c540450f9dfe372c2b883570a1e)))) (q (q (q (ReplayFast.packedGroup 6 0xe7c7a18ac123be1c463c088d3110229d21cfc0430ff62df41cf8c57045a52fa1cfc357073e2a2c4849380873f2a2c2bd8adb15ee172456785fd0a1a047450f899f15822edc46d88ef0022187c78f863701fa1c443d488cf11a622544a7859b0b3a459424a8143073e3ff25dbcac115b62bdc2e48a1f13c6267c5dc80090bbd2df60218adb0ff62bdc2e4857b159e17f454f8b7d0b1a2b045f0894f12a6234c62f8dbf0e231c446744b7d96fa38045724b7d80862b6c3fd8af70f52172453a8ca3129e234c1a18a5d12122b046ca8ab08af7162c8a58a5d1c4e0b8608582e10f262efc6ed42e18b163eac58982e113ba15ea170c58b1626117c7d581bb05c22df417c82fb1a4915ee95f857b1ca52ec60dd8e9c969f4cfc560827315b6141c2e28af90f5a162c7638ae50f02233c5e08e5715da19044308ddd05c60b9454f8a8b1ec20d245898fab079e4122139c58b1d8e01ac46882730b1e006240ec8b3103922b62c388ac945f0efc7ba4a15a02a196a3dbc6bd0f6d26265db8a82921316348a548d18a42162c084898890b71af481e804d0f6f434c647828d04191c6622e86808b0706249ac457987aa0062141d25f1c821c648d440638692146499994a50a420d243db85210ff614641a48751050613e42bc80631e0e1eb442d8bb080c714841a48f070ff60d246ed85230a4a148428c80db0b161d44141864b11a217ec30093d31e26018c60582691bce12442c18c3100de04248a8815d1b6d234628c85031a7e23bc44e859b08f2018a3fbc7ad1f2d0a0e40287f70d6a0a0a3fbd4a50af34c9c2bc87b78b8a3c1a2bcc57915b62a2c3c08b4f18e515e64088a7f150a230c4708a868693036c6ed879306922294027440b86622d5a1a4c58b0a3214943fb41158d864baa06dc40b022a14646ed81d30a420d245188a6f14d629ec06d87b708023b421a4c40b022a14642908ddb066e23442bc8349121228e42508abb1eb6072431e88ed176631cc540856d100223ac1da8a1492131edc47245798a06148428c811508160cdc5bc857891a32b1c5708a4917fa23446cd4579a87e1f6c8f58a2f121215e46968ca3178e290a517c7db1eb62b146958d7d19450d267e894730f6e28f41a48a568f6f171430087b692773a348f68ca28817045428c8ddb0a42148c28181d3005a036c3ed91eb081628e45638f5b1b062b12205c1d3005a036c3ed943f0816291c5ad8d2c8817074c01680db121200b40e980db0fb6372c205877f0d7e4bac117440b805a1f6c8f588cf11a622544a7859b19722ca423c840a81b71f6c8f589fb137e25ec5188a6f14d629a453d8a790c02342447888ef11a62f4c06d839f0f791dfe6538533186628fa2b6c7930e2d0c266fb8db4845f28bc1a28ed082c328c45248221146904562818ddb0a4a148428c9105045e05846b085190a42140c6ed8525220a08bc0b0811517ca4d5a08ac519022a14842b6802d1002140c6ed85230a4a44141178161268235cc18486e516f24344400893b1ade1dfc320929a9adf1ec4685ca3d120b0d14537477f9aca218448288ed068a1dfa482ca3d146e241451f493b95322a6c54985c5194115b62818ddb0a4a148428c9105045e058449d87a10ada31a266ec623207524ee29085190a06376c2929105045e05846b0893a995323c44a78cb9048524ee28c85210fb6376c2818ca911e2253c5f2824326ae32e20b0c7fb0ffe1fac3ed816111e2253c6d78243197209a449d86dc99732754a4e41618ffe1fec2f887db0fd6234c65483d107b20eb40b081cf031e022486885350a66037420d8c33248628fa044c7db14de29ac6d78a79011232ae6be91649953234c3ed8ca886131a2c34b83091ade4bac556422fa53a08ba121caf7148e373c55a422f845e045428c85210a4a148c6ed850308c632ac3fa87f90ff61ffc3ed8cb90b06090c6db938513aa52744a7895311a636fc97983311b5d32163d48c8499731ffc026879b0e9227b43ec93db03d6095402282dd0dc201c42484cab8ada1e8431287e90aed15e65238a791a5a2b122bbcddb24d63792117c5250a4615dc31286230af208ba2bbc7930ff215dc0d589858e8e1d2400c45778ff21d1c3c98f3919f5045608a898521b239dc29285230aee18943f49458822b376c67187eb0ade382408a456fa63a117c66e411599c61fac2b785210a321fec3ed87ed0a4a376c2818fed19564d5c1ea845f022a160a655c9d5293a253c4698ca983464bca2b7c79b0ade1a025fecca9158d2de6200802d0e0610cc35a8b7900d612dc3fd879b18162ff46ed85230a4a018c9c68fd3129a379c36e84910e9e01bc2568091058205746db937e80c7148c6ed870301e246ec0318c871c7a2512605c703076203c486686da97fb15f42c081b91d9e406c3164b7988661ad4381802d0b0e146464487950ff602f435a843511ee031c88c82f903de045437086dd01224af2219c40117a20a0a200c8b30d8610043818fe70cc610cc2078e5a9003290456c8aed157e3d2c557896d0b8a1ac661c8dce88031b0c40086c30d621004045496d94822b647c68a72900322cc5dd477f9b5e171453744b395322a5451a90db14cd029668087410a8e06ec3108c6712da138c66e402d805a32e43628801014a35ac3d0858728e50b6e0728a4e814b00b479380a519721ae4362868b1816) (ReplayFast.packedGroup 6 0x15ec53d89771fd519865528a9317222a5a2f3c51b0b0e4c1449a903d285115ee38f857b12b6257c5e98df712c63cec534457b8a361f7459685fb1932416c0a789890a5340f4045447f8dca108a187c799126e2ecc1874453a31e253a211cafb15fa2a84a848aee87ff053c04542ff935a309c55142ef8a36123c21a88aa83c32bec53b8afd15422a341e2839518d507360e682ff04c5073602181cd0bf63edc38286e5071a0bfc1ff8afd158623243d389491766108c17b85fb02a21f847c783b503c253840c682ee8847010c57e90f90fc10ffe17f838d008607342fd8fb70dca547c1ff842318d6521a211c0430bf605443728389034a108c9be87a70fc239d44ad44238bf6054402186e503c2521c17787a70fc2170c62943ff9f6e05441da83ff07120e0417b8b0687ff1bec0e685fb0e06010c1c682ff2a3e1b94211894f1292254c5fc8bb31b7e0d1c53a8a7b0f4e175c3cc83ff0fb9108e7448a210f850ffe3ac863685ff3edc0a8870705fd0e36381950685ff146c91f82238b7e123c10cc1030f2907860a882f7197a006475183cf031a0e1c36b8d151c7631820e6cfb702a2010c38387030dca4f0c10c81cd1b6e06941da8389031a16ec2de8521091a16c40f08a8f067a2bea0f0d39718d6509419e8988839b3edc0a88bc502061c1c3818b65039a022c030818b0a520ffa0e6cb6526d212342e0818102b201cc23f808a82070bf417f40ed8ab217f40769324818b0a2c6a2406780ce2b0455881030b162b3c062806b15b61714576844d1332236c5dc8ce9084610742fe8d1715ca317c4ae88f1113a1d4c08e81cd15f207847338ac1159e2b6c2e2844d1332236c2fe8d1715ca12dc5db41e18ff62eda0e6c5fd0b8a141c3d690c50b363c7c0b280af0981040e062806700d62b6c5608ab115da040c57c85c50c021e8c0e68ec715ca1dd41118acf08a6143a0e6c1cd1516040c57c80c500ce01ac56d8601158217145588aed009e0f94567844d243a1d4c62f80d111e243f409c41cd82062be4062806700d62b6c5608ab115da0c4c91981e1159e073453a41039a0a0314033806b15b62ac4576838d11b6040c4ce8ace8207040c600438d97720314033806b15b62b0457b85cf0a0e047450f89e3133e0e32081c0671562040c56780c515da01ac56d811d0d3a26722a1c2e51f29040e0338ac11562150c54580c515da01ac56d8af70b9e040c283857b0d862b947ca82e514e915eea4b8543818a019c0358adb15822bdc2e7810307ca3b1c38843e58216013c5f8438d801214d20e6cb4f0399078630781e100250cce07585e70aa107361998a5c82072bdc3d491e301db010c56d4067a74a29d40338f430b1a03140818acf0a32042c7d58b1313c2138c23180ed0faa43bc027906281db019c2c68103159e14644f08f431f561e8c877880520c603b402741038206031403388270b1a3d0c57c8aed0ab22ac44029325112e2b6c28687ad133a318c62f83bd12ba2a7c6a48f8f0a3a022a081cf431562031457680430ff62b6c57b87a90399019e2c687a315620314576838d159e019c1f28adb0a862bdc3d48a75020607362bd8ca31d162672081c58d0f46019c53a86c315f2088454f80c50b1a1e8c033865d0d860bdc08181cc8a8703142c687a300ce0f9456d86610cba2bb41c68acf1e862ac43fd899d18be257475c82f70a861e52033c0c5071a2b3c2c687a30d163d0c5588aed15ca019c32087fb264a2be453a898115b621bc3e3800e93032bb428687ad18c630ac82783b504223d2454f4067818a0e345678ab115da2bdc03380430af62b6c3d4899d170229d2033c0c50b1a1e8c365898115f22bdc8498ae5071a2b3c6a48066871b042c47b406780ce17ec307838c80cf2ac4576844d0d222a7c1de8ed300ce170ca648ada80cf1434320801311b225741718c5f1a7615ac0338d8093032be457b80c515da2b9432085030f26146428f851b0a3a2b3c56d843b0042183c037836f044a29d4195904f020e51bc0ae81a4922f424c4e68d070db51a765db88da8af7010c2e48ada839b0bdc0628da703990e7e2ce859b02ce0ff459b438d81fe2b6a081c01b020626820e6c08b04d2379c36e874f0b6240da0cdc557074e2d1c72087cc818b03141c68a74818b15ec1cf932503362ee447788cf112a316c5d98af9159e047450f89e315824cec7f78ab102ca453454f80c515b61eb42e28c73218a323477d90051811066e53a839f0af6066c57281cd0d3a2b3c56d8ac115ca1ad42e28ce90836245c1988a8b1a9215b47398f9e922f2b6c2e28af9159e183c3d689e3133e2a7c75c82e71eb91a7635a869d073e03145dd8804839b1634700419b8336245a09bc329026e04d48a980eb0399245e1c68ac090df16342f2888901d6494a1c6c90910dd066e5b7857b159e1414296839f15f2047450f89e3133e14cc29b817501ae4c9479585c515b6031454f87af05ce4a941de8165138225744ad8ab1088a317c2158863111e3fbc40a836303360e3460148818bae245c8c4469d843a52fa1cfc57b073e087434e86e516fa0e7c4408af70f9e010c7a1879f1d0638f462b83d10cf61fca34ec39f043a15ec8ef8c7d15ca2ac452e804315b63d0c3d08ac10d3a109c46a898114e92df63a08d010a8e029477883d31a96188426f8b829103010c56d85c90f52)) (q (ReplayFast.packedGroup 6 0x120e5698a6d16162aa48898a3a861317f427c911f0c7a172417742ad95b62b8456c8aab17222b2210dc0970d86147c28e8e170115073634b90a082971f740b2938a812f1bec3818fb7012e52e41568483004247ac37288051e86052c184821b19ca3bfc17b8d491b4e147c0458f8f12b6257c5e98df703990c267a1814b0436039483c866128fd0ab63818f6b0906008437d86e5055a29d45378a731ff2292c53590d5061225422bdd1ef0fb90ab624187030042025c8f586fb0dca28341568ac1157e45d452942ad8df6283424187030042025c37282ac8a530d246a4431d80ce290a156d1eb0fb61ee44a7895111a637dc15680dd22c20c7456d42ada3d61f6c3dc89531b7e0ab4074431d863a2b62074ca3701d23efa156c7db23d64d3403389531b7e25245d9858b24aa3bfc3ee82ad11d209bc2544483812e4ab218ed0671555086e10d8ad2826b019c9a0412f835a063a04bc12f0e06008404b86fb0dca04d43ed822f2662019c345847f12a237dc408831c826b04d43d1447f960639e45374453a5ea2ae21a0cdfd14dd0c765268f7314fd0ac677b857c826b0ac42c58134861f32b4640801486030d04578413593da04be09a87030042025c2f88fb70602162c1a48d4910460eb40974301826a0ac604b80210e061bec372859100ce2834158830115a50ac62c88067141a1f6c158830f0fae26c42fe8e79129e254462f8df71e6a0d0c46342b195e22b1418e8ade826b1c0c01080970fb61bec37282b1045e019c09a8af1158a0d0656f8ad3063b3acc55a4135941a019c09a8301959229545548e79059e0c0209aca0d00ce013c3ed8135061f295c5378aab059e2c0c180ce5d19a104d62fe8e79129e317c6bb801101a203cc09a42b186920ac2177c1c9148d0ac63818021012e17c47db8d490f2a0eb417d83e5025f03bc622809107b2044c79f4097812e16341174097825e013c7db822f01d6025a14ecd5304ef3294555421b95ee2bc456f8a61156a09dc523420593aa52643df41e1868204620e6cb29118e292a098c0eb0b1a04c20c5d351252d053e307925c8297161c28c8fb10cba2782097c65d0f4503a63008a3c8047062c097402182960084011851b0e0e07341778125247e010c7db86b50f2a0da41768301029e03a49e18551260a114c317414b8e06008c28d8707039a0bbc09280431f6e1b940a583330b122c1c57e931b03c1052e011851b0e0e0734177812527961c1c011923f0a36008438287032342052c176879482971c1c0e6802305de48fc28d80211f6e108c045814f01d24f0c2a885930ae646c410d4125a09a14a2011c20500460fcc38181251ed61b943818043039a008c01086b5024a4f9c17f829d28c62a545338a350f7203744a788d3194e14ec281814a853b010c09280e4829740f47d041258dca1c0c0e680430df6008401187070d6a0da417f85971f6e058c2c78015029608c42c892410a42387430e82e324fa17042dd8b8701164b5c36985c3030e07cc06391a5037a08441da93fb0f72253c44282b1145a1ee44a98dbf0402252444689511bee253c44588d3063a00e40928a31146a290c51b829d1471049619a812514ea447453442b194fa29945198a81072a28a2118c8051741008e01182051e32008c01087030df6073438386b5061e0da474e80151e2a0ac46458231091e3b021b4c48d0e8632ec241430f80ce010c46893d31ed64e1c17f860701ca4f34a318a93032e3f6a011c2050042010c38186fb039a0bfc38387050dca192c8d0830f06d2269c57f89eb15f62a8c562827305ce49043d1932d15a6163c58087950846005401194091a9a114c3f085c31eb9114e7db814b1a2a16ec36985731eed108e2468d4286d31c0c02186fb06d20c6457e43698e06010c37d836906322b0a1b4c6e50e06073402182ff0df640944a98dbf129222344a88df7129e234c2cb8fb702c60da457a89e714462a84559829d8bae13e469f8b510c1a182c2118727078e1d7c14e8c4888472c7c42c83bd028a19421b4c70300861bec18cc80504390c3e0218a7514f629e453b8a6b04e623242eb8eb5178e29a2102c0430e061bec372834714ea29ec53c8a6b1192253c5fc90c114d100961168cc72531008e8f08443045a136c56989c1076a4b0a010c0430e061bec0e6802106d21cb401182ff0dca526422987ba80471a541878afe8043010c38186fb039a0bfc38386e5004a2bdc57c8af5153e29d401189630442146c17789490d8620745d99325283240f48268020804b010c38181cd1f6e0094102806b15862bec57e8aef0e3e175c16142058086146c199858d0b122acc57d8afd15de2e445684025840a010c38181cd0e0e01ac0128ac315f62bf45508aef1e3229dc290871f0bae0e5424e8121192617ec1da8a8d24fa2774475808a840b010c38186fb039a1c1c7db86e5247e0bbc18c8423040a161c4b4905a840b010c23f8af115e60814994944918d511fe02194af00860bfc018857b0cc100c638f932d00610c6638381cd05de48fc02187030df63edc04a847f08c6179c315869d02f32bfc9968af12a4a00c65698ab502f20c64018469d8a361c1c0e682ef1f6e48fc64c814f011640f409d80430dca1a7454e8af314e62a241e28fea8d3b146c38381cd05de3edc91f8c99029e022c81e813b00861c0c17f86e50cc2) (ReplayFast.packedGroup 6 0x23b44698bb30c4a052a358c6010b8a141c3468a1912ba234c6388532828f051c1f393e2828f051c2c5847d153a29f43588aa328de107c1f246b18b16115c1f2414788fa2a9454e806b152a2a6454d8a97028e2a4a23ec47d2705188e21385070d6214ca23ec623153e2a4c0358a99152a2a6c54e882b08fa2a5a415c5c51d7511f6311836908f9188e54d806b15322a540168aa30b9e07e43ff8a93084e141c54e8ca10a661b944678c5b112a31a439885fb0fe6166c8868479273e188a0a3c60f0c821a4468b90ad0b9e1c7c0a38aa29043020455143e786d21b141f38da115290f9e54d83690f1a2a643ab8aa50c02107c1f38a9286d31e3454c8a9f06d2115c3fd8d6b1e86399c5498a97152a246c54d43698f1a2a6455181f90b920da44a7949c86d31e3454c8a9d18be208454d836914cd20863618c011055115e552878d15322a74016845712ba317c410840110572a5c4ce8a9290432a74552878d153200b422b895d1a762a7c38f8a9b104222cc5498c0f152920861c88a9c8f1b010c035858d179a13d62c6833310de179444b888929962cc42c1800f1fce424a22bcf050c02052a1b4ca9d0c962a8c6f58a9f03f22cac4a78b451a8e106c4a98dbf12a237dc62f868d152620c454a8aa31532334c2e4899d0e3a373c54b900b0a3246bc166c9e10bee12ec127c4ad0db507e655182ff00862752056c6b527c2021a055c6a1084e1bac1668d1912423342047ca9915462a4c54d86a11306280c533808f154202b47ec81fb0baa461454d8a6715261a840568fd903f6170c4c18a030baa3f3405540ad8b862a6c4c18a030dd21bac2ec8fcd0d1e02ae41580aa811f2a4c54d86a1084e260c50189c7118e023c3c58fc30caa1764347408f8ea22a4c047893f18a2299c54d86a1084e260c4e3945f10424ea406b81f91c9e19547ec8f1103f620a4056804b09ea11da0fcca9b0dd21bac05640ab8a5a01ac5498a9b0d42109c4c189c714ce07e4372870b1c9e19545278f110d7a163c15a836923a21e5481f82ed091e02aa0fcca6715262a6c35084271306271c3e9838903f219643c5878d1e22035c443831083f3299c296806b152613e40218aa515361a8421389831406271c71081f90d7a163c15a8795049e1b741a2871d009625d416340ad9526280c4c184f91532010c5528b3d105632bc54d86a1084e271c46387991f8624fc49b882118a22ecc62d80ad08ee2e4c53381f92752012a056c6410c861e1465788a91e2236c489380ad1fde115a463ca9b15261a843228b9303ea299a040c9830a0e171429a87a90f7a05cc29987b90946280c1408caf1936215c2cd83fd0101189628385c50a66106c549842720a22a6a040c5070f5216742cd84cb0286020423d46238c4618948e848ab87863922452c727241d070630681c080132ee40049160904f07ac36e4147805a2a7a020c041028e033a411c6e71dc520062c386208f871fec3f947bf84661dd60a687948ebf13e457b439fa73a403a11fc027073d017602e823e85b31eac16c464d805a19321f2c2e107c91d663eb8ebc8e231ed4673403180622bfa142c0430509177e29685de8b6f1f5c2db47078fae4faa382cbe916691b363208e068d3b181c58a46958d2e2cca330c043244119760778794811f1e5c04745238c822742158c523056103163a080c4822b007c08a462f8a422c2215ac52116010abe15a82ae8c570be445245278d1a4d4a199c51b0665149629389948a3f36f4081447f85ee32f217dc7410db5053628e82fa81df0be4077408b829a022a0a3c1470115054e0a9808a8223044404540e781ce022a0acc1590115032e065808a8183030404540cd819a022a063c0c70115030e061808a85f7147c04540bf817e022a077c2fb01150326064808a815702ac045401d803a03ba0aec01d02b9046600e81188037006c0ae41178036045a21ccddb0f2611fc19581eb06524c7421c8fb71bcd10e63c9847f065214941958ddb263a148c9ed851900de0d245c3843924ce19a43b78cdc8b670e346f3447f88fe042c0ccc353033111fe085834907e50eb62e28dc0871b0a741c64301812a024431085b2853b1b9437d87031f6e058c0108205075a1f6c4a583d9053a18bc180899315be2b64564847f129e25444a98aab11a637dc6df862b19890c063d483008c5f2b143d48aba853b0f643ed829d157e2aec55c85fd1b710a761ec87db12960a7424187b9129e25444a988d31bee36fc29a80270c5e18ae10086090bfa181456c89d70c562aaa317cac9159a283c4e98aa90c0617fc315c697241a4814668448395be17f4569429d87b21f6c14e87b906010a761ec87db06020f643ed894b129e234c29a80270a66254c6df8949112a317c325863702b634fc5548a69155e2aac2b0901320ea2e9414e859d1fc213021ecc06719c90eb610280970d8600847db87030df61b9424183ad1ccd03a60748a48875b30049c283491a9217c44028801075a02243ca82fb01de31141ec86250ff21c741a2831d146e28f434b8c848bcf2d6c4954483812e1b0c6008872840b025c102833f8b0e3b1a102c09712ce081210dce8b1cf10816439821b1a92008438186fb0dca3394241833f0a1a17f41028309066d081647888ef18be2f4ca0b85c904090cfe4c98a1315be2b644eb8aab147a0cfc34b81c90d99))) (q (q (ReplayFast.packedGroup 6 0x14843d385c30b1e387440e85bb0b72353424684870196006492082ed284e4ce438e86e71bf1271e39786dc90b7136c42d49ad8f2615324d0c3450639219e071800710cd199e7cf86670cc607943b38e02932b10d433449838fe21fcc1e98cac93030394131808092eb2b6c18e90db14e925a690492850876154a49ac189070524ae3918d709237398452a48f98b9e2f82474c40d1f3d23463e187f50e3a4702466c0810fae0392463c6bd183519be17b8d491bde05348dd82691b4a16c400c93091ca515e62bc87f48013173c00443758ce60aac337430f8ffe0dd466e830e910f138c26e85b890630c94344482b8e72028c34248258a1a17245c08560903b187430c80189003117407746178c2e48523e8cac51ad62b4c24187b78fb6345a3aecbb51795196e32d81b10035196ea3881b102b90926390875504922332317ccaf0d1e07ec32d46138d6e002a2aec1f50cb10fde3948baa81f7184c1e187e0811f0e748b2408181f6157453e808f05c202041fb84b38ada216a1fbc55d01f629f404782e117c5020607d86b50aba29f43ae8aa30c5e12cc54f87b7154a2a4c1fb8a950c020202047c7b7154a2a4c2598a9f07ee2a5404780fb152e181c69f88f111da234c62f8bb319d241a4213844315363ddc1b4871d19aa2a8a3dbc04315322a4c2ae8a7d09662a7c1fb8a95011e03ec3db8aa303f202042fe8a9705c228d46e788ef17a652723dbc0fb0f1b1fec052cce3014918be54c862f0042049412686648ebb03ec35a83f71775157607d855d0d7a4f8a363c4df1d1d15768eb84b3153e0fdc54a808f18021e7c54b8a9309f215743fd8aa521ee23c44768bbb11a62ecc54d8b61189515762598a9f07ee2a54551880500862a642fe8080896712cc84d80fa896700b40fc8aa301f61ae41fb8a95011e19b45018a93270604742c58a97267a157454d91df09661ffc4a7894912a647bc55288d318be36fc60b8bd90c0e0f045a9455d805a2a8c1fb8a95084e4624469894f096700b40fc8aa3011e52721fbca670966523a11ac7b70ada40f208bc1b7022d023e36383f7153e00b455185c9153203ec35c808f152a170c2ae858705c2416c4b482351745157607d83f7153e023c54a85c3005a2a8c2e48a990a361ae422b44238b1a22d21fbc08f152a170c07d855d154a1e341fb85db0b8e2a8c54c851b0eba1c2c3e88a7d207a4b7c21191e5091e532c81f88008fa31574552878d07ee171c54c808f152a176c55181f70eba1f1c43791d68ebb023c54a855d154a1e341fb85c71532146c3ca85c30eb910ce21987348f1b023c54a85c302c617742e58aa31532146c59887950ebb27c407786c68c4b1abc63c455d81f6023c54a80431532172455187fb0b861f343e891950149115e09291e5091e0f2c81f862087ef2a4c0478a9509f2115c2ae86250b1a0fdc23e80fb1306280c4e383e91c022a6a1fbc75101f6023c54a862512123a042ae84f9149e31e437282cf0b1a115c3eb85c31306280c4e388f9104a3d0c700880515360fa43e983c303860e241fb46258ea203ec51a804d1d921af419d8a7d0c2b163c105455d811e2a5427c87510b8603ec49189291c6a36fc2ae8a35039218f42fd8607152e161c8d792790836452c2218e8108dd15760478a95096703ec48494c288af1d4439284571d02317448f89291b7e1c943058bb323fa29f407d855d1c1e2a5c0e482e11469115e30584f90fae1d4407d86bd1212207451a8a9703921574912408f81f6260c50189c70a5a17142ea85d90bae518c54c802d00862a7c5528a9309f20da454d808f11f6240c5ff8b451b7e24843508457152e11f41f48e0f0e4a072462e8273146911f6306910087d31a8427c9205163a1d8c39383e888af1a8462d84f90c0e157483483ef0c7a1db439381c307d320ec34743698d6a2eea10ac61517dd03ee10a806b15322a542e280fb153e1b1c549821500d62a6454a8a9d07ce2a5c1f4836907cb162c1f243e9946a373c47888d3096503ee10a806b15322a540168aa30b9e07e407d86bf0f3e1ffc55286010c4a233c5dc88d3176623bc4a787e10c720fa48b240818b8a34fc47888ef11a62f4c44e808087cf17147594391822223da10ad4c3072229f407d86c3153a2a4c1f38bd1152e085401687ff03f22a944bb833b18c628d4286878d153108561c8821487cf399c07d439181f61b0c763839101de10d414e8662872303ec10286630a7e1e520a3c5c9020903ee54d814701f6010c54c94c315261d5c54f83910ff60f9c5518a350b92049c6be8dce87233d0c9c1421594fa0da48eb41058bfa343c4ce40fb828e03ec2c6938281f703ec01694c1179a293a07dcaa5028e2a7454f946f154603ec54c851b0bca041410a8a970b0e532c247865c842b2a7454d90a71525041653e94bb0f1a475a07dcaa50f5a180454e8a9f0e3e1f744ae8d3b28de2a8c0a380fb146a3b24459839081f72a6c54f8a9d28de2a8c55286010f5a1c7c3ee895d1a76257c6fb89611b7e11f42e5810508861a347288c5f028e260c50189c708ae293ca5d9395059e08541098d670dd61d8454b8ef3106600447b480fa88fb2a74552871f0d1a39444c18a03138e18e431b81c9038e070c2788a35240a115c3ae8a4f0dd608547794147952a01ac54c847d154a3c140a38a350b8a18040e4863911e2) (ReplayFast.packedGroup 6 0x1ffc63487310fe60ed40dd8c4904ae1b7c7ab84df235e1cfa34fc68703222f4c1ca869e85b31a1c5e987b505b11a1e292819117a6010c95688f90d7a20f423286871746221c1138d1e8d0f1a1c575488780864ab42c786bd06be1cbc63b8887256240fc5a5848f0ae520f60c88043255a23e435e883d0f4523e6292819100862bac1af8bff15e601ac320851b107a153470687a2907b064441e46879db22be2292c6870086064429290290f6a288441ec58d287d1a1e5e98da3107a1a1c54285250f6a1f6c2c689d890970f2c5d8483d8b9240a234fc7b5166d1a1e2928bd30f560e543da89630f7a1b943ed858d0a7e198c361822e8a7f10d429f865c8c9f41bc56d4525866e2f4c3d5839503223b1c95687bd0b861ed402187db1b8e03bc4b186e5111e0b9c32e89f90602053407780430a4a379c521869f086e474a292c25703d638141b043378f461b0c70f42db80fe051216cc7db1b4506464478bd30f560b9c76683bd21fe1b9462491c504ae212c47c8525138e064455f806b0c82193c55d419186861f5c1ab82db077a223c5e98ecd11f21a1c173851b05b2471409d90ff0b8643ec2cb86e51892095c42589c702d612940948b6f17fe1eac36288ad0f46163431083371a82064434886411752227c65780bb1ec51a1e5e990ff1d9a1b9444783bd1892095c42588f9138e471441e87ab05ce3cb434394bc907b212c456884b0d8a0b9c5e990ff1d9a1b9444783bd1892095c47c89c7238a05ac25281290fae2dbc5ff87ab0f6a3bfc585816512ba317c69d8da11a820cdc2268691243a19041ba85691c5a2ea44eb8a3d01ee20f247cc84b0686149447c8a53045e29642c68e3891f32f4c87f8ecd0dca212c292834506621d4444783bd238a05ac25282e702521ed4362897311f2368454048f99802368455e87db11f201aa4b9c97320d923e68f0855b02de10347bc484b97a643fc44783bd238a05ac76684a518920b9c0948b6f11061eac1ca8b4f004e02bc41b8833195e21ec4258857068a038c47c852f028a01fc29e889e969f0c441a183450052075c18e883716562d3a5b7cbd316de41bc0584b6f8a4a282c1a38a230f6a1f5c1a189f7068a27cc5b0c58d17992d2643c8f548d0f1904327c599113d021e068831103e6021a292cbd322b9076e32781da899f010c4eb435f8086538c02192ad06be1b14689806b1b4252ba1afc043255a17fc5758af906be1a2c35e806b156e179457f86e709f2149417b80ef05fe123c267452580864ab41af86bd187e01aa1afcb4900864ab42ff806b04c61194663822d0ada1974343835f08ba14949f292c30b212d2602185e525b528a60ac83848bff00840218a7b1eb2170c0438207169248fc57f8a290bfe2bf2514c043158e021c103820303e629ec0358b4d04c6106c0408eef072a298c4a788d3110a4c845148e57149117fe021948689e313c42ff863696a70d1c57e43ad8c060eb2179c64505e621825a7c86b03fd0c1e3818b9d1fa61f341838c869127224c3e64b37a3d62c343de8afe954b4efc909832894c7298c5524b35803e290a126c087049a2cd428d80430f2a07a406088890aa62014007879c966b1634043824d0a361e540778872829f1f740a787de966729741a7831c965b16547748eeb0c1e09e456f4b2984f21b9c9818c36963b34bc584860116b609e456c4b15a3d6098c17f4b098c022b6a0a7c14f12b12c067f38703129a198c6c686e0834325846df895d18be234c6748be9230e41d45a881a11eb926f60938d6d129d133e2e185e329b21c744de4369805a2be455b8369099d2a7e131836900d52a7628e85510a9a03ac54dcb3124c1133e2678ac690372bcc035881a899f133c5794a979f021cd24d5c02d15fe1d445638ad5145626ac4f78af300d62b844ce800911b52a4e6208af894c7368c53d49698a32161c93c8581037225a2527c4350431006e0d9801a94871b7437084e1092128b617b8d491b4e05348dd82691bce12441b789dd86fe0f3c1e6801881eb03dc07a8b2293a314cc4e2c41b02dd232604a80910c4231ea32fc65f20d122ae6778bb10f8522a65548ad31572389456548a195be237c62f8df711e2189488f8a6112121f6a3c0c4e319dd15fe340845f0afe1fe40db8e9c8eab22ac5cc91f48a9f181c87b86390eaa047c4a788c88a2717143c0442f9ab60c72202cab115da2b6c567850d18550f16a928af082df1ad4331416182c2295c2c5840482c3162c0b783491a9205820b7c5870b16032c4e287b523d60f1457c8ac102de234c4ba416f91e2253c4ae87bd0f720a040b743c58b0e162c06589c5078a1ed48f585590a9e13e430086a711e223bc47688d31c6a2f4c44e8bb30f7a1ee409382810dda27442898f470a0e1f74357842f0e3e1c9445088a91b852746015859d0b3605a41fe89d11416425a4e8c4f921b627ec525805f00921abc4608475099211ea4e2cd39154e28dc68488f111a6436c53443c5878a28e42508ac114a635d435789c4878b1ed48f585070a66233c46a8bb911a62ecc62888ef129e03a43de87b9050205bc531904315f105be0e086011a7e278c4cf816e8197161c2c580cb13023a32176c0e50101032e746806b0b86032c35e85210b1e307c40e80190e5e2d2a065c7b51d1a2884035852110b6537c7468263010253bc1e2806b0d7a)) (q (ReplayFast.packedGroup 6 0x23bc2008bd3144e1ea413a40a1884e01d403b805300f2014402a8191140a1a440ba80a10b8a12246ca419193f607cc511817513ee0cc44ff914b05b6283c1528271144e1e9c3eb81d7056a23bc1da81911d86280a16dc17513ee07cc51186bd0f4607cc511858b13e60d144fd427184e227ea15ac09d014207fc7568c1684e307cc511802d02ea27dc15a8a0b2296287c152809d01420d1419889f313fe162c1168a07141e07fc282863d11e223cc62f809b0ac21a841388a16856b05d44fb81f314461af448489f3009a0cec30a89fe854b05d44fb81f314461af451582a5199e289a152c0b10b921ea404e80a10c7e23bc5e98275994627ea138c17513ee110c22692b9143508ee045807283ff17f430380b083ef027405085fd0c7a23c462f899d140d07ce1a389fa813737dc6288f870e3a05d44fb809b01421c7c50d822d0d12110c23a8a0683cb3f7407741db8a3216347d69063035e31ba0ebca2b172e080430380cb141d04963818fe71602253436e8b3b0e8a10cc0f28ccb1a3e04920bac34313f505ae22e86890afa4abc2c040d791d223d2059cadb1d262b3a043c69b0f3101fe956807f229605d406b8af900fe4ab4579816b15aa02cc57586c3040a19943318ab70406081c20d8435086e1a5c0a680731be23624628855111e617fc7208086816705ac579817501ae2be403f92ad047a192c320868d03ae2adc059835f0a36225c84985b90b7e532c762815117062a6c0ac40b395aa113457c84f913de28ac5708f371dfe02cc4ce8dad0386072446f87230e420d620ebc0d715f205ac56a8aff0dce075c7148ab683af035c57c8aff0dce2bcc346864102d62b540ba807f06be146c2a6841b0caa240c5cf8df1156d05ae9568175116605aa0bac0d715f201fc956823d158e11945708bfd097e05d45798ec715d61a3455b823b09f2365465080ab17b905d6956807f229505ae03f8bcc81af01fc956802d1799034e0cd81f680ff01fc2c694ae817717ec26940b395c23bfc4ce8da9152501fe53d943f0b1601fc478894f01662bfc58a8a21194502ce56a8ab7158e4ab4016864d15f21af427c8e7f15c20d7c15a845728f901fe56a8ab7158e4ab44698c5f0bc2206c03f8aff06d2098c3818bfd138a4bd2043cae1161a447a03fd47d0f6a288456386c300fe30041a484db149201ac06e84bf0a6a234c4a78d4914c501fe7338ab70b22047440289ab23c2156c2b6865d0053104c3b3840d1b75009e292802705b22d4a013cbd312c61eac1ca87bd094a009c13f8029010e2dbc44782e7077a31248e281d702d620dc48a80b3113e166403f40b384fe46d203fc02717a6258c13f87ab072a1ef42528b6f005220dc43d881910ba223c1738f550176051403f819d04e1009e44182e7072a0c44013808716de2f4c3d589630f7a12940ba80b30c9642ec1a382e7111e2f4c094852505b20ef457e40b391060b9c1ca831117a61eac3de8175004e034c29780b321862f4c3d583950f7a258c252852516de223c1738847109a215c40c831704ea04a45758367079216640a240d391060b9c1ca831117a61eac3de817512c6129401382d916de227c06b834d01a6279c5738f11269d035e3d582e7113e2f4c4b18883072a0c443de8175094a035c01380870a4a0b645b7888f03b62b9c4ed8aeb21760d2c9ec827502523c24689836715c602bc3248647102a205c42e884d10f60f1c8b280e283b72f4c3d583950f7a05d44b184a5004e2dbc44782e7062e0a8440c883710ba213443d88671eaa173c16d40d7810e0b641a38af4810f0b645b7888f11062f4c3d5839505ce258c3de83a3094a035c29680870b2e174c0ed8311004e206441b884d10f6219c1a68ef883b7021c4478bd3072a1eac1d187bd12c612945b785d3005220dc43d82a50b3221ac173889f0686076a043c53d17a60b644b186e50dce1eac1ca87bd0b86035c29684a507462dbc447888305ce268c56e8ae71e3227c43098665010e07cc803831102ea206441b884d10f6219c08e83350b262a340778e1c81af2f4c5b782d90d56268c2928ac309e621d442b87ab074a2bf432783950f7a258c447888305ce0d0c0ff83110a5e035c16d889f078e0d8a355c64f0a7b2f4c4b186e70f560e8c1ca87bd111e14f41a181ff02d647c415281d722ae21e20ffc02917a6258c37387ab072a1ef425283a316de223c1738819106e21a442e886b10f6227c0ff82a50176075ca4142db97a61eac1d283950f7a258c44782e70a5e035c44f8145033a0b6a29ecbd30f560e5429287bd0b86258c25286e507462dbc447888305ce0c441a5834d004e05d47848819106e20cc42e884d10f6219c29780d7113e0b6c1da83c713de2b849be89f101de39648bf8af2878f0f1c1e4853d0d550b6e62491c505b614f2327cbd30f560e5416c87bd12c612941d18b6f111e220c173859722ca174c39d898b139e206441b8833109a21ec1a1864f06220d34433464f97a61eac1ca87bd0ba6258c2528b6f111e0b9c327888684e309c462442a58f560e54173836323e20a94138488790d2227a41ec64115951a7e4f389a316451a1e4dc82368c9f166428a81d723e114960218bd30f560e543de82d9068e3be216cc69f0a4a2f4c4b18687111e0b6437287ab072a1ef42e1883d0c9e1b9c8378ad690d309fc43481da907b) (q (ReplayFast.packedGroup 6 0x40288d228697000440943358002202a18bc00100a22c7a16fc00100a220fa16dc051000220ea15ac00100a220d213ac0511031017e028805e8403014441941ff80a22cf20fcc051195d075e0008f5c822f2574073cd3b18be0b7c9638a3e810b25744b08c5f1b7e34fc57682df063901f6226875280f71c443dc403da37612b459a403b8656045c1934039a8b62a8201bc6e309be12ba005c1d703f1001632d858080072a644108a948003000c4e58005136e002c00089df121207fa005c9cf006e276c213800b13a6141401c803d00f6278c01689eb2312233c62d85631fde17f401d407b807a13e40428db0806f26fc4e7800b13a600044ef807d00f6477c01b89e3005a1ffc4f584a913dd00de3a8800113be002c8ef89d3139e00dc01e84f9010a11c420d816f01ce1c0c40240e78002277c01e800b13a6273c27c8037000a26dc8ef808508e2106c0b786e50ea2141402187fb13ae1f6c07385fd1efd021601c88af18a2316c4798fef1cfe00ee26789ee8017002c2c58005136d002e00089df0402452c4dd40018076002c6e980010c8202144ed40cb8fe61fc48728cac80034e7404289db121a2e7c00089d30076002c01b803d13962f3c7fa89ce810b002c00089d3007635ac4db8e67010900ee4f380cb13961a6c005803b006e00f43cc893f18a22dac23a8cd9184219d427589e313b61c7437d86c10ef1032e1a889ba801726fc005834713cd002e00089d3007600f400589db04ea27bc4df80cb13c609e460e89eb121a2e7c1a189bb1166273c6d889ca819726fc13a800b13b600b44f589ef0002274c01d803d056a30844838bd321fe0d0c0658bcd137509d600589db007600f402187fb0ffe275c4f589e30d1a0d74093427189c61f542314201868626fa005c00b03ff07fc4df4085869e26ea005c9bf0002274c3618c01068a26da002c345137d000601c803d0402275c286800113de09d42fe856b18be23c400287fb0ffe27ac4f185c91a7e272a002c27500161e7a000c001000709c44f34001807a08044eb850d0072183c2b588df16d6317c4ae88db113a2f4c3d6807d000a000c0008965010a278c01689eb0b92166c2ce82db1cf21ef437986f102d226ba16dc20113ae143401c803d0c1e15ac62f895d11be2dac04289e3005a27ac46d889d17a6259415242b58d22272a152c0510f52172473c87bd0b361674140849902d242ea100c20104eb279c4e5803b007200f434d8799127e24dc5b58c5b0ce61e2c6ae4271868e26fa100c66d00d6010c4f7800b0c0e080462f895d1b4226dc13889c302ca30ec0404271866a26fa042c03b007a1c7c04286768403010c4f78607007200f42b4400b807600e401e868b0016276c610890d10ca08044eb804313de181c2b44201939600f401d868b0016276c610890d10ca2672005c00b13ce1a2c01d803d0d7e278c66c88af172a316c339878b072507fe1a189ba801719b43cb800b13ae14343458957072507de1fe8f0e83e7171455c41d793aa1ec456f415384d209840a98149090a01ca0c8c091012627741f1417b95b600b456e4175918211ea082cf1d186d03660a782632431026e9e7875880f324f414a86dc80eb01e408e86bd0e820e6418e858f118e1a0c11380750fae24244d8807700861a04221809b1d4e46f417d86e501ce03641a040e7823a0c745698483156a1d7c450856081b31af40218741118e163c341822700ea01e448480770fb60e6408e831d01363a9c34091bd05f61b94a0387d71362110c3d487b9129e317c4c8409b8fae26c402187db0e821a04221809d01361d0434084430086036455d8aa7157a17f423540d98fae26c43a086810886010c0588f2f01b233a446a88d318a2253c0bd839d2281036621385fd155502c62b088db18be2f4c4788d3f155602860938aac813b1f6c5698483158a25ac32f409b95921ea445440798d7a1d0403b88c70136473c04d8741118e010c616809b0d7a1d0446386830b1e089c03a8077008601e404e8f3d131217240e4863911de2f4c44e859b08f239e404fc6e505f5027619d809b8d7a1d04463868108861a0c2c7822700ea01dc0218079147628f452385fd104a28c203cc079147a1ea45234079a39e1ea461640778d021e0445540758e82376c65680d90afd015665692e880a70bdc38b405183e6288c0c881d7142601ac04d8a2701621e9c28d8051013e283c15a833b077a27fc6a48a0280a327cc0508a0b0136289c0f98a23032201ac50985cf00ea01dc029807900a20154502809f141e02740828a068143026c513809f141e01d403b805300f2014402a8191140a02740508147140d034e3628da0814307cc511817513ee284c021858d179a026e0f98a230142075c50985e501a6026c4f9886f0b1a13d493187c711122a7478b80e68137027c50781f31446075c0ff80b1005a287c03a807700a601e402880550322281419d8b9713fe23cc04d8697140d075e04f8a0f00ea01dc029807900a201540c881f7140902860f98a23032201ac5098a0b005a287c03a807700a601e40288055140a027c50783e7140d027e0f98a2302ea27dc04f807900ee01d402a805100a602845e888b30b0e1a2c36186c5144e2f34503890f143e1f5c37380b119a2397473c40a1832207cc511817513ee282c0358a130b8a281c0508201142e) (ReplayFast.packedGroup 6 0x2aac6008ac91dfe345a092c11515be002c56b86e7024a2b6458b8aaa824b2aac08a852d00162b5c03a86f4822b241451e800b15ae08f43cb817b1556109c08a87fb00fe049456c8e5725ea3bfc62a412580162b5c05584f90d42109c4c986411d761c7c5648a250b161ba424482c70a6638d43c385031b623e5c2218e6e822b241451e8aab0f2e05ec0058ad7043a35ac56c80979d762b22005ca6f055a049403f87ff15b61fec04b800b05f22aec3ed88e51e5a1b0c08a80750f6630045558ad9053a2b246628663066226246a482f7082217e6064832885f30ab4092807f0ff6025c00585df05f22c922efc6c300ea08143328663040610d4292c1030ee90be64b38f2c812f37f404b8ac911ca065e2c58ec7009e076c1f24097832e2aec04b843505f2065c55d80971556106c156812500fe1ffc56d87fb15be2b6434b8df11162149404084a9840a28b217cc6b5080e197204bc1971576025c35a82779b42239204bc19715761564156812500fe1fec56c8097147a0be455582ad024a01fc3ff8adb0d2e09da17cc71d06020814516877684ef0ab4092807f0ffe2b6c27c87fb15be0e7472f86e50cc60d3c3618a56812f0ab4092807f0ffe2b6c3fd8adf12ce295c5558301012e12a4334808103ce0b6436e89210e3a242a0cbc559055a049403f87fb15be1ffc56d89930bae17e4651894f12a2254c4698df71b7e0d1467485df26ce3bec51e841b01a22aac27c920d1a7e18fc30281bf07324bfc3cd819715b21a5c0c28cd10dde09220cbc61b152d049615687d7024a47ac56f82f91016204c56d86bf032e29bc333841b06622a146d082e115762204564419790262b6c35f880b04ee30040cb427790262b6c35f8da11015065e3eb812523d62b7c405881315b61afc0cb8ac9182e257462f8eff129609da0cbc3b512b23bd46d082f718022aec1948ac901e63fbc0cb88da902704943eb82ad0ea22012405c2f916491f664a68dfe8953025c51642f994de0be455d86c3024a2b7c3eb91eb11ca3004564894b0fb63bfc651894917662f6464684a885f3259c68542a9839235fa092c12508023d3a092c2a915b229bc09282f9121237f4363c6b51d7e0bdc5dd42f98d6a00b451e833b150a306c8f0822d09ca01343ec4125824a0aa63eb8eff159229bc3cb817b0e3e0be41548a5685f30be447241cd9a76317c0e642f98f2e05ec38f8ac90fae3bfc4b38aab15761a5c27c8ba718be0fba156c80b05f201fc3cb82ad15be05ec3c08aab10262b243638f4323be3bfc4a58dd515b1049656c86b50249204e1568adf1ad62de2363ca3d1cce2c82156ca851cce0be47dc82ad02c21e82156cfb905f2477c15642f9901e2b6414e88131cce358452b8ac9021e17ec363871d0e622b6c154c699059e0aa4555410f821e31a417c481390162a12407c6b50f8f1f1c2a3480b8672399c52b46c78fe61b1c36d47c7909634023c0cadd14de1e04449819b07363cb23c0cadd0f022a140bd802d0f0e3c1403f8d61014a2b2456c87c715763d0c51e81c905f217ec55584f90fa90be669387f105f21fd23eace6b19491f1e0bd8add0bc22b5c3c08a851e0a01fc0528ad90d1a35845648d27005a1e145558d2111a217ec17c87f08bc332242f047b3a3d6002c1e883408f030cc453747738832040a3b6c095012218823acc2df10e2087a18dc78f0f122e5462d831a8ea7227446d40ed81da10121f0c5fb0b7a3bfa0aac15511ed0be61f087470d1d00ee17c803a89b3232c47b44b58ffe2dec25a84d9254d0f86a2383e08e7743ac31647178a323132388c07116e91c163a08ee08df303b456746f19476336c55442bd95ae0af454346ed880e4b7a355c7fb19111a8e3108019278e1fd2349c6930d4626ca349ca5d0d262bb2203c14d0a3208cc203469f829a089c715468f87ae31b233bc5830cd1131e2638a7a8cbf03ac0c7464f83860e6205ac64f0a3602d4247903f247e09849eb829721d5193e0818c3e8ad30cac19482110ad10c860858321246d193668f81590b7d18ce80880ce8c5f2b44a1285fd00862b722b3cf6303f10c6e18d856682eb22745e987db0f721ef42ce859b0dde1bb40b484030992017c0ba41d78f2e01fc77f870712ba317c4a593bb0aca0fac43189611b7e019ca30856104ee171488f84f114d22574469870503ad09de13b8ad88c2b0d6442e461394da143453745ff805a1ed4576864104fd17867c986c3096d174e7438abe8b3320f45664569876a15a22c7c33503f109fe572802d15d107f62138b930caa09fc0fe457f8c82236207ccacd15b2290407c80168ad3503c6c3453d8b2a183c5968ada80a3014434f41a180a242ea000c001034100260008051001103d6000805101e909260288001049114be028862e8a2b0004028892a87d3000402883e8847f0004028823e80bb014402e44f380a21a3a269c00100a221da267c00100a21eca22ac00100a2115225fc00100a244220fec05103f911c602880010ed911ae000805116d91196028800112a9115e028877288670004661439f80a20e7a163c05100020b1a1f1c0511f690f2602886f8878f0004028863285a300041684399800201449024395800201447b2439380023c420cfc00100a2067a1b4c0010a290d9e0288dfa86bb0004779400d800200321acc00110290d46000880e869b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a84523875f0a320d94127875b125236fc6e7863d0b8617ec0aa91af24f240f42068390849f161c12787470e92006426c80bc849f1b9402182f9049e0b1a121c7db158a090c61c84fc86cb1c7402182f90e22546c127871d00860b1e48b81148493120c3ea8ad282df2bc40928a4700ea2c9a092caf7156a010c00589a702de2bc409287db158a141c163836515d213f465080ab17721ba44778248858f05bc5788ab515ee010c0058125158a0f9c56985070fb61d7c1638ab50d2e2ba427e896b194202ac46a86e91bee242c244412582de04941b2845388a6245c26c898488a7010c08a91af00e212b4a8d86db28aa1d1c656801902122e2a1b2c125058f0b1c0cb9330824b2ad457b816f15e21a5c3af80430016120c569917b0a1a1f544ce81c70386236c46f8c5f17fe37dc6288b6b11e237c47d2841b14f20494163838d0cd229844a68e1b1215049657889a715d20d94293812482df05bc4848f6a82df05bc03a8a6082df2ad456280430fb62bdc3af800b047a1abc0b7911f0c6e2b4c2fd82e108a613f44b588d51bee314463c890b08de1b9438e844322da39dc41392e288a72ad43af8af700861f6c562816f0c6e17ec11e80fe82df2ad4357800b0a0e23c447988d31bee14cc27e8c7908361b940b743099fda0b1e36183091802291c1638ac500861f6c0058a7921b62ee4477875704850c26021800b058e2b142838ab50fb6120c03a941718be23c469f8af70ffe399a163c0750086002c19f8ad30a1a120c55a86c31b42505c62f88f11cce010c00587ff06122bda145c76d0ff103fe35a87411cee126c7bb8e031d4e46f436d828b0dc649cc8e4928d046d020e04182c706863ad2041c083001617f407f434182fe196a07fc341010603fc79786c300161ea43da8b0b053a198c75a841b1946253c469833113123b1c29f845287f70a7433240ff86820cec11e808300161ea407f8eff0ffe1ed432083d91d6a1b9c3468b2b073a253c4a889491cca2d1469d8df71a8e2fd45d484c503ea180c16f831706d20fec5f3833b0eb219ca1fdc7a907f60d441758860872f0ed41b04341810601d477f420b8d7a1ffc93a822d2296082c026812b118e1fac196408381060d044c44083872e0204041804301c9020e02180ff0f6a20140418d1300d5020e07f87b50086201436283970a3636840268083207a0204021807f0bf619745e2848f1d6a04ec770871d1f750e5e02180ff0f6a2014131851b016a17ec940873301321c04130947b0dbe05642468eb5003211fc198898886830cc475a433b851e2b32163c28f14a90936010824c81ff03fc3cf428f8c0e17f403f8043001503fe2fd82c71dfe01fc14786f906761b94373932b0d6a01ac07f851b0a3e1e5219dc6f900fe181c3da8341159a165438f833a86831af47b6433b8df201fc3d386070d161b0c48d8eb4851f0b1c77f85fb0d7203fc147806a858f17ec63482c70102010c00585c90bfa1a2c2fd86f9155213e467083410dce3cbc40786c306750d069178ff28677043ca56428f816a146c94080990e661c04130947b0a3e1b7c51484d5051d0b1e2fd87f50fe20f543a386a2855b33ac6698a5084f346f4698846284ef1164731425d93c2325a0afc5ed1c821794931815f04b9094e5698acb159e16540938cfe83fb0944146825282f705fc23f404b85ee19bc3ba870b046609a4928400b9e9e012c03a804b0d7a002c0bd8c01009a08d402586bd02f630044f2417b80fe2b241a0804b0d7a09dc55d805316223bd478284431381025e5d98c5b0fca39ec834404b8f2e09e40bd800b15ae2b64346864104ee2aec04b823d13262aac21384f90bb2175415687fb00fe1c7c51286eb058e08045a28e351a7620b45c98477183a0754025834503f90ab613c87970f02002c56b82771576109c0bd868d0c82025c2e184f9112629bc04082e726022b246b588e484f309dc3ed809684ef241451e8da10d8a2b6c4848ad91556002c56b827700fe429c13c8ac911662b7a13bc905147a36843628adb00162b5c4848ad90c821a2c5558f43012e170c3fd8adf0dce09dc34a8cd31592248c47f91ae84ef241451e8da10d8a2b6c0058ad71e861fec56f86e7012e17742ed8aab09f21a2c4848ad90b1a170c11e89930e3a1c8c390827705f22b2422682ad0c120b6c1cc882919a2012c1cb42f9922e46ba156c4f9089a18f423584750386012c41682de84ef002c56b86e70c82264c47888f3168a317c6fb865519a2106c1cc91af0a9a2b242818609194905568d781551ac5025e04b8abb04ee3d0c685427794de025c55d82ad0d8a09da156c0971576002c56b8adb055a2b7c45987fb159201fc77f82f9147a242455590a715b10be60058ad706760724542863911da2aac5d990a702ca2b640298080855b29bc04b8abb055a2b6448488e4855b2b6c0058ad70dce29bc04b8abb1606253c4a88bd3168a34ec6fb85271a8e106c5558adb00162b5c34686e70f6a264c66982ad0e3a2b248d781150e22546c12742ad8d1a1904373846509da4b1c0e181c7024b07fc28a41158a32161c8d789e10bed025e0058ad7120a28f408a8aab043a38c46b58ad9012e2b6a08acaab022a2b7c0928adb0ffe01fc1568ad914de43fc4a788d3120a28f40058ad7084e4bd41708dfc855b049456d87ff0d8a241451e800b15ae) (ReplayFast.packedGroup 6 0x844e4404980fe175c3da852d162a1ef461b82810a5a01ac005807f00920704558414580be01fc3da852d162a175c1a48145186e1ef4140819d10b601ac005860103822abc5588a69146e1c7c62c90da838301fc296806b0016180428387b5162a175c128899f15da0c744ba88cf1772234c5d988ef06ce150464681c105b5094669f88f111a63e5c4b6419d80be1ed42968b1500fe175c17080670b1609cc5948ec7155a34bc7cb8ae2828b01fc29689531b7e051417080670b1609cc7638571163a34fa0a2c9531b7e253c469834900fe14b442d806b01d3002c4ba80e90c02436c45f405f8a5a051402f800b00430084035405f8bae01fc0ce895b17a630dc3da852d162a1804283889d0b3612643de82810b3a05a44b08dbf028a192c128802b07fa017c453826f085909460ce895d11a6141c99a419d80fe180428381450f6a175c128819d0a66106c82893f500fd06760a282510a0e175c0ce86e513a1067603f86010f6a14b458a8c8d0fba1f8428385d71cf2354c4a48953099a22546df859d033a0c5c42c82a510aa14d40a1c0af02ce050a152c66d00fe18042838a7f1a7e067a128c07f0c02141c3da852d162a175c46788d3112a253c1288c3684df34fc15242518dca34da11fca7f1b2a2a1a050c5d712ba256c4b088d317a636fc2898d3f0141051626893af0bae01fc165800b047e254c6df8949111a253c469852d04c625dc04082510f6a2c54213826f24323a54299853b0f1e142c1c7836306c2059c153814510b20c5a165c25100fe1ed42968b150bae180473e82cb1b2a2ee446988ef129e2cbc31c42cb98e629fa128c5d712b62f4c11f81a1001508fe3da852d162a1ef4131949883431ed42968b150bae01fc4ad8bd30f7a30dc14089611b7e22744ae88d30a0e18042cd859d093205a40d08d9504270e7453441a1955a265c69f81a083fb18e40e48008815b09cc072402184c6008405641d18a5a24ec00541738a0e2ee45e9889d241a14cc3de841d02e608040fc834b1936132a06ac7b525b501263d485cf03a21d44506852d0a0e165c3da860101aa29045578a5b09f234fc02488f111de38d40ba847481ab18042e787a90a0e1c7c7cb87dd146e29444ae895b12be234c69d8bd3113a37dc2998535042602a416580d5047d07464cd8ea1130d049653a8a3114d229ac53885c50c45037651b8a39147e3d042e28f948137060c0e8409781e615a201ac8db18be2ee44ae8ce90a6a1084267403181f6323418b400f812e3dac0078d13006a2bc2007cab500620494128800b001e026c5744035806a094455a8031158a003c57481250fb62d6c68b841f15a500d60188ac504a2002c2838097001e25ac55a8a47009a29e47f680dd0a6e23545b1823503fa0c0c01a42d3958a1f6c6ca4251824a00c404b8f6b041b01ac10e8d131009027622192aa812f00c404e82630102025c09280e4813b083412881250b164cb40188ad3001e2ba455a8ac500161f6c04e8d1708862bc48fd809a84a3025c4f4409b84a22bda04bd3fb041a2ad40188ac5001e2ba4092858b15a64cb404b8af100d61eda04bc20d024a162c9968031279e2b4c08e8a8f001e2b144b58ab515d22bfc4d386bd01362bdc3af86a11f3a2b7c131808128120bfc1aa809701fa23ec46788ed072614dc7958171108e14bc070409b8d7a00c40928aff162a31dc221809a841b0834997914b14c1094656287db0e260b4a106ca8f024a00c4035800b001e2b144b58c2315fd07f60928031162a2b140078ae915e201ac320800b0a0e42d2018c3c5024a2bfc01890dd1876479a018c309148e04940188ad30b0e112a018c00f061201340188a47069e298436281fd04220f0a0fec559007607f4106825087870f0c578800f15d22ad4348812515fe181c2ac864109ae30ac5b5850d12be2b7c60b8c3b27ed112e5e68b268787112c1e18a6088970c2400784b3078b2a3c18490b2806300c41e18a610d7a0f1217fca8f0d7a049457f808105fe502446b869d12ba110c4458c071f9d0f1609292da87870c246cc403195e2003c09280310b0e0f043658d7a8783161c5e643099ed604945b042f99f562c4c2fd84430c621f720bcc1bb014501f661e84ae801f4e140078ad3024a05e457f8b5d151e1e7c6d08805158a01f4014866701ca1cd420d8aa30466098c760800b0fb610346748f77119e1c745d98fd680fb049458a800f279e2b145698ab5265a2bfc578806b1fc6318c31a800b0fb6236c62f83bd07860f0403e889d11e20c5c2ce88592032337a014cebf183647842b6802901dd0bbe47888ed18be2ecc7498e991fad00c60188af682f3003c09286bf0d6a05e457b400f801e1afc6008a47164e003c35f8125083e291c1778bd1158a01ac00587db16b6141c6968a7885df003c20f84db27f5003e55a8af7001e0bbc35a8b4085df049458a8aff15e201ac3ed8b5b1f2d0b4e3ed8b5b1a7d003e28c858715ee2ad40928aff100a1e745d086c3078a2984314890b1546247c5d985e7043200840078660858f0adc225424387a23b72092c1250ffe090c3cf42498e6e0b4c3b684b484872ad402181250ffe1b1435f86b914c22ba4578834f148e3d0c3e8416f8ffe2f5a092c16f156a04943af804300160bbc1218ad30a1a0922121c043024a0c2412182ef02de19b457b8ab515d2)) (q (ReplayFast.packedGroup 6 0x4b12070c03100421d04018802102ea1a3c6098021251a00c42eb87ff041603844a98dbf009200843ff806700620b8404185d71a7e4fb20bac7f9004101260188021009205d40c9d283195905d60108031009205ce0ba81730ff105d63a5874d25221a3c00c8e530cfe376c0d588010b0905ce34781458ade117c6ed88310b09047e3a087951cee15bc6ed40e18086002c3d480ff224501262eb802101c2010c024800a81c3175c296808312a636fc0188021023e038435c85911b3d047e2eb89531b7e020c4a386370c72253c27c811f146d049661785328093010c8b28cb907120bdc1e88e23183100c602481250a5a16440184125824a084c024812515522abc08e808306260084021800b0f52141c2eb852d0f6a45946bf894f1292234c62f8d77112a14cc18583b72026166c24b8195020207dc42741258092020c01080430016175c2968193024a0584089912511b62f4c0a241618bae32ac69f41258092020c010804300161ea428385d7071205843ff80671a7e049447741618326012404180210086002c3d485070bae14b43da816100ce34fc47888ef11a6317c69d8d7717a6211488d8c9f02ea399c1409069141a05cc7658acc82c300bc0b041938042010c00585d71b2a234c4a7812700ce00bc040838f028b010c8b1800a822745dc03340898f52141c2eb9165129e25244a988d3112a36fc299859b09e2056c69f83fd1e9900c601880490112008404180430016141c2eb814511de044a0b0c38f010105161c4804300161ea4092c89d0b3a04ec60c94988227020c2eb80e11a7e084a018c0890f6a008402480830086002c3d485d70a5a45944a789531b7e038469f80311aee35fc0688d09037e4bfc51b4105a0d22fa45d28e7e8063175c024808301120084021800b22ca254c6df803101c3342418e40318042010c0058049010603843d485070bae45944a488950b36254c6df894f11a614cc278815b07fa00c445c884681c30084021800b0f52012404185070bae02243da9165129222542ce859b12a636fc4a78c5f11a60f6469f80e91fc2218404082e307a20382074c59920d22fa473f900508122e92070c32901e61ea428385d722ca35fc4a7894912a62d144698c5f1a7622546df88450a662d449b380110b361674278815b07fa16645668acb1906064c293839e8113038401040498042022402480e18ffe1e8206ac7a91cf21ef4651846d262d012601080d50092010c00585070bae14b4092877f1852023a044c0d500920084021800b0a0e175c3da80e90ffe022408280210086002c296812501c23dec3739378811314b417b80891952234c3bf4105804203a43ff80d50092010c00587a90a0e175c296810507a2448c4a7895311a636fc3bf8dae820b00841948327022615d41149297003103a66b0802081c30084021800b0f52141c2eb852d0efe234c4a78c9e81ab00842c5810b0a5a35ac1f2862b1bb62c4c1388faa8093065c02440a1853a4f841fd404980920084021800b0a0e175c3da822f0a521b0c65488d30a660a74617405f88723522024d177004100d62b682e110b500c6283894f1292254c46988951b7e14d42ce8d091e3e02bc07040218bae01fc050800b0c023b4c283802100be1ed42968b15006200d487f839d129212745d98895191a03ec2cd859d099a0ad442e8143127500d62eb86011da602043a8897b006a256c4b08dbf03f900d617b87e10fba0ed438e8edd0df641443ca8b1901922faa018c03500fe028400587b50a5a2c542eb804912f629c453980d524224bf4a1c81ff00fe18043da852d162a03a40d08729006103564a788d31b2a29a2024c5d700fe028400586011da61ed42968b15009100d62eb807f0142002c3008ed30f6a14b458a80d503421f8407d83b500920354336805f0bae01fc050800b0c023b4c04082f70a0e00843a88a71006a34240cf88ec806b18042838a311ec20ca453680f3006a3fba074c07f0c021ed42968b1503421f7206ac0210d72017c2eb807f0142002c3008ed301020bdc28387b50a5a2c5475f80d50e3a15ea06ac0210d72017c296867921ae08cc7c0840d1d81028602f852d0f6a098c040820d01c9012630085070bae43fc1ce894f129212744698bb3112a323407d859b0b3a133418b88591176050c29c83fd1aa9008602f87b50a5a2c542eb802101060284035800b129603a4024810512b603545e9889d05ee1ef42ce8389226504160108083014214b403f87b5162a175c3ee8ff9194614b4035894f12a6234c6df89751a7e1c7c55740498a5a01ac005804900fd03a62eb807f0f6a14b458a8021010602841da925500d62574469897512b62f4c59489611b7e34fc554800114d103562968021014201ac4a587b5162a175c04080e50d8647ba050c0d500fe1ad401080830a5a017c3da85d701d22334131800b0142252c3368313162a0f6408288a90fba32344a7894912a62f6462f8dbf0c2e34fc2a7845481d31ed418c40498f6a16542eb87b50ae202844718d170f05008602f85d70a5a0514010894f12a6234c6df804905c22604074807e809300844a48bb3129e234c03f87b50a5a2c54035800b12ea141c30080491b0a25b2024c7b511cd00860a287b50042239c0244021828a017c2eb8349004205840ce8d49139202020cec7b50461008629682630102) (ReplayFast.packedGroup 6 0x1fc57e420b8df61b7436d84d525ed07f69c686da83c7066c3e281e283ef1f4c0f1c9410db9049639887fd024a1fca0ecc80d251a099c656415f8bde057a0e8c4e7288e18b20e0c7410f2a23f40f78ddf07b506ae27787210eb506860a6851d044e1a24a738460833f0bdc4ee8341070d0676a0a8a4282c30b040dd84e70031054e133826102a60064240848b0475002e005816115b905d617b82bb057e11fc1bf8341065d05861a38a6e824f0bf492c40c78dc21b74a2384e119f502b64fc87f90dba0ddc28c86dd0db62cfc0f783b1086a031c2c2405b90e62994056816100b6163470f86c30d8a452c5438a8b14fe2a240938a8f0ff622cc54890a7150505866d0805a815b3d0c02dca8100122a3c0168a8b02ea2a1c02d87a10b1629fc4c48a831a422a2410e8a8100122a3c0168a8b09f22a0c7ce800b02c2299202dca8100122a3c3fd8a9102ea00b45458a7f09f2016c542825f118618dc61c823e80b72a040048a7f151e1fec0ba8a87005a2a2c1318a7d015a2a443d78a8109f225fc4c48a8300b643a46e48baf12be25842ea85d91bee36fc0cac47d07d105d65408009151e29fc0ba87fb1522065435a8c0115062a7c0048a8f005a2a2c542825f05de447a0caca9115020024547802d15162a240358a8504be230c3fb4175950200245478e67096d058602182631522088453e41278c9629fc0048a810f6a1d440b08a89143a010c54285c9024e253c4a98c5f1b7e26746e78a8308a628ca0b0ca7f0ea21ed40b0800b008620140ba8a33069e0874526417580122a044848d9682c313e4373800915021ed42e4812712a2254c6fb8dbf0c4a373c88f8a4d201601d45e6415b9c820a242f78731246104961ea83d300321cf437e8b7309be1b7c1b687ce822713e45d7410d81c2010c56c8abf021a171419d88e2821b2afc0048af1020b1fec6b540e18086038455f800915e203a63fd85e081c303a452086ab00862b6457885c901c103a64b394bc81c32bc457680e11b9e2aba070c04315b21ea44778bd3194629ca068c437086a146402182050f2a09e414240af84d239c41b78b3481432c3c10c408f80123d42024c7a51ea100ce41781e2806301e436d804504a90086738826900360e12006c7ff18ce043439f4009809200842968009001a00c435f830f014100c6019803114ca0034004808f0b163b1c408408f8066003402480310042010c00585070bae0a746d7903111e21b0c469812480670cc4018800d001233b42c58336801b00c4024800d1a360084021800b0062003401994790f52141c2eb8641011e253c0938a8b0a862ac2047c50711a6218c172823e8067008400485d70086002c2838032811337d466e8cad0af100ce3ff804300161ea463487310bf632b44c180cb0fe60ae4a4c86e50dc61f0423c90b8801b002402480310042010c00587a90a0e175c5328a7312f64bc4538800d14ea0c3c6b28032801b1ea428385d7024e1b9c34689bd129e254471988dd03b234ec6fb890105e21084214800d06a21b3446083170c0611ec6a94009809200c4010804300161ea428385d70f6a020c04480090ea202bc0478a6514e625ec9788a71024e1b9c72a868d129e25444a48d5318be0b44480831b0992187c16f408f8f52141c2eb808f129e25244a988d318be22546df88450a6a46245a880110b36167469f863920ea03440ca88631fc2050c174861481a341a45a88409020902be5418a6d04a6166438a4009815e022408e803100920084021800b0f52141c2eb80d10012012404180210086002c3d485070bae328c1ce81d1104a253c4a489531afe234c62f88951b7e070c8c4859b0b3a39fc70a815b099203a427d8fe1118a215c0a140d1950629b42cc8bfa811302bc018802101122a0c06880670ffe399ca8940d1811229b404180210086002c1ce81611551022632580af01060084021800b01a20224089802081130e7404440d1815e047402480210086002c004ca7312f629a44ce83e70012236a058c2bd159502be01888728093008403a803113da012401080af02de019a057c751009200c401080430016175c05886b50d7a39dc05785fb129e254c4698dbf047e34fc40f40b180420124018804300ea1d0473b86810d060f2c0588719195a3c5401b40b185161a1a024c02100ea02c401080490fda1fac018852d0086126c340868325c62da43ca852b03d6117c6f240b1804201243ff80310086002c2eb86b50d7a02bc4a788d3047e0ce49998d9514b102be2eb80d4813f0ab43738aad12162962024c0210a8e087401080490d72367c2c582488093019c0dd85fb00620084021800b0f52141c2eb852d0f6a01241ab83d3182a00648ef84df115202c404f80210086002c3d485070bae14b464f8d53129e25244a9840311a622546df85350a66167478f80af092e1302024c1bb26a2338c3104031804200c4070804907a21fb40524049804200c402480e102ea231c018804905c214b4010819d01c205d4041804300161ea428385d7009e067c17b8aa509c6137c3408d590f36327c4a7895311a636fc29a863901a206fc09c419f809200c4070802105c2020c021800b0f52175c65c804f0a5a1db4283894f1292254c46988951b7e14d42cd863901a211e40df8139018a391c776419d80423404018417585c21fa4736879f0cf6))) (q (q (ReplayFast.packedGroup 6 0x39c41348b8e808b001c1e88227008a014e7388db702fe24cc0574045811e0042010c9090965001e17b80110eea0084007802d0022007c003804504d216cc0298c30808b1ad437640078166004417b8021001e002c03f87ad018e22cc77f8627064e00ec7c785b11b42256c345889d207a09a400385031af20112063c0b300220bdc010800f02be049c48885ad041d02ce010800f005a002c03f87ad00220bdc11981eb044a1e542819077016603247c780c712b6257c3728b47113a37dc73881a5064a04ec2d184790dc61c74a5e856928ba09fa064c00f005a1a4c13f8ae30d322962059c021001e08cc016801105ee08143ba8269018d008601087b5001601fc3d680110166032458e88050b923d0c68681c90c7223bc5e98ca316ad03263da8011145a02cc00882f71b4e1ed403f800b0f5a1b9437f8e7912922ecc0648d070229032600882f700fe020c7c78774816700843da84a90021008600882f700421ad42038794811f05346a4402180220bdc01086b90f7e2e8a03bc5191a91014e03b874e80431ed400882f70cde1e544be814d12660082017c00f001251ca011c44310490046011800f001200440478a6a8047098c294802f0046014c016801104c6002c17b80b3076a0f4403f8eff016e542c65f40b39e92004413182f704720254133819f065101de1e6817480a714ac81e4023804614a417b879500a601dc059807e80ef1d0403b40b384c614ac016801100161f5c31382f701660ca205bcacf15962ae40f988e11551014e131852905ee1e542958023005e00b4008800b076a0f3c1e88e9d00fe3bfc3a1882f18fa1a0436d86e3088610543d1879f0dca2cc45a387c506f6030c2c8818f00ce06fc04681f314aa2aa416784f91249008e1318529005a004400582f700a61e54295804f016e224c07680cd079e0f341e8801900fe189c3a180b3019217cc0c38022819b224c17b8327019a19ec06440ed8a52014c17b8795016e4dea066cea50be503269318b4716ee1b6a05bc011009e098c295894b005a002c17b87fb0f3601fc77f86270f5a02cc19583290cf619f41da83cf01462fdc7e393ff220a073c009895b113a02dc5988e9f00e502de03783a90a0213a423c84170b3603342e1818e81670bdc0648415082e02cc08392ab25520c9436d8aa50e124e3a059c0f30f5a4ffc05b9167002e06dc38e8381168e1b6a02fc9751581014e016802f00221b2a022cde7168e0e12017c5290022098c17b8e7316021e5438186b51c6e0cac0648417082203c2008c927002200b41cd889301661e6c01784011802013402992530fa601b4022923480a70e9c8cc9234805f00443da839b00a6089c1318eff112602cc3cd802f00fe00b449382f70b2203b4194805f071a354433140ed8f6a0bdc0959299044a0c945c682dd246a0e3449840b380220e6c0298227005e098c03f802d05ee3b1c3d1868b0a523bfc02f80f3005a002c2e288e301660ed4193821101ea17fc0768ace81eb17143d68f970e3e005c55440b38b8a1eb492a8cbf1081017e00587ad06560ca410883b524aa25744698c5f224a17144ba885111c500be0298abf002229ac0168ac10736098c00582f700fe1eb47ad871f11261f744ae8d3b005e3b1c3d18abd0d162a9c2b492c71572042c9a3402f9eb600b45608abf0e3e002c3d687dd12c236fc3cd802f180212846588a38805f3d6c0168ac1157e1c7c00587ad0fba257462f80b28023003c004801104c61f6c005802f00fe3d6c02f8a6a8167252ca30405f8f520e746518d7f12922ecc1f687e08023003c004805f157a2b04373826300161ea43ed87b9129e317c69d8011100a087414c4011801e002402f8abd07a23b0c55f86410d1a0bdc1e8832901e63b0c55f8c570422249c131800b0ce21c749468cad00222ae202fc00f0012098c00587a905ee1e5c05987db0f7a253c62f80f5041a0f4402f832919e62ae207ac00f0012098c7ad87d71cce003c05986c304c61f6c402849d00521c7482b829d03f902ce004839d14d5025e4cb868d1751012e2a684230aa9001e2e180970dca1f4c1c484a506261e5c118820d0f5a00b42cb804b047e3bfc05980070e3e1c943938ff915c62abc56683430b961bac286819514b6281422280fb01ea2572003c4a50f5a1f744ae8d3b0b96001c556898714d22aa455784f30c8214347b4886308560bac19a40078f5a1f744ae895f1bee317c189852d09f21d840038ae314e62b3421f82c90a1a372483580f4800f1f744af8df709f21d8413d895d1a7622140e68a6d131e2b2c48582c903f209d4291886d109a087c00382e903ea0d14071c0e30621025e18982310f2e08343d6802d0b86165c025823f01663bfc04b8aa91b3a2b3204bc2f70f5a143411d80970e3e1c943938ff913362b8c55783430b96171c2228a5b01ea23c4491847081eb266c17b8c5f0856159407980f51ff629046d0858d048e04da04bc7ad0fba257c6fb875b09f22ab45578097002d08ee3d68eab032b1c7c392899b15c62abc2e585c709f23a4c46f8c5f1bee23c40ca40b38f2e08343d6802d0b2e2b945848a7515620c742ff8aed1c5a08ec56780b3080a14346f0834f11b60aac15087550eb108fe17b8da70a3246bc04c83908477110c9919279159d012e029804a8463170c113c7fb1125084e0408aa0841b) (ReplayFast.packedGroup 6 0x2ca2a806d000a1c74003805b13c21544050841b0b8639040c3800f01061ea401b807900fe189c0de8733002a1d0c3ee8595010a15c203cc00f00161c7417d89850e620a7c3ce868b07b202fc03c894e806f003c005800500261c74003811b0232024c01b82fb0e620f6405f894f00f21a2c6d040bf8f523c7473c4079968a03544a889531bee36fc03790bd0dce351c621406f9596447c55640378f421e8c09c8769009e1af4a6940058026001c28c8079000a086428c858713c201bc21a840f081a25a4a2a85810afa0ccc158810909ce18b2002c5190432146404c8079000a01cc057803700261c740038da7086212148d7877304ee2d34a2a912d116a3904221845d0032002c00781090f522e2c2fd8db300fe07443ee841f12ba0d6c69d88bd184a528201bc0bf1b4e1214a7c400580f2146404c858700220984002854d1ac600dc066c103081e4f5a002c0110a32161c03c8005074e098403880cd1d6e040c59d85f6819b004428c858700f200141b98da727d10016130837f0706040c9eb8b3b0826001203cc5190132161c0098011000e016c04d86d50da646543ba8219070600c40398b31192e3edc03c80cd0ee6154c22e902708a6102a066c5870a3210342be85a90e2101e62c385190a9a10342be8db3269900c603687e30be9004e00880071dba0534009826104ce006c00580cd020600c42c380790dca026c03989e1086a10342c0857d12d206e407587171c82106c0078917083e39e46a594a1129e22f41ad864126bd026e25d84b880f31b6c58c848513c201ca018c013019a0df408180111dba006c1338261029a001c01886db16322d34242848b00f201cc00a89e10b1a078404d8627037a061c0c185548137013400387f30ffe01d63cd82dd04aa27b2018c013019a0df408180111dba006c133814d000e03fc00a8031081a01d43e181e31662189c2aa8115030607840de4075819a040c018840d0026099c07f801506fa004476e801b04c2053400381270aaa15342c6846703c222d404d81bd00de189c0b787f300ea035c38d4127819a040c018840d0026099c07f801506fa004476e801b04c2053400384bb01da01cc2c6818708ce07840de862702de1fcc03a951b01af1e6c06b40318026099c07f80150dae1b94066837d06e2040c0088edd003609840a680071c9a106421880730062003c48b81270b8615140c38083026207843d081bd0ffe189a098c05b01a6013c09881b90ff234cc03f4127824e072c32f41278016078409387a10aa21ffc0c186270379049e2a48083031e06fc73c8953019336fc6024031819a040c00986d71c9a098420c843100e6106c13380ff002a1b941be80111dba006c005814d000e016c3da802d0f86066c0f183e100fe189c3d6811503c201340de81830aa21e6c01888f50d9222f4064870712ba2d1462f86551a8e1e2c67a41158b1a2a7207fc0ff0dca0334081801304c2004476e814d000e016c08a840d09c615543fc85c31c8201fc00780831a65045600986d7019a040c0088edd0036393420c8431022a1ed448b81270ffe1fca093c07f00161b9431384e91cf213ac4a98dbf0d4d0456007802d0f862e2207fc0130dae03341be810300223b7400d800b04ce098400380ff005a1f0c0f1870316621c2416e83e10c4e01fc03c80eb271e1eb402d844308b601343b5870712ba092c62f8e932a2503fe00986d70dca033408180111dba006c0a6800700b6003c07f89cd1dbe1dcc3fc845b00fe0a7429e8a2f16ad03fe00786e50016016c08a80ff2775045620c85490f421ffc3b8862709d103fe22184e30ff201fc10d8e9281db0b342a640cd80223b743ba401b84ce098405a9281247e006426f90fb0c9a0df48fb401380223b74009801b1672040a00dcda702b20e1a009c0111dba004c00d80379b4e02fc1c3401b8036004c0088edd029a040c371840f0a9a163445a90271269006e00887e3006e1b7459885f68027006c0098037897612b436f40138022006c3f180128037004476e814d0aaa293c7ab401380223b740a68073043248c44da89cd0bee1552008c01100260de43ba401380220dec04c851b06f2369c00d806f148606cc003808f095e00dc61e8c69008a03b2008c3b5000e016c008800b0026026413481a50a32033459a8e8521ca379c38e935706de01fc01687ad1dfe10bc3a787e712be37dc07f833114d2242c52540ff8132146400f8e2e819b004c0d28b470dca0e2404c851904d2007c00883b5126603349ab8747006e31a4076c97d053a177c07f40cd801e020c635807e8027004400385251b4e0ddc00983df011e1b8c209848b24f2031c31640138a4a369c1bb836b029a004400583b5000e016c009819b008a3bfc03f87ad0fc2256c44e80cd01da170c3e286e108f2166c07ac3310c2503b600392530cbe21ca066c1ad18de16340e740138a4a369c1bb80110016001c00787a900261b8c370871d011e1b941ea807f029e4a544ad4013801e14946d38011076a001c02d840f0916031c03f80cd135a170c23c800b0f520cc453686130c1e3a6c00940cd800e163443940c787aa0f4c00a40af8b0e2f22047c98522a1004628d80b50086001c8a882230a3648fca3d8218800f004461d8006808b1fec0cd40078022023c022800707a2004417b815f015d02ce0c683b2815f)) (q (ReplayFast.packedGroup 6 0xde2ac94bd001a016c008801d166500be008822f032e340c1f2401d809e00bc0ed8bcf0ff60074525834f146100be1f28015005d00c60028d72803b0014040800f0b0e02f40088a0d05b224840688365013d00563fd8d6080270024529833900b60f947584011805a003c0048f45000a02045e787ff01c90036189800d06720c4c0088a5500860014009829d0d860fec33190f12192137c0c54013862600445678aa90d2e263c00280810086002c3d88599159642c47a187fb001e2c2c12986e711ba254496c8015084a37dc09f813d0e420e6466840118b0e0034009801d02aa0cfc008854b01790076459896708a50056642800e8027001428c858700260a7406889f90aa619a40f4892f0181004e00686cb17a100360028c690ffe1cc40068be504161fcc28c8587195a0ae41598f5704ba085a008c5870a3202bc2a9843b081a25a2003c2671bde347464540058022003c0048005000e210c02d4011800a0044009807f002a00b4018800700b60cc428740138ff6260c0098db30fe9005600282630016001c2e295348023001413180070022002c02d85c51085004600a800504c6252c008802d0016001c018839b11261fec03f87ad006e036438e801d0db500de131800700b625744b088d31b7e017c19888be803b1eb402d8479003a166a018c0070037016c04984bc802b001413185fb1dfe33bc3fd80130fe90046003805b000a0044449839b1021004e3a380c6802300443818005002a040c0188013012a006a018c01502060b8c00282630ff6001c381802d0da600f401b845d006100f6003800504c600b43fd801502061b4c38e800b00fe1eb43818eff01b2257462f803108863a4c05b40318882106200ac7fb168e001c00a86d512f1005600887951bb61fec381802d000a098c0038013012a00c2009c7c516621c0c5a38011000a004c13380150292006c08182190702030c097401b8ff600b413180070062376c3ca82e3006e117400d4037801601fc300800b0f5a016c383895d1086002c3d6850710c60cc4978403180fe002c02d8eff006e00c41728f3114d629b453986b114e900de02d801b088602dc1df808c8063002c03f87ad00b6075c4394013800a098c00587fb00fe1eb4003805b0f8a2cc45a38011005a12bc39d86e308f2105c209879500260e0c09d939312963bfc2d1801d913a256c632401385c6098c005807f0f5a001c02d8379002602440d68177031e00740eb801ba27a1a02009c2e3001601fc3d6805b01461a2400981d7039e00740c740138afa16142c58c90802300141318007003e09a40088b47166239c40d281810292224c3fd808f00f90046002826304d2002c01e87cd0ff601fc300800504c6002c134803d0f9a1fec03f87ad237611e404c8de71d0a14ac281802d1f1e25744ad88d3113a017c2d1813b1b6e43943a780db1cae018a002c0070022004c38e80050036140c28d800b029a39c46db817f027600c40228b3100fe41dc8dd87ad029e11e4822895a8063004400d814d0a36014a00dc219006e00446d3837d00621b84207801b0fc63eca00dc0371b4e0df401886e1081e121423c8099003604ec025800b000a004c38e85c30bee011403f8eff0f5a167c8d987dc8063004401b8da706fa00c43f18b3109761b9400280130e3a003c2e180830bee362c1af4031806e00c42aa854d02fa108a018c6e51b4e02642188435081a0a540188b31192e01cc14880750f4200dc09d8005000e016c0078083100a010c00587a91cf2252444a85c901ea167203ac00f006e026400280130e3a0044003858d010601d403c80b51cda2d9203cc00f001605740da8e790fea252403f8bb30b6d01d6026800f00b61e6c12a8805206231f447a804300164d743d48f6d1cc239e49f68a5b01ce253a018c0130da61b9401b837d000a1c74008800700b642740188149001616344c2873300fe3bfc3d687dd12ba257c62f8df70162313c335842e806f004c0088219006e1b541c1829700c22d1c03a8431086a1c6c3b387650f3d01d62aa854d0312108a01bc0110432369c04c8037010a02842a9855500f2163403a407980f2066a050c431019a01ca03ac01b0016003c3d480050106001c0f08da700261c7400885c30a8a17dc3888b4d090a51543b984e508ce1d0403f8075037e36443ee40858132004400982190036002c01b8da705c60fe4002871d000e016c45a858d010a003c04180a10f5202fc13086d900e6124c21887730a9a2d3422185c301921cc43a08067066229c4539868d08790326221871d00fe016c286800f0f521e5c2db895d12b6362c24e8c5f10c6227414093170ad6167432283eb01fa05a42c740bf87061b845c7840f0a99006e00d8b3a81430014536800701270cc402d408583362a7403cc7c91c8209841c14037800e00dc075887280eb003c041800b0f521c7402d807f0c4e06f439980150e861f7407c8595022e15c201bc0110026086401b840f0db21f8c2aa403780da004400982191b4e001400386e128aa0dc401b858d009a01e417d89850e621d1c2338e4d083224f42a2818f035e01d43fa4079800a001c0088013043200dc2c681e101321b8400d800b1b4e0dc4a2a871d00fe189c77f80790fa6063c00781bf0b6e03244b040798a8a061c3b981bd09ca005201bc0990022004c10c86e10036) (ReplayFast.packedGroup 6 0x140408aa70b0e005400787ab293200840128bcd14d22ac44c38aad0086002c17380271656190473289bd0dce17241628907124225240fa81fb0d9a0da4446834d1691009600a866d00420014007801126920004008801d156100860008587000a0204763803701c9005600088b3009e0054000c011000a0204010802505ce00a4035894b005a019c0008ab91e422a9c55f8005010201ac00587b10f2e113463f8cf10fb637542e980e904190006010802900d6002c2e28011005a019c002808100020cec086807f18862eba000c009001e0084014806b00161714008802d00ce001404087b112960094173800115523e5456580311cce1fec03f8eff1f2d00c600280810012003c07480e4800300240078021005201ac00585c5002200b4033800501021ec44a5802505ce1e5c14783e7232e000410687fb0f3e00c434589870dca1784556864109a6217c4778b6312023bec73f852706b900061f385c50f6205943588000805b0084117802d0b223b1a016c02519920094010828f268e00840128029000a0204035800b0f62252c17385c51a5a02c2014c021005a00a42c8914b28e500a6010802d15720a3c00884a1004a001401d8029014900ee010802d15720a3c553898b00222b042508025000a020403f822100f20594463895d12be258438e86c71c6a37dc6df8235157a05c423e80470d42394481783e8805b008400880050012003c016803b00fe013c35e822d2296231c363823502563b5c196844309ca11841da884b16aa002c77f808d016d00ee004804b001d00b601085912296002400780050f1a013a012c021000a29ac004800f004a1fec052802114d60094021800b14da004453a8a7307ce29a2012ceb514da00845358005010201fc3d783bd02ca03944e0895d0886317c76b8d8f14e500860088021004a00b401d8a6d14ea3ad4534869709f200f403f8ff9039a0fba01ec01114ea13e45368eb50086002c309809f0faa003c0e487fb034d00ee00889a1000a0204173802d00420094008803b1e8636844b3868b007a01fc40284f500163c040b2895d12be2d1462f8d3b1bee025c024899d291a15fc55640498e3e2aa42cc8acb1f760fdc728813f027a0fa201ec0210076368434589671e8600b418980050102010c00587fb0f62003c04185c9004e368c4778921129e01bc5a2864104b22ea437388dd155233440d5842509f2023c31d403b800a02040168021007a010c005803b1cce012466483150a1a1ec427c899d0faa21942da86411bb9012601080250bf6043a01ec02d004200940088005010201fc05f87af007a002c2f2851b049a0c5405d80a0807b0014040807f0f5e004430080a1062900ee00280810086002c3fd800f010617240138c10805b0084012801115da00b4539402592120134012402d804200b40268c0d004b004435e8024805b004400280811e8624244b3899b06762b345578ae309f200a403f8805077a05945d784f512be25840058df71b7e02342e385cb08fa11241f44029800a0204021800b0ff641cc0074021804208bc6d08f43009e010c00587fb297a003c041801100ce3db42e4800501022f844a4889512a237dc4a787b10d16143463f896f0b3a261c09f814114d20b9c43186470c920d2c1a8851508e6480c1004021809e001404080430016004401086b500523d0c03387fb001e17244e48f6d12a636fc88f93ec805300a43c9814d0f7e00ea014c0210d6a010c00283010e82070405287050ff61e6c84980ec8043101c021800506021d040e0868100661c12008c0110d7200843ff87c68043001404080e500fe00b40078009000a02043d5802114d6009c1de895b14220d140b28c170bf60cc4804402180221ae401e8021005238c201ec011121201fc016800f115a014a008c02d0092004401e80d3017d014e00280810106378c02989fc817f01fc002800f293202043d58bcd0b0e020c05f897b14e628c45348a6d098e0ef40e48c63089a256c4b081470f1e144434e8bd3111e36fc07b89f502520d8c7d18566817f001402f8080807b013c008c0490ffe00442c3858d1c6200f2008c7ff0092367c36280111e8600f2024c02d001e002400280810f2e29ac03587db00162dc41069347000a0204016800f004e236c03580090092162c4a58f2128c101263ff802d001e002402440bd80c601f205ac043001502c606e8a40815f003c00492b481471e846b0859080fb01ac0058005010201fc05186010f62171451c8ac1077a07245f6807c814701ac005807f0c02001404087b10146052c4ae896111a636fc496851281472b0485b8bae81431c7c0a5895d12c207346df86f0813f172463f814703920c7204cc29f1309023e0e3864e810b174c2e28d3f11c61904556407d8c7a18e42e290b680f3019c03f80050102003c402800923be208c55e4075832605ca031c8b30781017e0b28053804e256a027c00505d9012e002878c808b03a4007403d8ca64ffc00280810086002c3d885fd007a0114226804b063a28c40168825001d012e021800b0392051c007802d297d01162fe800501021ec45588a69146e00b41c581c9253e003a01ec043001617f400280810f6200f4007838f0b9231fc1548a36807b1d44506804300161fec9f687510bfa14344ce84f918fe237c3ea85c31bee07243e686e51db5)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec57482d31569013e2c480eb141101263ca8ddb0c563c2a022c00100764ecc021800b00061b9473c894f17f200241a98a41199a28fa01fcccd1481008e64b86e500061cc4021800b004600fc5b3808900921dbc02280070095011601f8731192e0124011803b28a100fe01186e50076000c021800b008a00fc026d4510097013419e8a87199a2a2201fc04500461b9401d80030e62010c00582f7251a0f446d583010bf61dbc025803f00a639e44a78c5f17f20ca40798f0d009d014e01d917b15e100fe0298ae915a62bc401f899880a7013473c894f18be3a44027cacb199a40ca026d2951271012e1e882f71c8e0ca2022c731119201140258e3f248e1fe40dc8beb0025012e39888c9008a1a0401184e3251a2c1a022c7310d761dbc6d587f11a221fcc0dd84df1706352a011c00106ae325c0b186e50076000c00887310086002c57d8ae71cf23be44a7894912a6317c44a8dbf008a008c321804b15a218bc023859d156640147d184c0809700040018ae70e62325c0218045004619045778b6701121dbc003c007183e0062022c0010086002c2868ad10092004a011c00100762bec02186e51df2325c00887311c66008c0228049a51a07640bd8cac8047000401d8afb0dca00440218ef91c66002c73c89531b7e252444a894f18be0d5c64b81630e622b4431780470b3a02e40248dab0ede008c57786370ac2125422784c08047000453b862f15a22bec00880430016008c3404049800200ec57d86e50022010c77c8e33008b2a341728a7680771bf466b87fd188e0494398818d07560a24918403780222bc454784b115d1000e0018049006e0f445834037800600dc39886fb1d0a1b6c0a9803b20ae19a436081a880771cc437d86db0086432426f929680071cc437d86db006e13540ee868b0e621bec36d8003008a13540248479006e4bdc3fe803b0022010c0058799127224dc5e9889d18b6012c2cd850d18ea2b4a025c04300162c2c28685c9282d00ee021800b09061e6449c8bd30b922f84792400380921cc437d86db08f200dc02180cb0ffa012c26a803b009a025404882b9055e43242bb87f90efa17ec34580030b1203b2001c0110086002c3ed879912722ee45e9889d0006166c2838be11589013639886fb006e1b6c01d8043195a1fe402690c91c31013639887f90df600dc36d803b09ba4d446b3938d1c3100ee5b38e8504ce00646ed8cad0075012e37d873101961ff436d80370086012c3fc8d35009a0f441ea8e8506f60db41bb8019039e376c4fc848b09ba12042c285f1033a48240c7404d8e62012c3fc8d350df61b6c01b81e70cd23d4c056938c80971bec39880cb0ffa012436d80370086002c6568267055e13543be868b0f3224e45e98353148e28d42e48be0809300041f987310df61b6c26a8049007a000455984790086002c568862f0a1a01145778ca50ea6011a024c0370df61cc43fe92f6808f0004021800b15a21434317801115f63be42cd40458cf21acc019403d806a004a01dc48b09ba24742c240378df64fca01ac0010e62010c0058d610ffa004457d8ef9006a1fe49468fad15422b0c1c787bd0a0e253c469853308363864115403580020c8478c4031882219a2017c24518ad00b636e81530db500a649b8c5b282d009695192ee80230004008800b0f52541a010c00110121fca00ed47b0b5d006e68f81bb036e170429880ce8023010c00887a7002b521c106401380020b52008c0012a0d003e13383cd05ad00360cc800980020fca002ce1d0015000600d80150002016c00281a3001a29c4361896714d600245dd800e801b000402d800d14da3ad40088a75002a08f400281a314d213e4350801300fe131c853895d12be25845398e351bee36fc484863d14d647542138fc10dd60a6a009c01114ea005453484f9001a29b4021800b1f3a29ac484803d14e500360028081001a004c072400d8042003400086c30802300405740138042003400e866d00d6004c022402180420094082800110e50086006800100b600840074025800a0204006801d0cda01ac00587b10002016c6b2801100fe01f430080671daa25744b08dbf010a218c1988f0280430024421400d8ab2000402d8011003a19b400680211166515a010c0050102000402d801d0ab219b400680e4803b000400d8a73002a395c439401b8002024a00ac01b0003000400a801d005d00560008349002a14b400e806b0016171400280810f6200240078011080200842c580671f5600942fd807f11c61c7c7cb82f91559008600a8009001e0004200852d003a004405e87fb014500760108000802b000400a801d157e00861708035045d0076000801d00ea007400a801114e6038460680010a3200446d080250d95007600a8001002200746a08da1032e018c365401d800214642c387950cba11740b583230b01005600881350042007400a866d0d2e00b40148a6a805b00041a480250086002c008858711663b1c007824f06ca3212014c01509f200043368349003a00840128043000a020451c80290ff6003c3ed802711de3732014c0010cda0d2400e802101460096085858b16263eac13887a080430074000834900220014040807f00c61ebc5608a6b0e3e0d1451c81970b160be455e401d800a0204072866d0002004400e80371581005633680010022) (ReplayFast.packedGroup 6 0x2a063c5210015030e28d800a817f1ed40088b2a817b1a34638405d8e3e0f1a02bc05700b902ee3d48824816f1aa44b840b38b922dc2058c0ef19f902be360877a815b064c08f404181de0102053c7ad01f5005e3d68016805700ac25f40a58a320682051c5190d3d028617e815e812f3c240354005868e0012021c10b0c56376c02140879ec205e450040338b7a002a002ca69000a29b404b8032800b0d4c5188f0b0026042c3158ddb14d2010c396869b0146084411480050e3a02847b0808705ee03bc5b58a670cea110c052928f077a521a002cf0b0026028c1148a6906a628c40028f6101de029c53d8ef70ff1029e0098f0b06a628c4534810b0c56376c02180a3000a3d8417b8a6704520ef405283b11dc1021e49f8086800b3c2c009821106a628c4085862b1bb6010c396869b076a0c7c0528443010e24fc49b8b6b176619cc978800514f60f4465a400597960012052cf0b002608a4085862b1bb6010c396858525c2207404394870eba002a051c0131e160d4c518810b0c56376c021872d14d2280419682f701de0284051858502ee17ec04389371766131c1eb92ca8147004c17b8f0b06a628c4085862b1bb6010c1d891151dc102861da80131e160d4c518810b0c56376c021872d0d361c740b08585088613940438d570d1e24dc3c28bc3290d010e1168dc5065a03bc22e92b702c21612019cf0b0026156475a8033014229cc02189370d4a43045388a750e72156a021c5591e16004c5d98c5b008615842b2844301e60cb46e282f701de442c263874b25a5010e78580130f0e184c0219487098e2e6c3f040a18ab2021c725893701e62ecc62d832d194a0ed43c38613182e39a204bc5591d6a3c2c0098211045a1cb4534869b089a1e6449f893716d65132019c013068e0d4c5188107258a0cb4019872d068e004c1e78097098d00ce2ac8013068e0d4c51881071e1608b46e292c5065a1e4c17b9487076a06cc0dd84c714d225745fc86a514e2478435b84430066023404fc5c10015025e4ae8bf9010e29a204ac05b0072061402540938f5e1f82000c0010c5d0246000832080a30004028408f80020b0a044c00104d50216000822a810700040e2408180024d1203fc0012a2901f600090f880f700049c440798002029a03ac001201901be0008c9480d7000452f40678002268a031c001100d01860008a8c80b7000457a40538002200a027c00115f5013600088088097000455940498002164a023c00115a101160008ac2807f000453b403d8002291201dc0010d9d00e60008aee806f0004573402980021b4200ec0011609006e000802915f62b0c2eb8003041a004401b85fb0c02002c00d871d0e660b0c44c83b5075e048200dc0010022000c57d8029006e0834300800b0bf600e44a4888d0036000457d8aa1071e000c10683bd0c02002c29085fb002229dc0729389068a04ec52282d50b822f143158d13022232ca00dc52100762d9400e801b07ba02cc5e28103070100ee7428ee504d20bf44da8151070a018493f401b96ca00741ee80b3178a040c00d401d82a200740ac401b97be05b45e2801b003100e60008afb1586175c0088ca314ed00de0008ac30bae000c1068ed3042600dc63287e1151a0ed417b83af0002175c6bf81c91ec2291201bc0011586175c4ad896117a636fc3de83f10c7100a60008afb1586000c106801115a218bc00380098a0a175c3de8d7f129e25240e481c311a6317c5d98bd90a6a15948098c65191a115a003c001075d000e0008043001600ec0038009005200440018afb15a20ebc77c87bd129e317c4ce8ab28007000c0038029007224dc62d80368073333448c40378086002c003800900520d1c536899d14d100d61d081c71afd00a6000872d15dd00260008009006e0b52004c00300760024a8280291272246435282648013004c01a8008806f00dc398928d001e32b201bc0011e35008e0009468800f008c3988043006e3a146f7803916ce32b49518007251a33dc8b640398002008c39880371d0a00b46f782fb08f200ec00880430b4a42ac35d916d046e30641c4803915f63be40238cb70f7900e6398802305f6169435d803b2956008c39880371d0a00b46f782fb00760044021800b0b4a1a2c35d90ab22da08dc60c83890b922f5201bc02305f611e439886dd0076010c01c8469056e07ac03891bd18ee1a2c35d8237007a00dc01f402997a6010c014800a807f00040218afb15423be40238cb717c100f66568ddb22aa1fe201cc001007645645d1868b1e3200de021800b1ed61e6449c8bd3005352645d6402380861c040118029014a1dbc68e8ba308d22dfa014c0230dca00ec0018043001600f4014803724e200dc73c85c9129e2d645fc8353007d00de000801115f62a8477c8a450c5e0e3c15440298002010c005800300761b94011803d006e0c4c008811d0052268c57d8ae715422bbc77c8ad10c5e39e41c786410a1a4a546bf894f1292218c17988db03860bd47488f0d0202113c1ac8852805300a473c894f17f21e644d48ae30d4a2aba014cae915a6120c5788ccd0a1a00a201bc03900962a8c569850d006d00e6000801115f62b9c5778ef915a200e4320850d1c6500f60118c970dca00ec0018045007a010c005804d0022010c005810b0e5a0124077804f13521e6449c8bb917a6)) (q (ReplayFast.packedGroup 6 0x1560fd83e28067141c2e8935480531eb430884c90b3500963a287430032037401980cb0da64992011c5070b99007e5988154801b0014006801f026a1c0c0118025005227e4082801280530014006801f026a016c011802500721c0c02580b5008e00042868ca51bd2237c2e18c51128a37cc20d86630cd2057401d820302990096381803f0e82029436e851901461e540f7892f023603042c4871700aa096c72040238e06008c0128519043210d40978277007613fc0368447128a121493140258072012c02d80b5008e00042868ca511be31446f9841b0cc619a401d802f0025008e7cc8741014a2d9c74285190146009200fc005041a00fc00687031912018c00f821305ce0e2c3d783bd0046048c4ad888f06c2095c37086dd1bce1da40978663086e03ea011c005003e003464480630e060364061806f128a00e471e815d086a00a403d865d004501ee38186c1015e3f9c70580ed21e203dc26a928b01a100a61068213077a1ebc01f838b0e06012c023844d068a305c34e803d12b603cc44780e500f61b04057813b1c1603ac06780ef0025007e0068c8900c61c0c002801f0a323524030833900d61b047f38663040e10dc7208bf2803f0014106801f0c021eb40068c8900c6027401c87030096011c226899d011a317c1da807d12ba0bdc92680291f1e2e3438e926307523b9c10486c11d4d04160778435025e04e401d40a58e821b7417d815b21561adc8b6894d058e265407787be80db1c0c05a8e410bda098403692391bce10d407d40a19abe330200fc0c3003d027600686b30e1a04bc825870f024a498c08187d31c820284095828d050e38443ec81911c8a30f4415406f8d661c34097904b0e1e036406187d30fde0a4c0bf8159138e1cbc07b857308d21a12006c00d0006004c002803700de00e4320800d021a0274109838b05ce02d43d88067003a016c1a1834500d600f409b80470002143444f879110c6217c483892110fa22445b1896f015a149c05283b906ea1c8c6c9807b089e39441ca40a58c82143444f8907014902b63d8813f077502961ae80a50dd213cc0ff82db0a2a114461240a58c821e4443e889f1242241c45186cd0ec604141cc84970b3501be006810d000a0274109838b016a19b40098343015a01ac03c8047000214343a08301014a45b4448844300de317c2b187930d5902963a080ad021a0b9c11680a522da24f485586e2814b02b405a87b10e820c048b6806f0f26053405281f11cee02c612b8396815b1464051c0ad0326044407787f908ba4a442c2409d801a05a43c9814d00260f441218db7130a06c41944049821a004c1a1807918ad00a63ee871d03ed007e06c819b00c61bf43e9810124c50036006801f002a146483b80c30a061eb40028067009600fc023803704260ef4072838b02460234631895b12be25842248039111e04546fb8dbf014619447d286bb027e0fa402d401f802a00340a6801f0a32030c28187ad000a012c01f804700260d0c014806b11d602c40b1400d802a05a4024800d000a012c01f80370426004c1a1834500d600f402185891626042c7d580390886138c07e81230d2219040dd895d116e0cb2037d03d03ca1e52006c1690092003406c87170252424c08b4049802a01240b4809d0f5a1bf4002803f008e00dc109800105ce0e2c1de816511b2256c6eb806e809303640b4809d188e1bf43e9816b075635a4144829302be15542a68049025a2d0c3b48255299d058e01c83b518c5044e24286da8203032c00580f581ea0374399409d802a040408985c3000a0272089c1010112018c00a85570f9a1b94598816302d606240bf855521260f8400280670096016c0238213077a059427c808d12be25845d78df71b7e171c238410180c6066a04ec04b00b6084c00081128053030c023805b009600dc0148039089a0402014c0c3029a05bc4ae8c5f0c1e1e4c2818407046600a47618dc5079e03cc04e856a82df183c3d68f8e82db12ac931416b831205fc2aa9093001505a66a4801282c30d0c035415fa1261b820aec6770aa9056e17d87410b4905660398e410aa206243e9406f80de1b7207ac0e102b23b9407a4159819a1b6a0abd2fd163613b20aac6db019601ca0a9c04f0096016c000884882a3190401c414f8c821c7c7be414b81c203da0a4c0cb01f1051e070800a828b498c1c041419bb6011a09cc5190cd235241038e410fa6160c2aa413781223eb209ac89b02b63742047c04f0bae023a098d25f0f9e035c931412f886a198a095c6b71d5104a628c8fa6824f030c6a441258506018c35984071a91047e3c787890c023abc3ee411b868a00f206ac067062e01440ff81f50481034606a80d1003104661a28343007a010c035411781f250440054115913a223c4b7813d0b4d0446347874b03260512082c5c70209043e1498306821b001401f41058b960e62080c9431a7a286202ec0d301f10166303805c80af016402b40bb8bfa02ea01ac5dd006900b6742802c80db01b46a740ff8b2e17da07ec5970c5903ee2cb8490801716fc00540f98b72002a07bc5bb001503d60ac800a81db0ffc00540e98bc6002a073c5eb001503860a8800a81bb055c00540db8b56002a06cc5e50015035e2f4800a81ab187400540d3891a002a068c61900150336247800a8197121c00540c99a3e) (ReplayFast.packedGroup 6 0x40048046803f038464b80f4803b007401f80131a26058200ecf0b1a26004a008c00d0021006602e80f701ba0062006c01f000600143da800d003e007432580130e06008c012802d11de2484014826d021a0d0c1a28097007a00ac08584390c56024465991d88057001400f800d016a011402d802d11de1714023911f009500a605a810d008a084c014838b05ce1ec42e2805b0a0e019c01583c909ee128c24c8cf91cfe18dc29981bf0392011c2fd88cf007a3584085888d112a168409d80990dba02c43fc402b808a084c014802b0b8a016c033802f06ba18fc1fa87630d160202014c38b0b8a071c01980df027a00a2017c03900b60b243918094805b007c08680050026009410980b50f62008c00e8703001a01142e285071772227429990db083600f470984790b3617ec000810b087232ca012c02300720074381801f00b6003402280b505ee1e540128663271a012c8dd83e70281009600f8023004a00bc01d402b875a02b444688ec804b00747e98703003e0bdc1e88795006217e4738816d2375008e00e801f001a1c0c011938d05f5008e00e801f0e061d040508fd2803b007c0018005006e009401c8641003e02d400680450b8a141c086805b003a008c01588b111de012c27c80510c7d00ae002801f021a0d1401e800d016a00dc012805b003a004c01c8641008a17142838bff1772149c0198b510a6614d4269802b060a1b940e9889f0f62084c17b83d10652041c9878985022600b2011c6e908522ef40114025803e00340028045021a19b402483430049014621380b709f202ac14d402991a620e2012c00300b602d42e280370096020c0448b5f09f202ac46a8bb911a631444778db108ee18fc2219287018a1ba423c84a6803f003400f80510026001402285c5041a1eb43008025006e01543d68601024600a410940558a0e1bf44ae895b11a62274299859b083611e433186c101e100a637e87dd0fc21c741da805500590096283820d0f5a00fc03380250426039409182e71a26256c0a8889e804b17143d6860106ae00a44ad896100ae0092014c3570b8a1eb430080a70fc200a4012cbb916a22ee4283853308420a8430a8024805b0bdc016814480ab3a9c360807a80a3007c006805100260164a6780590d822eea020c0410c41014600f8751001a1ed40028067041a011401b801300b2084c1de803f00a20d0c0358d130072024c320895d12c22d146df804b01063f043488f1f0cb2015432a4051800a083400f801300b2084c1de800d008a00fc1a2803d05ce1ebc01b85fb0002182c30680c7021616140258083068601ac68980390762190434880f9013e170c09d8f951f761944284850b0e5622440288b450ab9016637e80f500b2035c06581012376032202cc47f05ee498c0d28381070a03241e78261003201cc06980e7028d015e6df83ac805323bc94440258a0e2ee444e85350286431200fc01500c6001402d801f0072009438187cd0b8600a403687ad0c023e5c025402980c6009438187cd173a0634006810f07550096002801f007201e4006804500b6019c00a8037003a009402c87ad0b8a141c3ee814f12ba256c4af811f01722d144698d3b017a22746fb8c1d128614e42cd8e5100ae077c0148167080626ba02cc025000a00dc00f803900f20034022805b002a016410983bd1bb221444ae895f12c22d1471a8df71b7e01a4025405980c60272012c025003e00740028037007201e4006804500b600542fd86010c161834063803f00b2084c030806f01ce052a037d26300c63a5a030c0d70291016632087af077a3764173838b12ba256c4af8863168a221469d888f1bee14242858527183a0d8472882a301a90096002801f007200dc3208079001a011402d8067002a011c0008505007e465c37b80590426317c69d83311fde307403080f32129007e0028063003e157c01f86b702c1007e0068005008a016c0318015006e009401f895d1c6a01bc3d687af003e084c3a28d2901ba01fc046807c80ff032444980db0f9501f600a8005004a257462f806f00c6007c0068047008a1eb43d782131fde03cc03f801280df00944ae88d3000a00dc0068045014a001403e806e811b0344051811a80fb00fc08c801280df030401289611b7e257462f895b000a00fc01b800d008a00540238f1f0a0a3fbc21580f300de023403e83bd00fe084a046c0f30a0a223c01f8067002601fc10986510a2e401481186430c2901fe694874301ba01fc17b8e5301190306012895d1c6a001401f8037001a011402d80150bf6000430080c70236028c694806e814704242c284c3009501be002866d001a01bc022407980c61c740518078804b001403c8063002a00943f28c9d076a01f410982f70fba1eb400f87450e86006406e8db7011b0e041c380c924c61b6406b800a804b01e40028063002a17ec30080c10fbe1ebc00f8213011a0092060c005002a180403183bd013a084a03cc005001a011402d80150e3a1c7c037c03f0072016c0098343068a01bc025808300d601e401e84f90d12010c221804700023ca4834401f8f5a1ebc00f8212814b2d7c02540a38e061f345ce818d0dba1b6c1448b7700e50276449808d81ce035c9318e9680f71c0c36e86db129a4e347e9401f97ee007c073889280df1a2c60d8c7c80db497c09880e717b5))) (q (q (ReplayFast.packedGroup 4 0x12c348844d02ae2e1438e8343000e01ac05d805f0022084c007800b12ba256c5a2888518be34ec5e98029194a308413a81f90f1e144421981d5109a038a005c0130066013c1da800a8037001401f811b00560014106803f005e004c0128343006201ac0598213003e006a012c025003500ae002803f0026008c08d851902163eb42c48d6709c6009407e81af037604cc4d28f61065a03ac17b81ed076200d4038809b23b100967d68d6709c60c4c106811d00ea162401780d1068601ac0438927186a26b424f82128013002402240198032084a00fc6c10df6415c0978437003d006636086fb003204bc081401f8206146436086fb004a02bc70587330116362431940198d821bec3ca8e0b0299002e0a682f70056007c0298eb7070201cc0c68019001603340698040801b00340474059801a054a01ac00d01fd006e006801a8023004401a4021801a008202bc0110429015600888a480a700344894051802202a2027c0111f1d013600883a4807700441d1403380221f82018c00d00a500be006804e805b0034026402b81d21bfc080402980221bcc3dd827d0cad00963bc84d50db5008e0118089001a00440028037009e008c02d86e7008a00fc00380bf010a253c50a8b4511a60c344c6865480470034002801a80130034008820d009e) (ReplayFast.packedGroup 3 0xfc017802710fd003e17b855b045a4784721844300c900260098009021a00141a2803d001e000c1e882f7065200840838984801f0014004810d016a003c0238039005e084c01388db133a012a007c009000600b46b0400d80aa440c02b83168013004c0018015000a016c01c871f005e001c01f800f008a00241a285d7001a00f409082f7076a3d82007c3130006016c01c802f007e0d1403a805f042601dc0258b91008d002e01d8051009a07fa001c01d0006001401f811b00360014000820d007e00bc0058343000e01ac02f80190011002e08e801b000a00040238039041a00fc033802f0026008c01b852d0c82)) (q (ReplayFast.packedGroup 2 0x10c017805b0c3600dc3738058801b001401f802f068601ac0098009068a00f4021820d0002017a005c009000a011c001805b007e019c01786b718361c740088213002a0114282800f11b6317c5e9895d0016003200ac00500121adc60d871d0022084c17b822d23c2390c19780f3008e005c0934011800a) (q (ReplayFast.packedGroup 1 0x1c02d801306860d14035803d008600340248ec3041a0ed400580370dce0004635400d800a084c0018009000a00fc00680b5068601ac0098345007a) (ReplayFast.packedGroup 0 0x3001219b4002802f007e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h48 h58 h59 h64 h90 h100 h112 h113 h117 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3301,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,Z3986,Z872,Z872⟩,(R u1 Z1650 1),(R u48 Z2385 48)⟩,⟨⟨(R u7 Z296 7),Z3550,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1077 6),Z4066,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u117 Z1881 117),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z495,Z3780,Z495,Z495⟩,(R Z1263 u90 90),(R (R Z2063 u100 100) u112 112),(R u117 Z2783 117)⟩,⟨⟨(R u70 Z668 70),Z3910,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),(R Z2220 u123 123),Z2910⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3335,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z4008,Z921,Z921⟩,Z1701,Z2424⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3632,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),Z4087,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1923 6),Z2659⟩,⟨⟨(R u28 Z530 28),Z3827,(R u28 Z530 28),(R u28 Z530 28)⟩,Z1360,(R u121 Z2102 121),Z2812⟩,⟨⟨(R u7 Z703 7),Z3932,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1497 32),Z2301,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3386,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z953 28),Z4026,(R u28 Z953 28),(R u28 Z953 28)⟩,(R Z1745 u100 100),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z402 65),Z3670,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1156 71),Z4119,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1962 7),Z2686⟩,⟨⟨Z599,Z3863,Z599,Z599⟩,(R u28 Z1385 28),Z2147,(R u117 Z2843 117)⟩,⟨⟨(R u48 Z746 48),(R Z3948 u90 90),(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1543 32),(R Z2328 u125 125),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3456,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u117 Z1039 117),Z4046,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1794 u100 100),Z2583⟩,⟨⟨Z442,Z3722,Z442,Z442⟩,⟨(R Z1215 u96 96),Z4139,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u71 Z2000 71),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R Z632 u69 69),Z3885,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1450,(R (R Z2191 u44 44) u59 59),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z811 1),Z3968,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1584 u96 96),Z2348,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3316 u96 96) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z892 u90 90),(R Z3992 u100 100),(R Z892 u90 90),(R Z892 u90 90)⟩,(R u1 Z1659 1),(R u48 Z2389 48)⟩,⟨⟨(R u71 Z303 71),Z3574,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),Z4071,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1889,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z507,Z3787,Z507,Z507⟩,Z1277,(R u57 Z2072 57),(R u117 Z2787 117)⟩,⟨⟨(R u70 Z676 70),(R Z3916 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2253,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3351,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z4012,Z929,Z929⟩,Z1710,(R Z2430 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3642,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),(R Z4103 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1935 70),Z2663⟩,⟨⟨(R Z549 u44 44),Z3831,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R Z1371 u92 92) u123 123),(R u121 Z2109 121),Z2823⟩,⟨⟨(R u71 Z714 71),Z3936,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,Z2306,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z161,Z3413,Z161,Z161⟩,⟨Z993,Z4031,Z993,Z993⟩,Z1751,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z409 65),Z3696,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u32 Z1172 32),Z4123,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1971 7),Z2695⟩,⟨⟨Z609,Z3873,Z609,Z609⟩,(R u28 Z1389 28),Z2158,(R u117 Z2847 117)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3952,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1550,(R u48 Z2332 48),Z3200⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3491,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u117 Z1048 117),(R (R Z4051 u90 90) u100 100),(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1800,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z454,Z3739,Z454,Z454⟩,⟨(R u57 Z1225 57),Z4151,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2005,Z2765⟩,⟨⟨(R u6 Z641 6),Z3897,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1454,(R (R Z2195 u44 44) u59 59),Z2890⟩,⟨⟨(R u65 Z826 65),Z3974,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1590 32),Z2363,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z3996,Z898,Z898⟩,(R u65 Z1675 65),Z2396⟩,⟨⟨(R u71 Z311 71),Z3593,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1099 70),Z4076,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1900 u69 69),Z2650⟩,⟨⟨Z516,Z3811,Z516,Z516⟩,(R Z1294 u58 58),(R u57 Z2080 57),Z2792⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,Z1486,(R (R Z2271 u100 100) u112 112),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3373,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,(R Z4016 u90 90),Z937,Z937⟩,Z1724,(R u48 Z2437 48)⟩,⟨⟨(R u1 Z376 1),Z3653,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1142 71),(R Z4109 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1944 70),Z2667⟩,⟨⟨Z575,Z3839,Z575,Z575⟩,(R u32 (R u28 Z1376 28) 32),Z2126,(R u117 Z2834 117)⟩,⟨⟨(R u71 Z723 71),Z3940,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1531 u96 96),Z2313,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3425,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1001 u92 92),(R Z4036 u100 100),(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1763,Z2554⟩,⟨⟨Z421,Z3708,Z421,Z421⟩,⟨Z1186,Z4129,Z1186,Z1186⟩,(R u7 Z1977 7),(R Z2699 u100 100)⟩,⟨⟨Z616,Z3877,Z616,Z616⟩,(R u32 (R u28 Z1393 28) 32),(R Z2166 u122 122),Z2859⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3958,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1573,Z2336,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3501,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),(R Z4056 u90 90),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1821 u44 44),(R Z2616 u59 59)⟩,⟨⟨(R Z472 u90 90),Z3760,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u57 Z1232 57),Z4156,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u48 Z2019 48),Z2770⟩,⟨⟨(R u6 Z648 6),Z3902,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1459,Z2200,Z2899⟩,⟨⟨(R Z840 u113 113),Z3978,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u32 (R u28 Z1599 28) 32),(R Z2376 u112 112),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z4002,Z911,Z911⟩,(R Z1687 u113 113),Z2419⟩,⟨⟨Z315,Z3615,Z315,Z315⟩,⟨Z1105,Z4081,Z1105,Z1105⟩,(R u6 Z1915 6),Z2654⟩,⟨⟨Z524,Z3818,Z524,Z524⟩,Z1334,(R u121 Z2093 121),Z2797⟩,⟨⟨(R u7 Z695 7),Z3926,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1491,Z2283,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z4021,Z947,Z947⟩,(R Z1741 u100 100),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3661,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1150 71),Z4113,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1950 70),Z2678⟩,⟨⟨(R Z579 u92 92),Z3859,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u32 (R u28 Z1380 28) 32),(R Z2142 u58 58),Z2838⟩,⟨⟨(R u71 Z730 71),Z3944,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1536 32),(R Z2323 u125 125),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3443,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4041,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1783,(R Z2565 u58 58)⟩,⟨⟨Z433,Z3716,Z433,Z433⟩,⟨Z1202,Z4134,Z1202,Z1202⟩,(R u71 Z1993 71),(R u117 Z2742 117)⟩,⟨⟨Z625,Z3881,Z625,Z625⟩,Z1434,Z2170,Z2865⟩,⟨⟨(R u1 Z800 1),Z3962,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1579,(R u48 Z2342 48),Z3225⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3521,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1071 6),(R Z4061 u90 90),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,Z2626⟩,⟨⟨Z484,Z3764,Z484,Z484⟩,⟨(R u121 Z1257 121),Z4164,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u48 Z2028 48),(R Z2778 u53 53)⟩,⟨⟨Z656,Z3906,Z656,Z656⟩,Z1466,Z2209,Z2906⟩,⟨⟨Z860,Z3982,Z860,Z860⟩,Z1640,(R Z2381 u112 112),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3313 u96 96) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,Z3987,Z875,Z875⟩,(R u1 Z1653 1),(R u48 Z2386 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3564,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1079,Z4067,Z1079,Z1079⟩,Z1883,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z503,Z3782,Z503,Z503⟩,(R u28 Z1271 28),Z2064,(R u117 Z2784 117)⟩,⟨⟨(R u70 Z670 70),Z3911,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),(R Z2221 u123 123),Z2911⟩⟩,⟨⟨⟨Z35,Z3337,Z35,Z35⟩,⟨Z925,Z4009,Z925,Z925⟩,Z1704,Z2425⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3633,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1924 6),Z2660⟩,⟨⟨Z532,Z3828,Z532,Z532⟩,Z1362,(R u121 Z2104 121),Z2813⟩,⟨⟨(R u7 Z704 7),Z3933,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,Z2302,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3388,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z4028,Z957,Z957⟩,Z1746,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z403 65),Z3674,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1158,Z4120,Z1158,Z1158⟩,(R u7 Z1965 7),Z2688⟩,⟨⟨(R Z601 u5 5),Z3866,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u28 Z1386 28) 32),Z2148,(R u117 Z2844 117)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3949,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1544 32),Z2329,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3467,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1041,Z4047,Z1041,Z1041⟩,(R Z1795 u100 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z443,Z3733,Z443,Z443⟩,⟨Z1216,Z4147,Z1216,Z1216⟩,(R u71 Z2002 71),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z633,Z3886,Z633,Z633⟩,Z1451,(R Z2192 u44 44),(R Z2885 u64 64)⟩,⟨⟨Z814,Z3971,Z814,Z814⟩,(R Z1585 u96 96),Z2360,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3317,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z895 u90 90),Z3993,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1661,(R u48 Z2390 48)⟩,⟨⟨(R u71 Z308 71),Z3575,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1093 70),Z4073,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u117 Z1890 117),Z2647⟩,⟨⟨Z510,Z3789,Z510,Z510⟩,(R u28 Z1280 28),(R u57 Z2074 57),(R u117 Z2788 117)⟩,⟨⟨(R u70 Z677 70),Z3917,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1482 32),Z2259,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3352,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4013,Z931,Z931⟩,Z1715,(R Z2431 u112 112)⟩,⟨⟨Z368,Z3644,Z368,Z368⟩,⟨(R u7 Z1129 7),(R Z4104 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1938 70),Z2664⟩,⟨⟨Z562,Z3833,Z562,Z562⟩,(R (R Z1372 u92 92) u123 123),Z2112,Z2824⟩,⟨⟨(R u71 Z717 71),Z3937,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1528 u90 90) u96 96),Z2307,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z162,Z3415,Z162,Z162⟩,⟨(R Z998 u92 92),(R Z4032 u90 90),(R Z998 u92 92),(R Z998 u92 92)⟩,Z1752,Z2541⟩,⟨⟨(R u65 Z411 65),Z3703,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1176,Z4125,Z1176,Z1176⟩,(R u7 Z1973 7),(R Z2696 u100 100)⟩,⟨⟨Z610,Z3874,Z610,Z610⟩,(R u28 Z1390 28),Z2161,Z2849⟩,⟨⟨Z766,(R Z3955 u100 100),Z766,Z766⟩,Z1553,(R u48 Z2333 48),Z3204⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3495,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1051 u69 69),(R Z4052 u90 90),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1805,(R Z2593 u122 122)⟩,⟨⟨Z460,Z3756,Z460,Z460⟩,⟨(R u57 Z1226 57),Z4152,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2011,Z2766⟩,⟨⟨(R u6 Z642 6),Z3898,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1455,(R Z2196 u59 59),Z2891⟩,⟨⟨(R u65 Z830 65),Z3975,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 (R u28 Z1592 28) 32),Z2365,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z3997,Z902,Z902⟩,(R u65 Z1679 65),Z2398⟩,⟨⟨(R u71 Z312 71),Z3595,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1100 70),(R Z4078 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1905,Z2651⟩,⟨⟨Z519,Z3813,Z519,Z519⟩,Z1322,(R u57 Z2081 57),Z2793⟩,⟨⟨(R u7 Z688 7),Z3921,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,(R (R Z2274 u100 100) u112 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3375,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z4017,Z939,Z939⟩,Z1725,(R u48 Z2444 48)⟩,⟨⟨(R u1 Z377 1),Z3654,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1144 71),(R Z4110 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1946 70),Z2674⟩,⟨⟨(R Z576 u92 92),Z3840,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u28 Z1377 28),(R (R Z2138 u44 44) u58 58),(R u117 Z2835 117)⟩,⟨⟨(R u71 Z726 71),Z3941,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1533 u90 90) u96 96),Z2315,(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3427,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1002 u92 92),Z4037,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1768,Z2560⟩,⟨⟨Z424,Z3710,Z424,Z424⟩,⟨Z1190,Z4130,Z1190,Z1190⟩,(R u7 Z1978 7),(R u117 Z2729 117)⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,(R u32 (R u28 Z1394 28) 32),(R Z2167 u122 122),Z2860⟩,⟨⟨Z792,Z3959,Z792,Z792⟩,Z1575,Z2339,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3505,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1065 6),(R Z4057 u90 90),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1823 u44 44),(R Z2618 u59 59)⟩,⟨⟨Z474,Z3761,Z474,Z474⟩,⟨(R u57 Z1234 57),Z4157,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u48 Z2022 48),Z2771⟩,⟨⟨(R u6 Z650 6),Z3903,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1460,Z2201,Z2900⟩,⟨⟨Z845,Z3979,Z845,Z845⟩,(R u32 Z1601 32),(R Z2377 u112 112),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z4003,Z913,Z913⟩,Z1693,Z2420⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3619,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,(R u6 Z1918 6),Z2655⟩,⟨⟨Z526,Z3823,Z526,Z526⟩,Z1336,(R u121 Z2096 121),Z2805⟩,⟨⟨(R u7 Z697 7),Z3927,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1492 32),Z2297,Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z4022,Z950,Z950⟩,(R Z1742 u100 100),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3663,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1152 71),Z4114,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1951 70),Z2680⟩,⟨⟨Z580,Z3860,Z580,Z580⟩,(R u32 (R u28 Z1381 28) 32),(R (R Z2143 u44 44) u58 58),Z2839⟩,⟨⟨(R u71 Z732 71),Z3945,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1537 32),(R Z2325 u125 125),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3445,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u117 Z1034 117),Z4042,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1784,(R Z2567 u58 58)⟩,⟨⟨Z434,Z3718,Z434,Z434⟩,⟨(R Z1210 u96 96),Z4136,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z1994 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3882,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1440,Z2181,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z802 1),Z3965,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1581 u96 96),(R u48 Z2343 48),Z3231⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3524,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1073 6),(R Z4062 u90 90),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1875 u5 5) u53 53),Z2627⟩,⟨⟨Z487,Z3775,Z487,Z487⟩,⟨(R u121 Z1258 121),Z4165,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z2034,(R u117 Z2780 117)⟩,⟨⟨(R u70 Z661 70),(R Z3907 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,Z2214,Z2907⟩,⟨⟨Z863,(R Z3983 u90 90),Z863,Z863⟩,(R u1 Z1644 1),Z2382,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3314 u96 96) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z878,Z3988,Z878,Z878⟩,(R u1 Z1655 1),(R u48 Z2387 48)⟩,⟨⟨(R u71 Z301 71),Z3566,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z4068,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u117 Z1884 117),(R Z2643 u113 113)⟩,⟨⟨Z504,Z3784,Z504,Z504⟩,(R u28 Z1272 28),(R u57 Z2067 57),(R u117 Z2785 117)⟩,⟨⟨(R u70 Z673 70),Z3912,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),(R Z2222 u123 123),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z4010,Z926,Z926⟩,Z1705,Z2427⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3635,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1124 7),Z4089,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1925 6),Z2661⟩,⟨⟨(R u28 Z533 28),Z3829,(R u28 Z533 28),(R u28 Z533 28)⟩,Z1365,(R u121 Z2106 121),Z2814⟩,⟨⟨(R u7 Z706 7),Z3934,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,Z2303,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3390,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z4029,Z981,Z981⟩,Z1748,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z405 65),Z3689,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,Z4121,Z1163,Z1163⟩,(R u7 Z1967 7),Z2691⟩,⟨⟨(R Z602 u5 5),Z3867,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u28 Z1387 28) 32),Z2154,(R u117 Z2845 117)⟩,⟨⟨(R u48 Z752 48),Z3950,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1547,(R u48 Z2330 48),Z3198⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3479,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u117 Z1043 117),(R Z4048 u90 90),(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R Z1796 u100 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z446,Z3735,Z446,Z446⟩,⟨(R u57 Z1220 57),Z4149,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z2003 71),Z2753⟩,⟨⟨(R u6 Z635 6),Z3895,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1452,(R (R Z2193 u44 44) u59 59),Z2886⟩,⟨⟨(R u65 Z821 65),Z3972,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 (R u28 Z1588 28) 32),Z2361,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z896 u90 90),Z3994,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u65 Z1670 65),(R u48 Z2392 48)⟩,⟨⟨(R u71 Z309 71),Z3589,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1095 70),Z4074,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u117 Z1892 117),Z2648⟩,⟨⟨Z512,Z3791,Z512,Z512⟩,(R u28 Z1283 28),(R u57 Z2076 57),Z2790⟩,⟨⟨(R u70 Z679 70),Z3918,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1483 32),Z2265,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3353,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z4014,Z933,Z933⟩,Z1716,(R Z2432 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1130 7),(R Z4106 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1940 70),Z2665⟩,⟨⟨Z568,Z3835,Z568,Z568⟩,(R (R Z1373 u92 92) u123 123),Z2117,(R Z2829 u53 53)⟩,⟨⟨(R u71 Z720 71),Z3938,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1529 u90 90) u96 96),Z2309,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3417,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z999 u92 92),Z4033,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1754,Z2547⟩,⟨⟨(R u65 Z412 65),Z3706,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u32 Z1178 32),Z4126,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1974 7),(R Z2697 u100 100)⟩,⟨⟨Z612,Z3875,Z612,Z612⟩,(R u28 Z1391 28),(R Z2164 u122 122),Z2850⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z3956 u100 100),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1571,Z2334,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3498,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,(R Z4053 u90 90),Z1057,Z1057⟩,Z1811,Z2594⟩,⟨⟨(R Z468 u90 90),Z3758,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u57 Z1229 57),Z4154,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u48 Z2016 48),Z2767⟩,⟨⟨(R u6 Z644 6),Z3900,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1456,Z2197,Z2892⟩,⟨⟨(R u65 Z832 65),Z3976,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 (R u28 Z1593 28) 32),Z2372,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3998,Z905,Z905⟩,(R u65 Z1681 65),Z2399⟩,⟨⟨(R u71 Z313 71),Z3596,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1102 70),Z4079,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1909 6),Z2652⟩,⟨⟨Z521,Z3816,Z521,Z521⟩,(R u28 Z1330 28),(R u57 Z2083 57),Z2794⟩,⟨⟨(R u7 Z691 7),Z3922,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,(R (R Z2275 u100 100) u112 112),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z88,Z3376,Z88,Z88⟩,⟨Z942,Z4018,Z942,Z942⟩,Z1727,(R u48 Z2450 48)⟩,⟨⟨(R u1 Z379 1),Z3656,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),(R Z4111 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1947 70),Z2675⟩,⟨⟨(R Z577 u92 92),Z3854,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u28 Z1378 28),(R (R Z2140 u44 44) u58 58),(R u117 Z2836 117)⟩,⟨⟨(R u71 Z727 71),Z3942,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2317,Z3158⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3434,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1003 u92 92),Z4038,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1769,(R Z2562 u58 58)⟩,⟨⟨Z425,Z3712,Z425,Z425⟩,⟨Z1193,Z4131,Z1193,Z1193⟩,(R u71 Z1988 71),(R u117 Z2730 117)⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,(R u28 Z1395 28),(R Z2168 u122 122),Z2862⟩,⟨⟨(R u1 Z795 1),Z3960,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,(R u48 Z2340 48),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3517,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1067 6),(R Z4059 u90 90),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1824 u44 44),(R Z2619 u59 59)⟩,⟨⟨Z478,Z3762,Z478,Z478⟩,⟨(R u57 Z1235 57),Z4162,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2023,(R Z2776 u53 53)⟩,⟨⟨(R u6 Z651 6),Z3904,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2203,Z2902⟩,⟨⟨Z854,Z3980,Z854,Z854⟩,(R u32 (R u28 Z1604 28) 32),(R Z2378 u112 112),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z4004,Z916,Z916⟩,Z1695,Z2421⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3620,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1920 6),Z2657⟩,⟨⟨Z527,Z3824,Z527,Z527⟩,(R Z1348 u59 59),(R u121 Z2098 121),Z2806⟩,⟨⟨(R u7 Z700 7),Z3928,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1494 32),Z2299,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3384,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4023,Z951,Z951⟩,(R Z1743 u100 100),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3665,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),Z4116,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1952,Z2682⟩,⟨⟨Z590,Z3861,Z590,Z590⟩,(R u32 (R u28 Z1382 28) 32),Z2144,Z2840⟩,⟨⟨Z735,Z3946,Z735,Z735⟩,(R u32 Z1538 32),(R Z2326 u125 125),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3446,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1035,Z4044,Z1035,Z1035⟩,Z1786,Z2579⟩,⟨⟨Z437,Z3719,Z437,Z437⟩,⟨(R Z1213 u96 96),Z4137,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z1997 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3883,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1445,Z2185,(R Z2881 u64 64)⟩,⟨⟨(R u1 Z804 1),Z3966,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1582 u96 96),(R u48 Z2345 48),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3530,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1074 6),Z4063,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1876 u5 5) u53 53),Z2630⟩,⟨⟨Z490,Z3776,Z490,Z490⟩,⟨(R u121 Z1260 121),Z4166,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z2059 u100 100) u112 112),(R u117 Z2781 117)⟩,⟨⟨(R u70 Z664 70),(R Z3908 u90 90),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1471,(R Z2217 u123 123),Z2908⟩,⟨⟨Z866,(R Z3984 u90 90),Z866,Z866⟩,(R u1 Z1647 1),(R u48 Z2383 48),Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3315 u96 96) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R Z3991 u100 100),Z884,Z884⟩,(R u1 Z1656 1),(R u48 Z2388 48)⟩,⟨⟨(R u71 Z302 71),Z3569,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),Z4070,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u117 Z1886 117),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z506,Z3786,Z506,Z506⟩,Z1275,(R u57 Z2070 57),(R u117 Z2786 117)⟩,⟨⟨(R u70 Z674 70),(R Z3915 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),Z2252,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4011,Z928,Z928⟩,Z1707,(R Z2429 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3641,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1126 7),(R Z4102 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1926,Z2662⟩,⟨⟨Z538,Z3830,Z538,Z538⟩,(R (R Z1370 u92 92) u123 123),(R u121 Z2107 121),Z2815⟩,⟨⟨Z709,Z3935,Z709,Z709⟩,Z1516,Z2304,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z141,Z3412,Z141,Z141⟩,⟨Z987,Z4030,Z987,Z987⟩,Z1749,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z408 65),Z3690,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1170,Z4122,Z1170,Z1170⟩,(R u7 Z1968 7),(R Z2694 u100 100)⟩,⟨⟨Z607,Z3868,Z607,Z607⟩,(R u32 (R u28 Z1388 28) 32),Z2156,(R u117 Z2846 117)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3951,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1549,(R u48 Z2331 48),Z3199⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3488,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u117 Z1045 117),(R Z4049 u90 90),(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R Z1797 u100 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z451,Z3737,Z451,Z451⟩,⟨(R u57 Z1223 57),Z4150,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z2004 71),Z2764⟩,⟨⟨(R u6 Z638 6),Z3896,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1453,(R (R Z2194 u44 44) u59 59),Z2887⟩,⟨⟨(R u65 Z824 65),Z3973,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1589 32),Z2362,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z897 u90 90),Z3995,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1673 65),Z2394⟩,⟨⟨(R u71 Z310 71),Z3591,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1097 70),Z4075,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u117 Z1895 117),Z2649⟩,⟨⟨Z513,Z3810,Z513,Z513⟩,Z1286,(R u57 Z2078 57),Z2791⟩,⟨⟨Z682,Z3919,Z682,Z682⟩,(R u32 Z1485 32),(R (R Z2270 u100 100) u112 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3372,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,Z4015,Z935,Z935⟩,Z1718,(R Z2433 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3652,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1139 71),(R Z4107 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1941 70),Z2666⟩,⟨⟨(R Z574 u92 92),Z3837,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1374 u123 123),Z2124,(R u117 Z2833 117)⟩,⟨⟨(R u71 Z721 71),Z3939,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1530 u90 90) u96 96),Z2311,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3424,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1000,Z4034,Z1000,Z1000⟩,Z1760,Z2548⟩,⟨⟨Z417,Z3707,Z417,Z417⟩,⟨(R u32 Z1181 32),Z4128,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1976 7),(R Z2698 u100 100)⟩,⟨⟨Z613,Z3876,Z613,Z613⟩,(R u32 (R u28 Z1392 28) 32),Z2165,Z2857⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3957,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1572,Z2335,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3500,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),(R Z4054 u90 90),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1820 u44 44),(R Z2615 u59 59)⟩,⟨⟨(R Z471 u90 90),Z3759,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u57 Z1231 57),Z4155,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2017,Z2768⟩,⟨⟨(R u6 Z647 6),Z3901,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,Z2198,Z2896⟩,⟨⟨(R u65 Z835 65),Z3977,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1595 32),Z2374,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z4001,Z907,Z907⟩,(R u65 Z1684 65),Z2401⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3613,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1103 70),Z4080,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1912 6),Z2653⟩,⟨⟨Z522,Z3817,Z522,Z522⟩,Z1333,Z2086,Z2796⟩,⟨⟨(R u7 Z694 7),Z3925,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1490,Z2276,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3378,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,(R Z4020 u100 100),Z945,Z945⟩,Z1736,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3658,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1148 71),(R Z4112 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1949 70),Z2677⟩,⟨⟨(R Z578 u92 92),Z3858,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u28 Z1379 28),(R (R Z2141 u44 44) u58 58),Z2837⟩,⟨⟨(R u71 Z729 71),Z3943,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1535 32),Z2320,Z3167⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3441,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1004,Z4039,Z1004,Z1004⟩,Z1772,(R Z2563 u58 58)⟩,⟨⟨Z431,Z3713,Z431,Z431⟩,⟨Z1196,Z4133,Z1196,Z1196⟩,(R u71 Z1991 71),(R u117 Z2736 117)⟩,⟨⟨Z622,Z3880,Z622,Z622⟩,Z1428,(R Z2169 u122 122),Z2863⟩,⟨⟨(R u1 Z798 1),Z3961,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1578,(R u48 Z2341 48),Z3211⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3519,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1069 6),(R Z4060 u90 90),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1825 u44 44),(R Z2620 u59 59)⟩,⟨⟨Z481,Z3763,Z481,Z481⟩,⟨(R u121 Z1255 121),Z4163,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u48 Z2025 48),(R Z2777 u53 53)⟩,⟨⟨(R u6 Z653 6),Z3905,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1465,Z2207,Z2903⟩,⟨⟨Z858,Z3981,Z858,Z858⟩,(R (R u32 Z1611 32) u64 64),(R Z2379 u112 112),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,Z4007,Z919,Z919⟩,Z1696,Z2422⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3623,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),Z4086,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1921 6),Z2658⟩,⟨⟨Z528,Z3826,Z528,Z528⟩,Z1359,(R u121 Z2100 121),Z2811⟩,⟨⟨(R u7 Z701 7),Z3931,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1496 32),Z2300,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3385,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z4025,Z952,Z952⟩,Z1744,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3666,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),Z4117,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1958,Z2684⟩,⟨⟨Z596,Z3862,Z596,Z596⟩,(R u28 Z1384 28),Z2145,Z2841⟩,⟨⟨Z739,(R Z3947 u90 90),Z739,Z739⟩,(R u32 Z1541 32),(R Z2327 u125 125),(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3454,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u117 Z1037 117),Z4045,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1789,Z2580⟩,⟨⟨Z440,Z3721,Z440,Z440⟩,⟨(R Z1214 u96 96),Z4138,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u71 Z1999 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z631 u69 69),Z3884,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1449,Z2188,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z806 1),Z3967,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1583 u96 96),Z2346,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3531,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),(R Z4065 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1879,Z2639⟩,⟨⟨Z493,Z3778,Z493,Z493⟩,⟨(R u121 Z1261 121),Z4167,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R Z2062 u100 100) u112 112),(R u117 Z2782 117)⟩,⟨⟨(R u70 Z667 70),Z3909,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),(R Z2219 u123 123),Z2909⟩,⟨⟨Z868,Z3985,Z868,Z868⟩,(R u1 Z1649 1),(R u48 Z2384 48),Z3295⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
