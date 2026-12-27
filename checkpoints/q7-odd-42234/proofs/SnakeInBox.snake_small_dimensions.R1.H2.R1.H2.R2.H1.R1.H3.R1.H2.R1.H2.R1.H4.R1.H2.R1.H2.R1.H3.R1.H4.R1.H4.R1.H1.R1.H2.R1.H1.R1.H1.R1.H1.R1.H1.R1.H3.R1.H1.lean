import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16980484269) (lf 286739) (lf 286739)) (node (lf 31339370061863) (lf 3244363) (lf 31339370061863) (lf 31339370061863)) (lf 11953940561512800755778) (lf 51133398294605)) (node (node (lf 117110136283283) (lf 70926621024313) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 3162479) (lf 12685025453) (lf 12685025453)) (lf 119311039013061) (lf 122610245099727)) (node (node (lf 120409073868947) (lf 2105473) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995733) (lf 139649252048936) (lf 103915996995733) (lf 103915996995733)) (lf 7449747535) (lf 57731139018789)) (node (node (lf 2617548835) (lf 3440925) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844155546) (lf 123159932829786) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 136904835915945))) (node (node (node (lf 630813) (lf 16040943823) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 3490133) (lf 128105521160357) (lf 128105521160357)) (lf 1026937276964839618) (lf 123709890977997)) (node (node (lf 118207768879251) (lf 1153058409375531192) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 3449251) (lf 11879702699) (lf 11879702699)) (lf 50033081278531) (lf 12987084341976450695200)) (node (node (lf 85837127663781805736280084) (lf 3162371) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12013854871) (lf 116560715481146) (lf 12013854871) (lf 12013854871)) (lf 16040845519) (lf 1044961022799544484)) (node (node (lf 15235080355) (lf 3522857) (lf 15235080355) (lf 15235080355)) (node (lf 139100906021037) (lf 138553766936676) (lf 139100906021037) (lf 139100906021037)) (lf 123709622509781) (lf 61030211084331))) (node (node (node (lf 1812111379) (lf 17248936173) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380318609451) (lf 3277151) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127007083520195) (lf 8265136760400524181660)) (node (node (lf 10330428896601853558792) (lf 14020102025499227422780) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11879686313) (lf 3441023) (lf 11879686313) (lf 11879686313)) (lf 129207314768067) (lf 9445746397716005191840)) (node (node (lf 6375612447) (lf 3178761) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 1884262) (lf 16711622837) (lf 16711622837)) (lf 15101206729) (lf 128108608643239)) (node (node (lf 125905424130211) (lf 3522869) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 136904298930377) (lf 131407411962027))) (node (node (node (lf 1220629) (lf 1153052362330144976) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3506533) (lf 1417261) (lf 1417261)) (lf 44535120453641) (lf 69825364451415)) (node (node (lf 7969822190145161560200) (lf 69827243663455) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 136349643374616) (lf 12550824099) (lf 12550824099)) (lf 100344827939109294114947140) (lf 15772459235)) (node (node (lf 14966841503) (lf 3178773) (lf 14966841503) (lf 14966841503)) (node (lf 34638576115739) (lf 119860995244116) (lf 34638576115739) (lf 34638576115739)) (lf 51132995510293) (lf 66527500755017)) (node (node (lf 1324083581899038754) (lf 3178821) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 13624713411) (lf 104576584816600607743361050) (lf 13429788191944845590572)))) (node (node (node (node (lf 1335443) (lf 1957999) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 3440973) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111478853827) (lf 68725718605853)) (node (node (lf 117110136348821) (lf 206716307046456) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 3342703) (lf 15906349229) (lf 15906349229)) (lf 128106595131529) (lf 140202699612319)) (node (node (lf 981886983818403986) (lf 70926889590881) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163571364) (lf 116560312827956) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989319) (lf 13134568224772871192612)) (node (node (lf 2886000675) (lf 3326241) (lf 2886000675) (lf 2886000675)) (node (lf 33539064504365) (lf 136354072559706) (lf 33539064504365) (lf 33539064504365)) (lf 1540282755446358038) (lf 15638241449))) (node (node (node (lf 1679517) (lf 16040911023) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 3424599) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 139103053766869)) (node (node (lf 10671546515) (lf 8389615675) (lf 10671546515) (lf 10671546515)) (node (lf 11745452199) (lf 3187075) (lf 11745452199) (lf 11745452199)) (lf 12175328513094859710530) (lf 123710025212121)) (node (node (lf 14832345243) (lf 3227907) (lf 14832345243) (lf 14832345243)) (node (lf 101167016493206) (lf 125356808634426) (lf 101167016493206) (lf 101167016493206)) (lf 53331750395977) (lf 61029942616163)) (node (node (lf 1351717) (lf 3309867) (lf 1351717) (lf 1351717)) (node (lf 851282596235411612) (lf 138553901154406) (lf 851282596235411612) (lf 851282596235411612)) (lf 123709622509769) (lf 61030076801067))) (node (node (node (lf 3422740499) (lf 16040927441) (lf 3422740499) (lf 3422740499)) (node (lf 102815948431523) (lf 3408225) (lf 102815948431523) (lf 102815948431523)) (lf 118211393151171) (lf 9298167940976408625308)) (node (node (lf 101715094462613) (lf 141304224653501) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187619) (lf 92369177608216) (lf 3557187619) (lf 3557187619)) (lf 1053962173398212802) (lf 1859683)) (node (node (lf 4228112407) (lf 3195149) (lf 4228112407) (lf 4228112407)) (node (lf 101716973658265) (lf 2080894) (lf 101716973658265) (lf 101716973658265)) (lf 5704933443) (lf 131407143526567)) (node (node (lf 99517413531813) (lf 3391803) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196232862) (lf 9150593986187843240136) (lf 1071986469458690218))) (node (node (node (lf 46732801122323) (lf 1153052362061512880) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 3424615) (lf 7315234859) (lf 7315234859)) (lf 12101532526851584983048) (lf 69825364418639)) (node (node (lf 50031738707987) (lf 14093889002893577273406) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579221) (lf 102265856147496) (lf 31339638579221) (lf 31339638579221)) (lf 15906480331) (lf 15504007363)) (node (node (lf 53328528777241) (lf 3162391) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178115550791936065562) (lf 128657088397396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12544200348022960848916) (lf 66527500738601)) (node (node (lf 127004935774371) (lf 3342661) (lf 127004935774371) (lf 127004935774371)) (lf 15235375299) (lf 121510733373595) (lf 16980484331)))) (node (node (node (node (lf 40134926082057) (lf 69826438324303) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 3342673) (lf 101716168335525) (lf 101716168335525)) (lf 125908377182403) (lf 68725987057741)) (node (node (lf 954862087519273109) (lf 141303956185273) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228259887) (lf 3424627) (lf 4228259887) (lf 4228259887)) (lf 7969930299079227113608) (lf 8265145767599913156766)) (node (node (lf 4093878299) (lf 17249067257) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 125356405981236) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448519) (lf 128108474425509)) (node (node (lf 6644129827) (lf 3309861) (lf 6644129827) (lf 6644129827)) (node (lf 68723570860061) (lf 126458870415456) (lf 68723570860061) (lf 68723570860061)) (lf 122610110881991) (lf 16712016073))) (node (node (node (lf 647199) (lf 131407411994831) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 3391835) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687899719) (lf 123709890928845)) (node (node (lf 963857191877664914) (lf 8255266907) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040452263) (lf 3416479) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 141302345490649)) (node (node (lf 12684861589) (lf 3326211) (lf 12684861589) (lf 12684861589)) (node (lf 31339638497305) (lf 138550948364346) (lf 31339638497305) (lf 31339638497305)) (lf 114912858317001) (lf 61029808365607)) (node (node (lf 29140078370853) (lf 3211569) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135011022027194524) (lf 139653681234026) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 119311441666201) (lf 109412288176133265261412394))) (node (node (node (lf 82814444134824463330082835) (lf 17248919785) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361715875) (lf 3195235) (lf 129204361715875) (lf 129204361715875)) (lf 963883583378350274) (lf 69825498701915)) (node (node (lf 119307280490633) (lf 140754468831420) (lf 119307280490633) (lf 119307280490633)) (node (lf 11289668610479358230546) (lf 109961363914776) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 6241755211) (lf 6778806307)) (node (node (lf 10805829783) (lf 3326221) (lf 10805829783) (lf 10805829783)) (node (lf 1116994424494424216) (lf 123158724870216) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 5839151123) (lf 1071984270166999206)) (node (node (lf 810742502202319010) (lf 3277117) (lf 810742502202319010) (lf 810742502202319010)) (lf 5570601027) (lf 9150593986187843141784) (lf 1941613))) (node (node (node (lf 46732801187861) (lf 1007667) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 3391851) (lf 7315234853) (lf 7315234853)) (lf 119310502125765) (lf 123710025195727)) (node (node (lf 102815008792731) (lf 141304358887615) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 117659019165736) (lf 33538930286629) (lf 33538930286629)) (lf 14832738501) (lf 8634112179769926238370)) (node (node (lf 123705863954589) (lf 3408153) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399648939) (lf 119861129461846) (lf 103916399648939) (lf 103916399648939)) (lf 119311307415701) (lf 15638257893)) (node (node (lf 11745419427) (lf 3342663) (lf 11745419427) (lf 11745419427)) (lf 55530236715075) (lf 999920078253801626) (lf 130307900350669)))) (node (node (node (node (lf 11275534473) (lf 13503516619794991923246) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289447) (lf 3375445) (lf 128104984289447) (lf 128104984289447)) (lf 125908377247941) (lf 105180088500219139439820828)) (node (node (lf 1252017190694215698) (lf 140754200363192) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 7449468971) (lf 3252619) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443753096) (lf 1843297)) (node (node (lf 6241394717) (lf 141304224751841) (lf 6241394717) (lf 6241394717)) (node (lf 12819308695) (lf 138550545711156) (lf 12819308695) (lf 12819308695)) (lf 14966972619) (lf 128108474179749)) (node (node (lf 12013838499) (lf 3309863) (lf 12013838499) (lf 12013838499)) (node (lf 11658900734477227884572) (lf 139653010145376) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 122060287959190) (lf 9150634525732254580904))) (node (node (node (lf 1695919) (lf 140203773452495) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 3195229) (lf 58827831894059) (lf 58827831894059)) (lf 12027736546106405347394) (lf 139103322218653)) (node (node (lf 31337759301641) (lf 70926889492573) (lf 31337759301641) (lf 31337759301641)) (node (lf 167129056133164) (lf 3539325) (lf 167129056133164) (lf 167129056133164)) (lf 129207314784459) (lf 123709890961617)) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 1405154423310975000) (lf 1753174) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 15101206735) (lf 13208337187768711561254)) (node (node (lf 10773132750418941878306) (lf 3391797) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1432179320012783646) (lf 123709622493337) (lf 130307900334283))) (node (node (node (lf 10403111059) (lf 15906513073) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 3375461) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1035945575865442498) (lf 53332690001951)) (node (node (lf 7969714099905612644488) (lf 1153060608667254972) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148170899) (lf 123155503644696) (lf 12148170899) (lf 12148170899)) (lf 7315529805) (lf 7181459523)) (node (node (lf 12819095707) (lf 3260687) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399003) (lf 136352864600136) (lf 34638710399003) (lf 34638710399003)) (lf 1744981) (lf 1908841)) (node (node (lf 1026919682631073957) (lf 3309887) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 6644359235) (lf 51133398278171) (lf 68726792478797))) (node (node (node (lf 99516071190675) (lf 1666398938913718322) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 3195245) (lf 11611234469) (lf 11611234469)) (lf 114912455614601) (lf 140202833862871)) (node (node (lf 120409073885339) (lf 140754603065534) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782356) (lf 126455112319016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1695823) (lf 59930162520133)) (node (node (lf 123156108132508) (lf 3162395) (lf 123156108132508) (lf 123156108132508)) (node (lf 105015911276699) (lf 128657222615126) (lf 105015911276699) (lf 105015911276699)) (lf 120960776315028) (lf 16712016103)) (node (node (lf 1035923583082487970) (lf 3457353) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 55530505183301) (lf 53332555817045) (lf 16980484325))))) (node (node (node (node (node (lf 548883) (lf 139104127590605) (lf 548883) (lf 548883)) (node (lf 31338833174537) (lf 3260747) (lf 31338833174537) (lf 31338833174537)) (lf 11953940565910847266882) (lf 68725718605909)) (node (node (lf 99516339658901) (lf 206716776947816) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 3211631) (lf 15906250925) (lf 15906250925)) (lf 128107132035269) (lf 140202699612375)) (node (node (lf 837756402579759250) (lf 70927023841401) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 102266661453876) (lf 103916265447589) (lf 103916265447589)) (lf 5302214727) (lf 13134568226422340206660)) (node (node (lf 2885984291) (lf 3178785) (lf 2885984291) (lf 2885984291)) (node (lf 846779546229620890) (lf 125358956118106) (lf 846779546229620890) (lf 846779546229620890)) (lf 52232641470535) (lf 128108608430249))) (node (node (node (lf 630829) (lf 16040943791) (lf 630829) (lf 630829)) (node (lf 128104447385737) (lf 3539285) (lf 128104447385737) (lf 128104447385737)) (lf 1026937276964864197) (lf 139103322218715)) (node (node (lf 10671562903) (lf 8523849851) (lf 10671562903) (lf 10671562903)) (node (lf 11879702695) (lf 3473785) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 106390194929471084095471648)) (node (node (lf 10805813403) (lf 3187075) (lf 10805813403) (lf 10805813403)) (node (lf 12819161239) (lf 117660227125306) (lf 12819161239) (lf 12819161239)) (lf 8781650092566125297862) (lf 1062975421309026468)) (node (node (lf 12013887651) (lf 3162411) (lf 12013887651) (lf 12013887651)) (node (lf 139100906021021) (lf 139653278580836) (lf 139100906021021) (lf 139100906021021)) (lf 119311441764553) (lf 59930565173323))) (node (node (node (lf 3422724115) (lf 16040960209) (lf 3422724115) (lf 3422724115)) (node (lf 96218878664867) (lf 3318163) (lf 96218878664867) (lf 96218878664867)) (lf 118211393167559) (lf 9298167940976811344028)) (node (node (lf 10330428900450345598984) (lf 14020088513050138345532) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318457409704) (lf 3473791) (lf 97318457409704) (lf 97318457409704)) (lf 981897982156300482) (lf 9445746397716005126304)) (node (node (lf 2080595991) (lf 3211529) (lf 2080595991) (lf 2080595991)) (node (lf 12416524441) (lf 1917034) (lf 12416524441) (lf 12416524441)) (lf 1008921229322191048) (lf 131407277777095)) (node (node (lf 99517413499043) (lf 3211577) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 123709622395033) (lf 131407411765419))) (node (node (node (lf 29138736029715) (lf 1153052362330144944) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 3539301) (lf 3288703019) (lf 3288703019)) (lf 57729796874309) (lf 52232909938719)) (node (node (lf 1269787) (lf 69826438225983) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 138548666662936) (lf 12550824083) (lf 12550824083)) (lf 14027432139) (lf 15369789635)) (node (node (lf 8191210140627843104918) (lf 3195157) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550665770) (lf 123159530176596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1531274456545771588) (lf 66527500754985)) (node (node (lf 1324114368627269666) (lf 3195205) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 15235326147) (lf 104576584825607806998102042) (lf 13429720636300764741676)))) (node (node (node (node (lf 1597587) (lf 69826438324327) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 3457357) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907571876035) (lf 53332555767885)) (node (node (lf 810733705035423890) (lf 1693423836756508728) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8707709976289488486564) (lf 3482023) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668971721) (lf 140202699579599)) (node (node (lf 1286173) (lf 141304359002361) (lf 1286173) (lf 1286173)) (node (lf 846777897163571348) (lf 117659824472116) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449731143) (lf 13134568226422339960868)) (node (node (lf 3422871587) (lf 3359011) (lf 3422871587) (lf 3422871587)) (node (lf 33539064504349) (lf 138553095848026) (lf 33539064504349) (lf 33539064504349)) (lf 1540278906820018198) (lf 136904835899593))) (node (node (node (lf 1679533) (lf 17114718415) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 3473751) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 121510733455517)) (node (node (lf 118208171532435) (lf 8523833451) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 3219847) (lf 12819226795) (lf 12819226795)) (lf 12175328519692063703115) (lf 123710025212113)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (node (lf 104465954029718) (lf 126456320278586) (lf 104465954029718) (lf 104465954029718)) (lf 1513254010252525640) (lf 57731273482311)) (node (node (lf 29139809902627) (lf 3391789) (lf 29139809902627) (lf 29139809902627)) (node (lf 1135011022429913260) (lf 139653412798566) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 136904298930391) (lf 109412288176133265261609034))) (node (node (node (lf 5570224147) (lf 16040927409) (lf 5570224147) (lf 5570224147)) (node (lf 129204227498147) (lf 3440993) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 1826911)) (node (node (lf 119307280507029) (lf 141304224522429) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187603) (lf 98966247473176) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 6913040483)) (node (node (lf 6375596055) (lf 3244301) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280873) (lf 116561655005256) (lf 136901614280873) (lf 136901614280873)) (lf 5704933395) (lf 127008828350631)) (node (node (lf 125905692598437) (lf 3440955) (lf 125905692598437) (lf 125905692598437)) (lf 1597507) (lf 8265118743802991411352) (lf 1071986469458493610))) (node (node (node (lf 29139004497941) (lf 1153051262549885104) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 3457383) (lf 3288703013) (lf 3288703013)) (lf 12101532530700077023240) (lf 69825364418591)) (node (node (lf 10404224882845128286226) (lf 14093889002892771967038) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 1376296) (lf 33538661834789) (lf 33538661834789)) (lf 14027432133) (lf 15504007331)) (node (node (lf 1297054836638056472) (lf 3211543) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 94905178124557991190806554) (lf 136353669906516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1531274456545656852) (lf 57731139051561)) (node (node (lf 11745435815) (lf 3162439) (lf 11745435815) (lf 11745435815)) (lf 1017924579749298371) (lf 122610245001371) (lf 15906726093)))) (node (node (node (node (lf 145138219417609) (lf 69826438324271) (lf 145138219417609) (lf 145138219417609)) (node (lf 92919941079177) (lf 3162451) (lf 92919941079177) (lf 92919941079177)) (lf 117111747322053) (lf 68725987057693)) (node (node (lf 1237015) (lf 141303956054201) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 3473779) (lf 7449485359) (lf 7449485359)) (lf 8560226109437932765320) (lf 9371954918371161194654)) (node (node (lf 6241361947) (lf 141304358969569) (lf 6241361947) (lf 6241361947)) (node (lf 12416606375) (lf 126455917625396) (lf 12416606375) (lf 12416606375)) (lf 14966989007) (lf 130307497681093)) (node (node (lf 87650737709102135901454371) (lf 3162407) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570810925) (lf 128657893703776) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881943) (lf 16712016041))) (node (node (node (lf 148439304618014) (lf 131407411994799) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034107016) (lf 3440987) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 139103322218709)) (node (node (lf 1253401) (lf 8255266875) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 3441021) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 123710025179297)) (node (node (lf 14832345237) (lf 3350935) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119913) (lf 139650460008506) (lf 66524279119913) (lf 66524279119913)) (lf 14027448525) (lf 61029808136231)) (node (node (lf 55528357437477) (lf 3309873) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 138555109113976) (lf 1564735) (lf 1564735)) (lf 136903762043033) (lf 109412288167125515646877738))) (node (node (node (lf 10134659219) (lf 15906709713) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 3228003) (lf 129205167055019) (lf 129205167055019)) (lf 1035941177416278210) (lf 53332690034719)) (node (node (lf 119309428007061) (lf 140754468700348) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482931) (lf 116558433779736) (lf 1482931) (lf 1482931)) (lf 7315497035) (lf 7181492323)) (node (node (lf 12819112095) (lf 3162383) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 125357748158536) (lf 1531963) (lf 1531963)) (lf 6107586627) (lf 1044962122311188646)) (node (node (lf 1026915284316102818) (lf 3309885) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 6644342851) (lf 9150593986187708924056) (lf 68726792478821))) (node (node (node (lf 10182836931263069331474) (lf 811091) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315365933) (lf 3441003) (lf 7315365933) (lf 7315365933)) (lf 128106595147973) (lf 140202833862875)) (node (node (lf 120407194837147) (lf 141304358756543) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286613) (lf 119858042454056) (lf 33538930286613) (lf 33538930286613)) (lf 15906480325) (lf 1876069)) (node (node (lf 123705863954585) (lf 3424537) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399648923) (lf 123159664394326) (lf 103916399648923) (lf 103916399648923)) (lf 121510330671253) (lf 136904835916005)) (node (node (lf 127005338427555) (lf 3375433) (lf 127005338427555) (lf 127005338427555)) (lf 46734412128323) (lf 120960977551514) (lf 130307900350637)))) (node (node (node (node (lf 13423018121) (lf 13503584176538449985582) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160359) (lf 3391829) (lf 128105521160359) (lf 128105521160359)) (lf 954875284611965122) (lf 105181121531399715726983196)) (node (node (lf 1252047977422446610) (lf 140754200232120) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 4228243495) (lf 3375481) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 53332690051105)) (node (node (lf 4093878293) (lf 17249050849) (lf 4093878293) (lf 4093878293)) (node (lf 12416508055) (lf 139650057355316) (lf 12416508055) (lf 12416508055)) (lf 16040714443) (lf 130307497435301)) (node (node (lf 15235063971) (lf 3408169) (lf 15235063971) (lf 15235063971)) (node (lf 103916399665325) (lf 126459138850916) (lf 103916399665325) (lf 103916399665325)) (lf 118761685827734) (lf 1925227))) (node (node (node (lf 13825851550) (lf 140203773452463) (lf 13825851550) (lf 13825851550)) (node (lf 58827831861283) (lf 3277149) (lf 58827831861283) (lf 58827831861283)) (lf 12027736550504854511682) (lf 139103053717709)) (node (node (lf 18143619751945) (lf 68726792364093) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318524526761) (lf 3359103) (lf 97318524526761) (lf 97318524526761)) (lf 120410416439491) (lf 141302345474257)) (node (node (lf 2214846491) (lf 3514795) (lf 2214846491) (lf 2214846491)) (node (lf 1405189058262794264) (lf 1785946) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 123709085556937) (lf 13208364209916567142438)) (node (node (lf 10773348923201055662114) (lf 3424565) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 12819325103) (lf 136903762026697) (lf 130307900334251))) (node (node (node (lf 12013723795) (lf 17248886993) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064430763) (lf 3391845) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1646665) (lf 69825498701903)) (node (node (lf 7969822190145161576596) (lf 2089087) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1532083) (lf 125354526933016) (lf 1532083) (lf 1532083)) (lf 6241755205) (lf 7181459491)) (node (node (lf 14966579355) (lf 3293455) (lf 14966579355) (lf 14966579355)) (node (lf 33539064487979) (lf 138551887888456) (lf 33539064487979) (lf 33539064487979)) (lf 51132995625029) (lf 66527500755045)) (node (node (lf 1368103) (lf 3350935) (lf 1368103) (lf 1368103)) (lf 6644392003) (lf 104576584825608357357961290) (lf 68726792478765))) (node (node (node (lf 117108257235091) (lf 1859763) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 3244397) (lf 12684992683) (lf 12684992683)) (lf 128107668906183) (lf 123710025162911)) (node (node (lf 102815008776339) (lf 140754602934462) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363446580124630417428) (lf 128654135607336) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465227) (lf 59930162520101)) (node (node (lf 123156108132504) (lf 3195163) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015911211163) (lf 136353804124246) (lf 105015911211163) (lf 105015911211163)) (lf 118761551593620) (lf 15638257865)) (node (node (lf 1384489) (lf 3490121) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 53332555817037) (lf 15906676941))))) (node (node (node (node (node (lf 548899) (lf 139104127590573) (lf 548899) (lf 548899)) (node (lf 89462576903014139050622984) (lf 3293515) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11953940565911115702338) (lf 51133398294557)) (node (node (lf 117108525703317) (lf 1693423836756508728) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 3285391) (lf 12684992677) (lf 12684992677)) (lf 114912455598217) (lf 122610245099679)) (node (node (lf 981871590655615122) (lf 70927023841377) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 1474612) (lf 103916265447573) (lf 103916265447573)) (lf 6375989323) (lf 13134568226422340206628)) (node (node (lf 3422855203) (lf 3211553) (lf 3422855203) (lf 3422855203)) (node (lf 855786745484361882) (lf 126458467762266) (lf 855786745484361882) (lf 855786745484361882)) (lf 47834326425623) (lf 16712016101))) (node (node (node (lf 147339658756124) (lf 17114718439) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222793) (lf 3359063) (lf 101716705222793) (lf 101716705222793)) (lf 1630279) (lf 123709890977949)) (node (node (lf 118208171548823) (lf 8389615723) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 3506553) (lf 12819243183) (lf 12819243183)) (lf 58829979607107) (lf 12987084341976450596896)) (node (node (lf 10537361557) (lf 3195139) (lf 10537361557) (lf 10537361557)) (node (lf 104465954128038) (lf 119859250413626) (lf 104465954128038) (lf 104465954128038)) (lf 1712209) (lf 1062977070777794724)) (node (node (lf 15235113123) (lf 3195179) (lf 15235113123) (lf 15235113123)) (node (lf 139100905971885) (lf 128658296356966) (lf 139100905971885) (lf 139100905971885)) (lf 136903762043093) (lf 59930565173291))) (node (node (node (lf 5570207763) (lf 16040960177) (lf 5570207763) (lf 5570207763)) (node (lf 102816082665643) (lf 3342687) (lf 102816082665643) (lf 102816082665643)) (lf 127007486189767) (lf 9298167940976811278492)) (node (node (lf 10330428900450345582600) (lf 14020102025498287898684) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466419) (lf 3506559) (lf 1466419) (lf 1466419)) (lf 1053955576194228418) (lf 9445746397715736690848)) (node (node (lf 4228112411) (lf 3227913) (lf 4228112411) (lf 4228112411)) (node (lf 16711622825) (lf 2031736) (lf 16711622825) (lf 16711622825)) (lf 5839167571) (lf 128108608413863)) (node (node (lf 125905692565667) (lf 3227961) (lf 125905692565667) (lf 125905692565667)) (lf 17114325167) (lf 136904298930329) (lf 129207851638955))) (node (node (node (lf 46730922074131) (lf 1071986469257216176) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 3359079) (lf 3020251173) (lf 3020251173)) (lf 12101532530700077023300) (lf 69825364451407)) (node (node (lf 50031738724379) (lf 14093889002893577404510) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 139648178307096) (lf 1482805) (lf 1482805)) (lf 13758980293) (lf 15369789603)) (node (node (lf 1318945) (lf 3227925) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550665754) (lf 125358553464916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1531274456545771540) (lf 57731273269289)) (node (node (lf 96218610196643) (lf 3227973) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 122610379350219) (lf 13429788191944845393964)))) (node (node (node (node (lf 1597603) (lf 61030076833871) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 3178833) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747289283) (lf 68725987057749)) (node (node (lf 954848893111279762) (lf 1693423836756508728) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1433647) (lf 3359091) (lf 1433647) (lf 1433647)) (lf 119311039013001) (lf 140202699579551)) (node (node (lf 2214830107) (lf 17249067261) (lf 2214830107) (lf 2214830107)) (node (lf 828761849185206420) (lf 119858847760436) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449862223) (lf 130307766132963)) (node (node (lf 6644097059) (lf 3178789) (lf 6644097059) (lf 6644097059)) (node (lf 68723570860085) (lf 139652607492186) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755446259734) (lf 136904835899561))) (node (node (node (lf 13691617436) (lf 17114718383) (lf 13691617436) (lf 13691617436)) (node (lf 8560081976655523119240) (lf 3490135) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834058006599) (lf 139103053766861)) (node (node (lf 14429642899) (lf 8523833435) (lf 14429642899) (lf 14429642899)) (node (lf 16040452267) (lf 3375485) (lf 16040452267) (lf 16040452267)) (lf 12175328519692063694914) (lf 141302345490653)) (node (node (lf 12684894365) (lf 3260675) (lf 12684894365) (lf 12684894365)) (node (lf 104465551376534) (lf 128655343566906) (lf 104465551376534) (lf 104465551376534)) (lf 1513262256791076940) (lf 61029942616135)) (node (node (lf 55528088969251) (lf 3522861) (lf 55528088969251) (lf 55528088969251)) (node (lf 1135011022429913244) (lf 136355146301546) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 123709622509721) (lf 109412288176133265261609002))) (node (node (node (lf 3422773267) (lf 17248936145) (lf 3422773267) (lf 3422773267)) (node (lf 129205167038635) (lf 3490145) (lf 129205167038635) (lf 129205167038635)) (lf 127008023044291) (lf 53332690034775)) (node (node (lf 119309428007063) (lf 139104127525053) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840803) (lf 102264782405656) (lf 3959840803) (lf 3959840803)) (lf 5436448843) (lf 7181475939)) (node (node (lf 6375858207) (lf 3260685) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280857) (lf 117661166649416) (lf 136901614280857) (lf 136901614280857)) (lf 6107619411) (lf 131407143297191)) (node (node (lf 125906229469349) (lf 3506491) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 9150593986187843240088) (lf 1062978719843958954))) (node (node (node (lf 46731190542357) (lf 1007715) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315267629) (lf 3309929) (lf 7315267629) (lf 7315267629)) (lf 12101532530700077006856) (lf 105784551419033653416149022)) (node (node (lf 10404368998033204142098) (lf 14093884496544365527102) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834773) (lf 109962437656616) (lf 33538661834773) (lf 33538661834773)) (lf 14832771277) (lf 15772442819)) (node (node (lf 1297089471455674396) (lf 3227927) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 105016045559979) (lf 138552693194836) (lf 105016045559979) (lf 105016045559979)) (lf 121510599237829) (lf 66527500509225)) (node (node (lf 127005338443943) (lf 3211591) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 122060556427466) (lf 15906726061)))) (node (node (node (node (lf 145140366901257) (lf 69826438291535) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104447402149) (lf 3195219) (lf 128104447402149) (lf 128104447402149)) (lf 125907840344261) (lf 68725718556749)) (node (node (lf 47830433718291) (lf 136904835801273) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 3506547) (lf 3154468903) (lf 3154468903)) (lf 8560262138234951729288) (lf 9371954918371161129118)) (node (node (lf 2214830101) (lf 17249067233) (lf 2214830101) (lf 2214830101)) (node (lf 12416606359) (lf 128654940913716) (lf 12416606359) (lf 12416606359)) (lf 16040730831) (lf 125909316706469)) (node (node (lf 11208532131) (lf 3211559) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810909) (lf 136354475212896) (lf 68723570810909) (lf 68723570810909)) (lf 122609976533143) (lf 15638012073))) (node (node (node (lf 1433759) (lf 140203773485263) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 3490139) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 123709890928797)) (node (node (lf 18143619768341) (lf 8255135803) (lf 18143619768341) (lf 18143619768341)) (node (lf 8781505959783715651750) (lf 3473789) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 141302345490641)) (node (node (lf 14832607389) (lf 3416479) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119897) (lf 1638472) (lf 66524279119897) (lf 66524279119897)) (lf 123709085573321) (lf 13208364209916567371846)) (node (node (lf 55528894308389) (lf 3277107) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705583) (lf 139654620758136) (lf 69823216705583) (lf 69823216705583)) (lf 123709622493385) (lf 109412288176132714901618730))) (node (node (node (lf 10403094675) (lf 17248919761) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 3260771) (lf 129205167022243) (lf 129205167022243)) (lf 1035945575462789314) (lf 53332690001999)) (node (node (lf 101715631349897) (lf 1153060608667254972) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550840499) (lf 117657945423896) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 6913024067)) (node (node (lf 14966595743) (lf 3211535) (lf 14966595743) (lf 14966595743)) (node (lf 34638710399027) (lf 126457259802696) (lf 34638710399027) (lf 34638710399027)) (lf 6107586579) (lf 1071984270166769830)) (node (node (lf 1026919682362613922) (lf 3162431) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 5033746499) (lf 1794139) (lf 59930565189709))) (node (node (node (lf 10182981046451145187346) (lf 811059) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 90673421238059478307651620) (lf 3457387) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 110514274869385) (lf 123710025195679)) (node (node (lf 102814874558611) (lf 140203773386943) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661720085) (lf 123156577386536) (lf 33538661720085) (lf 33538661720085)) (lf 15906611405) (lf 59930430972003)) (node (node (lf 123705863938201) (lf 3490073) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399583387) (lf 125358687682646) (lf 103916399583387) (lf 103916399583387)) (lf 120960776315076) (lf 128108608659657)) (node (node (lf 15503515811) (lf 3408201) (lf 15503515811) (lf 15503515811)) (lf 55531042021443) (lf 122060489179290) (lf 139104127639757)))) (node (node (node (node (lf 13423149193) (lf 16040943847) (lf 13423149193) (lf 13423149193)) (node (lf 101716705222821) (lf 3424597) (lf 101716705222821) (lf 101716705222821)) (lf 1026932878649893058) (lf 105181121531399715726917660)) (node (node (lf 87421443301523) (lf 136904768684216) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 3408249) (lf 7449468967) (lf 7449468967)) (lf 58829040083011) (lf 53332555735073)) (node (node (lf 6241361941) (lf 17249018081) (lf 6241361941) (lf 6241361941)) (node (lf 12819259559) (lf 1523770) (lf 12819259559) (lf 12819259559)) (lf 14966972615) (lf 1062977070778040516)) (node (node (lf 11476983971) (lf 3424553) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665309) (lf 128658162139236) (lf 103916399665309) (lf 103916399665309)) (lf 999917878962077846) (lf 61030211084387))) (node (node (node (lf 1204243) (lf 9372022478413690945710) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 3293533) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 113812943986883) (lf 139103053717661)) (node (node (lf 84626873552489231146975240) (lf 14020102025499227553884) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11879702701) (lf 3383707) (lf 11879702701) (lf 11879702701)) (lf 129206509461699) (lf 9445746397716005191888)) (node (node (lf 2214846487) (lf 3547567) (lf 2214846487) (lf 2214846487)) (node (lf 12416622761) (lf 1835104) (lf 12416622761) (lf 12416622761)) (lf 14027432137) (lf 13208364209366475784230)) (node (node (lf 95119098552483) (lf 3473717) (lf 95119098552483) (lf 95119098552483)) (lf 12819325087) (lf 119311307448473) (lf 130307900137643))) (node (node (node (lf 12013756563) (lf 17248886961) (lf 12013756563) (lf 12013756563)) (node (lf 1053944578930204834) (lf 3424613) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120453701) (lf 69825498701855)) (node (node (lf 7969822186296669536392) (lf 70927023726687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466531) (lf 126454038577176) (lf 1466531) (lf 1466531)) (lf 7315497029) (lf 106993846205060452603936802)) (node (node (lf 12819095703) (lf 3326223) (lf 12819095703) (lf 12819095703)) (node (lf 33539064487963) (lf 139651399532616) (lf 33539064487963) (lf 33539064487963)) (lf 51132995624981) (lf 57731273498697)) (node (node (lf 56627600613411) (lf 3547567) (lf 56627600613411) (lf 56627600613411)) (lf 97322144410151951708749891) (lf 104576584825608357357961242) (lf 68726792429645))) (node (node (node (lf 99516339626131) (lf 1851570) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 3309933) (lf 15906218155) (lf 15906218155)) (lf 119310502125705) (lf 140202833862863)) (node (node (lf 120407194820755) (lf 1153061708313116862) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464594523139899412) (lf 136350717116456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436465223) (lf 55531981545509)) (node (node (lf 123156108116120) (lf 3244315) (lf 123156108116120) (lf 123156108116120)) (node (lf 855787295844221098) (lf 138552827412566) (lf 855787295844221098) (lf 855787295844221098)) (lf 120960574849172) (lf 15638257833)) (node (node (lf 31338833174565) (lf 3162443) (lf 31338833174565) (lf 31338833174565)) (lf 55531042086981) (lf 68725987057755) (lf 15906676909))))) (node (node (node (node (node (lf 141841429446674) (lf 9298226494919463764140) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347826477860678582308) (lf 3342667) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 112713432342723) (lf 68725718605901)) (node (node (lf 117110136316053) (lf 206716776947768) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 3309935) (lf 15906218149) (lf 15906218149)) (lf 128107668906181) (lf 140202699612367)) (node (node (lf 981886983952629915) (lf 70927023808609) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996881045) (lf 109963242962996) (lf 103915996881045) (lf 103915996881045)) (lf 7449731147) (lf 13134550210374361710628)) (node (node (lf 6644080675) (lf 3277089) (lf 6644080675) (lf 6644080675)) (node (lf 1548349) (lf 128657491050586) (lf 1548349) (lf 1548349)) (lf 1540282755446358086) (lf 15638241481))) (node (node (node (lf 1417373) (lf 16040911055) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 3408215) (lf 128105521225897) (lf 128105521225897)) (lf 43435608825923) (lf 121510733455565)) (node (node (lf 14429659287) (lf 8389615707) (lf 14429659287) (lf 14429659287)) (node (lf 16040468655) (lf 3539321) (lf 16040468655) (lf 16040468655)) (lf 12175256455500821782594) (lf 12987084341976316379168)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (node (lf 104465954128022) (lf 123157785346106) (lf 104465954128022) (lf 104465954128022)) (lf 53331750412361) (lf 1892455)) (node (node (lf 8338730055520019054755) (lf 3244331) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100905971869) (lf 136354877866086) (lf 139100905971869) (lf 139100905971869)) (lf 119311441764505) (lf 61030076801099))) (node (node (node (lf 1812127763) (lf 17248936169) (lf 1812127763) (lf 1812127763)) (node (lf 129204361732267) (lf 3375457) (lf 129204361732267) (lf 129204361732267)) (lf 127008023060679) (lf 9298154428528259072156)) (node (node (lf 88520954929301) (lf 141304224653533) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 3539327) (lf 3959857203) (lf 3959857203)) (lf 1053962173398221003) (lf 9445746396616225063072)) (node (node (lf 6375596059) (lf 3178765) (lf 6375596059) (lf 6375596059)) (node (lf 16711622809) (lf 2064508) (lf 16711622809) (lf 16711622809)) (lf 6107603027) (lf 131407143526599)) (node (node (lf 125906229436579) (lf 3359035) (lf 125906229436579) (lf 125906229436579)) (lf 17114325151) (lf 136903761928345) (lf 1071986469458690250))) (node (node (node (lf 46731190509587) (lf 1153052362329948336) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009387) (lf 3408231) (lf 4094009387) (lf 4094009387)) (lf 12101424440460528091144) (lf 69825364451359)) (node (node (lf 50031738740763) (lf 14093889002893577404478) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286643) (lf 98967321215016) (lf 33538930286643) (lf 33538930286643)) (lf 14832738507) (lf 15772475619)) (node (node (lf 53328528793625) (lf 3277077) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124558541550600218) (lf 126458065109076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1531270608053633044) (lf 66527500738633)) (node (node (lf 11342766243) (lf 3293509) (lf 11342766243) (lf 11342766243)) (lf 15235342531) (lf 122610379350171) (lf 15906726117)))) (node (node (node (node (lf 13020446866) (lf 61030076833839) (lf 13020446866) (lf 13020446866)) (node (lf 97318121824421) (lf 3211601) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 53332555767837)) (node (node (lf 954862087519248530) (lf 141303956185305) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288719399) (lf 3391859) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769540) (lf 9371954918371161194702)) (node (node (lf 1946378261) (lf 141304359002337) (lf 1946378261) (lf 1946378261)) (node (lf 846776247694688404) (lf 123157382692916) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448523) (lf 128108474425541)) (node (node (lf 3422904355) (lf 3227941) (lf 3422904355) (lf 3422904355)) (node (lf 68723570860077) (lf 125359358771296) (lf 68723570860077) (lf 68723570860077)) (lf 12617996332616565440534) (lf 128108474212521))) (node (node (node (lf 385055) (lf 140203773485287) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 3359067) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151028807) (lf 139103053766813)) (node (node (lf 14429708439) (lf 8523833403) (lf 14429708439) (lf 14429708439)) (node (lf 12819226791) (lf 3391869) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 123710025179345)) (node (node (lf 14832378013) (lf 3293443) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (lf 1513262256791076936) (lf 61029808365639)) (node (node (lf 55528894275619) (lf 3178801) (lf 55528894275619) (lf 55528894275619)) (node (lf 1135011022429847708) (lf 138554169589866) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 136903762043081) (lf 109411845445267746617638954))) (node (node (node (lf 5570256915) (lf 17248936113) (lf 5570256915) (lf 5570256915)) (node (lf 102816082649251) (lf 3514795) (lf 102816082649251) (lf 102816082649251)) (lf 127008023109831) (lf 53332690034767)) (node (node (lf 101715631349909) (lf 140754468831452) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840787) (lf 1245208) (lf 3959840787) (lf 3959840787)) (lf 5167996997) (lf 6778806339)) (node (node (lf 10805829787) (lf 3293453) (lf 10805829787) (lf 10805829787)) (node (lf 136901614182553) (lf 119860189937736) (lf 136901614182553) (lf 136901614182553)) (lf 5839151171) (lf 1071984270166999238)) (node (node (lf 125906229502117) (lf 3522875) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 9150562459341049888920) (lf 1071985919098699946))) (node (node (node (lf 46732801155093) (lf 1007699) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 3359083) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 123710025195735)) (node (node (lf 87421711769747) (lf 141304358887647) (lf 87421711769747) (lf 87421711769747)) (node (lf 29140480991253) (lf 116559507521576) (lf 29140480991253) (lf 29140480991253)) (lf 15906513101) (lf 15772442787)) (node (node (lf 88521357631641) (lf 3277079) (lf 88521357631641) (lf 88521357631641)) (node (lf 105016045559963) (lf 139652204838996) (lf 105016045559963) (lf 105016045559963)) (lf 121510599237781) (lf 13282196222757368004680)) (node (node (lf 15503532199) (lf 3227975) (lf 15503532199) (lf 15503532199)) (lf 46734143692867) (lf 122060556427418) (lf 139104127639781)))) (node (node (node (node (lf 110512261243017) (lf 69826438291503) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222823) (lf 3277139) (lf 101716705222823) (lf 101716705222823)) (lf 125908377215173) (lf 68725718556701)) (node (node (lf 47830836387863) (lf 140754200363224) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243499) (lf 3539315) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769480) (lf 9371954918370892693662)) (node (node (lf 4093911069) (lf 17249050873) (lf 4093911069) (lf 4093911069)) (node (lf 12819308711) (lf 136351522422836) (lf 12819308711) (lf 12819308711)) (lf 13893198023) (lf 130307766132933)) (node (node (lf 11476967587) (lf 3227943) (lf 11476967587) (lf 11476967587)) (node (lf 11658617006051033448476) (lf 138553498501216) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 122060287959238) (lf 136904835670185))) (node (node (node (lf 1695903) (lf 140203773485231) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 3178845) (lf 58827831877675) (lf 58827831877675)) (lf 12027664488512367419458) (lf 139103322218701)) (node (node (lf 18143619768329) (lf 2072701) (lf 18143619768329) (lf 18143619768329)) (node (lf 26941189365801) (lf 3506557) (lf 26941189365801) (lf 26941189365801)) (lf 129206375243971) (lf 141302345490593)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279021593) (lf 1736788) (lf 66524279021593) (lf 66524279021593)) (lf 14027448521) (lf 13208364209916567371814)) (node (node (lf 55528894341157) (lf 3375413) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705567) (lf 139654889193596) (lf 69823216705567) (lf 69823216705567)) (lf 136904298930389) (lf 131407546245291))) (node (node (node (lf 12013707411) (lf 17248919729) (lf 12013707411) (lf 12013707411)) (node (lf 837765199746654370) (lf 3309923) (lf 837765199746654370) (lf 837765199746654370)) (lf 1035945575865450695) (lf 69825498701911)) (node (node (lf 6789122479188201341064) (lf 139104060407996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170915) (lf 119856968712216) (lf 12148170915) (lf 12148170915)) (lf 6241787981) (lf 6913024035)) (node (node (lf 10671579287) (lf 3244303) (lf 10671579287) (lf 10671579287)) (node (lf 34638710399019) (lf 128656283091016) (lf 34638710399019) (lf 34638710399019)) (lf 102157552558725185994768402) (lf 1071983720075411622)) (node (node (lf 1026919682631049378) (lf 3277119) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5570617411) (lf 52233044189259) (lf 59930565189677))) (node (node (node (lf 86321931657363) (lf 679987) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 3178861) (lf 11879686315) (lf 11879686315)) (lf 119311039013063) (lf 123710025162959)) (node (node (lf 120407060603027) (lf 140754603065566) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782372) (lf 125355600674856) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8707854109071898132676) (lf 57731139264549)) (node (node (lf 88521290514584) (lf 3522841) (lf 88521290514584) (lf 88521290514584)) (node (lf 105015911276715) (lf 126458199326806) (lf 105015911276715) (lf 105015911276715)) (lf 990910679573102740) (lf 128108608659625)) (node (node (lf 15503581351) (lf 3424585) (lf 15503581351) (lf 15503581351)) (lf 46734412161093) (lf 1810525) (lf 139104127639725)))) (node (node (node (node (lf 368669) (lf 17114718443) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 3473749) (lf 97318121808009) (lf 97318121808009)) (lf 1026937276696404162) (lf 123709890978005)) (node (node (lf 10268893331) (lf 1153058409375531192) (lf 10268893331) (lf 10268893331)) (node (lf 7449600047) (lf 3424633) (lf 7449600047) (lf 7449600047)) (lf 58829979623499) (lf 12987084341976450695248)) (node (node (lf 6241624093) (lf 1157564759124410592) (lf 6241624093) (lf 6241624093)) (node (lf 12819259543) (lf 109963645616186) (lf 12819259543) (lf 12819259543)) (lf 16040714439) (lf 1062977070778040484)) (node (node (lf 12013854883) (lf 3457321) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021045) (lf 136354743648356) (lf 139100906021045) (lf 139100906021045)) (lf 122060220711062) (lf 61030211084363))) (node (node (node (lf 1543675923) (lf 16040960233) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 3342685) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118210990497987) (lf 9298167940976811344076)) (node (node (lf 10330428900450345598996) (lf 14020102025499227553852) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11879702697) (lf 3408255) (lf 11879702697) (lf 11879702697)) (lf 129207314800843) (lf 8302034753247350751392)) (node (node (lf 4228128799) (lf 3383707) (lf 4228128799) (lf 4228128799)) (node (lf 12416622745) (lf 1867876) (lf 12416622745) (lf 12416622745)) (lf 15101206733) (lf 128108608643271)) (node (node (lf 99517145063587) (lf 3506485) (lf 99517145063587) (lf 99517145063587)) (lf 17114325179) (lf 136903762026649) (lf 131407411962059))) (node (node (node (lf 801725406134829203) (lf 17248690353) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1053944579064422562) (lf 3457381) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 40136939708425) (lf 52232909938767)) (node (node (lf 7969822190145161576584) (lf 70927023726655) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1466515) (lf 128653061865496) (lf 1466515) (lf 1466515)) (lf 7315628109) (lf 15504023779)) (node (node (lf 14966579351) (lf 3391763) (lf 14966579351) (lf 14966579351)) (node (lf 34638576115755) (lf 117661971955796) (lf 34638576115755) (lf 34638576115755)) (lf 46734814781461) (lf 57731273498665)) (node (node (lf 56628003282983) (lf 3490115) (lf 56628003282983) (lf 56628003282983)) (lf 13356277955) (lf 104576584825608357357895706) (lf 68726792429613))) (node (node (node (lf 117108525670547) (lf 2039929) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 3342701) (lf 11879686309) (lf 11879686309)) (lf 128106595147913) (lf 140202833862815)) (node (node (lf 120409073901723) (lf 140203706269886) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608667668) (lf 138549740404776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6376005711) (lf 59930430971973)) (node (node (lf 1335331) (lf 3277083) (lf 1335331) (lf 1335331)) (node (lf 855787295844221082) (lf 139652339056726) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573102740) (lf 136904835915977)) (node (node (lf 22542605918217) (lf 3195211) (lf 22542605918217) (lf 22542605918217)) (lf 11953868503918762827842) (lf 53332555816989) (lf 16980484301))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc44b49fb927627ea64dc7ef11a1326621a85870a1a1cd264bc58711da32565148aa11581324e22387529923255c4f7ca9913dd323e3698878991b153432f84350b0d322e21287349913168c2cd4c87927e321654d888899072224640cc37137131fe0198953124626bc15c4c7d85a60d041944c7b923a225a63cc2c7071a0bda63bc903110931d64db8c73957a2992638c4f1005931be1fd870698db1b2c3824c6b9226171444d4c4f89ce313a634c5a50b31319e4fe8aa913c13196390871f09e61ff40164c638e421c7c279841a98c3147c6294c5f9076147c01d4c5d84aa1f3a62dc81d0f9d316648188e698ab1b343e987aa94df2af45374c53856600ea622c91111ed30fe36687b497c713a413e802c8f6f1edc5c988a511562e5c5cc8c3f17c6314c6228c3f0f6e2e4c4558b99114a2e5c4588b8107460e840168c550be212c462bcc4911fd31563db8b93114a2e5c6298c4511562e641b7890d11f9314e3db8b93114a2e5c4558b9911622e046228c2d078230d2622c7b7172622ac5cc8c4511622e04628c82d1859311661f87b7172622ac5cc88a5172e22c45c08c4511e2312428d85f106de234a627c4e9119d31361b985ee988b1edc5c988ab173222946218b96987f1edc5c988ab173222945cb88b1170218b4317802d074230fc6248c4d188a23ea626cc2d0bce312e122838098930f0c623c3c1007531163db8b93114a2e5c455890d173130fe61f82e305c2003c3db8b9311622e044528b9711562e6434384bb0bea0de4621c90d11f530fe3db8b93114a2e5c4588b810c5a18bc01683a111562e6461f837d04fa303a61fc7b7172622c45c088ab17320f0c1e0803b185a30fa620c6e510f930fe4528b9711562e6461ec90d187720ac47b4c3994b630de5588a9c98532a2c5354bd597aa001a601c0610ac92fe60d487228f6f1edc61b8b988f6f30a45cb87b717f2094c12a824d115a300c5c084c1097e12e4007803b005a0404171862f186130de6148b9717f21edc3e18253186e0f0c01d8519121a23da61bcbf90f6e30a45cb87c3186b243447c4c298f6e2fe41298255049a228c4538b991702130425f84b9001e00ec0168c2902020b8c1e18c33826a0dfa618c37f02c217ba614c7b717f2094c12a88a3114e2e645c084c1185a003c612c1010bdd307649c8a5e982721bc600c3fb0ac52ffe60e8a248f6f2fe4129824d0f6e2ffc5cc88a3115a2e5c5c080ff020203e401d8bf50fea00b43e3862d0a4217b25ffc7b717f2094c1268c01172e229c5c080ff020203e46168bff17ea00b42f684f50f8d30063db8bf906f630923dbc7b70bea2e044538b970fd2304c3db85f5170222b45cc88a7181e2e5a3dbcc1317f2094c1268c01170222b44538b99172e30a43db8c2f8fd21f1a3dbc7b711de2342614c87b0f762344479837e980317cc6168b9911462e5c600862f0059304e5fc825306ea304c5cc8c29172e229c5c085f5185b1a24615c687007530a66098b9917f20db46124c278dce21f2612c90d103e23e2611c925000d307649f8a1897db001c0db8bec98272fe41ba824d114622b45cb8b810746308a600c62d0be52fe65fc8c0110f60e0c6098c1d1732228c4568b9717020e8c1d08c238be6307e316802c983b304c5fc8c0110f60e0c1c283c307822ffc01d87cb18422e5c4538b810d0e17d2609cbf9180221ec1c1838518062e641e183c1007612cc25f8c1c98032fe46008b9918462ffc3e78c1f07060e0417082e31826003a60fcc011732308c5ff87cf0f922fe46108c1f172e229c5c084bf00760f0460a8384984730045cc8bf907860e041c282e105c6003c60f87cd18422e5c4538b810d1217d2610c3a30fe9307e26084b7183b2e044538b9718370e8c60cc3a1005930065fc88a3115a2e5c5c08c010982300c1c18c1585c2301e171800e9807228c5cb83a3180d30063e687f50c5e17ca5fccc01024e2fe407f810117ea30445ff8b991146301c5cb87f5180530463e487cf0512302e274802c97f330040938b811816229c5fc4c019802040407a8b81115a229c5cc8b970fea303e48688d098032fd460a80ff01f2300400782e106fa303c3e487cf0fea12fc5cb803b1146304260acc15020a04a45c088a7172e305e3f488d6982b2e044538b97115a2e645fa80f10fea3032600c0ff01f22fdc26087f50f9e2e5c4518c009827130425e8b81007622b4608c3c11731303e0ac82b3007620d428d8b991806228c4568b97170203e43fa4c0b9702229c5cb8c03024e0e8401684e71815303640f87c898172e044538b97115a2e64604c90d119d301e45188ad172e2e041d08c05897200b2601c7cd0f961bb4377800f020203ec5c088ad18032e645ffc837106a00ea5fec95517f70094493894897f31fd45cb49219242001a5fbc6ed09821f325fac6ed17e71bbc0074bf180e22fbe0038bed804a2484554894697d72aa44904be797ce254a5f4c80100592f9e5548a0c97cb299439a4be3921a234a3fac7f70fea00b25f0c4bf17bf1a1c2f64bdd90f62f0a5edc4470b2d2f661fd8b5097af12ec1f54bd580662494555895497a725540194bd1917a2f3e49b8ab2979b2a345e5cabd15352f261f183e10f8d2f1e1a180de978b029c2cd4bc383de1d4a5e0c74b06592efe040857a977b021c2bd4bbb839a1c825dcc1250059) (ReplayFast.packedGroup 6 0x1fe46074e9980662564542898702d529365278a4c9c57002c0808e2a9d2f10443a1c71d0e860faa74ac4251d27024c2c64e899d121a82748c38711813a3e454838d11813a363b088829d170efc47c4e899afe291a743c75911052fae0038beb13053a1616a837e9d0736344604e819b1a239273fc6a1118239f66788a489cf70d1c06f4e798da61cd273bc2db06f939d61d988f89c8310947204e6f80c239ba739c081061d39c60538dac9cdf0fb42bd4e6d9ca221f2735c1b518d939a60da87069ccf1f041c24e658b663652731ca9b110539863e88702992332440194e5f8b5e227272ec06f05f524d643c8737126a2a3a72dcac114d32a845344e5980de37a44444e578dce1f1a72ac0a701bd394e3fc871e819b034c066805e9ca3002400586f09c9f289c5588a8e97ff151421883fb0b0e2ffc2b14e4d85a6392e36f887c9b03360471d4e49866e2892723cd7f153528963b68888927728b449d8888927f24fc0498a250b11391640488649c8715142b14e4190121cd271fc345065138f61a588989c7715142b24e3982ce1a9271bca9d111138d66d587049c6730e43824bcd90f22f344444e3183ea1d5a717c1f50ea538b631188d29c5713142fa4e298de221f2713c4311c4b202c39a4e238cae2392710cd4911852f3e5e78a5c9c130d047044e1f8eb6220a70ec4310e71386e40587369c330fe43814e178a9e248270ac91b119d384e169830c9c23246c46c4e0f85a60c3a706c8a51c171f4c45f4e0985a60c22703c60f1c0b15242a58bee9c071b343ea83fd0e0538063bc89171131308e1a0830c97fb245c467492595562492493c92707ea308a4cbcbfd006524ae01989571256265c0f04dff8f6a1eb426984a69bfb01ac17c4d0780de341a6fdc1db0e6d37e63c1874e928f251c0124df7866a221a5e8cbd1153d37d62a28df380de15926f8c76707f61c0a6f7ca9d110537b6165892092470fb42494921924624826f5c4310b0d37a65528cd10ac9379e5598937926e2a7c4434de580de0be26f1c3fb1bc31c0c52f8562950f00cc40c895b14862a1a6efc237047617742ed80e501d23776252849f17dd27f655489fc875b0f84272842087570eb401383aa9bb7065418d830c9bb3234c468863d17d1375e36586cd174e20745d64dd583de08c26e9c4ef09d61c726e8c82903e61d426e7cc4f0985367e2278d9e9b9b13d40168639100d372e278841a9b9311343a7859f1052209c6e3c0af007537165c785ab16e9370e27884209b8320a44344dbf8dbe1c826dec3311b7700440624db996fe16945b74db79b6e2d543b58af89b6f1d743af8aec9b6b166423b859e983f18bc60f4db3905614dc4344db18b861b126c3c4450e9d26e66c389b89b5f15043634dad8b4e166a61bcc37111127063bd8750927b270449e88849b5730e44414da98a82125a6d3c2bf10d1369643582a710c1368e5608da19a36220a4fcca8b13f1367e413874e99c7338c4dc4d9d8fa21c726cdc1db0ead36666618a9c927724ec5524d97850a00b26cac34d1135364e661856a9b23076c1944d8f917a363665c8aac9b17207c6224d898f2222726c3cab11335361632b8d3f1b0732542c34a29954228a26c0cbff0b0d35fe55e8a249afb31cc52c4d7b80660ee44ac8a8513ad35e60e687890e3d35de4008d75874a23426b9c4310e6935c6370887c9adf1fa431188d49adb07343c48d6b8dc21f9c38f4d2b92d22aa44c144ff89fe34aa49ec93d154d25765228933806624cc4ae4d69871a0d926b3cd5111c935965328abd13e5358e43d87c89ac304042fa4d5f94362ac45244d5d90ee159a6adc3df08a5356640a88e49aaf0d0444e4d5582020e126a9c7fb0059268649e89a0933b2a844ce4d51997229626a7c3450f2622726a6c4170e392fa63ff8be89a972f3c4dd4d49979e28726a3c6cb0e69351636587389a8707bc3a84d4185b60efc1bf4d3f8cae23a269ec51f10d134ee41c88f69a73111c3a74d379a5225c269ac2af007534ce1a0889a9a6319e447d4d2f920e196c696c6a51a5714044724d29956226e2693c7611111349633785989a471e4c44c4a5b9562296a690caa512eb293c4ba4d1f8f22225a39ec80b0e79347620985749a3724dc54f4979955225e268cc8e90a1a239a68bc03301da25544bdcaab12f534562c3850b11c9344e1cf837e9a230b6c1934d0f8cfa30f2686caa318521cda685c785112d342620c802c9a0f15142b34d0585a60d04193499f937a082449cc939133d340e3408d01897e17d267fc2db06fd33f6206857499f720140164cf9904a23e267bc44d0b3d33d64608cf3953a33c65588aae99df169444e4ced8b4a226a675c779112d33a63c98cc0926b24d45334ce7920e19444744ce58b4219e42cc4ce3926a338654e888699bf13042fa4cdd8c3e17ba66dc93d1381336641288f699af20b401d4cd5953a2ac44dc82fa99a70b4c19e832899a324ec5104ccf8ace297e52f8a8b143d33362b38ccb85f633265108cc7949e26fa662c9f519872ac450d4cc18696227265fcc1d137932f62d58c7a99772a6c65ccabd157532de39a8cb598e62a6a659c6830b3d32c62fe88c0995f2a8c4464cad885e1cd2655c9f915162a8a654cabb127e2a6c4434ca79532265a652c7851131328e1b189c7927e271a650c7f911a1327e2238c88993b)) (q (ReplayFast.packedGroup 6 0x276c4c44033948600ca497ca43125d28c65218a3c940b290c50249ab950a26aa4a6ca85129924c65428930925b2a144964a03950a280a4c5ca99131524a654c8928938b2a644e2498f9532263a4b6ca9912d9259654c8964928b2a644a246dd95561b724afcaab12bd28be5558a78945b2aac51c49ff955627fa4d2caab1349258e555896292b72aa44ad49d5955227524d1caa91345264e554899292d32aa44b449df9542277a50bcab11e692546558895080a32ac40284a15956228c24e4cab1139126d655e89b483272af40c949dd957a28ba13ac9dd04e9273e4ee89ce92ef27744bb43dd949e0f72509ca4f1469282e5278a2c89c32a2c2704879952e21e2504ca9510f1277e5488878936b2a3443c49ad952621e236eca510db926ae52a86dc9317294c36e498194ae1b722abca170aad257e50a855692b7284c2ab44e1941613824acca0909c10f764ef83dc85a326d41684275935a09d24a8c9ab04e9064e4c5819282432604090405192be0142019c95b006525364ac8032804b2544012494b92960092498c94d0049001e4988006925f24bc003492d925a001a494c929000d31763778c5c9bbf22cc6ef4e978dd23a5a6bec6cb1af9378e3ae8de28e871ba43a14fd5910e2e52736c05d1cd9396619a8e589e7f1b2c79f4fbd8dc23ef26edc2dd1bb51cf6369873c9f0f0d3c7c34f5985ba3d62689c2d51a2539ae3af8e6a9ba31bac6e84c5b8dce316a62cc8a318b131564528c549cbf1e2c72f4f8384f23e0a779c4e51de53f4e0df81c904b13f4616d8f5a9f9f04d43248fcd80560ec27e5c4bf0bd9323e2278756951f2ac45478c8e9f93148428988688a2b218c28a886a953f2b045508a9f1c3d3f1e00b84969f8b12fc2914a75951629d2557caaf110d382e6f38e0a9f8732e44724fc1802e03827d3cca91dc529c63de85f293772a844dd4955956229c24a4c8a31f5620440198955155625247d387db0fb200927dfc4150e493ef63f887c709ca1c72557caaf15393eee0ad837e9f7315345af4fb780c602fa7dac7eb0fda00b27d9c24d06f93ec608e88c092a7254c0194faf84fa09627b4c4311ed139e62188e789f5b11ac23683cd08093eae3098fa9872a23027d3c8bf117a0e541c9861100493e9632e88e89f4701ac1ca82f89f43047417c494f804a290c4a74f9f8cc23e762a685869f3721cc3814f9982661afa7cbc5fd16c13e564608f9399e2289a7c8c8a3117d3e3e3658b64924b249400349e79486279a535caa3151629ac54e8ab1151e1b2c39a88791f1b0f5c21b4d639ac60df24f2ca9913c93e2e03082f89f13283c4f1caab13c53e1e3cb85c711413e16212858c9f07065c0eb4f81802e035a0cfc19f033a0df27bfc8a70bfa22f2557cab1155e22fa7bec5c711393dee13c837c9ef3202c4724f778a562f9e5f380329d7b194475e4f7584aa0df27b9c2d506f93dc63cb889c9d830b8c7604f6f8d0623fa7b4cf690e693db63c688989ed715345b04f6990e6162a7b3c53d10c93d9621e840b09293d8e20a871c9ec30e141be81271821354e3fe8d529ebf235c42888d293d72aa44f54f5d8e0a1c2c36783fe9eb707bc1924f5983ea0cb27abc62911a63d562f785ed05123d4e0938c4f00593d460ae816118d13d3e3b084311106391c2c64ecf9566292c3098ecf118138be3758e2e9e9b1144288851f10c93d2e1de8c609e9321c44438c8105ed3d1e31e863b00593d1631b863900593d0e014802b07513d060b083c89e7f1d6c4428cb50e713cf618683090262023279dc4ef0a85378e3658de29e730b1443e4f378f2638f26f0c5471bc13cd654788789e671e1459f4f3183821c7a797c82d1e5b0f1c01d4f2b905a3ca61e088f89e4f1d745a04f2587f62cd2791c9111e433c7c78d8c3d1dfd3c7e4168f1d878a23e278dc68d1e331a2c01d4f1796422c7c5928f158a8e3002789c5af1a3d3c460da83fb1dd53c3e3c287249e1b049c0164f099e1220ac4168efe9e170a041d44f09922223e447b868b0d1a3c1e1e2803a9e0b16942bc4f038076312434688fa9deb06d477a8e6a9e0305742cf4eff80761a3477ec3c711f53bee36586cd17493be609385f292a72aa44a94ef7868a226277accbf05ed3bce1f084c49afb1cd46be87029de304c45f44e4f90f2393c2c34a8195522a02777c03301322564542896e9ddb0b1c17b4eeb8ac6297c3834ee9921623da773c911112d3b9645287d311793b8e4518e229dc3228c45e4edf83b61ce276ec2d306152f9655e8be49db720743a74ed99a92158a50ecaa114393b5e16d887c94bb2a8452e4973954225ca766cecd15853b563e285f49da71e1444e4e698d961d7c73449f7954227da768c5a317b53b3e08b86a09d9b30a439a4ecb9156239a764c7c507093b1e16f81029d8b0b4c43e4ec390121f22753cab11d4d3b0602c837e9d7f243466c4ebd915a241c75a4ebb88623ae62c38735190f30a45154a658e6a321c5324eb79976239275acda311c93ace72d88e49d63346c4464eaf83d21d42756ccf311093aae1c38cf49d531b7c3a74ea7955e22f2752c7e70f8d3a8e4418ea19b32158a6a6c2d910f9331e3c38d4c9443288466382f8986f0fb42b14a1b986e286a74fc6cd0e09255e4ab80329d3b10c42c54cb7996e220a5e5ccf311052aee3b8871c91172aec5e5888a9d37) (ReplayFast.packedGroup 6 0x412c5be8b7116162dcc7748547058e17e48278a19136a1b2c3669034a09f15942b1806f07f62b5481b8b4ca0972cec59e8b050bf21514163903115fe3ba48268a0919a2412a826c6cb0d9a2be44178afaa09715142b2856300de0fec5648aed206f171c813c3471135402636586cd206d3c5e80e8f1720ce412c80488e915822afc5628a1d1452346c526904d209e41a4836854d0b0e16245008aef204e2daa500ca150bf215942ed85630d42045401f83d5099e0fec500506d96f6409c5785069973e409c57b4a01940241a45739063858e285a827caf31712409e8138886a09b2bd45ca90271fa93c5e80e8b2716422ccc5948b03164a2c8c2fc901f11d241b42a38ac1198628545148f171c8638ec2ee85db08b60fd4038806920dd412e59b9067203a412c5ba8b7f15e22dc45858b7311d206d42a385f9209a2afa825d067167615148258b8f16222e8c2fc82c711d22b0455f8ac5143a28a44ef8a15149a158c71d858707b2176c34f84cf08ba01a4831504b8a8a412c58d8ae7161e23a42fc8ac1157e2b1450e8a29142a29342b18e3b0b0e16242ed86a107f60ff41fa8115007e2802825d04b11d22e648188b00a0970b1c2a28ac1157e287451489df142a161c82585f90bb6140c827504b972e2bd40da904aa0a723ec829507193ba29bc6ef87aca0a740748298b2716422ccc5948b03164a2c8c2fc901f0a8e41b46618a151e2e158c71d85dd0bb6116c1fa807100d241bc5058d7f158a291c47488e50d4204fc283829f205340a4075506f8b0e16248348143142e03ac164892912f941b65908b27164a151c80f85f9144e292455f85870b121a7c35088e911ca13f409e829f12662534508897f20da17745198a1d1e2e158c22d83fd0a5541b609e8047021a03aa835c3471131414e83390531609280652d850320d2285c166892920a228044a5875f09521f5c51e50698d961b448285067915e22d45c65053a0a62cda832c50320a212a43b583f909a61c2a829d053167d418e2819061880227844f589210dae10e282fc3b5205541761da8eeea0a72cec8298aeaa0b70b740fc5059942e2afa829d01d167240c459e504b858e296c6618d29142e1b2c36786d11722414c19788990eb21dfc5a883fb2095415e3e888cea0a70b1c17d8eed00e201a41c383891252234c4a585f7208940c62a382c70bf2414c5138a490b0e162434f86a109fa04f481883311a5617745198a1d209e277a695c13d01ca03a40b58d2b013140c627e81b50a8e415c36786d1209e286451189dd19b617742ed8eed01ca03a42669030a09f1b4436786cb0ac638ec1fd8069209d415e0da8547058e277c50488791466334466d85dd0bb638ec77680e5099a01bc1c4905582d624c44c350538bf2151c1638cc3142a285c2b18e3b0bba176c36586cf0da21b341fd83fd00e201bc03480e720a2161c6bf8a470d3e1a8427d8a0382d612a45018986a0a3140c827c439000e27c2826c2c71986285c82485630d960cbc1fd8b77169a1dfc44c504b8e16158c3e885f7119d41261638cc31a52285c17d8eed0d9e1b440388069071224844a390478c1641161fe8562a08712a4820c929140140fe587903d961a1934585503b96c62d843268b5ea0731b2c36690350c9a40de5c8882f172540d65bc882f16ed40ce56c902b15ad402680e8bb517462e645808b3316fe40245b78b8d163606d42a68883116a17e419982c7153a3a8c6618d29142a285c1fe83f50aca0bdc2ee86d10082043c818c38917dd40be49080e7205b260c0b5502b8a8e17e434f86a109fe25344c3816b021a04542ee8565143a28ca814c97b17a5409e1998b09161e2c4458687690bf2151c4418ebd153a2a6c5528cc3142a35fc65c8a4d0bba23a407383b516122c3c5868b0b0bf2151c2c385650d4217742c4850b022a010405a8bd312c601ca812c54d0b11408e3508d2f0c16265a810caeb06662c1280fc8af115a2c9280ed01d203e2e043308b72a03f194432b8b70a03b2e645bf864d1719406e12387caa0332e542fe8b88a02f1a3401d50158a26147424b5013801e0f9c2cd501184aa3d82807c481090e2192806c33700220832805cb990bfa2e32804cba30ed22c02803cd53005a10643915005855a0ac40d3500383e61d5a800c2551f6a1f227ffcfb50f8d3ff601c85191ff71f3c52782569ff31dec3a74ff7915222945964ff58a3a11627f9c8a7114a2e1a70dc6d31c353fc65c985fd170d3fae7f58fef97621f4c5d14fed82b6040a7f5cbb11fca2e8a7f4cefb1fcf1f4c3814fe58d9a1c0a7f1c0350d2d3f86377869385ae21f2347c693006e1a3a7efc84710a21f1a7eec8a911462cca7edc6ed10f93f660af80b09faf10242484f358dd21d3a77ac30b06220b5c0e94ee38dc21044260857d0f8e293c2f987f11771372655e86450ae92af62bd81330ae92a563138a94956302b41934aab914e22a45924aa984ee1f22549c00905b22a4a550c02902052a663918a43832e290a54bc1b518f12a562f2862b149e00b2549c08115230c34185828503a52a3626084b90bca10742ba4a8b8b762a163bf889c94f30b7416f800e94af1b842088a5589820faa529c5bb14a31e2c44e4a4f8f8e09f43e74a4384f2074251ec1b318d928e63af8ef4946b1ba46e449db920a3b8a012c9db0049001e4ed80069313))) (q (q (ReplayFast.packedGroup 6 0x2a7454d8a171afe32e42c388e50e5e1dc45c250bb858e1d64379854d218223a447290bd076e0ed44048727213a42dc85990bb175943062a68ac1158a28745148d1b13be29342c38883217f2dac818c5f9206142f6163875911d223941db83b5101242dc3b8854d174e42cc85dc8830bf242e65528e59149a40aa85bc6e10fde1f1c46790b591a2313c85750ab96922ce43c290ab160942ce5b08b6716d2153484e50ab96762cf416390b1203a419c2a690ab213a2d0a858c6e10fde233c468871d09e242be09a8640a157153480e906721562d0482685c7215e289c66190aca15f2d042a68587084a426440488e515822874856cacf212a2cda855c89721532264853c3470b95429664a88e4a12b01bc2fc85649d5328047548b4716922c1484a8b3ca13f1e1438f5095a03a2ce48338b3b212a2baa84ec6d31016285c84dcabf11c9425684d86c9213a1b4c84f8773112e16ec3fc90950e3a10442b688d9050a0744851c1951c5e1d44850c51f08a1427e84d86d3168142762a687f90f0a1c7484e8ceb0ada233a84ec7850ff21c741f68b41213a10c43b285871456282c4fc8ac508ca2394292880910c1427659a8b43082e1e2c3f7871ca137153416385591c9e285c4da8a09144e292455f89b71426162447488e520a606a484d87f90f0a4254787871f0862105c3708b56a137202c84a50998dbe1dcc3a750958ff21e1438f86df16813aa65008ea9160942363ac8ebd10161dc45894ea996922ce4575901d1d52425484650978ff21c7284acac12117346c845509388220faa848c7710e9d4236833908d142a34a43798b451676156459e8f17866623a41da83b711ca21cc4438a9b154a35fc52685870b120f64397850b20a6255c0d58f1713153aa6163906721222bf4579854d1c9e285c2128a9d157e220c47287590e5a20247548af8a1230b1c833908d142e423e2a68b3aa11b2a74845d083168941fe36f871ca09f14442a14a0194022cfa78bc9290f4e413a500c68f06a6280478b907f167142063828bd30faa2fea83fcb05203a419c59e908120fe2cea844c3b7210f0ed44cb507f858e15344da8a9b20fe2ed48418b00a0ff0b1c2a68a17157e282450589b5153623a447283b3101241fc57e8e1f110e220c727858915f20cbc3ac842501261d3c842c87b064d41fe2ac81b5058e153450b8abf11d228245098a0b136a26dc523907f1c9d420e1998886a1032cf480e906716922cec57588730ab206d45a28333110e2a7454d8aa51a5228546bf8cb9149a161c2c4905311d141fe82985889e2f407478b8b38a0fb02d43504f179e2e2cea83dc89b068e2b3a78bcf17167941e656790658b7e409a78bcf17160941060498326a07303a45f74f1795d6419c78b9039058e153483c81b520ee1b3436886cf0d9615345608abf14ba28a450a85870bba176c074904120c940e6163854d207241e650b8abf20ef23a45a450398bee2d1c36690390da21b3c0da82c70a9a34fc5608abf137628a44e4858911a60e1c17e8eed06ca00fc19880e7124a25ac04c4f17836a0b1c2a6855920ce3c5c4da8a09142e393c52389b71416284c55f858920a62d2283ac9651295414e0a483b511ca142c4a6895312ce261c83a85dd0d4203948295075858e17fc2fd894707120bf4776803f066201d278bcf17168d41be3bc88989e2f1b4436781b5058e15342ac90671e2e34a450a906f0bba0394074835905fa3bb4198807512422582837c5f7036a234c1c38eed20db0cbc198889b0b7e2b3a829c35902d60cc4776504f808e178a78bc6cd0d9615348338a2714922afc2c3858902923c5c34f84fd16920ed454388e49e2f1534513858720ce3c5a826c77f112d40fe1da88e50a16324421c4f178bee109455f86cd1e2e40e65d890358fd2233a78bc6cb0d9223944048b410ef21d3a500d05307663c5c5008b1ca01328542ee906f0bb52806500903b209e40e481a903f20122e045b8854520d140262a390090c9a2dec8268af0a07340e445a88b31b162e1a827cb8f16ea19345c15039a07e0b1c8368b7d16e22dcc77485470bf240e44da8a19209d41b659e864d167528065009035916a2cea500d03514022d945cf8af7171e2c445ba8b8320970ccc16385450bf2221c54e8a9b154a330c50b8d7f208729342c39031a0c21a7a500ca0115de2d845af8b0916d615341638333110e2a7450b904b11ed28065008b7b15e22dc45858b73066606d42a3904294031514804903115ce2c5c586876911062a7454d8aa5198635fc526858714021622818c545206241a65798b89209b06d41999043910e412454e5031858e15142fc903115fa410c4da8a09148e2a6c5058a130d4237dc2c48d2b0bb9410e818904d11ed402657a8b95161e0ccc1638887153a285c80488f6a06b40d45b28ba1171e2c445ba8b830bf20b1c2a290691986285450b85650ac6176c1ed8069099e41b42c38d7f148e1a7c27d9042a0e7100400389e8a0db17e42b184cf0aca01a41ed8503208541a62a282c70bf2289c52485870b121a7c350813d20d226d450c85650ac601bc03483cd08ba135420089e112d20262834c5f90d3e13f41ec9061143227742ee85db01d21334821d0690dae1b4c82150699d7e2e6a830c3d909fa15942b1806908ba13548305035a06a2cda825c6cb0d9a2d9c4178b68a06b) (ReplayFast.packedGroup 6 0x255c4a98983135e42c485b90bf1be6158c2b2807117f6135486750bf8c1e182c5fd50b786664236163908ca16325145b08333058e21cc2a4854b125206ac17d8eed00e201bc2ae838902d62fec35385250a5213345a7801505721e1c10290b1217206245c388090f6923565758333166e221c54d8aa51972293447288d520d22e0c5c58809216e2e1c40590bf170941a61998887153a34a452d887f058e06d43b4906920570bec2afc8730abe1c1a46ac8e9076a0edc665902a856f1f1c86e88d4800f2d1c833800721aa0ada685c5b31a1543861da88e71012204c85b8b86a06716cc813502f835606c470242b796762d1483388e5101223a41da83b7058e2cdc2a385f9056e332c83d85b315b640cc85b8a4b14922b7c4ef8a150f4e176a665c5f90a8e0b1c198806f1be6286451189dd19b617741ac82f8856f06d415b85b30b5e13ec8198ad114960fec351ca1d0ac513ee1988274856f226c197907b04eb01bc6658df2800f2b145268abf142a2b0450e82c706a640bc5b58b890a8e17e432889df1be617742ed86c901ca03a4073849b000e2e7c13a8bad216e1fbc46888cf0f9a04d413d82ad0c82095c27881970e4509d61ed8abf142a2b1c6ef86db093e128c3d189251242251c5e9838903620adc13a400787b61b343688925000e2614503816b0d46133427d84a8a05f43548178b3aa15b15242a58920a093182c859502f95822874824902f21c2151c2fc8df320f616cc56f90ad15b543865b28b69215b1e14858502f9582287455f82c721a62b145268a15166e151c2fc89df0bba37cc35086db01ca03a4817504995822874824832f0662226c2d985af15a62b44600c5470bf23002824c1b5158226ec55f82c71dda0e1c8248a1721c2151c3ac876b112e16bc5a550499582287443990490b6642b2824c6cb157e439c4399048a1cf33ac5b350e1958229748708704a17f1b7c3b890be9d5301bc5644557967a155c582495b8aaa24a22abcb491d5228042ab8aeb12b62cfc19982c70ed2221454e90e7168d437624d90dca1d706d43658e6b1ab243a63838bd309ba2fea873c1b5066634a417b838721cb2d0c871c8d111a618f43fa50e18fa22342862c7e5004a29fa4adcb3f21aa438483390c5168e2d1436581b5058e169486f889b065e436c4cd8abf11d235641db83b50f2241ec59a8b4300221fa44a9820d119e26bc7a382610571155e5758b491d5228045a382c70aae256c325865117062e2436681b50b4a437c2cb889b0eb2109419790db14ce38946758b8492b7155c4ad90e18eb22d1486fc5a5112d256e2ab895b157e419c472880b218b2d142d28ceb1681256e2ab8b3f12b60cbc6768b4492b706d436682c721b616945a24557858e15642c090670666155c3288b830d9a06d43b48885153a296c6948a170e0a1c1c17b82fb008a1f543eb83d10716256c4a34557a0ce155c2d190df0eb21da43b18b9b1da2327c862815f0dd21bac34a800f202a028400c50df8b460ccc1638885153a2cfc36681b521b5155e2ab87690eda2d4a2abc333058e15642c08885153a2a6c52d8d29197223a447283b7076a204486f8b83169e1b340da894d136a1c1c17d804507e2155a86fc333110a2a746948a1514b62cfc19982c70d9a06d438282f70fa21e7c1c3835911b243762fb85de88bb117434f50db94b634a43838e6f05f53aa67548b3ca1b3169c86bc0a70b313aa67548b4921ab194459d50d38db243462a98a16a19f05ac35350cd83be07745ea4ea99d522d22865c52510cd412e0b3895313c1410e2d385749d6f3adc4424ea9a08628045a38b0520ce412c7548ac11a36431c5a250c98bf642ca863d021110d43064418b44a16714a434f4ea991ca202c7548b42a097412c8608ac11a36430c36f90b3218b3b4464f8d390a42057c34a50b38dbe2d1400e88871bee0cbc1998ac90b4e029c2cc80df1b3e42ca861cba721062be2860d04b20ce23944048b410dbe42fe69c874f089e374c85c50bd8e421c7485dc28703a142e63fc88609ba7374c2a150b382aa1a52855c0a7064d42361c481b105ed417e106820b0302078a825c7711681410e50085a51a153aa63f78ea91e8e233a818c5550aa6039c5ea4ea9900a1b84468828504f61c8c3e487cd0822146c6e74d5f93fa251a500ca011d52357c5a34fd58a8a2b045628a1d1452410c4ef4d5f8de6407483390ab1abe2ed45cc8b0116fe2dbc5c6904b1635357e855901d20ce357c5af8b7b15e22dc45858b730a8e17e41998887153a2a6c5528cc3142a32e452685650bba23a403780e720bd357e5829067203a42ac84690b1058e42cc2a68d5f15ea2e545c98333213a3f548188b90a1670b1c5b08af317122e1c2a28333213a221c5c2903195361b7c6bf8cb90b0e239421288090e9d357e16386f320ce153481888e91abe0edc1da8727213a42cc57d8bad217617e43b190b8a06315345608ac5143a28a468d89df149a161c85f8887066640c457750bb95f6420c5d64d5f8a9a0b1c83388e5101242ec36f8b370bf21fe4430871d0a4a0fb434f8d5f0ac542ee5d390b315f20ccc2fc87f910c2221c2928aa5149a1a7a846c75921762c3c58b8b0d211a3af458a8809216d42ee3ac82c7217a153485d8b9511062a7454d8a171afe32e42c388e50e5e1dc45c850bd8eb22d845c485451106)) (q (ReplayFast.packedGroup 6 0x6d4163860b217e40bc4a78bd3142e204c40b829913020f4c1b182f50acd445e88091170a92158c1e98a16a22f24b4494897f12ae03b414c836aa207221c54e8d291d4a2a6c65c8cc311ca239c32e865b076a432e4a9895717a6251c85f83f3220224a27eac4fb0baa2bac8658fd50c96197432d8657168a2ce488788e32206221c54e8d291d4a272416388d1119e0e1c2fb836506c6440468b510f910e2a74694908d1d4a2a945268cc3058e239c1da895312ae2f4c4c18947217e0fcc880892903560bec037910d959e05ac05386a70b3214a42d88b34a203152c0348de887e715241f985629fab432c16388e9076e0ed45a28887153a2a946948a4d1d4a423481190fb02d601bc7ea910105f143ee4c1898512a642fc870c4ff0d3d3f5603782fb03563f52865cac1127f346c4438b4489f72bac27d832f06622b3c87e907b0b8e226459c801d166a1d6432b85451e6606d41fd90cb0bee234c46787d117d21c2c098812d14b224fc06b50cb97fe1de45a044fb95d613ec87d82c72196192c471910f221a272c87088d3070e0d9488ac0e30bdd443e1a98809058e234446783871e8618bc77683a9136e0a044e3836501c6218c43387910a86143c2fa50cb95d643ec40490cb17d200a431788d3024e443c889c7f9167d443e46983871dda26dc6bf89bd183a2bac8868ac111d20edc3e882c714722d048878b390a8a161c4da84250d921b3c3a7903f0eb244461fd870aa21f3d542f986810fd21de467584c50b223cd2886c9bb1dda44061c390e111a5432e404835311a2233c1c385f70c5e3bb41d489bf05022934865869ea1f706c40d581b521f6192c88181b510120d4c46888cf0c5e0ea41408b3f0f0a218a87dc2c7167e3ccc44c8347159e1fe47eac8d1119e0e1c2fb806f05f226fc6688a4d1be615ac350869f215a05a426a894689f72bac7ea864b0cba196c32b910121f613ea885c6cd16f14426037910587f615aa27dc8e7076a0b1c59c894d17a643f44b78f5500de17dc60f82fb09f609844df854b19a225d404d856b017e03040b4801117f62cd41fe85af167e1e2c44b50fb958226ec87d51019faa195c32d865d0c962bac0da81ab03624404882510783b6386a882c8e7076a0b1c59f8b3912ae2f4c85f8f55183e2014468838721fa01bc17c89bf19a237cc2a4854b125144067ea86570c964404881d0e11ea9440656089bb058e23441c3910105f13f5657588e5158226ec1638fd521f73bb41c390fa9fab06d459f87f9158226ec46888cf070e17dc17c8fd5220301bc87fcb3921fb2b3c2d9907aa1f7234c87088d0a1f316bc24c50f58dde092c3e450e78a8a1622870c62f17d13a96163838b00e20be2535c8af1691235600390e1168d01468738b6d15fe2ecc53586570cb619743258333110e2a7469490b7154624e416388d500a1257e17c810f06c923565be8aff17660ccc5b690f51a520bec4048b7d16da175486c8ae300c623545d786e110fa0b7416f800f09823a9246acb7d16da204c46a8bd3000a1b6c4af8a16a1eb2bfc5d98333035206ac57f90f511ab4364571880b10262ea44a980331da226bc4cc8b5b0572078c008820a80a32df457f8bb316da0ccc4438a9d1a5242dc5528a4d153632e45518c29127225544e485d5058e239c1da8bd312a600cc86c89af13322b8c02882f705f206ac031806b21ee24945fd849d0db2285c3d583d709be136439a82b90d4e078c05d820a80a32df45b690d915c6239c1da8bd307662bfc5d98d29216e255419982c70baa0e2c1ac835717f6014417d806311aa2ebc370887d05ba0b7c00783cb0982424c492895f089a285c36b8ba891ab366c36c88d480a30b1c0d482f500a243d65d786e110fa0b7416f800f082243d2028c9551b3621cc36c86d311aa2ea401e80510126167c7ac90dd889a003a6cdc7ad09a61ed2535c65716fa196c32e864b15fe2ecc1998887153a34a485b8aa31272296c1638ba1036a1da449e838b14d6202484090dd175e2ea4373887d1da22d6c86c82dd05be2b8c0078011089a366c1044a6b8ed22df454d8cb9154624e447383b512a624cc4d789f121b20ae4571900d16b629ac7688ba8a1771c8438e8195217543de4bd89a5047e0da402080eca1d31b7c3f390e8a1eb1f9c39150ef9012202c8778ba900fe1b7c3b887510e4207d4208800ea1e71b843f98722a1e3004423650ef90162ea46a990ed8dbe43a63b8871ea1cf1d8c3b68ba91da22d6a870d0cf166d43760da86cb1cd6205c87450818d9a204c84050d386662d12867c353219d24f60da8769127a3bb2867c62911a6233c14483a91eaa049c09885f30afa14643f48ef2a16306d43854d178532345a7aac8d31eaa233a84bce9f16d13d5e3fa88d09df318a446988cf05123d5c77c87ef100600b409381310be615f4843c5191de53be631488d3119e0a247ab8ef9026200b462785f300aa3fb277cc2890c5215e42be85bb09e6107401683e11df1001e0038b04a0d31e1484b4de99bd2221a833c6670cca434c46ac6db124a23545e94a018a8e221c54e8a9b1986285465c85630bba176c47488e501ce133c283908691ab0ed440988e68aaf18048224007967a2d242ab8a0120ce2bac003833311aa194432e865b16c22e2c8348b83110e2a745518a9b154a330c6948955127232e452690e117a6) (ReplayFast.packedGroup 6 0x26ec7d18611128e268c2fb81ab031a277c2a78b371e0a2ce237ac9bb071a0b1c17c887f0baa1cc455b8a4d0dea184c08a86a10c96195c8b989cda0f6264e2d285bf15a91bd63988ab7149a2ab465c89c7137642341da83b70dea251632d90e109fe184482a86a48deb0e344dd8eed03562a5c16382f9211a26744a6803312ae2f4c4b38987133226cc536894517f643dc03a816b0c22011435389df0a521b4c15c80150de91cc61c689bb1dda06ac16382f9211a0ed41db8e8f1f5622fc308915d128e2fec49889a3130a259c0b58075008a254c4ef865b031a0da44e689cf149a2b1c696418d8f4a08fa05bc5d51396292c5598ac122e226f44db89bf183a24e44ba87311d1e18441c688bf1f5617547db88e51afe0e3445f8e8f0c2217dc7d583b5076e17544a4872909fe356428586a5166e239440483b5076e0ecc1c6818d03621f7c13689931672163404980b7040a08340ed8759065a2d0443d875093273ccc86f418d858e251c4a7894b12f2264c4d98a7d05721f8c0da818d167216342c38095016e153c0768205125206241b4418d8b4a437c2ba875907da081c0c687068e530ed41db894d17a625fc3944fb7876a0edc163865b0cae1a6c4a68bd312fe25bc5fd826906d203b48958fb68e6317548b889bd127226dc5598e8f0c2217dc1c688bf1f562b044e583b5076e455c8b6915511ca1ca67478611071a22fc7d583b5076e0b1c5fd8949036209a43ef826d06d203b40278001000626d436e87290e62081a8b9cad3229a2d7a8b8cab322d5109e213893f927e2aca8b7c4170e493b8e408823e8edf202c15c86f58ede078c10544279d1e3eac2fb86110dea26ec4fb8a291a360b1c846893112ce0e3417c806117f62a5c1da83b7110e2dac5cf8bd30cb615e42be83ed082e2d642938ee300c600448b3842708cd3b8e5b5807515c2011401f85a70b122dea37ac5d522d6336c55389bd127226dc56089cb071a22fc74786110bee3eac1da83b7110e2dac8b688e5101225245d686f50fbe2e7c3708ee3218729e443e46f59582239440489cb0fa20ed41db85d5058e2fec4988bd312fe356486186e70f9208d41b480ed0dea013c4da516d876a0edc163838d0c96196c5e98bfb04d244541b4516b9582272c74786111f560ed41db82c7071a3bb4846915d03562fec4a7836917a626a432d823f129223928b0c3b5076e45828b4c4170ae9459e776908d22cb06ac5f751638aa2011c2c45161910e2a74694908d17f62f4c32d9154a2bf10442ba418d831a078a37acbfb129e24c44ca89b117a629f44bf8d5901da0ae43f18001036a1bd40f18206a2bb0b1c84682f9126201048adc97f01d945565608a4b130a45545e9515999c642da8abcac1149625fc4bc894d1306196c8aac4ff02d61a9244fc89f1691454609f86a0913f001c1a98fdd113e454459e47a9858e2acc55689bb13be271c1b2836303221ea411f801f036203b403482fca2970b1c1c6894d12a625fc8a58e8f117e185430b8947194742341348ca3136d452e1638ab3155a26ec4e3914b06c9454e8a68b38a2a318347478aad197223a432d865d11ce0e3416389c706c60a641b28ab3137628742ea913f129a2f4c4bf80ed00e20bf42b281832259453e03882fca29b16cc86b514b858e3a9417c806901d9452617e8565035644b289fc54b00d2159244fc353000e3f7489f889f1679451e61489ac9a2b19a468a51458a16161a6c1c6691b06356244fcaeb0c1a3a3c55b8a4d155a32e455989bb076a0edc163838d227a0cbc1988acf228a06d417e8069143a29748708bd3223a227c59a51459e6641aa44fc5c7226a227c4ef87590abd44fe57583b5076e175489f8b950666450e443914186660b1c1c68a9d153633c469489c91d1e22fc85b8eed1d4a0be426f81ab00d215744a3894b125226d44bc89a30db203b411f8368a27f434c89ec60d1d1e2adc5268aad19722acc4dd8a1d076a0edc163838d1dda3a9484682f9035601a41f990e18cb643821f9c95307e62f4a003c007160944ee3668b14a273234c4688805183d019e4a98bd3217e44b46f4856307fa0fd44a38067124934e63bd8d38a26f254c5e990bf226e44b46f4513780da01941f9c94707e62492493d135136a1c1c1668926a26b1b443678924a267195c8734007800e2cf2898c6df0dc22e44897c80b1725001e0038b46a25b15242a58924a257011c04d5103937e25d466889bd13f23074037801107f644746de869d08d94176370871e94d7067412b48d5876e417227dc887153a34a48468ea5154a293454d8cb9115e06ac88b9103076e0ed44719022800f23540038a6b09f62d22894c54516fd3f5660e870489f713ec7ea912920422bf2891c0a7224544a67ea84fb21a5449e890859f224b1a0401d51238b62111c2cd5121889e00ea87dc3fb0acd408e87d816b2045447e1638887153a34a417d806f00d242347528aa5149a2a6c65c8aa31272272447388e90cba196c88f90cb12a62f4c4a08983135e251c4bd90bf02d603b4353836b0a52062400a82b90409447e1498299053a08141b5820701da1db44be8945002944761fd876b0ac621cc637511b85260a741035119942e159c1e98980a197221c54e8cc32195445e4438a9b197223a432d865d11ce2a746948ea51392330c0d582c7222e272466181b10356)))) (q (q (q (ReplayFast.packedGroup 6 0xf8427282f9006e0e1c26291178fea235a7cbcf97011d422e1c3908aa1ab06ac03a82fa9f430b1c7d0508b91ae40be3fc87e9167e2d0c7dbc1b50ed242027cbc6570c96345e5678ccba1b22ce2047c08f167913ee16382f906ca0d8c03481471a2d023e04790d515d63edc59b88af11d2332c88f8b890c1e182c817408f811e13ec5758f9721162cda887c7ef11ad422e307860b168a40be0378331115e23a41da83b711ca0b1c6fb9079153a330c69482fb036a06ac845894f1ab2204481791189f2f3e5c59b4fa187163e827cbc60f168a22bc47483b5076e41e47cb44fb95d6443c59b8b450cb6175483c90bf1a6e13ea047c08f222e2bac59b911f915e23a41da83b7223e2d12895c1ab05f5447e4578df721162a9452690e0a22f2bac887d10f166d37f6163838b1bf9443e2ea910f168a01bc19888af058e37dc54e8d29222e0bea887c3b50cb619745a2908b80de0cc41638df720f22a746618d2905f606ac89b408f811e2baa811c8d50b11023e0478fb7966e2d1445788e9076a0edc83c81211f2f420c5528a4d2045023e59b808f0baa2d1427dc333115e13ec88f408fa1163e5c32b812115c2023c5bd41218666221c6408ea4811f01c41c583b30c96029c2cc85b1003a3edc053859f02160c9c16e82df011e035c0b2812101c617d4886c3e5001d3e5e5258f97168a41e619991589f2f195c7cb8b389f6f0cbc471865b0cba192c457910f16893e5e1da865b0cba192c69b895317f6260c8864ee3871e22fc13483629a6f0edc1da8bd29a5b149c216846a9a1713fc285846a94071f7c51e4007800e2c124e6c07f026d127647483b5076e230445e869f21c20e3c26c8996816f138c2a1400796922bac24e80b706a6001c7ee83330662280c6968b81172a2b6483289cd16c623a43018d0a9a5b0d4c7ee8fa317122b5c69689cd12be34da685cd8d1d1d280e59e849d066202dc0038a0320f2342a696d06515ad342e869849c94070d4c7ee895f1d1e2acc5568ab713ba32e45268b3b0ca2239459b8651143a0edc163854713be176c2ee85070f4e0f6c07285630d421a7c26a8a02939b40cc80e495f8c1a3e5a24ecaeb167a02dc1a980071fba12744af8fa31a5a221c5c489cd136e336c65c8ab91dc623a24e6cfa312be27342ac8a971706342c56b8fb721ef23a455f8cf112e5342e7d190f7155a32e469f8d0b16e143de7d1855912e5127624e8cdb15723a3c49bc5fd167510164a589e5080912764e68937076a0edc163838d1dda423417c81ab093a17f43288e8f155a2adc4ee8cb9149a43dc7478ab7149a2ab465c902da1c21a8449fc953022a40b224ec55922e2419424e8ad6926f24dc2fe893f1d1d43de836806321671944870869f17a62fec49284cd0aa6176a83ac12f01c124de5c48de719c624dc8b549cd858e0e344e68fa316c218347478aad138e32e41b188e711d2346414c865d22953e8e2fe86511a6f3a3c651cd8d11d1273689e8b369373050c02380ec8cab379c74740b7816e2d22202c65517a6149c21684670b0e11ac37f83d10809119e293842d08cd19560a6865517a5264e365875f0e0d02de05b8b3c818b0b1c1c68e8f117e137c4c989ab023204747d18d37018926ae30c89311475264e0d8908d04da26e4106489f99c60be2213c4df058e0e3430c8a37147e28ec4bc8025211a09a43ed89b719b60da455380ed18ee0004001804f0ec626ac4da40b7913e001c05b8aeb058e0e341a98fdd166e328c1998331084e23a45608abf137628a44e4836506c633c42ea82c7071a0d4c7ee8e8f1f5622fc3088269168a41ec83a8992884f195c4e6842715c1328e4af8ca292e725cc4afc2c7071a257a651c5d5058e0e346518ab3155a26ec4e38cb905f20d9447480410cba03b44be89651f6e01d2651c5d512e70b1c1c68e8f117e18446518ee311d22b0455f8ac512e626ec4e48a4d05f20d945fd89310082457450789670062050c09d80750d4a030c008852aa0eb251c498894b12f2259c8b1807501da0bf40a181ab0b1a16241eb892892bf3eac5598aad1376271c4af506d9f56352c7d14fb78cb61974163838d1dc62acc55689bb138e32e417c836506c6239c0318d169dc7196c32e82c7071a3a3c45f861119462fec4a78bd314fa3b8c4738ac1157e26ec4e4915d06c93b8e163838d10260a641b187e3139626ec54b4ca3858e328a6d6d07500e934b6163838d153a2a6c6788d29139232e47478fab06ca23a4308865d22b902de05b8aea958f184485947318b4e1cc24cec58d0b0e012c04c40b7913e0d4c0038fdd016e26748368b3694db00fc2a88588928b2fec4a28bd2939f202c5d3499d800e0d4c7ee889f21a602da3b7c0610af11cc605383271b5a0b7416f857507be003a37ac0a30075109e325865721b22dea05bc4270baa02dc37a849d871a0b1c4dd82f900c63e8c77681ab152e42344ce887f076a0edc3988ab5155a2adc53a89c71972293424e88e50ede45744a3836913463b8c4a9476f91ca0ed41db82c7071a184487086a10d3e00cc5e980bb0a5226644d98a6d0ede43da24ec3b5076e0b1c1c6865b11c6255c5e9892917f643dc24e87d90db21eaa398c38d058e26ec17c80631f46018454b908d1dda0ed41db8e8f117e18448ae8947129e459c4a98a7d0cb61cc41b489cf158e23944a487e28e63) (ReplayFast.packedGroup 6 0xb1c0038d0b1f462cdc3068e8f155a271c65c836511d234644738147058e2ab44e3836305320d9455989bb006625345e989a912fe1ea42a5912d01da06ac8a74d0b871a22bc16383b7076a2cdc3068e8f15662ab455b8a1d137632e45268973159e438469b9149205a192c32b915292e70cc46f244059a960be2003d17300a2001c202864b0ca2195c59d8b390b4a43642cb8c69159e45dc05683310bee18ac747808b156615ec4dd83df152e31e40078b3f03521b943c28c64880b15641c688af058e10146858fa311d22b0455f89bb19e22b3c74785bf0bee25cc2bc832f00c20bf40da8f331139342e1c688af058e0edc1da8acf0b7e0d1c44e87590f0a1de43c88b3f16822cd40da86cb13ee254c8b58ab314ba26ec3838e6f05f927de40a842f1d9a3562202c559115e0cc42028fa321ed101645782c7066241b41c683b7076a101459d85fd1d1e2acc5568ab71376277465c8a4d05f231e48468063035642ca233c4170af510161988559071a22bc16385d522f6119c4728ac1157e26ec67882f9152e3a3c0308b3f0bee294c7828b35080a2ce2233c8af058e0cc48368559071a462c44e85a50b762ce459a846715662adc4dd8a29149a0be48468ac700c642248b3850b0e53153c2c3446780220ed41db8331071a22bc45f89490fa22d0c20289bd136e26ec49c89f9138e32e43948d591a16119c5a0876b07da1b9c38e8b3e880b3a3c30888af071a22fc00883b5076e0b1c198906d22e242348be89f7145210128c5c38d058e1de47998b4114721f7c40a87dd211145ee1c688af058e224c448917b05f231e454b806103522cfc2bc85f70c563a3c6328aad0dbe1b848c4ccb9230f2d047bc8b42a2f722bc4db8fc3101217541da83b7115e26f44db8cdb1272271c65c8ab912921ca45a18d5922f62d028c2ce8f1cfa1a7a8b5c38d1d1e3eac45f86110fbe251a685c8af13962acc8b589bd136e24e44fc8d0b0e51460e06e80df025605e28c0c5b3113945fe2a28586950b171c5424e7b814e16cc73d43d987b210e28bec3311bfa42345fd4c8b8d92322a8bdc6e711221d448bcc31310f945ce003917300a145de782911f0bdd45d628b84c4a2e7245c5a3408f811e17b28b6c7e70e3901460038051116e247a8b0c60d0ca9457652187cca2b3290c38f515785be21f2729c7710dbe394a028c051168a2bac56091559a36420a028c0511679452e16e913d8dde21f289bc0111b7a030c031809aa1df0b74620508b8bba13442f14051968a001c028891e9f6f00442344d2f82b6017a4c1c8111f6d05ae03082fb035206d48778ba080a30144575408f82b617ca028c08f00a2260c697816b16760ccc45788e9076a0edc8418a9d154a346c6948a4d226e45842fd90538d42438474c416b915e23a419983b5076e420c54e8aa51a3634a4526913722c2414c4a6898702d61a9426b86a0a0a7414c4724d2f866622bc47483b51bee41e454e8aa3154a34a450a89f9149a37f46978b3b211634dc5fd85fb0d3e13342ed85df06b240c40d58eeca1171a3c47284f91ab21a540af902f166a327c5a0502f8eda00446854d2f915e23a46fb8aa5149a0ccc54e8d291bfa2a8c4fc8a5b20f20edc4728d2f20a634dc5fd902f166a1db429490f109b61a7a817c6290b4645a48175053901235644088b4116861b9c3f4887d0f8e0b7c16e8f978982003a78bc1f70ead34be3148df7154a293454d8d7f153a34a419988af11d223941638b391e2e142c4088d2f0b1a02d417c838711ae1fa45a14f178c5237dc1998a9d1a5237f455189f920f202cc69b8bfb1e2e2cd42e8876d0a5215d41f690f09e2f18a41998df7153a34a46fe8a5b20f20edc163902f082e15f4030908b05f1345e04a89250a9e285c1ec858693070ccc457805111d2023c2ac82c713063e5c68b8b3b110e153454e8a9b154a285c6948a151afe293478b85870b1206d48294f97866622bc47488e51bee41e454e8aa3154a34a44fc8a4d1bfa2cec7cb8b350eda004468590c921113e5e45788e901660ecc2ac845b1f2e2ce42d185970b32110c21f80af015a003c16e8351007644660f883249f2f37dc54d8d7f153a285469488af11d20edc47282c70a9a285c2c38f170d9e1cbc81f498386660b1c1a986290bda17bc4c18df7153a34a488c88af11d202cc88f857d09ca0f846fb8aa5149a0ccc54e8d291bfa2a6c6bf8aa313f2296c83c83b711ca0b1c7cb85d11672105c81784f90a1634bc262858d016a0be41c38c16a05f0ccc8178b3f11ae0e1c49e511f824a01540454f97915e168c59a876d0022447c685908893070ccc45788e9076a0edc47282c706a62b3c4439079153a2a8c5528d1b1a5227e452691190b7a2cd43b6913722c245547cb852913061a7c4a984db0a16119289bc8af11d20ed41db82c707163e8481682f89f2f2fec0b585290d4901465a286570ca2192c0478559115e3e5c57f8b7d00a22e2a7cbcaeb1f2e0cd44438a9d0ca2023c4579079226e239c59d83351a5237f44e4864b115e0b1c31485ef01c60d941c388d714b6196c32e902ea26f41e419a8887153a34a455189f90ca22cec19a8dfd0c960b1c1a991190cae2ce42d1864b0c5217bc32d8b352112447e059876d002214a4235846d084a0fb42cf857d015a049404551198c5215d42bc85ef0bda018409280550206)) (q (ReplayFast.packedGroup 6 0xccc49e8b3f07a611863198b3682432d1c5a2838b115e41e40908333058e420c54e8a9b1972246c68b85f70c4618e48808b3b0a8e28047ab8a1720ce2d0a22fc7d10fd2425a1c5c91b1bb22cda04dce6f01362d141c58b4706660e1c49e8b3f12360b1c1998387115e0d4c3fc83d30c4604d459d83a90a8e09ec14290ed16821d8c4428a9d08be285c5a186c921e61f343e4851b07c2373a1e9c7f91c290e2e19983d3127a0e2c5a3445f9a52285c17b86d30352100e8768b4087a72d1c45783b507120e2c19982c7036a1da44428a9d15462a6c52d8d2912720bec034855f124e285c4ca89b10da21b2c4c0438b967e246c65043598a8e177204dc09b168905ae029808a813739bc04d8b370c960ccc0b5893d06b22e841c588850eda1d8c5ad8403175219847688b7c8717192c19983b5076e0b1c34c8a9d154a34a44ba82f900c246b45c586650cc225345be896f130e43642bd8ae3082e37f489b8b5a82d70e1c0b5409b9cde026c59b8333127a39bc5a38359923618cc15bd113119d05ae0b58b468137455404d416b9236466204dd083070e026c59b88af15822394519835907120e2c19982c7153a34a40b582b71a6e42244b1908b0aaa154c03a912b12490ade40883d282d72a746948a5b070e026c59b88af158223941c4838b06660edc1638699056e46f469b8a2d0c36117c23089831ade12b40b54461870e138222fc389076a0edc01989b305720e2c8448a9d1a5222bc560838706660b1c2978d6f00c20bec0d588af1582239440583b5076e255c653894d12de2a6c6bf8aa312722a744ce876f207e24a43b6855120be285c230845f0f3a1e9c4ac476f8006153c811452f929a25bc4998a89153635fc54e8a5b11ca20644b4876321d6100c218899c856f22bc4728387076e204428582b709c326141e9c969168d0ade1c58333058e2a6c6bf8a9d1a5226742c3896b12de15442a7896321aa24b204dd083115e2b044728a7314660d5c1ac838907160ed41db82c7153a2a6c5528d291afe25d404d83d3056e34dc84489331512422c43985550aa624940d58193219a206424f87b309be177a15bc8af158223944048a3306b20e1c1db88151022141c2f185df0aaa154c2fb84e100c215e45b68b6716d2246c3f486e7056d13861c58333058e1a6417d81ab124a26221e9c8af0a9a161c2f185dd0a161344844409b915e23941c4838b070e0ed41db86990ede26141e98d37211224cc4a689e313fe28b45178a1112de261c30d816d131622bc472838906660edc1638699013512b648d88d9219e1fe45c1440397162e848c88b5a81372a7469482fb036a2a944ba8aa31b7a02fc297809b0006012c2018a17095a1e743d384e0895b1f8425684e087a726141c383d3131701846b7498596da2d845af891b0cde466a4c0c1e30572081a1e9c3d3166d25a648d90e487a7141c2808811102a2a8c4fc8a9d06660edc45782c70d3240bc4b483d3142d25a634c91bd13090f4e54e8d29058e0bec0da81ab15460e241c583d3000626044c589e71462253c53d840313c10f4e54e8d29058e0bec0da81ab154a25d41c5898907a625a24c2ca9d1a520b1c17d81b5154a25d45518389071615d41f68969009602fc0b68985145a28bc8be89e18c3627824b4ca9d1a520b1c17d81b5154a25d45518389071625a430d8989145e45f44f0c7e109c126264b5898513c125a651b8a3f12d226244f0c09b02da02fa3b7c8af07120e2c1c38333076a0edc16386990ede34dc4a6898702da27840308b371adf46f48d68b8b1a2f246c46949e1954a25d454d8d7f153a34a417d80bf0356345a3b7ca9b1afe2a8c4fc88e510221404283850b205e16342c380950a9e1dbc5b68b6116d2246c6b7476f953a34a455183330d321dbc4f082fb00c215e48dec6330c3e2e2a4f0c1ab036a24a44908a7b129627843f0840309c11dbe54e8d290bee186c51b892103561dbc17d51bb80de37dc640cc8105f109960c18265047d061e0c381baa37326ac3329088a28322bc4e58ac106c61e8447346dd953a33c474788af071a22fc26f8d2906663e844e4893d076e0ed484486652282109a1e9c3d30db946de3038609211146d655689dd0bb545ae2a68333115e1db463b8a9d153633c46bf8cb91d1e161c472811d0c0e10c4216916aa367334450451b18a8a2bba8d7c47307be10728d6c61f0af146ae2a290fb80de43ea4aec95d0cd946a61f2851708a133361fd8ccca34f33242b351a588622d2a8d1c67b0cee00ea81fc3b7207d468660e89ac99f7200c67d519f87ee11928cec6330af144de0b69136a337188c7aa51998c66234a147c20d04120a3c15c5197804a28428a7c2c70716453a8cac4ff0a1211aa8c9c189047d464630f916897b716a45ed518f8862463639a88730b0d462e3bc889ca2f7184c1c888c0a2330b7488c517794963b3c5638946852728a450e90e7016a38ea105c293053a082a8b9c271117d45c615c826d071e22fa135c20b041209ac15c516b876a0edc457893321122a241c788190fb622fa8a9c5b121ad39be7378b04a2931b5c0ee8736a1ef15d4859c3e120db139420e502d8a8e158a7d1c0e306d139be0038b489a9710a43944d0b882e29462d185748f530a4410541918c5215e2003c007167906360c8818c80a3171c528400795d645cc1c68051115e) (ReplayFast.packedGroup 6 0x6bc16482faa09b17048264d999b32159a691c3451a4549362a2924b80de333a924c0af064d491e3738833226d491641788f8a487004487891f108d149064b483931e9148fe0ab80b0a47b210c361523b8efa350a667c76b07f6333c86a52398b82225a91bc431246b15343268586a467114c2cf5231812e198c873522f8ebe10c4916c3fb1f6d48ae33388e8a45302bc196522783be35ea035c39500d60bfa334c6691ab148963018ea2a437153490d50d5836a435443a8c6ea447202c76543f187e21b3c38352218a4a124a90fc0931b21487631188cea43719842c452199282004a90bc91511f54856456866111d1484e2a6864d0b1148463068e42a41f244444c46658f021992906c7691105482e2f692098a421f1a903c8350d0e23fa902c13f028223a2901c8ff108e23ea900c0a70b5a34928ffc2af03f147f60ed832ca3f722a445f51f98596285a8fbc8a5118147d6192832d014e0d428f9c14d1af547c627e852ca19f0fec8678df0a3df0e7c18751ed914a2a3a8f5c603114e23028f4c91719d5479e2a386030ac9479648e8ceaa3c7209447f51e1870e0dfa8efc5a70af547761298384a3b7142439a51d984a61f3a8ebc25307820e128b2c259070506c60d89164a3ab245447b51d38cd210b42c351d1923638b28e7c7811139473630f857c944301bc5108df4a1cb01bc87251cb8f22228286ac1b50ed64352202c405117d47268968bd2a38f09648e2c82905521d428e1c81112a547063ee90b109b622f22afc2f50abd46fe3c487248e03282443c8a1719a2336c54e856705f61c0444451bd81c60dfa8dcc3fb14e513ee27d89aaa36f141c8d0c3cf094d4656679919493a3151c8d046598cb245421cbc93113a20e5a8d3c59f0b46114a8d0c06f11a946564848886a32726d454d4fa5915e0edc7d244d789aa135c7215191823e046c71d5171835e44b28b5c37104ad455633988faa2870e34557513784a61f2237cccf10df222f2889c56105f5440e40e8d388df3330c50b86f90ac5320e64182f6a203209c3a84e338ed206d47198884a1e705840ad8380931b42b44c681b8a1d71b3c3688920a1cb06d488182faa1ab0fec63782fb10e6469a867c8730acd425e361888f0d7d42562e08d1ea117038406e815102f1420e4048eb8a0f321ec18988950ea541a618e8756a0cf1ce404b90cca0bf05642fa505780e240fe1fe83f517dd40be4da8aaca04714642f946b382fa05dc359815311f53fee0aa81789db716842bc4e9f836e3a7a3f9c7f30fe200b26cbc087061535be0148027100d33362c58c870e713326218876500221ce46b2846a997f1e4424c4ca1886610d45ea4c71874a0e9c0164bed91a2233c1d283a718e12ae646888cf0e3e04d46cb4aa787420e8c7a3802d09e6233a546c54721292a2607c85f294e715140378a210acd28de1ef8458946304a41c14a2d86fe09ec1c24295852a062411e4a01839a1c7a4f3ca5d1376278e38289e190ea0bda4dfd1ad0c3e447c2f78a8d0be526f60aa8176935f0efc1be4995899e0ffa4c5c3fb0a8e26268d08702930f22a44c2c7b7164d260e36882c913bd26060d78bec92d71b9c76d496987261f7c45f49598da20b2450b493d86820c92493cbfb0db923561c6860305f233242b247e18d1620e447f479d8dd21dbe375800e8dbb14240a68bd28ccb07bc1a2822e8cab018c16582f88c3715e42bd81351a1114be3c780170929138643d8ffa88071da444243d388262942090c6651ab103160628b45066604841da83b707a6180c32a43d3866622bc8a140c582420e3473783d30806031429785b916d60ccc270452f95c22b6c199893c818b0e341da88af058e1a6419884e10b6a16842978a97211a0be45cf8b5316ea420c008876d153a1b74678916b0189100e34c8b45166e16e42da8403159d109e40e875088070cc41c683b5076e22bc8419079153a2a8c54d8cf11a5227e465c8e8f117e37f463c87d109be06a4876840300221db421388e5232a0e348418a9d19e23a3c45788bf09be41e48444427a05e265a201c8af16aa42248dc8d5887a704841c683b7115e39bc34c90d3168a2cdc49e8b3f0c362cd4230876d153a2a6c6788d29139232e474788bf18f242347d08427236e1f441e981a90dba27dc201461b8f0e105c8b485f70c6a3a3c6a98ab30e4a26ec0d48c788a5f0cc41c688af058e26f44db8cdb1272271c55c8aa71d1e22fc26f852f16b22e7c00881b51c1a1dac3ef8209041a45c44d789b113462fec089919306d114be1c6893d08c22d4a270cb6b127a2d92230c76d18ed0f4e26f88af129e46e453e88e50f3a1f8a1c5c59b0a3a356a090ce6f01362d1c45782c707160e1c09083d30b8a16ac2e08acf16722cd403789730a8a26dc4df89b519a21b242b383ed07f641a459f4121871604842308387123a0b1c6758b4120f6225c1988785167e415c51c438b858e0e2c1e985c50b5617045678b39166a0cc4037854509c22cfc0da8ccc89c3247465043d3923a0b1c6758b4120f6225c198806f0f0a1e4459f8b35036a0fec17d8cbf132504862db8b36813739bc04d8121168e0f4c5a244ad88322aea1e9c387066624f459f8333058e0e1c8418a9d1a520be41e9806900de0bdc0d48a9b1afe22bc3fc90ed16822b3c2e185ad166a2ce42a284311b0623542c543d3870e))) (q (q (ReplayFast.packedGroup 6 0x4eee2608450a7730fec2a286cb08621d749db8a2714ce37ac46e8734a76f296c66187031172158a9dac3fb08624ece3ae8d7ca76315146f153af89ce13129d6c545275740bc45e53a9965206d457453a78bea17b40948102a74b009c32453a380b2040a9d0c8fb271623da4afc95f16c6180c5c0539f8a9206bc5f8539d875a17d42f6812909e219229cdc1eb06494e660bc817b0256005c06e539782620ec29cac345070a06740fc538f878a4e3a9c9c68b272320d447b538f906e23e29c6c495092e13ac210538b82ba31829c4c2b100754e1e0578598a59b038c1c24945920a251204dc2e5013541864399060818b0b9406252cb8eba4b2a8ddc75d2599439619890e491ab151c46a4fe9866a46ea003c2e5000d3a7e3cd8fe895631f5c74f464385be2ac231fc63f0052190a804c54d2011251645189448137236c04d49d5872a2752062c1fb01894b2e36592caa1ab1dac86a50e58ed6439246ac2c711a93b8e4548ee2800f236c003509d9156427275dc7611d75274616389d09c670ccc7195161921245828bdc8a922f512b63fd84ac947b1d7c51e505187aa41427fec5211ff940363b6900c9c4b1b4c712535591524d52501c75f14054a2e414928a824322b409050038dd6400a959c6ef2565497e417925ea63f16848ce4995879e26524d7c2db135d0636134818ca1271b8c8494a6b855229aa962c517263d1c4e38992c4a2d7068c8b55261832e49829c2c4950a2212626c3cd8700754e0e2228ff8a47f016491f538180f6017a9bfc1d10e454df64bb8a22a6f70d1c02853798012071c79e537785c221f29bac8c10d4209cc9b9d205250d4dc632885fd0d3d4dbe6618e42a6db3bcc2f6536b85b60efc19253698b1a325469f536785a6029c19f8328a6cb0024045499f8022267c72e536385a63cf4979800925714656484860d232a3b829b0c9051dc14d7e3c28ee6a28722a48a1440591520e34202535d876647829adc65b1ab14d66043935786920c329aac38d117d4d4e3b88750a59b1b2c9665351832e074a9a7c39f11ad4d362de8578a697021c2be534984aa1f22657cc1d195d3e6e6618a5b1f354d1e0f3832493c7296c69489e2a68b1d6c4848882a68721bc6f44f9b9f36158a4e0c82513814d064ec83b8a67f205c62c829b26553aae7558882a67b002c045533b9d06239a99cc60d1dc14cde73e8ee0a66b16fc8c553338cae151430685871f263b8251bccbf146e125a998c4df09b21a9a997c0ad00bd4cb63668e34a6571b2c39b493d85a624f2994c7d30d9a38343829327870e06a41845325864a4c8e0ca81d2a64308cc118819503ad4c7e1f28452a63b15343308deaa6370024081531991d24c5e0a48588a62b151475153138c2e2302988c61507ee158a987c3471139416e193905b065534461df8d10a61b1dcc44c530b8df21002984c43120ce27ca983c19d07094c161df8326a607025c3358588a28b14348a24d159afe32e468a5301838e0c3a97fcac111c94bf65608abf143a33c46ce8562a5f7180c81652f9898217b25e1c77717854bde65d8ecaa5eb1d9c1fd92e8a5e70c340298f3c9abb0cd48dd806f1ab94bc60b386a0a5df0f9c22952ed87ce1162975c32d04360c9a974c88318721c1a973c7e91c294b960808382a5c71f4c38252e192ca01ca7d8c0d301213d266948cf1072a0bfc7a48fb0a5bf01ec2e852dd9d5a22f296dc115232f465c29552d998522b0c4ed52d78a8a3aea96ac5c70b760242969c3e308414b4608085f2a59f35fc6f552cd8c1a4b2e1fd8de30e0621bc60e8ab511794b261f1841ca58f296c51352c587c649ba895c2c922550b4649682d0a5870fb438e4d9d87da367445e52c1865a0ecc47452bf8fa2219295ec0870af14aee24b8a3709313dce1cf8f72a0db2f2483652b9865247fc19352b78266372c95ac00b01194ace12a87cca5570c34184813125554ac616a8309255f0e6c1ce802ca55b0b5c372830d06121c7c390813109e64aae144802ca553195c48388e50b0e142c21c52a7878220dc47f506798e635fc8c685870b1a2054439854f0aa2419a8c6cc731afe4632952c34b069a0062951c6e50e454a862d28574a53f13d409a802c92b7154c4ad529d915a19444418a9d15362a9475e8ea3142a32e452683fd07f60d6447490e10d3e051414f8f76a5374a5431c8f4517d24a661d088d0a053178c2ed8145022640a294bc97f01d54a5646988cf07462fa2949c54717994a463fa83a711a54a3e52e89bb13c21c1a946c5410b6a1af2945c77d251307b43a84e198fba38624eac38d07260ee44ea8946a50f2b1c34f86a10a4e045c4cb5071916241c2942c61f1db54a0e5a3928192062d2293fc7510e9e110493ec1f5001d49ee0128a7f0fc549e637d89e0a047408c2f752778c1e1a8293ac131011549060db92408e530f343945273870e0bf2938c13502520e02937c4f3083949b6456866111c949ae2de808aa4d31394261516b84f645aa933c1270205499636989dea4c718cc70a526184f2095a92fc6e70ead497632b869ea4b7243c467498187fa0fd44c044ab993210cc25583dca4b31b2c92a925324ae4962929cc6d147a494a92cd0cd17a6081c1368bfaa4af077c88d8736a4ab06cc929c1ad17dd49462a28567036a493c1fa82fb05fe21d416591910e0a24a4139894aa49f) (ReplayFast.packedGroup 6 0x1a2c64781f719b221ec16e951099b307dc19695130b2a400a647c2df007607dca0448f191e21a2c34688251e0e23e2478cc8f11e23362647d4ff191e0f141e39120991f53fc16f88ff0e9a5022478c8f111fe5004a8a8f5921ba533a478c3c5078e23c46479121001e1ba4a8e83230ead34c605385ad0b3a34c447b83c718c154ce4bc80eaaa630e14a97c2a9065930d64168c34aa5b168c9fb552b83d60cb2045c57b157a022aa94c1eb0655549e2be80cb0ae954863589520aa4b1e0c2208bdcaa470d0ca8c55218d5a15d278cd4ff0d1a3c62a8fc2dd03ce48a2a8ec03b0892533aa8dc3c701520cb2a36c83928d954661e3951781460caa46ac06f163a23545a35515815e534278ccf1929fd544e914940929a21e74a88d509001d48a61e39228aa1f0d0c00e80d8aa1b0eeca85c3bd00752f0e36f8bc2a1b7436c54e5509889a1d5aa83cc9f2a0b02b43ce4fd79da2168c2898fd6aa070a944335501919e526c68b4c538a42058462954ff815a167aa7ec827105200ea141c86910c20a0c16154fb8b422dbaa7cc98f129553de34680af0e9a167aa7ac4c1284953ce169833d1eb5323e0fa86eb007620e464754f185a60cf4a5d54ef83ee53b6890859ea9d720b4a5e51f188d247c423654e9870e0c42a73c2d3067a4e6aa72c02d083215d2a71cf3d011a009c0e954e199e23dfaa6fc33700222234690cd21018153763a881f71b0d536e3c18754a9b314442284f4d85863d32a6bc5b9285615e2a6ac1c70619534e0fb83c50649534641c883b0075533e78d859ea99b0efc47f540f8cea503aa65c82329930afc43254c785b20b5c00754c58a8a393a8e1c7cb0f8e069412b519f9026470a26bc4d7233d530e48380069d77202c3698ebaa9833cac47c94bd905600ea466c8cd297952fe041830aa97b0c2c0418be8a97707bc19454b98c061782a5bc02d296b2174428828aa96717bc2f680f9180952c61a38345003152be2d285969f670e847d954ad8f2e16ec1a2889ca9570cf416992aa937b1b1c4de86bca95322cc4588b24a94f3764a4d94a2a94b16ec3c88ee6a9472344467863b18e152861b58367059a0b3c1c8838f17dd3ace4058eb31c35527e48e8d32a93b234c467949b8ffe31c2850c75121421d4a128c2510075526641d88f8a92f216c36054958706056408254938eea361aa48cc1b11ad523e46988cf074633eaa46c49f132d522e48694871bb252261d08f46a90f243494a5485877e4dac47f832d06863f6294dc91b2535520e082802d02b20e84124837ca9030deca0f547f904251f6411803a97eb2fd43e387cd055a208401d4cb18baa2aac658547b80f64d32a3cd47915ee1d8c5cd54798eb61da457c547797421da457f547584e60e5aa39c5452326221aa38c75b036e31b413982f6a8df1dec413946d888a1d52a35cb8b242a2edaa34c82513821d3c2228d34a8cf1b2c3ad87029cab0d0c72a54658fd21f2aa31c62b0c4e00b2a30c1bf001d517e043945d825e15e2a22c33f010e5112971c6cd25c5516e14281d6a8b30d0c8555457922a34c2a2ac6e30dca003aa29c287061d5146344803aa5971f4c965544f89e613d42be544d839a2804390944b89e64aaaa24c91d1e25511e6549214a88b365c1869443850a510609a83aea87f0a241438310a87b241c4418aa5149a2a6c65c8a9d19e2195c2a2860d13b6228c7d586a11cb243844749205053e3a62a1dc60d1dc950e63bf8493091e171c00c54378fea1f22a1ac3a307420dbc0168c1f097217c291ec841247950ce4829338a7170ca43a9938b0ea150c628d942f8bea32cc2f6904b82524e8a7ddc1611f753eb67d6904b0d4950b62bc857d0b6a1072a15c6310c6a00b2a14c6270be5509ea138bb7114e2e32a13c8a3115a2e2aa12c7cd0f8e0ab412b54218f8e50843e55423903e3ffc3e588f928431bbca0fc2ab04ad5076316862f283731c47ab5291a522233aa0cc1330615505e9418bb2a82b1fe47b18ab8a827105c8b4871d0e422af427a82870059321e643858c9a5f21ec0af8d2ea823145c1f284c2897b003425e8258a81f12e40168625281b03cc2f7540b8f021d42649c78319255026056832ca80f0704802540588a2500e00580b0a80320ec47f529d8eb617e42a3929ca747055c9d148558d82215435f53ff8d9637c29fec12b02ed4fee3018ee094771d9c1fd84648c331b3470687d31dca204c3828e19023e09bc4988bfb14762f4c32e86670c314fe607c8382a7ef110c2cb53f5858208c29f9c795092d4fc64058b14a7df0f1c78353ed9346251a9f5c07f00bd4fa633e8c3aa7cf1e5443553e5846a0a2a9f1c2bd10cd4f860ed932aa7bf1b345e640ab8156003a9eec15d00bd4cde3e8852510c14976306865717fe15144518ac1157e2b1450e8a2919e229347218e3b0b0e3b84460925d07fa046c21a87df232d28de43488630a4a1f4499b869e844b28dc1128018a7b7143c05b409d813a003a9ecce6f16054f5e13b82c2a7ab16bc96253d3943a40b29e8c1e9045d4f3e2d58596a7670fec9d953cd83ee1d429e5c9051d014f2650b8abf11d93a064528e811dc94f1e142837c831f063c11f53c5928e268c11e458f8cd623a40a4858ea78710c44058d7ca78332e44ee88e911ca176c14f8507150d4ede1fd85450d9637ac9db8a26a77f1b347f353bd897e)) (q (ReplayFast.packedGroup 6 0x50ec5ca5077a4ce235a35bc035075a17cc35b85ed20ee2a8424382a5056600e4af594b72bad57deafb88af11562cb2afbcb3311662ec2aebc86712361a5c2cd93a3024e235a83bc8f3119d1ade1d688910be61adc2f64ff780aa57424e7cff7166222cc5d746b7806a2a842448487054a0accaf583ed10ce1dec3ca87910eb20ecc479890120ee575c32595ed1692247c4e782d311d219bc35b81a91582346c442832f2bee037c54880551e7957de02c80b12ba20382afac59b0d2d57ce7378b1cabe32e8c5b78b5d176e2eac7f791bb173157be7f58bb6abdb41dcac090212b6e221454e8a9b14b632e447395ad2b622d1a550c41f0846002c55055eb890613ac21155e9805200ac1d754b788e60f7c20f4891a96e2244af195d2a96f2244af1803b296e1c6469a803b05561b9416e81a6abcf164422855e58a86219aaf1c1612bbb05642f754b7abba00d4a5b80092bc6121c2bc95d12a85578e01a800d0012107401481032a85577637795d8a96f224400694b72bba1b9438c95e3007603fc0b085f11de612e4adf55e385c20abcaf0c24f034d577e1e1803aabbb52dc44883ad0bda0584ae9c3bb007556ce46b836f0be555feabf95b2a96f574c3c394b6abb73f744578b30abb30acc15587c8a96f003421083ad005252daaebcfdd2b67565c5db5077ab662ed24e7d5810c961d644338901139e1c1c52c8cb920ed273e4e78ba2abab0a9415988f310cd574e006841b00521394a5bd4b72b9b05840ac85f0a96f002408185f291232244a5b95cd090e00dc00490230af257460928102ab9b43bcae655c3ab2a2ed4ae18bb6ab9f32e491155cd806e22440068009083a00a40819022ab7b121c2bc4d69858e35a2a5bc00d296e56f425895be9b33366444155cb8da61cdaae4cb690da62d9aae3cb230a8a2c82adec037112200e4ade83c8ab8b37ac5bc55c392122e62ae0c883175956f6a5b8891006e003400495bd020600a4adfc787083555b6ab68b64a96f2244a5b55bd8d0e17c2a5bc3ad007200dc5ef83c891230b8462082e1001a0fb4a5b8791083a00ac27284eb17be2244963c19b10f922462f686810a42192c959902306de235c170937703422242713ca5d14d256c4add48918ef256043c9879100720ecc3ac82c310ce240444883290612024c963959711d22b0452e8a692b7656c45ad8b7d175e389c5d455b1ab0256c2addcb9d16ea2e6c5a995b988623892ad8c7071d3e2c540da8afaa58f2d745db8b7f175610c47f592c70b1952de811836f11ae52dc28c92b30eb20fb41df86712b5e565caca864b076623a45608a5d1a36235c3ac83ed256656bcaca95a391062eb45cf93bf1765565e45188ab175d5656acb95951765565e4818907172d52deacb902306de235c1df80f906f600341d983ed0eb217b425884bf0a36143c20e802d090e1dec3ca95b10d7a2404a5b81a903865604adb95b3204256e45d08baf2b462ea2adcd58118ee2a7454d8a5b19721c1cad695a0ab6f2ed45808bb1176e2e8c58d87d31c6556c6016800d083a0fb4a9695b0ab6b505cada55b191ae0ecc48f886704fe56c4a0bd281282d56c6ad795b32b6256d6ad995a9153a2a6c52d8cb92b6a2ebc9118ba8ab6b5684ad68e9f168556c6958832f2b622232ad9cbad173e2e9c5d992231aa23a7aad8ca9b19722d0c45592232b1223a2ad7cbb5176e2e64484888318723faaad1c7071aa2488a4e7d5812b4656b497489cf175956b65ce880b173556ae48a86bcab2f0034acb87910f0a107aad4d021111955ee5da8bb716de2e64484957aab2f55e4acb55a791062e9aacbc00d08420eb420f802b09d61e54acb55a5953632e447488ab1685566eacd8b1aab47239c5608a5d1a361c1c4418b9ea87b50f45d455a1aafe4a0447355978be617b41b786710d0e1484acb559fab062e72acecba715f256645cd559b976a2c045d19599836a4ba2acbc03911ae564aacac9051729564e1619591923e219aa1ecb91174e2d9c589943d16ed563e184830f067e0232ac6c34b0611562e5db8b7d0cae2e5aab7d56f16e956265c8865716ed561e375887cab0b1cec5ab843116f1560e4558eb2ab033bec5ce86d3173555f6abe8b7eaaff228c4528bb0aafb2e649088b6eaaf7183475155798dca3b5aabbcb7b0cae2e52abac6cd1c6555ce6d188e8aae3079c0d3556f8cae2e3aab6c60d171d55ae184830f06920232ab4c6cd25d1559e45e8b372acb183459e5563874600b2ab0c4812abf13ac20d555d81f204c41c1555b805a12e47ff555985aa1f243f58fb527f34abc9fc555782ba055c1c255559752180c5c244658862151423289fb1411554e3ad932b196a2212aa8c2e30709349e19a8d26aa9f1474977554d82ce1a84aa5c14b018555260ef880f0e6d551e1fd8a5b1986380c9cfcc6f227e15ac9cf8562aa8b526c46951ef85aa47baaa1d0231de617ca44fc57d00c2227aaa0c86710c20a8413b8789058554fe1c388c125034a045a253d1837e4f426d8c5411b6154f63c4944caa770b3c4da5539905e23faa9bc87b061954d62d392bcaa27169c8ef80870af213c47a38c7103920c428efc08723bd40e636f87770ea103960729038a9b7111ca6d5511a1ba1d3aa67c90d294d524e36f9492a02f027c1a84cd982b60b6c1c28fbb04f60962478c68b11e223cc47790170d1a) (q (ReplayFast.packedGroup 6 0x56400782df00bd59861c68b04acaf017c0074ffd832223d47f3848309e246bc40f8fc527dd375eb1e803a91eb06447fe861f11ea375c0b096572cbf1a5cb2ec0390791595e0c884f1235e3ff42b696570b361e44964965b863e21f2b2bcdd70c9623d40c88ffd0c52273c30f83b307da1d64ad15653aca60f22a81c2b32a05375e6eb87912cad59665a395ed920a2cf26ebcffd2cae120c47a81910eb20fb4314861f28c615cc3bd87952b5e570c4e783b3123e57b41698dd6acaf06447f3c4f12166581420e4dd7ab86273c6eb886704fe0a04160830f2659375e40488e71582297468d8883173e2eb45d98dd71fcd4cb6ae18e6f165a2ca45988b2f2c4a1f4c9965653854a0accac854b78b3a4e8c2fa48f583223ff430f94b70d0e580447a56518f221072a5bc191296e002c1f095b2a96f3ff40c894630c5213c41f6841d296e59443c885f721861d643bd882b0de223dc0d2819b120221741458387139e594c5cf8bad17665956b068c1d1d3d594e4418a9d19e223045a356518076593e01b81591de617d2a5bc1911ffa18ac01c80351de617d4081877b1cd93ff60c884f1075a52dcaf58dc325a6108c005848711223ff42fa88f502c20f240b0862300721a5c43e831f0b3559362a28eeaac972d9498a8b9eac8f298460e8cd1154657ee4418b6b1c862dea7fec19109e2108c6e195eb075a0ecc1f68759139e3ff4b2381612c9657ec01d564b8f220a94159803902c2592c34b86ad10cd592e15282b30cde5642b23c1912c7f370c1d69605801656ce44885f49ffb002c44885f511eb058447988f50d0e5812448c12902b2040a0c8c89103223ff4b1f870f0e325764ad984112bc6591cb24d63b001d591ea5985ef049a0dbc3e495d590960a2aad9d63f0f0e56cc7fe81912c365752ad9d63f2b6617b2b22d2af061d58feb1f95e31ffa5914b23963b03222244b248409001d592685995d4ac8f0eec7fe5645912206447fe9643984a4be4007563f9ffa06441d685ed2bab314c82cc7cb06f617ca7fed0591122578c0c8870f2bb23ff4aec8fcaab9b05847fecffd00753f2e7e5803aa0b34164af183c90322578c82c8be1007541b62f685ef21663fdcade505991220644ae695e300720acc15582a52bb258f45e4906d10f612e4007848708e6120ca3d85791fee0204029807f0bde3224aea86972c7e1e5c0ea89bd12324162b1fc5791c2a58fab20c2c7190158fe0298081054a0aac157832920b208841a855cd875a5734b1e803b0bda3ff429092d300565082b1ec2b320365082731d5f92a8506460c896391cc558ee01d851925a158e63878ed6ac6f0b647394fb796ae2bec5d28b791f6e2b7a8a0d22316560b1c1c6914126a958b62a28ebaac3713941f0841aac331664b0d8596ab6713941f095be9cc758b40c8870f2b660f2401c8ef31cc6235c2f9812722ae040a9b6cb2f162e0b1c1b24e63912206443878e630822455c0075059810201fc1d5828b0059398e0c8878526da192cb1695b307920abc15980392bee064438783b30eb2505c73196372c321d5c5a4905911d22b0468d88850f124082b1bd5b326da58b41e482a5056600e4b1b4e63ab66505c9b6864b112258b41e482a5055e0acc01c95f703221c6438783b30eb20b4cb1b96190eae58e419f8e13065201e4049800f081658cc7318cb91afe23a45b790e716fd58e6387962d07920acc15780392c321d5ca0b95f70e320ecc1f687592c6a0cbc19e87870c9658cc4428aa3153627e465c88e916ba2c045728b7f17563ede2188fb6ac6f19bcb009590ac6b0b4c9798328a6db58b4ad9936d079158ce5da8bad16b22dec5d39223086258c672d8e24ac5f58a45a455b3ab6658b43438f06ac5b00dc77995cca0b32dac5978bad16f62e9c58b82c70a8a1b4c82c922281b3036418c80e0ac572a6c65c96299686589e9118b40ab670644387889110fa17bc2f6805d0d6d06460c888912a8604041bc887d07c6003a35bc3e1001d064635b95e307661d64ad988d72a86233c7fb81271202064408193a3090e223c02e90b30bda192c47995f707920abc194832f169223a45608d1b111a2d12b12d3a9160558762d0961ca7e34fc45895623973e2eb45d98b5927872dec5d387d3278558865d18bb716fe2d747f78bab2c3f10c46be55a3ab8656bc4748ac114ba346cad1561d8b32165c01d961b815a1124007561988e65842b0bcb432c27202c5a055b38d6e578cad983c905660a949b680392c261ac4b0ad5431fee46b2358c6af0d62219ab09d6010d2e219c48f8f051fee550a9b6c03926d958461ef8450ac1f0164058560d95464302b05cbaf10162ea2b04d60110ce223c48f55b3aa860564ad996078d0e23d447986732c025816a81803aac070d241855601890613ac2a155b38d6e550c0ac8ff70bda13941f095bd0839565642e879503aa0eac14546b78d6e0eb4ad99594abff32e46bf88e92b8b21bc4558b572b8a2e92acdcba317621b34acd55fd8be657e6080800eab2b1adcafc9595075a1e4420f83e30be60de443e55d78586219aacad5d7075a57341d9957f07da1d64afe9595007557f61d685ecabf30eec35bc6b72bf1575e1d695cd2bad57e61d695cd2bf20f22afdc7912b2957e61d695d797be00eaacac64b0ce256bcaca88e915822afc68d8cf111062dac5cf8bad1766) (ReplayFast.packedGroup 6 0xfb43ac96d90cea5ba47378b2f16522ba4b128b2b20422214067cc391325031e6b396e3090e11ccaca877b14f22fcc0c896e10af25b9425f8413090641b434b947d2dd25bbc1d586ef0f8a5b4c0ea802d296a0a2c36389bd057a031c067905aaddf1f2412896ed048e00eab76c02d2dd701fc00756e981120204b73d6d500592fce2cd887d015a2fcab72c5ed2d9a17cab71d0b30f32207472b56e188420eb4014802b0bda17cc0ad8ec7274651fc3e596df94d60cb2acacd672b2a13c48d7841d09063f140c88dc328c65b7640f92030d12179480d803aadb72cfc5758a9716095b662f78bb900aa5b5687a800eada33fdc187559594f206446b392030d12207c47c96d1090e1e545f0887d0dde5b4cb6a84130af200b47fb85f32dae1f14aca56d78102003ab6ac3ad00761f2c2f982a92d9d5b4e01484210af20214044807f06a25882b68c1911ace207c859841d0f8e1f2c2f98029005621ec53596cfa7460cb2b5fcb1f16465ade6f58b2aad3f2df45d48deb16b55886192800f03e200ea6b3cd672d565afcb10877b2d3e1d64b558b49119e2404b5b8b44ad9b056c7fb56b78c9657dc8c4c88323122a6ab10cd672d565afc0c890b3083a17cc01488d71fda4e8c7a1805500ba58569968799067a59b410a832aa65b21f43a0832c9acf5a7c3ac96b7265a5884243877b0f2a505c1f68b490c9657dcb0a8b9f175a2ecc5d38e9f1016359ab0ad6a90cea58541f696a90cea19c45a48ef3084217cc01580290c963fb47fb800903a657a4b63832f06224082b63d5f72d8d5886b4f96b7265a5aa40c8841d005200ac33786711de619d432595f707da1d64b6687990be63fb401d8009057e07ac12e9417056a2024b1088e51b462d12b66c5f327463b1c01d96c383ee0cb2996d6b72d3e06443ac96c3090e11cc241877b0f2a192c1f696cd2d9e5b44b698a79265a511495e56d1968a570cb6856d3ada629e49968a93001e3f641958195061a15cc0448fed2a855b4e34086850c8600ec88c800eada357dc19796c7ad8e2212b67c3ed2b5d5b366e18421075a17cc014802b2746056c2cd96cb8d2e00e42909592ad87570c32595f707da1d64859841d083e56bc01484cb28523fb49d1815b00ba5b2c3be96c30d0254ac01d56cb8f321d6419687411a9a4cb2b64cb4511065b1e54e8a9b14b632e44728b43167e202c74f8ba8ad8b2d0c59f830f035255a2b61d6232b02220c54e8a9b1a36296c65c88e911ca56b4974870304e2582c74f8b2d16f22e945c986691d9e4222af7cba317622edcaf78bcf1dc95b0624384830d795adeb5b96a92d7f17b4b5383acad7b2ca459696250d9a1c1ab5dd0211686221454e8a5b167e3a7c5a356b7a73a5a7ca0b8759168a5adcb5356b9a166107427885ecad6f17dcb5ac8832d672a74b58ccf12d5f11845a356ad836a2c62b55c6291b855aa630f8dc2ad4f17b483680371de55a9652e8d1b1d3e5702b4fc1912d3e480c344868721865a8e37881a50076068441688f910ba0ad2b50cb9f16ca2dd4ab69314ad3f1dec41290b3083a107c47c88ff005200aca14885d0d121a1c0818ec7001200ec12e82b50e8221f2230cb3f1dca2d0a0c8c4612d2e0642b4ec791084556d63388522832356d40c884f12ca1449689294aead270b54b4956518f0a5942b4dc2ab054a0a2a8b2c3bb05b64592615c3c118555a6612687ccab6b1184ada969787c63b5ab4ac523007556d60c884f12b6a5a2e3c4879508395a165bc86571725593e0b0964eace3305443e510ba2162dd2adac4612c720644278841d0ef6120cb42967128c618a42b9861f08c20fb43ac891f2a065a2cada569385c20752b48c87b0dde595aadac3b3077a56d4126968cad1f12fc01d568d807651fc25f87caab6b56d4ad7568ba8c60b54957964504f2070cb44d5f907055a1eb418b46ad0b0efc2304fc58d0e20d47e25683968a59fe4848b3cac8b0b54b22567183225996b328dc2acd34c5459c55cd82ba00ea47acc1f074244e2230c19111ea1c3c23095d92cce0034ae695b2acbf2cbc7478b16aca721f47f082d9001d56ce00584c12b65118647a878508c1581e5808b1b12e62b92b02ce6f16651186b0388f52cd21044205960502c2064438c83ed2cfe594c23086232cbd1186afb800b02c20ecc3ac87892ce2118433886ad0d5659f2b38c5f705a659bcb38565391ea58140b081910e321a04337803b2c020aac1529653183e0a2c4659502aca7581433796072ca55a06312802cac0f58140b09606aca75814340960102c2594ab3fc77111e959f6a81803aacf72db42a28b7cace72da4b398b6eacf320243ab5605acd20f84b028190acef2dac5978bad16f62e9c58b85451c861b4c16391b2ac83240c5998bab15ca2c6c5ae8b6f00de0cd4b208d26ace3505cb199671011a0cfc1848bcb2a7e59d65b6931516f959ce9118b66ace3505c709830f065e221454e8a9b19e232e4a9f8baf1752488c5db566f826604d4187566d867a384a230d5c3139e39bc5968b3116562cbc5748b3316062c7c405833311ce32ec230566b88a600dc2889652acd323d4b33c70f218559963c38dcaac7f39bc59095c71d453ff650d8e429fcf0cfc70948f591ea06447f385e52c7a05841e4868727dd3f9e47a81911fce120cb1f857308123ff4314861f0f22594c8a5966382ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x599638c932d88325912803c0c72b2615e404090070f3a3b5a803d5930af2020400780c72b2606449a792bd0af20224040932d200e599427285ed0826006c3cc808f09d60b540df978317be1a04290975f2ee20c241139590aee31e64182959104320caabadc7d31685599616a975aa00f0b5438787190832401c9579664a65b564c2bc8081257a031c16a81912ee25ddc3bd90b32e825d7c99657778af25dc404092bd2eee42cc3cc801b2d72023c338800f2f070b540df803b049e079415f837d060a08a2bbbc5790102022416a84132eb55dc6040808905aa1064badd2af005a59961be8249001d564eb329592996b2ecc5db8ba916fa2ebc5ad88830da632d2ac9d777083e1e44ac956a38c1a2da2ac9d777083e1decbbb80c7269e57ac20f81912eb64b4416a83ed0eb25dc43ca800f25665a8cae195930bda023c340803b049e0df41c38b3f16862d1cb65ce9f179e3832ac9d2d10842003c01592b3269e564cb6585ecae1b0a8c4335593806e00d441e9592ad475ddc0c880c72eb64b4400792b317be5c34b51977eaf035a8438392e92c8e2dac5d9860d17295dfe16a887cad435a845d05771aeee108401580c7083e0644bad92d105aa5d04bbd879517ea5dfcbb886f10bda06843389621065a0cfcbaf577f85aa074c991819706fa0c0c1925771818e0644bad977b25a20b542f686712ee15df699f8996aef703fc33a85f0ae5734141a0972b2c415786af0803aaef35bcc01d5777818e5dd616a976eaee74acc0075771801e00ec12781f1034d5dbe387887cab5719ccad55769903e556abadc2d509ca0eb4957871906fa3a14b2281011772092435b40c7818e1de4bad575fae5602c2badd769018e5d6cbac975f0f2259448598029005613c4bb685a50bda17cc0478fed0d2e0024736803910425dba7f1c0391fc55dbe12b87caaedb5b942bc576b83ee0c92bb4c0c72eb616dc8d697592d521e44bb3d0b32dc95d966e192b8aec75b94aa18ef32ec300dc7fb575f8322031c488920318a3314447c575d85a60d04709887d03362a42badc0c72eb21e4420f57598f0a031ababd6f516cd5d56b7f8b7cadeb5bd45d45753861e0c241a6808c9d8f17cc0478ec6a2ab244c8aa5751884a3892ba7cfdd11815d3632c9286ae973f74ba35669acd22cda520cb5116e62e445c98af514822c3aba4d74711522c72ba3c8c12e8b598458e4eb1956640847585743a19a1ce2ba0c66f0bd9299616990ab26c529063698333086229924ebc80b0da6389470d88e5053614240a6894d1482275c33683b91ae62bb40628b0681930c94064832c996b202c65a8d72ae7f16e495e55a7ae76569c4418bad16b22dac5bd973d90161b4c96b573b953a2a6c6618cb911ca5ce44058ba916ee2d9c9088b90ae732ebc5bc8b9324222da2b9bcb33176a2ec45db8bab16022d748948b1b058e0ccc8f68a9d14495cd628e8452995732ac8785733865e0c42b98cb2d1c362caab97c059001d5cb65988b270c1a2c82abdd1292af55cae0af972aaaef55dc5da572b82ae17c2894d12916dd5ca6aa087c8ae4f19d42f7905b029e211c42486c2ae4b0214a6b520b897e482a904c4bf24115c8e593865716455c86169833d06115c7e25f86710bd95c7659b8b47167a484459c571b8bde17cc3438ef2ae3305140765717972235cc5a8571596c62dcc5878d0715b15c4e1b48365052e08fab88d21116420e348bd8b2116ce2b4c5778e8f26aa10cc19b865509be459ab04c8a92c115c3e5858b0924222c3ab86c6892e1706449015667807603dcb73802c818f599c063570996ce2d7c6f58b4aae0f2ea45be8f4f16b55c165ca8b6b0c1a59dab81c0f7001d5c060378d98adff2dcc3068b5eadfb53e40dc56fb9b3204747514c8199022212b7cc87d25d61bbc6e156f7867a54a2b7ac60d17215bce3e382ad0f995bc641b901aaddf2df45b68b191a0e2b8ab74c1bd034d5b9e41b82470f915b8607e800eac1f00ec0f58325065a0d0cb0756d991fe57d42f656d583920c22b69c66f0b2d5b1eb638b44ad570c2c110830ead4f5a9caa196cd0af157d628d8ef29acf09ec1874473ad4e550c2bc86891fed031e0c880c72d5611ccb45879500521394b5c85f32dca023c46b8fed00b23b1cb0a8f4288e7359cb718473090e031cb558c09206a235c4808847123657d42098c712be557d6b558421075a00a401585ed0be6023c8e18fed00b200e4afa5691ab8639bab04c38d06d156562cd8dc380a6003a128c6ef04a21f22063d5951ace0fb43ac80c709e2370c2b994632d521074b4584830ef65824b4888092da61efcb2980cfa82e39bc5978b2915d258945988b2b166640840678c76ada75b0400780fd0bea192c0af96d305b2017ab60c6ef04961f32b48d609123e416c87a8867001e09dc3e480a92d21582648f947f10ce09dc15e968f0f95031eaca8d67018e5a2c3ca80290056139420f96b90be65b940478fed001251fc3e582570af200e415f86b12c1151f604784b9006a416c2f7815f0cea017cb6a9592a0b703cc07e96e6a02f0cb41929017001d031eaca8d672dc61dec239848703221d64b7084130af229e45f980c720b6202442396c10cea51f2b69d4171cde2cbc5988b3320423f7475b56c18eb25b04a3ed417168a41b64418a9b1972388e5a48b39167a576c711505ba82e) (ReplayFast.packedGroup 6 0x568c1f086750f221e14b828aa10be55c162db976caddf2cfc59b8b3916824edc59a56c9967e2cdc59c8b41292f4ee459a4e279c4e2b048c3431380960f8418985eca77f2cfc9df8b46a0ef525c35f448386a20c9a189c04b07c2002cad183130be6023c83b431389060c4ab2ac3ed198b2cfc5a38cc5168556de8c38ac11a3656a44428a65865e2992860c32115364302190ccb91afe461c5ae8b7f175644a46f54313ab6e19cc343804b07c2023c01d8683001a0f8c5fa95a3001617cc7f6802704ba048c0c8831306415836b2a8b4286430fb43ac832117662eb45cf8cc58fa6583460e8fe486430fb43ac8883153a296c5a38b3f2eb63f945a14313905a273c1f183ed0eb2102c20887710f12172400e976f11f2217415a81db06423b1418980df198a5b24b828bb2ad93220c54e8aa3198633c46948c292e2a5bbcba38b412e1e5d5436997110e7156de02595a307c2023c1f18bf50be6002c7f69775004e0f7cb64877d2ef2247cadb803910525804b868756aef319c401d88291e2d5b264e7864b07da1d64b648b48aeeb1c6400583e10be6023c93396e50c961d643b887892ee72d244e78b45230e2b0468d8e0f2b515d7e5a2974d9692241c59e562d96862cd459b8b392c5a2d02b95cb09036a2bba60cc8d7081a3062b0ad61516ad584e5a188ab2c263adab65cd4924215a96151828aad2f4abc1be569383ee0ad2b24c1eb056958565b48ba516f257562a28deaab8b22ec2b555b780760b0ca3e55a3ad2e012aa3ec5130a42219a947d73911ca2eb45ac8ba716f6482e56086d31eeb29a46b94bf5811e482cbbc404b80963dd40258bfd17e940164888f2a97eb2fd406382270096401484385f301f23f34b28500597ea012c0638191200a0b841be81a51dad40163bc87850de23b5a5fac04b17ea3dd62f684e52ca12fd60c880c7200a012c3c280c70f2242ccafe4483a82e107e339968680970644063804b083e4014adb8bf50322031c025841f200a4a3cb0a879909063dd2802d2b30bd63dea7bacf752bfa3b2643d85eb1d913dd680284e51836568c80285eb05b60e1412682530f8600b4098800f28fa58ea5fac04b018e06447ba8bf4ab6f5a2c27295fcab5f21ec1964f7585c23dd25fac41f0096031c0c88bf4ab4731340074bf597ea17ac603837ea51f107c02580c703224a3c5fa85eb19fd2fd6968808f17e94a3e387841f0096031c0c8900509ca17ac7bd90050bd60b6c1c2928f049a057c007802d2b3b04c402f528fa00a17ac1c282532c9140162f983750f993ede128800e9ef70b847bd4c4d8d120b8c08091d72c75107e2f684e52d16107c02580c7296609342f780ff0bda12fc0c88c4d06fa358cb4995d4989b30946268285001e1bbc808900500752a9e40f88fe883f031c02594b3049a1c3c3e487192baa012c06385ed097e17bc07f94b3049a1c3c3e493890e3230946268fb7001d012e0258901119e012cbba941680975854bba972b2ee6031c0c887592ebe192c84385f3011e012c9478795083e235c5538375108e2174acc803b0d022d245a28883153632e46bf96172b8a2392acdc80b168556660f282b4a51f012cbaf96152eea5dcc113875911ae192c1f683872b364f0c58b8bad15fa2e7c9478ba6a78756049e188ab173a2c54acc8afaa7875604b9c8b3f27e24ba4ace81b510162bea025c0c72ebe421c047864b2c2a5dd4b9582e102fe5dcc0c883ed0eb255fcadb87952d4a0df4127803b0d0219c4ad795a3196a4f0c44196cb00954f0e5d68b5927862e7ab65d58111062a745518a9b154a296c6148cb9149a56ec47287031d3e0a7c3ef88bb16f22d5cba68b92ad4b56dcb45802b044e031cbaf90870be6578607c83b080972a745518a9b1a3633c46148d7f117e56ec3e987df174a2de45ab8b931e9e352c6f5917700962482adbd7752afe5dcc11380c72ebe421c2f980f9011e192cb0a972b05c256040c883ed0eb21e64adb96cb06fa067c5218249034a578401686810ce2104cbc096a12e764c24b52888315662eb45ca943b16d55b2e1f696bb870e2cfcb5d8bad2d962ecabafd615018e5cac1709773044e06441f687592d725d7c3ca824906fa0e84b5d8b44af07079c1928221034d5dd6063972b044e0644bba8c092e3603e41708c2d105a093c1be83b1057a0ad40d0887caeeb0644b6c5773818e1c3c9bb972aab4f569cabd575f8bda17bc27280f900595ce68108eb6ae57398c06356ad81fe0e12b32c77b0efa5b8ab0ac771018e1dec85992d1001e564e3759376a5ff0b8437595e103e600ea7dbc249034d33167db8cc52e714a3e0da90d3101622ac94792fea8c3085415a5309ad5a2bfa7bdc2550709089e063819105aa564c11384f10ae6518c9578f7b2c89089eac980c705aa089cbba9309090e15c444a841d061a21f4015819b0f26074a984d5930af2020406382272eea0b540c8879121665ae498486812e554c2611380c72b265dd495e81910af21e4485980812ebe3412803cb57174a2b7c57d93091f6d089e063934f2b260fb480384870ae25994859841d2d724b442759615044e003c16a9586844f0b543cc977328c21e643258759061a4d5c19782272d0e174434195912b5e55fc4048eb716895856ac99007090e031c2b8966521664b4416a81912e7e1684baf9614aeef2abcbb8d75b167d)) (q (ReplayFast.packedGroup 6 0x108c24394b7183e4b4c2fb95c117ee09ecb8755c188461e54210800d07da1d64ac0825f2ebe591cb068bed18e252d40d487072b815836afb963f2ced57be063804b09e23144af75601905a23f2af7c04b09e2031c9048421019e4e7431283ad0bea002c21184872bd646bc2fb83ed2b7e040ca5b814f0d8a1d6448095b4ab83592c5ba55bf809613c4063920925a63b5a904d2092b6f012c27880c718a1107e20f81f8a413033c0c89203018e012c90486232c7256dc3c4975f0e1e17dc1f687591d8a58fc5a255b7809658e4bac83e1241218bc06785f527460f7c2cf52f79106202c97b5209819e5c2cb1c975907c2033c02580c707be1d642fa85f707da4824a0b95b5acd22d12904c1292746167a860c5392b69031e06781912406031c067804b09e21e148d794af0f221e4c96490b30c3e18a431585f7032217d49048ed727462d2468296172181569eb2282d504f25a5a904c0c70f0a1e4485980cf009613c48d794af2592594430f862928c61d645e49699101248245608a6916722cd45a08b3f27871b2c6b95209ae0a388a860d705277e3f74ba38d8d1c4541b65be8b5b1ae62ea2713c81f1791031e0c880c7019e480a532c43106271b4c39c42278fa62cfa063c0c7019e012c2b684f11c4e46bc2cb40c7809618a4713861f2b86518c2b985f707da1d6406384090f32089caf78cb52c46220cb8d8a9c844f0f8c1f08bc917ee5a6440482792cda570cb86906d2aed031e02586291c4e187cae19463019e13c40c883ed0eb2031c113968b14ca0c4c080800f05c20924b5d837c862717d41898a2d05c61ada532d463049a299443d86ef2bf228b2713c4112c72031a532d4630f9a17a4b7140cf809613c40678a6518a31e14b4e4a6594ca24040c88c510096187c314970514c9354613d87cc990f39e42188c8694cb033c02585e50c9613c42fb819107da1d643c287910f261de48d792c9084615cc314861f1c4e299434291252de63b5cbae957f1aa257ba713c91118a1299602580cf0f0a13c43c884230c5215cc3c992c90ef2192c1f6875914ca3b5cbae8e2694cb012c067878509e21e44211861f0c52518cb2887790c961d645e48bf7101209347118ac1145229a459c8b35231e2d0238cc2ad05521d5a20fc2a92d49033e02580cf0c464304baf92092182064402585e7019e307c20f95a31896595427887590e32108c3bd8795168a57dc3258b492b020fb49e18b3f230e2b0452e8d1b0e0e22140d48a648e332d148608771019e1e2438c92090322012c2f38c1f083e568c62595f72caa192c3ac95b721822d22625c3a11895107e860804b019e188c3178c1f2caa4824adf85e709e217dc0c8975f083d430602580cf0c46307c3438689121a580401d882d27c5107e005864b07da1d6420f84230ef65604b7195f721822dac5bd9677173e593463881a905a6563a860d5f711062a6c65c918716fe4c545b7441f8c961d6420587712dc657dc86040cf809613c4b2a97150c9204d40998027241256fc00685e70c9617dc0c883ed0eb2107c34195c32b4e108caf7877b0f2a074c67f80cf2e665b1aad3d715083e482434195c32b7e012c27896550c9204d409983e30c961d6438c87890ee23b5cbb9557b827e4a1a20fc04b09e25954b8a8649026a4824adf85e70c9617dc1f687592af6107cad384230ef659d4b0696a0ab4f192cabd83e307da1d643b896751a82273c762967717965d1aabdc3ed0eb2570cabf957b2cea569c21196a12c8e1dec74f973b2b81569eabf95c307da1d6420587712b4d5c56339804b09e2189401686ab0d5a4934b2a92090bee0fb43ac82bd10ce2024b8a94170ce655fc337864b2cea57bc4728abf2e3733c42305715ab7e493402586ad0d5613c4312802d057a219c41482ad241219ccabf866f2caa192c2fb83ed0eb21c64205828b282e59d41908aad2a7d5956904804b0c5256fc208861f0bee1d64b2a841f2d6b5ad45a2565588221d64ae19654ae23179ca3196e385b628b2afdccf511054826adf83e3001a012c2f284f107da1d645e48bf724125bcc404924d2b4600ecb7195fb284a009c13d86492e1f3f7c46855fb8d12192c2fb824d183e570cabd9675114623945608a1d1a3657eab3ad67517655b8eadf804b0bca0f8cb79924d241200ec34486292b862fdca318279049a102420885731792202432585f70eb25b8cb36970d968e3f74ba58ab3155a346c65c888311ca2ed2adfc04b0322031c278970d2b7e1082b86c5e728c60c4c6038a2c86270b8412483848097012c18983e10bd95af62df92bcad4716dc83b4bfdab022ff2ad1c6810d0a00ea926c6710cea00ea7f6d7550c1a5c5a763d6a317252ff652e8a690e0656ea550caa11fca2c52550cfe521622bea239cb5715f62de458a8b69249a2b7a189c31317fa2a840c8847312023144b82447380960f841f18bf52b46273c55083130f221e4c3bc87850c96003400583ed0eb211cc2118029005657a47638fed03a65c6caf897531aa3461c7378ac114ba5af2239c1910096002c1f0831307c62fd4ad187790f261e443c2864b07da1d6423985bf0b4a223c7ec8c511a0a389a239c31300960f841f18bf52b461de43c2864b07da1d642398d50a77f39bc5984d519692273c8c38b431aa24efa713cb49139e389c5a35705acb22d22550c04b0626) (ReplayFast.packedGroup 6 0x1b94371887b2ebe003c0808c250bea307c9628a2d076656a4a7f9668ac1b2d245a293772c1959a654d95ff997257fcac492232d0959961708385056a595607f803aac1b107c06787232c9a5832972c2e325c959369a781cf183d5836067841f0e464a6c3c487592ebe5934ad48a9b19725832b26c1d1050a290c73b564b9c4a2d0ab23cd8f11cd58fea31857cac4f0b540809627184958e69008aceab8317bc2f680f9096a00b2abdc5f7093617b2a1ec101184a28b41bf85f528c64ce409a86c189ce1922245c6c309161b02904ca43241207429e3d67b2d3d107e20f8789019e4f1c16a8d70a78f1b84520913700761c8c07f8a4317ee4f1c0e883bd1ef54f1e14281c5180e0e0a9bac5451d3941b654d8cb9154630a44738c5910da41b289bc823226d4ce63109680a65f4f1c0e85151a58a167a520c4bf10421f1a20fc41f16911a762fb946311821a84130957a883f107c325957f0f0e1e243ac869d14822e9c5ac8bad16f6202c73c8c291586505c4724a41a82e55fc3258a4116813ace30f85749483220c5518a9b185232e46bf88e511d235644058b5716f22bec6a584311e9e58fc6f5469d883e192cabf87870f12033c3ac866f0d021a14ae1869d05aa2904af7810101024cba520c759019e1e243c3957f083e192c33786810d0a570c34e82d505ca0d4c5208ba716d62ecc5d68b950c1a202c75988e503b62b14526869f2bde247c292967d281129064418a9d15362a9468d8cf1197229344728a4110162ea45aa8b6717223b3cb7a933920923eb6a3a88c08d3b1a745d38bad1d66076c16d8ed728aa574ca04469da2a21a745d48af916aa2e945898b9100760ccc14688891d6e2a7454d8aa519e232e4526894911d2482c0a485750afa169c03094df15b91a768a886f30ab2220c54e8aa315362a9468d8cf113f232e44ba8a4d11ca23a46ac829f27e2202c5d78b5715f62e4c7678ac7241615d42be85a700c22b7ca6f80111b7a05247d68bd30d3a2fec9b9c3931181482e47488e5053e17dca3188c10d4209849b95151a2a22e9c5b58afd16b22ecc5d68b17172a18344058eb311ca07745608abf158a28745348cf1149a44fc0c893391f56412421587db17dd45464418a9d15362a946788cb9149a2394474829f27e229044058ba916ce2e444a496f522a1290647488e5053e2ebc5ab8b69172618349ba9338883f2d24a1e841f0f0e1e2406795c1148258e4905962b8aea15f404385d0a417518c0e794550e452906ae18759196a29045d38b59175a2dec5ca880b2416276a520c7592b8632d4abf8b4111062a6c6bf8cb9154630a4b1585ed093629045ab8b7915f62e4c69f8657086219a47a78deb1a9658fe0a488730aa25d0a520c883153a2554369880b0f561f6c520562b91062a945268a9b19722a746788d1b0bee518c45e826114822d5c5bc8b931a7e195cb1586590cd245dc40b89529483220c54d8cb9154630a454e8cf11016389470d92230fb22904b1588e505362c2c7d58926ac730b540048101184a0204b138627039e5912ae0c7871dae1b8c37295c12b7f53fca2a559b945a518aa1ec41f019e187c66e8c250bda15d42be85b9223e515439181cf038e56fc5dc41ab90163ae20c9c1ab059207740c953a58976003a947c4bb007547d60809454998b00ac9d2441f9692107c8fa87870eb233145d38b6b16b22eb45bd95772e7933163ac87890f0e107c8fa928f05aa331461295ee998b1d643c48787083e570c8fa8883153a33c494782d5196a55fc06785f711820e1caf785f705aa002408085f51a4e139c662528f9692570c65a957f287a566c5d6957710164a3aacdd43d2b522a6c65c8b392b3658ae4ed8a40a3eb107c3c391f50bda4b142cf8597014e174a8fac41f0f121d648fa82d510fa1b8c37287112cde192401595f92c4d47d65a4891f2b8647d41d98b452c5656a28fac2db1f9e0dfc1be81290c9200ac2769541055a09640cf91f4ac4f17d427392af1a4f3a141c182ab04b134864818b6d17522bfc5ad8ae306660044693806f1a41588e6148cb913af275c911560d876658a2af7d45510f956fe25a800e883f107c61294b6ab6f0a141d8441fa82e2d1c3ac80cf0f121e1c3108625005a17dcadb8cc5083e568622a82db07ce21f2662d2af05aa073c958830f0e460cbc03086e30dca33141d99633110a2a7454d8cc3197259cc71d8b7f16ee2de440595a0998b57e4742441f8bee55fc59c95bf15662b044608b43070e0b6c6628a2d06fa17a413c841f0dc60faaadfcd1b2b7e56a45d3843116b1107e1be8249083e405aadbc7870c42189401695b7255e0b540e7887d061e1b8c3728dc30b3e57069628d619ac2003aadbc7590f121e1c3108625005a17dcadb8425258a56fc5608b432b8233161d98cc4ab835704abf84252b7e2acc46083871ced57062fa8101049209140078449235d56fe5348d1b2b5206445da55b78b3e02b4a5bd4551dad48261428380998b589c5a44191974e38945d640cf818e1de40678191240633128d7c03b01fe17d2662c04b198a18a406384f1235e4822662c0c7009646bcb3284f107da1d64904861f2b863312904c77b084546be3b880c7ab6e033c0c89203018d10865b3931516ed0eb61d08c0e818f031c90483ad009613c421080cf2bde17d4005862f2b7e040c01a8623235e))) (q (q (ReplayFast.packedGroup 6 0x20243e48235144a0da44718d3702263d3c4bd89b8948b10c45518c2920da35cc39d83b5076e1b5c49547a991061b840a087a8944b0e3416383628f5341b40628b0488d71b845988b1f16562ba45818b2302820ccc63b8a9b197219a46bf8aa3185210c47b48c591d6e1cec0a592268137576c2ea858108d62ea45988aff16b62c649df809b06661a64442920115362a945718cb912ea004447388e91a32205c4ae92052a9511ae2ea846b15f22c4c595838d058e0cccb488c770d32480454e8add19e234a47f48e8f26aa4234512446b8b02576c37085d50f525a4434c866f2402291423588090f8e130496294ff0b3e02bc7db4a4595ce2b241c682c7066a32047f48061250a2bba235c9d718ee2a6c65c88e7018a11ac58349d786660cdc565446b876a0edc0628acb066e00444468eb715462a6c4ae89f9197211aa3d4c6e102822c0c574833318ee2a6c65c8aa313f224e458f95db1d6e239c32589d7164e1ea456690d92e5a3ac23d4c65b029a0ccc63b8aa3127200443d48d7a93af05342c085d50d32480456680110f522574235c4ff085e11aa3d4c1df0f5105064048a990f91012ea0b804a8187050406143d788d211ac26a852c80972d245a3804b0e1a0f5c5a24971871e0e441ab8d9b21110f5e3ac8883139e1e1c3c4875915462a6c6148cb907ae2be457d8aed101638944728e79084a192c4458af087af1d643c383d7168119b61698ec50dc61b9438897652a6d0f5e4e78971153632e45518c29153a2d0c67885d510161b4c7128e1b244655244728509076e0f5cba78f9109be1f6c3368583086647b416790cc8cdb0edc4999089148a184c33643d78a121b4c405895506aa0d5c8f687b51b360f5c25389ff1a6d25c654d8cb9154630a458f8b2b165a202c7128e7911ca1094591864b111756fc76247178e2e031a025c7870f121c343ac888b12e21c5c02549718eb21c343c4878713ae570c4458971176a2c0458d83331c6e2ed458d8b0106662edc599838d058e34a417c806118ea15f4b9b4c758cde5d0490092c52c0e53ec2cb497192e22ecc5d78aff16320ccc4448ba910162d6c5518c291c4a39e42128b7d0cde48042cf8597012616846904971920625c45d38bad15fa2d6458b8b2f0aea16e440582c7071a15f42d08ae100c22dec1988e7918ea0be24ebc5d513ae2eac5da8b332c0a2edc5d88b0116360b1c1c68699066632044428a9d19e234a48f68e8f26aa42dc2ae8a259f42137c4d549d7939e17544eb8ba917662ebc57f8b19277e0ccc34c8a251109275e44589cf13ae2e9c5d68afd162e2cbc0629691071a58cc911866f157e17bc4e480e326d9275e4e785d513ae2c0c58a8b132d221a644418a259546588c54d49d79106273c2ea8a9d15462a6c68d8cf11a5227246148cb91d4e5a4474793550d32137c5128ead13ae2bea756c38d018a42dc1998c5909f723a468c8fa109f53a9e54d8cb9154630a454e8cf11a362c7c5958ae9165a5cc4199880b2282389475b8e79084a1424215864b029a2c8c86682cb0b3e47b404980a7008a537c5664a2595f25c2c5d2488b8bee222cae1861f144a2ed45998bb716365cdc1c692012c8128964e7897117522ecc5988baf15fe2d6c58c8b6d058e202c3698333144a2a745518a9b1986285c6148cb9227e15242a28e252a9245244928b7d085e34dc5e9920111da052c690497192062e9c5d68afd16b22c5c5978b6b10160e341638ea712e2299c0c88e79084a2dec33792010b3e2b84049801100de0cc40604ea79a5247b44b9854515c248045bd488b8bee222c5da8b33176e2c0458d8e8f06663ab2445cea717522ecc5988baf15fe2c6404d83331116488a753c5f71d4e2e9c5d6965f15fa2c5c5978aad018a573a753c5f7139e17544418a9d1d4e2a745518a9b1a3633c46148cb92e9e5c1c57c8ba516262cacb85c0c522815c1e4e7970716062c54b48869913ad5c1e1c68ae9165a0ccc40589d70da61f64aa492231d6e19744ea4eb19d625d2ab63ca7107055aee12a800e8f7b1ef41c156a184fa0df2386c41f0e1a3b5aac7d463204547d6a3185ee9f2b480c33987870d06192cb5087110dca1b8c43d87592d0e5b1cb15958f23ea0e1cafc838504b20aa419680932d762ecc5d68b9516d62dec452860d1f2a439ab5dc883153635fcb5d97552d4a5b8e7a790e716cd47d6372887b23ea349aac7c027145a0e6c080958ead8f480c33996870d06192c3ac85f72cee179c2f28387255e0e6c1c2942904b20aa419680932d762ecc5d68b6b16f647dc7c990e6ad772d0c4418a9d19e247dcb8356a5ad0a2d6ab50c3bf24061a1c371887b28aa0404516837f076200a409a969d898a4b42b4bc6e3001d5a2e1f5800ead0b2d2c3068b50ad0358ec61253a59e5600ea5efd3a517bd59f63438c3aacef0dfc2f39202a687107c06787232efe4d0a9bbcb5b08622df29a1c78926864ddc0e853438f12290c14289ae883f033c20f93430dc21c8cb2688f52cd31b843c488472c27290c3e448f591ea233ab06c3a1183d4d0e5a48b452c1a1c4443d841f25365d7c3c387592c264d3c1cf91ef0bee18a41848061065e223454d8cb92cd2192c2f38d13076659cc9a188e8acd31b94371975f001e040468985f507664b14a7f95feac27583420f929b2ebe1e1c3c487592cd2192c8109612acd3) (ReplayFast.packedGroup 6 0x22145518c292c661b2c54d8d7f1972356403388e88187012c7408799002a2cdc061826d91462d1a061c759110a2a8c61496330d962a6c6bf8cb91ab223a4353806787722ce2011d2af05aa007e1bf837d01f2573a00ac04b1d021e6485b80c316822baca7d8759003e0054442401f866e597a00acb370eb22a8c61496330d962a7452d8aa512ea24e466194fb08b6019c00f8023147a06cc1368993041a0fd459e86570cb6197492c895312ae152c4a089ef002a10dc03287350aca238434d8a17009202fa033c75929f6019a4c2c8af1309030e0618b4098b3446c62c82910536081a753c7eb019e4a12061c0c315d51a9e2a085a91a4a02bca3f94ab0fda214475340c38eb2220c06190b70c96012c3cc87592c7e0cdc9a086a72b16454c57146a7954630a4b198a9d14b6280c35353418c962d8c569865722a62d7a353ca9d23f2228c5528a4d153632e46788cc30c96116c2ea86a72af659a468c934116e51a9e451865b0cba18344a989451182283408b852b0d4d59a68a98ad8acbf192c59e8acf0cae454c59c563f968e2a7452d8a0323f2228c3ac8aa3185258cc5528a4d19e2116cb1f8b632c83196c32e8bd312a62fec50686130a56230408b86a6ac7f2a7452d8a030eb2019e22d8067167929563768a54a957165c2cc8fb7888610fc0568fb680cf2a8c61496330d962a7466186570cb6197403394ab12ad030e3ac888300961e6485b8e8101862d1ab19c1df102e4caab11cb6d07fa59d4b03c4df0e05030e59b8a9d23f22a6c65c8759154630a499f8a5b1406228c6788cc30d321754abd88e71a3220249a0954b01860cdcb1c8b3881871d640618b38ab9f093401640c382722a944ba8aa318522a7452d86cb0c9616a490085971a4a2b3c2128443087e02b439c800f018609440ff87d10e094a163f584b90c4213da8fcccf114b61f74a3384db1dc127b63658a9d14b6489c5018aa3185233c40da93130e0e2fec4a3894b07ea27b494290ad23f224a2abdc6cb153a296c9138a9b19722a8c614933f19e2330c471814d0e6a1424aa5c8a326822572a80cc1f296553ee31192e6a9bf12e427b5313872a4c4aa55c9ef25094db60128bfb14222f4c29592050d493ace2da8eb29cc31d641f68e61018d276613c93508773439ca398545029201242c380331942276416683b89f5b50cc3068ecf093a3eb2740ce8116854d063358bd323222fea033c65d00cd464630b919111814a1600281dd086e1ce2913c3fd0fba1c0a740ce8116814736311891b2a013ad628291a09d03012c3cc8759216e3ad457545039156239455f895519e22b0452e8e8125c63a7c7068c5509b609bc08f85031abe46827c6ca9d15462a6c52d8cf1185232e49718e9f1dca3834712933f244609bc26d811f124d3ad67c6880b11563ad27c6cdef2b02116c4418aa3153630a465c8f8d1c35450652d8cf126513e367129223101622ac0a6850912aa077c019895713b227bc1dc85832282285a2c1c5090b063e328a0c2cf06be43341ea8c3ea16f012c59f4ded86661f9453b8a7d129e01c48958ded05f542360a7906d824605da7b4c5410b521af2761ce250a12386c4428a9d1536296c6948cb91562380c911814d0536249c0198ea526813ac614a87b49d5b187c9464ea7a6721af270ac1b525c5366e4aa8cf11dca55ec62a4d21815a10fc0074c8ba95657a4b904c839656202c5964c41810215f2025c04b1691107e6208c828097012c20f8c752ebd320e0e78c1f221d310614287ef0dc2071c63884b928492b8633a85ee911729d4561441f80961c5c3fc841f1906222c3708723039e071c60f9425221e12e4638488b968a012c3fc841f2bee320c63a87870f121d644418a9b1972461c325888b2b122d0c4058ae091170b4c3368ec51116310419f92c525de17b4b0c86290ba52b865518a9b185232e48c38b3d0c96195c5708b389907012c63a87f9083e1e1c3c487170eb2320cafb8e6f165e2cac5818ae9163e2cb459390212b52202c3698a9d15462a6c75b8d291852192c32b865d0cb638948a4954916462f4c212842b29fe51544928723059606a44da804505f5320e3fc86e10e4659a44679139050a307a63ac7f90c4638525dec5bd17792fe604f800e95c33b1464595be948b020c18849cb8daa1cd2386c59f08f61662235c1290be9026e54e8cf11a360e349aa87d108d5012e386804b0dc2026c7628bb70f122ed43f387170eb22c0458d8b33071a0b1c3708723066606a4641409b8e2e026c02587e70dc21c8c0e7870d038e509426084fa8f533d3c59c44fb9a9a003a1ebc0892c7d050607b85ee81371c34aed804b0fce1e1c3c487170eb2026c5d98b59165e5a44a0b814083fb24cc50883d682832c5c59782c7071a2bf45d386e10f361bcc062846b137629a427d8b7b08621ea40a08b17165e0b1c1c688e70e762afc0fe8cf113920bf4b2f8ee31f22047426f927a8f5326ec5fc8c7889f74804570833112e60be45b58061239911ae4e58ac106c6239c11a8ec281371c3402587e70dc229043c387890e2e1d64a0b809a8187052c061409babb6175404d846b2d221a644418a9d153633c469489c919721ea45d48af916260e347479355018a0ccc84684df09f641b23d4c883153632e454e89c919e21b842ea87a915fe2bb45738af1071a3a3c1638669148a)) (q (ReplayFast.packedGroup 6 0x1f0c2be91df11060a2c182801b154608a4614954aaa7f012c325855f1a32564413095db002a1d642fb953f11062a745518a9b19e230a465c974f2d8f3b843ee97070cb61974b638e8f07225df45895707964e3a3c58756c796065b1c595553f8eb2220c54e8cf1039217dca9f9720ab2300ac30f8cdd25f25c9c7fb942c9a33192c68c80150f2a331497c82c100565c1cac8800eae0f1bbc1258a792e1556462f785ed01fa12fca3f95909f3742b453b4d199a32157c00a8f9b0582009c32597070bde5c7c9d180fd00ba00ec12383ab051608541108328ae0f192cb74d2f905820eac0dec00f037a092c1454f9b8eb2220c5518c290c964be43ac8f9b001e1bbc12582d721ea5ba4404954b83b64cac5a04f9b839217bc02a966c9a3309842af879b002a1e540fd87590bee346453d8bcb2a9529ee5d48b5b16da2c6436583fb25ea220c75181af153a2a8c2a58549125242b46618f9b13f229ec4a0856b0fca01bcb83573b802611b2aa5c5f72e9534663ac8bcb0baa1d6400a81fb0f2a157caed82610d320b94b9c81c9058254fcaa5828b0dda091c5208d18ae732ea45ad8b6d16621b2c1fd92f511064c547518a9d154621dc4e48c29131a06040c1932b11c6143440b836b028e2572aa5c1c90d320b0413095db0c961754a9f828b0496091c00780c30bea12fc68cc03b02722d044418b37154630a454d8cb9267e2a746618ee10fba552cabd8d1881870b64061455f8c96012c00a87950eb2157c3e887ed04da220c54e8a5b19e25cccb9bd57117415cce3e88ee10bee52caab8cba916b64ffc5b6543d825a1b0a2afc04b0abe2cfa6b0c4b92565157e00a87950abe3584325826d049a55c4a1e570b83ce5ba2a1ec64b04da0b04015970f001e0404171943d0bea12fc48f854310ce0ef4a3f56c79f565df26b0c64b2e1e187c66e971f184a03fcb85800e8abf1d6400a87950c965b1c4418a9d14b6330c6788aa31852157c6b094b2a7f30ecc1c24d618c965c3c9fc825504a65ccc6b08648ae6704cc07c85f5097e003c9eec2e3287a4f7401d53f98c965c3cb9993f90c915cce07c81352e630b6c1c15715a7c212e43e6570f8dda13045209137235d358625c8d60ab23150cac853f989724acc6b053e185aa4fe4016455f998a59a497c8c2527c22d545b38ba92dea2c4c1fd8c130ac623042af856aa7c3093400786ef05c243d4b74880927c15b1e32580150eb25b1cb86d33929655b1e325824d05822fdcb638c25001e55c637781bd05c255c2b85c6ef226e00eab63c24d17ee17dcb638b46ae0f004c26c846cad8f228c755828b25ca06f400752858a7e4a12b34c39b058209340e4828aacbf0b5495796c683232e9c5d6880b1146140c4728e5b0321590607f963f945a47d2ae8c10105c650f468183850d0a573e129803aa0231bbc1709010a6db0b2c5f84e3985c650f2508c02517f6284471c4eb3902a10d439a4e3997a614ac71c4015802a2d12740d32b03b60c921dcca5b1392280c4a78bfb13522f4c0a38367031e0d92136d463296500560258b3f00961e647408015295609b431487e9206a033c46b80990afa246c098802d074257ca136c04b0f323a0400a94ab07723acc3f6885110a63ed4a31936d1682012c1368798ab7b518c1eb80892b794db62da86c7025646b2759cb411d02005475983b900961e64a55826d8eb22bac136845b2b9e56a4b9c8a9d15362a9440a881714b633c465c8a4d167a2c145a38fab238225a49b655cf84da220c54e8a9b14b633c465c8d5911d20ecc5a3802323f2280c59e86a71639558e2fb9463118209341c38d629d67033c0258eb30f310ee61dc8b40a9571fac25c853d0826189c27b43b984da2bac3ac88830eb22a8c6149633153a296c5528a4d19e2012c3cc8e81002a192c1dc845b168e2cf450191f92c814b6e2f792f9188215f482d95d08ac34abc16a83b3003d0ee62da861f19ba4a3483b971f25f221444238123029e033c0bb82510aee019e03d800e802b2d0400a804b1d021e640338b3f15d653ec3f480cf2682116c3ac8561166e2614438886f0d961fa43cd8883153a2a8c5528a5b198634a46148a4d208e0ee42fb92db0d3e205427e8734877322dc04c86cb20422c14a3881b51c660ee497452db8bee307c2b286a10d3e098496d4561966e4d0422d8883153632e4472881711062a745528a5b1a5229342b053418fd212e429e862d09ed15866ac86cb0fd22cf49a085f70c16183c04c936d147a06cc13989930ac2408417f8b04a6831a8434f920512a6283429583fd09b21c0a88dc4b91f6714f427b4ded803e3eccab1409998e2235a033c04b167e2bac033801500961e6422d875901322db45b188a311062a745518a9b154a346c52d91f9185232e45268ecf140658cc6ac936c93db356484488e88d4f45ec844409984da026234dcb19261239aca38899307730fd46f640998eb2220c00a80990666019c5a38a9b19722a745528a4d19e2346c8fc8fad16790266033801500961e6422d87590131030e02a830e81331b2c4428a9b1afe2a7475b8817102a32e447483b9154a29346788d1b168e2cf48fc89ed1f59019e00a8067066e1b2c3ac8e87153a2a8c54d8c29197235fcb198b4711462cdc6ac88e92c722ce487385450292285c4ab804912da0262033c0150eb2030c337826d166e) (q (ReplayFast.packedGroup 6 0x1f644b884a71d610bd66d5957085e3012c04d9581002a1e543ac85d505e2157c4418a9d15462a6c17a8a5b185232e45d48baf16b62db459895711c36389491192f507f6380c3eb8ec285eb55fcac081fb153a2a8c65a8a5b198633c44fc82f52b022a7452d8cb5244e2a6c65c8aa3185233c4abf82e5134646ec2e7865b0cba45eca1d9433174a1f7cbbe49a385ca2a746788a5b196a55fcac081fb0d3235749718e0d1dca09bc4d14d5d8d322a7452d8cb52afe56045ab92f51be209c4abd455f813655fc0259581002a1e540fd87591d0e2a745518a9b0abe296c6148cb917522ebc5ad8b6d2ae2386c712922325ea0fec70187d72cd5157e54e8aa314b6330c67889f9196a157c17ac2f5216e18345ab8b151be225a46ae455f953a296c65a922719e2330c1a982e50abe173ca1d860d28662d5c46083fb20ee57122e7cb911f1a2e4a2afc2e5153a296c1a9855f0c2e173c85bc7d31be23e345aa45cf953a296c913864b267230945ab92f51be209c44a5898f037205fcae0800e85e3560413085cf05e22ea45d78b5b16da2cc497a83fb11062a745518a9b14b630a465c8e031c3638949118ec38536060428489272ad634da178c2612afe56042ea82f111062a745518a9b185232e4761940d17222e4c9ab8b629d87220c54d8cb9154630a454e8cf104c255fc17291bb2af65c6c8bd90b685e30984abf958103f6175434c96ab11062a7455193ff14b6330c67882f513f230a46ae870526aa3e441788b2d16423b0c59556ab8d320984abf85d5110655ee172958103f62a74b8d89a3196b2d9c7c68b6893472a7452d89a31be22d547c68b569347185c54e8a5b244e2a6c65c8aa3185227243e988bb174a2d5c5968947129655ec99f8c6f1346263c13281b9059a0d8a2e7c2612afe560432585cf0d3233144418a9d15462a6c52d8c29197232d4a068ba9175e2d6c5b68e1b1c4a488c7018c6f07f659ae14d8181124e1b74ab5d12d2df5503617a8613216d32d6612802705aa0e6c0e4956a8b9f55fc2ea85cf17522ebc4418cb515462a6c2c08c29197247c670d8e2524460a6c284814d12b9173e130958103f617542e78883153a2a8c52d8cc319e20bd44fc93ff1aba3e443828703023e0bac26d8a170ab626aa6aec7d30fba22ec5ab8b6907f6185c6ae8bfb1286283c00991f0a7ff2a6c65c8b13162a2c249abd57b24450bd652d8cc319e23b944608b5716d22c5463783fb05ea15aa2e7c353004e192c16a839b0392220c54e855f0bee3094ab5455f85ca330c6788ee5117a23045ab8b690fba4d5a04dc64b002a1e54025875901361f4442888530fda3ed42af93ff17422d946028883171e2a7467894328abf026c3f58fb50fda214c42887d10abe576c325804b002a1e540fd87590b9e4ffea3191f50bda04948add0b30af9173e085864b084630144418a9d14b633c42e79571117a4d54b9645cf91062a7452d8a9b19722a8c6148cf10b9e46ec7c888bd071e5a9485b8b9127fe2d8a85bc65b0cba1834308977d16cd301699c86c30f87048c2f7409b813642da0a0d6c7001d026e3e180cf0abe576c3cd864b002a1e540fd87590282026c5d48b5b16da2cc436592f511062a7454d8a5b2ae209c42e782e5058e06bc53d89b5215a137c53b87e48b9f2db45ad8ba90d964bd44418a9d14b655c41388aa31852272466183fb16621e6c2ea85cf172e196c32e898d208e5bec862498d90ee152c4c6818103064cac471881706d60d8c4a6811122b5173e5b68b5b17521b2c97a82710f36175434c92852e7200b426f810b21890506a3191f50bda12e45dc857c81371d64441855f0f8653d4aed864b002a1e540fd8759153a2a8c54d8cf1185232e42e78141281a17dcb968c05153632e45518c29153a33c400786ef2d8e04e404d865b22f618343088b6716124cfc4a9954b92d2251a04dca9d19e217545c88b632d560b1c4b4957b013550364608ee104e6552a0a0d4f5019e192c9429339005a0504325940d001d56464da86cb1681173e3e1855f0c9600542e7966b2b2230162f785ed01ee3012ac8c7590f2a0b9454e94f50c9607ecb5595910c1a2cdaac8ca9d19e253d4aed88c1070e003cac8940da81a5b1e3778a411a315aae52d8b9116a22d8c00786cb23f20fec0bf8df118de1f7c0dc898d1322503eb7d894ea3772a746788b1f16422c9cb968b2b2376503c460566b802a157caed87c3153a33c4a7a864b0bee59ac46082d9070e5aac25c802d044304cc110966ead570b642fa80552d550886110830aa9eb003437694f4acd7157caed8a9d19e217dc4608015070e003c0df82d72cde564616b81bf2ad5503e3ee8a9d19862c7c590935787f615ac83bc11b28e9173e067864b250a4ce401681410c964ce497c80cf250a00b43ca940f001e41dc42388490d7a1b0c0ba85cea0ef1bbc52082d7037e1e54128817120ee173c0419356a81f4ce497c97412e3e503ca9fc00f1a3300ec41182508f87012c59f8027019e157caed864b009600543ca87591a3256443e18ba92b161b2c4418aa3153630a465c8e412a7e003c05682df0b3e59ac975553f8dde092c87a880911ce0ecc53c97829c831bb426083eb1c823ffa3e1c04b0c96157c68c9591019e00543ca87592a7e17bc3e196e900aa15f2aa5d6c711811f0e2f682c100564b6c0e4962b1012) (ReplayFast.packedGroup 6 0x4cac0a6829b0a122cdc1fd92f51d4606048e440bb983e0b042fb86cb0fd21e6c2ea88e30a1a205c0de865d183e09842fb88b7129a24cc5e9896714fe2cdc010c6cb11062a8c54e8a5b154a29344fc8cc307f64bd46f88ea30ad61f942a5912d004214a499881af08da02ec03941bd91062a744e48b2716c625741fd92f5028e3a8c0d4887706ca0dac1c393e483231fa4b87950107420b040de40c78c46246c7aa409b80961d642ea809b018e1ac45cf819117651ac63ac809b018e55fc8c4450396ae202c47285032c611a7621885f728c6098434e8ac1157e2b145148a6919e229348c7858d2e9e1a8440b813d250d1a7621888a30d9627dc47288e91f4a205c17a894d144e29244b78ac70d4226740b490888a030b749a342f594b633c470c86a6818f2d140258b3f0eb2368c28080c72bb6026c6d582f5002a1d644418aa5149a2a746788a5b11d20ecc3cd8b41168e1b2c73086b10d3a0b4c2be8fdb2df11ac65a3920b1679140606395db01360bd400a875911062d045a38a9d14b6158447288090f361b2c73085010d3b35645828ec31639140630f85750afa02247da802d25b60b0435840c78eb2368c5a38a770a0236ac17a809b009600543ca87591146239447488090766220c54e8aa3154a346c6788c29149a2a240638da11682228c472880911d20ecc6788a8920220a7c3658d590d3a25a44518b3d22ee254c0a487a88d3b0ecc34e8b0b02020b8c9688f4f145a12e404993eb0059368645188e907665744472880919e22a2480885750766003c16d92eb0b264be2544d4630fda558a34ecb0f001e1a742608a891c81140617a801505aa0bc428094630fd612e495992d114f73f6c0074a7785ea026c02580150eb215842808da3168e1e5430f80c70eb215d42d08883153a2a8c6148b4119e2228c47486cb23f22c144b487590766228c30f971f0ac21a642ac85d505b6007c1c38f9111821f444d5810b005a390451697272c1d031e06390b315123ed2280c2f10a0127b63ac8da08a03518c01193e1005a0dec1eb965f018d0bd617a8b44884307ac01d42f58f36026c02580150f2a07ec3ac84210a0229dc17a8b5317422d945948b11071a0b1c4418fe9153a2a6c56d8cf11afe3a3caea956d24022dd217ad5db0f36140436589ed16b62db417a8b3116324bd413882c7110606bc53d8a9d09be285c7cd87e493db1b2caed879b13da27dc7538b211612220c761c2c7071a2a7454d8cf11a5227248fc8cb91d1e173c4748d372112269408e811305fa06bcb894ea78d96576c4fb83fb25ea220c54e8a9b14b6330c67891f9197237c447487df1d863a9c58149ed963e2d2c5838883153a2a6c67891f91972173c98989ec8a032d545cd8b6717522c4c4518883153a2a8c54d8a5b198633c44fc8cb912d24c4c47288e9053e29f44a38a811032142c2808a3a94fb3864439931094ef1e543ac8a7716a62e845b288a311062a7454d8cf1197235fc47288e910120ecc80895d516ea574400786ed0982293c3e387cf04a6568cb994a778f361e540fd87590d963e345ad8b6d05ea2c641fd92f5036e06bc53d84df0fca29dc53e90ad281d3e363ca875911062a7454d8b35166e296c8fc8cf11986228c36583fb25ea37c41388b051d874c4c0d78947215a26d4758c2ef0acd10865a3804b167e2d0421095db05ca026c3ac86cb1b5627dc7588883153a2a6c5528d1b19e247e465c8a4d11d23b0c5b18b210d4f173c3534ec391d247e46788a5b0d9637c43ef8fad1d4e2c9a758cdab0842576c04d87590ac23ac4016810b1b461b2c4fb88e9166e1b2c4418a9d14b647e46f887df21122c72758cda304c2576c36589f711d22c7459b8883153a33c48fc8ea7a112185c1c8974e9b5700543ca8b348ac314fc75344218f36012c00a87950eb210845d48ba116b62db417a86cb07f64bd44418271153a330c2b0886f18265bec26f90c48ac31d6402580150f2a10845ad8b6d11062a945268a9b19722e8417a8ba90d964bd4138879b013627dc4728561102e2e5c82487e514ee29f44a9894f240a49da210c01505e2026c02587950eb2228c7588dab16aa2d9c1fd8883153632e447288e910120ecc808802300521facaad80cf0dda4a1400796f52ba21082758c8a305ca1d645b28883153a2a6c5528d1b19e232e452688e90766008c26587eb019e4a147d68b8e9b57026c6d58b368ac31d644418a9d1536296c65c8e6111d24a142b04dab8eb2228c36582e511062a7454d8aa51a36296c67891f91972293473088e90766008c7d692851679357630887dd1dc1026e04d8b44996b4cac4d1c29b11cd25c61fd8a5b19864e7a178c7ed2cd106f612692e50379026e02580150f2a07ec3ac85d501365604abf82f1173656b45a9897117390bc604d957f0096560400a879503f61d642ea82f117522ebc5ad960b12e3220c2afca9d15462a6c4aa8c291972386c71292230536142436e842b029a255c4ff8ca71bfe06240f042f185e2026c00a87590abe220a30cc39b03920b5418445cf8fbe0e3c7c8455f8eb21e5454e8b4319e2296c2ac864b1b36202c408861916a90bc604d957f0096560400a87950eb217541788b9b2b5a2d4c5ce8ba116ca220c54e8aa3153633c44aa8c291972386c7128e7924460a6c284842b029a1b744ae89a513fe1834a1988c10fb6))))) (q (q (q (ReplayFast.packedGroup 6 0xb341678a5b244e185c4a389fd1c0e248474f84aa9ef342b4a9d89209d8710946a24ea78fd63582720c1d30336065cb8a4e0787ea156c50b82cf059a24826f6d34f10a24a526d5c249038652d200ac0151691368e0ed95529b273ed4b634c138bea04cc3604c0585c20e0a00ac01516892b1e15088669513188c4678853287a2fa24c6c2ab06fd261616389b492e328646fa41bd80c238ea025ca5f1cd5005600a8901009606f44a1c6291bb240d44678be91de2049c2c1d5430af9031e88f857c80970054baf85830cde06f48e6864b018e012c00a8759167e2cdc5a08b0516721b2c2a28971168658b4455880b0f2a3ae48108aeb0866222454e8a5b198634a450b89591c06250a4b8c9012069250e558936d24a1160e00a975f037a031c00a89010b06233c4298c0517d123861b88a9c8b07240440088ce8abf3ed4411901a88db06d41998e3706e3296c694902b142d0a566c98a9c818f005406381bda82e0052063c6232ebd02ee72882e310f900565a280bb002a192c3ac8b4111062a6c65c809b92de2d0a00ac0151681008616381af12e2381c50b401581760084afb875900960054ac081fb1b56026c2ea888310162a6c65c855f12dd026e05d8b428043026c3ac804b002a1e5405d8021184a17bc2f68f5501fe2144423885d11ae0e8460d837506de5704258800f2b3200ea010d58103f617542fb862d183e188c314826111060a54afb8b3f153632e445b81fb0baa2d04063896f11d235645ab8b9316d22cb40108d36818f2a6c65c8aa318522a7452d80c70b062a8c61489f9153a0fec97a8ea306e221dc4e48b93165a06f432d865d05ca263214ac883153632e45518c29153a2554ac0835308da2e6cad68b53173a2e3c76595cb0e6a22ac4b7865b053610ac36e89a513fe0a546ff446d954a293454d8cb9153a330c4a1846d12de2d5c5c98b6920920fec97a89710ad606a44708b1492df22ac7bc49439986296c5aa8ba516ce380c1fd92f512e215ac0d48b1311c30184b22446d953632e45518c29153a330c52d80c708da22ac6098b6888db2a7452d8aa318522a6c65c80c708da160e1b88b6888db2a8c54e89f919860fec97a856b1d4606a4030887723de06f41b8c80b0abd06f666183fb0ad62e4c58a897100de238429489432e75031e5ab8b511696488c7128e1b0cae196c32e8e03053624cc4a9894713e210dc2c183f52df502ee5a280bb0136005402580c7037a2cfa0c8cc1f0bca179c0c841bd96821d643ca81bd0fd2033c365837111ae233c2be885b108e04c44418aa3153630a465c8e4129be00b41d0827b0f9221ec2368509915e2c72236c8e907665be21b8c6cb0f3622dc3ca875906e211b443788af163e2c8444183fb25ea2a74b7d8ea314b614246f8446d8f2a0dc43ac81bd0fd2033c4b78a89166e1fa404c879b08d925be3ca8759037a4b9a1b8c6cb0eb206f43f480cf11062a745518a9b14b6330c6148cb91afe2b1c437896f2e121a14b63898506e2208cad14985805212e472095fc86e30dc46f690590982003cb1d825318364b924b7c96f158e261443787590d961e6c45b9047166a06066098df118de183c0c04ac78fd2033c47288e910120ecc1b88ded151312e427b885b119d0dc643d87c906e2235a4b7c7e9123615844aecc1b11b106f63f485f7183e18a42f285e711062a7454d8cc3197206444b7895d168106461d0824d2d3221ec1c140c78176026c00a804b167e2d043ac8795018e06443cd88b70d9653ec4418a9d154a296c5268ac710de22bc4c28a89163e2c841fd8df125ea41240de4a898fd2233c46b8847286a2a22563c191158d36861778d98958f220c54d8cb911ca202447483b315121fa43cd85ed0972026459b846d91062a6c65c88e91ab21b2c54e88b7163a34dc4b18a2f158e11b459a4ac796a22c3c35883fb11c12a2697c8c2514ef404400741919682220c54d8cb9153a330c2fb819112ba25be4578b1f18262c824aec623183e09842fb879b116e23a46ac8b35163a34dc59e8b370043258c5178020817702ec5a248e194b6285c8b887068177012c04d8015167e192c05d80c78fd2033c31485ef0bda235c97c88cf0afa12e44238bb920b60e847fb40bb8eb21e543f480cf018e02eca7d958881771d644418aa318522a746618a5b0f3622dc3ca86cb29f6143405d886f11c226149e18b5f07f64bd46f89047037b5bec0c040bba9f61d643ca80bb03791ea659182c716151ac659382c7161d14365a6865716a106f644186cb153632e45518c290c961fa43cd88b70bda143459a84b911ce1cd499593c301322cdc14d8b0b16e64bd436e81b712c628bc0de40bba9f61e543ac85f701762cd432b8b6307f64c52063c64b0fd2031c31485ef0bda15d42be84b90b4e026488f40c79682192c4418a9d1986296c3cd88b70d960644063886f115e2c7c59083fb25ea304c6f896fb0a13137c0c0c2712189031e32586cb11062a8c6148a9d14b62a6c65c85810baa031c59a850d11ce1cd4995814d05362cdc284895d07f64bd46f8818104e22f4c89690bf1d4514364418b350d962a7452d879b116e143440b8b3d0cba2cdc97a8df104e225344998bd3217e259c53f802088db220c54e8a5b0d964bd46f88271037b42fc01040bb91062cd432586cb03222a8c6148a9b197217dc05d88e70e6a) (ReplayFast.packedGroup 6 0x8c00a8dd7003e307c604401f802a207c00f967d11ee23e43448f06803f1d6400a80230f32007c4ae8dd7019e446c01694f5103e245442e869b001e5b1c34483c724051a6e08588db007a03dc5f085f30bde1a2434188f300761a6c3e291568d374084ad48a9d16720a345518c291a52296c3cd85d50f920ad436481db257a5cb45a087370e72142c40d8433150625ec4d28925059a3e6c5d08b6d15fe588c34d4f9bae5a27246948cf12ada598445488c5142e51cc3ef8f9b16114af6ad48a9d19e25d245a3495d8046007c6eb8015103e4b9c4ae92db025204cc95e88f8a5cf1bbc3e481a310f94b6e3ac80150046007cad48a9d1a52375ca7a8a9b1afe408440f800f12ba04a409992bd24063dbc32585e516723f7c43d805f01262d1c87396db16414af6a7a800f103e507c3e4887b1a03017c0ae83c52d1925760118dd7003e53d400a881f2ed200b443d84b928421f2c5359016803f008c6eb8799019e005400f890d2682307c4ae401f8046375c00a881f003e45dc07c8d010d0e358400a8d010d121a1c40f88f32b9e4a163e4887b0709007e00a881f26723f3c00f91a5acfa358662488f8803f005440f801f005212e46b097690f9621ec9739676803f005401680f91a0223cc2f2801f10f63f7a680c015240634046244dd7802a207c82c91a5121a59f447b88f90d12375c2f28c08a34b005482c881f21ea07541d591a52cfa23dc47c86892d3600ea8d2c015250a331482c83ab103e43d40ea94b5048e30b47e5d2032bba3f2a82cc01514e3207c12687c90f960efc061cec92405008e00a881f0186008c4288fb50fda1fac31583d72b7a29c438990b3083a1f3c006941f11f1008e06180cf004641641ebc02707ad4166067801520b200ac25c862722ee480282cc02d0392207c87a847b04f62fdc00780812cd911ee0e497208047030c3cc94ab004656f40164023802a030c3cc80cf2956207c01191a508f623dcb3e9058a34b52ac40f857d17c2310496d96e50d121304a9f447b90b6005440f90f5019e11ec90396dca0b31a247e2c5e52de200ea23dc799002a23cc8ff95b3001e02042bd82d92a360f1423d8fc50075008e1df80229c830f0c9a340c3802a030c4288e40918b231445f88a92e5940ae34188f69c83207c9c7849191f259f47964221a6ae00b2061c221002a207c3ac902b018600a401394f509221e544418a9b1afe261cb63868920b617ba4c3c00f00fa5c0c00782d90bde017c325868301262ce4873858d234a2d9a248c015103e39043e48a412056030c01394f5019e4af44c384912d8e1a249cf449180321e64013941f0921261e0618027002a207c72087c926a2261a720d02b0186009ca7a8221019e4af400a881f0dde2f847208795001e03dc2f785f30d121f1401d82bf016e23cca734e41802a1e6482c80191c81416601381d3130f020c7f340c3a05608840678015018600b425c94df10b6508a061c0150186088482c933117c2261c901868929ce00ea82cc81f21ea4162998c7990032005440f92bd0442033c3768be11c8312444c3c9871e0d124600a920311f23dbc7fa885b0921261e34495dc818740ac11080151c82261c0619769005a0ebc43d84b92dca580a061c81f21ea07249988a410f921f1cb73827b01854cc61a486ed26da54da4c3c015103e033c1108799223600b487a898720b329043e487c72dce09ec13c80c38982003c061803b0d1217ba4c3c87b0dda003c03c833f152112ae2a2956d2dea1834b968987095540ae1108015103e0b548158029004e03e401193e123ae0f0c82c82552d023e5a815c221002a45dc178902aa2ef033c40f802d0972537c82c885b11f140ae11080cf0f32446c0168015103e43d4126839b22ee2fdc0074221802a0884720c90d2055088695e8cc5002a39043cc933129ea4f9409a93eb05ae08829f5c135001e0b6411053e5998a207cbb486490dde12e4a1087cb29ce095a998c2d5266204d41105331998a207cbb486490dde12e43e5825326620f0c9739347acfa00ea77ac0a1001d390695e8cc5002a207c3ca8ef51c824d1c9f28a410f8e17949cfd3ef24054d1e66280150c924d1c9abc4b9284539063ca8cc5002a39049ab9347025204d46a0534790b61e5400c8cc5019e005440f97690c921bbc37684b90f964b9c9018f6f1fea12462e684909deb1e5495e8015268e33149cf8133026a0cfc77a53e590f61bbc0e9966ea73f3314a7a9769075e21ec37781d3061e4db603c800ea68f005495e8795198a39049a3935785aa59bc662881f0c9214f479595d6a68f1e5495e8cc51c820b5400a881f2cde5da432486ef09721f2c12992e72663481ca289202a5cf23cca4085f4a57b0054942c915103e49de33988f6a4a3151459c520b810a4d32900d6e50af946ee36591baa39b1fd43178c219842234a8ddcc6d13021c0a8c4d11f2a8545de12692e4a13722bc84d9063915e418a8b8c5bd0ae942fe43b8564a16f12e460d4a7181f229c49f0507785a6435c9b390ab0d021a1469a502ba83a4a42527ca4f04d928fe03094e88373263c0dc461d804a28fc30e4fe98dde069a0c0c12b025a0c2a010ca5b18de06dc6618021116606027d6cef1119d3e6e163838d18f20be40d78265008a5c4cb8c8a249f1b011403a40b790ce02dc3e54e078b7a4af2255c6cb142e)) (q (ReplayFast.packedGroup 6 0x25645588bf0822b1a8434f8115027a14ac92c8a0f15ce2ac45fd40b78eb200542f5917724ee19cc34486870c9640ac010801f0f3211b466b80b7290d49de00a80211f370efc90143ad80420eb48bb801f1f350eb61d68014a3f75cdc5be962307f615143eb96fb0c390eb6a438c1f10020eb28bbc0150bd600848bb86890d0e4e928bbc7590bd6250c441801f16862d1c010801f2b022cfc54e8cf114b61d647728e9f09b645da8dbc7d7147946964528ee51d3e38343e992e309b60e1c08f826f06fa251c11a89fd0f5a46dc3d95059a3f62d4a824c5e72b3531365a38883153a33c44529059167d11b64418a9b1afe2a746788b4308da5a94baa91fb189a375a2f5c015209223cc4868851019e216c010801f1d0e2a746788b43167e2d1c16d86890d0e383477283870bee0dfc4d785eb01f213dc0168245007545de6788ee50bee383452d875925c609bc08f87d3114a25541a98d9b0bda126c3d9818305324f1288dc57d15220c340e19462a0b31f4cab35049802a008442394cc9cc33b1c5d746b39dca2db45ad83fb2ce911b6ac08b3f168633c452d8ee516da2d6cb9b8b190fae551a011ca9d19e23b945a34021802a008c73080210ce6188c3594021802a008c730801f00421e5482c86830eb2250cac0911b209211b288dc9432b02307c6bb846da0422c7458282c708da2d945ba8b9d116651ca236d021168622cc1639277058e2d7c2368af0804300540118e6112861d644418a9b1afe007cac087992056416432586870d12585466b80b7223645dc82491a5004247ea93bd473166d47ee5cd8b652baa2dd28d2cb4b169a2c1c2a28984a0933024a4d8f5e80432cd44418a9b1afe45dc54e8a5b116e00846a58c090fa22fa471a87031be2042c1fc8b092e122ac40d7855117dd00864418aa5149a2a745af8b7316164124010517796562c8c58f95c71bd5446e43788b32d7d02de60f8801016d416600a80231f891f0e5b38b5f27862d2a359c8f7107e3022245c5410ce6122cad585c30f861aca730c015004639843398fc5acfa4e7a730c01f0eb2446c5a387591106469422d91770c96007c4e79581153a2a9452d8cf112aa29342308fc50bee381c59f85f70eb2398482c857d09365b928d2c015004640ac00f95810eb2220c54e8a5b19e211847e285f72c56398459f5177802a008c00f87591106560454e8a5b19e2255423085f7167e17b424d85ef1cc215f47fb815911fa202462a8b42a0571a0c815967d240620b401d84918d0605740ac84910be9008e00f80150eb2243448a802322373b544414023802a24347438a9d19e22d1c00a80230d06192c00f890d139e214406789152b021d6423085f71f8a58ac2be845b177a5b94441849b153a2a9452d8955149a2cfc82ccb1d16861f4c74f92e31c1a31543d984db04de0e445a08b3d159e08e44068a109f8b1d64441977114e1008e00f8015121a24540118f9b9d0e3b5654e8cf1168e3906230956d1d8e313659b943b1679008e7208023002a214406783d70bde310462681029c8317dc00f8015121a5acc7434023802a243442880cf122a007c7438a9d19e2008c7208b4708c25cb4ab6975b04d939062f7857d1fee31360ac920289231c348a8402399e217dcb57401f802a007c42880231e56207c2484a77878229da011c01f0fd21f44011875911062d1c538ca9d19e215de58e826dacc247ea110ce410bdd007e00f826d128629c400a8023003e09b46268f9b0d1219cc34384ab103e033c76a879500765b1c0ea83ab17ea003c7e2857704413f161d5881f2d3623e276ac7990a86219c15f803a989b0054680826d803e033c0118015103e243442d826d075631343cc8ed50d0e1a2447996c71f362fd4a6f803b001e3f140168fcb80fe15f27e2c85d1f8a091ca304ed584da216c00f80cf002a207c7e592f90bde537c76a4fcb802a24345a38759004609b42fb8883153a33c4ba44c4d802a2434011826d0756245400f80cf0f2a313434386892d8e07547cd8bf5007652ac0078fc5005a15de07b807f0aee04dc2de817a9f8b091ca5a4f9b8d121a1c7e29462989b007ca55826d019e005440f8c4d25f217bc76ad05b1c833fdc2be4c4d802a2434011826d0f2a17dc3ac92bc84db005400f881f04da1a1c34488f31c8231345fa953e9c83518c2f3824d250909b640f826d254e09343e58aa7097e577a538c01f002a4164a3194b3189a2fd45f086892a7d1cde68086870a8512ae014802b044102de60f862d0582579200fc015103e12ac39b801f0f2a29c468086870d1200ec15f8867016e150c12380290441340640f88f694e3005440f927709571cdc00f8795004600543ac85d5121a24544418a9d15462a6c5528cf1185235fc59a8a712406192c3418b391bae3404b96956d2cc223143ef84ab166d375e5d495d516d934065a0974710de37aa5fac6ed09822fd2538c01511e61cdc486891514e20f147e54a83974231bc5b64a71903e331497395b3001e5084a0f84b90bd21f24016887b0266340239bc015103e1cdc4868a7111fa06446044a71921a257239bc023002a207c39b91a492bb0f047204737903e24545388737150645dc07c895d25092a0e40f8fcf1ac625761298c2d24051cde48a83c1078623ccb63970f0e6e5a0400747379f9e003c171887d0d37040476a92e4803f) (ReplayFast.packedGroup 6 0x2d1c17acf950f0a3f143c897052be22cdcac089cf0f261d6417a8b3f166a2d0c1fd87d310163a7c9d98a5914c23074212842f085631cc53789fb156a165c70d8c550f5a50cc2d9818915ea2c9c2668ad885eb273c17a885316ae2d745a88b532d0a424c28693ca90a756044298ba316ea417cab792d690a70fec4298bfd16f22e4c73090f18cae2ffa5fec7d310162ff4b0f8ab32eaa4d845b94853aafa297c7f542f5ab022d8c5af8b2116962d945b7904b0cae276c48289f7157e0bd48bb461d9f2a187430f85b70d7a15d442980ce8c3b2d047ca87851f8a1e4c3c887590baa18742d593cf1a6610945a48b37168e56048788b3f0a5a2cd2878ca5918e6585c39a461d8d32560459b90f116fa2edc5d78b5b17421514218960b07f635f439a87d50fae299c661861d1c8543c659a8b3f166e43c45a1525995663e42878cb3907f63a7c52c8c73086238945a4452d87f656c2266d0f11ef21334506852c8f43187c66e85b72d461e842bc51fb999a162c0ed8a27064a0b1450b461d8c3a159a692c5ab1a4a46962cb92c51d5545deac08d7314ce30a452d8ac311ce59cc1fd8feaa22b4fc458d509396ae202c5ae505fab5a2e8a825cb6910162dba7e2cf9512223f1250dca1b1c753fb63148f549f37200c31688ce9f2b007c00a89011f893c365c88909175123d647a88fc8c3b047430e4eab8bda412c2fa4e878c1a4eb2739c805038a1c8a72ec1cf0e45387659b8b051cba2b3a6d5c51b0989335e0e6966c98eb51cc59c4bbf806e002c25d81030be92a661428f0c94cb136cb0349878a3e146cb4548f58c3e3132462c1750d7d1cde28f94308e2f0944b33800e89573cbc47d425f82a6057406f40c3921a250a00fcb45003e005412f87370d0e1a2406184ab08d9030e061803a89570054255871710a223cc7ca934289571fe4255473784be3e6c00a44ab921a23d222ec6e11481097e00f8787002a097c34386890ce611743fc890d1812303c60f862d0502150c66b886688bb005412f8673003e1e1c34186890d0e192c3c487170eb2261c4628883153635fc9e384ab11062a6c6bf8aa5149a2a8c6148b3516725b8c0498bbf1e0e1172255c6e1103e1f9c25587372e5123165a388c5139e19cc3418883153a33c4462868708ae2994b1583d70e2217dc2f28d530e462304849887b0dca0e1c739800e94cb4fbc53248c58ce61a0c370881f0fce1f2454a88c4930f005412f8673003e1e1c341864b0f121c5c3ac8851108e23cc4c38b471532220c5518a9b154a30a46bf8a4d166a2ce4b718093177e117659c8b3505a60cb40ed8ec50d92117470e975688bb56d459e8b4108ba1ce25dfc883153635fc54e8cf1166a2ce44e797472eae575459b4a99802a097c339801f0f0e1a0c3ac87170f12214442388f3130e273c532962b1d8a37b437186e50ba22efc0074a6591062a8c6148a9d19e24084ba38a710bee22ec2be85750ba2549c069832b064e076c162889f162a2c4c5838a651615261e33986830d121a1c37087c90f8e094426085e5118a220c54d803b1afe091cbb4898715312316b158a9884bf007c3c38717002a097c3fc8c75121a0eb46048c0f187a307c3168281050a150c39188670dc620b4901803b098a417a12fc01504be480a3d0c14f1fed1c460e794632c551b0609383ae89231b4c5a1425f802a097c248801e8cdb139c2fa44918e2e12443ac902b0f0e2cd459c8883154630a45a08b431cf2202447b4491903e1f9c527425f968e00541e2866d0766097c3ac8015003e1c5c3c48851122a211c3c38a4f139e36ac4418a9d19e22a8c61489c909221c44730972d16722cd41d9875905a61b041c388c510fa1b242f780e306ce1e8473c8fed16cd1c464e7875911062a7467888c1070e1b061e382d310fa1c44b6885ee8cdb0ecc12f8015003e1c5c4288847149e273c6d583c5003e1e1c00a891504be211c42d878909220f1c169887d0dc61c4422a803b2cde1b042914491802a124401d8ec50cda1b9419f85d32c3136ae00a89150eb2220c54e8dab0bee5cb47438b090c1a2c3a743c9c9222a35a2512c8a91449097e4238851003e1c5c52789cf04be2d1a6f6c2d32889097e00f8717189a518c2fb88510eb2097c6d581cf1d565a6a6d5ce8719e65d1a12fc01f0e2e31344288847149e1d645e5825e989b17bc2be81591fed097e42885f728c65d1c46081cf070e1c8ca5a86e504bd293e37095d90f9249843914a0f983e200494c40c38186214479540c384a620b41e0913701861f2a235ca5b19e225548d24115897e04542358be08d6712fc52745eb873636aa245c2ab28ca179481a43ad921a340208acfb51481007e00f8b44816f17442bd402391662612010c333152d007e59f8115002a00841d685eb016e283c3ac801f0f32122c2fb80231105007e08a8015075a1a6401085eb016e283c8bb82e520560d4c00f95810eb217543ca8883153a33c43598a5b189a2db48fd8b5a989b33c452d8e0d25c63a7c26d826f023e0e5a507cd77183e37b23dbcb5f16e650ec5be446d877e530208ac01f168502de00a85eb2056008400f875922ee49dc05b845b0f2a2cfcac086730c962d0c62681150bee521a08acb39168240844418aa5149a2a6c6bf8aa3185224e454e8cc314b62cdc701854521ce38ec98a8c9914da0fd408a87b7161e))) (q (q (ReplayFast.packedGroup 6 0x119643e81990e3d01461a7805088b3244447d8c45044b20ac79740d588b203542d582f518f5035665f8b6d1662116417a9341176e576c5be8ba11752247406a8b5b044a0b1c8a38b18844b1514365846481ab24742e088a101aa08929a0c459266f244c47b92e7acfa12aa8a3c341113136c65bb8b1315f22b749988b54997f116448e82f5197e16ac44b4cbf88b2451c59b891d05ea0d041a28347197e2ca4ae38b0315d22b349259239163d32fe59f8459123a0bd444b914708b217041a08347166e0cbc9738b0481ab24742a08db10d7a035465f849707be5aa2112c91d0a821b1435e812f267205dc01b8035044a21ac43487ed10794cc62a2924b8662492a8a3c45905ea45da232d14708c94b9e163966116722b3c8dc8b34a2ef247444c51518bea331427394412832192222cc4591f2b244447d967d1e5e3112360c5af007605640ae91510be911669738b3d168e1b0422c82f5166e227430685af0b6645da360cb41168e1164b828b370c1a2cfc3658ac3163911665a084590d823e5296dcb472e0a2cfc59b860d166a4b2c5a14a99811a0c2c18695e915311b0617a889d0b661b027cacb4708b20bd444e8f950d814af65a4869dae0a1a72360c2d30bde21f4046953706165d740e486c09f2b171c7ca44658a8a1b2c4d68c1d07f61d749e184650e06202499b408d80aa0494046445996822cf417a8459113a4d4417a84591aad223e3af92e288b311642d985af0bee223c8bbcb3f26862c12447d331198a510422c88930b5e16cc44750f1858a21dc601cc030615223e169830b0266023400594ff015a190c2298c7d055e00dc1e44459a662116448082f525b6227222cc90105ea224c4478b1d0b9617dc59b8459167e1b2c561cb492bb62c141639341168d1166662944105a60c2c1848133011a1924004800b00a613c427681d318fa341410982af09260f2401b8458911f171c56185c70bee2cdc95e82c510ee0b1c4478b0b16222c6c8788b06911f171c66294410bee0c2c1848061019604cc03c856518fa192450c8a1d032a13c46bf8ab3001e223c8bb8e40a6a32c74b8283451cdd4d0eb828b37168e3f74ba38ab3143a442659a9109159d4d06ba38ab324a2277a95ecb37257a4d045bc8ba0a6832cdc5bc8b7d2b162ffc5ad533185ea2264973d70525b70d041a295f2a57b2edc5d1912916ba3f74953c6cb07f647425bccb3516f22cfa561cb3315862ca27cacb3f16922de459a4ef989ea13b443543b996560ee45d44a898eca2bda447d58b2d3d0bd67ca82f515123be4314888f0af217bc2ba8125019e1fd4bb1522f9cda48ba544c2f51f2a2a2448588fb24ef30f49f7522f801636ac2fa4a899f2a1e1454450e5815a4ae2692cb1b16ba2c048728ae495133e543c98b411f2a2a243c88f95245e0bd4692891721fb2cfc59b8b1d17ca2cd459e8aeb160a439487e51d1a366158a5f2c2c716092a267ca879105ea3e5448b8be5151247425f2cf9505ea245c91787591eaa2cfc2fb86cb24ee2cdc5f28f1196362d7458091291e212f9659a86cb07f62ce47218bff0862286446e8be4a4ef58147378b2316422c7c8788b26a45f3e5417a91fb922e35dc60f949ca363451c6b951a5a5f217b443e92c50dde53fc00746938dca1a4a8bec1cf2a6e50fc391517794aa2efc22b50078c3e16dc2ba4fc585ae4de27bacdc3152138661fd8b5c9b0b09fc140830e94e7341404991fa8f4306a40308e128d4f0cc453943b997562e444828e6e85eb2d047ca82f51b162d245a382f51f2a362c1dc87a10f261e1458e9705085e39ba1dccf950f0a1e443538d2507722cfc59b949716710ee67ca8785167e3e543c882f50d4e34946c595db1c322c743c88b35166e2ce4365891d0f361e4c3ac84310a8a360c72d8d8507722baa72dc5c5204d38667ca87850f2610bc17a43b98a8a0fec3658759245e27d44f98a5b198631cc6bf8e190e06390c9e196331bd6185c45d88e3077136165658ac9058e06d44da8d2d94b231ba643c195001d1a9eaf686a697fb10c46c24b79966e2ce430690f095872c8c5908b1f164e5cb487849fba3622bc2353cf950f0a0bd46c58793085e57ca30ed1a50b3110be1a08fe105a65d7443e92b90dda370a17acb41168e10bc42880cf1f2a247444789011f8a1e143ac82f50aea17dc5a4861d08c22ab465c869d9686202c711461da95e10942308ab314d2592a217cb41085e18747e28f950f0a56044e787930f221d6434e8b31176e2ebc5ad8ba115fe2e5cb0586a72b162df42188d7320ca46346438c2915c626dc4f980931586004447684691a5a0ecc69b83f91a0a45f458c46a78b4a34ccb828e6e8d3b3f145a487591f2a1e443c287931f8a187421789fb2b02273c2ea8bfd1cb63dd45968b791726195c48289f70d3a39bcb5e890516f2195c2188afb15be401c83383f914b22ab450186a722f634fc4a38ac1145229a42c69633012e254a7bac5d50eb23e543c889cf0c3a1e143c98fc5085e27ecac08bfd1cb6202cb828e2315823dd459c4e5b96a21434482850297fb52bc2128b430fa6202c7128d7d14ce0fb467892a10bee4d8459e49fb97462e745948b8f120a39bc69985a52ade56ec72d896e885f18747e28f950f0a1e443ac842f17362e445d58ba516ce2d545d489050fa60fec429d43b099b2f3c7f2442f8c3a) (ReplayFast.packedGroup 6 0x2cd26d2c5c11b5d28e6a2284910ce219d43258b371672369451c8b470a8a0b1c4548a09141657544808b3f0f0a48e459a4a39a3962d1c2e28901058e0e349db803b166a1e4443c8f8711421f44575832f1471472e5a389010a8a0b1c1c688a9276e26d44db8b35159e170403782f9065e472a6d2c545058e0b945a388a9141226d45058aad2baa09b401d87d1166a21e648e87910a823692248d44510f22d0458e949b0d9612447748b3e89230b94b828e6f0f261242a62c69d16852de65d08ba316f22e3a248c2e5167e12445a3506190e621b4172860d2e8e46145598a1d145241842c3549b8d121a1ca4d54c390d23cec43154b58d962cfaa4dd037007549cea5a8ef690f321e45a052519bea2b9281bc3c51def244441688f893030d3c7b647978f2e3bda43ccb1d288a192c1638b3724a22404a4d97051dd22ce443c9037166a2d2421888af298921e659c970512020b1c2a28b49167a2b3c59f88af20c601bc43c89b5144e336c50c858928d2341c6fa80950bee260493988d2a9731b84a5ac7e72bb14946a22925129360b945a38e6f2967245c69154a19dd22d1aa4dd44524a21a243438b470076525e1e28c349dd3245c3c28ee9112d520e3c885c71dcd46ee89f91baa4a32c7445b94832e0a494459b548391520b1c3258911166e2ce42a289b5142e286451395d529062b3c81b8b34a90755946fa5251a4a240bc59e54818a9e10cc7274fc78b8615047e3546980e2183c2b2546180e21592a22c0d516891276482849ca4a71d7c929494990262522190d5f70641388eb2c8e22a53b241c94e5419801250629dbc75d276d439600490e4a3f3240c8fc54358d32530a66cc16119b150563c39414a7871d749e154338692544a9f2c54727c9502616f9408a863246c6bb8f4529394f0645693c0a10320448404949920a252292ec90524b928de4828a36a85f5a9c2ba5423915252829eec10127b9388e46d8e22a83b009cb865419a90604224cfc331133d4cce4829332818b236c0624d83886a360a872c2df21c9349e16a8d2699b300d466c533f8eb64cfa08ac6870229503e3af9632a81b00acad354078ae65d8a7ebc4431fad4ffe369954899cf22b467353ebaa1e036a9f2c8a729714dc64829370a7c31a0ca1753d58ef651a2202c2c70809449e0fb9126a41718ac9055077867e41da2afc0270abd29de41b8a7683271b5c0c953cb858e58229e3c5a12da54f16ad992f89ad322a46b44c2b82c230aa718c6eb1c614ece3ad88889a6319e469853ad8dca501a895c3332255400637790009ce71b947394eb5899e3ad29d2c51d2bcd4e7e16b94d4897b00e425e51a1899e468295bc573256d12b636f84aca6f3236caed526987c249a294fc289253d40be163860d115240bc747505d8fde41729abc65712dd11763f3845ca6a30104b89534191fe0c9c416882b0de94cde0378de8a4431b843f7871d26821c7a7aac59927aa167a72fc425244134964648fbf18e134862d785991a42165a510cd251745035606a82f5122e47ec72f87e9206a23442fb8623266e0e1c789906b11320cbc58e8b05058e288272fc0d5122e466c06a891705ea225c7748e5f1e264cdc7aa4ee9922e44e43fc8459119e1b8c60f828505023c3cab0886a9cbf397c06a891705ea2264197906b23f63ba42fb862d0c5e307c5f488d1070e0a044318515107a48bc01a82b3056202c419682c514432cdc5828b3914422b3a99bc62d0c5e307c5f488d125cf0a04907c86b0a2a150a774c9171ea9397e06a8ee912164b9a22ccf9b0ff22ae206ac2f508b232f406a46c18d82225a06ac0d50682397a06ad3371cbe035417a869d26a2224c488920ea6a30bd406a93370d3a11642ea88970d823b665a397051db11b0647b88fb2cfa20b4360533788b216bc2cb843f01aa0bd444b8911266e483e9078b46a66f166437087e710fa1c7c02d8199001d483e17a88971202175476cd337166d397e17a8459113a16cc76c845901aa0bd444c89011cbe175459b920f0d3a2d1c99bcb41167a2d244e7860d2e962ad45568ab714ea32e452690e1230e2d0c32e86d310162c1458e8cb91d96008c1da854917a64c3e4ff912d047637fa907c2f5241d4bf60e697209c2f154470b52bd8dc23b12956c1c7255945f6278871c88b311645a3469da6a242a222cc4590d3a0bd48aec91d228d45462e2930ea0db1b0c83685f08d3b116406a82f5123a4cdc34e8d2321522ce45a08fdd163a2cdc59a8b0516922d0c57585450eca0b1c369880b236142a637087e70e3a1c7cb0d915c95871ff438e469d923a48e222ccb4716820bd406a915108b24de4854834105a622742e58b37167a2ce430697051fba0bd495e86e30dca2b0c34e88c126ae003a34ec60d1fba2acc34e8a1d21e2484471d95e9024e0fb4030917d00594af62a2860d2e0a3f7497e92bca6f31b843f3871d0e3e586c0e781c728494d5e1c3807906154d4637087e70e3a1c7cb0d81cb03825092854d15105ea3b9c48890a8a687071c6315341ac364996b7992610f99454617a845922a2171c1a6889ca2a311641a08ed985a62a64561d1510bdd116658e845901aa0bd4248469d95662ab465c869d225249945d84491966e2cf4b828fdd0c1a124456186e10fce21cc38e83ed1db11246b82860d09222b0a76cced92e8d32fe09b815302f5)) (q (ReplayFast.packedGroup 6 0x543e5a0958316855406acf8b9aa7370b6c1dd939aa9ab235c27b8c1a8123040493980ad0776017c1bf813101214af614483b0a4e70b6c8a6834721561a04a8651cda39a475a929c2db1dae0d147ed86ef001e190c08080ad077a340c8d9cd35065144c62d9914d014e3b5c34092ef0b353f4e8d98df29d0f3f4c4ec4da5897e17ca028cb39166e21fc43c927329aa44c402891fb1b4a21fc43c82d516825c145a3957f0a8a560459e92bd069a2cfc306975b1d0e22f45598aad14ba287465c9211208e38ec1fa80432a022c04572806d24a554069ab8b42a9ab0144a7494d5166d53a64888f36a9ab2d0402891fb1b4a0d2c898887f10f20b5459e92bdaafe5c142a29581257a53545a3860d16f222f455f8ab314ba287471d806129d20c32a6ad70529a953a60d4870516924ccc39689daa9ab4af4a50d75b168d4af6abf85452b022e3c5d18ba120be183495e89daa8a30efc2804ea7860e0e0a6d2c87f10f201446d282d50dde0954a509559104200ec07f83831d4e4aba6d2c051226210bc028913128a21bb443f8879001e53541dd8da4a9ab5354a3f834b0dda0b5401d9681097e53a4ac69537253e370c3e5836d1a0953a6a6a803b020212fc2fa851328fe1e4c1a586ed05aa53a4972830b0f76370c432820f18f953a6a6a803b020212fc2fa85132d0251fc3c9929f2d1a21941b6820f127953561de80a91a095146028887f10f20b54a284d818a8a3602a50c82304a65562a28d15714f5472e3fd8f62a263014489891caa6f7009c0e78c64a57f4abc01680f91a4d4af65bc8abea3971e1443f887905aa0d04956889d1dae1b8c8e585cb257a07340e7871500324ae491f94551a4e589c9578ff50a7a124a95ed2b10ff6105478751cb8f0a0d049568ed70dc60b548e581cd29d24ae28e5c78506824ab49b68fe6a26321fc43c805105aa44c289cc2d5255e4ac418581cf010600b2898c6e10682455c7ed8785255a003a799c6e10fde5934485c723019e1c7a028cb391682472c43f887900a22024774890b1e662e648028911188a59f4a284f3390121e14405913117261f9c22e871f226e1f1c3e4803b04f203fc95e955b05c64afc7dd815f2b39242e43f8879239601447748b37168e2c1493988090a8a1bcc5a4890b0cae205c451880b1e662d0c37087e708ba537c89b87c70f92367401d83ed144e04e495e92110b0e00f450c872f19420b244da4051a39621fc43c805115822cf47748b4713b649cc5a44dfb80761a2447d4981945a0962485cee92e0914be16d832480a32cdc8e5887f10f228745148a69160a2cf4028852f15d61d9459a8ee9168e18346fa8dfa8a5f1d6459e852f08b6575432b8b491dce24444c085ca8a5f2c1459a937b167a2b3c6fa860d2941014659e8b050a8a1bcc4e580511692195c8998deb0b0e2cd4212852f15d645244858dfba6f62b3a485cdf51a0e0254a6a452f966a2cf4379890b159e171c774852f07da5c72485c093139637d468380950c1641cc71f86d71bf5014659e8b0512162d1cb8e860d07da37d4567913900a20d3c59a84310e76076c9b554fba6f62d724e5c433139553a604f9454a9bf1e1453954d58c1641ca89cc7851dce2444b3e8899227221ec37186e5001e040406651398e421c7485e8a431aa6312417080f907093e6e34483c311f5242e48591391f36306a307c60f02d305a43504e3f85b638faa62ce5122ad475e467960d11a129de53b82e30202475aa4dc4c1235d29de41b825314ee1bb49dbc4c10f9d472e43f88792396283e48b8a0f2529472e5a38b39276e5c145a48b37167e21fc43c835323962cf292ec4bf10423f6c62e800ea3972d0430688a32936497469f86590292472c52554b585c63eec516939700bd4e5616d8327272a0cb2a4dc5451146360c92e8d3f13b60a7c6bd5445864e0cb41a281f8a7bb23a447283b3101240427bec7911ef94ede43f887924e74014488967d28a249ca95fc03501fe17bc2fa84e71f9e3314324838302664f7495e84c5001a096295ec4c12d7549ce48890052473577c47d4321963a2c14190891d1a5b1e148a3432196822c148fd80d50ce6140ca5a83208a0722a44578bb686432cdc06a86730c96175448e8341228e396c69187590f2210bc9b181a916922cfc5a396ef064234b42814d9d8c1a330c6788d9d242121e643c8b44a233539c169832722323f6c7ba516d921a35dc60f9545181129ce370916c90f32d0453988790d961b2406a92391fc63d045828b3f0f0a0d04169893d255a51340fc523981aa1a1c34486d3296a1b245a19273007529ce5a08b1d10f229cc59b51cb945244ca748d2bd085d2de66618cf1142e3a448784a7381aa472c91c8fe31e82192c5828d0502be00ec2898521168e341449e82d306825c144548b390a8a4afc59a843114e61d643ae889d16f2172c95680cb03f207347f352bf8a8a024c3c8889d0b8e16249798a27032a33c40fc8f87041e4afa91cd1fb1609472ea4d80d49f0f22a4ab288bc9b5f07e40e692f29b4b539c2174a39868654a243cc4911689122e2458c34892351142488a3916820b9436586d310f22cfc3c294c490f319c433a86d3296a21e43f38b4290f321e401d4a3996822c74a2284910ce6192c51c89190c46234c17288cf05120ea409682c70fd257dc59b8da5167215145048a0b2baa) (q (ReplayFast.packedGroup 6 0xea5f2d09316a92f8e1a2939a9513145c24740bb80a202ec33780d50cde4f3ca2492c50bea24742d58ed722624bbc84685390d89212e170966506fa0e1414095e08177014405d883f8b82247468f482182a61b123e1d2bd06f91b0636987ac892312d427b432185c6355205dc05110fe02ec24883208ac336dc2b08b5288e711cc5ce40bb80a224743609077107e02ea2b0ca89173502ee4108051123a02ec15682b305621f0a05dc821077602ea113c8a311d236347c840bb844e208401c845700a21b0448e884b0a4a1abc44b87590ac21b04ac0864b20ee014494d891d05b6396c44d92cb065e02ec7ec832d03b62f8c5d58b7f16ba2c046648ae497c75bbca8084732b0636c45b3484b844e208401c845700a24a6c360891d17ca158494d891d05b6396c05d8fd9065a0aa4151837d070a212c433456184a615845f18c51250a04047164be590d2218415082bd17c635bc40392bd09d213cc1be92e510f60b84b454be38fd63ed421180f92aa238b23e1c2db1cb60cb4296d23f0709089e41083bb17c61d64410803908ae014494d86c11c722f94af58e2d00a24a6cabf86c12b0238e4410803520ee247416d8e5b259602c41968ed7055207c437883e906fa17b41c385f71e222cd41138ab314d214b4add8b6720961f0a113cb43044e230a296ca5d14d214b4add4be5923a2f9499c8245057a219c94f8e7697c720845f180509c5b404452a800e97c700d494d891d05b6396c1dd8e3901620cb415482a306fa0e14431884b81f24af2410d0770d82014448e8821107f0b540288e5b085e0d049b18ed703363942410c05125361b0483b924d23f62f8c41f884b1092202487e83b30eb2247416d8e5b1c5a4b2c01d851b104241b4ac085f70c42189499c922f02ee02c4362889506524ae40ca819d05160e1c8e68f1196de3c445d14be380a21b0483b924d23f6014448e82db1cb638b401d853917c6219c1618281004e09dc84b4be38a724a6c716891d1cb60b6c96d8d6f17c64af484bc1770706425c2f495a1218143f6028929b20ee493448e8e3924e643f416d8e5b1dae02c419681a103f149ce0289077249a49ca5f2cbe50b8a1af25f1cfaf17c6003401d845521814b6ea0e8fb4a4e7014494d8e39123a0b6c72d8e2d234a00ec0588539065a2f9443381f9253e067a8fdc051123a451c028929b0d8241dc8fd92cb123a38b444c832f007614e4141880910422cfc23987d324e54b2e5be8b6d17422d6c58c8aff26622b8a939cb3716822ce459a93b5167d47ee02891d7923a396a8e6d6c92367228c99d51a5858609dc140837ca1fb00dc774883ca1530a1c0eb507780a240ae48e8d22a02715144da89b71c393b0600690bc97cb1b0c84685ee8d831e14028929b123a3db48a38897113242a480986710cea1aa401d83bb296e1b047608be48d830b6c76b94b70dc6040436092d0a027014448e8f6d1cb61e147169013007214e4141851b20da188431293391aa621ac13f8f0f18ca0f8c20d501380a24a6c71695d31c7252da3f9c6e1049a1fcc3e64fb1a5ae3dc66d88b9a8d83131451686c098172b0c605871c9e27228cb234ee99db203fc71c8f7b001d3b6601a8037293538b607f82db077a28b499c8ae08d8300a41d844ef9232188c71691d70746306c2778c4f0d861af4bbd85c502ed014602880910d06244481586c09ca32a4443e8e5129c53a9e03782fc99830ac43e74c13a0962d9a5f2c2e3020200ec02f898d02623ec2541c5af1ee110860538347236642aa0a0c2bf03d608c2048c14123f65c14028809101aa1a14340864b068210845f295f7182656046609363035254ec2c9889d0eb21e4454191872be12a0e5608abf14ba33c47208a83166933062d9907698270b4c1a08785255a22742c992b897cb014404880d50d021a1474884218f2633042c9953e828302442ea84211db205040488051122e52cc78990fc8d3b2f9458e442180a2024406a86850d021a74b8295f30d0a1a043c983450842227234ec917206a307c2f2855f00750506028809101aa1a142ea8ee91db21e14370869d29be1f9c8ab840b0281026e04d8b40931b26341c1469b8dda1304ad1882323b10246028869b0b5e1e4444e8a0f05b63b5c1a094b1182602449c680bb088610fc007950d034a0df48098fcf0b2a17b49ce84c509c643e2048c2db0dc61b940484c1385b6014489e8fdb0123348400780912b451a6e0288c131d4e1a6a7aac86b10c20a9c1614ea785aa21f4939834121ca4d8c0cd800f0dc65d744ec808d1d4d1a6e34d8a0f1dae2cdcb82805116822cf45a38b35168618349658b3f0dc61b9400791a5020202b47aa85f48d37473402882db1fb644f434d91a58d0a1a0416d803b0122003a34dc05105b63f6c76b913d234a3f3c34d800ea39b245c8e64c1380a2304c2d793b6a4a723047c88e610fa655b2884d109167d44f6170913c98272d0459e805124a6304ca5992da982701447748c12aa8f0d3c8c04c1385b60d1476b939b0dc61b940078101015a190c02f83bd2a1a5a043408c12aa8b0d348c0553baa7631f2a9fccd32a7734d468253b7868a3dc2510cb3316de2e6458d82c7144110862c9842106520cac43d82dd05be0f2415582b3276e003aa8dc25907013db61a28f6ca75f17d49d785eea027404ca89c1a106594e3624a83e32719) (ReplayFast.packedGroup 6 0x224405b549b806e526a448c8ff078a07bc01d85170ea902de35988ff048a37ec75585f5112205647fb805d29760d0c05b545d8d6609142f690b3189a478aa17d02119011c463b886b3048a37ec41280c3240623dc42880cf189a17dc38847459bda020405b4711904a23dc48a87590e891ace35987710e211ace41286730d121a1c359803b285e518c31382bd0a86530c43288f304fa5a4aa17c6890d0e2094359803b1bf619cc061968720064b7c2288755054654fc20e926f09d6219296fc6e927991ace0618dfb0ce61d6435985f70e8b5a1cb5a46b3985a1d14359926f019d1ace343868920061d140078dfb0ce60914359942e8e8b1a1c3449003048a4edc37488250d1221744798f1700160f943a285f3056a040c013825c980f20ec0f6875128ba1d52388c6870d12400c36f8711082249f2359d2df0af9091612286e7105e29dc61686b32bbe54e2122c24522612f5e3748bd70075091660386870d12400caac94630bca09146168c2b878252dc0074245904a1ba46158c2d19f2091415e8851056a033c3a283eaaab31a2434390030ce6301caac8c2d290e37ec795800f10a20b8c08092d1019e2634262962b1f9955663748ed69b1b4b7c2ba4c079b1a301c85995590d0e1a247cb9611104a332479a92c9001e0404a144c078dbe1044abc8c0710f9556650796b9216619b48d74d8d9b1a44c2794c5ed184a3ca2336c6e90cd944c650794cd077e0b6c41c964100753ca64ae86eb17bd36366fd86870d1219cc6c68711104a3ca401d8901121a23cc898953eaaa3150c432553fac5615f42ba85d100f6003c374928b2a7e5286a508b3eaa932eb45cf87d3176554fe5a28b3f16862c14aba8aeaaa371d9c3b48aeca263518c31385e7048a0af42a1913107011c4633986890d0e37ec36f8ac30e42332438881d1185a317c0f69038aa031104247527d8d0e1a2493e54e383da1d52a5bc2e320913ca6794803aa96b0b54b22839b04f20e0aa4dc8ff02b24ebc2fa83e51e6951763748450a8932444837541d904a31129e7c3c52d854ede1e29498a76b0b74ac34ee9a74e4a3c774800e9bf724446fd538d878a23fa9a3c6870d1223cc01d81eb06560c9416f8fd8a6770f7cb5c53398d0e20d425f86b30bea1bb4afc533382f204aca2e42bb848e0aec15a533180f615ea96dd0b325121f2a952ca551882003a944d0b30e261f3a6fdd67d206e3cb46fd52858e26033a419c833251149f62288cc898c7318c85e81d10056106a939c1ef068a4e2c7ad519b9232466a928c95d07ca3322923d4e3152148be41987cea3f717d42f68129177d3e6e27791fb12223e6a83bc0ff07861a2401a898105aa17bc83b8cc52a3547ee2778911200a4d1a801c00d0076114441d9002a39b0d345424d8d8dd60b8401d8c49107636328aac83b001e110479a4cdf830205e2507c3c1280119b641c844b0e9d13be06a84ef19be1ba437586e70cda03fc0b090fc8cdb19b450780d50ef2337c37386eb0dd221ec27791550d021e7401d83bb191d455634b8fe3001e1474289852102025a043aa8981198a07bc161916522634a7c432466d81aa1de466f86e909de19bc338866d249a114441481f70ea93f3e7e68fcf2d39443660f8fce8cdb03542778cdf0d5219b433886e70dd61ba443d85c1112e227448c800f00760404968898d210e131424c92a51f9943f601a800f05c626027cbcdd100753a0e4518e8311c938e64ec838299bf13bc06a87792182337c6e8803b02c2057c7ac4cdf81aa13bc3bc90c1141e5dfc7cb881d12d63c44212955b01f2337c33a86851c72003c26087c70fa22d2459b8b47167a4ccc59c4cdf9cee337c01d4f9781aa13bc66c8779218239dc7cb800f007647141904f978ef24304005803b1f2e20a435a891d0d5221a2860c51d0a421d3a7cbc69721ba332271cc15f02c252d24c0c9810709337e41982530f9e0c847cb46b5854e0a8c3a846a98d5e1ad444b466d8d521ab444b44ef81aa337c76b891d0ef2226437386eb0dd213bc336800e89df24743bc84ef0072003c41385391c720a0c18b83191c7d425e1fd81b515d9424e5b7925116fd41b607f93ae9e2309343f687c89ca34b8c7284cdf81aa283c66f86eb0dce1e740808c250cda17d4662803909623c42336c1010cda309266fc0d50ef241b466f81f5220141de7e785ee9f9b00a47e6506d81aa1de466f882712ba1d3c2fa844b2bf1337e66f80d50ef20ef473b4f118c92096409a92e49dd3146c28b8e309c5709241c1466d8cda38aa23ec47d045939de6648d3518c21d426d8c8ab0f56222c7654cdf941e38e406a87790f3a337c41391010e9e112c93e4cdf941e03543bc8cdf05c2374401d80ff145a0dfc1c2819d1b6204d42f74db1927a0ec266fca0f1c7203543bc8cdf001e36c473b83e5235e17d441480f90ea2192415184f509da21926d8c5ed0bde03fc8868cc899bf38e46d88fb5001e03e466f4e77941e331406a87790ea61d3c414938904b203fcbbf8fcf07012f5e2258bd69ca344445ab4e2d807200dc94785ec9b6f2dbc5ae8b1b16022b949258ba29b633ba4923803a9b1b1d440f9819d2d5a00ea6aac3451fa1347e5b28b75174655bc8bf4cc98ea64e243a7495d8a36145c3a740d580a202ec33980d522aa244c4ae4c6b869a31aa1bcc5f502020de4af74c5197c6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec0f280b7103e475205bc07b03ca02dc6fd881f003e337462b82210dc21f9c22e8a7326f63ef4713871723e9315e01b905b0c56518c3138fb521ea150c4328277050209fc5fb95608443337462b81e5103e01ec110862b28c63ed494790f5007212fc8fd800f0f96138404092611acd337662b80b71bf6007c0f2881f00f63fb466e8f6f278a4be422991fd02ba32ca97cc81f17c212fc315946327c23ed42888a54a3fb079403d881f1ede47f401d4cdd83ca207c03d8cdd11fd416e97c85ed0bde12e40798fb520b533760f2881f016e37ec00f8c571fda0f1c66e4fed8dc21f9c22e8dd30e3e1f244329261057e290a66ecfed03ca315c66e8d1111062a74678928f17c217dcba4528f98ae02dc6fd801f0076079440f807b23fa23fa110d2f92d7208828fed3c5054a5ae4626862b0c4e3ed4aa84cdd9fda37ec0f2807b18ae02dc5aa8b1316562e6c3b38883153a33c474793550bee1f4497c96b919b93fb60f2807b075a2d1a62bc1e500f6207c62b8835097e317499c40c7818e17ba6c6cb7327862e3a686c6d5290101ee33981e51bf601ec48096870c5240d203dcdfb00f62d1252bd0b3083a1f2c2758d0c80f702dc0f28dfb0d0e007c03d868914ae37b44418d8d007537b668887610ec61b843f38a0115d9363652b8b350ec21a0c3258a9b1afe2a8c6148a5700f62ce42188f4f1bd6024c43982d3078a47f439c4a7183b6351252bc0b7168101ee03d83ed03ca1a1c339881f016e37ec00f8d8d01861a0c22b86890c9637b452b8b41168e00ec59a876111062a8c54d8a71185235fc3e896c7001e2ce42188f4f1bd6024c4398739078a0b7c8fe4a5797ea295c3e88b411a22220c54e8a7114b6519c5d04ded8d121a1c47a407b83ca1a1c339881f016e37ec00f8d8d01861a0c344962b11ea01ea6c6c62b28c6189c2f28fb50a8629563e5827710c901ee00f807b16823444441845714aa2d1c53887d119bb5b1c66e800e9a1b0a844324cdd9b1a15f247aca770075119619f832683cb07947f6861f0bda337423289011a1a37b429f8539098a3bcc47a882d251e056447d4fed9bf6079423289011fda5a1a232c1e508ca187c2f6953f122a343429c8ef3189a23eaa9fc1e508ca37b666e80ff0c3e17b448a8d0d0a7e14e4262928f07825802686c91519ba187cad586c30b724232232cdfb08ca2d125efc3bf17bd1196a9f80b703ca343417a84650c52518c31595592ac62acc68d8883110e0cbc6f682d3003655aca3c8d53039e1c94a03830caad70b040e48232aac718a44e794630bee1184460937b039e1b9437183872ac358dc007555988ca18a45a34e458a4a3912a9fc4650c52343405b85f72a73273c5a397471566346ca75c88329372d043b08b349a1b1194a3183bf1a1949165d28ee5173534360f28bdf85b65334516882d10565952232c1e5016e17b42f792c508ca34342cf805902ae00eca758bdf299a088487790b29a1b49146fd81e50bda3434a0390b30af21744a4d8ec50e2a3f9aa4dcdfb248a34340f285ed21663bcc28784e507c257d406180b7003e17bc07196d9076629e4877887d17be1c4c07b8865005a0b048108887153a2d1ca2ecb05267727246b48b1c9a1b49140f28c4d1bf658ac05b801f248a01ec0f285ef044215f42ba911f01a62cfcac0951911fe076c4048b411c3e1d6c68652df8dca071438f524583ca17bc07f94eb299934463ad876116a523be67d802d11ae0a1438f446583ca17b401c8ef3006a088441683c111fd07966fd867301865a1c6fd8b45016e37ec00f86730d0e0794313854328c618ac2fb80c3185a20b415e94c310ca23cc6a9827d056a5acc44181eb28f1079606186731bf65a1c6fd8b45016e37ec00f88ef01861a0c3398d1100f6501caa1841108321a24343803b0ce61a1c2a184650fa2354c38d80f7001e079409382d7061d07965a38a71110e0cbc81081e5057e08aa232c82d10ca0af401680f728aa1194007407b8afa15d4b7285d1010a01ec898d4551815344647780c31bf61a0c33980b722620fb4a038d110af217449228b3f16861f4c5a0927d9c3e30e4a335245ab022ea45d0875b25d206a47f35131ac5634465a38b3f16861f4c5388e1f11061d9c5aa48ef818619cc6fd96871a22421caa192d111de1044abc800e91df02dc34186890d0e23bc16a887d185a0f8c37881a107825884196833f1fb123be07c80b71bf6007c06186730d121a1c16d846d007623bc9228543226200b2922c40d1f9a1ebc0075217a8ce2cfa898c2bd2986219447992bd2d41344633986831bf615f42ba85d12a4e034c6884f07858208cc14388648f5f0b8401d824f18920df205bc0b7104a3dbc1e380b70f5e20947b78f071fbf1a0c01c844f29fe3ba23d7c0b70d0644c23a2cba1163238cc57f46b381fa4eba122c86d0f5d02de05b86e7048a1acca9c93c5022a114492f8711878e34d2359c0b7105e1b9c3438689185a0c7496f927c863b20bc373831d0982114492f8d350552491442887c8863b1b9c9178fdf0556491205bc6b30e2202dc36f887d104a23fc18e8750816f1acc12280b70c3e17b48598c4d242d02de38886b3016e4cecb5c88251e6902de412945d0c5217dc6fd87110d66091447b88ff1202526c05b94b70e8a0f14774803aa96f2d14b58902119c102de35987112936) (ReplayFast.packedGroup 6 0x92624784930ade00640e4966c83e30b4c03d938d11fe0f1c01d81f1298a0204a368d01062e446a0f8c62b177e14dc5de9463274e040c0078c670e2e070c249856f2cda00620dcc12528c601745ef412581b201746fd807b03e617b42f78125082e3bcc01b81b9280e07c473686b724ce0b4c762819b061d07c6a0385ef00f6381c2f68ef32a5a48fc28b95f5082e38c4a78946d2db20b4c18b8a90837301742f681252bea5332092c0d900f6381c02e85ef0bda37ec0f98c4107ae294491f8125104a20b44159655189a44c41698ec5065a0fa40d086f0824b01740928c4d11fd049606c807b07ae310402e85ed1bf607cc898805d01b20b541a9807b07ae310470385ed09360b946fd81f30186315c09285371c5a12c47948517001e124c01692af02fe070c124801904c25b54160828b03f60cbc3e88b45110e2a7452d8955168e2d0c59f8b41114a366c3d9875b101e08f497181b9134d04962f780ff188e23fa06cc07b024a102420b805d018637ec23e80d9104a57d4416882b0bda3aac2fb803b03e21accb27800f14f2079c19640d980f6049420b8dfb018601740f98ac30bee03649c688ff2c9e461206cc125158615b431585f708fa501c03d8409082e01746fd81f3018623fcb278179078a036401d8475090a005c53c852303e217a4a368ee906464e02561c12508fa030c03d841707da37ec02e81f30bda17bc77980e315865b641d98b47168a30ac4e08a9d14b62d0499d8b1516221d6c74f4c2b9a02431ca2e8a9c958701ec092847d280e4d3223ec12500ba11f4afa882d105646ba23ec05d2999049623e805d1bf601ec0f981250c56518c6158d5325be2b0c39286e304fe003c359882b0a6e2192359c6b3007530ae61581250bee01740618dfb23f623fc412928ea663168c9c3528f968a49d6b5989c0a3f704942fb8c2b08fa37ec061807b03e60f1c8c2c03b2d662d148638d0113832d044e08e1f162134060f7946c98570494a31862b1bf601ec0f98c2b1aa64b7c56191fb2d2d30ae03d85bd024a17dc23e805d1bf607cc06190d9185600ec1e388ff11f62094426926b03e130ae29b8499091e005c22281f0965f0564544cc670be9270670f8df715b51c5e29b8a8888fb0174110c82d271907c638b8b44824b0174063807a80bb37ec03d81f3024a1a1c344803b03e220b4843805d0442104caa192d12eda03dc01682bd251e403a02ecdfb00f607cc09286870d1200ec0f8805d0443518c15e807b082e20b41e294c503ee1d5415a846f04fa21920f9c77b003d01763438689024a00ec03d81f12a86016402e8dfb28f608820f8c12500f607cc3c381f105b23104040946323fa39f20f8cdfb00f604940f987870d0e1a2401d882d0016002432580c303e217dc31594631856354c15e89cf0e4a21940e5852508fa431c54e8aa519e22934ba38d0083e301ec3c3882d001600240f8857d00fe5b946a984c50e4a00ac29e94c903a107ce3438689024a00ec416807b03e60b64620808128c615ec8fe82bd298a1dec0fb89c1109511f65ca8b17165e46145d941f38d0e1a24092803b03e6518c15e8009001620b403d8dfb23f6531416f83c504421deca6981f71096370c1a882b50af63e0c23e4221878a08824e0c47710c907ce09286870d1200ec2be805300ae4f3ca6241f18016030c08092d105c60f041bf8fcd09890496616807b03e61024092882d001e07c403d8409001e1a0c70389c083e707cc6164e7d839e1c92425c8250ef61d520f9c12507ae01ec0f994551aa6331a0f9c12500f62ef43418fd91bf61a1c32580c3109617dc2f281f3003e0b4c76283c5064e45c4976832f0032124c2929275110e2e545d9869f1cfa118293aca9d154a33c452684611a01212e092857d00f62ef43418fd910965b9476288bb07d2003a425c3c105aa0c9c196830505520df2121c75b16810496616807b024a1024416800f109607c6a3182bd04860f140f882b49097049403d8409001e1a0c42589c19fb222ee1e281f105ba0cb2425c12500f6102400790870b7a5db4416868701860f0412781f110950496616868700f604943c3945528261c848e58ac30b7a518c2be911f24ea17cc262800d03a21a1ca31857d223e17cc262800d1176097441683c525f122ee88f8d40824b01ec09285e503e637ec00f868328c6030c5a281f3057a17dc4168717078a120c0f592f91fb23e0c121827d22e208b4007886510f611e41f54717a8f25accad444838686005c0a041f38f3a07ca110d171090507ce66e89c103e6003a092c82d0d0e030c03d8dfb0aea088438b857d0b7a009c0309275024a17cc262800d07d20f946a0825d1e2e2d144168b4716860f1443e82c525f251e481095a9153a33c4b58857711761f4c6408b10a5f30afcb2452a38eb62cfa947c289050e58da935c0172575121e3438689007620dc03d86e7184e2a5402b857908e2121c3a751fda53e514a8fdc5bd2661468601b84bf274d45c61e2952a98cf145c1f293ae818f45c406347b1838e4a8a122c2450f6126564ca8c6723411ebe95787aea1eb0f947fa4fed89b6135434f4e27975e2cc40118b189acf2ebc3668ba09a031a7c5cb4cdd88820faa62bc6c910f91c5e0148413044315d4935857c83cb1e0c11540b78e3e2194150926080f737ec5a2807b03ca02dc4808d00816f)) (q (ReplayFast.packedGroup 6 0x38ea248c8831c3e221c3b1832f0d650926124807e89170cbca949020863b2d1403f831d084a1b9c41b86830c960b8c24288830eb24f3218ec6e7106e1a24343868312d63fe418e4249906e243424540c3a1ce179c350407f8d0e0174416807f01aa3bdc4888779055e0a946758755298611dc6e0407f8d062ce4061868300ba01fc43c801f0c96525c1248b370922221c441832f1682387c3b186b3967e2bac15f81cd03d608aa248c9cf153a2a6c5528d1b090a35fc5268b4121ce2d0c21a8cc30a8a0a343698a17167a124430686a11d9e38ec2f3c13d016a3a62248c049058a024c1468b31059a0f146508327012e0cfc571424980ba525c061868300fe21e4124801f105a2cdc2a281f3218e221c1978483268e3c720f9ca9d153633c45a08b43139e1b4c71381f308d71834ba343ab8da60c8658e8023160907ce5878023164d01fe5a286831672017403f82490d06030c00f882d0baa0c841d5849108d6220c0f9947888d70f0416a85e72b022a746788b470d662d0c2358b3e8d675bd492245e796d257245b38b6d16ca387c2358a9c89230eac344868728aa472c9bd87af257d11ae3ad846a8643092434180c3003e1a2419090c7110e0cbc2368483268d0c8602e864b166e092422d828d153a2a6c5528cc31afe29348bf90e7167a0c8430692110d3e1a847f684fd0a5604f45f3432180fe2d1a124c6831672017432586830186092443c8b370a8a0c84a75448797221d845a84321953635fc59a8deb168109265a2868316720b8c12482d507820d4c02e916d05ca1a0c061801f0d0e192c2a284870d66221c19792ad0d6e0c841be838528aa003c95785e71ba61fec20784908d6f0aa49b546b38a8a2a7454d8aa51a36330c6788d7f149a585403d969f0c1a48444528ecf23ee22f47f69474890f121c44186739a2217a65aa84e98ece2e6a243ca9d153633c46bf961500f65a7ca1d905885c7017459b42498d06030c02e864b049221e459b82e3168e273ca9c8b392d4a3984b7a860d0a8a10c436986b11c9d0b8e061801f105a1a1c48694c3054a30d2124cb450d061a1c59c82e30d0620b412481f3218d0926343824909d2017403f864b0d06030c59b801f153a2a6c6bf9615090e01ea274c2e328a9121e341864b0a8a5a7c4528d9c84932d1402e807f018656043258683078220b42ea82db298a07cca3c90c7153a2a6c6788d7f2c2a416423587b71bae2d6a0f9c2db03d6521203fc3c100fe521a061c0c30ee220b436f93cc81870174341864b018609240f98dd122aa0b6459b8b4503ee534c425832f084a221c242ca9b1afe45fc59c447d8ed22baa1d5c82d078204041908e8505424abc29e8865253e13a49684249818645b402e86870d06192c1d58249173e2bdc5a98ba10eda220c6798e4084932cdc1248b5915fa1dac23e4249aa36220c54d8d7f1672439c049824888fb2e545ac8bb32a920fec4298bac856b2dac5b48b6516da229470540c38d0e11f40f98dd122aa002c17180c303ee0f1416f90168187374441682bf03da05ec15a822d08f20f1497c80c310c90ad64168f8303ae0ad414388f310c50b8e005805d078204041718c351f9e263223ec05d0d061a243439003075611f459b83c5186a2d14a5b90c72eaa2a7454d854519e239046b38e2688fb0f0416d81f71dae1ba480b43ab8efa301a12ec34105a6534a124c2d3279d0756366802282f71e0ca7140c384fa097203fcc1f0bce312a03dcb9116c62d44aea8b7280bb01ec02e8673122a3ab202ec05d018637ecb43405d80ba207c03f817b078e23fa0bdc05d1bf601ec0f9817b03aa207ca31862b1f6a00ec29b84bf14a9075602e8be102f601fc40f905b007505ee03f805d103e4e3203fc6890d0e00ec02e81d500ba4e3c344807f00f6381c0bd8dfb0d06017453b828d0c9607cca55881f0186116c2ac85d511e63f8412483ed082e102400782d90102353424385790d9212041d5810b08fa03dc1c385f300be1ee404994cb22320cbc5a29479110e2a7454d8aa514b633c46bf8b1d1682485c5a388a911822cfc52692e904e21f744d58b39159e163421a8a1087573ed401682bd201d09267f08a770d0601ec2be8c41254a5b948aa90f480ff0174616807f03ab518c2f2855e80ff017403f938e824b215c15087c880ff01fc6fd8b4480ff1a2403d805d00fe1024124817b018604941d581d5090a11f41eb448580f6017403f80c3024a0eac20b83ed29563ed401682472dce0a2c36486e703522cfc5a0875b25d10926a3d920b1b26003a0ead4ab10ae0af4b63802d001e482c0bd847c80ff017403f94630bca157c616407f8d121a1c01d807f271e017203fc6890d0e00ec47980c3024a0eac344807b00ba52ac40f824900fe3ed401696c7048e5b9c14586e125f2075223ec0f7139901fe02e81250afa5b9403f84c107af452c007424990ae0af4b638bf5005a06e67e5800e824b1a2434388f500bb37ec061968700b9036600586b280bb036402e8dfb00f607cc09294630372105c204857317be0b4c76291fd1b0a092441295f510561bc475593ef2a25092603d938d11fe2194b278537007507c6a3c888483730494a31862b01b237ec03d81f30372354c73e41b9837201ec06c8bbd024a518c02e8dfb03e63b140f88825105a20ac01d83c711f62134124933125d9) (ReplayFast.packedGroup 6 0xb0a27dc6df09f528d633d85ab0b31280640e86df0ef21c74afa8829104e28049bd840b081e00ec00e802d1aae0d041698181190e31a451a80af02c23412643c0a3190d32ce051816f190f020c06b4c699d2e102c2e54c678cf21af2202c4051639317e516939706fd3136096814f02f1312e2fb92a0988f22ac4568b8698830b847154c2dadaa00b21c5c5a5071631a2045c57b0116014c0058c692e6a166a615c9e118dd30960e7802c82d317fc0b44c0792be2e2c5cb85f916d911fe23f801c97c31d9c94946dba1d61b643f1422392b20b243f186db142d085694f94a281c30b4c1a380870b7e4d6444e821504460c945f080e097cf1b9c3c0927297c3097c66f47a18f42159a5efca6b198127c60af8690887324cc4f8854521ce161c777800308712f6603f8bb097af11045acc40b09252b0e0168cfb1ec5273e29e8b59104e273a34bc6cb1c69101e203803b087a2b0a348c691003e1a5a5dfc4f50c81005600f8014977b151c2a28b7096b31114561c53109252a9e5c18b8f24262dd24e7c4f310c923ce2fc864d11e527360df81e7045d269e19a82cb00c60bea47aca5b25c606bc5588cf10d9a3b947068a6505d60e5450b894b12b626aa479ca9d15362a946618d7f149a390c91a869f07da397a459c1a924ca1b24383487981120d342df945f01c11cde41a871d00720a9c39b8860906b1c7428a886b0e6f12046e946899bb2210446b461d96de38645d143ad8fda2aa4431420f839e1c7a00fc01f041d0de61df88fa85eb2bac19b8ace844320ec47b401f922a007c480820f841e59f478f803a841f1a2477e41f388ee1d5202ec7870a85007e00f8f9500b9045653c9525088250e2081c3e508a10406505858a80bb01745a240fda9ee48a202ec115003e03f41d681010e6e3dbc081805d196656fcb2d40f78ffa219202ec01f0e6e0de417a8037044201742218517089214449d385ed0bea3aac53c8cc51b9603dc6a988650e4a0b0c10e820f0651040e080801f022a03f439b8f6f075a22cc1bc82f500ba00dc110939d0c3a32cc9f08f19014e0c64258850f03e6124c00c81030bde17dc66294410c92201c0998865043e0c4493a410380323fdc93381031ade219410f83111daa270230ec7371ede22cc1bc80370a2e53149d34379806e3f7a080c0fd0202117408a8101075a03f443c801f06f255e425d861c8bcf1b7c848410181fa04542f38835097e340c9038c5d01f204041bd800f1f6a2fda43cc82b1edd179e43c83ad0bcd21e602e8115075a007c9ce80fd006e0884227883917ae38c430ec221003e01740078c25198a0964b13910d25c90eb607e801f187903f6110801f007603f41e38aa683e701742e9861c81fb007c1108115007607cc1d68f6f11f621e417a8841015e32cc2cc88f511e610fc23893af14f21c9407e8c87065923d608a801f044200ec0578cb3084a0eb47b788791012560447a843f275e03f4007951f28f232dc5a048f5ab022d046888cb691e74bbc6ad871c90f3045400f82210076478c1d6c15d02b22a2465941f38442007c02e95df11e6007c6214115822a07cc00f83ad10f2481c459c4bf106a01748d08be10bea331407b8fb528412246076818306d121e600f822103e63cb4553411583e6007c43c84bf022a17d443d810124b921e6624801f154e07ca1d6c01f075a07ca248c24d0f950b8e076836883e72d1459c89a711ea007c44882f505c6017443c82210a8a07cc44188b3006e27345a08e1f0ec62cfc575805d0922073466294412e4101e603c8cd6939b15145a08b3d16862c7458286d3205d22ce443832f139e22cc4e682d3255a3cb401d8465064a36bc19349cd96825594ba38aad07570eac5a141f385c615144d388f5003e224417a8879153a07cc561956500ba33c472082d31986273c110801f1c76390c46088bd167a20ac03083ed070e1f446ce88ff19ae273418594550632331402f82c301ee21942998648958701746788e41139e088400f8b3d1b3a1b8c37293af001e03f401d49cd9d8a51542f785ed01ee12c46a98e7d005912462488cd691232ce4171887911ea01744d389cd2aca20944e788910f6e3934ba38cf3218d22461108825003e23fc1e3803b0cda29e402e8e411566287468d8e3b110e220c030832f1122431c52a93d514ef546c59f4a558dd62a42448c66d14f223fc1e394bb11223aaa4e6c75911062a7467887711c81269e43c8b4691eb017443c8221003e533441588f3807641dc07f800d275d22ce5a08b3d168e2d0c59f943b19e6387a43cc221003e310c429cc3d1e59213613c825888cb0b4c232484b978607bc3db952318bd1ede0f7903888cb028c23247af942e37ba38bc3fb1b311ade5b18bd9171d1ace6148d448bcf2d042f3805d1da91a1e36f93528d071f9c37092c28443007c11045e79c3e2cfa248cff70bdd12169518b40863b31940e5802c8493066c0eb407f91661b34727401f985a01fc00f8ef700ba035437388370d121a1c34182af055639dc92f87cf0efe4eea061c60d153a2a6c5528d1b198635fc5268ecf1c7645fc873869f0d4213f42f3401f80ba1a0c03f8a77051a192c18e88790492007c1718b3d16722c745a38b410a8a030c70f8491160a418481740c3963a2d1c4548b3d0c1a2ce454e8a9b154a346c2428cc31afe293476784350186))) (q (q (ReplayFast.packedGroup 6 0xfb41ef841107c250945e18b3701aa2d0c5a08b3b10161b4c2a3909b23a21944660891916793f8e472829f11d13f7e2a691b09fb300ec33e9390835719840d54fcf943a2acc8f54fcb89e22ae27abc8d30c723d5a7cacb3915d63dbe1728b3f166e06d48094f6b8f96304443383e90a72130a7b1c8f90a4223ea693c4f30ae909f616a839f0706349c013802b04fa19049a74f2986820c2a792c2d5073e52547b94f1985aa0e7c46888d3193633ec40281292cde071c6934efd8ed2385277bc7db07263e42774c6150fb23b8276ecfed0ac53b5600881fc9b5316d46d44a8f91622a3a756c5e109a622f2755c39f25f93a7e2fc854704e93a662a093f29d2f486c33090a49d0f13ac0158f549cfb18cc81a4e6d8ff2302272fccbb26ad38e62a786d9142d01661a580589c0304d43234dfb97d2022498f4ddb96de18345db4dc785a651326dccceb205a2e2a16cd4c305b20a0a6d7c59502be33226cdd0c11992057c2cd4d5183ea38b26a4c78105a653c4a82927299eb2f0c22681ef0eee1b7c88087b72812003c16e8f59275a371a545c4f1061e59bc2b9864082ef1af4362812f02ed29fe67a888494934a7c09a86ed0e4613c41f08d510059279e208857d253e1c8a3f1c769111230e497146db803e2cea111ccf11986229c2a391eb117a158c139811b09ba251c498802512ce27a453f87e313ce01cc17682230db6285a4f3c00300864c2a3f1ccc30a8e158c26e88a7142a0fec1f787e3044601cc0218041142e1e8c9f242239986158c26e913f044624824edd2d91ae524fe4f392588d6f16dc8d642d98a8600ac161429386820162118c0270c890166a248b491c022d1c70086b726f20a4c4ed877900b22264480823109f6462caa285af00362cdc2308ab3155a297450e8cb9167e2cd45a183fb220a1b343e98fe500c21c243b5893f03522bac4049537061a4f4416c49db8ef237ea49fc8e705a60ecc6828f5b127a376c71642d985b25442149d4491ba20a4c59e8a8b16711ade14982310ef222644808e012892462c02c8dd109f60b547cd901d0b0216bc32c893f172e1adc5b1493fa84e24fc4ed88bd1566297450e8a490ca236e430e902c94932d845a78b83170e44141fd86cd00c21c240d4830c93b72edc3288b8a927f36bc3288d9a852708c459b8dd105262cf235bc7791ba213ec5c782311132240402c8f9b0cb22e045c985471dca352435b4293a8922d243bc80591c0222644808b4705ca228c1498a191986287465c8a4915661276767869f26c2230426c8273093a0e5a32cc6e72efd0a4e1498b390ef213ec02c918b1c0222644808231168e228c2d7893f0ad619640308abf19e223041c3830b05ae0b6423090dd12d524fe7928b3e8cb3551444c89010ad6018447483b305a634147ad893d0c86376c92342939c022d1ca248b490ef2374402c8899120208c41498b3d0166228c71c8ab3155a2adc50e8cb9149a43844ed8d3f053e2cdc32c86a1127e38ea71cc77909f6016444c890104620a4c8e6846112d6109459a8b3f166e45fc1fd8a99a6de289a149cdd1167a1de427d80592892380444c890104622d1c1728acf167e2d2459b88a315321a84307829315662b049b088c1093a389e3ee9474954f51bc01d4a99948e32e45248cf105a6228c4608d3f070e0ecc1848f5b127a3414549c1951c592a2e32b8b4884632a4c99a8a8b0036462c2d287791132240470094491ba213ec16994f324e607bca5d81410cca0ecc37386e90462024c91f815d1d0e55fc42783c907061d541c38425274a2a2480e8e2715322d249b48b3895332e645b98b8117262a9c90a4a9389f62a4c3748ec495272a4c70c800e80b313ec1a082d315320164549879d10f938ae5b98b7d0bfa2dc202cc34115324cd4545801b0ef2355c2d2914712023804a2482d30bee374427d94f324e607bca5d81412ad64f441d9815d0dce1e74049805907920964a7e957f2d020e0c3aa901d070e10947138ff1154e23a48054aa795822afc5148cf11c1a2a9a713cb7d28d632542c64a9986823804a2482d30ef2355c2fb8dd109f6301c54c8e2b24e652ec71380590f3938ae6038f9b05a60d046ab975d01960ca46828e2b03ee05641e44e2b980e3e6c16983410bee0ca468281f71e8217ba54ccdd1068238046038f9b28920b4c3bc8d570bee13ec54c8e271c7238ac2c98685224e0ca271ccdd10bee0d041698e01180e3e6c54c85ee9c5b2a4402992469c570b4c1a08fe31e8224f468281f51eea002c7ec4e27a97617bc2f985930a3227c26fdc96b089a37ea70cc2d72b0d24de49b8b469c171b345a14dfb8dce594a35bcb630d6e158a6ebc2d5122e4a541cf88d117d259bc0948e389ba7195c69f8c9522fd37463bc915c9a0744a400f8bbc94031144a6c8039140113363b583fb09992ef66818bbd16bd36be7f78bb69b3b337c4764d9b97062e2c3e98b869b27479c2b38ceb96b60fec5d04cdf8cc22ce2500c827050513ee27d877906824ab227dc6df0ef213ec0058cdf123a33ac6ab834105a649cc50090990d0e49fc22683df089607dc2e5801d0e3a00ec6598d529403337c48e84fb10822802681cbbd1ed533ae66f84fb0dbe1de49bd84ad082200b438e8abd0112224c2be929f1db9337e3bc9146998b19842a68c9699832d1c3018b36990f1ad46e04c698072) (ReplayFast.packedGroup 6 0x245c0a18f23112e226406c88011e8e08743f48dcd214d069e7e48c3c82870454025c0d90fd20874ac08b87122e225c44c832f10023d1c5f48129183e373494f85f70fa241ac0d385af0096311c582804b167e2ef45a08aeb203a39ac52c8c731afe27744da940f05920b2c59c85870b12328498181430bba2b5a025cb1b16022e8c5d5804b2125069e0d38877167e096c6978b3484b70b6c1bf83831dae06948b241a79b6e069c16d837f07060ecc11a8b3f04b62c3c57a8b5124162b6212dc2750ca2096a13acb85169e378c5b0425b84b62d9c31f8b6884b72cd46f18b4083e72b3c575924b1669069e5968b3f034e2c1459b82c704e9069e5958b1f1bc62c8208acb87122e225c44c80d917d204a44008f47043a1fa494f906b228e045443b81a70b5e2cfc59a81d995d62c141638b2124962b320d3c11510ee0b1406c87e91002307c94f8be90252245c44c9147165a41ac5c3821d03b2225c099812f1e8e37343ff85cb0ea640743478bd903e60c6c220847710d23704a7e874d0e8e096c0d3816283e7172c1d9831703e6202442188ed158228a459c8c970b0d2f6659982c71635045606c87e910024a7c5f48129122e22648a3906b170e0cbc44b8133025e3d1c60f821d1b9a1ffc75a85cb022a1d4e78f88251d7e36cc01d816111f104562e58bbd165a076480e868f167e2f6418d844108ee11c44348dc129fa1d1c3a6825b02c604540d3c1a7015302a4007431ba0f21d4c7fc87551e6a1dbc18d805e8ea7210ca7e943902c64b4c18d875297b30ecc18b81f31012210c5ec8c97884a50e4969875297b3325c5998bd916fd325e64b93c883e707cc4344eb590023d1c60f821d0fd217dc3e88eb4a28f0b6c1bf83bd0706459418b94fd034a1d4275ac5af166a2cfc697caeb165a34bc75a8b049a5f21cc3668d2f16d13ad63b581b50e0a298c66d8e1c9a5f09d458a8ae7161a34bc583427584ea2bec56486cd1fa509d60da827515ae2b7c5688d2f8d9a1dac4c54c9790da325c8854b87922e451a596d4a9165a22d45c3488b966e151c59d463f9156202c476888b0d810d2e1a5830a81b3036448b88cf11a204d444c88970c7e00b4140886b0d72483c2dd8477215e007c04891790ea5036648b88cf11a204d444b863f005a31c4140886b10c6145435c920f0b764b5423b90af003e02444b594fd10521e7469780d88c7f245c09a802b0c6e18ec2768f550c7e3cdc1d4421d922e1e143fc8eb51132233c4688135050200b427884ed1e1e08747aa4fcb9f96233a75ac7f90f0a245c4358897119e234435c8ef9026a483c0168481050a3c3a41ac2b10546218a39bc8350e6e1c7a502c505047a26a450280330cce3ad24c3c00f0076524c2058986a3971e1c8e552c388221c8a83ac6d7142e062c39c4e118c663842522c34914892efe4698bbf11a13bfe9c9938f1dfd40f6585903d0cae007c58d4083810641d271ec00d0dca4d0a04fc09f2bdd1e363c68e3ca15f233c85788d08e6f1cdc952c27f05852aee36f8abaa4b74a941d283a719f6496a952c90f25494afe04192bea4b73d1492d52bf867e0c2a545ca8b11ad4a9646888d3100a3d1203ec07d001d4a4e402820ea51f11bcaaf525d8cfa497293fc5210d2149d64898896984b309418452678cae024c9b4509f8dc21f9c84f525f8f02551a92ec67f007534f622894d91a7949661a79334a15314740af803a8203040450441e583de1df47ad94bb02ba4e2ca7e879d0dd61d54056809f03ca536400d8f0703ae08ba0f2c1ef0efa1d54a37803b057e05040f2847921522192880c3432a2d428600686eb21413b068808753214258447604b8d887e2f1205dcb990ab202ec5c685f9068e2eac5bf901d24b22e8c5ff8f7d16b949662fc8347016653ec21892371b02289c3c288991202245c1118bb6a48b054c0a8832ca36b46d445e521785aa0e0a908c7c90a361f32905cf9b16c62e04903c5472495480695783050af213c42bd51dd877647728fdcc1b122e18ec94a51f7806e59725eecbdd297518fe7cd94b30c7d46ee52d8cc32375384e3288b3c8e4318ac06a40cb85a60d0495c803502ba07e449e4053a55a0b4c70991f72572032c0298dc325e651542088720a3ef1b7c6df944b0e3d301612a8c04a3c7205c1da88e6a1a31b5486851d1922a4fa28e6c4410812123a8d8c6e9089a165c33b859b1b5e165a8d7d42b29c946860a886be9a131c7c38e81cf1a110a1e04486350af1074e14381d299934304664515d8eee45728c5c8bd176d38868f386031c41461686e87571e0234d28b6c59f0b32111c2e94f0182c23c028aec6df2899455607985f2a26307bc3be8426a25317148f2512796d6180c5c4511ba346167a213c6e7084d2d3656a8af1169a2d7c9258b74a2331b9c7ff510d867e42aa882c5b522d143d65a090a58ec62baa74cc5c3002e3a62848d3b3168141de04385b92339418690a8c952435416e5f687131d8936b60d78001249e0bdc08d8daca0b30cf430c8f47269d405e45788b520271b6c5a443cd924a44b41e685669a030f141e38d010075395600b90d7014e39540aa939899eb1edc67a81ef178631840ae83292017113453c50038ece220a48ccf6d12021e343db86df24e60b6c42089189fdf518c900491990f63b145828a7905ba3db458e88af0f1a0b1438f871d0396)) (q (ReplayFast.packedGroup 6 0x4c414283070751214e429801f009655fa56bcb4311562d22429c04b10a5088647d8d3b0442577a429cff310a62eba402d48f1e8e201494c49438cf223da48bcae316da245c5ad4923959e2c141988aea922f2c6457f924b174123563458c3a916b2aacba3485391622e2a3b7cb371be62b3a2d7cb37159e2c1446a8b3a88d7018466b445fa812003a18ac65112dd09d60f48c92843b2d1c7ee8b37167a5c1423541a78946523205dc6e705563c5c081922e809702ec48b8275009634cc2d28b368097069c48b8275206602ec02587910ef2087459b85a511360c5404541a78176069c59b427581761dbc13a804b0f221de43c98759043a245c2d7929b1bae4a540d38b6316122d945a58b6115de2d9c5af864d246e06d436584311d72289c4048a5b08be42bc0158c4f09da219c16182a1206e1f2c82545af963a02ec59b82751676012c3bc8b41043a012c3bc876f116a2b5c2d78b39122e1d644298f1f00be248c31f8c3d0c9637ac5058b3f0d962c141638a08924710c40a183c71012207c62195810c963ae202fcd0f1e5a017a429c21d0ede2b5c2d78b3916924c745138b3f0d96418c58245af922e529a234d0fb159107fe5cd894316a902ee05d804b122e3c7c42980bb122e3c7c2d781ff15ae3c8c2ac876f04ea012c3c887790f261d6410e864b24ba172c6998469012116be0ff8ad701763c8c2ac876f00961e443bc87930eb2087448b929b1bae2b740488379077e192c47c88091f6107fe05d89170b5e2b5c05d8f230ab21dbc13a804b0ef21e4c10e89171246396c56e8b250fd22cb40ff4b2584ea245c4688f43215d07fe0ff8b3895bb09d40258779043a245c3649581206a1fa440f90b50f8d07fe78f8759168210c456e880911ee192c72781ff16220b1c5944add8eb24b5c325885390a6480a491c0bb0ab2248a56bc04b0f222cd2491c9171aee52741a68c6b1e4609d4025879305a63c7c46682c3215e13b4433882b0c7e3cbc23245af86f20d1c16d83bf064e057ca6040bb80961e4459a8275167615642d7804b0ef21e4c10e80bb12460d04169936321ca4b1c9234923817616bc2ac804b0f22245c69994310b9502ee0258779122e16bc7328ad70ede09d43ac8e5b203a02ec56e85f912462ce256ecb9116e61b2c2188bff035617dc9488b9295af087459f4a21985256ea2d7c21d0b5e2cfa4a1cb1315f2492c56e45af80961e4c575876f0ab2245c2d790330d3916be3b7827500961de43c9821d122e250c2d78b4892872e0c5b88af3170a2c341fd924b036a2b5c4c98e5b14b2407496745af80961de43b782750f221e4c10e89170b5e4a6c94a901d0bee2cfc1fd85631432287c6bf8c1d0e9a248c5bb8e691615248e5ff8b408b5f012c3bc876f04ea1e4c3ac821d122e2ce43308b3f03fe2d02234cf71167e07fe6f58a2b185227e45138a5b08620fec36585af1a8a11a463781ff0d691dbe13a876f111521165c2854716cd1dbe3b785a5122e087402587790f224194699808b034e226c18ac38b062a376443e8f4325911dbe13a80d88ea756045968a168e9b2bb45788deb15f11ace13d82811ed51aa63598a2a8b5f1b2c2188bff1c9e17dc81a8b2c84eb012c3bc8917128603520eccdd90c663eb48ce41a7922e47ec6ec40d9a11e2ce2048cb4d1615012e10e891701b21fa40259295293a52cc44c8897065e069c04885af0b8e076446d95f7167e382c5828aeb16722c741638f6e83b352cc48b804b293a226406c88970122171c84a85af034e0cbc94a88010fd208740ec801f1e3e2cb416187532b021d345678b3d160a2bac59b8b1d16760b1c0da8e9e83b357dc58d8ba317622ccc36682748123069c48b8897113252cc025949d252a02441a3821d122e076468185cb1b6e096e687805f1e3e3cb20ecc21d0b563c8c5104091834e245c44c832f112e52cc06c8be90096234c0938387293a4a543ff87e9043a2cd459f906b012216ac12d8bbd03b21aa235acae9058e2b9a354c69d15922bbc57891b915cd1a765678b0524962cda12dc917034e03645f4804b11a6049c3ff87e92336035492686a90ce2321c2f986e90989024659f8b3511b6172c575825b167602442f985ef0a32131434286e924a1096e5678b05240e2cda0d3c917112e2264a5980d90096234c1c3949d252a1fa410e89430b4a0cbc5758b05167e2ce40da8b3b16862c742a686cd064226dc776411595f62bb4adc8af0819b53f46d3803a80bf30d492e8c42809703644008917022a211402588f9054a348c161404b922e348c025821d01b21fa44008c1f034e3d1c5de8115108a2fa409981290bee245c83791e905260b0c15282a305421ad43aa92710d9221ec374876f084a2cb402f80cd01261a74080825a863744ec588425b96162d7c56a910b1fa5069ea59811501b220041618039006a0a940258c8f0f3a1ad208ac91711320d1408a414391f2058447b4115970e245c44c821d01b21fa44008dcd022a050c79181a704b6520c18d863f80761a444168c44863720047a388db0fd256041978be90252307c6e6929f0bee1f446a083c7165a310c47c864b1012210c5a0874d063618fc590474d962209d4594463f965a0c6c5818ae9164e2c945668e6b14be2a3218dc0191a062ce413a8b1515ce2c343af90711d72296421289231fc909d61638f9484b7) (q (ReplayFast.packedGroup 6 0x4db45fc80dca2cb19ec9c3515789e24b2214ec739053a1cd28a3c33f1b2d14fe014853f09e226f289dc5a5068e0d04045512f82b64e5288cc06701b9045e32685fd153a2a6c5528cf11afe29344608273142a15342c481170d42285c2ee813d0092251c1ae9532924f1f6c4b79223124e3892889d42b251944362a093e69f5318247d44bcd8a9a2f326b0d5f92cad088648882210a263582885c9151e56497447b50fd870e46f287dc54707f64892872ce31015a0c8c3748756a1431df4850506990f641a286ec1f72b5e3c5a7d3c9031f4d42d6a7e8d350ea942be0f7946f01ea1dec7ad94bb02ba00eca7e82a5028205ec23c886489d3344427450a790c6145441e4cc98ef224449db8825283a33e443083c70a2600ea052c343214d02862cd8597014a028466450a7814e2f7480594baa14307bc3aa50958cd64c62849c9db16e9423e04385bf20ca21e448e908aa0f3497447e50718ef614dc4304cbb9976339a82bd05702ae002282bd72f02ae0412826c6ab0aea11bcb08504b85824f9a819c4f10839407e6ac881523b539f648d8e7c9fe74e2c1924fef910633cc9894fdd8b5a2f127ecc8151959352637e911299eb38ec2b1913f20ad2f9e0a488e8950735245414781868a33d2228c78124e62f9c8a882dd05a6006c22843d78dce0f5a7e9c34105a60c9463e815d28053f3e0ae80b09f933f84b6b4fc58b6e47927d8c5bf26792f9e07a8be69f5b02540328f958ace4df40604d958b8a36524fad3ff13e93e262d58c7a9f0f16dc63dc78518f50e2e056838a9eeb25bc5608a2914d2163490f873c9ee3371c66b92ad1edf1b8cb6b4e898bfa3a2274fc9111a453a263268e89246d08568718215252127d6218854d13ea289c2c58c8d012e07f2599c79111312cb6932890a921f16fc44e4639835e39a44ac425b921e096a31bc6390c6e1ace74f8b2c8c732cc4281801f155518de31c8b33121e18da31cc91b0fd2487480f4637803e1fa440f90350c723d1431b86b31ead3cf60f780f506593cbea63830e9e5b4d9c6ed81eb23453c962008f890a5530e63b3900318723f926f4c61700da37a2627c887153a33c430a8c4f09ba3b82791d1f9267e265a75cc64b0b2a59e44724eb58cba48143504ea18cba4bc2111ccc30446479a74fc01f2bed39561a185b11ca939a6437887310ee0dc2732d25d11f5395e37486eb1b8538062d1941281df02a407796569be716e42bc915f00cd378632585969bb716b486b4d0f916e343a6ebd59724a506ae36981aa9bab0b94a174a579046295a5f9ca7917e521fe43f80c4930f531c7ba42a7915e478a092c2a7024920be07d90fc8e230b4c95f4693903a4462346c2db23b9190e169910c821320bc72b40f5aa4a29e2007c0f5001d03be077800e81f703ec00740ad815a003a03bc077001d015e02b800e80b7016c007405580aa003a01ec03d001d002e0058108820b002c082400980120412058c00901611126224868d0d1634d4321444988921c44321c64328aa3b12224c0791f8a0b4c01b80390892110cadf94ff130e3cf40e681f8889300e401b80791f8a0b4c34980ad25e6003c0e6844903f253442f34af395e6180c5774db799822cea349c079006e3f1416983270b32167ca7783bf0a224ae466b93fd29d20b4c0e68309003e174c92d95e91c022454361407985a644340539367078e0f14a8e8f1b29de1a4c0fc8079001d167622185b10b3936ce0e0822904561e3c00d4da7810a18d420b857e978f005c5e34d8f982a35c26c4cb4716725b2c7bf4d73a71e0f1c7ec4837922623ec47c883724b9353655588bc94f7353453d4d2faaaa2d9a687d72d1f0e2cda64bcddb17310f5e8ab83d69927190c280800e8a07140c7ee8b30991f13042088fee98d7228c47485f71b1d31862a28d14989f1514750888685cf180c43b8de923ce0b9c7e74c4788165402418c03b1062361a040c1331e8e18a404082791e49156e439886f117a156c3814c358ed24f7a5ecc87b0652068495c40c39536030c65c8fe2822f045c08f86a0903321d42188547144e299caea8c8d0b1635cc39c866300920a74777479d810e3f9a2d9c5dd0bb6043c1e78bee88ff2afc4744421814e0d1c16d8bc5084211fc8c04031805e00c440c4421864e037c06e825f010a05e2050c0a10f390b7e1a385b321ae2f142278bd902c20b7c43d842097b3190c5ec42df8b662f1422790d702c2108463082dd05be46125ecd0dd0b2a3d625dec1611ced2ee62fc83fb0ed637825c5d4630aea15e4aa1841317712e1e043908a96e316ec6c44b4d972244bc5cc4b2f8b4a33a2542c96f1c4a192c21294ae8ccb49645a685bb003616943c08b8a89df53f43aa44518f020d14332434f8a6e125a02cc0d500b20d3c5428059069e03543c0801f09de2dc42288b2f1a860f2443d8f5a88a31e0401c81ed28161d54374925f08a12dc602c80d5003e13bc41494fd165f0d3c3c0801f03de028c8808bdd1e822cba02cc0d500b22dc4541c781068a2a0c9da801b0ccb19945c38dd496e3016406a878116e2006c5c5c34503de19946ea90a1170f09fc0eb4b7181aa007c0258b7112024134b824b718096016406a801f09de2dc42e091e496e32cfc5a38e41155a2d0c3668b3716c32ce42a28320969f007c5a4405980b203525a6c345239d2c962268f3495bb) (ReplayFast.packedGroup 6 0x1b7c2bc80d5123a301a067c21d019e095c7c38b3e84af033c10e891d0b6e34a48158aeb152e0cc483d40cf967a272467888a9071a22dc16389051f564d5446087d109be17dc06786f304ae06a41388f0f213e253c4c8800703f606ec49b81831f46550a12bc0cf19e222a41c68905118217dc10e8d29058e3bb417e806104ae1e141978cef14a60b942be8579082216fc4918b39166a29e448c86571682295e2188f7484af033c10e8b4329be104442240cf967e33c4482838d06a632c459d8cf1120a4d54bb888a9071a23042fb87d1043a34a4163835317ea379417e80610afa3c142bc80cf0b7610748598a572d7200a401592532852023c290931b04ae4b6a6f2ccf1120a4d543e888a9071a23042fb8bf512d21e6c26f8fab06a632c44e482c7035e253c49889a912fe5c4c8a5803d01da00bc1db823f144930de01780ec908b1b84861421d908a236c67888b705ca0d4c61b821c8b8317042d585c5166a2ce48d58ace986f2cdc06a8d29071a0b1c48e906f22520cbc6f28ace908b33c4454838d116e21144458db716762cdc461914f186e1b7c59f4d2f871a0b1c17c8c7905ca2a5c754972a908b2cec4228b370a8e418c3648c378a8e180c59f8cf1071a22a446187d119861e1461b871c908b33c4454838d116e4b4c5b38b851a5e2114461914f8fa61f743ef89c91a5222a41c682c720c6256436786fb01ca5c4c8a793eca5a722a416386cb1116285a7c5c32f1f152a0e3738a82a5a324747b6490b80c20bf40d4890b0e4a1b84a0352cf921232c2228c6e708a1061e37d8186a58f182453f51ff85a64d9c8ff90aaa57f102499e857aa53307341c39720852b31c4184830f065e018414a8886a51b007cba652838ee2005293ac2ed217d49c63be8014a4bf3bd4b2b5259998633c4989886f28d1494e04786910bd94946671934aa49b1b44871c2cd13693086610948921c5308661088cea2ab04d409891550982595a37ad76b0dea0c9a570c61f01fe2b82923c0670af5477600686ef23b9249e3ec8926a4730a14098802ca16f57e42f990b71861091e41187c9048e556a5e7c7dd179e489a281d4271f36140a917c53b082a1262912d261007249a290fc6e120ba1fbc932871d24d21054205803924c2477290ec2db0af6126488f853718be1a34a85520b884a12520e2c1c50059481e2bc8575010a1fd460c51fb80965c128f4c0870c35478e3739670a3bb1f243e6851b0985476ea86837c97ab025c04a8bd4a39f109454c4a0f807200d43488a0ea37b27c4196519d9a0253ca54cca9922fd243e1a3890ea2ef5b5c18551578b4a3c148ab857a970f35fc90d48798dd21bacb6b47a194b6330c3d08706869b0d342df8879170d2f3e5e78ee09d930b6c7ed8ed72296590cafc868d0be6408c01d95e31d9141fe3b9907e8333066443e4a83903a1f223c0c781150530c6618898d0bde17cc28c803a986303fc6185173872645cc4f04e378ec62a3c71b4f1da23e317a30dc30d039e186c2bd830b0822531a186c30d1e3a0c42809c64d0cae404a83ec54d0f5d401603a800126a13ca632f866312ad308e3c88d5693cf10c459a486ba38a4f5c432470f85a63ca235cd67f2bf514567628f1d061a0cbc4f3929f070e17dc5a386e10dbe2d0c5a088a518462d1428a856d0e4a1d6453f8889120259fc55185b52856168435c8c29166a0a0459c8867101239e228acb45168e1b845a188a50dbe2d04372929f070e17dc2bd861b082e1c3c1408b350ec229fc48092832cfe218c4358515105a1aac01d88fb02b20574b2b4c239e3a308a4f3c6e313cd3c7643d89e7298d39ce7398ce39e8e0e946714e739ce633ec04483a70afa1c6c2088f2e9ce73c747398f6f0e460c1c46b4f6f8dca3dba78ec57d1ce7106404c4ce38c7a3d1c67d81cf19c60c3c43d92c3298d338e7a381cf0c7a33ec2b98e729517201416a8ce31e8e18a446381cf15160c3c739c7231ce63dba671c7f9269d0bfe67182fe9877193483e9212970717f49b94a938056200c9bf4913a4ba48e2424c90120dd20de304894a90432a4c41b891324ea2e0c47d82b310562124410803a97072a4c416925c95e70accae64a93922627d647b8f1d24b925c649185ae906f20dc1e283c7007649744898c3a8f1b1e345824837a00a20da48bd3cd20f120de41b8b43122e46745a04917809616dc2e2801f237a1c9c8dc86d30d3216ac2db85c50b8220dc429897103f6012c58e88db1a06007c8bb87590f0a27d448b893d05a634145499362922f245c5868b09160e2c44bb88603276127d636981fb05ca0b1c0118917142e296470a8b8315b627d45a9497180962c748dc85c511b616ac2db8d031226007c8de8e9f00962bfc5778ac915e6473c0118970a39f2b9c44c9363127a0b4c6828785152546f619783410b5d46e62d58b38a00b244c8028e64a33b244c8cdd4991cc9424e3738ed6a11f1ba40565065ab022e6c82f8b531746424c5c749f5802227d2625ca5b19e21c0c45e83ed189527d653389f4884316fc1a39065266a22747be890112222474ac087590f2600748478b3523362d045a18b3d1692202c00389db163a108459c519b8b7e0d1c44e875920ca240488a8b0f16264f6458d89db08422c2a8c2c54d0cc6025c2c451818c06088a8bcc349170d037600b89cd0a82170c7e3849907be))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc50b804f076e087401780011121013e67888a9071a230402289c9144a35a40c185d9005f0114678935504e222a41c688c109be253c4d4894b131e24c44bf89c9058e06ec7069713009e03b4017814504ad0cee48591ac84cb09c44e48cf11152383437d9713142e26a42a8854f125d03167d088a9058e0114678838d11824d5426f8187142e09c434c8d2905f2157410e89aa80430114678890326aa09c4454838d1182137c4e48d29058e008443f83331ad20be47d0927b018a1574132421d808a33c49aa827111520e3446084df043a20da17ed72f0b3d011606c80cf25020112134c0d701b6170c00e42658bb226aa022cd29058e0e3417e8eed139233c445493551182137c08e82650de60114134893124f625fc4b38075066a285c3d2836306d2051402084e301d903166789355019e272445482c7142e03143d28a2484d334a4163838d05fa33c445488c1023a4d5477680d9019e27241348ee306d20514020867f0c063a9c076897d138a1abc19d8bb48d5f34a4163838d05fa33c445488c1023a27249aa826906d2010477181450cfe180c076897b1d4e1f6c02287d11dda03641729021159e156445488b70d5e2d246db8b432c7244c469b8b391b062d02357c60d0ab20ecc2fb88a9116e2e646038b9317ea44c469b8a792dea51646c196fe8cff34a4163838d05fa22a44e48cf126aa09a41b480e3008a09943e880611dda0b9403a8335142e40843648b370f121c7c38e81c1082229e4b2b8bf9159d0cee062833a80eb033c5a2404584ca34a4163838d05fa33c445488c1023a4d5477680cf13920d4c2ae80450cfe09843ed82691dc60da40a285d901da25f44b28075066a2eb45b58b890dc2323c861467f808a157408e84df1262259c33f42e3815a595a132cd29058e0e3417e8cf11152230408e8eed019e09942ae804505c619fe03a833516890b8e67888a9071a23049aa84df01b22724163896112ce25e4498896904d23b8c5d18369076e176407642659a520b1c1c682fd19e222a4460811d26aa137c77680cf142e099419a8063173e43acaa5426591520b1c50b8cf126aa5dc43cd8d29071a0bf4460811d09be3bb406c80cf13920b941328b9f174649ec1348ee3204244c41b48b9b00821b5c36a892d125e25fc4b389a905c6138e8f5807484cb33c4454838d118204749aa84df13920b1c4b489591262253c4bf896713524014b89860319e222a4989838d11824d544e482c70aba01a450b80ed028a0992171c3b5076e06341714265944a35a461b818c843b33c4454838d118218249aa84df13920b1c271821c84af0994512421d830e285a06cc1b9003e33c4454838d043a1f4446185f704ae19fc06c8915128616844218c668cff33c41c688a9043a1f44461801f116e36da12bc8a9058e087450b825716821b4c3658b430fce2cfa12bc8a9058e087412b8a170d9206e4694867f0cfa497435781b9122a33e2357d28b177a1dc45758021167d19fe0dc8353058e0874678838d11521f44461875323a9095e1a982c7019e06e4678838d11521f444618753122a007c893894304ae23f4357867f11ed23f65d38991175a285c3f386cb173d1abe0dc89150d5e19f469d46af83722454067803b25162bf46068c871cee1d3c47e86af209930360678d290ee22e7c8698a96928724544a147538bee245400f881f104a20ac416884324ba00ec36181711aa61d4a10ecc0d1056209410e81b9003e0b1c6588af3168231e48f68ce501b132c60dc8dfd28ae32c26fecc0d104a087416391ed168132c600f80d8932326445c44c799682222c8f64c0d837224544fa421d83720e341638b43122a207c4a188a91392007c59d8b390a9a285c364821d0f912e063708c0c93232dec71c8ba689c717644ad8183279506e600f80cf19e222a41c688b703722e245c08909126e23020dcc0cf116e5a1c0dc421d846a39d41b141b999e20e341a98cb11679033e45480cf19e2264410e838d11865dc43e88dfd120220844e4881f1dfe3792067c2c7071a34a40678dfd120217dc75484e3116e26444108c79058e0e3469480cf1bfa24042fb8ea91c5606e47f888251d1d3aa62d28f051f16226a747cc79058e2cec5a08e398a9a47b2271c8b71322208463c8e2b037237f4480821d058e0d4c62288f902c21a4401c85131d3e2cec141854d0ef21d4a0dcc5f71bfa24044c88821019e08744e484e3294a362c40f8fb511f20ecc0b08a25046a4a2495086910a321f3c37686ef0371138e2fb8991019e08744e484e29bfb2644067821d139233c4454838d26aa23043e897710bee138a0c3c27129f2061a6f2cde511ed138e4108911294a362c40f88f90766058451282350f964b6c28c92a10c7d033e0678b4918f208744e48cf111520e3445b8821180e230c74787d12ee224046c5881f11f20ecc0b08a25046a1f243e586ed0a3200ec26184e32a05379647c83b302c2289434882350a321f2a10ec21d18f3007c4c8c0cf1691225e8608bbc8cab153459c421d819e2d24410878512223a7c44c906b065e087459e42578d92285a10ecd2918f206a484f82c7043a33c4454838d116e0b941a98aeb126e2d0c2d78acf11861f642d28dfd0caa2ce471c9166843b34a467888a9071a22dc1638785112e2274480832f26aa230463c82f90fa217dc0d480610e3e) (ReplayFast.packedGroup 6 0x1c7216bc2d7260145f63fd917c965b1f9c59651dd90f64772244c4890afd2fc6093905680d301a45f8420f8fda083a8eec6e32bf258fa6c6c9531c7133565a88d8d1721310631d8f470c52306ca0c8c4092c3105c4b08cc6849718ec7a3862904964772201c333036a33542014dd992023764b4351798f2a14f424c511986862fe419450db8eb63202041c0170692020c8bc496d92da255a222d0db11090d3e222834e829f053c0ab80de8a63005c1a18531005a4e1420493f503ce2fe488c4531882614c424c4155a02a27c4348815501bd03763ca80dc92871dec412894305052ed61988bb4a3570d0448e8dd1235636549b14d5d920a3572897c5bb05b63f6c0c38bf32296110c69080ad0d2a00d41de912ea4e316949508abd0c89430637286df218140de521932e88db0efc81b846d02be44ba929c039006a1a4290fd2912ebe207c3f48c0f1aee31c41cf91f589ce508447c50a382660e9c1854e11ab9656126d7c6df21461c7a69ccd391da2327c3bd88271b5d37ee6fd8e10a3ab10c40d541a7847208dc0d351bf922234b28d6c02513d146ae2db949e99cb0b74672452d8a5a3412622ca79015a4ae2065d6d70196500a611c5bb1845125620b849509321444976941285b3244462282d90a260a0a826d04d095144ee8d58411227546ae89d90ef0715459e53c832ca2ab18ec7a388cb25cd259e3c7863d12cd453e3c78d0b0fde259e67d8966a2530224879cbe911ad43063718bf917b108c60158230a13f07348df5079837e59b2836c2d3228d41aeb6b8578a0a7113c2774cdd8dd233727d9c63b0ffe104c7d9504d93fe2f4a186c087069207341864c699eaa483c63485429f1710647c544fb966a2c14575876509f62d02822c02701ee09fc632461b810e0cfc2d3861aa07b10942f34f71867a3dc2802c4250b2d157619e855c9fe324a47944e5d81123dbc72e802c9fd32b743914a938f122a4a7e7cd9f29fa3efe9e6803a9f771e1c8b74fa38b7a15fa7d0c6ef0f993e3e37186e526d93cbe16d8f2f007527160e6833d138a4ac27c5c7fb0e493dee28988649ea34abc4c64f33823e26aa76cd47911051efead18a89295d023e79987bf1db21304376808f28c60934b4c828921e53cce3df800d01fe00d416d8f2f877a2602782cde71d4d3aa6a3c92dc9d4f5dc445e4ae181fe00d4516837f130245541d847bf81fe3a9c2f7862915c230548fa801f1e0a247c754824d12160a0494f85f510fa1b9c3df801510c53c1607f8ea70bde18a48fa801f182a28b4754824d12160e1c5709705076617dc5a48f51168e228c4608aad19723b8e69d88e89d4f3aa460a816102be4124753808e9d53305401b906d02c2412404784c5005203fc1c2882f033a3eec07f95430afa057c0b08ea9060a0caa754c0ff2a8615d42be815f02c24d94069832a9d4f03fc1bf8a2d09723dec8aa802c9d1f55e46c7882e9cf710446c795429cef1b8c37296889ceb09547f44bf784f22fdc53c828523b65a2425f96c09c731f6c3ec894697132e545bd95770c9a007c5c44e0d8bc6177c4ad85ff129537f677a8598986f24145258c369b830c1c18282329ae73e3c5b3427187f631bc38182712df92c365858b0d263a2c1a69dcb3d20262ce2684c7851aa63422687cd0f117933961948fcf064914fe29f85749963207c9c78d7320f132aea158eda8a7f14fc20e4c8f98fa24f472d8fce990f31f449e83c7016128c61cf8a31177d223e5a08b3f15d6223c5a1448f8f2a123a63cc6e90dd602aa633d4bf00592aae55588c0986f3f8c76790528187241c45180c2981b02245f44bbd9a0203d419240a18f06111c2d880a0976b01bc86a4b9f91f223dcaec8f1a944b3c7c78d49c58ff63efa4c8c6e31d89263e2d1846692fb104453c497baaf20e2a4bcc1cd17da1c924b3d16f03963d1a269c8a7120a17f47bf88c10bb6177413984d3022249ea4b0c6e50dc6491a4a1c77b1b820a9467c40bba3ee0f2415980ba925f5c0cb2b492d85a607bca79833d29e24e2c72b830a922740f458740f184aa093407d80f1096e00b2485c03723b523f66788a150bb6126c7bf87d1021118fe47d88f7078620ac31f48918c2a411241bc79319dd1fbe2d1841715791e96671857d083210446388f2e8ea724548858f2b1056244a3a1cf6f0af91cc60108ce08df7003c01646d5953a4eca357c33d0f1e3dc233fc7671111176645588e88abb1e247b8450b8f1e371a271c08726b20724a6b443786ca29e220fc5bf21b239ec0aa933280a70d040298d5686cb10242ba43638ed2222219dc3331206100a132c7e71505095e82e825725261fbc38e9265243e1394b0d8f470131095e799841e843b09ec7a2420f8dc2083a0ddd14903ba35142858436830f1b9c88140ed849a0e0a06cc02d28563472062c3e510820f7c3a1407592023db2027cd530ffa5c92022ccab1c9100be1f6857e804303645a480d9019e33c44549281004207ec0229313005d008603a8cf111520e3406780d92502230469482e5286a408400380210189011603a8cf111520e3406780d9250223042fb93550fa201144e48d29058e0d4c0fd802f0c26044c7d0860906ca4f2c197833516760ecc0c18acf166e2cf493885b90e622ce4132833b167d00be67880cf01b24a049aa88a9071a230426f804504e227241638931030e)) (q (ReplayFast.packedGroup 6 0x240445b85590a061de4450832f152e2c747cd80979676222c6db898b0ad20bb4461407580b23e240ff805910422d24058890108da22dc2ac8503166a2d0c59c8c7b0f0a15142e28899159e0cbc2d786df1ba22c14037807515d63b0400881db217607d41f68c631a0e3e547d683cb07be286450f8a23012e426465c8d7f13ba24e44bb880923a636f43b983531f362cec6db86611b3a176c1ac8d7b093e043414881b104091dce02c8821169202c445b890108da2cd40ff8b43167231ec2e28acf0b5e3744582878500ea1b7c76090bb07da341c5118cdb163a5d14163897280eb01d405845af8a8a156406a8b41167636dc21891d50cc236043b2806f0f1a2baa228cb1500de2b7a0ffc46d00b216bc0ff8821169211442ac907f1676180c59a8b391682537c330843107da2a622d7c1ff1f120162228c55908da07fc83f80590162240445b930d193a0cbc2e284510b5e1a7616d8d7088a3374402c41ff88a207fc198c05908da22dc2ac8b35167e2bac6e883fb0ed603545a0888b1b6e1b2c77581a9235507fe02c8821169202c4480846d0d3a07fc0598b35167e2d049dc90fe83ff2c1402c8821169211b422888b70d3a156406a8b3b0a8e07fc34c877316a62b6c57b806f00220cc46c989d11432288c58e8d7f12ee4c7406080911b8a024c353859b0b3228d4962867728fe476401d4773966a2b3c2ac80d51676151c9258aea8d3b1a7442480b082072574081469d88a211b42ac8b05166a2cfc5758779084e06d43b581db068e1a745678877133d114602c8451068a01644108b49016224042368793166a2cfc5a088a1277246e23b7c9011e6d07ce37586e926da2952058c1f300b2247469680b08d4f166c2cc867725dd16ae12993f8816302c402c81f3123a365479b8dd10ab21a9c2d591ab05a60d049698c7d191e38b2353c1f3293e0162058c1f300b2247405885ab1a6502c601a803900b207cc48e8d951e6e156416983412a7602c471644738f924f5c433426d82e6028c06f41f38d4e2cfc582826d00b2247469187731676151c23681f284db016448e8d230ee61a9c236855901aa3e6c8f2877920de2c742d5832f0ede5dc4239826d156629744dd879716222b9c58387a787f61dac7f247978ab234bc59f4773a3ae01623b7c6e7103a109c4b583ad14d64ef462d46a78f0a016465e805922a24b443538923160a2cec3018547116e156402c88210a062d243b78acf167219846fa930114311dbe2ac88b706a616ba353c46d0ab2016406a8f9b0ee61b7c58e85c72e8a45443b78ec121760fb45758b05058e2b3c3538b388edf01642ac80d50ee632f22e3d02b00b111b641f805884bb097458e42df93ba0d6212ec91104433cac46a8f0280b308841a3846d28920162110c46d00b20884478855900b211b4110825d05be007c2e394cd1209171e41c883b2a2a00eca7b92292016167a12ec25d1e361dbc9f788390b8d1dbe1a082d305be341449e84491aa1171e9f7844f889e43942cf422188da016459e860d0ab2171c110801f1676229c45e87d11991088600f88b7120220943bc82931dce51242e58797065e250c11085ae8b8f156402c846d003e2cec2a38b3d0c1a2acc50e876f05262c12236c05912221e9c1a0832f00b2171c2ac801f116e11b23d3c7a70b8e156448c8b330b95171e48c85c712e22cd2546ccf113922a324b8cc0300b225c459f4c038f4e34ec02c801f1676229c2a38b3d0c1a1bcc78a8a19143a271c4ee8ab30bba0f6c58e8a8d06ba4a9c5a04a8d87b62c74488801f1676229c46187d12ee2207c6f28b051d3e10ba4b8c34712223292168c0e505a1246602c83db00b22444699801f0ab222dc74f902712e11e9e02c89110f4d24162ac88b712e11e9e78480588f030b1c1ed8b1c88db16bc1edc91108da0de216fc2df0f01088e16d88e51ae24fc202ccb3d169224142ac8223167603547cd8293163a39bc48c805884472cf45a48905116e1564281860d0baa151c328822306a62a3465c89dd11d223947f18fa50bb6177428380e906c22f4c4da87a707b64f0436b8924951b2cf45a48905116e1564281860d14322ab446088b5070e0b4c5464223967a2d243288547120a22dc2ac85030c1a2c7498082db14322ab4460838704462c14546c3411805088e59e860d16922ab49b08905116e156428188c104e6291c50c86510a8e2a343b78fab068e3df459a931104461a8455f920520a94c0665c89dd11d24c0447253038ca232e44ee88e91fc64d6c2ee81451af54c067f185db0bba05142838d7aa0ff035436f8f9b20fd4bc60379180a0ff1f9c596961b20fd4bb61c89088825704ac0be4f6d80962d1a234c46915d92fbe53789b50f561eb416684a5093e08dc5f7497392e63db457552e781f60dfa972cabf142a2b0450e86050aca043c2ee4a6d94da43aa73ac1e71ce94b7e5b68c071e29016606a913100b14b667da824d2bf21f2c346968ea5af3f4c4c34d6185b616943c88d571a9e0064897921d1fb63b248a58573015a3582933c08b1fb60e2a672c3450b0233949fa822f03ae31f449e83b324cd3dde8cf894689ff13fc7bb5273801e595a062c6df24e6350c5e180c514f14b5666b92b88c7f2084236863ea5a706540fc42d990422094a0e925305b14ac64888cf8a53f151c6f152898dc65dfa1f0c6e307c2) (ReplayFast.packedGroup 6 0x41aa4b8c60d17962aaa4b0c6cb203e3c8a041c5bd0106381a198c5bd0f2a0cc24aeca1d13be0ba471d493f8f1e07342698dc692474dec7aa491982360e5a482cbf106f9237e93b8c428c030efc16d882b24fe27c40ad86008daf1b5c49448cd9756007c5c248a19206221c54d88a31a2a313c4cb488f8dbe223c07a887c9137447c91c8382818f192c80e9463018d223e3ba86df082e392c16982dd21791a1ea7e868690d70c8c9c54849903a219241fc15f234120ee2ba857908265bb2410caa5149a098c8708d7a8f4f305485b47979a36098c61b478d8ec239e23c0c8b1142e0b3c5f74773aa9a36320d1c87d11fe1f241bb87c90f8e293c0d192c50822016c2cf476b8d96351414e892a8a7f181c29f449d9146292c5598ac109391d961698c268e4316f44b0463f883249421e1d3ef078351f461e436d87860f0401d882b0fd230f428c87cb06da234213ed75f003e5a1c480921f04f9180666c93070659171e75f882519f2428428e93ee84fb0e7c16a8bbf146259bc094819704f91716a4e801f1e320e7c16a8c0f177e2334518966f069227622e0c901294d16be45f88c32502007c8934569865e371c17a453f914e28cc5598eac89c316a427045038dbe099440e886a89c3111c3bd8e2f236202b42cd44d39f1e54da0e8c6e510f6290c0e88e77046111b63c384170b6a150420f84990396006220fc5b5285645a2198c531090600ea148c49f0c02176a131caa5149a2a6c65c8eb484bb0fec61c40d581aa10842df83471da508369ad88111749082678e8579041215ea102c1cb22dd059e0318b41019e059c1028b38841313c432281291865081602c8b37294a2d2445b8b712e0a16ec59e82e51a9e0d1ca588aeb1cde2c746b08b43040a08245568cf1197202f44b7875f0c962cfcabc8d2084130b6ca528b49114616ec3c882e5116e3a9c9b084170fa215ec55e93852af245bc88f8f2f2b6e2632102c5f7126e29448c4857883ff18443ec936082cf016459b88b700c6033ca528b71065e2d045a488a32e0a1e442dd845b167a160480981671a9e0d1ca588aeb159e125459f86cb0ebe06d40ff8ac1157e2b1452e89bb14d233c45268a0300d6503c7598d5d142107fe58e9013168235647f188e912de35ec5a180b1167624dc2a68ea12606291a0b3c8b72e0a0b946a78e6e819f2d0402c8b3700c60b9445b8b3503fe16fc2d2801b1a762ce4218820516925c1445181671676082458e8e6f019e1e4c5138abf0b1a23a4711918701260d141d98809028214041938a7909821382104c20500c62cf40b38b3b169222dcb828b351682016459b81ff0b4a2ce42188d3b041237ac43980b105b62d0c4058f7513b60d143b28aea84132d045148ac112de02c45a14167840a2d244518063116e5c1402c8b3703fe169459c8d3b0b7e2b3c59a8b41167a153491b8e8917fa360c5138a2902ce033c5608fe31af5081602c8b3703fe169459c8063166a2d0459e801f12222cec91b8a27037218fc58e41ff966a2d040318b3d1a9e2bac0ff801f12224d7c59d889b167e229c19781b5040a223c52c8a631afe336c91b8a9704ba2ce2102c91126be2cfc6c5864b1dfe2d04365801f16762ce42a684310f02393a0ffcd4f003a2bac59a8b4100c62cf445b8b492e0a228c0ff8b3b126e1944102879b04122ce42a692371d122ff45138a2b145204fc6788a151852292c5c188c109a6503c94342099a9e018c45b97051692001c58e8b35003a07fc59d8b3d126e081402c8b3705ca44f416d841f24cd08160318b3d0ca22d044518aeb0eca016459b8b432a1e0c54369880b03be2afc56289f713b63a0c6788a4d16720e547bf841f1c722b3c750895283ff353c03188b72e0a2d045a48007163a2cd45758765003a016459b8b3d05ca3b5c36480b11686202c4ed8b39017a107c52d808b1c2a0f8c4bd8b3e817b299c55f8a8481630b6c047913d28fe3b247ed872125b2518a031c82116922d0403a85b711463e1c48e8d23107e2cfc83d8aeb166a15840da801100c602c45a1888f1016296465c8c7311da4f0c712864b200a2ce2058c5b7123a226c19781b50d96396c41f8f8710422d2445182e5137e02c459d8b1d019e0b1c54b899b14ce26dc1048fd9281e271c4da81dd206235a2031c5b7123a226c1978d2315d63e1c59f81b5107e20845a482e5017a018c46f880b127e2d0c0589744817b2474691883f166a2bac2db907b0022226c1978f87167e06d4365882116920b94bb887df01622c7406783b5076e266c533820d1fb231fa031c91d1a4620fc59a8aeb0b6e41ec008889b065e3e1c59f81b50d9620845a488a305ca39ac52c8a6114c631cc53789751342336c9e18fd922921cd4a07820d152e01ac59c8425085635ec58e93c7029204fc0588b3b017a2d0c0318c550d82248424f8263128d02c616d8fdb0162247472d85b71dae14fc318863528564b247da824d0af6447c1c28383077a0a04a3f8f6a836332547cf40b18c3e401c35b8ec92ecd025e2db861f200e39ec8af95792bf101d659b8059916e156402c88210a0611b40ff80752ee22cd459f8b430d9a0fec2e38aeb06621e9c3b58b0514c230746688ab50162035404b40b180b2208405880750b8e0cc45828b3f03fe2d0c2368b352ee22bac3d38a6119a2170460e8ab514c6336c3b583fb0d9a))) (q (q (ReplayFast.packedGroup 6 0x72c2488b5287b703541d98c33295a0d14045879319de2264480889d0b6e007c5a482db011e3144487801b071652ecaff8a5910fa38fc0d0804b168e34ec27c86c90baa156481180f92bf20dbc3718c032ee25c840d483db085e2dd4248cb9b14ae2e72217cf270e090f6e5f28b5316ae36c44ca870887170c8c91f93f52b1d03565f183450116012c5a382db186621f40478d550a020c9c4c095f907ce449406a923e86f704d41d8408b87b6022a18bc19d0df6067a045c08b1ed908c65c98b9116e61b4cb8b422385b63f6c89e80ac8117088c45b80631692596418b8b3b115a30cc1a9808b046216946a7834b0ca22cec5a488ad116e5964bb894e1157e239482f8b43167617f445b8b492cb23b945568cb912de2d021a5d5812ee22e3c5c98b9115ea1d7c61b4231967634ecbb888b7169259644568c39155a32e44728c3d1699022e111831700c622dc61982db1fb60d2c76b86ef04623f340458413216613ac1c5868f08aa0dec1be837f04a65cbca22437b877a0eec248408b846230cc1a588b71dae1bbc16d8fdb062e018c631837b248e15d4104808b09da139c1de83bb0d1e1154248437b916e018c1a58c6304623f34619842f1dae1bbc16d8fdb04460c5c2d285bf0d1e115400d837b0afa447c78e868d07060ef401d87c50f8214ca1bdcc330b7e169401582db1fb613b4273856f14a6595c1bd8345112a224c7aa437b85b64ae41938d230f264c841bd884f0f95294e91f80a90d1a1246a3f9694846330cc1a588b7085e3b5c37782db1fb6018c5a49659062e2cec4568a531a7612446318dc9046216fc00d8c690afa191409481352cae0dfc04983b320c223a462d8b7298d330cc16d8fdb2dd6370c01692b9049a0b043c9889b046508c66198dc905b63f6c1a288951126483c6348281046209341c180550af9318e6198b710b761e441a394b124391246619834b116e10bc16d8fdb0446018c20e965116e252b42dd890f296208241de83bb28fe00ec29b849710ca504424882c294a730cc16d8fdb062e018c45b912f071649c2217c22318660b6c7ed88b700c62d24b2c8b3b115a1f443f58fb518722ab465c842f225e49bc938442f85b63f6c45b8b492cb234ec9ee88e910fa003c1d987bb07090d2e1118c3306822dc476b8c3305b63f6c18b80630dde3f24217915706961a3c22a92af14a602a4628947f096614ce299852294a70b6c682852d86de595a111c69d116e018c18b8c330a5a088c59e452d8f0a105c52985bb2962125487c853d24e1088e5a48b3b0ca21e1445b80632cb20c5c619852d0aba0d1467782228a5b30cc3c283170a5a16946ab8b0d819e2c12296cb49167619446198785121e22dc0319659062e22b416d8b0d06824ab495c8093019648fc185839d255e354c20c857d09da316c47288e910120ecc432852d0542260262dcac11452484c59c4b0d862e2d2459d8651116e018cb2c8223819e2cec4568b13044632545864317923a0c5a620d21b1671247636f8ed6862f2cec5a48063123a0a4c45b965918722ab41a983171a762cf461ec8ad0bfa2ce42a6930098733dfc59e431798661de448782db0b4a08243bc8c3319de0ef41dd831720a600ea61bcc4b01792476849977080c7247461985b71a662c147e2806287b70efc95883da827f04fc6bd41b183624852619c04b184b01d45a34c0390fa0f8c2ba8fb10af91c6e7b7871a9647221c0d781b515d62c8c6014c1d99ce2d22601ca9b2b222a6c65c85530aaa24945a48bfd8ca2339c4728b41102a34dc58e4b23953632e454e913103de1df45a4865119ce3f8c47283b31686202436688110ea2285c43d86eb0dd215344ad832d12ae02b47d28b2285170e84126828a86cb3d1c1b2498b931615e23d2c8471935146e3e687c90a36476a145c2c105151c6e2be87a508321c6c04c49c7a0220b547b087e7138e1f1c0788e8497e3168c2bc4bef90122f2e3f386e10f92331c3e393db2a812efe37793488db3328416586d883c307840c480051bfd2a4e5498fbc970b0b6c76b8c270dd61ba441780ad29de0cb2388c2d318e21c446164b83867e0b4c638871118491c567b7871526591d0e67184190e852cce37286df1f1e2fe419f92d48b3b190c9f780a70d161672555d2892e5d1bf643986fd1b312a5e16a833f077e1c446a09057064d206e14e881b1a8d2a16043960294df3fb41ff4a6391ae0e1c44f4a618dc64b0a47ccc21118e23e252ac8d711f3358c1268f4686db207c486836d11f1293e16589288063197401888e494972a7454d8cf1197225244724a47853635ea51ac5bd06c90bf637786ed0f8a146428b82fd242d00fe01f89248fb318443ec92dc94631f6c1c78aae944717dc2ba8c06943f26bca6682531e35280e483935693ef4ecc3ad832f1b22572a4edc63d18810026093800882ef15042d48176938f4abc20c8723060e15f24dfc953243207f241dc5b9067e47a21b2c365107508163c78204936f150448a89429343019cb6b8350933f0d94835499b867e344c04691ee9317481c033497b85b6476c37dcbf107091b662a88a168a0b15043c3886089a31d8c9ff86d31206407c91191f312dd12f684a919f17a623944738297048903c6129824d01e200ec25984bd0df509163d682450db213442828d5f094d11fe010847e92ef1f745fd497399fa) (ReplayFast.packedGroup 6 0x33e00b822f065644040e080cb80763d945fc40c58906005c12f803b230614dc9c28323092e0f7c11781c117f1023e0f780f50dbe3fca045c32f2042023c5a08761166a1d6c59f801f167a02f45a38937011502f600f87f9121a1c846048c0f282a04d443d8641013e4c147a1408f8eb2212c0f78b3f0ece2ef459a408b803e2cec3ac8b3d20420cbc3ad8761167e2cd472a801709062ce469d808b070e5d141df8d4105b651449a0815b064e1a44854851316b22fe2045c54d0ec22cd44538881065e230473f8ab302ca28a491a92130e56024c4ae80df00eb16f459b40639dae0b6c02c96572bf203ec01d83bb064e0cb4a9581f70552476c03191a70b31018e02586950b4248041a8405985b60684a86832c80a70e7c545405182d24222025c04b168e016459b805300a224443bc94a521be3a7c16c405181162c74028806323f639bc0258b4700b22cdc029877900a219940628d2280a7012c5a3808f00a3033c029805100962cbc612405380a210841c588530526018c0298075169202f48c38ac114d233a43c985cb0aba10bc59c40bd80c634ea03ad4e900a1014e3b780518526108405e804b168e0f6c028801f167617f403a8063068246fc0658347032a38241c38a8d144e03845a0405185261084172805109f61582028c293071610840258b47017a2d2403191fb06820b4c04588531a76461c55f8ac114d22d0c2338b4110160d340288e112282076c8328c7d127a3f4c1a28053247e47dc38789f1288657a426285f088cf1d643c291412b7510866118c32871730cc611804b08423cdc1c5442185260d0421088370179108659c808b163a2d1c454890112222d2414980631a76033c1c5855d08422b045348793085f006c1ed8b41166a2cfc218875d14e23392210c29311d22d0459c8b35167e0ecc218875d1a0a24f404981db0d5216321c5c2931d210d361ed8b3b05262d045608a2901c32ce491b8b34819f033c03180e11865033e0258b47019e01d21a5ce0d0bf6177a0d3c7ad034e1eaa0f9c87b03e50b663bc82d881970b4c54880cb25710d1e63e8c8725ad033e48785bf00c6022c1a680870f3a00743879443091102f60258b4700ea02f43c2808b163a16949af90df120233bc03183411cdd02f60258b4700b22cdc5a0804b019e0d1c2b0834b19da24445a4838b017a3a445a1438b8ac22d1c748838a87b7018c59e438b81162c7445497712b02312c59f434b8682033e582804b019e2d1a1a3c04b168e240467683411619018e0318f6c832f065c426434581123dbc68442278fa2126c8da41d1966e17e459e4167982a399cb3840d589ea349a058c7c7179212dc55e802c812f4dc459e408f82ce2c12045c2db1866022c0478fdb07ae02c2047c08b18660b6c025822706820d1c0478f1d012e28b4a318582812f022c0258b4705b630cc43e8345012e089c1a38341011e3c748ab86b71a76007c06a8b4901f248fc19681a12bf21ba41f18c0303f215ec2fb8b3d05460ac44498895146d023e11383410116012c5a38097068a0d1c06a885305b630cc43e801f1692023c1d983bb0076074407c911f0d6e455cb828d3b07b615e4601857d1126225420e87131d0d07460258b4710a6007c5a487bf204617dc30f97051a760e2a04bc345044e022c16d8c3310fa025c36f913b03a21b8c37295f91302494c8ee41d18116007c0258b471866025c16d887d0dbe03541a28227068244ec37186e52bf25c144298b49011e0ecc1dd83192bfe00ecb2b8aad204615ccb7585f71aa62304787838703a10d1611394b1068e0d04045804b05b630cc43e85bb1716009c95f83450dca1b7c233878b2bf23c7424a83bb0f7d0d161a2879108410d16045804b168e007c1138c3306820d1c2dd8b8b004e0d149b286b72e0a214c16d887d0af217dc7538ab514ea15ec1f681a50342564c0bf977104c203543648b49011e0d4c1c29049065a0df491f8597070e0a04a96834b084a599401d8809051a3a0c32e865b17a6269411e87ad174a2e7457d875f1af91086045804b168e007c1138c3306820d1c2dd8b8b004e0d149b286b72e0a214c2bc85f71d4e2ab465c94b116920ecca868319202a16647714345844e0d041a38c330b76022c5c58027257e52c416d887d011e1bc4afc877f145a0eec18c803b2cae408c2b99384844f30cc5b880d505b6022c619887d044e16946778ced250a4a842bd8abd28c60d141f3873f25de1474622914d0bd64d921a2cc330116023c89294af07765c42113cc3301160b6c43e834501aa089c37286df0dc62f647698dc3084215b4731442181160b6c619887d0dca1b8cafc80d5009615f4313862b28c652d46a98f0f2b6e07421a2c5b7200e4a1444e42278116012c00f97050116012c5a38d3b10a60b6c619887d003e2d2404782270dd61ba4afc834507660eec01d902307b717dc1c5cca31d4d0d1616d976b1301089e06a808b00962d1c16d8c3310fa023c5ec8227076614bc0d086f10842500a113c08b00962d1c00f80d50ac2419469d977110a60b6c619887d0d922d24aff822714b22ab41c387050e063a9c0d483ed0bee38242be9527223e30c206ac08b00962d1c00f8b491866023c16d94ad068a314406a83b30f26243c44e8cef1132006c2db8d3b12020e2ca5d95ff155a0f6c2fb946316720b045a182331dca)) (q (ReplayFast.packedGroup 6 0x68405b83bf009602dc0818209103e1f9c5df86e10f8e03c408881a314e61c8c3c38789003a48247428303255e0e7418384e72116271c2e441a3816e207c3f386e10f8e007c93485192999040e025881f0fce02dc3708f110222040c66385d10162363a081c04b103e02dc1b696870412040c47f83771ae1040e05b836d003e301c46d81111a060d1402a86e1103e1f9c3e3849b1676192c28c85db24d228cc4f68a72816f1b8440f87e70f8e082400f80b70f0e1c7c9128a72816f1b8440f87e70f8e08249ed80b70eb2207c37087e70f8e044408193db00aa126c10495411202243469d8345003e2cec4418a9d153628546bf81a30caa176a0d1c01f167638ac2a6969f0bfa2e446f58b508223207c08888ff077e207c08888ff29721f9c37087c70412498438f872321d21e1c0d1961a82231f9c40f86e1173e243448080550f8e082400f8b3b0f36192c78d868b04a6049493481110f0e29ca088c49b27b621943ac8883153a2a946788a15149a2d1c1a286f304221ae46a685df167a09cc088869f166a14a493d42118bfa2cf2081c5e70ee2040a104c7e71701068648a8cb081930b6c0648f1c833b5dc461c4009809a0efc16d801f001200d40ce832d11760aa40fb837d070a38a40938104833b00247958901007201341df801f068a25ec15482ad049e4daca66832f033a02b476b85930cf20f8c02a8a231e0a2d1a0cec009003e00e41df897b055a53343a9925280130b6c00f83bf0012067411a81a510f9067eac081f1153a25543d68afb173a38cc58a419d93020b5c482400980120b6c1df804d064e0cf419681e7033e085c9758753033a336478d86011ef61a420cfcd6f1f5e1f0a0cec04b0ea65a1c16d83bf064e0cb40f7832f009a007c59d94cd10560674bb88c391566346c4438054833b2e841a68ba880ab012c5a2400985b60efc196801f00aa067c0ce8009070a056ca66884106f1067e025804d00aa1d4c6b787d105b60efc193832f065a007c59d88db068a26040fc8faf01c6209467c837d299a24044288857257a0e1c3258cd91e361a4419f8305255e0064a2789cf1a06301c15a85dd1466284c50e8d1b156e36e444385ae80ab0b6c1df832d10fa06840fc87410dd21d2441794cd0076144c8d28864809b013416d83bf065a01540cf89af05523ebc12c802b004e09dc16d83bf065a0844975831d0dc63a3c01d882b1ef6533202ac2db077e01341968055033a0aa41ba898080ab0b6c1df8385024e01341968b47003e354c104831700aa084478d800d1eb2065400492030e4a00dc2cf859908e2114a02ac04b044224045a3804d0412049c6a9875301c60e1c16d83bf064e0cb400f8039006a22ec15882a303ee0414a6680550992192c1ed84210eb21e1c42d976f08a6166c16f833f255e174c28a84f685bf012c00f8b3b068a0d44738895f11821ae455682df16d51086432872509d60ec42a1846f0b350f6e1819036876313ac8078542862f1d4c16d83bf065a0c5c10882b124a6533218bc2db077e0e14196801f0dca0654004815b24061c7a108c1f9104a179ca66851d19b200ea104c04b024e354c3a980e3070e0b6c1df8327065a007c1a2917103de0cf4975834304221c94b4383b107da0c5c1ed82050ba208221edc01f1676236c4af8d0311822acc5568a1d13ba158c81d85dc862f3c6c2cc94cd0b3e11c44158d5a809b0efc16d801f009a1bec1be404d809a0efc16d801f05ae0ab4a66910b24a602b43718ed685af260412c802720ad01361df82db003e08d4127804c846b555c004404d846a1d4c02641579a82023416b404d87b6533402680af297901365a383db299a0de448082db003e0efc18b936b065e05fc0498345009a221c54e8a9b19e225546bf84211c56055a210c8090126007c59d902524262e4c0ab85d70f6a1b4c4128b9082af23041c38d411056055c01d404d8096007c59d8bad16f640645c48b950a9a40945138a29142a53842ee85db0fb61e8c50b8ecf009a37721edc04b05b6007c1df831726d60cbc049864b02be3c6c93f8e8b12022d1400f8b3b110e2a6c6bf9025167100261be800907090e2e60a92e6869b012c4048bb309560c9c1968901065e368a1a3c7c901e21f1a1a2c3451676229c5a34345803e2d1c4518b488683391c70f433184a60eec97c42d9915a178a168c825214104be00b87950686007c2a085c324ba09b436286bd093204bc27883310c8d0a4e41289f481eb0134252849f05a103868ef84f1150a4d64a1992af2885037e0258759168a1d8c5758483002e0ecc2e185b10b7a00ec06f8b1d077e5d345a48537167a34ec59c8b370eb203d4212872d092623ac1f68ac1143a5c743fc80e081eb2d240d88dd31676117456b40e18eb21094396849311d60fb420a8ac11836287446b85f71c85037e0258343127e2c143ac84830b862cf42de8b37168a0d4c1e4808b017a45845a340cf809616c459c85bd166e15142e18b3d1a762d143ac8343011e2d0449f8b05006e033c1d993ef077a2d24ba68b1d115e374c396872b2135033e2e185b1167216f459b8343011e2d0449f8b050197032c2058a79064d032e02590850a8a2cf419382db14e61c7458e8b430ff21b4cb43902f168d031600b808f1caa120c06280cf03ce032c8c180df210a00dc0b792bb0a7a0c72065c0a30195) (q (ReplayFast.packedGroup 6 0x964210822d05521f2c25c809903d639ba116d5a31046068c3f4825917ea1a143408251045a576422f428f815a0cb2116d5a310461a1434081a30fd2094412c828f0dce005400f866f2b46208c0d187e904b210845fa86850d02094412780991cde0ac4a6582bf045a12242a1428f8fd22fd41a984b90be65cbc14741a386a6093cad188230d0219bc00f83b10fda068c37684c107d62f7c3e78757054200541518409069a530a151c3b10fce068c37684c1049e0fac3f584232b46208c1a987ed17be1d5c3e782a1001a507c3e88055002a007c3379705068a0d4cad1834d054621a42408bc51db2539c4e041a3a29629e41d88fb52e0602b415a81a32cad0ec6ad188230d0a1a04128801f0cde11e443d86ed0dce00541d84489891a2fca1d8c0ad069a20d443182a50659091ead18823152a091c013824f0d021a1433782510f9253d4b758719054215f42bc80150762219223cc24f2b46208c3e48719002a0a84431801f0cde0d32123cfb5048d012e02589a084fb012c13e44678096376222ec04b22d910fe0259282802b012c00a442f809658aa210c04b2ebd0f6e02596828773012cb43438b8096505a1bcc04b21a50dde02585c886a3012c1a8436d80962bf21adc04b17290d5602585cc869b012c48f433b80962eca18bc04b0ba10bb60258b7a85cf012c2e942df80962c5a16bc04b174d0ab60258798849f093c02a428f8fd2208c61787cb2c7a21eca974259983e179480d41918d0a1a04ad188230fd2094434d8190849f012c2c88595084a568c411866f0d021a1412782ad030e10fc00a828f057e09643f48251299611e42378a73056207ac11642b18fd23e0ca2d94650bca235a12cc04b016e19bcad186850d0210942ca8591049e0ab40c3843f051e0afc00a88230562096415ac6ef10f63ed43dc9703125e04cc2f942b1855a10fc861428f8096005432580b70562570cb4882b505ae1f447da82df2ce20a3a16fc87b0dde1eec16f955d125d0b5e0258015016e0ad4411864b04a20b5c43d82df04a657e41c282a504b10b7e02596912b860d14b0283b9277e2c0c5748b2906760ccc79f8a9b03b632e496042d78096005405b9691056a51e4ae18345048e5bcc89b81a30bca58141dc93bf16062ba45949625125e15e419d83330d960b144708b20856b208c37087e722b21f22158c8230fd209443f48191016e4a34af9419183221e9a156c2ad089a0f5a156c04b0d0208d4ad188230cde02dc00a92c5185e5bcc3e78f3b0542247c434428f877251e45818b2927521a5a127c04b2b46208c3378681016e093c37684c1089a10fc61787cf002a0a8448f94c2849f16541478fe1049d0a8e02595c3153a33c46878b46851f012cad188230d023ed412386e7046a0054147855f0f9600b41508f66851f012cad18fb5048e1b9c00a88230cde02dc25c85e5005a026415e8259923e218a127d4c700fa24ba11ac6e725dd06869bb81a0844f40942a6804922c6282450985dc84135b5c83590330af506e6678801f16765d149678b2703722c3a0d1c05710f906865cb8b7d16b648d45058aa520062e8205bc04b021202dc5a241098fd2303c486903502121fa41b6881f003e04d41d4828104f60f04a1b86ed1b9e5192084c7e9121a0db440f8d7711a24a448fa8c70816f012c0d080b7003e2cec1a281a304122cfc5a39687126e093c172810916821b2c3ad82271672044470f86b905d608d434b4227903e533450f8f1b070e0cc48108a7e8213068c40f81090c965332084c6e7003e082449b81a1168e02dc59f81a3068a207c59d81090a9a2ce48818b350ece0962084c04b103e068c3738f110212093c172801f041224dc0d09687168e02dc59f83451676089c1478b35200623f454e428f9a724e0c7fc8a0f189200ec22088ff01f6057c1c58c15272e595a084c04b049e007c104893703425a1c5a380b7167e0d1459d888b166e09dc59a828f1682061c69d86e702110a3e365875b0f5e1ae417682e68213012c05b8b3f03425a1c00f8209126e222c59b8277166a061c08442778ece0fec75141098096082459b801f1116093c49b81a12d0e2d1c05b8b3f068a207c59d8b3904ee1f443ef81090936176c5198a1d130633d2127c209034202dc59f81a3103e2c141278659168109de59c8b4729c2362451383fb246a2cd42128ff8844f31741138bbe849f012c00f89372d0e2d1c1a9834516761d6c1278259943e0e1c35c40e181c254d2127c75b1a761ae470f8a9d1a3653847678e26846b1f7408b420983422cf20d1c209016e06840d18b41167e1d643b4842703de2baa104c04b016e06840d18b41003e2cf449b9687168e082454e8cf10eca22d2104c04b03425a1c44141a38096007c59e8937163a5a1c5a38b3f068a2cec3ad81a30a9a15542a9888b0412221453f92dd15460e1cba28391071e0b4c3ee89391852451c7ed894717f62b3c7e489eb124226c4185830f067a06a457581bb00220a3a0d1c75b0d962c7459e801f1676236c3cd81a3166e08244428a7f25ba2a745518a9b07220e3c3ee8a15142e30a49268947059e0d7454089210bc20f54250881a84131d6c19786b9070e5d141698fdb1f920c2a0d1c75b0d96220c75189710f5e2a741fe83f506b60d741aa89c92845044683e8b3882071e5493540f18f2a005c2e192ba816f) (ReplayFast.packedGroup 6 0x10c42a6808b1c9e49fc1638e8b163900565828075166a1d843938335159e220c54e8a9b142a32e400a8103027e2ce40538e71029e167c43d82db163a048c80b849b02ca007c0c891871691059659d888b03a2176a09fc015167a01d459a876111062a6c6bf8aa3185248dc8c7813f167620545a7414f960a0cd45678b3d2042516412783b3029d04fe00a8b05167a01d459a876111062a6c6bf8cb9154630a419a84311e9e48dc6f58b3b10de21cc2a8801f053a2d245f38eee820700545828075166a1d844418a9b19722a743938335159e408419792c50206147422b92ef02460b6c9cd816528b1048e58e901700422d1c0918b49121a2892091d18711ca20246174103802a2c1459e8075166a1d844418a9b19720cd45679021065e040c5a388df169225bc5a187e902462c7480b81a31f4a23941d9815510122ce43e3887b2155048e59e876111062a6c65c896f16861fa45528a4d1afe0d4c95981230d3e1a84293813f1676590c60f8bf7051504fe3b08ebd19ce205c09f4123967a17dcb218b3b246e332c0e84103802a2c1459e8075166a1d844418a9b19722a7419a88b700420d1458e80df16921e5c4b785f7126e2d0c9ee964281bf02dc0044015960a01d459a876111062a8c6148a9d19e2330c3938335159e0cbc3258d3b21b2029c59b859f084a4b1406f8015068a2d1c35c974705e60b6c2b2832910e63b7a00ac0750e4e192c5828d3b066a2b3c05390210b3e4b142128b3d166a1d844418aa31852237c5a48e250ca22d0c59d87e9002a17d42f68c1f0c5a0b048278865101251fc28f8d4701fe4bbc5968b3e81bf17dc0e880cb8bda2cea05ec5f1167501d6810879520422c1419a8acf1caa0cbc08181eb03ce02f404980a300760c8c5fc807512023d8c2104075887a005c3938537092601d420580c594162cfc5528e1e817b1c9c0628b0520420cd45678e551672005c1978037230616f459b8545017a14dc19a8acf1caa2ce400b832f006e460c2de8b370a8a34ec0658a9d153607046618d7f202e45fc58e842505b6124c1f68e430ace17dc0e880611676035c0bc8123025a30c2065c017230616f459b8e551672387c4418b3f01be032a0e0c32f006e460c2de8b370a8a2a7454d8cc31afe45fc212849307da390c2b385f703a201841748b3b01ae26d40bc81230da636945a140bda0422c1419a8acf002e0cbc48083b90842220400f8b3b016e20ac46f80bd0a6e2d0cac08e8b0a3a2cfc430849311622c743e883ed058e2622062d021020607ac5828335159e395459c803b018a022c1dc40c5820640840f5803b2042040c0f38b05066a2b3c72a8d3b16722cf4197808b168e031454e80210382033e1de8b1c818b387c4418b3f019e03120e0cb47068a33c450a8021163a0b6c5708b3b126e153446090fd0bb906c61d983bd0381040e5829021066a2b3c72a8d3b16720cbc241810306560ecc0d893ef00762d24210808b077a0d145a381c188fe2c720d8c32f20422c1419a8acf02060cac00b93f5045e395469d8b39006e14dc8c185bd0362037c0e081d711060ee405e842083af2cdc2a28a9d1536330c6bf8587084a124c1f6840b082a390c2b38a79005a0744030892f167506c65828335159e0cbc8108103002e08bc9fa81d705ba0ca2081c483002e08bc0d48e550e4e024c051803b0a6e01d45138a0b14b62a940818b3f0eb61b2c70f8705120210843e8882b10c1040e00b81c117f210f45ac40759a762ce48738075020505be3c18141154d05960b0851d0075053e81081eb065e029c0a18b410b3e3c6cad18e8d169232ec59d414383de52ec195887b14f21134a848c530b3d04262fa8b3a811740841978335159e028c0458b4103de44c43be8bdd2a320cac2128b4908420ecc0ac816103622a2459d408b866a2b3c0518037065e053c00f8b3b0212022c48693ef2a3215345a18143064e076c45886d310120b1449a414f8e4e0cd456780a30b0234ec59e8139006a40841978b490842055459a805f0b7a2cdc2a2814f167e1b2c70f929d153a2a6c59d906319722c7450183bd1686421415541558ec23a342188a9b1afe46344ce8815102e25b20a7c7270146160469d85590a8a053c5608a291a3637ac4418b35019e017a0a7c789167a16045018b430dc2417453981c1029e45f47de840f082a139440492212bfa49b459d414f8f1241740e08a730dc21fe4051831d02de053c910837727d6306c09988d6829f102c03b8f8080bf1e54241801700be0ac459e8e550842031459c81551a762cfc70f8a9b154a35fc52681030a4a14dc352803b02ca028c12f814f02c5040e00b87950206125c01b84251d26460a158c7950906005c13685411f8e246c01d851f0a3a218485c8f070d7a1fa46e6405f8f2a120c00b805f1caa055446f42ab85b61fa4520803b077a0c9a151c0a71bb63f748d181eb1472093c15582b310f629e41f287ce825f1e542418915025d07963be81ef214240e46a183e710f6079212cc51f271220f4159832c84a3167c2888db508a5093e05383430651091e43d86eb03ee1ba4147422d8dc61b9405641a3915e23a20c8c1a3163a568c0c88fb501f21a320c8c3b10346064458e41a3849e568c411835303461fa412c8bf5045a10fc53986e108b2091c9108125201e2fca116c01f0cde568c41181a30fd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c5678b370fae2ffc59a8435066e2bac3ca848f10c2109484144359ffa4ecc50d8a9b00da4934277418b959e2cf44418aa5149a2a6c6bf8aa318522a7436d9213246a02545a187d50fae2d043268169128e153491b843508662a3c508880f1242062c99544ef80ca40fa1e2c7d1160a13bc2f893ef078a17d2227d3ef107223c422745f58b8e24341e08d75058517c627785b3921a33e228bc6eb0dd20b4c19f8bf9297607ca277c0b709de1b7ca5040fd91e21f8447f940101fa00ea277cec516090b7e44382de88db2434790441f8da6203465642b1883e0ac46a98720883f11b420f87fd1f75122e54e878115351226441860317a1027604e803a887b34d434341f38dbe07ca1bcc77b05a60eac194832528de0c7c0ae86df0dd2395c01d898706160eec85783790ffe57a21d5c6eb03ea3fca1bcc33d2262023c857943f005a201c1d3892c855f07b4277428d8ece1c5a0d5c77d03de414a062c5a923464fdc01d405fa6ce0abc3214001960a00540529021066a2d0456785f100022ce41518ddb014e17bc5a1864b0cf214cc127848b11621b4c5a48b350766202c3b08ecd11d9000600a9021014a2d045828335159e17c41bc832f0b02000459a8795002e3a642e1854109324aec28f843d1fea017c78383ed025e2d241c581ab018a0a34244942b11890a3659b8cc1153103162e1801709320a3415b8b37005a45fc20a80c4835713e45678e990a2e147c2a085c3002e1e5424c8661051a2cdc15b8545005a06ac20a92a2856f05d429886be851b170c2448527118906ae3358acf0b8617c44418aa3153630a46bf8e250b162d0c04985f3178e1b240ba8ffe8003005481080a516822c1419a8acf0be20de43b083ab0bea000436d80b704b61d4c5a18345168e2c7436982c700423f7c0808e4f14ce20340a585f2800300545828335159e0de40528b41204217c41d585f50ec22d241c58001115a19840d58f9f1686289c5158e7d198628544fc8c29166e135c83a85fb0bee3d1471d8563227e09842d94001802a2c141bc8335014a2d048108acf0be20eac1c58b490bea24043b086990a5e076459b85fb145637ac74e91d30c96052c46e8001051a187c0b986c30a4a0adc9e18d651475187e297803b0a721b0c0ba8be9119d00064df8eef13e60004639892b0e7517ee1c58b49120230a47129035168507662dc81d88beb15142a68b370db616e40ec838a87571d8434c888315462a6c4fc8c29197235fc1d58b490bea21bc439901f053a26fc3358be71e9d17d63b08deb1d3a474c0a585f310da26fc40b89a30e7517ce39c829d1256000477743ab8db602dc2a68753075517c62128fdd1d32279c59c45efa346376a2f6d017130917ae59c8b370a8a1eba08bc909022d02c637680b083771d7c0dd45e5859236b2281c7710a05030e32b80c287b70f6c68745e390ea35222f0c5471b2512464848490868f2efc1a345c7921a171a148c8b105210c7e18c831e8baf0cfc659434f8dc60d3a2eac0270fe5174e2ea86448ba3175434a45cd8baa1902005c5d5001504162ea8104898f175426344c38baa130a083c5d5020d172e2ea868e8b9317cc59d45bf8bde2cea2ddd6e1167516deafc8b3a8b635c0c59d44bb89762cea2d7c627167516963158b3a8b1b18bc59d40f381e62cea07cc0f9167503fe07f8b3a8b0718a459d44b5896a2cea2b6c62d167515863428b3a8abf19d459d45558ce22cea299c66f167514c63128b3a8a5f188c59d45298c422cea293c61f167512fe25f8b3a8a331a0459d44b189622cea260c4c1167512e625c8b3a8a2b22dc1a28faa8a2322dc1a288c0822f229c08b450b914a23d20d3c8b1034d06ee00281ba8343068419d423182b208c2281c7e70a0513ee0068dae89eb21b48b944e994021152273c8b71bad13561ed8e4089931acc8c344ab87b65d1a250c54725c90f0648683c0892f175496f4495871e4bb2248c8a50fb112364528a30891316f429844879206313a241c3452315076648d81d8835715340d544818e8a0cea23fc3db2acd03662da80d8863b1e2418e401f803e2a5a23cc4d51e490a462a38290863f0c7c435445f866e36ea22cca792231115e3c389c481df29e407740458eda011221fc33f23fd037619f80dc88471b9c41843eb915a3a5a1d8c02b29690dde441833a86db468cb0e435b867e1c421a7d4c716650b861708e7486471dec1a742f38f06467212bc6e104ad0ba619e850a85bb1ba4a8442d785b6476a15ac82720e10ace19e89cc856316f46d342ab8eea311a145c827270509d63c18d0084db0cf46e3425f8eea2f5a127c795090508be3ac8dec83af1b9c4194075868601d20e0c349127d06c631d83d283230b844ed416f88b613a20b2c6eb04e90566243835a829f3c3416b4143a8ee0cea09fc3df251d048e810836c814b40841978103065e40845828335159e01d459c81ef01464404a8c816102b20ecc1de8b49163a44c43be9017014a2f742128a89198a2cea045c0170b8609b40454103a9fa0792052c32f10120792045c1ef002e05ba03ac0a7028500568108b05002a2d0403a81ef066a2b3c19791310efa0794052882529fa2ce469d8b4915ae440404581b1168d01d648083b90b8e108200acb0500ea2cd400a89010772108478f801f167602dc46f8f1b1686192c59c88b10da6) (ReplayFast.packedGroup 6 0x194426447438fae2bac0d98e3486830d0454d44bb89761dda38dcce7242a2dca31fcba324fa2eaa272cb8f24fa2e42258c055001639cc59f8b351686235c36687670fa2221454e8a5b0e060fb4606857c895f021c406406385a6168c7ed8fc917e602b422180632cae187c2cc445998e20e7c40184190e863fa42be43c992e600b21a0ccb909910a9625c85fa84533f6c7e4830e843316649d085968017533c00540d585a606fc152400b8432201c06a800b0362006c197805505ea18ec01482d30fda21f438d87f30ffe527411490790afa10340568c932cae598c0834307a8fe5192114c2d3060e0a941e496d707d213dc42d885f1b81035602a821905ea201c0148be920b1002e197805504320bd41699431100e18ec22c80d509ca1abc014817d0b820d041d9822906565bdc0f396d71f6600a425a84af0016172c0b1803a845300a404993a3045217ec25889f10b7d13961698f5b297621e43c1831e868334ec59f8b1d16922d0480b875b2ae508a669d8b3f16722d041a0902481ab18ec00d831712e603540f381bf056608a442e94a288b31ff418b85788433201c31d943105a60cbc3ce808720da08640df857d081a2fe4b2b8c4d01ae084c22c4219900e18ec043880d00aa1e740d4863f0432170453b87ff0afa0fb427287e1167e2a74ab48a5b11662d0a406c4131f45201e02a82d3065e31c4836830b0612022401681c905e91ff6185857d082631c23f9c58305a60cbca19801b0fda0e7c63887f30afa41e4859840d015a032c19481eb0c411fce1698add0bf60a9425a96d68fdb0b4c197912906150a960f382a50a010f261698571081a25cc64981e7054b0ca4114815d054a0f223f1cb3f166a2c743b388af2ae51f8602a8b3f20062cd23ecc1b50fc51f560a693168f9f22b43288eb68ca7194c5e947c5805a3d1c2bc813111ad1f0e3b88ab88f83102466e47bf919e234c14480cb1ea616fa3ddc4bf01951ee66cd85968f671ecc3d68811094d08ae114822b0f2a006a3dac87b0dde1bb48bb47a789721f320c0c1811aa51e8e07c8799200216da3ccc4c10dda1f1a3cbc6eb1d5d1d7e2d691a30ebe37f22eac4bf0baa1dfa3c8c7910f8d1e4e3e38f110f2312e4016478b8cde19c438a413791ca391434f407781f2301409b807709821722079c0f30b7d14d600b878f0a6a170c7e090151f311e1636f8d9e8f0300b407c85be8eff1a5c3bcc4bf0eef1554065476fa35e0214655475f8b5a46c23aec4b901951d5e07c85c88e931534456926d1fc64254954914519211d1629391048e8310cc490473f8dbe2f0c3bb96110e391cae820921a8e47073419e96348e33376c15885a11db645948af859727fa114c29c86be8cef19dc15885a11db615d48af8d5b21de565238bc789057e218a38ac5b70b7d089647d822513e91c466bc85410f0e248a387c901119e0e2a37dc91523a23c7c9f78e648dcb53f491d93cd007614e49528864827f1dc436f923b0bce469409f88648d7b1dc436f94fd2476179c9e68d872c22112c7a646b7867e44e2354d0e31ef11a6e36f87711f9d1a5e294853100591a567fb85be8d1f586c605468b8a72155436140bd81e602f21f2c3e522e91a1e29788ce8d0b0fb455d404b94f2012cbb244018a8e22c42ed8359094a100408791ac81fb113c07e462985aa0e7c9a7862922fa04a42e64647982a00ec7cb91c50c8d07b63bb86df105207b415f875510ca04fc38e46818f1219c2287c7890b7e04242c6856d07c213146d5802d0a1e0b0407b462d85b63b5cabc862d131a3cbc31095bf0212110c9624675a91e23442b68c1a8ce31b94798466f8dc6104438e46658f1207346bc87150e4918ae2c6862a8cb316dcb2b46558b6e1722029c053073e0c2c184808d0c51191e2db83848c03243446f86011d15191653096d68c83194424e462f9c9a2644622462d8b6e1b8c43e462b8ada00b2314d217131a065a313c035032e242a312c39f1ee6344c046830b061e0cf44ec462397a627fc45586cd187e37fc00283d51c4a1cf43af892a864b0b6c94583bb03ee0d4419246218ac2146401d445d8dd2145c056845c8c3f056c08345fb81965b342e445f1a10e3bccbb085be8b8b421c27290b32bea16fc04c900f024e3c2a249c6eb0dd2019a247c5bd1a390d6e375967086ab260492985be84fb3b5c5c286eb048e1ba428c85b71e5d086616d839f228d068616d8bc5014e2f0476b418b916228541ad84a50bb500be59c8b3f2ee2560436d818b04fa2d0410c8baf00122e5c0178b6d0bf21b6cbb88b970c9a00245988baf0fae1f541a2854d0772220c98a8a9d07ea0d6a017c6db20da1e74043828503520ee4a2081a12ad216f40174219a99e2cdc3e88c09181e31c427684cb11be04d47fd94cf121a171435985f70c963c7c6ba833f0db615341698355163a2d0c10c843588660fd454c421991be192c4868f1f0db615343e887d706b6289c533858901260ca419389f707862024161821910c10d6e50a8a1706b20b340724355867e0b4c54e8a9b198635fc71d858900c2024c7f3832901ae084c969427d8fa21b6c3ac875b02de51e437f8ba917222d541ad8017299e24346048bed0c9a13b45b385f7239e124a0c5c2432b02062c48086db0a9a1f441dc8b41299e237c6048c0f17da0d5432585f704fa31c43598b1d09da)) (q (ReplayFast.packedGroup 6 0x25bc43b82cb16ee42541f3432b876a00544438aa318522a6c2ba952701a60b5caff83b30656076c21686732a1d10b6286956f2b12238c0b7932a87cf3bbc2c443b5862e447c1d3c10d0ae90e9607c810d0afa15d4042831685b322b416c8b38860307640bf83010ff2498a1b0c887153632e466f84c886332c545838b0b162615343308eba82ff246c31985b502fd0c0602a800b00020c041f68887153a296c73e8b35167e2d0c3b38fe50fa2498a187caf10d6a2f32180c6330afa0bf63198d171de2498a16cc001110e2a6c6bf8cb9153a34a42a68acf0cc2486c68a8b35167e352c7f18b05249e2f5216bc4931dad0a9609881270afa42cc2e4427991ae0e8c60d911f0ae205ac34694d5096600ec125c3bd02c508662d08679043108d685992c90f99089e2998213a1ee032a0bfc541137a1b1c0968d1682f315e488f817902620e849b2836482f3445c602802706c905a688f810c82ab04c409380f5821a15f206bc5bf021a5482005c5c1299e002a028c32706520f1c99181790426035a005c05118e218ec02a80f52a6a12bc0598459074a0e7c0058b3f16922c7480b8b39166a1d9c4468a9b197205a459e8d3b1a7e3e940aa83b305a61e7419f8b4129e64c920b4d07701eb533c0288c710c7611641cf8055001650c407a81b102d22cfc5a48acf167a2c7480b8b391a76221ca2383b7076a153454e8a9b249a345450a8d7f17a648d4909809517aa44d41ea89b506c20b620b4d43100a231c407a81b1082618ec1cf8055001615f42fd84b9096a5b5c70c8b491686041e59e8b391682397c44340f5a8620144638863b08b2132c1cf8055001605fc07a888715362a9465c8a4d020e2cfc59a8b4916862b3c59e8b1d0ece1b340c88ce70ca21f3c1d98169102253cc3a19088820f0b4c1d3839f22963f6c7e4887d015a041cb2b40f582fe0b4c0288c710c7611641d383a5073e0154005888715462a6c6148cb9046a2cfc59a8b4916861d9c07a83b3044e585c5a084c92b96192c0ed96cf0b7d03d63f196290c9603d48ad80ca844f0e7c63883a505a608d443e82270ffe18ec22c80f5048e15f431085c5019508d643e87ff0c7612e43778fdb019602b42b08621060e58f4b6f417fa8620144638863b073e0154005831712e605fc1138887153632e46bf8b3516922b3c59e8b1d202e2ce469d871b076a15349098d151a962f52113c63b01020a942bc4215885a197c7ce40f586021ff2040c0f50af1014683694cf00160154113863319c602041698c271e8e11ec0f88a9b19722a7450a8215118e092c31e85830bee01440318b3916921534456866103a6176c404849b0f9609e41144227982e020209eccaf0e150206a67906d00a20204a18813d0b063d1c11385a30af61024a63830f038602b464485992cae110c0ad85d0844f04f47a385830bee014404094311ce6015400582d323fa36145a48887153632e41138b4303222cfc3bd86cd115a2a7454d8aa5142a32e4526871b03a62ce4471854d026e17744da8361164d04f6040805117e204f20e9d26d11ca19445b9419b8eb62e8a09ec081286204f473980550016235c3448f5f0fa22004169830f061606a419e81d32646066c2be83ed0ea25604a3c81f109ca18fc71a8a9b0c9a22b4ad68fc2827b01440408e7300aa234c46b90f30af215f43e888511082102423894c7061e06a408685b1037e06543aa958128f238d459f410d8b92421c2df40818016015409e80511ce6022408681b1005a11ec894823503e22a6c65c82d30b06020443e423590f234e20c8c777167904f66fd810d80a2015400594312252160c7a385730ade11ec00c8b49021a221c54d8cb91afe04f459c877b24163e7a086c0552862014473991290bee160c7a3847b169218ec2b7800b03225b5c113888d0eb20434a3c4227953a2a6c50a8cb916721534456871b0cc20ecc2ee80e31d0904f669d84c8821b47343e08537098d03d62fd85f10ae90146836805109623d1c3fb824b0c7a160c07a810d05a60c3c53d8fdb04f202b4b2b813d020f187c083859f006e08d209ec2d312160b5c17e8306821b3d1c3fb8ce30c7618cc18b857b259242ccb4c92651c1d03d602884b11e8e1fdc12596d70dda3b12028d4cf20da12c47a38ce300aa0b4c23d8a7700a20fb42b996c480a3002c258863300aa338c7a3847b14ee223454d8cb905a6098431e85830bee01442bd830f062e06a40e1810d1dae0ec431380f50f05043653b8b3d169204163598aa5149a2a6c65c8a9d14b619441318b3f168623948408169159d03d6169830f03863b5c1d8940d0c4e1ba4b9783b3077644842cf864b183a2e4c2ec8b9880a3015400584b10c66338c7a3847b14ee223454d8cb904c2160c2fb80f500a221e4040c081167a1ddc5a440818ade0b4c31e858303220204b6b830907ce165c2cd8cd9063204147424051801612c4319805519c63d1c23d8a77111a09842c185f71dae2d2459e86b3154a293454d8cb919ce19448708b35159e2c74864805081eb002c02a8a77111a2a945268a9b1afe2a8c6148a9d142a0b9440195810fe61fb43268b390d4215349098b430e9a04f44588c35044e176c2ee849f01ea0434498924d252d200e16987fd90f221f2326c64d0ca22dfa3f9cb4d19a91fb65a98b75246e2e6a258cc1709611e0e08286f08eef) (ReplayFast.packedGroup 6 0x32e454e8d2914b61f3ca1a82c7115a13245a18b2300ea2ac4776815b0209034602a8b3500160c0400a809d0072160c06880eb0c96188459f8b1d202e1f8c3b38e6f1d6e0ecc0f5880905761fa446b82a5075104ae37382dd218503ae0058301002a188432585830d6602042c98591110e2a6c65c84c911d223941d9880921b900e601c8b4880b33b5c375816a8073015401c83010fd20164456809d0016005407585a7025604dc3ac8d110bd2207459291e2826f30844428eb71536202465c8bbf11d2262c1d988cb11f104ae2d3864b21ad03ae0058301002a00e461087e900b222b41a9809d110e2a7454d8aa51a52285465c8a4d02563f8c47488e527ba0ecc4048a55070e306c46584cb05f2305401e8b3d04460cb419383510436085c09b88650bfe149427586a50afa2cfc9028061160a493c17f81b71262251c4bf895301d6141c1a5403980aa002c18080151952027401c85a70256016445688e907663b5c86c8bc50342553a069c5970b3211341ad8ef4807304ac0058301002a0164456809d110e2a6c65c88e907662cf476b80d30072447c59a8b3f00160c0400a8887115a2a6c65c88e91fc60d4c3b38b05041a3b5c16d88ad00160c0400a8887153632e447483b30af207942c98327065a07bc1a8403985b60e140d28cd9130200e42e840d3813a002c1808059025622b400a8887153632e447288e907662cf476b82db1fc60d4c5c2911517ca56b43b380d303ca08362fb882083cb22b40058301002a221c54d8cb911ca56b436488e907662a7450a8a5b0afa0fb41f192e90e061bc40d781b716861e7c0d292cd0695034e16d911f01a60e140d2898082d73b5c5c286e907760ef405694ec82570c04709805881a70b6c88f80390776263412392ef074605ac2cf405996920274005858301a2158431080d300b20152069c58304a60c1c3f484b92921016656b800b0602005404e858301a214642b0864b110e2a6c65c80590afa42cc086875721e62fa41d08373183221f42db824925fe461a02cc301013a002c2c180d10c9600544438a9b19720164821808521e6306c206806706b6461a02cc00b0602160c068864b002a221c54d8cb911d20ecc3108519223e04342e485750b260b6c76b827d2a5601641f4804a81a3084c2df80cb0b4e447c8ad409d9692015406987e901a222b404e8301001600545828887153a2a6c5528d29197235fc52681d30e362cd459f829f11c62cf4864812b16460bdc17d83870236235c2fb8f4721c2098c130899682570b1443b87a9058e309cb5b40d381a222b404e83010016156402a8015160a221c54e8a9b154a296c6948cb91afe293466f81d316863f8c4088b35167e1d9c3668ab101a617dc09580b3167a432413185e512ae256c190412b915a3f8c5678b39188215346a5895917a9034e04e83010016034402a8015110e2a6c65c8b43115a2c1454e8a5b167e2cd436681d310120d84069812a82b7047c840412b8ece15e42be831707da1c1c0da830f06860792069c09d01a20c040058055002a221c54d8cb9167e2cd43b38361115a2c140e9880900c20b64042849321e648ec43e8387058a3752068c0d102562d22068c583013a0c0400590350fd2235c7a182a507523c2c13d8285046a15f42ba85fb062e130406880d300ce1bbc6088847046657ca095c055060202742c18081062e002c00a8887153a2a6c52d8cb9025615f41f690b3021a032c0ad864b0d2249fc264851d21422cfc7378e0b2c4a29dc383412b80160c0400a8583010215c40428be90256132458284931e72298a095c58312265c8c1638a6281c7160c4568f4707420c0400580151952074c38d8809076623e204ecb4900aa02742c18f47074217dc180800b002a32a438d83b3115a074c4718887153a285459c854d0bba038c67f409d8602002c10687e911ae306c1d1805505de172c00a8887153635fc04e8b9916ba2dfc91b90931755027600a8887153632e417788ad0e36074c1d9880920220be460a812b0af215f418b90b309d64b6c349825306ea1154b2b8523013904ae808806702550be637684b70f8d04ae18b812b223e4cf40b5857502c642cc27592db0d26094c22a969485df12e42e482d78f4603fca3f420d80aa2d240058301002a221c54d8d7f19722a8c6148a9d14b60cac2e588ad03a61c6c40488e307660b5c2bc857d062e0fb485980b305f2235c1c38c1b081a13ac1b787f30fda560418c820d17ca0f9c0b7870705de2d0c5e6831516ed0dbe16d8ed70dd620bc5fc832d03ee1d2cb4a42f98e263b5a16bc301001600544438a9b19720cac38d88ad03a6238c5518c2900c20be4059808521e60e1c16b87f3041a0f9a17cc0610602002c00a8887153632e4195871b076622b40e988e3053e20246bf8aa318522a7450a8d2914b64a541a98317223e15d41f682db06fe0e141c38c1b0746232420684eb26ca05ac4c0803d00720a84b08886521ba1d643f987ed2b020c64106870316860be43cf887720510cae18083a517d243cc60d832b0af215f418b90b3021a306427580cb06de0dcc07f85b7274a494c93f8e31076a46941568864876b0d0c280432b86020e948798387001601841da80b3065642cc08680cb01fe192c929803b09f20b5c1f3c673002a221c54d8d7f19722a746948ad71d6e3f8c88a8b4305f2))) (q (q (ReplayFast.packedGroup 6 0x4de2998596825706a4b36400b8fea002c0158098824f15144739095148d044626e84df1c85041625c84f681d7111c0bd91a317b500fe6bf85451a96439c146924d007d031e346803a814b22bc31b40818a8e155a005c7f50f21001e1f784a508520f72001c007016e001c0018e7d0841001e001800b0102031c36d8b05014a01545a18015291603ac4588b3f0d9a11b458e82c700aa1b6c48080d10486001a068c5b304ea4fbc29b8942814b029404040c780061084052c1d902fd020600189010016020436d8b05020a201435980a500aa2d0c00a8b1d08ce39b406380d10ff20b1c8aa8b410eb21b4c003410580aa002c0408b050db600045a1948b11622c74163810516825604688846d000d04160058081160a522c58e82c70db62d0c45880010b663afc412846d0b8e2ce49f78a770a9a14744449069153a315c50b40fda1222cfa052c25b0103020400184210c661fe4387408180aa000c2109263014a002c001842100022cd40b7958101022fa2052c05500061084931800b0006108459a8be9014a2cfc5a187670d9a02060058b0525362c7416386b30c66000c480919905fa055498f8007979a2ce2001c0550006001c0758301167a002c00386db002a000c59a8887153635fc0408b41246e2ce4068c7f901a1031e36f890d0ff2031a075ce6d1d361fe47a382851f7503464868e6d1d3623547a3863b050a0a042a18a6110ce114c4168f1b00763c04621408180061b7c0038081121a031e25687c281031fe4001400780160c0400a8003160a2d240638b1d058e001c0408b35082e223c8a78967113e34ec1c38887221e0d02040c30100162c145a480c7163a001c80b8b3d002a000c4438a9b1972020432888e510121edc0c887f90f1219bc4224081818e2c741808b3d1692002c5828015110e2a6c65c8fa5154630a454e89551a52001c0fd82c7202e000c2c187f90f12020446b8b41070e1d84153935b05ee255c5e981a9194e27fc82e871f16861b2440581e11c35031e1808b3d1692002c58280030ff203445a080c7166a331c3908fbb10f61b8456780fd168637dc59c8a9b1972280a063c301000603445a087f9167a2d2400580150ec23a3454d8cb9018e1f3c673831510120ecc5a1901114aa1b8460d84191525031e180800301a22d0459e8e8d153632e45518c290ec21fe45a4800b160a00542c180c711ae2b5c5a1962918364d6c70d896f1c4a0a6c0a6841912ae10ac07540fd931e06c48a78a43113503ae53180e38592293a068c91d000502063b887f90cde394c25686df111e160c46b88ef050a055409387c5150620742df93a514d61d52001c00300a900e615f94c280072cfc040800b0072000c58286db163a2d0480b82c70eb61b2c23681108103000c05b80810006028607e88f1089e29e447f844d2a2a167a040c00b060200e40018b050db6243446f8cf9104a4fbc28e906918ae2ce400a8887153a1acc2a68a17058e2c7201cd48b0005009e0d792e880072d2402a80030072002c1808015004e02047098b05167e2c7473780d11582346c4428df70eb60282068cb1d058e2cf445685a311ca20240688b410eb61b2c591844481a3327c76884472246541c0578e311bf2174405680191fad020601c80270b46002c18080150006160c040857900c2034443888af0fd2061c5818b2911ae2cac1c390da81a3038c01c802700160c0400a800301a22b0468d8885160a2cfc58e8df70eb639bc050cacf01422d02068c6210c96160c52884090b4615e404088e907662fcc21b80d122961654a95804a81c700e401385830b4615e400585bf21ae447a013c00b06020054001803908b6221c54e8a9b197235fc01388ad160a1c6c0e98b3f167a0a7c58e8b39058e0edc91a854d228a285c4ab86cb13de0f62013c0030a12002c1808015110e2a746948003153632e42c18d3b160a00e46bf802711d22cfc0688b410d961fa446b83871ab22c7459c82c71a6e17b47768d0d0aa206bc49240d1984e29e404ec4c10f81009e180800b0d6634ec47488e509920ecc4048b1d167239bc8508e951e79000e5a4805500160c0400a8ca9013a03443288039000606c460d85a3115a002c67388e50766202401388f9020a05e2013c1b11836168c00582db1dae0df40d28365004e038c3788b8d257d038e8478c9e80070274456800b0602005401c845b0b96221c54d8cb90e36074c59e800301c604140bc87e911ae306c1d184130a7a05f413c857c8007221c54d8d7f19722a7450a835301d62ce414f88e31afe32e450a88ad0a9a3e7c3ea8d1512ae27bc00192a90e4e1cbcad689590db1000e00183d5205103ae14f88e316162c545018811115a15343a48003094a40a204ec0390016160c0638105013a168c52881690af102761808039018e002c00a809d110e0b6c07583b32b4904162de848f0af2306c04290f281d7031c2c1800b01d6306c1d18413091e15f488f936506a903ae2c190f301f20dfa063c5830fd2031c46b40d186022cf2063c2ef183502762c1800b0c9616fc07c90f30742306c20980c680732d2402a80d1115a00e404e800b060222dc00a8e13167a2c1459f8b1d166a1f843b382c7286a2a7454d8aa50f9e1f8c52d8d291972293440490c901d61e6c0828bfd16822c8c51786cb28e21f9471a410583de04aa075c3b71536) (ReplayFast.packedGroup 6 0x304c5b38ebd11ca1d8c3b08ac115de2d2c68d8457002a221a083c0a50ca222b416d80b50ff201fc21080031ca61dc436f8abb0c5200544438a9b1972339c47283b310124f3409f40a5968602943698213016a2d0443986c90ff201fc2108e5315763b140d483ed002a221c54e8cc31a52158c2fb88d7070e278458240a5969202d403f8421020e05f41198015110e2a6c65c80a50992192caf980b50ff21e2411d887b14f21c7420783e1063a1634065423b816a1fe4287878902fa0294877887d0dc608b4adf82510b6216ec12c886505823c2c016856d11ad029687782db1dae1b8c11685b7014a1c5431083bb2a61029605288cb0c5908ce05a817d00fe108400182d31d8a0d3c11682330476192c31084c91582346c443832f05ea07ac194423b9d8a08b41a790ef0ff2167c2cc82e70f0e056c238862f0e4a0c0c0e7862b11ad08ce1cf862c82fb392c34d8a790ac202bc67b4107842602d403f8421046605f400a8106846b2cf459c9357168105f605a8213046601fc210817d1a762ce45a084c90a8a3aec5608b351a36056c852888282fb0b4c10980b50ff201fc21080031d564d3c2fb858d0ada1adc016805305ea073c44391ef13362a7454d80610766330c65c8e3b02f908ce03f84210dbe3b1400a8887153624745b0421b901240f20d9c5f70b1a15b42b18565005a098427740b580aa02d45a441a784a6017c31041a58a9615245518c29153a296c4a3925513d642b463781ba82771b343eb81b2816b01fc2108003046a02d445681a5166e2cf45a18b3f03a2151c94e888320061b349068b41110e2bac19780150436339c5608abf158a128450e89df142a25545268563010243c41ac85db0d3e1a8437f839f094614ac09d8b1d141a467c0d3421b876653ca0fbc5db0d3e0f3c251846308f1069605a88ad046a01fc2108003153a2a6c5528cc3142a32e45268fe3166e2cf45a18b3f03a20a44600869f04c613fa05ac23500fe108405a8b43167e2d0454f896e816b01fc2108b3f016a1f84906888704662baa05acb3f16861b3456b807f167a000c59b823508422a7454d8aa5197229342ec88e51fc60ecc4048811007e2ce40fb821b002a39bc0d281ef0ece536c59a403f99723f8c6bf8cc30a8a4254899917f142e411c5e98d7b059e0b3401f8eef079a13fc05a86a483ef08d403f84211156176447283b31012092431081f7048e0b7475c916684370b4c10d887d048e18820d9c1b30e0908ce1978233002908d603f8e1300fe1084001821d0cb6197411a9581166e2b5c5a18b3f1682202c3ad8e1f196e2a745518a9b12aa30a465c95cb2c520a6c36e8d7b0c460d7c11d912d142d094e9b380a703b63b0c2cf4235846a087432d864b00fe10840018b3715ae2d0c59f86cd04a600544438a9d1536255465c82751d96016412483211a6e15249874275966e00544438a9b153a34a45828b3f16861b3432e865b0c96204c5e9805904920c84a1a82c7225a01d40d78e1c84a701fc001821a8493016458e423580fe34ea119c1ef06f1087603f8b3c84373864169845d10f9085e28b923a836f15b43ae41a5960a2cdc4418a9b19722a7469488af1f4a50d41638ea50c7201d486581b71c3905e6948858d0ada506a052d48f0cea163467d407f80aa2d2403f821302f250c448d81a52536029459f8b41163a2c14000875b0d964ecc1638a9d06e2296c6618d290c72418c0db81b51d4a151c2a290ad128e2bac2978b3914ca0a8c2998f69221106960d2807e82f31fa448d81790d0d084e0018b36841b0fdc1f786a9128d001e20f86d30a8e10c400395d50626198c866414b829626fa072d1b70eb6380c2a386cd01ca1c1c2b38563023a1b3492a8ddd08660f72072c3f5207e24a407286051e520d620f2ce0315623a94702416f859640fc758870680ff01fc5a440cd836a22c42a386cd111230d454e82c90596296c6618ab10e0e05fc81f407f80fe4a6c48d87f90d0e000c59b854702de2d045a186d328620c8454d8b1d160a0b1c00088891c6e1d845758b35221a0b0415f85410a0a3d1441e88d90a4250f4785407f800601fcac080cd25362cdc5a18b3f1682151c3ad943100020c8464241e1849e17ba0eccb750eb62dda0bfc5470c0a51820bed22316ed033648d852f02fe50c403f958100064a6c3598b37167e2d045828b1d00022ce43ad82c7111215148c9407f80064a6c35980cd00fe1384a188b3716862cfc5828b1d00022cd436682c717c101fe066929b0d66000ca188b3716862cfc5828b1d00022ce42a386cd06420b1c3308a9b186a1c0403f867f15d601bc212817d1669033648d852f02fe4a6ca1886b3000603348108aeb166e2d0c59f8b05163a2ce41638545186903360f7877d0a5e246c46780cd0a82210c42c923b0eaa1ba469e41b1a47607bc404832d01260faa0d0c79510c105e6a1887e912364a6c3708c9b119e06847a181791e8906963f4881d0dce1f240d0c91b206a08747ab417f8a661efa0bece99159d05e614292110f9a2924261416f8ff2246c3b886df1f962aea096cb690d9a2d92066c91b0a5e234c4678be9025a1a2c361855f019905ae07f855f0b7d05a62998ed7045a16620adc78f19ae073497e81311a4a33ec4bc408f865e1dd436f808f20420bd49498b8300522b0a082c53b082a04120aac14d148d)) (q (ReplayFast.packedGroup 6 0xa64838028824716d424c410f915a074a083c3e50ead02d631080b481cf17dc2df40d1a30a35ea060c4c1021102d63dd85bf01fe00ea052cb9d16ae114486740a1982a11046fc409f93ae048a04ccacb15ce48b4583402396121514585401f8a8e3ee2005c01108be03040b6809517d5000e011800b1d3639b409a80b7003e1b6c001825b08da17343008f4280f71d845a5402380aa007c03d8015013203f454e8a9b1afe008c59f800b003e2c1466186db02fe151c05b846d11be3bec300864b0d66285c16386b105961ea459585f9180210d480440238006002c46d802308da340a011c099000635cc03d801f002a03f454d800b160a02dc2368b690c02008c5904099967e000c0058099003e01ec00a8b05121a02dc41285c71d16034453b888915362d0c0ea8b1c8133236c0508d02811f434436b8a16810301a417d86f70df901ee12d800a807b0cf4169830b007a5c82029c64f0ca500fe33e925d27de539a01ec0610352159452f8c6c803f015400580b7001611b400f402b867a073422493672c69007e015803d05a6002c92d801f007e24046bb88df1e3e1fe45f6909f0f620b0c0fc83c1078646f201fc2d3001600ac4438883065e1d64956803f05ea027c95c403f99ae4bf40ad813117d2243482d909e803f084c001800b11b6340c015801f007a1bcc36d8a9d1536330c6bf803f12022d0c59c8b41163a527474d88df151e17dc638864b059e0b342b184cb2baa1ca4839403f954a293454d8d7f153a285466182130006002c46d8d030056007c359925b0db6014c2fc8565163a34ec59c803f21cd014e1098a9d153635fc5518c29154a000c00588db1a0600ac00f803d24b61b6c5c98b7317222c9c6468a8f059e014c57a8763000e2d444868e9b1cda1fe43c38d771eaa13b46384053803e002c92d8b27153a000c46d8d030db62e4c5c88a8f059a2dcc54d8d7f154630a40fd815b02b208c45a8807b101e10c4331892b0625007e169800b24b6000c1cf83bf003e26bc6a0815700a6266c0cb82a915560cb201ec02b0ff200f203fc2d3067a4572015c00b016e00aa01fc6a106b230ec695402b80562cfa01ec00b121a3c7c2d985f527dd00ae0059431005611b401f86b3042600f45a1403f85ca0f14017403d8006002c36d88df0c96236c2368d03121a52742fb8b1d167200f459e86cd1aee3c7c169803f144e299c909809300fe2d046f193b313ee2cd4197880921460c9c5f485cd078613b40d082c280ff2cf4005890d0db6171c0688aeb17722cd201fcb1d0d9a000c00588db1a06243436d8a5b198628544aa8a171be2158c6ef85dd0bb60b3c1668b3507ea1eb407384a3124a03445e9880f168100f63668a9d1536330c50a8a171afe493404085630aca17742ed82cf1f3a062c1fd810f01ce41443eb848b101e3282015c2d30016000c1cf83bf003e1892005c05500162d22014c5f90051002e047800300fe1084005802b002a221c3cd8b3d166e0744014402b80aa2d24005808f0fd21e6c03f842100062cdc59e81d10052220c443875900562cfc37082570e3a15a49a784f10d6d00ae94e920d168244c457540298ca2151c4568a9d15362a941318cc3142a32e49e08a4d014a158c2ed8fe302420f3c826400b811e002c6b8817d0dc21fa453c87990982208c3e6926522d61e9482e400b80aa023c03f8421000605f459b8b49167a2cfc58e88af03222d0470f8a9b19723e94153800b002a2c1416381068017000c03f8421011e05f458e819116821b2c70f8aa318521d6c5a488af153632e480f8aa5149a2a7459e8b370fd20b4c005832f00520ecc01588e5007e202459c8799034e324c17a402b8766238c740402980160cbc169808f02f201fc210817d163a06445a08e1f154630a43ad8b49115e1fa4ab9864b1a7606b40d3858d0ada232c61682f480170b4c047817d163a2d2403f8b3d0842000c0c88b411c3e2a6c65c8fa5054e1b2c5518c290eb622bc80f895713de2f4c5528a4d153a330c59b87e900520ecc01588e5007e202459c8799034e3f8456780ad0c1e0c9c196833d03b62bac6a280b5084a44b42cf81b3001500ae1d982d31a76238c0db402985a6000c03f8421011e05f458e819116821b2c70f8aa318521d6c5a488af153632e480f8b3d1f4a2cdc3f488e72ae620243258d3b0f3206b40d385f70b1a15b47f0802d015a00f42cf859904a210941738f3f0e1a076c4328cd304fe2bac14a83f52199002e3f48099097200ac0be800b23860aa4a32400b813212e4015802905a61e6400591c30dde0a3c92941b7aaa6076c7f0887d065a1bb405641ad836e02620c8d1310eca39ba0bec7e905ae05f42b682ee82fb1a3416d8c1b06fe0e0c1de824d007600b425f858d0ead04fe1c3898c820f1b2c3ad8887153632e454e935b0c7247243d740b5837606b497a408f811e0152052c60b1db9023e5a48107014a02d43fc807f0842000c59b8547043a19442fc813f1106221c00a8b43011e1ddc5a08ac1213a1d8c50e90bf08d62baa047c2d3065e023c8ae8b350eda2baa09fc547153a2a6c6618cb90ac61a140c841079692029405a86f300fe1084083813f043a2d0c2fc86510a8e22b40be8ac1157e2b1450e8d1b142a29342b181f7110505f618a8b40827f247405a4107814a22b405a807f0842000c5b18651020e) (q (ReplayFast.packedGroup 6 0x15459b800b002a2cfc0058111160a000c1dc809100d21d9c59a4069910e2a746618d2919e249040348875010104460058015166e2cfc001800b0772221c54e8d2919e2330c582816f012249040888081048601a20b7c1790006002c1dc8887153a34a46788cc3160a024423f92412ee2061c0b7808118e905be0bc80030772221c54e8cc3030e33c4989924105920b2c81f971c80d305e44438a9d0c7201a2088c1790006221c54e8cf126264904661887510ee0b241658111207e1d6cb7a8562810321cc36886cf112202020b6c1791c41002e005805482b718545e7415982f2205c65a411182f2296c6618cf10c72285c4b4931302dd039e0bc810b1f520e547da853314fe0b5c073401382f21d6c4818883154630a454d8cb9267e407c54e8cf112d227e4218806b0a9e15446a2887702063c8c4a981fd219a01c44a083350025040e0bc866b2ae605247a7400b80162cda066c17912b24cfc4818cf112d247e40108a150cc23ea490a89471e4640a449083d50b1d009e2a78551004d01c60bc839514fe04746404027804a251c4f4892107fe009a035c1790eb6240c4418aa318522a6c65c933f203e2a7467889691afe34a43d78959212a0b2c6508f230b161dac77781b5066601aa005c00302f2002c03886db160a02dc2a39581019a2e8430197710222277c55988c3071a040a088c003160a0b1c081c00916510336005824300e202dc048977100162c1436d8603168200044448a9d198605fc8dd409f81f23ed416b409982f2220c54e8cc30a8a4c4454d8d7f26ea10c45518c291a5233c47f783352e0202541f7892117aa251c27a829c80e301c459f40778a6616a42a086bf211a16fa038cb050002002c048824302f2000c0388bab0d964ecc54e8639071601a2038c179120631dc54e863916821b2c034c17911062a74678896914b63fbc9138947215a1ebc165903f1b424ba2011c1031105002e02a8045166e008c000809f001601c4891807714ee222454e8069004203340118001001601c4891809f00ee29dc4448a9d00d200846948a5b224601dc8498b1f2c4a5d146154069800605e46948cc314b62e845ad8ceb0c7201a203bc81d0efa075c3cb875e80d3000c57f930921aa42c4637911d07e2278426f827300d101c604c80710046000404f913114ee222454e802100ee03368498b2880ef008c03880010132027c8988a7711122a740108a5b001601dc4818b7f0c3a2c047fe88b9216101de0bc913114ee222454e8a5b103a02cc8c080cd0fa23ed455781750a620e1c03b8b1f2c4a444204cc0a5013d01c600180230002027c5be967b00062e843cd913102862bfc9848889153a296c6618d29014a2d6c6678c6f222201c493c811104e64312011c00316322c6c4818b11013e002c0598099153a460401180cf8a66376a011c02300062c6458d890319e202cc8c080031632240c40e80a5160e09dc2fb80cd0fa23ed47c88175070e01dcba240cd8f320f5a052c81d0dce3fe422083d6813f2c14000800b016602942d680cd2ee2027c5d18903110e450c54e8b292302033a04fc00b160a000405280cd00ea027a081d181153903360018bb7175e01d406640d38a661662066c17900062e842d6814315fe05b40668b31019f14cc06940a582f20244bb88b05001602cc0528b9d17462dd44818545090e221c5578a9d15360e4c1ca8cf112aa460465c8d7f18c22fec4a384bd1d4d02960489771160a002c05280cf02f22d241a181ef1206040c5579101077a5d12067d77114ee222454e8a5b1ca2425c55040a58016022c04fc17d1206221c54e8a5b16863bf4575408b8686022a04ccb111106221c9068767065e2b9c0458b068017002c022c9150525002e02a800300161a64270804501322d945b78ad316da2d2c4818df70ece2a74285802116d2424c590409989c20264898809f14ee222454e90930006029459480211741029652d80a5004258945748acd163e39a492540a580062b8c5ad8bb515fd02662708b49167e02644819771014a2b7c12e8ad0814b05e4bb88903066a37dc5578a9d07260e5452d8cc319e202947748ea7019e251a04cc17900062ebc5718b5b066a01bc3b3867f02da2a745988cc30bc214cc02c40458006002c27085810e4e1a6458c8b1116362c245658b0712061d9c1fd8883153a2a8c52d8cc313f229f40ac91310dce20745738099008a490c21284fd141a3c5c71889eb223610ec1e580ac82b3000c5888b192ee20c6c6f840cf910e2a746948cc300de493c85685670bc6056a005c69900aa2cdc0018159160a0e2c5a48001110e2a74898809100420d44005881d0dce1dec7fc8427279a11040fa842314f202a4067832682b3000c1c58b05166e00044438a9d19e22cfc661809124822b3c59c8b431a0e1514366815a8123000c5a3400b800605e404f92cb120629dc4418aa512ea2a6c6bf8cb9153a34a46618fef01222bdc56d8b7516a601bc6838545212a44ac1f7800a8123000c0bc92cb120629dc7f7809f11062a6c6bf8cb9154624e454e8cf1198605642348969112202440da8947212a345462c895282fb000c5db8ba316021f645d8415b82f2056c6f482c9059640fa0bcc003068905b63668889153a296c694863903ca418a0adc06f0e0105664fd81b51cd1055e483865b10223ada09ac6630be5) (ReplayFast.packedGroup 6 0x197475b88e912de2d0c58e88090766051412093dd05b601c403580e715d6027c198837f145a0dec05a407182f2000c0108b1d05b6285c03880e3013e0f2c62f82e281cf05e42a985fd0952177a035c877080601ac7c640d18b5e1fac177407182f217f4981406b836a064c4c989a707a22482009c6cb0eb62dcc009806b10ee01c2050c621012f12fc08440278062009c5a08091000602dc582800901421b52009c179110a2a748fc8cf112d2004a013c0030122009c005838b01a22d240bc875b110a2a6c65c8a9d0d32156404b8527160a00842858b1d168605ac04f85bf0b92192c2aa84c111d200ec60a85aa812f05e43ad8885153632e45518c290d96407c54e8a5b19e203346bf86990ab203245828b1d0a16025c7d48b4316723c8c09c866728fe4f74198836c81a300c45a040cd82f21f7c45f826f0e0903260bc875b18ee2a6c65c8aa318522a74481809d07224b1a04ec17919e2240c2e7875b0d96407c8fc8f23211248aa013c0270073000c1c54027969202445828039006207c454e9479153632e45518c291272002c5a0802715d605e400185a123f2056467889690042296c0da8e6b13261f441f68b1d01ce00545fd8139136251fc15c8bbf040e0db40ed83bb019215ea013c17923f233c44b486990ab22bac0da8f491672004e3658013004e01aa04bc1790d96153450b82cb0199010606892148073024401886990016156401c8041120605f2020d7712b0251e40f88e33153a142c57d403982f25dc4018947916362c4c58a8ae727e2240c63b95531d6e067c54e8a9b03be077452d8cf112aa32e4a338a3d1f2231547658357140900c60018031077200e40188901052500e6001838b006302440208039006101060188091016e1d4cbb88de70aed00e66f386db016e0672018cb49167e000c0188041160a0244075834d028644c4005809d0ab2025c3be81ef02c653f40d580390075025e0bc9771012e1d9c0b292dc82872c14443813d953a02860108b1c813b05e42ac845b02fe221c54e8021163a025c373881d014202743e88fb5155e16943ab80f9070e1ef204ec09d103a1b9c15a8793068e2efc2d285bf2dd627c4b2b409782f2221c54e8cf112d22a945268a9b1afe296cbb88ea7155e0e5459c8b3d1686025c6ae86cd1fca1c2409e894681d7002c0cb81430a4e05aca7e80eb0b42089a0a1c1430015065eba2913102f25dda0b1c2db01fe02bc2b083bd248a058a0a1d1310efa16d42a091cd0a4e05aca7e87970b6e0e9a075c77d247642843cb86e923521952018cb3f000605e40058041160a1c9c2ac8197069a02440d680eb028629dc44281a125ba2a745518a9b154a2abc308861314b634a449c8cb9149a0e4c5758947036a385462c8e33150243ac01889a71289050e0a18d3922462acc3648d1b1c6637dc56440eb910e2a7467880eb1dc2059659c8b3d0c2205920d6c7d12ee21b9c40e87c90f8e069c3bd93db158e11ca0d3c7c9075a218c15082c2832f1a64582800b0ab202440cb847d034305e444292dd153a296c6788969117e2bac8e08f32832f1f44bb886e7103a1e6486141918dce2074040c7c90ef615040408865024a4f5a0bfc77d1a723b442238c9f18f20abc310416faa0e34e20b2c1790ece221c54e8cf1117e3b8408f8969153635fc65c8d2914b63ccc4a3894b0cae352c07181650e0a29b417d416582f23e9c69f829f035e385c84a89d481d705e44438a9d19e222fc770811f12d22a945268a9b1afe32e452d80eb0ed22bc457a80971aba251c4f5813d0e1221cc36792a8827b05e40d786f705d6385c50b40eb82f2221c54e8cf1117e3b8408f896914b603ac57881b5238246b47ae40eb82f2221c54e8cf1117e3b844b48aa5149a2a6c6bf8cb914b6025c858870315ea21cc6ae8d3f1f4e425414f89d4812f047c26d8f331296195c4f2872914dd010659f8b49110e000c0488041160a2a7454d8aa519e229343be80eb069a30e40ce87d1103a2184292809681d71a640058559027a03ac2d08165166a2d0c3b3850a82cb1df48d8881d12d6075c3cb9121234602ac2cc413d99e205e44b48fa91afe32e40b288bd1672181c09e854d24da48543ea8f7682cb1f4c09ec727027a2ce20a1c179030e34e42d18c9f1d4e395c2fb8578827b05e46bf8cb90a9a19849368d15212a3f8c54340eb8efa16d42a091cd02ca05fc075404180822cfa08dcd7f197215340b787d5242901065a48b050016065c020847d0e4e1564575817925ba18244428a9d14b6181c6788969129627944a789b313322a6c65c8aa3127234a40c840418006065c582814315fe4c242408885027a21cc43a8d670d9a1b443678a9d080628544f181a10006050c4428a9b19722a744e48aff023601020d0c1790006136c26783f90bb62d6c330818716f9046e001838921262cc2020c1790236253c4a389a913a624841cc804110fe0dac4738299047d065e582800b0ab2024423e872702f21f7c3ee8885153a33c47d4894b13ca253c4d98999153632e455189391a52296c5758191836a316415c820703c600142f286d1201a0ffc38341238ef61504091417f993e02aca7e416f9972023c8cf926c8223047c3828a6504de26aa047c1791afe32e42a6921524da42548e9829f150d02062a0877b10c101a60bc8547011d00560bc89608017))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec13c80988287175404f87890285067e2ea8b37013e1e1c443814382860526346803b0abe05cc051824a82872a746618b39159e1a0c68340f18a8203c209ec7e7013e1b8401c85330b7e04242fb85310d2e13043c9824d182a202428d8385070e0ecc8d98090822b1d84369829502a9035e0608054815f14cc3bc80cb258a13042cf80af1a3202b204dc055169200e4010800b0562030417b8887154630a417c809b02fe058c0a782330f1a067a04dc2f9056200e404d82f7110e0d4c5a080d701e71d8c3b08aec81af2a6c65c8aa31852045415a8b428137149c01c8887153632e417c80d71aa603e404d85be81af1e24293816b0f161a04337864b0aaa16dc0d5803b01ae202438b40c18072221c582813d0121008602a8021167900a68c08b0880432d24048802900421c9c21081bb110d01660618b388043002c01480210dbe3b5c21095f280432d242108029018202444438a9d00161b7c0108059160a221c54e8021001644c44438a9b1afe32e454e8cf10ee21b7c6a182db17860524a7e8f4b0a2203fc8f04059a516188402c402199e207c4582860d004103065a48091001600a425686df063a1694447842101e6221c54d8cb9028603041d240f3801612b436f831d0b4a1dc407941ad9c72251c30380e281e7367c945862101e600ea0a4cec7043a3e9c32b81ad101225242f381491f0906ee2fe8aa5149a2a6c65c8d1b0ca206ac12e826303762a1c15f849c827f099452190e880df180c2a38e59230100a602a8b49167a04fc14b8421166e0244443800b0de646545828a9d19e21834288838704e62a6c65c8aa5149a06ec1318cc312aa0d4c92c92751682030c59c8029168658a4369880b062a07fa014caa5149a2a74661879b005249ec04f84d909ba301434f856b0c9601840378109159e130460a925e852f108415c8421110e2a746788b050042024430681f08043064c0108b2083ff47b40ff8d7b0a9227f414b824085732c3c0be8731164d04fe09f805483ff14540ff82fc827f2d24210813f1cde002c58e82b9110e2a6c59e8cb90842087c060c19d0842030215ccb3d084204fc7378b1d0016221c0ce8421153632e406080910842059c54d8cb9153a33c432885fd03562d0c9f882631291059e16d8ed72af21b8c116804b0cb1026e325809a81832f2c40481ab0342192c32883b3013e03040b34117822e3dfa11ac5a5005908162fe87731efd04fe5828b490122108409f8887153632e454e819d001600841028cb908421a7410f420583ee2fbc102421f846a2d0a102cc8303ed04fe582809116921084005819d040a221c54e8cf10e622c7416d8d71167a04fc20c8411043e1f446a98f7f05fd087e16d87890ce2483c05682c1005a5bac939413f8f120b6c6b88887153632e454e8cf10e6204fc3e88d5303aa3dfc07c935d2c5104fe4438a9b197219c433787250352072c09f8ce70ca217f412e82b8840b1e2420b85a31a161fbc6a9820522de00b48bc821f1df10c06246849117f50bfe07c85a5021904fe2db813f0b4a16bc016413f8afa1e2c0308621027e0bfa17ecef7128d0556911896f02aa386a005c00b00a9086648a821885f3149c063c16b013e1de406342f78b42149c29981371bb6032c03b92c4836f3f540db41798cce068a0abc17902ad08360bc820c81cb05e407242eb82f21aa2097c1790f65049e0bc81268007000c09742e782f21222171c1790bd50b6600185d285af05e4ab9400980060022026c00300990afe0bc8a4a84c705e413142bb8006125a15cc179104109160bc8244856b05e426842af82f23aa2154c17924990a960bc92dc854705e41ed42a182f2464214cc00329410a560bc901e852305e484a428f8006510a146c179179909fe0bc86b884fb000c64b427b82f23182080c179020109e60bc907484eb000c241426182f229fa12ec1791fc5096e0018cc084af000c675425382f21b02124c17916f1091e00194408487000c730424182f237fa11fc179262508ee0018c8a8467000cb05423180060dda113c0032d3d08760019754842705e475b420780065bd20fcc1792e2507de0018e2283e305e425541e5800657a20f1c1792755076e0bc947283af05e433441d582f22aba0e9c1790df107460bc8d82837705e487041b782f226b20dac17913bd06ce0bc89b4835f05e450b41ad82f234fa0d5c17911c906860bc88e6833f000c5d7419d80060d320cbc0030675064e0018b6c82ff000c5d4417d80062e5a0b2c003176d058e0018b5a829f000c5be41458006192209cc17906cd040e0bc836881d7000c1d740e780062e82071c1791179037e0bc87aa80e305e445f403182f2230a013c7df12ed002e0058b3e8027149c065400b800605e4018802700261b6c005814f17522e442fe80b71e09002e005802700d7000c1dc40258006037a005c003002602dc3ad8b050db6009c0058559110a2a745a38cf12ee23dfc2858b92802700c45a0802700162d2458280032e0a2d1c0bc875b110a2a6c65c8aa318521b2c80f8aa5149a2a746788a5b0ab203348fc806b002a481401280130cba1a9459c8103232d00960358559004901ae3ad8885153a33c428a8b3c804b2cf40bc80030eb6221454e8cf10d96296c06691f9004a281c4a789a91296259454d8cb9154630a400a89470042056480f8a151a52) (ReplayFast.packedGroup 6 0x6fca1583c882eb066c5d54165963a05945a48b4101922cfa0b2c1650002168429385752e7e14cc0098077216505c629991650d2905ae2d783d282cb054c048415f8bfa19020a9c42116822cfc58e8b49167a1d6c9a28a9d15462a6c6788c291972173c010415185ca000209fc44b17f1041629487f1020904f629986970eba1e0207fc3b702f1035e7bf80e30c062d8a060c16b0ef200ea005c66b076e068a000c0550002002a04ec09d01570e44304974e80af079c6d9404d8fce51fc432402199e245ec7d280148017015402b804d00422454412800b0dbe1dc48cd889711ed013e41285e70ee21b7c48a884b122e26dc274866d27dd01360488021160a02dc36d800b01ae013c02680fe809f035c055805700422c1405b86db0016002409e80c1009d04f600f8b4116862c7457582c71c6d035e055805700422c1405b800b05621b6c004804f96822d0c59c8b1d166a1b4c163804e815702440108057122a088458286db0156035a083c54102ee041c0a9945681af035c07fcb37163a274456740d784320082055c02100ae245469840858bfa2d8a037c7870b46263c20b8d0b0266126429e82d880af008405b800900d6221c54e81b90121013e3b0828c8053004410240218042015c0378085001600e406b82db0052013c055835116920154863944715360ecc6bf872a81570b6c3b886df1a862f0c7a581b11691013e00f82ed029e2c2c56a8b5f0c064cda014c0d7007201bc010805700161dc404280b3009e2d2402a800b218e2a7454d8cb91afe00a40a7926d04363e7a014c19f0051019ea7e94dc809f1b7c6a18bc306863d2c7e84037835a046c59c40218016015c03787710dbe0084027806705b602ac1de803706a20eac19390bd082202a201bc037111e12b43b886df063a350c0f7873f0c6a05c4196815f247902ae005806f0dbe008402b804f00ce0c943b8909305b600e4256808529fa00ec3a887b70bce14e40fa844b208a42f48e3802d0d7a003cb7587d12cae024c18f8381070e2d24055819705da01c47c9921a8157431c0ea8a9b170e053a033c00b00de223c02b80210ee200e425686df01560c746a18bc30c6a202441394fd0e7e58440b8887d0fa248f42be8dbf058a192c03081a900ce2b0458281ab080a0592033c9bb1a360bec16f404f8ee2223c36f85b9009e19bc87684fb17f21b94033817327d502ae3b886df21de21f44be90bc80af0154005802100de021402b8039160a221c54e8039027e024202dc3bd2491015e3b886df0b4246c402b867b0b32054405581990ee21b7c87680ff10a9015e72587710f0a3e5ca7e85a123621b7c02b805b19563b6c2cc86ab208903c64818de70a2101be02a808500de03c45a4809b96822ce404d8b3481e30214010800b160a00e404882b1033d03063c385410b8603c474c80170686147c9178f07005a05d429a406f960a01bc01c8085033e0242037c021027a01ba058c7d1054901be5a48b05168205ec06080d7010a0084005809101e600e40dd8c77153a02c40378b3681630d4c0588143959e2cd457581431c9102c62d087e728fe07145df8cab235e02c4b7541bb807202cc0dd8b37166a1d8401141c58dc251fc78841bb8b5a1dbc02782db1ce2436405380991ae209648d186ab0d5a4f8a0bdc0c100720214010809102f6067e4438a9d027f04fc59b417b8016168404c86310c6a0c7411686a681832c14010800b00720214060809102f6180c2a39337159d05ee1588b3681832d04048800b004202140f082b101ae2cdc06090a518ed030601c8353153a2a8c54d8cf1185232e49fd8aeb0fa20ad45a186e1018251fcb0941699daa00440ef820b0e7504fe66192f123cd04f62d09164824f354c3c4831d0dc2429a083c67b0b521b1207fc63518c903e64818c77054a09845518a9b072230a465c82a7124d03063c38d6a81371d8449d931c813319dc38c408580aa002c04c87710dbe008406080850136157c07f80f902d6042429381da81f303fc2af8037001615040b585290a621a5c6a9810901f200640c8825f098903e63b882c1039621247798724813702143b894fd013603e429385310d2e354c0cf81c5007503e604d94fd03761dc436f85390aaa04f42df84ad01f24114016409ba9fa1dc436f854102d21504a7e87710dbe026c00c825f239604fc822802d01f21d5c09385be8137223ca7e809b007607b40bd87e71aa61fec083409ba8de155425d81e90e2902163b886df010a026c2af80ff03a205ac08481db8a621a3a0e8c17301fe157c2a085c305561afc60a8697077a28b204dc08529fa026c0cf81ba838b0af443186bb10c906eea7e86df0ee23efa0cfc7710dbe14e42aa813d02d3411434b413d8dbe16fc06580f90d1d026e2a085c30556026a093c5550989026e36f828b0ee21b7c21e8646810b12b429385b9009e15e48768df3010a071204cc05516922c1406b8353013600e404c813d1682024459b8b391686151424388870da6202c0e88a9d15462a6c0ed8cf1185232e46bf82c9059608fc77b8127128e1d0439e413d9682026401c80d706a604f4443814395462a6c6148cb9022b2cd408a8b42827b00842d4800b02d2035a04ccb410042002c06b813d0072026c04885d5013e2cdc0cf8887153a2a8c54d8c29028605245758763166a2ce456784310a8a)) (q (ReplayFast.packedGroup 6 0x4bcc0f28131210a00b49f782c1105614dc07b402b922a03c404a80be8053001c034800116821d8485281c11669001e00880b7005200ac04a80070052014c00880b700561a6436d8b4111122a6c6bf8aa3185227e45a18aeb16722cd456793ff086232348c28ed480a7004405b8007005200ac03482b1012a004436d8b1d1682222454e8cc3153635fc5518c2919e2007c59b86030aca2d0c5758b39159e47b49ff8c8d230a01b403282cd01d100ae00886db168201ac4428a9d19e22d0c59e8b3909221b4c08b4029802200a410c8011000e00a406980b70db62c745a08889153a33c46618a9b16861b4c59b825b166a2b3c2a3856501ca158a014c00700d2004405b86db00d6221454e8aa3154a33c46148975149a2d04029802b163a2b3c59e917b16862bac0148b34805700042ae802a80a701ac4428aa318522a7450a8cf119861bcc05b86db08b61e1c06482a30fa2037c0778b1d166e180c2a385651bd247ac59e856304e62d0c57584dd06024ffc029840081df000436d909f07da4bec59b400780020044082891501de01a405b86db05a620ec1a78d31067e03cc58e8b4111122a7454d8d7f154630a4552801f166e2d0c5758b39166a2a3c1678006820b01a4008800100d602cc36d82d3069e0cfc07980f901ff008c59b40f980020cfc169879d20da021c0e3828f257215f42088bf881e754f400040ef80d20044077891501e300042e185410f0e0b4c1a7833f0e22472c9bd81812556319c14786c681df01a400886db00d6221454e8cf1000201ac3c382d3069e0cfc8e5937b255a319c1c3824723d64b3c51a8b6281cb0fbc03682eb01ca0832074c95307e6039671c817a81bf008c5694029883e4ffc01440d38cf2245408340b1a7fe0392034c011016e1bec0344095800200fc48a822480d3004436d8485009301acbb882110549011e1c88030804303341cb401181222d245a08047004201240088001163a2d0c12d80f90ec604745754011800200842ae8049008e00e45a18aeb10161d8c3e7801105622cf2024c001008e00e401086f30f3635b40248b1d166e2bac12d85470ec609841528c77071e0e4454e8a9b1a3649ec65c853f024203fc15380e906ba01a44ab4049800200846b687e70dc2331c11780118002011c01c8c77153632e40908aa3185227e449c8d1b00422c7404d8aeb166a03fc153861b00662b3c4d98011016205a41358b3d084a1ccc2d08de10425011e5a48b41008e1d8459a80470ec61d6408c809500422bac000804d039a037497e8cd704761c941c3808d01e217dc08640478002034c08c80950072008463b8a9d15462a6c6618cf1139227e465c8d7f01be35b402680f301662c741538b39166a2cdc0eb800b08624dd426b82a11dde00cc4a989470092011c4d4838f05c6040c0c681d481bf31dc54d8cb9154630a454e895519e2330c08c8699012a00e409c8b430992075c40586d31c36488c3358b3713960a6c4998ee90542281c49384a701bd013600085410f0e1b843f3810514e6083c388871f081600b40e3807d0efe03bc01d81250099034e08c86990042160408981390ec21d8c59a80010b52034c11682e915d504e601c8c7715462a6c6148cb9099247c45a1411996922d0404a8021022604643ac876315d6526c00081cd25fa335c0e0823b0e4a0794098808d028a043208ed29901e1046601081131682025458e8b3d16862cdc30680f8812b2d2400080950a4e5cfc010874502e2157401c80bf168203ce4438a9b19722a8c4fc8699163a0a9c59c8aeb159e2cd40eb800b08623b5204acb4916820004010855d033a00e404a8887153632e40fb880910162f2c5a140958042044c04a8759019203ca04ac039004231dc04a8a9d15462a6c6788955185232e42648b4310161b4c7128e1b24460a5459e8b35029a0a6c248842b126600cc4a98a0713520904253818901be1f6c71c917b0479044e37080ae819300047008f6f131d02fe0798b550eda2be2058c15102bd02be7628000812b000420b8d0b131e05ac72e85f7016100860108090802700042938013098212e47e4942c80432d2459f8b41007202bc365875b18ee2a745518a9b14b633c46148cb9019a008458e8b390016005407e8b368043000401c875b18ee2a6c65c86cb154630a414a933f153a296c67880cd154a25d48fc89c9015e2c74064802102f21f4c59c800b17a600544d2839104c217dc08e811302322cf4b9f8acf017e025409c88770b0a07e408181891a8904e66bf89c90d9606bc154818f194204e439a88e30b0d05ee1c7803082cb00042da899e81fb185c1c88510818b05448f5891923cd02be057809080ef033c0bd80770a623ed2057cb3f16922d0401c80fd0d3205943ad8885153a47e458e80c902f25dc40648b370d321d6c4428a9d23f205e43e88a5b0d9633c40668581018a05ec05785f704c22bac59a8391034a09da0bdc5a922ca04dc069947f1f6d0316000875b110a2a7466186cb067a031459a80af07f64bd42fb856b035228fc13040c58b521e542a09165299603120bcc75b110a2a7452d86cb19e2033454d82a500e2519c1c88f3307ea251c2ad82ea81fb02440b280fd153a2a8c54d8c2919722d0459f875b19e20a8c2108b3f16822d243ef8b1d00422cf20b8c5a10a4e05c42bc416582ca02420bbc0010392) (ReplayFast.packedGroup 6 0x75c6788cc3163a2cfc59b85cf054e002c8fc82a1132d01de000808720da1e7414294d6802b000402f85ee80270244000805d05a600e4003832f002601dc04e8b41169200543ac875b0ec22cd42a08b3f01e64bf46b681cd19ae07949799635026200b484281eb058203dc8fb883c802b0004003832f11062a745518a9b185232e400a8d6d039a2d0c8839634802b330c6788b1d167e2ce459b85cf00160a8400a409d800201dc00981fb00ba001c19780b301ba02e4339809c81730004169834f01e502765a0803911062a6c6bf8aa3185227e434c80b916fe2e8c5ae8d0316de10c49ba86cb1bd6326414e814a80ef0004009805d05a6001c1978f2d00ee1e2407992fd039a335c39186e3045a079411d813103d6324c88d802d213e47dc97784752ad501de5a092a300ba2d245a08013007202745a081fb11062a8c614807701732cd40a88883153632e45518c29153a27246788cc314b62c7459f8b370d9631bc53e85cf01fa3f6400a8271211200140c182d7028e508a03bc0770b522d0cba88136802700042ae8b412546000402e8b491682157401c8013013b220c54e8aa3153633c46148cb9163a027459f40138002001c19780d50aba0b4c271852701b22cd40008883153632e455189f9153a1a64003832f163a2cfc59c8acf054e002c8a081d7086207f45a180b90026192c7a740d980020b4c27185b5133e0a1c0f381bf01b20b0411540d580020b4c27185a122ca0a1c0bb830901d60b0411581e703d60db202ec09101aa2d240ce80390232048c87a8007065e0bd409290c10166220c54e8a9b19e232e45a082a303ee1f44404880b168603fc3e387c9034e12e425f805d2a81049659c947911062cf40618b368247001c17a80f902a50466000800705ea10fc02f8643001a47dc7a080a722a648ca06ac091000206741698007065e03540a980f325fa335c1a7872303ca04c40f580eb0582049a080c75b0e5a347a070c1071bdd0356000855d02a5032e0708000815b2864661881903650296369843101262fe49ba8ccd02020f2c51381df03ba0b3c7f8818a80ff2c0419b8ae480eb35cc08840498212032c0948ffe808b000419e81ef29e201d416e801b01aa02b2003c007012100de03f8000806b393400040078002001c7268035023a001c01b86db014a011402440478c12011a01bc0a5006a00e401b8ce1020f5dc452d8b43166a2cfc59b86cd1be100de01a811d0232041c01c80a52ee200d40038727110a0a9454e8a9b0c1233c40388b43163a0e3c59a8037169104660838039006a04740008007014a5dc402482a50b4217dc4018578820f00e40529771006a041c44381d5153a2d0c52d8cf108c2047459f80010bee15643668fe502220fb434c842e820f04640b880a52ee200e401a8a77054a221454e8cf100e2047c5a18a9b19722c741c78b3f16922cf46ae8106823300d408c811d966a1d9c59f41198002001c3be8039014a5dc44428a9d19e201c41c3892c822f18747f5410782ae3e944a38495233e0682064c3870191041658f8b2121f62ca2047cb4b16de023c5af40858c060212077c0010c864d9c0fa8d3526da598a052c0070eca000201ac001000e029401a82f3136d037e12d80e2817b33c412d84608153000436f937a81030004a1584af005900d60008039014a1504003877b09c203a406f80350032221c54e8cc319e2020436f850326f6472c12f8067051600b426280a9003e096c07187d115760fb42b18b3681531a5c2af80bc810300e400380a501be221c54e8cf109c20204bb8846104b62d0c5a481d5023e221c54e8a9b1972255458e838f16722cdc00585451142097440982390489020606f80e900721b9c40e80a904b6038c3e88080815300043bd842703ea1b9c033896b088202a407482d30abe16ec0c885bf2cae04cc7da40358002001c1698039014a15043bd85170b860cfc03383ab006a05cc23280a307663d0406d86bf26da17dc22082ab12d63cd4bb888091e262d2206fc00101d20b4c2a0877b0b6a037c00c81231b520c8c077942b0ae636148fe887d0e8e2192077c0010b6a0b4c2a0877b02ca1bac0fa8f97248a20fc35f88971eb103a600081ef067a0de206fc001111e0b4c3bd808b01bd035e67980d6814b054400380a50db60f140358de701cb01ac61c40a58002067421080070ef602940728887153a2a6c6618cf119720a8c3e880e909aa1b7c03f8abb26f60fb47aa957d08de07dc40485e681d31dec373881d22624f344318aa905850396052819d0842001c3bd8447030e221c54e8cf109aa0a8c36f8bc30fa21cdc3dc40a5833a1084003877b08b6223c0b78887153a2a6c5528cf11972293407280a501d21184bb880711686047c58e838f16922cf469d81f70c2209744088a1081d300043bd86e7103a44c4213896b279a07d422082832dae11dc237857a81cb000444782d30106037e043833f07562a42064c92d00010296210800702de221c54d8cb9153a33c44478ae5159a2b6c56c8ad50016173c6ae917b014a3e9c4a3919f15bd001e003809080d30aec0b140298b3a0002008c00102fa01ac3ca8083002e064c4798e55029d001e00080070eb201a400880bf039a3dc413692fd04761b8c0f2841b213d004601480070eb201a400890f500a7000416981cd0d5e09b466b92fd067a))) (q (q (ReplayFast.packedGroup 6 0xecc1de803b28fe14dc25f8861021217243e8864b18d5005e0008003070e4abc29e8003013e1fac25c82ef10c204242fb88090c963a0a008c151007202cc4418a9d198633c40088b7f174609f4681827505421f7c0e98e3b1122252c02192e08023220c54d8cb90016087c006c0010006027c74283b3077a0b5c01d864b012d002e0008883153a33c40018387255e09fc27387eb0bee0bba003ccc319e20312001c001000e0cbc005800305ea00340e68cd725fa08ec09880eb0502015c008800119ae4bf409892b503ca073411d8789213e014c20d40118c8a0002006c091001602dc59f86db2ee2003400b8b350ece0384008890105262cdc12d929f1681005e000800b0006003405b9771000e2cfc5a186cd05ea1b6c19782f316821d6c00880d3003e2c7459b825b167200f400b8387156605b452e806102564b8a008c00b0db601ac019400d8002002c05b9771000e000c59f8b430d9a0b4c17a832f001a2cd43b3801d012a01aa006c001000e000c00580b716861b3416982f5065e0bcc5a0875b003a2404035803f0a82444c23d82892095000e0a88007001a0044005800300522ce404886db005600bc44080bf078a013c41280df0bce2acc2128a29246a2cf2017c0010056002c05b8007001a0044197800300522ce436d8091166e180c2a382d301662c740118aeb168601ac59a804f168210c436980ad23ce4c44030939f06163f9c95c83870352024c052858b199a1f6c11b8a2704022542015c001000e004459b8003069e0b4c048800b0db60cbc3c391cb255a4dec6338387005e22048f58ab31452011c0158030808f0004169828b27de1bd2018c001000e0034197800b000600a459c82d30db62d0495c87630126484c57a402f8002001c19780030f0e0d3c8e582d326f6319c1c3801100161b6c0488b370c06011413f890101e100a603c80008023000400680031c9a03e2006c00100060c34003832f039a134c00586db0f1235e40488c6517761f4452283ed070e2cdc301803127a62aca001c0070006024400586db065e02dc14c800d166e004448a8d31167200a453b8b1d15d62d0c59f8b350d9a133400b4029800e000c0068011001624546988b390db62cdc2a380b70532024419789b7168251e4ac08aeb16862c7459f801715662ab455b8a5d143a29a40da89dd05520b3c05840178c06151c0238031070e0e3c01482cf059a005c81f86a3146500a600081b7036606a450c81bd0621005e1c782cf059a0d746ee93e48023003400580b70006024436d806b017a2a740088a771105004600080070006003459b800b016e0a6416980910db60cbc173875928f207cc033828b078e1bd2006c001000e000c00580b705320b4c04886db065e021c3ce86fb1522070c99180e526ce0ca45598b39012628a49098b3c800700040068f2d05a6138c001800b0db6007c0fd80b3000e0cbc05b80292b0219cc00880e70326058c0a7817f04ae10c43d08a2714ce089c10a81350b15004600586db2ee22d0459f8b39166e096c9d88b3480070034001800a801b0044035800b0db602dc00b80290ce6220c54e8cc3020e0032014c001104a085a00bc001001602dc008806b05a61e7483680cb03520e1c0f2828f085e10741ef82d10ce6560401780131c6a039a008c00100160bcc03586db002e039c008817f0eb608c200bc001002e001c19787952ad60acc005802905e602dc017824f010601ac36d84d500662acc50e804923ce018402e800105a603ac016831100a2028c2038bf880bb00040a8800b00521b6c041801f010a02dc26a8ab3143a0bcc035802f00660124ac081e323ce010c0fd80b3000e042c039896313860ce2024cb670eb62d92022c88319e61442019c0d7110500760008013264e38d200ac5a1235d004e4418cf300e1003603480e6801700040058007065e0b4c00a803305ea145c00680130ee202a49568045003a012437a843d063e05cc2eb82691aa600b49b6840f157501260008771255a0b4c41391f70bce04fc193404580021dc495685170a82170c03382ab02e6028c9b680da80270004003832f00160054019800d05ea01dc048851701662d2401c82d3008a007453b801311062a74083881d00921bd405d81730146175c19482691f6a07d43cc936c8093155425f8048808b000428b82d3065e1dec2a085c30516019c1d586f502e6028c0b083b301b61afc9b685f708821d3c4b5880905323c4a006c001001639340008015000e0cbc005803301222ce45a482f500720b4c022808720da1e7454881e5051e00340fa8379083a10ba022caeb167a2cfc59b80c3241900ce00082d30efa03a40f794f329e247dc9c5815d216a145ca02401580020b4c0058007065e005417a90ab00be47dc7a080a719ee03ba00ac00101d253cca78804523ee2bca009c00b0e4e240c0828883153a2a6c67880ab23022d7c5a58b65011e046c2e781ac801700e4003805d00260bd45a48015167201dc0488b41214a001c5a08883153632e40eb8d7f154630a44fc8a9d139233c4661832f05ea027486080b30d322c7459b8aeb054e002c0118545054200cc4a68bd3135225fc05c8b3508624dd498881fd1dde26e45fd8203059e0e3c39c8f91031a040a05cc0010f0e15042e191cb009a4dec264802d0c960ada04ecb4128f2220c54e8a9b1972) (ReplayFast.packedGroup 6 0x33c4ac09771003a000c1a982af00260334532811f00d1001e007802b001600944818006804b004400e8b6f16022e8c5d58ae500fe2dfc3018ffd14360d8c36583fd07ea01b40328a9d15462a6c92a8a5b127230a46bf870524ae48c4646802717a5001e008800306a6220c0038aa315362b4c5b78b651ae62d9c5af8c29197235fc75980408017000c04f800b018e009434b402b801e00e40178003013e002c09e802580920934b98400b9692003c01c800a801f000c00e8039001e022c02780d1013e0164b9889d90145003e0018025001e168403c80030022013c8a580631fb6024a007c01d033a000c0128011009e452c1118fdb0096595c00780fb1f6a018ca3f82ad10c2094428985d0804b013c068809f00b22634b9880b5049a08d200ec01d0006002405b801d805600e400e8025166d00ae016802b0072022a015c01d0072000c015800b169100b601c801d005a00be0038b36805b000c04f804f007a016c34680a100750096ac0977100060d4c4418013153a296c678895508c2185c30a8024800f220c54e8cf10c06001c071402580d203341338b9b17462e74ad68252800f151c301800306a6220c0228ea3153a09cc26e8006803b000c012802d2b0200e401780670006013c01e806101560274441801d154628845d140abab02000c0278883003a2a6c5cd8ba3173a32e4ab7896e805b00e4017808b005900be01780a9816e0024001402f8072019c0179581167e00f4001804f0039019ebb88067016e00e2033d771016e019cbb8802f0117220c5518a9b185232e46bf808a805f00bc001409da8560362045c01100060d4c5a48acf167e2ce45a0812100830564020402f809e00f40178ed704461bb404e8327011614b2033d771005b000c008804f0056019c068809f00b200b41bf80530b4a32fa000c6650001029e84f8000814b3974000406380c60002051c229000102763da8000812f4bf400040958c5e0002049c2090001023e6b6800081173f240004089a2ba0002043c8790001021622b800081071574000407d80fa0002040c26d000101e6143800080ef38f4000407582a25bf2039ccd7000101ae124800080d305441cb406785e20002030c6190001017eb22800080bb0544a3a4059a55e000202bd2f30001014e044800080a30c14000404f85aa0002024c39b0001011e1ce80008087073c000403f839a000201ec33d0001004600180250021007e0018353022a2d02008c01100020d3c05740178d2e031a008c091003e00fc00880170072010c53b803c8087000419f8a7700060b5404385b90f3a41b454889d9050a0e1c957942b0afe42cc2798fa10091005e008801f14ee00fc01c8003019e005c4418a9d14b6330c006861d16de340c08b85630bee031a006c883153a33c452d8699000600342fb80c72ee201c408f80310c2a2cfc0a8800306a639441378396801b220c54e8cf1001a000a00bca77002d007e00f803f002200e40018043009e00043ce906d050a0e74040402188fa2cfa00fc003003e00fc008803900862d24a3c8883153a33c40018021001b01142308387013e1a340064021a8f2220c54e8a5b0d32000c2fb80c72ee2004c08f80310c2a2cfc0a894792ee2004cac08883153a296c678800306a60082021c047000100fe00880390166010c53b803f01fe00440218001010e29dc01c800305aa0cfc3ce906d152227641c3827f002617dc3e897710afa42cc7d0403f800200440218a7700a200e44418a9d14b633c45a4800305aa0cfc01f40518022010c53b8039002f0004043800305aa0cfc8368a91070e005c024d7710025010e5a480110072010c00080030092013c023c77b0a2e011a027c0b328f203fa024c001067e000c16a80870f3a41b45488387255e065425783790bee51e413f4043802200e40008003067e010c3ac947903e6011e03383bd08c9010e000833f0006007c16a8883153a296c678803f8016118476393292ad900ce02c8b3c803f000404385bd1c0e15ec2d285af081200b4b2281c30b6e0ec2008c091002200e400f803f023a00ca01fc01f002200e4019808b090900ce000800305aa138c01e401f803e047400f8011006600e401ec0b301fd00ce000834900060b546cb8387023a084413f401f80020044041845b007202cc00180331caa2cdc011918103b2289c55f8175003e1c6c08786610522451414f810108710046008809080632d9409681108057000416a82f1013e1a5c2e480c109723d42008c00100060b5400884e30d3207ec01c80cf01ba00f44418a9d14b600ac0198031022d00ce00083490efa3f44a788517063d00c60a897710026220c54e8cf108c2047c5518c2914b65604add807502b638d40668df10ab65bf45ab8b55030a47b2015c00105e2027c3bf8148802f000404f80168023000400883490072000c015803d169200c4019403d80020d2400182d50eb219cc7e881ef0a2e4e2a019c00100060b544418a9d19e21184ab69141048500c68988673001500be00081bf05c1002e001809f0d1a002c006402b8002021c8369079255e03442d7857d021a10342db401784aa301437792af0fd61e9a008c00101061e5472a80e9049e2cdc008802f002e066c4664017833a00e400b802b08c100beab6875b040d00ae01c8aad005332e410f40178002000c04f80171d0a)) (q (ReplayFast.packedGroup 4 0x14000800f001a00541588012802b22140148a9a80270044001835302862d02000c03f0f1200047c58d5300a6017a007c00d166e001400880030106059c00982b10b42003a009c011003200140378b49110a2a6c65c8aa31852007a007c0790132354c00a86310086017c95b80a4800f0014047801100062d245a08aeb159e2ce459a809b0862001c69d9066801b001434e80028017221454e8cf11986000c1a986030a8e47ac01182a5205a37a426e805c800b00140484007802e0124027809f01da005a002c0a90072003c0038883153a33c4230825b001e5dc4003801311062a746788461023e296c0018353001a001434c80310c2a002a002c00f2ee2001c0098883153a33c4230811f14b625540018353048655b400286cd02762994034400d801e5dc4003801311062a74678846114b625540fd8005003a003408b4005823e5dc4121827d2ada4b8c366826f14ca251c03a89fd000a060c0974007801e5dc4008800306a6009417a8885054a2a7452d8cf100e2047c003860700172bac59f800b1685001e0018007001e5dc4008802505ea0a942fb80af276a021c37485b701e90096003877d001e5dc40648012803b03a4003400f800e424c001400b827601a2003c007016e000c0048007800e00e400e801105ea2cfc4448a9d14b6) (q (ReplayFast.packedGroup 3 0x260038001000a1d640088003010201cc371808d001d000600380050006000487a4007890a001600680030012024401c80050022000c0278007065e002c04482f48017002c0038b49168200141978003009e004417a803f00ae03cc047908516860ecc97b400f812e011c6a9808f0025002e00380050022000c00082f4800f001c01a8004800f001c00a8b49110a000c1a98a9b19722a8c6148b4116862ce40eb8154800f2d240078015110a2a6c0028007001601340194015801e00140898559000a000c005804f1dae55e4371822d0b6e595c03e8d5300260254028862c802702140538dcb0219003e59b8b490006) (ReplayFast.packedGroup 2 0x154001804f0002392c00380210009001e00380370001001e002811d01d200060548091000a43d40048001001600343018547000a1d6400380770022006c04780390006013c0408073007a0504364808d00d6260455f83b32c5d0036002807b16cd002e00380850005))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h91 h96 h105 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2794 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,Z3665,Z956,Z956⟩,(R Z1716 u2 2),Z2334⟩,⟨⟨Z457,Z3070,Z457,Z457⟩,⟨(R u70 Z1097 70),Z3818,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1836,Z2419⟩,⟨⟨Z625,Z3264,Z625,Z625⟩,⟨Z1301,Z4047,Z1301,Z1301⟩,(R u7 Z1968 7),Z2557⟩,⟨⟨(R u1 Z795 1),Z3454,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1478 u125 125),Z4132,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2170,Z2682⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2835 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z3713,Z992,Z992⟩,(R Z1744 u66 66),Z2357⟩,⟨⟨Z504,(R Z3104 u122 122),Z504,Z504⟩,⟨(R u71 Z1139 71),Z3861,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1863,(R Z2458 u44 44)⟩,⟨⟨Z656,Z3317,Z656,Z656⟩,⟨(R u91 Z1362 91),Z4079,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u71 Z2004 71),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3515,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1516,Z4151,Z1516,Z1516⟩,Z2250,Z2704⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u120 Z2887 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1028 u5 5),Z3754,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1775,Z2377⟩,⟨⟨(R Z551 u44 44),(R Z3181 u58 58),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u120 Z1202 120),Z3883,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1895,Z2484⟩,⟨⟨(R u7 Z695 7),Z3351,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u91 Z1405 91),(R (R Z4096 u32 32) u96 96),(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u120 Z2054 120),Z2624⟩,⟨⟨Z875,Z3570,Z875,Z875⟩,Z1575,Z2266,Z2739⟩⟩,⟨⟨⟨Z421,(R u120 Z2906 120),Z421,Z421⟩,⟨Z1057,Z3782,Z1057,Z1057⟩,Z1806,Z2394⟩,⟨⟨Z579,Z3225,Z579,Z579⟩,⟨(R u121 Z1260 121),Z4029,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1926,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z732 71),Z3412,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1440,Z4114,Z1440,Z1440⟩,Z2135,Z2655⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3632,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u65 Z1673 65),Z2301,(R Z2775 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z3674,Z975,Z975⟩,Z1721,Z2339⟩,⟨⟨Z466,(R (R (R Z3076 u44 44) u58 58) u59 59),Z466,Z466⟩,⟨(R u70 Z1103 70),Z3825,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1841,Z2424⟩,⟨⟨(R Z631 u69 69),Z3276,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1317 u122 122),Z4052,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1976 7),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3475,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1486,Z4137,Z1486,Z1486⟩,(R (R Z2193 u44 44) u59 59),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2839 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3719,Z998,Z998⟩,Z1748,Z2361⟩,⟨⟨(R u91 Z512 91),(R u57 Z3112 57),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1148 71),Z3866,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1875 u5 5),Z2462⟩,⟨⟨(R u70 Z668 70),Z3321,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4083,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z2022,Z2595⟩,⟨⟨Z845,Z3524,Z845,Z845⟩,⟨(R Z1528 u96 96),Z4156,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2254,Z2713⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u120 Z2891 120),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1035,Z3759,Z1035,Z1035⟩,Z1783,Z2381⟩,⟨⟨Z556,Z3199,Z556,Z556⟩,⟨(R u57 Z1225 57),Z4015,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1904 u69 69),Z2488⟩,⟨⟨(R u7 Z703 7),Z3373,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1415,(R (R Z4101 u32 32) u96 96),Z1415,Z1415⟩,(R u57 Z2072 57),Z2633⟩,⟨⟨Z882,Z3591,Z882,Z882⟩,(R Z1584 u96 96),Z2270,(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z431,(R u120 Z2910 120),Z431,Z431⟩,⟨(R u6 Z1067 6),Z3787,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1823 u44 44),Z2399⟩,⟨⟨Z599,(R Z3234 u59 59),Z599,Z599⟩,⟨Z1272,Z4034,Z1272,Z1272⟩,(R u70 Z1941 70),(R u121 Z2528 121)⟩,⟨⟨Z752,Z3422,Z752,Z752⟩,⟨Z1453,Z4118,Z1453,Z1453⟩,(R Z2142 u58 58),Z2662⟩,⟨⟨Z928,Z3641,Z928,Z928⟩,(R u65 Z1685 65),Z2311,(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨Z161,Z2820,Z161,Z161⟩,⟨Z979,Z3696,Z979,Z979⟩,Z1727,Z2343⟩,⟨⟨(R Z473 u66 66),Z3096,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1118 7),Z3837,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1847,Z2430⟩,⟨⟨(R u6 Z641 6),(R u120 Z3295 120),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z4056,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1991 71),Z2571⟩,⟨⟨(R u1 Z811 1),Z3495,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1491,Z4141,Z1491,Z1491⟩,Z2201,(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2844,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z3735,Z1002,Z1002⟩,Z1754,Z2366⟩,⟨⟨(R Z522 u67 67),(R u57 Z3122 57),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1155 71),Z3875,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2467⟩,⟨⟨(R u70 Z676 70),Z3327,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1389,Z4088,Z1389,Z1389⟩,Z2038,Z2607⟩,⟨⟨Z856,Z3546,Z856,Z856⟩,⟨(R Z1533 u96 96),Z4161,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2258,Z2724⟩⟩,⟨⟨⟨Z391,(R u120 Z2896 120),Z391,Z391⟩,⟨Z1043,Z3767,Z1043,Z1043⟩,(R Z1794 u67 67),Z2385⟩,⟨⟨Z568,(R (R Z3206 u122 122) u125 125),Z568,Z568⟩,⟨(R Z1237 u27 27),Z4020,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1914 6),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z717 71),Z3380,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1427 u96 96),Z4105,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R u57 Z2080 57),(R Z2642 u123 123)⟩,⟨⟨(R Z892 u66 66),Z3602,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1649 1),Z2274,Z2753⟩⟩,⟨⟨⟨Z440,(R u57 Z2925 57),Z440,Z440⟩,⟨(R u6 Z1076 6),Z3803,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1827,Z2410⟩,⟨⟨Z609,Z3246,Z609,Z609⟩,⟨Z1280,Z4038,Z1280,Z1280⟩,(R u70 Z1949 70),Z2537⟩,⟨⟨Z769,Z3433,Z769,Z769⟩,⟨Z1459,Z4123,Z1459,Z1459⟩,Z2158,(R u120 Z2674 120)⟩,⟨⟨(R u91 Z935 91),Z3651,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1696,(R Z2326 u125 125),Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z2829 u56 56),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z984,Z3707,Z984,Z984⟩,Z1736,Z2351⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z3100 u122 122) u123 123),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u7 Z1126 7),Z3854,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1851,Z2435⟩,⟨⟨(R u6 Z648 6),Z3302,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1354 91),Z4061,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u71 Z1999 71),Z2583⟩,⟨⟨(R u65 Z826 65),Z3505,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1505 u32 32),Z4146,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R Z2219 u105 105) u123 123),Z2697⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2849,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3743,Z1019,Z1019⟩,(R Z1769 u3 3),Z2371⟩,⟨⟨Z535,Z3172,Z535,Z535⟩,⟨(R (R (R Z1187 u8 8) u32 32) u56 56),Z3879,(R (R (R Z1187 u8 8) u32 32) u56 56),(R (R (R Z1187 u8 8) u32 32) u56 56)⟩,Z1886,Z2472⟩,⟨⟨Z686,Z3335,Z686,Z686⟩,⟨(R (R Z1396 u27 27) u32 32),(R (R Z4092 u32 32) u96 96),(R (R Z1396 u27 27) u32 32),(R (R Z1396 u27 27) u32 32)⟩,(R u120 Z2045 120),(R Z2618 u59 59)⟩,⟨⟨(R Z866 u2 2),Z3564,(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R Z1555 u27 27) u32 32),Z2262,Z2732⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u120 Z2901 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z3775,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1798 u67 67),Z2389⟩,⟨⟨Z575,(R Z3210 u122 122),Z575,Z575⟩,⟨(R u121 Z1252 121),Z4024,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1921 6),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z726 71),Z3386,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1431,Z4110,Z1431,Z1431⟩,Z2117,Z2647⟩,⟨⟨(R Z897 u66 66),Z3611,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u1 Z1656 1),Z2283,Z2761⟩⟩,⟨⟨⟨Z450,(R (R (R u57 Z2929 57) u58 58) u59 59),Z450,Z450⟩,⟨(R u70 Z1089 70),Z3811,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1832,Z2414⟩,⟨⟨Z616,(R (R Z3259 u123 123) u125 125),Z616,Z616⟩,⟨(R Z1292 u58 58),Z4042,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1958,Z2547⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3441,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,⟨Z1466,Z4127,Z1466,Z1466⟩,(R (R Z2166 u105 105) u122 122),(R u120 Z2678 120)⟩,⟨⟨(R Z947 u67 67),Z3656,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1705,Z2330,(R u120 Z2790 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2796,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z959,Z3666,Z959,Z959⟩,(R Z1717 u2 2),Z2335⟩,⟨⟨Z459,(R (R (R Z3073 u44 44) u58 58) u59 59),Z459,Z459⟩,⟨(R u70 Z1099 70),Z3820,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1837,Z2420⟩,⟨⟨(R Z627 u69 69),Z3265,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,Z4049,Z1306,Z1306⟩,(R u7 Z1971 7),(R Z2562 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3469,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1479 u125 125),Z4133,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2181,Z2683⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2836 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z993,Z3715,Z993,Z993⟩,(R Z1745 u66 66),Z2358⟩,⟨⟨(R u91 Z506 91),(R u57 Z3106 57),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1142 71),Z3862,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,Z2459⟩,⟨⟨(R u70 Z661 70),Z3318,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1365 91),Z4080,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2005,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3517,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1517,Z4152,Z1517,Z1517⟩,Z2251,Z2706⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u120 Z2888 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1031,Z3756,Z1031,Z1031⟩,Z1777,Z2378⟩,⟨⟨(R Z552 u44 44),(R Z3183 u58 58),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1210 u72 72) u96 96),Z3884,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R Z1900 u69 69),Z2485⟩,⟨⟨(R u7 Z697 7),Z3352,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u91 Z1409 91),(R (R Z4097 u32 32) u96 96),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R Z2059 u72 72),Z2626⟩,⟨⟨Z876,Z3582,Z876,Z876⟩,Z1576,Z2267,Z2742⟩⟩,⟨⟨⟨Z424,(R u120 Z2907 120),Z424,Z424⟩,⟨(R u6 Z1060 6),Z3783,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1811,Z2395⟩,⟨⟨Z580,Z3231,Z580,Z580⟩,⟨(R u121 Z1261 121),Z4030,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1935 70),(R u121 Z2522 121)⟩,⟨⟨Z735,Z3413,Z735,Z735⟩,⟨Z1450,Z4115,Z1450,Z1450⟩,(R (R Z2138 u44 44) u58 58),Z2656⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3633,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u65 Z1676 65),Z2302,(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z3675,Z976,Z976⟩,Z1722,Z2340⟩,⟨⟨(R Z468 u66 66),(R (R Z3077 u44 44) u59 59),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1105,Z3830,Z1105,Z1105⟩,Z1842,Z2425⟩,⟨⟨Z633,Z3291,Z633,Z633⟩,⟨(R Z1318 u122 122),Z4053,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1977 7),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z806 1),Z3477,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1487,Z4138,Z1487,Z1487⟩,(R (R Z2194 u44 44) u59 59),Z2687⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2840 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3721,Z999,Z999⟩,Z1749,Z2362⟩,⟨⟨Z513,(R u57 Z3116 57),Z513,Z513⟩,⟨(R u71 Z1150 71),Z3868,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1876 u5 5),Z2463⟩,⟨⟨(R u70 Z670 70),Z3322,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4084,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R (R Z2034 u8 8) u56 56),Z2597⟩,⟨⟨Z847,Z3528,Z847,Z847⟩,⟨(R Z1529 u96 96),Z4157,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2255,Z2721⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u120 Z2892 120),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1037,Z3760,Z1037,Z1037⟩,Z1784,Z2382⟩,⟨⟨Z557,Z3200,Z557,Z557⟩,⟨(R u57 Z1226 57),Z4016,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z704 7),Z3375,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1416,Z4102,Z1416,Z1416⟩,(R u57 Z2074 57),Z2636⟩,⟨⟨Z884,Z3593,Z884,Z884⟩,Z1640,Z2271,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z433,(R u120 Z2911 120),Z433,Z433⟩,⟨(R u6 Z1069 6),Z3789,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1824 u44 44),Z2401⟩,⟨⟨(R Z601 u5 5),(R Z3236 u59 59),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,(R (R Z4035 u32 32) u96 96),Z1274,Z1274⟩,(R u70 Z1944 70),(R u121 Z2529 121)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3424,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,⟨Z1454,Z4120,Z1454,Z1454⟩,(R (R Z2143 u44 44) u58 58),Z2663⟩,⟨⟨(R u91 Z929 91),Z3642,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1687 u105 105),Z2317,(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2821,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z980,Z3697,Z980,Z980⟩,Z1730,Z2345⟩,⟨⟨Z474,Z3097,Z474,Z474⟩,⟨(R u7 Z1120 7),Z3839,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1848,Z2431⟩,⟨⟨(R u6 Z642 6),Z3296,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1350 91),Z4057,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u71 Z1993 71),Z2573⟩,⟨⟨Z814,Z3498,Z814,Z814⟩,⟨Z1499,Z4142,Z1499,Z1499⟩,Z2203,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2845,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1003,Z3737,Z1003,Z1003⟩,Z1760,Z2367⟩,⟨⟨Z527,(R u57 Z3123 57),Z527,Z527⟩,⟨(R u71 Z1156 71),Z3876,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,Z2468⟩,⟨⟨(R u70 Z677 70),Z3328,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1390,Z4089,Z1390,Z1390⟩,(R u120 Z2040 120),Z2613⟩,⟨⟨Z858,Z3550,Z858,Z858⟩,⟨Z1534,Z4165,Z1534,Z1534⟩,Z2259,Z2725⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u120 Z2897 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z3769,Z1045,Z1045⟩,(R Z1795 u67 67),Z2386⟩,⟨⟨Z569,(R (R Z3207 u122 122) u125 125),Z569,Z569⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4021,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1915 6),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z720 71),Z3382,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1428,Z4106,Z1428,Z1428⟩,(R u57 Z2081 57),(R Z2644 u123 123)⟩,⟨⟨(R Z894 u66 66),Z3603,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1650 1),Z2275,Z2758⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u57 Z2926 57),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1077 6),Z3805,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1828,Z2411⟩,⟨⟨Z610,Z3247,Z610,Z610⟩,⟨Z1281,Z4039,Z1281,Z1281⟩,(R u70 Z1950 70),Z2541⟩,⟨⟨Z772,Z3434,Z772,Z772⟩,⟨Z1460,Z4124,Z1460,Z1460⟩,Z2161,Z2675⟩,⟨⟨Z937,Z3652,Z937,Z937⟩,Z1698,(R (R Z2327 u105 105) u125 125),Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z2830 u56 56),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z986,Z3708,Z986,Z986⟩,(R Z1741 u66 66),Z2352⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R (R Z3101 u122 122) u123 123),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u7 Z1127 7),Z3858,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,Z2439⟩,⟨⟨(R u6 Z650 6),(R u120 Z3304 120),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1356 91),Z4062,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u71 Z2000 71),Z2586⟩,⟨⟨(R u65 Z828 65),Z3509,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1512,Z4147,Z1512,Z1512⟩,(R (R Z2220 u105 105) u123 123),Z2700⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2850,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1022,Z3746,Z1022,Z1022⟩,(R Z1772 u3 3),Z2372⟩,⟨⟨Z538,Z3178,Z538,Z538⟩,⟨Z1190,Z3880,Z1190,Z1190⟩,Z1889,Z2475⟩,⟨⟨(R u7 Z688 7),Z3337,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1400 u27 27) u32 32),(R (R Z4093 u32 32) u96 96),(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,Z2048,(R Z2619 u59 59)⟩,⟨⟨(R Z868 u2 2),Z3566,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u91 Z1571 91),Z2263,Z2733⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u120 Z2902 120),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1054 u69 69),Z3776,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1799,Z2390⟩,⟨⟨Z576,Z3211,Z576,Z576⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4025,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u6 Z1923 6),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z727 71),Z3388,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1433,Z4111,Z1433,Z1433⟩,Z2122,Z2649⟩,⟨⟨Z898,Z3613,Z898,Z898⟩,(R u1 Z1659 1),Z2297,Z2762⟩⟩,⟨⟨⟨Z451,(R u121 Z2943 121),Z451,Z451⟩,⟨(R u70 Z1091 70),Z3813,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1833,Z2415⟩,⟨⟨Z618,(R (R Z3260 u123 123) u125 125),Z618,Z618⟩,⟨(R Z1293 u58 58),Z4043,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1962 7),Z2548⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3443,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,⟨Z1468,Z4129,Z1468,Z1468⟩,(R (R Z2167 u105 105) u122 122),(R u120 Z2679 120)⟩,⟨⟨Z951,Z3658,Z951,Z951⟩,Z1707,Z2331,(R u120 Z2791 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2797,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z972,Z3668,Z972,Z972⟩,(R Z1718 u2 2),Z2336⟩,⟨⟨Z460,(R (R Z3074 u58 58) u59 59),Z460,Z460⟩,⟨(R u70 Z1100 70),Z3823,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1838,Z2421⟩,⟨⟨(R Z628 u69 69),Z3267,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,(R (R Z4050 u32 32) u96 96),Z1307,Z1307⟩,(R u7 Z1973 7),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z800 1),Z3470,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1480 u125 125),Z4134,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2185,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u120 Z2837 120),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z994,Z3716,Z994,Z994⟩,Z1746,Z2359⟩,⟨⟨Z507,(R u57 Z3110 57),Z507,Z507⟩,⟨(R u71 Z1144 71),Z3863,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1869,(R Z2460 u44 44)⟩,⟨⟨(R u70 Z664 70),Z3319,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4081,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z2011,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3519,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1525,Z4153,Z1525,Z1525⟩,Z2252,Z2707⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u120 Z2889 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1032,Z3757,Z1032,Z1032⟩,Z1778,Z2379⟩,⟨⟨(R Z553 u44 44),(R Z3184 u58 58),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1216,Z3885,Z1216,Z1216⟩,(R Z1901 u69 69),Z2486⟩,⟨⟨(R u7 Z700 7),Z3353,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1410 91),(R (R Z4099 u32 32) u96 96),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u57 Z2067 57),Z2630⟩,⟨⟨Z878,Z3583,Z878,Z878⟩,(R u91 Z1578 91),Z2268,Z2745⟩⟩,⟨⟨⟨Z425,(R u120 Z2908 120),Z425,Z425⟩,⟨(R u6 Z1063 6),Z3784,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1820 u44 44),Z2396⟩,⟨⟨Z590,(R Z3232 u59 59),Z590,Z590⟩,⟨Z1269,Z4031,Z1269,Z1269⟩,(R u70 Z1938 70),(R u121 Z2523 121)⟩,⟨⟨Z739,Z3415,Z739,Z739⟩,⟨Z1451,Z4116,Z1451,Z1451⟩,(R (R Z2140 u44 44) u58 58),Z2657⟩,⟨⟨Z925,Z3635,Z925,Z925⟩,(R u65 Z1679 65),Z2304,(R Z2777 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z3689,Z977,Z977⟩,Z1724,Z2341⟩,⟨⟨(R Z469 u66 66),(R (R Z3078 u44 44) u58 58),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1110,Z3833,Z1110,Z1110⟩,Z1843,Z2427⟩,⟨⟨(R u6 Z635 6),(R u120 Z3292 120),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1319 u122 122),Z4054,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1978 7),Z2568⟩,⟨⟨(R u1 Z808 1),Z3488,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1488,Z4139,Z1488,Z1488⟩,(R (R Z2195 u44 44) u59 59),Z2688⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u120 Z2841 120),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1000,Z3722,Z1000,Z1000⟩,Z1751,Z2363⟩,⟨⟨(R u91 Z516 91),(R u57 Z3117 57),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u71 Z1152 71),Z3873,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1878 u5 5),Z2464⟩,⟨⟨(R u70 Z673 70),Z3323,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4085,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R (R Z2035 u8 8) u56 56),Z2600⟩,⟨⟨Z849,Z3534,Z849,Z849⟩,⟨(R Z1530 u96 96),Z4159,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2256,Z2722⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u120 Z2893 120),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1039,Z3762,Z1039,Z1039⟩,Z1786,Z2383⟩,⟨⟨Z563,Z3204,Z563,Z563⟩,⟨(R u57 Z1234 57),Z4018,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1909 6),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z706 7),Z3376,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1417,Z4103,Z1417,Z1417⟩,(R u57 Z2076 57),Z2639⟩,⟨⟨Z886,Z3595,Z886,Z886⟩,(R u1 Z1644 1),Z2272,(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z434,(R u57 Z2923 57),Z434,Z434⟩,⟨(R u6 Z1073 6),Z3799,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1825 u44 44),Z2404⟩,⟨⟨(R Z602 u5 5),(R Z3237 u59 59),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1275,Z4036,Z1275,Z1275⟩,(R u70 Z1946 70),(R u121 Z2531 121)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3425,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,⟨Z1456,Z4121,Z1456,Z1456⟩,Z2154,Z2667⟩,⟨⟨Z931,Z3644,Z931,Z931⟩,Z1693,(R (R Z2323 u105 105) u125 125),(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2823,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z981,Z3699,Z981,Z981⟩,Z1731,Z2346⟩,⟨⟨Z478,Z3098,Z478,Z478⟩,⟨(R u7 Z1122 7),Z3840,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1849,Z2432⟩,⟨⟨(R u6 Z644 6),(R u120 Z3298 120),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1351 91),Z4058,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u71 Z1994 71),Z2577⟩,⟨⟨(R u65 Z821 65),Z3500,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1500,Z4144,Z1500,Z1500⟩,Z2214,(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2846,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3739,Z1004,Z1004⟩,Z1763,Z2368⟩,⟨⟨Z528,(R u57 Z3124 57),Z528,Z528⟩,⟨Z1158,Z3877,Z1158,Z1158⟩,Z1883,Z2469⟩,⟨⟨(R u70 Z679 70),Z3331,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1391,(R (R Z4090 u32 32) u96 96),Z1391,Z1391⟩,Z2042,(R Z2615 u59 59)⟩,⟨⟨Z860,Z3559,Z860,Z860⟩,⟨Z1549,Z4166,Z1549,Z1549⟩,Z2260,Z2726⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u120 Z2899 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z3771,Z1048,Z1048⟩,(R Z1796 u67 67),Z2387⟩,⟨⟨Z570,(R Z3208 u125 125),Z570,Z570⟩,⟨(R u121 Z1249 121),Z4022,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z721 71),Z3384,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1429,Z4107,Z1429,Z1429⟩,(R u57 Z2083 57),(R Z2645 u123 123)⟩,⟨⟨(R Z895 u66 66),Z3606,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1653 1),Z2276,Z2759⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u57 Z2927 57),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1079,Z3806,Z1079,Z1079⟩,Z1829,Z2412⟩,⟨⟨Z612,Z3257,Z612,Z612⟩,⟨Z1286,Z4040,Z1286,Z1286⟩,(R u70 Z1951 70),Z2542⟩,⟨⟨Z778,Z3437,Z778,Z778⟩,⟨Z1462,Z4125,Z1462,Z1462⟩,(R (R Z2164 u105 105) u122 122),Z2676⟩,⟨⟨(R u91 Z939 91),Z3653,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1701,(R (R Z2328 u105 105) u125 125),Z2787⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u120 Z2833 120),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z988,Z3710,Z988,Z988⟩,(R Z1742 u66 66),Z2353⟩,⟨⟨Z501,(R (R Z3102 u122 122) u123 123),Z501,Z501⟩,⟨(R u7 Z1129 7),Z3859,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1858,Z2450⟩,⟨⟨(R u6 Z651 6),(R u120 Z3307 120),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1359 91),(R (R Z4077 u32 32) u96 96),(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u71 Z2002 71),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3510,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1513,Z4148,Z1513,Z1513⟩,(R Z2221 u123 123),Z2701⟩⟩,⟨⟨⟨Z368,Z2858,Z368,Z368⟩,⟨(R Z1025 u5 5),Z3747,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1773,Z2374⟩,⟨⟨Z548,(R Z3179 u58 58),Z548,Z548⟩,⟨(R u120 Z1193 120),Z3881,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1890,Z2482⟩,⟨⟨(R u7 Z691 7),Z3339,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u91 Z1403 91),(R (R Z4094 u32 32) u96 96),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u120 Z2049 120),(R Z2620 u59 59)⟩,⟨⟨Z872,Z3568,Z872,Z872⟩,(R u91 Z1572 91),Z2264,Z2736⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u120 Z2903 120),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1055 u69 69),Z3778,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1800,Z2392⟩,⟨⟨Z577,Z3219,Z577,Z577⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4026,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u6 Z1924 6),Z2511⟩,⟨⟨(R u71 Z729 71),Z3390,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1434,Z4112,Z1434,Z1434⟩,Z2124,Z2650⟩,⟨⟨Z902,Z3620,Z902,Z902⟩,Z1661,Z2299,Z2770⟩⟩,⟨⟨⟨Z453,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z453,Z453⟩,⟨(R u70 Z1093 70),Z3816,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1834,Z2416⟩,⟨⟨Z619,(R Z3261 u125 125),Z619,Z619⟩,⟨(R Z1294 u58 58),Z4045,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1965 7),Z2551⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3445,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,⟨(R Z1476 u125 125),Z4130,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2680 120)⟩,⟨⟨Z953,Z3661,Z953,Z953⟩,Z1710,Z2332,(R u120 Z2792 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2804,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z973,Z3670,Z973,Z973⟩,Z1720,Z2337⟩,⟨⟨Z463,(R (R (R Z3075 u44 44) u58 58) u59 59),Z463,Z463⟩,⟨(R u70 Z1102 70),Z3824,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1839,Z2422⟩,⟨⟨(R Z630 u69 69),Z3270,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1312,Z4051,Z1312,Z1312⟩,(R u7 Z1974 7),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z802 1),Z3472,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1481,Z4135,Z1481,Z1481⟩,(R (R Z2191 u44 44) u59 59),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2838 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z3718,Z995,Z995⟩,Z1747,Z2360⟩,⟨⟨(R u91 Z510 91),(R u57 Z3111 57),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u71 Z1146 71),Z3864,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1874 u5 5),(R Z2461 u44 44)⟩,⟨⟨(R u70 Z667 70),Z3320,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4082,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z2016,Z2594⟩,⟨⟨Z840,Z3521,Z840,Z840⟩,⟨Z1526,Z4155,Z1526,Z1526⟩,Z2253,Z2712⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u120 Z2890 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1034,Z3758,Z1034,Z1034⟩,Z1780,Z2380⟩,⟨⟨Z554,Z3198,Z554,Z554⟩,⟨(R u57 Z1223 57),Z3886,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1902 u69 69),Z2487⟩,⟨⟨(R u7 Z701 7),Z3372,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1411 91),(R (R Z4100 u32 32) u96 96),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u57 Z2070 57),Z2632⟩,⟨⟨Z880,Z3589,Z880,Z880⟩,(R u91 Z1579 91),Z2269,(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z428,(R u120 Z2909 120),Z428,Z428⟩,⟨(R u6 Z1065 6),Z3786,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1821 u44 44),Z2398⟩,⟨⟨Z596,(R Z3233 u59 59),Z596,Z596⟩,⟨Z1270,Z4032,Z1270,Z1270⟩,(R u70 Z1940 70),(R u121 Z2525 121)⟩,⟨⟨Z746,Z3417,Z746,Z746⟩,⟨Z1452,Z4117,Z1452,Z1452⟩,(R (R Z2141 u44 44) u58 58),Z2661⟩,⟨⟨(R u91 Z926 91),Z3639,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1682 65),Z2306,(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2819,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z978,Z3690,Z978,Z978⟩,Z1725,Z2342⟩,⟨⟨(R Z472 u66 66),Z3095,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1116 7),Z3835,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1846,Z2429⟩,⟨⟨(R u6 Z638 6),Z3293,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1320 u122 122),Z4055,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1988 71),Z2570⟩,⟨⟨(R u1 Z809 1),Z3491,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1490,Z4140,Z1490,Z1490⟩,(R Z2196 u59 59),Z2689⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2843,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3733,Z1001,Z1001⟩,Z1752,Z2365⟩,⟨⟨(R u91 Z519 91),(R u57 Z3118 57),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u71 Z1153 71),Z3874,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,Z2466⟩,⟨⟨(R u70 Z674 70),Z3325,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4087,Z1375,Z1375⟩,(R (R Z2036 u8 8) u56 56),Z2606⟩,⟨⟨Z854,Z3545,Z854,Z854⟩,⟨(R Z1531 u96 96),Z4160,(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2257,Z2723⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u120 Z2894 120),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1041,Z3763,Z1041,Z1041⟩,Z1789,Z2384⟩,⟨⟨Z565,(R (R Z3205 u122 122) u125 125),Z565,Z565⟩,⟨(R u57 Z1235 57),(R (R Z4019 u32 32) u96 96),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1912 6),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z714 71),Z3378,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1421,Z4104,Z1421,Z1421⟩,(R u57 Z2078 57),(R Z2641 u123 123)⟩,⟨⟨Z889,Z3596,Z889,Z889⟩,(R u1 Z1647 1),Z2273,(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z437,(R u57 Z2924 57),Z437,Z437⟩,⟨(R u6 Z1074 6),Z3801,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,Z2409⟩,⟨⟨Z607,Z3245,Z607,Z607⟩,⟨Z1277,Z4037,Z1277,Z1277⟩,(R u70 Z1947 70),(R u121 Z2532 121)⟩,⟨⟨Z766,Z3427,Z766,Z766⟩,⟨Z1457,Z4122,Z1457,Z1457⟩,Z2156,(R Z2668 u56 56)⟩,⟨⟨(R u91 Z933 91),Z3645,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1695,(R (R Z2325 u105 105) u125 125),Z2784⟩⟩⟩,⟨⟨⟨⟨Z187,Z2824,Z187,Z187⟩,⟨Z982,Z3703,Z982,Z982⟩,Z1733,Z2348⟩,⟨⟨Z481,(R (R Z3099 u122 122) u123 123),Z481,Z481⟩,⟨(R u7 Z1124 7),Z3841,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1850,Z2433⟩,⟨⟨(R u6 Z647 6),(R u120 Z3301 120),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1353 91),Z4060,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u71 Z1997 71),Z2579⟩,⟨⟨(R u65 Z824 65),Z3501,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1502 u32 32),Z4145,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2217 u105 105) u123 123),Z2693⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2847,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z3742,Z1013,Z1013⟩,(R Z1768 u3 3),Z2369⟩,⟨⟨Z532,Z3158,Z532,Z532⟩,⟨Z1164,Z3878,Z1164,Z1164⟩,Z1884,Z2471⟩,⟨⟨Z682,Z3333,Z682,Z682⟩,⟨Z1395,(R (R Z4091 u32 32) u96 96),Z1395,Z1395⟩,(R u120 Z2043 120),(R Z2616 u59 59)⟩,⟨⟨Z863,Z3563,Z863,Z863⟩,⟨Z1550,Z4167,Z1550,Z1550⟩,Z2261,Z2730⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u120 Z2900 120),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1051 u69 69),Z3773,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1797 u67 67),Z2388⟩,⟨⟨Z574,(R (R Z3209 u122 122) u125 125),Z574,Z574⟩,⟨(R u121 Z1251 121),Z4023,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1920 6),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z723 71),Z3385,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1430,Z4108,Z1430,Z1430⟩,Z2086,(R Z2646 u123 123)⟩,⟨⟨(R Z896 u66 66),Z3610,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1655 1),Z2278,Z2760⟩⟩,⟨⟨⟨Z448,(R u57 Z2928 57),Z448,Z448⟩,⟨(R u70 Z1086 70),Z3810,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1830,Z2413⟩,⟨⟨Z613,(R (R Z3258 u123 123) u125 125),Z613,Z613⟩,⟨(R Z1291 u58 58),Z4041,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1952,Z2545⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3439,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,⟨Z1465,Z4126,Z1465,Z1465⟩,(R Z2165 u105 105),Z2677⟩,⟨⟨(R u91 Z942 91),Z3654,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1704,Z2329,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u120 Z2834 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,Z3712,Z989,Z989⟩,(R Z1743 u66 66),Z2356⟩,⟨⟨(R u91 Z503 91),(R Z3103 u123 123),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u7 Z1130 7),Z3860,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1860,(R Z2456 u44 44)⟩,⟨⟨(R u6 Z653 6),(R Z3313 u96 96),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1360 91),Z4078,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u71 Z2003 71),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z832 65),Z3512,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1514,Z4150,Z1514,Z1514⟩,(R (R Z2222 u105 105) u123 123),Z2703⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u120 Z2886 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3749,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1774,Z2376⟩,⟨⟨(R Z550 u44 44),(R Z3180 u58 58),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u120 Z1196 120),Z3882,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1892,Z2483⟩,⟨⟨(R u7 Z694 7),Z3341,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u91 Z1404 91),(R (R Z4095 u32 32) u96 96),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u120 Z2051 120),Z2623⟩,⟨⟨Z873,Z3569,Z873,Z873⟩,(R u91 Z1573 91),Z2265,Z2738⟩⟩,⟨⟨⟨(R Z417 u105 105),(R u120 Z2905 120),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1056 u69 69),Z3780,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1803,Z2393⟩,⟨⟨Z578,Z3220,Z578,Z578⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4027,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u6 Z1925 6),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z730 71),Z3403,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1439,Z4113,Z1439,Z1439⟩,Z2126,Z2651⟩,⟨⟨Z905,Z3629,Z905,Z905⟩,(R u65 Z1670 65),Z2300,Z2771⟩⟩,⟨⟨⟨Z454,Z3052,Z454,Z454⟩,⟨(R u70 Z1095 70),Z3817,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1835,Z2418⟩,⟨⟨Z622,(R (R Z3263 u123 123) u125 125),Z622,Z622⟩,⟨(R Z1295 u58 58),Z4046,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1967 7),Z2553⟩,⟨⟨Z792,Z3446,Z792,Z792⟩,⟨(R Z1477 u125 125),Z4131,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2169 u122 122),Z2681⟩,⟨⟨Z954,Z3663,Z954,Z954⟩,(R Z1715 u2 2),Z2333,(R u120 Z2793 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
