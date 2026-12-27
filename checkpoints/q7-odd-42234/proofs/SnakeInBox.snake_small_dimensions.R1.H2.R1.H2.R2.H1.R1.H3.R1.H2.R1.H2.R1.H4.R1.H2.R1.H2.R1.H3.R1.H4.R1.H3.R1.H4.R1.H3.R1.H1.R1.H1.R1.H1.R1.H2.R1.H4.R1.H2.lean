import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125356808634426) (lf 286739) (lf 286739)) (lf 16040583343) (lf 5436448837) (lf 132507192107241)) (node (lf 101715631349911) (lf 35737953542169) (lf 14899929286) (lf 17249067257)) (node (lf 14966841503) (lf 103916399665309) (lf 140202699612375) (lf 3408183)) (node (lf 128105521160357) (lf 9445602263833815416992) (lf 130307900137643) (lf 3416479))) (node (node (node (lf 1417373) (lf 139650862661696) (lf 1417373) (lf 1417373)) (lf 132504104607919) (lf 5436465223) (lf 811091)) (node (lf 102814874558611) (lf 136901614297241) (lf 52233044189259) (lf 3219847)) (node (lf 6644080675) (lf 69823350956091) (lf 140752388325584) (lf 3162443)) (node (lf 102815948431523) (lf 125907571876035) (lf 62129722662989) (lf 109961363914776))) (node (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 3959840803) (lf 16040845519) (lf 140754200363192)) (node (lf 6241624093) (lf 11584834534455804051482) (lf 6241869901) (lf 3211535)) (node (lf 95119098552483) (lf 140200686117047) (lf 1603336999258325028) (lf 3162467)) (node (lf 4094009381) (lf 117661570228418) (lf 139104396091597) (lf 125355600674856))) (node (node (node (lf 10256632915856673923090) (lf 2080894) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 104465954168998) (lf 679955) (lf 210015244501054)) (node (lf 4228128799) (lf 33539064504349) (lf 69825364451415) (lf 3211559)) (node (lf 100617059377319) (lf 1581121) (lf 136905372803241) (lf 3482023)) (node (lf 4228259887) (lf 120410416455883) (lf 132507192090799) (lf 139650057355316)))) (node (node (node (node (lf 1597587) (lf 136351925076026) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 14027432139) (lf 132507192074417)) (node (lf 828750302635278484) (lf 66524279119897) (lf 122060220711062) (lf 17249067201)) (node (lf 1297054836638056472) (lf 106115557138589) (lf 140202699579599) (lf 3391803)) (node (lf 6789194545579406164104) (lf 6644392003) (lf 1071986469458493610) (lf 3539325))) (node (node (node (lf 385055) (lf 128656283091016) (lf 385055) (lf 385055)) (lf 132504104607913) (lf 7449731147) (lf 2072825)) (node (lf 120409073901723) (lf 101716973658265) (lf 12765570287955625000986) (lf 3449251)) (node (lf 11476967587) (lf 69823216705591) (lf 140752388227232) (lf 3211601)) (node (lf 129204361715875) (lf 1026932878649893058) (lf 68726792429645) (lf 1245208))) (node (node (node (lf 1220629) (lf 131956025983066) (lf 1220629) (lf 1220629)) (lf 11363464596172608782372) (lf 1513254010252525640) (lf 208915598639164)) (node (lf 12684861595) (lf 105016045559963) (lf 68725718605853) (lf 3326223)) (node (lf 125905692598437) (lf 105015911309471) (lf 15638241477) (lf 3424613)) (node (lf 11611234469) (lf 128107132035271) (lf 8855504637150434525356) (lf 136350717116456))) (node (node (node (lf 118207768879251) (lf 139653681234026) (lf 118207768879251) (lf 118207768879251)) (lf 104465886920854) (lf 680005) (lf 141304358756543)) (node (lf 6375596059) (lf 35738221977645) (lf 69825364418591) (lf 3162411)) (node (lf 100067236438178) (lf 11806208975238511067168) (lf 1117024664621449384) (lf 3473779)) (node (lf 4228243495) (lf 129207314784459) (lf 140203773485231) (lf 117659958689846)))) (node (node (node (node (lf 110512261243017) (lf 117660629778496) (lf 110512261243017) (lf 110512261243017)) (lf 11215908654132681343016) (lf 14027432133) (lf 141303419314353)) (node (lf 1269787) (lf 94300641436780481776779288) (lf 8120885321) (lf 17249018097)) (node (lf 106113677893785) (lf 9298023808194401697964) (lf 17248805085) (lf 3350935)) (node (lf 8560118009301034123400) (lf 13624729795) (lf 62129722712165) (lf 3441023))) (node (node (node (lf 1433759) (lf 139651399532616) (lf 1433759) (lf 1433759)) (lf 1080969475564880040) (lf 14027448519) (lf 2072757)) (node (lf 1286173) (lf 136902151184537) (lf 121510733373595) (lf 3211529)) (node (lf 29139809902627) (lf 69823216672799) (lf 6778806307) (lf 3178841)) (node (lf 1053937981860438178) (lf 1468216364308684866) (lf 139104396091627) (lf 138548666662936))) (node (node (node (lf 3557007381) (lf 131956697071716) (lf 3557007381) (lf 3557007381)) (lf 11363464596172608667668) (lf 14027432137) (lf 16980484317)) (node (lf 14832378013) (lf 104466222637210) (lf 16980353243) (lf 3195163)) (node (lf 1026919682631049378) (lf 140200551833775) (lf 130307497435301) (lf 3309933)) (node (lf 15906250925) (lf 936859236700815496) (lf 69826572574827) (lf 105565196386356))) (node (node (node (lf 118208171532435) (lf 138555109113976) (lf 118208171532435) (lf 118208171532435)) (lf 31339772813337) (lf 761925) (lf 140754602934462)) (node (lf 10805829783) (lf 68723839311901) (lf 17114587355) (lf 3178801)) (node (lf 10920724719606218145828) (lf 106115557171377) (lf 1925227) (lf 3424633)) (node (lf 11879702695) (lf 129207314768067) (lf 1144046262788145326) (lf 128655075131446)))) (node (node (node (node (lf 368669) (lf 128655746220096) (lf 368669) (lf 368669)) (lf 106114751783085) (lf 15906480325) (lf 8892402629997261095088)) (node (lf 10404224882845128286226) (lf 106115288719513) (lf 991257) (lf 9482770506747171700928)) (node (lf 864779649745649816) (lf 9298023808193998979228) (lf 17248805025) (lf 3522881)) (node (lf 10994520702001000833058) (lf 6778560579) (lf 59930565189677) (lf 98966247473176))) (node (node (node (lf 1812111379) (lf 128657222615126) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 14966972619) (lf 25233924152)) (node (lf 2214830101) (lf 9150449853405299277976) (lf 122060556427418) (lf 3260685)) (node (lf 55528357437477) (lf 106115691405471) (lf 1876069) (lf 3211615)) (node (lf 7315234859) (lf 118211393167559) (lf 139104127639725) (lf 105564391079976))) (node (node (node (lf 98966516703378) (lf 1917034) (lf 98966516703378) (lf 98966516703378)) (lf 11437260579666835947558) (lf 1080978823360118984) (lf 2089087)) (node (lf 8117414157133615939732) (lf 1548349) (lf 16980353229) (lf 3178789)) (node (lf 1324083581899038754) (lf 9371810785588751548574) (lf 132506789388457) (lf 3309935)) (node (lf 8707709976289488486564) (lf 1663051) (lf 69826438324271) (lf 1474612))) (node (node (lf 963857191877664914) (lf 66524816023607) (lf 1531274456344330260) (lf 141304359002353)) (node (lf 12819095707) (lf 106115557187757) (lf 14967038111) (lf 3424565)) (node (lf 10920724719606218129416) (lf 9445602264933595545776) (lf 13355938164705535475786) (lf 3187075)) (node (lf 12819226795) (lf 1679437) (lf 1657386792662171728) (lf 139650191573046))))) (node (node (node (node (node (lf 548883) (lf 1523770) (lf 548883) (lf 548883)) (lf 8781505959783715651750) (lf 6241787981) (lf 141303419363565)) (node (lf 101715094462601) (lf 66524816023605) (lf 14899929238) (lf 141304358969537)) (node (lf 8191210140627843104918) (lf 139100906021037) (lf 122610245099679) (lf 3424567)) (node (lf 101716705222793) (lf 5033730115) (lf 131407411765419) (lf 3441021))) (node (node (node (lf 1679517) (lf 117661166649416) (lf 1679517) (lf 1679517)) (lf 106114751766697) (lf 6376005711) (lf 811059)) (node (lf 120409073885339) (lf 106115288703145) (lf 52233044189211) (lf 3227907)) (node (lf 2886000675) (lf 69823350956087) (lf 122060556337312) (lf 3195211)) (node (lf 129204227498147) (lf 125907840311491) (lf 62129722662957) (lf 117657945423896))) (node (node (node (lf 10403094675) (lf 125358956118106) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 8781650092566125297862) (lf 2072701)) (node (lf 85837127663781805736280084) (lf 11584834534455803985946) (lf 8389369947) (lf 3244303)) (node (lf 99517145063587) (lf 140200686117039) (lf 1603340847750348836) (lf 3195235)) (node (lf 7315234853) (lf 1646665) (lf 139104396091565) (lf 1376296))) (node (node (node (lf 10256777031044749778962) (lf 131957099724906) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 104465954168982) (lf 6107619411) (lf 1720444884026638398)) (node (lf 6375612447) (lf 68723570860085) (lf 69825364451407) (lf 3227943)) (node (lf 100617059360931) (lf 11806208975238779568176) (lf 132506789159081) (lf 3359091)) (node (lf 7449485359) (lf 129206509478091) (lf 140203907735759) (lf 102266795671606)))) (node (node (node (node (lf 1597603) (lf 138550948364346) (lf 1597603) (lf 1597603)) (lf 62125695672361) (lf 13758980293) (lf 141303419347177)) (node (lf 828746454143238280) (lf 66524816023593) (lf 712777) (lf 17249050865)) (node (lf 106113677910169) (lf 139101174472877) (lf 140202699579551) (lf 3440955)) (node (lf 8560118009301034123428) (lf 97322144410151951708749891) (lf 129758144315562) (lf 3359103))) (node (node (node (lf 647199) (lf 131954818023496) (lf 647199) (lf 647199)) (lf 864788446912544936) (lf 7449731143) (lf 2040037)) (node (lf 120409073868947) (lf 136901614280857) (lf 12765570287405265141786) (lf 3482023)) (node (lf 11476983971) (lf 69823216705583) (lf 140752254009504) (lf 3391829)) (node (lf 129205167055019) (lf 125357748953282) (lf 68726792429613) (lf 128653061865496))) (node (node (node (lf 29138736029715) (lf 136354072559706) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608782356) (lf 114912858317001) (lf 1711436585126035516)) (node (lf 14832345243) (lf 103916399583387) (lf 8389369933) (lf 3227927)) (node (lf 810742502202319010) (lf 140200551866551) (lf 15638241445) (lf 3457381)) (node (lf 12684992683) (lf 128107132035269) (lf 9298226494919463764140) (lf 139649252048936))) (node (node (node (lf 100615985504407) (lf 136355548954736) (lf 100615985504407) (lf 100615985504407)) (lf 1515577) (lf 6241804357) (lf 140203773386943)) (node (lf 6375596055) (lf 35738221977629) (lf 12913148743045081579550) (lf 3195179)) (node (lf 1384489) (lf 11806208974138999439392) (lf 1080992018976014504) (lf 3252619)) (node (lf 7449468967) (lf 120410416439491) (lf 1144046262788374734) (lf 119858981978166)))) (node (node (node (node (lf 11275534473) (lf 119859653066816) (lf 11275534473) (lf 11275534473)) (lf 11216124826914795126824) (lf 14832771277) (lf 132506789224625)) (node (lf 50031738724379) (lf 106115288719541) (lf 8120885273) (lf 141303956250817)) (node (lf 10805813401) (lf 9298023808194401697948) (lf 14967087265) (lf 3375425)) (node (lf 8560118009301034107016) (lf 111063963566275) (lf 68727060930667) (lf 3473791))) (node (node (node (lf 1695903) (lf 119861129461846) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 14966989007) (lf 1876149)) (node (lf 2214830107) (lf 136901614182553) (lf 122610245001371) (lf 3178765)) (node (lf 55528088969251) (lf 96111964126363120197550110) (lf 7181459523) (lf 3359067)) (node (lf 1417261) (lf 1468220762757857351) (lf 132507057873101) (lf 139648178307096))) (node (node (node (lf 86321931657363) (lf 136354743648356) (lf 86321931657363) (lf 86321931657363)) (lf 12148056213) (lf 132505178579145) (lf 16980484285)) (node (lf 12684861589) (lf 855787295844155546) (lf 14832853149) (lf 3277083)) (node (lf 1026919682631073957) (lf 140200551833759) (lf 1062977070777794724) (lf 3342701)) (node (lf 12684992677) (lf 1044945627757707400) (lf 69826572574799) (lf 109963242962996))) (node (node (node (lf 118209782145171) (lf 139654620758136) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136309) (lf 761877) (lf 1153061708313116862)) (node (lf 12819112095) (lf 68723570810925) (lf 14967070879) (lf 3211569)) (node (lf 10920688686960707141640) (lf 106115557105825) (lf 61030211084331) (lf 3449251)) (node (lf 12819243183) (lf 981897982156300482) (lf 1144045712696787118) (lf 131953610063926)))) (node (node (node (node (lf 630813) (lf 131954281152576) (lf 630813) (lf 630813)) (lf 132503030849709) (lf 15906611405) (lf 9445818464107209818288)) (node (lf 10404368998033204142098) (lf 136902151184567) (lf 8120770585) (lf 3162371)) (node (lf 1335331) (lf 1564735) (lf 17248788689) (lf 3547567)) (node (lf 10994736874783114616866) (lf 6778593349) (lf 68726792478797) (lf 100065759117336))) (node (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 16040714443) (lf 17249018089)) (node (lf 4093911069) (lf 1531963) (lf 120960977551514) (lf 3293453)) (node (lf 55528894308389) (lf 140200686117051) (lf 59930162520101) (lf 3318163)) (node (lf 3288703013) (lf 118211393151171) (lf 139104396091621) (lf 109962437656616))) (node (node (node (lf 1237015) (lf 1966192) (lf 1237015) (lf 1237015)) (lf 11437260579666835947542) (lf 712787) (lf 69826438225983)) (node (lf 1302559) (lf 35738222026805) (lf 16980353181) (lf 3227941)) (node (lf 1324087980348203042) (lf 9371810785588751483038) (lf 136904835899561) (lf 3408241)) (node (lf 1433647) (lf 50032947060803) (lf 13503521126143666798638) (lf 128654940913716))) (node (node (lf 963870386419851410) (lf 66524279136297) (lf 1761367) (lf 17249067261)) (node (lf 14966579355) (lf 106115557187741) (lf 17114587343) (lf 3473717)) (node (lf 128104447402149) (lf 9445602264933595545760) (lf 13355938164705535475754) (lf 3219847)) (node (lf 16040452267) (lf 5167996997) (lf 1657386792662171696) (lf 105565599039546))))) (node (node (node (node (node (lf 141841429446674) (lf 128655343566906) (lf 141841429446674) (lf 141841429446674)) (lf 1450033) (lf 6241755205) (lf 132507192107217)) (node (lf 101715094446217) (lf 31339638497305) (lf 14430027926) (lf 17249067249)) (node (lf 1318945) (lf 139100906021021) (lf 140202699612367) (lf 3277113)) (node (lf 128105521225897) (lf 6644342851) (lf 130857723322570) (lf 3473789))) (node (node (node (lf 1679533) (lf 125357748158536) (lf 1679533) (lf 1679533)) (lf 132503030833321) (lf 7449747535) (lf 679987)) (node (lf 102815008776339) (lf 106115288703129) (lf 51133398278171) (lf 3350935)) (node (lf 3422871587) (lf 69823350956079) (lf 140752388325536) (lf 3342667)) (node (lf 129205167038635) (lf 125907840344261) (lf 68727060930637) (lf 119856968712216))) (node (node (node (lf 10403111059) (lf 1785946) (lf 10403111059) (lf 10403111059)) (lf 29140480991253) (lf 1712209) (lf 208915598770268)) (node (lf 10805813403) (lf 11584825526706189451290) (lf 6241869853) (lf 3260687)) (node (lf 99517413499043) (lf 140200686117023) (lf 15906709733) (lf 3375461)) (node (lf 7315365933) (lf 5436416009) (lf 9298240007368016167116) (lf 128654135607336))) (node (node (node (lf 87421443301523) (lf 136355146301546) (lf 87421443301523) (lf 87421443301523)) (lf 101167352037526) (lf 6107586627) (lf 1720444884026638398)) (node (lf 2080595991) (lf 68723570860077) (lf 69825364451359) (lf 3424553)) (node (lf 95668787273890) (lf 11806208975238779568160) (lf 136904835670185) (lf 3391859)) (node (lf 4228243499) (lf 120410282221763) (lf 140203907735727) (lf 105565330604086)))) (node (node (node (node (lf 13020446866) (lf 139650460008506) (lf 13020446866) (lf 13020446866)) (lf 62126769446957) (lf 14832738507) (lf 132507057660081)) (node (lf 828750302635278472) (lf 66524816023577) (lf 991319) (lf 141304224686273)) (node (lf 10805829785) (lf 139101174472861) (lf 9371950412022486253726) (lf 3522875)) (node (lf 8560081976655523119240) (lf 13356277955) (lf 130857655943338) (lf 3383707))) (node (node (node (lf 647215) (lf 136352864600136) (lf 647215) (lf 647215)) (lf 1080961229026328744) (lf 7449862223) (lf 2039989)) (node (lf 837756402579759250) (lf 106115288604825) (lf 122610379350219) (lf 3547567)) (node (lf 93469629776035) (lf 69823216705567) (lf 7181475939) (lf 3424597)) (node (lf 129205167022243) (lf 125358017388738) (lf 110016382146554406048989228) (lf 131951596797976))) (node (node (node (lf 3556941843) (lf 1867876) (lf 3556941843) (lf 3556941843)) (lf 11363446580124630417428) (lf 14027448521) (lf 1711436585126035516)) (node (lf 10805813397) (lf 105015911211163) (lf 8389369885) (lf 3277079)) (node (lf 1026915284316102818) (lf 140200551866543) (lf 128108474179749) (lf 3359083)) (node (lf 15906218155) (lf 128106595131529) (lf 9298240007367613317292) (lf 100067638165556))) (node (node (node (lf 118208171548823) (lf 138554572243056) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558581) (lf 6241804309) (lf 140754603065566)) (node (lf 6375858207) (lf 68723839311925) (lf 14967070935) (lf 3260715)) (node (lf 26940786663461) (lf 106115691389089) (lf 1117020815994978472) (lf 3375481)) (node (lf 7449600047) (lf 129206509461699) (lf 1144046262788374702) (lf 125356540198966)))) (node (node (node (node (lf 13423018121) (lf 125357211287616) (lf 13423018121) (lf 13423018121)) (lf 11216124835161333678124) (lf 15906513101) (lf 9445818464107210014928)) (node (lf 50031738740763) (lf 101717107974297) (lf 991305) (lf 17249018049)) (node (lf 12953329821) (lf 9298023808194401632412) (lf 17248805073) (lf 3408193)) (node (lf 1400875) (lf 1613893) (lf 68726792478821) (lf 3539327))) (node (node (node (lf 1695919) (lf 125358687682646) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 16040730831) (lf 138555109966004)) (node (lf 1946378261) (lf 7084382990303170461848) (lf 122060556427466) (lf 3195149)) (node (lf 55528894275619) (lf 106115691405495) (lf 7181459491) (lf 3391835)) (node (lf 3020251173) (lf 113812943986883) (lf 132507057873069) (lf 98967321215016))) (node (node (node (lf 99516071190675) (lf 138553766936676) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 16174948557) (lf 16980353213)) (node (lf 14832345237) (lf 103366643761306) (lf 139103053766861) (lf 3490077)) (node (lf 1368103) (lf 7084410014100092207262) (lf 136905372803301) (lf 3211631)) (node (lf 15906218149) (lf 1044949476249747592) (lf 69826572574767) (lf 117659824472116))) (node (node (node (lf 118209782210711) (lf 139654889193596) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558569) (lf 565269) (lf 1153061708313116862)) (node (lf 14966595743) (lf 68723570810909) (lf 14967038159) (lf 3375413)) (node (lf 10920724715757726105608) (lf 141300197728417) (lf 59930565173291) (lf 3473785)) (node (lf 16040468655) (lf 1053955576194228418) (lf 1974385) (lf 136351656640566)))) (node (node (node (node (lf 630829) (lf 136352327729216) (lf 630829) (lf 630829)) (lf 106114751783081) (lf 8707854109071898132676) (lf 9445818464106941382832)) (node (lf 102815008792731) (lf 101717107875993) (lf 1549304248285069336) (lf 3187075)) (node (lf 2617548835) (lf 35738356244535) (lf 14832771233) (lf 3391811)) (node (lf 102816082665643) (lf 6778626117) (lf 68726792478765) (lf 102264782405656))) (node (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 3691405347) (lf 14966972615) (lf 16712016057)) (node (lf 6241394717) (lf 34638576115739) (lf 122060489179290) (lf 3326221)) (node (lf 55528894341157) (lf 106115691372719) (lf 1603340847750594628) (lf 3342687)) (node (lf 4094042157) (lf 113263121064130) (lf 132507057823949) (lf 117659019165736))) (node (node (node (lf 30238247673875) (lf 2031736) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579116744491030) (lf 745555) (lf 210015244632158)) (node (lf 2214846491) (lf 68723839311931) (lf 1135028616763637916) (lf 3309861)) (node (lf 96218610196643) (lf 9371810785588483047582) (lf 128108474212521) (lf 3441009)) (node (lf 3288719403) (lf 12175256455500821782594) (lf 140203907735787) (lf 131953475846196))) (node (node (lf 1253401) (lf 66524279136281) (lf 6376054807) (lf 141304359002305)) (node (lf 12819095703) (lf 139101174472891) (lf 17114587295) (lf 3522869)) (node (lf 128104984289447) (lf 9445602264933595480224) (lf 13355929156955920744490) (lf 3375485)) (node (lf 12819226791) (lf 6241755211) (lf 1657386792661942320) (lf 109963645616186))))) (node (node (node (node (node (lf 1335443) (lf 131953878499386) (lf 1335443) (lf 1335443)) (lf 62125695688745) (lf 7315628109) (lf 141303419363561)) (node (lf 101715631349897) (lf 66524279119913) (lf 122060220711062) (lf 141304358904001)) (node (lf 35736342732825) (lf 106115557138605) (lf 140202699612319) (lf 3359035)) (node (lf 128104984289417) (lf 6644359235) (lf 130857723322538) (lf 3506557))) (node (node (node (lf 13691617436) (lf 1638472) (lf 13691617436) (lf 13691617436)) (lf 132504104607917) (lf 6375989323) (lf 203416228479026)) (node (lf 120407194820755) (lf 136902151184565) (lf 12765570287955625001034) (lf 3416479)) (node (lf 6644129827) (lf 69823350956063) (lf 1153043565163184288) (lf 3178833)) (node (lf 102816082649251) (lf 112163609419970) (lf 68727060930605) (lf 125354526933016))) (node (node (node (lf 84672462880915) (lf 128657491050586) (lf 84672462880915) (lf 84672462880915)) (lf 31339638464533) (lf 62127843418185) (lf 208915598770236)) (node (lf 10537361557) (lf 11584834533905444192282) (lf 68725718605901) (lf 3293455)) (node (lf 99517413531813) (lf 105015911309487) (lf 130307766132933) (lf 3391845)) (node (lf 11879686315) (lf 128106595147973) (lf 9298240007368016167084) (lf 131952670539816))) (node (node (node (lf 100615582834835) (lf 138554169589866) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552431766) (lf 6107586579) (lf 141304358887647)) (node (lf 4228112411) (lf 68723570860061) (lf 69825364418639) (lf 3457321)) (node (lf 100067236446375) (lf 11806208975238779502624) (lf 1117024664621449416) (lf 3424627)) (node (lf 7449468971) (lf 129206375243971) (lf 140203773485263) (lf 109963377180726)))) (node (node (node (node (lf 145140366901257) (lf 109964048269376) (lf 145140366901257) (lf 145140366901257)) (lf 62126769446953) (lf 15906480331) (lf 141303419314385)) (node (lf 828750302635262088) (lf 66524279021593) (lf 712729) (lf 17249050817)) (node (lf 12953329823) (lf 7084401006900703232156) (lf 14967087313) (lf 3277119)) (node (lf 8560118005452542083208) (lf 13624713411) (lf 1941613) (lf 3408255))) (node (node (node (lf 148439304618014) (lf 138551887888456) (lf 148439304618014) (lf 148439304618014)) (lf 1080969475564880044) (lf 14027448523) (lf 2072805)) (node (lf 981871590655615122) (lf 136902151184553) (lf 122610379350171) (lf 3383707)) (node (lf 1351717) (lf 69823216672815) (lf 6778806339) (lf 3424599)) (node (lf 837765199746654370) (lf 125358017413317) (lf 132507057873125) (lf 136349643374616))) (node (node (node (lf 3556974613) (lf 128658162139236) (lf 3556974613) (lf 3556974613)) (lf 11363464594523139899412) (lf 16174948559) (lf 1711436585126035516)) (node (lf 12684894365) (lf 104466222637226) (lf 14832853197) (lf 3162395)) (node (lf 1026919682362613922) (lf 140200551866527) (lf 15906676933) (lf 3391851)) (node (lf 12685025453) (lf 1044949476249747652) (lf 1957999) (lf 102266661453876))) (node (node (node (lf 118209782161559) (lf 139654083887216) (lf 118209782161559) (lf 118209782161559)) (lf 31339772813353) (lf 5570600981) (lf 140754603065534)) (node (lf 10805829787) (lf 68723839311917) (lf 14967070927) (lf 3309867)) (node (lf 31339370061861) (lf 141300197744825) (lf 1117024664621220008) (lf 3408249)) (node (lf 11879702699) (lf 129207314800843) (lf 1080995317913600174) (lf 1490998)))) (node (node (node (node (lf 13423149193) (lf 1572928) (lf 13423149193) (lf 13423149193)) (lf 97318524526761) (lf 14832738501) (lf 9445818464107210014896)) (node (lf 50031738707987) (lf 106115288719529) (lf 598041) (lf 17248952513)) (node (lf 12953329817) (lf 9298010295745849426076) (lf 14966988961) (lf 3440961)) (node (lf 58827831894059) (lf 55530505150531) (lf 59930565189709) (lf 92369177608216))) (node (node (node (lf 13825851550) (lf 1753174) (lf 13825851550) (lf 13825851550)) (lf 3557187619) (lf 13893198023) (lf 2039929)) (node (lf 6241361947) (lf 9150418326558640242840) (lf 999920078253801626) (lf 3244301)) (node (lf 29140078370853) (lf 106115691405487) (lf 13060772240729089523746) (lf 3440987)) (node (lf 4094009387) (lf 118210990497987) (lf 139104127639757) (lf 100066832859176))) (node (node (node (lf 99516339658901) (lf 139653278580836) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 16174948553) (lf 1153060608667254972)) (node (lf 14832607389) (lf 104466155389082) (lf 139103053766813) (lf 3277089)) (node (lf 30239724216359) (lf 9371810785588751548590) (lf 132506789388489) (lf 3285391)) (node (lf 15906349229) (lf 1044949476249731208) (lf 69826438324303) (lf 125356405981236))) (node (node (lf 819742003801809042) (lf 35737953558553) (lf 6241689621) (lf 140203706269886)) (node (lf 10671579287) (lf 106115557187765) (lf 17114587351) (lf 3391797)) (node (lf 10920724719606218145800) (lf 7121298999747529801888) (lf 61030076801067) (lf 3539321)) (node (lf 11745452199) (lf 1053962173398221003) (lf 62129856946225) (lf 138550679928886)))) (node (node (node (node (lf 147339658756124) (lf 138551351017536) (lf 147339658756124) (lf 147339658756124)) (lf 132503030849705) (lf 1695823) (lf 9445818463007429755056)) (node (lf 120407194837147) (lf 136901614297257) (lf 1794139) (lf 3195139)) (node (lf 2885984291) (lf 35738356244511) (lf 17248788641) (lf 3227975)) (node (lf 129204361732267) (lf 112713432342723) (lf 68727060930661) (lf 105563317338136))) (node (node (node (lf 5570256915) (lf 138552827412566) (lf 5570256915) (lf 5570256915)) (lf 3691405331) (lf 16040714439) (lf 141303956185273)) (node (lf 6241361941) (lf 11584834534455804051498) (lf 1810525) (lf 3162383)) (node (lf 10773348923201055662114) (lf 106115691372703) (lf 1603340847750594596) (lf 3514795)) (node (lf 7315267629) (lf 117661570236615) (lf 132507057823917) (lf 119858042454056))) (node (node (node (lf 47832447000599) (lf 2064508) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 680003) (lf 210015244632126)) (node (lf 2214846487) (lf 33539064504365) (lf 1826911) (lf 3162407)) (node (lf 100616656707747) (lf 9371806279240076607646) (lf 136905372803273) (lf 3457393)) (node (lf 3288719399) (lf 12175328513094859710530) (lf 132507192090831) (lf 136351522422836))) (node (node (lf 88520954929301) (lf 35737953542185) (lf 12617996332616565440534) (lf 141304358969585)) (node (lf 14966579351) (lf 103916399665325) (lf 122610245099727) (lf 3359031)) (node (lf 128105521160359) (lf 9445602264933327044768) (lf 131407546245323) (lf 3391869)) (node (lf 16040452263) (lf 7315497035) (lf 1657386792527724592) (lf 117660227125306))))))
set_option maxRecDepth 524288 in
private def p2444153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191a3a0c02301591c8e2c281cd0b9904a609487228e7f04ec465473b846a09fc09d82488e6b0c7413a83628e670fc41c941cd8b0a07342c647238392052a388c33511c508be0f7822e803f1c4400f402f8e7600ba35cc7570d711a8e3ab86a2800b1dac00246db8ed61b6a365c76b0d9514de3bd85368e3b1dec39146eb8ef61baa35ec7790d791ba63bc86e88dbf1de436f46278ee6189a38dc7810ec90e2e3c0838a8e1b1e0439a47098f021c2236ac78d0e651b1e38d870c81871cfc06146278ece189a362c7690c4d14de3a185368d7b1d0429b438b8e3a0e2a061c6d5018500be363802e8d731b14017401f8d7a007a35bc6b7003d1a8e35c801e800b1a8c00249c7856626324c0c299130119d63438674924b1a3c492415183920542366c40b0d9908be0e3822e938b009418c49c388960f424e0c3ef0b0926fe0888380937b1104219861c9377185c21a861e937300441ea49b78022023a4dac2490df31dcc37c474f8f021d3a4d9c0c506f526c607d82d0935f16cc2da8026935b069416746bf8d7e00ba4d5c1ed03d609624d4c0bf04951aee00f873b0d75269e06a8522934b164c32349a38c2e105430e469f8d3e001235ac01f0d6a1bca4d0c1ab059d267e02180c700b105460948150933b04ac167499b802202324ccc01107ad265e4848646932b06b4167499385b20de24c8c5010ced263e06282d0931b1594320498b877612022e3c69708ae18722dfc5fb0c8e23743ad440f85ae0b3c064840e8b7b16fc2de45c58b8a00942e3498984760ca416049879126197c1acc3210fc90d5e1ac803106ad261645b82489307136426d8026861f008c012830e86b704041ad4981867e01ac131497f900a0b7440c497d863a09623b2c7650c4d25ee2f2834d0cdd25e610f85e50c3925de1a9867092eb08d411987e292e714b442c46bf8ef21afa366c38f07e9018601780610d8a1d5c3664971846a09224b7c7830c991cb63b9872c8e931dcc3a447198012011438c496d8b9e161a4b5c94f0dcd1d863c985fd0ebf1d843af49698642197a4b3c591127d25962ab861e8d871b0c01749638b2619124b0c94f125d257e25f864892bb0b8c324477f850618e2353c6a70efe24ba4adc12b03611dc631c859f0ee125664a7864892af242432449558c8a254e484865c92a31dc431c494f91ce1e0a466c5f10b091d8e466802e8e0709643c886af8ee61c0a23ac6270ec61abc37a8745049a11d42a0494d80de0a64046494b80de02324a4c2db0581251e35787630c4d251610785fa9287174432e4941917214fa49fc52d0a7d1c661fa84bc8d5b1ab438c46a98f061aa43a4853e927b24e4441c8830e91017e02f893b863a096a44cc89904b524e62ca8646926f14b4455c5910a791a7e3bd869e8d431a841cc88aa914b229401749358466096a499c595111d2216141823505b60922359c6b3003d1dc644287708d3b0c6c167469b8d3a1a6a498c5950c8924be1768648925b08d4495c04f049524a629e88850e911d6601785db0d8e1cec3ac47218ef21c82189c38f08160eb2188c31300420c42479c45511e5235e18688d6924f0a5c1304925822a136c29249238cda19c41a288c69243106c01384db0b95247e20b83ac89af03c407e837c89ab135c26a491d87760e4a33ac3430bca19d248dc3410ce124661568917822e023248ac61f03ea1852489c15d031d243e27a84878772121a37bc90f0ded2446191865e921f1a9c486c76f0c71242e322890991a61df245fc5dd117d1cbe19186608e1f1dcc3974333805e0ccc36287570e1d109621184248d931cf4352c02f0d4a1b22483c2e30581241605582d68b7b16f401346e58ee61b92481c8d30e89240647f864891e716f430f45c18b8223ca47fc8830df123f619a826291f707f401b4425884a197247cc7810ded23de3c5865c91eb13b424147478f021d1a479c5c3004d23c627b867091df1e2c33048ed8d521dc2367c7790d9d1e2e3c586af11d71db431c48e98ee21dcc38b48e78d521dc431c48e58cc210b432f46c1805e026c36086d18ef61b42471c2fd05a12386114837e8dcf0b7432446ab8d561b9a46fc4ff07de12f246ec7810efd236e26f848291b3115c29446fd8d5a1bf246bc30b004d1cae3c0872a91ab1db4469c78d0f151d763b887730eb9234628084888dc71dac37148cf857e1c1e3578706919b1b0c38fc76b0e3d22de45b86f68ddb1b4c3ab86ec919708d4171824891930e6c2a048c7887e2302462c1ad0b1915ee29685910af5230e29685950af11d362968595111e15e43be878d0e9923061008036917f19fc33648bd8bc622ee33c866c91731d1c45bc7810edd22d605584b891670ce4168474b8d561d2a458c05f04b522be35386f7049522b6350804d11571a7c002489b800a04f444d44d589aa009a207c5870b1a075c2078026915307f409648a7825e04b2452c6c11147007c35ac6a10d69228634e804d0d371a6c002489f87e2162a44ec0051137007c34d87790d6522663b686ff8f1a1bfa44bc5b90b6e009a44ac2f705a1224e194865e9123167c447c2ed0c8d22361da83eb0725222e002802f0d3e1dec36048898d8200ba443c049008d221632288838d521e0a440c38f0b0921fe14187e490fb1f9414587b690f71f9c24887e890f321dc3f282830f9921de13982790fa1) (ReplayFast.packedGroup 6 0x228627c84f5006d20ae49b8903128505d60ba882b10be228442e46c58e961b12450c2870c7218bc3b78495046a23e43a388a110492a261958a058baa197a4a6c39b126d23a608b829906f520ae43586b9892a20aa255c117129905d60ba89ed0d7221b440f84ab064223a454546b993da1ae4544417582ea217442f82870c721dbc47c82350e8e18bc42688a182762a4c126846f0e3614bc29888a082f3174432f417590d621b4143890d050e0d841e182350e8e23e4502862f10a204ec1268639009e11bc02687750eda1a8435586b10de6003c0bc817503be085251ec4d109da1492170c23505c228f2450c23513e6285c12688a10d652a4e1ce85a114192a4624c885c951f03a42bb4a8993da288440b89ef86422a2c4f78660944321ac477881a93db0a1c13f881c8d7327b435c8a2115122a3631c885c95131ddc3568a8b102d288626f8321139220743cf8971891a290235cc9ed046a0a145108a890c7220743b082db0e2e1c5438986f90e12234c4f9897105821ae415f4a898ede23e45444a8b85b627e2544c285046a18bc53c804f05b6093409d8814950f1cec4214a21850a08d4190881d0c721dbc47c8a2093db21ac143881b05b6283c31788508ec3207416d89ec840f17541038760950b0b940f5c5a70c8d05de0f181eb02ed2a0e0e18646950308540df82e50c8d1d863b0865e94570cfc51546d78a660012084c6d7021129360938a4c94ff1be41254a7d8996133453a89e6948f04ec5238a3094f7132c26689e708e6293a52ac6bb0dde0b8c11a8a5494cb0b8c37a86fd11a61e2432e895d0c8e174c26584cd0b4e279a35cc8e50cbe04c407481e70aef22242e88a6488bf08d43be8707057e079c16087830df200bc35c88890dde1b4c2bb846108be026c0988a3c91ff23fc4ae4a79850a24aa539c6f9125529564658a5514e529de0b785fc94eb082c2d385fa87631984196876b0762018423f40b98baa066c059c6bb0ddd006600c8235017202cc1278a73858a04c40cd4a7186421982527c23505be293a537c43707e929ae53584b494db1ba40cd476390ca14b442944ab8ec621c21fec4a907fa12aa535c0fb09751b5e35c86d694d308d453446c1846a092c16082bf009a03a43604a6985c226a2533c40711452996375819a877b0e4421b83bc94c70b14530c1950b0d27ae241806f0f5d278e172864703720afa214c32d0656222215ec23b13d5025e3c1877d0daa12a42538097057a10a44f1862694bf0f6c2534a5d898624244ae4a578986295a52dc9090cc12966315884294af253c4ae40e581ca00ec04d4a5581ce2922529c0bf14a31bdc12548cf846a233a3bdc5710ef5293e09b824e949b15d40cd4a4b92e227cc098889c949308d44f9824b0d4600e4369809a8aef08d43c1877d0df2189c38382c1057e049c2bb819b003204dc04d8a47809a093a51dc23505c6291447287910f1e1be446e8709142e27cc4ae82c1099628ec36786b2948b08d417186b90d7e1b4c522895d0c8e132c26686b3119f27cc0dc88cf0de9291611a87830efa1be43838a3b0581290e3f28a4193fa204251fc577033528f6028824e947708d450b824b009a026a51cc55f0c8128de3158814945b18ac3d34a1d943a18ac41a8a2d0fd928d61438639050e08d4171876f0eda237447c870912ba191c5028971142e092c2038131009a11b435986b7000a251c36786e90a66026c519c19b05891a8651889470a8209043504a318a6214bc34f4a2f80c603ac12d445f88be118434f412b825606ba030c32d00c1236e380878f04b6198402d88da945b2604037848304c613fc515c33d006d28a622d8840944f208418e87f8944b096c3fa4a23812212e2365c0910581018e12d89ab0d96018a510c04f049a04ec3178814943f286c0cd45438736150a376c09b0dda066a50ec2b105361e6a50dc45f0a66189a50cc1a30b0d285e11a82e1142b01441254a1381ea0df2508c6d10dd6066c16280390135165e29685d90b2d283e09d86f712e1283609d85428d83079c3604a0b88721b32504c2c10d8e1e52503c2050bf9281614389f3846a27ca501c24d08df188423785409403117c230869a811301bc044446788ce0012477c321051623ba4ffc9e10c7127f6037848293f714cc232871a93db1f244f6886a93f3083c1b149f7853227d6037826293e70b7c09b82489117119c2328095111527c610785fc93df1ab43ca49ed841e09fc1b149eb8652096a4f4c78f0cb9165e29f88890b2e228a4f3c32d065622923b1c2870c7110ae04b889c87630cac32e842b0ec60ec24f2c2350e35018619580608d971b2c36149e38a5e14c444549e193c20a2c14187b493c31ee414387d093bf1e4447689dd8c72276e4ed827b050e1f324edc7b504e61eda39dc2db0e75276611d825893af10cc21e83d493ab06b420749d3900a206418e82c093a327443db828f0f35274613e827b0f2d273e3f885950fd927360fd81ff0259272e01a84390b1a07340d74779887a0f021acc3590ef1272619083290fc90d66330876b06b11e063c088e390d2165442b478d81f602b23c0c8690ee6215a3bdc9730b2a14f23bcc7fb0e5e1f8a3b9c52d0a791d9e3b388630b2a21423b5c3290cc11da607f80788ecf164c2cf884e8ecb01cc1314757845a07440e385868e870b8c2cf873f11fe)) (q (ReplayFast.packedGroup 6 0x8d417187830df21d24195832d1112018409d859f148e14fa030c0e50efa234c3c186f907620a14135832913de18ac40a87a71086045c0308a1c81cb257426189ef06520b8c323859f0b261694542895d07620a141958235099a29ec53286a30d76174c36986ef0cba1e443c787930e1e1c243af862b102a210c3d38a1d08b611cc07243b186560cb4171823507621e0c3be86f90e0e1b5446988cb049627cc32e89430262174c44486eb03360b1405a80391146284434f84c71116297a1d8c2e30c8e164c2d2895d150a0cac1d889e70ba619743c8878f0df21c242618a5487630cac196823514d202dc37d86f50d561c1c46982c50cba174c2fb83b1033611fe01786ee876304c40918170870b0b8c11a811b0cc21e443c786f911ba25743158851027611cc127411b86360ca419583210fe6206c14d86950c560984428815502360a143d6811706fe081e1bd81f1039e08b208dc13b05c61cfc37d86fd0d561e240b8895d0c8e06fc54084cd09961ad2044c17501120e1205cca790f5d02261d880b909be046c044828504de1ebc3fa820709c211fa103c3b1017209bc3fa82850f5e137c17189fd107a13a427382070efa15ce469845f0cbd081e4f682850f5e045c171895d0c8e2a1425f85a50a46111426688a3040d022608d83b105c608d404484e309ca128c3c1877d0df21c1c46988cb13e60afc544865f026215da251c4e509c60b8c11a895d150a128c26384c90582228c36388890f2a2a22044c3b1011206cc3be4089876202e4171823512ba191c2d284cd03661c4c37a8761049629e402487af022e15cc07484e901d60b0441e870b01121abc512457385c608d451d8a4914122a220d9c2e3046a1c1c46982c1151223940748a4482370ec405c84df06521fd408d82850f5e15cc3c189fd0df220f427083b101720a143d785730efa1c1c3c2875f0f060c8440e811706521fd432d84df05c608d44fe883d09ce29f422d8947036617e42d285a7115b279c53b82e08367116c214884b0e5a0cac1968235088a148c26984cf004e06cc3c584010dee11e450d853511591e2e195832d0d7e1c9c24584488def1b4411a801b080211e40268a110136049c162457392ba2a1419487f509be29ec273847f93fa20f208dc3b101720b8c11a847f0dea1bf4383878912ba191c54285a50b26046c42584e314b9046e25f83290fea0cac26f84cd14f61acc27386e9107a23d424084b5097201cc1c88091001a0b1408d819a88ff02e4190881d06521fd417182351196092c098804908fe1df42b984e1154d15ce3838235049601244f98321103a0ca43fa832b065a29e450b804d0f5e045c044883d09ce116c2148947142214cc34f447f93e60ca43fa84df05c608d44ae864714d216944f384e7107a29e44f540b985c608d414386390ede1db446e88f90e12234c4ae8647150a09245448a690b4a164c098847f057e02e432f447f94d208d417186b314aa1ba42518a3288430afc2b9865e876321ac14382e3046a0ec421086f50dfa1c1c4698789057e0b0432f895d03ce03a42518a3a884321ac1d882e309be08d453c87ad091a20ec21089fd0fe51086143878b05c6123414382350496013453c865f11ca10844ae87830d5e28ba210c28707b708d4171847304950ec614386f70642206c19487f3050e0b8c11a824b009229e43d6811701120e1e246883a870b05d41c289ed144227bc531881d0c721db446983b10cc10e160ba82e3046a27dc1c386610f221e3c37c88dd0e1225743238a85057e0b0425f858f0b4a164c0ca8091016e108414388650d66161c2c586e90876130c42584b909da20f422d8384870f0b8c321823506360ca41ed826b050e0a143fa87af04c6045c02d806f107a18d429c8a6508b601843c8878f0e1e189c46e847f12ba191c5428387099a132c23985930d66093c09886bc87b70ca4171823514c6092c0248a4f0fea0f6c553ca79107a1ebc08b8088949f18e43b688d307630ec432e49f785c608d4435828713ee19843c8878f0df22374125847312b927de18d83290fe6123424c883b13ee1eb2210c0b705c6232c09886b30dd2066c01484c314910ec62e989f305c618e43b788dd12ba191c53485a513cd0e1631381270336076c2f840e5849e08d4098816f033617f4162842101ca11fa030c45b046a19744a185d3070a0124026808f00c2005c1e185370f061c3c313847f070e0ec229bc95d150a29ea1c2c42905c608d4527824f026204ec53d895d0f061cb43138479070a14da53dc4cd0996279a52ec4c70992279a1edca7b08c629741ed4aa591ba130c4ae43db8cba174c465813113e608d4171824b0852285c02684c313ce1a7c4ae83db15471df436a84a694f70cac4f982e314f61e3c46e870912ba191c26684cb0b26295253dc65d0ba6250c195832d119604c44f9823505c6092c2148a1714f628444ae8aa18d8e1e22531c2e3046a1bd437e870711a61e243bb86610cba250c4ae8647150a18e42e785d310ca163c2d289e7016e298a044c29901112a7e08b852492570a044954a9d8d2a045c15885250a52190420983c9086211621d4c3c7071a0ea2103c8890852081a364c6c909d52a6e292852b086611624f7c27f13dd05d60ba8a998c52217a4b3c13b12cd2a5e4a18858952b12543dd417582ea1f0a545c7270891) (q (ReplayFast.packedGroup 6 0x1a4c51c472985b2257a198c33104b603ac33041eb85e607aa387c4cb0c890f76313896e87070e0c1ee46fd815212e237dc3450d1213f433846f785fa0b3a375c67d124502ee1b480bb06c51b9633d866c8dc313c433846c782c20cf413346c5865e26ac32f46bd8276250431c46b589f622f2352c20f0e691a0e19d86830ce11a8602885f7873a0e6444e45a7928e1df22bbc13d127d15ce01180210b95153e2af83d68a6f1e0c323453188ae0f52274c38d0781139e22b852a894722bc38041cb85a2072c16b449d8bf21d7431c446f85da09fc09d842088bf14b42e8853d128a1d1c3ad44298a5a1b144b344218e921be429f83f98c4609221edc0f502310f16362853c876312e425e80d7081a009a16fc531046e189a126c1351135082e2d5864683cf14c411b871a836b1a24478407781ee01da0adc0ed1111012e02582390495046e06182bb0236190c0ad83110d2e0b8c194831b03ce082c10a81b50fe9082e0f380c30576046c321815b06221a5c171832906361fb40daca91036a09320f3c0c30576046c321815b06221a5c194831b05be079c3fa81b50f5d079e16f80c30576046c321815b06221a5c194831b0416005c24a87e703ce1e82105c2870576190c1058310870b045c04741e78532045c1bf808f039e034c18b415b82360b8c19083290636030c1c28a9102b608540f3415b902a1a5c0ad438586420ca418d80c305be0e140f3c81d0d2e079a1c2c28702360cac1968a571469082e4a780c30d2e115c4ae84bf0a56045c009820a85bf046c19080c300fa126440e80130416125c416424d8f5e1e9c10ac287141d082e34b84570aae0f5c2a783a50c2a187c2e78227004e04542958529097e137c4a9895c83cf1fd447487ae82372a6408d41b389c6197208dc0c310ba0c84194831b0576046c24c81b30fee207c3d88697036b045c14c837f039e0c5c06b80d30a56023c22b801683670a1c16c8499141e0c84317868b102a1e9c18588d7022e260c0b8c4550a55046e143832106520c6c08d8a0f093205c4345862f02b720543f688e90f4d046e19083290636046c24c8170823717d4194832b06420b7c08d831b0d1618bc40a87ed02b6260c1138379053212643d3415b8d16195c2e0811502b5046e1438235027618e43b787750eda1d1c47c86ab049a013423786a10e361b843798531023505d6113837c82e7117425441718fee207c3d8869711d105be113861a82b70df4098c60d0a55046e0ad821502e1030e00187c2812f22dc1254089823e06d40cd4061891a1ef2016c4990f2d00ae3de801d89da27f200cc121027d000e0ba808900c2046c00c82e3046a000c09d859f0c8e1e0c3be87490df21c1c469853f05822a2447280e9148e2222001c01d050a09bc31b82e3046a000c3c187850efa1b943af870711a60afc1608a890cbe239407485d108be222435f86c309c2117437587310dc6189c093819b02b604dc2d3820b093a05cc1e285fe8007007413f826f050a137c171823512ba191c54284a3099613342c986a311461acc369802b09d2139c22d888915121e443c786270e120afc1608097000500ae51683b11485007617182350056007406186f50059030e4ae84c3036500b61ed895c805700ac01684e3147500763c1877d0df21c1c46988cb13e60afc1608a890cbe04c4547401980c2196c08d83850f061e143be87490df21d7c46980190276167c1708a9314ea17e450688a3084a0e6c394844880330b8c1c287830df21df446987070f0a1d7c3c383f9050a0cac31b8a2d02de16942d3859303ce0074271842913ce1bac02880190126030a00ec63707f20e143c187850ebe1df438388d302de169c2d286f9050a196c26f842109ce0074456442186520c8451683b1148227221d8ca2d143a29620f3c4df097e079c1d8416f85c61be4142865b06560cb42fc842508521afc398801d09c210842df8a7502de0b844514421888e127200ec32d06561a9439e86c3046a0b8c32d8a7d08521cb4275845b0c4e1e2c200801d08f2286c29a804d0009007600e86f6870b0b8c323859f07090fe632d832b0c6e0b8c11a8743070a1e0c3c2877d0df21d7c38388d314f2285c465824b13e604c402683f90bf216942c989e709c629521fcc32b065a109421486bf13ce1a7c3988447143612742708a10870b0ca418d84df0576257429b84bf0986139c1c283b1864228da1c2c6950a4a043c08a862b0fda210c41a829b09721d9405641e78d2a2a7a08dc0610236137c17181e704fe0a1440d87ad0d2a045c2928a9d097e12044ae883b0efa13a427384e10ae5079e1718235070a1e0c3be86f90e0e234c465824b13e60afc160865f11ca04c402680e903ce1b0c01780050dde287a1c2c2e3046a257432384cb099a233c35d88a30ea20e142d6873f0dea1c1c46982bf0582197c47280e903ce22221c2c23501ca1be450d824b009a292a072c70b0f221082030c2e3046a0e1403086610f221e3c46e870912ba191c54282bf058216942cf8593016e1a8c35d86b30da61bbc26180970336280401486270007026c00186bc812f1be40988127049e11b43134061870a03943be88d30cba174c4a1864300c2130c22e877d046a251c36a84a707120f64469865d0b9e0cac1968889012e1c741ef862b07f21c8c427406181ca1df4469865d0ba6) (ReplayFast.packedGroup 6 0x8741118037004e0ee427a844d07a2105c2914155802224640348117136e015c18384ab0fda016c0c48155037e0ddc17b825d10010c1e0a38143004e003422883b7073e0f420dfc011123201b458f88fa8377184430581d882db0c24183802682b312e425a80a307d2009a092c2ed024a0d8c12481bb02da056436c813e817b0bb438b87830f221d841b2888f125e06fc51680bd14cd1e560828794969f0a8414f8012935b0c0c4d64b4d969a1e7c13c879a969b0a3413e87e487b714ac1ed852094ef04341a9806b0205297646e86e683671dbc3b688dd11a62a2453b8a5d0ba606ca52ec32d150a297435f82e694ef1db44698a890ede2374542866111ca139435f888914ee0b9a4ecc31d13b106a60d480369697057c2b7460f8c1e14925a4c2fb05f2009a182c3050606009a5a3c33504c12d163de828b10211d6632f88e50eb12d0e0d082ce968316142c581fb167f177c01b4b3d859e0b440d28b3b8146009a4a5c29d1295292e2968a4a96730a744fa404b8502012a59bc66f157209a259ac2790c712cce43783231035276613c89d896631494294841308b127664ec86388c0b225c2c346038c061812597c43b097a234425a80cb15c12cb61a682cf03f619da4d8c101136106be2c5858503f606ba595c1f9035d2826157869314110fce21b839107e50fb600583ed03612ca61f4802709a6027c25c4b2780e609a2570c0f715c12c6e0808b1a964b028c16a4b2381fa120a590c3b91142120258fc4f515912c7624a87d2963703e425c46df8022062236cc6df0db12c661a98b1786a200da177c48d0fa90836177820d06c529b608b852893b31ddc356876d0dfe1dbc38488dd05ba08ec3738a63150a276416082bf080e02dc2c986b3024a048c5364b158bc619b2589c5630c3d2c3600883d08c1b0d141a1803682632c343068b130cae170408a813107012c4e4c185131623089c1c0460d961a2c442e08651022a149c306838096232c3457c87df0cae260c1138b1107012c3657c87df161a2c4608b8b0f89321e62586c8d708aa19542954b0b8ca205bc4c144e989d22c260c18012960f0acc4db425d865208ec12e4b058c761482581c6810ce12c060e3822a95ff145c08a89af0c35249e0b089268ccb1c6c3c7866495fb0fc41f480a30156009c2bf800c95f7298c484c90914e12be631687d8922f0ac448b4af78abe115c398852105620abc0098af58a9e2bce1ea838d123d2bc62af83ce95df1f3c11d87cc95db10341fa4aeb84da24ea574c5a70c892b9e136827f0f6d2b9625e84b5019602b2571c8070b3e2002570c04501592afe3388abf0cd92b7e0fc858c95bb01a402c808e95b701b42414ad982c20982207c1ab081d2b5e1a88ace95ab0d141a7881f05b6202a569c50915a3179c3364acf8bd219ba566c2010bdd2b2e2848ac987721202251c4a311612b1e245882e87830f04562c3d307aa10441d64ac38d022b0647884f7090619b42408abf81fa231a55ec01103252aee0088190957307fc01b45ed80ea120a08dc2430235000e0b5800288bf164422f40c38cb2030a2bbc5990aed17ae2f580350bd9046e0b5811a8007196400140c38486030a35ec2870d79272e22089ca8d8f0a5c3634a4d83722932095c1f7025501de022807693e701144f94ab78f06192255ac34b04c12ace037829504c92ac600480ac955f228c0ad4aad809e09c412546a585ba1a92555c2e30c8d2aa61918258954f06b42c34a9f85da11bc29b4a9d94021c6a549c15f04c10dae0038058842712cc16841e186ca0dac0f0821285cb0bbc323420b85ca082a548c2d912af255c32f44e98a9e13a41ea4a8f864e1982540c153025929f614586388b47168c3594a7b817a0d9253bc4c9098e228a53ac2f11437133432442098412286a532c5d5065e197a531c2dd0c8d297e211842d0bf1295e1f884b494ab083c1b5417f84d205fc1314a4f81560b52525c5950a7d24a62cf89289493130c3224a478e961e144484a4583d20d92521c0ab09752906047808d008201ea51dc3d509d20f5a454c1ad0b150c0617f8301004d15fe2bf81d51152103a502c1e114090b9e32286490b4a0b9c35944678836035c013446588ca119a51cc0c5015d28de3a486f907f2150251ac50b14670d143384a2f868619ba516c65f11ca038c0f18888944b115c34b852a9443007c3a985ac943f14ec1fc4a1d8c7222e449b4259846609b412c4a1b841a229250ac0c901592846066837c930b09cc11989850c71056e211815a941f0bb4327424d873a0e641264a098ac2190247fc8ff119527de33c866e93e703dc03c46058c0a149a174c2e9027a09423adc4f10eb527be027825093d7043c1bf495f868206d24a9c3271149250633c8670927f0fbc2ef858491d312d4467c4410b0922f62f385050ced038e07080e30cc1181e33b86070ce116fe14c806f11f9118610782ed0b7d07a646e871483bf0a6408b8376824b07a40ef411d824a047412441df83be0d8a11fc23f08c21c6a45bc4c30c9122be1a682ce83770ba412481bb06c522b60d582d691371a9c38a46e38dc60562445c20106b9210e0d5834d05ad1e5625f85248f171be435786ad049209640b687608f0f130c2708a5b125d1d8617683628ebb0bac50a475b8d0a19b23a1c4df0cd91cf633088e50d911cd618c82d08e63)))) (q (q (ReplayFast.packedGroup 6 0x12025fac35717e7152448f4bf1975606942c3858b07de17c25f7c0fd006d2fb63f885930fe5272e2a489ca95432f9455043a780120fc41d34beb89a6009a5e3cbeb178e19125f5c95d17d31f744b187da97c300cc5f0436f840219b21b6c36d06de14a25f3c12d00192f7624c848d0f4529b63448a6c97a71f2443587df16ba20724e5cbd306ae2f742568bd10202247c00589cb006d2a864ae8aa1057d2f9617182dd0fa12f8e40086e710292a364768a8c945b08045164be1806a0d7a5cfc8a7173d2f7e4298871125221aa5e9c35709a20d5c20b83af123e1044189839517a62f740808763097e296c2af8bd597aa217a22fc7c308be213252dc85f03e6080426f84bf063613b4288861b114e191452d8bb297bb0d5c189891f00120e9e1d384bc97ab229c5c38bd497b720fc246887097ab19145df878297a700241d384f109792e7e3a388dd0c8a219a1d3c0cb01f202b21abc54917a60d5c1d38313173e290c25a8bd50b0a2f66220803697af157c2f84bd5840222040064bd38a920d5c1d38bd2812f18e411a809697a70c4c5cf8bd1006e272c25a4bd1840216121abc54906ad2f0e45a8bc30969049601b84391485047608e8124979f20c42488840979b200c11a82e301ca2aaa5d3c483174e12025e5c7ff01861f525e4c831091621025e3c8050b26201a4a4c23512912f1601a835497870e3c0064bc18f222efe3a4853d10992ed611a8707120d13fe27f8036974f01cc1dd800c974b011403c4b85900a20044048a1d100d24de25d8669815600321abc3570cd11d8e277803686af0d5c18983a706360e541008337069a07e40f98347097612d405582c90146137c00687630cae18a45c3868b09da22aa43fc87f0fea09b440e487f90ee21fa3b1c411072a1d8c1cf802703b204bc5da855f0ac62e9a3b1c4df177e13b43b1862d17091d8e5d288ab0cc21e443a48937091a1d8a5dfc61b0c762ef62768ba190ba2e3e246849510452e0e5d08bb10cc21e444768639171d0d5e1ab866986262e7c5c0803686af0d5c314831309760d5c25a866909be07cc100841106360e545c184ed170e22ae5d986610f221d2449b848d10a62194455886a97672104246887297071a2c30d466980620d0c3348ab18cae18c418780c915620eb21abc313097612d426f831b072a0d5c2788bb2818f21cc5c187e08087010c063435780621d041e681f303fa080420883950c36158c2af8ba9063619a442e84df06ae22e433084ed0a321e44476863904d609940228079018e023a433c85510ce22ac43647678ece191a471c8751042238c5d8888314c52eee246883e977312544144bb18f0221d23a0c3ab075e00243a04411879610441d74b958822186a18ac023004a0c521e3c3c7071a0eaa5c2cb87172a15845d8885510ea219c43686610b222e125d8c767148e19843c8878f0e92237429e8647102a0bb43eb4a4790ae1f844378821148e1e025cac85f172a21825cbc14103b12e0e42b886910de1fe41398a1c914f1d9c5d88854874f2e0c0058b97114e15345408bb9006e02a408084b70d9a0fa40d683a70b0e155c2f84bb983fa2ede0d3812c95030d341a78036914f2e5c5c1800b06360e541d683130756009445484b5020200dc47d81a7069a229c2b2855f176a18c45404bb589be2ece5c38861109a19843c887490a7a1d9c5d8c8670b2221b2453c101006e0d1c1a68337034e23ec4534bad969a18e25d2cba510e5229e45484df063621744538563174a19843c88749091a13b449b4ba590ae21a4410886f0ff209e450e48a7863622a44538ba6917321d445c8bac88bf216c42c845f102d2e8e42e8b87174a15043a5877517462ebe3de8a7d10212eb63e58a7d10412e5e2a48b96975708040fc8586972f002c1d6831300462e5a5d4c6970c352e9e5c384df09da2e942a087450e96234c3ba86610f96208453e8872974b20d45d1c48d10b92e863a2874b11a61dd4330863910e52e5e5cb8b9f820203e425b4b97800e2e5a063c0c701592e7611a8906819b022c04680cd00b12e6e22d883a97330f1c2404b97815a12ea5cacb950f2219825cac749172221325c9c7910e92213442f8b91970e15043bd87db02761f125c7c86510a61dec43848b991721e025c6c6850a412e2e2af855507552e2643a88730f96215c47186bd0fc12e1e4b9884c970715245c14b85920614f25c1c313170313bc25a4937906a20ec49b883896ff1f543ef84910fa52df618984b496f715241d64b798146034c16a4b7783fa0d725bac0f7008a01ea5b9c85f098621125b8c023004a0c5a5b7c69714d905c634b817096db08745b5c33d06fd2da62ef85e1006d2d9e204839296cb00c401985ee96c7051c12a4b6180da00da215c093085527e614589f896bf0d4c27e867696bb164c2304b5b95420b025acc06f0532099a5abc5e513ed2d561a9803696a708740c44b51893212543d04b2985da0d92533c33505a128b60f9861a930301cc24441d18c3a18540e8822a92971b6c35b47c18b7a18623b0c6e705821b6625f8a228c2313cc59443098bc2087c30c430783e208b20aac639091a09ac24a8835104a05543e0827b05161fb440a825d956601bc4fa8981037f243c47d415584d600440aa881504f21fb44a58ab300de04340b0890f006d05560088919022e01b44db805702aa) (q (ReplayFast.packedGroup 6 0x6a45e18b43167506a65058a6b18ae30ba0c2c0fb030a102c45a84b50972056405481d307de06a4006440b837603ec4ba8c27126d084e5c58124830b03ec0dd818518b612d20c2c1bb01f626541098936824b061407d81bb16f604944fb840b07990496092818516f623a45a084f118612d060dd80fb04262dea092cb41037603ec0c28b7b024a25d645484b3188104964fb84b305ae06ac2c1800d12ea04925a0c18501f606ec5a08c5b88162cf21e6c9f70966310416b81a50356009c069800d079a0492629c21318612d065358b4093ef12ec165858a879b03fc0234185830a15244fb83cd01f606142a48c3d18a63166345865698a70e5417e8b7d90ba27fc3b78747170e21343ec854102761f0a4bfc85710d224f443a43cd8a9230f431a41858a9203ec6298c3d03762df45058a6b030a0b3c4ce815109de2eda0c2c0fb037630f42a48c5312fe2df450584bb0ace29ac16583cd0bd615a400384ef09da00dc5d8815d16ea080c0c280cd167d315e16781a70ec531561ab865c97ab17943438bd492ff15244bf485390ca21c449e885298a703ec5e18c2f941624da59dc4b50972102c59d4b4b8342312c1678b4b05b20be46288c2f0fe9314643b86390eda234c4308357189f311432f4c4d8fe20c8c40c4c2f90ca21ac617887096f712d42058b7a9897068409649cd8ce219bc28289cd0bdd31260bd820296672ccc3f94c478d2e1482622c81706461fba621c2ed1349295642e89e10c721dbc3bb88dd0d5a29544d2885a94ab218c40c8a550f8931060d682d6987b2fcc3168c3c927b24f43bd4c3f806e058c5db4c3d984e307461dcc3710b912de05484f3096d30e65db815d006d30de2468836986b123441a4bb7976e00da5c6c4f1171930ce454800c9863161460685f0985f26943c188ed10ba2cd440b487b90f61fd2613c549062503ee61780fb0a920eac2b2855f184e30b2617c62d01f5273e3c1877d0e92234c4e78893100530b64308c2b900630a606187d8919b303447488cc91ff04ec47f473b909a1f0c40b873b0fb1309e0dd80fb0dc31a0437040fb8a9203ea484c9090dcd309624687fe984718e414580609843192460fcbe5136726cc3e748e78f0627844734c1d89da12d260dca71102d3066309837e982f12344084c15808a0032513ca271019304e4018321102d23a61f788e897cf08640ec41a983522f9a608c1a90259233e1f788ce981f073c18b4bfd970213cc5fe84b897030fbc5c04be78b0e2ae45f34bb3857e039c04d419b858a0b040f2819a93670bb43fd40c9819226ca4e9c1af17ca26944e94a1182c609a2366c0d3142106be40d831d0fe503ee48f80fb006629ac36683e916f503ee0d780fa8083010400641af923e0c4c0d784b481f7247c07d81bb072a2df426f84f109de13b436684bb115715a45c38bb1176622ac6078329100220144158806981f1fb43f8882b0fe530362c281fb0b15302e13982890f353026401876b0fdd301e0cf8c07001906be48f83ad0626008c01281ae980f05740964c058fe61f74139824a97ff05040964bfd806217c404f4bf5814e00325d8c037171305841308269053a2e925c1c45b078927de2b183aa93971fec19187e2917317744fb40fb923e272c07d8b69117203ea577c2e305892ac60d4858693a3068c2c541af89761e3400381ae93970c4c535497594d60fa404f874b89e612e204fc09f014e1d2c0134315896a0c5425d48b9862616123a5ca1900190d664ba8aee82ab09840068163006d03ee0aa891f16fa0eac1e58313097603ec34584ed0a562ac408b8b3e862b03ec0214155939606ec1ca8bff09be13cc27683ab079a0f2c2b1831510ba21846038c0113a227741358a41022e0d6442f87910e921abc6048154862b21741ca891f09e613bc3a586cd075a12ec012802309be1e345708043006e001c0a683150d2e088430d85cf157219745c18266862b0c5412ac8b904d609544f04b838f2209ac47348b9970618e45fa8bfd0ede1d1c3bd885e8e972e1c01b8bb10e961e1443a886910e6215c5c488b912720a4c34b82211325240e404885310ca21c43fa85950ed6240c3b94c01970618e4602876f0e8e3002604c9cf0ef609ec3e249d190ba301c4e8863890ef21dc43f87cc980f1dbc3b6874711a6217c6008660980b202c19487f69803273c1948c009807215c43488751762220c4984c01980220024e7c9cf0fd930063bd8804939f1fc44e7877297ff247c5be4bfd90020c8440a4bf5900a0c8440c49cb87560f2c4e54bd58442186a4e5c4f10d0a247c290497f862613c425a488197c61924498897e837715240dd435790b6174442c41bb93962fd444081bb06ae105c25f8395075e157c3148bd497f713bc22141bb8a9206ea5efc1f903e607625ecc82d107b122c41e4ba38b26206a0ddc9cb17ea06ec440c38f0b162eac44082cd097a04045ec41bb86ae13441ab81bb097e0e545ea4a5b90a621942968bde913f06942c541bb837613441ab41bb86ae105c1d789cb17ea0e3c1c684110ac60e5452d84bd09a602a416682c9004e227c24081bb025e2e8c5b78b3f97ba21720ddc1bb03b228b43048443006d296e4e58bf5071e0e342088bfb06ae040452d8bab167e220252dc10109de296c01b4bfb869a0d3c01b85050bc6110a5fcc50117ee231c3364bf78a02) (ReplayFast.packedGroup 6 0x15bc1ab80ad0436183c1d880a3004e1e542258bb7187e267442f89dd18a20b643b788dd0c9212fc228852106ea148a225c44b07c20f2c20e479586ae086c3ca83b187620b423cac0ab01460034013876387ca18fe1e584b48c1f0d5c10d856f015a0094010863f033a183c167869905b2217c52a87950ec51e361db84808c7f0d5c10d81cb0156156c0d08037059e0b6417c869910be29543b18105097e12d421785268ab700dc446800c84370c6c10d865f066a277a2a4c0fd01aa011a288c3cb02b1117e5d589a08797133c5f543a997560e562f0840e871f0cdc18a40fb81f6155c5d040fb89da03ea133c3eb006d086e4f089ff11da086a07dc55701f62e8210dc8170fb202f442f40fb81f6155c0efcc1d03930ef424041bb83a60c6207dc4cf09a6009c2ac80fb037618cc34b81c906360cdc19c833510ba21844ed86390eda234c32f85cf02de113c01b41c9844e1a5c5a4855b06fa077c08781cb059e2e940d081c9043609a20ddc4cf09a6009c2ab8481077a053c2a5851081f7155c3a086330ab212fc07d8783126e19220a7c4bd015606840ce800d0776031a07dc8ed13fe2172063c037015212f2056c0c709a206ec3c686e1029e031c20b8549075e1e342b2838f075a002c0048411062603ec25f81bb072a12f42698ae1015a00cc01880ef18620594294863f0d2a300c133885f06ae273c440414f818e105c2a483af0f1a15941c783ad08220c4c1d480fb097e06ec1ca84bd09a602a4013889f0bd6110c01b845f0d2a0f2c0a7445f88be300a3c6cc3b018e105c2a480fb0752120210dc21b02c91dce4e48a268bfb10942fe476390ba239c31d474190e2199e24a882e8c7719243228be90c760bb45d1463b8fb624bc40c455b8d2e089c5a4837d06f2045c15b4511844e2d240ec40fb8a2206ec37080fa8a2303ec31485490a22031c25684df097e0e542058c0d18062e1c62a8b9f0f1d144607d80c7082e0e3e2aa855f075d086e0fb89cc81f7031c26880fa830b125441340fb830a137c06384bf072a13c4276821b01f6296c601848d107220ec415883481f7031c25f84ed09e2086c5ed841709a6009c289851101f6102c0c284df03760e845ec838f184a2f242b7835711ee242410b826b06fe305a10dc0c7082e134c01385130a1e14442058185097e06ec1ca821b0c36173c2ad838f09e213b427984df17b6300c32e878f11ba220432482d910a5156e07d83a117790e3e063841709a6009c25781bb0395061606384ad181a102a07dcbf3018f03ec1c780c70c5212d40c280fb018e0e3c0048549082212ec3c680c50c7614aa2a6cb87177d102e27784f3006d0e8e0fb8260829f0e8c005814f0c1e0e7c2b543cb85ee0a9c0f7418581f60e3c53584ef006e04940dd80c70dc213b425d80a3030a137c1ca83cb081615942ad88a7170e2f245e08c5488171b8426f83950a9218b42058c55148e21d2205c8a70f221e3c3a488dd0a9a215420588508a9b15343b987da8817213c3eb8c4310290f2e26f83950d2a0e8c1e582af043a264c20543cb8746137c005862d079515363b98a0d0f8907be16781ef06f10f2e0a783a3072a15ac205839f05b20f2a1d1c54d0746183e5a483cb92ea009a18ac22106f90616063862901f6031c0c2838f09e6157c2aa874109750956245848f0f41061607d84f309de00dc0638691071e12ec051818503761b84606855509da15842af84df072a095428b83af004a0c543168319059d0c5634882210c5a186c5e485cf1726197212ac6910aaa104429540c781f60e3c06384b4829b183c29140c781f60e3c00481bb0cce031c25d8a6b024a285432b854909e20e5453584bb0d16137c27784ed1155031e27880fb071e12ec33380090f1a03140928a6b037615240a680c70d32159c1e5852a818f00243c680c5142a0e542b484df09de00dc10e837704d60a8c14b8763018d05360dd80fb0cce0e3c0928549097600243c680c5004229ac50a831509be002c1ca885311c6158c43e814d04aa2172471c0fb0cce0e3c25d80090f1a152401183ae90fb238c40648538d2e13bc1be8221006d1d8e60089028ccf03ec1c784bb0146214c2a48a6b03761d8c282803716ae159c2b4839f004e0c0c10b86570cce21f23b1c0fb0a921d8c1cf89f70acd1d8e07d838f0976028c4298a6b0376009c181876293ef03ec1c784bb10a615243188a6b037627dc1cf856d16820bf4277803709be13b45c4885d10ee2cec5e74b4198b2214a59dc6390eda234c505cc450cc127de07d838f0976028c42985490c6204941ca80270606195c34683af0ac62df24e6c1f103b125fe17c8975833a2f9a3b1c763059d214e07d838f024a29ac25d80a3072a25d416c854910a618d4180839f09da2ee44bf893d10bd25d60dd885d059e25d41cf84ed171d25fe4128491106925d60138763833a1d8a49bc7d910be0bb440b487d833a31240ec486790fa0eae13c827b0f7106160f78184835306a401b4213833a0b3a0d4c4330882186a0c2c19d03f62e54013412594d623a4606803681f703ec61384b481f7049431480fb035206145058a6b024a30f40dd8c2f0426141401b87670a9218ec4e681d3075615940a947678cfe25ea109c1a9030a0b6426f839504261524205cb8712fe0d5c32e87910f1e1d2446e876710cd06a60c280fb0376))) (q (ReplayFast.packedGroup 6 0x21620d1c141034607622b6c2ad022e0e02275c3f1039903a607486c889ab12544124477814612f2039c07310b9114e05587a111be0b5c2818427835600da20ec325084d101637c80bc85cb0fc410d4215866a2cf2099cb49167901ce099802b0ada01cc3e1884d05ca16c4268868b0c6224dc32b87d909e613bc16c8215006e0ea440142e5880a114c172440590be107440b8405186d10761458a7d11de1dbc3b688030e8e237447c88d30cc20c6c59e82d90602191c32487d9143e04ec23b8540880b13b43ca4073805615b426f893700e507064d684d480e7176401581330ada1f0c42f81c109be101440b828b00e510163b688d30ede237422b82e50d2e1c942e786090bbe178432f80370636043c1be87290a4d0b962d980ad083901ce3b686ff11a61dbc46e874709be15c42fa849f06c229d41728c3708f601cc3f78c450cbe23942ed8029135613ac31184050e71176e3b686ff11a61dbc3a386c90bb60cc43aa8623080b101445142e58b560b92039c45711ea01d45b480730b6a182c481415585260ee41db8a2b02a901ce240848307720edc039888c87cb0f942468bae8f2b115c34b87250a52177c2f0810f006d1dee00e84990f610f961f287e48e4b115c34b87250b6a05ba392c027022a1e5220ec5b307d2133c20e46bd8eee1ab43b788dd05e229ec32445d9805621322cbc3e9083915f617a8a1a884f29d44a9413382662162202c39d0b5214f20d0c4990f5504ce0d0802b0ada1f0c42681330afa109c202457d8ede1e3c31c866104d609ec147831b0fde1ea44fa8c36884f1d1c46e8596826721345c3849f03821dbc09984058c62217a0e0c4df0c7209ec14787ef0f5227f461b41338b2a137c3a388dd0e9e292c3bd89311272070409984bf080a030435d801f0dde1c9421388c30afa17640cc82dd102e115c6234427884e0e0a2cbc77b08e224c22adc697022e23620d0c1a110b10bae17e8656834300ac4738b870ada1f0c3ec884d0d7a0a1c2c785990c7202b43b688d305d61a342ad85970cc20c6c08d880305fa195c0d082d08b2f173c34684df09a2115c5d4865706e6149a2adc2870c721db446988f70cbe137c18d811b10060bf41d8865703430b3c05480ab09aa06740d0855a85d71f643e18287109a04ec40b86390eda234c3b788f90e8e25b42eb89810cc20c9c2cb805105d609424c0c5d70bb218e43bb86ad0eda234c24f865b13021234364498181c60d9416c84d118b125b64b688f692eb03bc062811892db137c49bc4d10d16247622b8520921708cc38d490387961482473c02b0c6911de23b825091c701cc1db800c91ab115401348cf85160a343cb402b8c5e00aa455c7f30f6e27e43f2402b80562182454c4cd09961aca41eca73017905563b28154805700ac42e480980ce003207dc48d107100ae31980fb005620242ae8c2a906312345e5480981f62022416c58f115120265c784ed0393120424183bd017312d425e84d315c100ae015855710e61254418402b8c6603ec01585af0aae15640e48871105a1f7c404823505c61f2408d88a90df222ac41e801d017122ae3e487f504de2a32454c70b0f220afc32f819512d9072607d802b0b5e24fc2ab855903922e3a42ac2e3046a0afa248c7d309221f5224dc01d091312643d441c983922154276801d005a126c2e7858507e20ef44c0848900ea2236558800c893721f431c876d11a6197c08d849b0fa521f6143828f0f31126e08d849b0f31215624a87fc839327743b688d3100613b442a85cf0392161242ac65f11261edc08d87cc805718cc0154853892a1f9a2a3c547015900ae07d85590aae218442f885d0fb221544298639050e0a243dd8797092200aa429c76f11da2374429880290ab21544ee48538f86214c42c48558ede23b446e87c310b21f64401885382362f3207dc54501f5152631c88d50a0b0d5c32f44ad8a0a2c521e6c5e30c3503ee31780fa84070d241a3803681f7080c07d8549119e0f345d58101006d0f364678c3107e212b41f483cd18a5152607d8203015a1d8c2a4854b10571d04006454981561e8445a84bd17e22eac1f483ef004e152401b476387e20e4c2c2843f18611d0645481ad025a0fbc2c381ff0be1080e101886087d7242c32f42038c66080a10dc3b70725080e10d855d01f60d5c5de82030636197c3c888ed10ba18e41f587d905060f2c25c84b501460ef4013848108122cfc40b860f822e148a1f5c63902921f6414183eb097a0ef42408b8e87d70b2416681d90446205a1f2c01d0f3d0b2e00684b9096a028c1f28026840721742a5820304360ec405180a9004e0b2c307812d02ba0faa307c0a3004e02a40d383eb8c1e00da165c0a3004e1e843b1800c8407086c2ae80fb015a05245a581cb015602a441582d905960be40e78203001a1d041ab885502c200dc1f5839307762e3a101c3570bd6080c429885502fe098401b800d053a0fac48e807890ab21dc31c876f0eda2374469865f16662694626482b83960b3c0ce80a9015620aa429c82f006e003424883eb123a20fa415cb8f001a262c01b47a1815622d40e583ca843703ec10d84df10ba0d5c47b87d906eb0a1c3e1421b81f6086c1ba80a90763072c1d8421b86ae086c42e43758a960dd23cac3cb0a490dd607d837510b9183e1f0863e88970be44ce8c4a86eb) (q (ReplayFast.packedGroup 6 0x1a2448d4065815a151c021802b00ca15bc053854b013e17a40388c3682831a2451940a78bce0fbc24d863e80cb02b42ae86670056027c2f480ad0a8a15e4319855d0086151c01b8569004a11640ca83bf0e66124c2c180650972060405386890281019604f802b015a15142ae86330af217a401b85690a8e06541df87330926160c2a584bf070619c4344851f062212c40ec810302fa2ffc0068065167d124e25e89d117e90e0e1a287d906a621dc31c84930edd06565fb83bd097a03dc47a409f805602b42a285790c6619b433b85850b0e1a245d587d907d20fc40ca8383101600dc3058235013e15a407e8ad510ee2864528888700190e0e0158677063619b4344803716be0e0c04f8359097212fc5508c248af3179c4e045698796184425a440d887e2cba172c0450e3212f420684b880e30b94241803701ee01c403a800d097a059c2c1812c8acf0ee45fb449b87de0732056c02b0c0e02b43368663177502b601580430ace181c2b486c10cc602b424d867104021762056c5e7086a10fc2e280ad0af1198e33186708d83181c336802a8d4f0fbc391466384020e0c4638b2f006d181e303885e8c172d7c58b460780561a24021849b90b6205c40189d90fde126c61b4601891a1fa22fdc0f301fa02322fccbe30c8a1924571859f05ba206a0d1cb61090505060068311028204b40be81a28be303e433b45d9868a00da2cbc22306ed15e65868b3e8a03123c41f404380862172187c34f0f4200320c0c60b0971010e015804303020c3a211c81710061fbc16e8422861f0c3c2ab8b8e892723744ae86a70ff5114e25781ca880326bc49f404390ba00ac021868709e20c3c5c7845714da2cfa1f2c5e5145d0eae143873e808700ac2788043030200ac303834d069e12b401b430f8a020f92021c043005606041d584f109a20c3a1f2c17b090612b430385e517dd0c3e256866d0c0e18042f286570c620c3c25a8b1b04ce0fd21d5c181008600ac20084530ac615e425f885f11021e0c476863918460eac408849307c915e622b8b8c88a700ac0c08401171d108e11d82c0880323c41c18bf8879317941a8866e8707140459142db822a149a151c34d13aa003210bcbe50c8d06f62ee866c824b0fc409241818d0a00aa0bdc5010cd9025e034800c808700ac2ee875a80572184015884d10ba010c244407389da1202024c1a5149d010e021802b00e6159c2b48097009103663c88662818327944f44097855a0044268868f022e149451e84ef09e629045b6803680932174039802b0ace0f0c0608049170e216c1ab849f102e1f6442c82830b22287431c849d11ee1dbc20084230e9e11242bc87270e420e0a024c85d0092010c329802b00e6159c02482d905460304021849f015a06f418288170fb2304c4018283046a18e4528876f0eda014447c870911a625a41e4866080930a8c0608043005601cc2b38569012e05ec0898181102e1f64609880305060b6c11a863914a21dbc02487090d9603620cfc2ef0efe305a0c0c1130042008c008815909be13b427784f3030209ac14e8b3a8303290401b8347167905ee44b80ad0ec62e0446683e9004e2ff410b81d9033e00da04bc02b00e615a402180c10546159c008815102f606042298113011e01245bc88170fb2200c14182db012d114e44b88e90c0a173c2f8845f1756098443b86390eda234c201c98710050f2647286c085471344021422f902e0a0c3ec42178b7208bc10b86050b1610ec2f842158552015c08989b6837b11442cb40c18c62010e43085d9005601cc2b483c90ace217442f885b0b3e010c61b84ed01821f640de82150c7106f642f885b0ede1db446e88d30c8a2aac32e8a970cc212fc40185cf14ae0c6c22940c189da217c42d82a309321ea408b81bd12aa197425f87930a461d7c22285f8808730dc42f885b0b3e030431c826b00861f6410ac28904e61ea400e87ee808711ec26f885f10b612643d481170022007404687ef00da06f4021878f0f2623743af86450bf212fc22285228087127c532865f11260c6c07688030d920bdc20f8895008600da0dec011022e023403685cf06ae045c008808f011a015402b89cd0082050c4d08ae111be12e401b8c070795030623d885f10b6167c24f876f0eea1db446e875f11a61bfc322864714be12fc16c80c106ae175432d89cf0d921f6460e80eb155626ac1f48803042a1fba060c0c10bf617e432f81bd140a100c55749cf8546217c42d859f0ede237432382d90c8a12fc3ba875f14be11ec26f849f06ae17545c086c90972036c01b84890087087408b8011011e0ddc19b804282bb05745a9445393aa114c00649cd97320b924d5c2731269268646283ef1871264e24c87ac931706b409643c990ba0f242768c3693030a0c3cc43c980e61a64015885d0ace216c426885f102e260425f83c9186d26063b8828d04f212343d487ef003a20da1e4c521079212024b6c88b0e45254e26784510a4109060008241023e0afc162831f013524de246884080e701cc43049318202284a481cb25014623be0fc82d091cf08d44a348c38442178457f488d96920cdc1be47958e8e23e4501871a8ecb0a8c0a381888eab0a5c39cca930eca0032394c2db05060d8a392c7ff046a1f52305c5270c1303bc01b407390ba01cc2b181848bb7125440745b38b2a) (ReplayFast.packedGroup 6 0x13bc27984df006e218440b885f03b6304c4848afb0cc2132c266878f11ba1c244f188550d761bbc52640c1884613c427784f309be20dc401886108b627943c78c1b153220dc22d82430182019c20240c190060b8c4308235128e1df44f2878f10b62aac06086490afa07ac33084070ba6279a12ac56104a91dfe033855f08ae2824366c0131475019e34a82a7022e0ac43988561002e2904047808d00ce00dc02c8221067a1b323b9c6910abe115c48a4765902a24ac3d34721843e1c823b1c343159d1cc615887308eb727cc131473f88da092a390c5610c2d108e02f885c8293088c0a484228e33115c4dc42e7950a0b9a098c68f02610aae11982aa826318c4098411b8cb2046a2a3c547054d07be19b81ee8e0f00c45c445818b022bf2376c69716151a4e3498af68aff06b42bf40038486000a28cc5191185097614a825c854717a415146e584461d9236cc23515dd0e9e1d38a568d9713f453b4677852e2db2308c45715e1182615d877282830d840a0458389da160a2aac4f10dc913a6121887e87db00d41f644a381de28e2233c1d708cd108e1568abc80bf18a402f4413970e1c6a1b6c48311c6120202fc62b00bd0aae0278271094509de155864084ab0acc32041dd864218220a0c60b04ee1e6202fc05f10bd03c6348845701e21902074c6910c821844274405f8086077402f84830b0603a434a82a70c5a1904135829b055e01dc2aa84b881d3200c426805f0906016c23d81dd0086127c42d88170b3e298c3c1877d0df21abc469870702821a044308c1301d227f433b87a881d32184609885b1416108c54488e501d1050640b84130c5a2be43f7835915d5017e021805f054e077441b814104a90a9e34a82b10c81050634a80430282190443082a7055e30aa0a0c6950c821b840a0834306da1b06226803680bf2134401805f0d4b20dc28dc48b104d017e0ee804300be216c40b859f05ba298c3c1877d0df21c1c35284130d0218b457c88610e7608d460980110582146c51146a58b3e298c3c486ad0fde019435280910f860acc00886410972146e28d8af307ad017e0ee804310b6205c41b87a90b3e0b7432387830df21abc02f87ef08261a044308c130cef2be4304c2dd046a1822209c6410c5a0a7c39d405f847609dc02f41dd8d22104c0ee8af705620724333c255106d077620986910086077424181c908ae03c630885290a420344078811883bb104c0ee82a10cc720dc202c48f0f510776401841304d6010c42688170fde20dc18e823b08b6198c45887a905560acc308840510c222fc0ee466385ba1c0435788dd0e3625cc45f8861105a191a31fc835091e1e9a308c69108ae2364290808715e913a634884570a52148406883cb023200cc01884e90c3e18742da85f288271a44209460b84da09c43cf45a78b4e2242304c2811079126e53f80bc885309b446d4413808619021e2c41b0826187a0bfc17f0f69010e0218629008618ac401885f09361f64171860900860f1442686e10d0219b42148565104e0e6c30585e7127a2162305c6810cda08042b780368853182402186e10d0219b410085cf10be0f1442d884d0b3e200c24d87d9046a1f0c3318461106e205c22d8141006e10a42f388588c13126c3ec886110060f1402180c30aca209c0e4848b106d181e3de881116ba20e22ecc695022e0ac459880331481160e24184810d022afa2b7c0f31661140628087b08aab12fc61587e1185621d4406885711fe1f2a22cc42f081211621e2c85f00860f1445f855f09360724021855510c2158441b848f0f521514202c7d90f86200c40b8c130e7609fc202454b891620d22a2c5450a8f1a442af8561002e0ac408b808d0a52290407e8c188a8b0a6c2af8561002e045c046808f029a019c2698058893718b40214493958e20fa1f0c39b17210f1602185550abe072441b8b871006213442c882710be165422d839b078a0e0e11a8af88623133c1f084b483bb2e1c401885910be213441b88270fde16541cd823b1705065633688f1081a2b32053c0b911e9010e021885c80cb08ec16e8a63063a2d6a021c04300560194053817c82ff25143e8417d8dca134433d84b508762b3433840dd863a2262062c033178902b61a88676814f0194015867b09a2149437285e70bd2182425c407186c60d940ee80dd0dd9019642f80ad008605f4032802b0c66200c05385cf16ca01c44ff876f0eea2374384875f178e085c25f84b5097210ec0488acd157205fc1348ae1018a148c22281950b26216a0cac8630f8a27c440c4181852a01e2038c8030d1201c44ee885b0ede23745e384bf0fb214941718117134a06820bfc21717ca0d645f689d30581029e33686770d120c6c5f289ff0ede237405387db134a1f720bec0ad0aba199c05686330a9615142ae8065008600ac0be8803030205fc34480710ce221ec18d87d904e6029c486417f8056010c03280ad0aba15142a5863302fa0604401831116fe05fc43d88770c721dbc053831d102d05fe5b2817f08762b342f78bb103f607d425c81d9079505fe57284b5097a011425f809102fe2f1c18d8bb50ef906062068acd0bde06d40fd81f5062207641e584b5077a2fda0bec66d0cee1a2418d87d91006029c3b7863916a221dc1418970814f08d446e8709178e1b64483409f887e10ec1c9800c80e3))))) (q (q (q (ReplayFast.packedGroup 6 0x198a099cb4907621e8409982cf0152028c2f585c502a10126074817f0092005c0c385470ccd063619c803682670564099418781d205fc02480170bb2199a024c0e902fe18ac57c862914121fbc119818706360ce40248b8710c220dc22d862704cd012602481d2830f03a43158a0902fe0ec405481838926199a0bfc695066a0a6c47e82610306102c14d83350d2a10040bf811712a62d241bd418383ee07c416b837f022e27ca0bfc29b066a1a54315862d076210044cf82a7022e15140c3808e81d318ac316862902fe1a4407484ef09e608ac0c6855f08ae190451d856b03060ad404384e708a60f2a0c1c55f0ad6230c0c1418d845603a426f817f0c5618b4314818d0816217c43088db072a0ea418d858f135e237c16c8902831b08ac07484f309de137c0bf86910c5618b431485610396005401b821f05560efc2b58b77111611540c6872103aa172a1dfc21f0ac218ac31686290d4e12dc2b9872085570e541d481ab0636163c4d785010556238c592422b81d213bc0bf86910456157c22b8641169e28ea115c0e909de13cc12a817f081608ac2584255895e00da074c17f0c562be4314825501d2217c40b82ed077d140e2278528896f087c353861713461d042e544b3904e22d43c1892f102d03a62af80e8896318ac314862d15f2217c41388b50f06152c40b893310b110063ad83b084ab05fc31484010a2206942da83a90b0e173c42f8861006e02a406384b905aa0c6c25f8a9083971a4412a417f8c562be4314817f09be072c453885f10c231543c788dd111e205a257c29f1085072e31584f30c5213bc01b862d0ece06ac0e584b70fba222c28f41cb859e0b5c05184af09660c6437e417f8c5218ac57c817f170e072c3f78233096228a4437882110ae169c43a44b1970e20dc22d8627188a099e3c88504839705fc2f586a50c5218ac31681cb0a060c6c1a3820304ce18ec3158203089a15942b480ab059a12c4006843702be12d45ff83ca8ad312e425e891f086e0f3a281c1cb02fe17ac35283b10f4215a428144b1889a18ac5fd831309622c141e7450395f218ac314886106ae217c4538581097e19143c2875f0a0621322c0c357096a0f6442688170e9a21622b4c29f17621c1c5498267001905fe315862d0c5205fc0ac81bb0ad21f74100851f8b9a075c391840f8b0221da0ddc15907621e840518b3d0e660c640dd882a82b300942678158819b004415980cc82ff1a94314862b0c5a072c54c840f0636080c2268b8107de133c1e5872317e2173c463858f0a3e05fc430451f8aca0f540088662881f18a40e586a50c5a0ec4051899f0a3e103c5c083ef099e0f2c59e8319113d103e01b81ab081e0b3c55c88e88a3f159414f8bb10c82098c5c0851f160e27ca3b3c347081e06ac55c890504d2098415087688d9b22d4413458996d226bc2c4463b8f26218228bc85f10c2311431d444b8d2a0abc15386cc8433114428b8b490432240c013415182a2009c225897f001a099c01b41838abe060c01b861d0c3e07ec2b987668ad7222c2b5835c9187157c0c180370bc2187225bc4cf07d212dc4458adf06b91d2e3a588168dfb290c0928c328ad30d7427980a90dfa230c2b447dd97562fc41ae83cb09e60562155c84110421fe43f087b305da0aaa31dc5050f1e237431d4793914e0d5c42f817f8cbe1e3c3c988dd0ebe191c40b82ed02fe1f72133c44d076a099c5fd448f9022123c3cf48e98f4200d4399800d176e1f6e09487db0375151e2a384f307d50efe4268827073620dc49e83be91c70b6446fc9970cc1236e4138a0b116a1e42466c9f305ad22d63a483e1109920a641784970f611d0618c82128d4f00c401a81fb15720b5c167818d014606ea2b5c1f30c390b2e45a81a7033a0b2a10cc2191119124e34a82a70562045c52081878ad6061c1bf43eb8562045c52043bf891620a2024c493097e133c1e58b4900920ce419b803706362fc4353858f0b9e0fac4304049879601244ca83be8aff08cc55641d3916a12d45c08159077e00dc2bf845f03a61d02399c3f114ae0f2c233889e877f00341f88a57099e0ebc3918733013e0efa071c0e306c9230e5f881a508ce0b523a5c3571221031e06380a90f42310400640c7806200cc06341cb81520d240e583cb0e9522c6437859f10ad22660ff858c8e0701bc1508702912b087c443c16103211c0e38189f490ef23bc16a422b868e0e520fac61f0c2a07d411544ff853e13fc43b884311032b2443fc075006d21ee11982ed064609b446d88dd11f21c6c39f864890ef120c27fc29f108613fa40ac481090620541dc8876901b120424183bd101921de03b8863897a2bb425c483d853e2632281c817107a216227fc50309fd210e1a38ad8907b216c3e18591128920b61368934902b12042418391101b01dc25e477f83a6054a3b3c2cf0633075c18c470391f6099233fc7030cbd0c3e151830f006d12b63b3867f095a2a043bf80368fb7028c16b47c5869e19c23dac2330c4d1dfe283867088ef1ab41b4430f869e0c3a151c2a30156210a187c0a9188200c4283830f018f0fc406342a38bd206ac15183f10b1910061f784770801188e1198ae88a37064c0c781f102d1108e42e80c18846030440184f109de13cc31188370a36218434a82430efe030c157c2af1319188e314862309e2) (q (ReplayFast.packedGroup 6 0x1a14344867b061e13c4021849f00e223d405c83f100b61fdc3f287e305ba037401b85e913220c6c47d81f300f223743738a63097e163c25c8ab1182901e638a876f115601e431c40dd89e201b407b8bad09721dbc25f8a5c80b71a2402d881680f309ac43c8b4d031601a40a1800c80b7127c344867b061e01c447a805b04f201e406e823b063a24ec0f4870081bb0c3c401407984f2202c31c823b01b901c62b88bbb0c02305c038823b184901c613c86390eee1ab43b686ff0ede1c2461282dd063a05644be893b0d7a0afc1608123007601c2032c85d09e201e40e98065186e1034336406580f20194278817d11e2099c01b417d80ca05f40efc48d006e1bec408417d82fa074c03c806503be0836155803683bf13c40ef848d0ffe1fa416e823b063a07a413c871506ca041424a88d9104507a627881e883bf17bc33641d58b36167435b414f869619c203ccc3700f21a1403284f103a6053c01b81c989e2159c0e441d3986e019403c80a9006e2fdc1dc8184832b1ee4147879e83071694387417d89e2060c0be88f104ce2fe20bec1831776065403284f102fa1ad401b419589e219c40c9c4d11635060e33d885e8303083c0ab810906d104a62788555040219c2032c4f100ca06040bd812910b906061a8867082f70dbc478412989e201940bd8129008606040c18675070d060e32182cb0bca19cc0f9861d08ae2e3a0c0c06509e205ec32181290bea0b2c1a1867082f70194094818110e2060c2f2817b1775060e27881951775060627881df02f904a603284f1069a19c2032c06510b901e6278819280cb01e401884f100ca0d4405681ff164e04a40328079003a1a144c9867b00f2019427880ad03fe2ad4135877b003a06844a7818280cb01e433d86890d0a060442f81af00ca083440241af900e206c3f9823b04f206bc380893b00b623d20d7c807035e237438481d280cb164c2788065012207545fb41d389e2201c40d81d30fe5060642c868510b61a2433d885f0fde0ad440b40798cf61a2434282c9030201e410b84230fbd085e5dd838701f6164c0cf876f11ba085c4d989a480f313c405681ff06a200c401a8078830313c416480ad03fe07ec2e783510cf61a2434280310f420b5c0c08707059a21945e98870859b2eec246883b0c0e1f52164c85d0cf61a2434282c9059712343ff883b102220fc4ec87e8859319ec3448685091a20ec41c8811107e1fa415acb350ede23740c1c4f112c6269425f82d903050aae283897684cf03f407c81d511a108c63ea8633106908ae04d811f0589089654288a905cd031e1a588bd018e00da10cc09b058905461a98150841b20644ec87f082a301ac0a84193897a064c240412995ca04a41c8848083a708ec0e941e991ba1c240e9c2dd0ec104a601a812903a600320c0c261030209a20efc5e5117501e61348261052a0b9403c40cf86f20dfc5a4816d03ae033c18b41d991ce1db20eac1930979074e1a88a10839b0a740088894837713a443c87de832710dc1c88862830f0ab44cd4183859622ba0bfc3430bd219ca032c81710be200c03287ee82b32a140f4820c82a30a54131414f96ca17c2099c225028e064a097c37b181e0dfa094c0b907ea218c0118ae081e31cec401405f80be1f5a074c417075d03360e381b081830a9c34a83d5055e004a02fc05f0ec902ae0d285b50b0d027e01189c480cf1ef44b3883880bf1f5c11987ec80930124278805f095a012454c862b0c5a2be431484f100be1b84340866d06960d343418583013e2a0422685e70876148429485c5097a12fc1e580ab059a2dd41648975019a08c40ec812f102e0bb4033409f80922a643158af90c5213c4340866d00be1b841a5831b0d062a042f3843b086a229c2e284b5097a14a440b84bf099e0f2c05582cd0592041417683af013e283c3c486ad16520d9c5738205172d019e4538b8701d2193a024c63715f2012406084ed00bd0126315862d0c520124276848109060544033869501e22b243498953006e0cdc09940f189da120c0a881df077a133c1e58b49029e0b3c19a8337101a00dc08b84310a51019e02484ed090618ac03381290abe03c2094c04909da019c564848302a200dc094862b0c5a2be4314817f06362ddc44581f302b2205431d856505662aea0acc1590a222fc439180210632103a0bfc7ef09da06ec5c3885f10c221ec40b4151815203f41d841298c5a18a41b684ff00ea080c61f81290fb60b3a033c04909da1204315862d15f218a40ef83bd097e133c26983cb097a053c0548067101a05440e585890966217a0a8c4bd0152145c4b681ba80cf01242768481077a12f405481df0796053c26984bf0c5618b431489fd0232019c34885890a52113c01b8255068e0b3c16c88290c921b343c14067809213b424083bd097a02a40ef83cb029e12fc241862b0c52019c10188c704be2e9c0e6812d170e229c097885f0c8a03a6354884c80cf18a42768481077a12f405481df0796053c25f862b0c5a2be416781bb05b2229c42f864b0f061d24033884d102e0f8423787ba80cf0a7c12a83bb0e710126074869502fe012427784f300ce00dc10c844b0c7a07bc5a484cf02a214aa033c067066e00da033c62b0c5a060c0338666809303a434a862b0c5a18a4024869312a604cc19c8337006e11342948151822e) (ReplayFast.packedGroup 6 0x9d63298274872f045c34b81bc872b0a6406e438985da22da12fc4c30bf104960d78124826b04d412f81e6870f045c14c837e85cf0c1c2ee85b111722eac173835486ef10b40f186be864b2acc4fe8161114109d611484570ac6057c30f85b10b76170c2e08921043a0454220893111820df2136c5d5064a197a12fc6210c4a1e52129ca310a7e14f409a825e830309d40c0406584da0192052c637023502861408252801b02840064059814a0032029c0530019015602a800c8013002402c40af801202ba003c007015d0dbe3d288b70f610db6091881283c3045454d41c783a607063e28036835f2b5c1a981ae83631a04092834f069a06ba092c6810ce219bc2f482a2808b0cd437b871105fa07bc1bc837b019207840e3802711fa2a4c022800d0362128c2db81c102490966310864508d614f204ac0951149037603780dc80cb019412c436584ea08cc1b24367956a0d2c34086710cde13f427d8ab884a31a84128436582760d92124c90104910d9605e82ed13690d763da87f2828305043cd87cd05021f920c9c1930fcd059e0fe816682570e6c095435189ee19b2038c23304fe01c207ec27f11220bb407e87828257167c095431d8a122c5218cc5e70bd200da0a0c1410c161f42188c311104d0c4e26c88d68623125c3d4430f88ba2112185c033006217ca183c6b5060e0f245aa4047808e0032183cb5705462502173c66f020219b2172c83709c22112078c6f901e10b6e08b869707010aae1e482aa85a72374386864909520b6404882d2859b0c1c13042cb93060c2c58842c984422daa155c91b0df60aaa15fc1170a550ad63478656855713ec01b42a389f613f401b42679546191212fc69f072e228a12dc4670c05094e17689ee848b0d1c45642418e921cb431388c90463091423c40f985aa0b3c07c835c845b06b416a421d8d2e0b6a10dcb2b03f2063210bcb4906720df2106c4c3109506e634788d706f5049e38587370f060b0415f84a70c9a049c1c483ff037210aa0f6c37b06fe032460741e988ae25e20f0c1c70459077e14a89f482d300440b44069876e01a20e9c50b0a1200da0e4c65d03da19820dec2ad11c106be01b84fb15a1067e4098a870f7d064e3f8894d0fd906465698a35006d063e14180bc820f1bc408381e082fb256425f817082f7130c4ac416988ae158c1ea415f8452158c2e3407b864609b4119807a82bb157c29841598042069430240ad81ae1372034c011055201b403480ad00190466290852901a204620a8c695055d04ae32288831419037e514804301bd04a651386091395048e261881e822313e4241410b8b42168a07ec13b0b3e1082070c8a11102120a06ec9fd04ca098c27c84f511f5036e0f382370b5a02e629a871a80f70bb424d405782562262005c00b0083004448c400b8c62010400580e100da01a403d85650056015c057806f055a004405c80db043a07f40c486e50286009c006839f07ce086a06dc03706be0ee417b82d5034a06b4013800d073e270a05cc343159600da005c04100f603842ae806d00d2158c15680110b8a002c00680db028610441e3831302ba00dc56585eb09ea110a03fc5090901002e02b80e100de01ec2b2802b0aba004400583b700fe0f441cf816d004e051c3728bdf02d1015e1568057022226da03fc4110726102421783f6808303840368069055a004402080db076e0f445b382ad00fe26dc08880b880ff0ab402b807f01b9036e006814302ba00dc1dc83d108662b22020c11701c201ec2ae83c700da0ab400889b700ae03741cf80410286057401b84f501b500ae021802a81c301ec2b28c3a81bf117422d883281b711441e8891f0a4501ee008807b006601b431980db00160f0206dc2ad00f6042c4db806b0022094c28d407b855a01ec08b89b680f70ab4008805500ae01fc056804101b60f4c1da83b7006e01ec10e8886815b002c0a18633122600dc05683b91589036e020839f02da009c11180da81bb05b42cb802681b7031c0c8837704be05a2063c035006208740c888fb06ed02e60b68b63004d02b6006807b014f050c0af818e80f310d4220852880e30bb4191892f017a1e2c3c440658d5e02f202dc0e101be096a021c04910ba0194278804315a20194021805b09e2029c0de838680b70194021849f061e016c0538079015a01c43b181de815b2b5c10640a789e223c40bd803701fa23d203cc05b061e0d84278849f00e22b5c5aa867080b713c40948671032600da021c06500b60fbc03c80a70d12010c60b40a789e2029a021c06500b602b434480c700861dbc46e80b914c5010e03c84f1008622f41d38311033e308c5ee8633075a2e3c2268998818f019402d8079184902e62c78578815b01e40e480b880f30fbc2f384f1118a144425e84eb0cd1016e342806500b602b41c3806500b602b43448079182d02b627880ad10fe23d203cc4f100ca016c0568079184a02e4063823501b609ac01b835304c601ac59f40db8c721dbc46e8a630b3e123411840c789e202b40638283051a123401b87d502a21e8a063c2dd09e202b42b8849f0c721dbc46e88f90e12298c5428a750b3e00dc06d848d106a089436786e90c661f545288249009a090404d819a817319ec5dd40ad8bd202b203cc4f10546031a02dc67b0d121a14032830f00b621b40d7838680b7))) (q (ReplayFast.packedGroup 6 0x1bbc1b68191134a05fc01c8197116e026a0cbc029063e02260448854832322dc424417f85c608d416086d903ca0222090c2e30c92190c141836c81e3006438d40958166025442e40db8d121d8c07840d789ee1a240bf80da812b035c04a80f18d12065c37d85e7006d036e3448190812b0b8c46e80950086036a06bc2e311ba025402180d701b703c432440d78d121d8a04ac689003e2374171864304860aec4d2809504d60a1c13982890f8e1fcc3d68341022e0e1c0f6837b0cee088c3658317054600dc05780d7086a149a04ac043003e0b8c46e89a5109223e446588dd05c62aac32484c9039e075200fc8f911ba0b8c11a85f5155619242c78407024202542b8859d047a064c0f4824b14d2075400f875301b608d4236804d0dae1c6a06dc59d080e11b406d41e98d0a09ac14387c3045215641da86170bca00dc1a289ea839f101c38482e3046a073c0e8871a832723741718649008602cc106412191ba0b8c32480430166083440b81e911ba0b8c3248aab080e17d438488f9046a0a0c442871b049629a40c98a1f02421adc51085330aea0b1401c8004839f14d42ce81ce83d3237417186490086190c1b688dd05c6192402180b311f208d410682830e7d033e1bc8b71019d065e337866d06860a8a04ac04301661c2447c88dd05c608d404a81c1047a211c42781970c9a232c26384c9027a1adc0e8841283831a140e041978d0a21940cb8289022e1eaa0cbc865050e09cc14487c30fe21eac1a081bc812b14e434285f5008602cc38688f911ba0b8c0e082ab01e2219442387f10c9a09cc22e8a170afe232c3d581c3022e28841ff84a71772137c46c40938e1221545ce8197012602520e7c70913f615d40e741d1894a119408f86d8839f10ac16240198386252c00c41c98052026a059c04901662a9452c40b391ba0b8c321884516e60c3c32685950b5216ac38488f905c608d44f281e70a5e14ec215819b05c202ca0e0c6fb16d21d8c1dd40198a760062012c2210d2e045c16d837f08ce28b2010c025004213720d8c0a9116505762cf8b730c89054e254859f0c8a1df446987830e5a197433081c90ba6039c444871d02a60fec1cc83de82a724a423c8039146103c6261884681b311441d283d6810f04ec13f82ed125e2a7c12487830b5608e411b86f904a228da042c06d0221020e10182ce80af0f5c1ea838d036100c62af869108ae015c0188025083207d2018c0570382157c348864108ae00c42738521010e043408989d702ba00dc1c687730b7a0eb2018c0570abe1a4432081c1054209dc22b8629024a18ac48f838d009205740568083010e12142948031006a01e40e840578abe1a4422b86410382153c043852b01e218ac3088529087a020c04282a104ee18a4092804907e602b426e8021019607d40a9857300620edc27c8047006e15ac6208057182100c626f850d006226c40e888610b9e0362078c025083607d206cc12901e203620e0c4570d22157c009815d07ae0e341e481b18c560eb20cfc8170fde31141b2419385e62a0c1fc417386820a6408b838706f6073c166414f8ba6138c47b414395f22c3c3ef41418546070207ec0fd0f85049e26486b6824b18ac316812715f22a640a782a30cd617a42f281fb170e08f40a085370cb22b0c06f81250e92189c11a82331006050c0c9835c829f196456180df15322be409281270d0219c4100814f02e600dc2f38435170e08f429084bf15d208d4119880306961fba0b9c0330add053e09382010d02178c45f814f006e2e1c11e80f306a60d3c2928359183e12fc1ee4125824e049415185e9170e07ec2f2866b09be2b0c02186590c522be454c80df114e050432387830efa189c36a82350466200c0a182d70fd60244261817282830b6417182cf1005049609381250d020abc02186290ce21bec4918201006e113403c852114da045400984dd082e0f42092c1270b9e1a04581820115f204940d8834f153200dc22685e30232271c42d8817047a11843e14125824a2be440182350cb22b0c06f862d024e2c0c100868115322e1c11e8c1f128e1df432684bf0a4a148407986c0824b2be4401862d024e2c0c100884d0d0204942ee8355153203cc60f8525097e067c4e38141156e08d437c824b009e1ea20cfcc1f10b603c42cf896e824f18b4340834d1006010c32c83670c522be45618a990cde19b406f82e30636137c15183430d4a067c4228b73106e049c20289c701e1067e1a1804310060b8c32c80df109a189c4a387370f061bd40f4819f0986129c32683d90b1e2f4411e41e98d0215944e3848f112207a442d43678d020d341b38358869b19bc336834d05450d9e0a183831005053e1a18345006e0a8c3408b1482871a041a58367029e19bc47882a109fa0a8c27d81fb119a2cda045c8250f76203c54f87d280d3081430d4055876e0ee400880690116023402a810d0286244c01b40a78022029c22b871907ae0e3402a880901150f3627c85ec81c70c9c07143cb948a19220e3c31d038d0f260118455082e0f6a1e3c69704520f0622b8b12876b113c1da43bf8d0a25ec1ddc2a30cd90ed634383cc847b16cc42640b9847a02e2057c2a30ce5001e05780f7000d02be60a80f7015d0ec65b78bd505450ebe139823306610e9e119827305ea26a44ac418f8646063a1cfc4e5151d) (q (ReplayFast.packedGroup 6 0x2c7c57c8049108a130c34a8149000e1fbc11987c304de054c01482b1016e01dc11682d105aa069410d40b780922114261845d024a2184241811109be02dc01b878f066e06ac16940298d2a049432081ef0052044401b415385b2092409d884c805307bc5eb80370eae135a003c29b066a00a4131826105f6001c620824502c9052634a8af900922114261845d02920a6c19a802904c6098417c82fb000e0b5c0fb895a82932e1c11e86230fdd03f607e884c813325ec0e34039807202d404c41078d36041a02cc05905a105062ea81570cfd040608088fa81ef0134028889c81df03bc07b808c814f158c0534029853623f419a802914cd04fe2e98888826f0ddc359412f91ae0ad2093c2c9006d048635f8a8a823f04dc179898482370c0443b40f1847a1912072c0e510990326064884c81cf072c398803081931f643e1819f10bd02be2ee8ad7035e02ba039c563079d00ee61b8117019213b4073816d007601ca064c631186e0a9401280c90c6618e43b788dd10be216c0ae884c816f137c27c84f518aa198401b81ab0d39009608b8025144900f6343831d016d00ee0218c3708f61fbc064807d007606c4078403b8c721dbc3b688d30dfe2184401823b11261dac194802f066210b4000c00100c500be384823b11261dac19482bd0d8a0cc42168063005e00f401d86ef0e36262416381b7147d03c617b83b7077200dc19b8877059e069c33440e788a2133c29140e5898611742cf82670c8a1df446986d51286054a064c0c904f61fba067c68909ee1492064c00b0f85009622b8b6f004a228205fc117144902de33a803681631a241558172814b13d44fe409b879a00da04ac1ad034a016404e83e7004d024e314885c81131a141df897b0bc60502020c275078d00360068026807f045c14b855d008200444db814900d6036401380d301aa031c01b844d13ae183a015c55911e500a60648006803f2814108401d821e14745b48ba88033088c0134003803e218446e800302d615f400c4003803a237417180030c9223e412189e1014a065a00cc8dd15560b8c324840702fe070c38482350d460064369871b00560cb40938029000208aa015c8dd05c619240bf870910aa2e7408f84a50051007646e80b300062aac1718649080e05fc0e180bf0e1208d440e832110aa2e7408f80b70d761acc3a88a9d038614ec2ba85ac800702fc001802b02fe1c2446e82e3155619240e18407003a00fc42a811f011204ec510857502fe237455582e30c92101c0e186b3046a2a72044c8dd15560b8c324840702fe070c35b823500320254014871a807f05fc46e8aab05c6192420381c30056000c00e86a30e0a02cc03e836111f208d4194811b00320a44125846d0e35007605980bf10d61c2447c82e30c8608d412182bb016202dc53482c104d61a5c08b831b025d000e01583610e1223e446e82e3046a1924001801d016e29a405282c10f860c6c11480f1024100a60bf88dd1556070c1718649080e1aec37786b70db61a8c3698709046a04fc49c819b007e026c01480e7011100760bf88dd15560b8c324840703861acc001802b0e1208d434b8117014a006438d87c3037a0c6c42a811f1401000e46e8aab05c61924203802b02fe02fc47c82350486000c09388490afa039400c82470e36301400e8b9a805702fc059802b132621aa015c0b305c608d40c8802b0f5e23e453c402b816606443d7802b0126190c12182bb0f92033c3fa82710391033e34b8297019d07260c880b30f5e23e4171892c832300ac04988f911ba0b8c32182bb0c9202940c8819794d203920c8c697048609ac60580cf0f85039611a817f11ba0b8c3248aab080e006438d88f90e7d02960bf88dd1556070c1718649080e02fc47c823507560a1c1258a69144211b40c8402b82fe02fc47c88dd05c608d40cb8aab0c92101c0e1802b075602941438a690c72288447680e4805702cc24c812700561e92093c17f11ba2aac0e182e30c92101c04a8126832f02cc42e40938d2e113c0e481970166107c019817f017e23741718aab0c92163c20381c30056212c26489e7012621945108b690276186c11487c8832f02cc01581968393113c34b88dd05c62aac324858f097e18542208520832f2374171864309320dba067c22914560dfc067810f078e00dc00a88948327113c4dd861d137a096a0c8c8dd155602cc38482350e36046c2ba885482ff23e411a82e3049e2374239864882430a1c3e182730fca0e5c60540f18d2e0e1a05fc8dd016602fc00f85f5044a1ba4367857d10e62a94171864915561c2447c8235000605fc127846d009a03c438d8121058102fe55280be82ff2374555859f05c6192420381eb134a1c2411a86a30d76006436986dd0dde1c6c09f817f007e064205fc0bf11ba2aac2cf82e30c92101c0f589a50e1223e411a857d044a1aec36786e90dba05fc078824b050e04fc0008191823e2eca078c8dd0afa0b8c3248aab0e1208d4236804d0e36026c07380f0817f2374171801f0c922aac20381eb0e1223e411a824f017e1a8c35d86d30dde11b4026871b01e22184090c32b065a293410c40f190aa2e740e48a4c812b2374171864909922aac2038709046a0744078401f8e1223e446e82e30c8608d4021801f012a2aac324840703260484465824b14d2070c35186bb0da6) (ReplayFast.packedGroup 6 0x260c34781b10046105401340c7815e023e3f782730fb100260088187037a023c01b800901a6031a0dec06d030d06ee11181d70ad906e6008855d089a26dc4eb89a680530c340144151825a054408341b795ba061a004c36b001106c634789830a5506be42d859310bd06b60a0810681e7055c0ac40818d16115c51680f30782186c0ff808081e71a2c22b8a2d043e07c4040c4570d1618c4134826101e6020429541ab93fa0c420d3c503145504f609e8149004d067e1ea843f1475066e34b86571306144c28786ed044e1104515837c80571a5c0154199844207ec30d41538152054c0ac419788ae25920cac5590d2e08a408788f3042d06461c88a6e831b137c0ac408383ca020a059c0b30905033619a82cf168e07bc1bc899d019905fe34682ea82e70b64161416b956607f40ef41678fa2001c4f082890f3e059c0b5416d82260524291416b81f220420b3c47b0211014e553805282cb127c26e415d897621120acc4b91089055e33488448147028c42240a9815221120a9c4f3108905462778844829b13b4422414989a621120a0c4d1108904f62678844825b0fbc422412b87e22112093c3e9108901561548054824b0cbc0a040238046078208ec68902e5029e14a80a682331a3c1654111867a249a020c68f008104362b181cc801b06b400640d18c020342067c993019d042660b80e4820308bc05740c99776032206ecbb901b9025e59c8101012d041e25a884481ff0d2413140fd8a22211207cc9fd1142058404bc06f053a0992023c097008d001e00381ba81ef001c5c240f5800e27b2079c007057103a6003869881cf001c3e440e5800e207206ec00710c9035600382b681a3001c3fa40cf800e21aa064c00710e1031600387de8183001c3d740af800e217204ac0070c69010e2ee8685012a010c337409583821a1404482e6808702242ee868506a2070404a80c500860a8c01b80f3000e217446c8b8e808717743428743000e07e402188450bba1a141a8883708c6217442f8bab0b1a163c1ec826717ba2e3c25f84570d0a14ac2908113054626bc51640958d0a02ba029c0950b0d011e029804680cf019c41a40bb8e2e1e4405d836911ca0e7c084408388fe0662017c45f0b16161c07c843b01050006472823b000200ba05bc1df163201bc2848486800b08e400240b38f1a025a01ec687007a0f940e9403d8d0e28cc01e40ad82b2260a050c6170a2a1862032c2ed00ca08cc08e402b845200aa04fc4570aae185204ac00d0b09023634b86ed0cae08742e0400d8356069404a803707c60fb400640198d1e235c0dc8379022a0062045c3370319021e2d488a280ef297c364406b80de1b1c02fc8a113f9014637186c2809f097401d404b8cf20c1a024c0431089001e0038a98806b233c0ca40338f7e010c3e54031822e033a014c2ad137d008622b86ed1449007e114856c800f18b4003862b0062007c00b8029009e00cc3488643024a218402488450986012c150864100a2017c0108b69006a113c03589af0226023c06a852a80d7161c580861a8043014428680370042044c2f089af17560e8c2c3405f847a03c404587830a9a0e6c4264021811e0534294802101aa2352028c10d00d60232019c691054e045c158808d006601442fd80ff06fe184c5b740518562045c348812707d500ce08b82b1011a0e143488033089e0fac5b7852b087210f407480d507260dac404404f80521a44003801f002e00c4315812510c20214027806f00960ac41c2805100af00dc22784f516dd014608b806f04420b6c1bf877f01a6059c0fc812d0013002404b404f80620214003801f002e18ac0928861090613d438189170097190c064402990b6007c57c862b000e01243e18827108a130c095884c803f00c457c8007024a21840b5804903960acc422885b08ba130c025859f14921e0c3c2877d11ba1d24396875f11a6209c1cd848b08f209042a1883700a2013416f852f027a037412980f70fde1bcc2238029003e17fa025c62b109900c618880078c56049443080071006017c07386910abe190457c804f00620a7c4e4804b00922114247878703ba1e8a025c05f009e01240258844809f157c22b80e702a21a4c02b801309ea013a02fc00710060494430862d00be0544614405f824a001c401886115f2030c003880315f208d402f8049108a04943168c1f10c222dc3c186f911ba205c49587a900520acc06e87ee80bf18b43ec8125000e017c430880301661e3c02482e51835017e092862d000e054461640078c860494003805f00922114430885b05ca039202fc04901ce115c348862d00ae017c2908529023200844ba80d101e61cd202fc0e70d22157c320805f0c5a0124092850d136203d404f80ad09cd017e22b8033023226f458489d680af157c22b8693018210f422540078092211400380e708ae1a442af8b1f00960abc3498013009f13e42a78057006e10643b9404b8d22049403b855f0c8209ac57c80e70bea18b4430803102d6205c261845d125e0bb43c1878911ba1cb437c86ad0052017c3cd82df009e0284025847905d209341cc810680ef157c3488641107a0a6c01840078c5a012442284c3024a218400381510fb2205c49788dd163e00a43f783cd04a900a611983230851001e57c8049108a130c003881701fa214404387c6800f)))) (q (q (ReplayFast.packedGroup 6 0xa64012402d8002045c3e68299092a046405f87d2804700a401681a1004600a405d84990f321e9c3ce82350101008e00082fd0d1e12643cd802316a2115c041838f033204542e0408188ba04ec2968474808302040bf844f0bbe1bb2014c0190082000408b8029055a04640b8812e808300640008041062101fe01e800080cf043c19f837e808b022c1be4019815e18c431780190002026c022895f023a198a022c85b003201145c3809b0fb2196403f80df01a208cc4a38745091a019a03fc019008a000433e81b509ee0d44375807f1599026e00080190cfa0114560809c808b036c000402380020cd437b401990c218bc0118001003218c404d8045072a0c4458f80810156200a04dc0010222020c08b8395171e06c432880ac8107198c07083108033008c000868f003201140418117053212ac0378017121e28ac1c3820716b1020e06783110046006402280a904ae00041b083570c6202ec0418549029e23dc15d80ed06662c7c0ed809a810702ec0678083015712640618798808b00043478663053218c402288308033027406981ab01a6000414b868f0156148426c8019159228aa069c00102222282055c001052e113422880aa817721f43e140ad80020a5c34785250a56114421980ab94560062011c001186e02ac318802309321ea408b8c2b00021a3c04084f500f202b42924023800202ac31880c7186e1a3c31c876d11a612643d48117055a008c60484df124a12042948897036e0ef42188c308047000408b82fd0102068c58f80228157000434783570c62031c42d86390eea1db43af88d30912045c42c88f70156137c1898524815717444a1817909be0c6c294837d088a281a040c0010d1e022c4d686f713060202041c8010f9e201407b863908d2020a054c0010d1e05040dc814d000a14842048190813b00045c7809d0cc502060408426813b034c0d840838b22020a040c00105fa0ce432b82d1013a225a000c0af000219ec5608c3680d308fc2fb405d8a5a166409c853e800302bc430881700d21254246863100ba000403480a9091a125404080ab0c6215c42fa876d0eee234c356839f01c902ae31880bb00bb02ac02e87d481771dbc3b6870911a602ea072cc1310061f643ac865f03c61ca205dc5b10d16200c1908a7112d2137c2e78a610282056432b809102e502a631780a88157062c31c40a9810202a431880aa816b043402f40ab88ba2e1c055405d93fe18e40c5805d0fa502ae3ec81011006076431c408180d2000461b8495104e0f343458457163e00dc1a380ab0a5602042e08653131d02ae4c18655042502a603480010d16050461b814d123a06aa034c069015d025e2eb806280d3218440b8001012e02a405a8631018e15c42fa806902520d6405580bb0fdd02ae06388ea80d318c406385b10d160ea445080ab0c7201a418d89ad1306247442940ab8c62031c191863900d316c4345876d0eee234c356865f0b9e02ac4c180688177234c37f839f0d8a1d6205ac0010c6218bc04b80a90fde2e1c06386390ede117448587d881531a2c0a0814d037224741de8004812f24dc31880c70c72025c0a0876d11a600045c784570d16148426f8a0a812f1db44698a0b09c220da034c65705b20c141b1845500d100063178000811f05344fe405d82ce01bc4fe890f012d014659c834700bd006e072828101ea030407c80e6800302bc0008157003618c401cc16701f2278200dc0010c62023a000c001102d00160a6848080032184002815710b6000431c876d11a609b44768c130036126405d87a9041e03e43e1401b8282063431887d8800318e43b688d30252100c31c876d11a61bfc3b7847b10061fbc11d833109320002002c8610242055c054812d10b615c41e18005109a18e43b688d30036014432e401b8c721dbc0a7876d11a609b41cf88890e3a0aec3ba875f0e1a1cac1e1845d00a200e400d84c50952129c05a83df073211e2028c4df13fa1222002c47b109a18e43b688d31416313c31c876f029e1db4469826d073e1b0c38f88890eee1ab437f88f90cb60ecc3f786310fb208cc09a80050eba20b45548051146201740c040a9835a16e405440398baa174c09f86bf0da2042c1ce84c107fa00e423c400588ba1cac3a3871b000a0e641c58541094208c2090c861024206f642d88590b222132090c12d02ae18c41e1885b015e2164426881702421e4447681010c7104861ab865f18aa09b419384df0242059c4fe80c68243127450e8425073a04820abcc37015d020e3b787750eda1d1c3a781e70ebe234c2bb808282171c9c085412d830a02ba054c141037206b40a68159025a04ac18181a5015200dc0ab82cf04022ac2028c8d30dfe2394136839f00a22aa2085c10b089208242ff41bb84f21fba0d6c14d028206b4093812b060a009c07980a3045906e60a681ac8107250c0bc85d114be03b4041418d8eda234c3b787091006304c4a48a7101220632002c2370009059e0b3828d1301062e14181668107020c2bd4189809621a2096c12d020d00560c4818b0ac600520dbc011036d06c634781a306260afc22888d682b7299432e815b0cbd04fe2ea813e83471a3c2b686570446260a0c3c8a10345014e0548b6900a500260dc8008805308a42e0868d0051008e2dc802281a7045c2e2868f0376172420a81b08047) (q (ReplayFast.packedGroup 6 0x1ec24c86f90d5e0134022882d00961c4a00ac001102d000e4308067000208bc3ec8c370002005400186390ede1dd43b6877711da23743af88d30d5a07ac40b87c3017a0bb407181830042083c20e813f0bf9000e31c876f0006200c0288488800300040574013829a03f2006c14f00a62292000c0670002031c3ec837505121ea4035801f005900063ec8001186d002600d81a5027900060458015004a000400487ef10c208cc31c8053029e00a43b7876d11ba234c37f81eb14ca0ebc4524009867606d2000c02508f6022c00a801300921fbc4308233001218e43e1876f0eea1db408f812511ba23e43af88d30dfe0e9c1d7873d063600040c18021114a04fc0ad841f093a163c618812716920b3c00682d0800301244308859152e000403b4009891200b40048184804b022c2df8488804307ac0c1857d1145007e352803f0cc5006e0a98151006d0026156811700110056009885a8013157400481b6802702bc009801505dd004e009828906ea062c3d486970452004c0638397003e045c51581930ab200b200ac013018e0084062801b018a004c063826b00820304142801501cd0086009826b004a031c02080bb002b00b41888457078e008400a855100e5009601c80c680430edc1dc8a2b0ea9004e0578c3700ce004c34280990115005e3318b8f022e1a1c22b80bf0ab60ec423384fb0546183418a4013815e005c009802105de02040158108802f019c00b8025010a050a012c017002600840158024808f01d407f402589f2126456d879e802f004c010801700ca1f840158820802f005c0128b1c80570bb40bd4025802e004c0108063098625842ed40178fb21224016855700260234010801700ce205c3e184c308ba0e24038877d0fde1b54037890f006e0d1c242826913fa0edc0ff816303e2137c05084a90b7a0244023401780fa155c22b847b016a05a41dc8037002e21640338817188a1fbc26182ed017a08cc03d83cb12ae1abc026805b012d005e2d783088027004c5c78013011a008400b8339062213e4087869700da2dbc292810308aa032c04340178026018c009808d06221a5c08b805704420e3c44682d902f9004e0468021005a005c04080930025005e016808d0042005c19c802d032a043c2ab86970c721dbc46e88b714920b642c7837d013e089c185899500b2052c1d08552802f30dc009c5570d2e018401580170026009403c8b4906e20f1200bc0610aae115c34b83d501b20ee404380370442005a03cc6970ab6045c1c788a08057018434b802b0452057c043811500f2005a049c10f0d2e115c27c8528811b02bc033808b812a1f62030c4570d2e28942908115114216f41108196804302bc43087d9186e00840168539102e019c0a684990f5227f462287ef017a01ec37c847311360112010c021005a30dc0468311029a1a5c08b8b6f0a4a1154227813d1692022c0ba402190c202bc0108b8f004200b422b85570126026c246806081370bbc60f802d184a000c38a878f0cc604241908a7112d20d8c26f85cf040a05b43e04093810200b404d809305dd026e34b84570f1e198c2ad80bf09be052409e865d0b7a173c0b7402180ce008458e809500cd00863ec809b0c721dbc47688dd0006308401087fb031e1f8a04dc02d011a2c74016809b011b1a5c0a6891d011a05242de409b812a018e24a8062812b18e43b780938006200a046c697029a24740cb82270279000600081ae810f00040b240838002048a040c001019101fe00080e880cf000442f4065800221d2031c001105d0186000883e80bf16ac04340538b4a131c4a8404b91a60c8c397865f11ca03ac23e8062808b0c8c0324017822a005a020c697022e0b2402f40158452057c34b829700ce00540b08b211571008625f84c3029a27f4010402d80020252014c2f514a62562011c0a3135e014a010c14d08ae247429181590d2e25d200ec4710a790066083812b01e5005e17d8044800318bc3188019002e000400e8802800300042d88040803b000404985b103821a3c01482bb00420c4c4c18227003a0e041be8bab00462f841af80d5030e24c42ad8b8e80470004347819b034d00862d880010d1e195c097845502e21484087851906e606a200bc0af002e050400080a90cc602fc5c740178052005c01180210f9601fc0304023802e215c03f8c348043005c3ec8021004621a403f80fa804708cc01483750101008601487d906ea00840c487f08043000424c848d004200b404487f9072a2102010c79b00961eca00bc0010d1e00a432c8017092a1eec22b84990f2e045c05f831309b6260c37685c1044e01e42f98a2d06f9005e426801704ae031c000868f0106045c01082fd071e1f64046802301f5023600081170d1e061c450844f00f20232010c001002e020c08b825706b2026c402845d065203742ad802109be173c5c386648137095c1ac80c701021f62041c257018e000401480d5034204c4011c2330101005e01480010046045c00b87b70532046405f8a94802f00040118117002e1fb414c8119017e135200bc0010046045c347801705fa0e3c041849501a2061c58f87e681070a6406640178002008c08b80170fe20a6408c80bf01b9005e0008023022e00a4016826b018e0dd408c80bf002e12ac248402d800200b40408495091a0d6411a87fd0e4a) (ReplayFast.packedGroup 5 0x32000c005003a00044fa8047014a23ea005c00500620024009808f0fde002c00bc95104f2205a005c009011e01243f7803100fe053400284bf099a002c0a985250a42044c22c8409085e00940138037033a0b3c5bb81f3102e2cd43b7876d11a6007c00c874b002e00ca00cc0190042262a00fc01b003e1b7a009c0490b1e06f400981a5004600ba000cab300010096180800080470bfc0004021828a000200fc1470001007614a800080370aa40004009801202240024009800e019c0c2801b0012007443083c30bea003e01888670c72130c3ba876d12a21aac469823d0ae22134018886712b201f440b839f05e2017c3588c450f861d6400781770cbd00760028c3700020a5455989f500de011c0df401790ae23743a3823d10d21e0412c852d00ba02e403440098036007c0188867000a18e43b7874711ba005c32480f105b2008c43b800905a9005e00084bf003a008c00b401d909a08f45c3801c803f023c61b401b830a006c246802b1081006e2b1845700220f5c0b4838d123e00042b182a9002204cc10a802708ae0f5c20c8169071a029c018802b005a04243bc80d1033e18e429183230c321ddc082820508ed005e0ae801b024e046a005c14d020d0016002800b004a002c0108005003e219c24a8029002e176c14587ba8043001400580350052001400580350042219a01ac0050016009400fc0050016007c0dd8816803f00041928c368017002c002801f006300042468837009e061200fc7a9051e1f0a005c0010062001400f800b030900c6244800100160e545c7402d81a209e4084402b800205a42b18054805312345a240258f520a3440b40218002001401a816b03be0d6c4fe401f8f5209f43f740158fe61dc43f6400580ce00043198015000a012400f86390ede237412f401f803e0c4400f80050c721dbc46e8b8f01ae00c425f80f0803f0014024801f0042009426187710c7d009631c876f11ba012406b84c301e1008600a80ce803f000401d800b0161005600a8066802f02dc0004015800e24340028043002a237411e8049100625445318082802b001401e8016800b00043198004800f18cc0004005986e2134430800500ce00540948803000e205a00ac0050002061424c803b0f510016033884d10c2001440188171826001e16e863912d61dbc3b687770d7a132c46e88d30d5a082c538896901c604dc1b140059006218431c800710b606cc0028184800f000414980410911001600083cd02aa0012000c0af0002019a001cacb030d000600a800300921f641768001031605ea001c0af10c200540018001000e019c3ec802d0a721fbc6228233031e))) (q (ReplayFast.packedGroup 2 0x219c31c876d11a6205c007839f05e20032008c009003206f42c78005002613dc008401980121ae42cf84d48023006c00880b3154e179c18c8a8101de3102009c0091162002c00484c300021fbc00281bd0b1e00c440b8323166a09e435e876d12b2234c0e28a0b073e197c26f85cf154e02cc35c800d94ca) (q (ReplayFast.packedGroup 1 0x19c61b80070016000400180310fde130c00b4003801200040058031000a130c00c83c30022219c00a895905b2071400688b109ee2cb4001400d8062) (ReplayFast.packedGroup 0 0xaf0912))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444153 : (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) p2444153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h42 h44 h51 h52 h58 h59 h61 h64 h112 h115 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4083,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1156 71),(R u6 Z1918 6),Z2886⟩,⟨Z559,Z1387,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u112 Z3296 112)⟩,⟨(R u71 Z732 71),Z1513,Z2420,Z3574⟩,⟨Z992,Z1639,Z2736,Z3875⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4101,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1198,(R u7 Z1965 7),(R u57 Z2926 57)⟩,⟨Z612,Z1411,Z2278,Z3320⟩,⟨(R u1 Z802 1),Z1538,(R u112 (R Z2482 u108 108) 112),Z3661⟩,⟨Z1035,Z1722,Z2765,Z4020⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4131,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1234 57),(R u71 Z2004 71),(R (R Z3103 u108 108) u123 123)⟩,⟨(R u6 Z653 6),(R Z1451 u61 61),(R u42 Z2334 42),Z3384⟩,⟨Z872,Z1567,(R (R Z2565 u52 52) u58 58),Z3765⟩,⟨(R u6 Z1074 6),(R (R Z1798 u67 67) u115 115),Z2793,Z4041⟩⟩,⟨⟨⟨(R Z495 u3 3),(R (R Z4157 u51 51) u115 115),(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1370 u89 89) u123 123),(R u57 (R u42 Z2074 42) 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z694 7),Z1487,Z2394,Z3500⟩,⟨Z929,Z1587,Z2691,Z3830⟩,⟨(R u7 Z1118 7),Z1880,Z2836,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1172,(R u70 Z1935 70),Z2892⟩,⟨(R Z576 u108 108),Z1391,(R (R Z2222 u105 105) u123 123),(R u112 Z3300 112)⟩,⟨(R (R Z761 u8 8) u48 48),Z1519,Z2425,Z3591⟩,⟨Z998,(R u1 Z1659 1),(R Z2750 u125 125),Z3879⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4108,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1207,(R u7 Z1974 7),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z622,Z1415,(R Z2299 u61 61),Z3333⟩,⟨(R u65 Z824 65),Z1547,(R u112 (R Z2486 u108 108) 112),Z3690⟩,⟨Z1043,(R Z1742 u66 66),Z2770,(R (R Z4026 u51 51) u115 115)⟩⟩,⟨⟨⟨Z421,Z4136,Z421,Z421⟩,(R Z1291 u58 58),(R (R Z2033 u8 8) u48 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z667 70),Z1457,Z2339,Z3390⟩,⟨Z884,Z1572,(R u122 Z2581 122),Z3778⟩,⟨(R u70 Z1089 70),Z1831,Z2802,Z4045⟩⟩,⟨⟨⟨Z504,Z4161,Z504,Z504⟩,(R (R Z1374 u89 89) u123 123),(R u44 (R u42 Z2119 42) 44),Z3247⟩,⟨(R u7 Z701 7),Z1492,Z2401,Z3517⟩,⟨(R (R Z950 u67 67) u115 115),(R Z1612 u64 64),(R Z2695 u115 115),Z3839⟩,⟨(R u7 Z1127 7),Z1886,Z2847,Z4067⟩⟩⟩,⟨⟨⟨⟨Z187,Z4092,Z187,Z187⟩,(R Z1184 u8 8),(R u70 Z1944 70),Z2903⟩,⟨Z580,Z1400,(R u44 Z2231 44),(R u112 Z3307 112)⟩,⟨Z777,Z1529,(R u112 Z2464 112),Z3613⟩,⟨Z1002,(R u65 Z1679 65),Z2754,Z3883⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4112,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1214 u72 72),(R u71 Z1991 71),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z633,Z1420,Z2311,Z3352⟩,⟨Z847,Z1553,(R u57 Z2497 57),Z3725⟩,⟨(R Z1053 u69 69),(R (R Z1769 u3 3) u51 51),Z2781,Z4030⟩⟩,⟨⟨⟨(R u42 Z440 42),Z4149,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1295 u58 58),(R u112 Z2048 112),(R u122 Z3201 122)⟩,⟨(R u70 Z674 70),(R (R Z1477 u89 89) u125 125),(R u112 Z2358 112),Z3443⟩,⟨(R Z896 u66 66),Z1578,Z2586,Z3816⟩,⟨(R u70 Z1099 70),(R Z1847 u108 108),Z2808,Z4050⟩⟩,⟨⟨⟨Z513,Z4165,Z513,Z513⟩,Z1378,(R u44 (R u42 Z2128 42) 44),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z717 71),Z1497,(R u112 Z2411 112),Z3545⟩,⟨(R Z973 u52 52),Z1624,Z2700,Z3860⟩,⟨(R u71 Z1142 71),Z1895,(R Z2857 u115 115),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4097,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1191,(R u70 Z1950 70),Z2908⟩,⟨(R Z601 u5 5),Z1407,(R u44 (R u42 Z2239 42) 44),Z3312⟩,⟨(R Z786 u72 72),Z1533,(R u112 Z2471 112),Z3619⟩,⟨(R Z1025 u5 5),(R u42 Z1701 42),Z2760,Z4016⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4127,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),(R u71 Z1999 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z644 6),Z1427,(R (R Z2325 u105 105) u125 125),Z3376⟩,⟨Z858,Z1563,Z2541,Z3752⟩,⟨(R u6 Z1067 6),Z1777,Z2788,Z4035⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),(R (R Z4153 u51 51) u115 115),(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R Z1344 u59 59),(R Z2060 u72 72),Z3211⟩,⟨Z682,Z1481,(R u112 Z2369 112),Z3488⟩,⟨(R (R Z921 u3 3) u51 51),Z1583,Z2686,Z3824⟩,⟨Z1105,Z1852,Z2821,(R (R Z4057 u51 51) u115 115)⟩⟩,⟨⟨(R Z522 u67 67),Z1382,(R (R u42 Z2142 42) u58 58),Z3292⟩,⟨(R u71 Z726 71),Z1509,(R u112 Z2415 112),Z3566⟩,⟨(R Z977 u52 52),Z1635,(R Z2721 u61 61),Z3866⟩,⟨(R u71 Z1150 71),Z1905,(R (R Z2880 u52 52) u64 64),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4084 u51 51) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1158,(R u6 Z1920 6),Z2887⟩,⟨Z561,Z1388,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3297⟩,⟨Z735,Z1516,Z2421,Z3575⟩,⟨Z994,(R u1 Z1647 1),Z2742,Z3876⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4103,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1200,(R u7 Z1967 7),(R u57 Z2927 57)⟩,⟨Z616,Z1412,Z2280,Z3321⟩,⟨(R u1 Z804 1),Z1541,(R u112 (R Z2483 u108 108) 112),Z3663⟩,⟨Z1037,Z1725,Z2766,Z4022⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4133,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,Z2005,Z3158⟩,⟨Z656,(R Z1452 u61 61),(R u42 Z2335 42),Z3385⟩,⟨Z873,Z1569,(R (R Z2567 u52 52) u58 58),Z3767⟩,⟨(R u6 Z1076 6),Z1799,Z2794,(R (R Z4042 u51 51) u115 115)⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4158,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u7 Z695 7),Z1488,Z2396,Z3501⟩,⟨Z935,(R Z1609 u64 64),Z2692,Z3833⟩,⟨(R u7 Z1120 7),Z1881,Z2840,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4088,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1176,(R u70 Z1938 70),Z2896⟩,⟨(R Z577 u108 108),Z1393,(R u44 (R u42 Z2225 42) 44),(R u112 Z3304 112)⟩,⟨Z771,Z1522,Z2427,Z3593⟩,⟨Z999,Z1661,(R (R Z2751 u113 113) u125 125),Z3880⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4109,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1210 u72 72),(R u7 Z1977 7),(R u122 (R u121 Z2974 121) 122)⟩,⟨Z625,Z1417,(R Z2302 u61 61),Z3335⟩,⟨(R u65 Z830 65),Z1549,(R u112 (R Z2487 u108 108) 112),Z3708⟩,⟨Z1045,(R (R Z1743 u66 66) u106 106),Z2771,Z4027⟩⟩,⟨⟨⟨Z424,Z4137,Z424,Z424⟩,(R Z1292 u58 58),Z2038,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u70 Z668 70),Z1462,(R u42 Z2346 42),Z3425⟩,⟨(R Z892 u66 66),Z1573,(R u122 Z2582 122),Z3780⟩,⟨(R u70 Z1091 70),Z1837,Z2804,Z4047⟩⟩,⟨⟨⟨Z506,Z4162,Z506,Z506⟩,Z1375,(R u42 Z2122 42),Z3257⟩,⟨(R u7 Z704 7),Z1493,(R Z2404 u48 48),Z3519⟩,⟨Z951,(R Z1613 u64 64),(R Z2696 u115 115),Z3854⟩,⟨(R u7 Z1129 7),Z1889,(R Z2853 u115 115),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4093,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1186 u8 8),(R u70 Z1946 70),Z2904⟩,⟨Z590,Z1402,(R u44 Z2233 44),Z3308⟩,⟨(R u112 Z778 112),Z1530,(R u112 Z2465 112),Z3614⟩,⟨Z1003,(R (R Z1687 u105 105) u113 113),Z2755,Z3884⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4123,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1220 57),(R u71 Z1993 71),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u6 Z635 6),Z1421,Z2317,Z3372⟩,⟨Z849,Z1555,(R u57 Z2505 57),Z3733⟩,⟨Z1057,(R (R Z1771 u3 3) u51 51),Z2782,Z4031⟩⟩,⟨⟨⟨Z448,Z4150,Z448,Z448⟩,(R u122 Z1315 122),Z2049,(R u122 Z3202 122)⟩,⟨(R u70 Z676 70),(R Z1478 u125 125),(R u112 Z2359 112),Z3446⟩,⟨(R Z897 u66 66),Z1579,(R Z2590 u113 113),Z3817⟩,⟨(R u70 Z1100 70),(R Z1849 u108 108),Z2814,Z4051⟩⟩,⟨⟨⟨Z516,Z4166,Z516,Z516⟩,Z1379,(R u44 (R u42 Z2130 42) 44),(R Z3261 u125 125)⟩,⟨(R u71 Z720 71),Z1499,(R u112 Z2412 112),Z3546⟩,⟨(R Z974 u52 52),Z1627,Z2704,Z3861⟩,⟨(R u71 Z1144 71),(R Z1900 u69 69),(R Z2858 u115 115),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4098,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1193,(R u70 Z1951 70),Z2909⟩,⟨(R Z602 u5 5),Z1408,(R u44 Z2243 44),Z3317⟩,⟨Z792,Z1534,(R u112 Z2475 112),Z3620⟩,⟨(R Z1027 u5 5),(R u42 Z1707 42),Z2761,Z4017⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4128,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1229 57),(R u71 Z2000 71),(R u122 Z3089 122)⟩,⟨(R u6 Z647 6),Z1428,(R (R Z2327 u105 105) u125 125),Z3378⟩,⟨Z860,Z1564,Z2548,Z3756⟩,⟨(R u6 Z1069 6),Z1783,Z2790,Z4036⟩⟩,⟨⟨⟨Z474,(R (R Z4154 u51 51) u115 115),Z474,Z474⟩,(R Z1345 u59 59),(R u57 (R u42 Z2067 42) 57),Z3231⟩,⟨Z686,Z1482,(R u112 Z2371 112),Z3491⟩,⟨(R (R Z924 u3 3) u51 51),Z1584,Z2688,Z3827⟩,⟨Z1110,Z1857,(R Z2829 u51 51),Z4058⟩⟩,⟨⟨(R Z526 u67 67),Z1384,Z2170,(R u112 Z3293 112)⟩,⟨(R u71 Z727 71),Z1510,(R u112 Z2416 112),Z3568⟩,⟨Z981,Z1636,(R Z2722 u61 61),Z3868⟩,⟨(R u71 Z1152 71),(R u6 Z1912 6),(R (R Z2881 u52 52) u64 64),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4085,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1163,(R u6 Z1923 6),Z2888⟩,⟨Z567,Z1389,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u112 Z3298 112)⟩,⟨Z739,Z1517,Z2422,Z3585⟩,⟨Z995,(R u1 Z1650 1),(R (R Z2747 u113 113) u125 125),Z3877⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4106,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1202,(R u7 Z1968 7),(R u57 Z2928 57)⟩,⟨Z618,Z1413,Z2283,Z3328⟩,⟨(R u1 Z806 1),Z1543,(R u112 (R Z2484 u108 108) 112),Z3670⟩,⟨Z1039,Z1731,Z2767,Z4023⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4134 u51 51) u115 115),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1277,Z2011,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z661 70),(R Z1453 u61 61),(R u42 Z2336 42),Z3386⟩,⟨Z876,Z1570,(R u122 Z2578 122),Z3775⟩,⟨(R u6 Z1077 6),(R u44 Z1817 44),Z2800,Z4043⟩⟩,⟨⟨⟨Z501,Z4159,Z501,Z501⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2081 57),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u7 Z697 7),Z1490,Z2398,Z3510⟩,⟨(R (R Z947 u67 67) u115 115),(R Z1610 u64 64),Z2693,Z3835⟩,⟨(R u7 Z1124 7),Z1883,Z2841,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4089,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1178,(R u70 Z1940 70),Z2901⟩,⟨(R Z578 u108 108),Z1394,(R u44 (R u42 Z2226 42) 44),Z3305⟩,⟨(R u112 Z772 112),Z1523,Z2434,Z3596⟩,⟨Z1000,(R u65 Z1670 65),(R (R Z2752 u113 113) u125 125),Z3881⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4110,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1212 u72 72),(R u7 Z1978 7),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R Z627 u69 69),Z1418,Z2304,Z3339⟩,⟨(R (R Z840 u89 89) u113 113),Z1550,(R u57 Z2493 57),Z3710⟩,⟨Z1048,(R (R Z1744 u66 66) u106 106),Z2776,Z4028⟩⟩,⟨⟨⟨(R u42 Z431 42),(R (R Z4147 u51 51) u115 115),(R u42 Z431 42),(R u42 Z431 42)⟩,(R Z1293 u58 58),(R u112 Z2042 112),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u70 Z670 70),Z1468,(R u42 Z2348 42),Z3427⟩,⟨(R Z894 u66 66),Z1575,Z2583,Z3801⟩,⟨(R u70 Z1093 70),Z1841,Z2805,Z4048⟩⟩,⟨⟨⟨Z507,Z4163,Z507,Z507⟩,Z1376,(R u42 Z2124 42),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z706 7),Z1494,(R u112 Z2409 112),Z3522⟩,⟨Z952,Z1619,(R Z2697 u115 115),Z3858⟩,⟨(R u7 Z1130 7),Z1890,(R Z2854 u115 115),Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4095,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1187 u8 8),(R u70 Z1947 70),Z2906⟩,⟨Z596,Z1404,(R u44 (R u42 Z2237 42) 44),(R u112 Z3309 112)⟩,⟨(R u112 Z781 112),Z1531,(R u112 Z2469 112),Z3615⟩,⟨Z1004,Z1693,Z2758,Z3886⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4125,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1223 57),(R u71 Z1994 71),(R u122 (R Z2998 u106 106) 122)⟩,⟨(R u6 Z638 6),Z1422,(R (R Z2323 u105 105) u125 125),Z3373⟩,⟨Z854,Z1561,(R u57 Z2506 57),Z3735⟩,⟨(R u6 Z1063 6),Z1773,Z2783,Z4032⟩⟩,⟨⟨⟨Z450,Z4151,Z450,Z450⟩,(R Z1316 u89 89),(R u112 Z2051 112),(R u122 Z3203 122)⟩,⟨(R u70 Z677 70),(R (R Z1479 u89 89) u125 125),Z2363,Z3456⟩,⟨Z898,Z1581,Z2684,Z3820⟩,⟨(R u70 Z1102 70),(R Z1850 u108 108),Z2815,Z4053⟩⟩,⟨⟨⟨Z519,Z4167,Z519,Z519⟩,Z1380,(R u44 (R u42 Z2132 42) 44),(R Z3262 u123 123)⟩,⟨(R u71 Z721 71),Z1500,(R u112 Z2413 112),Z3563⟩,⟨(R Z975 u52 52),Z1629,Z2707,Z3862⟩,⟨(R u71 Z1146 71),(R Z1901 u69 69),Z2859,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4099,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1194,Z1952,Z2910⟩,⟨Z609,Z1409,(R (R u44 Z2248 44) u48 48),Z3318⟩,⟨(R u1 Z795 1),Z1535,(R u112 Z2476 112),Z3623⟩,⟨Z1032,(R u42 Z1710 42),Z2762,Z4018⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4129,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1231 57),(R u71 Z2002 71),(R u122 Z3093 122)⟩,⟨(R u6 Z648 6),Z1440,(R (R Z2328 u105 105) u125 125),Z3380⟩,⟨Z863,Z1565,(R (R Z2562 u52 52) u58 58),Z3757⟩,⟨(R u6 Z1071 6),(R (R Z1795 u67 67) u115 115),Z2791,Z4038⟩⟩,⟨⟨⟨Z477,(R (R Z4155 u51 51) u115 115),Z477,Z477⟩,(R Z1348 u59 59),(R u57 (R u42 Z2070 42) 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z688 7),Z1485,(R Z2380 u106 106),Z3495⟩,⟨Z925,Z1585,Z2689,Z3828⟩,⟨(R u7 Z1113 7),(R Z1874 u5 5),Z2834,Z4059⟩⟩,⟨⟨Z527,Z1385,(R u44 Z2177 44),Z3294⟩,⟨(R u71 Z729 71),Z1511,(R u112 Z2418 112),Z3570⟩,⟨Z984,Z1637,(R Z2725 u61 61),Z3873⟩,⟨(R u71 Z1153 71),(R u6 Z1914 6),(R (R Z2884 u52 52) u64 64),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1170,(R u6 Z1925 6),Z2890⟩,⟨Z570,Z1390,(R (R Z2221 u108 108) u123 123),Z3299⟩,⟨Z751,Z1518,Z2424,Z3589⟩,⟨Z996,(R u1 Z1656 1),(R (R Z2748 u113 113) u125 125),Z3878⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4107 u51 51) u115 115),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1204,(R u7 Z1973 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z619,Z1414,(R Z2297 u61 61),Z3331⟩,⟨(R u1 Z811 1),Z1544,(R u112 Z2485 112),Z3689⟩,⟨Z1041,(R (R Z1741 u66 66) u106 106),Z2768,Z4025⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4135,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1283,Z2023,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z664 70),(R Z1454 u61 61),Z2337,Z3388⟩,⟨Z882,Z1571,Z2579,Z3776⟩,⟨(R u70 Z1086 70),Z1828,Z2801,Z4044⟩⟩,⟨⟨⟨Z503,Z4160,Z503,Z503⟩,(R Z1373 u123 123),(R u57 Z2083 57),Z3245⟩,⟨(R u7 Z700 7),Z1491,Z2399,Z3512⟩,⟨(R (R Z949 u67 67) u115 115),(R Z1611 u64 64),(R Z2694 u115 115),Z3837⟩,⟨(R u7 Z1126 7),Z1884,Z2846,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4090,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1181,(R u70 Z1941 70),Z2902⟩,⟨(R Z579 u108 108),Z1395,(R u44 (R u42 Z2227 42) 44),(R u112 Z3306 112)⟩,⟨(R u112 Z775 112),Z1528,(R u112 Z2463 112),Z3610⟩,⟨Z1001,(R u65 Z1673 65),Z2753,Z3882⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4111,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1213 u72 72),(R u71 Z1988 71),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R Z628 u69 69),Z1419,Z2306,Z3341⟩,⟨Z845,Z1552,(R u57 Z2496 57),Z3719⟩,⟨(R Z1051 u69 69),(R (R Z1745 u66 66) u106 106),Z2780,Z4029⟩⟩,⟨⟨⟨(R u42 Z437 42),Z4148,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1294 u58 58),(R u112 Z2045 112),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u70 Z673 70),(R (R Z1476 u89 89) u125 125),(R u112 Z2357 112),Z3441⟩,⟨(R Z895 u66 66),Z1576,(R u122 Z2584 122),Z3803⟩,⟨(R u70 Z1097 70),(R Z1846 u108 108),Z2806,Z4049⟩⟩,⟨⟨⟨Z510,Z4164,Z510,Z510⟩,Z1377,(R u42 Z2126 42),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z714 71),Z1496,(R u112 Z2410 112),Z3524⟩,⟨Z962,Z1620,(R Z2698 u115 115),Z3859⟩,⟨(R u71 Z1139 71),Z1892,(R Z2855 u115 115),(R (R Z4071 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4096 u51 51) u115 115),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1190,(R u70 Z1949 70),Z2907⟩,⟨Z599,Z1406,(R u44 (R u42 Z2238 42) 44),(R u112 Z3310 112)⟩,⟨(R u112 Z784 112),Z1532,(R u112 Z2470 112),Z3616⟩,⟨Z1019,Z1699,Z2759,Z4015⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4126 u51 51) u115 115),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1225 57),(R u71 Z1997 71),Z3052⟩,⟨(R u6 Z642 6),Z1425,(R Z2324 u105 105),Z3375⟩,⟨Z856,Z1562,(R Z2511 u51 51),Z3737⟩,⟨(R u6 Z1065 6),Z1774,Z2787,Z4033⟩⟩,⟨⟨⟨Z459,Z4152,Z459,Z459⟩,Z1322,(R u112 Z2054 112),(R Z3208 u125 125)⟩,⟨(R u70 Z679 70),(R (R Z1480 u89 89) u125 125),Z2365,Z3472⟩,⟨Z903,Z1582,Z2685,Z3823⟩,⟨(R u70 Z1103 70),(R Z1851 u108 108),Z2820,Z4056⟩⟩,⟨⟨(R Z521 u67 67),Z1381,(R u42 Z2135 42),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z723 71),Z1508,(R u112 Z2414 112),Z3564⟩,⟨(R Z976 u52 52),Z1634,Z2713,Z3864⟩,⟨(R u71 Z1148 71),(R Z1902 u69 69),Z2863,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4100,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1196,Z1958,Z2911⟩,⟨Z610,Z1410,Z2276,Z3319⟩,⟨(R u1 Z798 1),Z1537,(R u112 Z2477 112),Z3645⟩,⟨Z1034,Z1720,Z2764,Z4019⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4130,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1232 57),(R u71 Z2003 71),Z3096⟩,⟨(R u6 Z651 6),(R Z1450 u61 61),Z2329,Z3382⟩,⟨(R Z868 u2 2),Z1566,(R (R Z2563 u52 52) u58 58),Z3763⟩,⟨(R u6 Z1073 6),(R (R Z1797 u67 67) u115 115),Z2792,Z4039⟩⟩,⟨⟨⟨Z484,(R (R Z4156 u51 51) u115 115),Z484,Z484⟩,Z1365,(R u57 (R u42 Z2072 42) 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z691 7),Z1486,Z2382,Z3498⟩,⟨Z926,Z1586,Z2690,Z3829⟩,⟨(R u7 Z1116 7),(R Z1875 u5 5),Z2835,Z4060⟩⟩,⟨⟨Z554,Z1386,(R Z2196 u59 59),Z3295⟩,⟨(R u71 Z730 71),Z1512,Z2419,Z3572⟩,⟨Z986,Z1638,Z2729,Z3874⟩,⟨(R u71 Z1155 71),(R u6 Z1915 6),(R (R Z2885 u52 52) u64 64),Z4080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444153 ok2444153)
