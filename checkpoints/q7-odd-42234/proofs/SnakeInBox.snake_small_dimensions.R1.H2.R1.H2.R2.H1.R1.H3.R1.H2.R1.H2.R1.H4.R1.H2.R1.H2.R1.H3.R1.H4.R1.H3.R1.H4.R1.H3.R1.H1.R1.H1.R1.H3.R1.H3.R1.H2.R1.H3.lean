import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 16040730831) (lf 139104127639725)) (node (node (lf 401425) (lf 12214255623) (lf 401425) (lf 401425)) (lf 105015777091735) (lf 9076798001593970114710) (lf 1728691)) (node (node (lf 120409073868947) (lf 16643981336) (lf 120409073868947) (lf 120409073868947)) (lf 35738221977629) (lf 14967070879) (lf 3416479)) (node (node (lf 125906229469349) (lf 138552693194836) (lf 125906229469349) (lf 125906229469349)) (lf 15369543875) (lf 1612349146315407398) (lf 3277119))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (lf 35737416605737) (lf 5839167571) (lf 69826572574827)) (node (node (lf 7748434236364146507923) (lf 16107044871) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953542185) (lf 104576584825608357357961290) (lf 1121531562716496056)) (node (node (lf 14832345237) (lf 100067638165556) (lf 14832345237) (lf 14832345237)) (lf 35738356244535) (lf 14832836817) (lf 3260687)) (node (node (lf 819750800968704134) (lf 131956697071716) (lf 819750800968704134) (lf 819750800968704134)) (lf 15638143175) (lf 136904835899561) (lf 3424597))) (node (node (node (lf 756683911430455428) (lf 12214902838) (lf 756683911430455428) (lf 756683911430455428)) (lf 12282405043) (lf 14698569923) (lf 140203773485263)) (node (node (lf 1237015) (lf 12482723857) (lf 1237015) (lf 1237015)) (lf 136351858475176) (lf 51133398294605) (lf 16980476124)) (node (node (lf 12819095703) (lf 119858981978166) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 15772459235) (lf 3359011)) (node (lf 58827831894059) (lf 120410416455883) (lf 131407546245323) (lf 3342685))) (node (node (node (lf 385041) (lf 16107217008) (lf 385041) (lf 385041)) (lf 103915996995733) (lf 972894631594852500) (lf 8892402629997261095088)) (node (node (lf 84628054252200188107210772) (lf 16644186232) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015911211163) (lf 14832803997) (lf 8523849793)) (node (node (lf 15235063971) (lf 139650460008506) (lf 15235063971) (lf 15235063971)) (lf 97322144410151951708749891) (lf 125909316706469) (lf 3473717)) (node (lf 3020251173) (lf 14832738507) (lf 68726792478765) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 14966972615) (lf 139104396091597)) (node (node (lf 1450129) (lf 524295) (lf 1450129) (lf 1450129)) (lf 9076653868811560468630) (lf 66526426882073) (lf 16712130743)) (node (node (lf 4093878293) (lf 100066832859176) (lf 4093878293) (lf 4093878293)) (lf 95509714830349899919622172) (lf 17114587343) (lf 3547567)) (node (node (lf 8412526040113757855876) (lf 128657222615126) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15369674949) (lf 7047258153) (lf 3547567))) (node (node (node (lf 1105927) (lf 1105925) (lf 1105927) (lf 1105927)) (lf 132503030833321) (lf 6107619411) (lf 8523735147)) (node (node (lf 46731190509587) (lf 16912449543) (lf 46731190509587) (lf 46731190509587)) (lf 66524279119913) (lf 104576584825607806998102042) (lf 8389615723)) (node (node (lf 2080595991) (lf 117659824472116) (lf 2080595991) (lf 2080595991)) (lf 35738356211759) (lf 122060556337312) (lf 3522835)) (node (node (lf 57727112241189) (lf 131957099724906) (lf 57727112241189) (lf 57727112241189)) (lf 15638143185) (lf 16175145129) (lf 3359063))) (node (node (node (lf 368669) (lf 1089600) (lf 368669) (lf 368669)) (lf 12550856883) (lf 51132995625029) (lf 1080995317913600174)) (node (node (lf 47832447000599) (lf 14227767313) (lf 47832447000599) (lf 47832447000599)) (lf 94905178124558541550665770) (lf 12839492372788972978204) (lf 139104060407996)) (node (node (lf 35736342749209) (lf 136351656640566) (lf 35736342749209) (lf 35736342749209)) (lf 1144019321196298414) (lf 15772442787) (lf 3375401)) (node (lf 102816082665643) (lf 129207314784459) (lf 1071986469458493610) (lf 3391845))) (node (node (node (lf 1433745) (lf 16912523388) (lf 1433745) (lf 1433745)) (lf 846777897163571348) (lf 52232775721031) (lf 1007715)) (node (node (lf 50029859676187) (lf 17046839422) (lf 50029859676187) (lf 50029859676187)) (lf 846779546229620890) (lf 139103053717661) (lf 8389599345)) (node (node (lf 55528088969251) (lf 15301640256) (lf 55528088969251) (lf 55528088969251)) (lf 13624729795) (lf 1062977070778040484) (lf 3408183)) (node (lf 90673421238059478307651620) (lf 15906513101) (lf 68726792429645) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 1712209) (lf 9298240007368016167116)) (node (node (lf 82814444134824463330082835) (lf 14362001415) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 31339772813337) (lf 1777879) (lf 1144050661371592886)) (node (node (lf 10805813403) (lf 117659019165736) (lf 10805813403) (lf 10805813403)) (lf 139100906021037) (lf 140202699612319) (lf 3178765)) (node (node (lf 30239724216359) (lf 139652339056726) (lf 30239724216359) (lf 30239724216359)) (lf 5302181955) (lf 66528037642341) (lf 3211591))) (node (node (node (lf 581639) (lf 1089553) (lf 581639) (lf 581639)) (lf 3959857203) (lf 6107586579) (lf 69826438324271)) (node (node (lf 46732801155093) (lf 196625) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023577) (lf 122610245066907) (lf 8523833435)) (node (node (lf 86441664369572614550798358) (lf 131953475846196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148511) (lf 827491) (lf 3408153)) (node (node (lf 89464347826477860678565896) (lf 136355548954736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1044953874766020744) (lf 61030211084363) (lf 3490135))) (node (node (node (lf 1286277) (lf 14362386518) (lf 1286277) (lf 1286277)) (lf 1482805) (lf 12544200349672429731908) (lf 111225344864161882050265136)) (node (node (lf 47832447049751) (lf 14630469649) (lf 47832447049751) (lf 47832447049751)) (lf 94905178124557991190806554) (lf 14832853149) (lf 140203773386943)) (node (node (lf 1335331) (lf 116560715481146) (lf 1335331) (lf 1335331)) (lf 35738356260913) (lf 57731139018789) (lf 3162411)) (node (lf 102816082649251) (lf 129207314768067) (lf 62129722712165) (lf 3539301))) (node (node (node (lf 1695879) (lf 1105937) (lf 1695879) (lf 1695879)) (lf 1499191) (lf 12617996333166656897046) (lf 811059)) (node (node (lf 50031738707987) (lf 12482723864) (lf 50031738707987) (lf 50031738707987)) (lf 35738222026797) (lf 69825364451415) (lf 3162371)) (node (node (lf 55528894341157) (lf 16912449600) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 7047012391) (lf 3522871)) (node (lf 15906218155) (lf 1695823) (lf 132507057873125) (lf 3457393)))) (node (node (node (node (lf 73733) (lf 3441021) (lf 73733) (lf 73733)) (lf 16040452267) (lf 1712333) (lf 9298226494919463764140)) (node (node (lf 14161191059) (lf 15301640199) (lf 14161191059) (lf 14161191059)) (lf 66524816023607) (lf 16711885013) (lf 136905775325369)) (node (node (lf 10805813397) (lf 131952670539816) (lf 10805813397) (lf 10805813397)) (lf 851282596235411612) (lf 14967087321) (lf 3326221)) (node (node (lf 3691372583) (lf 136354072559706) (lf 3691372583) (lf 3691372583)) (lf 13893165251) (lf 136905372803301) (lf 3342667))) (node (node (node (lf 1630343) (lf 11275378728) (lf 1630343) (lf 1630343)) (lf 3691405347) (lf 14295916691) (lf 132507192090831)) (node (node (lf 117110136283283) (lf 12080021521) (lf 117110136283283) (lf 117110136283283)) (lf 136901614297257) (lf 999920078253801626) (lf 8255135803)) (node (node (lf 14966595743) (lf 102266795671606) (lf 14966595743) (lf 14966595743)) (lf 96114251527134608856825886) (lf 811075) (lf 3440925)) (node (node (lf 8560118005452542083208) (lf 139654620758136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 58829979639883) (lf 59930564976683) (lf 3440987))) (node (node (node (lf 1679517) (lf 15301910628) (lf 1679517) (lf 1679517)) (lf 11363464594523139899412) (lf 12544200349672429617172) (lf 132507192074449)) (node (node (lf 963857191810515078) (lf 15704662122) (lf 963857191810515078) (lf 963857191810515078)) (lf 103916399648923) (lf 139103053766861) (lf 140203706269886)) (node (node (lf 3422871587) (lf 128655343566906) (lf 3422871587) (lf 3422871587)) (lf 1597507) (lf 13134568224772871192612) (lf 3457325)) (node (lf 837765199746654370) (lf 5167996997) (lf 68726792478821) (lf 3457383))) (node (node (node (lf 927837191354318982) (lf 11274616839) (lf 927837191354318982) (lf 927837191354318982)) (lf 11437233557518980268054) (lf 9076798002144061571270) (lf 2023635)) (node (node (lf 102814874558611) (lf 14630469656) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860085) (lf 69825364418639) (lf 3227907)) (node (node (lf 99517413499043) (lf 125358553464916) (lf 99517413499043) (lf 99517413499043)) (lf 55531042086981) (lf 1612349146718289958) (lf 3473723)) (node (lf 12684992677) (lf 7449731143) (lf 139104127639781) (lf 3424627))))) (node (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (lf 3288719403) (lf 13893198023) (lf 139104396091621)) (node (node (lf 663569) (lf 12214919222) (lf 663569) (lf 663569)) (lf 9076653869361651925158) (lf 1777753) (lf 135255098540210)) (node (node (lf 837756402579759250) (lf 16912449560) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311925) (lf 14967038159) (lf 3449251)) (node (node (lf 125906229502117) (lf 139652204838996) (lf 125906229502117) (lf 125906229502117)) (lf 125907840311491) (lf 1908841) (lf 3350935))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (lf 62126769446953) (lf 6107603027) (lf 8523751535)) (node (node (lf 1220629) (lf 16107233392) (lf 1220629) (lf 1220629)) (lf 35737953542169) (lf 104576584825608357357961242) (lf 1121531562716496056)) (node (node (lf 14832607389) (lf 102266661453876) (lf 14832607389) (lf 14832607389)) (lf 35738356244527) (lf 122060556402896) (lf 3293455)) (node (node (lf 819750800901554310) (lf 136354743648356) (lf 819750800901554310) (lf 819750800901554310)) (lf 14564335813) (lf 15638241449) (lf 3473749))) (node (node (node (lf 237585) (lf 12482723845) (lf 237585) (lf 237585)) (lf 12550840499) (lf 14698569875) (lf 140203773485231)) (node (node (lf 47830433718291) (lf 12483436602) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 68725718605909) (lf 16980476092)) (node (node (lf 14966579351) (lf 125356540198966) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 15369789635) (lf 3178789)) (node (lf 58827831861283) (lf 129206509478091) (lf 131407411765419) (lf 3318163))) (node (node (node (lf 647185) (lf 16643981317) (lf 647185) (lf 647185)) (lf 103916265447589) (lf 990909030104334484) (lf 1085498367919390896)) (node (node (lf 84628054252196339615170568) (lf 16912449553) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 855787295844221098) (lf 16980353229) (lf 8523817073)) (node (node (lf 8338730055520019054755) (lf 14227767360) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13356277955) (lf 130307766132933) (lf 3506485)) (node (lf 4094042157) (lf 15906480331) (lf 68727060930661) (lf 3441003)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 16040714439) (lf 139104396091565)) (node (node (lf 1712273) (lf 1105984) (lf 1712273) (lf 1712273)) (lf 1515577) (lf 66526426865689) (lf 17114783959)) (node (node (lf 6241361941) (lf 102265856147496) (lf 6241361941) (lf 6241361941)) (lf 103916399665325) (lf 17114587295) (lf 3383707)) (node (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (lf 125908377247941) (lf 8121098345) (lf 3457347))) (node (node (node (lf 73735) (lf 1089543) (lf 73735) (lf 73735)) (lf 797232803100295312) (lf 5839151171) (lf 7449960527)) (node (node (lf 46732801122323) (lf 16912539772) (lf 46732801122323) (lf 46732801122323)) (lf 66524279119897) (lf 122610379350219) (lf 8389615707)) (node (node (lf 4228112407) (lf 119858847760436) (lf 4228112407) (lf 4228112407)) (lf 35738356211743) (lf 122060287901856) (lf 3227925)) (node (node (lf 89464347826477860678582308) (lf 136355146301546) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 972891882010476680) (lf 16712016041) (lf 3408215))) (node (node (node (lf 9887797121271134814212) (lf 14227767301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550824099) (lf 46734814781461) (lf 1144046262788145326)) (node (node (lf 30238650327059) (lf 14228267092) (lf 30238650327059) (lf 30238650327059)) (lf 94905178124558541550665754) (lf 14832853205) (lf 2089087)) (node (node (lf 35736342732825) (lf 138550679928886) (lf 35736342732825) (lf 35736342732825)) (lf 1144019321196298398) (lf 1053967672365564066) (lf 3408169)) (node (lf 129204361732267) (lf 120410416439491) (lf 1062978719843958954) (lf 3424613))) (node (node (node (lf 1695889) (lf 17046683653) (lf 1695889) (lf 1695889)) (lf 828761849185206420) (lf 48934106488855) (lf 1007699)) (node (node (lf 32437539397651) (lf 11274616856) (lf 32437539397651) (lf 32437539397651)) (lf 855786745484361882) (lf 9298154428528259072156) (lf 8389599297)) (node (node (lf 55528894275619) (lf 15704342592) (lf 55528894275619) (lf 55528894275619)) (lf 14161633475) (lf 1044961022799544484) (lf 3424567)) (node (lf 11879686315) (lf 14832738501) (lf 68726792429613) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 1513254010252525584) (lf 9298240007368016167084)) (node (node (lf 10134659219) (lf 14362402902) (lf 10134659219) (lf 10134659219)) (lf 66524279136309) (lf 16711885015) (lf 2039929)) (node (node (lf 10537361557) (lf 119858042454056) (lf 10537361557) (lf 10537361557)) (lf 139100906021021) (lf 140202699579599) (lf 3195149)) (node (node (lf 3154452519) (lf 125358956118106) (lf 3154452519) (lf 3154452519)) (lf 5839052867) (lf 62129454227497) (lf 3162443))) (node (node (node (lf 1122439) (lf 1187973) (lf 1122439) (lf 1122439)) (lf 3557187619) (lf 14430150867) (lf 8523735119)) (node (node (lf 46732801187861) (lf 1187864) (lf 46732801187861) (lf 46732801187861)) (lf 66524279021593) (lf 122610245001371) (lf 8523833403)) (node (node (lf 10805829787) (lf 136351522422836) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 7181475939) (lf 3490073)) (node (node (lf 101716705222821) (lf 138554572243056) (lf 101716705222821) (lf 101716705222821)) (lf 1044953874766004360) (lf 61030211084331) (lf 3539287))) (node (node (node (lf 1417349) (lf 14630469637) (lf 1417349) (lf 1417349)) (lf 11363464596172608782372) (lf 12544200349672429731860) (lf 132507192107241)) (node (node (lf 84023517438318590189256710) (lf 14630920282) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105016045559987) (lf 121510733455565) (lf 140204243271902)) (node (node (lf 2617548835) (lf 117660227125306) (lf 2617548835) (lf 2617548835)) (lf 35738356260897) (lf 13134568226422340206660) (lf 3244331)) (node (lf 129204361715875) (lf 981897982156300482) (lf 68727060930667) (lf 3359079))) (node (node (node (lf 1433759) (lf 1187975) (lf 1433759) (lf 1433759)) (lf 30239992635415) (lf 12617969311018801217558) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 524312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738222026781) (lf 52232909938719) (lf 3187075)) (node (node (lf 88253503491431971867082756) (lf 17046683712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734412128323) (lf 6644359207) (lf 3359035)) (node (lf 11879686309) (lf 5302214727) (lf 139104396091627) (lf 3482023)))) (node (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (lf 12819226791) (lf 16174948557) (lf 9298240007367613317292)) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 16711885013) (lf 136905708339416)) (node (node (lf 12684894365) (lf 136350717116456) (lf 12684894365) (lf 12684894365)) (lf 1135011022429847708) (lf 14967087313) (lf 3162383)) (node (node (lf 100616656707747) (lf 138553095848026) (lf 100616656707747) (lf 100616656707747)) (lf 963883583311200390) (lf 16175145189) (lf 3211601))) (node (node (node (lf 1122313) (lf 12080021509) (lf 1122313) (lf 1122313)) (lf 3691405331) (lf 14698602707) (lf 132507192090799)) (node (node (lf 117110136348821) (lf 12080783412) (lf 117110136348821) (lf 117110136348821)) (lf 136901614280873) (lf 990912328639266970) (lf 2072701)) (node (node (lf 10671579287) (lf 12214337590) (lf 10671579287) (lf 10671579287)) (lf 105015911309487) (lf 811043) (lf 3522845)) (node (node (lf 8560118009301034107016) (lf 139654889193596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 58829979607107) (lf 109412288176133265261609034) (lf 3473755))) (node (node (node (lf 1679533) (lf 15704342533) (lf 1679533) (lf 1679533)) (lf 11363464596172608667668) (lf 121510330671253) (lf 132507057856721)) (node (node (lf 963870386419851398) (lf 16107044881) (lf 963870386419851398) (lf 963870386419851398)) (lf 103916399583387) (lf 139103053766813) (lf 1148553160883421374)) (node (node (lf 87650737709102135901454371) (lf 131953878499386) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4765294659) (lf 130307766132963) (lf 3375413)) (node (lf 1053937981860438178) (lf 6241755205) (lf 59930565189709) (lf 3506535))) (node (node (node (lf 1187857) (lf 11275395112) (lf 1187857) (lf 1187857)) (lf 11437260579666835849238) (lf 8191327264458147414166) (lf 2023603)) (node (node (lf 120409073885339) (lf 15301640216) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860077) (lf 14967070935) (lf 3293443)) (node (node (lf 125906229436579) (lf 128657088397396) (lf 125906229436579) (lf 125906229436579)) (lf 11953940561512599404548) (lf 13208364209916231598118) (lf 3506491)) (node (lf 15906218149) (lf 7449862223) (lf 130307900350669) (lf 3473779))))) (node (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 14966972619) (lf 132507057823949)) (node (node (lf 1187977) (lf 12482723847) (lf 1187977) (lf 1187977)) (lf 9076653869361651925142) (lf 66526426882133) (lf 17114800375)) (node (node (lf 981871590655615122) (lf 17046683672) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311917) (lf 17114587351) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 119861129461846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14295867589) (lf 7584161893) (lf 3375425))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (lf 132503030849709) (lf 5704933443) (lf 7584211023)) (node (node (lf 29138736029715) (lf 16643981319) (lf 29138736029715) (lf 29138736029715)) (lf 66524816023605) (lf 104576584825608357357895706) (lf 136904768684216)) (node (node (lf 1302559) (lf 12080119860) (lf 1302559) (lf 1302559)) (lf 35738356244511) (lf 999920078052524192) (lf 3326223)) (node (node (lf 1384489) (lf 138553766936676) (lf 1384489) (lf 1384489)) (lf 15638077637) (lf 16712081641) (lf 3490133))) (node (node (node (lf 368657) (lf 12483338298) (lf 368657) (lf 368657)) (lf 12148170915) (lf 8043744303020015894674) (lf 1144046262788374734)) (node (node (lf 30238650343447) (lf 524305) (lf 30238650343447) (lf 30238650343447)) (lf 34638576115755) (lf 51133398294557) (lf 16980345020)) (node (node (lf 14966841503) (lf 128655075131446) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 15369789603) (lf 3195173)) (node (lf 10994520702001000833058) (lf 120410282221763) (lf 1071986469458690250) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 16644087928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996881045) (lf 990910679573102740) (lf 1085498367650955440)) (node (node (lf 84628054252200188107194376) (lf 16912621692) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855787295844221082) (lf 16980353181) (lf 8523817025)) (node (node (lf 1351717) (lf 14362001472) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 128108474179749) (lf 3522869)) (node (lf 7315234853) (lf 14027432133) (lf 62129722662989) (lf 3457387)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 16040845519) (lf 139104127590605)) (node (node (lf 1204243) (lf 14227767303) (lf 1204243) (lf 1204243)) (lf 35737953558581) (lf 14564384981) (lf 17114783927)) (node (node (lf 6241624093) (lf 11274813480) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 140202699612375) (lf 3178761)) (node (node (lf 30239321546787) (lf 136353804124246) (lf 30239321546787) (lf 30239321546787)) (lf 8412670172895966150788) (lf 7584161833) (lf 3490115))) (node (node (node (lf 188423) (lf 1106053) (lf 188423) (lf 188423)) (lf 1466419) (lf 5839151123) (lf 7449960495)) (node (node (lf 29139004497941) (lf 17046683655) (lf 29139004497941) (lf 29139004497941)) (lf 35737953443865) (lf 121510733373595) (lf 8389615675)) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (lf 69823350956087) (lf 120960776274080) (lf 3211543)) (node (node (lf 89464347826474012186542088) (lf 138554169589866) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1044949476048404616) (lf 1117024664621449384) (lf 3424599))) (node (node (node (lf 1286289) (lf 14228168788) (lf 1286289) (lf 1286289)) (lf 12550824083) (lf 51133264076869) (lf 1144045712696787118)) (node (node (lf 47830836371475) (lf 14362001425) (lf 47830836371475) (lf 47830836371475)) (lf 94905178124558541550600218) (lf 14832853197) (lf 14093884496544365527102)) (node (node (lf 10625612834976808796176) (lf 139650191573046) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1144019321196232862) (lf 1876069) (lf 3457321)) (node (lf 129204227498147) (lf 129206509461699) (lf 1071985919098699946) (lf 3457381))) (node (node (node (lf 1302663) (lf 17046741118) (lf 1302663) (lf 1302663)) (lf 846776247694688404) (lf 47834326425623) (lf 1007667)) (node (node (lf 50031738724379) (lf 12080021528) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 1826911) (lf 8389533761)) (node (node (lf 55528357437477) (lf 16107044928) (lf 55528357437477) (lf 55528357437477)) (lf 15235375299) (lf 1062975421309026468) (lf 3473719)) (node (lf 11611234469) (lf 15906480325) (lf 110016824881924623630434348) (lf 3408241)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 1712335) (lf 8855504637150434525356)) (node (node (lf 10403094675) (lf 14630469639) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 16711885015) (lf 1693419987324829752)) (node (node (lf 12684861595) (lf 125355600674856) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 140202699579551) (lf 3244301)) (node (node (lf 3691323431) (lf 128657491050586) (lf 3691323431) (lf 3691323431)) (lf 5839118407) (lf 66527500738601) (lf 3195211))) (node (node (node (lf 1237127) (lf 1089560) (lf 1237127) (lf 1237127)) (lf 3557187603) (lf 14698586323) (lf 110621361578709332567638062)) (node (node (lf 83417800140907063963435012) (lf 11274616849) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107974313) (lf 999920078253867210) (lf 8255266907)) (node (node (lf 10805829783) (lf 138550545711156) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 6778806307) (lf 3522841)) (node (node (lf 101716705222793) (lf 139654083887216) (lf 101716705222793) (lf 101716705222793)) (lf 1663051) (lf 59930565173323) (lf 3359067))) (node (node (node (lf 1679493) (lf 14630821978) (lf 1679493) (lf 1679493)) (lf 11363464596172608782356) (lf 12544182333624451366932) (lf 132507192107217)) (node (node (lf 118209782210711) (lf 15302008932) (lf 118209782210711) (lf 118209782210711)) (lf 105016045559979) (lf 139103053766869) (lf 140204243271870)) (node (node (lf 2885984291) (lf 119859250413626) (lf 2885984291) (lf 2885984291)) (lf 4362592317) (lf 13134568226422340206628) (lf 3260715)) (node (lf 129205167055019) (lf 1053955576194228418) (lf 62129722712141) (lf 3408231))) (node (node (node (lf 1695903) (lf 196615) (lf 1695903) (lf 1695903)) (lf 11437260579666835947558) (lf 12617996333166656798742) (lf 1666398938913718322)) (node (node (lf 102815008792731) (lf 14227767320) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311931) (lf 69825364451407) (lf 3195139)) (node (node (lf 88255274378863047984037892) (lf 117661971955796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530505150531) (lf 7449665575) (lf 3391803)) (node (lf 12685025453) (lf 6375989323) (lf 132507057873101) (lf 3359091)))) (node (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (lf 16040452263) (lf 1974481) (lf 1957999)) (node (node (lf 12013756563) (lf 15704342535) (lf 12013756563) (lf 12013756563)) (lf 66524279136297) (lf 2040025) (lf 136905708339384)) (node (node (lf 14832378013) (lf 138549740404776) (lf 14832378013) (lf 14832378013)) (lf 1135011022027194524) (lf 14967054545) (lf 3211535)) (node (node (lf 100617059377319) (lf 139652607492186) (lf 100617059377319) (lf 100617059377319)) (lf 15637995717) (lf 132506789388457) (lf 3375445))) (node (node (node (lf 9739988966106397196292) (lf 12080685108) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3959840803) (lf 14430134467) (lf 140203907735759)) (node (node (lf 810733704834072708) (lf 12214255633) (lf 810733704834072708) (lf 810733704834072708)) (lf 101717040857256) (lf 999919527894007962) (lf 8389501021)) (node (node (lf 12819095707) (lf 116560447045686) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 7181459523) (lf 3522847)) (node (lf 1400875) (lf 12175256455500821782594) (lf 109412288176133265261609002) (lf 3490139))) (node (node (node (lf 918828892453732484) (lf 15704563818) (lf 918828892453732484) (lf 918828892453732484)) (lf 103916265447603) (lf 990910679573217476) (lf 1085498367919587536)) (node (node (lf 48930482233353) (lf 16107315312) (lf 48930482233353) (lf 48930482233353)) (lf 105015911276715) (lf 14832804045) (lf 8523849849)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (lf 5033730115) (lf 128108474425541) (lf 3391797)) (node (lf 1417261) (lf 7315628109) (lf 59930565189677) (lf 3539303))) (node (node (node (lf 139273) (lf 12080021511) (lf 139273) (lf 139273)) (lf 11437260579116744491030) (lf 9076798002144061571222) (lf 1859795)) (node (node (lf 102815008776339) (lf 15704342552) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860061) (lf 14967070927) (lf 3326211)) (node (node (lf 99517413531813) (lf 131955623329876) (lf 99517413531813) (lf 99517413531813)) (lf 13758931139) (lf 1612345847780524070) (lf 3522875)) (node (lf 15906349229) (lf 14027448523) (lf 130307900350637) (lf 3506547))))) (node (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 3154468903) (lf 16040714443) (lf 132507057823917)) (node (node (lf 1319057) (lf 12483354682) (lf 1319057) (lf 1319057)) (lf 9076626847213796245654) (lf 48934106603545) (lf 16712130775)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 14967038111) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 125358687682646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15369609413) (lf 8121032805) (lf 3440961))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (lf 132503030849705) (lf 5704933395) (lf 7584210991)) (node (node (lf 46730922074131) (lf 16644104312) (lf 46730922074131) (lf 46730922074131)) (lf 31339638497305) (lf 104576584816600607743361050) (lf 8523849851)) (node (node (lf 6375612447) (lf 116560312827956) (lf 6375612447) (lf 6375612447)) (lf 69823350956091) (lf 122060556402848) (lf 3490067)) (node (node (lf 22542605918217) (lf 139653278580836) (lf 22542605918217) (lf 22542605918217)) (lf 15638143173) (lf 136905372803241) (lf 3539285))) (node (node (node (lf 630801) (lf 524293) (lf 630801) (lf 630801)) (lf 12148170899) (lf 1744981) (lf 1144046262788374702)) (node (node (lf 47830836387863) (lf 1187904) (lf 47830836387863) (lf 47830836387863)) (lf 32439015923739) (lf 68725718556701) (lf 139104060407996)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (lf 860289795624386718) (lf 15772442819) (lf 3227941)) (node (lf 10994736874783114616866) (lf 129206375243971) (lf 1071986469458690218) (lf 3375461))) (node (node (node (lf 1302673) (lf 16912449541) (lf 1302673) (lf 1302673)) (lf 846777897163571364) (lf 1761367) (lf 1085497268139327664)) (node (node (lf 1269787) (lf 17046683665) (lf 1269787) (lf 1269787)) (lf 855787295844155546) (lf 139103053717709) (lf 8523751489)) (node (node (lf 29139809902627) (lf 14630469696) (lf 29139809902627) (lf 29139809902627)) (lf 15235326147) (lf 1062977070778040516) (lf 3359031)) (node (lf 7315365933) (lf 14832771277) (lf 62129722662957) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 11879702699) (lf 8781650092566125297862) (lf 139104127590573)) (node (node (lf 1543675923) (lf 14228185172) (lf 1543675923) (lf 1543675923)) (lf 31339772813353) (lf 136903762043093) (lf 16577650871)) (node (node (lf 85837127663781805736280084) (lf 116559507521576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021045) (lf 140202699612367) (lf 3211529)) (node (node (lf 2751782947) (lf 138552827412566) (lf 2751782947) (lf 2751782947)) (lf 1630279) (lf 8121032745) (lf 3342661))) (node (node (node (lf 319495) (lf 1187845) (lf 319495) (lf 319495)) (lf 3691421747) (lf 6107586627) (lf 69826438324303)) (node (node (lf 46731190542357) (lf 17046757502) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023593) (lf 122610245066955) (lf 8523833451)) (node (node (lf 6375858207) (lf 128654940913716) (lf 6375858207) (lf 6375858207)) (lf 34638576148527) (lf 1859683) (lf 3277079)) (node (node (lf 89464347826477860678582280) (lf 139653681234026) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1044953874094915720) (lf 1925227) (lf 3473751))) (node (node (node (lf 1679505) (lf 14362001413) (lf 1679505) (lf 1679505)) (lf 6863008549520194945170) (lf 51132995510293) (lf 1974385)) (node (node (lf 47832446984211) (lf 14362484822) (lf 47832446984211) (lf 47832446984211)) (lf 94905178115550791936065562) (lf 16980353243) (lf 140204310257855)) (node (node (lf 88521290514576) (lf 12482773050) (lf 88521290514576) (lf 88521290514576)) (lf 1144019320927797406) (lf 59930430971941) (lf 3522857)) (node (lf 129205167038635) (lf 129207314800843) (lf 1941613) (lf 3506533))) (node (node (node (lf 1433735) (lf 1187847) (lf 1433735) (lf 1433735)) (lf 846777897163456660) (lf 12617996333166656897094) (lf 811091)) (node (node (lf 50031738740763) (lf 12214255640) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026805) (lf 52232909938767) (lf 8121098305)) (node (node (lf 55528894308389) (lf 16643981376) (lf 55528894308389) (lf 55528894308389)) (lf 8338874188302428700867) (lf 1062977070777794724) (lf 3506487)) (node (lf 12684992683) (lf 15906611405) (lf 110016824881924623227781164) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 12819226795) (lf 16174948559) (lf 9298240007368015970476)) (node (node (lf 12013707411) (lf 14630838362) (lf 12013707411) (lf 12013707411)) (lf 35737953558553) (lf 1777877) (lf 136905775456441)) (node (node (lf 14832345243) (lf 128654135607336) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 9371950412022486253726) (lf 3293453)) (node (node (lf 3691307043) (lf 131956025983066) (lf 3691307043) (lf 3691307043)) (lf 12027664488512300269574) (lf 66528037642281) (lf 3244363))) (node (node (node (lf 1368199) (lf 11274616837) (lf 1368199) (lf 1368199)) (lf 3959873587) (lf 14295916739) (lf 140203907735787)) (node (node (lf 117108525670547) (lf 11275477032) (lf 117108525670547) (lf 117108525670547)) (lf 136901614297269) (lf 999920078253867162) (lf 8255266875)) (node (node (lf 12819112095) (lf 139650057355316) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 876643) (lf 3244315)) (node (node (lf 8560081976655523119240) (lf 138555109113976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 58829979623499) (lf 59930565173291) (lf 3391835))) (node (node (node (lf 1417373) (lf 15301640197) (lf 1417373) (lf 1417373)) (lf 11363446580124630417428) (lf 12544200348022960848916) (lf 132507192107185)) (node (node (lf 819742003734659206) (lf 15704342545) (lf 819742003734659206) (lf 819742003734659206)) (lf 105016045559963) (lf 121510733455517) (lf 140204243140798)) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (lf 96716463925156082222497824) (lf 13134550210374361710628) (lf 3309867)) (node (lf 129205167022243) (lf 1053962173398221003) (lf 62129722712109) (lf 3424615))) (node (node (node (lf 1695919) (lf 1105944) (lf 1695919) (lf 1695919)) (lf 11437260579666835947542) (lf 12617996332616565440534) (lf 2023651)) (node (node (lf 120407194837147) (lf 14362001432) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504349) (lf 69825364451359) (lf 3219847)) (node (node (lf 125905424130211) (lf 119860995244116) (lf 125905424130211) (lf 125905424130211)) (lf 55531042021443) (lf 1612349146718289990) (lf 3440955)) (node (lf 15906250925) (lf 7449731147) (lf 132507057873069) (lf 3391859)))) (node (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (lf 16040583343) (lf 1728595) (lf 7584211051)) (node (node (lf 14161240211) (lf 15704580202) (lf 14161240211) (lf 14161240211)) (lf 66524279136281) (lf 1794139) (lf 136905708208312)) (node (node (lf 12684861589) (lf 139649252048936) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 14967054497) (lf 3244303)) (node (node (lf 783718705347707014) (lf 128658162139236) (lf 783718705347707014) (lf 783718705347707014)) (lf 15638077639) (lf 16712016101) (lf 3391829))) (node (node (node (lf 9740061023700435124228) (lf 12214255621) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3959840787) (lf 14430134419) (lf 140203907735727)) (node (node (lf 954848892909928580) (lf 12215001142) (lf 954848892909928580) (lf 954848892909928580)) (lf 136351858475188) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 14966579355) (lf 117659958689846) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 7181459491) (lf 3211553)) (node (lf 58827831877675) (lf 12175328519692063703115) (lf 109412288167125515646877738) (lf 3539291))) (node (node (node (lf 253969) (lf 16107044869) (lf 253969) (lf 253969)) (lf 101716973740181) (lf 990910679573217428) (lf 1085498367919587504)) (node (node (lf 84626873552489231146975240) (lf 16643981329) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 105015911276699) (lf 16980353237) (lf 8523849841)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (lf 5570601027) (lf 128108474425509) (lf 3424565)) (node (lf 3288703019) (lf 13758980293) (lf 68726792478797) (lf 3359083))) (node (node (node (lf 270353) (lf 12080701492) (lf 270353) (lf 270353)) (lf 105015777091763) (lf 9076798002144061472918) (lf 1859763)) (node (node (lf 120409073901723) (lf 16107044888) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977645) (lf 17114587355) (lf 3350935)) (node (node (lf 125905692598437) (lf 136353669906516) (lf 125905692598437) (lf 125905692598437)) (lf 14295802051) (lf 1612349146718060582) (lf 3178813)) (node (lf 8707709976289488486564) (lf 14966989007) (lf 139104127639757) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32438587a908e12b36566825495a3022c04486370be6198a567c42108a12b3642b875a958b110c0814abf871e0eb2544c42108a528e640286949407280c2aa4a0f8b0e271633a89c50d291cfe26786c48e671a2c51c471d95121afa389c23713dd1c4611b82768def01a4379c49d11c11bc615b824104cd01a624180690e022014463858708b329ac34a41278c5215e2061c0c9011b0c8413b4069892e12744708acb00d222dc2ca816f11761fdc3e4879f02ca23642998483009a20cc4658421158e1c740618ac504d6028c22980bf011a049c46340c391b21e7c3fb8069116e05b40b4816f1176127456587c911c216544658ac70a66108438e8165090621bc417807b00d6013c02688331166053425f80c304da283c05f83770022023404c809500020f5437886f30e22012c26284bb11a50536563845908a60ddc55f40c391b21e7c3e48069116e05b40b4816f117612744708595159614cc3fb88cb08422b1c14580c311ca0c3c46186b70cea08fc46384bf024e154c2e786c0824f12fc0b4816d10de20bc045808700f60ddc00086f10de61c4402584c511a61b9429484ff11d1030e241869510161c1c39988030e161ea44658ac7084214cc437882f00f617642a9837711662afc22984c700961c4438986f30dee1bc439f8001018611c407081270dd60532565c491119d2b260ca857c958f14cc2ed83790aa51166299855308b211442ed8425157d2b1629984210e3a1154051826a957f21bc417807b014e02bc4eb471d845a090c33a86b711851bd640886f48af71c7403240698f92059446c85330af623742e885850aa601a447081bb8dde231a034c37101160224042806b00d221cc24a85ab036e06ec1d682b9157d1f4e11782768af71e7c04580890fa615ec2e78ac38b52199a560c8c714d70ac445947d382ca120c04480850b06161c2a881bb11c20aec24d84951176232c46788b3016229aa2bdc7c902ca2364299855306e2120c0458089010a01ac03488730b5219940db83ad037618740c5838f051615ec3e9870b10061a5447082b9092a2afe0d1801307352af6152823105de094a55dc6e5118d2ae6388804a956f13b42944ab58b0e1a52559c4210162114a4edc6f313b52ac64058a4b08a52abe0588254955b06fc0e184a3094203b407883bb076e275a3c9c80f0f252aae1b283df07192aa621a84b6954f1b1436184e915152a961f483e50acd2a8e50383d295430fbc02e84e50c312a7e1f5838c93d3136c4f44a0194021a52540c11d07de2a02538c48514e12a7633382150cb92a6e0fc805c90431f1c311870b10421b32547c63713a11eb640387ac90af208c3d447e9943a1f1a3c0ca8f10ad1c8639087e90f012a6633b8a97830216742b44a958c162a4e18a86c29523107c240472588b609b237fc0650dfe1c923a7c60500b91c26384874e951f007c00e8a36951b180c3614a8b8c122a02381c7030ebd2a2638187a0950f14c42bb4a858a6215f23a5c5310c4616142bc41b18d12007c00e80190d3e1a6c15c85830b4a167c41b884710be215c11185310362155c541874a8eff086c03c43098efe0c223aec8170eb92a0e40b87c89503182c02e4a7f8ece1d2253ec7c50e6529ee2d2869a94f318a42c04a7789ba29d61c2845c94e70c3c1724a71803e006c5354a6f8d120adc536c49d0d3d29ae210845494d31a2412082b705091d36382874c94cf19d43ad88230fe9299634585050dad298e307805c94af1a2c52b4815902e2052530c2b70d3d297e3b3875a94bb1c043ea4a5b8922296620e852a94af10cc2468a558a0a11f2528c43514a1294e272805c94a3132c25b47658e121d92527c241056a0a1a526c5ab147d292e38387a494931f343f987a2948f1e94522c7c50ec5290e40b879e948327cc3b04a3f892628f6343869a9477208c4104a398a1a120251bc5310aad1dce3858772946b007400d8256946717e43614a3189361a6a517c4950d3528b61ca846f07f615da515c6cd0f5a201c4134a298a6e19d2513c42909de0e542374a2594021d72511c2410d120adc1434a21872a14dc31585768eab1fa43aa4a1f84620be41294a1d90461f4a50dc3eb00b928662988554942f1ad42118674940f0f8450342038406071250ac56b0ad20fb4303805c9417102c5054a1383ae1732508c5330ba216f2507c79f0f9211542ab80a302ca09b2506c5330bb216ea3efc8230fbd282e10f8078941307441754669851a16143348223032a05bc2bc81ab0fa6208c3a44a0787c61b0216cc68105b212da502c63d0da5280e3e48a01902e20124ffc0d1019e272a4fec2750af227ee3b689f98fe61f624fbc0a308a527d608084b693e71c143e649f1819209da4f7c19504e927b6172867b0da927ae380875d04a92756000817113a927a626c805c93cf0c4c2ff49e58b8e17340fe83e300b9278e2ff86c293c31a1436b471d8e3a277e02586f70e25277630f857893b71bc400049d98166275e00089d580961bc440787108ecf208c3b349d38b2215524e8c6850da5273e34286d48bff18042ff805c939b0f3c28784b49397065c0cc89c98002019437a88110e39271e38e80648e071c0c40c49c58fea208c40149c386ce0d942e249c192760abc48449bf937e24ec1528920937f0a4c14c8924937b26f44d18585136126f62c3858b1341) (q (ReplayFast.packedGroup 6 0x1ffc33a473b8ffa19d239cc7f90ce91ca63fa86748e4f1fec33a43618f160d82391c78d06c107a63ac81e882b71d040ad41318e7a04c2087c73b021d1c6639c810e81231ca404847158e4e0242032c72300c9012e38c804a8dfb1c5402540018dfa000237dc6fb00011be637c8000942715245094a798d6e2ab219cc62306711fa629887e893ff00b44ff49cb805e272a539c0871501027e04e809e94d70aac5354a0d8a6e29e2209c24314e50e5e2c48aba81a700b40694173803a05ca0bac01d02e90dee01883968107007c1bd403d8106104a00cc019007900fe00c803e816b006c05a439b8d522832115c027153d080e01c839a817b008c05e40bf804602fa044c0890455053e043814e808300cc02041df83be080a505c0391415035e01a80d681b300d406c40db806a036a0d0c037034106260128188834700dc0d1419f806e067a1c6c0270719061e0128186830b00940c24af787be2bda555c02715552d1e2448ad494530f3c25a47f7902e1fdc5144b45852227c23f2c7f30fc91d7e403875e8fc3205c3f04b43870e15ba5a0c42912e92a063618a810d8917d62fa85f700b91c6e38d8064967f07c40ed420d841a082c13a4b33966615ba38bc04b0f861c5a59ec42908dd1bd637a80009677294c3624b39893a1a9259bc1db05c51c860f682e28c4b065c29d85788673189431380650e420ce259ac1d705c511ee33c847a966705941294b31883a199a351c6870d452cbe20883aa965b168434e46a38b5612543514b2b885225da594c41d0cc92b8e1c385668e9f0bac171811513c9184e303874e8c23184402d8612813f027c5714b2780b2015c30a4b25886a13543628aa9069712d40fe8115140e01721a4c34b00e60d22591c4e909ce0172529c4e314a52c8602c805b06312c7e342869a963b09ac133811f017d2c6e013856a96330a5458bc237162b0c8413a4b138fee19d2588c1770ad1285e0ca8a170aed1dfe01b877e961f18fc19f86d4961b089c31f86649617008c013846094f71a1c24a8a7a961316642b74b07868a1b5a582c1f506312c0e28287a8960308c4117893895f305bc57c8aba95ff229c03c4afd8282120257dc6850d1626321b5c4b709720dac1ea471b901e1c6a57cca4104a52bde1b283d48fd315dc3f4855295e7008c08f8a8a9597008c0138462958308c41294a4988a229242ab4a45867a0a2250bc9fb04e928062c285528f43201c3d048dd84921a0a3e5c8070f95236629b862915b11dc63c48770919f124429548cb84821a0a026c4cf0099230e2378577116f27e43d7486f861e0d1a026c04d00ce20be04580870a551fc62a086828fb31fcc3f847cd8d1611e23e4c43308f101360268aca8f4b1e9452282548f531a2c369479f94021e7a026c04d0de505362e8806a80d3032414b8ad5065a013e3858276809b234c033804d009e12fc0a684f109de13cc474849700d213aa38fc59b0ccd01ae299855480d301ac369868d117e230c03481bb83762372042c27713fe09d2034c48301160224568866311b2173c301853711aa01a42aa87c9102e2014467869480f71c7c032406b8c3a232c214848310de022c042807b105e22cc3d488c70dde1f3446e880510122b44383806b102e1fcc46c879f0fee1f645448451142e15dc2bc80a706e20d6c1c7815900020eb437c85a9100222dc38f819300c905360a68a368f530ac4463414d809a013c560814d0f52230e383858b11b90536469804d009e05343d4c49709d5053621484830d2a200c41187a908de0e3c40288170fee1f843db879f0f92019c437808b010a01ec41784bf09be232c2288371075a22cc56a88bf118e1a3437786d30dae237430e863700d60cf42cd88d9142e230c46a86b5155a08f40a685dd0b791c1e04580890b061c1a558c68b08f9238619e86d480cf2bcc47280670e03238437588c680d718dc29b88d880cf019c3428af311ca1c0424c869b118e1bb4558406795ee1c0403580670996145a57bc7010a0a23a457988e50dba1b7c47088dd09321a1c53d4ac98a622b2257ac24305c92bce26f870095e3187c29b857695df08bc1294aed81ce128a575c2ed0b9e1b0a574c31f0da92b960518ae495cf02e41364ae586e21182571c7050d052aee0b78a188e031c042828aba95c3173c2a94adf8162095a56cc1950af12aee47487010a3228dc470868715761a6a52ec1950cea15e452e87f68ed7201c3b54abb918e1b9c558c5a511b91f5e40387d694d7122c0588ab10d2928de55d88e8919f0a64463470b8f621f143b74705801e00442a547019196233c21084ed097e022c04285190e0a2384463848514d61f3440188050e161c043d4879f08de2b6422847cd8dd6239404580890d2a160c37788dd0e0f199c301858711a91c16382869f00d6019c34288e90a2e133c47286e1118d1c1646788cb09da12fc45987071176108424380b115121e743d1870b0e0a1ea43e68ad5117e1a2415c88b70d3628dc2374adb82de096a51bc583071e022c042859f075623541b8816f146d1c1e145842114c20aec45f88b3116e231c064848708e21ea43d787b10e161c14383879d0fb21dbc56d869b0d0a23a40ca832d04f52b7611181ae95b7160c04580850b3e2354298819508a215f456cc371071e0eaa530c68914c12b5e42b880295ab03242384ad38f3a) (ReplayFast.packedGroup 6 0xbbc602c27713d727ac3b44c018cf21a644828bf90d0e2644344894d019208bc1288697051626ec600875b17fe1d9c4c1827708c221fc18f8ba9180625cc1908960980719ec17282eb03de0c72600c689129a08bc1458255060625ca5ffc48708421d6c3b1885714fa11cc071838f00760eba5fec46108ba2ea45918bfb85ca07bc1754bf9814602c42308982867308bc2c28531072e20440ca87c7060628743b3857904f209d4095833897ef1bb44b94157840e055c0e24bf595ea0ba410b8b3e829b14cc531814c97e709dc104832b0e352fc6338825297af137c36086c503fa2f5c02e83e917df148c2968139029d2f5e08d811f17ad2fb619e82e297d7298c2a949d582d627525f4c53504661e2a5f3c2f90986291e12a8a4708a52f9609d80d6841309dc104827893bb14dc4ee4be38016003401a4be18846128a5efca2504a92f762428b7c838f05540f081c697b7164448a4bd994961cea557c2a3155d2f5e26f846508be14b433c83a50d352f56210890e97a707f418c4bd1886a132c22f4bcf8b2605325e6c2ed158105360b7814c94c727cc393482f805600bc44c816f0359022e3068a6280cf019c41740878046009c42684df08c9019e043808b00ce14b25e5c4df179310cc22f42f7806200b423940198e361c3400c425984620bdc12c4bc78ba2154a5e2c4c108a12f0e15482a112dd2f062bb866f08dd2efe11f82ca977b14ec0c785789777108c228408f811e034a5dcc43509aa117a5dbc3df09752ed62cf856897670a9c5574bb1885611ba3c8c4290f150dee3c8837a953f2a7c25d4bab975612d25d7c5f10acd2eb64d5853313452eae09f84ba9753044c04a80bc974f17e43634ba58bf215b219ac337066a271a5d1c5eb102d234e11b88d29743166c2b448bb91760024006800b0fe52e7e29885890aad2e7600587bc9737002c3fd4b99811e10b42384b978c5226aa5cac3890add2e4e1c4845c84b302cc12c4b91884e02ac2294b8f8e962e364fc872686e71c6c1b989c697170bb43624b898d8a1b0c30789e886e72ae41b986f4970f10844c84b8592e60c844a6420b93e61552102c205041606aa1b9c42506e611425c1c4510a5e0dc42b64b818c4625b25bfc0b1106914f6212853d0e712df6210847096f7108439c4b7984620bdc5bbc0b304a92dd60068009006d0d2e36286c1069612da592c4d50d8a1b040fe843515962c945ba811f00ba281c25d8095153d2dd621a84d50936117a225c2570cde112c2ab4a5f94be20a25b9c425084e276a5b7cb6f0f1610c437c45ed8bda012c3f34a3d891e28f25b8c16f15cb2a0c3ae855715ca095a5b7c53d16db10bc3c54b6b8326063c4e44b698c0619725b3c7770f7229e416448d3866609da110c537133d07a60b682f1044206fc0f4478f81e2275a041c8d3001a002400587b48003020c000878e96cb08c43c54b638efa1f7c53c85bc83d317740f44b618d661ae44ce4b5f96be0abc152890696bf2434154892496bb2d7414e82a912412d764838293121120a6177882896b71acc358895496b308dc13a41cb83961722204c3ff08120ec25abc1d70e9d2d5606484749383270414f829d11d52d4e4a285d912852d4609f8104969f086410e8162969b17d42e24b4b80ee10142e6882303b12d2635686a912b12c6e204820296271aac3548994824f14dc0934af9864e0ccc49d4ac995022aee4d785d9134d2ab630f85ba953f04fc0814a81935e229c4d348af8a6217642a948ab8fea1f0c453c5330aa5221e44389a90bb22682451c0251635227e4d3891f1592253244dc025004609aa44bc549048a1a0a449c6ad0d4e2582447c37f0755165e2c985971345222e4458909052e23aa445c2ad052a23ba443c5d30bc6267a441c003000a093a43fc4610242117243dc6ab0d5a255243bc1eb0b8d21ce02c810290e30094011826e90d31e2c2be846d04f121560b78a1e905b09ac13481f9030d20a611882a102de094a411c5c503e2173240bc16d143120462c48af8802b218400a480f90a2203a403c84d100d200642488008fff21043ff47fd90d21ff23fdc8650ff51fe643687f88feb21743fa47f3907a1fca3e2c8350f891f0e42c87c28f7b20e43de47b7908a1eda3dac8550f6901e641980788f6320cc3d8479590621e52019c021006500a641580288f07005c3c140418042010200cc07d003100fe03e803e803300ac00c403f805600fa03cc82d00f1003600680788017002c03c4009801201e200ac8a30029203e4498014900f223c00a4801911600523ffc88300291ff645580148ff7229c00a47f9915e00523fac89f00291fce43f80148f8b21dc00a47c3913600523dec87b00291ede44380148f6b225c00a47b190e600523cac871002901be037801480db01b400a40398072005201bc037002900ce0198014805300a400a478390520052038c071002900d601a801480971e0c02540018f060002032c7c300c91bee3e186fa8df3200437c474790021d1a395c8010e551e3640887948e8b20443a24751901e1d4239cc8070e711e2e40b8b128f13205c3db4775902e1dd2394c8230e51056e411815a8efb208c3da41318f1204c2087c789021d02463c480908eb31e243be47358f121cd2391c7c50e451c563e287148e831f143de473d8f8a1ec21b0c7f306c107a63f981e88ceb))) (q (q (ReplayFast.packedGroup 6 0xa2c127867b045a065413a876d13f2167c42c85310e9615e4436861d0a0a1b4a50dca7b049d1d8633d869a8e33093c33d8a2f0b06000c002800714361ff4127867b045a12542cf85ab0b4a1a7c42c87bd002a0a2c0b787190fa20e5c2e786c305da292412988410ec20654424874d1503088c0d547198516093c38c884d045a2b3250dc24f0e3221341168007000a000c50d85831502167c2d585a510b21ef400a816f0bc628643e88acd8eca2dfc12b4a81959a0a2c5404acd8926093a50dca3f049f19ec50d8859049e2a6e4308a6d8b4a09fa127c67b049e09fe24e869a849f000c0028007049e1ff42f18a6d0fe609fc1168a9b0006001c002824f0ffa29b43f9830310012a6e0038005000616ac40887bc950319ec34f4a6d906a2a04536884c95031a0424c8b0a94db08b442882411082032413f8243108a212419082770ee2001c0028003049e1ff4356867b084219d424e869b0a62167c42c427f849e014c028828b04fe20f4121831b10e109fe41a8003000a001c1518800849f19ec536827f0d8a0bb43408acb109a21441168007000a000c145825d0fe62924420824f09da20d4386c421090e02c45668ad485b31b9c00a4069890e01a2127c003000a09fc362825d1492093c003870d05b21ed2524c25d00a6014412483188e1b0a2c0028003000e09fc362825d0fe608b41768681159621344288a1b10b21c343de86c10b9e2042386c421045a001c00280030572210412787c510922a04243886d09e201a213fc8510cf6001c0028003097e137c267884d0f6a10843868a1b10b2127434d85830b4a16ac00a87bd0a622a6c13f8377171e292213fc27f171f121c41a4a9b804e0084003851b16360eaa13fc5310842001c002800304fe2e3c12488450f8a1ae454d4b8f8a6208b44208195173e21b43588b8e973f2104145867b045a1b5c540831f0e1e20d213fc28b0cf608b4418882b002e13bc278886d0dae2a0418f827f108a210435c83610109292622887a313e6154c52485cf02de1b0c12e883c943719fc013802514352a6e210822d000e0014001878b0e761eac5258ad515661ffc120883c950319ec36b89d1043e19fc029802700aa00941a082d300f21b0c31e86410c2a286e2cf856a91d315f40638b6a916f1b7c00a46a18b561a8244fc0b310670de41bb89d6903b1ca44094799880a12ea39ac88304ba1c32398c83d04861eda38cc681091e2c2a387c833000e001400180c904ee1dbc39e8ad516fa10a44038b250f691c3633d8a6c8d7b053c28f81370dad17f62468bc880d705c403545fb8bfa17ec02e461980b2015c30c45eb88e622dc2be45718b4a0eca2acc393072a27221fbc315062e017206fc6c30d820c5418b8a1a80330064482403b8d861b042b481231535006600c87310d12253434389910cf60a2c4b980c906e208bc06f83f71306108424380b1007611541a9c79d0f4e1d9c39a827706a603821fbc9a70a620dc4474886d020e267421483f712c2083436186c5154e173c59189b50c0216144d78a810d6a298a106c311062608321fbc32116c209dc1b0c7710ce90836591805d07da1b02083cb2509aa1b14360831106260fb402e40df86e2037c064822f11d221b42108487016200ec22a82ed05de1e7436186c512c21d9c045811704ee0c7c17240df8712260a00cc9730d0e26443988019134e0e244c189bb06e21a244a6822f05160c0c01d8904807f17c432e403b8842121c05887a508a900664dd873106e21a244a6822f0d0e264434b86990cf20a2c47388ad003225cc48283030192041c0b8836104aa1d6c3b38bf7136a037c01f803b0e1a2fcc1f880e3035b10741d8403f85161a2434389910e620dc400c81a5007e037a071c3630405037e344894d05161a1c4c8873106e200644b98905019208bc18182550eb61d9c13b832b04121d7c40c876314fa1a5c34c88e7115a21ac0d680df01c6051c243898307ee173c2f185e9136a277c10683f1138d0fde4b983030d322fdc2ac89b507eb1074296436182e205ac06483030a6208bc47388ad10d6028c05880ad014a260c22f83f5103a1dbc3ed8559041209dc2f4854f06561bf44ef86f9138e10ac1c9857707ee0fec1b087af08ed0fd6064853111ce22b443583f50ab220645e8899d0d5610a439c4559897e1afc35584cb13390fd639e85310bb217a402586fd15721e6437c842b072611dc39183f517e60efc3b486ab0f15041e4c880c9137625cc18181a50a620dc4117828b11ce22b443582530ec21d6c3b1875f13e61d9c42b8a7d0ab2155c13c820904ee173c2f185eb0bd215c40cb831f06420cac4da8961020e00fc0d689df1572271c1f8820d014a276c215836107ea11da106c9910516038c2438983083a0dfc3338203036a0ec20d6c0ad0296037a083c30304a21c3c4ef8107015a052c60180e70d7a1c6200cc5310a9a253411788e7115a247c0ca816f0b122e7c3e387d1143a1d9c384889f0af209e40d68395041a034406480188e631cc46004bf98faa15e2398c689129a1a1c4c886970d3219ec33c828b12e608bc12888e910da24140648bf9180e258460487310ed209dc18f8bfd1306121c5ff80e106a60952604c90517f20944474886d14861d7412a82ed0d861b1425f8c091306302e2438ab2981311845918ba903e20ba2603c22f0642) (ReplayFast.packedGroup 6 0x13c42680b10916068c3da842314d6114c2c1879d0f4e1d9c3b2825504ae0d5413a818b035206e441c41a380060014003884910820a3411783530ff6013c42686eb0ffa09440298051099e1b9443684ff0e7e0bb418c87a5101e10ec53282d7096d013e003800500060d4c3fd8849009e1ed4544825c809f001c002800306a61fec12888491082013c196886d10ba068c276876290bb2124420832d10da000c003800506421edc18f801700a6014401184830912203c52b8bcb17ca0c7417241a390922104027832d10da000c003800506421edc18f83530ff609443b1849f00062104117801700a21424282850b16a201e442882eb0852075456a885d0e7a1ad429b873a809f2104003800500060d4c3fd822f10920a3450d81a310da2acc282885109120324214804e8347001c002800306a6068a50dc007000a000c1a987fb109213b450d8ab3800e001400183530ff60944424876384ba111c029805109be021c56586c50cf220ac18c86bd0dae14a419f8341080201e232acb5100f208641754353908208bc424828d17f221440648ab3114602c424383530e1a1e9412a84ed097e1d8c53e849d17fd0d4e5fc88511566228c24380b1108203241178849051a2ff41a98654956712744248003000a001c3fe830304a221045fc8851045e0a340138023180212fc3d2880708c219e442486ed0d3e1a6c43085a705791e9605884870f4a2aca600c849060621045fc8851019208bc14680270046119442680b1090e1c3412a84ed0ec629f45ffc0e1028e149a5fec007000a000c17683030d8a1ff2585c5a516152fe6249868704a21a7c34d85ab05792b4e2118487156613c45694bf78b4a22da5f3c19517f12f2601380250b3e12745cfc56b171f19dc34d4b7f8b4a1a925b7c62f0e352c2e0138021083a12441d94acd8b3a15ba2a8c73b0cea1e2c5258765100a115412b85510d292afe26f86c49513009c01184d5149310d423149fd804e00842c188709147001c0028003100e126404348838dba1fea1dec35d0779013e0278ad490631ba400a476188461d82415c6790da51e463b38278840f19dc103478d8a161b5a0a6c59302991d860588be68caf163432b474b8e52200a0dbc007000a000c2118421036d093e0ca89fd002e0a2c147889b1079005e00380050006093c3fd80170e63005437788008caf187c29b8a5c8cab001c0028003097e133c3da842308a50fce2428a8885a704340848a88836f203c28687b4827f13fc36b405582e20bfc1294017802e212402a828b000e0014001824f0ff619ec3a5886d0da60b4c42c813f0b0e0fca09fc80505a6216400b867b0e9621b43698849000e0014001824f0ff608b4375813f0ffa17cc28284ff10ba21443da8533036d0fce00380050006093c3fd86950dd6120c3fe80870a0a121442842d39092001c0028003049e1fec33f8027004a15b4301825d8dd61ff2103c5831146161c42c40179092001c0028003049e1fec50d80550516005c09f41b78d6a1e4209fc84900aa001c0028003049e1fec02980510dd61ff43618acd04ba0b4c18c40178c7e18f403c81250c6e21740038003000a14dc12787fb0c3a19fc01080250b9e194c32a8657114621642c387610d2a20144048a8313f222ac50c8579031606dc3de801702de1adc3984017800e0014001824f0ff619fc45188590b0e14dc3b08695101227e42bc8805150628640a985770fc208b4418882b002e04fc2de85bb06be081c1f983d9138e01ec3c68b6f07791d86013802109060eca09fc007000a000c12787fb0cfe228c42c8587045a009c010872713f22afc2bb4055800e0014001824f0ff601544368761000a001c001813f100e009c011868109be118a02ac0550cf62b345248883004e008c3408003000e001409f880708c62c2c33d863d0a321b4a438c41d076504fe00380050006093c3fd80550fe6212443882ed06060bbc3fe87b7027e286e372886c827f1b0c2f9867b00a6001458781db168e01e41a086d7027e0b9a438c007000a000c12787fb00aa1fcc42482a510e221b45668a1b1069220e03c8b0f0686220a5a3c50914092b3633d87349437001400180070fe619ec1168a1b0da6281431f807914930d041a288829437001c002800309da1414284850b10a201e438683430ffd285e245883490e3001c0028003049e1b943fd405580aa1d2c43647618dba1ff23a5c007000a000c12781a38ff61b94424405580aa141402a874b0482210400380050006093c3fd867b045a1a0433f8021004a1b5c369861d0c7e18f431b81a300f221740a08537109211f42408299071e0e8445181b910b21ef42c38a1680ab1d2c00380050006093c3fd8241108221c41768243108a19ec1168681106220ac00b805510a21d8436b86d30c7e18f431b807910ba0f54092813d0d6e12f442487b505321f1421480c9091209dc3b4876f0eea1cf416482cb08e6070c0e080f10ab11d86428874b048221042768835000e0014001824f0ff608b434080270046032414f82770ede1cf45a38bdd0852201c3da84cb08c51d2e12088410486211433d831f066621b439ac6d50dae18fc31e87198a1601e2127c719107a0904127887104861cd2127c24f0926001c00280031436005438c883d1092001c002800305761ef43b085830482210412188450642)) (q (ReplayFast.packedGroup 6 0x29ce121826714a70c2c186805c945b07f402e48e9849609343ff46338cee171a23ac67b05ca0bac09181ef00b911be50e8857145a11bc23a86330cde10ac21688e8945b287442b8bc0942f0aec020448f8866123c22e4a1587de048c02e49fd93ce13943a7865513d30c4436149e78d8a1b04189865493cb0ce418b86c493c7107424b852293af1ad45b148bf917e002c004800d0ffd275645989710dca26ea459c6dd0dd625ca451c97112be2c544a5489b884e08e437c4799886a1e64554486d9166002c00680090f892196117828d04e91c4e340867905060a1c0a080d886b71c4c4a940df86b62ec2001c00301bd041e0018106841b000c10643f780060fda430c00317c5022e001808a8bf7000c2fd48598006278a01dc003007521460018bd68697000c1a5484d80062e22424c00316e921160018b5680df000c037484180062d32036c00300d900d6001803480e3000c0384037800600da01cc00300711ed60018a728f63000c59146138006184a3a7c00314a51cd6001874e8beb000c2fa473180062c7238cc003154d1c3e0018aa08cab000c54545ff800627a2222c00314290176001805c877f000c4f24339800617fa169c00313cd09861478338817b125c001826109be08143d882d3151617fc05e86c484c30efc13084990ff50efe00182050f62022c169c4df0d02117c08f86c484c308143018730817b07f43408615164e0e14231826101790afe1ef83d2850b0454081420589be1b020d1c117020905b600187b10bfe0c5c3008b3a82b309a413682bb030d03861bc837713a901e65168393077e1c8a011ca19102e008a028c193040a15e2013c47103460382012c16d004705a44eb4021884211540b7800506ee095c12d8671046a0b4c2aa86f903ce1bf200bc6030d81001e0018037006a08b411782310ffe1edc3468a44800b05ac11982568007000c0028007002e21b401087fb0dca2002010c007000a000c40080230d12005c43686e71535005e01080230d1a05642338025002e014400380050006009c43288a3093a111c15f87b5088a105434180790a961b5436b86430e1d009e00380050006200401186e5004e1a344364087810e0a12013c65510c21b944368b4700f21cd2010c007000a000c3fe88490dd6219424e8003000a001c3fe88490dd621943768861004e008438c4159800e0014001880f000a000c0038841002a1954432849302b22122420c007000a000c400884110da1b9458588649083008c3478a65168e01e20acc007000a000c00a86e710da141453289d102b2190403c483d8276036241cc2ff02e2096a41ac0c7106904c60778325026120d62798b7c8f6b01440138021000e0eac1018b1b00ea054a38cc41d0ae109761778231102101e603c8022849f1904369419f884211ca012c007000a000c5e487fb004a1ff43758800804b001c002800317921fec01380250caa2184301859b0add01e61a1834500f10566011868900a2274436b821f0c920d142008153829e14aa043c21b033d014e0ac815304a5013e2a08ba4804720d412e801700460094027883d04d60b044208003000a001c3fd88490dd61ff41278845046e1c64430808700a6120c44d80270042124420e84970b5221441d6884d01920e3c21082770e1611ca213c23b084e1e2a38cc007000a000c12e87fb0cab1bbc4244087800e0014001808684bb127402941a3828e2ada029c04f107a21244208007000a000c02982370f6e093c3fe86ed0dc21bac430886d10ca1a140d1424f802e008c012830f04d9014e00380050006014c043c0870ff6210442483210f6e013c41e801700460094136830f04b906de35487f6810f2104424832d10da1a1432a4053809e20f44248841002e014c0288023000e0014001802504d609b4043886505761ef40db87fd06361bb4370886110da2a244fe8685161e2164298824f0c3a2744387c5090e3106de027883d002e008c012889b04da0c3c0038003000a021c43287c51092210445181b7002a1b9c43687b513a213b42828851090e1c3a3dac08710ca2124003800500060054373886d009e20f400b8023004a09ac15d87bd10821874342869b0b062f2442c8531049d0afe26784ff0a4e1b5c09b814e836f021c43288a3009e20f400b8023004a226c136830f108a001c001800504d61f1415d87bd10822a244fe8859032a14c413a824f0ed21db43b7861d13f21cf40db886d024e1acc3fa878b0be6108c36084cf0f6906de53d89d110a213b40db8207890e2b52043c89b1092001c00280030dd61ff40438a17040e1a542c782bf1071081e44d88490dde218442088030ece09d40ca82071071226e027883d002e0a2c44d4a89804e00942cc8b9e9437108c261845290e31d1c0ba404f809e20d242ec21f069d1e9e37780148cab2124420801700a2001c0028003063e0c8436b86d50f6e142428584ff0ca91d8e0ea833f05d50d4e1808b76857f162c4308207804e00842d4887083531bb400a404f90922104146822f000e001400183530ff6013c25f81a883730ddc37c41a984a221240298051004e008c003800500061bbc37286eb10c221b43fe8b8b0d8a0c640d186790d16081c2318851109a12140588bdf0d29068e5a38b0f00f20d043c6404f800e001400183530ff6210412882bf045e21241468021004a) (ReplayFast.packedGroup 6 0x26ac45789a280a308bc02842218a620882644c9b50dc225b2643c6a70d5226ba642c4fd18fd31f61fe8c7c990726cc4dd86e3136d32064d989710dde26da63fc3a518fb0e9c2914c7b8a0204dc292428785160a4c14388be98f3272c13a43c980ba0f244204c77890a13ec4c84c758916241237bc4410ded0cbe1978331138d064e0c9862d0af131ce283850318cb002c6324b8d8a6e2e323ccc4350f322bdc25d4c718dde25ca637c6630cba083c0f5859d011122ce459896f0dc226e2636c07300ea19223c7c0ed0f1d31ae31f86d498d314243694c678dd226d2632c009001a1fe2631c9730dde26d20fbc6650cba07dc0444c618236053a62fc00d0012002c407419d84820ad40ce428386860a0a62ec183145a15b262dc33d0db502a628080a88cc318ec113866096df161c149869488ff18c45b7447b88f611fa62cc4b7096a03ec1e4805c810b1dac39c85390109315e15c804098ab0ad41208a2c98a73144479829911dd3146158829f1275313e35b86b512a9066e389819b006d313624d85a5163d312e5e78a4110a905de0bb856a989306f42e34c478d8a1b0430483f6988b20a42988a6686b724fc1ad8910988730e44c74c4180820eaa0e9c1d3001530fe2f98204987b1b0432a8c2d8236125c6164c3b8cf21b5261cc6eb12c930de3638c35862630ce188805c98630edc2bd4c2f8582099a616c4df07e930ae2c3858f122928564d28595123901360268a14942f013450b4475809a11d2516c04d145929ce0268a7293fb01344fe49e7809a279a001c04d0005041e0268106841b013410643f7809a0fda045c04d011517ee02685fa90b3013442c403b809a00ea428c04d10a10d2e026834a909b01344264b25809a2c92422c04d108921060268840801701340054009809a0022006c04d00191ec602687b08c270134309474f809a1d3a39ac04d0e6917d602685f495e701345794719809a1c62387c04d0e1d195602686548bff01342ff4445809a1112020c04d0081282e0268a0a80bb013402e43bf809a0efa19cc04d06710b4e02682d283470ba4171813d0345079e2c381711432079c1294c298a62161c2a944d78be61722269c04d09ae134c02e44598a6611625ebc04d07ee1b0c5e4c1fb04d92e6e026800d17352bfe026850f0a222bfa5bbc6d516ee0a2243fc6770cf221fa5cec50514ca1ea410f834717ae04dc23f839f0a55035e026850514ca1ea41a08a0b0f9a11fc21f80d694a7013452943f983f2048c18d426f83fa07ec1374351809a0ce42e34309809a00345ce41e3880e10ec25e8733096a045c5e4412b8dd21bac4b641098126035a028c28f032a1624298816f0aae1f1c3e88a1d0ece1c243b28a370afa09d413c80510356094c12b83f90256078c1a881090e360c2252ac49314a9309e02684dd09c20172012c66d0049309637389709847308c4dd86ab1339308e35386b1133530860268009001a05b260fc5cb0b8a08640ec4c1d809a002c004800d0f6d305e02689e5182e0c543a74c198b8a30642e44c1b8532021260cc549042e076260bc04d13ca139442c4c1592b61ae44cb49e5809a27943604c1392d61b944d549d593aa26da608c94f0dca2572607c04d0c062b8c01d487f809a0e245c985670ad621fc1f781fb00b903ae00983cd03b502a602683c900ba134407b84b68123277c37a80a901d60242606c24d04961fca5e4c13b1791302608c814e980f08943314c038a662712071c0e3180301340da804097ff0e3c4614bfd892611e25fcc78b17db20943664be58dc224925f1c923046e24825efc3e107a90236146808c97af05041a34bcb897a12d408b81029793026c0814b8b809a1b5c5c586d290c301340048860940314c45004b8d971a2bc20cec19d05052ec61a18bb09783144c1274bb18c861b525d2c21f0c91009e1178421019202c4243829113e21da43b78a4314fa1cf422984bf004d2e8e5338828973f0134005800d00121ff25c5c14114152e264c389651316244418185e3054220425bbc21d1091226e06a847c909301344244701852e1c02386c22f0e1901ae2ee806a8c8f0134089805c8c8b191403b8646804b19c444d401d803a0092070c01d01c11566018855896d700bc5b5476184621d82386c2910e192a6e2998a9a84bb0a8412e4835890e20d240bc589102d2d2e2068b4a96eb16245d14a898a922a225b1c24917d90066342801896af026c5f24b51809a002c004800d100120f604d883c8eff01343bf4849801621225a6c23704f12d161998b5896771a2415b869c96470c0c577c28d15dd2c76058829104a92c6e0af818696170c3c363473388761cca388c3210e2109862f1826095a308bc13c4571845e2d12071c57101c60ec251bc5310af127d62f38ab893d717cc36048e5852e02c4181822f13d61c0246ac44313e9231e1b885668e0f02fc1364701865a27c237bc3d109691bce08082e888b317642aa41bb86ce0e32033c1010975013603386f3146e06ec38088e508b2180c02686c088b31c04472870715a2235402686c10b9e231c03384830dee28644f9880908b11c065858700962b1e2c3b489f0961712740334acb8762038c1d94ab785ea24e2559c6890b4e2a9e15c869c95430c3c12182e2953717442dd4087810e0a1a545c011017d2a260eb85ca945b09ac133811f1459)))) (q (q (ReplayFast.packedGroup 6 0x12be3cf8ace85bb2ed40ff412b82560b72255c2370cad07fe0ff8383936e0b764d886ed12dd07fe09589710dde26ca0e5c40d001906ee0ff809d05ba12ac0e5814509960fac11581bb00262d2c00642dd813a132c16e41ff813a132c0ff40f78e0a03da19dc075027a2bdc25e41ff813a133c04e822b074a2aac1b881ff0706051465c84ed16920c7c2c1833b0b4a32c41108c89136620845e343df826e14aa1c1c09d05bb08ac2208aab002203de07b84bc83ff004407b844109fe12f207bc117027a040a04ec09d03fe0e0c2ae80f7174e0c4418982d500ba0f7c2e540f781ee0e0c2ae8565176a31f207bc3830aba07fc04e80f70da21b3c51485c7095e0b743f840f783fe0d0404e83830aba328c2b280f70dee235403887fd176a166c0958b9a8c97294c136438383fe192c21a83830d8e0c4418982d7176e01721c1c8730c962aa40ff8c7f0706324407b837f0ff21ff45fb8cb690e713fc63f43838c9610d404e80f7070520c61d285228c9707fc04e80f715563294033883110e628a4368840d001a192c54f85cb05aa1b1a325c071196e16943254a298b8a172433e82e1097521ce10f89c300dd20c625a84b90cfa0b842e541ff813a07fc2ae8ca301ee20c40a28b4b001a00242cf859b002a21cc3608b9e90e7051400486e9173520c604e81ff0aba328c07b86f70b3e166c41888730d820d32439c44314520022418c13d00da110c25b434d8ffa20c43fd41ff90e603dc04e81ff15520d3407b809d03fe2aa427f8883886a322c25b487381ee02740ff84350707087c4e1806f074e0e9422f80b717dd0cee109821f0cc6319a0ffcaab194a072c0ff8cbb096a2d2c20681bb00b630620ffcaab10e6003425d838d0cfa016c60f41cb843e072c60c409d8d820cec2cf809c835306a45cf409d81ee0cec2b2809d03fe332457f8cb711aa220c46a8cc5096907fe03b82170426320c57b8067097601bc16b80fb070607fa648c009080a019e221806695ff332419f8c910a1e2bfc5a88cbd8dd62e7a648c33f199223546628cbd16a22e7c3758b9a813b1b0404e4ae7848e2b9a63ec59b18cd027619d859f013a319c2cd833a813b0cec07b8cc90aba324404e86cf096a31f457b4c918886331427f8c90813b13fc04e4ccd92ba24cc11882ca83ff07fc02e4cc980ea2bdc65248ab84620bbc16546a780ee0d1a04ec683096e12d404e8cc486771a9c21a88ab01ee1e640808cc5096a0b5c3638aa9067633241a7837f00dd332e31486cc999310d4663c4ff09690cee19d833d09fa31945cf86e116a1331657b836500e13306120826a993725a437089a68a3b14743314c8b993a326a642c6dd1915237649886ed124922ae3538799027a327421a8c9a8d4f1b043538c851556329407b88ab198223741a74cbf8012005246ec8ab197e33145558ca51972152c46e84431985237634488dc998b2aac46a84b50882330e3fe88b70ff1330607b8c850d4e169465fc8ab15563294655ccab09fa31940048b9f0dba2e6a655caab11aa12d4441c4410ffa220c3fc48ab955632941b88583067a32f445f8b51001a00245cf87f50f86176445587c7143a1bac5cd85a50b5600541848ca7832a2772353cc85155603dc10f833f04260cec64184bb05ae1b241d283710b06329c4ea85ab0d4d329e2d285a91955321607b8c85155632941a68aab197a21cc6534cbd8a1e12d465dc441088601c2439c00d001221cc1c64cb989fa003265bc4fd001a00246328883173d32163608c84996b32d435986af12b132d64b086b7135d321607b8c851969327604a8c9c996b2aac64184b509fe3092659c6ed12c52d265a4895f0d6e26b2641c441088601ba5e3c9a5135a2f1c4d94c679906319c4dc86df1361321610f8213074a198a564cac913750f9602c805b063503de64280f71552002c65983e5190a03dc554800b067e1e6416b86c7196a32be2d28c25991230944dd4c89991232ba65ac3e501ee1e6416b86c7190a2aa4005833f13a90f9664280f715520f940054c678dba319a554c145027a2aa2643c887190e26921f2c3e51967152465143e580e603dc21a800f0f32327464d40f7990a03dc1f285450aca32a4659800b01fe051425c8af703ae171c2cd864a9967092c10d8cad83a2058a654c33f0682002a1f2c013071a01641f283a717dd1a9e3538c89184b30944d94c898dbe3222643c9ad0ba226ca63dc22f00d12a7e33e86c705ae12ea353c91f137626bc4da894d159206543e38a1d13b90d2664386a681ef004c00780f70cfa15741c68aab00b22a7c25a40f7990a0e941d383490aca03dc57b8ca318f6002a651c21f042e171a07bcca301ee0514005877f042e058c34084bb022214b207bc4b901ee002c3bf821702c61a0425a4349990a0e9c009838d1556329402c8ca300b632a465685ab031229841a44cb1937632be4b986ed136932b636089d48d4f1a9c4dd4c7798ee260a655c6630b5932a60078103194f13fc25c4ca3994632960a2813d0971328e007800b0efe040c10b84bb0d02058a650c3450686002a64fc9610dbe256a64ec1130205326e1d3845e993314dc2bc4c9792fa10844c54c9588761f32649c95308422542648cc91097111e61d3839d08f132460818111074e0e942924c8f8a1e12e2353c6a70d5e26b2646c17914e5275645989d49917) (q (ReplayFast.packedGroup 6 0x2d5c25e472183de1b0a386caf902851b6e4888989127e065464c46338c660e0460c463385ce027431989e117c62bfc02846338b3e18ca363c68717f918ce55480508b87243c0ca893c8acb1b844b5455d8d1a1b5a19ac33512bd12ce31e86d8896300e401a847a85cf0b9c04e813f00a20b9c2d284cf1849116e48f89af12e625344b08ca7073b27ec58c42e780a2133c17343878c7e301a09dc4cb00a31b0409d8051013a15921bec97d1316251c38688fe82771694028c05106ca110425a805106ca1104008813b05ce12ec5d582850d91072e0e58956827701441b28441097603ec09d82e6869b09844dc82db93621b9c4b742619452318a09dc37d02750626493816f121d04ee61986c681cb2524196896e80a3014404e813f0d8230942d2805080cf1a14587405183120144033813b03fd019e3608a7c80a3062402880e5013a019c1a684b702760b6c13089d4869b1b04173c4ff13a9019e1a686c900ce235462c87fb0ffa073c36e82610ff1019e1a682e700ce2eac0378b4e85cf0d3425982e505ce09340ea85c300da27b465b434d84962cd20a3c24b028d098631b86330db50626360818913a908461ff840d0cc507464a2832d12d50626028809d0ab904ee02880e518b20c44363405181ca0b0c09d809d06e219f433c8681086a110c0c48211155616942d581d11512220c3f98037006a1f0c014879500e201b400a87bd051222fc130805083a31b040e8433b845e251c5e7890883a30cec2218211086a06242d28cc30c8a0e7455583a50d02039404e8c89138622dc0e882eb096231fa19dc189013a04fa108c59f03131b04072834d070e0cec21a838d00b604ec2d48189074e2aac1d2845b19120842382c70512390846340867d170a084222dc435088601bc0368caa870f02744f48c66869b0e9c0728387186e166c221834d0d02039404e883109fa14042588a090015051e0eb82ea8277039404e82430276051c1f5845b09a6294c390864a992325a42ec896a99170e2c3254b4f89fe32da09dc0e5013a051c1f5822b14a62bd4080813a828f0e9c072809d028e16945858565827e3092108c00b0aca2d3c1088662828f039458583a5028e2752644c0ff0a0212e22b2ccad00150f2631b83c8828f13fc291413b8aca0e1c529864b15ea03ec05f40e59832051c07240d982760362416c093010d039607285a5105a3092642c95b19071bb44a74c198b3e0392416c09d027e03920b0c241056e33043418161105921ce4878963124e178c12e413f8d0a04fa072c873099e03925fbc42108d6114258cc195163103960728be38b3607fa439c6c110e52f1e21d84fb09692e1627e852282872e144b0413b828604ec25c4b87970e260a439c0e50b3621ca5dbc501097204cc2944b99926e2dae152897291eb090415a826690e721cc63346f78dee26344bf848712011bde37b8975091223d22aec4ff0aba12d251aca3510752b264a9893f12ca0c841ad455d95ee157428786d88a4b25b41908946834f069c49e42df846e2522049c0930069069e190896281cb051c16f80e50cfa10d4221822b071a0e94555805900b60e9c2e285cb183e149428081a68a4b040c0e9840d09710396072852518cd220e2e282190b95149617084ff096a12dc1d383a5155614940998882916f00245cf800b116e319216fc0e505be10d4221822b071a0e945558059074e069c53ec4ff18cd0b7e07282df18cd28ee36f896c85bf0b8451d83a705bd28ee1158aab198d15762038af685bf0b7c3cc845f0a223272072c0e5176e15744f54337929e0cb449c41cd8a9207342e543358642252a162cb0117c5069e25c810302661492072c0e5028f157436040e58676160c5e383a7074a16a411084fb05c213b465a8371159214b40a380e510c6229446f895d134626ac48d89b7131a32142ec86290f8e1fa451d8a1d0fbe0e4c1ca86cd177a16f419a82c50dea10b45f540e584421b744af89a510ce22a447189ad123a263c48186290566122434a88051012200c4058a8313f228ec42b846f14fa155c51b86cd07260e540d3833716d62e640724ac993722644564891f13e6202448282b309121a525e3c2e118fd2ede19d89d493d319e409f470582de24d22aec4d504550cee1d383a506750d9e0048102867713fc170852285bf12d4441807515ed072e19089688377188c31489a8813b06ec2ae81cb08820cec1b383650e0a02741f585a505be23dc4f48c24938713f420742df88822edc34282de8abb1c144e1855d0aca2ed24e1c09d05c30fac265838c83970d9c1b284410b96328c4e182e1097a05140e54705813a06ec5d3870503fd2ede19f850f00190b7e25e82df0d051c1638281bb013a2e9e4f485fe8e0b06ec382836506c60e944ea833f06820034287863d081d1c1604e84cb0e090cee0a2833a953f263c49a894b0ae2240a325c2430c951c1604e822b0b362a7c3824b5d8282218254fc09d0456166c2d185650376160c54f83eb097e0dc4267833d174e04ac4c0898f136e12145ae84ae974f0cf45a5c2c114e52bfe2ff831110992a7e2868a9e9553166c38248cb8d1a232a54fc3a7073a3252514c6e50dc625b247bc4d100b92086090812304d91fc615a8cc085bb254c06488f0837706ec2b2855d013a166c16e4705899e319a37bc48b090a23da16ec4cf05b9) (ReplayFast.packedGroup 6 0x200c064878b084e27e43b3885717ba17ac11c819304f604bc2ac4023844221a45a9893d128620fc45e888112121084242802317a921a64348bd593821bdc34a4869846e20144348bd50f1531de5a4895f131e26b462d894b123a14dc14e88690d292dd65ba86eb18ed31f62d481fe98ef1a3451486d713d20d145a84c7193521ba44d64a5198fa200c34a829f120509f65a489ab070604cc2d4891b00420b6c4c68537136e25742c1897f0842166c4d1827d0c3a18f46388949046e297213ec5d90a6e237c4318c770db2252418f8237032a06dc39387690faa27cc13e8193150a286406880cf02d21562524c6b7046219d439387590fca22ac52880e71491038605980e0980b033c0558c04998f1ddc1654b7b96f62632662c963124a2b7c4794cb992da251c58c8918996f25ac4a28b19122d32b626783dd18da32bc33c84430e7e1b5c1428cad174932be267834a995b101c25c46a780ea1a9a08ac11500b90d9e26783a907ba19043218367097217062e086c087bb133c415834a87b70f6c1ee4cab8a6224b264ecb51064222fa47ac17d11e902a60c780a9096931fe29b8ac483c7102c0f14aad897a0f8425b4a518a6e2ab245bc3cf104504ce2658a5118fe0ea409988b696cb1a3436b821f16c9325664b8c5d128d31f64af8981131e252c21082370e5122de21a84cb116d147e02c83ef0a3d31de3468c630da931c63468a290dae0d143fc4a298d1a0d0c36b4a098682220c03649cd896e14a41b3c13302220d9a1e0c3c100b9170e4a885c316b224f21adc35b12220a7449f47218d5a28220b3c3cf02ce28a44e645f58c6e17cc39086d282cf17d40b34c6796322522631c68d068a0d0c4f487f8958b1adc5624c5d846e1e2a434c8030ece20244fc8805053a065411b886898b72604242898e8abb002c00687c28a1b0cf42ae42db8a1a0b6a62ac5dd102d09ce2be82730e5130de3468c5a8ca7133c3294a05940a1a3461942db88761a2c16d83a113d21b5c31f8b5c986701d403b863d17730d1c36c46538ca619e41a546538da6194c3604b758d1a27a45ba4bb186861b525bac68d0da61b5c31f8b65868a2e7a48ac91512d22c644a14af3867e211403748f78d1a2ec245bc4b7193a118a390c7210bfe1b02390c0570c6e19dc39083508f8318dc27f841d0da6198c33b88768f33015c45b42db8a1a1ea2130c5f50bee13444188111096d008601082db04c226e2070c0ab01c10b6e01082da8f2703ec25b465b8a62196a26dc33909b60b4c362465b943203842a945e997521e62264c10100e1131e3598b648527012c3e084c883371104221819a80f30a4c3e940218b52008447b89b90cb6275448f89a70b062cd449b82a9098e1a54402807912e5131e267848318ee2ee438c844995e61b0203ccb35126e1d744148c3312c1008e29888051012200c4058a83102a1e2c4fc885716ea17a4614823f00f20ddc35f82fd004501e6298878b047a08fc54185e9098e2ae43c9844913b622bc03c444986ee11243c5823f047a276a603c24b05d1008647b80211346275432d84ed12de133c59a893318662574359832713d6304c31486cd104e1d7c41485a91235196e60389d5099e1b0432d8bab0ca930ce26789e6980f1cfc4ea4b5f842e0b92562c2310e5129261da84b893b307ec516451f896a2b1425c41c983920b8a237c76904e90086010846f09aa1c644f586c10caa2bcc08a8799149111be01086dd11ee269429884cb11c622a443385830b522bd420e8497123a13b427d852d131e240c15984890d2a20144018a8308de2b841c7851f1881008661984fb13aa2cd42768c0711ee1b942c1896912c622244628847124a25942988485084227ac60986af0c5216a44618b5f121a0e4c34a88051506290c3ae878b17d22b1c03589d9004130ce4ea8b35180e23dc372896912c627ac6098925108e231444485830b5210745af890d0a46120c248869512ca23cc40280b11506290c3ae8ac70041112e541875d08961e2a60cc00f017d301e26789d497fb10d422e4be38a8e0f444114bab823614a25cdc3f70d8921162a4824b1089276611a89d891070934441430980120c221eec3dd0aa52e160e7805c969f00c4017857c95c3160c1b88ae100a12c6e0f68b1a8bd30de42f48552966b133c6234aff826604440a74af9883a12442914af58996278a093c12713512aae02d8c5c87cb31541f288f495530abc15888ea91ef31f447b89b918e220b44da4a7d8172292247bcc7d105a0b6e13082da86d701d4280836a905b180c47b426b848215b413586770a86151441643a189020e8423e4a29822e12f245bc435017622da504c2f904620b224f6c90b053a24e22b1c56300a1039607289b893d3143c50248f7899e1b02379c24d0de523a652982e4916f134c23143a7848604041d388d49107040446a8bfb031d20c60c783a98a520ea429347f980122e6a319c24911d1063e26688f682cf0f3c31c85c482b7059c119818f02b50f2e1e5800c874f12f41f08a5305cf2bd4174821703b504ee36e8934813b110400680ff0979014602884cf013a04ec09f8caf027704ec319805107d60e342208011074e0e9455582e7097a13443fc809d00a20fac09d8633071a110417389d5155612f407f81ff0966003431f86d88ff3040c099852a860725bc18189328fe7))) (q (q (ReplayFast.packedGroup 6 0xa14426857906fa188c3664a4992c6260c51fc6e712f928b626786c504a21b040fe831913db046c1fac49d07e9214619784ff06be2144451c991112f2594439c6e1131d21a600c86a490a33094210823110a225c44dd890305de1acc5338aae90a3108411882f90d5a1ca43ad884d0dc223cc24e80b104aa0a2c5bf484d92e62abc48248438b4a107454e483192d22abc47d479f8dc2260225dc70b0ae10a16344879e813f12ec04f8284901f302c48247c18012003400588068f3f16ac55343a385de08c4557882911d505a62cc83a3171e05a22afc7e50e4d0cbe13f87c1099e157c298853713460cbc4d5455f8f82133c13f896f131a25fc2af89a3105a1b044d885f90dce32b44dc455f92ba0bbc11884210abe26c43cf86e7135626e41ee86430c821fe44808aaf0eb61d9c06189490d1a2c1a3cfc9b1099e25742d785d1195a292419389b88abf0bbc11884210abe1ca43ad879e8f8309fc01187c10a6214dc4d189ab13aa07fc2f886370f9b107432e47c184fe25744c6897f046226dc35684210e521d6c3e0896e8f8b1a3463186d68f8325fc11882ef0f3f2abc4804799864a22aa3c8c0b308a51a5e345869682271acc089428790c20a1a01bc43b006d1cc62cd8c0e8e271634653470d8d162f02380ca950e9e311a36dc27701a2033c63c46b78d6a2d9a34bc49117390a1e42482868d071a345bb465389322142173c24305cd12be24284ae80d31084034461b80b62f5a06bc68b01ad18361218bf4832714dc0c945ff80163082046c22f011914ee3218af282b714ec0ad45a18d0e29522bcc2c30e190f7627f83dc8aeb13545fe43d98a0a31ca075c07701d50ef61ec83bc8ac7090c60642bf86ca0afa026c1fd0099157e35b86b3135617d44dc44418c5a066464c434b8bda196a13fc0230882133c1a5867904fd116e22d858d123d15764c88961120a25cc5c3894d046e0d8406143a3909a180c36085ff03f207d41d18b088ab70954562875a82d305a4301803a8883008c51f84408a3f27ec46c44d3893a149a1d1c3a30ccd123e0b28aee88b3066c14b88ec8883008c2208c250887127407186a48883008c1d4c68504fd0e56011869a818708dc14b80c285231a1461240e3883a14ac291811d031e053c03a807301c609be33386650bee1932135c57508e5066e146829111e5059e11b83611631044e11b878b0ed21c0201bc2410886110438980370e6102fe04a8113017d04ce48c895b134224c44b68a5f1971036649685d1125d024e426816907ed008e0118093099e1cfc36081fd0632046c1d4409797b21142049c023099e1cfc36083f707c60fa45db851e810f07ec1378267012e02fa011c0230b3e04cc01184590d0a066c04380d9058a059c01185ab0126257c4d2891d129624d4147819512e2297c4514093824a008c2d5809281b311640118685010e059c1ca86d30b5603644af89a5123a24d44b88b6504ba190464340d9824a024e06c848f1906178c29886ad04d6108437688dd121a08c4049448f8a62256c64b8919126225b435682311745066e21d819a84d724a41188b8881b325f443989508127298c1cb409187de186a043c0870122158c0494087810e16ac0114087810e0244011816701b20e542ae8685086a160c44b84d906e201441c2837f0b9e186c0fe81fb15ce203c3e187bd0f8a1edc3ff85310aa60a6c0648237032a1e443e340d98122008c0b3855d02ce10d4011809300a20e141bf861b03fa07ec5738cc3048a225c34b8a2c8127136401140878122008c34482b70482024c2b185a10f3209ac55584d300ba123c53e831b04ce05ec0438035078a0362135c55f0ab609aa049c0230122059c049855d8c22014426cc43509960e8624c845c812710d42d58092873b002c65f40918046167c0488459072b10ec0118687033712541d0816197161f32048c0230b0602444af89a50a62116434286d30c3a16ac24e891d14c225c44a580f7873a2b62048c16701221844028816100461a1409f86d318da2e945058401080e0e5415d86a70482066c34180f709690e5624e8c4082c3008c2d58167193e02441108b49072a0584658439594de008a048c167012204964d086ed12d1024601185ab02ce008c2c1849d08b21a1409f8a610da618743218347024a04dc41881dd190a14c435683950bc632cc3768847118a22244b28091127511660b38c2482c31b7c0b043959232251c64a8be686cf00242ae41619232251c64a896d0ed22c62049c6890125057639e873a806f057401b4093856e225c12081610d06021c2a3809286bf26044b186e113050d6e370896882cf1694011c02100460d9c0b3432f8bf21b020b3c16703fd024611b853108421c9c33a8beb13f20de41bb85770af218941ca819913fe02444e342618cee1b4a0b3c021004618dc41586d30cee059c36c8261083a1f04651818f13990b6e242879f07e509f63758962825f10d426a834a8047008c010812f195905a630684d90d8104be0108653004704cc010827d03fe2dd463e82db0b06127c2cd8c77169208840118959131221a44a240238442008c4a98911109e23344488975127e261c11b8bd5100a20244018a830f16109c4fc8767115e11641af86db06b605a437a862b065d008e1108023108623044858951192627b449c8195090a1a5447888051012) (ReplayFast.packedGroup 6 0x294251bc4ff067e1b5c36c880f0c7e07fa45bca65043e1ea2407c67909fe32ba028c67700a11c1e29989688a231a342888b0687ab18fc48a43c590421c1a081c00915562f2c004810307a904fe21d8141027a04fc3994035801200d204fca430eba027c22841d9879e19dc33c88b70b9a0f1400781d88c4f189c40741af832a06ba1e0c0fb078107b60f681da901f066451b419f806200b40cf88908a33317c004800d001630741b388bb084214643fa45978b2e26c440789a08b2f165c5ed891a85e30bc44ef4a319176293c18449158d1a2ec2472c94f158a2492451c943124213f448445198a662b121b4c6c50a321b02097c12f09fe2bd209fc369097904be09f84ff025e07fa441c91512ad203e2ca8918880701345e443c580ea0f3c5e541778b4605da1b4c40306d22aaa081c059078a01b408141c9867e072213fc943039609fa392c04107590d7e1af87f88c6718cc34688be8c3325242bac0c3120114665938bd2841b0834362450f9356268c2ec89b689fb20a45208bce89b7090c325830b03da0ba2221c2a111d50e5664e8c1c827f1a14221839509b613f409f850f09fe1b4a287c64101c50e56342849909fe0e52280c04d03f61c9227ec44309fe2a3a221c4430a1e1a1421a86d3080e132c25a4443886a132c26c84ff15ee12d2083c1070ae90f7e2cf8a3087a3253c4ad86ed12bd081e4a98951192624e410388f0869f2c744b1431d91460baa15bc5190d3509fe4c389430ae223ea0dac991126e25342b889048353260c4078990830b073c2fb85c6806b0034005803482d324b41178942813b027427f827f027e0d0434283d1093a1a6c2d280e3082a148c29584d1029d038e1a0833f19520adc00680090351027601b84fb04fe0f4453d8c24806f1a4c04e8169006d027624e8b530b4a1074352869b0d12061404e806909fa038a0c2c34f0a020f7a04ec09d093a2d4c2d2869b0d1219ec33b86a513fa10740c2844309fa1404565837d0b4a06d444186650cce086430c831d05c506162d2844309fa14040c286070c26063c07d83f502360b9204ec49d16a6169434d8689083a02742218501069f2174472834e813b12745a985a50d361a2435289fd083a027422184fd15960df42d281b5110618ec3324b678a6e16f25b2c2bb0d492d7e49d86e7128d0f2e20a83990796270a5a9cc251677127426786c5062630d4596c41917dd2c764b2893b11e62bce2108206813b140404e4ae78d121a8239ac67b0cee075439a483d907a0baa23ac67908ea12da571c019126d2396109866491af1b8449d488396a22e7c62f87c118ca22fc43688e51175216e3ad8aee8c2f08bc58e456b831e31620a3c56b03f6159a04ec09d01fe220c0a3806c813b01cc03a809c87a3133c39f83d1062630d41f48a070a5232240a7457b90b6227446b857a89030fbc30b4035807200d4240421596be0ba2044c6670cba08540444a699972256a511c74302e91dfe511877f14d11a8615c86a095ab0ae45964aab897a2f7c25b40d981b224c23e9c28d0fa52a9e4a189450ba2251a18ec1fd0639136e26d83d083731e8439c8451047608e40dc46f39636061c0fc86f294c718145714a4580b2015c30b4a0980ae060c22240518ada01442b446339092003443088bf0c662912451cbfb03b52146288884386821b5a2aec22f065a0a3436d453b806200b401785ea87a32e9c360435f86820d7a070c0e1049a04043b1435f81fe051c0398511013a282215bc33f06822d4204ec3d10139038632181d50a76151c1e885cc813f03841294093893a167c3524037806e248c4a7827f09fe25840498b3514c5024e4288960806f2a9c01b809304fe13fc612827f09fa1664034c49d083a1a9450b8aca806f2a9c13f84ff09da0d7c0348b35099e27941108cb50aba06ec01b8843149100de26786c507ee281c4f2827f0a021a2415b8037013d210e21085790d9a209464a85790d9a209c39c82370dce24ea2aeccb5044229bc2ae406984fe13fc451827f09fe057403485311085057635686b3137501a613f84ff184a0d7c13f84ff09da01a42d28b3a80d315740ae8971129608dc034890282bb1084370893b11e6121c0ae435f84fe13fc4b1898306be2cd451f435f84fe13fc1af4aa7924a09fc27f893717ca24d426786c10e7e2c840fe805d02360fd454ec6e7126129f62a08bae88db11b42be484399362692385c8fb12860cbe56a870b0185057611b815d15a90a16342834318d505a619781690509159624e859f10d105a627f8565099e1b040b485310a6e210c54e853114f905a60b489eb04412a762fc89a9152b1b9c4b54a7d92d21b9c4d04843934e17e44d7456589fe13f42808c250a6e14c4297825114fa0d6c0c285f10aca26b20c2c49d0b4a1a9420e88430cce15a400581f3036606121adc53106b6269253ecc65134e26bc2f88842850b0cbc27f828512c209444a78a2d099e1b0436281fd0632046c4b083f514c71b9c4ad4a2d929e2146370895e850b0cbc27f84ed10a2133c36086c505da28b41424a4992ca1b9c4c542859492173c24e8a63050a2e1c2108c970dce2592531c5cf0d6632d44b985f9134e097448f8a558b5621a6434869a850b127452482310e521e2c3e3875b104a0a14118825106fa167c4188397074624321bec69b0d4a1a2415e42858462)) (q (ReplayFast.packedGroup 6 0x6b21ecc3d9173e1bb45a843d987b2194c25743d980160034004880707b2317c243886c835b16940d643d9895e1a1c00684830012002c34d84b107b2169400a84ff8dce2d4226dcabf09be07f436044d189be117a257c7f90906002c006800910da122462f84b1095e0f62266c6eb002e1ff2264c4df172512f655185c4895f1b945a844ad8d1a1a8224dc041076511d64a786ef0dd6256c380895e88df0d3c5c08a2a87bb209c36643cf8cf623a21d8cacb00ea102408ec5230a56024e08e814e80d31a1c24e859f083a01a40498077142e07dc20583b087970ee431585ba86cb013409185470ada0fac1b2805d03de172a1e4c8d10046239a1e0c49917a10bc617982f0874f2e1c01181f283a307441968706866f24ec55b894a83e70e9c0f989748287050c2bc8336877b2aec4dd43a783e62caa1cec9710986258a1c1c5050a450dae26f820c86bf1abc3588994860317944fa42db8d8a18043a742d78d861b04188874e852f276c1808ab8852b14fc3c54021804600820f9c423084226120ecc6c107d214b20c7c401081a14aa09fc59f093621fa097c4231339040636186c101ff138c1fb40e1857624dc00c869a815315042fd856d030605ec60f83e100b900964b2848512c5008e097809d09fe009407f813f004a13fc08086770cf2203c070802303fe18dc0f986d9015229443fc4101827e13fc01286d30dae190c31b87f9020207fa0bcc2971201038609f802501c20d7a09fc02509fe04fc07fc0770c8203fc0ec86d2827f009427f813f03fe18dc369882b0cee05e401181f3031e0f2425b8111050f107429441798c6e13fc0bc41f38bee21dc32f4179830a15aa09fc4ff0bea203c52086d70202030c3778b508203133c1ee85c1194903fe1e7864109fe284c65d856b097a2f8c26440c3801a0e72028c861109228c2012c4ff004a014406189b10c7a1f1436c86a709fe014401280c3136218f436c831f025e25fc4f48afb0842203c4db87c5129219e420b807513561864080896f03e603fc48d8195052a0f2c095822f126604fc0bc86f30ff504fe02d8b4a825706dc23740ff804a030c4d8805113d218f420b8679020208a42d4866481870094028864f070613fc16b8cac80a3009430c84ff0ff2014409f8a6480a300944b780250c321fe407f895d0a22252411b836b025e25fc4c68421135626dc0db80358ed215d2012c02509fe00d406180510d1a27a40954051986604aa01ac61909fe014421d868b14ca04fc01a4051818601440f1c6eb12d501460f18965004a18640f180c30d7607fc09784ff00a2008c14386790cee253c4b1893b0842121411b81b7100a314c27f8ab50d2a25a42c7890d083a2734268818f02fe1112143c6bb16921b5c4b18421063e253c49d8537046e1e2c3b48c5313e223ca028c51116a1009630c84ff01fe1434012843b0d1629943d480351416101c3f98732804b00940f1896a804b009430c80c3025e078c16d86a909fe1434095896312ca105c4f4863d0a6e121433c80510202016c0f98969156a0a2c64689be820313fc143405193d219e40978963090a108431e841709fe143449d80ff00a21e74394822f124a0f2c03883a703e60ef2028c63d13d2105c27f850d00a2040446a89bf031e2ad40f98968877b25a46298ab4820327a433c812f12c613fc02888d502020e9c25f84cd13ee136a028c63d01fe0f2c40040258c32030c09781e305b60fc435484ff0a1a03fc4028809100627e43b383c1082e27a431e86790db20c7c4b18965127614dc210878b045e24941e5802512d207cc02883a700e1009649d812f12c6211c44488c50586127c629802480a319e427f817b03e601440c787930c25009621086a90a6e1e2c3f08a830b0e17646148a1908820ddc01287530f2e01ec1de80d10b7e09ec0f08156878304ac06142db81fe2d420f1c6eb0185040e2ef85e10df903ee006800900161fd2061c61909fe030c21d868b14ca1ea409f80351416101c0f18733097a0cf45ab40c38206186427f80fb018601d40ff89e90c7a1a345dc40c3820603ec4af8b490c3204bc4d685371302263c2108b9f0a22252c11b878b0ed225c4061890281f7040c4d68619025e14dc62d898f1152219c471898109fe03fc5cf83f103fe105c4f4863d0d1a1b644a5831f12e20a6407d84bf099a063c0f989a50b0e2ad41e082db10060e3c1c980a30ece270c60d84ad045e136c49a41f38c0e01440f98662878310842c38ab5095e2024401837713f2215c2be89ff08e503ee4f484ff0cf2105c07f84b70a5203ec0a74287831e12d41e084b681ff13fc1a080ff10a211d433c8aac8207186427f83dd099e203c36b836b1416040c3998bc7080e2182081c36b101e186427f812f0e7e32b45a3882d166a1f0462f800d00160d9c28c88bb090a040c2c388030d020a1c34a473f899e0f7416b89e70c910b5e27f880f0dae133c1ee8407191e0b5c39f436b89fe203c36b84cf027a3294503836a8c3313fc09788b7145228dc4bf89ab131a25242108a41136e293c4d8863f0db225bc19f895d046e06dc3b48618949f290432781fe948313fc1ee880f043e1b5a51bc4ff146e008c53d812b09fe28dc0118a41149e29ee31f86d914a3084c5944a4f89fe32b44d94a41946e13fc51488b7025e193c6568c711692252c62d85370b16) (ReplayFast.packedGroup 6 0xb6c58081a305da06d43b28019013a253c4b3853108461ae433a41b5955e185c49d401983460bb416d8b01155e1d6c3b38251093a00644f585f30b4a10743a7837d0452199a00cc49d05460b6c0da85ab0d361a942988018836b2c0412882bd0d3e1a143438143159206d44f88b5e83c30d1400441a38d8a139442c4159874e1ca43ad815912ca068c486415984a20bbc1298159074606220d1c25112d2258c0b7842101f7299c662401981f60a2c16d86770d121a1434381430ca602740f981a304a200645808b5b03c2138c272874f10b20ce40f785cb0b8e101c1e9861d06b21ca439c878b0eb6209c3b48a350d9a29245af84f109f223442ae896683c30b6c07d8653013a068c00c8b5b0d122c04128868703e61a140a186990d8a1b040fe83190236149c27687390f16209c3b486cd14922d7c5c085710dce23fa0d1c68503c227940d141e18d0a13943a78859062a068e571816d953a249207dc41d01f627ac26785f309c61394361874f03ea07bc0aa86390c7616941374159906225e20aac5c9077e198c1b6841707a503ee4f5874f0be61b0c0f784cf0c6e1a145a380bc81871dac39c8531110502f636085c70b92138c2a383d2810b261c4b4870b12ad020e35386d5081a1b5a02bc45b136900ce18786c500ae00cc26a809c80af0c3c36186c507de0034121800f00a2216402e860d012a186a028c05702420562019c30f0d861b141f7800d0486068c0f887b100ba0f14090815f02b10036121830f0d861b14519808b0c1e045c410817b05cd002e28288b6801300543fc8b5100021b946324007853a06545a2400180020c2400a87f90b1e0f640048695000e2012004c001061200543fc82af16a1001e00384af173d001e3ae8a83001a002c00480330f8600543fc8001061202f445d82a9000e05bc2b540398d6a1fda019c001061200543fc858f16a2008c0418001061200543fc83d9001a002c00482af0dd61bbc3fe80c3099a180c4fe80bd097e1d3c26f86c30f6e22ec40381f90d72001c34a8423100a00a65218b830f1500065a880150ff232f400a87f9001600340048b510f4e002c00680090002201c26f800d001600240008807187a1c62000c2d918ca008c0418b51002a1fe41ec800d001600242118001097e1bbc05e80c311760a9400384cd0f8600a431987b70d7214c4507402985b23194006800b0012008c041800109861ff405e88bb000e2d4400a87f9054a1bbc26284c1097e108c1ec87950f0600a401986c905da14c42c38b6f100a2a0c3ae878b04aa079c35a80ab069500ce2a682d918ca002c00680090046020c00084c30ffa2d4400a87f90dde030c2238039006618241c685a9083a0eb2000cb51001a002400582d918ca00043ff81a50d1a014400a87f90dd605b43fe4001810a0b6463280230106108c5a883d900160034004827100021edc1a38a65065e317a000c2d918ca003400580090002001c45d80bd96a200543fc800d0016002405e400196a200543fc800d0016002400088bb017b1bac37787fd0e02030a000cb51002a1fe416c8c650046020c005800d0012000435586b501f61ff2000c0150ff22d4465e82d918ca2d4400a87f9010a008c04180bd07b2003400580090f0600a400080fb81f61e9c31b80230be6055436a8aa30d860b5426b41558cee12f2000c4230a6e1ce433a873b012e1e2c3dc877114962014250886517222dbc1db835d032e0002042c0150ff22d44006800b001212bc3fe86ef018627f4276800b001a002425787fd16a200543fc86ef01860b646328701117605b41388007054a008c0418423017a0f643ca878300521edc1a386b905de299436c836704aa317c31b825316f202ac27784f301f6021429b8777158a0b243ce815503c207041b9416d85b23194006800b0012001c5a880230106108c31987b70d720bbc1b384b0817b0b6463280bd18be0c7c53240bd863e0b646328023034a00340058009095e1ff405e816d072a1a34028416d917600340058009063a104c0b68105022e2c2a05ec00b001a002425787fd017a1edc00a87f916a21bbc4fe80c286cf00543fc875b0e5214bc29886ef06ce1cc406140bd85b23194006800b0012001c5a880150ff20a9425787fd0046020c214831f10c2212464e86b905de1a3414480bd10da201c3d28aaf0dde12fc3ad86c1018627ac3948603044112be5a880150dd61fe218ec00d0016002445d8563063a041402b830d166d0b665a880150dca1fe200ac00d00160024257801505b213fc63242d985b20ea216dc2db05ad15ae1cb8aeb04a5146627688c285b3008c041800d0012002c2b582710c661edc35c8b510a3222ec16c8c5f08521b2c2d58565061214443e1456b8016003400484af002a2d4437687fd0a3222ec00382d918be008c0418429117e15e416b82db01f61ad432b856a85b70b4c16d457996a222fc005800d00120b6462f8023010610a41ec87b7068e2784276832f865e21b22bac73d08e115ae2d587bc8a331a14011800b00120034257801510c209443bf8b510dda1ff408085ff167e192436a834710de158c0d186c48a2308c462242d98926002c00680090072218423d850516a20034004800b18ca12bc16c44b1955e21b2257c00b001a002401c8033035b12740d643d987b2030c004800b001a120c25780390066))))) (q (q (q (ReplayFast.packedGroup 6 0x57633583e6817b257c0ae802310f5006605e839f12c20ce460b8923088e257436084e309be135c4a88957003223c2223c39f12c20554354439f8b0a253a1a8c58512c10ce634684fe817b253c300874f0be6256c19c86e70dde25844ae83a9034602f4368811b09a502f6011887b12be05544ad8c171246253c05e85f912ae0d4427f86ef12ba23c4329801912a10d464ad894f0d0a1bbc4ae40bd8346008c360800d09ca07bc05e83510cee31a20aac0230be618dc4f584e50e9e138c0aa81a2836b047c19c41098866125412285a10a0a1b1c23c839f08c20424295402788ea009c4a88abf09b630b418c402788ea14841628939124623c4158848b088e19dc3458953083a1cc4013895706aa2ad451281b4888f23c4058848b088e148449c8515063e1544276850512a612ec10345518046255421186d30c6e0f9c4ac85370aa21cec4ab8a4b0c06114c25f86c08a431a3429045e78bce0bfc0b88bf113a519ae0118cb484af08d40558256889719ac3378673089513fe12788f709fd189e3428a6c8b0b28b460886e70366256a221c75f155d056622181588137008c04d43338d5e0cca21cc22f1809001e2c78006879714dc1e541d184e2074221bc4df13c504162c28626806f008c01b40b9886e0412036c0b900d903e607c806c81fb03f40364099813201b2082c43900d9025604a806c80230044082400f801e0412156c2ad15011bce1ce89668d53253c377895a8d43024c369469d8dde25f234cc97d0dde258a334c5f90be20934640465589e603445ee463b93021aac4bb4111823604441ca457583e6266c4a58981153e240c4c7876f0192121c27885748c73259c2118962802b1a1417388430029093e47b8345049d18ce24e859f163d1866376898a8c2b222c479890d053624ea307c68507520d0419f824e849b167c12646098236046413643a98d0a278436a864308f509361d485f90be230920aec15d1126257a125c24b049917a62ca8c028b1b08bc298828f0b122dc2188c42312f90b4e274831105a61ec436044e98d8a13a442c44d9845e05bc394885a86bf13642d3809d09321a9404e82bb06be0f0226cc313004630920cdc19b11de2484151893a86bf136426585e88627027459d8b24835706ac0118349167632d20d5c1ab04372c4c30489ac8357086c34283130d6a06ac4b5431383660f9c10d809b0c1e26544a0861f0c2906ae1f3821b0366026c019835f0d6a24bc4a2831303550a3619f847a83570f9c019892f051a06cc307821b0cda245c2c68195044618644cf816f0cd206ac30e87490daa1d9c18f89ee8c330b541f3461587ce00cc30786b51256259c30c8615122518661f380330d6a24ac1af83138b560f6204dc249067a143436a840d18da1924341821916c60bac189809b0209185633482d51325086e1af89af0d6a26720d0c21b0341063e51d89708127063c200809288871854479844311d9185630a82a70546243230ac925055a241a307c9970d6a26a2306c5130c7a1ea2304c6b5133517fe3208643001111664be890f12f6195c49e419b88b2066c49245fb877230c22fac91309e2247a2f2c321095d17062498a608af3264c2118978836716940d94571927e10a44a0415583de07d40aa456b926e269c4b08973123e2d842884563930e254c49489650a2224422aec97912a2243c493851112c5112638c84df0892134229cc07500e61932290cb4707ab14541ea81e083cf242c11889068367079c32a81b313da1b12050c0a100d9145663584ff88f61b5a0d9c1e70c1617cc0d9870e828b1b540a286d282b324b44ab823102b113e6494891104ba2592266c961046224da1f3cc4f12b21ae44ca412f825e260a199c3331995079e36084e30d821b0c091805d03ea2cc2061c2c5018506ce2cc8603099a079c33b869d0d821b0c09181f500ba0fac1f38b09036602220f3c6030b32079a266c6030b32199c26686770d36148436044cd8c0616643338aa500750a5e2cd8a6284b72aa44864005800a20e414b825a875b0b4426684a6862b0c5c1d642478d0e167c517424589262c7a054c245048e01b2045c4d5062a0c5c045800d8e9e1b02001c00d0bf227945198003024602a226ac6c30d8a183c3a7447b8a121352140c68914ca124c28283450d3e1b4c1408a0b08f5135e2a085f914661b04091805d03f22ed226ac50b001113363a0877a849b093403644bd892e12441d3447d8d0e125421e847c86eb1bd41ba89de8963090c17444af846e0d845ac443f8b8e101c2e543e38b8e17341f183d2887b10fc21e806c87bf16ac1ef83d9126d0f7e2d582bb16710f6624e8868878b1a2456a43ad964e1b0a1d1c341067e002205bc0b700d90e560eb8c06870714e45b6436d8cf22d1a0bbc439086e01b433e838902ed0d9e05d835d89c2117a1acc74f0a46279436083e90c290d2e115851b0755061e0fd8186810f286c261871c80e3051457e406f964e021c30a406d80da01c40378008865f25fc2618998810b021447d8487130d054e4a98237127d03561c18a570a0a138406a8152821304d4084431d8a0a1b62184c0090a060472049c0930a45001e46c89fb000d0b9e28a851300110b66016802f15a22202127c0090a12093a16ac2d70116139418986c4853b04fc1ef426f8a8217e40f3c6c10ace0fac01d4019888e) (q (ReplayFast.packedGroup 6 0x1941288685093a1a7c1458b1f0b06106c03680e308f6190c0d5863f010a008c0c480ff0462134c049836909be05bc12882210e5205342ae875b15be23f20c4c25101d31a1424e869f083612b415e406583ce1f8c3dc808504a2127458f8583083601b4071847b0c8608840d5863f040213b40a0861d004624344888837116a21e44898917123210a43768a9b1422174448e83b907760edc10f82c3095a194c484822f0e4e1cec105822f085209440b58171038a06243ab87170df6019405980e9019e1c5210fc0ff06d212fc53c41e7810a0944342849d0d3e0a2c58f8583083601b4071847b0c8608840d5863f0282008c122816f1222244c214821f0e7212b40f342458ebe1f2c2aa85cf190e0b5c3618bcd01fd087e3e58739067608bc4a2415995b215c2071c06d13c2087c24e86850d3e29b420d80e306b2056415b82bc82b312743428ba518da1a82071c49d0d0a29b44f0824501c60d040ac42458d0a127434f828b163e160c20d8a6d00da27840a0861d010a008c07f8245056e12ac07bc9711296247429880f6848b03fc0d58ba5042e29843534217851a024e049823109ad068610f8b5c82831274282814100ea056620a811c82831414122814108fa27846548ca10d2d0506122849d00da05640a0800b00110506636814107510566282863f0c7a1964004852b01bb04dc53240a9804607cc329898f0852266a036c9cf0d0a0a1424e815914c22c7c2c1869f057629b427c8085051612ac4e8847b040213b450b80ff004601b44a088bd107e251c484893b11de24fc4a585710a6212ec11181010ca6305c2e7893d128a121c30f88c3071e02a411f823d0ab205241f580c702621eca054c73917d61fbc1b88b2f0ca101b60ac80850d0a0a1407f8237063e12745308b1f0d3e0a2c53684f9004614c40368c15132e23fc27f898a80db14c4342828501fe08dc24e8a61163e160c34f82bb14da13e414584ab13a211ec10b81a10d4e0c7c2768a170046116428a819513de1db43b7876b0e9a27e439e8787150a0e3c60b8971131e240c4cd8223055a2b7457980c9085205944c0847101ba0d5c17681630756223c15f80a90b9a09b42a4806c82c7146c1d2846508ba097c33e816301711456342849d0d3e0aec1458023122623ac48884bb09fd116607f8237004606ac22c891311d6244427fc429162911660d580ff046e008c4f7876d0ede27e439e8713132a262447e89ad08522bcc329845889f31a1414286968957008c43d80ff09f20c7c29283a90dda24344b3893b12ca25ac21484aa89f321ec27c890d12ce24ec4b28195085214c425744f990f618643768997128e2464214853109290566342849d0d3e106c0ac82bc8127321c110809309af237449a409389ae10a4049891289af134c39487c70aaa0e5c38286ed1219134e4b6851112310a364c4898f0bb213e2142c6d5051a1b4a0acc685024b31a40a289150011024e4cd899718962652042c4d3010a0d0c23d89d109a602141a18345001211ec24e8092810b134c24e89e114ca11ec1428ae709a60adc11084ad0046264c25d80850d9604940ac8653134912b6342833d0a1a1b54532850b08f6142410c84ac89a70214342849d0d3e106c15e44bb83561ae43078018810b25a404289a50c4e1bb44d04085893a29840118653006615e44bc84bb14ca02144f044bb8ca625e40118579006612745308359043e002c4e8808589da02121acc033093a1a145308083020206cc23d86d306b2180432444ad849220f43414495832a179220dc49d0b562c7a1decc910d760ef444386bb0836143c2d285cf083a127412286670d4a11e660083b088371bac64843eb885213cc063847080cf1a3c283889a802b019c306801480b3016420d83eb17dd11d661389e2889710745614447845e299c30b43f3961e11ec36943ef842600221dec6e107790a5611c829487cf11ec36c43a18cf20e821e8c22915850d46375894e85bb0fcc2288b91113d03fe4a780ff0b3e127458f8350856f1a2412783a88503166434d420789321a92084c54300d903fe10380ff12720adc1e88339004d03fe1388281040e1a14011895512ae0adc0848953085203fc1e842b7840e3134140c20705021a1453683d08503254404e89550846255c07fc6850a62006424e802706721a6c0d1894f127216ac176890b09b2248c07f89e4840f0e7c4b041fb8ce215cc13c415382d6112c5f440bd883a01be2d48b0c804f01bc4ae894f004e1aa2037c6cb00de255c0458565124501be0d9895b0d0a2564299806f139e2744276847b0a0a0d0c49c80bd09be0adc2c185ab1216187c56c87db0e7a081a05ec06f0d0a05142a681b306d21b141fb8c61093a0762037c1b30a9a0f9c593806f06d21b141fb83e9093a2fba037c3e70c3a2564299854d0366256c342870f07de137c02681fb12a20a0449186f100de23c449c80830576242c2c98649174a02f456c800b13c2054c3ed82dd09da121c39e8b7c8503137c0d9868504a20a0449c8083058a02f2140c4df12a212fc0d9895b050225621f3c1b312b625643608101097e137c491895107ce24e4140c28111e2254c60587a313e62f3c485849d09590f9e08089230d82137c0d9868504e208bc04180bd804625544a8842312b625643428019174a195c4f0890b0b560ada00cc0bd0032) (ReplayFast.packedGroup 6 0x3842e786bf097e04bc0a08187085203a40a381bc838b056c4524141902a0be435680e10b9e1afc01180850d760cbc37586f2825f1ab411880e1025e1e2c3758085028106b62988986828314dc298813d0be225a2097c231010a205417c86ad0b9e1afc25f8023065e03a409789ab0f1617c429889a281d314144f140e18046021411880e901c2050409781b70046266431e842312fe295c0d08a648283038431e80e90046021411886eb028206840d681b714ae06f20a0c14114ca07120a0c14101d107163758023010a06f60c3842912c906b631c81b68353229443189c8830f2664375896682b71bac44441478dd62632070c0e9010a08c458180e0828308c40db40e180460504375896701c225920a0c023025f04bc4cc40e98046021417c8231027a18dc58180e9133226344b78429028204963468124828302143ba86ad046225243c583210a5e312439040e98c6e2c0c356877501d20ed401187890d761bac4b3896508521e2c29785c7037a0b2418f86d50db20f9c33c84ed0a12083c25082bf0a3a12fc22e86f2827b078c4d541338b361972098c6770dad04be070898c81d317242e281bd0cee2ba4164408580ca0212070c429036d0216042812f093229540024085810a03a409788150d5a0be40988065134e00144ce898309861afc2f189b50b4e0384352413182620216074812f0046269c0428a83013a14c421a849908ba2b8443440e981d204cc24c809c826703a4098c12f00ca290c4ce84990926260c26181a881d304bc434859901d104be074812f09321b843ae82f9046204cc4b485990d4a0a2c50f825502ca028c0984133825e1b843ae86ad05f208c4298878b0266243442a82a711e504ce24c82510b4e2acc51e819b12ca095421480a317a2259a098c4990b320a0433b867906ba1112097c09d0eba0be4118812f026225dc4c988f902822ecc4a083c5122504c609786e112c61b8421184c70a5e03a421184c312d2205417c86ad0d7e173c3ae8a430b32159c2b4837102ca1144560848305161a92097c6e10d5a08c429886390f15041e370806511cd03ee0e1815a812314d411e872880a3004c2a480c280772594048834e800b00ec2d28051126e001460b8c2480db04f4007405181f600ec2d28cb1000a0b6c24e806d04a2194c02840fb8b3e00ea061c5c70b96101c1e9406980b200ec2cf80ff00ca2d84061828b00d1030e4cb89a112620c4426940698dce18e44b4890d124a14c40b7823101f50146097856a8077016424e80650d4a0a2c098841900a21a6c33b86890d0e079c16b810100da00ec36086c301fe050c0998ae30e9e139426f86b300d207bc0f980c3077e158c413861d0dce1b34048c4f112cd01b6083809c80d301940a1868702b206ec0f9806880a304c420c849d00b20194028837d17363092028c04d008204c420a849d00b21a6c1be86770cf61a1c04883af040601440a3824d09aa1202028c013009a0194028818704da01b454540918cf6013420c8065038a06b4322824d03460e342808090838b0134009838106fe01440c38a8b04d906b60d68057011608aa0d6c415083206b414e824d013a291427541ad8cee184404882e107a6208a098c49d0082071408e8075035901a611081ab01fe158c0348131095e06542fa41e780b2024a0e2c49d081206b624e869b0d0e2b2a034c14301860f7202cc41d0b4a127402081ad07660d8c02c8069071a28f41d840698b4a1274140806906f9001665880050ca6260a0ddc4df074208341b4405789be0e8455f810107da0fda002c0e9037626ec4ce80570b3e269c0ac89b5038a24dc4d785d112e6239c43588ad035616ac48f8397054205bc3e387d1120a1f7c3b280b11536095c1dd83b70009071601985ab14de116a02bc49d07b20f7c34d89370d1200cc02b41bb80460c4c4dd416381ce0282098c945114624ea063c0c7026105660dd815900ca26d20acc1bb0c3e01944d7414185f2185a084c6af0c422a6a07bc58f007228e2074c6bb012501ee27784f300f5038e2a2810881b311ec4218008815327ec4f7409380ca3092042c4cb013901b626f8c2480cb18cc0a0806d0c3a021424e86850046038c276847b0c8618fc0d58221163e1a7c20d85830516019404980ff015221f441d88b912562494483892f01b224a410b842906d212fc28d84df13ae15743e384950aa62484476837118ae121c5ff83aa8153024c07f8685093a1a7c1458b1f0b06106c03680e308f6190c11081ab0c7e142428581410c3a02140118a61142e12ac05480f70ca6040418a85cf029e03a4362874f09c60f5c0ac8a8b080619fc340822d0f162fac3b4837114d232dc1b7838f171903a61fb804d03b1024e342849d0d3e01b4071847b04321b44284850b0282008c04980e9142e090c17182eb14a60c346308011083214b40acc2030695024e032806d01c611ec10c821d0c7e1b4432984d70d0a127434f8b1f04860b8c1858263061a309c0b18bee80cb1a1424e869f05162c7c2c1806d01c611ec321822102821874042802300ca05bc049841f0ce607cc57287d5038a12b40ac41c58046050404981f304a21a1424e869f05162c7c2c1841b00da038c23d8643035618fc04280ff042e062626f83688127019403680e308f618fc3218141010a024c4b289891316062427e80fe8127))) (q (q (ReplayFast.packedGroup 6 0x2042d382bb040d020602c805680f7015c0d481b30d0a00141ad86890336020461384bf00ae06cc342803718460274002867b00f603a449288f309e210a41178b150e720c7c0a187b915da2fea0d4c1b30d0a001434388968103015c0d98685006e308c04e80050d0e02044b286890d0e1a14002809d006e015c0d98c23093219e422f80a3010203a42148ba9124a25a40cd88f3045e14c40648675013a08bc34280050cf61d943b8825504ee234c176831f05ca03fa074c03712cd02060d9887300f70cb40d9807b0dc226944cd89350a6210a411783610fa501ee0d980c90dc2240a02bc685184a01ec24c867909a2015c26f86c10d8a06d40dd407b893219e42648290806f1a14343803700f603a40408c2480f70c4c3428c2506be0162021c0430351000e001804300f50a36021800305b90a0602180030bf509be02182f084c7010c180425f8086000c1ba425b8006010c419409f8086000c04f41038086040a12bc0430db5093e02185ec8373000c0dc424d80860a4a123c0430006196a122c00300861e3a115c003008611fa10fc0030086275a00ec0030086007210ec04300062fca10cc0430ab1085e0018b72841f000c0218372841b000c37a41e78086000c35b41c580061be20dec00313b506be0018043138d067e02180030e35056e00180430dfd012e021804a828b010c37e41078086277a07ec043157103d6001804314f1038602189ca813b1a2404e894b0d0a00140d98b5e813b1a14002868911ad014654483e100a101f635e852880c7096c15982af11e500c6346863711ee093c1f3402f984e17f2016c95d12de246c0b3894880570b7c4ae40218b9a10141f140158a060382001c0310006224400a8063113216245268878802b00542988063113100565a787dd0e12018c00a8021002a2d3c3ee87710062000c44886a305160ae416c4015800622440188a4d006221f45a787dd0006224443c80150b82220200ac003112200c443a87710e1200bc015802d053609e413d823701fe222456e832d1142005445640638062000c1238890806321d445280630006224404e88ad0d16222406c807d110a2204190803080fb229404e88ad0a42018a018c02d114a0274456806300fa00bc13d876d13f2000c448868b006214140e288a90da6055430e889d0a6e160203fc513096501f6158888880c703f4450403f883a166c01f40038006018c03288ac8007229403e807f0b0e22642c788790b16228403188ad0006119c01780310c061b04398852f0cee03d44468485033e1ebc4fc85810c3a1b4c5b486d50cbe05141ff83ee81eb2e540bf87b080c701fc0318895085200bc016803109e211dc3d789f9141a227407a88a50b16161c45088990dba011c45440f5806200bc0318895085200b427884770f5e27e4506889d0006041c2c0853101ea056c44c41078006119c30e86231142127420e86a508f2199207ac6e1111101fe03188950852000c017802d006203d4452807f08ee1ebc4fc8a850afa15fc44c85370c3a22741268065115a188c3e688a081eb018c44a84290006119c083888d090a067c29d87ab0a6e14c4521889d113203d40adc26f115103d624286e90986228407a8ace820f018c44a8429005e00b40188107115a13c436e86e308ee22a445087af09be27ac4fc8a0d1139041e0318895085200bc0ad88a9040a137c07e88a10e02148430189fd13d622044df8889110a057411085e481fb1bbc44440f586e229f2031c063114a008c456809d8dca2222031c023115a0204450831300c5020604e84cb0782126420e83f502322fba031c6df1151000e00188a500c61694450407f89e201940024063806200bc2c1807f11322a143ed873d000622940168065115a1b7c454831300c501fe001859f1149018e44a842909e211da010c879105e0a9c43a400380fe000c43e8693004222542148583005e00b401885eb00c614c415488990b4621e2001c00300ff122443a40038d26008444a84290b0600bc01680310bd614dc298889d1132000c03ec1c51151018e34a8ad705ed018600c887b0d72266a02fc1d7039e03f407a83c700b9011e2a08730808b265c0d989988087010c04088de808706bc0f381070792239c10788bd041a01f445a806300c2017c0238043008a16a420e80d9161a230423d88c5037a1bac45c88e305de10dc0aa807f119215ec3c2842318fd03661f98b0f0c7a03620bbc177172506be0d7810711ce1a2c46688c10cee083c45e820d0d26018c030805f008e010c02284670d221b2c1e48429118a06f437586ef1172238c46d815505de1cc42bd807f04422b143c241af835e079e0f388da835f06bc4fe88e281f303e402e420f918a1b9437788e70a42236a106c8b10562231203ec08111be01f4083c6e5118901f604088df041e22e446288e7020e236c10688e30b1e14844fe88bd118201f453f8b18841f020446f81bd1189083604088df035f1bac46241078102079c46f408180ca239c04088e30366236c37388c48103041c462407d810201f414781ae84070dfc22e41e78dde23120f1c5950d2906f637588e30dde1c0446d414783de1d3a03fc08100fe0c841ab4141892e19e453b412f80ba309c53a400587be0012074c2d3164903862838008810b038404288b281c3021435d81ff0046021440a86ad05f2) (ReplayFast.packedGroup 6 0x2752000c271083a081c101806f0c7a0002103c3450d1a1e3203fc94b00fe0d14532407f929601fc0f0863d040501fe18e807f0c7e0022101c125129507ee245845108a602bc12d41f38066218c4ae89ab01e203b40d541ed806625bc4798c5309122ad20f3c23706c21c420f1c02300b1077e2de82070b75073e07782cc82bf057c0f6416b82d606aa028c1d7009a01420dac0db014106ce2ff885c836308c40778739198d03fe07f895c800b00144dc41ab87760edc0da40b78f6202da02ac2a500a9038e0718561191502e60fd847280f3200c3b38805045e01e43c580c11521016602c899912ce1bbc02c899701720a444a0416d883a03ce248811c8173265c05c892b12ce01644cc86eb041902e602c899912ce0a644cb80b910a61bac372899b133a27f44aa8155132a057429b80f302da01644cc896705321a545b781ab1326180c20e83d1001903ce19082ef045e2014401875d0eea1d9c1a9808d162e095402982cb015604a4079878b0e6e10940e2418794a60e2c2b6817b04ca07ca099c74502e902e64bb813300b2078c4cb8437030d02de05c8203016d04ce4b38059133206cc157894103ce24ac11780591332259c14c81df08f6073c4c281b1026610740378913032a163c1098809100627e43b38b1715a2255406c8735132a27f429b899b04e611b4394421380b2266423d81df083a01bc489858f12ce0abc4a08299039e26140d881330d2a1bac242899b12ee30ec10941e780b2079c0ef42af83be01641484213957e081424b813909a1073e4b38059133214140d941b180b226644b381cf0361078e02c89990dde259a0efc059133206c44b341cf839e084c099896700b226640ef833f12aa078c4c9841d00de198c48985cf04ba1bac495820d8e02266a0f3c701030d078e10981e2830f061c4cd41e3883a166c33241df92ce01640d98998839f259c02c899908f606ce372899c8267259c02c89990266267423d863f03631bbc4cb413392ce0164372899881872e1406140f9883a04ca075c1e30b2a05bc501405f83aa073c02f8009078603ac07c41ab922601642c7899882ff0cac0d7409b8d1a0ce404d41778d1a1b5c50281e082db122c47c40b78172117422f8385016e01720acc6b50f1608fc01e41578dd624ea0a6c6b50e72079a093ca5f18cd0426345860d161e00241738842815325fc211803881271afc4598023065d01ee0cc832904e901a643881448083166c1c48497083a01941d9817f008101962cd8389092e10746138177093501161db84c1094100f63ef87290b7616f411e803787760edc0df81b48067024c01b849d0d3616ac0328005036600cc48c86e7121900ce24e8093006629bc01b869b0b56167c34f831300ca00140d9803d134225b4498804501fe01a412e85cf040901160d9803314de00f4498849d12da019447f807b135200dc34d859f13420564110869f051606c42c183130356011400282c305ae194c2e7897d072e108c05887c70fa228743ef87290eca049c5de85bb0b7a08d441c8157077607143a9403d80f600cc0328005007a2a5203dc49d006629bc01b869b0b561a7c1898065000a0b6c3298068807b00dc24e869f051606c4537869b0b3e160c03283130356011400281b302da02a41198235046203fc16b85cf00f618845e787c715061f7c3f6810914220ee41dd83b7041a07143cd8753007a077c32840a980ca00143108037093a1a7c14581b10d36167c2c183130356011403d85d1179e05343e38429085e10c450e87df150e2ef41e582ae8067019401b849d0d3e0a2c34d85ab0b0600140d982bd0066305c07f814301521b9c4d48cb91232147c4a340a992d625b449d890d046e02a2049c093006e29b2159c37909822b3a01dc22f007627ba157c20d06f50ab61c78a86855302ac05981b4854f110410c42a1900a200c1c1876704ad0a764b68299128d04e626f811f03fa01740ec83e90a4604e4630429b8cfa117a149c27908d62a12148c99912ce1b94290899c84e7308c1398284851f1cd41f3405980ca01160028693051e011402c428f800a1b9c4b341ab800a06ac61182db16b509ce3558037030d0276339866d143a215c04e4207838206fc14040a981521c4a0f9c0b908c5063e1c5818e83c30d0c0f040d5891a03520e8c0ed050106ee2cd8b94819b03340de41a9891a263a0c7c6050add04fe015872881d317842ef80fc813b09cc23940578cf62a640c0861310421824294403b8b1a1da201bc0570d0a001401b89630f3e1a140028057006e258c0d98a3e806f00dc34280050d2600ec4b3809d0dce011204ec685000a00dc02cc13f12cd00ee02b8037013a1a1400286870d121ac4074832d0286259402c832d03e600cc16d82d5124a0744117878b0f5600ea074c685000a1ac434380570d1203a44b284f1031e06cc237418f8d0a001434380e912ca00dc02b809d00b31bcc02c892515a623ca02cc685000a01640c740e98d0a06a40748c2500b312742d28b6500b103a60d48057006e1a1400286870d1203a20dac1bd01f906a634280050d0e00dc02b81f3013a06cc0d486e7131623fc49884f118f506a60d98685000a1ac4343803700ae07cc04e808b0066305c07f8159044208dc5fc84f1149104fe370899a81d31b842ba4081833e03f203dc6e712d1015e09f805700f6)) (q (ReplayFast.packedGroup 6 0x6140ff81a18a6e059a098c13104e61c04163416385960b2407780ed0b66070407e86cd09ea067a098c17901fe06d4190802b02ba0cbc06d818503aa173c19f8349067614dc0ff859d152e1c0454c831d0ade19f433f854302aa0dc417a821303c6020c2618423029a04fc39c84ed0f3a1ddc09886d308ae0b2c0d081628693037c0458154867f173c0c1833f01be00340aa433f830207fc07f815d065e036c0c2833b82f206d429b81670846078c380821281c71674071410382ea1d1c081432f8b9e0cbc1028272865f173c02080df040a0552196c26904da0604101431d8a8a2c42181c19f06050c4e25f845081c7060454b80e30add099e1348267017e057a188c22f01fe030c0bc43038bae175407e404b80961f9c2f7415f896208540af4301861e2a8420980bf04d209b415a8b1a82c7028c0b1422b8d5e18bc31885b1094a03bc0768080839f1abc2d981cf04550bde35a878905ee0eec25042f78f121e2c5f0823d04890bc60f08a64858f06140ad85d1007d037e0c285d302b5033621487430e8e067c001847101be03320ddc7e10f1219cc338866d0b7e0b1c2534065924a02f4032802305e1019618881e3124a01940dd82f7125e1ad4655892d017a27f4290841d1246248416283010072059c4028907156a16a4586848308f614ac29187b50e9e01341e8430183c61b2c20f8423097a112449341bb817a24940cd852105e1019649280bd06020c4c18e830280830104032860703750c764918023125e14dc0f186b5124a14843018a8d001a248410281f5124e108c0b3844b120d0c4e18089fd0623249405e83038dd624d2180c92505ef02f4178c6ef12610566402815910050bae118855a8293249415588f2827304e4102409d8ce20272063c149018d011635a804485cf127c28b400f893e003a008c49f00210b8624f83d280b312d402c42df896e016216ec4fb00b10b662678058855310ec02c41df8d6a077a04fc09f148d04e609c8abe818f13cc063425f854a179a0ecc4e303b104be24b812e808b108c022401b80360aa200fc01f04bd096e00f825a813727f404d42c38d6a0f2a14ec29d02b50b062c38004804b00940da42bf98b6055215ecb9900090aee50a8154857304dc63042b794e20752141c68d05050abe25c805882ef14340bb4093926a05541528970806700cc049429380662e5a093c033024d02a601980a8852300cc2cb413f806604fa015c0330055010e0198042827b00cc09e428f80660d32142c033175909ce019850e84e300cc633426580662dea072c03301c90986019830284af00cc666424b80661bda10dc033185d084e01989d4841b00cc609420780662f0a101c033058107fe019891a83ab00cc43141b5806625ba0c2c033135505e6019894882b700cc4d84155806626da090c0331319036e019897e817b00cc49940518066240201fc033134500d601985ac806300cc4de402d81c20ca413d4023806600fc31b802300b200c45818155004200d402883e7005a25bc4a789691276259411b85310b0e10a43c587690faa201420e806f1382243455a8195052500b631b803f00622c0c0aa803500a20f9c010802300b200b405e895f131e252c4d28429053214c424a841d00de247205ec6eb005b00cc31b803f00622c0c0aa803500a20f9c010802300b226344d184290a6202f40164035806618dc5818031007e008c02c80db074605540108121129200ac4c6896f12ba268c21485310f1600d20a7c6eb12d1048606d83a302aa04841a8895e824318dc0aa8b03188600fc018831f02aa008c02c8429004207fc11b812112d214c43c5880503d9048611b802105321bac4d28531162a240a08bc0ed01f904460198c53129205e44b740db8c6e2c0c018850906da105c61986d30cf6045c294807501b6053c57f8c09022202841e68399081d045e31b80310a1230cc3698677030a19ec4fe841706da01d45818c2702b6048408b8123072a07542078399036907fe0ab894a83ab14240188c3313fa18dc3698677030a309c0ad81170cf6048c1ca812116060db403a83cd0369056e31b802309d60f84420403f8c6e00fa061c03303fe018634680d88043008410d80230691017e2448902804300cc0108203184618dc0ff40218406308c03080c302b600842a3820680430084061820300c2308c125876308f5008610180610042056c02f8677050a308a02fc5c700be1712061c2031846098410180c30db2308a061c03302b6171c10180610b8a075402c86ab184630dc4a5820d134a26dc18f8341001225c41e683fd07860a6406182130d16263c2c382570ee2203434a848318b6138429142578cda27c4481421384061b4c611420d8406056c2a085c500c2171c0ea8c23041a0d0400483fd006631bc0ff420d8406308c36c820300c2308c0ad8541040f171c0ea847a82b7080c02c86ab0cd2056c0ebc03303fd056e019820300b21aac4d285cf136e219c0308c230cda17dc084898f02b6252c1f9858712e20a64028831f067e0d04367800907e211d431d8c5b0d2a20144018a830ece30a41bb825682b71a34470406d8c6a056c3f54051851e0362010c20300c2004c0eb8549142600841f183fd00da0e540288bab077d01b61018061108a284c00981d70a920f8c01083fd040601840368117022214a2101c0330046) (ReplayFast.packedGroup 6 0x27f40a1815d03ea02d41d38991129a26bc4b08537046e2c5448240b5851e074c4fe815d0286180c05b86e5041a0e7c4b18965127614dc11b8421016a18a45fc84f105b107d6380819a83a70a3c05b822102c205740c489731306269c1d38991129a25842428299046e283a0c4c0b70dca0e7c4b1896912ca009449d823708421c042c3878b033628e20b0c9fd051d04e60d7819f020e098c1bc8a00823f14cc4e940198d66006208dc42306f22f1202cc2dd05b20aa402c40b782c204e416984e9164206240f184df09b60c6408f811b092e149c05b829b0a12142c00981d305c217fc2e64189827230fc147413982c2137c55f84db092e04e4232838906d6062418c841d023614b20f9c769100a2ad413f41eb83aa006c0c2861f03bd03be35c80ef0f31079608289fb00f50746152814882ff10cc345848d0a0a05120b1c6b90031058655f83f709ce0c5c24b8b2c829b0d04008414582c22ac209dc701051d0456194817e806f1ad42d7801b03aa16ec01b85bc8207034419984ed15f1011619386af0d9a011441281bf0fc22d9a068c1b50c5214dc16c84df01b6108c3a781dd097e1abc2d7801b03aa040c39c87770fc616ec5b383bb13fa03fc1938045038613dc06841038e9e182c16b874f01fe08c454980bc81bf1b0436281fd00b20b7c503811481a303fc0c2801b0b7a07042dd81d503be0ee40f982f3177e010a03bc13b126d01d606880cf0085012e4a580c312bd006e2e7804b01be055400d820501b5006e2e7801b00960b1c06f8155030a056c2eb80750242108403b828f030a14dc0ea81e30d1a0b5c3608125004e022c0f086b5036a12fc32480bd0dae0804177823109da1ce40a687b9064a2f840e884a080ef012c03b8005028a056a03bc3f100ea048421081850096056c2ea85d7058e037c0aa801b03aa173c0f1868d05ae1b04284802701161b5c35a81b5097e02f418f823105de040c29b8777036222ac16480ed03820c0a03ac16300ee01d420a81cf89220c220b1c04b00360bc414741458dce06d2025c5cf00961b040a2411785460142033c06718c2149a05ac6c1042501a633c836d07a9012e0a282d909be036c3a78185016a001403484bf036a0a4c025816309e2045c09041638a6e07740ea804513fa03fa022c4230d5e0c9c36688250f12011417b404b830a14dc05a80050526051416c84df01b6108c3a781dd0d5e01a425f81b50036173c27682110a0609240f581f5009608b401f85db02c62094366831f064e0b8c07f4163884607543c482f717c203fc07382e8828b02d4109411780ea05b2034c5cf00d2146c08b84df184e084c1c3847a822f01a428d84ed097e06d40c281d50b9e036c08b82dd0a0a005435a8423000a084c3a781dd044a198c333861d0a6e166c01f85db0289045e034851b097e06d40b181e305b2045c0024163830a14dc06d8121084213b40da81d50b9e1ad405a800505ce0a4c29c865d0b3609cc01f85db0bba05164fe80ff064e0bdc5f640b58a42006a034c01b00d20014346827080d3079403480b50096058c0aa41178dc20552025c54d01b6048421084bf036a193c00d818503aa1aec29082d90e9e0b5400286b503ba03fc27883270e0202f417782310096092402285b70f7e1d6416440b583ca036c0348121084212fc0da801b030a0754139803f050a148416c874f0bb6177400286b509e209244fe80ff064e0bdc118823f047a209436685b30c6218bc11587b90f7e1e843ac80b5059a073c08b40b588420bcc137814504b606bc3958457018e02d2124c6b50e721ee425184a101ce16c45fc831f064e03fc1248bfa80d3079406d84bf036a006c0c281d50b9e09e4139803f0a420b642ed85dd000a1ad44fe87010d8603fc05e82ed064e08c4081806884f3006c2e782790a42193407c4279892201cc20e811c84e3078436b41e589be010413941678b3a07fa044c0110129006e00d808904e627f416340898112078c002801b02c60b540aa41638dc206d2044c01b011205540b182d5058d058e00d808913fa0552098c41d0e3d022604486bb0425022606f83bd0b9e022430e80f88113006c06f80d90cee0cbc1de8179030a173c098822f017a2a640bc822f017a173c2cd8a09083a0222098c53701b219dc084812101b6130c21186b502f202a439487690faa1e743ad81b5026202f454c81ff1116065452e858104f2160c4638bf68263036433b8179164605945d0404b8846012c26280ed02061ddc3dc82d10b72129a081c4230a7a1ce429f85b70b6a09141d640698eee209c0b1401b82ba0cbc0c281b50262066c00d82c702b6175c2ea828f0a9a03fc05e82ef02f20c8406d81d503c6108c29b8167158a0bac257875b0166065c0348aee803704c40cd80bd01fe06d419780db030a006c13981550426078c21180850ed217842a682ef02f20c840ea886504e214dc0cb8ac505d61d6c05981031645006e2e7801b01430b64360401b81fe06d409880bd05de066c0bc83210056057419780db030a07542e78423059614dc054813f03620bac39c81e7095e1f543ad80a301661ddc0608199032e2bbc12b82c902ca079407385b30142176c2a7801b01fa15dc1c8819e814300fc2ce831d0ad219f433f854301410cee0f2833302c613d42ed819f14450b2e19780db084603fc0da817902ba)))) (q (q (q (ReplayFast.packedGroup 6 0x36c0028c17030a1c040ad808b007e0a140f186b508460c54007802b0e521f1c0bc80ff0f161ce43f187d50f5604042e781d504a206940188a270882187c3128a0116ce155406681bf02e50026004808900ce0286241800514ca0bc40058345082a0c22044cc170116019c03ec0050d161c045328b03062a003c035c0831749019e00480b7004a1c04029c69d090a1bbc4c540098116002200cc5370031011e1208005016e0cf41804009800a078c05b87010202173c60b8315001e0574013869900b2011c34681250482187463682210062019c377884712d601ac34a828b00a61f544ee818b050611ec004841500da1d3c27189d880db01f4291405388462a0c52187e10f16047c2dd85bd047e08f40b281bf0356014c660406b908e108c402880302b2290c3c580910092131411f81fb11e5019e0028701182e016402380310442049430e80b70d320c54007802702ba04042e781e312da26a40338695056223fa033c85f08462014401815914861e2c0488049098a08fc0fd88fe80b325a437789a0808f00140f180b70e02305c34c8423062a003c013815d008e1bbc2c8896b127614cc11b878b100a044434a4047800a078c05b8701182e1a642118315001e009c0ae829d008e2014018869480a713144fb40479352251c2998c5c801f04040f1830f04861b143a781f108062a842588341001e022201bc3fb00d90066402878b101227e4401809d084e0a5415340158bf21b0451981230a82171c2e281ef140e0172003c2b7109d001605b828f000e00540da800501b600dc2f980470e0200fc05e853102c203fc00c823105de014c02c84230cea1d94557805080b3124403340538e0202f407f8231064e006429885f30242099421088270a2207fc02981d2806f00540028185051e034405b80db036a058407f829300b200dc27684f115f20482022c03d0f8d00de21181850a6e0c9c357801b03aa01145fc86cd098a08f411f88250fc200da02cc1850a6e0a4c35780d100361c0405e823105de01ac02c83b50b76014422187e280d708c429b83270d5e048413284210eee1f8c5fc88ab0b7613b407383b5055d005605b806b130631d400a806b051e011c4d382c10e0224dc15e80b7130625cc34a88050eba05844b084cd05de2132035c06b0142122c05ac6e511e5019e16c82a905ba019c36440a1851e005403580470e0227f43728969129e24940a48531156a2014263842308420b644b282dd15f101ae05b86e512c5005605b801513060a3c03586030142108c4fe896102ba26bc4b9813b099a24dc17785370e521d6c426406b802a02dc4c18c75016e00544c1828f135e269c0b0815d0e0201aa00ecc550b0e2b1c2118533013e155c22a8451021614cc00e81ab07261c8a04fc37704b6071412284c500062f82035c9610b0e14cc43582bd099a24dc55a880515061d743c58153158e01ac5bc821701f902060b786b5084614cc34a85e9100a08cc11a8a83148601ac2ab805504b5005605b86e512c60204372828f002a27f430180a1016e258c211896b0e02253c4928231029203dc486844b0452089c20e80f90e9e1934364840d17562c1200ac28f016e088400a81610dca258c4b589690846161c380814911ca200c34a8081891623ca02ac423098a1e4200ac2d9016a0a3c3808221016e05840ae86e512c625a4492894f02922594012858704621a54210874a800f0a3c003800501ca00542f980550d82020416c405582f21c0405e822f033617cc2d780b701b606d401f853113fa03fc00c82ef024e07fc0e984230e7219d42f281e7088e06c43bb88270eca066412b82c900a62b0407880d3038e1d5439740538d6213c4366861d083a16a432e4015800e0014147818501a2005c003818502f202dc06d8005036a0a3c142816101fe00ac00a812101be02a44128102802b03fc0bc842102260142003c28f016e015400387010336037c04080151306253449b89a7084608bc29889fd12c21ae43c5880500a5020638085f313fa150451986c101022c8404f874e811f172c17081f906c90056147805501be1ac40038701033617cc05b86e512c625a449d8925084614c4117878b0ed210744fe814313de24342d483d10cc21d3c00a8af8810327ac0a381a2800f0154233828f016e05840a1815d01be001c4b98983129a26bc4b08299084608dc0d0853700721ca433a84af03ce20143ad8759032e014c2a68701126e0bbc55e80ef155e0bac164808f037e04cc3964053816e260c4d38c751569001e0c4828f010207d402a80df02c205740a180b70dca211c4b1896b129e108c38084d5046e001c31485370072239449282ed0cea1ce425788250eb62de40d8825300a61d643f181990676077a040c08103131b9449d40818442015406f816102ba050c05b813b03360b14372884712c625ac4b4894f124a108c56286290b0e12bc3e3875b17f201ac563819916f213d427b808081bf0b6405ac2a905ba037a02ac28f016a17cc380805513fa150451986c116421d3c16c81ef013f07e421f85cb06ca0b8202ac28f016a1c040cd85af0c9e02dc35d816102860b140c4886b12e6260c4d383a7132225344b0893705de0b0424284390d2a2014541875d013e0d4c02a8531048e0f6c1274189851e0584372801912d214c40c441d385b227aa05ac28f016e) (ReplayFast.packedGroup 6 0x299417880510572100415180b10a5212fc52340318016002400281e305aa1354590800d001e00560bc81b5000a002c16a80ff0642135417681e302c60024032822f0336056c05b80db0846061429b872705d606c43f280b303d5003e0058005001201940f180b703a2003c0118a8d002e180c17684bf0052005449d896312d608bc21186b50a6e03dc04b8675121a0dc43b2859d166500560078015005314840024015801600140078017097e180c5468023001201940e881e3002a108c0188029128a1d3c35a853701ee07e404b890906e22b32014c00f006200540058005002e12fc54682ed0c06008c004806503a2078c01488050d2a160c2c78045122e1d3c20e83d0808b108c35a8537012e19d41b88765091e15ba014c00f0062005400281e30846002c00b84bf151a0bb4301800900ca1d74577816505aa058c0144031801227f41624015801600140078a8d002e048c3018023001201940e880b712f624f416a8027160a069c00a87690896170a00ac22f03c61b2c01c841f074e1a2c28284bd0289003e004800500ca074400581e3016e003c4b1896d08460b5426a858b02c6253c1768695046220143c5803914861d745f8896b02ca00c2007c005002a002403281d10016078c16a84d506720bb4013800f08461bbc4d4853705d602c447f401580120014032800b03c60b5426a816305da2c8400786ef128e01144d4800d8bf2150400a86c1001a19040f7808e808b108c29b844711fd00c62fc804f0d820dc4189400f816e1a62005c005001201940f180b7001607540da80db007e108c007809b0a42049419c80ff02ba056c018861d003606141428231008a04841328035171a2fac3dc87e30131011600283390a420494636850505e2100407940358462108c0ea82650e521ddc3f1879d01de01540ef400f800a078c05b800b01b6108c01f81b503aa00240328179033608bc00785af00460b6c0ad803101fe058c0f285310e521ce419082ef0f8e1d6c3bb825515820b241a980ab038e091c3a88262801f00140048065001605e4117819b03c602dc06d8423007e06d40ea801b030a0a1435a8035090602a439487270ed21d6c3f2807b06a6003c022868b0a0a29945818145063e187421e87d30b76054414080cb035500d600281e30016061435a8285003600240328179045e066c05b80db084600fc0da81d501521ca439d87270ed21e743ad87410fca01ec02a811b0586003c07e8107043a067c08a8129019604b413a84a9032e06aa007c17105fe2bba005c0050012019405b81d100161484018800f0d2a004e0508024801f0014004806500160ce404d802704620884290815d03c602dc402878b08461a62005c00503c602dc00784830016008c012868b0a0a2994581870d028a06cc21e813703b2068c009852705c21d3c02681cc8017003c2418005006a011c345850514ca2c0c0058083174a0d1c09b8a58808f003c022c0b7049500d62418005016e27f406b802580a60092007c009000a01940e881e30d9602dc007802300621a54402880913f20b6c1628163006a1a2c5328b0303661874022878b083e108c03882ad12f101162988058806b00c434a880515061e041d3880310ae20143c581ad0a62250c0e58a270541003e00280350d1614145328b030016003c0418347174a04dc52d400f800a00d4532831f160614143458221001201940e881e3016e04241d1803107e2102c34a88051012200c5418a430eba27e43b38781008a108c02a800f0f161ad44b589a9128a267c12f8277020a04e406288fc808b25ec49e86b500f100d61108009000a01940e881e30d9602dc1d3803513fa0b140ae878b03e500d611081d100621a5440288031506290c34c8055001e1ca435a89a90dde25aa007c03102d208bc11a8aa7048d00260458009007e019c0078531000a078c02380ff0d7202dc06d8423036a07543808101182e0494050815b0062173c0c2861d024203340ff80350446033c03e87790f7603443938049047e0112068c53114021fa43e38469043d012611e823f0d720de404f832301a1011629886b90092011440b40d1847e08f41bb81bd06f21ae404f80fd048a070417982cc80fb27cc3ec89f9114e19445788371082201f2067c067001e001438080090202173c01f80b701b6049430e80cd006a00c425f844d17361fa420c83ed00fb0e3c392400f982e00140f180b70012036c2118285030a1ad4007802b0e4e1f9439d874101521f5409f87c701fe006c01f806703aa1c0403e815b0062048430f8a0115e20266508844d08d203d2007c0050e020c5400740678116019a036c2430406099a033c067000a2994581800b00da0bc41a28401039d01b660b807d00cf019c1208005016e1c040458c17062a01b43a7861b18322a2c2a58099119501b600280670e02022c00480b701b6305c08081e3024a1874066803500620a1418a868d0242108c5cd83ed08321c94036838f0a310336002808b182e1c0418a812502021a340448a290c921054036874f009a23d2044c68d0a1211ec0f0819c80cf0024090800902f200140f180b701b6108c0da81d50e0204040458c17062a173c01f8185050a003c35a80ff00560c843c587290e761c9c3b4879d0e820acc033861503fe0a445ac81e7031a06440f48beb019e027a033c009016e)) (q (ReplayFast.packedGroup 6 0x25a447989630162004c007401d83260072010c0170042005c0bf8035100a2a0c3c080170046088432786cb00720d4201ac80515061e044018857101227e401a8017004608841de800100d2205401181e3083a125c06a8367025e2fbc0ee84bf009604f4375894f11e624344b282fd032610a424483eb050206ec03e4035802e00d4010c6950dd623cc24489650a0a295c0b6841d026a008201ac01700460ef41108805150620543c0803480731bac014c029127500de000808902ed00d6000864f0d96107424b806f08f6278c23a811d0a5612fc0be83d1026a012c0478a570dd602ac4a7802992ca005447940279006215c49c895912a2006632a8018800f001c4254015846e12240648695100a2024401807d13f21d9c42b842d085627c45a682090662065c07082190aee2d54315803680270bec025400f8916108c2618a1b0122029c0fd400181260004007806503a2009a007c001006a005400082ab016a2daa000c00100d6098400b802300360614032802903c6003c29b805d024210a403f8813008200ca000c05d002e019401181e3001e004c033805300ee00ec2148537007201fc3b4875b0082026402c80f70092017c0008aaf06aa02a2009c05d002e019401181e300260024125804501861bac09e80b112c6259449d88f30a6e302c1178a4b0105017600b80478a0a10740b680dd004101163758963129e1d8447940318c262d0c02e40218a0e233a009c041001f00840358261002e008c0508285030a02f401481e3007e0754009800f03fe01142c1841d092e01bc23d852308ea12fc0ee82290cca18740188050808b00840358261002e008c0508285017a00a40f1803f0026011407f810901b2048433c842901160dc424b8046808b008403581b5002e008c14280bd0052078c00980850ed201140bc808d0642030452b8121018a0142022c02100d602f401f801700460a14050800f03fe098400980230142078c03585a9083a125c58680d508f604842918429097e0114409804a801f00a40f1806b02de20442c4800f05f210a407f8109024100c602580311032206c05280ad0ebe1f94129816b0735003e1058086801b003c0064019801e006200ec00f0039027e007809e800b001419a40c3800a030a000c0050001032e00781e68067003c01940c5801e13fa05bc00f052900f6007803c8123003c04840b3800a0fe2058c005073902ae00283368153001454f40a1800a09ca04dc00f0371026600282be812f003c1324093800a075a047c00507c9022e0078bea810f003c3934083801e1cea040c00f0e7101fe007872880fb003c3c5407b800a219a03cc00f0b7d01de00289ac80e300144a5406b800a0552033c00512e1017e002890280b300144c04055800a26ca029c005131d013e002831a809b00144d2404b801e1afa024c005123900be002895e804300140178020808f117423084bf014600c2017c005005e075a01dc0050462011a017c013002e00bc0bf800500ca078c01d80c30092201437581ed12c90126007853100921e2c2148c38809308bc0ab403b8076201455a86eb12ca1224479403b810a0d42017c005002e008c00980650b0e26b44b8803b0092295c08480c112be08c4177802f0ed21c4403f402f891a10cc541875d04aa028c230802f06e208a445385cf0895012600280230a62078c4c784290092012a01dc005001e25c401189ad10ce14c42c3806503c6247401d841f0ce610a4217898f03521a2c28281090f92257c1c78b7110520bbc12e87d50eb6176c2ee8a870ee603ec12285b3059d00ee002800f123a25c4011853100ca01242888ab512be120c06c80c30cf2252c01d835509b1012e02f8ab48093003c00289ad100a200c3c58ac5008f08bc0254045801e0a1401487288027001400981d6806b009c05e4013802600fc00b8005001e02f401180290036055406d81e3084614c4130881d006500c600782550e061afa014c00504620c42013c1170369009600780868027004c002827d1301004e00280130043053c4d240138b0e005c009806503c6108c2618a6b0dd623ca009c005002e078c21180650b0e004c2828af9097e29ac4814013801e001400b8021004626b420e822103c6108c03282bf131e1a540098805100601bc3c58ac508f608bc4af850d129500860028092802f00141094015800a01da009c005001e269443382bb123a1c1434a808101d617a440285db0bba08cc5418a430eba0a342ab824d089e043456d400f800a0082006cc2b04422712005c42301ed00262118b40800b002c0028a8d002e048c301800913fa2c140984005800a078c05b801301b6108c0ad81b5001a003c005854d0012019404d8125067202840b180270c3a006c0c282310a6e011c5628265037e070c0e0875b0eee1f8c07782c303d606bc1a982590e8a081c0ba4013801a003c05b8012801b002c004800503c613540148b21001a0054014800b001200140f184d5164200340148005001e02dc012868b14ca01ac581402985aa002a007c005001201940078031005205e411781e30046061435a800b002e12fc54682ed0c0602dc06d8423036a0b5407f81a102ce0112018c0350061011e2af85bc806b00140f180b7001e036c21181b50016002403282d509aa049419c80ff02c60bb430e801b030a08c429b80350a0a) (ReplayFast.packedGroup 5 0x5c0028023001a018402f800700b2122c00280170186002c34a880310ae01c403b81e3084601ec00c400780da024c0028017000e014c008806f0c0a137406c8677011900460028007002e030c101802703c600d4047807d008e007400880a1029a0252008c1e3006a0b8c17281db012a01cc008402780b6009c03240538026167404c818f0c26011c03f400780c2001c02a86ef00cd001e03080a500ee017c00280a900ce0ac400b80c300e2001c006c10900a5001e030804d00be01ec214848901922ad40038809100608e404e823b13f2215c1f5800c8153078c00b40a58046005a036c0170046024a030c00500da005c0f186eb0126259442388f300460184244842918a204f449d8695019220144048803000e02dc4fc88570476027422083eb043101b600280170212024a000c06d000102860af80008133038c000408f865a0002046c1870001015e02b800081170d9c0004089879e0002043ca0900010216410800081071fc4000407f8c96000203ec21b000101be529800080cb29cc000406395320002023c0bb000101161208000807709b4000403984d2000201ac243000100be185800080530c3400040278306000200ec17b000100560be800080270604000400f856a0002006c587054d00160498017000a044401b8062801701c414f805e800f1a544028803000e01f2002c0050125001e3b388570171001600b8007005e0014006805f0092163c033802300ee14dc03d864f03c61b2c20e80470b360104029824b074e002c00a8695045a08f411f80711012200c406868d13f2215c0638193043215f42bb8473031618740608289068607da006c007000a005c017804d00be01242c78067004601dc29b807b0c9e078c365841d008e014c2148489002a003455a8071045a08f411f88051012200c405880d0d1a2a0c521878913f2215c0638193003a086402c8a8508e62cf424b818b018213b41448345023900160038067002e008c03b8537005e00dc0388005046e017c0f18047018a014a005c00b00b1001e00380090002005c023800f083a001c2c18023006e2c3423d805703c604f43758537129e24ec4b288f3046e1b5c18f80c48013163c375890c800f005c011805d001e193c0f186cb0082092c34a88051486001c0048037004e1bac4b585370051002600b81e306a2092c34a88051486001c4018857101227e440a800904fa130c22986eb12d624344b288f3036e064c51383eb015e029c11e819f041e03a40094027900a290c0038009004e254a007c00f0043161c0a7400f802e008c1de8021008e005c0f1824b0d2a20144018a83148620543c083510dd6))) (q (q (ReplayFast.packedGroup 4 0x1c00b800b00ba008c00d81e301b6048401f800d0b521074586847b049606d402280c3001e03fc17a80250146020c01c801501662eac027400d800e001400481e301b6130c21481b5030a14dc00d81ff0b12003407f80c302f218540ca801110321f2c3b587d70102229c2208a210afa08ec11c837700ea0864195827a8023001400380db036a14dc0198305060e0d54095823b0472096c45787c70f9e28743b38a4b0afa2fdc13d400d800e00242c484c3085214dc17a804b1032206c40987cb0fae02040f4877d0122229c5638193047e027a005c005002e078c02e8121085206d401181850a6e014400581790222032406580ff002e036433c8035083a125c0068141184e01bc0e4847b023a14ac1a08aff17f5002e003800500a200fc00b81e300ba048421481b50046061429b801b018601a407f82f50022012c40c881b1026207c3e587d701021f9404880c7047e0b0c00581ff0b1207a4453819306e206bc24b8461003e028c076814b021d004600b8069097e003620e849701162fba005c037002d002600281d4800f01ac002c0070012162c2c78055000a0122004c0070012024c002c017001600140298013006a003401d80bf042a036420e847b00ad00360038583000a00bc01480308017001c01080070b0e0132003c09300c2) (ReplayFast.packedGroup 3 0x204c40f80af014e1e843d680810fca00f40638a27047a18b41078043037e0eec03c400d800a0144005800300ba005c01181850a6e006c0f1859d002600dc0bc8111001e08b401580d90cee018c04384450c0a021403f864702320224367828680170104001c007000a002400b81e300ba048421481b50046061429b801b007e002c06d84c300a2092c006817902220324007823b0472004440c87a10ed61eb404d845115e620d4513800306ee00b2008c0050012001c06d84c3085206d40198305060e0d540d5825b17761e743ef876710ae0e6c135827a801f001400380db024206d404b80c510320d54019400d800a)) (q (ReplayFast.packedGroup 1 0x8c0c2801b00ba0484001800b00a2092c006800701fe036406180010cee0a5c0374007800e002400280db098610a40da853705ea00cc01288191036) (ReplayFast.packedGroup 0 0x24c002801703c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h51 h58 h59 h64 h76 h96 h100 h112 h115 h122 h125
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1110,(R u71 Z1994 71),Z2788⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3949,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1354,Z2222,(R u121 Z2944 121)⟩,⟨⟨Z625,(R Z4029 u76 76),Z625,Z625⟩,Z1493,(R u112 Z2412 112),Z3331⟩,⟨⟨Z886,Z4121,Z886,Z886⟩,(R u100 Z1722 100),(R (R u51 Z2620 51) u59 59),Z3610⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3880,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1174,(R u57 Z2067 57),Z2808⟩,⟨⟨Z417,Z3971,Z417,Z417⟩,Z1386,Z2297,(R Z3102 u122 122)⟩,⟨⟨(R u70 Z677 70),Z4048,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1535,(R u112 Z2472 112),Z3386⟩,⟨⟨(R Z949 u115 115),Z4149,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u100 Z1833 100),Z2688,Z3710⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3910,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 Z1246 121),(R u121 Z2107 121),Z2846⟩,⟨⟨Z474,Z3987,Z474,Z474⟩,(R (R Z1426 u76 76) u96 96),Z2334,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z729 71),Z4068,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,(R u121 Z2519 121),Z3477⟩,⟨Z1019,Z1880,Z2729,Z3749⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3932,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1301,(R Z2167 u122 122),Z2908⟩,⟨⟨Z550,Z4010,Z550,Z550⟩,Z1468,(R u112 Z2368 112),(R u64 Z3268 64)⟩,⟨⟨(R u65 Z828 65),Z4089,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1661,Z2577,Z3568⟩,⟨(R u6 Z1063 6),(R u70 Z1940 70),Z2762,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1127 7),(R u71 Z2002 71),Z2793⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3953 u96 96),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1374,Z2233,(R u121 Z3029 121)⟩,⟨⟨(R u6 Z650 6),Z4033,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1505,(R u112 Z2416 112),Z3339⟩,⟨⟨Z897,Z4127,Z897,Z897⟩,(R u100 Z1733 100),(R u51 Z2651 51),Z3620⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,Z1202,(R u57 Z2076 57),(R u51 Z2817 51)⟩,⟨⟨Z428,Z3975,Z428,Z428⟩,Z1390,Z2302,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z697 7),Z4053,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1539,(R (R u112 Z2485 112) u128 128),Z3410⟩,⟨⟨Z955,Z4158,Z955,Z955⟩,(R u100 Z1842 100),(R u100 Z2692 100),Z3716⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3914 u96 96),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u121 Z1255 121),Z2122,(R Z2855 u115 115)⟩,⟨⟨Z484,Z3993,Z484,Z484⟩,Z1450,(R Z2353 u48 48),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z745,Z4074,Z745,Z745⟩,(R Z1582 u96 96),(R u121 Z2532 121),Z3508⟩,⟨Z1032,Z1886,(R Z2750 u125 125),Z3776⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3936,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1318 u122 122),Z2175,(R u57 Z2923 57)⟩,⟨⟨Z584,Z4014,Z584,Z584⟩,(R Z1479 u125 125),Z2374,(R u64 Z3275 64)⟩,⟨⟨Z849,(R Z4095 u96 96),Z849,Z849⟩,(R u65 Z1679 65),(R Z2589 u122 122),Z3574⟩,⟨Z1079,(R u70 Z1947 70),Z2770,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),Z2011,Z2800⟩,⟨⟨Z391,Z3959,Z391,Z391⟩,Z1378,(R u112 (R u100 Z2254 100) 112),(R Z3050 u115 115)⟩,⟨⟨(R u70 Z661 70),Z4038,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1516,Z2424,Z3372⟩,⟨⟨Z903,Z4131,Z903,Z903⟩,(R u51 Z1758 51),Z2658,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1223 57),(R u57 Z2083 57),Z2821⟩,⟨⟨Z437,(R Z3979 u76 76),Z437,Z437⟩,Z1394,Z2315,(R u57 Z3117 57)⟩,⟨⟨Z709,Z4059,Z709,Z709⟩,Z1546,(R u57 (R u51 Z2490 51) 57),Z3433⟩,⟨⟨Z977,Z4162,Z977,Z977⟩,(R u100 Z1850 100),Z2703,Z3722⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3920,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1269,(R Z2138 u58 58),Z2882⟩,⟨⟨Z493,Z3997,Z493,Z493⟩,Z1454,(R u112 Z2359 112),Z3257⟩,⟨⟨Z792,Z4079,Z792,Z792⟩,Z1589,Z2557,Z3517⟩,⟨Z1041,Z1895,Z2754,Z3783⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3941,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1322,(R Z2193 u59 59),(R u57 Z2927 57)⟩,⟨⟨Z599,(R Z4018 u76 76),Z599,Z599⟩,Z1483,Z2394,Z3317⟩,⟨⟨Z863,(R Z4100 u96 96),Z863,Z863⟩,Z1693,(R u51 Z2604 51),Z3579⟩,⟨(R u70 Z1093 70),Z1958,Z2780,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3876,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1152 71),(R u112 (R u100 Z2048 100) 112),Z2804⟩,⟨⟨(R u65 Z403 65),Z3965,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1382,(R u112 Z2261 112),Z3088⟩,⟨⟨(R u70 Z670 70),Z4044,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1528 u96 96),(R u112 Z2462 112),Z3380⟩,⟨⟨(R u51 Z916 51),Z4137,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u100 Z1773 100),Z2684,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3906,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1231 57),(R u121 Z2100 121),Z2835⟩,⟨⟨Z457,Z3983,Z457,Z457⟩,Z1410,(R Z2326 u125 125),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z721 71),Z4063,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1558,(R u57 (R u51 Z2502 51) 57),Z3454⟩,⟨⟨Z1001,Z4166,Z1001,Z1001⟩,Z1866,Z2710,Z3737⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3926,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1294 u58 58),(R Z2143 u58 58),Z2891⟩,⟨⟨(R Z522 u76 76),Z4006,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1460,Z2363,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u1 Z806 1),Z4085,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1640,(R Z2566 u58 58),Z3531⟩,⟨(R Z1051 u69 69),(R u6 Z1912 6),Z2758,Z3789⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3945,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1346 u59 59),Z2217,(R u121 Z2937 121)⟩,⟨⟨Z612,(R Z4023 u76 76),Z612,Z612⟩,Z1488,Z2399,Z3321⟩,⟨⟨Z876,Z4116,Z876,Z876⟩,Z1710,(R (R u51 Z2616 51) u59 59),Z3594⟩,⟨(R u70 Z1100 70),(R u7 Z1977 7),Z2784,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1113 7),(R u71 Z1997 71),Z2790⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3950,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1370,Z2223,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z627 u69 69),(R Z4030 u76 76),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1494,(R u112 Z2413 112),Z3333⟩,⟨⟨Z889,Z4122,Z889,Z889⟩,Z1725,Z2647,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3881,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1181,(R u57 Z2070 57),(R u51 Z2811 51)⟩,⟨⟨Z421,Z3972,Z421,Z421⟩,Z1387,Z2299,(R Z3103 u128 128)⟩,⟨⟨(R u70 Z679 70),Z4049,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1536,(R (R u112 Z2482 112) u128 128),Z3388⟩,⟨⟨(R Z950 u115 115),Z4150,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u100 Z1836 100),(R u100 Z2689 100),Z3712⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3911,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1249 121),(R u121 Z2109 121),Z2847⟩,⟨⟨Z478,Z3988,Z478,Z478⟩,Z1428,Z2335,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z730 71),Z4070,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1578,(R u121 Z2522 121),Z3488⟩,⟨Z1022,Z1881,Z2742,Z3756⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3933,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1306,(R Z2168 u122 122),(R Z2909 u128 128)⟩,⟨⟨Z551,Z4011,Z551,Z551⟩,(R Z1476 u125 125),(R u112 Z2369 112),(R u64 Z3269 64)⟩,⟨⟨Z840,(R Z4091 u96 96),Z840,Z840⟩,(R u65 Z1670 65),Z2579,Z3569⟩,⟨(R u6 Z1071 6),(R u70 Z1941 70),Z2764,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1129 7),(R u71 Z2003 71),Z2794⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3954 u96 96),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1375,Z2239,(R u121 Z3037 121)⟩,⟨⟨(R u6 Z651 6),Z4034,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1512,(R u112 Z2418 112),Z3341⟩,⟨⟨Z898,Z4128,Z898,Z898⟩,Z1736,(R u51 Z2652 51),Z3627⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3897,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1210 u96 96),(R u57 Z2078 57),(R u51 Z2818 51)⟩,⟨⟨Z431,Z3976,Z431,Z431⟩,Z1391,Z2304,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z703 7),Z4054,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1540,(R (R u112 Z2486 112) u128 128),Z3415⟩,⟨⟨Z973,Z4159,Z973,Z973⟩,(R u100 Z1847 100),(R u100 Z2693 100),Z3718⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3917,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1260 121),Z2126,(R Z2857 u115 115)⟩,⟨⟨Z486,Z3994,Z486,Z486⟩,Z1451,(R u112 Z2356 112),Z3211⟩,⟨⟨Z751,Z4075,Z751,Z751⟩,(R Z1583 u96 96),(R Z2537 u115 115),Z3509⟩,⟨Z1034,Z1889,(R Z2751 u125 125),Z3778⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3937,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1319 u122 122),Z2179,(R u57 Z2924 57)⟩,⟨⟨Z586,(R Z4015 u76 76),Z586,Z586⟩,(R Z1480 u125 125),Z2380,(R u64 Z3277 64)⟩,⟨⟨Z854,(R Z4097 u96 96),Z854,Z854⟩,(R u65 Z1684 65),(R Z2591 u122 122),Z3575⟩,⟨(R u70 Z1086 70),(R u70 Z1949 70),Z2771,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),(R (R Z2033 u36 36) u48 48),Z2801⟩,⟨⟨(R u65 Z396 65),Z3960,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1379,(R u112 Z2255 112),Z3052⟩,⟨⟨(R u70 Z664 70),Z4039,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1517,Z2425,Z3373⟩,⟨⟨(R u51 Z905 51),Z4133,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u51 Z1760 51),Z2660,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1225 57),(R u121 Z2093 121),(R u51 Z2823 51)⟩,⟨⟨Z440,(R Z3980 u76 76),Z440,Z440⟩,Z1395,Z2317,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z714 71),Z4060,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1547,(R u57 Z2493 57),Z3437⟩,⟨⟨Z988,Z4163,Z988,Z988⟩,(R u100 Z1851 100),Z2704,Z3724⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3921,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1291 u58 58),(R Z2140 u58 58),Z2886⟩,⟨⟨Z496,Z3998,Z496,Z496⟩,Z1455,Z2360,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u1 Z795 1),Z4080,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1590,(R Z2562 u58 58),Z3521⟩,⟨Z1043,(R Z1900 u69 69),Z2755,Z3784⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3942,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1336,(R Z2194 u59 59),(R u57 Z2928 57)⟩,⟨⟨(R Z602 u5 5),(R (R Z4019 u76 76) u96 96),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1484,Z2395,Z3318⟩,⟨⟨Z866,(R Z4101 u96 96),Z866,Z866⟩,Z1698,(R u51 Z2610 51),Z3589⟩,⟨(R u70 Z1095 70),(R u7 Z1971 7),Z2781,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3877,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1153 71),(R u112 Z2051 112),Z2805⟩,⟨⟨(R u65 Z405 65),Z3966,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1383,(R u100 Z2263 100),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u70 Z673 70),Z4045,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1531 u96 96),(R u112 Z2463 112),Z3382⟩,⟨⟨Z926,Z4138,Z926,Z926⟩,(R Z1798 u115 115),(R u100 Z2685 100),Z3690⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R u57 Z1232 57),(R u121 Z2102 121),Z2836⟩,⟨⟨Z466,Z3984,Z466,Z466⟩,Z1416,(R Z2327 u125 125),Z3158⟩,⟨⟨(R u71 Z723 71),(R Z4064 u96 96),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1571,(R u57 (R u51 Z2503 51) 57),Z3458⟩,⟨⟨Z1003,Z4167,Z1003,Z1003⟩,Z1869,Z2721,Z3738⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3929,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1295 u58 58),Z2161,Z2897⟩,⟨⟨(R Z525 u76 76),Z4007,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1462,Z2365,(R Z3263 u125 125)⟩,⟨⟨Z814,Z4086,Z814,Z814⟩,(R u1 Z1644 1),Z2568,Z3563⟩,⟨(R Z1053 u69 69),(R u6 Z1923 6),Z2759,Z3791⟩⟩,⟨⟨⟨Z315,Z3946,Z315,Z315⟩,(R Z1347 u59 59),Z2218,(R u121 Z2938 121)⟩,⟨⟨Z616,(R Z4025 u76 76),Z616,Z616⟩,Z1490,(R u112 Z2409 112),Z3325⟩,⟨⟨Z880,Z4118,Z880,Z880⟩,(R Z1716 u36 36),(R u51 Z2617 51),Z3595⟩,⟨(R u70 Z1102 70),(R u7 Z1978 7),Z2785,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1120 7),(R u71 Z1999 71),Z2791⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3951,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1371,Z2226,(R u121 Z3026 121)⟩,⟨⟨(R Z628 u69 69),(R Z4031 u76 76),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1496,(R u112 Z2414 112),Z3335⟩,⟨⟨Z892,Z4123,Z892,Z892⟩,(R u100 Z1730 100),(R u51 Z2648 51),Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3882,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1193,(R u57 Z2072 57),(R u51 Z2812 51)⟩,⟨⟨Z424,Z3973,Z424,Z424⟩,Z1388,Z2300,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z686,(R Z4050 u96 96),Z686,Z686⟩,Z1537,(R u112 Z2483 112),Z3390⟩,⟨⟨Z951,Z4151,Z951,Z951⟩,(R u100 Z1837 100),(R u100 Z2690 100),Z3713⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3912,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1251 121),Z2112,(R Z2853 u115 115)⟩,⟨⟨Z480,(R Z3989 u96 96),Z480,Z480⟩,Z1439,Z2336,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z732 71),Z4072,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1579,(R u121 Z2523 121),Z3489⟩,⟨(R Z1025 u5 5),Z1883,(R Z2747 u125 125),Z3763⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3934,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1312,(R Z2169 u122 122),(R Z2910 u128 128)⟩,⟨⟨Z553,Z4012,Z553,Z553⟩,(R Z1477 u125 125),(R u112 Z2371 112),(R u64 Z3271 64)⟩,⟨⟨Z845,(R Z4092 u96 96),Z845,Z845⟩,(R u65 Z1673 65),Z2583,Z3570⟩,⟨(R u6 Z1076 6),(R u70 Z1944 70),Z2765,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1130 7),(R u71 Z2004 71),Z2796⟩,⟨⟨Z368,Z3957,Z368,Z368⟩,Z1376,(R u112 Z2250 112),(R u121 Z3038 121)⟩,⟨⟨(R u6 Z653 6),(R Z4035 u96 96),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1513,Z2420,Z3351⟩,⟨⟨Z900,Z4129,Z900,Z900⟩,Z1744,(R u51 Z2654 51),Z3629⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3898,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1216,(R u57 Z2080 57),(R u51 Z2819 51)⟩,⟨⟨Z433,Z3977,Z433,Z433⟩,Z1392,Z2311,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z704 7),Z4056,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1541,(R (R u112 Z2487 112) u128 128),Z3424⟩,⟨⟨Z975,Z4160,Z975,Z975⟩,(R u100 Z1848 100),(R Z2695 u115 115),Z3719⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3918,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1261 121),Z2128,(R Z2858 u115 115)⟩,⟨⟨Z487,Z3995,Z487,Z487⟩,Z1452,(R u112 Z2357 112),(R Z3237 u59 59)⟩,⟨⟨(R Z763 u48 48),Z4076,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1584 u96 96),Z2541,Z3512⟩,⟨Z1037,Z1890,(R Z2752 u125 125),Z3780⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3938,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1320 u122 122),Z2185,(R u57 Z2925 57)⟩,⟨⟨Z590,(R Z4016 u76 76),Z590,Z590⟩,Z1481,Z2382,(R u64 Z3279 64)⟩,⟨⟨Z858,(R Z4098 u96 96),Z858,Z858⟩,(R u65 Z1685 65),(R Z2592 u122 122),Z3577⟩,⟨(R u70 Z1089 70),(R u70 Z1950 70),Z2777,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1146 71),(R u112 (R u100 Z2042 100) 112),Z2802⟩,⟨⟨(R u65 Z399 65),Z3961,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1380,(R u100 Z2257 100),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u70 Z667 70),Z4041,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1525,Z2427,Z3375⟩,⟨⟨(R u51 Z907 51),Z4135,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u51 Z1763 51),Z2662,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3904 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1226 57),(R u121 Z2096 121),Z2830⟩,⟨⟨Z442,Z3981,Z442,Z442⟩,Z1403,(R Z2323 u125 125),(R u57 Z3122 57)⟩,⟨⟨(R u71 Z717 71),Z4061,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1549,(R u57 Z2497 57),Z3439⟩,⟨⟨Z994,Z4164,Z994,Z994⟩,Z1852,Z2706,Z3733⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3922,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1292 u58 58),(R Z2141 u58 58),Z2888⟩,⟨⟨Z519,Z4002,Z519,Z519⟩,Z1456,Z2361,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u1 Z798 1),Z4081,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u64 Z1591 64),(R Z2563 u58 58),Z3522⟩,⟨Z1045,(R Z1901 u69 69),Z2756,Z3786⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3943 u76 76),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1344 u59 59),(R Z2195 u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z609,(R Z4021 u76 76),Z609,Z609⟩,Z1485,Z2396,Z3319⟩,⟨⟨Z868,Z4113,Z868,Z868⟩,Z1699,(R u51 Z2613 51),Z3591⟩,⟨(R u70 Z1097 70),(R u7 Z1973 7),Z2782,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3878,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1155 71),(R u112 (R u100 Z2054 100) 112),Z2806⟩,⟨⟨(R u65 Z411 65),Z3969,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1384,(R u112 (R u100 Z2266 100) 112),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u70 Z674 70),Z4046,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1533 u96 96),(R u112 Z2466 112),Z3384⟩,⟨⟨Z929,Z4139,Z929,Z929⟩,(R u100 Z1828 100),Z2686,Z3707⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3908,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u57 Z1234 57),(R u121 Z2104 121),Z2840⟩,⟨⟨(R Z468 u76 76),Z3985,(R Z468 u76 76),(R Z468 u76 76)⟩,(R (R Z1422 u76 76) u96 96),(R Z2328 u125 125),(R u64 Z3172 64)⟩,⟨⟨(R u71 Z726 71),Z4066,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,(R u57 Z2505 57),Z3467⟩,⟨Z1004,(R Z1874 u5 5),Z2722,Z3739⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3930,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1296,(R Z2164 u122 122),(R Z2906 u128 128)⟩,⟨⟨Z545,Z4008,Z545,Z545⟩,Z1465,(R u112 Z2366 112),(R u64 Z3265 64)⟩,⟨⟨(R u65 Z821 65),Z4087,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1647 1),Z2570,Z3564⟩,⟨Z1057,(R u6 Z1925 6),Z2760,Z3792⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3947,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1348 u59 59),Z2219,(R u121 Z2942 121)⟩,⟨⟨Z618,(R Z4027 u76 76),Z618,Z618⟩,Z1491,(R u112 Z2410 112),Z3327⟩,⟨⟨Z882,Z4119,Z882,Z882⟩,(R u100 Z1720 100),(R (R u51 Z2618 51) u59 59),Z3596⟩,⟨(R u70 Z1103 70),(R u71 Z1988 71),Z2786,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1122 7),(R u71 Z2000 71),Z2792⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3952,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1372,Z2227,(R u121 Z3028 121)⟩,⟨⟨Z633,Z4032,Z633,Z633⟩,Z1497,(R u112 Z2415 112),Z3337⟩,⟨⟨Z894,Z4125,Z894,Z894⟩,(R u100 Z1731 100),(R u51 Z2649 51),Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3883,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1196,(R u57 Z2074 57),(R u51 Z2813 51)⟩,⟨⟨Z425,Z3974,Z425,Z425⟩,Z1389,Z2301,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z695 7),Z4052,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1538,(R (R u112 Z2484 112) u128 128),Z3408⟩,⟨⟨Z954,Z4152,Z954,Z954⟩,(R u100 Z1839 100),Z2691,Z3715⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3913 u96 96),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1252 121),Z2117,(R Z2854 u115 115)⟩,⟨⟨Z481,(R Z3990 u96 96),Z481,Z481⟩,Z1445,Z2348,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z739,Z4073,Z739,Z739⟩,(R Z1581 u96 96),(R u121 Z2531 121),Z3491⟩,⟨(R Z1027 u5 5),Z1884,(R Z2748 u125 125),Z3775⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3935,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1317 u122 122),Z2170,(R Z2911 u128 128)⟩,⟨⟨Z580,Z4013,Z580,Z580⟩,(R Z1478 u125 125),Z2372,(R u64 Z3273 64)⟩,⟨⟨Z847,(R Z4093 u96 96),Z847,Z847⟩,(R u65 Z1676 65),(R Z2588 u122 122),Z3572⟩,⟨(R u6 Z1077 6),(R u70 Z1946 70),Z2766,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1139 71),Z2005,Z2797⟩,⟨⟨(R u1 Z370 1),Z3958,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1377,Z2252,(R u121 Z3041 121)⟩,⟨⟨Z656,Z4037,Z656,Z656⟩,Z1514,Z2422,Z3352⟩,⟨⟨(R u51 Z902 51),Z4130,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1746,(R u51 Z2656 51),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3900,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1220 57),(R u57 Z2081 57),Z2820⟩,⟨⟨Z434,Z3978,Z434,Z434⟩,Z1393,Z2313,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z706 7),Z4058,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1545,Z2488,Z3427⟩,⟨⟨Z976,Z4161,Z976,Z976⟩,(R u100 Z1849 100),Z2700,Z3721⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3919,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1263,Z2135,Z2859⟩,⟨⟨Z490,Z3996,Z490,Z490⟩,Z1453,(R u112 Z2358 112),Z3256⟩,⟨⟨(R (R Z786 u76 76) u96 96),(R Z4077 u96 96),(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,(R Z1585 u96 96),Z2554,Z3515⟩,⟨Z1039,Z1892,Z2753,Z3782⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3940,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1321 u122 122),(R Z2191 u59 59),(R u57 Z2926 57)⟩,⟨⟨Z596,(R Z4017 u76 76),Z596,Z596⟩,Z1482,Z2393,(R u64 Z3282 64)⟩,⟨⟨Z860,(R Z4099 u96 96),Z860,Z860⟩,Z1687,(R Z2593 u122 122),Z3578⟩,⟨(R u70 Z1091 70),(R u70 Z1951 70),Z2779,Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R u71 Z1150 71),(R u112 Z2045 112),Z2803⟩,⟨⟨(R u65 Z402 65),Z3962,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1381,(R u112 (R u100 Z2260 100) 112),Z3087⟩,⟨⟨(R u70 Z668 70),Z4043,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1526,Z2434,Z3378⟩,⟨⟨(R u51 Z913 51),Z4136,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1768 u36 36),Z2665,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3905,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1229 57),(R u121 Z2098 121),Z2834⟩,⟨⟨Z454,Z3982,Z454,Z454⟩,Z1405,(R Z2325 u125 125),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z720 71),Z4062,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1550,(R u57 (R u51 Z2499 51) 57),Z3445⟩,⟨⟨Z1000,Z4165,Z1000,Z1000⟩,Z1860,Z2707,Z3735⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3925,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1293 u58 58),(R Z2142 u58 58),Z2889⟩,⟨⟨(R Z521 u76 76),Z4005,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1457,Z2362,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u1 Z804 1),Z4083,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1608,(R Z2565 u58 58),Z3524⟩,⟨Z1048,(R Z1902 u69 69),Z2757,Z3787⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3944 u76 76),(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1345 u59 59),(R Z2196 u59 59),(R u121 Z2936 121)⟩,⟨⟨Z610,(R Z4022 u76 76),Z610,Z610⟩,Z1487,Z2398,Z3320⟩,⟨⟨Z875,Z4114,Z875,Z875⟩,Z1701,(R (R u51 Z2615 51) u59 59),Z3593⟩,⟨(R u70 Z1099 70),(R u7 Z1974 7),Z2783,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3879,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1156 71),Z2064,(R u51 Z2807 51)⟩,⟨⟨(R u65 Z412 65),Z3970,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1385,Z2276,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u70 Z676 70),Z4047,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,(R u112 Z2468 112),Z3385⟩,⟨⟨(R Z947 u115 115),Z4148,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u100 Z1831 100),(R u100 Z2687 100),Z3708⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3909,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u57 Z1235 57),(R u121 Z2106 121),Z2841⟩,⟨⟨(R Z469 u76 76),Z3986,(R Z469 u76 76),(R Z469 u76 76)⟩,(R (R Z1424 u76 76) u96 96),Z2329,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z727 71),Z4067,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1575,(R u57 Z2506 57),Z3470⟩,⟨Z1013,(R Z1876 u5 5),Z2725,Z3741⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3931,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1298,(R Z2166 u122 122),(R Z2907 u128 128)⟩,⟨⟨Z548,Z4009,Z548,Z548⟩,Z1466,(R u112 Z2367 112),(R u64 Z3266 64)⟩,⟨⟨(R u65 Z824 65),Z4088,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1649 1),Z2571,Z3566⟩,⟨(R u6 Z1060 6),(R u70 Z1938 70),Z2761,Z3801⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3948,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1349,Z2221,(R u121 Z2943 121)⟩,⟨⟨Z622,(R Z4028 u76 76),Z622,Z622⟩,Z1492,(R u112 Z2411 112),Z3328⟩,⟨⟨Z884,Z4120,Z884,Z884⟩,(R u100 Z1721 100),(R (R u51 Z2619 51) u59 59),Z3598⟩,⟨Z1105,(R u71 Z1993 71),Z2787,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
