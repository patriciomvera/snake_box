import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2302602 : Store4 := (node (node (node (node (node (lf 286739) (lf 7315365933) (lf 8560262142083443769480) (lf 132507057873069)) (node (lf 118208171548823) (lf 30789681315860) (lf 123709085573321) (lf 811059)) (node (lf 14832607389) (lf 105565801250972) (lf 14899970250) (lf 3244331)) (node (lf 56628003266595) (lf 13356277955) (lf 57181181870116) (lf 117660227125306))) (node (node (lf 630813) (lf 3154468903) (lf 5167996997) (lf 69826438324303)) (node (lf 3246879176145877778452) (lf 3825655833) (lf 1810649) (lf 1153061708313116862)) (node (lf 14966579355) (lf 96111964126363120197550110) (lf 53332690001951) (lf 3162443)) (node (lf 819750800968704162) (lf 47834058006599) (lf 7584161895) (lf 1638472))) (node (node (lf 5570207763) (lf 1450033) (lf 15906611405) (lf 131407411994799)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 423386749323493398) (lf 3326211)) (node (lf 123705863938201) (lf 140200551833759) (lf 17114587351) (lf 3342701)) (node (lf 128104447385737) (lf 127008023109831) (lf 7047028777) (lf 1966192))) (node (node (lf 10537312403) (lf 132504104607919) (lf 16040714443) (lf 141303419363537)) (node (lf 1286173) (lf 104466222637210) (lf 5973286937) (lf 3195157)) (node (lf 93469629776035) (lf 141300197728417) (lf 123709622460577) (lf 109962437656616)) (node (lf 129205167038635) (lf 128107132035271) (lf 130307900137643) (lf 129205167038635)))) (node (node (node (lf 1597587) (lf 15906218155) (lf 1486230763086635074) (lf 131957301805228)) (node (lf 118209782145171) (lf 279253966913945622) (lf 132505178579145) (lf 69826438225983)) (node (lf 4228128799) (lf 35738356244511) (lf 1810525) (lf 3244337)) (node (lf 10847144907794660253730) (lf 1613893) (lf 495453140528414790) (lf 131953878499386))) (node (node (lf 1679517) (lf 7449600047) (lf 7315529805) (lf 110620845065368920025317422)) (node (lf 88520954929301) (lf 3825655849) (lf 1810629) (lf 141304358772929)) (node (lf 8191210140627843104918) (lf 140200686117051) (lf 69825364418591) (lf 3178833)) (node (lf 1035927981531652258) (lf 56630687948871) (lf 7584161895) (lf 131955757547606))) (node (node (lf 3025491222364862709779) (lf 35737416605737) (lf 6376005711) (lf 140203773452463)) (node (lf 32437539397651) (lf 101717040758936) (lf 122060287959238) (lf 3178765)) (node (lf 1008894837821505688) (lf 1581121) (lf 140202699579599) (lf 3252619)) (node (lf 8560118005452542083208) (lf 1035945575865450695) (lf 132506789159081) (lf 8560118005452542083208))) (node (node (lf 47830433718291) (lf 132504104607913) (lf 8781650092566125297862) (lf 132507057856721)) (node (lf 4093911069) (lf 1548349) (lf 123709622509769) (lf 3227927)) (node (lf 3020234789) (lf 9445602264933595545776) (lf 9445746397716005191840) (lf 128654135607336)) (node (lf 129205167022243) (lf 128106595147913) (lf 1071986469458493610) (lf 129205167022243)))) (node (node (node (lf 40134926082057) (lf 12684992677) (lf 129206375243971) (lf 62129856929839)) (node (lf 963870386017198226) (lf 104465954168998) (lf 1080978823360118984) (lf 141304358887647)) (node (lf 6375596055) (lf 69823350956079) (lf 15101304989) (lf 3350935)) (node (lf 127004935774371) (lf 1459208065542299714) (lf 131407277777095) (lf 123158187999296))) (node (node (lf 1433759) (lf 16040468655) (lf 14027432139) (lf 132507192090799)) (node (lf 119307817394327) (lf 3825541145) (lf 120960776175764) (lf 141304291655872)) (node (lf 53330676293657) (lf 140200686117039) (lf 17114603743) (lf 3277139)) (node (lf 3837174995301750325256) (lf 118210990497987) (lf 925801) (lf 131956428636256))) (node (node (lf 84672462880915) (lf 11215908654132681343016) (lf 7449731143) (lf 62129856946225)) (node (lf 102814874558611) (lf 279256166205636650) (lf 122060220711062) (lf 3293453)) (node (lf 2617548835) (lf 292768064398032928) (lf 436900847076180048) (lf 109961363914776)) (node (lf 58827831861283) (lf 3837319128084159971396) (lf 131957033337000) (lf 58827831861283))) (node (node (lf 47832447049751) (lf 483379) (lf 53331750395977) (lf 141303419314353)) (node (lf 6241624093) (lf 4362575917) (lf 15101272217) (lf 3277083)) (node (lf 95119098552483) (lf 9445602263833815416992) (lf 843875) (lf 105565330604086)) (node (lf 1053944579064422562) (lf 128106595131529) (lf 7584194667) (lf 1053944579064422562)))) (node (node (node (lf 11275534473) (lf 1433647) (lf 15772278987) (lf 69826572574767)) (node (lf 18143619768341) (lf 104465886920854) (lf 5839151171) (lf 140754603065566)) (node (lf 12819112095) (lf 69823216705583) (lf 15101304989) (lf 3342661)) (node (lf 100617059360931) (lf 112163609419970) (lf 1071984270166769830) (lf 117661166649416))) (node (node (lf 1204243) (lf 12819226791) (lf 14027432133) (lf 140203907735759)) (node (lf 101715094446217) (lf 4362543145) (lf 47834326425623) (lf 3195139)) (node (lf 106113677910169) (lf 140200551866551) (lf 123710025162911) (lf 3277151)) (node (lf 128104984289447) (lf 127008023060679) (lf 860201) (lf 1884262))) (node (node (lf 1946361877) (lf 97318524526761) (lf 14966989007) (lf 508966138500743216)) (node (lf 10671579283) (lf 105016045559963) (lf 5973401673) (lf 3244303)) (node (lf 6644097059) (lf 141300197744817) (lf 436899747296051232) (lf 1245208)) (node (lf 102816082665643) (lf 3837319128084159954952) (lf 495455339820105770) (lf 102816082665643))) (node (node (lf 87421443301523) (lf 3691405347) (lf 12396644407632502292552) (lf 9445818464107209818288)) (node (lf 14832345243) (lf 106115557187741) (lf 14967087307) (lf 3211559)) (node (lf 1368103) (lf 5570601027) (lf 7181492323) (lf 128655075131446)) (node (lf 3288703013) (lf 8560262142083443769540) (lf 7584194637) (lf 3288703013))))) (node (node (node (node (lf 548899) (lf 11879686315) (lf 8560262142083443753096) (lf 131957302051020)) (node (lf 118209782161559) (lf 32989107224596) (lf 132505178595529) (lf 679987)) (node (lf 8117414157133615939732) (lf 1564735) (lf 14899970202) (lf 3309867)) (node (lf 56628540137507) (lf 13624713411) (lf 59380607778852) (lf 123157785346106))) (node (node (lf 630829) (lf 4228243499) (lf 7315497035) (lf 69826438324271)) (node (lf 3246879172297385738248) (lf 466999) (lf 14832836757) (lf 140203706269886)) (node (lf 12819095703) (lf 106115691405495) (lf 69825498701903) (lf 3195211)) (node (lf 1035923583082487970) (lf 56630151028807) (lf 860263) (lf 123159664394326))) (node (node (lf 1812127763) (lf 35737416622121) (lf 8707854109071898132676) (lf 140203773485263)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 423386199232135190) (lf 3350935)) (node (lf 123708011454621) (lf 7084410014100092207262) (lf 14967038111) (lf 3285391)) (node (lf 6789194545579406164104) (lf 963883583378350274) (lf 132506789404873) (lf 139654083887216))) (node (node (lf 10537345173) (lf 106114751766697) (lf 14966972615) (lf 141303419363505)) (node (lf 2214830107) (lf 855787295844155546) (lf 15101272279) (lf 3227925)) (node (lf 1351717) (lf 141300197695665) (lf 141302345441441) (lf 117659019165736)) (node (lf 102816082649251) (lf 114912455614601) (lf 131407411765419) (lf 102816082649251)))) (node (node (node (lf 1597603) (lf 11879686309) (lf 13893214411) (lf 1957999)) (node (lf 118209782210711) (lf 252231819058266134) (lf 132506252353741) (lf 8523726942)) (node (lf 6375612447) (lf 69823350956091) (lf 191321264979996) (lf 3309873)) (node (lf 10847144912193109418018) (lf 4899512387) (lf 495453140528414758) (lf 1523770))) (node (node (lf 1679533) (lf 11879702699) (lf 6241755205) (lf 132507192090855)) (node (lf 84122774184073) (lf 4362543145) (lf 14832672917) (lf 141303419248833)) (node (lf 1318945) (lf 106115691372719) (lf 12913153249393488019486) (lf 3211601)) (node (lf 1384489) (lf 12027664488512367419458) (lf 62129454243913) (lf 1753174))) (node (node (lf 10134659219) (lf 62125695672361) (lf 7449747535) (lf 8855513644349823500462)) (node (lf 1270031589472165906) (lf 105565532782744) (lf 122060287959190) (lf 3195149)) (node (lf 1008911880453079196) (lf 35738356162593) (lf 140202699579551) (lf 3187075)) (node (lf 8560118009301034123400) (lf 1035945575865442498) (lf 131957033582792) (lf 8560118009301034123400))) (node (node (lf 47830836387863) (lf 864788446912544936) (lf 1712209) (lf 141303419347153)) (node (lf 6241394717) (lf 4362575931) (lf 123709622509721) (lf 3277079)) (node (lf 3020234789) (lf 9445602264933595545760) (lf 9445746397716005126304) (lf 131952670539816)) (node (lf 837765199746654370) (lf 128107132035269) (lf 129758144315562) (lf 837765199746654370)))) (node (node (node (lf 145138219417609) (lf 15906218149) (lf 15772262603) (lf 69826572574823)) (node (lf 963870386419859607) (lf 104465954168982) (lf 1080987069898670284) (lf 141304358887615)) (node (lf 6375858207) (lf 69823350956063) (lf 1810637) (lf 3178821)) (node (lf 100617059377319) (lf 13490495683) (lf 128108608413863) (lf 126456722931776))) (node (node (lf 1695903) (lf 11745452199) (lf 13758980293) (lf 140203907735783)) (node (lf 119309428007063) (lf 466985) (lf 1761367) (lf 141303352131776)) (node (lf 10625612834976808796184) (lf 140200686117023) (lf 15101321375) (lf 3342675)) (node (lf 3837174995301750308872) (lf 127007083520195) (lf 7584161865) (lf 1835104))) (node (node (lf 1220629) (lf 11216124826914795126824) (lf 7449862223) (lf 508967238281003088)) (node (lf 10537361555) (lf 279256166205636634) (lf 1777753) (lf 3326221)) (node (lf 2885984291) (lf 292766964886405152) (lf 436900847076180000) (lf 117657945423896)) (node (lf 10994520702001000833058) (lf 3837283095438648967176) (lf 1925227) (lf 10994520702001000833058))) (node (node (lf 10256632915856673923090) (lf 417827) (lf 62127843418185) (lf 9445818464107210014928)) (node (lf 10805813403) (lf 4362575901) (lf 14564270233) (lf 3178785)) (node (lf 11275640994) (lf 1597507) (lf 876643) (lf 117659958689846)) (node (lf 1417261) (lf 128107668971721) (lf 62129722712141) (lf 1417261)))) (node (node (node (lf 13423018121) (lf 3288719399) (lf 15772246211) (lf 69826438324327)) (node (lf 13745439023113) (lf 1515577) (lf 5839151123) (lf 140754603065534)) (node (lf 14966595743) (lf 69823216705567) (lf 1826911) (lf 3162439)) (node (lf 127005338427555) (lf 1630279) (lf 127558852591782) (lf 123158724870216))) (node (node (lf 1543675923) (lf 16040452263) (lf 15906513101) (lf 140203907735727)) (node (lf 6789122479188201341064) (lf 3825541145) (lf 52232641372183) (lf 3219847)) (node (lf 123705863954585) (lf 140200551866543) (lf 140202833862863) (lf 3318163)) (node (lf 128105521160359) (lf 118211393151171) (lf 7047028777) (lf 131957099724906))) (node (node (lf 1243008891927830546) (lf 132503030849709) (lf 16040730831) (lf 141303419363565)) (node (lf 12550660251) (lf 103916399583387) (lf 5973401625) (lf 3260687)) (node (lf 11208532131) (lf 141300197744801) (lf 123710025179297) (lf 100066832859176)) (node (lf 129204361732267) (lf 128106595147973) (lf 486447590205374506) (lf 129204361732267))) (node (node (lf 100615582834835) (lf 4093943829) (lf 12396716465226540220488) (lf 9445818464106941382832)) (node (lf 10805813397) (lf 105565801365676) (lf 14967087259) (lf 3227943)) (node (lf 56627600613411) (lf 5570617411) (lf 6913024035) (lf 131953610063926)) (node (lf 4094042157) (lf 7969930299079227113608) (lf 7584194605) (lf 4094042157))))) (node (node (node (node (lf 141841429446674) (lf 11611234469) (lf 1663051) (lf 131957302050988)) (node (lf 100615985488019) (lf 1499191) (lf 132506252353743) (lf 6577340466)) (node (lf 1302559) (lf 35738356244535) (lf 14765605018) (lf 3178801)) (node (lf 56628540203047) (lf 13624729795) (lf 1892455) (lf 126456320278586))) (node (node (lf 147339658756124) (lf 4228243495) (lf 5436448837) (lf 69826438291535)) (node (lf 3246879176145877778440) (lf 35737953558553) (lf 1777861) (lf 141304358904033)) (node (lf 14966579351) (lf 106115691405487) (lf 69825498701855) (lf 3244363)) (node (lf 1035927981128999074) (lf 56630687899719) (lf 7047274569) (lf 126458199326806))) (node (node (lf 5570224147) (lf 62125695688745) (lf 1695823) (lf 140203773485231)) (node (lf 7969822190145161560200) (lf 105565532897448) (lf 122610110881991) (lf 3178761)) (node (lf 123708011454617) (lf 9371810785588751483038) (lf 17114587343) (lf 3309935)) (node (lf 8560118009301034123428) (lf 1035941177416278210) (lf 132506789404841) (lf 2080894))) (node (node (lf 85772108734610) (lf 132503030833321) (lf 16040714439) (lf 132507191877809)) (node (lf 4093878299) (lf 103366643761306) (lf 14564384969) (lf 3277077)) (node (lf 2751766563) (lf 141300197695649) (lf 9445746397716005191888) (lf 123156577386536)) (node (lf 129204361715875) (lf 128107668906183) (lf 130857723322570) (lf 129204361715875)))) (node (node (node (lf 13020446866) (lf 12685025453) (lf 129206509478091) (lf 62129856929895)) (node (lf 819742003801809042) (lf 105015777091751) (lf 132506252353737) (lf 8523726910)) (node (lf 2080595991) (lf 35738356211743) (lf 1843421) (lf 3277117)) (node (lf 96218610196643) (lf 5167947843) (lf 468430992672604198) (lf 139650460008506))) (node (node (lf 13691617436) (lf 11879702695) (lf 7315497029) (lf 140203907735787)) (node (lf 101715094462613) (lf 4362543129) (lf 1810581) (lf 141304291786976)) (node (lf 53330676293663) (lf 106115691372703) (lf 15101321431) (lf 3342673)) (node (lf 3837174995301750325284) (lf 12027736546106405347394) (lf 7047274569) (lf 126458870415456))) (node (node (lf 10403094675) (lf 62126769446957) (lf 6375989323) (lf 9372026984762097385646)) (node (lf 102815008792731) (lf 1531963) (lf 118761685827734) (lf 3244301)) (node (lf 1008911880453079192) (lf 292768064666533936) (lf 9371954918370892693662) (lf 3219847)) (node (lf 8560118009301034107016) (lf 1646665) (lf 131957033582760) (lf 8560118009301034107016))) (node (node (lf 47832447000599) (lf 1080969475564880040) (lf 53331750412361) (lf 141303419347121)) (node (lf 4093878293) (lf 4094124077) (lf 119311441666201) (lf 3162395)) (node (lf 335909) (lf 9445602264933595480224) (lf 9445746397715736690848) (lf 1376296)) (node (lf 1053937981860438178) (lf 114912455598217) (lf 130857655943338) (lf 1053937981860438178)))) (node (node (node (lf 145140366901257) (lf 15906349229) (lf 13893198019) (lf 62129856897103)) (node (lf 963870386419851410) (lf 101167352037526) (lf 1080987069898670280) (lf 141304358756543)) (node (lf 10805829787) (lf 34638576148511) (lf 1810589) (lf 3195205)) (node (lf 127005338443943) (lf 13758931139) (lf 130857454854342) (lf 128655746220096))) (node (node (lf 1695919) (lf 12819226795) (lf 14832738507) (lf 132507192058063)) (node (lf 88520954912905) (lf 466969) (lf 52232641470535) (lf 3162371)) (node (lf 10625756950164884652056) (lf 105015911309487) (lf 123710025162959) (lf 3178845)) (node (lf 101716168335525) (lf 118211393167559) (lf 7584161833) (lf 128658296356966))) (node (node (lf 1677893651) (lf 11216124835161333678124) (lf 14027448523) (lf 508967238281003056)) (node (lf 12550643867) (lf 270248416591036442) (lf 53332287348809) (lf 3162383)) (node (lf 2886000675) (lf 141300197744829) (lf 436900847076114464) (lf 123155503644696)) (node (lf 10994736874783114616866) (lf 3837319124235667931144) (lf 61030076801067) (lf 10994736874783114616866))) (node (node (lf 10256777031044749778962) (lf 417811) (lf 62128917192781) (lf 9445818464107210014896)) (node (lf 10537361557) (lf 11658630518499585654812) (lf 123709622395033) (lf 3211553)) (node (lf 11544076450) (lf 4765294659) (lf 811075) (lf 123157516910646)) (node (lf 3020251173) (lf 119311039013001) (lf 7315742797) (lf 3020251173)))) (node (node (node (lf 13423149193) (lf 4228259887) (lf 1053955576194228418) (lf 61030076833871)) (node (lf 18143619768329) (lf 4362543159) (lf 1522263958621798418) (lf 140754602934462)) (node (lf 10671579287) (lf 69823216672815) (lf 53332690001999) (lf 3227975)) (node (lf 127005875298467) (lf 47833655337027) (lf 130857387475110) (lf 128656283091016))) (node (node (lf 1812111379) (lf 16040583343) (lf 14832738501) (lf 140203773485287)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 423386749323591750) (lf 3227907)) (node (lf 123708011454623) (lf 140200551866527) (lf 140202833862815) (lf 3195245)) (node (lf 128104447402121) (lf 127007486173379) (lf 7584161865) (lf 1917034))) (node (node (lf 86321931657363) (lf 106114751783081) (lf 13893198023) (lf 141303419363561)) (node (lf 12550627475) (lf 105015911211163) (lf 6510288969) (lf 3293455)) (node (lf 11476967587) (lf 141300197728441) (lf 123710025113761) (lf 102265856147496)) (node (lf 102815948431523) (lf 110514274869385) (lf 495454789460115498) (lf 102815948431523))) (node (node (lf 118207768879251) (lf 32989107339300) (lf 12396716473473078771788) (lf 9445818463007429755056)) (node (lf 12684894365) (lf 105565801365660) (lf 14832722075) (lf 3309863)) (node (lf 56628003282983) (lf 6644359235) (lf 59380608024644) (lf 1490998)) (node (lf 7315267629) (lf 8560226109437932765320) (lf 13429734148749316948012) (lf 7315267629))))) (node (node (node (node (lf 1335443) (lf 12684992683) (lf 58829040083011) (lf 130307833036972)) (node (lf 118208171532435) (lf 279253966913945638) (lf 123709085556937) (lf 2089087)) (node (lf 2214846487) (lf 35738356244527) (lf 14899822746) (lf 3211569)) (node (lf 10846928735012546469922) (lf 111063963566275) (lf 61029808136231) (lf 128655343566906))) (node (node (lf 1417373) (lf 7449468967) (lf 6241787981) (lf 69826438291503)) (node (lf 3246879176145877762056) (lf 4362543159) (lf 1777813) (lf 141304358904001)) (node (lf 14966841503) (lf 106115691405471) (lf 69825364418639) (lf 3342667)) (node (lf 1035927981531660455) (lf 56630687883331) (lf 7047274537) (lf 128657222615126))) (node (node (lf 5570256915) (lf 62126769446959) (lf 5436465227) (lf 140203773452495)) (node (lf 1269787) (lf 105565532897432) (lf 122609976533143) (lf 3227913)) (node (lf 864779649745649816) (lf 9371806279240076607646) (lf 17114587295) (lf 3342703)) (node (lf 8560081976655523119240) (lf 1035945575462789314) (lf 128108608430249) (lf 8560081976655523119240))) (node (node (lf 1237015) (lf 132504104607917) (lf 16040845519) (lf 141303419347177)) (node (lf 2214830101) (lf 104466155389082) (lf 14564384921) (lf 3162391)) (node (lf 303139) (lf 7121298999747529801888) (lf 8302034753247350751392) (lf 126455112319016)) (node (lf 129205167055019) (lf 119310502125705) (lf 130857723322538) (lf 129205167055019)))) (node (node (node (lf 1122313) (lf 15906250925) (lf 13758980291) (lf 69826572574827)) (node (lf 963857191877664914) (lf 105015777091735) (lf 1008921229322191048) (lf 8523595838)) (node (lf 4228112407) (lf 69823350956087) (lf 15101305037) (lf 3277119)) (node (lf 100616656707747) (lf 5167980613) (lf 495453140528185382) (lf 117660629778496))) (node (node (lf 148439304618014) (lf 12819243183) (lf 7315628109) (lf 132507192090831)) (node (lf 101715631349911) (lf 532537) (lf 1613973) (lf 141304291786944)) (node (lf 53330676293661) (lf 140200686117047) (lf 15101321423) (lf 3227987)) (node (lf 3837174991453258285064) (lf 113812943986883) (lf 7047274537) (lf 128657893703776))) (node (node (lf 10403111059) (lf 62126769446953) (lf 6375989319) (lf 1974385)) (node (lf 10671595675) (lf 2287666513556575436826) (lf 999917878962077846) (lf 3260685)) (node (lf 1008911880453062808) (lf 292768064666533920) (lf 1843297) (lf 100065759117336)) (node (lf 1400875) (lf 44535120437257) (lf 128108541313192) (lf 1400875))) (node (node (lf 47832446984211) (lf 450611) (lf 62128917192783) (lf 141303419314385)) (node (lf 6241361941) (lf 4094124061) (lf 15101272265) (lf 3244315)) (node (lf 368677) (lf 9445602264933327044768) (lf 9445746396616225063072) (lf 102266795671606)) (node (lf 1053944578930204834) (lf 128107668906181) (lf 1941613) (lf 1053944578930204834)))) (node (node (node (lf 110512261243017) (lf 8707709976289488486564) (lf 129206509461699) (lf 69826572574799)) (node (lf 1253401) (lf 855785096552431766) (lf 1080987069898653896) (lf 140203773386943)) (node (lf 10805829783) (lf 69823216705591) (lf 15101305037) (lf 3227973)) (node (lf 127005875314855) (lf 13758963909) (lf 130857454854310) (lf 1572928))) (node (node (lf 13825851550) (lf 16040452267) (lf 15906480331) (lf 132507192058031)) (node (lf 101715631349909) (lf 35737953443865) (lf 52232641470487) (lf 3187075)) (node (lf 10625756967207516225564) (lf 105015911309471) (lf 140202833862871) (lf 3277149)) (node (lf 128104447402149) (lf 127007486189767) (lf 860233) (lf 131956831289446))) (node (node (lf 1946329107) (lf 11216124835161333661736) (lf 14027448519) (lf 508967238012370992)) (node (lf 102815008776339) (lf 279255615845777434) (lf 6510288983) (lf 3211535)) (node (lf 3422871587) (lf 141300197744825) (lf 436900846807679008) (lf 126454038577176)) (node (lf 96218878664867) (lf 3837319128084159971336) (lf 495455339820105802) (lf 96218878664867))) (node (node (lf 10256777044239291965458) (lf 3959873587) (lf 62128917192777) (lf 8892402629997261095088)) (node (lf 12684861595) (lf 106115557187757) (lf 1008925627905540248) (lf 3277089)) (node (lf 11544101029) (lf 5033730115) (lf 811043) (lf 126456051843126)) (node (lf 4094009387) (lf 128107132035209) (lf 7315742765) (lf 4094009387)))) (node (node (node (lf 368669) (lf 7449485359) (lf 1679437) (lf 61030076833839)) (node (lf 18143619751945) (lf 3825655849) (lf 14832836805) (lf 1153061708313116862)) (node (lf 12819095707) (lf 69823216672799) (lf 69825498701911) (lf 3342663)) (node (lf 127005875364007) (lf 56629748359235) (lf 1908841) (lf 131954818023496))) (node (node (lf 3422724115) (lf 8781505959783715651750) (lf 15906480325) (lf 131407411994831)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 423386749323591702) (lf 3285391)) (node (lf 106113677893785) (lf 140200551833775) (lf 14967038159) (lf 3309933)) (node (lf 128105521160357) (lf 127008023044291) (lf 7584161833) (lf 139653681234026))) (node (node (lf 10268876947) (lf 132503030849705) (lf 14966972619) (lf 132507192074449)) (node (lf 837756402579759250) (lf 104466222637226) (lf 6510288921) (lf 3326223)) (node (lf 11476983971) (lf 141300197728433) (lf 141302345490593) (lf 105564391079976)) (node (lf 129204227498147) (lf 119311039013063) (lf 131407546245323) (lf 129204227498147))) (node (node (lf 100615985504407) (lf 32989107339284) (lf 114912858317001) (lf 811091)) (node (lf 12684861589) (lf 103916332482716) (lf 14966939803) (lf 3195179)) (node (lf 56628540153895) (lf 3615931174303144902723) (lf 59380608024612) (lf 109963645616186)) (node (lf 4094009381) (lf 8560262138234951729288) (lf 132507057873101) (lf 4094009381))))))
set_option maxRecDepth 524288 in
private def p2302602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118c1e548878af2221a4a4c12101bd251e18b868e928b11dc4a1c01107ad229e233864d0f4700c42a6479b8cba199c2f24755824a023a3a8c75109ba13843aa47518f36137c3a84753824a02523a5c233006d136e3a587a309b61d52399c5130e651d3604482928e97135c26f87528e93165c2ce83e50ba11d0e2b8817f0d0a163439ec4b905151cee2f2872f0c111cce27c85150e5e00b2398c2710556229a397c5e5041217b215bc131056e0d4a388c16b101500963888024800b1c44002402f8e7600ba367c7430d9d1b063a186c08da71d2436946bd8e921af2374c7490dd11b8e3a486e28d8f1d2436347238e9a1cf237fc74d0e451b9e3a686fe8dc31d3437046dd8e961b9a24ec73109391b6e399849c8da71cbc24e402f8dba00ba367c6db005d009636980248d9b1b3401246c18d9e0092002c6c100091af635e800491eb136447a48eb8ae223aa39cc60d0e7122c62d388b08d431a9c350415d840a05723edc1250fb5237621988dc855b04c4156834e928300ac180493f802e030a49ec3c10b3924ee20c85e4927310642804937883218fc2f24469883211a2150c2a10fe524d618e868c9267005c062480f82f2203a498c1d9047d24be2ff860100591b5636a802e91730e9445c492d8c5a1a6a495c229044e0a1a494c31f124f1494347492581de09fa295c52b005d1b46012873b0da1248e29684c88d731ae400246bb84a2009435d8706924315c42c48685123f0dec1d547178e921c5a48ec21d04360a1a48dc1e705bd2466309888a8e2b1d3438a415d82ba05d248bc017017524560af82de922718f43514911830615ec2c5490f890e159a486c1e905bd242e1c48580921315043514907822a03cc0a449058a6a1322481c417070d1fb6355848d0cf5181617382df01ee1fb2301c60300561812480c25111ff00bc36a87048e371d2c38d48fd8afe160c2ba839091f7065c14848f9832e21ba47bc277062e0b4a47ac3a5098123ce03684c091e30c7c477c5290d1d23b61ae8355052123ae2d1858c91d310ec24748e7860a0a1a472c63b11c70cec34d48e184be18ec33d476f84e209bc3b748df8ae215cc3da46d58e961b5246ec3830839236e351869906521aca46cc27104f912ee25d83d691af15c42d388ae91ab13943ec48d384de0a8c14448d186061a32467c4a10991223e004804f111d22f645e84ca9097168442548a989aa22a2466c1910b2d232e00881ae91930e9423b83d0918f0c2c34648c58be2230e2b9857e91830a243fd82868db31b6401748bf8012037444748bd80ce0a2245dc60d117315e42c448b788ee13742a848b584de09f244bc39b112d22ce305869a90cb020c432489b89be226a458c16d101522be0b68580915b217c33c48ab8bde15f2454c4770aa1229e0b6827c914b020c06148a385d60b4a450c16d0501227e0b68282913b0e6c1fd489b8262154a44cc60b0ced225e3058588912b183c34548938c161a62448c19d0b39223e20e8506911b186c2c4488b8a3e1a2a444c4770cb1221e30d858a910b0e2c1ce83d48d7f109c01286cf0d7e1cdc285488384de0a2a440c5730be216c42be46b98e9a1ae243fc12f0daf1b5c017487d88ee194a2eec5dd0bb2108c204487b80b209fa43cc2af0d9309c4175827c8d6f1b2401246b58d6e1ad243bc3a5097921d6197836e85fb00bc31486dd0e761d1217dc2fd004e0bea439c63710e3066c2cb486f857a0a422ddc5bb0b6616d43b0486d8562004405345bb8f3e16ec3b546a1866218ec350486b8c72120c33d4869865e1a72433c3b70b29219627384cc90c7170c2cb486182f206ba42fc60b0d1521761cd859c90b705e41434859862e20ba42bc17905292156309868a8e1f0c3c3474321805e0c8436d87430e1d1ce62bc85a90dbf0e942c4444b8892112a361c02f0d861b7a295c6db0d7e1ce4295485388ee155a428c0dd05cd213e312868a909b15c4342484b8c2621262b88588908f0e94422c5710b19210e2b88613108316842c5483f86460a4a41ec1970b2d20ee323869890730ee42ca4837847200da225c44b0d1520d629684ca8a6f14dc34e483384ee0a1a376c7050e961bb2418c68f08a61a32417c51f0d1d20b625e84510d1520ae30b868a905309a41b748278af2162a412c53f0832141a411c51b0d152086319869a903f065c14a481d8a361a3a40dc26f0501206627185370995205e2868502902b0e6c26848138c261a32408c54109a11bee3a486fa901b0ee4406471d8e921c72407c39b0b35203627284cc853f09bc14f8280901715c42bf47218e421d2c389480588ca2012404c64908ca00da403c5730be21762402c23d006d200e2b985dc900310dc28247ff82fe162a3fec5f10af91fee038806f0ff3060c0c287d38fa600123fbc33d0a961a8a3fac0dd0a051fce03682888fe305fc14347ef86760b9a3f6c5e70bda085421b802c8fd7058c0b046d78dae1b2e01286bb8d761b2a3f4c60d0b151ad635a80048fcf001401286b50e961b223f2c5b10afd1f8e10482de8fc310643efc5450a011f7618b868c8fb7118c263854c8fb30ee426447d7875e1f5620a83868fa700bc35c874d0dad1f4636b802e8f9f014c02847cd870617923e5c2c101851f2604184cc8f331f243d184dd0f311f2626b84d90f351dc615182af0ee11f1e2d185b10f6d) (ReplayFast.packedGroup 6 0x11cc329842d07b101a63d087c1069200742a7868f128e1a2c18d83190efa182c30986170d9e1f4437586f700d21d640a282bf00ee1eac27588a480ef1ee418c831b0d9e1bac3d084d900e60e6c2e8859480d316fc15982710022138443d82b1026e11cc052807707ae01a425c81650d0a05640d747d98e8a267c3ec86ae924b0bac4bd47d98a361f04267c2b30b7e1f64418868d0c16183c30986190f7224943ac84f5130e1eac1dc859d099e05e404188330ef9261e4c882b30a360f3413885290db21f4436386e7002a143428180c702da26bc16b49258a36249446a87aa924b0acc2df82710a52261c3e847d98fb20c5c3be8759057e13d40a28689060616fc159851b0a1a159c23586bf0483195c174824106cd1f664c885bf056609c443d87d90f722494227884a8fb30acc43d89910b7e09c43ec8925935a24944b247d98a36149c3d584e90fb1267e347830b0f2e1a2c18c831706360c0c1e687c10efa0acc2df86130c2e26b436c86c70df626243ac8015028a0afc0d8824106ce0ba435f49898b7e0acc1388987856224960b685f9050215fc02a899a917b13541d288a98b1219fc25e486d8c321a322bdc24b0cb105ee2bd817b0b1521861c1843307311c5638a86cb02d623f242ec13100b51d1601e87c4873b0e742aa46f3825e03bc2a946dd85621f422f9c42b0485155624c84bc85630ac443d899e87a722f4280413387362192073c4d508ee22a40758556807b00f43d940e388e617cc3294077802221b4052805500ed00f601e89470aaa1ac43be83d30eb20afc3b68759128e1df4347830301c625e43d540e385661a3c185831906361a2c4a384d71322039c07181330de61b744d286d487a700f43a283d28b5f16bc4c443d38eda0acc26f887b13221a3c18c831b0d1609c4071885d0f5605b42dc898905021ee404f88d507a61e8242ec76d0566137c43d899101c61a2c305868f06320c6c138816d0b72262414087b9013e02640d784c102f221721e9c9ab07a51d163b682b309be21ec4c8803d128e1df4345860b0d1e0c6418d830304e2038c159816d0b72262414087b9013e21843a249218c4226c245ec1210a091c7609986cf0ded109e2ab84270aa50df60cf859c80d301a435c84990d0a0df425e46ad81ea013403240e78d1e0c2c18c831b04e20bbc49280e704fd00f628f85230a4a146c2aa88bd056a21ec3b686ad0f562644327803d0d1a1c743dc88d50f4205b41e9471d8eda148c29285af130d00f63b68991007a148c2928319005e1c2c12a871d0b8205b44ac471d8a4a148c18c86d90e3a1a2428f87ab0eda146c13887a111aa1ee42d78920936705fc419492584e2249245ec51f0a3609c43b687590f560acc4c184e7117a1df24d8c16d0b7225a2492c2ef124926be0ea8155035d21ee13882ef10f5091630c8244935b0c6c18c87d088db11b41d083d69357112c22883d692db09dc4b649a980c2040a45ec31711792586218848e81cf259c2a986d501ce2582086c10d0086032a4d3c5710b4e16024d2c45100e7130425e804500e5268e01d849b097d26862368556933f25dc365499d8002000c24e45d58baa0752416c5271059259e29189669073170c41c499b8aee15d435c45558aaa1eca4bec24106dd057e0af81ea855b0bac1564075851224ac374807492cf112c2a8494383be179a3edc2eb025a0d3a2aac2710eda1f14159803d02da16e435f82ef05da155428d85250a46147c3d5899b0d12261c3dc88d50f420f4c3ac898309ce22f43be43d38c1616e44ac8011043e06bc3e881790d9616741c7847107360f4a2aac2b302da09c42dc82810d7e0bb417782e90f8a00f43cb89670d1e1a2c4a3830306360c64305877d13121ee42aa8445089611443ed89430f56135c07184c1025602641b582bf0eb1250e46a89830f421d643a889428fb71d140bc819f035a090401b811b06d91d1614c87db0b3915563e8802f0d961d1431485f908ea160c32c842b048225f42aa499b8b721eac34687dd06321df43e886d50d861b2c382871f1306266412a875912b21e8449088d50f710f6600883d8807b0acc185868d0d1e114c292803c933317e423a8652930f05b42b888b10c4e261a4b4c5730c4625a201ec27106160bac01e46bf82da2362121c16d0b05038e2a986bf0aad00f613f82d3069a0ab41a7803d01c6090c02d86e30db1265e22f88dc9047182c41149958c461a324c9c62b0b292646159897784e225da4c7c6130fb9263604180be93170c2c347498982da15c4458884f130f16043e8842d0d9526162fe80250e81259e0b68573056615fc4b388d89307139c4c0c083099525fe0be817b0fa525f6095836c92f7093c1a6497981060a4a4bbc2ed12eb05a413e41b1836606c40a8818a92e7093c15b49718f7611dc3ce496f88da1b5a4b6c317051125ae23283c2848b091432b49698afe1f442fa86ca92cf1a3c34586210bea17dc177896586360c6436b496384e21a12374c6e90db11c9635e872492c31bcc099475f855e0acc3af475b85660a8c3ad473185d61cc22a5c1db0bd115262a4854b006d257e22c8463080125760f4860492b711d423786d692b30aec00881b28293046c0a44957846e08ec0b04955833616724a9c92f0bc9254601a845f0bda1cbc0f5494f8b8616524a6c1250125125622c84949297)) (q (ReplayFast.packedGroup 6 0x6ac00a47d98bee1f62343c0f5005904de0d58136802b1a1c00a403d8d0e00f226ac573141d0aae155897488db135423647118b4e1c424a8c46712a125662e08958911b15e44464a0b8c6e282a52cc63d0b39263615e898c8b5f0ddc2d7415f8466057a516c45d145912ee02784ba94af0ffc22b840290cf219c01b49eb809e27aa52ac05f00a12346468829090670c5c419487f825a21fa529c055050112fe43684be94a323742804a4f86720a42526c60d0ca5292e187829c949307a42f34a47831e0a4210ec34f06a60874129457780da220a0a8c57702a12916197886e918b16c446248638c66218a521c6270d1a089451a4a4182de07ec13e42a184de0a8251fc6b10cf128f60fe820106a528ee21784290ab128e60fd82529343148c4d04a378a4a0c4c3474a358ae2162a519c5fb0d6d28c62d387fe945f07340e5815b02e928b61c283c482a305442bf4a2b89ce132a25fc6190cad0936347810f097d091e123824c926b186449a4a2985960a4a224c44908a6194a513c41b0a0128960fe834c94470a640dd8292944303741724a1f81ba141250ec0c50186012c04a4a1b8962014c450c2b31141286623d8556942f100437b8402942b0f2c509c3850bc928461348674941f17c42eb473d8d061cf2228c1e90bd50eb628f868b097a11441d6486d843a21b2262c5050a02013426284b082031104080802c941b1234277856494171714504c1950b2d281e199869c940b1924501c3310d35239e3cb878b11ce1df2500c48d0d5615ba452c8a50a050a76137829d050d27fe07f806493fb1e944d98780849b093436b455586ea155221fc43f073127ee27980bc81ef03dc06f49f983e2085a45ac2a3116927de0aa818893eb147c2a8406b80d612fc08580a093e7059c1398280852f0af414b49f180da02824c3c641130d27be31e869a93db18ac2f249eb823a023a4f4c5c51079279e178816f050527962a183c509a1278e124816b0359278638c8390937f068c11d89be93bf128428149dd8c361a324edc38b0aea160242bc06710ad2766362801293af106431785e493ab140423385e493a70424085868e93a31a8c32e869c939f0afc041883e939b0ce435149cb8d4e0cbc34d49c982ae054413e49c7885e154242dc30f04de0a7442d49c588ee195a4bac2f112e907e6178827d03f20d324e1c2f3025e0d3a4e0c44f0b1126fe11985e6937b1bec0c447ef83ce1fba038c26f053a0c34038828892fb25f434749bb8c1e201a4dcc1a10b3926de31086d4863f11742ce4111863e0a24088868e8d830bd4360870c936b0ddc20449b18a8e1402493c3290d391f6e273808c86130c243ed431b8636249a4d7c35101d20d324d5c617134b148c345482b8a4e20aa4cfc25d047d26360c9832b052d26260b782f104f90c7618e892b0d19261e0f385e692fb20c4295497b861e0a1a461c5b902da230a4bbc5b902da15fa492c5750aee1ad2485c0c50182045c0a548a588be14123f4c11b02951f660b788c28e8f00a401386068e2b0e9c1d487d28e0f035428246f787020f2a103c2e7040e0c02375c2e1040e0b9a36ec1150acd0886110815503a511e623c87150e551b1e2bf86bf8d0209f2314c33905bd16be210839089d7140c2838101086a00b2267c57704e61a1225dc11d0119112e22781130fa10e8602a827504fd0c6600b83fe84ab15e43f441b18c56165a0b2c4990d7104de00a864f0e8a05944c882b309e21d6443d84d306160c6418b831b09de138c3d087ab0b82004409b83a507421b6401786fb0e1609540d8413787ae0f5422581368973051415f80c48317012c0324165802a1d140c582b30d7e146c159830b062e0c0c13882e902da16e414080530f2e0594355850d0aca12c4235848d07121e841ecc4e107b1062e00a874503160bb615986be82cb1df43cb87590d56059213dc2670cf1062e13d818b05da0c6418d82ef0d16248436187470d16193c2d7862883171a2c159830b06320c5c138862508a2062c0b6828100a61df43cb87ab09721d620c5c2ed04e20acc286816d0b720a04029818b097600ec261427b85da0bbc159830b06320c5c18d8271099e014c02a827b0b5e062a267c2b304e222820c5c64f0a1a16e425d8685133615dc37c8707031609540d644bb8cfe242c258415385a2054c0fa81d48973051415f898c86d705142b442b187b60e041cc40698b6a01a2052c38508ba0f0a034c16d118900563b680a5002a00740348744848317c432941af863221b20b2c145057e0daa00ac015014b0acc3e080a50f2d005600a87c10a36133c3a241598c1e1a3209bc42512c901de0d981af0436095200ac3cd00ee1d143e082b30b7e1a3c4a3868b06060c6c18c877d0c26185c36c87d10d8e1bec4c48759002a051415f897d036101de3a287d900ee1aba039c4d900e50296185892480ef0074034c3490f821e8403480770eb2051428d82b30f8216fc052868d0c1e1ef4278850d0a02159c20c8413092102963ac81450a3609c418183170d121df415f84f10a1a03142b3805308d6090413f4077856625dc2df854f0022138443d81370f56056403b868d0c32004428d84e30992132c1cd806707ae0294239810b0db90566225844f07ad04de43d801112ee14a429380770d1a186436787d10dee0ac409b84730976029203bc68912ca) (q (ReplayFast.packedGroup 6 0x29460d3803d12a21fd4513800c93fb17ac16e850492a31ec40d3803d1422228c4a880369147140420c8036903b0e4c00647b1914a00f2146c7f5051a140222fc03708be287a00ac0150f151d8e3b989fd0ec50d1e3c580150f890ab61568758851f09c445140c5817a0a3c0624345806a0d0a01ec03d034e2bc406e828d0a0228441818b2d06761f7c01b428d8706003201eca11034e0c0c1468345007a1ec41a38a510a360e2459247b1903a1ec2555c74514f11ec63d88aab07de2cfa555c50111ba11545554b2b89c62cf23d8c32b14220c0c5958b390f621f1259ccb3d07de172a595c3891656140443085c70e8900f6508828d167200f41a28a1106562d04297803696830d1401e86ab141a2cfe430850096732ce41a3403d851a0c0c59687c50a0200f42e48860967b132c264803701120eec0064b3b87b62cda1a2ca11051a0d1459cc81d14a300d45284b3787020f0a59ac04f011d2cce3de8b318c361ee2146caf1023e0a342a286970d2a14c42b18037045e19e4594c3891601158e1f58439091d0a36578811f034e0e242cf850111ba10cc230838308aa00d422e8399001a07c41f783f1009e034c016869916620a341a1835906aa085c0b985c711be1ff2146c11f163e0cbc58b8567028e158c1468b28966319c42e486a702e60bec10b4b2f82e6085a596c51b160d2cae3c388810f112c7e0268b1e96530b042ce85cc964f297c3cb4b11887219e20d3c1a7142200dc4528b11034e2374280851b142200dc19d8303160d2c9634787be9623069c5088b11006d2c8e0a1802c9623229411a8239047a00c400580070712167c57880df00520e641ed895511be2c42590c1e302c12c6e19d8b19867a00da583c68f0f891f0e3de85f10f811efe3df88810f851ec6347868d0f62184c58348a5847a08d42f342958d5619e20d3c1a716322c6c1f783db07d600cc01a8347068a001c45280df163e03cc590853f0a5e0a52590c0070992159c14ac7c5007a063c15e8933011e0a5201ec03d0f152c7e07a80de963b1d143c54b1b8066069c0058007073200a406f88a496330e242a287e10a02102c58c8b1b1602237c2cf85c9115f22bc3b64b1b8b862c0258cc00b07312aae2b2835b0acd1d965558764962f0cbc4db4b1587de0f6c2644451874a22320d3cb1508a2069c40ec81d0f892c5622881a70016140420584190732170c3e2830316271ef44ee87b8834f229401a800b0b3e0ce43ef87e108160e642e185c911be069c16e8389162305840b18580947f09ac51f47398f421ce43e048d78f72235c3b64b0f8f8a1eac28f87b2960f1eb428f87a48f631f0c3d4851f0f611ce63d587bd0e721ee23fec7c10ffa1ef2228c8a505ba0b64228800b08160e6406a802d08322c1c586c5c716171f04584c7bd00d21db23b5c7bb11861daa228c38908a22c02583c5cd02e2085c0dc8160960b23143de4b038ae616023f8c2af04de1fc2580c7c111021ef257fc02d0826254a57ec11d009e025257dc5a314692be630685790b52162257bc25d15eb0cac1b74af384d217140e54af1914a23742824aef80f60b2a4a2c7590f8225143d94a6189ca2982576c19305312bae0b386b48a9300dc1dd8548810b0d04042829895d31674573c6350c6e00da572c32305c12b8e0cb82bd0b8a297447c4ae1845e19e256fc08909a12b76320863f006d2b6e20d81ea95b30f0401b42bb8c762b4a051c2bb0022028a465c2bb119526de35986988a9315242684563818202ec079814b0ac61a62288c5330a21188e31189b695af0afc41f4ad591ca1a6c569c639006d2b463388667042d2b3e281850101aa2b36209802c8a331464497496b8b2e25ac2cd41e583ca00da565c6490d352b26337856885f30be417b802c949f0ce452786a305320b043aa4ac786460a42562c68d10620bf2512c20114492b0e34d869d046e119c01b4ac18c5e18c401b4abf8b4616e43b34abd8b721db255dc2df05c2078455cc0d500592ade13e82810b0203b421686cc956b168c0b7880b040209f2559c5710b4615f2558c5150a2600b2057c291015e0a62557c21102e92ab635c86cb04e60aaa555c77502fe1eb237ac6e10de9297614a859b14ba165a554c50710221404553c0f914e12a9619d82df046e1a8a551c5170a3200b2550c5130a0907ae2f585e5046e07aa54fc305153b0a9c46044178016105c0f64511882600b428880cf0a052a6e0188035078600240474a998c921a8a538c11d14e12076181881c952f03541724a9583c2179a549c05f00fa02fa508c127023e140a392c6ab142107460e8872488e711cc1c783d0952301840284a8f8c721a62546c5c90cf92a2e0e782169513021c0064a878246014203cc07900192a16101826a8abb15740a1892f0cf12a0e04380d900a12a0609385970b2a118c41b499f82b6267c0bb44c38a521a3c08784c294ff066c0b04a7d874a21222d2c3a50b4a212253dc435083929e60b6875c94ef048c1a14a758a0e140407c80de94e70fe41c283ca94e3013c06f45a78d3a297434c45a18ae216242d385a10ed529be1ee83e3088510c622a8431092529b60c9829094d7079c3024a6983c203fc1804a67867e2996322869a94c708f43254a61876a132252fc7310ed92976091880494b7005c0e6423b847600da507c08b09951d0e2d3874292eb) (ReplayFast.packedGroup 6 0xe640158177164218d448a41658fa2126c0b2491588c60e245c78891122a2e461748b030ed21de40b688b4971f118c233859c96432c840cd8036971b07740b041b7836e08fa5c5c16d0ed9230e3b688c30f792e263c9830f0eed2e1e0f482e688a31f143dc87ab0f7a11443d0488b8c36222a5c2c03703322c86590803695ff18b457f47a3806a1e8a5c1cb5515e223740198b1e8ecf1d9c398879291931ee43d587c10f6623243d04b818a5a1402056c291015a0a625bec11d09a1197e299850316da045432e865f0ad5275620c89d4966b07940b04919883214bc28049078a0614142a288dc8f1f006c16381c28f13195c0fe865285ab0b54169822303a91e06067802c8ef700dc069815e8ee71a441b64763858a02ea36ec7810ee61e3c18287628c9b066414c43ef8c9a034c00643eb86d20db4161890686cb00dc4aa800c8243012c00640af824214340578533087a140c1f783eb0db902be0578b3502421e2401e83650a3614bc48c85cd006e2df4119877b10de1f145bfc79713161e2a5b3c5e5046e17aa48ccb3502420d94296852f167600dc32085e7114f08cc2ce4365815e2cd409087890a1a00f421e8b5b0a02140c1f783eb0d5e1064209856701e60d940168a71006e0a4c0ed85e70c16229a3a7c2a3056a1d3a453c7c516be1a323c4c50d0a621f8421e85010a060fbc1f584130ace0454079864d806e057e5bb802c82432cd40578b67024219340af87890a8624623c4c0af166a2d9c090864d02be1e24453893b0a992df65bf85e68f1302bc59a8b670242172c1ed83ef0c9a057c266851b170202243bdcb7d0f8a2e0c309877b128e1e225c1c785128e1dda5c0cb350c9a057c29f851b001a1e0c5bfc60b16fb1a2c3e2415f8c9a02bc59a8b670242172c1f583db07e20fbc01e846914a2151c257803716ee151c32287830bca179c34d800d02ea13fc0af822b0d6601440e1886f058625325b9c6450a9521663c1800c8c9b02bc59a8b670242172c1ed83ef072e2dcc25484c90a02140c20c864d10b124663e087ab0f721ecc48c87c496f705c40b04859807a2c8c3c587ab0f661df442c87c496f327ec06082c302951936018864d16d92dce2548b7296ef19145bac1db0bcd2dce59a8b67024202bc2e583db07d611a41cb803d0b3e140428186a30c1619142f18037019e0364016800d16e305c45b7c16102f228d43dc41218b8e24dc4308399087a17945508641024200da5b3cb35015e17442e683db007a2d9c1a3893713de151c3488a590e96179a5b3cb35015e173401e8913068d2cd60578b2896472c8c01b47bf8f7e1edc3454b2383260a4414c82c1166926c632481950b391e36351850103d7118446e40af895207ac05789b107121e341e9841310c22cfc1f785c313da28fe09e8a0093db1d1453c478d93622b040f580af13620e242f2841310c22cfc25283eb0b8629e43a286ab140209ec591478383ca179a0f5c4a913621e0c59f85c9005200ac219843d0a0a252400381ea8f0702bc4d8803d13da0fac2e18b67095e28fc305865d0f06146c299878c8f070f6c1f784c916b61e0a51fc3d3082600c45b68503024a14cc02889b3147d2db606780d9136600b25b3cac10bca179c20c81e5137e0aa4577c29905222bbc0064b6384b608fa3c6c7450d161e323c1c7450f021e0c445878c96ab14045aa850493db21844f685ce815f12a44d8862d007a02bc353869a815f02bc01e89b116c62d9c2e482a894f31d7453c89a70f0926ce4a1800c815f00f44d88b6707de0fac4d987e10c5a272c4e8869b0a8e1e6c2f384ff095e0bec0578aff03b600da057c0270206057c057814c96cf26c431688610bc921de3d587b910ee1e825b1c5c313de21843cd4b5582422c7a4d8c9b116aa2d8c5b383ef07d6170c28687c50a360e5c3c386ab1402050c016885f04f51e1e583878716632cc43454b6793622d545b1850d007a0e640148b670a362dae3e28b6996be2c1a5b3c52f11ba14cc5b385cf0a0a29c4576803696cf1414538803716cb067c14c4b6396aa26c428d87c5163a17145b0cb330d151dfe3bf84dd0f052d7e3c583170ef92d564d88b55087a172458e86ab0a1a2d6a5aec4b70d092d6e1f783eb0ac92d565aa850d0a02140c21e88dd086611541f785c9006600d4506856701e60bec01680df000e05cc0f88ad096b3138c41a4b5781b200da5aac43d0b9226c458e443d90c20e6421e850086171e2c18587968f0f1e1c185879496a7098433c4b518a8a151c01b49b38a621a94286856485531e2c3b6877d0f2e0aa418289b293632d1c4d885c9169f237c1c4859f115d26c601e8b4710c20e642e78029005610f455087df1362140406f8541000e00dc0f7863b169b097c5a5c23f169305e43d087b90f560e944754b478712167c2e28b458f7a2c0e3b6816d16050ab63c587b3055a1e5a3dbc7b70c26183c3da47b78f6e186c3dd403d895200f25a1c235045e085a596c33b16592d0652a800c967f17241cc481d824e207259ec54114a2201434c4b398f561df4570c2a10eb111a62a2864308d129462a084c88f63002420d87b093671e2c3be87b913661db24fec23d15c125463d984d70f552076019811f11ba141a3d8c507034f03e408f80de807b28444a88a510f62117c01e81a7103a21844fe4b2d8a8a00da592c7f50019)))) (q (q (ReplayFast.packedGroup 6 0x189c3cb868f060615c42e983130fa21b8439187b30f162e2c4bb89a7057210b413a8abb0bfa0ba400f824913ce0adc02d40ab807a173c24684ef0a1a283448c84b10a5a14cc4118a150f0617941fd841b09fe00640558b40936726cc3dc4aab8bfe104c24483970a26110a4d9c5cf026e146c50689b30bde18045588acf0b3e2aac40549b38b9e04dc28d8a0d163a167c2b885cf026e146c50689b30d1216241cd87bb8a361eec58749b3826e146c346860b172e289c3fa89b3159d2e5e54a8ab0941b13bc2868817141a0f4c48c8a270cce197435580f3022a00f40a3878309622e5602f800c857315c44bb82b904fa0aac4d382f3172710b44c2427b925e09ea5c8c13109be28ec2ac842515652e362ff803d171911ee23d8558971f10bc2be4b8d8bfe104c28784429663104c22148ab8b3e0e24455803c930311344da491f889e12d448f4803891a13a42b2417d8a36260209bc59f10060d243dc87bd0eda2ccc3458afb02fa05fc09b888c96271434506413793ba113c0898137064125c619182de9007237c2cf8b130f721ef418587970eda2cc45998887111a2e2c16683110fb225dc227844b0b0217d437386ff06ea088420488028f77139426447af8f761ebc4b88652971314cc2814b6b80f600325b4c4d107ca132a396c0f90a0d11f6128865687ab1b0c39683d507ae109423e4ae585f22b925a7c2f90a0a17841724b4d85ee1f8a5a5cab10a052d1e06a830093ab0e1c006445f88be1fd23efc9d50fbd2a3e2a28a8e968b1e841d287aa967f0b9c11f8b1181b600da1d8c3b1070d2c1e3de88bb0f81158e06e85630fe913ae06d86eb09d60b821f9c56b07e615a23ebc7d70019246e452891a959322944f64ab9945a13424f6c63114d50e0e192838293ab105400648ad882a00da13dc27b00591fc63dc876d0f2e1fc43be485f84220c02228c03701b6141a0d1c45103451d8e00e87628f0f083411f477385f20b8a228c23308a100f6254803c8c6f13ec2b1c6eb156111660ee82e6870709841b640af80522524282403d815e0e0c01e8500886709a415e836687a72b242b3403d886602bc1c1803d07a60a3422c85450a6200dc2b186370d662b2c1c985ca8c6f0e0c1e98545006e002c00485051292009c0f780f301ee18dc1c985d08c6f06ec12e87728ac7116429885450ac602bc1c183d3006e1504005828d086600242828949004e07bc1c0803d16a60e4c31d86370b8a2d3231bc5cf0b3a05e40cf875f0ede239a22cc0af07060a345948389007a02bc219838307a60a34282800901ee2524079885f004e0e043c385c50f8a27543588459006a18dc2b188ac93ab146c29780370c6e0df45b447878a361e1c3e2485f8a36275442f85c30b9227b242fc85f0b8a2c724eac6ab0a5e0db4486c261006d217e2e7826906ce0af45b541bb84ba0d9c0dd823e8bd7217c2ce4433815e0e0c1e983810866151401b85eb0726172c3dfc9b10ba117ae05783830a0a035414684330a820f4c2a28037070200f431d85eb0b3a08cc0cf85c50712167c5c882de8bd718ec1c983950b9e00b412c81d9169511461168216886702bc1c1828d165202bc1c1828d07a614142198b4701aa114416d859f071219c432e803d0bd60e5417c45eb8a361ac43df85eb0a5e00dc3bcc193047d1146338865d007a24342e48451006e1de448ac1d9036e085a228c59f08a124361c985ce915b19e4116859c8f2b1f143cb870f0ef9116601b826b08b110ce21980af0706167c14685c507122d12219c0af07060a341c4859f157210cc05783830a0a0f4c06a851b0b9e1f143ca80370ac6097c456479588b20e54132802c8ef30e54016461b83b20b7a22cc45908ce19e2219c0af07060f4c146851b0712167c2978037157202bc1c1828d0a0a035401e85cf04be10cc16f87c50c3617ac5c7843905f1186e12f8193172917ae3e28b070d162e2430d87950e1e1de2219c1d9046e2c44016428d87a627545b3803681ff09743db40af851a02bc01e8915121a17ac21980fe921b0a34057803d121a0a34057803d172610cc55d40ff8bd613fc5c382e703c2079c01680ff001a2cfc22f45eb8a0a0b6c2f54b3f824a01423f7c54701ba1fbc22f4915851a02bc56781e10a06036c2808419007a0b7c3fa8211001a25744ab8036920f18b435147b7831a08fa146c0af171a265c1e987b7122a241c146803d0b3e2d3c2e48b3f05be078c01b84518a7e114259fc7b7169e2cfc01585c9120e02bc5c689970a0a03541e9851b122a0a3401e859f05b60c0413487c508a214fc01b818d172b217c11f4b8f90be0a525a7c915169d2e363db89150712167c21e8ab98b921efe46f88ae8f6f245448380af051a00f41c487b70a361efa0dfc18f052206fc0b047b79572077416f82f70b9a167c5bd8179031e1eda483c28d015e00f448380db171a2e3c2e488610fbe00dc31d81e3031a097c11f4b8f922a0e2446b4b538c761a9c5a94b8d815e0a3448a803d0b9a172c48380db0f1a151401b818d01aa0e5c016817117190a36057828d132e2e4a55cc5010a0610cc55c47b78f8a1edc3468b89104e1de41878794922b02bc01e8915126e261c5c781e9006e036c1734b93943e00325c7c915015e261c592800d01ba117c09284af00a124560578b290b8610f443083d30b3e171450f803d001a) (ReplayFast.packedGroup 6 0xe3c3f3427b8162145449740cb94ce00da058c0890c5a02c4353855d01961f8401b81b78d4e280a065c0890d4e197c316850d0a2a09ec33484830e66157434f8331006d02c61e880890162032c0db85470a62151432f862d007a0d342e48037037e05cc17d828d001a18bc3838afe8c5f0bec3168b430d350d362e7848f0cf20b3e12f8036836f18b439940cb811218c4058c03d011218b4352866f07a20bec31785cf019615142a385410d2a06fc167828d166200dc00681b7005a034c03084b1020613dc0588050836f19c435781db036d0b3e2a38545156213e45b98036819719bc01e80890c5a032c51387e10a062cc434340cb8b3e0f4431780890d4a173c0d582fb007a18b43278515156207cc4a186c90e561ee43cb878b0f6615c417582af04e221e44118163001a2b4401c81cf13a204141818341069a0d3c167877d123a04bc06586ed04a51cae4eb80368d932ac41e8808905f61abc0b18907067e1dc43cb86c90f1518be04483d105f61a9401e862d0b9218bc2a28547037e05cc399828d006e2aac00686af005a1c1e06980610962040c279814c8d5f076c568462f95560224316862f144e1f84281868796da06fc1f7462f81122744558808907a20bec2e4862d128605cc56881db13ae00dc1a082a887a302243178ab1159e1fbc14687e10a8e0f42334c6310a8a123a32fc02900562bfa318c62d0d310a3620d828c8c5f02243168a948ac3150434c455d8666151c34f454b896a1a2a0e1c211041a070a287c7fb11a51316205840f0795022604487c4890f1cbc15b447d805e256c385847c81f703ec3e0445f8f5a135c3d240fb8f722c3c42a40b78f66137c3ac40898112172c05b845e81eb1ab425840b78f72022407d80890f8202dc2e585cd0a36121c277850d0ae222ac425884309620e6c0bc8817099203d434386ad04c60b0c0a280170386030c0ae821115fa25c4538448789de14341cb84870962159c40b81450d5911ee0f48160816f02242e580b708bf1ee43e0861310960e6c3dd868a816f022435785cb0b9a02dc28d83f78f7203ee42a87c0816f13bc286859f16b60fcc22f8565096211ac24083f7102e03ec0268065022a1a1c06f80b70f721f0401b861304b22bec32981790bde1f0c0e182111235117e28784870ac9113e020805a87d718743fd408981121f121cfc6b70d961b54395812d08f50da654b80d5057308d4170429784c218c42ae4225925e18c42a54221948e1d34006409b85d60abc1a640898112026c5b040ab89361a1204dc09b098a022405582210f721a3c181859f06162d7c3d583a511ea21140338179052d0886110809b01121a3c18184c50156172411287b916fe1a3c181859f0ae2213c3c587b316be09c415e89790eb20ad443d8ab512ca0e3c23889c70af9089626e877f0ea2262c4a387910eea0b0c22742218136022434783030d16182c055830b044a2d7a04dc09b011202ac2cf87b90ae222ac15c868b0d1e182c181895d001a03742b186690dd60b843d18ab108be08840928a9106010ae620d882301aa1454282422184d20ae42ff84131542110c2f482db0cde0faa04dc4c5011202ac2e4850d0ac208842cf809b0f710bde286852d09c60bda04dc50d0a9e193c345868f109e182c313830306d2134c27184f1073e1eac3ac8797074a23d415a8313097a0f5402286d9073a026c4f986bc8ac300f44308707125d131605585c90f41113e3cc89790ea10e7e13486ab05f20db42b0814304f50da62588abb0c0a0be45344225857a09a42e482210d560dbc1b48143027a0514016827b0036084424281c3032600da110c48b171907d6515878e8113022446f80ab0b9206ac2cf87b90f7a1e845998887111a2774112844f08960e7c08986d90dce1bfc37d85dd02aa061c18b82210bee07d42bf42f7970228b42644089811224bc30085ef0a3602ac2cf8ab11696140451380cf01a610642f087b9001a00dc405818d0fd5022604482f70a3613145588b4b0a02104c01680cf01a606fc00645878c161b7a0dfc9d7037d13160058ada87a300340dfc0370c621e0a044c02703e600f417b851b015617242cf865f0f721e843d98b0f0ae2147c2918525104606fc006803907a2022426584d1145a0f1431784c50946209402843d18f1609c426e877d16be1f74151828700ea189c43d85870ff21f441c586cb08e20f42412c4fd12a506fe0ef89430c161a3418181bf16bd208e20d8387112e254a32fc02b0a1a289c32f8ac116ea228a3b3c17103be085a1b8c2c3028a0dc23aec41b0e5d0bde28d82f70c020ada17bc0ab0b921d743dc851b056e078417b89430ece2dea17bc51b056e09940f0802b1046003406e85631442141c17b821108321ac4247867913fa2b04412833700be06a43c7475d8a36143440b891901b61d72412c563150e00da411c41b13ae2b2422847678c1605e457d475d959200da334c0dd0ac62094173854303ce00da1d8c6250752162215bcab1159d04de20d83b08157173c09b8aab0c9e26cc05586010cce19a44978ab10ece1ee43a28ab10bde15c43ae8823056d1d764bb875c904703545a747678bde13bc2b7814301e603ec07e8505096217841c48a9714f22acc3b340ab8f72173c09b89b30156193c55582b70d1e0c0c58e8aab05730be455d42b78eda1d143af868b0c4a)) (q (ReplayFast.packedGroup 6 0x8f43be87b90ae21ecc1e6859f133228d42c4839b06ee1eac1d483a705a61fec0c28049062a234a024c0490daa17ec3898391156508f634e823d0c610dde2728a5083a3182c3d9878b0f8200cc222864308c21f0c3de85070a0203e406f80390ffa175c2ec8999136a0ddc0e8447d80ae1a64044444792c61e2a169c277153d06e608c81230185015e16980250b96022402b8603007a06e440b861f0062047c32586a28373009402b88df0b961f043dc87bd0c1a1ecc3de87c10f860f342cf87fd0bae194c4cc84470b5e1c844da410586661a8a064c3310d45015e01285cb0b9a022402b86a9102e03243dc80870ae222ac30f40c98a1a140451388170bbe178c01e861f0a22036400682fb02e205840dc8766810f047c351405785a600942e585cd035602242cf86b30692021c3e087b90f160fa402b85030a02104c351860b0c8a28d401b8179020a033c437802d0efa07cc024405787d21ee42cf80870f161f041a481ab156207cc32f860b0c8a28d401b8179020a0124437877c80931eac3d985710b120e9c1d48a3504ee06143fd87f908fa126c06480570091197e35183e986620f4619980368387098c1b3413792021962043c4e516d22c54528813707d20f44484860b0c8a00dc043811d001a141c5a581df02e2177c131821706ba070c0bc8afb0f710f4619883d08c5f005c44e455d960a1f02169c0250aba180c01e88df088a00d401985cb0b9a02242cf861f0d6618bc351860b08b6119423085010a0e145455880c714e2037c3fe82631446001c01c84a103e21dbc1fd81c1042e0ba434283790f721e2c3de877d104e0b4c18a87f88c5f00cc30f86b311be1114349835906aa2c5c1ab835b14c21ee4181862f0a062c7c57e876f1602245c342874f06f21eac460877c8c5f1f0c3018ab10f821ef4462860d02c62a2c2ec461f8a1a205c27785cf963e12c22aec0250112190c20c855d0e761104280455d8832022432185e48a6f0cf42b1800c8a1f045401b448781a600dc205802c851b10d428340b1883202c439687e08197106424340b1925e275a012c0250112032c194850f0d4e02c446f859f0f721db414685450a8e0d32146c8690d3e1df430587fe819702c404480250d4e143c2e783cd019618bc46f859f0f721e2c3d5876d051a1db45818b8b056625dc1388ab70bea1a1438b84990721143e0658089004a1a9c317859f0b92143c19487b90f421eac45988b88a1f02c404480250d4e167c31785c90196237c3dc878b0f421eac45c83a504e2182c30e858d0d0a157424c84070a36151447a803700ce1fec4c6877c880f21a434f877d0606143a065c0b10f7901c619c8ad4804b022403885470a8a0094065834d91ca00da038c0710b920224065834d0c722c6c4e840718112009431780cb0162237c2cf80710a62187c3da879d0a6e1e9a038c5cf0112009431780cb0162237c2cf87990cbe146c2a285470cd21ef40388339080d197e2cf8089004a18bc06580b111be1ef430fc7b90f421eac53e860b139a187a32ec8930dbd0a362fb8710804b022414686950a82151c2a2851b0cba1a9406580b111be167c32f85c90f7a0f343af85410a361e5c3d987ab0eda2e2c3ec84d712ee16042fa855507221c6401282f30de60a0a32fc8df0112167c2e78799080e1ef4038c7b90f2e1ecc3d087ab0efa21dc45e83a500e20e7424d861d0ff21632203cb230dd60b84173803715620c0411985050052293c004841c851b0a342e48089019619741a6c9cd069a1d7c3dc87ab0efa1db41378742869b24245308b1a851b02242cf80cb0cba273414687f50162237c281850101b628b41a6861f0f790d361a684c9139a1f6a146c6710cba022406580b1156207cc146840684f71e5c3d9877d0f5609ec3ac461f8f721e5c3d0877d0f5629f42a4c3a504de01c430e858d0d0a126424d87f8880f1a9432e88df139a27443b8830306760cf43de87b90f2e1ecc3d080370efa1eac1d289c3088a09bc038829d030a230436a838b09320dfc20386b6851b2ac404487f712122734181833b0b9e1dc404487970efa09bc144829d00ce05e41a684cb0a92141c27380dd0f1e05c400640cb8196022430f8531051a17241548a8f0cbd0a3604480cb0c3e0a34298859f0f721e843d58537912629f2146c5370ac20a3454786698c7600da30fc7970f16187c2e48a5e8cbf1a644e8863b0c630d0401b461f8162237c2cf87b30112032c31787ab0f7a1e2c3cb87b90f420c261d286df0b1a187430f816584e20abc17583090d0a27240b2462f8a82158454789d10c760f4601b828d8a82048c08f834d0a0d032e04480cb0a82146c05886a511be1ef43d987ab09ae1e2c3cb859f04e20abc175873110f21f64342827f0eda059c24c849b0de6172435e828d0bea1b3213dc13113e1032e04486670ce209ec28180c70f2e1e2c065828e869b2da455c427b85f61e5c3c582eb10f209c40b18ab1042e073c16880cb86062742058c0890c5a02c433380cb0112157434c8545140600da070c2c306dd032e058892f01960354044862d0c02145415b87e10a0a151c3f7841b006e0cec4ae800c819709ec058892f01c2022431686670ac217bc2cf87e10d32146c2a38531051a172406582a8851b1e643dc87970f161e8443b87ab0ae215fc55982af04e22ad424c849b02ce) (q (ReplayFast.packedGroup 6 0x1eac3cb85530aa204b4097847112dd1d7e3538a048b2715142a380370a8a151c2c983c301ee049c2e2863306fa16743b7875b02f220dc34d86a711cd164e2a381270012164c338c03d15e21d1c06f45938a6203dc00485c50c6615142a3891b024e164c50288910d361d4c11c859d070a2d5428284b101be13dc07987628b27171431985470d4e19c434a875f0b260df42ce876f02f2239a2c9c009070a164c282823f01be009c0f7466f8c92282207bc0f70a8e151411d8b511012165c0ca8b0a8cbf2c243b540f78a3614c407b850903771f043d988b70f4103de2a28547006e049c32485310a8a151c48d85d113620f0c1c280090a0a031c06f80f7004e03cc0f781bb092b0c0c198828f8f160a3c3cb41bb8d3606ec3594127824e18f43bd8b5101962c6448943bd8efa2e2c45a4127892a18cc0938907077a274419e86990d4a0ca432f851502960c0c27585c5003a12841628a1d1671166e2cd80368cbf140428187f501aa0b6416e88ad006e11742058ae9005a197c56841278a8a151c09380370c6f0cec31b41278a8e151448d8495024e00dc472800d0d4e037450f82b9113a1072093c495077a18cc0938b51104219c4333866f0ec213fc1c288a705cd1d8601e83870a0a110c2c980d5126200b224ac3bd092a180c01e4495877a174424a89070ec2143440b85010fea036c456800d12360644323831e8ec31254483876111b6191c58887ee8ec31254483859b123a00da24ac545077a174424a8b3b13622d4224ac5470a8a00dc1de85d10a8a19240ca84950786167224ac53106762b2c0ec83bd0ba2192424a89b1070a141406a86030d66110c17c825d122a00b20eccab10a2613ec0ec87730d650ef63b087a9120e10f443083bd08a11ea63b085450a8e2cdc11d47618ec213ac3d486330d321a8c35383030b2e05e43be829d0f2d1ea63b088e30f5113ae48389cd0672191c27548e3920e143440b850101b622b444b89528f531d8447187a892d32c4428148e386521d8446d8647120e13ae27580368f53236c32389070d661ea401b47618a8a151c29889690c66238c01b86a70d2a231411682e705be03543d8889d091e19da2dcc5b70b721d824b4c96912e20ca429884950a8e180c4ae8b511282231422182f905bd25c6194863692d315142a385310d66238c324803692cb187c20e87ef005229c24aec5450a8e254a471c8e3006d1a4e351811f0fde141c1c285948a6f191c34944a38012037429b80930fea128c0284091867a036c048495b867e2d92448c33f15951f9e0f88b2e8def29d44568891001910e637b84388f0b151432180ca84b3076c12c823e8eef15543f347578eae1e943c282a50eed20ee2a2883a92ab19045044953878608ea4a0c897070a08ea49dc6410bd91056283850101f2105248ec33d09d5246e0058037078619244aa49178c9200341d98594920f0cec54c43bd8c8e0ef42ca4901806207b2439c873006d23a627f840f0ee5232e3cb830f0ef908c623184670b2907b60f682e6845b08c41168596918b08cc11b8596917f078430085e69167003420d873a851b037414687f4913b00a44a0489188c21174448428d851a22fa3eac23b106e20142cb414f8c1e1352048c091029e04a22cdc3bd0fa908ee2cd823b0b29225e230845d0b29224e28185070952223e22e83f890df2cfc16f82e7041a2d1a412c7c50efa1e5c187882484d709ac101820d05bd186e30d802c90ab08243d882e4904b2b843d5482393a60d3a3c8c0330fee0cf43c883f290030c944f647fb84be064c0e542b985720b923f9c1750ecd1f6e26484cb0fb60ed43f9443988020ffc21c84928fe712ec3f7c50714f6140a3f5c33514d91f6e26484cb070a1eee25d85068f6b132451685008f63085418047ad8ef61e8a334c6090cd220022d5c5ab138907b637581ec8f53151c19e869c8f4700dc3cec33d0f23036c5c380310a8e14dc20d84508eff00dc3bdc33b0c8a29aa3bac68f0d160c0c305895c81fb052c07e83688ecf07340e4822d03511c0600c8a168cf719ec47486748ddf0cc4532443b8876124a16ac6ef0e02043416a47318bf605bc405455f802e1cc21d4c0d9075113862af81748147138405147518b82232a3a6c63d0ac11d0e3108968875b135c1d6473189e62de21d4c3a90ef5157e0ae899e852f157c14b40b18a8a02c22d9c4ab170511ce2d984728e5b15045544225804e08921f7c53d07dd1cae27189228e331ec45134127824e2cb238bc2bd15ed1c462738a92884310844c04417806a105a383c4211369040610a81008ddb0b0c52d412d8a4204b42a946c98c16195a357c0d300a11a7e20084030dee1194349c3450d450a7e3be876d17160a7a152c30504ee0a943f946878012178c283423d8d32190c11e4679964e1e2a309c7c10c261f12334c4410c11197e0ad800c8c63132c2648a2d0c3f140455385068bc7118420e45cb94c61a72288c7a909aa1e9430687a8868b00cc1a2447d867e1a8a20ac0330012105406f8506886b10ac5c743f3806600c432543ef8d52281a1d4c64312750e9e55185110a010dde0a08566862b013c4478507086a140a0e8c78307dd022620c872e80af2c5c3514049804a172c02b80490a1a205c5ad83f3022a187a024c7b90ae21e2c01287c100ae17340d585cb0112167c23e860b03a2) (ReplayFast.packedGroup 6 0xa34343850708aa19dc101820d14410a3e2908339015e0aec14743c3939a1bac31d863916210aee46f87b90f561e843de87970efa168c2a4428f8f721eac3d087bd0b4622e2065c071015e14042818a2d0786032c3da84d109ce047425d82bb139624244e683030a06031c14740cb8786032c1e486a700e2140c2b0811f15a61a622b0c6a70d3914de3cb877d0f160c1414743c9879201c428180c7069a1486057807109d71a8c30587b909ab1eac2d287a087930f0c03883c9091f1a9c49343c9878601c428080cb0a06036c06a87f5015e0aec4e683c906060b7401b840b0fbe00b43f88171169205821e4c0710d450f0e06580af00e214045168503072a1ed426884e7023a00dc25d846100ad0e560578738819701c406583310d42140420280af0d461f1c30587628197032c31d80710a06031c09683598d460d36181828e825b18ec19d86a2819700d403880af0d66172c34c4071819602bc01285310a8a151c0b2853100e22ac40f985090a821e6428d8b51043204b2038c0cb015e009429885470a8a01c40b2c34d006d01c603885410a62151c2a2851b015e059410c803682cb1e6446f87b90f661eac3d087bd0f161e5c2d683a511d622a430e8164869b18ec35382610cf501c606585470a8a01c4353834c80e30f244cb8af1143e035406580af004a14c42a3854506b201c401b8691072a123c1e1802c872b0e5444e843d826e00321e4c5310a82032c05780250a8a0f242a3835900e200dc348843d091e0fac01383c384b60f0a21ec89d07010d662988541015e1e6428d835887d700b430380d50cee19cc34a82e704562d421c0c5450a8e04dc19d82b901ba0e021e1c67b0cee1a543d887e287030b8427f89d486b3237c3dc87ab0f421ef43be83a50b5a23d436f839d07d62112197c265039a084c33b4137806e078c58d82de819702bc2a0873881770e243fe40af815e02ec3a681370d4e02c435285411226032c38c83030c7a0cbc28a8ab10a2624bc24785e712862294101800d006e19dc1a081190b8a0b1438882ac865f02c448987190c7a140428185d70826047c33381d0826f02ec05785411226032c38c843d01ee14345ac881709c6048c2e740cb8c7a150448380cb0fee00da05dc0af0a8202ec3198909065e00c42dd85c5026d0cbe0578359017618cc1c085610d4e0cbc2a08035078214dc56f86f6865f242441b8541065e16721c0c0bb06b202bc31985610d4e24242a085d70b8a19e21acc0bb015e18cc2a0890709d61fdc01b83c109a2132427383558976277a0ddc9770ed9049e06c87ee817702bc09381bb01750cbe1df89650942132a05dc0af024e02ec19783c10b290cbe2a085bb0faa242218fc33d01b61baa093c54116b2205c395811d07820efc40489651636242205dc59f01761f0c26a80af0a8211c448485610d660ccc01b83c1119d02ee2e880af0a8214042818861017611c409386470b222df401b41278a82140c484831f023e0cbc58f803709620f0427384bb09a102ee2a08503120e036c01b864711b502be05d80af0a1a14c440b87e1144e244c08f83c3106e2962057c0bb0c7a049c05789130d321c6407b80b1078629642ca883704721714333811f0682179c5a581df034103de07b81f18c7a1a644898ab1011211c41e886b281ef244c3f0850308e2164a057c0bb0c7a049c2a2854716a21ccc057875f14160e0431e80f708360f0c52c8837046627bc33385e681ef24ec3cd823513dd02be2a28547123602ec31e873316a2049c07b83c30012106c05788b281ef1efc11d40bb817603dc0f8850d0a0210142eb869d0d461a9424a41f183e218cc0ddc60b0ec21f0c0dd41f18a422ac405d80f7024e1a640f886a70cf203dc05d85bb024e0d541ac45bb80661a4a1aac6a306aa0cfc0cb803708ba16621acc0f70d4602ec0938507023e20f41aac66f068507c6351869908e21acc199835506b200dc44b860303e1148605d80f70a0210142eb86a30c1618cc3b185210b75175e28088970bad148609380f70176140423884050a42182c3b187618b621f02308c26306ce06d410b45d78a06047c3ea45218a021a8c18f8333112e00da152c7ab0f2e0a943be40bb81ee049c05d86330b8a1a64353867889ef001c17d87e6826f00cc08f83410fde141c0058385137102ee2cf80bb0a1a1f0c09b84d58c1606ee3e087b310fa1e8209bc0f701761434238859f024e14240dd8ab103e617440d586990d461acc199835506b20d2401b844509aa10143e185d70f821ecc3d587a10f7a148423b8611026d13563018ab103e329d400381f1042e0d5e0b1855c8177174407b81270a02140c20280bb06ae1d84354831f092b182c1adc7c109aa1ef218fc5030a021a8c08f8343032e0c7c01b43578a06031c24a8a98817703dc2808861080a140c2e8859f024e11c43b086b30ec6182c351805706660d5c1ad8afd163e12c401b84f708ba02ec0de859c8ec71f0c2ebc7af0ae6175a3b0c83b0d3a164e08f803688e3192454c869906621aca07bc0f70a62151c2a2851b006e164c2848ab103e611c22c9c0f70a8e15143198593006e1d7c298866f024e0e064ae801d001225042ca859716aa14141c0819f0962037c57e82c509ee03cc05d459381ee14c42a285470a36164c2848ab103e600dc238c79904321d7c096c7a10f66))))) (q (q (q (ReplayFast.packedGroup 6 0x24c2a0807103b21f0c1e680b10436230a058c7c70f1609c405841d98676076434d40938a8e1514049803686530e144a542b7885610942a8421b8b8e2822049cb29056e00e400480070126150428d8071079a032426d832911be086c3418446866701c414c8a4513d602cc218850486530f34194833f16ca067c1be81210b2e0f9425843298ede086c186c5730f79086e580821b08561094169c5510f650ade59487c30a820b4c3aa82b7067e0a645b2819311be06ea15bc541012601c41e6876f056e0c343e380b191be1a143de87c10f661eac058849b08ea086a186c7c30a8e15140388309083a0e144d8865e86132d5425882d5060b00341b2819b05ef0f942cb42d587660e1a15bc76f079a00a420f89490a0a1014207800d056e237c10d8685093614443d342d3812615142a0807109e612c45aa843109e61f0c169841d070a0fec00b865e85a710c4279840f001a090415bc7c30336165c2e3865e8483252c11ec3f907f6005c2e6421b96021a141bc83910e260596575855c8167173400c83fc8127151c2a28093006d02c63e087b90c1a0902049c0b10676024c17c80af86d2186a049c33b0d3602c405785470a8201c41cb80b30a0a103c262838105ce0ba41ae81e304660034064829101261f3c3a7827f04de1df2064c05f09e612c2059c33b016200ac2708071072e1a6c05788df0f86180c2a385410a3613fc06e80b3070e0e0400682db01fe06ea059c397088611ac01487c711be1f0c1cd83e114de0f7c25880650192117c4bb816505be0d7405987eb0ed629343b441658f8608cc11581c70ed62be43b440c98f8e237c0648ad7015a019c0bc84c10b1a1e92064c8df0f8602cc16f82330456071c0dd40b386ba0d8450e40b186761acc34d40af8676151c2a280710d361acc05980b1083a0be405740b18d6600ac1cb84e11642003406e8851057208cc11582e906ba23b4058875b04661f0c3a484b100a609fc34081ba81670e4c1d9859d070e08cc47440b18b8e0712057ca1f0879027632280c9136d02163d088470f5501c604e8085102e01c405782f7023e13aa038c0850a1a01c43f080b10c8a00da058c09d010a205c0b280c70d321a8c354834c810b02cc10d80af004a01c4316809d010a242438c823d078a02c40918810847b18b43f084190a2a2ac4396892f08ae032a058c071013a18b44848719015e18c427383c5006e204419f8354810f289c28085030826033c4978b6c810b1e6405787b90f421eac1d280b100e2027405980af0f721e842d680250c5a21140438179006601c404e80af0f7218b42838b4b047a106c30089430eda00340bf80850ef908f62838b4b12c218041328676816301c404e80b3015e1ee410d878b0f6600943d083a50b5a21140bc823d016200da11ec7a10b5a1a843cb887902c62e2c12f81c7038a003c00d82c1110a11b4169877c843701c404e82198c5a22fc15b416580e21dec083c7850f450416484869906661aca059c0b3013a01c40578165020a18c40838643006e12845138503078a04744084107820a02bc0b2809d0c62041c059807112120ccc01b84a10fc10416082860b09aa0b52082c1650432041c04e80b3020a00da10cc09d00e202bc3f08419082a144c1e3849708d1041e0b2809d00e202bc35982190c860c24083869d0e32048c4f241078f4202bc04e81650d6601c410c87b90436182c3cb87b30f561e2c11e877d04e222f41828106861302cc03882190c8600da10cc6b3013a1a620b2c0b300e2059432187a282cb027446d41078f32086c3cb87b30f5623243be851d07162a72059c09d00e219140648071013a19144db409d816614c405785470a8a02740128164813b0b5410d85470a8a00dc10c80b30a8214c43cc82d50692146c3d987a10f561f0445e83a511ea039c23b861507ae155c083809d0e390b5605787b8853b08ac2f3428f8bde080e55987b8816701c42a28531015e15042a3851b0efe02ca065c5e9040619da059c7a10f321ee42e987b30f2e1eac43b878b11ea0e74341849b10f20abc175816f02ce09fc35e86f305a901c603880af016614342808a2d0e56032a12ac4f106d5086e2d485ad0f3d042e1f9808681c70c343fc40cb80e202cc05787b90f421ef43d587390af216b4352865c81670a3c0658ab103e6142403880af01660a7431884d309ce1ee43d987a10f7a1e2c3ac82b510f6038c3e086a70d3a2a3c1f440e38b5a11dc30688b701c616ac45d82550ab21b2c10d83a302161f4214ec0b3051e01c40578329091e242430587b90f661e843de87c10b5a11dc12040b381960a3c03880af0166128431840b380e2032c55880af051e0c240fa80b30f7907d619c83c281671e5c15787a1015e1ee42d68579096607cc3be826f0166058c14089db0afe2adc34280410da502ce3be80af0f721e842d68797004a02cc18187f1053a234c132817900ce07d2059c77d015e1ee42bc89090d3a182c3318589104e1ffc1cd81790eda1344264878f01660712184c6b311b61e4434e833914c6201459e846109a2139c3dd42bb88d62262147c0cb051e02bc038804915620e5415d86a704ce21a43b786a70f721eac3d087bd074a16b42bc85870cf61a142228499080e163215dc7b90f661eac3d087bd0f2e1e2c2bc85ad06110a3e0578071051e123c39c420d81ba) (ReplayFast.packedGroup 6 0x1f845ab850282cb0ea45bb8b4a829302c4038804b072e015c2a085450a8e124c01b877b0c8a1294257873b09fe01440338165034e01ec0a485cd0e01069e2528397092625343e383890f7215c445588af0343005c50b4165816603dc304820f041208fc0bc8195033e1d6c082c76f05161df207bc03d118a179a059c8370faa0ac42ce40b180e2012c1cb83930712015c05880f70f8e02cc25484a5095e02742808503006e1e7400681051422045408e804903be1a8c34e84cb0c16177c359843902ca2dc400c4165817e086c1ae8363042e058c3dc8107934e1db2059c785016504163c08b4a81272acc04940f780e20e5c1c9805703e2244c31e87e114221f5415883648163015c025838900e20e4c04485470a8a003401b81e50c8a0a3c2f340938eae1e4a044c5470a8a18f41b28b51001a0f6c4384061854a1e2a025c057009601840f88513156201c404984a1095a02c40048107009202243218493006e0fe454183ca8113015c4db86a301120f42058c057009601840f884a10126144c03880b1009202cc24983f90736059401b80f70209059603084a100ae012c0f88513012602c402480710166124c1fc839b15620f2c3ae80f78c161f1c067c8490f7102d63d587590efa0ad42bb40b38066106453a40b1820e015a049c09d00ad01ae018877b01bd0186025850300ae027403080d911450186038804b0a06018435684b109ca015c04e85010862104c51387e101ee1f1c1e580b3001a00dc067811f005a1a8c0b881df0c162dba030c0710a0614042188057144e1f8427984b100c61eb453880f7099601241e583f88097012c02b8b510c8a1cca025c5470a8a00dc03880570a8201ac02580930a8e151432280610162001c004894b016a0cfc53381490d6602cc199843b137d02d62a0894d0d5e02d20a4c19314ce291435940b5829200e402b86450a82136c3e385470a36253402884ff0e5e2d9c39d85ed05fe17bc20f823504562b0c359836705361dbc3dc8759016a01643e087ab0e622acc40581670eed02d613f828103fe1e2c3d58ab313e60bbc3bb40b18052252405885050b9a0064218832907f900a601480270e76182420d885881632524282841b082600340168171031a2cd2030c0570c8a1504038806b0096024c2a38545094e2d5420d841308620ca41fd83f9016607040de8b35001a0184016825906060cc4156409389e612c45aa841b08620902032c33f15d9012e03880570c7a2d44058806b0a8e15142a08093016a13fc209810b0962014c0328061009605240168b7703b60854107895b09b6051c1988367047e065416441478ee209ea032c065001a009c33487828217129c1828051129a0df40cf82f6816b2d542f684b1046623142e387488163106c16a409389e60324258830900c6106c209800d005a07943c1821314fd01ae2a385450efe015e03880570a1a14c427788170a02180c035839711ba00f40198035090211742b2856708021aa40798147005a005c13688970f1a024c27b80de8127237c3e1876b0c060b7416c821702c61f92035c0570a621434280840500e2205c27784b100d608f458f406b80e2015c286853109de12c440b86ad00d61f1c11b406b8a62205c06d807109de143425886ad0a02241c2cd806b083a12041db8567016a0fea035c531120e102c01b40579652015c0b2809300e20f340358049021610c427e816107f21394058416188ba0e143f7410b80d6015c0b2809300e20f3430f84a1099602c2035c0570a26024c038806b0a0e10c4250810b00120582085c0570942024c0358507086201c4289810b0016058620e8b0d1125042e02b84a1012601ac283843100e200341d98b0d07f101ae038809308e201ac06c80370c8e2c34433406b80e2015c27e82d502ca024c3e18ab1034e0034351860b161605c40c88161039e1ef418685d880af01c404985030a0210140b283cd0342042c58f84b109e60d6c30587c700ae01aa0d0c0710126140c280816508e20c7c01580270672166c01b80df0bc6117444b800700ae16742e381a08673024c281811f0d46182c280840506b50c7e049850308e2140418f80d9090d0c7e03880930a0611c43e1850103b2002c18f841d112e171c461431f82ca024c2808503080a00a406f823d823e1254351421b858624fa0ecc7d703b200b4067803683b3103c006418580e21394279800709450596049807104362ac428984a911b60c7c0b281850672158c34e86b305f202bc314864b03ba1f5a0c2c0710126086c46d8ab1063e05943e383cd00d601c4049821b094212a446d8ab1063e059411e83550c95059632381d880d71f0c3de87c10f661d643dc877d0c1a1d3c26f8afb0ca622040c2846f08ea2c1c1ba83910e261c6c0b286d50756126c02a806a847b119422d823c846f1f043dc87bd0c1a1f0c11b846b0ca50d56038821b0a2613cc3e38035092608de46f87c303761ee43178b068437024c28085030fea036c46d846103b2192c5318aa50d3a1acc17c840f001a0d5c4ab41d9920e00da049c5470a8a024c01b40bb8b5e1c843834093812608dc32480710d2e15041e680bb10a202c205dc0930c921f1c46f80bb012619240388541079a02c404986490f8e08dc34b82e709fe192446f87c30c161ee42c4839b070e00344ab81630afd024e2a38545006e)) (q (ReplayFast.packedGroup 6 0xa4012806b0cf20194048811f02c2141a048c0070d4501ae1a186a28057012c01482fb0012001c03880250a02140c01586ad096213944f5806b012218e401b80d9023e1a7414c82930cb6198c165818f036a27e40ec4091800e140c02580c706b101ae00385030096031c29b402b89e612c40158063163e29c408f84cb0d3a1a8c330863314e5012e0038029091e0024003807100520094035804b0a2a2ac40fa80c901ba02bc31c8091006d02be0388029004a001c0258ab103ea037403580c9001202fc05740dd805201c40c280dc815f0b1c5588025006e120c06f82650cee084c05781c481bf00641fe83b7075e00340ee83bd05d20b7c18187f08097002400385010a06036c0258461006d012e0388029004a001c004804b09ca140c06a80db0fea140403589cd0d4600dc16e848308161f7c22e802d07fa00640578b7a80d7001c0388029004a13cc06e806b01b60cf405f85070d3a058433083f881bb0a3406e802b0a0d01ae003802900e2009400484f300962ac40fa851500d502fe19e86a280d713cc0a580370906100c00b829f14c20b140298095017d012e280850301b600dc015c483111d0026014800700e200d4018863b0d4200ac28a804b08fa01ac00483150fde2c7c046806180c2032603884e50fb502360a584f3022901ae0388029004a18ec0158031000e012c53a851501be058423e86a10cf20194046881100c301843ac406589e60c62025c029000e04b2015c00700521a8431d803100e2140c351830306762c7c25884f30559001e01584a9000d00f60ca8017038d00ae01485450a8e00dc31d81b7005215142a3803d006e01c40038af101a6012c02780c7132e2d5431d87e9094a00ac04e8536804b170c012402b872e00b412d89fb017e157c1f883dd07da0b141be867711be01aa003c0290a8a151c01b863b036e00a42a28547007a00dc003800909f614242a0851b00e2128425680510056136c4a68065004a252c1fc846b05a501960cf8862805700f400384a10a8a151c01b80090c6e00a42a08071005600944a583ff0093005c33c402b941619e2003c0290a8a151c01b863b036e151401e8547006e012c03880c9005218ec00480070a82019419f809d13d6048428284b1083a042c0158489004a252c0f783fd0092006204ec33f01f901962a08545007a151c01b804b00e20324014809d015e218a025c009005201c406e8a1f06760b8420e8489086e2d4c44e403d8a8e151401b807100960e4c01485410c76003401e8515156213ec255825b03ae02cc07980650ebe1a9c19880ff004a237c035867480cb1fa403282c70cf2096c2e4818d02e20712079c33b08b102ce19f8199047d00f6014863b036e012c57880c700e20e4c0068541007a1d540598537067e1932059caf1005218ec1c485470a8a0cec09b80d503c6217c4378b21031a235a01ec04b15e201c41c9800d005218ec1c485470a8200f42d98671129221c407980650292235a032c4f30ea6013605f89fb002e0b1201ec07109e600a431d85470a8a150419d813701aa078c3d883010fd221bc01e825b0332063433b82c507da2872025c5470a8a00dc014863b036e01c4014804d09f2012c0128541156214542a380b304b618ec33c811d02921d54032411d8cf2047416380b502f202c40aec3030559052616080170ff5047627987e90ea612b408ac55f058a02fa059c637009b00a431d81b7005201c402b8025009a027401482fb0c761504038833f0d3602cc3aa80fd80ca28a2059c4f309622d5403180ad06520664006819307f205cc207866b034600b204ec029004a1504038809d09b60b1c0a38053096202d40bc82a90c76097c0e580b107ea1a5447040b1838a057411f409d89e612c45aa832907fe005c154405790c6170c0cd8916809b00a403885450a8e01342588057004a15042798755067618ec04e82b90dd60b9c174889d03c6057411983eb05320fd41638767077902762a08071009a12c427987550676151c2a2809d164628a204ec071005215142a3804d0962015c2a084f3067618ec04e800d03c621bc057c1790169027603884f3058e13fc0148025067618ec005838707be0f9c05881a5013a0354057802d05b62d8a058c32f0fe5015e31d8305129e0e14025404d809a1ab44ff82b8809b0cec031804d040e0ae2026c063094e151c2a28541005201c427f804b004a0134006894b026e0ffc174885f002e2e141de404d89fe002c1c3839b11be150419d85470a8a015c59180ad157e05e402640578736150427f8063094e151c07e833b005218ec0388057034a0b1450e83e3013a02bc01682db0f0d027646f844300d717bc0dd4057805200942a08063094e0cec2a2807104be005c50b8489015e217c0e3817911d61ee2026c58d0f71012e16a886303360032024c25f0ef100a602b804b0a621434280841300e2205c3f084ef0052013406c84b1006e0e2432281650d4617bc05982028053015c0258531102e01c428687e1144e00a42778049006e1e741d3800d1422045408e81df1226159c2b487c707da1aa425786a313f6182c5b882cb00d5012602b804b0a62205c038850d0fc2289c01484ef09621ab401b879d07de047c08e8913103201241e583ff002e02e4035c293055100a60188645005201aa025c04b00ae02c40a484a9013a) (q (ReplayFast.packedGroup 6 0x17140cb8598834f150c29f803683430b040d041a5899a132404080c680e30efc1e0807083472b9c33b41a18106207a0cfc4f51401066e294824c83330cac1968036831b1aa443a418589c60f0426441758aa2154c214887e82e7213c31289c082cb29741484161854609bc0884095828a1aac04a410f821e1a3a0afc19711f20af452e415d828a0afc1b7415b88a6087c36a414d8bf60bc40b786bf0fc9052e18988ee82931864188868c828f146c26385ea828314944e98552826f266c2bf857d02ce0382098c49108ae2412096c7b308ee1f02004c4990011049e26e885281a3035c480400d81a2003206bc0d70019017602e800c807300e400641218eda1d443d0411f802e1f2a08ec8cb0f8904663d9879702621d6208bc7c50c261a3208ac955006e18fc433410b884e2862082cae70b3100ae1cd802a81b3110408080d881ff099c55140fd890a14bc2b540f984c22bd202fc9f313ce017c14140f78a7614f401b40f388c6049401b400b801625aa071c119022e0a62070c6b9071a1b2a06fc63f1279037612785b5035903661708b4d01f200b2069c1e905c9032e1d9839307f103261df84c90a6a133403584c8818f08c411d40c5864e00da05fc5c504d20712059c2f9064e0db2058c14509ea086a057c1970b8a06c2047c4f5002e023a04ec68b04521a3a04ac2c31051024e140827d01da080436040918d0209cc13a86bd12fe1b64313858a811f12342e48400811b09a42e487ec8113018c0a080bc810f12341fd407d8bde2aca03dc517121d01c6040807d10e60032035c4c7024a08ea032c4c9046208ec09284cc80c317e4519405f8d6a0bcc35b4057824a013a028c0170586012c1348af30dda00dc09c805104260814108861109e606e2028c01704d20b0c57986ed032205d2012c2c3002e00940e5404f800e1532026c13f1265012e0ca825d0395012615a827514a500c622d84670ad900ae0bc859880530abc3cb402782720382012c6ed02b606a2004c49b0d060a9c07188c0800f01c401480070a621a9458940078052001c3168071004a00c428a8ab1125e0024353804a801300c45588029000e18b428a892f12861d74013800900e200ac024800d0d460c0c08c834114ee0ab4279805f0099012600380710052009401380310c5a2ac428a892f006e120c20c80ca8063001c3f08027001200a43168087006d00ae10c8028804f01c401480071556009c28a8060804f001c01880090a06289c014862d00e20094024803500560e2401384e51212132c11c804f001a2cd43dc81630ae2168c2c0402780e200ac1c480290012140c0038a270c5a11f401280490d421dec01880351556129403081d10d321a8c01380d30bde19ac11c800d0d3e2cd40bb80170125012601880350faa244a015c0070ef60024014862d0d4201240324009800e15142a3802b0011012e1338674805700dc01486a70ddd0026003802916a2002455884f904490026014807100ae0e2401280070c5a002434d88a515020a3a004c02900120bec03880570726151c2a28007155618b42578061005605340258103001a13fc0f285ec805700a4003807115560184013862d0056015c257800905f60e4c2a385450a82146c0128051037e19dc0e885e701ee00340ba846b07da040c52a874b0256019c03d81c70ee204143b286dd09ae155a028c029000e01c455580610c5a00ac02b84af0d2a002403580d300a21414033807b0bc21dc411f8179020901ae03883930052151c2a2862d011200340f287b701660aa202bc5470a8a00a40038057156213e4112803680af151c2a2803700ae00a400480070092057449640578a8e151401b802900e2001c555805700c324bc0af40578a8e001c024814d005218b4038802b0d2a002417d8541004a012c0478057013a0b1c26d82fb028e014c08184ff0bda08cc05882a88097034c4d44049805201c427984b100c624bc5bb8afe805719b414e40098a8e15143bf8007800e01c4014802500120e5c015804909521402024c6a703d62374241886b0ce6099c303402b80e200241c98007005200ac2d9804903d618ec31c85070c3e143c01b867900962074006806b00c2063c14c406b802e27ea024c02b000e0124032c15d0d4501260048065093e145401585b300e20e4c00386a3103a052c0358049018901ae1a289650119019600380090a06031c015834d0f1900ae0048007005200ac0f5863b0c721142015c07100120e5c0148007004a27340158515156212ac05f806b011a032403286a280d72734014807100d60cec01b8a6115fa025442a820c80d727342b18909012900ae00389cd00e200241c48029004a140446e845d112e120c530802b0f1a01961818b38805713cc200801711ad00260038029001200ac35380650c72281c01b406580521a9c34c404b824e00da015c06500562ac40f985090096002400380290c9e01c41e6806100d61a8c3198639006e02442728a0e8123136c15687590f661e2c3d587970f72226c15a83071722147443d839e80d7012c032815c80c3001c030406580e213cc0258009000e00a40128065130601ac01b83410d461a743198661034219e2035c4830092100a032c07109e600ac0258009000e00a4012806b0c7219e401b8065002e100c330869d0b4e046425689fa80d701c40258009000e) (ReplayFast.packedGroup 6 0x132a059c2690b8a1aac392867d0c162b9c05987dd0f1503c600f816904920aac141835304ea04d437a805a81df1e5c512811d0f2e1db455e85ef03e617dc51289e302ee1ef4181817908f618ac2ce8a1315dd023e02980590eb213c425c400f8f82261436886cd0ae61c2c2c080770712003c04487a113b600440f4809302d61a12044c5c3091a08fa01ec0ef01e20a0a016c4ef091a171400b803d011e100c1cb802d045e022450580f2827b077c09e808c833f16c40ff824b0b06196410a83cf08f103e624685c3039d030e35582bf028a13c407c80fd018600da08dc5c309de067c51f801915ce046c48687ec839b068c0af8234804b057c0e6802484a3066c190424d8c5601420e6c26905860732123c50304830354497800c83eb13a424688030ade0a5c0d6416b82da15cc0b5858111b20a041c782ef03ea113a11fc4ef080507c623b826f0b6207c432c892b14821aea108c99d01790206041823f01022634108423f89da1f22106c20d0d1d08060d38200847b05b412182b711f9082e4c7883312da09dc18b820a840324e44b440c78b8e031a0d7c9250d6d04e62f88138806706bc0888317128e1f744b6897d006601bc25b8200830f148c292818682d715cc2fb816b0afd061e017887f0e16061a0a9c27105d6054c43c41c389d20ee4491418786a228e41a7415782ae061a055c6d5015602f40a881c31391063e25a818e847709cc05e4139899e1f6409c42138c7e086c1094237848e018432a421b8a6600da109c6410c7e25a2107c03703ce0cd4302420193361a120f5c1130a5504e644a81590c1e1124089813883d309cc10741c385e60182092c41b0249063e267807482bb104c00685048273063c40340ff833e03fc0ae412587260b52091c5db0bb2188420440d788361792040c1390101009e279804d03d2171c00b8145004e02c2060c4130a0901464c38a490bca106420d8413018200dc17c80d680671864100402580a200cc012407b8bca22fc5664027943a0494091807b005a009c0f581c2801b036c560800c83c311dc0f085aa834b1a2c15d855080e3069403884ca839b005c2e48a2f0426073202ec0d501a6040c02e841b0a09020604084ed0435068e151877c806b149429186890cae1e2443688ff03c900962e48269006a120c0d18024846b0acc3b6423385ba077209ec13d15cd02fe1818094803709a400d80be830315e4443891107620604001418f8446063a112c82d044908c651b88310fa1067631089a4824304843ac4171935e01844444165856a1d6203cc19d02c900f604783b7002e12340658265007a084c0b88677172a01e457341058b8a065c082422f8a1a0dda087c529021e23d20f2c1e504ad0036524800c845702dc4a241b5854606d2013c4f3004d07ae1ae81ea80af13cc02b41318262125a0a6c2af029908a62d1880a80a3171c0284227835a2caa026c4f30099046e2e1811a82bf171c0af407b89de01ea044c4f10111071e57389e880e716b41d288a900e6189431386e88037071c161801a844b28dc04e86d48433297c3c5400d801a179a08cc7ab12a22c3c25e410b8f660464085418f831e074a10bc2af131105564c285fd138604bc39f83130622268401740ab82da25dc450827d01da018203ac71504ea02aa01fc04500e9000e0c381550006177201dc03f0075010e41882770086000403a42158b7e06ca072c1d501c908461da8036800b001436d420f84ea1af2106c30311f1064e011816f0a160a043f281930e69082e4fb80e48413065c06f8207833223e20f0c78904a104161e08104819b1b544ec83d4818b1704214842d07b100362f281e703c2033401b840d082e0032060c325018902b6279804d015a04e406041d789e2075a102c9bd0db1080e0a88279050d072e0a88188807b005c0e3803d032200dc5ca8078828305044b38320837f15c442281bf0179072613483708277276c048403b80760a22061c13b00fe030a06bc0d705c1064e4d18924831f1b9c3e840638776240a026c0630099031e46a83b90a86031a08fc68104e609d42c0800513c10136161804c82370edc2418400815b005c1608057006e064c0e5825d045e02b448540c180fe047a02bc0170582015c0168a570726046c0c78b6b0181046e0e4820b0395015e1cb847f0805013e4af8057009e046c06142018c2e1f4205ec6d90df6061a03cc13b00f202f2035c83911aa20342e1863500d507de37f87d08017064400541f58dc61b3208ac7ab09c61eca086c5c70229010e13b87dd128e0c5c4b6831d0222114c03a802f008a010c381868511ee0b5c0fb85d481cb0b4416b80e50219067e0a2819e830b14d40c241f18b7a21f20f7c567015212c20f4c5c7077213b40d240cd83d2078406b80cd082200b20f5c35f039607340c88aae804f005c1618145016228740928123036e098c013400d801a00b20eec29103ba0a620f2c86d04a1078e3e28b33019d077e2778a0083bb0b044f541db930e00da074c0db1711029e07480ed014d076630987b883af020c0e08983131a14d401b41d18b8e20f20e7c8c5150a19da051c0a310ae1d420e2c7c113761ef20e0c539141d06fe2c682270b1106f6189882281832e5406041b98d5609a42468a8c836f2a8c12a40b3827a1aac332848b016506d6137831c835b14d429c80368353)))) (q (q (ReplayFast.packedGroup 6 0x20d428085030826218407a813103dd004e1e681ab0a1a009c2e9864f0ec2161425980130f2e05240a5802f0dfa1c0c02180e915ba006c2f781cb14961df40cb859d014a17b411985048027136425983cd035614342a780270c9e1d842c2802d0efa09bc49a8111006600bc3e886d50f161bf4362801d0bde072c441806d00de004c4cd87e502ce221435c402d8a1a009c0cb802d041a146c28085df014a1672016c937040d009e32787bd160207140a7889502b2088c2268421022607da007c0250a1a002c3d081c30f5620ac01685d3004e1e5c0a4814b005e1c0c00780438f2e1e2c1858152804f171c0e1850d02be009c59c800f16bd00b632787bd160202ec0a740258a1a153c005864f0ec21db45c5801500d203a43de801b0bde06ec12186c7004a19fc34084d3022a13c427788a1105a1d643d080ed00aa0e3c0cf81ae804b1db40dd82430d020e2450d400b8f8a002c3e0401b926e076a007c0e90219002e00d85c50356003c3cb803b004a1ac43d9802d0f42002c02180af0362216c3be40438f2e28dc2db81ab00760b343de87d900860134188899480871e5c0d585ef0bea010c3be811d0e1e06d40c340438b8a065c01e8ae7020a0b3c33a403d81b6022c2a1833701c604a2005c7b30b8a1eac587882f0f2a1a2c1818197015e182c0ee88fb0532002c0d482c1153607b2016c7b30f2e0f3403587ab161e25443ca80af0f7a28dc417868b0606188431188fb0e520b040854025801e006c0d5803b0b8a14340748ae7005a0094296818509c620d40648048804b1e5c2c287ab13d200940a5877d023a15cc0da8ac4805b00b403588250a1a03a40e3403b8f2e1e2c185827105d6231c4c5809b037a087c0ad870503f2094a012c7970f5627a4021401b8f82003c00d8745157a2e2c3c58053004a06ec363830d05d200f4497851501aa0ae41004025957a006c3a2878b0f2e1ecc5c5876d0bde03bc03587a113b600f43de85f5004a1df408e881b036a00ec11889c3155900f6315898700f6145410040258f4213743cb8a3717161db4012803d09ce05f2029c00f00361ecc3cb8a370b0a25443d58b0f0d16027402981bb0cfe15cc02b4053801e006c35887450f1625443d58b0f00a61e8404e868b0f661e5c51b8b8b0eda1614077803d05fa05542178966807b02743458a37033a248401e817480a71a2c30587b3105e0c0c3cb876d157a0f3402985ef037608f433f82250e25014e2e18675045a09aa00dc01b038614b40c284e30992132c1df86790093143459285030a02036c4308873096203d405483d28037143455e876d17161e5c3d58219003606ec36385830d020c34174838911420124029892f09620354081855b0a05006e3cb814b043214342f780ef00920c3400d80438efa0474137870f16ba234a00dc5ef1716006c02140498c5624dc06b89871492086c592404397162af43d089db0f2e0c343de85810bea0e2401284f10962014c140827500bd00963d08b8b0eda0b2c3ac8121014601640bc874311a1006e55e801b07121604186862b01f2179a00dc5c309de123406580890962006405c80791729003e007804903561f043d98ae30efa009400d806b0f4216dc0da89290b0a010c3c5808f009b0c343de857f0afa1f640ce816707160e3c3e886e70dfe074c0914043862e20cc41882030409006e00780490f820094571877d0f6601ac3d085b7036a24a42f784b304de1f042e281ab06921614021878b049a1ef42fa819d012600bc0b181670dfa006c0c481950322220c14381a700ce0c0c26883bf01a22b62021c1b50fba0c5c4188ac500861b543ec85f510f61ada012cae30efa09bc13485c50f6625443d58b0f128e1e2c47881b50d16182c026802b004a1e841ce805d0b6e01c202ec24d0bfe24bc17c8515027e0172038c30d0f7a15fc342819d02ce126c3e9402b8f561df43ac80b5005623ca026c68b0c1620bc3c585ef009a093433b81a502de1ef4235842f0c46155c07586b6809314343e085c515c604f43be80b30bde06d40b080770a5a138c07980c900e2132c3a3843f009101de3d085b70efa09bc2e281ab0b0a1eac26c807702f2054400d818902c61be437e89db05021ae40178527134501de3be80b5017e0a1a007c7c1001e01fc3a28abd0eda2e2c3c5807703760c34047c24d125e1454400820080ef1e2c1a485ef049a1ef42fa809300d61e844ed8011869209bc0f4877d0e12273c3ac801112b207f403b407f801e25443a2858517161eac587868b013a1a3c02681bb0cfe15cc0cd8057905a0bf2026c60b0f160d242f780510f7a17d431080930d0609bc128404b8d16182c5c5876d157a161402581bb047a19fc2ba87130e360eb2025c78b069217bc028830d0f7a16042fa8555023e024a007c50d0f821aac08d800f0a5a138c26484cb0aca09542b483bf0916050c1cc8049831612c200ec051130e084a007c50d023616e4286811b003a0d243b68b8b0f561e844ed84d9009601343ac812112b20124007815104861b1c35e838f03f61b32026c6ab0a1a0514061825501fa1df428d8533116a251c01b82e907061e2a007c95903fa0314007404b80961df445a80ed1035012e28680c3011e1d6444f8011014d009e161804d0162005c013804b00fe015c01b40f38b8a0324315899312aa233456c81ad1512) (ReplayFast.packedGroup 6 0x210411b851b161e047418780ab05e6260c0ab89730eb1000e00480010f8a002c3e38a430ae205cc3d983490c261f04345868d019e149436a86c30e0a1c7c00182cd064209bc518868503c2247a001c009001600043e387c50ae205cc52187b30c261a2c29286cf0a3e2c3c3e088410d1a2c743c581ab002e0c5c108400180161ee400180090f8a168c521857102e6193c3d98797146e1f4400280010f56003444584990936005435c40058b46290c2b88173146e1b5438287d10e461b6400f802105e604bc10e816d1162269c13e85fd03d20dd444640018b46290c2b88173146e1f44370800105e205bc55a89e70d8e09d442e8a3c8003168c521857102e628dc3e886e10d9610d45c880050002016c4f940058eb212cc2d18a430ae205cc3e886e10db20014341844f1142003c187868d007e234a007c77d026606fa002c6cb0d0a09bc13a81e90efa04dc070886508460e6c1bf40038692193c004800b0f721ecc3e285a30ae205cc521800f002212cc00b8683156a000c16680130efa044436786c3005e2674393870303a600642e98241000a2acc1bc849d0082011413f88d305d20c0c06982e30072079c20d81a70a0d00162d1857102e6290c34181110d861d04367899d0e1a1b9455a85fd004210d421482f504fe0104227800509be0dec51d85511092026434488d280331f143de8b3303c60dec2ee401380261ee2001c7b90b46005c3418ab5148615c40b987b30f160c6c367802f0de21c0c001877d16be20cc4b689dd03060392001c7b90b4615c40b98a430f660c6c01787030d9e005c3418ab5096606ac14280030ba626740df81d507360dec432849d0eb202dc0208047008a0e8405082d705d204ac181843280071ee40b986d90df61b0c39387bd1666000c44340178f7215c44b186850f1609bc3be8013857a0c8c11087eb158e20fc0bc808b15f600dc3058b3300c60e2403e87cc80231f142d18a430ae205cc3d9864f0f562544445882f0f7a003424c849b00221e2c12080130efa23c43fc873d11d5004e1a48285028214240608ae48023168c521857102e60c6c4d686b902ce08a42c0842d003100362b88685099e09d4006400f8f8a002c3dc85a30012290c2b883490c9e1db45c581bb0e8a2c7408385ef085a024c341826f04e609d43be800d001e0904572851302b900363e287ab12a204640cd87148013001c00587b90ae2168c3e2800d0356153c5218173002600443cb80090f82076440988430d16044c187823b015500263cb85d30c9e005400487ab0a1a14b4123803a801315c42d181731486052c00440158ae2168c139816713e6085c13e880b0b0203b45c940098b4615c403a88eb037e09bc00486848023153c0d587b90b4615c43e28a43002605cc00a84b300221f040ec881303d61a2a008c4e3002e004200cc6c30db21d040f48018802f1aac0fa8519037100562a781ab0f72168c2b887c51486004c3d580150f82076442588130d16044c0c740158f56174c3dc85710b4605cc52181ab0a9e193c2868015010a2d143d080cf09b2043c36186d9019a1d0437d8017017a055c0b381510b0210b400ccab50bf9005e479868905410056277808d147e2b02009c7b90f8a05cc59987bd03c61a2c346811308961bfc29581730db21bec0c080748023143429687b4801f1ef43dc88b10bea269c0f183750022047a006c00b0f7215c43e28b8b0eda2afc2a781bb134e290c0b98013001a1f044ba81d90b42204c4218a310d160dd4089809101560c82006c5d30f721db45c589a7085a15c40b98a430bde153c327800f0f1600543cb801702961eac286852d001a140a00bc6c30e8217f41788249147a279c078809f036500563b687b91716269c21685d30c9e003c3c585ef0692024c137877d0646005427181c1158229244f68226802b1a0c3dc857102e61db44d387ab002a2d143d084c302750056137877d0d560e241e684ef01fe047c00c8373010e0f2c4a5850d1271003e00789911309004e3dc85710f8a05cc5218b3303c61a2c346817b022601d4295400b800e002a007c2ef05d9002e3e2800b0c9e16143b080270ba6003c3d989ab002606ac00a87a1025a005c3d5801b0f2e052451b802f0daa1bf43818043003a1df408e826f12f605c43468651039500760cb803d01be2b74107401b835626ac1a482090efa09bc49a8111005e1b3c37e870b0de2082c3c5801b0cb2079400f802303e1006e1a485ef0bf601440f286c8802f13744d5851f105e039c4fa8127013a0e744e9802f0daa1b64385806103d219640c9834b03c900563d985c7018e04943d58b0f12a220bc34583030c16074408e802b16be0144279801705861dd406c804f1649004e005800f0f6626ac32787610e8a1db45c5801500261e842e8812d09ba091400d87ab003a139c032839b08e600943cb824f029a28dc43f835305e61b5a012c2450692273c3be826f022222d440d87d101da1b2c049857a803b1e843b68121101e08aa00dc4dd1356147c07389f5024e274c36786d50e6e01842f9850a8027002c3278015004e004c3d588d5101a069c0a38641047229aa009c00b004e04941e6864f002a2e2c3b6800f0e8a1ecc26b851f105e1dd4025879506061e5c577817901b9003e00580270c9e009400783cd003620ac009401b8a1a153c3d581150a5a)) (q (ReplayFast.packedGroup 4 0x1f144d584bf00221eac58780e7105e049c084871c802300140d089cf068d003e00481cd001b002c004c009001a08d4000400d800a1f040078001001a1eac00881a3000e07643e2801705861ee42d480070f8a0b3409c80150f7900463c580110f560b0c00781450002068c00c86a9031a1c5c131801280331ee413880050f8207643e2884d002f1ee42d4854b019d004600780050f821ee40eb877d131e004200ac50d0fd603a448c8036802703dc0db4011800e1f12007c009001e00443be8007046a1db400287b90f8209bc0bf828b00ce16a43e281d90d16163c28d8815161d0046003800f000a1f140ec83470d16273c587400f801e068c000400f800e00143e281ab0692003c3d0808101f5003e3dc80050f8216a43d987c5025a045c01a83f6800b00040148001000a068c5718234800b001c0028001046a00a40b286ab04d200040d18095039205140cc848509e200c42b78101052900160008235056a001401481a30022003c3ac40118f8a0ad41428951161e1eac3dc87a1021e01ca007c5c9015900360d1823503ae00a2002c0050013059400040058002068c0418983034e00a40d1898d0469000e2868919040d0006003800b0f72002c00087c700121ecc3e2857102e6290c0018797146e1b5436c86fb0c261f0434589990d1a) (q (ReplayFast.packedGroup 1 0x2400287c10f8a00340d182350006009a005c009001e068c005400f801e1d6400482b50015003e00387b3000a1f0400787a10b7a04b404b80090692) (ReplayFast.packedGroup 0 0x300520002001c0070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2302602 : (runProg 6 (evenMask 217) (s2302602,get4 s2302602 0) p2302602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h45 h58 h59 h61 h62 h64 h122 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u106 := (R (R (R Z4121 u42 42) u62 62) u126 126)
  have u109 := (R (R (R Z4138 u45 45) u62 62) u126 126)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u50 := (R (R (R Z4151 u62 62) u114 114) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have good : Claims4 f s2302602 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u6 Z1077 6),Z1850,Z2783⟩,⟨Z507,(R (R (R u26 Z1293 26) u58 58) u154 154),Z2042,(R u57 Z2927 57)⟩,⟨(R u70 Z679 70),(R (R Z1533 u90 90) u126 126),(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3521⟩,⟨Z911,(R u65 Z1670 65),(R (R (R u50 Z2565 50) u58 58) u178 178),Z4080⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1122 7),(R u6 Z1912 6),Z2820⟩,⟨(R Z550 u140 140),(R u26 Z1378 26),(R u122 (R u106 Z2155 106) 122),(R Z3262 u123 123)⟩,⟨(R u71 Z727 71),Z1555,Z2389,Z3661⟩,⟨(R Z945 u67 67),Z1751,(R u50 Z2648 50),(R (R Z4111 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z377 1),Z1163,(R u70 Z1951 70),Z2845⟩,⟨Z577,Z1409,(R (R Z2195 u59 59) u171 171),Z3327⟩,⟨Z778,Z1579,(R u109 Z2420 109),Z3817⟩,⟨Z993,Z1789,(R u60 Z2667 60),(R (R Z4163 u62 62) u126 126)⟩⟩,⟨⟨(R u106 Z454 106),Z1198,(R u71 Z2000 71),Z2893⟩,⟨Z633,(R (R Z1477 u89 89) u125 125),(R u60 Z2243 60),Z3413⟩,⟨(R (R Z840 u89 89) u113 113),Z1629,Z2479,Z4036⟩,⟨Z1039,Z1831,Z2736,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1093 70),(R (R Z1874 u5 5) u45 45),(R (R Z2805 u114 114) u126 126)⟩,⟨Z516,(R (R Z1345 u59 59) u155 155),Z2049,Z3231⟩,⟨(R u7 Z694 7),Z1537,Z2329,Z3547⟩,⟨(R Z921 u3 3),Z1693,(R (R Z2615 u59 59) u179 179),Z4086⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1130 7),(R u6 Z1921 6),Z2829⟩,⟨Z554,(R u60 Z1384 60),(R u122 (R u106 Z2160 106) 122),Z3300⟩,⟨Z735,Z1564,Z2401,Z3689⟩,⟨(R Z950 u67 67),Z1763,(R u60 Z2652 60),Z4128⟩⟩,⟨⟨(R Z391 u137 137),Z1174,(R u7 Z1967 7),Z2850⟩,⟨Z586,(R (R Z1425 u90 90) u124 124),(R (R Z2217 u105 105) u123 123),Z3372⟩,⟨(R Z787 u72 72),Z1587,Z2425,Z3854⟩,⟨Z1001,(R Z1797 u67 67),Z2692,Z1001⟩⟩,⟨⟨Z478,Z1207,Z2005,Z2897⟩,⟨(R u6 Z647 6),Z1481,Z2254,Z3425⟩,⟨(R u26 Z856 26),Z1635,Z2484,Z4043⟩,⟨Z1048,Z1835,(R Z2750 u125 125),Z1048⟩⟩⟩,⟨⟨⟨Z161,(R u70 Z1100 70),Z1884,Z2810⟩,⟨(R Z524 u67 67),(R (R Z1370 u89 89) u123 123),(R Z2060 u72 72),Z3245⟩,⟨(R u7 Z704 7),Z1543,(R u109 Z2359 109),Z3613⟩,⟨Z928,(R (R Z1715 u2 2) u42 42),Z2626,Z4094⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1146 71),(R u70 Z1935 70),Z2836⟩,⟨Z560,(R u26 Z1389 26),(R u106 (R Z2165 u105 105) 106),(R (R Z3313 u124 124) u126 126)⟩,⟨Z758,Z1569,(R u109 Z2411 109),Z3703⟩,⟨(R Z976 u148 148),Z1774,(R u60 (R u50 Z2658 50) 60),Z4143⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1184 u8 8),(R u7 Z1977 7),Z2863⟩,⟨Z612,(R (R Z1450 u61 61) u157 157),(R (R Z2222 u105 105) u123 123),Z3378⟩,⟨(R u1 Z795 1),(R (R Z1612 u64 64) u160 160),(R (R Z2456 u64 64) u176 176),Z4020⟩,⟨Z1022,(R Z1820 u164 164),(R (R Z2699 u114 114) u124 124),Z1022⟩⟩,⟨⟨Z493,(R u57 (R u26 Z1223 26) 57),Z2022,Z2903⟩,⟨(R u6 Z653 6),(R u26 Z1492 26),(R u106 Z2262 106),Z3446⟩,⟨Z872,Z1639,(R u57 (R u50 Z2490 50) 57),Z4064⟩,⟨(R Z1056 u69 69),Z1841,(R u50 Z2754 50),(R Z1056 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1110,(R u109 Z1892 109),Z2815⟩,⟨Z528,(R (R Z1374 u89 89) u123 123),(R u57 Z2078 57),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z720 71),Z1549,(R u106 Z2368 106),Z3641⟩,⟨Z935,(R (R Z1742 u66 66) u114 114),(R Z2643 u113 113),Z4103⟩⟩,⟨⟨Z368,(R u71 Z1153 71),(R u70 Z1944 70),Z2840⟩,⟨Z567,(R u60 Z1393 60),Z2185,Z3319⟩,⟨Z771,Z1573,Z2415,Z3754⟩,⟨Z984,Z1780,(R u60 (R u50 Z2662 50) 60),(R (R Z4156 u62 62) u126 126)⟩⟩,⟨⟨(R u26 Z433 26),Z1190,(R u71 Z1993 71),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u109 Z619 109),Z1457,(R u60 Z2231 60),Z3385⟩,⟨(R u1 Z808 1),Z1622,(R (R Z2461 u64 64) u176 176),(R (R Z4030 u62 62) u126 126)⟩,⟨Z1032,(R Z1825 u164 164),(R (R Z2722 u61 61) u181 181),Z1032⟩⟩,⟨⟨Z501,(R u57 Z1231 57),(R Z2033 u8 8),Z2909⟩,⟨(R u70 Z668 70),Z1510,(R u109 Z2304 109),Z3500⟩,⟨Z898,(R u1 Z1649 1),(R u57 Z2499 57),Z4072⟩,⟨(R u6 Z1069 6),Z1846,(R u50 Z2765 50),(R u6 Z1069 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u70 Z1086 70),Z1851,(R (R Z2800 u114 114) u126 126)⟩,⟨Z510,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2043,(R u57 Z2928 57)⟩,⟨Z682,Z1534,(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3524⟩,⟨Z913,(R u65 Z1673 65),(R (R (R u50 Z2567 50) u58 58) u178 178),Z4082⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1124 7),(R u6 Z1915 6),Z2821⟩,⟨(R Z551 u140 140),(R u60 (R u26 Z1379 26) 60),(R u106 Z2156 106),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z729 71),Z1561,Z2390,Z3663⟩,⟨(R Z947 u67 67),Z1752,(R u60 (R u50 Z2649 50) 60),Z4124⟩⟩,⟨⟨(R u1 Z379 1),Z1168,Z1952,Z2846⟩,⟨Z578,Z1418,(R (R Z2196 u59 59) u171 171),Z3328⟩,⟨Z781,Z1581,(R u109 Z2421 109),Z3823⟩,⟨Z998,(R Z1794 u67 67),Z2679,Z4164⟩⟩,⟨⟨(R u106 Z460 106),Z1200,(R u71 Z2002 71),Z2894⟩,⟨(R u6 Z635 6),(R Z1478 u125 125),(R u106 Z2250 106),Z3415⟩,⟨Z845,Z1631,Z2480,Z4038⟩,⟨Z1041,Z1832,Z2742,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1095 70),(R u109 Z1880 109),Z2806⟩,⟨Z519,(R (R Z1346 u59 59) u155 155),Z2051,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z695 7),Z1538,(R (R (R Z2354 u42 42) u45 45) u62 62),Z3550⟩,⟨(R Z924 u3 3),(R u50 Z1696 50),(R (R Z2616 u59 59) u179 179),(R (R Z4088 u62 62) u126 126)⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1139 71),(R u6 Z1923 6),Z2833⟩,⟨Z555,(R u26 Z1386 26),(R u106 Z2161 106),Z3310⟩,⟨Z739,Z1565,(R Z2404 u45 45),Z3690⟩,⟨Z951,(R Z1768 u3 3),Z2653,(R (R Z4130 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z396 65),Z1176,(R u7 Z1968 7),Z2855⟩,⟨(R (R Z602 u5 5) u45 45),(R (R Z1427 u90 90) u124 124),(R (R Z2219 u105 105) u123 123),Z3373⟩,⟨(R Z789 u72 72),Z1595,Z2427,Z3866⟩,⟨Z1002,(R Z1798 u67 67),(R (R Z2694 u114 114) u124 124),Z1002⟩⟩,⟨⟨Z481,(R Z1210 u72 72),Z2011,Z2899⟩,⟨(R u6 Z648 6),(R u26 Z1482 26),Z2256,Z3427⟩,⟨(R u50 Z858 50),Z1636,Z2485,Z4044⟩,⟨(R Z1051 u69 69),Z1837,(R (R Z2751 u113 113) u125 125),(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u70 Z1102 70),(R u109 Z1886 109),Z2811⟩,⟨(R Z525 u67 67),(R (R Z1371 u89 89) u123 123),(R Z2061 u72 72),Z3246⟩,⟨(R u7 Z706 7),Z1544,(R u109 (R u106 Z2360 106) 109),Z3632⟩,⟨Z929,(R u106 Z1721 106),Z2630,Z4096⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1148 71),(R u70 Z1938 70),Z2837⟩,⟨Z563,(R u60 (R u26 Z1390 26) 60),Z2170,(R (R Z3316 u124 124) u126 126)⟩,⟨(R Z760 u8 8),Z1570,(R u109 Z2412 109),Z3706⟩,⟨(R Z977 u148 148),Z1775,(R u50 Z2659 50),(R (R Z4145 u62 62) u126 126)⟩⟩,⟨⟨Z421,(R Z1186 u8 8),(R u7 Z1978 7),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u109 Z613 109),(R (R Z1451 u61 61) u157 157),Z2223,Z3380⟩,⟨(R u1 Z798 1),(R (R Z1613 u64 64) u160 160),(R (R Z2458 u64 64) u176 176),Z4022⟩,⟨(R Z1025 u5 5),(R Z1822 u164 164),Z2700,(R Z1025 u5 5)⟩⟩,⟨⟨(R Z495 u3 3),(R u57 (R u26 Z1225 26) 57),Z2023,Z2906⟩,⟨(R u70 Z661 70),(R u26 Z1493 26),(R u106 Z2264 106),Z3469⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1640,(R u57 (R u50 Z2493 50) 57),Z4067⟩,⟨Z1057,Z1842,Z2756,Z1057⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u7 Z1116 7),(R u109 Z1895 109),Z2817⟩,⟨Z529,Z1375,(R u57 Z2080 57),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z721 71),Z1550,Z2382,Z3642⟩,⟨Z937,Z1746,(R (R Z2644 u113 113) u123 123),Z4105⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1155 71),(R u70 Z1947 70),Z2841⟩,⟨Z574,(R u60 Z1395 60),Z2188,Z3320⟩,⟨Z772,Z1575,Z2416,Z3756⟩,⟨Z986,Z1783,(R u50 Z2663 50),Z4158⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1193,(R u71 Z1994 71),Z2887⟩,⟨(R u109 Z622 109),Z1462,(R u60 Z2233 60),Z3386⟩,⟨(R u65 Z821 65),Z1623,Z2468,Z4033⟩,⟨Z1034,Z1828,(R (R Z2725 u61 61) u181 181),Z1034⟩⟩,⟨⟨Z503,(R u26 Z1286 26),(R Z2034 u8 8),Z2910⟩,⟨(R u70 Z670 70),(R (R Z1529 u90 90) u126 126),(R u109 Z2306 109),Z3501⟩,⟨Z902,(R u1 Z1655 1),(R u57 Z2503 57),Z4073⟩,⟨(R u6 Z1071 6),Z1847,(R u50 Z2766 50),(R u6 Z1071 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u70 Z1089 70),Z1852,(R (R Z2801 u114 114) u126 126)⟩,⟨Z512,Z1322,Z2045,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z686,Z1535,(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3545⟩,⟨Z916,(R u65 Z1679 65),Z2594,Z4084⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1127 7),(R u6 Z1918 6),Z2823⟩,⟨(R Z552 u140 140),Z1381,(R u122 (R u106 Z2157 106) 122),Z3298⟩,⟨(R u71 Z730 71),Z1562,Z2392,Z3665⟩,⟨(R Z948 u67 67),Z1754,(R u50 Z2650 50),Z4126⟩⟩,⟨⟨(R u1 Z383 1),Z1170,Z1958,Z2847⟩,⟨Z579,(R (R Z1423 u90 90) u124 124),Z2201,Z3351⟩,⟨Z784,Z1584,(R u109 Z2422 109),Z3824⟩,⟨Z999,(R Z1795 u67 67),Z2680,(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),Z1202,(R u71 Z2003 71),Z2895⟩,⟨(R u6 Z641 6),(R (R Z1479 u89 89) u125 125),(R u106 Z2251 106),Z3417⟩,⟨(R u26 Z847 26),Z1632,Z2482,Z4040⟩,⟨Z1043,Z1833,(R (R Z2747 u113 113) u125 125),Z1043⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u70 Z1097 70),Z1881,Z2807⟩,⟨(R Z521 u67 67),Z1353,Z2054,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z697 7),Z1540,(R u109 (R u106 Z2356 106) 109),Z3602⟩,⟨Z925,(R u50 Z1699 50),(R (R Z2618 u59 59) u179 179),Z4089⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1142 71),(R u6 Z1924 6),Z2834⟩,⟨Z556,(R u26 Z1387 26),(R u122 (R u106 Z2162 106) 122),(R (R Z3311 u124 124) u126 126)⟩,⟨Z749,Z1566,(R u109 Z2409 109),Z3696⟩,⟨(R Z973 u148 148),(R Z1769 u3 3),(R u60 Z2655 60),Z4141⟩⟩,⟨⟨(R u65 Z399 65),Z1178,(R u7 Z1973 7),Z2857⟩,⟨Z609,Z1428,(R (R Z2220 u105 105) u123 123),Z3375⟩,⟨(R Z790 u72 72),(R (R Z1609 u64 64) u160 160),Z2433,Z3868⟩,⟨Z1003,Z1799,(R (R Z2695 u114 114) u124 124),Z1003⟩⟩,⟨⟨Z484,(R Z1214 u72 72),Z2016,Z2900⟩,⟨(R u6 Z650 6),(R u26 Z1486 26),Z2258,Z3441⟩,⟨(R u50 (R u26 Z860 26) 50),Z1637,Z2486,(R (R Z4046 u62 62) u126 126)⟩,⟨(R Z1053 u69 69),Z1838,(R (R Z2752 u113 113) u125 125),(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u70 Z1103 70),(R u109 Z1889 109),Z2812⟩,⟨(R Z526 u67 67),(R (R Z1372 u89 89) u123 123),(R Z2062 u72 72),Z3247⟩,⟨(R u71 Z714 71),Z1546,(R u109 (R u106 Z2362 106) 109),Z3633⟩,⟨Z931,(R u106 Z1724 106),(R (R Z2641 u113 113) u123 123),Z4097⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1150 71),(R u70 Z1940 70),Z2838⟩,⟨Z564,(R u60 (R u26 Z1391 26) 60),Z2181,Z3317⟩,⟨(R Z761 u8 8),Z1571,Z2413,Z3742⟩,⟨Z979,Z1777,(R u50 Z2660 50),Z4153⟩⟩,⟨⟨(R u26 Z424 26),(R Z1187 u8 8),(R u71 Z1988 71),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u109 Z616 109),(R (R Z1453 u61 61) u157 157),Z2228,Z3382⟩,⟨(R u1 Z804 1),Z1617,(R (R Z2459 u64 64) u176 176),Z4024⟩,⟨(R Z1027 u5 5),(R Z1823 u164 164),Z2713,(R Z1027 u5 5)⟩⟩,⟨⟨(R Z496 u3 3),(R u57 (R u26 Z1226 26) 57),Z2025,Z2907⟩,⟨(R u70 Z664 70),(R Z1505 u62 62),Z2267,Z3470⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u1 Z1644 1),(R u57 (R u50 Z2496 50) 57),Z4069⟩,⟨(R u6 Z1063 6),Z1843,(R u50 Z2759 50),(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u7 Z1118 7),(R Z1901 u69 69),Z2818⟩,⟨Z532,(R u26 Z1376 26),(R (R Z2086 u42 42) u45 45),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z723 71),Z1552,Z2387,Z3645⟩,⟨Z939,Z1748,(R (R Z2646 u113 113) u123 123),Z4108⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z1156 71),(R u70 Z1949 70),Z2843⟩,⟨Z575,Z1406,(R (R Z2191 u59 59) u171 171),Z3321⟩,⟨Z775,Z1576,Z2418,Z3811⟩,⟨Z987,Z1784,(R u60 Z2664 60),(R (R Z4160 u62 62) u126 126)⟩⟩,⟨⟨Z448,Z1194,(R u71 Z1997 71),Z2890⟩,⟨(R u109 Z625 109),Z1468,(R u60 Z2240 60),Z3388⟩,⟨(R u65 Z824 65),Z1626,Z2470,Z4034⟩,⟨Z1035,Z1829,(R (R Z2726 u61 61) u181 181),Z1035⟩⟩,⟨⟨Z504,(R (R (R u26 Z1291 26) u58 58) u154 154),(R Z2035 u8 8),Z2911⟩,⟨(R u70 Z673 70),(R (R Z1530 u90 90) u126 126),(R u109 Z2311 109),Z3505⟩,⟨Z905,(R u1 Z1656 1),(R (R (R u50 Z2562 50) u58 58) u178 178),(R (R Z4075 u62 62) u126 126)⟩,⟨(R u6 Z1073 6),Z1848,(R Z2777 u62 62),(R u6 Z1073 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u70 Z1091 70),Z1858,(R (R Z2804 u114 114) u126 126)⟩,⟨Z513,(R (R Z1344 u59 59) u155 155),Z2048,Z3211⟩,⟨(R u7 Z691 7),Z1536,(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3546⟩,⟨(R Z919 u3 3),(R (R Z1687 u105 105) u113 113),Z2613,Z4085⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1129 7),(R u6 Z1920 6),Z2824⟩,⟨(R Z553 u140 140),(R u60 Z1382 60),(R u122 (R u106 Z2159 106) 122),Z3299⟩,⟨(R u71 Z732 71),Z1563,Z2399,Z3670⟩,⟨(R Z949 u67 67),Z1760,(R u50 Z2651 50),Z4127⟩⟩,⟨⟨(R u1 Z386 1),Z1172,(R u7 Z1962 7),Z2849⟩,⟨Z580,(R (R Z1424 u90 90) u124 124),Z2214,Z3353⟩,⟨(R Z786 u72 72),Z1586,(R u109 Z2424 109),Z3825⟩,⟨Z1000,(R Z1796 u67 67),Z2683,Z1000⟩⟩,⟨⟨Z474,Z1204,(R u71 Z2004 71),Z2896⟩,⟨(R u6 Z644 6),(R (R Z1480 u89 89) u125 125),(R u106 Z2253 106),Z3422⟩,⟨(R u50 (R u26 Z854 26) 50),Z1634,Z2483,Z4042⟩,⟨Z1045,Z1834,(R (R Z2748 u113 113) u125 125),Z1045⟩⟩⟩,⟨⟨⟨Z141,(R u70 Z1099 70),(R u109 Z1883 109),Z2808⟩,⟨(R Z522 u67 67),Z1354,(R Z2059 u72 72),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z703 7),Z1541,(R u109 Z2357 109),Z3610⟩,⟨Z926,(R u50 Z1705 50),(R (R Z2619 u59 59) u179 179),Z4092⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1144 71),(R u6 Z1925 6),Z2835⟩,⟨Z559,(R u60 (R u26 Z1388 26) 60),(R u122 (R u106 Z2163 106) 122),(R (R Z3312 u124 124) u126 126)⟩,⟨Z755,Z1567,(R u109 Z2410 109),Z3701⟩,⟨(R Z975 u148 148),Z1773,(R u60 Z2656 60),Z4142⟩⟩,⟨⟨(R u65 Z405 65),Z1181,(R u7 Z1976 7),Z2859⟩,⟨(R u109 Z610 109),(R Z1449 u157 157),(R Z2221 u123 123),Z3376⟩,⟨(R Z791 u72 72),(R (R Z1610 u64 64) u160 160),Z2435,Z4017⟩,⟨Z1004,Z1812,(R (R Z2697 u114 114) u124 124),Z1004⟩⟩,⟨⟨Z490,(R u57 (R u26 Z1220 26) 57),Z2019,Z2902⟩,⟨(R u6 Z651 6),(R u26 Z1487 26),(R u106 Z2260 106),Z3445⟩,⟨(R u50 (R u26 Z863 26) 50),Z1638,Z2487,Z4063⟩,⟨(R Z1055 u69 69),Z1839,Z2753,(R Z1055 u69 69)⟩⟩⟩,⟨⟨⟨Z187,Z1105,Z1890,Z2814⟩,⟨Z527,(R Z1373 u123 123),(R Z2063 u72 72),Z3257⟩,⟨(R u71 Z717 71),Z1547,(R u106 Z2366 106),Z3635⟩,⟨Z933,(R u106 Z1730 106),(R (R Z2642 u113 113) u123 123),(R (R Z4100 u62 62) u126 126)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1152 71),(R u70 Z1941 70),Z2839⟩,⟨Z565,Z1392,Z2183,Z3318⟩,⟨(R Z763 u8 8),Z1572,Z2414,Z3746⟩,⟨Z981,Z1778,(R u60 (R u50 Z2661 50) 60),Z4154⟩⟩,⟨⟨(R u26 Z427 26),(R Z1189 u8 8),(R u71 Z1991 71),(R (R Z2884 u64 64) u184 184)⟩,⟨Z618,(R (R Z1454 u61 61) u157 157),(R u60 Z2229 60),Z3384⟩,⟨(R u1 Z806 1),Z1620,(R (R Z2460 u64 64) u176 176),Z4026⟩,⟨Z1031,(R Z1824 u164 164),(R (R Z2721 u61 61) u181 181),Z1031⟩⟩,⟨⟨(R Z500 u3 3),(R u57 Z1229 57),Z2028,Z2908⟩,⟨(R u70 Z667 70),Z1509,(R Z2274 u124 124),Z3472⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u1 Z1647 1),(R u57 (R u50 Z2497 50) 57),Z4071⟩,⟨(R u6 Z1065 6),Z1844,(R u50 Z2760 50),(R u6 Z1065 6)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u7 Z1120 7),Z1905,Z2819⟩,⟨Z538,(R u26 Z1377 26),(R u106 Z2154 106),(R Z3261 u125 125)⟩,⟨(R u71 Z726 71),Z1553,Z2388,Z3651⟩,⟨Z942,Z1749,Z2647,Z4109⟩⟩,⟨⟨(R u1 Z376 1),Z1158,(R u70 Z1950 70),Z2844⟩,⟨Z576,Z1407,(R (R Z2193 u59 59) u171 171),Z3324⟩,⟨Z777,Z1578,(R u109 Z2419 109),Z3816⟩,⟨Z992,Z1786,(R u60 Z2665 60),Z4161⟩⟩,⟨⟨(R u106 Z451 106),Z1196,(R u71 Z1999 71),Z2891⟩,⟨(R Z627 u69 69),(R (R Z1476 u89 89) u125 125),(R u60 Z2242 60),Z3390⟩,⟨(R u65 Z830 65),Z1628,Z2471,Z4035⟩,⟨Z1037,Z1830,Z2729,Z1037⟩⟩,⟨⟨Z506,(R (R (R u26 Z1292 26) u58 58) u154 154),Z2038,(R u57 Z2926 57)⟩,⟨(R u70 Z676 70),(R (R Z1532 u90 90) u126 126),(R u109 Z2317 109),Z3519⟩,⟨Z907,(R Z1661 u161 161),(R (R (R u50 Z2563 50) u58 58) u178 178),Z4078⟩,⟨(R u6 Z1074 6),Z1849,Z2782,(R u6 Z1074 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2302602 ok2302602)
