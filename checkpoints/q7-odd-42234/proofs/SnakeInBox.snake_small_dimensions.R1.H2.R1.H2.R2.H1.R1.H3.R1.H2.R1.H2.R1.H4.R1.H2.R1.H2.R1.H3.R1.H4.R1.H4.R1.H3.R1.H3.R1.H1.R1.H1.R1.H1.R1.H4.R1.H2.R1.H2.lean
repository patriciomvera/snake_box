import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2473645 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141303419363537) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 15302008932) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472877) (lf 4353827965996922093590)) (node (node (lf 1695903) (lf 1794235) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 125356808634426) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197630113) (lf 8389369941)) (node (node (lf 118209782145171) (lf 3293463) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 44535120453641) (lf 129757943210148)) (node (node (lf 12684894365) (lf 14630821978) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 6376005711) (lf 59930565189709))) (node (node (node (lf 303109) (lf 958547) (lf 303109) (lf 303109)) (node (lf 12282306727) (lf 117657945423896) (lf 12282306727) (lf 12282306727)) (lf 4362592303) (lf 48934106603545)) (node (node (lf 5570207763) (lf 16980353213) (lf 5570207763) (lf 5570207763)) (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 1826911)) (node (node (lf 88520954929301) (lf 3178809) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 119311039013061) (lf 62129454227497)) (node (node (lf 14966595743) (lf 11275395112) (lf 14966595743) (lf 14966595743)) (lf 136902151184537) (lf 16040845519) (lf 139104127639781))) (node (node (node (lf 79790579942186610048679940) (lf 7852564565) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2066251531580122365960) (lf 128654135607336) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 105015911309471) (lf 66526426767385)) (node (node (lf 86321931657363) (lf 141303956250817) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 131955757547606) (lf 16040452267) (lf 16040452267)) (lf 117111747289283) (lf 122610177982670)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107859607) (lf 113813212455107) (lf 16712016041)) (node (node (lf 106113677910173) (lf 14630838362) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844155546) (lf 1080978823360086160) (lf 9298226494919463764140))) (node (node (node (lf 1679493) (lf 544999333566283832) (lf 1679493) (lf 1679493)) (node (lf 101716705222821) (lf 102266795671606) (lf 101716705222821) (lf 101716705222821)) (lf 292766964886405152) (lf 1794139)) (node (node (lf 47830433718291) (lf 3244301) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783081) (lf 138554572243056) (lf 106114751783081) (lf 106114751783081)) (lf 12027628456416746422278) (lf 13060772240729089523746)) (node (node (lf 120409073901723) (lf 11275378728) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 7315497029) (lf 59930565173291)) (node (node (lf 55528088969251) (lf 12080783412) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 4280040988602572242964) (lf 1974385)))) (node (node (node (node (lf 1335429) (lf 141303419347121) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 16107315312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084401006900703232156) (lf 122610110881943)) (node (node (lf 139273) (lf 68727329366077) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 138550948364346) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595480224) (lf 68725718556749)) (node (node (lf 7896026202252887867526) (lf 3211553) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 33538661834789) (lf 3246987285079943315464) (lf 16040927431)) (node (node (lf 14832607389) (lf 15704563818) (lf 14832607389) (lf 14832607389)) (lf 136902151184567) (lf 7449731147) (lf 68727060930661))) (node (node (node (lf 1351813) (lf 974899) (lf 1351813) (lf 1351813)) (node (lf 12282355879) (lf 131951596797976) (lf 12282355879) (lf 12282355879)) (lf 4228341815) (lf 66526426882121)) (node (node (lf 10403094675) (lf 1153060608667254972) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 6376054863)) (node (node (lf 88520954929289) (lf 3309887) (lf 88520954929289) (lf 88520954929289)) (lf 103366241058964) (lf 128106595131529) (lf 66528037642313)) (node (node (lf 12819095703) (lf 12214919222) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 7583965263) (lf 139104127639725))) (node (node (node (lf 7379382255801213173892) (lf 8121147479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325256) (lf 100067638165556) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 864796144030826654) (lf 136903762043081)) (node (node (lf 117108525670547) (lf 141303889133760) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 128657491050586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840344261) (lf 6376104025)) (node (node (lf 50031738724379) (lf 3309935) (lf 50031738724379) (lf 50031738724379)) (lf 101167352037526) (lf 120410416439491) (lf 132506789388457)) (node (node (lf 864779649745649808) (lf 15704580202) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738222026781) (lf 5704933443) (lf 62129856929839))) (node (node (node (lf 918828892453732484) (lf 136904835801273) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 117659958689846) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 14832853147)) (node (node (lf 47832446984211) (lf 3162383) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 118211393167559) (lf 59930162274341)) (node (node (lf 981886983952629915) (lf 12214902838) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023605) (lf 14832738507) (lf 495454789460115498)) (node (node (lf 55528894308389) (lf 12483436602) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187765) (lf 121510599237781) (lf 62129856913457)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014928) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 16912621692) (lf 30239724216359) (lf 30239724216359)) (lf 9298010295745849426076) (lf 122060287959190)) (node (node (lf 1187977) (lf 68727262117948) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 119859653066816) (lf 11879686315) (lf 11879686315)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 18143619768341) (lf 3162407) (lf 18143619768341) (lf 18143619768341)) (lf 4279914871868140961828) (lf 114912455614661) (lf 15973810374)) (node (node (lf 4228128799) (lf 16644087928) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 14027448519) (lf 68727060930605))) (node (node (node (lf 319495) (lf 531488534281470002) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 100066832859176) (lf 22542605918217) (lf 22542605918217)) (lf 4228309023) (lf 8120901717)) (node (node (lf 29138736029715) (lf 7919747134) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 125358553464916) (lf 7449468967) (lf 7449468967)) (lf 55531042054213) (lf 6376087639)) (node (node (lf 88520954912905) (lf 3342661) (lf 88520954912905) (lf 88520954912905)) (lf 34638441930775) (lf 8560262138234951729288) (lf 16175145189)) (node (node (lf 1318945) (lf 12886007872) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 7583965257) (lf 139104396091597))) (node (node (node (lf 630801) (lf 7986667575) (lf 630801) (lf 630801)) (node (lf 92919941079177) (lf 116560312827956) (lf 92919941079177) (lf 92919941079177)) (lf 35738356260897) (lf 119311307448473)) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446959) (lf 128658162139236) (lf 62126769446959) (lf 62126769446959)) (lf 8412634141899923931268) (lf 51683221241936)) (node (node (lf 87421711769747) (lf 1105925) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558581) (lf 1053955576194228418) (lf 136905372803273)) (node (node (lf 2617548835) (lf 16644104312) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 5839151123) (lf 7449960495))) (node (node (node (lf 9961593105864873607174) (lf 136904768684216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 131953610063926) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691323553) (lf 1810525)) (node (node (lf 87421443301523) (lf 3293455) (lf 87421443301523) (lf 87421443301523)) (lf 8855234388183685070992) (lf 13893165251) (lf 4280113054993776934948)) (node (node (lf 6241394717) (lf 12885991488) (lf 6241394717) (lf 6241394717)) (lf 35737953443865) (lf 15906513101) (lf 15906726059)) (node (node (lf 99517145063587) (lf 13422960712) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665325) (lf 120960776315028) (lf 508967238281003056)))) (node (node (node (node (lf 873787397950718084) (lf 9445818464106941382832) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 4362592315) (lf 1777753)) (node (node (lf 1204243) (lf 17249050845) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 136352327729216) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 995415378645057692)) (node (node (lf 3246879176145877778452) (lf 3309867) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4279914871868140847124) (lf 128107132035271) (lf 15973531814)) (node (node (lf 6375858207) (lf 1187975) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 14966972619) (lf 132507057873125))) (node (node (node (lf 1368199) (lf 8121131061) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (lf 106115691405471) (lf 66526426865689)) (node (node (lf 46731190542357) (lf 64878568783934) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (lf 97926681115943859833552900) (lf 6376054863)) (node (node (lf 119309428007061) (lf 3293515) (lf 119309428007061) (lf 119309428007061)) (lf 4353710855362368028694) (lf 58829979623499) (lf 16712081641)) (node (node (lf 4362346525) (lf 14228185172) (lf 4362346525) (lf 4362346525)) (lf 279255615845777434) (lf 132505178595529) (lf 9298240007368016167116))) (node (node (node (lf 1417361) (lf 545000433883349048) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 128654940913716) (lf 128104984289447) (lf 128104984289447)) (lf 2398355985748246003744) (lf 977398781112287384)) (node (node (lf 7822230220957683957892) (lf 3178761) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 131957099724906) (lf 62126769446953) (lf 62126769446953)) (lf 1630279) (lf 50583441113120)) (node (node (lf 120407060603027) (lf 1187973) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558569) (lf 5436448837) (lf 9150666052578913616040)) (node (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 46734814781461) (lf 16175194287))) (node (node (node (lf 1302663) (lf 2072795) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 109963645616186) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557105825) (lf 6241869853)) (node (node (lf 118208171548823) (lf 3162391) (lf 118208171548823) (lf 118208171548823)) (lf 3959857203) (lf 1646665) (lf 130307766132901)) (node (node (lf 10537361557) (lf 14228168788) (lf 10537361557) (lf 10537361557)) (lf 94300641405253634983526424) (lf 8707854109071898132676) (lf 68727060930667)) (node (node (lf 125906229436579) (lf 14362484822) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021021) (lf 1761367) (lf 508966138500743216))))) (node (node (node (node (node (lf 548883) (lf 141303419347177) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 15704342545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472861) (lf 4353854988144777674774)) (node (node (lf 1695919) (lf 138554170359994) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 128655343566906) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7121298999747529801888) (lf 6241820701)) (node (node (lf 118209782210711) (lf 3195163) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 57729796874309) (lf 127558718357668)) (node (node (lf 14832378013) (lf 15301640197) (lf 14832378013) (lf 14832378013)) (lf 136901614297269) (lf 7449747535) (lf 59930565189677))) (node (node (node (lf 565253) (lf 958515) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 119856968712216) (lf 100617059360931) (lf 100617059360931)) (lf 4362592287) (lf 5973401673)) (node (node (lf 3422740499) (lf 141304224653533) (lf 3422740499) (lf 3422740499)) (node (lf 15906349229) (lf 125357748158536) (lf 15906349229) (lf 15906349229)) (lf 42336097181763) (lf 6376087639)) (node (node (lf 84122774184073) (lf 3211577) (lf 84122774184073) (lf 84122774184073)) (lf 103366442524836) (lf 128107132035269) (lf 66527500738633)) (node (node (lf 10671579287) (lf 12080021511) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 8781650092566125297862) (lf 130307900350669))) (node (node (node (lf 79791760605864921497911300) (lf 7852564533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174995301750325284) (lf 131952670539816) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 864796144299327662) (lf 119311441764553)) (node (node (lf 99516071190675) (lf 141304157634800) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 136353804124246) (lf 12819226791) (lf 12819226791)) (lf 125907840311491) (lf 122610177982622)) (node (node (lf 7969822186296669536392) (lf 3309923) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 120410416455883) (lf 15638012073)) (node (node (lf 106113677910169) (lf 15301640199) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 1080978823225868432) (lf 9298240007367613317292))) (node (node (node (lf 1417373) (lf 141303956185305) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 105565330604086) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421881) (lf 122610379350219)) (node (node (lf 30238650343447) (lf 3260685) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849705) (lf 138555109113976) (lf 132503030849705) (lf 132503030849705)) (lf 12027664488512300269574) (lf 1876069)) (node (node (lf 120409073868947) (lf 12080021509) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136281) (lf 7315628109) (lf 61030076604459)) (node (node (lf 55528894275619) (lf 12214255633) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 4280059003001081724948) (lf 62129856946281)))) (node (node (node (node (lf 1597573) (lf 132507057660081) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 16643981329) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401697964) (lf 119311441649815)) (node (node (lf 270353) (lf 68726792364093) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 109964048269376) (lf 7315267629) (lf 7315267629)) (lf 9445602264933327044768) (lf 68725718556701)) (node (node (lf 7896026205551489900678) (lf 3277089) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 33538930286613) (lf 3837319124235667931144) (lf 16040927399)) (node (node (lf 8117414157133615939732) (lf 16107044869) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 7449731143) (lf 62129722662989))) (node (node (node (lf 1613957) (lf 811091) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 136349643374616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4228341807) (lf 48934106505241)) (node (node (lf 10403111059) (lf 7986864223) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 138551887888456) (lf 4228259887) (lf 4228259887)) (lf 55531042021443) (lf 778327)) (node (node (lf 119307817394327) (lf 3350935) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163456660) (lf 8560262142083443769540) (lf 66528037642281)) (node (node (lf 14966579351) (lf 12482723847) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433495704) (lf 5436448841) (lf 139104396091621))) (node (node (node (lf 7379454313395251101828) (lf 8121147447) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750308872) (lf 102266661453876) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 860289795624386718) (lf 119311441666201)) (node (node (lf 117110136283283) (lf 3162371) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 131956025983066) (lf 1450033) (lf 1450033)) (lf 125908377215173) (lf 6376104017)) (node (node (lf 50031738740763) (lf 3252619) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552431766) (lf 129206509461699) (lf 136904835899593)) (node (node (lf 864779649745617040) (lf 16107044871) (lf 864779649745617040) (lf 864779649745617040)) (lf 68723839311931) (lf 5704933395) (lf 7584211023))) (node (node (node (lf 253969) (lf 140754200363224) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 119858981978166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 14967070875)) (node (node (lf 47832447049751) (lf 3211535) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607917) (lf 13893181639) (lf 4280131071041755430980)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 15906480331) (lf 16040960235)) (node (node (lf 55528894341157) (lf 12885426193) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 119311307415701) (lf 62129856716849)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014896) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 92369177608216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9298023808193998979228) (lf 118761685827734)) (node (node (lf 1319057) (lf 68726725247036) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 125357211287616) (lf 11611234469) (lf 11611234469)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 18143619768329) (lf 3227943) (lf 18143619768329) (lf 18143619768329)) (lf 4279914871868140961812) (lf 119310502125765) (lf 15973810342)) (node (node (lf 6375612447) (lf 16912449541) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 14966989007) (lf 68726792429645))) (node (node (node (lf 581639) (lf 8389599349) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 102265856147496) (lf 57727112241189) (lf 57727112241189)) (lf 96111964126363120197550110) (lf 5973385241)) (node (node (lf 46730922074131) (lf 7919616062) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 128657088397396) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 52232909938719)) (node (node (lf 119307817394325) (lf 3162439) (lf 119307817394325) (lf 119307817394325)) (lf 4353710855362368127014) (lf 8560262142083443769480) (lf 16712016101)) (node (node (lf 2214846489) (lf 13422362631) (lf 2214846489) (lf 2214846489)) (lf 279256166205636650) (lf 101553901283135817486237712) (lf 139104396091565))) (node (node (node (lf 630813) (lf 2039929) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 117659824472116) (lf 128104447402149) (lf 128104447402149)) (lf 35738356228129) (lf 136903762026649)) (node (node (lf 117110136348821) (lf 3227907) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605737) (lf 131956697071716) (lf 35737416605737) (lf 35737416605737)) (lf 8412670170696942895236) (lf 51683221241888)) (node (node (lf 102815008792731) (lf 1089543) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 1053962173398221003) (lf 136905372803241)) (node (node (lf 3422871587) (lf 16912449543) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 6107586627) (lf 13503521126143666798638))) (node (node (node (lf 1302673) (lf 1153058409375531192) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 136351656640566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744817) (lf 6241869909)) (node (node (lf 100615582834835) (lf 3326223) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497320592) (lf 14430036163) (lf 4280131069392286416932)) (node (node (lf 4093878293) (lf 13422362629) (lf 4093878293) (lf 4093878293)) (lf 66524816023593) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 125905424130211) (lf 14227767313) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665309) (lf 118761551593620) (lf 4169459615997977296944)))) (node (node (node (node (lf 1089541) (lf 9445818463007429755056) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 105563317338136) (lf 11342766243) (lf 11342766243)) (lf 35738356211759) (lf 5973401685)) (node (node (lf 1543675923) (lf 17249050813) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 138551351017536) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 1135028616763703452)) (node (node (lf 3246879172297385738248) (lf 3178801) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 103916265447589) (lf 114912455614601) (lf 1908841)) (node (node (lf 10805829787) (lf 10200743943) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 16040714443) (lf 139104396091627))) (node (node (node (lf 1630343) (lf 8389566565) (lf 1630343) (lf 1630343)) (node (lf 31338833158153) (lf 117659019165736) (lf 31338833158153) (lf 31338833158153)) (lf 106115691372719) (lf 8120901705)) (node (node (lf 46732801155093) (lf 141304224751857) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 119861129461846) (lf 16040468655) (lf 16040468655)) (lf 112713432342723) (lf 6376054815)) (node (node (lf 119307817394313) (lf 3342667) (lf 119307817394313) (lf 119307817394313)) (lf 4353710854812276670486) (lf 58829979639883) (lf 16175145161)) (node (node (lf 4362346521) (lf 14362001415) (lf 4362346521) (lf 4362346521)) (lf 12819341499) (lf 132505178579145) (lf 9298240007368016167084))) (node (node (node (lf 1679505) (lf 545000433883217976) (lf 1679505) (lf 1679505)) (node (lf 101716168335497) (lf 131953475846196) (lf 101716168335497) (lf 101716168335497)) (lf 292768064666533936) (lf 1117012018962530456)) (node (node (lf 7822230220957885309060) (lf 3211529) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91880723694654925561987088) (lf 136355146301546) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 43435608825923) (lf 7181475939)) (node (node (lf 120409073885339) (lf 10200743941) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558553) (lf 6241787981) (lf 1925227)) (node (node (lf 93469629776035) (lf 11274616849) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311925) (lf 4280059004650550607940) (lf 16040943823))) (node (node (node (lf 1433735) (lf 2072763) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 116560715481146) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728433) (lf 68725718605909)) (node (node (lf 118209782161559) (lf 3211543) (lf 118209782161559) (lf 118209782161559)) (lf 3557187619) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 12684861595) (lf 14362001413) (lf 12684861595) (lf 12684861595)) (lf 94300641436780481776779288) (lf 1695823) (lf 62129722712141)) (node (node (lf 99517413531813) (lf 14630469649) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138605) (lf 4353854988144777773126) (lf 141303419363565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507057856689) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 15704662122) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971885) (lf 4353854987594686316566)) (node (node (lf 927837191354318982) (lf 2072701) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 131953878499386) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545776) (lf 8389369933)) (node (node (lf 6715326495144419672198) (lf 3277083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840787) (lf 57729259970569) (lf 129757741613220)) (node (node (lf 12684861589) (lf 15301910628) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 5302214727) (lf 68726792478797))) (node (node (node (lf 1122437) (lf 974947) (lf 1122437) (lf 1122437)) (node (lf 11745419427) (lf 125354526933016) (lf 11745419427) (lf 11745419427)) (lf 34638576148527) (lf 8120901719)) (node (node (lf 5570224147) (lf 141304224653501) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486564) (lf 128656283091016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734143692867) (lf 6376087631)) (node (node (lf 101715094462613) (lf 3277117) (lf 101715094462613) (lf 101715094462613)) (lf 103366442524820) (lf 128107668906181) (lf 66527500738601)) (node (node (lf 12819095707) (lf 12080701492) (lf 12819095707) (lf 12819095707)) (lf 7084382990303170461848) (lf 1712209) (lf 130307900350637))) (node (node (node (lf 110512261243017) (lf 7852433461) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837138962656239321096) (lf 136350717116456) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 864796144299327646) (lf 136903762043093)) (node (node (lf 117108257235091) (lf 141304157634752) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 138552827412566) (lf 16040452263) (lf 16040452263)) (lf 125908377182403) (lf 122610177917086)) (node (node (lf 7969822190145161576584) (lf 3342701) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954168998) (lf 129206509478091) (lf 136905372803301)) (node (node (lf 106113677893785) (lf 15301927012) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 5839167571) (lf 1957999))) (node (node (node (lf 1679517) (lf 141303956185273) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 109963377180726) (lf 101716168319113) (lf 101716168319113)) (lf 106115691421873) (lf 14967087323)) (node (node (lf 47830836387863) (lf 3293453) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 118210990497987) (lf 59930430971973)) (node (node (lf 837756402579759250) (lf 12080685108) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 14027432139) (lf 495455339820105802)) (node (node (lf 29140078370853) (lf 12215001142) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 4280059004650550493204) (lf 62129856946257)))) (node (node (node (node (lf 1204359) (lf 141303419314385) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 9298023808194401697948) (lf 122609976533143)) (node (node (lf 401425) (lf 68727262249052) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 116561118134336) (lf 4094009381) (lf 4094009381)) (lf 9445602263833815416992) (lf 121510733455565)) (node (node (lf 7896026205551422750854) (lf 3326241) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661720085) (lf 3837319128084159971336) (lf 15637995687)) (node (node (lf 1302559) (lf 16107217008) (lf 1302559) (lf 1302559)) (lf 136901614297257) (lf 7449862223) (lf 62129722662957))) (node (node (node (lf 73735) (lf 811059) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 138548666662936) (lf 1384489) (lf 1384489)) (lf 4228341791) (lf 66526426882073)) (node (node (lf 84672462880915) (lf 7449862207) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468971) (lf 117661971955796) (lf 7449468971) (lf 7449468971)) (lf 46734412161093) (lf 778319)) (node (node (lf 101715094462601) (lf 3178821) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 7969930299079227113608) (lf 62129453998121)) (node (node (lf 14966841503) (lf 12483354682) (lf 14966841503) (lf 14966841503)) (lf 9150449853405299277976) (lf 62127843418185) (lf 132507057823949))) (node (node (node (lf 237585) (lf 974935) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 105565196386356) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 136903762043033)) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 136354072559706) (lf 35737416622121) (lf 35737416622121)) (lf 125908377247941) (lf 6376103969)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (lf 104465886920854) (lf 129207314768067) (lf 136904835899561)) (node (node (lf 864779649611399312) (lf 16107233392) (lf 864779649611399312) (lf 864779649611399312)) (lf 33539064504365) (lf 6107619411) (lf 7584210991))) (node (node (node (lf 385041) (lf 140754200363192) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 125356540198966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389089) (lf 14698504347)) (node (node (lf 84022336846697872777953286) (lf 3244303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607913) (lf 14430052551) (lf 4280131071041755430948)) (node (node (lf 2214830101) (lf 12483338298) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 14027432133) (lf 131407546245323)) (node (node (lf 88255274378863047984037892) (lf 12886089792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187741) (lf 121510330671253) (lf 62129722499121)))) (node (node (node (node (lf 1597587) (lf 8892402629997261095088) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 98966247473176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1564735) (lf 999917878962077846)) (node (node (lf 1450129) (lf 563013732344234044) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 128655746220096) (lf 12684992683) (lf 12684992683)) (lf 5570601027) (lf 139103053717661)) (node (node (lf 31338296188951) (lf 3162411) (lf 31338296188951) (lf 31338296188951)) (lf 4279896855820162596884) (lf 128106595147973) (lf 15570878630)) (node (node (lf 4228112407) (lf 16912523388) (lf 4228112407) (lf 4228112407)) (lf 136902151184565) (lf 16040730831) (lf 68726792429613))) (node (node (node (lf 1122439) (lf 8121131109) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 105564391079976) (lf 57727649128487) (lf 57727649128487)) (lf 106115691405495) (lf 66526426865737)) (node (node (lf 46732801122323) (lf 7382745150) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 131955623329876) (lf 11879702699) (lf 11879702699)) (lf 97926090784102505085681668) (lf 6376087631)) (node (node (lf 101715094446217) (lf 3227975) (lf 101715094446217) (lf 101715094446217)) (lf 4353710855362368126998) (lf 8560262142083443753096) (lf 15638241481)) (node (node (lf 4362346527) (lf 13422878792) (lf 4362346527) (lf 4362346527)) (lf 279256166205636634) (lf 114912858317001) (lf 139104127590605))) (node (node (node (lf 9887797121271134814212) (lf 66528306077753) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 119858847760436) (lf 101716705222823) (lf 101716705222823)) (lf 35738221944865) (lf 136903761928345)) (node (node (lf 6641530511650192507012) (lf 3326211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 136354743648356) (lf 62125695672361) (lf 62125695672361)) (lf 8412670172895966150788) (lf 51683221176352)) (node (node (lf 120407194837147) (lf 1187845) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 1679437) (lf 132506789159081)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 6107586579) (lf 16175194347))) (node (node (node (lf 1433745) (lf 1153058409375531192) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (lf 106115557171377) (lf 6241869901)) (node (node (lf 118207768879251) (lf 3195157) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497287824) (lf 14430101703) (lf 4280131071041755185188)) (node (node (lf 6241624093) (lf 13422862408) (lf 6241624093) (lf 6241624093)) (lf 66524816023577) (lf 15906480325) (lf 1941613)) (node (node (lf 99517413499043) (lf 14228267092) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021045) (lf 120960574849172) (lf 508967238280806448)))) (node (node (node (node (lf 73733) (lf 974965) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 109961363914776) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211743) (lf 48934106603593)) (node (node (lf 1812111379) (lf 16980484317) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 116561655005256) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 1135028616763637916)) (node (node (lf 3246879176145877778440) (lf 3211569) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 103916265447573) (lf 119310502125705) (lf 66528037642341)) (node (node (lf 10805829783) (lf 10201653272) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 14966972615) (lf 132507057873101))) (node (node (node (lf 1122313) (lf 8389566549) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 119858042454056) (lf 57728185999397) (lf 57728185999397)) (lf 106115691372703) (lf 5973286937)) (node (node (lf 46732801187861) (lf 141304224751809) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 125358687682646) (lf 11745452199) (lf 11745452199)) (lf 117111478853827) (lf 122610245099727)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091751) (lf 58829979607107) (lf 16175145129)) (node (node (lf 87045020344130017658339344) (lf 14362402902) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12819325099) (lf 941365585509941392) (lf 8855504637150434525356))) (node (node (node (lf 1286277) (lf 4464643554372395663416) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 136351522422836) (lf 128105521160359) (lf 128105521160359)) (lf 292768064666533920) (lf 1117012018962432152)) (node (node (lf 1237015) (lf 3178765) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 138554169589866) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 47833655337027) (lf 6778806339)) (node (node (lf 102815008776339) (lf 10201636888) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023607) (lf 7315529805) (lf 61030211084387)) (node (node (lf 1351717) (lf 11275477032) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 3394597273064513765396) (lf 16040943791))) (node (node (node (lf 1695879) (lf 1925339) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 117660227125306) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728417) (lf 68725718605853)) (node (node (lf 100615985488019) (lf 3227927) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 48933166964805) (lf 130307497435301)) (node (node (lf 14832345243) (lf 14362386518) (lf 14832345243) (lf 14832345243)) (lf 106115288719541) (lf 5436465227) (lf 62129722712109)) (node (node (lf 125905692598437) (lf 14630920282) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138589) (lf 3468384250458863616022) (lf 132507192107217))))) (node (node (node (node (node (lf 1204357) (lf 141303419347153) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 16107044881) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971869) (lf 122610110881991)) (node (node (lf 1187857) (lf 68727329366109) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (lf 9445602264933595545760) (lf 8389369885)) (node (node (lf 7895918115861830975622) (lf 3178785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 3837319128084159971396) (lf 1062977070777794724)) (node (node (lf 14832345237) (lf 15704342533) (lf 14832345237) (lf 14832345237)) (lf 106115288719513) (lf 6375989323) (lf 68726792478765))) (node (node (node (lf 1220741) (lf 974931) (lf 1220741) (lf 1220741)) (node (lf 12282290339) (lf 128653061865496) (lf 12282290339) (lf 12282290339)) (lf 34638576148511) (lf 5973401625)) (node (node (lf 10134659219) (lf 141304224522429) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (lf 55530236715075) (lf 778331)) (node (node (lf 119307280507029) (lf 3277119) (lf 119307280507029) (lf 119307280507029)) (lf 101167217803412) (lf 119310502109321) (lf 57731139051561)) (node (node (lf 14966579355) (lf 12214255623) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594024) (lf 5436465225) (lf 139104127639757))) (node (node (node (lf 6198790635083801870468) (lf 991351) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174991453258285064) (lf 138549740404776) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 864796144299262110) (lf 119311441764505)) (node (node (lf 99516339626131) (lf 141304157569216) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 125358956118106) (lf 16040583343) (lf 16040583343)) (lf 117111747322053) (lf 122609909481630)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954168982) (lf 120410282221763) (lf 132506789388489)) (node (node (lf 725166411895472272) (lf 15704342535) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738222026797) (lf 6107603027) (lf 7584211051))) (node (node (node (lf 1679533) (lf 141303956054201) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 116560447045686) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 14832853195)) (node (node (lf 47832447000599) (lf 3326221) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766697) (lf 13490512067) (lf 57731139018789)) (node (node (lf 981871590655615122) (lf 12214255621) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542169) (lf 13758980293) (lf 495455339820105770)) (node (node (lf 55528357437477) (lf 12482723857) (lf 55528357437477) (lf 55528357437477)) (lf 95509714816837451367415836) (lf 121510599237829) (lf 62129856913489)))) (node (node (node (node (lf 1335431) (lf 141303419314353) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 16912449553) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808194401632412) (lf 122060287959238)) (node (node (lf 663569) (lf 68727262249020) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 117660629778496) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 139103053766869)) (node (node (lf 1253401) (lf 3178789) (lf 1253401) (lf 1253401)) (lf 2213861519564692815892) (lf 3837319128084159954952) (lf 16040648871)) (node (node (lf 2214846487) (lf 16643981317) (lf 2214846487) (lf 2214846487)) (lf 136901614297241) (lf 14027448523) (lf 68727060930637))) (node (node (node (lf 188423) (lf 679987) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 98967321215016) (lf 26940786663461) (lf 26940786663461)) (lf 4228309039) (lf 5973385289)) (node (node (lf 1220629) (lf 7919747166) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 55530505183301) (lf 778271)) (node (node (lf 119307280507017) (lf 3227973) (lf 119307280507017) (lf 119307280507017)) (lf 34638441930803) (lf 8560226109437932765320) (lf 66527500509225)) (node (node (lf 8191210140627843104918) (lf 12885426183) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 7583965261) (lf 132507057823917))) (node (node (node (lf 368657) (lf 974903) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 109963242962996) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260921) (lf 136903762026697)) (node (node (lf 117108525703317) (lf 3195139) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 138553095848026) (lf 62125695688745) (lf 62125695688745)) (lf 7822338331541218279556) (lf 6241853473)) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 1335331) (lf 16643981319) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 5839151171) (lf 7449960527))) (node (node (node (lf 647185) (lf 140754200232120) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 128655075131446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 999920078253801626)) (node (node (lf 84023517438318590189256710) (lf 3260687) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7084346957107568115856) (lf 118211393151171) (lf 3984965149814424109092)) (node (node (lf 4093911069) (lf 12885426181) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 14832771277) (lf 15906726091)) (node (node (lf 95119098552483) (lf 13422362641) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472891) (lf 120960776315076) (lf 508967238281003088)))) (node (node (node (node (lf 1597603) (lf 9445818464107209818288) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 122060220711062)) (node (node (lf 1712273) (lf 17249050861) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 131954281152576) (lf 15906218155) (lf 15906218155)) (lf 3615931174303144902723) (lf 1135028616763703500)) (node (node (lf 48930482233367) (lf 3195179) (lf 48930482233367) (lf 48930482233367)) (lf 4279914870218672078868) (lf 119311039013063) (lf 130857454583974)) (node (node (lf 6375596055) (lf 1187847) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 13893198023) (lf 110016824881924623227781164))) (node (node (node (lf 1237127) (lf 8121131093) (lf 1237127) (lf 1237127)) (node (lf 57728185999399) (lf 109962437656616) (lf 57728185999399) (lf 57728185999399)) (lf 106115691405487) (lf 48933972287513)) (node (node (lf 29139004497941) (lf 64878568783934) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (lf 97926681079912863791333380) (lf 6376087583)) (node (node (lf 119307280490633) (lf 3342663) (lf 119307280490633) (lf 119307280490633)) (lf 4353683833214512447510) (lf 1663051) (lf 15638241449)) (node (node (lf 2214830105) (lf 14227767303) (lf 2214830105) (lf 2214830105)) (lf 270248416591036442) (lf 132505178595533) (lf 139104127590573))) (node (node (node (lf 1286289) (lf 545000433883349080) (lf 1286289) (lf 1286289)) (node (lf 97318121824393) (lf 125356405981236) (lf 97318121824393) (lf 97318121824393)) (lf 35737953509409) (lf 1117012018962530504)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 138553766936676) (lf 62126769446957) (lf 62126769446957)) (lf 8412670172896167501956) (lf 51682952740896)) (node (node (lf 102814874558611) (lf 1089553) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 5167996997) (lf 136904835670185)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 1744981) (lf 16175194319))) (node (node (node (lf 1695889) (lf 2072811) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 105565599039546) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728441) (lf 8389369947)) (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (lf 3691421747) (lf 7896134315035445444742) (lf 130307766132933)) (node (node (lf 10805813403) (lf 14227767301) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 15906611405) (lf 62129722712165)) (node (node (lf 125905692565667) (lf 14362001425) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021037) (lf 990910679573102740) (lf 508967238012370992)))) (node (node (node (node (lf 172037) (lf 958563) (lf 172037) (lf 172037)) (node (lf 11745435815) (lf 116558433779736) (lf 11745435815) (lf 11745435815)) (lf 4362592311) (lf 66526426882133)) (node (node (lf 3422724115) (lf 16980484285) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 117661166649416) (lf 12684992677) (lf 12684992677)) (lf 111063963566275) (lf 1135028616360984732)) (node (node (lf 3246879176145877762056) (lf 3309873) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 101716973625493) (lf 128106595147913) (lf 62129454227529)) (node (node (lf 12819112095) (lf 11274616839) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 16040714439) (lf 132507057873069))) (node (node (node (lf 40134926082057) (lf 8389566517) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 125355600674856) (lf 57727112224777) (lf 57727112224777)) (lf 105015911309487) (lf 8120901657)) (node (node (lf 83418980732527781374738436) (lf 141304224686273) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 128657222615126) (lf 12819226795) (lf 12819226795)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091735) (lf 12175256455500821782594) (lf 16712016073)) (node (node (lf 88521357631641) (lf 14630469639) (lf 88521357631641) (lf 88521357631641)) (lf 12819325083) (lf 1080978823360118928) (lf 9298240007368015970476))) (node (node (node (lf 1417349) (lf 545000433077911608) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 138550545711156) (lf 128104447402121) (lf 128104447402121)) (lf 292768064398032928) (lf 1117012018828214424)) (node (node (lf 30238247673875) (lf 3195149) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494649641645491191824) (lf 136355548954736) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 47834058006599) (lf 6778806307)) (node (node (lf 120407194820755) (lf 11274616837) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 6241755205) (lf 61030211084331)) (node (node (lf 29139809902627) (lf 12080021521) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 4280059004650550607892) (lf 1080995317913600174))) (node (node (node (lf 1433759) (lf 1925307) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197695665) (lf 6241820749)) (node (node (lf 118208171532435) (lf 3277079) (lf 118208171532435) (lf 118208171532435)) (lf 3959873587) (lf 57729796874311) (lf 129757943210180)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 5436465223) (lf 68726792478821)) (node (node (lf 125906229469349) (lf 15301640209) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472885) (lf 4353854988144777773078) (lf 132507192107185))))))
set_option maxRecDepth 524288 in
private def p2473645 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xdf41a48bbf06ee08844af4c43908e215a5dfc455177e263a615c455131e0dd46164bbf97ca2dbe423885a8b0716042c14b4992c611544c78be512aa006c5b78bbf12de30ac41a88371066260c4bb899307fe310c3db87b500d21a5406985f10bea1bf45a44c4392aa006c45486930d2a01a410087050bda0ca25c9c391172530ae22a898f06c62f944794bbf86c630aa5b7c455131e25ec5f280dd177e25bc6218993117e262c1b1884b10b6217c41b872916dd310e22a898f06c62f945ec4c4187d20c8a61fc39105da120a5dfc1bb177d30de3948860977f11544c7836317ca2f6a5d3c36311e7212c42d48d780e2235c4794455974e039c4b38be501ba11545df834f0042007c37a896306ce25bc45e8c0d132625ac41f8c1185f230425c3c5b10dad1bd661e8bb888ab2f9406e8ba701ce259c61b8455185625bc37a8963071221b438d8023003a30fc422884312ee260c3278745170d30fe1c48c0d12d60be45c146f5974e039c4b380dd17ca30dc615896f07121bd222ac96717b611545b8896e88ab2fdc4b18021003a21bc435838d0e36257c1258021003e11541874c3d882a2f4a61bc96717b606ec4b788bd0712264c606884d0d5625ac61e8c3712c530f60108b4f907e2d3a61bcb9717af10544594ba792f62f9406e8bd7174e30dc61dc34f10dd2e9e61d864512ee2fb45d3896e97db008c00f8bec974f0d6c1b88967174e257a61dc34f1873008c00e861310e2136438d873f0a1625ca5ebc97b17ca2f5c61bc645186b25dc011801f0bba1a04339899310f225fa5ebcc35185a25bc5f9896316e2259c17b8bd6986b25ec5f28023003e30d43228977185625bc5f6c8bd17da264a61ac97b17ca03746168c3392de23044c58023003a184c26c8c3112e616c42844c3189da184a617c38310e130b65f28c2b803e0074614c1bb023d2f963138be4984f1eb40344c258d42308e42388b2984306b4161844697cb25ec06e8be4983f0b641224c1d87b6117260dc7411701306635688b6982f132c37f4c158f62206a609c84910ad2fbe3d88bee98230f4418b4bbf982225bc1a786f512c60dac5d8895e8fdb2efc4bb46f58046008400e8b55041a21b438d8bb112be091439f87330e7225cc4c1898b0a1e1fb4377c6ef103e1bd2608c36706e2258c4af822116a9303e35588b2981b10d41a34c0b84421c4a604c98b180f0b641254c0589da1c42601c22117153006161808497ff1a9c5fec6770da52fee39c886a97f31ad43e788b897ef0e0c4374bf5879611722c1c583115d2fae010801d0e362faa5f9c39510dd2fc635088ae97af008400f886f10d60e544b1873317ad2fbe3d9806897db1a042ee4b9f973e258a5f5c75717812fa61e1845c97cf1d444354be58c7a18cc5b74be385fe0cca5f0c20d16a52f7e35088b297bb1d5c5c04bdb803e007408f4bd990962f3a2f2c8b30b1a22c22eec5dd10421792481c94f12052f5e4c1884306292f5641c885a97a71aac42688b297a3150424f4bcf9066216a5e6c7cb115d2f2e1ff837d090d2f26176848a978f212442d4bc586421c125e1c6b111652f06123895e977f008c00f8bba977b13340344bbb8b8a17825dcc383068d2ede1e58890976b13042f74bb38f6e01a25d8c741175f0e7c4364bad83ae09fa5d5c4f30c2d2ea63228870974f0e345d14ba58c8a21ba5d1c22106912e861ca886c973f008400f8b9d85ee0c525cdc6a711652e663508610972f0df41a34b958d7e185a5c9c2ed09192e463e28712971f0e7c1768270971b10040344b8b86fe0d225c4c8bd10dd2e1e4b98b85931616c42874b838042007c18a4b81873221c25bfc1ff0645244e33b8890842b01c410a88ed1296244a5bec8bd16f70e244364319908a0c52187c30f10460c625bcc82906292dde4aa8951088210fc0424b7585f2008400f8315061e211441f83c512ee264c4b7864516e722f45b8c38910dd2dbe4bb897316db13b45ac4b6b899614d25b4c73310d52d9e327886a96cb13642fd4b63872a2d86460886c96bf13b438a4b5d91da24d64a5893496b70df45ab4b598c86184a5abc3ff09192d561c1834896a713b439f871496a320e442e4b4f85f20f441884b4d85ee0d4c18a4b4b908212c437848a781a20e6c4538324969313342f5832907fa2d1e1fd8068968b171c4184b438c8a18425a0c7030e0215d43d78068967f1c0c3808575099d2cd62cf8b34967b20dc42b4b3b84361d0438a4b398fae021259bc84711612cd61638084962b20fc58a47698db61da2599c7770dd52c3e5878004966302bc2ef4b2f815e0c52596c0e706692cae07385fe9653192c3094b2791d62c9602a88d191a2237a591c3691601232e46580049643001402a88cb129a237258fc35d16011ea630c88568f4f1ea43d38068963b20e41884b1b909e2c6621488b0962f1e2458ac3db111d2c4e276860e9623152424f4b0f80e2233c4a788ea961b23ac0384b0b85fe20c2584c38b02892186430881d10bd2c1e07d8612960b13b4581c2210e292c0641a871d10b12bfe41b885a95fb07c41934afb81a217ca57cc4cb03fe1c0a57bc36914c52bd65318af386e628c2578c61915ce17bc2658aef8c4a18ec54f4aed95d6298c1b48a4895d70d5c1ae8a4c95d3189455e4ae795ce18c43128aac95cf2adc30d8ac295cb215c41a88371561) (ReplayFast.packedGroup 6 0x206a675c1bb13d933a6073811c99cf192432289f1096227d2672c8bf1421338e41a8ce18db61ddc38e86ea919f253c4674cdf81a2195a593cb2700e1337635086d299b71f0440a4cd98b621fba66bc2f70669335620f8b3699a70e641394cd1816e0c4a667c1bb0dad33361e2845c963b0da417c83c51639332e2e38cc98ce6176a663c7430e21237646e8054998b0d5c4f24cc386ae23ca660c3c3112132fe1e88890997b09c411089e49977171465cc0bb0bbd32de1ba885a919b0dbc42d48cb919a232a65ac41507861222659c81b141132c61ed8890995f02ec1894cad8ef22232655c4b10dd52ca607d8b289953106445a4ca7817607a4652c36b0629328e39d8b390e21328636d8c9f8efe1baa206c49b0ace1352205c40d00c6102a64ec1d506820c9a64dc385193308841384b8d88062e3264bc5710ada1bfa64ac7d9044a1c4a649c3850689324656a871f191f13b45544c5789ea315a646c1550cdd322e2b984ce991313cc64387110c2e1f643eb81030109321e00b84f30e221c543ec822a990b15cc26a4c7798ee321451b872115453216396871f147d320e3ec88189903016402d80970f82206a63bcc7715a531fe38d8029005625d43938c7d8e06261263dc36b18f300fc08f4c77954e1c9c5214c7590f231ce3538acc98e3184428b861698df06740d4848898db0ffc1924c6b89d61c42634c37310c1319e323861296731f6459c4c65841a091a631c62918253186176848498bf20e41b48bc698bb189442d4c5b84320d2262cc71b10ad315e3eb871098a720e44794c518eea1bfa627c83910b131363898c4b8e36216261dc7c5115d30d630c8860983f083438c4c11844e0d225f6c84b10b12f863978860970b08341994b7788522f4a5bac61910b52d26392885892a3107c45848a78e5621623f6c39b10d911564c78b49114e1fb41a7845512b6008c00e886d10de1c6c30c86530caa25dc4b9884113061d145c247ed88aa256c3f68c3a914f2d244c7895116ea229c4b18843107e260c4c9874d117a257c1b2896e914f218c4534b75869e11544ad80dd10e2194c326897712f6211441e8963132622f4628896e92a32d244c78951069e0374010801f16ea2f844b788bd13262ddc4b38c0d182225aa5bbc35316ed2f861b28b7696eb0d3c5ba4bc18c9a21c24a8c96316920d3c4c78b7512a20d3c5ba871b01ba008400e844d1782259c5dc8b55041a2f844c58741183e257a5f0c75317c125464b78863069e11544ad80dd12aa254400d87410e7e25cc025814301a225dc3178bec97c3218c22a895b01ba25544a8801b0ea2012c0a2814302fe067c0e44bc186b22dde3a0895e96eb11544ad88710fdb186432687ed12f52d264c7845512b62f844b18b7516ee21144bb865310de11544ad865307420e8c4b7895f169221aa5cfc41f06652dde22a895b17c2258c5bb897b186a2e7c4374b7788aa256c3268c4b10dd2d26010801d0e362d225bac98f17c2258c22a895b16ea2114421883f12ee260c4c98653117a25bc5bb897b178230e6399887097830e3c604896696ef25bc22a895b0ca603744aa895100362d0c5bb88710e961d340258145028605fc0d081c896ef03745a186a108aa256c1c78c3312cd2dd64c78b7716e92e7e30c87ec96ef11544ad8b9f0fda2ddc4b38c4b10e21c6c06e8021003a0d241068bc0973f312c6264b9d8e7e21c25bbcbe1173d2dd64c7845512b603744bd864d189630e44c7897b189611544ad864d10e22dd439f862f12e52dd64c78c4b17c2258c010801f173a25ec06e898f12ee2d0c22a895b0c9a184c2ce896716ea25ac5bb8346989711544ad8be112c630d6010801f071e2e744b34c33909e30ca5f0c45512b62f846258c351891302620f8bd297cb18644374be1989e20745f0845512b60374604865312ee20f44c988bd12de1aac5f288b29813313c22a895b18aa229e604845512b60e6c06e895512a2006c068814318a6012c3a68983114e17c262ac39b10e1314e1cd887101a21d2c29489830bee229e41d88a71325313e22a895b18a625bc6278c4b17e630d622a895b0ca630d2627cc5312de2f8422a895b073603744aa89510036313c3f688710e821cfc025814301a22fb44bb4c5397c20374628cbe517a51fb632987ec989f2f8422a895b0736313630c88710c461cfc4b94c4b8c3231261cd886e9867107c4594c0992ee21045f5c73313052f9620a841f1772259a5f0cbe112f611544ad839b0c9a21bc06e8be518652f864bd845512b60e6c32688710e8230244bb862f12e62f845f54c0988aa256c1cd864d01ba25544a8801b01a230c46044be597ca25ea5e0c74117812f9622a895b073619345f288709813012c0a14be58e36008400e874112be2d2639c8c0888ab037422a898f1692039c4b38be506ee0dbc4af8c0312c5249e038843311de251c4934c4783fe30b63a4870097cb2d24073896708aa263c5f280dd185a25bc5e3883912c630f45cb4b79883222ca5a4c455131e2f945bc8b48988b0dbc615c83916dd2de61b78839177e008400f8b78977f0dbc5ea4b4992f611544c780dd12aa254400d89631692259c615896f172e0df421d843d010a2efc41a88371066260c4bb899307fe0c9419180d3019608040fc801900d213bc2618bd0977f11544c78b4912ce30ac4b780dd12c6)) (q (ReplayFast.packedGroup 6 0x2d2a69aca0d0a0a276469485f90cae14144ec8d2913ea171442080af02721b8c30c8097012a02444cc805912b234d438d872519e6277413881d50412030c00c84e70a5e34f625085e09a6b21243718ae49a53186432986470ca228344fc89f1106a2124391885699cf1a04446450584621b8c30c805b00b234a42828a110f8234d45068ce71a7935161cc886c99cf281436d823119ce27e438d8097012a350434089f50c9e27c438f8a09102a350e3e28d049a8320ec4464d3f8b8a177a673c83b19cd34f650286db0462284441d86ec9a6b284441d8a050db61bb4423883b0e361c944ee885b1a630254048834f06c632f2676c5c51061141608780af0c3201dc039899900b621e44fe85530d4e34d44fa85eb0a0a20744108835108628344f08645019627e4083899912b217ec2ff84d901ce127c4f28019044e2d52282c619015e34a46988ced10f227f469a89f50bd6141269dc2270e3133ae11387148a0b025404b8a050c3208c469a89f50db61bb4379871b103234ec38d810f0c3234f4506864f10da27c41a787270a0a277408f8bb119d534f64fc871b0c32025c04a809110a61c9432e8bc713ba14bc1a7870f04e134ee3228643141a1c8c4f84d2780b6015c6934ce799ce1bca676cd3119da02bc371861900b601643de88a910f219c42f489fd13ea210469bc5c70bbd34c6502887b10f227a44fe86190d4e34c450487c71a6d34e60dd8b869a6f32a445789ed108e22f45064d359082171c699c6730bbd34a630c8a050efe1ddc5088a091a5234c645d88bf141a27b441a8d2f908e32da696c87b10f227a44fe8d2b88322e6a694cced0eea28143bf8a1100b6015c45488791a4f17a434c4ced940a18646768a0d1a521dfc5088d2b06420c746798d269a5733b450683c3015e08c46954d2999da28341e180af046234a4695c9e106de0c3a694c835140a1b6c190831d19e61bb2693c83507fe27b41ba8d1d908e2172679c09501221c6c392827313b933b61188a050db633cc4fc864519ce27d442086f3140a1dd43bf877719da2842679c3c3140a33cc68e87750eee33b66768a089a3b0f0c6798d1d108627841fa83ff13d227b468fc41917a534761e18cf3021e281468e8231140a1b6c68f871b0dd9347e1188a050db61bb404b80951a3e28244268d25903234863e28cee9a3f1c6c02b89590e3e27c432780db063a21b268ec8bb1a332824683c7c71a0b21346774cf3940a1b9c5084cef8d5622ba373c83b19ed08ce2e286810bbd08c66828a0d1a3208c4119423999de27c2119c1dd1a0e27740f489e113da186411980af0dce27e411c89d90ca619544fa89f1108233be2e284598962178211cc9ed13ba08cc05786e713f2077430c83711a4a0374073832313ca0f0c1a3841503760dc408f823908b11b9e30c86490c9a27c44ec81bb007e0dc408f423383ba0c9a118cd1913da33cc6828a0d0c320d3c4348d1d13c20e641c1839b13ba27944ec86e713d2105c17f83350666039c1068233046227e43248ce713e2142c640c4d90e291b9e6828a0d140a33cc68c89ed1a3a27841cd89d9070627941cc89dd10d2219c659834f03ba1b8c04a8d1f13f2039c69280af06520fd46908c8109421b9c5048cef05b2344c4f84d258c32348e0dd81189a43281465986db0dc602541fa8a11190220ec50487210dd5347e6828a0d19e634644f68d1d13c20e6c4ec839913ba21a4433834f03ba1b8c30c80950c92339c4f881bb0e4e00fc287811f0b6202bc504832907ea320268ec869069e077404a809103d227741c6826d13ca083417b8b9e9a3334145068d19073e0e544ee81e913c134666828a0d03ba341c4ee8d190e361c8468f886c9a3328146828a0d19e634644368d1d1a3f23045044d1d8eee1f1c3f788af0b621aac4f8864913f134665028d05141a33cc04a809310c6122c39c8a090f8e345e20a88b09a0f02540488d1899e7341450681dd140a02540488d0719e627b468b89e103d227741cf8d198e8209ca68bc81d0db60e5442689f919ce0c8c1ff8c9f142133ce6838d05141a077450286db19e628243bb8d171a3227740f482d91a2a27844f886490caa27e44ec81bb10a20dc423089e50786346e1c183229a33207468789e510a227e467386ea9a2f1ddc39f89f11a2a1d044ee4d1585b2344e2d887f899e7341450681dd0c3221344fc86490c9a27c44ec81bb1a261d4c43489dd03d200fc1b889e119e6047a689cd05141a21344fc864d13b206ec32489f103ba186442789e51a1e27740f4803f06e2278408f838319e5343e04a8091071a09ca683cd05141a077404a80910e3621344fc864913e21c9c4ee8273071a213c4f24d058c32341c4f681dd108e20d4682885d069e0d741b98d0f13c9341641a809501221c6c3928d0513b9344642589e5069e0dcc687c9dd012a024411082689a1b1054214848907de27a2685c37d0919341e0ee8d0713ba34064238d009a130ddc4304d07812a0244683884b13ca08841c282689a0f20d404a809110ae1c6c682c2731a070d3c42d4d01906a33fe392885699fb12bc3754cfb894e13742854cf981a20c9a67bc77f111d33d62e485cb164133ce057832699e31ce445d886c9967025c04a87750eee32ca677c64f13ea171430c8097012221a41c1852f13ca1364428860099db025c04a88bb0e72) (q (ReplayFast.packedGroup 6 0x217c5088bf51c5a2782717c77f111938b644089e91b7f0f446d94d6991822fea5fac85f1ad236e45068dbf1bba27644f28bf5085237ae44089e897eb27945088deb17ea382e4608bf297eb27944f681bb06b622045fa89e89bd7213c4588a090f8e37aa6dfca1113f236e4506885f00ae016c338869f1b7e19145088e0b107620fc50089e117ee0e0c463874510e1382e50889ed1102382a6dfc645071221c46df883b1c531ccc5004dbf8c8a0e2443788c1141236fc4384deb90fa28126dfc7331b9228026dcc9f91b720254048805700b6211c7118a11106636fc6f58e2910ae1c6c34f8d9f13da326c4ee872f13e238ae3218b129c5336fc6f58a111c4f20cc5b74deb9b72186430880fb0c7e27626dfc9e5142236fc41988471b7237ac42d4e2581960c92711c87910bd37ae30c863b1bd538864ec80fb13c9387e1e28d7c9c3b005427981050c2d386e3c48caa9b7f015c02d8dbf0d3d38661ce84829beb217c34789f51aab211c6ca4c598c76218242fcdb910be19c44fe8df5140238645068c5914121c7441a86a71b4e27c458989f90c4a310a62ccdf514023864506883510be36e44ac805b18b2211c4fc860f09e613b426889f11aaa385e31d885698b338645068df5140220d4424862518b238645068e1713fa1a8c4248c3b1b25386670c8e171bea280442f887710d6281438d8bfb14121ddc3e3873f1a5333644f84d0d812a024c20a8d0d1a52122a686c0950126343270cc8991c2d360e3118d829c2f015c02d869c9c2b025c04a87750efe20543ea8a049c27086c3894df580ae016c6fa869c9adf36fc6b789e49c23107c19a4e0f8f8a22c2706c7330e25382e5db89e89c1319044304e078e962daa702c5cd0d4618942fd4df5913237d26ffc0ab0c2137d67028a0d1bfe217c4fe805700b619c434c8df5141238247038b6b812e02445b54df5812e02546fa4e098e6a381e4f886a71b4d3816399885f113221aa6ffcdff10ee01d403b87de9c071ca431a8b3c9c031eac04b809511761d1440d4dff8f561f144fe8097012a1cc440d88bb141a37f64238dfb8d4e22ba6fcc1ff1bdf1cdc3814db1883222c26d7c8411a9d2d5e04a8093072a2d5a6aec2f90625349e36d86ec91db23b40384cb38e52215a5adc7310dfd217e4fe80930122015c02d86990d3a349c5ad8cb3027a0d3c3298a0d0c8e27e4351865113e219c46f786190d46212445787c51b261c6c42f4cb38c3219c44ec8db1141a193c32289f113f236bc45d86a30b9a186404b80951b221ce43ea886d10361eac5008d5d0e7235241c189dd13c21c9c4218cb29b5f1a8c6d74db193b2179c30c86710d4e211c6d8864313e22efc4f080950126369c3698a09037627b445f83ff091a2e4c1a78be113b936c642386a710a6276430c89f90cba173404b80910bf61364297871b10ae218441a837714021d3c4ee4b5b81ba36c45ad4df78b9a17fa6d8c6a70c32191c6d84b5b8d4e037430c8b5b1b6327e42e6884d0bfd2d6e4ec86190ce2190c32289f1141a2d6c6d888bf1bdd2d6e506884713b231144f08b5b10f622846b88325065227b41d581ff196e20d45004b5b908e2d6c69689ec9beb1eac40b4df3885222ca6f8c8350dd937be6d38a089a630ddc69889dc9bdb173435185fe9bd72c4c4f84de9906632b26f3c9f51bcb18c442d4de3898a378637f8709093d377e3388bb69bbb024c048839b0ca636f26edc1dd0dd937662e68b2a9baf2cac4ec4dd5993627726e9c9d901a20e4c0a34dd186ba2f626e7c8331b9b18b45e34dcb83d2091a6e4c7891119371e0398999024a029c0824dc5986627b26e1cd8f13e1370604b80910e361c9429a84cb140136fe0498091069e0d5c1b189e113b2191c6dec0d1028d36ee3ba888c9aab025c048871b0e4635526dcc07700e619943624db7886a27a26dac3db1b6720fc4484db19ac627b26d7cd83141136b64388389118d36ae049809101f636a61c781449b4f16c431d86d09b4b0be41e283109b470bdc1884da181960ca26cfc09301220d3c1ae837513ca276407d86470289367607d8c669b3718ec42d4cb78c7e32da6ccc3a701a20eaa6cbc64d189136563188b3c9b27025c04a8819114620526c8c097012a22ec39c881896bb2d740384d8f812e02446c6c4ed0e7e19242994d8b8c9221c26c4c6331ac5361e05d83149b0b18bc6c1c5b10da1360605d8d7f8c6e12c42ee4d7d908235ee0f483109af30b6422d4d7783d21bba6bac093012235ce07d8387028935be0498091069e0dbc6b74d71812a024c03a807316b6112c2444d6f93b235b607d81449ad720dc31c8cb696b702540498b5a9ad3016c02b869e9acf1c6c1184d658942176a6b1c1bb0da535860498091069e0dd46afc14513b1357659589e49ab707a418a4d59807e07a46034b2b90a22caa6abc2d9049132ee3108cba9aab14d44f84d538c42211465d4d5185b21fc26a7c4b10bb535361e183108a0b1dfc37642318462281436d86ed0eee14145044d4b8b8a176a6a4c09501220e3464c4d478f8e22ba69ac6db0eee1bb2282c231140a1b6c3768a050e721412659c231140a1b6c433886919661bb2694c38913c914163bf8cb31176284211cc619015e14144ec8d2913ea210469a864d0caa08e44fc4d35941a2814118850513b234a44fa86db1a6a27e432589f10e46) (ReplayFast.packedGroup 6 0x19dc5574f31902615c440c4ec1907620fc7604f2f859609ca786c2f710a2039c7864f1183621b5a76bc39f1e523b5c42e8a9d1e223ca41cf887b15723b4c5588f2d8b623c6a795c64d10dd3ca676c8a6711823c9e55a8f25909e3c8e440887f1e432abc5598f1f8d4e351a78ec74d10e13c6e3c487ee9e232ec44608f03956a3bc63e38f029dbf27d44bc8ef090bb3b645338edf069e0e7c55b839d143e0e4442e8a50919f233c002485d9072212c31f885c9df719dc65642db85b6234602a88d1123924be4a5892e9dc302bc1894edf9db2299c77088511df6287c76f8ab71d8618b41b1885c9dbf3b7c785c75710d93c0676c8a67143e12141f48a5106aa398c24581b10786039c3ab8f011e163c4277dcedf1db2299c77088510bf23c4c77d4f158eee2aca789c75710e719544394eff815205e406c4efd83ae082277bc04502793b7e76f8ed914ce3b8442885f91dee3bf45588efb09023bfc50f8f130e9e214478a4f198f8a3c5e26c87109e2b2e446774f1381ce2144106824d1882294417b8f0d86aa0cda77fc0450caa051277cc67711193bde76c8a671dc221442fc8eff1d7a294478683c307de2ae441f8ef905ee1d3c42888710caa287c07383551dee20fc17b8f0f04d53c4617b82731e1f07741884f0d9db2299c77f8ebd14a23b8442885f9090606c477d82f70e9e214443886190caa287c0738355066e08341388f0b807a047277fcab11dfb3bfc76c8a671dc221442fc8ef91db2299c77e8ee09e0721fc5594ef99db62ada76fced914ce3be475e8a511dc2214443d8ab9107e3b7c5338efd90a2230455a86ab10fe351c5594ef99df20b84173847b13723b842fc8ed91e1204340d18f0b14a204245588eff1dfa299c4288f031dbf3b7c55b4f0b878221fc5d68c409e13004c05583c110fe09fa77ccab11dfa3b842fc8f091db23b8477f8a6710a23be2784cab11dfe3b644dc88c1117a2ad455c87891e06042c0ce8f0789063c161e1888e9e0719544384f018c3221c277fc83510762adc45e8ab89dfb3b645338ee110a217e43ab8efb956e3b0c76d4ef9956e17e476d4ef5890a122c1f681a1038d3b8e3e287109dc32ab427687431db2299c7708d8b156e3b0c42587a90c253b8677082e1155a1d0c2768ed914ce3b3c55b8ec310963bd47714ef7841a0cda77ac9b913ea192c02280f90a6602142c9860e9dc32ab43a18ed914ce26e44fa884f1de6287c6c58ee0994713b42418ca30342185a779c74309da192c02282710a66087c309860f01f2164c0424ef187860fbc1f683eb157201a42dd888f0eea206a777c7570c9221ca770cab71d863b82776c87b11853bae3ab88709dd30fa42434ee78d42183a772c4a10de13b8e50f8ee186c6216276fc35710b13b760cd8177038d3b6e57388569db30e1475b4ed7956a3b563a9886c9da71d344364ed18f12223a767c7571b153b36277860e9d97152c24f4ec98b9a2aba763c9f512f2122c24188bf07860fb41f58ab9111e01a43ba85bb10293b1625f85309d8720d441c8ec195623afe5288ebd83fe310275dc0691d73132437f4c27869e0d5c52883e909051eee3d78c268f731ee403387ba926725344994eb784420d1275ac8471a8d3ace3908d509d632c6c4588eaf8832298a756c84f109a29a2755ca6110a229f2754c849109629a2753c22706993a9603280630f793a8e2758714888b06a40d68b428887111403f84429d4310c435d88b29d3f039c31586009d3b0b6420c845a9d3713dc2c8859f10293a662208b349d2f1a5434980689d2b1aa436b857f0bf53a4e032806708113a460d684469d1f1de43f74e8d8c36352a745c3270646061406b4e89887a03dc1a34e8795060f2c54a4b3f967e3a1601587029d0715c42de4e8185fe39fe20b833289fb1d4c6a244fb89fa13ec3684e7d89622a8273dc1f30e0139e63398e779082176a73ac03f0a1539ce2e38dae980300e46004e71804e00ac2f94e6f94f629e453f8e6d8c5e171c6a74e6b8c922f9a734c7450e0d399e05d811e9ccb0be417b8a609cc721144218ab09cc319142f84e5f93a2021272ec1a90c2d396e2e68830961721445854e5983d21bb2474c94d11d1395e17c88309cab126c2a84e53959a193c5504e51804e06145f74e4f815e046a726c027005617d26fac61f1679364e41a88569a4334945068a0117ea21246fa871b0e3a28246908d929beb34946fa8a0c9c9721246ca4e4980e203b4477894711fd391e17c83109c8b22f45ab89e09c870bdc5964e4185b21fe2692c85f10fa349271fc6ff0b8a186c6b24e3d8d56360a703c64f1c0d38ee41e8dc89c6b188c2e28dae9a4b217c5028d250e361ccc39c873f140228244f886db0eee38d434789f51c6f21046554e358eee19c46a08a109a4b34945fa885f10d638dc71a4e398c4e358a71bc8c113da2f4c20c8dea9c6b281468c8bf49c471aac6a34d67907a2232692ce23142234943998a011076359a692ce230c322fd402b805b0ce2349434f865313b238d446089ed0d56358a692cd251c6b016c02c8e230f7e282450880570d3e179c32786ff13e2280441d871f046134965fa884d012a025c6924e33909a22ba718c9ed13ba1cb468a4bf590be21e45fa4e2d837611726dcc5b10c5e12c42834b4d83d22d325facbf51b7228344fc805700b6191434f4bf58ce2)))) (q (q (ReplayFast.packedGroup 6 0x3c4a74cc03b1d313a2639a8ea298bf0e1c74444e386ae314a270c62518bd03be01780ee85bf023416f42dd811a0b720dec08b037902fe00f80be83db00840f640ed805e03b2109c031042512e601984e2896f00cc2704023804612da25ac0230969010601184b8803b007402045b3811e16ca021c01d00853bfe3a58d8a9dfb0a4c77e4ef5872a310275ec3911d792d5e45e8b569d07025c7414dab8c9a36aa645c02b191535263a08d48990b00ac64245c1812e170227bc03b09ed134e01584d2809700d402545c3812e170a2dec0970b7916fe04b85be81ab009c06a40d7804e035a06cc02701b10bc604a82f085df025417742f5812a0bd20e5c0930395011e01a8046839b024c0e64049806a01220e3c093038d2cd601d8b34820b00dc0824107806e041a085c0370215042601b8108845700e4115410d806e0432267c02b099d036e01380da85e70254179420b8052082a0e4c0930391135601584d489a300ac26844d78056135a104c029041108160148204840f00a410342038052080a76ec0931db93bce0138efe9cab159c72a440d80561032778c62d16553b7e3d18700994706ec1b3845c967301140a244778e3a215a12bc257137227d421b8439010a328c23b82ed16721cf440c85910e213b5627a871888ef2ad423b82569d870e7c76a4ebf838a123270bc5a10b26206267bc8130b2a206a651c25719461cf44fa89b9087210dc042841518ae309a651c25708de328c55b8ec3137227d421b8439010a10d4533841519ee1cdc75e8ebf14a20bdc70b4ed1970a1c4a70bcab5156e213c70b84eb09ea2a745738cb29c2f213c5c2871499ef2ac46518ab7156a1c7412b846f1d8610d4533884f137227d421b8439010a105467b8e169d8f2cac50f4cf7909e13ac3a18ee31161328e12b88c1156a11de21a8476984f2f4c55648eb882a2cda12bced914ce095c1768f2690bb126438a425784ae2a7442e8ed914ce328c55b884b0e462ac475f88eb073a0e4450f8a510c822f52475cf5704ae2a7442e8ca3156e1ca455a8ed914ce27d44dc8b3910963ca4475848b034206740e18c270cbe1842651cf29176111de7928a6684af328c67b847505c20bb41f48a5107de2ae441f8ed914ce0bdc1f589f512f20fb403483c308ee3d5c42e871b1d8e2ac476984c9156e0d5c12b859f0fbe1e8c787870684af132438a8257049a3bc2763ccf705da2ad465183e914a20fbc55c883f07863b4267bcca307d229441f78ab9107e11dc42e871b1d8e2adc67b8ab10e3a3b7c55a4cf788ee3b1c65183eb13ea25e41f6806907de2ae41f48a5110ba1c6c76c8cf7073a287c5338ab706ae212c41f8ef309da3cda779c4c90e2a093c12d8ef18e0e15c42974cf788ee122c7638ca31db2299c55b884b07da23ac4dc89f5184e13b477981c71dea067430b4ca39eae217438d8ca319ee0bb417082551d4621fc3ef4cf79eae11dc2448bb11db2299c651834f072229447788cf715693bc655b8839137227d459c8c6f03423d6c760c4ed0c2d33de23b8bb1156e3b64533884b1e45328e23b84851db2299c5d88ab705da212c7a944779eae217438d89f512f2328c1e183ef07da11dc1f58ab91d8201a47788cf71562132446187fb0dfd3bb6128852e99ef2adc38e8ab50faa33da651ced914ce3bc455b884b1dda22fc55c88331ea22adc4fa89b91eae2ce41768ed914ce212c4758483033a328c6134eed9de23bb27adcab710962b9c42d4f59808a051a640c20d190133de67b8ab29eaf23ac42e871b1db2299c4fa8f291eae2a744278bb1156e1ca455a82ed102620646138c571d053d5e475885d0e363b645338881155e213c6028aad1eab1ac44574f539e462ad2777c20d1e193b1e1cf8eef1d8d3d161cf8ed29e6f2ab4316885a9d7f0d3c1ab8ebe9e533b645338f29156e212c47588811e6337ec5574f038c7e2efa780c1fd0e013bc61cf8ed914ce213c475885d0e36362c613ccef155923ae47582ed1e0523ae42e88eb0f8a1c6c61383ed13ea25e41f580691e622ad43f18f369d8f2ab47698f131e01309e4758ed914ce12141a7839f073a0e4455b8a1f14a2212c41c8c27153a190442d4c2791d612141c88a51073a287c3e2885d0e363b6453387130e2208342768f0d155923ae42e871b1db2299c7788ab505da230445f8ab71572213c41988eb08ee11f46138ec71b362a72763c7c51d8d23ae7788ab5117e2ae44608ab710663b64533884f1ea618ec6818f5691bf3d243e7807111d6253c46f8f551e893d5e42e8ef1156a230455b8f530e462ac431d88bf157220cc76c8a67109e3af4528835710b53d563c3878500a93d4e76c8a671de22ad445f8ab911822adc17687c510ba1c6c54e8881155e1a9c33b8f530e22120c27681b115ce1b4a7a9c833109e3d461a7839d143e3cfe31f885a9e6f0f0c1f483ef14a22ae441f888e9daf1324383479f8f3a1e7c03448e991d201c242eced914ce3b5c55b884b10ba2a7479f8f369e9f169436b4f379dae2adc7618f369e9b06c436c4f4b8a1a143c24884b89e931a1c7a3c3e311213d16447888d07c60f84342805485630acc15883329e8710c47a0c6af11653cfe1ce8391143e29443208bbe9e7b02dc1f1831291cb01544a088e49e771ac479cc5cd0bf53cde76c8a671096217470bce1715393cd63bc888e9e67) (ReplayFast.packedGroup 6 0x171c2ff88b31f0e037420c8a491fde2932089cfd102262ac451c8aad139a2a3428086190c4e3f7c50f4501955e17342ff8f8701ba3fbc53341139fa2140451f8abd02262b1a7f9c42b1c913fc647e88ec8227186c2e6867313fe270c2ff86d311663e1c06e81b1031e10ac20c8a6d15263f841c4848b06d6044c436834b05961c6c49fc20d049114067e88501127e28ec30d85c70bfe22cc7c380dd083228c47f78a34927f24fc30c861b139a18cc5478a211fbf0e84437493f9fa2214c7ef893e9fdf0e241a34fdf8b8e19cc2fd85ff0da211542bf85c71fde1b7c36e80330bb634fc25880b51fbd3fbe2e38e569fdb06f446a890a9fbf12dc4c0c005126d24fe0f489f7137627343398a8f1f0e22cc534842d08560e247ef45019fa226fc4fd8a3d159e2aec4e6861b0b8a14041a7836b144621b44378655154217ec45984df085a10ac471873912162b2c2d88d850dae1a0c0de4501939a2a442e281e90c3627f44c089fb137e17ec2ff8f87116622bc06e8a6b085a10ac2c5838911ae21b41a5893f0e36083412182470596122c24281b1171a1b5c2aa87eb0a0216ca7f5c4b30bb53fa652a86a314a53f8e55786a315593f665738fd11fb22adc5228ad5159a2b0c52e8a87139a2a6417c81e91416273c7d38fe3069e0e1c6c38a2a9fb3211c7e88ae71a063f627f3c99b13ae3f845114fd995ce3f6455b8a45139e282c56a8acd150e2b0c52e89cd1fc62a627f2c90703793f8e42689cd0ce607a4459842d08563f7e7ef836b1fc3171c33986d10da6160c471890b037a05b42ef4fdf8da606c42438fdb8786391a7eccfd916de3f6c5238a3f147228f47eec67312c2277442388af0f8a215c38d871d14861b4436985a503622044243840317dd3f6e423836d14a2295c3928d949fb32dbc7ebcfd706e60da45174fd7946a0db45264fd59faa0d841b68a489fab28bc1ab8a309fa70db442d49cd878a27327e8c6a70d562aea7c5ceaf1f153f3e2f984990c253f3633b8acc9f97164c2ce85329f93105c1e5845a9f8f28d43908a969f8b216c42c8ae90e4a189451d4fc3931e273c5058adf14561b4c36881b703663f062d785a9164d3efe290852510293ef606983fd06493eee07386029f733ee45188377142d3ee61b1836114253ede537877f14d93ed631d8a369f6701dc03986c49f6306840e34faf8f7601a47d6c4cd0e093eae16082c503b53ea611287189f4f29cc7c38a869f4b2b543738ada9f471d1c37f4fa18e761c42754cea910ad3e7e2ce8599093d3e7601d80370c253e6e50c8f999f0e285a7cbca831f0e29ba7cac5930b813e4e0dd86d49f2319dc5644f8f883210a45314eaf91663e1c7574f8d9f0e29c46a38a6e9f1729dc6198a609f131b6c3754f6d9eda2b643bf8ad29d0b00a47424f87909e37ca7c2c63d1f0716c47c0c03f0a193dfe36085a10d8a06ac38486129efb01fc36346c38052009c19346c18d8602043604f7b80fa01e43634f798356041a7bacf751eef18ec31f8a1c9eeb28ac31e8aa89ebb12f42964f539eba3d4a7b9c7210e562b52025c09100953dc62f985f10ae61a740c181470a52012a7b7cf6f14620d6c5094f6f86e20d6450b4f6d8ef21e245684f6b8c7e28927b0cf571ec21e247b4c677158d3d7e51180e714d526d64da8f5f11193d9e7b2869d0bdd3d962f981870bdd3d8e08083469ec33d5c7afc88f07a219dc52a4f5d8c4a18fc5104f5b8c4a268277ec0131df93d5e6df888d0f12295a7a9cac30c4e28aa7a8ca530c4a29727a4c06502c93d0e01d80390e3126e60eb89b89e7b28541c78a489e6f07a45a74f2794da0e3c5124efd819635ee1938325053e08124eac4d10bdd26d64da888c93a3193c5ce49cd85f20d946bd49c9882e0d6422d454d8a9a127a4e2c64f13831d2c43849bd83760dc423049b98526080a4dac67714fd26c63138b2a935b210479b49a98c363c9a4d2c8331e1d00664c68018934325f44d4499d92f226924ccc971134126264b4899c92b326544cc494f9322253a4a6c9891299252e4ba894a928f25944a3494392ba250a4a0c985128124e64b08938925725b449549179302245a48ac959122900d60128034810b00a477e404b804a012a023c025008d01260128048803b022400e40438112010a00ec02d0039010e016804280230044042400f801e0212006c00d010900664e68018935326f400c49a5937200624d0c9b1003126764d480189333275400c494f93a200624a6c9c90031252e4da8018928f269400c4943933a00624a0c9c5003124e64d08018925726b400c49179382006248ac999003101ee03d801880f301e400c403b8076006201cc039003100d601a801880fb01f400c4037806e006202ac92b00a900164958004921b24ac4864071928201c2488c941127124064a0890091c7251c47148d5928e2352469c94b11a523f64a588fc91f3253c48b48f5929e23d2478c94d122923be4a6891091cf253447c46e192861b82038c8f100e1238e477807080ab239c02a48e191c2015246ac8e300a9001646a800491a7234c0024f378db62d12794c7891a8132260088c889e4f20f41194c878022321a74dc03b1d3538760088e1c95e3214c5784b1790762c5a792c83f1e793c8e4278f429d43213c7504f13907e3d2274fc8511d3d35c61ff8d709e1f211c42c4ea38746)) (q (ReplayFast.packedGroup 6 0x273454d907915c64206322886f0712404a811d08120461a843538ac7159a1914820871b1c562fec5508acb0eee420e2d887c70fdd408e84090230e36410456a8f730e4e420c55450418c8a21aa811d081204607a469a90410c864004841d08315bd41064e688af0f9e07a43ad9087116610ac2168f871c8e0f34842864510de2fec8205085939e282c554908500e200fc48f82df0495421e1a7835306d62e94842ca9914e628ac32380fb20ee184c2ce8c5f0d89420684090790e3641ba841c73b20dd420683c872520ff1cbc551507d807e41ee0dd811ca0f30db442c50778c8e416e07d86109897312c350905b02261a9c51e8a55159a38ac1b68d9b154140a60de86d89897416c089902914be291c571836d189622bc3e28c05155641d631d872f10ad41ce2658b6d09da17cc0918530a0e32374836c67520b9417e07d80d4a0bb16ac368503b90ee2a52814cb7920be417445790290f8a18ec60289f1151640ec8368d47154d41be7158b6d180a16840d586c4a0db3a143d58c570dfe419c266881b171a0bac74b88a8a0bb417c45790290f8a301438884f520ce41a482e9033196640ea835c7030dfe0a84101505d915e40a43e38a43154e1cbc82e50698f562042833cc970b79417e82f90670e6a40ec31d9020a0cf40a46a3863b0e621cd45535065870e418607d8346a0bf1c6c82ec8572051416e089864516d1416616c89bca07f3f642d8903f14e13f66545838914c9317656c85b11549044e7e8811318ba3f6455c8a5f158a291c30d88b31f0e106453a8a9b20aa3f4c57150558e662dea80cc8b31f0e106453a8b7b15353f6680c8ae71fa2415443b8fd914b222cc7c388af1a8e106452487c514b6416c5264fd99fa24064573905510ee3f641d788b31f0e22bc20c87c520b2351c82e867320be41843d5881120c7169436850619fa6290a82fcfa71532416c56f505d94ce2a3455a905b8f56204c389870105d6089c101505994823f4c56d505790ee296282ad0550e36215c56650558e3622bc43b8731203e19cc82b87350f8e415282bc85715bd41565528d8515b1407e5598d47156940667e8901910ee2afc459901f08322a3a829cd85153d40e64598f87083229245bd8a4ca033406430c90012021406643b8fd12072406456450518942077438150199166406420c8a90a0733f4481c504f8456413600b81d5167d40962e285faa023186c3118a9c98bb044c7e88c5d20222b14399901316f6347c54d501b8e8a1c02808cfd120364044812504b8e9621aa824c2d906ca116a823c3a110e9406e7e890252072406c68f8a90a08b10a419a50438b3e13da820cf8d207f0e2454b503d987640aa81cc5cd207140ee43b8aa4a07322bc3e28b65205540ce43b8ad8a0571ccc3884c5d822640ac52f8ae3158a3174523502ba05628bc52e8f51206540de7eb885aa06740cc52d90358e56310a819d02f0f561bfc2658a4f20631cbc621502f8e36310a815cfd12056409645787c510ee2afc6a39025158140ae7e8902b115e1f1443b8a411a8e4094521502b9fa240aa816c4c5093d40ae8148c5d86da3172814c8af0f8a40846a38adf204b1eac39886ff10221c4426584cd08ab16442de41139fa2044c56b8a5708aa408e67f8ad49f8b0b3c3fb4cff91663e1c20c8a6d15260e2443b886d15a2351c39c8ad288ab3f1451f4113875e044c22a8cff14be2b8c7e28a4699ff33fc5618a3b1f8a294a67fd023145e29747a88cfea047408c8128a3d1f8a2b32813c42d08562c9a812c2f91cb5408e36d8f970db63f14810c87715b53f161b68fc488ab3f4422a8ac51476294c4e68a8f10ee2afc80fcf871a8e29a480b8ac088ab115451e8a55159e273480eca91203721dc80c8ac891a3234416f50199f0e351c5358acb202f0e2480ac73910d911568088454a0273e1c53a50118c32189c45990110832403a808c3af1f162d747cd500f90de0e241c78a1a88ab30f422a500d8ca60e3c437445588aa297c5e9842908322924526838910ee21b48048a58a01703741a350099a8e401639c8a5a88ab173417c8455148e401441850079a8e290a802c6db1f2f21dc520445588aa2f4a5aec6531fbd115617c85cd106207a422a89cd08522a6c53a838910de21b44e886530e361ce45558a2d15c216c41b5803f04961b5c16581b1091525262d8850c8fa710a42bfc87714dd115636d86dd0b9a17ec2ff81951fde1154368857f006610ac4578b5d00e2360c4a487d288ab17342ff85fb0db619e422a83af10ee3e5a22acfef032a1b7422a8b5ca007193c800c73f10d52d76019842b115e162c5ae84b69fdf023c04586d688ab136401984df0dbe1b744e6842b115e1f140ca885308aa037438887391fde27ac54b88e3161a16c448588cf0dae03840de4fff8db620c2089c1131cdf10547374ffd957a1a8c5634ff593fa0044006800f122d3f6651e8fd3159939be7e888b282273f647e88113150229f453d861b109a29fc2e3867313ce26ac2fd85ff0da21b4c45988af0afe063c15988d7126e29ec53f85c70ce639bc2ed84f9095612da089c1131fee3fe47fd8ff5109a294a7fdc84d15593fd67fa86190c3618bc435873f153d3fe64268aba9fef213455e4ff59d5a209c42686730bb6177c25880bb153e288439f8501871e21b2089cfd1022629545288a530c36) (q (ReplayFast.packedGroup 6 0x18945e35103899617ba880ce47216a077c59050ff898a17ba04ec2f9216a0c4c46a809d120a053a156c8b105f20f4415683b2a1fb30c462b8b29180a03e407a8c870fb2003c01b50fb8c9a416a87cc1df0b91172e2e580b50bbd43de86c8112a1eb162c2fd50f38f2a1e4c59050f1882a1aac8308ac2a1b31a046df50cb870e432a864c6ad219112a647484a9161911663188bce8227044c22c90d8a1df1b6c52c50ed94b21f1c52d50eb8f8a2c6a874c7c71161436643c8a5e9fcf12c42854ca78e763012254c8dd0952233a22ccca721b2291c22c8a2d1fce439e54d90e58832435a7f3d09d15c602ec1b582f91fce0c4a870d09b197217262e485cb119d3f9e05d863307863f9c0f48ad721c2436c0f48ad70e6607742eb886b0c9222c43e290e3a05613cc59f50e1882a10a453a838916f6121c3a581b118f62aaa84ec633177d404e0ec827c88b3291c809834f06a60db41b28ae31536116453a810f141e274c17c8fdf10de2dec56286190caa1aac2e28aab0e662b5c0f48317016a17ec2ff84df17a63fce2168ff288b3291c809836d15c60d4c53a836515360d3c1858fdf10de2dec56286190caa1714555873308b22b5a809ca471bca2b8c8098a9b0832273456b909d21b72f4c5625013948e379457190db03d22b5c7ef8ac50d561ccc5bd9012a1b7391c5238de521b62b8a86fca7517330cd445980dd1731437606e85fea1b70f0c7ef8ac50d5622cc1d0844d021e10542148485090e29d4165900f16f604ac38d834b041a090a86cc8790225435e1e28ca2a1ab195482550d38d5642ba868d0cf044e185c35e90a89863192c61850cf844e13d485450cda15e2b0a865c5d720c22b9a7f8c089011a092a254c5c90952176a67ac2f9062602d44e78a0b05630cd41588ff101dd17660f4885b139e282c56a8ac301f6185c30884d90c962aa42ec85db09421c122ecc02119ea17642d58509047e141a864c5830da1431e2e2862f1a9d43164f289d91b5627e2861cabf1fbe289a860c649200142fe56987c715a142f654a87c7152d42ee36d8abea1730e841c48a16a16f25f47ef895ca16b0f340f28e46a167195480042cf8fe21fbc1678fc0a1631d1443650af8b8a17fa856c2f9079e41ce05e8312994f044c653887920e542ae0d08488a15300440068038a0e72ae45238ae306da41ca47cc90311f209ec1db809d029d429e3cc90a2a14b00fc28750a38e621c02839c85910b61c6c392872f0c32189431f8ad715562b148398a2ca14316bc3f7509f95a242066a38ad2a03307a47234fdb8626216c05786190be1329e08988791572291c65386a10d562b143229041168603747ed873315ad3f6e4378fdb05f2273454d8389208a29d2653cca720322b5a7edc35306ca3f6a80cc7332031329e55c8a47139a329c1a98fdb86d629d45168653201d329e5238ab9139a2a6c6538ac516ee29d45ae8a2d071221bc3278aab007e406438d8bd3082a07a47ed84850596092a653c9cd21011f4e5bc8a8c8227044c3e98ca714a228bc52f909f14ba18c46ca885b0e5e3f541bb8a4f142a2ca62768b28a13f295435390392012415a7ccc7d50e2133fe3e38b1a994f1f4c0898cff1f32329a84dc6830cfe2c927ccccff06da37947cc509986da37927ccccff06da2ae4795c85910b61c6c392872f0e5618fc5588a9d156a287c2768c050f561f6438a870103aa2ca41154ca7994e2ae45678ae30d4e22cc7c38419212e29d454d8a2d07123caa653cf990d4e1abc3568aaf12fe26fc4fd8acd194e2b1c84c8b0d11d24274511909b197202ec1b586830cfe23741e681e5061d426e35385c90b96426a84ec64d16d1426e4df897f119e077c7f35099885622c43e8908899eb077c0f28cf4a03f184480ec0dd02313f9e17c8fe6994f1a9c35082f9194e288c326886f0c220d3c1c783a101ba29ac7c783349fcf0dac6c34f99916610647cc901d15993e664598419082a0ebc7cc8ab71f4e2a6484b906514553e664598419085610b480f90971f3218643268fe6a12f19cc2e38cb8a03f22cc20c8f87151a299c5bd901f10ee2aca80fc75b0e72407a84ac5c90b96232a7efc64d1fbd424e3938b4aa1231d145144f9990de403c84883a11f3142467c38a62a11f3614514508d8e662a4a834c62f15153f762d8863d0da133fe5238a39147a1a9c67f8a45115e1f147ee8a3f10ee29046a38a430e62301462b906720d13f7635388b3083228d420a86311a063f7267fca3d147219cc2e38d2b146a33fc43783a1142632e63198cb899ff186432685df0176284a625c6a101ba2d0a3e9cc4b02261f4c52b8a5f14aa33fc82b506f96f2293267fca2f19fe2974392885910ae3f541bb863b142a421452750078baa234a67fc6a7201241023e9cc4b0226401c83787d319fe2b5c845c87715a133fe1b68b488fa71f4c56b8ac715aa1a9c67f47d38fa61a9c567908990ee2b22840d081153524d631e803f11da14342878935210f124425c47d3939a3e1c3e98ae3153629d43228b708fa740844e6864510de22cc3e98389207541be8038f97148d408e5bc8a34a00f312c0899023147e28f4803871b20822914391906f146d401e3539087148a19145fd9006a10f41e4621863f1f6a284c842c0fb16d941e67ea8858a047312c0899023159e2b5c35390790e361c948208ae2a0f3) (ReplayFast.packedGroup 6 0x22341e983d5222544be50a8a5d0aba2f4c4598a530d4243ea75dd127069e28bc7eb8fd506ee3aec50a8bd31166294c35080fb0c22192c527872f1b2944b62b285bc9d77105450a8681112222341e18775090e12140e2863113c2259442b871b0e4a1cac3978a5714b6293c1758ebaa2570f2c716512788b229742ae9127116544a64f0800d0022003c4a3512788b22974340889107aa0f4c446855d1162444e35686af13be268c4b19113161a2c943c290fca2431ab43578681176e2934446889107aa0f4c4ef89a312c63f6c5928b0d1162444e3e890fd90fa29622aec419149a10a45248389085610b420a868113be268c4b18891111a0f0c1e983d5090e06c42ae86331fb62c9458686ad0da53f6e3c9878f14ae446452d455d883229343408a151fbe294c355861b0da5092686488e92226241c2ae9028813b0924089892f013a0dac1a9824902263f6c87e86e514d6403451150fd813a0db40898249184d3cce3408f32984f3f346df409d8492044c04e892f8dca28f204ec2490226027437289fb137e25fc87e449591c224bc24a409d9fb6309c372809c9fcb3fbc86486d311d205b47f2409d885226fc4fd8a6b201a02745114c279fb61b9461350f78306051a613cc2715993f6e86c8aaf0dcb19dc6df44958d522c342d384df1dc217ec28686e5092a0102770c5a709be1422354c1990d522c32613c3d105f236fc3388fda849343dc0898249184e28e47709121116544960078938a2430d3c3558a3b20322e9452250199faa0dbc8078a129dc322cc3558a3b05f20f446df86710d92216c5228ee11cc1309e6139019069e0d4c1b6836b224222ca72fca0d20ee418435f86bd0876397a891c00f129d44863558761222a21ba3b0ca730ec228aa80ccc270cc23c4c2718b839166000617c86ab00022e0c48289e313ee19145cc49059e260be4156802f066a269a000cdbf0d9a1b2435586a12246000404489f720ee2d0c4eb83b581ba0472000cdbf0d5e0f4485a86851e260be415688d5000224140a783b489c744946df8671203222cc6df91210d92263c2718966a24b36fc3389019116636fc35086ab0d921b34890912397b625ec83b895aa24336fc36482ad10b6273a613c95f223e0d941b58a8d143e3f7c613511f936e27cc4bb90fd9e2622cc156c6ad0d5e36fc34290b5164a0ab4586495f92f227d455b836d10b6269431f863b15ce1c6c3958a1f153a43f455a4249a1ee044c2168429085610641248a39146228d488f8a4507122dec437864514763c4c4cf89db2242257c586505d8d0a41724afc95f13b60f446df888f0d0a448c59251218d56448445751238f221e545218745147d44863e587391485447e484836f085210ac2168a39223b28c4509900f115e267c4af89db11be446e43e8a40a21f23ec58691078b16029630185fb014a03b2807c6a10d5641dc51d4909885228c420c841512122f9631f8bce921328d45098387179e18948308a3a849343dc0898249069e441c88d8be508520dac1a789091f1e2d7450b49098832443c807886d0ca6193c88a89091439424618b911d017d2426355895b13ae1064215842d07a236fc789888f0d0a42445928908a1231e543c890911449446e124836b08322a3450f8fdf22362ab288ec09b0ba217fa889cb2522262c3288dc6ab0832443c215842d13e625dc45788df222144663a28b7aa20f044c87b824906d60db41a791070c322adc2148a73145610541e88dbf0ce241845618fa58c462aa4881887d1f49441e08990f7049223de1b6836b156e10a45398a2b0ec21064215842d082a0be41e88dbf1e26223c338868506d60db45158a0b139e263c55b88f70ca22aa448488f5164a441c884c1e5062d24264848b0d037a3a562d386d691ef0db41b58a2b1416273c4c7834f20c22b0c88481e90f2a0c5c59288d512122c3447b81bd017e174474a510986da2adc50589cf131e2b548849103015e17bc5548317094208f40f2823b164a143c88bc5a716191d8635086ab20ee2b0a124c4190852136c12486190ec227ac5b889e28ec3136c1248619083210a417c83d106263cdc05787610c4e18f488b91018be23c963388dbe91e302bc7304249883210a412489eb13e6278c1c4886f0c8a27dc13dc6ab1fdd092620c8429082a19843b0809d005e00b401889af134e04741c481b1091621b4165871b049102761e882f91e4a42d47238b83085610b46df8685013a0edc5c18f250d0a237447486ad11e2077c880827aa22f299c5468ab1155a2a741c48efe8ec319843b051158c8a194c51051138d5a43242c186851fda1b5a3b0c3d11c8e077c17c8313216a2e0c215842d1b7e3c4c4478685013a237446a88f111ee02fc0508831076e1d8413d511190fa2aca887c9af136e2d744cd510d94ce287c87d8aaca217132c38350f181f6050a370c38721e1136e215842d05f20f446df8f130ce21a1480c8b831c8e42d41898f3703be239446a80af11ee136c30c86c9221218fc05f8003014220c400086e0a21317c455b46e18dc2440646f88ae89b7406417c8b83216a235447b83d1062602bc5928f37085610b45e78ab7139e2b5458686ad0be217d425084cb1552169c88380b1007e440426d8508a20f2adc05f8a2b0142026c32385ff158540661e88a0b13e640644ff8bcf0c3218ec88189eea20b))))) (q (q (q (ReplayFast.packedGroup 6 0x16c46c181710dad229e06e83348b5b16b43bd87ee822702745df88b30832044c5718a99117e2b7c6a390208c0b02fc001809b096e18122aec8b3115e1f2c80488f505f215741e681e521211576216842b11c6242c20c855c82272efc7c3809d0226231453a8f03145a0e1c5238a2d1f0e29d44598415114e418456248a786da441211dc1a70159044e5df88b3083202740898a35117e290c6a38f9682270db4453809d177e08ec78188b308323e1c0898cf510f21b047e9863b16523342370c1bd11c6242a2adc6d70ab61b4a11dc36d177e22cc11d809d1e061b841b688a69e5705e405480d48dc344143704bbf977e31d45714e47807e1434843850e9c0700cc0168949136533d653188bf14e1334654588bf154d2efe35586a104762efc31d8cd1158a38ac5554cd18c761a9c35088791fa2323e7158aa08dc310643704bbf977e08ea370c42902261b8445f8a8f20ee3e3a5dfcfd32032216a466ca6314361f9e83b8a8e8dc3044c254ca7120ee2b0211ec735180908ee04e823b047a22cc216842b083212a44ed899f147a291451c8631119a3f82254c4a919a2425c84e8acc895322cc20c86e111661064215842d1f0e426456689cf141629cc5158fe10c5e2b9c5948aa8847b1a9c51e8aaf21322b3211dc09d047612a44598419047a291c5228a39146a18c434188bf14862efc45789db116610ac216899f0f96238c4858631083206f459e87e70dad08f611e8cd106d622cc20c842b085a22bc84e8ae3131e273c5058a99117e2b7c3e58c8e847b22cc20c823d0dc115760de8fc10dad08f645788b3083210ac21684151f0e0be484c8ae3131e273c5058a7314562a642ae88bf15be1f2c586909b047a0f340f28ac30b8a0c5c05a8e02895312a443c8a46991f2c3485a909a8af7136428644a98d923f4c43c8ae2847b105420c9061070e2a6211dc09d075e08ec11e8f871f4e28c484c8a66847b08f45228a390c623f6a11ec23d19a20dac35686af05f218cc05d8249213a2b8c4c789cf14e610a458d90d7153222fc56f87cd0af62c3211ec6ab047a12a4047808b141618c436c44a98d561ab435786a121322b8c4c789cf14e62b0c2148353163633d41e283cf079a2a6445f8adf0f9a23a47e08907037a1b6430c862f191e183a11dc09d047612a47238cd106d622cc20c842b213a2b8c54c88bf216a18cc0878fc2895312a4723ca45213a28e2254c4a919a33c0c55b45cb85f20f3c66844a986d61ab435782f90c6602ec1248e4711624274571898f139e435c54c88bf15be1f342e590b5215a0c540ef84a89c8f02ec1b586ad05f242744c789cf201215ee65c90f9062908ee196809d0476291c4ed899f148a28e450986310af622cc4578415083228d41c388bf14861f2c8308a3b0b8a172c701cff30bfd15ee3188a130d421aac51d80fb0c22192c51b8e03148622fc81b423b813a08ec45984190af61b8655c8ab7151a0db445f8ab50bb31cac787457b9166106420a855d1fde22bc4598419082a0cb47e98ae3139e28ac54c8387117e2b7c3e585cb1fe64184866423b8d5608ec11ecab9156e2ab41b68f2a84771a8404e823d0af622c411d8249811e022c36c423d8c3218c4573905b145508ee35586a105f23f4c5718a2b158603ec30886170c9613645548249079e02f4856831706ca08f411d8a990a1a22fc2d88ade84933f4c5158ae30d561a8417c8249089a0f141b289cd1192391c1898ad503ba1eac2ec42499fa628ac355824921322b0a124c6ad0d5e1a8407d86110c963f4c57189cf15322aa445f8adf0f9a16c447482488af7105420c855d1fa62a643708a2a8abb18c454c90cb145509264839028822728b450d88bf14510276089809d0af6092452a86a7075e3e1c459903914921064526905514ae40144da42498aba29441248a2ea1fb1674894424994aa1a9c4598419085610b420a8f871492297433b83af136a22443ba828f07aa3aec12483771349092652689df1346258c1248a149f8b1f347e25009885a10ac5864be58b4e137c286457b813a044c2ae8a510af62f948899039201243f2890c5830b161432802c7892009444e33886a10d561b343648a530c8a2d0c730886f01ba02bc1a7812502322852822c2ff2089443e20c912a97cb15745288bb7149a2f947c39039149241547ab900497cb2edc52686ab2226294c58d864516e229222bdc09d14ba044c517857b06ee2f922bdca1514ba157452889df1346258c2bd86850d0e44847c388b3115e292420a842d08561064526838720c23d44529910f164a0f4c447878721f9448635086ab0d92294c83b8fdb9faa216a2bdca1514ba157452889df1346258c448888d176e0f4c1ea8a4d0af63e1c4598a49082a10b42158249870e09247b0d0611ea13aee38d87250e5e295c60b8a4e8af7285435086ab14a641dc7ea885b0c7638ac527455d945e157452a8ebb14ba2954353868113be268c4b183af1f0e22cc5248415085a10ac20c8a4d20aa26d4448857b051e3f6c1ea8a15164a18cc8648b0c8af70e244ef89a312c60ebc4da88911ec20a3c7ed83c307aa296c2438485164a0b940e18b0d0af644a275dcebb06ee116275dc6a711661064215842d0c62277c4d18fe08abb28bc893912f06be292475d8a5d0aba4484459512f9d7644bc52484290d0222c445991139122) (ReplayFast.packedGroup 6 0x241685c8dbf0d56445435089b512b61ab435786850d0e22c41e887cd161a21c444787910f122fac59244a98d561a844c58a0714522b04254907706a62412471c6ab222a1a8421490b9136a238c6df49b59336269c83b89ba91c710a420a86ab0d0e1a844ad86ad11c640224adc9d713c6242683b89f6895312a451446c98d4e0dac0008dbf08520dac08786ab0d5a1a8433886850d921b345ed89091216269c7d289ba9217172c804490993c63e944fb49078c1e3c942aecb431cc2029c61341df89b6077c2ae86e5137d15762ae88af0f9622cc26d81df11ff0ebc6df8f13136a1a1433b879112fe27ec81348f987421b94511455d813a044c26d81df11821b9456541df8226027426d81df0ab918160478fc08abb23044598f87082a42e42ae8033005a266c4e589a70ca621c438d8b9d20c226cc4dd85b10c4614322aecf87217222cc20a88c10aba181447c48e38ce21a142f888e3015e397c59248f9a22a21c41e8888f0f121ccc5128a6d20c22af2471c96712f641844ad4605889a3e1c85c88c10aba22cc45787cb0f8a10ac21686050c32194c43189d711c623fc38884d9014918164e888f91e26181247cc9ef0c463fba302c8710e362744215842d0bae0f4417c900911d2235c47a8907126e23e43118733154607a43c483170dda20ac30248f98bae23e40f4909091f330e45df8aa28abb22cc20a8f8714e228a42ae906115811576514865310e21c6c1e882f9173a012c55386230e662b4c0f48317015e050c2f980dd094217fc41586f083bf0dac3308113013a230426d8f870aba077c4d389bb1e6e0e243228c391385077e08984db013a2304330855d03be21f47c641df915e077c3e58d4706d63cdc459838911f227dc4ff84a38c8a30e20efc8af1f0e22cc17c836b07a2262c5038a7115820e2432289d110e22a9c38d863d007e2d3c189912103be02c480488cf0b96128c2d5850e8abb22bc7c388b30aba29c44f189a71a8e1f2c47c455d8c4e0e242ae8033005e180a2aec36b116622bc4e886270f8a157479b8d470f9623e4047808913de27fc815872d0af523e61b58b4f03be42d41e882f9062610ac2168f1311f240222aec36b05f222cc45789d10c4e1f141e8898b140e2a9c01f855d169e3cdc18981dd03be2b4c058902b0e06136425085fb1dc2173c484455d9e6e1ccc56944db82260be404e84db148e22f451a84190aba1a843558a3b21ae284c32690fb14620d445cc455d917a408a26dc11305f202742ae8fe11572136c54d841906ca435c5168b790d562b147f9864d21bd136e4608ae1089a264c50789d312161a8435786ad0d562b1426d8a2d1fe6193453a860f06a62c6c3e690b5215a2c347e0909b0dc213b436c862f1555136e3558ac50d5a1abc4608ae1141e274c31984db11621f143e688d7126e265455585b10e5a00fc84349958e7e301226dc63301760dac3558ac50d5a23045708993141e274c17c84292012136c4ca8aab0b621cb47ed49959dfe356c56b490b91822b842268993141e274c4598f87115e1054216842b14ea136c3e287cb11c6242c4ca8aab0c5e41b45169061177e2b124caca11132a1cfc388871309ce13ac113822912b241a6854903b81fa0d1a7f0c8bd117621e481d9055151a2a4435389af13d60ebc4598f8b085a10ac84b8a1b071e2e748348fe0973b19545ce4da981f619346d44bbf8b621b5c5df81bca10f429428684a5097141b639685b10c6622bc3e590091fb7172c25690a48fcf1924589455d8fce3f6c56786a70aba2de454d455d82261f9c7ed809d159e41b451683a111822b843538993141e274c2eb8f87116629d420a9061158a27445558623177e1572836c8c115c21a9c4c98a0f13a63e1c45988af09b61f2c80489d1155641b42e5c36b0b9642d4592506d8c7a41b27edc09d022622ec45e903b1fb6415620c9049878a41227edc09d022622f445d903b1fb62a4281dcacb207334ac54b503783662c9a814c5350dfe14c42b890058b2216fa7edc6a71fb51f9e089809d0fce21e480250198b624292802c2f911662f4c3508ac5168603748028a2d20ee29d41a98334a00b2f4c562864511661a84307900515c22304873500589b238ac555863d007e16c4396850c8fcf044c3f3809c9fe71a843558ff29cbf0be41e6910892bf193c88147e7883210a472f895f0d421aac45687e7117a29d45168ff3a1f62b123f3ca1b0fce3ac27edcd472075397e20c8429021e257c35086ab115a397c54d8eb1151e1a3c7d2c6451686183c0808c269cbf043c46088bd09b62b8453a8ac50c8a2d0c30788710202136438d8c270d2203542f985151f0a2aaa613c6451cc217bc79580d5093219bc032887d0b2e15424afc95f10f22a6a4afc8c1117a2b846a384e390fa2b7226dc389117a29d2089c11309c6257c271811309b6309a47bc7990dfd136e0898dbf09c62914089809d110a231426d835306d629cc515834f07a219c472f8ac311ee18647d248f789c6044c52284db06a60dac3b088b30bae23da26dc4db12bf436455b44db89b62912484c8cf2011138e08984e306da2424497d0d914712426271836d022624bc1b6901906de0d5c459842b085a4472271c11309c624244598bcf0d9236fa271c11308b2257c08984db9e26175c26d84e29f871cc43d587009f2f2b6c36d8ad4977f)) (q (ReplayFast.packedGroup 6 0x2e664278b98a2f70b644fe517181f20722599c1e912ae254c00d8b3322e22d2a8bcc6dd0dbe232a8bbc26f04e60adc179431983d20c628bac3a310dd43c6013802521e145ce1ed8312a2e31b7436f8b20a2df0b644e4516d817645ae4228312a2d318845955167828e050c0ce81c8a2cb30ec3884061805600940308531200a14d28b1c1bb0db145866c18018a2bf1a04448515d8c361714595515b8e6626128acc35b22af21445965155834207228a9c6ab1f1522564198377178d0f763ca83dd1129349e0f58d26a2a31e943d18068a29f0e6c8a6c0d10649452e3a88534a29310142038068a28f07fc380514590760f6c1b281e92281450e3908f88a0db210c83651418dda20b4188513f87060e047a9513d83fe1e943d18323064e0614034513b8dbe0bec418513990760f843ca888ea26f0e0c1a25135908a0f44189513387263102898c1a3020944be19a82af066d13762e784dd0c01449e110838d04dd448605882fd062544664609118977b17c42f9818917792d1e7de8b46a23f0114298511d8df21bec2bc511b898e136a889c00f002200da884c7d50e254406320862b158543f606e90aea1f713345ad50f9811e022428789ee8d6b1ad445750e78e4e1bb2471c4a111c5437e05380d4a19b1c7451f50cb8f121fe285ac0bb0235426614d82f0a1231cbc4d2508786ce32ba83ac51509321342836c1e91a6941a67c38a6ca06f351c52050238eee1fba807c02d0062372c4e15009811e02343fb442b88563f6a5d9c7b517653fce7f881e913fd3f86125824705520b7a599c4b30f1635da4adc6db1665242e5bc8a96814b0db41b28a98813b0274000890b12b602944608a4d1fc21a8435386ab14aa294c5db86710d0229443228e611686183c2ae81250b953f86460906e9f4b0dc488740a5921600044ef89a312c6296c05286af0d5a3e947ed8f709c8f18f47234fdb8f9a22c27d2c6ad0d5e277c4d1896308563dc64748f619e4a2fac46e86850f1e22325f5c68707aa2242052c0a5116523f62d8863d1fba417436b8687206d029645780010852292420a8a2f1216256c04e8885118e296c5f580a514a63d8447e8a149ec30e2483048fd8c7a3dc2052c623085610b44d189df0f9623b447e87c50852258c7928f71014a13648158f570d0a3d827b8cf250f961f142d8872d13be268c4b1803f214a143426c902b14ae3d5c2578f618d0e409a792c3d31cbf1e444474beb949e2fac4594c27a15e044469f4beb882a10a45248389115e27844b287c50e7e1c4c38882270452139c27590690071256e4858885000228bc04e8a5d118a230c5f58c270d56294c4ad9075149d256e52e895b145e1c9452b823d1b371f1459b4c2797d622ca4adca5d145e26946ca8857069e3f541bb895b14a12fae52e8a2f082a10a45248beb0d421aac5298c2713c228bc38d872f149e13b46448ceb0c2e04044a34beb94ba28bc83a8429149210545178a4f17d6309e52e89a510ae0d3c1bb8f6114292fae61d84291492297438d841512ca30143898fa11ea2089c11484e709d63d0c89480fd068e2f6e1a78bce9217000404e8a5f121622f48378bbf8d4e21e452a4b838e661c024fec3710376117a485c00114ba297c4858a51145e02744fe8fd7117e296c3958d9493fb000452e8a5f1216379452849b58936159c268490b80022974517890b14ae1c944bb885910ae0d3c7ea837712b7256c50a49779fae2162485c00114ba28bc04e890b069e3f5c7ea8377117e285452d895b000228bc395885692b73d447b0907701f610f421d90fd18cd242e0008a5d145e02744ad8a5d1216228c75d885892b7366c527492f883238b2485c4cb09b6294c3558bd30832293445f8a5b1a8e29643d089078e6a305a482c5c70bb523fe26e84a891f3132c26d48e3815e17d226dc6430bdd0ab632385f083bf1a3c2f841138caa2702000c4db000224bc00084db02260be404e81df055a290c4608a3511662f4c3508a3b168603744718a13201e28c41a8833491c70d9c89542ad8dca28f445887c72235077e089800109b602742148419146228d446082ad1426403c0ef42ad8002044c04e8419146a230426d810f03be1a8435386ab147a28ec322890683bf36fc33b8a3d1486351c88d400189b6044c04e800103be436415688b30d561a848868353223d0ab61e882f9116623341b588e31e2625dc4db82ac83bf10640ef90d9151923361b58cae83bf10a446081df0d421aac4668dbf0d024432466c8e3119a43644db48e393e61a043198248919b36fc35686850d0225dc48541df9e260f446df888f0d0a1a044bb89f3136e2ad43c88bcd204d000626d88850226027400088c703be1a8435386ab11c623e45c1836506a6233247cc6a706d62e0a471c4191f1e2a44547864520ee241a0efc1df116610647c78a1b0d93194c1c785cb8e7221c20efc1df1165125626585f283bf0dac0ef84190bae1ce443886190c8a193c5478495151512a62e785fa892b10644d789eb12de36fc34283d1111e00fc215842d06d63c4c85a85cb0929077e1e882f910ce0c4c05791008003044c26d83d1110a0be404e88c103be1a8435380011fa227f45658645095223e4511887120ee3dc453580af06a60c4a254c6a713f626fc4bf86ad06d63c4c47f82ac80031a9c46086c911c612a448283530001) (q (ReplayFast.packedGroup 6 0x1860058007001212944c28061129e045c30c91b1235a2182252c00b0012001c030894f106a25a442581170c3246c442d441d894a2c82030c06112e225a420f800b000e002420e8965004e00a4193839b12860ca41e191b11c59045e4b4884f000e0024005841d12ca25a408b82ff125646e44ac8823004e00a41949191198146e6013802907ea0ca208bc41d12ca01844b88969004e002c00480070052045c20b892b06520f0c1fa89591ce246444bc883d1121045e08b91b1883a25941a786c2a25f20f433d88909c6b22ec5fd4117883a25940308971004e002c00480070052045c4c8832706520e6c1e18e2d1285045e4b48335066610744b2806112e2009c01483290786117422d81171c6a2182479c5c70cf6177a20ec06112d210744be8c0912e1229e16c85b10fed07961eb81e506210a261eb83110512116a20ec41d12ba01844b8896906a2002c0048007225e25e442288a70c321934479894e914f018420e895d114e03e402e8027004a455609f91550c21469e3538c32a2c3191c2f948a7883a25740058009000e229c897899c914f01844b88969083a0d448b0806112e225a420f884f00ba072420e895d05ee0d440138025114e04fa8b0c845109e25740058009000e1864326885b129d44be3238e70a2431a046da50738c6a216a7f2c67b1b6939a61ed845a9c9b21141ec90729c6b0b2c106802500521c6c11a826d12c133361a88417199932be0ce810c8d531d04438441d80160024003841d129e25a44258f02883b25a417b806112e20d440058009000e38d44ac84dd083a267226ec3db107e32ba20ec96900c225c4726841d0836001c004800b1c6a25641ed883f06a239c485b86190c9e25f44ba80e710a20bdc4ab895300364484188833709ba074446786a9161a137c7dd4e4d80c225c40038009001638d44ac83db037625a41a8845c9c6b001c00580091c9a01844b890d71c693936030897112d2002c0048007082e38d643d892a996b02ec08c492590de21ac3a683a480c338d400380090016018443d8958814302ec18c40618012001c0058e35124a26444b48061133a39340048007001600a477a89471ce2194c4a183550c8a25f4355864f12ea186417b8671196a24e463f803f0d56039c427895712a6006c08d8c7d066e44bc5f285ff09ba02841078b0e996b002c0048007073e46c48b04061924a2644030800b000e0024317894b236a18cc4a14b4d83620b2c65a40618012001c00580291c6a24944c88fe5128625a45a689850056009487989a1234e39a44a5874b0c921c1c29a886b100e01828d3ce350016002400386a71102245a734c009000e002c0148ef5128e20fc340802b005222346c287751cd22632879c6ab22b93f965a689850012001c00580291c6a24944c88ef5128e20fc4b4884f089a254c087868121e619344be85c50d563c8c5e9842f1fca177a879c92513220e8400480070016009c0128143028e469c0d881c31182043400c8eff12ea16c436c4b4d8012001c00580291c6a24944c88ef5128e25a45a6895d074246d44ba90f312c246c400c91b78d0238ea879c4b105ee255c4a9801b06a607a43938b4b063235dc36f86dd017a02d487951b5874219548c691b38e7e01828c6c8c10ea221d25a6c9690012001c00580291c6a24944c88ef5128e46345a68938a31b20fc0058009000e0e7c3a0918d00321e2467351b18ea646325a6c0bb107e2d32492ce35004e00a4492896507d20ca28d5c22b0e3124964b48925235546be3e788e8a35b00ac01491aca357002c0048007127246ac4c2802b0052456c8d6c71b0e0546ae392915b86ae20e45f64f3f909e10c419a81971165397e1f08e5e98fb213c21880e3066924964b4884f001600240038c7d1e06250a46ac8d5124931f64b483571072002c0048007073a3cfc00c8c7d1e1d3cfe39e918c98c322fc6304e3592d225b479f8e3522b625740058009000e253c4ac8009000e002c8cf894706ae20e421482ff109e009c0128001073a0cd406e8b750285456e0058009000e253c4ac884f00160024003919f1e06251a71ac0070012002c79f895912d2467c4a3915b1c6a0d548d589a1212e267485bc6451ce1425e42290969c6b001c004800b1e7e25648ad88bd12ba42dc1d091a70caa194c4ba89790ce638d28adc0070012002c8d689169c6b21b471a915aa35b0024003800b1e7e21e44ac51ab92da46a621482ff22ad469e0138025000e0e847ef81470286070c08651a590f2245a8ccc68911193cfe4b6800b0012001c79f8947232236fa79fc969109e009c0058009000e00a48cc8327129e0d3c1c988331e7e250a231c32708c60ca28d1c4930a7d46863388e4c87cb235449283e498fb1c6c01580290e3a31f2836c72120d944d605d9134a333009c0149198a33f009c014919d87fe0ca28cdc6c312c946661ca832698330aec1784175885a3d020b9c7cb183105c641b8d3e82db05cc22e817102da34fa0b9c17502e634fa5e6c64b0c211ae635c8bcca32f087c17082c8a32b1a8c6c15193843a10ec1a551918016002400386710d0239344ce41178362037401380250c32045c09f895ca31f1f54653518d804a00a48c1518b90722d228c4c05d004e00948b351878c62253a8c2c36917a9460e1768272a30319c4448517f8e2245f638a87d90455) (ReplayFast.packedGroup 6 0xd2a012c5930b79006e05d83188017040c1a340098ea621d2003c01b001600240038025230e009400d80610016002400386330c3625744d0838f21e1009600d800b0012001c4ce86191ce1006e015898500c2002c00480072336009400d895d071e0e2c4b0401b80c200948cd802b130a002c0048007003625941c1837f12c1006e012919b00562614030800b0012001c4e6802b130a006c0f5800700160024421919b07ae0c44414885b132200a449c82d31379006e003800b001212ac4ce802b130a210c087919b16c2017c4ac805d000e002c004899d005626140148939003600643908d591296193c8d9401b837600ac4c2800b0012001c014893903d242dc4be884312ae254c00d87391c6a193c4b4897518fe039401f8c7b23622f94123824b016e12bc1548b26931b068c083494d8d62351a02fc025060e113402f802b130a210c8cd800b0012001c4a6805d929e21845e3872300ba26824a6c02b130a002c0048007005224e48a28c7f0c9e39c202fc02b130a01840058009000e1dd43c4877f131a25343ea805f19771cf4605405f8faa018402f800b075a42dc39c8f990e2608a417788151d36145c7384b61800e002c004802b130a0184012919b139912ae0158985004a466c030800b0012001c25589cd93320e241c28961929e24e4259c72510c112ae05d802b130a466c4bc919b01762584259802b130a210c25585e086331c9c18c44b3805626140f48843105e0c52255d19b017600ac4c2896103d2210c25984ab062a00ac4c2884312ae006c41791a10bbe1a0c46e4961805626144218961001600240038061004a0e3480f894e92f30f5c0f5830e92e31afc308496d81ba0d324a3c84313991b0e081834c80bb252c3218e70804b00ac4c2805d1076466c0058009000e00940148b60804b01740158985107625b40058009000e009400c87890d8626444e88ce712f11b0e0058009000e24e40158985004a00643908970804b00ac4c2805d107625b4012919b0016002400386c3236a2d82361c00b0012001c4a1802b130a017441d896d004a002c00480071e522644361918d128e193c324897912fa1a0465d4f2980ba00ac4c2883b203d0176012919b005626140058009000e25648cf8947108601748dc8b6196de253a02ec96d00ba1cfc4c84971a33621824b6d19b0016002400389710e3625b4430894e9667121c241880f118525b64b88975004a466c015898500c2002c00480070d86251c4218b33133a42dc8dd8e7112fa218c0148b611e5230344b6884d00013ca6030805f000e041c1a1807f033a122c39c82f096c301840038345069210f40834b338012001c00586c3128e00a449c802b130a12c438d800b0012001c39c83191aee006405e80b50f1a2cca18cc1e9063220b45a54971804a25c44c88b61000e0024005802523722564015898500324644794497192e225d28d8c02b130a07a40058009000e35dc37887750db625343ea8f990e2613641068507048616941658814a34b129c36e86f0a343254c00d82fd05f6232a012c009000e002c012894f005626148d089791082407a8c4c20d04dd407e8cd8b6e92e300ac4c2919b237d01768cd80278e362182012c009000e002c3618947234225e44b8901f10da00944a180270e7e252a013c1bb017631ec8de4025a03e21bc8d08979004e0094878805d236225f280fd1a112f2009c012901f12fa46944ae918900ba46c609e80dd21a5469680f897d0d5646844bc800b0012001c8d88959117600643618947005626144208971233602ec0dd8cbb0d061b5c08c800b000e0024361894700c2466c06e80e5068e10540dd89530036328c22f83d705a2181280fc9710016001c00490f1128606ec8d089790d86251c05d91b112b222ec00c901f000e002400591b112b246844bc86732349407e8cd800b0012001c36986d90d4216c44a58649203d46c6004800700161b0c4a391a112f244844b851a192e246c40058007001246ec4a190b712fa1aac0dd91a10da546c600580070012253c005800700121b0c8d889a1233600ac4c28e710c8625d48dfc72310c146c601589850012001c00589471086466c5e3405d80c2017409581c9033e0d1a8cdc00b0012001c1a791b1133a46fc4a786c3128e466c1b48970a3370d3c0058009000e46c44ce91bf129e1b0c4a3836d12c2211c1b7895d0056261441a806123363ada8dfc34f0016002400386c3128e46fc8ddc6531ce143c68788060a3630d3c0058009000e46c44c886c3128e46ec8dfc94306d646f60148960a37746c44c8834f00c2002c0048007237610545e989a121e31934878519b80c210d44b68009000e002c4a3919b000146ee1a78061068e037407d90d312f946e645e886ca1a72134869402980c2009401491278e82449a8d8c34f00c2009401491b112c20884137871b235946c601589850e4a46b64238b3ca33701840058009000e10545e989a1032703ec5d141918322064c45950b585720bca742c3d1111d38b61c38def81f6303265ac61f178d25a60058009000e186483d803f1296193c4bc81bb1969129631b90b4805700ac4c887331d09045e3ba8b14805700a401587030e6a25d40058009000e045c49c91ad18b20d3c1b6919a855f0dfc19341d3855e12920e8c1d303a20c42252c2a908b5045e01580291bdd)))) (q (q (ReplayFast.packedGroup 6 0x27641d1864d1836483a22bc877140905b600e86e3244e27d44f2884f083e01d4039807718661a843538ff513ca0d6c319816d0b621c7c258850709b2185c06e833505fe37aa0b6c633108208b44f889790eae19245c089e0803b1b8c91389f513ca27e435585c50c36375c371922713ea27e430d85c50d56210411689e5083e021c4aa810f0746475432a89f10b621c7c258816d0bb61b5c2878457003a1e3484d88da82db16c430d86ab132e021c0b686d71ef6143c28381b5003a137c46c920b11d21f343fb52278fc2489c4f885b1245227e4311922b13b2194c1d191d4a4571aac66752299a4a016c8a886451cc2134424c86131b8e1aa2913cd2513ca107c226807500e601dc3278bdd0eae44a4435887106a20bdc46383a313b2455c4fc8e611b8e2d0c43c86c4a44b20cc42b5223907e487a910c7791aa1487e1ed82f7062548766598a08a437211c90a52199166485e0ca85fea42b0254048807500e601dc42b8bcf0e361c8c397834f1402277464d827313ca07fc1ab9128a4271cac4ee52118d162242256c83d0d1212b42ed520f8126024402b8147028a029c06c520d86ba0ce2905c997010e255416bc2d105ad482641e8d4aa40f1ccc4364db7812a024c6a48389013a36dc2454b2d86b60bdc59652058f9a10bc59b520381ca1aec2ff4dd5812a024438d872b1ba943d62c690f4a40307e419451ff9a622f1a8fec72d180f00fc1b88c0698a3128462851fb8796223a2c0c5810b1a1fba8fcc7c71b612cb620f8b2c9967211c65951f78e6e2c0a710cc0b13b935861ae8d6106ea38844fc51f599c6282222bc4571a2547ce3918d92a3e320d442d51ef864e029c4e651ed83661b4a8f5c0c3027947a61a6825d068d217e347885ea3cf025c04884cb0a5d47963128bf4a3c722544ec4477906611da6b3c7791acd478633d888c9b2320f46734cdb812e025402c805b1b22336a8efc7890dd5461e420871f230d476620f88b6a3af0bdc17c8db713c94756049809100e6477a8e6c6252399474e04a809104420e2c13851d18e6a2daa8e6d1cd01ba474c38d91d10e6e27744308d5f812602446af51d1a3a2474e8e680dd23aa27c442491d310b62f3c430883510722844394872f1402278450489dd0f56451a8e9c0930122474a8e6d1d513e221242fc80950126024403991d9239a27d441b8b3d196a1cbc1a78d3113ba27641388147028a08848eb51df828e05148ebc0a7021947368ec88490d5617fc41091d513e221242fc80950126024403991cd10b61cbc1a78d3123ae277413889d9002a08840868144a39b21240498091239a218441c834f1a6227846de89d8a3bb2cf44fa51d9a3b2212435585fea3b719c43558da6a3b3212438d88212399474638d884923a228028eac84923aa280441a91d90e3647326afc34f06ee357a8ecd1d5140220d442485f9012e024402d85330a6a126426a885b23af0254049809100ea01cc03b834f1a6227640a28147014e04340688915044e44a4138836d13b9475604b80910e6a2dac29989f509b2171442486ab0bf5474e1a781451a6227628e8c8352399473e06885f0a39b17e404a8093012201d4039807710b2215c1a7861f0c5a18a44fa89d913e2051c0a280d1018a44a4086836906da27b44ee874319352eb621a837d00c6472c0bc817f0782120c43f82b5175a0c8a8e5c37d064947261e58a60a38f0bb440951c58ea6470e1c6886ca3831ddc3b251bf830e322c8dec01501ad46c61938323030a46c28ddc323236b0fc41f98068a3670c9c19187010e0606142ba91b1854601a28d0c71d1885467e1558fda87ab2234448878f07aa23728cdc3990736011a0adc3ed02b6062a8c8c2c7089602043ef51878eee32aa8a8c6450bdd45262bb818900d1401e2e99006a27b19bc440819b02ee0592889c8a921e317d437e8328a1c31cf4868c21f0e2533f641d879319f905be82e86d10da6169c0b78b26a19f2794007800d0022262285bce2b16da06ac08250a9917e0bb440d501f90662244366845c9cff2a6c5448e7f14e93ebe389871109ce089c01d494393b2003c008800d12853e7617b835106653dee2d7867f00c12d1e2928c8a85af0b5c59344a9892212a2003c007168d3d0e00391489e53001c8894bb3800e2eca74bc00722a13a2e003913c977b001c5de4e71800e433a6acc007215131fe00390d097df001c7d7407b800e01ea5c6c0071ef501e60038078806f001c01b407d800e01f201cc00700712d860038f9c8077001c01d4b41800e3d0a590c0071d2d1eee00387ba8f3f001c3cf49cd800e3a2a4c8c00717dd26160038b8c92fb001c5a04069800e01a23d3c0070f4d25e64cb808712aa010e05d81bb005625e408f90e111b6010a4bac57509a125a635388b492cb05ec0b249618e561c7449c81ff1281254e149827c87af001c1eb44ab800e12ac03d807d10ee1f7c7a1446d87fe11b44a9495d82fe1222495c87b0895245e0c181c6895712ac1be898910f221ec48b892b12af1a9c7c344ab800e245445f83ff00f200e401b807b09560bb4175895711520c8c1928205030e01a42b98b5a92af1eac1028322895722fc1ff887b095612124a9c17f064912ae1a4844a87af1f147a140b7864a0ca41cc820480c31aac368405f83ce0784590405d870a10d475b402b83c60bec18a4029870a) (ReplayFast.packedGroup 6 0x8c45068847106a3c0c4ec801d10ae365442c86190c4a27d46b789f8803b08e41188a0d003a27b437180590e361c944ee839d12f233ca11cc231141a211c41a801d13da024c048823914222c144fa8b49242a215c5e789f10e360d3c69889d901a219440a34b498126024430c863f1ba52c161188a0d0c6220d4423801d13da02540498b0507d22d241188a0d108e01d40398077082a22cc681c6a7198322047fa4b05847228441188a0d0c62211c41a8cc113ca340c3e28d0513f22c1442b4d038462283442388351c42215a660c231141a20d4340801d13da0254049807500e60cb42258d03069e33042414d03846228343188b1f908e47c211cc231141a211c41a801d13da025404983ff047227d43188b1f1693340c2414b1f803a27b44ea8231141a00744f683ff0dc6348441a88a910ee22fc2378a0514120c8c36d87770e3a376a22bc393229908e600e89ed07fe1b8c6908b1f1692115c43b84a1047217d25a4c01d13aa27b258fc01d13da0ffc3718d210bde128422b89d590f6225c6b844578dc634841188a0d003a27b44548877117e47d45024231803a27b4118883b108639145084231969227c422b89f51a4a00744f686e300ae016c11889d50be2363c45e88c1163e284450480d51c2a1c7c6db884d1a0a1f1c502807700ea01cc89483a110e21d04000887f13d136de03b807500e644a402d86e31a4a2754049809100ae27e4730915101aa12846b992291aee277258fcb4913e200744f688c114121c7c2d888bd14223854692845713ea08c41ca8ddd10e227643a0863d13ba2c7c4fc8d83a2a2353625090a4963f0e5404a8093163e30f42414b1f917a3c145084231969227c422b89f5003a27b432289f9163e0e546a688c104621c7c5044d4d812a024c6e5423188ae27d432289f9046200744f68b1f16ae28443558b4913e201d40398077118228246c1887d0cee3fd258fc45713ea19144fc884d0ca6276400e89ed012a024c03a807300ee44a458f84d9241e2ec44ee81e906d636dc4f280e705ee0cdc106871510d23534246520f88ae27d432289f910c6475e6a18710963f115c4fa864513f21aac5a489f1003a27b403a807300ee475c45e88c1142228246c1871f0cee2c7c11851d788ae27d432989d90c322d244f8801d13da2ec44ee8727007e08c48eb89491411475e04b80950e721f5440c4dcb987a122a6d5cfbb13c9363e5ae8bf301a9275600a89d49afb005406a4b4988ae27d4327801d13da025c0488d8f13a21cfc4fc8389074214cc355884d13ca276426c86271f75115e4208457142238546734457803a27b445e8bb113ba01dc03a807316ae44a442080950126115c245848d23ae0f0c1f789e908960274196884d1afa0dac862445783d221041a78389074227944ec82f71b0d007600e920f1a92483c00e8b4913f236ac6928dcb089a1b8c02b89dd245a3984322923301aa0e0c5fb85cb1412115c46352339a4a454402d80151b1e1342916c9f5003a0cb49078b49218a27e45828dcb245a1f144ca89f1007e12c4852850b0b6213645048cdb8e721c425a4c01d1b96483c91687c50d5648cc4ec8b4913e2336c69c89f514121ce438884d9245d336e9078b4913e248cc4ec86ab0bf200746e5922d0f8a11343718d391412349404b809500ea01cc03b87391032336c38884f70932005443f81070bde111c4338346969321349078dcb0f8a007422692351a92193c37189d10e7e40041c18b4913d221fc43d8cdb118d48de43d8a10a46b27d400e8dcb241e48b43e285c5109a1aac39f8b6596ca1c42919c01d1b96483c91687c5089a0e3c9198a090f8e281491a89f5246e46dc5085237803a372c3e2920f245a0e3c9198a0908af1f1c22b5235a01a21dc46352338e721c4426c922f13ea48c632985caa45f21343559024a45b48b431186270c3627c44ec89f5071e2742916c32d13f2431431e8dc2a4570a2c1478460a41f283442388351b961f1400e8e211ac14216318863f0c7627d44ec908513e13a563568e949c431c6c3928e209b9700746e58b0523ab34144fc497992f20822582cb05141a35246c789dd0e4e27c2582c71b0e4a1c8c4ee8b0513e1372e226807500e6483c423884d141a372c8ea8446a44f02bc08f4dcb803a0cb486289f91b1e27c431e8d4913ba00fc1b881bb076a00fc03a807300ee2ee41a69129041a372a907c8b1083227a48eac87b23aa2842905c6a70c6619cc3694d6190b2215c30c86251ac138563c48a090e723852869c61b21a5475641d807500e601dc43f8881140a3fd433b8e2ea13707541024dd786e623625a4c07500e601dc894884301391e363c688dc803b00744f2884f1a59236641a8b48803b279420f844d012e02545088dd7003a1e2450484df213500766eb801d13ba2794427841f089a23645028deb141222c404b80950f8a426e40a8f7b902e1ce44624deb8f8e3aca6ebc6e300b2016c3e088d993ca01cc03a80771bad137e4278e0e803b27943718097012a01d4039805900ee016c00e8a0909be1f1446c8a0d0ea6206440a88bb0f82375e8d38b1f90fa3fd24bcc095012209cc0ea827091b709cc13881d50411236626f87c5003a28244f2884f06ba20d442c885b0e4618944f88ca713f1137e4f2816d909e254200ec9e5109e007458f8a0c803b1b8c913801d02da)) (q (ReplayFast.packedGroup 6 0xb7202bce2900b613e481e84cf003a28046b8807500b201dc399870100ae004c43f908504fa21f43e2854f0ee5015e00e8a010e66349402b891503f245bc3228e6110e20e8406a50859c52016c27c903d099e35c4692807300ee21f43628e1523a940f68428e29093235c400e8a0100ea01dc8e990472079421600e8a011c5213144fa862f1ae201d40398077210a230445e8a09142216c416e8779140a21f490d8ff4a10b005c00e8a011ae20164399886d0e020e545d88202a07b1f7c8154d71941a35c48e99047141228143948e318f8e42126b8ca0d108e38c44f08d71106620dc50889f507fe217c45488bf207a28226b8ce3113c247d45049215117e21ec6b85215941a211c31d92151421486e35386770da147d69168a0ca07b21dc81e4e31941a18ec41c8e3123ea4874508801d1402025c04a88bf0e62206a8fac63b23a64872842c77523a633645044e31941a20e431d921a9c5347d44fc8e29003a280437f91d3141238c45068729210a00745008e290dfe474c5048e31141a01d40398077225248ce41c922d8c7632ca914c839225138c68fa89f917ea45444fa801d140238a437f91d3208e1c0c0ee807500e601dc7189129245235244f287df0e26093c43882f7108a19344ec80bb06aa0c52914c01d14021bfc8e990470e0601d403b906b03aa1f7c3894e3180b2016c00e8a011c521bfc8e990470f7e28243ba8df916ae38c28face29003a280437f91d3208e346450251db8fda19628b7c077002e075427b87149c5338a48b789f90c4613e400e8a0100ea01cc03b885310921cdc39889dd1412473432b865d23b647d4907c0d10be947d67e99128a3e3218459e834f06e60ddc4fa89ed13b20ffc8a64fd390723f4a823c01d14021dd43d09046a3cf0d8443051e58d56180a8b7c01d140245bc3988a08a3c703ec1c08348a3af004c06a51d3803a28043ba87ab208d47464228d86a2df45bc714ca0d003a38a28b7c71b003a280403a807300ee18ec430908522520db439b89dca10b18ec68889ed10c20d3c2fc8bf5003a28046cf89f50bde191c4ec837713ba07fc38283230eea0ffc823c2dd1421367e31d883719653446430801d1402367c1b4837313ea27844ee8b3d03fe344281ec07500e601dc5028d470d4e408e43c8ff49f671d145b14e858e5a420a22cc84708b1391600e8a01012a024439b8c9a85bb0b746c889f49c430f2c8b74ddb8e9a376a6dbc01d14021d341cf838d13da27946db8c3299a70074500874d012a02446694cc581a233061cb8326986f18ec61b42dd85ba00745008737198227a46628a0d1a9227946db8f8699a707fc6694dc1907e3a12662cdc113e20b7400e8a010e6e0254048807500e601dc31d8e27069e09cc13881ff044233148944e1b83fe36ae1c88322998337044f882dd003a280439b8095012201d40398077198236ac4fc8623109a386c50691cd0cba474c4f28bdb04e607fc8948357179d386e00e8a0100ee349470d85f5098a245427b8b3a9c37007450080571c36194c2f58df901a9386e00e8a010e6e015c61c8b81074603526d5c2dd003a280439b807500e601dc2fc8bf511023fd47d986771b8a28346a48daa998301d40398077198217e45fa88811fea3ecc33b8e151b8a283270ace61014e2d0a660c0151b820074500807713f213dc42686ab1982371481e8a0c9bb7194c6e9c3a310e13716419888c998301d403980770cee33026e0c2dd003a280439b807500e601dc70391d10996479c2768a0d0ca237e44fc89d92252212478142dd803a28044ee82dd0e363714506872f13e237048f384ed0c3219448f189f89b8b277416e871b003a280470389f10e5a28246e289e5223227b46e38c39071e374a6e3c01d1402381c4ee80770c32194c32289d913f20dc40dd884d0d56371c27b91649b8f277400e8a011c0e27c44ec803f1a4a131491385f49b8b0b7438d89dd003a280470389f10e5a28241968db7012e025469487c5103223046e24db79a4a1a8435589f91b57398432288711b8e2d0a694c84f115d2bc620f8f9c85bb0b746948a0d1066211c42b91e5003a28048428af09a530b74506883313ba2794425836110b10b7600e8a0105ba19144fc87331a5213648eb4d2993ba0b7400e8a010c8a27e470389f11b6e276431e803f1a522824355884d0a1612846ed8daa9bbb08345c84ddb803a28044fc8db713b244644f68d4306e2007450087330e06077470389f1007e31943894d2993ba00745008e0713e236dc7c289d885bb00745008c39003a280470389f113ba36dc6e98a090b620b7403b807500e60e54894883f071227944ee8db71ba62824427809d13d234a43e3887f140934a600e8a011c0e34a26e9c01d1402374c4f688c116d1374e1a789dd003a280470389f113b200fc0dd8b1513c20e0c4f2801d1402381c4f8863d1a4a047c08e80af01ce39844fc4db7803a280403a807300ee377432991291b6e28243a28dcb162a27b26e5c8c1208d36de329801d1402381c4f885b11c8227b41d08c3891ab075c10243e791aa0f9a6c7c0af065535be30c863123ca473c4fa4d3581f60d22698c21906890b7672089ec8557117423082ab05b9348600981d5139933ce0738b4985ee0cda582c83b1c3525e61ba8e08847316c481142318e3a20d469a401d80ee01d403982392252) (q (ReplayFast.packedGroup 6 0x276417b809514220b743ba870103ba361a04ac07700ea01cc02d912900b228344f6884b071227944278095003a280402b89f11c0e27d4422887b13d2016c04e484b803a280402b89f100b228343a589ed109646e4508484b803a280402b89f110933bfc4fc874b1a19025600e8a0100ae27c402c8a0d1c0e27d44f6839f1dfe27e42e2807700ea01cc02d9129108a2ec445e8113142227643408cb880b301dc03a807300b644a402b89f1003a280441c805913ba1d3c04a89f516d62bfc328861913f247fc4ec4095803a280402b89f100b227743a789ed00ee01d4039805b225218c404a8a1110962824424835713ca37548d6484993da01644ee801d1402015c4f8874f012a28444258a090c6221244f28dd510c12126318807700ea01cc02d8c5322510256318801d1402015c4f8874f00ee01d4039805b225202540488849069e0d5c65e484997b239144f240599092245450882dd0eea27044fa863100b608b400e8a0100b21c0410181d500ee01d4039805b22520db441c8bc719ca27e24e0c05713e2007460b8a00922b212403b807500e6016c894836d13da015c4f8801d1402212c504872b122a30d45b5491580ee01d4039805b22520db44258a090e5627d442fc63110c1212e04b809523a622fc40d484980ae27c400e87351401024e26585f480b7212c42f8a0d13c2277402d837313d9016e42f8a0d109627844ee837713b20d3c692801d140227544fc88490d56016c0fc8cf916ae27d487e8bce80b7024c02b89f1003a280448a84bf00b6217c506805713e21c6c4f089dd13aa27e4424884b06ee276469289c123992f3e02b89f10e36217c506884b13c227744ea89f910920ddc4ec8d251abe270632891dc80b70074500805b0dfd024e42f8a0d109627844ee837713b20d844f2834f0126024407991ea80b72d5c42f8a0d13c227744ea89f91092349400e8a0100b2016c8e990470dfa1efc4e091f096af212c1a7801d1402016402d83230e020ffc8e990470f7d2786425834f00ae27c400e8a01012a02440ff874f04e5275642f8a0d1096015c4f8836106ee27944ec864b1ae9217e425834f003a280402b89f10e963bfc4fc885f13da2d5c5e7485f99a627744258d2513c20d644f2484b803a280402b89f1109627b442f8b570e960e545088eff1a1a27e242fcd25141a009c5068d2500ae27c400e8a0113aa27e4424885f1a4a27044304bcf9a1a284257fc5f917ea015c4f8801d11f228024eac84b13da0074500805713e2275437f8d4915fe2f3a696c42917c5339602b8b5f13e12f3e692886095ff212c4f689d5012e025457f8dd51412206c22c8ce493ab016402d91d3208e27543df4aff803a280402b89f100ea451c38081f904562d7a4e0c01d14021bfc38191d303fe484c504485f89962bfc4fa484b9a5a34945e78a111096217c4fa484b938227946968a0d1096349457f4bcf938227946968a0d109634945e74d0d85ba1dd402b89f1003a280437f8d0d1a93132c4fa4d2d93820074500805713e234b44fc8d61022635226b0c9f9073635264ec801d1402015c4f88e0713ea43cc4f24d2d80ae370a692c05713e200745008d2d141a381c4fa861b0c6627e44ec839b1dfd270602b89f1003a280469286191a5a28341c189c09a5b18fc6b789d89a4b0074500805713e227845068d250996217c50882dd0eea34b242fc01d1402015c4f884cb141a217c696c0270dfd217e00e8a0100ae27c4265885f09b627e442491d3208e28247118a0492db25b43004d2593c228344fa8d11906e2dba4f0c01d1402015c4f88e07070627d477f811313f227640dd89e09a1b007450082dd107a1a043ba8e3e9a07004c0fc89cc93c301d403980770d561b4c34086732046284202bc9e100ad25a61a88da280af3434506896923a6025404b801d14021d1440a87c500ae27b403a807300ee36c44578d0313d12ffe42e84ce93c327845088d0d141a015c4f6807500e601dc426884f218a18f40dd8d1113d222045ff8ff49a2327845088d0d141a213442790c513ca35244ee80571f4a27b2686c9e112d2474c02b8097012a214c686871b118a206a686cd0d13f2015c4f6863b1a2134364f0885300ae25a48e98097012a23146a1881693c3007450089691c02283442389e1003a28044b48e01141a211c02b89ed0c76474c03a807300ee1c6c39789dd228e461489449e180ae27b431d896923a600745008d6110c220e41b989e1188e27724b4cd0d12d2283268cc6a719513436504805713da18ec6868d19142134364238d2c92d300745008e291a1a13144b4805709f201d403980771a4a1ccc3808d71118e21dc43c87df0d8a40ac38984f703aa385448a4d71803a2804686873300ae27b4435886d1b6e371a68cc8331965343650485b113ea18bc03a807300ee34645089085140a21f46864d1980ea01cc03b88791a1b3fd435386730da125a65048969141a1ca48238e31140925a602c805b208e1efc44b904700b638a427c801d140201d403b87df12d2133c24c902a92d3411c502801d140238a437b896880af38a427c801d1402016402d8d71207a133c02b91d3208e1bdc3df8a05117a25a68208d1913f1015e6b8801d1402025c04a80570e8a230440d40579ae201d403980771412015c50287c7210a284445e8d0d10f225a47fa50858ef2) (ReplayFast.packedGroup 6 0x3a5e00e8e969d1700747454bbd803a2ef2738c01d1ce131fe00e8c7e97df00745f7400f803a003a006c01d0019004600e80109643007459047bb803a1eea74cc01d1d311e7e00e879e9ca300747284c89803a32224c8c01d1321261600e898492fb00744be4047803a011a024c01d00912cd600e8b3480d3007403447a7803a1e9a1f2c28f07c9473639d87d709d61c5a8e0c01d00b20034008800f00761c5a6b6c38b1ad946d600e86910d1a01a28c9c1812299462e1c0913581a244d2282c6db0a09461e1c59060a24700740089122a30b16742d08d3aa2df007459087bea2a700740ff91470e0615d48d85143883e2a5a708c823103a38428a0c83f00012fb61ae883317d944ee00e91b4a26b00748a68327000e44c614f912d8312103a892c2a305420caa87ec393064943ee00e873f0a5e14ac32a8046a1c700740089124a1c300747a187ab1d712fd600e83490e2a2fd438950c586ea2182856c77923f542160538104a0e70b141155063802a004c26a80670411411e0098b550706029c6bd48fb8d562caa47ac8f511f540f600e84cb22061bfc3818f650aee0a840345023873e1aa2004c39f11820022809c597093a153a7fac7410e252d7e3a18b5e9f8304041a64fbb83e63eaa794c07f010613dc770c015020d343e0d18d0e9cbf1cc43894e4d8e6a1c4a722c4e90c1d2f663aa8bd89c870d8c524490f94ae2c0452d48ef91de243a71fc0ff00f138c683188189c5f163c8964e2988520bfc19d4e2381e201e2703c09d149538066198a4895ff2bfc3694de78b8a186c2fd4dd5843609ba6e3c0ff02be02b26e1c2290e2536e621488b89b6f186c9174da38b3a01ca6c3c68112a935d61148389068935c65958a489adf1c9c8524d61995a29626afca4b05fe29226acc61b0d461b426a4ca8103d228ca693c0630d3d349654287891501343e05581649a1b0d6c67cc4172255339638f8db899a700740068f28997b163c2b285be997303e43084cb5843a0d12635c0bb06ce348a629c1c9039605fc0228142986b2cac5164c27803a003c008800d12b1300629885330ada13525fac1a916692f96022827297b301141384bcf858a016600e8058978f3ccc4464bc3860e2dd2050c36b01412eee3bb9142973f11345ab4001860e0002506c847141927e639989f893cb0d544f249d58f06275234dc01d02f201a234bc69700ca1a6a5bac22d01392dae38f8cd8960b20ec8ef405f8e3e2c12010c02100bd2d5e426915295ff18846134a118c6a47ca506c83720e5282617c9134940b210c8a04a0186da462a370c08b0dc127e611e90e293eb211c45749f18db647024f6c84d240527a64278b9e93cb214472144dd86ce13724f0c83f1cbd07961b281e493bb210c89d43dd90760f724ecc7ad21f527564218d26912b18b444a49c1908a32e24ccc62317c9265e3118ee0919b2114466498d90a23eea4aac83b1c5d254e36d9186924b1f6487041718c3e05c248ac84d178523ce41e88f290b721346f6484b906e32d2015c8430055212642290ac8f930e148c94309857a404a16ec1d712a50b3e0559130847f14c42c88534832b1e248fd4097803a003c0068011133102466358076810f02ac4c64077803a0034008800f168101d61108a4480e700746004059801e356202bcab921a62b1200ec05713e20074500873500b1016e101870480b3016403b807500e6016c8948091010e0da41b38a0d10922762043c01d1402015c4f88195141a381c4fa807700ea01cc02d9129012221244ec80bb010e025c187419580b201dc03a807300b644a40ca89f515fe13844fc419580ee01d4039805b225220e431881951052216a0cac07700ea01cc02d91291072021c188809780b201dc03a807300b644a41e289e905ba48da043c09100ee01d4039805b2252007450081dd0e02474c504808710520c240ca80971419065602c88491a1e276482c89dc810f024400e8a0100ae27c40ee8703099627d43809047140a474c5048775010e28344238096810f01dc03a807300b644a402c8e4d108a07744cb808712aa212468789d913ba18cc0dd80bb03ca0b6408c811f13fa065411f82cf1c821f247e0409780ee01d4039805b22520074500805713e2077438184cb13ea21146f2409180b201dc03a807300b644a44f2884f06a20244506883916ea01640488a0d00ee01d4039805b225220e44f28351109e015c4f8801d14022dac6f340918122276400e8a0100ae27c432a89e5012e077438082dd1422225c5b44091803a28044f2809703ba1c0c250809100ee01d4039805b2252015c4f88e0713ea211405d884b0c922eec4fc484b821e007450089e5012e0774380805905ba284402d844d112e249204bc2dd142201dc03a807300b644a400e8a0100ae27c470389f5108a01644b483c510f627a2048c01d1402015c4f88e0713ea025c04886190c3614cc27689f885bb0b743ba89c113ea1a0403b807500e6016c8948db500b1212602b89f1003a280404ac38f0225016603b807500e6016c894805713e2007450089ed00b228343a58095109627641aa89e516f6212445e8a10909301645068095003a280402b89f1069e2122425c095069e0074500805713e201640898a0c812b01dc03a807300b644a400e8a0100ae27c402c8a0d1c0e27d4422874b13da212c1c483a113ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d3643e934ca70f0b64549537f90861bc29a6c2c7269a14547d4534da30a395416182c700fe005c00984a10e36134403280670ada4d340b281dd0cde21e43508fa909ee18349bf87390e82082c5aa9385a7064de67b6937915ad4e0e377938195022b4c5368cff15a14dfe43c82c3082a4dfc3ac826706924df29bfc2b9058e105440b88c508764df6459937b908e213c539537995ba1ddc5705377a47e21629bacadf15aa29145dd8adaa6e728ec6eb8a8ea6e321f472a5079813a41e4543536f906620f455b531da63a2b5c4208ab8a69b4d349b6c1ad034a19ba9a6c00f00e64d2e15f81daa30b22049a6934b0a4a145404080830896020400985f126d246129b5d35b01a607d403451859a7646142cd866ea6d305e40b2534b81022204041844b26961bec9b1536795de2aa43118ac28abb1574922536595c62a2452f8847107202729b1c0830102004c43e822703b64614140806302ca19bc2cb859b1a754d2e04088810106112c00b801309a201942b3816526954d8656c8ad315c2290c3bf8d76a6bf2a1454b8a5b21ae28a29aecab50b8a2b029a8c8331d514d369a68881010602049a8844aa6b7084c9acc37d06454d5e53e85c514f54d5600b80130cde059403284cf26a7149428a860ea6a31bec041801710fa1cd411384cf03b6019c140534f8d022ac29a6c881010602042068013002e1354032816508964d2e8c2866ea693215c237c833106a2b5a235c46f08d6205a282c83b0a094d1e7dc8860a68b3f5c43053439066310a9a0c8471b254cfe17788c5102d4cf61cc921ca6770e6419153398d562b1299bc6ab15794cd63558ac0a6672b8456e8ad715721ddc97c533195be2b6c98b8ab6a65f2b5c52f8a47265b211c500532b8d562b0a574cae915a94ca610d8718a64f2b741188ad6a64b2b4c6c98adea6472b845718add19c62b5a990cab115662ad46718ab6a63f2b0c55e8ac119c62afa98ec83b107a2ac298dd31b0c36189c50f531b955a18cc5105319955a2b0455f93178d02359a98aca5f14ba296c52c8a510d0237a2989c70d03b52c8e5918ae2a623211c539885115854c3e9878a5c9647211c5708a9b16462b5a987c8471492296c52b8aeb16014c362b684ce9c53213c714530b90fa2b7457087c7108e220454488b1163636c420a8a751db22a6a984c6911cc14c1e032806708214c1641f809ca60707a41b28246a6031d1c60b4de5908e379297fc425084e2c3297ec1ff07220caa0cbc1b30da6065c08e52fb85da1cf413852f990821baa97bcd4b0bb6171c55d52f5897614bc2b2849ea5e701a41098288a5e307c46ea52ef8ae6084a976c74922a54bae77c8a6aa5d3086c95252e78e221c6439b822aa5cb03fc30b52e38e523452628c1ff167d141e3f78c510a0d4b8632391cea5bf191c96b80d10be215cc5908f4325bb07ec19552db8f123be296cc7370e254b5e0689160a4af13b492b52d592aa29b2969c2c304554b46206852ea59f209c40e8d4ea59b19dc6da52cb904a207472c52c98e6a40f27c1ca2d1f062b82963c00d04523f02962c64320794b0e3fd8700a58303ec1c3834aa57f20741ed89129c8b190c72252bd8be63d9406a52bb8bea049c2f752b98ce217ba95bc2e104d14ad63bc8b14a56708845af52b181ee0d2a957c7791b814ab6279803aa55718e431a8a1ca5531cbc62c52a7979e1c52952c7370e294a8e38c87d70fb2003a950c103087a0d32941c4f5087a10ec941529f89e61c6294ec38517454a6e11083850e7a4a665fa8ed8a52f1cdc94ac1f3167d3d7671586430b263d72949c03f02354a4615c8816a51f2c84454528da05a1bec8f752898e5e4a22759c7771d654a2e2d081ad058e003a944c6411a114a1e0808616a50b10f4039837d0876334c1a45283801e49c2940c617068649f438c527f8fba1f6c669527d8fae1f64669527b9032204414e82eea4f31eec40a52778786244a93ac72f1c1149ce1bf8eb6a4e313cc27a926f801a00ea4d0c011001a003c4d0526d845239c430b526b8a82168c2b6849ea4d317ac1935267830e035a179c27104de0a64179526586fe32d2931cf7510c149867998890939b273406b80630409497e3898229012149765db8a7ca4b70a64178525986fe454a92bc7430e2d49562c884f6a4a719742f8525183f20c9a927c327064a35ec88e8212a49b08048d88704a49717144268830a4930adc17851af8fa246ba477c3871819113e39e90a885130334192422f906e1a04448884b089e2f4a109c3fd07f601a20f6ce6122a206142ba806883a70f6c0e9845b107e0c44144822f042623bc0f65247918239aa922c6450c1d490e3ab864f24830e34438523fa47e286c1ae8a16a47f0dd41b18a629ab319cc6ac523d852a0a0291dc229068948e639f91b8a46f07cc38152359076223a90ec1f10645485655e89471475410e38990430e29484e3ba8cd8a4070df47de51ff81063eac38c87130e6a13da1f5c3ed07d601a21fcc73501210fde1fc83f700d13eb65d98fac9b330c8c6cc8328a3eb10d41a251f394760dcc54751f1883224528f5c3590602083c4f451df869e21628eec83b107e295a8eac34f064e3f528e9cad70e4a291a8a4c6731599007600e9148a33700748cd51b1803a46c28ddc01d237546ce00e91b2800f00740034f43803a3d0a5d9c01d1765) (ReplayFast.packedGroup 6 0x19ac9cd80aca76f032c064840b054a01a269ac46b0e6634d29d8ca7d2282294a98aca5f21ae28b269acaf70d4210549d593b1230a4e0c22382b9058e020c221846b0e36148c4628817262a34d49cc8ae2a62b149428a84bf2792184a69ad383088e0ae416184430df61c6c9f18d35271201241348f7b013a4c5453b8a8706d24eda9f1c71b069e4edc56d8a9914ba4ad456f53b7a7123c3a9d8d383088e0ae416182c7010611ac37d93b727614c6641b883315711f4e350885726321f4c53d53c1818e02b29dbc44323c6148c4628817276e4f029ead17b15c14f068f78348a76f110c20a871b069e0cfc1bf93b70a4a145430953b79eea4f5257bd383088e020c72a918505720afc16182c7088611ac37d84150cde21e49b48af70be2131426693c100f602ac0ac834900d20d3c152840b17160e0430c871b276e4f5643093d4a7bf2a0c3bc8a84a7ab2a645228adf22f628aa9c1c0811caa4db257bc44308d646142238083058e0b0c72a866f26d22bdc00a80ab06924e0c9d8d3cb0e314e0e1a786fb0e36185c308851510d2133c9c887310e6e0ca49c48f7b013a29ec42f8a869ef7211c9984af7888e0b0c163807b09321c62235c88108d5243e35093aa88d721e457b8b23230a3dec23593b10896243c59193b127be112c04186c7094219149bc871b0e824f549c18d4927ba4f8640e8825109e1bac53653df8d424ec49bec41526f94f568e785f1210a032c9568612a7634ec459193d50d42128420a871b27b622ca9eec09d27af47749eb4d499a92292a9edc81d109a2af45628abf1eda3e229eac43b27aa4f3a9d8c43b164610549d893db0e7e26d433793b926d24f0402c870d0e16168c2b685c2a7b712849d28ce327b619bc9dc85250eb2088494e8cd3015601f424c8e0f0e314f6e72a849b136a01f43a193d11dfa4eea671ca8315022a1c6718a84a7a30d3c1be93af27774e2404e53b9a77619ba9d8c43b164610549dc8e2b24e219143ac89b50c2e0e14110866f1a1e1c647de87c51162211c5438ae3276229724f2ca7514be2b144f28a2ca5030df46bd446b9ef62bdc59191852502112c04182c70572148c40b88c127a217ac23553d19646112c16182c70e7a17c438c84990076032c50052819ef62bdc5919185082a10ec94086a127a24f5439c93aaa7b30dac79b53d795ae210c52f53d58c3210ec35e86450c8e003461392852252250c891836f1c4d4f4e4608b70a7a31a8439c93ab279f1af49e6d27119a6184a940c73925011ea63d485f0a5032c8c94093a50e361cec39e9367136a19bc9b485f10cba0e1c6bd9389013a364e5408d93150d4a0621d9280a77318443078cd3020213bc01d5281a4e24a027bdcaf71646461420a844708860b1c161890f1ef64ee29e5c51527854ee604193b90d8d4f26080807aa773231c35084a10e364ee43228bf70e824f2456b8add14be291c570884317754f2645991dd1eda20943758a811b82295a9dcd3b90c0e1c629dcc4a126463db49dc53bba6d217c29dcc6a10e3217c424c803b01964efc4594f7b9646111c15c82c701063dea5eac73b17a93dee2918f7aa6e32a045bc8a92964702049b8490f95ee4614041807f058e0b0c15c8e550cde4da42f893b9121e2c8a5ead3c30e31243e72a866f26d217c4292890f1cc2194c43188691dba12340bd8165002a13dc38c490f8a4a18643ac88c30e32126426884f70c8e3b749858f6d278e4c1c9df848d069e4ebc9dd8bd5121d4f1e1c8832507864f12985d30b15c54f169ce883b10662b52591c52526d2105422193c116454f0e24c84f6a78339843298869069202ac0834b2389421c6c3ac8719093200ec055834918060d3c9e08b2314bd4f069c48f6d277e4ebc45993c11f12370452c53c195262b5452b83db203d4efe42393bd950e4eee6e08a5ca7732bdc03f93690be20ae41638083277210ec235c523102e11ac4318469064a1cf4500d38926f602745408a871466280452553b995ee01fc9b485f105720b1c04193b78a46205c43188c4a76b2b642828ad2a7674c3c57593af16464ec67b68dc0a75f2a045438b0115094e861cb83248a47148c2b685bca73f134c5c6852516c14e4e10382a4a3571d048d54f49801a006257bc8811e912bae5758a7306a22a62575caeb15ed4c666fa8635153d338604e8a8315022a1c6708a849e9321e49cf9393271e10342509319034a19ac9ca85250a523d242d1873f0cd6183c0d2844708961c6c39d870b0e864ebc1a480ab227a4e829d7d3a5263a0df4999809d1eda364453d4f49802200347a484d4a6334e7c20691850cde4ebc39f939f081a19bc0d69185275e1a8420a84a10e36134c00886bd0e724ccc98c88b2a6672b5c56e86db26654c664269318a75f06b43508415275a00440068c23129d4eb635086bd27574e9445953a9917e205a9d3c841106e2b529d2c84727494da60549368a74b213456153a395ce4c445729331a6622b8a9d0c0ab020e4da40a3539f85860b1c9c78718a73b3db4447539b8c121b1a9ccc8471b2a2ae29cbcab91bea2b129cac4d309ae00547a453938a4615b426b539180ca019c207538f8a2a12642695185910246129a6ca9307b6295a8c2d18526e2003c15f8073269a1bec0ed5389a7124e36419883f14b94e2e30384f6a7132b8c41c8a5ea6e306b40d293710cdd)) (q (ReplayFast.packedGroup 6 0x2046c98bd4a67f4ee403f933f1b27383c7c78d92a87b074ca27943d00ca159c2b9866f1a1e47a2a27c73b289d514e54484191535514654184191529513e0e989b509a20194033856d0ae619bc687834d0e1608a499f544d83a64d4c4da84d109a601942b993910cde343c30885eb2892191c39e8a0128970eac1925449a6a626d426880650ae619bc68786170e1a0d32a23c1e914bd51163478c84a887020472a485f95b6217c5595441a80e22444aa8e8683a722040e95435872a0c929c7d245286a184a6b3cab715b62b7c6b38ae2a63f4e944adcae726424e9c98f938f1bea2b6c4ad8adea7d34fa430753f395aa2b6c36d93f2a87f29b41ab8a56a87b1d243aa84d0a8772b6ca1ccadf286f341c56154358d7a334a85dd0bb157950ce0d48cd2a86329bc3bc8a70a85f215c99841d390fa074aa16d42b16ea4efc6fa93b0968f179c5a35425a7123b6a9fccd0514f937fe5438dbf14b9074e0e986651bfd4fa60d686bd00e64fa400853df9ac24f7c4465079957217145624dff9bfe074c83c8017093212fc26294250e664fe2a15ca7b000229429fcc8790df615cc34f93f8a8370ae41344d619b7e358452d53f98e361cdca0b861703524fe48c8934b00e61c62a0bd3eb277e4e945ba941727620004528941b149d4fe69fc93e70c2d1a7e9fe869ea8530ca4191838101ad509e06b83930645508e05d85dca82f29ec53c94170c3a29f2a0dc61d16794ff60c38189065141e66ff81d328361ccc83c534b81024ff283cc68f0bda1bec38d87372696110c9bd8463271241e29a5c7370d1e179c2f684cb0df615cc38d934b28464fe29a5c60f0c2213d438681a9020200dc9a58cd2a84746d43478327231619a4194833d067e3dd405682950c22076c9d29423129d50963988dfea84746d4347832706520cf419f829510ae076c3348833015a2562a10ccad1505507e53e80e71431507610992fca83737fc0e987351915506641c883714a1505e59e8a7aa443291456f9221153150561c083269bff21f46ff541395125046692888ca8174e944a7894128162562a07c1a9281b06940568078a81700647ad8476a8130f441e58a4ca80f2a045db8a92a7a34f44292860ea7a315cc26b85e70c1d37fe0e986651bfd4a4616392909bff4f4439f8dfea803084c19253e3918e2fda6ffd3d127c6074c2b990751bfe179c34791b50bda134400b873928020a143a09407232246aaa03cb71250211cc2349392a803111c22188c7010221bc3ef833d0e314f469f181d30ae641d46ff85e70c1e1a3c8da85ed09424fdc9d29401097a501c6718743013a502410993d1089646440d481a508c602b438c81f500714f469e88324a813111c2218081035206943ef8d3b015a2d02a03c73b280150169d293fea803074c2b990751bfe179c30793a50e36128434793e3236a17b44da84d1002e500429185c30102111c225873d28074a049ff5401882a4eac9d2940128061aac98f5403a74a105470785a300ee1cf438c843d0455500620a871b088e110c462808128021d643ef82210e315006707881705320a6c174832927ff4fdc04e8a8315022a245438d490efe1b6c6f853e383a615cc83a93e2a7fb020c22553fb8c4a2b129fbc46f15aa20ec57153f395aa2b8c5828ade9bff21e46ff53ad917a3f7a9d4c2eb27514e3e5588b3d15a937fe0e9857309ae32149c784151bfe06b49f180110e7e4eb29f4c2c70e3137fe25081d30ae64e3c26b85250e7e183c3388dff15ae2ae45628ae30b8a187c73b4dffa63a1cec6ff53e3858e0b0c38c518595722b146fa8ae29bff4de444641d390fa074a6d0d13b06512bde41c883514ad11ae53683631449074e440846a83a307440e9446b90f211ac399846b1bfe2bdc8c2841527e64f8c9bd8bdf1b414e0e5438adb27d22b8a6d0c46b0df62bdc6ff84cd230a13149c193f327c6112c03d8da1010639549bd871b2772186439b939aa7c7133426593830df6001c9fb871b0e6e4f8c9fc53f78df61334003843b099613149c1871b0e6e4fd403e93f727f34e949c48b7526ce215a9fbd271250d4fce398846a9b43084c6d0400786fa001c1914dff88d61ccc6ff4f3591221a045598f3515694fae9f58ab9108a297a9f5c83f107a29429bec6170c1e19341674edba6f641e26ffd18508d62bdc76d8dff0d424df26ffd37b2706112c0418e5505860b1c37d866f26d2118c38d87310e6e4fac38c939b255a18646ff4edb88d61ccc76d53c98b86168a76dcaf7270611ac37d91850e364f249f193f327124e9438d87371db62dd29fac7df00ed2dd65438b7514894fce9d2928506fa0c8c2d0859308ca11a457388172662489459e8ab8a7c710ec38d86bd279e003461391230c324d0a9e4caf7270611ac37d93e327924fae9d293890e361cc439a873727364fbc9f593b127e318a430f8a9ca7374e249cd93ef9512000452f53c988d62bdc8c2843b27914fb62b3849b099d4fae5438adb27d32b7c9578a5ca7cf03ec08080370cbe126430753e59a1e19ba9e4c73527914f8e9ad837d0ace0c9c9b4866ea7934e0c93886170c1e03ec32f53bf95122b8c523884716e94e6e9cd8857150e450452e539b908e4efc56d877915bd482610983289a6b186c340920895ef21e457b9383088e020c8c282b9057e11ac37d8d35098a133403d93b70be2) (q (ReplayFast.packedGroup 6 0x132c754c71b26ce3aa4a2b943a9d534d9c754943aa63f001c98f92a10d7e040c3868616a63f4e24040807f0fbe1c6c9d293cb16ea4c7c07e8d92a73704940e9887d2626132c0408e55099a01fc3ef86fb0e360bd4a27937b28aa1afc3378c8d02be068c03480790c2e184438686190bd62e349cd5467883e29daa2ad36728aa4cac62188332671515e4198861148e0d8453a5455a6f63e2aa27c081289e13dc38686c2a89f01fc69d931f050a057c07e93b701594e1e0d1866ea627020472a86fb0e6a133c03f806705021c6c9c386bf0cde057c0d180792626185a9c3d36f15ce4e1aa26c66f191a057c0cd806900f2122414881daa887351c54253f999de36c49fc540b9fae02745258a6114ee3e2c1ed841f203d4fce58d8a72a78f0dfc19153c5957e4ed65958a26a767287c51c905915194ebe1ed8a76a70f4cc47bd8856a6534ca453d495d830a25729b7d36f26322b8a9c1c68115594ca61e88a50824b21e4092505fa0be299a992d387147d4c8e17f8a729f5301dc7d48b40a61f210c189530b814e00da8f4c8351561417e20b8a8c99c70eac6bd412590fa0492670c35706de285a5edcf8714e12f560f781da96672a146df8a5a9403057c03c495b8f123702133d3492705049650081d3024a099c2b9874309a1217e0fd83228a4b2b547c48ada8a2b1c6c9a442678e86145425084d104ce1a84292861910be3adca2a838b0cb9217e38d937b28ad1496350932326f24fdc2f8852526ce4e9467191fb1f1a3b6475b8bdb15311496350806511861c6c35f86bd27ea14949bd8fa7287a0d3c42f91cf260e256c170848492b72bac987485f869e3ec491f82e10915149693991e9258e417a133c4d100ca1c6c4da88c30a2a4fdc5ea866f26f6343c29286190bd6099c42b944c84cf0194687937b00ce185c386870909ea4c2c42f930704ce256c009815f001a0a0c16482e12765256e0b292ad00fe0a040ed4267a6f61c6c0ee826304ce4f14992848528123a1c54382311501217e9e39391064a099c19445258cde17c49dc86110152020403f93cb00f21f7c99445158e86134a092ca0103a6256c42f87590a2a14949fb84a10e3633849a986130d7e1af43328cd30be2029ca348fa91f56082c031829f01aa2ca4092812126f62ccca33539f8b3639524adc85f0eb21454292871b12b619942f891cf01964e7c98f870b0b420d341a287df006e0c7c7d5539fa16e47524adc85f0eb2145429293f709421c6c9a993a5273e17b48da93f312b61c2c5c691df1af52e360fa81db052a0ca24add3f3274a256c5c68efc92b74fcc9d2940b263e07d44ad539f8e3617c48e780d30196475498f870b069a343c08394430cdd4c7e69d8b40a3ab3d4c9fb944e92b74754a1e485f89aa019c250895b10be082c670870b0eb21454292871b26a6184c35f86bd0d424fd47d580371f8203d49bd8fa71f7250f242fc95b0e161f1426a8c850eb21454292931f0b421f7c03f82c10d8e184c42f8013014e51ca42fc4a10d424c8c9fb871b273e076c0ee885f26f622ba42fc223069e217c9da8f0f27472b545dd8a44a63f0194206875927ee1c6c33793531a1e2b9c998834d1d51256e4ad84d500ce1d6428a87192136019429293f709421c6c98f801319c2184c080937b16ea50f4a3491d499c34fdc9d28ce0a63f4fdc5a080d9044e4dec5ba809d23aa4eba4adc7590a2a1494250871b2746256c0099469263d256e28a871909aa01942068c850a521494250871b1682035c113937b28e2256c0d581a1028a2e34998495ba6f6128438d935312b551c69bd93690cde1a847c68ce2a7471d6428a871909aa01942068c8509421c6ca398013044e51c49d186bf26a551ce033937927ee128410283290786223c99154718e322d040b282271f52003c0ea866f26f61af41938ae726622f6c9994a0190fa2802a37cad510862972a36ca77083e2982a35c489090a0e4c48b54698c26029c5b04cef99de2a3aa33c09d12ee2a1a732d3690651357e7328d5ea8cb2afca288bd2993f2b5456d8c9f15c5088e1a38345006e088c66954638852299a500c8791401518651086291439517e7c38a72a87b4fdc42c4b8da7ee477a500ca0103a61cec5c653ab945618cc55b4b8d8e7a1c6c25084d30cca1a849fb8b8d26f6516c9ff91cf0c8e4eaca1e9448a8bb18ec53c545ba6f63dd4a2bd45728b32a1c6f98a72a8af4dec9a45449951210a453a543da87a10a4a244b8d89a62e342f59455274a19749ff8381282a0d140ea8d7aa8ab1af435f8609258e0d347538038971b19942f89455274a4ffc8e780cb1ef23a9c5c654558d7a1afc9638b61044e3a9c30692a2995f051c77e8caf0285280650085730e761342a02d3ff280607d49044a019402074c39d9405136a134433780651a1e4fdc250871b28aa515c56a8adb19422b8aa2bc61918855126a248a80a87b50f45365455a7ee1c6c3089367289f3aa4a26ca87158629cc3558429275551266508a82a87b29bc7db8f88a80b50f438d944917aa14943aa84c70be250145cb936b019600daa1ec73b09a54cfe54084191525364e8ef834697ab26d4268866f00ca15b4687834d1d4e1c3438582290072168c0af800c94031ceca1e944d09a2134c03280670ada15cc9c8873d136a19bc9b393a50e36280499f85eb065208140ea801302ca) (ReplayFast.packedGroup 6 0x4ffc4128847193d243e1bf83248a4b259473242f590f22204a2b81d309421c6c43e890f05ea26a425e87430a4a4c824d4c4a10d42126438d87590cda1af435f8011043e1c643e288af0fa74de49fb8825108e1bac56a466da7ee527217ac87d0d421c6c37d84bf098a130c9b787371ef626a43e986bd0d7e004417a936f0cda52423e9cf7b26de1f4c99849a99ef61a8424c89a90d7e4dbc6c9935b277e2dd48ff809d24a64e1c6f44d93918650946c9920900c652644ae49a9a74a4e6c9ad87a8921f1ceca2b888110fa1cc40e9871b1352231448784990d7a1afc29194850021243e25093f7121e365699f9453194251424d4c71b10fa1a8424c93750e7a26a435e86bf00221f6438c822926f63e9ca1e93491b2a3ed4a01c36114cd26a69fb93a526ce26a442b8fa693534e9400b9403015e4d245718ab713522b0aa2dc63b15394dd643e86a10932005438d84c10e7a4dd435e86bf00221f6438c822928b64dec32391cf27fd4dd635093a527fe084c22b945b1ef22e5a292d3f70a4a211c9ba45258a4a18c4a4d549da74a4d9ca4dc8570a49526660c92490e31525e3bb94958f8e2daaa49ca5103d228e2292cadb15aa2b7c3bb8524a92322cca408d4728e1523e539841f153152365498c3314d9522e0f4850495eb2bd4a44c35d06c228d2a43c629151d52163ec8817056e1c62a41c5930b42205aa40ca9528ff30cc537547d95822ad4538915d145151ee537841f152951e62ce94778b421c62a3ac2f714e241b451853838e664e0aa23d447148d51ce3e38ae0a8e3450c5385461824a2ad2a2bc881000d51561f48456a89f2a4c3bf8a9482730ca409c8322a8171a0455953e195ce4cc49d7d3a526914e16423863108ed4046533883d14e9001e43c9011000e074c250871b275e1cfc39c8741136a134403280670ae64e149f0864527ae128438d887d27b650b29f0c5f110fa4de49b0944f28aa0e84062940b16821a849f0540ba6f24f5c756809d0f52502c54454559e5619bc35087a9109e28c453a8a6d149229849ec8a16a89f0e241a38345044e4c2a9b0c5f110fa4f5c463942d109e513c9b08a3114da29248368a6ea89f403406a8f2b27b619bc35f86bd258d50b604e91ff24a64fd65408a3320da292a9c2c73f136a1344032857300ce1ce43a084a10e364fd42f58869064e077484d913710fa4e129fac5f1019621f4a168b410d7e1af45b086a127ea089489b887d289b4de49f0d3e10f5150b62f8887d26f2032c8e793db17760e549e58bb9285a510e5448ae114ea33fc56e542da85a20eca1dcad3157a341c568542d8f52502e35093b9227a01fc1788f06a7974c7c0834bbba6f2231c5fb8bbb15ae2b845238a9b1bd62b725ddcbbb10762af4355937097771ea499a86ab157a28ec5dd8abe9efb020c7be4b4785fe2d1a9b0d36114b54ede2149156a75f404400393838e7e134a9b1d09b27220c8a808c733000d3e3631e90a4971b30cc53a4b4786be455a466c3d111992d069f2861092ef1e2441d91fa8b87404454f862f15590a6e9c18ac4824b1a04570400790f2001c5a385730ce2049437d87310e6a322c2f691b505362b8c2e192091bfd170e5548adf0b622b8c33889771bfe0ca4193829510fa4d8c2e14977a6ce0184561429b824a001c39a8c8b0bda1cdc5a385730df6074c423829b24124e247c6429b908e1cdc38d829b271225da14dd1b50e6a1cc4338871b275e0ca414d82950cca1844307870d0e1213d41648b8d168203fc03b53afa6ce310c4198ac515c238f455553638cca1844080834103b6253a9aacbd315853e3604e8f8ca3bf1aac5bc485990b20dcc8ef4df5951a37d45475347912250245258db514ed4c4ea0493af1495498e07b8cd29d0f22444468e870ef22a145db8a96a3bf28ec6fa8a38800f21e400351019b622a62003c1250e62001a7c6ca791466292c31d8fd29db75184880862d153d3aa653c84191515001e989887d024a1c6c00387351d523b6c7c690ad8e6e50927c6d1df099a1bec856871b24c62a1c7c68adaa4c74b847ba9346a3bf1cdc38d85c3284a4b8491f92629db73aa439a86fb099e477c39b84cf00ca4dbc9bd871b1db6364e6c993ed0cde4da46878611064e0e4c32f51df8df61c6c9c8873726de4dec2e191df28164efa8efd1df06453aa639b8ea8a15b084c6d54ea98e6a3aa27c6cadf19fe29ca6c9c6a10f533e34a218a828b874dec5438adb15be47e454c42f5950e2b6c5718adf215a2a62003d31310fa049400386fb03a60bd4080803726c639549fa8fab1f52183430593b926a90bd6a168c7f0699001e092873710fa4e9409281d30df64c4c9e5942f099a0bd4003938916ea1c6c2e18d9326c64c2c3d45253950a000452d51ff9506000452c4d93a74a1c6c9fa866d8452477c1a245c38e36364a17ac12503a61bec43e9313279650bc26685c305ea19b49b1807d261603cc929466d9caa1b1c9fa866f045247fc335c0ab006d0bd6753942d05ea4fd4142807d069a4edc386870b015a19b433585a2a85f4dbc9d2871b26ce50baa16c22906994f2e39a8124a7374dbc9d2942ca62704943989312a70f2a243408a7aa627049439b9312a63f06ac9c3531390fa020472a81d3024a4c4c26686fb27364c7c9e586bf0cde32340af81a300d201e430b870d1186513414a81daa797)))) (q (q (ReplayFast.packedGroup 6 0x15dc2b7881a9de73bcc09e54ff94fa2a3c86b8a20a9fb2a346a98a1aa9f7295c3bb8a58a9f32a4c5408a5721ca28926f5c7771bd553de8a08a56a9eb2a245168a9b14be53cea2990d6a94300ec03e94a0a9e3171474f4f49801e3d22a77cd51151553b643e8b3ca9d74c2c6bd54b5801a52d25edd33517b553a63389346a9cf3e945104caf81a20e6c3298cae919b0be44664d8f89622d2c6c785e0a9cb515c19154e383aa00e2111d2850445538698e94aea9bf00540825463a8c629eaa6ec299053e1222a6dc61f156953661a98a5ca9af1edc0fb8704a9ab2a3452691d11435534e2cd8550a9a306ec51354cf83fe0abaa66c84b151d532e14f94c982f601a2a63c71b1e1d2b964238ae4a98b07ec9e354c3952e0f1452d54c18b3e166c24f807ca97f0a5c140532187224c825f6ca9317da29b2a5ec19f03520512a03d407297722344488d250f120f2c54b540187225002a5cc2e7090514564238514a72f211c9cb5225908e1c6c91254b79572187c56254b5801e00444a054b38bea35ec19381f5236952c6a058adca95f51049c3934f28161dfc8fd8d87151952b61ce848aa95750244474d2780c6349aa54cac50536497692e8a8ea94f2b1453e912b151d529607a8036a94718fc50a54a18b7e14b2892d1252369527e31f8a2ca5df4b5ca4c92ef08ad4ade1098482842f085c95b549d82fe0604192549b917e22a424681c51321526632891cea15706b485554858b8a299aa2dc7b3080222a2a2bc1dd1695513600980d6a85f105420c8429153250bc539543d8d562a7aa17c985070a3182837d06f149550a69b390611ee9509e3178aa8927b0f4c49e54258d0a1e4c44654178f8a36c2a02c3f110bd0f4e3ca83d3111d4ffe54586351519363e0ee8d8ea7cf110421f8bbaa7c338b452553db8c7e275a9e8c08b011a117a871c00d21c507860f0824a927b2fac81345b3927a16ca9dfcfef276318c44f953af86fa13a427292851ec6088a9cdc6ad0d5e2c34592868707be2242908c3e32421235614988d4a347161c8d144b5926212d29cad2ab143e190454e538fa50a0d1a926c06724994dd61b9837514254d8606585f4a6a729ec6d88a8ca6672a1458d8a708d171a2c34488dca64307fc7458704a36303cc01b51858df21e8c8d85123819a0caa856ca4f06ae2992732ca5106ae299a693c0d31a4d398e1b683771429364e3408a9c902f16dc40b4d67888210fc0074d27a36a17d264fc39325e52eee00691229353003c008800d134218a44a5485990ae21844198a4706ee28b234fc5ef0bea034432e42df91d2246c16f42f580ce349a133c63128b5074e14f8412800f1c6c25082670ae60bd400387330e7e1ce43a08e6320ea13442f385ed0d1e491400b887d1102074c732866d872a35ea0e9c88110fa074c8568ac528a62f4a0e9d3db1775001e43c82f504ce15cc33881d309421c6c43e8881000e005424c869f27a24e9442c85ed236a12f433693670e7a364c9ff8c9f0426501422b810890b34e949fb871b09ae1cec9bc888d23091a7e00a85730ce21c6c37d87310e6a1cdc262869f274a505c6b393fd10b2084ca1392088d3f1cc426284990ce2183c34f88471acd1a7e30c84c50e6e1bec2b9871b0d3e4dbc4d4524f95320f6c52e4df58d562ab242cd36f10b237d28f4c5b1153946ae52c8db515293ed631d8aa49ef71dfc5494e638e661cfc26b4de9956a296c42292529b2b2b8441d8ad29aeb398c528884114ad1f4e24488650905148e9d391e9156d0bd6332826783a6515c00b849b0932099c43e887905ea19bc44087390a461ccc39f84a1272a020403f931f167a1f7c5ca87410e3642b45dc91aa8a471ce424d80171102005424c84a1098a1d04291416582ca4da44b28063016d148e922866f0e36148c040807f02aa4c7c3ef91ab068e2ee4434838926c1148e337871b26d225949dc88691ef50bd644082f50d42515c43e82670932074c2918d950e66128498e871b1aea513411487190f8a1f4a6bacd7528992cf69bc8b3d15c1365629186a109321284262871b289a08a491d8719226e0e243e293d70fa7365445a45239f4e148c6f487410e361ccc00b80150fa61cfc98e84a126664de426b90ad00ca019c1028f05285137a635e86bf0021148e24c849b002e005425084c51f6a148c3a088c71f4e1c6c8d5900d1ef24f6c5dc8de88a471d047da8fa70e3646ac1c48523068e218c9e591cf1cc947565448ac5227b213404e50ada7ae4de485693b123fe341c92950ad904a1bac7fb4fb58d7e19149c74fa78b421f7a7bdc3251ccb4f6c6f4d3d72859337e3408a66967b2b74555949515ad1f4e24c80172355149675694908a472dc41c4900d0c8a3de41a342f58e72099ea2b81d30e360bd443e88790a46099c25f84bd26a64f82133c49b10f219bc43e8881002a1264250871b0a4a1d643e98b3d0c2e183c98f8619272a191c082927304cd2cf638d866c8a4b126c43c801710fa2204337801509321c6c37d84c5285e185c9f3931f0a4a42b24d4d42b167a2dd2291d45705ea074c39d849b10f2005c43e88810cde005489e84990e361cc439e804b1352020498f8523172a4e949b393ff1b262e5c8ea8393249e337c0a24d93a7ee4ebc5438ae315b62b5454c877f23f5327e5cb821308ae47524d4d3f70942059403182050a4a) (ReplayFast.packedGroup 6 0x2b049ae85faa69b22443c4934cac7b0aec15b871285830af41608712ac772b4c5148a4300362a9ab0bd617156958e6558961b2ad958de55387c7154958d63878814ac672ae430d8ac4ac634ce42fd562f87422e72b16d60b00e62cd4389562b858e1f7a4f8c7c713e1563eac78aacac533ab499c85fb1589589e01c803b0e295856b0a8ad8ac4b13ac87d4b1189e22c42b11c39f043e0b841355621917a2ec2b0fcadd29622232b0eca9f154e341c55255ed8022003caf6561b94ae0bdc53656198e2a1c4416287dea54f1d0410f87149f534a9c7d456178f8e2acab0acaa519ca2b42b09ca5313822882b08cd0714dd583e438851d04e158365588abd266e4092b05c715179e1c422cbc59b0b2e1c42b04c7130b3e1c5265ac38d1969581e2a38578ac0b132429555fd951e57f45314f7b9f6e51ec20f8f7aac070a84104560181ce286aaffc01720d557f68ae8a1aabf705fc24655f9abee1bfc2b58068a90b5214534516d85ee45b2afbc70305421bfaafac3a31e3957ce7ab8b32ab4f0b9421d95a6964f261c4e38a03164d57c64c189c313fe2c9aaf7c5770f7d57b601d80370c2d57ae52f8a7505ee297c53a8a2d2bd30d548e855ab81f60e3cad59060abcf52bca7a55e585c6087413855e38ea6571a8d5c6812355578640d881105760bbaaefc2f70141577655c8a2d14be2b5c523801b1555576e3bf8a58abb3040c66955d7a63a224444794b10efe4d3aaeac2e304e1574e17b841f06a22e628d5d1ab1b0e2a4c4468db523561dfc52b55d191764712ae7d5cf153a18cc50e55cf8c5e18f450f55cd8a6614c42b685beab970e6c5e05467866a4114a3355c98eae571e1d18bc09d533aa453c55b9ab722a52ae2ca8d19ae2942ae0d5c116a9570e53c88a7146557060398bb8ab7f016417955bd871a3baaaddc18701b53b4e1c68ed2ab73534462e86d6808718cc02155b795b22a94aad8a26ab6b351c56853cf8d7a1afc00793ce996b10fc65a55b386a20d645175549952e55245494cd786a2335aad8ca6d14de1ddc53855af83fa1c1aad6c2bb04e1316e07d8c5a89af15d426b55ab80e60d22ad4c03700720d22ad3c48b090a06040e34ec391823b0aad2c415181d568e53795a19a0e29c2acfcc0d01ba015aacec3a10cb1566e1d08112ab33255456c5597888203f45dc558fab1e2a32acac7ad1d71564e03280630f7d5646031820112f9563e6048a66ab1b1aaca4855338e9a54caac5d13b23760c9410080cd00d121ce1cd8872a0b31c14003870088370f6c82c42d188360b4422f55898b620b5c3fb55879b761bfaac2c2f713d1560e0dc95818d0e1b4a850c78f214155fe0db86d2836b06d436b4dd38caa1d5c6e9557d8caa1d44438557b951e36d456255798e9a451aabbc74f22a54ed69da8a6eaaeb0374869557394c62cac50d4f0b87323c2aab8c75710d555be7c38a68aadb2a4c8438a24aad72064ab4ce83102546361d086552319252e0068011001e252aab3c3a31da5559632c886eaac70f1417c9087128e284aa94c8bb0ea654a282fd05f2a8155862b885beaabf2214a57555d85ce07f45f2528d899201a260ac5bb1829010e4228042927b20ec49e48df8fa2237a1eacf2507a9126e24d928caab718f469c53cf8d7e4f3a870c74721c14fa627993e8aab3211c5cd52df872e4b7a0f6c01d03d92eb61f98bac80870d9c021416f9fde05ba946c49925192cc64118b30a94300d4a5046b9909a1ae2111c37d04450b7e04682de90b3211c42c5377908e4dda9b9c84726e5313e4238c4eaaaf211c0005555906a4682596c85116593d5e8ee8f56a10f211484343d390760f4a908c83f24214d264239348a52f005c94b4f5d89d23d72635c63318d5554e41e91e088ef211c23b4a11908e28425cfc3af173d31fe1148c7e996f211c65b53a98f664ea2702c8471c0907b615181ecaaa320dc6f2509d908e42728b7c57722dd4116427904491b3211c46c4dd7908e375a781c8471e0539c61148e709fa7211c7e94d6b908e35aa5a8c84716a12c064238b00aa631134a98545b917e516a8d1c55723452bae1838aeaaa9f0df46364edb90a63b6a9c5c59d271546fe2f691be803b0a8c00e4be5873a2f920b8c0bd0d0605c2230c08b011a1182754cea91516293c86b8a1ca3b31aac8ec4969878a25a2a7fc41929fd3b5e4528ed71e8555362b587bcaa97341c5595549952a2dac545535f88324d7aaa3cad314b628a40508a42aa8b2ad45608a2914e24cd48ae4b6b8eee2daaaa1c81b19ee16f2a7fd4ff14a555065468a5121ae287aa9fca4921ae285aa9ec47b04e53cbe0ff8f2eaa7707fc9e34ec7a6363b1aa9cc1f9236554de2b986feaa6b2704525553383fe0e648d9516d86aa45b2a98d51f06b62852a97c0c3064954b60ff8cc0aa5707e459f5529874621b2a93c39b022554961d18112aa47417c5338a8d143e0d6c546912b143d54861c1886c80370dac00d518983ba46228acc41722b1547e1a883551435456617f9158aa3b2ac45288f371471546e26e8a18aa331a044e05517a67222baa8acd051579544e5568d1f1519532e0bc8325064e4e44a655511853e01a2a87c87d288105e6054817901ad2cc64178b30aa1b0be426e4b3196620c92a82d50514f5542e5458d811435542643e8a82aa0f2e7c53155059572540e5db8a8caa03)) (q (ReplayFast.packedGroup 6 0x5ddebbb80450e8613ac29985b500d25de60fd82e717c9085e0f88217001d5dde1ce80cd297307147ac526181e25dec2ef40f18b8e171455d40ab81560e7402287432f0203c466984eb2eee14cc06185951816301408640f18e860e7402292f1015603c40d481c300f23d6427380cd0a6614c42b68213297201a2055c39d008a1d0c97880ab01025de4bbf8212815701141ce87432f02049c095864b0ca2195466984eb0156084cbc1926106555e0e10987432f02334c275941d1936043400a8c6d09aa123429785b9118502ae3a1804501561032bc0c21f05c209c2bbfc0f125ea01e2bbcc1270e860e7402292f102560cacbbc8cd301e206a403c848309ce49861268714881b13ac2da852e8157049ca0e8743073a0114978812b0ca2195425d85750ae600dcbb880f3015631b4192840d0e8618641e183e924c209c410f844b0916230c93e8fbea4c30bb4170926119a65904337541da83a13246fc5261a4c22b5c5708ae30e3a4d22930c52324c15df61ce8c6caef73ccc3398aceaef3020c03f82e104e201cc2415777873a01147ac85330a6207142b6821325ba01a2bbacae3235a2ae2bb9c1a908955dc607881c31ded4bd627392f4aedf3adc1108bf4aedb1cd437f576b90f2231abb4c4cb1ec95d9eb1e8814aecb0e547de519381a60e6c3299193028d5d86bb186ff01060aecbb08810aec71bfc67b881b2ec31484833575f854201a2baec3db1af15d6e226883f060e4d1abacca7f1b822952babca611b822922baac72b1aa95d4e99b8d46aea3083438b574f8d7a181cb0c574d8722454aba5c6a126f621e456e8d4715c15d2631d8aa6ae8f351c52c57458e6e582aba1ca8f0c3e2a32b7dd6fb156d5d065318a1b05fe5c82655cab90e361ccc39f931d26f25b1c56b8cab15555cfe1ad8a2aae7b08043804f4980223d225c5ccd300b22e2ab9dc84b15815ce639b9146ae6f28d41bb8a1aa3331e3c8cc5735869e389ab99d5eb15715c6eb8d8ab4a95b070ca5657319382286ab97c5c51ffd546ea8d8a4aaa3b547453d572d957229ec5338ab51c4228e2b95c0112cd95ca63a08d44adf35be45465727844e33ac4328344ae4b127427b5723911a2ae2b90d157151d5c7e3d78814ae3b2ae455a847715615c6e514909d14b55c663988710ab8b571453357178c7e18c450f4bcd81f22f32af6c26718853c965428a8108ee2a22345c00d2bd90f56792868b07a95c560ec822aae274364524571194d20d5c529570f94e20d5c52d570d95562dac56b570b976e298276bc1ff1dae4f1ab84c29304fd5c1e0ff839706455c1611092d8ae07392c4dd57018e521cac51b56ff83762872b6bc21b2c1143367b98adf2dae2b4a7b9cf73219a2912b7ed6a515be5a9e5698723154d5a96b5396a515515bee55484b115a94d0655b934115615be66c88a9aadef136467256f58c6229eab53c71d2d4d5bce1ae8a92ade325f40fe806895e70d7457952d1997a4b421e3c3c716495bbe1ae9550addb1cccb054b8ba2522e2c87156eb805e3922b74c48509160fac10982a303021042a91ca7b2a462ae27e3cfc715252c2e36d8b0aadcf29b4524894714615a3e3a1968eadcb2a9c27d963eadc747a455a56e186d2389ab6fc29910295b762dc8814a23f194488f56db87160114af256d993be3fcc4ed56d78e4a290ab6aca470f12290ab69cad3144a28fc99289bd152548de5758aed14b9390e3a7923699c333847218a14ada32dbc41a9671ace22a4ab67c7352bed2ce61ce8b38ad9b07e438256cb88ee0062b64c3571601224e1e188929de320844198ac5145a3bc453a455f836618122acc55f0ab21b42b63cadd0db62b5ab62c4e7093d5b0e52d871d14ad5b06023852ead7f186471356bd8c76389ab5dc7750ee55ae68338814ad6f0ba40fd8272ad6b012c09e56b383ee1c02b58c2e904e60a8440a56af872e454ab56d2710e215aae2cb8e550dfe564cafc56a9a47e2dbab53c72915455a9638f8ad4ad472b8438e8ad6ad430b9c241824f05491bde37b8006a64f4c9c570569f95c2369c555569d8e1a127a70cc1c31c315a6e56d8ad50efe2b8ab4cc7230e4a28dab4bc21f25b15a569968a42a62b4c5454d569389ce14aab48c00710f21ee2b47c21f0e2d06e60dc845cad1b4f0c38a568b893a1c42b3ac4f70e214e4e5709675152d0a161429392ad1308841795687878a116ab42cf37146940ee81d8078ad070d9450956818ce24f7ab3fc1c902fe59f60c185f0ab7f20eca5d55adab7e2f3cad6567b818a17ca892c653239e03441cd91250ca60e6c57d800710e159e641d8abca62b2a2453a8417262959de3278bdcaceb28a45388d0d15094c565449315153559ce3299174ace328945368a8122b22af2ab8c64f2ae12d9e3a58b66acdf1de466c50d18f72001a3eec7dd21a159b627b960aacd72cfc835820300ce133ab34c221071a599e5fa8eb6accb29e4542872d1465598e2cb849d2c1527364e68d7aacc312c47c4565fabfa2a32b2eca8517c629c2b2dd5b71529596654d8aab2ab628b2b2bca8d153a556c50f5639ac72295ab2ac39b1739594e55f94b11a7d59461cc960eac9f52740e4564d948e3e0c555564b89e21c42b24c8c116f5017e02f8a6cab3b56744365647992a003ab22cead115d58a6b199628ac872a6c20f8a74ac8316742d08710ac7f) (q (ReplayFast.packedGroup 6 0x6bc0ae94caaf13105422188812f125e3642788b0af130a3445a52e581fe1c3c115978f25c94e7e3ea87390dfe4e7c3ec87d7228e564424c84bf0986004438a804b00d208ac6178383293a5e34bc48c8902065e3e0d68bb8af1b03dcbc641bf81ee06fcbc6c0cd02795e2e2f5940eaf13378c25f8658af0f03f40af8bb9015a4db4063857300d125463e28950aef713f43fd9146a8cf428c62b81f9063e589c11d960b001a13b43ec963d2d7108ee07f823b0c213f3e38988152c7a08aa74ac753170138560c0819b0391380670a86a116860374a33428d8d4e29aa0f5c64503d617c42f9857309a2005424c8fcf020a06ac30741eb8c8a07ac35092451686029c95e80d50932019426841eb83be1914438834f073e4f5c0578e151c0207ac54d8a1b14c60bdc18a8313051a5ddc3228871073e2a2c31e81df153625bc4d786d303663a54217816eaeef19dcb0dc88115213a5642788b283d7077c3228871069e0e7c82080af27ae380446387e1009208b40f583db145a29d40dd82f7083e0c5422f81dd059609b448dc20d13d107ae2308313061e0bdcb0d81eb134e299450b81bb0c7a328c15584230842246c74a88e89c0338045264e15af06228e4278f8a83bf5dec44c88a30e82571cbbd864510e20e340ef8b81117a5ddc8a88e612ef21264268806501aa3854350887b10ee5e1aa33d467109e5e0abc3d4912902213c5388a6314c21f1c65457798c26183c0d5977891471d04bbd86452f0e133426288a31cc25e240fe81f300d203245b05789912e1c02451cb2111463c02bc3c7412ef6454459088a32b5d519e6af9466af0b3ac4a3688b0a8cf519cbc1ca49142e5df653190e514c1335ea388a9714b6335c538485f90be01a2bbdc74120815de684281050be2005434984d0aeef1d4c45d9040acf7039c42886271bd9077e85b8b6d1c56029c07f81df0d8a3f2c2d0825b24ad1e36329967a8f171e2c3c641cb833a072abb8c20100d15b2e45d97612a8622a4436829904c211d417756a1802e58fe0ea9042ac6b1bfc43188a8ac1b1eac9804be791822f9aabfc6792afd54be5588673158d50767998acf0ce62ae2993ca57212e2b1a28fc51f00954a3680388eca4df1d0443651c18e825dba77bc3c3225d3a8e26385f69c931d04b344d8fa6f23be2646c5cd0d46213445984152caa2ee455380dd0c4617fa642c8411b1d2f9633086190caa194c5538ab50962210433992f697b329f48fd8a8e80ef19bc646815900ee0894b13455194fa29845258f0d143112de24e84798b2e1542001c8d7126e171485785fb1c92000c25b4293aaba4a32119c045073a5e0414986190ca2192c11942938a6652f4273926e846702ac5ec8045073a5e0475c8059087206a40e1813d034a06b41498ea30442085c1198479030e139c38892d10f8a19bc7e88415262222da119c0af1abe06940d69311082a036400a8be50e22136411988771dee3214831c8791fa13bde2918ab715aa2b0cb978ada84674c442918ef7156e2b8c1198ac29def321499c933508ee4cda642d63f2aaa58325f2d3110f8a1c3c968852f190a19bc5f24eb984e209bc173820897b355746008045073a5e0475c91c108722f6275cd55d1802011410b839d2f0258ac75c852f09422f6443b843904ae309c69a89a088f3016423c80389d7330041ce80450e1e2cd4138843905ce2f62600cc0b23ee10f459a4bd985263a8c022894f042e0e74bc0844b038606a40d681a5027a01e40608bd900d12f967e888b697b313249d2976d2bf23a5c2bb866f1fa21ea2149c217008a0e74bc08473193609c402c94bd0872195432582931185253e27384bf0a5d12ee0348bb31d710a4e43b88791fa23ab43d44217808a0e74bc080ab05da4bec5f280590386085c03182a105260a7c0fe96a1091a52f40d48651027a036483184bb0e1e145cb5844bb8a5e20047d04217808a02ac176839d25f62f9410d8217038601a4104847929c6139c25f852f097652b424681a9030a04f225dc8072ed911e61ce80c12ee1085e03280670b76082426487bb2c6a14ba055c39d008a02ac60087432f024bc4bbc8069042e0bb497d8be508f201640e1813d01862f6427394e288f316ec20687d70aea205210bc2170ca21954b65936f18025de403480ab008a0e743a197810976030cbb8800d283a3bdcbbb84eb081a4b440ee857508f209c44a783c307d20c24a978773264d54be4a783c3008a1d0c1ce97810976030cbb8800d2eee0774a0e82170caa5b2c328936f0fb64c9e998939d264d253e1ce952f097511e623c832489775b2c600977900d20e74022874325e2085c32a86192ef6132425d894eaef75b2c1ce80450e864bc410b86550c3237e44a78c012ef201a4022874325e95b2e600977900d20e74022874325e2085cb65977b2efa030c25584e7097614babbcc7432ef15dfe5e88010aef70ffc2908517197a0c9424f80c309555b2e1ff8c01042e19441ce82ed0eaa21e44c8949b215215bc34c494f92b2253cb658940aeef02ac1ce8ef7065611e45f25149956e2b0c8a48d3eae8b1d3cb574c0181560e7406681c51ded2f661ce80452d6e01a41ce804505da16ec5ec852f097600e210bc2172eee02ac59c81c3008a0e740a180d10e865d14bc080111801085e0558045073a050c0618b3903865ddc10b84e70075) (ReplayFast.packedGroup 6 0x41f645d88a90f6626443d880d30bea02dc741c01709a12d5e30c8e531576288c5488a3d1ebe41f24d6c67100ee1ce45b18b57059a572c43c8cf11c6a22ec43d88772a5e0d3c3248c57135a22a41e18e730ce6288c548892f14fd39ce5468a1f125e29ea4d6c7751d06320c93d87c5135a299c58d8a7a935b21043398a3d15422b2439396608b570bfc4d643dd96ae0b3471a86490c3233c41a7807710f621e439c95cb16c60f745498a8d152239cc54543dd8b56445c1ee8a66a22f51b4a7089bf12fe29ac56389fb14fe28f4550884f10820bfc39384b10bb62f8c8f58c7d214a17241089116ae43469c53654e18376169e35386d2859b1ce45ab8b630b4e35bca0e8077263a1ce4ae58b63059a286c5498a8d152218cc2e394e11f32361c54a54e189da353c54542cd8e72572c16685ab942e469c51142cd8e72572c7b7941d00ee4c740dd82cd14ce0a3431986d2859b011c16683dda34e2aba166c41f037618cc8d38c33158e28f436c89fb12fe26fc0dd85a51b1a2a842d583dd27360b3422f4d6f953629d45a9d1a7159d169e39c8b6300ee2d5cae5888110fa4c74a708a0f1326274c5168a47153629d455c8ad715125b1c319835b23d6213c17f883101fe31f42e4820d04222d4c5868aab1d3e169c6b74b57ae422d5c440807710f61ce45b18fd12ef65e3cbc8cc3314d15e3e39c8b6300ee2d5c43d97212ef630245338a6d14ea285cb2a974114c95e1e558895515655dee54d8a1b15262a34547965515165d062588d34ae432d5c440887b283a1ce45b18fd1021e597ca54c10f2636358a5abc73916c652a4b90965516ae21e4678834f2ef63f4498d946d2e825e1abc4cabd10822ab2bc3ca7d16562982ba0d7411fa22e7cab7577b942e286cac7cc0914412d5e39c8b6300ee2d5aa54c0f110f2563c41085c529515c8603b873916c65c841cd8cf116ad5cae98e94a8ae4301dc39c8b630cb238d45abd31d16ae52a2b5cc6b120494726b908a1a9d93298c8e48a7481e33b240788aaca8db3e3ca36564595022a243738a829f6f3edc53a433997c6507c19c539f958e2b3c3bf8ac8a5f33d7c55d52e591e6178474fcaab09622b5a303c4b10e4e4be218dc7271f1106fe535841f152101de0df97190e7201dca9c8383002e07e485187fb1d3e3ab443587990f8a1eb423c897d07364ff43818b630c0e3ab418d81792c8a476e350866f1fa13a7e8208e6b167d181e2f5831b9b425e120dfc4d9037e1ce403b81f90e0654cc64a801716c621ac2898b3f2082495427b87d724f506fe03b81f921461eac39c953907360e0c1a7897d27fa325400b8b6310ce1fec72f820d03b206fc4fc80d31cc106fe9fe81bf01a617c20dfcb3f07f23ab40df888102a63f445eb83f2837f4c6c75686071f1e2f8c5318a75221e285a03bc73900ee0054b5c831b185e0e0cb348e9f2056397c7d784f3093213c4114865900961bfcb9581bf0f753a7e8ed80770ff64e7a18dc0772ef613cc03b977b0932476c39c86ff0eea22ec26c970b2d722d8c97285cb07363a7c440978714ea0c6c56257879b22548a74fc5c31d5a3a7c5478a69234e2aeabbdc7392e325dec8be52e5a3b61ce403b970b2d72196400a8b631bf21bfc3dd87fb019a397c115807f021a4b92764c0f11d915c2e25f84e71bf245f2b5cd1db00ee1ce4ac889d9098a01a437f8f6501a6219cb5ac5f5003a0c928edc0770e722d8ca908d45190e45f424c84e709e21bfc3dd91db1a4e419c641927b0f8a565e75694f19fa222ba984ca211ac62a3a8edc0770e723514a90917d09ce21ac64391da9d3f3cec5358aaf1542288c0788e9e9e132a6c33d8a8c86372aac51694f1157103fe7c78be280ef1ce4a99807701fe5484435917d1e12193c18d4f09a4aa13dc641822b2c110c6e39c96272a6603fca90917d10da21ac3f680772b222d8c32c959500d2144c27585170e060c6c641800d24f61f1475693c103523c249fc4c83ac7a320a8bed17d2e314b961cd96552c9e5ad293ccfa514f9181e53e922f14f503fe03b87392c4e54ccac88b6301fe01fc3038151278206a407e822b1d5a1c4c3e287d504fe0fcc9fc460781fe01fc04088bb00ee1ce4b1395332b221eec03486ff0992159c27b8f990e2a08acacb9787110503fe03b87392c4e54ccac88b630a9e181c07f87bb00d21bfc26493c31d3644b604182ee8c0f1c4cb0487d90019153eb8c87d72dd903fe39c9627018e019445d80772a661c3c07f8383073608ac0858083058202b40ab81590a9e220c3cc877281ff1c3c0638065117654cc39c959116c630e4192913b02f644b405680ff2a4e024408582c3247503fe27b938b0106165c33782ef11061e6474d40778e72589c62b860701fe582c006962d179e13b4b1e82c12d721eac3dd87990f5a031c23c956b00ee219c305832502f602b203bc739018e2f3c738820d2b962d8c2e5834f24f20374167860d07e6220c98480770ce24b94a33904514ed519e427841f06714b965318a7520225c2a1f9c3f3078149e6056861102b21b1207fc73918ae54ccac88b6300fe03fc17792e5278208f483392788c0f1ce4b138b630e261c543e287d924e203fc5aa93c10f765e2430353c182a24f02303c7390dfe13b462b95cb2a6656445b190672bc222ec30394670b95181e07f864510ce181c2678065039a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce439c8b6300ee049c57f931d24b92bfe18d802119e2049c03b888110fe4c7457f888d196b1a9c5674aff8d4e4e7a18dc0210e72172c30c812716c60c6c57f8a8d155a572c632cd63143d2bfe39c8b6300ee049c2e58cf100420c6c98e861915fe2af4b95888125ee12c454f965526112bfe39c8b6300ee049c2e58cf100424c7430c95cb0c922bfc63284b1193b2a4c6b18a2498cb2a2c6b18a1c95ff572c2ed85dd104e171c05788b3082a2bfc7c58bb91d6e44dc7b18c9d13992bfe20a8881064a0c9c0df83f11d6e33ec102431b80ee33c4010931d024e0c6cb2a8aff15723a7c7464aff909a1ce45b18077024e172c30c802119e24c7418d965515fe51047cc84d918ca2edc8128a8c98cb2a0453c90c714f52bfe093807719e2008498e88910786172c30c8325015e21fc69f978686371ce45b18077024e33c42e5861900424c7418d8a1b151a18264268afe86371ce45b1812700420c6c2fc86092952285a304c73916c601dc0938cf10b96186401086090bf2196498e86d303762edc50c8cfb18ca49cc1108ba3196a1104691d1cd19a533ee1138ca197ea0d12632c84d13032e14ad28bb88c1328b46b18a9a89f7260454d431b865a17e4604965e80431ce42e5864519e2049c03b8b6300423f4499c86ab157a2a3c41d8bb7022b220453e40218e722d8c09385cb0c3248c4322802126123ab408a86d28537208441d85ff144a039c53641159f162f4c08a8881037d045630491a71a45008614d802081c3213430140218e722d8c09385cb2462191418d8fd10c324c24429873916c601dc09385cb19e248c44e8864506363de47e8861909f627ac4d78a9b14362a4c51a8a8b152200fc393905d0da655fc67d885b01ba038408a83490042319227dc73900ee049c2e58cf124622744322831b1fa2186442686d3037628945168a1d1446284c39385cd10761b4c2fd84d909f63e6465094d09ef33f4430c8b5726123ab47e885cd0bf6136475691649a4706ec50b46098b9a55ca18dc5cb24621ce403b8b63063618243e287d70fb23de400b8d2300213bf654d898114e9348e77e86451af617a44408d2312c93de64e886451dfa589c821822717b322044b2cead2f09182677e864513a21824389871129c64e2c27b832301020c9c44089650bd219ba304c645002e1c44389849909e218243638efd296617a444081650cdd182677e864500fe08ac69185e929650c6e2e5864513a21ce418d831dad16165cb3a431b8b961ce46788b630f8a220485b412780ee1ce45b18671063630bc1c18cf1024e48c4322831d1dfa18245ec88811a463de43e290b78c8a4fe44268a8f1476445493c8ac49ef31c4c3888227093a00e2691d3cb26da2ee25ecc31b070601dc093831d1dfa182439c923119e22d8c5ec8bf50882089c01c8d7b01a6220c7cc87d50f3e12743b988d506120a541914bd9985e18641c191371772089c06e8d7b015e348c33b8a2d148e2f6454d4d2394462a4451e8bd986e2348a37acac50cee2aea304c31b070601dc093831d1dfa1ce461786452462041cae083490fae089cb258038863b0c6c14dc7392cd1049e18d838319e21ce403b831d2cd230bc304812705351826b2a8c2f0c9a0e0c19396a11af50a6e617864d0dea0a6a18ec31b070633c4a0e88810e7230bc03b8b632ede2f6418e86090d7e31fc1a44bd98e7219c418d838319e250744408b6329965dbc03b866f10fa165c5ec8349044e273400a847900ce4d8a5ecc38300ee1ce45c29647044e06a489b4b859af6029c4e6431d87063df474891371772089ca7580151ef10c6e03b873916c60c6c1cc8b8119e20c74322931d283a22045ec831b073233c439c8b81063a19144d6941d11024e1c17f8b6328da571c5168a9b06b6213c45887c5170a3fd218ec31b073233c439c8b81063a194ca0e8881270e26b485b90dba6723e1a85bc73906362e0418e865300ee0e64678941d11024c745b18bd990fa52ba4d6ccdf14e90c7618d839919e201dc39c8b63063a298c5368a75107619dc535888114c247ec43e8fb6863b1ce45b1831b073233c418e89ad18125ddc54d49ad958a19dc4408aba863b1ce45b1831b28da0c72248d33916550c7639c839919e22d8c18e958f06b63024a53431d951e2ddc53b431b8ce226b418e873916c612442e5834f07360c6c5168a47153629d40dd89811cc202bc0658b41a16e2aac4dac63d18f1260620f90da86371ce45b1867706363ab44c08fd1037e22ca4c0c4910636172c1cd873916c601dc43e88812ce251b45e9883b157e1dfc5ec46cb98122a4218dc671135a124433b85cb07361ce45b1831d00ee321c73091510196034c2508b61216e32544ba89b509a2315c033856d2c8e0bbc40a87d50d962b1c51e8aa1273e3e4441d831a8d97220435f8b4089231ce45b18671135a0c7403b86190ca61914327917f0c8a3ab433b864509222a3c54886ab11023e2a248c6770c8a194c7b7849114d229ac3558b7911022982248c64f0c8a186420f8c09157a26ec4bd8a3b222a2a7c39388b30d961ab401f81bb023a47ac28690a51c8e037c2488980a2ff28b45238a9b14ea2b1455581bb06b600fc6745117802e410a5abca6b14462a441ad8b56a0fb005c44fc49922fd0c7603b873916c633c471a88bb0c9e41f4202831d113e3d0caf0856d0be9) (ReplayFast.packedGroup 6 0x1d34bb75229a8da2e6290fc7752aa544a601780311692269a159c8af056622ca871c74100013e4e1c983ff090d2f261ce8bc89e2b18943694cd38e9e305a640c72d1aae32042854bff8e021bfc12785e70ae62ffa613ca41071a29ba4d0c3071aea0f1418889a12ac6524a5ddca91147a251c5634b61860e2a4c0f494d4934355b4558499d872a2e22224c083089126262588a1c92c30e0c192494b922a29aa4a0c6a918722352345c4151169147e32284ed0e7e38ac255cfcb2b99088e3398fdc812f20ec96d4059ab96193496791e301f6097c28f8614806b2a8c3bb8aa480233c54558400f8e4a522a006c3d7177600d44a0803b21c60f5c5dd80350022003c0068059012e12ac7e9912880b300ec87183d717760dcc01d90e307ae2eec01a8011001e003446c8be116de52d44a588371f26267201dc3d71776088c04b8035001e0044006803b00b21a2c3e2896106ba218438d871692870a44136468b84461a2c4a1496199a600440078059001a26241a483d7177600d41a7837f24522dba4a1c3d71776025c4238cd30022003c02c800d116e105420f834d13111a2e35086ab0d162682111c3d71776250c01a822307ae2eec4a1803516dd25662e389c092870f5c5dd8011001e0034419883912b212ac894493987ae2eec01a8938928324e461343d7801e0034008894113421aac42683d7115d2506007800d0022258400c803500762d844ce93cd0c9219344a589430b62487c38d96ed0e82250487184b121494f560dd8c7aa79b003c9e6521f801e0044006803b00b21c52867c4cf0dfd405e1ca8020971f1d4c5c74fa9896233227adc7391f313d263278be69717230480b4b618c8a2d824b0c00f0022003401d87391f5100d6008800f001a25845c58943006a0e3cad440359eb62e2c4a180351e92003400780110c3225845b089a1231a188c4a54f5b801a003c008861916c226848678c09012d2e2e006800f002218645b08b8a935320fc1a8921e806b00d44a586190022003c0068b610c46268201ac7e112c218640078011001a00ec01a89a91eb62194ae64f5b8c3240044b049a992c227444d44b8b8c4e26824d4c00f002200344ce89a90c3626824d4c0110c3200340078b6092c32eec0078011001a00ec6698961129626a431a8641133a319c4a149619776003c008800d0076334c7ad863116b2267249cc8331c4e088c5c580968447310c38d834f0022003c006803519a60164111893925f609bc00c896122520d5c5d1898884470044007800d1fa60d84894822313112e2e008800f001a389c6e8837306d22e2c4c44f93ac1a3e4c3da89069f2701f403c807b099600ec01a85bf294214bc30c864f0ca21c6c3a78bbb128634248714b538c76310a331c5ef0cc6127a5a0c39900410b366b7888129ea306c5a08d6f110253d45168ab90c663bf452382cd15c2231c8608b6915562b5c74f927c968329d45a993d50e72172c7c98b410be14f565238a9b145a107c9ea4b538d521d041d1886b16a6231a949c5f324f715cc7304f939dfa19144388a2d0ce22a6c5a9927b008e0e9464385f300ee15cc2688e2b1b1a1a842d28f9296a72d4c53a527b94ea1ce45a08b5387323b0c54d94f511022d4a5a0c34f145a02bc53a8a471682032c93d4b41948e0d3c51680af25262d8c54d8efd03762d02949ca75148e0d3c516927b874a2304820886b158a186432780e725262aaa73fce7f15120bfc53a43c7aad60f1c93d548181f203d4b2380369907320cb1e87d92ad13ba630681ab2c15353eb20960b0356184a4b9ca4f143a3aa44409097154106ce3398d9721825ca40d98aa3144a18163538fdc836719cc42085c71b2e4304ae78d4f0fc2430463b86731b2e573c50e8973136628dc35386d30da255fc0d981bb15160e547748a65280a105442088b3116a20943e687e50c0a51060f386eca80b0e5489b8b972797089c5c24ee983762a2c0d886a7109e3e1c4598a79082a3ba29c5c6a71b094d8e010812707060f72984d25b090545c6322839b232603444818143028e22f48b852cf873636a4830819f2c9d49f62d88721214949e61cc874110e23b3c010864515422b2ca4b8ac910ee49765578acf283a38ea8f5c4ed1b1a26542ca9618a2ff40ac839d0730e29458e6188ca701f249f27ddd1f709e6088439b96092e0a3f04b138ea71f76576257fc63d15fd431e1c68f1ca16f1c9468e505d872250127bcce610be6133434e4ec995e6316257fc5b122c5240e3299193224a4b5c8e788a38ae61a722e4d02b09e608f439989f903aa093cb3543c78b7a019c177431b80c61a720a7c73916c601dc09380210706053c440887f063622141e3939f11190f1e353895529010c6e5499721158d053e0a7812700ee1ce45b1950e829f00841c1873916c6049c0a786a715222edc53f414f910a22444518ec880431ce45b18cf106362bfc0108cb50d4e2a4482e8a7e80433de443e873916c6049c678802100ee4c7457f85cb0636572c3249505216e2b5c5558e9f15ba053c5448a9b0c324b3c6d8414f93a6283c35686af0c321f44586814f0bb909de1e483c6829f240c5168a8928a6274c4c986610c3202cc05c814f0bb620bc2e48277077142de6788aff10fa1ce45b18127004201dc98e9440a0bb01dc6788021263a049c5db4f7986361aac0108cf10636)) (q (ReplayFast.packedGroup 6 0x1ec3ba83fd1d2e21f498e8741174211a493983e907860e4443884d70c9215343de86a724f11ef63538ac68a9b4c747cd888f15c22aac56782231571135e0788fd1111e28b455c8ac522d229d201cc5ab00f61dd43de8e97263a00e41e183e909ae1d045d095c708d249cc756887d1fa222cc447944889af00e41e1807b015616ac3de8e9709ae15341338ab68a9b099ca1344d789ae4d8457144d78eea4c74447425f95c22b2c4798ab480730e44bc980c30072487403c4259958e094e92e8aca807300e403d80ab0b561ef474b84f309e25c846d5876b1d5a21f412c874126ce094a12cc7dd0e2600341268e6f1c31094e97e979926c22ada01cc39100721f6c129832280735e4c061807b015616ac3de8e9709ae0e443b587110e321c6c3a0821f0436097c01c8259001a52f42a6861926825dd45729796af37086c0ed5799a6c25e5a129c71104a61c62bcbcadf15aa589c71d579387220c92a5bc43900194bf657194b72d462b923dec06500c60ff406692fd0f8516ae2d5979310ee1ef2bc9c3ff07220bb445f89911726060ca4d47bd912e1ef2aa6d2ad272b1c44a60961884b3087c12c8e190019464695687191cba01ca8a4cac310b62b323dec3910b560ffc3de8221180649ccaa793c702422fd4131848c8f7b01ec7af91910e6e148c38d83910b5602ac1ff8c6d064602bc06182a103e201e43de954d0aea21e424f92ad0b862b948a45191a3220ffc6d5519187fe0e4443d91908b570ffc03d8391112e4e546368323018e029c3d38991253a21ec2d59191a3225e4c24282e1049a5e5638996090fbd5e4e0cf934b2c5946462468487049a4644389539587fe0e44192889707fe01ec06b817f10ee4e545c987371d494e561ff839110ee0c948a980d71d4a52745c945ab90f23d7c9bd81ff0e361d0c9ca8ad514e62b6c5668ab70b562a1a9cad39515c95e3e3398a6a88d711ac5b7955514e25e1e1b18a2888d73dac235577b8c2e1844276865eae571c745654e5d835a3972b53d55508d711ac5b75361ad4e2b927afc7412ce901ee1c8807d0aea15ac2bb93611ebe0ffc19181f100f25b1424f85ef255a01ec34f9675917a2e8203dc39107fe453403d565f8f8e2b7aa9ecac7159208c45654f5f80fa15d42bb93611bf20e447af821b03e2076c8c187710f71460e39e82ed04d53d7e7af83e900fa15d46fc85770ad60e4403c96c5093e597c2f784f1255a0344190861900925c84a9e96750e7a460ab3ac7b910fa59d2a9ec3910e8254f45d05721a50a49cab3ad72b2ce13d7e03e85750aee15ac1c883250646453406581f100f25b1424f8f5f0bde4ab403dc7410cb901e603c807a9ebf0e4419181f1064a032c8a6807d0aea37e42bb856b2d8a127c2f784d9255a1864b3a87b92e4259a443e8fd11d5a3d7c55e8ac51582025c55d4f5f9e723d7c070572180fa15d46fc8391229a15acb6285770bde0c94065832303e2127c95696752e415dde073885aae575a9c9a457218f724fdc43f976f10fa59c476d96a7ad4a5a9ab3ac3910042197203ec3911f7a084c42f407b80fa01ec0065671959a29cc5438ac32cc31ac47c34edb9db6310ab2fc391064a500400e85750be915963ea80670f3a20542b2887f0ee60c24884564f84421cf4884564b8742193443a5627956e19ec56655a98fb21f5c00655a589d63e82ac7cfd11f1555ce6da8a52aadb28943908a12aad32b1c3908a3caa1f2b5c3908a46a96b2b2c52d92cd15c13e3eb47800c989b2ac438e8ab495db0a44178432f8702418207fc0ff152e0cbc53b887f10f6220454a8a9b152220cc77d8a9a865f03fc54b8847065e2a6c43b8a951f1e43a2197caed151603fc54b832f1602389c5498619259211645464aed81fe2a5c1978c3681ff0cbc531884715da2a4443c8881153629dc41980ff041a5e143e28c4c95db52d454788472a1e2a6c43d946d15da2a2c707ce0f194d2bb6531950f153621ec53b90eb2a1e2a6c43d8a77065e298c42392a9146a1cf45768712aa1f0cbc53188471066543c54a887f14ee55b454587d501fe083472f9568aadb543c54a94b5231e2a3aa87c6772a1d55a654995638e463c3aa87c83312aa223454987751066543c5459301151a52d4547832f16de18e48b18a1aaa1f18eca8740f598ae183c30880f501f2591c956550f865e389aa82c6a71e460acc0b754e18c7e2dbaa65c63b16dd52d6a5a8833153621ec43c94caa96b0cbc8825489802a4af289ac7ab188d2d160ea822a95db083407f432f94c65224576923f065e2d1454d887b10f24b7c53b8fd11f0d2d16576923f065e298ca448cc503fe2a4c41a834f229a0f0c5a2891315212d16576923f065e298ca448cc503f607fc549883529525284545432f951a2d1454d832f1aa92d1641b8a6329122bb491f884710ee21ec43c8a9514ee2a4489a82ff16890cbe4198a6329122bb491f88470e365abc54987230e3a2a2c54b9163151e5384a5a82ff065e29dc44089151521538636d8a9510fa21fca65ca9128da2452a5ad163151e0d3c02296b7296a220472d8a90a96b458c54796af15262214a368915152221f454a877f2df252a68da9498a26b1b6c54987372d5d35b68e792d70ae644d2629c04520b603ec6b681a118a52cd6b828fbb044247dc59a81a90691529e07c8b6ca9431c8c5a953cd871a) (q (ReplayFast.packedGroup 6 0x35d498e883715aa21e443d88bb113e13f46b8864d0f7a38d45b1839507fe201445483250646061c93386990026019c102480587fe264440295fb064938d640e93709ae30044420883715aa35d444f86590736008244fc01110824c7441b8e3515a91486290889e97ff59ec516489f802220f49f5883700ee2b8a290c011106e21143d5889f14ba22ec3a285210e0221ac43695292ec65d841d0917c8a43004441b884514ba21e445d8bff1cd61484ae88a490022211450a8a530c4220847f48b2a8a431eac0088837108a297450a87450dfe2ffc0088845106e297445d8e6b14a6188443c87450f563fa438087450f5622ec4358521103639ac5298821053257845bd8d7097ff0044422883714ba21e43a288bb0f561c0437f886b10da3a4c2b98c8b17fe005c10180630d313a4e9e088bb0e8a21ac3d5870110f622a474996caa78322ec3a2886d10d61eac37f8b7b175e5674bb18c8708ea322c454530daec245f614c82ee913f1cc4008883710f64384543881d113e22fc986489f8f561c040fc86ff2b22004441b887b21c22a1c89a882327820ffc4548573193e01a451581872a9e0c94539834f085229cc8be889f1916455c2768ac2a783004441b931990f62a1c40e930d9532106463a88b2a1c344d43d58fb311761d1443595912ec65d841774fcf9a562a1a291c0cd0a453c8620a95588a470e0419240118022148c55a9319103a21dc43c8f209c0b20746d84cf1818e01e23dbc7b72e79335664b95e08a4700446788a8d28324c644298523226a28e41b98cd5153a099c5f04cd58022506466a88530a461cc498c87ab0e0207e437f959110f212fc25d90e1155e01e470280c7064a3e8438a95a906824f02702c4d909da381266ac01119e22a34429852328321cc498c87ab0e0207e489a86ff14ce45f444f8e0f1f9e1f1466a4e059c0a2ab2707c511261933c600888530a46506439893190f561c040fc913514721bfcac88823103a22fc43c83ff10f622a42b98699193e061c50f954f06ee299c44f9463099e383c8ab8aac80232adc0088ab519e24fac03b931c99e32adc0088ab50e7222ec71a8cf12f7e3b0c5b18b7b1aea1eac37f87012ec65d841758475168a080c4548715002e15cc28984ceaf7f004455a8ab719e238d445d87392f7e35d43d597632ec21c0414c826105dd5efe55b8011156a22ecbdec4fd26c55eee835886d074a42cc8bf966b09e24f0a453cb2b14cd0a2639688a6802300445468ab705122acc3e3881d1b62351c53d888123d31a9c557401180222ab455b82892a953cbe20a940528c5004655b828915663cbc98e8d75002222f47af90c114723a1454e4f2f956e0a2455987332f764fac55c83952b961de477f8049153a47a43e38e850fea3cbc51c57bb956e0a24559881d10f23c7c557557981ba216a825c6492095388645e8f44851321dc9f5931d2a6655e443b93eb0512084c98e873300ee388480897b9918e5482710c87727d655e4144821315724c7403b8ab514722a3489d8e2114f55ede40e8d2aae5b0e6478e501baee20c8a144c877263a4fac03b8288983329ec6958a8c851321dc98e873310ee4facabc931d20360804034828903f207fc43f8a7b2e5a0c94a4e80c72f6e30e44368659255a45fc81588c70fb630649428482af6f21dc98e93eb03f201e40ff80472af25ed64a784e70b7e1654815428987360a2280dc877263a5ed43cc901aaf6b21fc53d887727d60c8cb96c383072a5cb2bd9c48705e3123415c82f0ae5b2a341d783992e595ec63a095c6af5f1d2c25d557990ee4fac98e87a30e6655e437f8a39099201dc55a8733157221f443f8a7b2f5e2a341e582d908325e8c1a7845aaf5f01dc1ca8c390c32390abd6c59d03560032b33c2210e7a599abd5c37f17ea49ca958c38b25615ea6327903caf4f08345a455ff90e221bc3a888c6a9c7582438a9043278657fa610c0170026538c385870080b30e3c83091e318420162acec7332b3a2da2bd2c01319d63ebc2cf87deaf47231c43657a1922a2b02224c08108915e7e35388b89dab1f6c76a579d819e06242f8579985b21c8412157978ca60e6c0688142af2713d4b209244aeeb194c1d08870ae570e845c457238102020c2235651804259543ab8c0324e608848f781a903f6111c85a82c72ca21c5a129d7230d4e094c3de5723a63a09646c29717954e39b45695423952e469c5654973a64e508c4b95327a64e2892a11d08f2846296c1118a54a84712c4a11908eabd32bfc56555ad94aa27045115427942a293457f8a4ea75705f403440c9819201e29a0c2f72bd13dc63578f70a67b18a49a44e43955e5b8c90d441da492122a05cd49d038d02ce41e85c70c6e23cc2ed84ad017202cc20e4bd590fa404c3b942f385e601fcad649438996390a0f7c1ef12862f5297eca290c5a2b0293cc6131dd2183a92ece6f0c324b247ba522f8e021bfc10084cd00d13eae7d58fa70fbe167c3075169802e1314aa64f9b8f8e289a745ca290c722ad2737d717275536ae39a8ae49a6f0a841024ae5ac82582a3e1c73722a51536511885b1441135eb958ac6807300e443e83910e8221c430c85ab00f6135c3d1931d00ce507499e87410eea02dc057876b0e221364b91931d283a34dc5639279245e2aea26bc0390b560e441918e8b05421f0a01cc0390b56) (ReplayFast.packedGroup 6 0xe3ca9488a714c235d453b48a79d5a027207ec0112855028645d97bd117621ac5b0861910da21dc43d887904c2229c07e882f256e24445638a3d144602845574911869e20bc41385c715621a9c73983891222518c45c882f104e1f1476840fd869e03f41c48d5f1222213c48c898928c629ec35388b91bba2f8a4c4c919199628944c48e7899970044665909714ad332e66595df1f52293a665cfa9146d24665638a3d14aa288caef8aae81fb24647398ccb154228f452a8a2301fa0282739ca51151a493451c4ccb80223ea475448a7802221ac30c886d069e2ebc8e28919114e287c51189891995229ea3690ef114e4adc73985c71522435c53f4e73951a29ec1e28e72a56f29542e38a50914f229c52a908792ae292a453d30d109e357c6ba83c5210e229a6bad1a714fd2d8645d97bd117621ac324861910da21dc43d887904c22d844358649175e47146ba4b619fa203c4008834f16c20e246af8ead106203c485d93b50db62ac4536915d14492d865b08011263a4adc89e8a52a63b292c53d8a7d14fe28643398d5296c3293451a8a7705f22d82986ca8d212e2a4295bc2f9134149364a38a7aa347286c526801b151945a65258a7b212e2862891ca53147629f44a38a8ea1c328cc3938a789e4f2a0479390e5152502b60568078a10f4384b1c86db152a289c8438ab2a1df298ca9f8a60a1c343bc52b50b989b25d426bacead2b1d24669938ab081fb0be453d801b143100de07e8036922329245368a312172028453348a7802220c223aca6f152a469c56442618e8a22ec435861912221d143d5870105321bfc25088bb10f2438443682610406161c00b8389074211d445486710bce004464586491fa203c448c85db114e2ab248cc0110bb6287a488c7ab0e8a22ecbb1886a856f0b1415b88128b0f5d8c986870084f3192439f84ed0fce168493c40718b0e09e448c891100e21adc8d1449b820603ec08083430452089c738800d00f235d438897190936493424f92490a82084c034949d090535d68918079001a56a438587db0b4245a46ba512380f200341fc84bf298131fe8f180fb18be31fa883c07f2b4d422e3a39594a01715dc150879f0f761f025e5c3471796067405c4929902a11ec408490194821dfc51f44338d5634145e982b3032210cc4948901220e01c2148c34f1faa3f5c517836f14260a444238839013a22045194291908e28bc41c908b20c228f451d8847145e20e48458625108e402c6f640f38906448c03182910782220462f88ef01e6059a891d2490689422e21a9073800228ca4c4c989143d40865218a3323f22902808d0730e2135d632f860e8a430e5c89142f181ba37b2008c2f1002220dc9b785211aea1f1c8104d7585e2004441b936f103a31d4457455f8da6157c3684bbf8eea1d92178c2f1177e0044420931d0a425e24683908a977f0bc46ba931d0a4200444209011117a06cc5df501180222104178881d263a21ec5408a931a562efe43c8ac6908b21dc87642f18022211417893eb177e004442282f127d6148440e88772e8d27f616c841913f93fa63558a529f5f0e848dc42f19fd2549c7f482f1256e011c29087e11b190bc61788011107a28b41788011107a2b1499c82f126e240447f4874b103a2f4c45784150f8a44dc5dc82291f5e03f40485371802218844108b2aa56f3fa41788011107a208440e839903fe3c2c6e98f1d1dfe28b430c8ac5256e4ce42ff80dd01ce40449e3846917714ade785852122fb1f844634fe985e2004441e852122fa2b147f484e39a0e138a8bed2b700220bc441e8aab0e66572c5168637009238d429087e122ee291c39697a3070645f28bbc39903fe5ce4139829d22ed4ade00882f1107a2aac39995cb145a148495b941d196a3f7295bc2f1002220f455585212a66291c3968733072a0bc4008883d155614843f095cb145a18dc71a881d045a45f48d9887d04022b743e388b1082a2ee47b183450206553403c92490172130c95b517d845a572c3f0917f21ef13647c14fe985e2004441e8aab0a423a4ea0e8cb51b090bc639982f09737033487b42f19fd230bc178967526e221dc290881d2cd221e45cd84151772182c38887c51bf63a4a5cdc521103a2e6c7494fe985e259d49b895cb009214843f0917d0f6e45dc43c8fe8a2ef07fc8bb4fe990ee3fa29b8c2f10a421f8477f919b1b1912ae255860e9b1b19243a58d8d09da08f42ca95cca2fb21e443b83991fd314843f0881d1d263b5e35394909d272a445508ac9147a1f1c1444e35802e54aa6b8d6ff15150bc63998d7107060bc468185210fc2548461786591dae46cc02382012f5e031e0328407064a031cbda807885e335c41c187332a720bc406680c3176601e43db86ff098601a2178c3832a42226c192413987fe22f4b3a874d17120c9409c813304020bc47c94d7190f621e443b8fd10a421f8440e87a8914b07fcb9c8bb3114a448a290c011107a14845708d7110f21a9c5654d718a42004441b8adf10822b4c39980110a4220f4570883715be21ec542881d1ae246e44854d718022148441b8adf108a296c1ca883d15c221ec542881d1215227e1ca923890e729c45958ac08a43004442088370a422b5498e8d751176227c3a88e6b2f1235c44398a249ae3210441b8ad51176548453688792cf62b1a44fc0111082)))) (q (q (ReplayFast.packedGroup 6 0x51b419c975682bf01e40af85ef0be63d9498581cd1102199422181ae99cb13ac38b825b0a6616e44634afd814e2cec0b28afc96771aa41c68c1b12ca1d040f54afd814e1d04354838d073e21e460d8965059a1c4457e808109ee4f0ca444afda7ae0034b208597110253a49dc49658ca60b861d186a8814f1d041708c0b014d059610f8ff4814f2204053816510f25ec475680111f1652bc99c42e182ca029c44087c515fa56a4170896512e3193407c897095fb059405383a310f2231c937448184f230120b2c0a72c5e3b0c43c888102ca029c170c3a32381059659e93791b224faa05bc0111119029e05b8ec3014d036e8938c990532082206bc71304aa206205bc0b7014f029c43c88810022579a05bc0b70e820e7c17080d702ca036c13996230092003435f87e681b70e7c00980a70e82082403180db1d9e0124bc08dc70019035e1cf80a70e82220443c976f01ad059605b80a70e821af427a87e7250e0592170c39f05c22ec42408473016e029c3a0888110f2392406b86a91d9e5d3c0b29619001a182c0af81ae82cb21e459e8881002213d42cb937d2d0219ba06bd31b01ae28b4a9f8a74816f02dc0b280170e824ab49e092a70e2a08844b4416590f202dc0538741110205942738659167a506406bc0d72a61059638a871104421f1475695312a2e035e9bc8d91265102de43c9379014e1d0444080792dae086c59d87130fbe0aecb15807f016e13b40838ea72a62035c1cf960e81af357cb7c952329ea5024a8d40b790f21d04b6b821b0e261f7c15d87c5014e22040248b3d04e259a41cf905f23924d7ca7c8ea92815029e3a08b4118360e6405380b72c825d3cb0c86590a3a139c9788078816f029c05b887916821d046a288c7073222040b2866f24ce2bf400b976f064a50041e185732a9a54c205bcb410e824edc05b806501ae2bf20b2c0a702f2059457ecafd00f105960bc80a70e820e645a0888110f2005cbb7832502ca0f0c0409531255a586205bc547276d029e99d80132b2a02dc0538c03110221e496a8ce515062a04544938712a94b5643c8a75135a4b545374ce5a676004caca80b7014e300c0578c1b0c3221e45a0839919ca3b3cad39544aa7f4ce4a9f55a78852213c0088b1b21d2594cb0b4ce58c32196443c8b3d110210a442793810f522c6c35096170c2e1a042ee84d909623394553559590f22d043a08d45118e4de41cc888100220f0c23492732a623b3c4478b3caa633ab49bc95310f5154fe83c8b2b158954c6008888f26714cee3a08d45168221e403381fb2676084c4634ea992a63aa29afca9726be2a129fac09d27ea47faa95c48d090a067c48b55298e661edaa4bca9f157a2afca4b8ac0a7d74fac53d551f950643a4542550794f6286453090f314f95356874946499cb585467290e9109e2992a69c2ff173150ae5458aa3154a37ac51b5419871a1aa29f5ca672c2e2c6a57ec39915f94ede9db968b08f14f062798710a76f166c3ef94d300fe598a204c185053e0c84204538b8d561b5a9b8c3a324dd017e412884f14ca29c402f8a7484a75074129536fa71629fa993c41f05b20d4c734531da12e287294ac74d252925ce33986a712e54c3695b8a1b2d06285295bd2b706d60d9c51a52b7949a0dc4517524dae622a328e4c0111d0e2b84b868adca2d319cc9c551238ce61b52877d5312a3e29327ffcacb14523ea684b8a5a9c3b0374635493590f624d24b4cfa70fbe020470e49359c421d34ae380a112d21c5481591f7041a09e4024887722ee24d46af8ffe92d302840ef874d2b8e13b42798b3f03ba07fc7d484f51c1a0124179834f071a417c6af87c5002253544b491d114962c6c5244969942e28544b48a18a0bf417c53d4fa989da077c3a684f3167e07fcae3820d0442093c8dc887710f6357c7ff8fa8a17745a453f4fffaf0654c44f44fa98142298c53b90bd163524d63e28a9501422a5c531884f1a8e5e14353961a82e71cb42d8817312693c9e4268a8e81431ce40504ed18c7a286272bc8431cad39e65e98aba9cdb175c00886731cd939ce33886d299972b1c2e38ab0975f28f42e38a3896af019c031869928b526264a38a909297183c3099779035642142f949118b8e22ee258862f1ced098652491a71499028645d887910f621b4435834f014219143298fd104c22ebc8e284fd28da26244a5946d1abe47247e88c091311098643c88bb10d602843228fd10ca61864436887b10a609841c1839516ae24444c4d791151d2446a8385cd1656469c50d426190f222ec43580a10c8a3f44329861910da09844888389199626246eccabd14da28946ec8ac6999729545298a491bb228524c4c26110ee22ec43586190142191432988791fa221b448883891996210c4c44ccb905642ec36d93b4931322ec43580a10c8a194c43c886d12220e24756887b1abe193c1a78877131229a472d8a6a96cb275416f4989931229f453f967b143126267568fd1085226245108a9f14761c9c01f81e9048e2d866ee88b89313357c75693b71446289c2e68ffe922322ec43580a10ca6191430c886d10f621e4130898912220e941968b611e4e295a5b0cfd1108641ba4c4c87b1fee2134891491190f621e47e88911013a29f42e68a7e9223027453e88af0f8a2d92050c8bb10d621b443d8879002202841cd83a10c9a) (ReplayFast.packedGroup 6 0x2a9c55a82530c5e04943268c1b2b961ccc56984b11b2a012c38d8c490736176c2ee882b015e051c23e94570655094e52d85a72f62290c32683a11872012c5c493d701aa494c12988810c9a30e456981e9047629c41a982f7062a02bc7309161028e15cc0c1869c84a72a9c55a888104a5169e11d864d0b4d209606a887b24a5183627992788b4f29c452d8a9706a2450c17b8b988b3336d44d4867111e10ed600b84f322fd03564238adf109a213c5608a7101aa08ee1c7864d20b62c1c11d8f630c1908ee3268b0709ea416c0d695aa81ab213c538884d1582211c56f823b01aa1664399833f076a11049af43b5ac5a5824b2083b4867f4a0c21e85a681ab213c538823b067e10f44268ac12506211c56f80d50e66169e38a8ae5076b0d0c93640d5908e2b7c4278a711c920e0c06a8ab5246a2a9c4128ad318ee53941e183ff0b4e2b8219fca29246a2a9c4278a71108e2b7c7248a43007e035455a8637152e0dc419f81bb010601fc1da95c08b4f035455a881d225e4e7443e8aca867f213c538884d1582211c56f8e49148628a454b8371246a2a9c01f823b01aa2ad431b81bb067e111c0818b55044e39742799227281d0cfe06a888110f62b2ca3085a68477035455a9235154e28a431b884f14e22134560884715be08ec19f83831c922ee489b8f6323de48ec52180dd0206089c03c925b007e003405c89cd20560804a6084c300d2134c54b897386e241ea269c3fd09050cfe4268ac1108e2b7c11d80d5156a48d45538a290c6e213c5388827103a296c2cc80bb12e61ccc6758d3d20d508ee4278a71108e2b7c19f823b185e1c3489b423b867e28a411d884715be166439984d28b33211c56f923514b6035455a884f14e23924b1d44d394b6213c538884715be30e45b486ff07121dd444b8a97162a2b8219fc84d158213cc06a8ab5109e29c491a884715be182c7538bb9255a296c7b1897310d259acb1d423b909a2b0427980d5109e29c491a884715be134c9c18fbb167e077411d860b1d4e2ee4b35423b81aa2ad44278a71108e2b7c4148c39185e0d3c8e88a5a81ab213c538884d1582211c56f864504761ccc614859920ee4914386833f226e4af483a80650ae603542f8433f909a2b044238adf0b3249144278a711686191419f928310de3b948a88899118d3b9611d884715be21345608599248a1c344278a7118524ab427a8b430206003415f81db03ba1ccc569871b104a20747724599847630a44238adf0e662b4c3a08a430e3621345608645109e29c491a8aa71f82020404185a128f213d42cc8d3b041a184c6ce807901ba0d0c1a08a290c7a127c260803f2322296c6bd80b9015e046c1b88a9704264d6c92d87d2a32307a4823c36b048d3f0611d8c29108e2b7c3998741109a2b04322884f14e248d47e0860d0c26040c4278a71109a2b0411d8c29108e2b7c91a87410e663f043068d9d0c8a2b4c521871b104a20740068229226e296c0f48ee525791836956860d1d4d3f0632281ad00e6003416382bf0e324644279860d2b82076cad59287257930a64238adf0e662b4c3a08a43109a2b04322884f14e204045a186130b3a1c348238fc114b64a0c0d68a97001a10fc933423b909a2b044238adf0c8a213c538928b0202184c5a1859d10e20e345219235154e0e3c514803f07122a5c1a792a7258e08ec057863d18514a9e0d6962ca5172134560884715be19144278a712f2649e495682270e264a9c5a1928b1d4d4a9e4278a71109a2b044238adf0c8a21c41c7838d148648d45538a29007e0e2454b834f01ba18f483d528789a2019c1055267928e2a1291ac84715be213456091c98e7e12024b9d1c90e8225ca8e4d5c9156a472456586730c9a57d40089716a3931934afa8b3390fa057a4b9d1c9060e2ad4514897323722b84a309097159622045994973956a28a43198307152e4d7c890888115c22b2c49a8ecf12e5472618383a3073e0e345148a9714e247048938ab526be220484b8acaa3834cd4619512783be0592877c0d122cd3fd6b3c8ac49c4b191474a41658c8a4104438839f118d057e05388790e8225940af86450c9e01240b28b411a8a0e6497893790f72231cbc08ea91fea09cc71283c307d2510c7569235266e29b46f98a809c4b38940fd8079064a2c468da80d30bd601a458885c12c0d3fd623d9795049a0c8a754cc9908e649ca0b2c0a712ca057c32780490c8a1d040b2839f19e60884053815f0c8a1d043278965009205941cf8cf3041a3b0c32290ef1d5219147fa8355144e44546838a28a1df43b482fcd0514a53aa63228ead1d523fd653795a114d13aa617b8333169210a4440941e99e7445c75c4165814e25940af864f009219143a08cf3222e036c0b24dc7ab521c5a0b2c1650e250826b01820900ce550a06dc741071a036a679c15f014e259410682210c8a21e457e8cf306722932679c8790c8a2cec57e8ead19cb561450d8cf3151d2cee8778a1714920d9c5314afd94ea3edc5248665962a298a288c41f14990ce66048a52839b1aac534415f82be1f1405386a9071a0e7c0e68b3b17b109e64409346839b057c354839f04f20e340b2c7c517b1057e05386a9071a0e7c1a7887918361d04435896515fa0594672800d09021c4c388820d043609542738ead10d621e416688c702be144440a87751102)) (q (ReplayFast.packedGroup 6 0x6ce2eb81b2916f4dec45b55238022587a46fc83f11bd4b1e44292c6aa37210c72c5517a4865942930c5d724c1268622689a0aa2320fc18854f58c4e1b5a070c6ab01c153be00b970a87ab20f41ea4f25adea3c9279ac0111e694d86429936099af035466b54e986ca5d721eecb4107b950be050942e978f00445e35295802e4a5201ccb4100715396426894ca9832134b5c5199907a4662a50c83529414d8e4268f5482c72d049b140cb9072555a03cc0cb00f1055e0ab807882a3054403c415d82ba01e2080c10100f103060608078818b031403c40c3818601e206cc16300f102a605480788133026403c4015802a03620b3c01502cd004e0098166820b004c08241078026041a084c01302110436009810ca97728b4a5aca4725122aaa784cf09152152be5668ab7225e2b8aa44c4e90c961852a2bc01116dd41265148a1b1426412450c520d908e4832862d0c51459510e1c884d2961301145845423aaa62aea486cacf0d462b120dec1bd121a24c2a04c6a30b62465436b867727394ba60928a28a11f2874974908ea7d718dc47953b98e965ea2288c51114914ede00885daa73b2a6c0dd8a2ca72b3364a775383a96a2a5a9bec83f1df14dc60678653027d21ce4398a289edf3dbc50d8a3506be298a9aeca9f143a2cac532533b83f2076a994c6b114d2107c54752f18d4e28f2974c6a714454b9e53a8c35158941ee246907b090d4b56bd08acaa58f4e1c8fd8ce715194ae66e092b8a57b17748289340a16742ccb1788c6a573364452842f3ac120bca768ced114f13d8e7b18d3100f105660ac8078a55b54e46788324a5170d3c6e75287942a450450c5267802240ba8ecc4bf2d2511ae00687db0121006656f8019156a18c48ec8a5b07fe0c8c4118d5516de1c6c235820103fe290c1bb872f06c228a45538a710a4612ea235c71b15be2b4cb7e8725148602acbb7846a8033476452d83ff064631b456f882308ae032c43b8a290c7e310c5b7871b06ee290c0f881ff00fa0064b7e84c709ce4e528f3c37716dd476617c91c190f62a128b8c577090e12140c1829d00d1450e2fc9334a09b4ba49734d0b819a553a646cd0b191a194455a8011024a2b7c3128d5516de1c6c1a7904d14e2450c05583ff1486148c191872515a6080425d514394b632340928adf0c4a3f4c521865100222dbc8268a71069e2ad4aba8ba29a173234328946115c217e49ae8ab50022049456f8625266a230c713834f209a29c42ef88911e2a02bc18583c30362296c685832b090e02ac83dc2b924b541360928adf06c20d5c52180ab14b532360928adf0c4a17e45538657191a290c39791e7154e049456f8a430e5e18945388c431f83049456f883310722b8452d8ee581a2553a646c1250bf2195c6468a71195f30f476c4c8d96ee049456f8625150a515452d883915be310c5b796fd06ae296c5f2c07b2e71273606786910be11e36068839b0096464c3c6891b195e13348a69511064d246e8b88d968f1b5e5c1cd86531b7a06743c692d7021923c6068941488671a9c5eb41458ca621c2092c1251582051421986230c362a9c55a89d1071e23c453845a78b4e22144638433828a049456083a10c46186c55389d1156905160a285a7024a2b0499a8433156a27345698be515c2231c48d8d3497cb169c06a88bd10f632324e6c5a7139a04940a28433156a004499a8a5b2caa2a9c06a8ac109622f946a58acb28c2220445e8c8d92162a124e6c125028a10cc9ae8ab50022296cb2a8aa70736169c5608c390d522b4c02584b11a961784a3080af117a459c412c407064910ce52d839b2caa0494560865312ca449461c804b1596323465741458b4e209422683a1117a27343298c3912ca274463b804b148621c42198ee5024a4cd436981b102893b9657086710cee2b2c2f78d3d90fa43420a2cc3915a607a4092933501aa2b040a280dd0bfe20ac9bf44338ca630e45698965148607a44e8804b15c220fc06a8001024a4cd4560810f140e272c69e81b10866051c17b8353165d34f625092b90da527362d38825117a2b840928ac1156a34d448d8ad3096258bc553491b8b4e22f4a308125266a0354acd96e4904b169c092882515a6246c4e68ac115962ad40088ad30e66231c3398d4b0942225c37f49cdaed6169a48dca9701aa04943298c39071e29c417b8c39069e2b0448d8e0d0f8a4762412c30701aa210c4e68ab512ca494c412887b15c123c641288f115c1273642189cd09622a9c18380d5173a374c1c7925314e22204a1149cd824a2b042e28843152e03542ed93350ce62b2c4408b79150920962d38885118d169e0928ac11a7a0e3c8069207139a2ad45698aa70962169c69a8ae08b4f34f40928ac1104a32342d348259a7a4dc48068011104934f60928a711a7a470454b4d3d824a2b041d08b5d240e2ad45698d3d139a2a9c2588ae11a6a2ad269ec12507422e2430c923916ba4d7455a8011240e2b4c5538cc9896221e46648aca98531ccc2808b692ace1ccc86a86530fda5eec82694e2939b195439f887484a7194c4374125a39208ec538864d04a6312460d804b22e2049445e88f1952e469c2d3c8791595049612995cb0e662b843268c1b148608ec5388ab5024a2a5c8a183590b4e19ec565888129a62a122d3cd9515c22b4c2d3887f2b31169ea5d8ad2824b) (q (ReplayFast.packedGroup 6 0x28cc3f08a792cca3b442d890a5094245446838a7c937b333c1868a770fc21e2c53d8671110a19dc53f8d83137a194c1d08d3d0bdd360e51987e10f1629ec338864f13a2257c2f78395150234942508a4b0e4235da4deca190f1629ec6678a330fc229e4b328ed11b0626f27a7c87d14fd360e2d886711b0534f661c8d3d10e126f633b89bd14fd333e1868a770f1629ec1cf874123722a2433b8a7f0e821f8489389bd94fa34143e395088d9f29f468287c50e2615461068550861b1f843c58a7b061a29e439f86cf12d628cc92191272bce29824b5ca19037611343f0822d008e147c53e86270d5630245308f4f13a20e0c525851f14fa2134327873f10d6231c29a84cb1502210c43b942c8d9f1e2c53d89d1069e11341c78a6128da1e2c53d896514660b6422f86cd18650c363c58a7b0b62333c18689650ca625ac36781b492d713e43f096652b8616c45198e410eea1f343e2896b13ce26ac16b8b0d15022c943998c391c1a1c04143839b07cf0754101430d8f1629ec2d884f90fc2286476881bb061a1d04893938b14f90c362d884f90fc225ac4f38a332cca39041b8803f05b206ec08f91fd137a48ac186888b07cd1b3e27c844d0f1629ec76886cf0c46259453e8a33009608ec48d82d914c251b4ad9845e999f13e43f087cb199e5994ae14ccf8d5a16c427c896514323b44667478b8bae19ccae69386836b1abc0da42d78e3e16c416b95890ff21f34474878a90bb2cfc42e870299030dc401f8c8120a247f2b0dc1dd2681585629a85310b22558460b560f8ca6372ab03caff14f1580eb3d8a7cabf7522c5414e018c8a578c74a8ec316763802af3cc0914f9574632a972aab9b21e453f55c990721762688c6391a2157063948f0eab5708841a64bdd8c922f74023873f09da12aaad3c725188556864be83fd0a41566605780acab2b089c01b51ed8d5e47b2ac2c73718023b62a57c7251aa950e61c5864b18a54fce38e8d54a74729b438e8a70a2033a5c9174dff819e2ecc37f84cd098a31ceacc806898a31c04917820101a617c434a91b511051f8e0f9979a8edf15d43df449789b2125a302c4bf2d89167e03d9146893707e403c42c58e3631cc56f82c52dfa3dcc24d8ac3274a167c5398c0b2a8a1f14880459f88522454566887d2b09126e60292b30edd0b16302871b18e62b7c2cf8a450e5a2aa4628849b10ee2b6c3e393f315522b7c43b8adb0f8e0b1463991010f6e12ec203806506fa4d6caa79539293a33c483d84bf112e5db224dc71b0b3e2b7c522872d15521814628801118e62b8c24d887d159a589c3f18a731bfe2b0c5db8a9906fa54e49b187c50e22370c27584e701223ca6942903a8fc72b8c0088b1b0fc6223268bc2010992327a24dc71b0b3e2b7c522872d155218146288c7315b61f1c9f98c7315be2b6c3e382c51b622a6424d8d17172d126e56d8adf286e0df4276849b0e290b169d2937b09da3014594871519d60b140238dff1f4e586430b8595129e04026ffc4ed0e2a30141628ceb08d61dac0818e5d0e021bfc30b8347063e12fc0d380ac98a3004463983af14ba2dd49d2937b09da301438a8ceb058a41ac25f81010c2e2b947d38b9510ee52bc1e88ae28b3f1c6c639859f0e2247dc3b7c7c527e5167e302871b18e60ebc2cf887710fa2b8cb13876f22a637fa3b7c3af0e3621dc571887d2c4e0d3c3b78a2b2d5e37fa3b7c3af0ede21f443b8ae3156e59c450484ed09e6314452e476f90ee2b8c43e976f2a8a0dfc98994ae8b3f1c6c6398adf15b61f1c2cf84ed274a2c6c53995452201167e56f8adb0f8e1c6c639859f28724fca2cfcadf15b61f1c63993f3045a302c03a976f0b3e5e541c58f288c0b1c6c56f876f15525bf43968a450c0a5654605807527465dbc2cf904307164f0c24e8de10ed65e54794d62b1e520d32acad3a518e62b7c53984292b2a5612accd6b301895656561887d122a2b32ac2d0e915b5181656f876f15525bf46398605287229cc56f8adb0f8e2c6c639543995be2aa43968a452dfa1c6c60593a31f76167cb15460590ee21f45718acd2872191c7e68605145550e638d872d148a50e443e8acd10ee2b8c3ee95850c2618442799271034e02b403c86e514b95616ac2927f2d595616040860d8c1a38faa1cc1f304361c043b881da8edf1c6ca1c8adb0ede2b0c5b68e2b180a51660d5927e8edf50e456d887d0e3631cc1d785f9109a5164b388c170ed63a5c3b784cb10ee5b14b828e4d1b864eec113846b01a6555e01b954d82a202b2a2cd43915b621f456686b1109a21dc571871b18e60ebc56f8ad51ee64fdc3c491fb15325164aa2c3852edd50e63ad94390e362b7c321903d192238acb20961898e72b7c543887f11022b6c5668c7329ca2b0aa9fc38b2edd4e8e38d872d00ea1c52639d545150e21fc56d887b15c62b7c639953f2746190caab553f95be54fc55496fd0e5a55329d1cadf150e21ec571887f15b64e8caabd0831551553643f8a4500ea1cdc7dd843f2f29420e3bc9082a74731ccaa28adf150e21ec571887f15b61de496493f72566223433885ef09424e8aa9fc64310f61c6c81e93f72a7d31ce543937b10fe2b6c56f8d47110231caaa2ca87110221fc56d887b15c62b7c0089627195954fe43d8adf15c621fc56d877911023be456655318b622b828b9c83f22e5) (ReplayFast.packedGroup 6 0x20ac4b486370c3a28647ef8a7c90570bcc53d873f14f21ccc54084b10e361544542882b0b8e2c14667496985e629ec33a873f14f21ccc54084b10022072c2ed46cf85e629ec3998a810aa22a140e588bd164519d633a86cf283e29f417990d314f51b3e36786750aa225a469ec64909da12ac811804692d325a454086cf0cea28641798a7b039629e469e8d81149534f62a88a8505e629ec0e59675164738ec54449699a7a54cc59187110d9e34f41cf86750aa226f4024978114320cb41798a7b1496586c3808b3f0ed625a2591c6cf1a7a19d42a889bd14320bcc53d84f3167e07740ff8b229a7b1b3c2a88a850cea26f453c85b105e629ec50c8633065a28cc1da9665007e34f471a857b22fd34f61798b3f03ba19d450c8a7b16474d0452549bd9dfe36341cf80468d9f29dcaf386cf0cea15444de864909da12ac023825b16bd26f633a8a1914ee154454281cb2c0d1b3e33a8a1914ee0cb42a88a8505e6072c43895070c92581a33ac551150a072c33a8a4b2b960e6cb2a8a7d10e229e430c89a88ceb1b3c5448faf0ce925ae8d38f4e8ceb29dc367867515111b3e2a88a8505e629ec0e58d3d2c5e0e8453c8bc10c5e3aaa2a8c5510d9e1ce41798a7b16c623040048a4b10ea2da46a483a1071228649a08a608d9f1ce41798a7b039625ac32a864914324d5c3678a7716c654d24b5c2f314f225ac3268a7d137a2a042a88afb918256724dec0a115120bccba08a7a8aa3028454482f30022072c2a8496b943229e430c896a8b931724706496b8d9e29dc1798a7b0e722d8c52580bb039617746bf84a115024464381961b14c11b3e0508a8905e600440e5844d0aa3053c9a342f38396154452586cf14ee0bcc0508b2285e72a1457d82f3008e25ac3678a771432072c6c1960685e725ac39986cf14ee2bec4de80a1126a29f46048a6124860884b82838d00920bca4b5c6cf0aa225ac5448a4b1a7b29dc0e5975a9a4b1a84715496b92d61b3c53b81df14fa3024530838d12d602845428d250d5125ae2a88d49146625ac4de4d258d9e29dc57d8a190396193cb0349bd8d9e29dc2a88a4b03962c8a4b5cafb14321b3c53b80a1150a47f44b58a788d9f154452586cf014222f443b8a8517622a0c51989bd15f6286436788bd10f229fc3998b7b2082580c53046cf839634943998d3d150a1b3c1cf8f1d13a22ea430c8a791d5729f44d4c5b100c11b3e69e8a851a4a1ccc57d81cb008e360c53c86cf1da216c41c489a89b071ccc32784cb2c291b3e69e8d2514f22a142d88afb1da22864519803f2cca1ccc2a886cf1aeb1914bc9857b24f134f6692873315f6154452588c122323d2476190152082298475594e3069e507cbd34d258aa2292c5448afb15023494542873911823d24761886d2c9241048708a33069e29846af8eab283e0cdc10691092bf53496540855114962a243c4883f0396223257dcafb071e08ec91889d114f22a1453e81cb1c792bee2a8865303962bec5ae83a1118222f461c8a8927ae504257dc5511496072c53b8afb164736d45444afb94ee298433ac8791ae9154633a855112bf25943c5d6550f1915462a8839514ee466c33a8a610f162a14050807715122a0441d814e8f1728640e587e1181229f428f96068aa32744768855113a221bc3228a7d004229e454285b1039601822a8c9d114f2008454285b11da2072c2a88a33183619144af455193a23b4450c867513a229e40108a850b62072c3c588bd0aa21ccc4d4cba912bf018453e478b94ee51b48bd45519502072c2a84675870619d43c585eb13a2008460d96651466072450c84a114f22a1476890188f170e0c4e881c90092286433a8021064a0c9c14f878b0c32257c3a0972924e6326475490b492bf29e454285b1094228ccb3290a48f170e0c1938325053e274460d8c39040a005c186927b09a107261c189d112ca194c80680d1229e012c0a191931b7a03dc23e81c88ceb19d43298afa8ceb0e0c4e88a7900422a140e58a190cea191453e86ab1fb919e61c1834516aa06a4770430d8706089c1864675870600840e58bf718722a042f788990aa32a246928d40881730bc1c1834516aa06a477084f327d249147bf8718861b0d145aa81078352041a0e5c78b14f60c34542812703961544322840a8aa3072c530830d150a0284544878b14f6049c52587390ce221ac2f888c1015e26a453b440b94fa298452580a115121ce4329864f14322cb453b8ec308162a0c2a891088817102c2a894e2881728cc5258a810efe1b6c870951a83970c3454280a1151219dc53f81270e721e2c53d86710396191411d855d0d7e4f3cad48dc283971e2c53d830d150a1ce4b248a77024e292c33896691466072c2fa85ef015e1864329864f14324f5453c41cb861a2a1439c878b14f65924338812701422a2433b8a7f2cd221f4205867512be538c1138679098a194c2f58b2302b2062c0e580ac96471314266895f0e7259a4b2487bb12fa01a42c3829910ce3a6c2a78b23207519e63c58a7b061a2a1439c964914ee29f4338895f024e59a453c8a4b146617c443880af071e286431393d48ceb2a249899644861b19e418686850cea333a33cc6870cf2333eae68a88937b41b4540430d8f1629ec1868a77137a2a2445e9003061a29dc3c58a7b137a2a2445e8b5d143219c443b8a83199e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x40c448051938bfa22146e7969b0c765b826e7cf6d2b52350c7d78103243236b426e80c708820d1c1a683890e1e513c30991210c8a304a2fecb4b0bfa3db4273873b0e221f148c98d051f5d17f65a593e90bfa2c8c4428dcf1b5a4a2ca088f032d3550467b684dd0aa14a2e7b6873b23263ebc44288810e224e7c3e293629b9f22147b692192d3617f459191931f5e4a2c1298dce8bfb3db439d8ceb251617f406183811af517f62fe91931f5e22146d69411068e0e1c1c7969b09c2513aa08d193187a3eba9f4cb4b28224fa2a09c15d078150468c98faf110a4a2c12989ed110a4f54b4d53e989b22d2c8c98faf110a4a2c1298b2327d2373cb4d53e9a3263ebc3138f6d110a48646d684dd018e21343558f39270f22049cf45fda3263ebc442928b04a63db439d938709b213ac27393e91646373cb4d92191b5a03747d788850c4e13740638881273e1a8c2e685fca7d303dcb2391b0a7ab1894713538781ba464c7d788852516094c7b6873b270e03dc591871506822134313885b1c4e4e7cb4d89d123354e1e7b695a91f414dbe6da8677273d464e7b6873b09da33ac9b7810323254dbe442928b09da094c5b686131826192422c969aa5174a2c9598faea5173db4442877526ae0e34b4d838b25162c8a9abc221239a1cec75b8ba303520034ad482b92bca5a3c28d8814902f389c1a78816a6833db41768775110a205438d8755169618ec9a452418d7e1af400644dd9eda1ce4183924109ba513c7b688c1110a0f449ee884d1f5e410460986811b65137692082f9060e3db444293dd109a213c7d78fb709ba1ce49a044dd9826137411d8b22a6832214920830727ba213c7db884d1f5e1914438838f21ca2c8a920cf6d110a0ebc3a993411f5e1b949cf80a70c8a490470053418d5621349a088850cee057c9cf53419eda1d4c41f8775115e2edc3e2944f1182471a99ec84d27b948661c180209997332c59183a12431332e6098f6d0e722d8c665934f138236b2665cf6d110a209c8cd8ccaa4333db490c80211b5a4d3c6da8eab152549ee8d3939ea43348c47b6519b82c6220405393dd018d464ead493c10201459e27984f50206591c080514f83e2460a870c38b03253b86309860f01f22b92750c56f0b7936067b6873d164635242798885069e064c7db95c72d3650fc06180ad1402057454087bd1f0d352627984f52901333e591871b1eda333c07c95a927821c5c10d94a4999f22147db871b199e1a8430b4ccf909e459240bc72f147e2b443c2878713fe260c4e18847110a1aac2398687116622bc46e8415235e3a8475b8fb688e7221423982530c521aac4268f6d0eea22cc45787c50da23c542d28453267a528438d8a9305da2052239c6291c4d11963c3877f2be1094e9bc834f1b0235241298901199e3b84b4d83611f6e317cad48465065e2e5c91d83451f5e003411391b109e21c44ad2871b267a2d2a232d3791b02094c4808ee12d360d847db8d49199e317cad4834f0eea4a14239866b16961cbc232914d182618d49a444658426119440b44739a92094c4808ee12d360d847db8ccf250a4de46c08c5f2b520d3c3ba846908e645348a790e10e765b72870cc1315ce4384480514f84a63604667834f12023b84b4d83611f6e3524234914d182603ec941861318621864870cb4b0e5e46b285dc4c70be540ee35d92189f5f2afc3bf8abc9dc3333c1a7802126f1333e12989011a920d3c9bc8dad06da3aacb4d4c1395661dfc5584b4b954a1dfc55142539a9236041a793792d8e2b5c5238c1314be511c1b6969b231a230455582530e4e2d2c55c4c13948e0d3c9bc8c131f6e0d846674c139a9236041a7937900425a6c8e98c131dc211a48a693989dc3474c19793fb2691304e9bc834f1b023524010969b23a64fdc7708f4f18253dfe21d843d00193d3e942832e9dc33b849bc8f4f010256a27a7d3790eea19aa609cac527f6304a770caab26f20d3c56b802129425a6a6a4c34f26f23b845238a9b06e60d946a44ee1869e4de44808f4f1dc22a4a7a7c901069e4de43bf8a951dc30dcc1b2969b004236b2768c0d10ca6464c8b34d819b0224045918371289e3604591890106ee5a6c1a793791d57230480a4dadabb6295a6c0c34f26f2291c516836b06ee352652f8ccf80425a6a591ca270efe2892335c73b0b7220420d1c3e9175a0df421a8c0d068a068c1e082bd03b25c2462041a38cd6068c009466b8cd6068c0b34b059566554c564482b8f5e4c02367c57309a11ade3148a7c8ceb1cf41768e2f10290bce35b84231165072e3ba88a8818f154417980110396031ca0995cd0d9e0bcc33a8a61105627b4330838321751b3e330867514c220ac4f68a190e7e21c48dc864914ee3f4436749ed871e2e72367c2f314f6072c6c440c7905619d4530855105e629ec0e5809514321b3c0638a4b13da256453f49ed90f21b3e415867514c2025450c855105e629ec0e589e7135618cc4b5864914fa4d5c42686ab0da62f4c15989ed21921b3a4b5c73f1b5a40024b4c38d166920ae2a88a8505e600440e5882b151225a42a88a8514f20bcc8b48a7a92d329fc43e9420905715445428a7905e629ec0e5887926dd031e04a87332a520e0c8a997af2a72011c06346cf8376249a33ac67514ee107c427855112d6547a33ac6750d9e1cfc53c82f314f6) (ReplayFast.packedGroup 6 0x1c6c1a788651c122a627d7c5f10bea186426684cb1e862a2c19288a906520d3c43381ff15322f8451a4fa9964208041948b2104021a545d985ed0e093dee5b68e2b09da2b960d58ae4986328c4532828914c5016e03387b500b52546618864b01f236ac307426184c2292452695b312a2292450a80e714ba29347088f7a92a3294c1308a5d145e292452695b31f521f142888a1524ea293c6538fae84c329244278fb704c2254452a4ff7909e02727dbc011074a28545248a4d0a2228bc6048a530c8a172c7d7d17b14b53ea62888b369ef7528cb544f6d95963ea49744f57a25e2b220f7c21b03dd3d1e0fe826c9afb35f48eb94689e834214a6f84d10be53cee3968d509e7320c4a3a82f714dd374616394329b5b468c5454d8194de41b45384cdb8cf62eda112d4e319b6020c03f82252cda5bb424c906a99b7413ca7140b38cf602ca2aeca5714b61e249eb83af19b61574bab884f27b9336e52e884727b9157611d8a570f12031ca558f57071219c433b92b914aa157432286bd279e3dfc91d4ccfa7ae2d2c06391d51996256c99e8a5299973fdca7b4c138e82302a5a5c0d524a52bf65268f2700012a0e6d880c6936b2e2c364ca6d14de1b2446087391762400c5d08a3114ca2924393948a8d9329b441d86c915fa26d45414b238d4249124dac9b515fb22140108afc936b0e6452489b514c52a0e0a783a48d9311cc3648a83231a298cabe810f07362c5479e4a838d9229b4087847314ca48c41d083a30736298c5188f3d0e4e4512504cb15149126d62398b1492a3027433546b38b9a1acc07285fe92730e5c877442388463d020a1c0c32362050a480c38b18a5205e1c0914c8fdb06ec4da41eb8ea63894af181ea8cfb191470545e3818a050a2a8c64b008a5b6c6b981c320b63f2c00644dd8cfa3d1a239c5e3110a15447db84dd0f8a11ccb4d8b1b0cd7220406345e3910a4e7c335944f0fda2c8c44284732d363db446087390aa23edc2f190412cf63eba2f1c88508e65a6c7b6873916c636b42a88fb706aa0bdc8ee8c13199602ec33d85c723a21ba42f147ed910a11ccb4d8f6d0e724e7c335944f118213743e2964b26c63eba335c8850aa23edc26e884f12a1137644284732d3615447db8f6d09ba2304a27927b1eda2214239969b0e7219ac26e88c1289e15447db87ed164630247d7864510e20d6c0dd8f7b02be0e940a7888908b91fb644284732d3619ac7b684dd0aa22304a278fb7109e1ce44b2814507364f7406391a7270d19ae44284732d363db426e88c10022304c0b191aa89bb22142a88fb7109e3db4239969b0e721dd440885a509ba031c3358675233650747b6888508e65a6c39c87ed1b5a40541d08db5289d19d63298bfa8cd72c8c33a866a8eff0e9480a4675910a15447db84732d3643048018faf21e6304a335c885169618f490d93868bfb0d5450444dd910a3db4239969b0e7215447db84dd1b5a2d8c3f6944f1a1a2c8a239c473289e22142a88fb71ba23db431f86250c6218ec79d8b231f5e304c5a594a72b5111ce33584730c7e1894318863b16463ebc60994a7169511ce4428f6d0cd602043bf85511f6e389c239825306c62d2c10b8b2288e722147b684730cd620cc2a88fb72942389c621943f102e0d3c12983631f5e333c6c0870f229d11ce335877f0aa23db43ba888512024e7c23986710d02304c44085fd15063ebc35f93c11c562d2c9458675127219ba239c88512024e7c79d8e270cd602043bf88850aa23edc7b6877504a60d8c1768b23102a070c10b8e2f0b7a2d2c2b78473263e4db47d786bf278206bc49cce131401240679d877f110a3db43ba8e2704a60bb48b3466b8efe15447b68775110a56a466d939f0cee3ce42fe919312724dbc7d7890108e636b45a585b90cd6473440a934108fe2d14620536fa32624e47b6877f18ad464e7b695a90eea1dfc79d888519b64e7c1729167902a42462d2921a9e773db4312863b1f5e329c5a54f39910a15447db8cdb12ae4e7a66dc77f0aa222042fe8a831f5e336c5a5928b1eda56a438884f5124a003266dc5510eea3db43bf88810bfa2a0c7d788851f6e10a4ad4884709da1c5c1068cdb04a62f8a66dd5a905da5a3c40a85b912712a0e4428b771f6d24064428fb706ae4f523bfcf6d110a1cf4129871b134917f6541877f1501154644285fd19b6240412985512325373e4268f3a8aa33db439c8dcf0e223db490c8cdb0aa23ebc442884d0bfa136435593dd0c463ce49c380c699b7373c65d8f6c8aa3154466d8103069a088448083470bfa3db4442909124320e246d6944f09ba031c440936ea123040c1a3834f27d1336e2a88cdb0bfa3db44428e71069a0d148b3834f0e721cf4b4d909112014fa644291928aa34fa466d9283110a13d4a1089390882373c2fe84f91eda507c11083c70aa22312a0fccdb09ea508449c84410206507aa10cdcf04521c4c9f4cf6d110a1cf49f487392d35507e1a4834f0bfa3db444296bd2d36154690c855109ba36b2a08c3430e31336e7b68dcf110a504466d969aa82322147b68dcf2822094c48090910bf9504639e82210e2d4fa62fe928b910a4fa28c9d0912d35373e4428f6d1b9e5a6cad48d431f5e040c2fe928b289e464c6d68c0327d324041299090a51717f44428dcf2d3618ec9fb8f6d2b52350c7d78103253a)) (q (ReplayFast.packedGroup 6 0x17349da4007800e0b4c11186b5217a22f45ae87eb1f364ba23f5c2d30446001c35a90bd117a2d7443c850b0e7e58dc39990bf0e822d943e387eb157e2134358862b17960e2443d81e721da210c8ff4bcb957e22f45ae93b48fd7001c35a90bd05a6088c39990bf0c8a2dcc4ce8a6f21da213c42187ea96cb0b4c11180070d6a42f439990bf0e822b6406a86db16ca19145b9899d21da210c79c4b658e7e58dc003873310f2142c16982230d6a42f43a08a430c7a00fc85f8ad90f9e1f4406a89cb117a2d7438d8ac117960e240f390ed03d20dac12586b316c92f2e003887917951ad635a87c701aa001c43c850b20e321ec69580c68d6b1cfc35a884f115621345378abf047656da827cb79018d1ad63a0844d05a6088c00388790e7e1ccc85f804b21e23b4487688430d690b4e00388790a161cfc41088270b8e1734b0b82d3157e1fac8788cc9847611d23f5c6450e82267435ac87b23fd0b4e00388790a16171cb0b85cd105e209c39f96370e6642fc3a0871b0f8e1f443e789cb1316281c9748a43158200fc32287eb21da07a41b5824704960b4c85e8b7314e231f4107928c85a71a9c31e82d30d6a55fc83847eb800e21e428585c72c2e173456086a70c8a209c43d80c7133a242a285cacb0f8e2b22111d6170a161cfc0038879109e0354455884d0f8e2afc5648aa514de08ec1118f9a8a17585c8a290ed19921d04520873f154a430c513803f0c6e1ccc85f84b1000e2b6438d87c50a1e142c3f584d90e32413c106835f06e2091453790bd03ba0ffc68d4cc9ac2e004439990bf0e7e001c3e392e9154e18dc66450f195921a9cb2d50c3800e21ec0638879024a1f1c56490c31a5642f2861c73f024a1f1c00388791592043c45e90f121854516b0b80110e661cfc3a08007060e451443d87330e824fd28a2c1252c7543c662e8d589b1f19ccb8b4cfdadce298a5e5d2e915962b04b3d8a7090d32a9c5528a37154600d42058a4e90c7194cb3f80c5027d102e36d951a83cf2f2c66b81b7887a02e208fc03f0c7a15ea003c7331b1e42fc431947310761b6c3dc800726f21d0439f871b0f8e1f443e789cb1316281c9748aa7148600fc4348ac1291614147c48cfd14b6079c2588ab50c8a17cc205863d015e29c41af8f23023e23a40db88dc90d3218c3e38d8f10d222045424d41a916141452d81dd1de921a643187c70e7e2a9c2fc80d5140e262c4e587cf0e6642fca3986db0e364cd467e893d1165218e56c8d8f0f961f3439990bf15ba20ec3a0873f154a280c4c389c70f72001c9bc8c5d1a8219c4a059151157e17bc355862310d2218c3298f9b2b6e42f444783c30dae23f40d882872f65363e39993791b1e2b74568883b1f2222326c7d4730e661f1c56590bf1076363a847cac720da2952768c39b1da1199e36d86ed2916077468d90ec881721e41c187b902be21c44378007118e17bca59868d26d601e42f7838310e24494333969d081511be2378f0e876b1ccc1da507b8f8a13cc8154f6d92d2134e2cd84d31d1d3cce39986fe89a7191444080c7110a00443268649112222341e1877510fa3a1c6b0937909a6258439991bf0dfd3bde3bc8e849d1f3bdc3228e8f155d3bde30c86451e662ad44798ef71ed93cce30c86450c92193479985b124353cce54e8a1d212e23cc5278ef7815e3bdc4b04e8f8b361934324908f0c3228f45658aa10e5a16c485288850c8a0964250859b0c8a004439995868b37221432290f128c241eca0587c71d1e3cca269c38909a60204081938e89a70e2405c84d31efe48ec00644d38712220404186bd09ea185c8f7925b09a650442cd866f02f2343c1fe896089a70e24440940509a61cccb5593e49e673ccc44080c71636337a83dc64520f543c63228f33024e19244fc8881018e3a3c0088ff719bd27e67998881018e19c43a08e4919be43c443e815f252a315c83390eb10fa057c492874118ae00349208e5f278227e4500824d0cde20543d68478a1e322147998881018e392466f8429109e518483d90e9281541ee43e8f329d1f1914324864d1c9241ec34086451e66392451c86491b26486455a872d2dc621f4a0596171d1d41ee3408a39143e3ccc44080c71b260044528809d20f621f4a0590f101aa5b8cb0b872d1d1d43c688c90e5151941ee3408a39143e29441b58885283a2204a8e4fc1870e3f0456090319b3a41dc2ce8f7f20c13f066578aa7024a2b7c3148fc12062290a6d6c7431931335e1ff907b06451ad617988e9235e1ad2666cc4b1865044606382f9107e0c1c54b92e9069e03540009173071a29c466b8111199935f61938201177a0c92468c833106a20e454d8a931f5e2932154d0a5032f143425084d91eca35f42f9416f860e3c9c4278a631c9228d40f4823b008e4c3450d8829104e26bc4b789eb0fc2028439c8a9b1b5a546454686450b9620045458727007e4644106824b22120aa454a816f13aa1a1c34288d082df18f4a8883e1032e0b7c356816e90032db427685330682200438b4dada18241046d650efa0d61c0c37f81d50ff63832827c7c50fd624fc38c4faf9f5e3ea659084051f513ebe7d7901597663ede069840721e13ebe7d780d114363edc2f787050dfe07fc1908a352c6a22a454c928915161d1c4644fb79f5e034450d80d3099a132c7a18069151622a410087b70646) (q (ReplayFast.packedGroup 6 0xe92485c1ab210a4a4a479c6451ad122b632292450c2606ac7a046b59f92031a359ca8b234e2992096c4ed23d6586409696412911199e5b386672b36231a333cb67138a231c1cf80471b0504d63a584cb175204d48b04609917a0e541ff8485091a067c23681c68577304c64c82bb2d11180e04193c28bfb0e2487d962509ce3dfc91d8345068e5654006455f958e2894b3d8a6c8a1732b456444d3958a2ab471d8abc88eb2af44218a5287c72a7c5108d39151d0f86311940884871cb4121425f871e0512111c70303aa41aa10ac3a1178105ce4638b68822305cc97480d501222b8443c850b022229c410a82231582039c6f6422382e60244570800710f2142c11196170d4e470406a8125121659d47ff422382e6024457088790a16001c353811101aa410445e9490842b05cc9748125000e18cc31e86272c2e2a9c5609127008e147a088c00702e602445708b7d10f2142c06a887b2072031a048c1112c2e05cc974809121da02ec0928007042a088c538825f1102142c33d8d53158234f49f5963684bf4ba42fe80c684470444b0b817325d2024487680bb110a03543e282231bd25064b82861902be097a111c21507120444b0b817325d2024487680bb1102142c111861911e5088e0038870842b0444b0b817325d2024487690bd2a1a0f6c5428881225e142a048c1730f8a024453882151c1a083411190bd07c222048d3850a87c34ba4538835b28e20354b2e42238f8a001c10a8e0d02e602440888125072a54e48a9822b00fe58f416180b909060f0c79a421582e64ba40488a71042a2b0407381112c2e1884111888110b6142a111cbdb018d08560b990bf0222585c00892e9024a2f74b1b8637096208540af83990d52142c2cd8904842b42fc088961702e604945ee963709622b6436d888526f2004463b86ea8123001c61780911c92134a048c1110122001c1c1817301aa04943e28ac1061a085438b8221130108560b981111582585c26c8db68123001c44297b90f8a001c6e183832a7230bca90811102e6049410a8223286a11a45cb8101006e024432c422381aa4c2c5cb8415067e303c56042158f8a40ac0b9812520f6139c32c4111910a05cc06a92e9024a001c3e28111217a085456093350c4e088c1ca83e114e20c34bb283e3205646cc917820109b21bf4af786030bea037403c84f1271d0f8e0b98125044608540038111217a0e541f08a71061a27440248ba11d52290c438888515b21ee49bc90bf1b2a4a0463b866700f235041fd8b1111050f860b992e91582189c99a80070f8a3c5c4c6422382e6001c97480d5022242f410a8ac1266a43b41118a7107c2274441f86270f8a0f8c26c86031b9e03745658c0d24a65c140af43e382e62b6400387c50e2e40ac11090bf18ee522c52142238c4e1f141aa822287c34ba431380d50f8a0d3c1c48a710447039c5a490b90c0508560038111217a05cc56c92e9140e262c4e58ba9069e0e241ca8a7121da0bdc63e88de82232214003844d042a0444876844d110a05cc00386451582231c604952114e10446226888502e6001c1839383118e2204088886c842b231c4354173800e08540b982232c2e0514329886b05a70e8446342238f8e001c1f08abf044621c43e3821515ba0b4c1f08abf02e6088c1f18a4107420e3c85e947b29d10f8e0038c5521d90f863e382d31482175c0b9821515ba001cae5864d047643b45379327217a0e84a588c391c7642fa169c173000e0e8c5e081730bae1f1c10a8add157e088cafa937902be2c12111c5d702e61f1c10a86190caa58dca5889a882e71f1c10a8add05a643b47cd87cb0f9a05ccb0b94b10c6647b46d9822307c60f843c78b268447554c6e0866b159105ce16990ed1f361f1c10a8add130e271c3e682231482011c1b5847526f242fc39081e91e6e281406383e307c205cc552851f157e1aac313855f11023e420b9c7c71406261c4e387cb0f9a23f435788ad11561aac0b944758f8e29043e2902b1b061364b1b8c5d0c7a1cb47c0422385a643b47cd8223217a1f1c10a8add1406261c4e387cb0f9a001c1cf912713a22afcb1b86ab13c223f2169cf9b044642f43e3821515ba001c3e2839510e2186423a8c5d05a6290490d8ac902be37e481581ff0932167c59f4475800e088c85e839510e218643e382150c92193c55f80112c2e52c420dc6ab0c110b4e7cd96370e5a00fc16942d58e5a0b543c88d1285a71f1c62e9637000e3e6c11190bd072a21c430c87c504873c5c28642238f8e0854003844d118e088c520824321da5484a3d917a84871f1c1118a41042a106c56e4223842a113446387c715ba001c116972921da4484b0b904110da2afc6048c26842b1f1c3e28879044611d460980070f8e21e411190bd05a61ad47cd8475065a142c3538a03138e1f2c3e68a41008e0b641b88b650a3e193c55f8c2f109a189c8768d83217e1c840f485cd13ba090c359821496cb1f1c7cd96370c7a56e235ac8790a16001c16986a7044642f43e38145071e51fa169c22310f2142c3e3961705a619cc35a8abf08ea27b48ca96368fd713646e746b590f20b4c11187c719910b4e43c850b2c2e088c85e87c71f365344905422390f2142c3e38007237259d41d090ed1f36088c84b96168447001c45e8b7b10d618648dc83a110f2142c8208fd1157e) (ReplayFast.packedGroup 6 0x8b4037806d00d60144026804f13722d3caf882070416075403382a11fe6281c3ea8bd50e2d3fce43b8a0f05ba023404787890e4242cc38948f78f32159c47b4b4f845a26e44ef82dd169e3fcc47b8a069fe7277c11689b9169e21dc50782dd011a023c7f98a0b1e66088c3ba87130f8a1fd25a7c1dd0dfa21dc50782dd0ace281c7f98a0b011e21f44fd8b4f069e30e430c921a9fff213c8a04b4f90fe2d3c4f34ff3907e24fe1b685d88acf1f5443e87730ace404c7cc451593be0db47f942dd90ee24fc027805100d601b4037804d05ba57c438d808d141e145450587390e7e281c7ff89ee8a2b0dcc1bb836d13d6275c4ef85150c7618c431289ef13e6421697789f6927f08b48428a0b0e7e27bc025893f2172430c481c62f0c7a188c4f989d7120627da861c619133a18bc31e89f31da2275a85cc22d05ba1c6cb6c493f8e360234044893f210a282c39f8739140e013c028806b00da01bc02682dd2be21c6c7f889ef011a022404790f90a1a1ba426c871921671f143f95085809e0144035806d00de013416e88d92be12d4627987190c1e5164309454593e603444eb42dd8e6a1ccc505871b05ba277c1b68b5113de18ec50542dd8e66282c39a89ef05ba18ec2a242dd8e66282c1bb82dd13ad15165f08a0a85bb42143998a0b069e0dcc1b089eb13c6461462f90b30e16089c11482dd001a0c9c192820107d2084c13ec27d0a8a1dca859c71924fe0d2216ec70b044e08a4061800d0a961dcc43f830905ba019c9ad50858e6a27bc399871b09b2282c31d8089011e143283dcacf1b9e2b1281cc3911881228e1d180d1229a473c89285f32f3a228a7ffc7891a252e3e0b188c72e5108261cf88c105da1d4c5c784fd04e607541044ff9a6f60e141109182961f273c4c78b0e9f371d248e34f91899a550a7c0d641254d3c761cf8f1c9eaf1cf48e34f558c9e3baa352c5ed0bce35f22d4c5a90d4a1b427a0ce2b16da06ac0824c138c864b5c26d85f31eca011c03c806909ca304a79ccfa9241d3cde45491131e6b034c5d94bc589963ea42fa80d317662f144544f2f86d23c3a78bd23b24c60d1a5e1ca3d14aa2f0c53f4f09818a17ca758c29f030a01a25ecc5fd118e43042fe8bd90e7e5ee25eccbd9283a17f42b880111ade501c43f8e0da6f250ec4aa952297b317f4463873f21825ee45ec8de990fa044269ccd39115d350643f81109a43035445745fd8e7e17f268dc395117a574430488cd87fe335c19180b900fe496a2fec3951b1623342b885fc968f3dfca0245fd872a21c432a86192cea362c0088b470f8a1c4438985130a2e34842fe866d10fa3ab40578fd1283a21fc45980c71e5e10a469f8a68968f2d945a348cd822215c4b3a83952c5e2e8402388cd1102031c68d86a116360734186940525022e147bf846902f22d54275832321364b4417a866e9a3704445a3c8af116a3ab458cc415280923362b89379002250744468f088ae314946a083951dfe2c6408988cd022215c4acb4b198e96350429283952a723bfc08988cd2166044444080c70ae245fc26c8ead163236dc51c8a1f28c62d1c5334b19963229a22b8c74b072a46cc1008d1b2eda17f42b887be9a83044c46690b3008e00446f488811a82031c04e91d51696213452992af157d37a608988cd2166011c6a08fd1025a26347fc8113119a42cc0238d411e1204444c69363246a2afc3bc9422931b0444a7848cd919a14944c681130e960044240887f23a9233629288cd131b1d2c1ca9539187237a48bf84e70a262634bb64de98e960e548d982011872346cbb685fd0a2e55843ed902a9a371d2c1ca9539099212fc109806919e22582466c5250e960044b17848110fe031c04e884d1ff6294c51d88cd144126f604e8c548a4b044c29288c7209514964de85250226004468d81111c1a22046f48f091d62296c5298a5529ca2962784cacf15c22b14a728adc9d633ac47848f5515953c2678b8f0929f93c5e78b8ab329ca2aba78bc3db256a3d5a758caad151e3f9455d4de9909a48d47938de91589383608880c723aa2d2c57e8db1109a37a652992b5157d346e43e85250226004443f80c723aa2d2c57e84191a3603f40008cdb14a9346e4268a5329d228ea292c9bd008e044c3a597b91a36044429288811a82031c7568eb08a4b346c4de80470a4a35063a591ea8a4b044c3a597b91d5a346c08885251a7322c499481be8a4b346c089874b2f72149268dc74b02265ee44de80471b1a21f462a8ead1fa23aba62ec4c90a6926f6859811390f6044a096cab515663fec6a3411398ba1d2c00880c710ee044c09688bd16f602744de8eac825b004462e80c710ee044c023809d109a363400894ff15f9044e04e80950e963ab4096811298bb21e43a5887b10ee1edcbd784071a72346c3808323072a51b444b886b0c92317269cc74b0f6e5ebc0329527008e5ed443d874b0f6e21dc0fc97af080e549c678943512c251b462e80471b1933260068cad9c7e553262ed2d51d5a535262ac87f018d309e1069798982715bc2964c0f8f7648ba5edc73922112f2e3c481e910860dac8d286ed1aee0b54789882d0dbe12bc47083150162234a5b2c87d1fa12c4611194e2960b03446be49dda8da5a1a4d4cbb7018d26363d18e97042633c4a1a498b9b7e031a4c3c395118d260661c80771ad2)))) (q (q (ReplayFast.packedGroup 6 0x14344f74903800e276c38e958513fd225643b8a028fe70ffc9ac451580223c3a230c8770221091632990771b520684b3f4241870646ca105c4c51e71003e25e85ee800f013c028806b00da01bc026800f2be2001c50587250a2a003c0038a0b009e0144035806d00de0134af88725106a3c3c1b9908513d5001e027805100d601b4037804d001e57c400381dd04163fc43908727140e27bc0508a0f048239ac80189f7169e27ca120c0a1141e23044ca89eb1706277a105c04f00de0144036804d00d6082c593800f2be2023404782410e361ce450381110eee1fca120c34f009e0144035806d00de013400795f1048a1c8411b8a07048200844ef4245800e07740468089048a08341a788710c32003c1168089011e1c54b0484d90a1a27bc4e88b9d13ae0dac1af837113be278c5a389ea801f082c00789ef112a282c2308a0702221cb48044461912a282c230807713be0d3c1b29207118227aa230c0a1141e092403b89df0142283c6b489eb07b6118244ac00f13de1cbc027806f00a201b4026806b04162c9c44a8a070f8e402244ac00f13de1cbc00381dd1fe21cc4003834f06da0d841b9837713be278c4f589d7040207e462f8c9f2b52325c3d6871112521bfc19284990185003e1168007001e240c4da87351f421c54ad487d9168a2d244fb8895001e08b40038903136a1cd438a8fa12b521f645a28b4913ee2e545054ce9a9ba080a5cac6ab277d2d26045808f02062e545948b592ef627ec4f986a1224526d639a902b1a8612044fb490383ba08b44818a0b277215c2481ca070e6a1cac04680890e2a0834122400f845a13ac0078a07136a15c44818a0a936b003c503820b011a023c4838775136a363450549b5801e281c2758903800e0774395808d01123fc4122834f06c20dcc10689e313d63dfc1a2400f89da27dc2738735000e08b40078a0b00ee4ee46a187130446075437e8e0f2dbe080a007c00f09da27dc44ad2c90c3209ea007c4ed13ee13644f9800f141e187c42388792d7227ea007c0072116139c5a489df040207e40348cf108b20d3c1b9832507fa27aa003c04f00de0144036804d00d6082c593889513be001c5058903141e003c4da89fe96930db422c49b5800e282c44a89df06da20e44818a0f0bb2281c3988703136a1cbc4f784cb08b227ca4dac007141622544ef836d120626945074903912a277c0038a0b08ca281c1b6804f00de0144036804d00d63f0caf881e90e4a3fc2232c839127d001e0038a0f0142281c1058902800f082c44a89df009e01bc028806d009a01ac5938089011611945c189eb000e26d45a487391182592c82090c113ae27ccae78e669693082c046808f1f9126d610589f7136a1ce485949b58416277c027806f00a201b4026806b164e11945c189eb13ee2d3c4f98007011a023cbba89d70c4e2d247e48089011633a44da4b4993ee277c1058b8313d62d3c4f9977513ae001c11687030996538c10690b32c92278c0738851169142ce027806f00a201b4026806b164e341c5034fc9940e363608887f4800f082c5c189eb069e0d4c1b589e313ae08ec4fb8b4f13e65dd491880071a092d3e30d8b4e97070f6c1b2846088cb01bc036806b00a201343ba8b8308c9225644a8a0b0416240c50380a1132a283a481c04f00de0144036804d00d62c9c3f08111011a023c3fa90090eea1ddc38d870113fd2256027805100d601b4037804d1b1a57c44818a0f10662254ad34d8d9206283c44a92252e6a46ca481cd8d112a013c037805100da013403589031a0257c26c6c34f06e60c8c1ff89ea920721845b78be10e5600444f7960d140d225644a83731205225644a901313d6363406893b09b1b214c037806d00d60144026804f24ba375caf845458c6a19042a24903a02627aa44ac853011a225438d872b0e4a1cbc50389ff13de49748d9870121160e4c1c087ab1b4227ac4f18a0f1f92279a44ac9a5141e0ca41e183ff08c227aa16ec4731119082e43b8a0f05ba082c48188951b1a282c41990859886404e318863b0c7e18944f989ef210a275a6c6c39510e2092630c8fef04921aac2cd89f6912b22548098a0a912b240c16e88770416283c39587250e5e281c4ff89ef0f32422c8c7973d193e27dc44a89d6920721dc50789eb1206282c41983731b1a27fc2ec8a070f323c3c39789ef231e4c044fb884b13e536364818a0b1bae27aa481c8770416283c046806f00da01ac028804d011e013c4ca8a072026240c86595f0920721dc507820b132a281c4f5822d1b1a27bc025890313e63b444eb8aff0cee21f44fd4903845a21dc507820b1b1a012c4f78903169d36364ca8d8ca02721dc507820b132a281c11687210e5a27fc4f78d8dacaa275c0238d8d13ee189c9dc8ff393e62d3e3408248932b01bc036806b00a20134027814f00ee20ecaf8420b90ee283c046806f00da01ac028804d011e013c5a78a07041657c43c487210ff1082e5a78a0710ee283c4ef883f041624fc505420b969e281c10582dd011a023c4ca87010f8a1dd43fa4995969e281c10589df10ee283c16e822d011a023c380877510fe279c8a0884d0ff227dc396899513dd2d3e10589df00de01b40358051009a013c85395f105ba09041069108848307a40468089048209141b2836d06d61c9c4f58a0b13ae46344f7420b85ba) (ReplayFast.packedGroup 6 0x2b144868a7515722144812403b90761a247f54007800e276c01d8a0b0e820134507804f13be09245c0404f8076282c00389db009e278ca0c804d0492283a027c04d141e001c4ed803b1416013c4f5839f04921aa2027c04d141e022c20f83511839013601d8a0b0142022400389db0e8246e4027804d13e5013e4f5800713b600ec505874112ca449c4e889f70092302415d89e2809b001c4ed803b1416022435486190116023c118800713b600ec50586a90c320284503806f00da01ac028804d009e24d476795f113de12c438f90f88113001c4ed803b14160234045834f073e0e344f5827b13c500ee027805100d601b4037804d011257c441a803b036e37944f941b7809e0144035806d00de013404495f1036e1c8c4f78835132a27dc276871b0c863b849ed87c8836f013c028806b00da01bc02680892be220d412e40898112117c503803b000e276cb9c89df107206dcae089ee836f001c4ed80892e72277c48389f3036e42744eb41b7800e276c044973913be20e444a8908811300ec04489df10722dbc22f8a070a8a1ca44f78619036e275c44a89f70c3e240a44ac4ed12a1151604489df1072097601d8f0e836f001c4ed874f0c3218e481e89f28113214c00389db011227ac1c881b70f9209744f780ab24b9097600389db03fe151419341b7800e276c04489eb072207fc0088833064e3cd45074089811208340db89e30076211c12e8e8113cd097600389db04ba27cc39b96af1ad6275a12ec00713b609742ba8df884bb001c4ed81ff198a275c22f8a07011236848dd80d304ba2ecc3818a0f099620cc4f786411965117e480800713b61d2422f88bf141e20cc4fd899513e627dc4da92c513dd117e01d845f141e20cc4ca89f7114a1eec4fd89f3112a27fe321976893f700ec22c48a5800e276c176845f141e20cc4ff899513ee1d240448cf7238e0adc40d9543179e229492090ab24ee27ea452cc71179a31bc4eb82130c7e22924ffc00713b61d2401d87ad103616ec44ad4cb13dd117e00389db0e921eac8548c970112001c4ed82ed19ee471c5e790a92a86261444a8c6f2156265463889f684f7107c22f4089800e276c045808f01121aac4ca8011106620e441a94f5141e277c4ff89d703fe034457c408984f627bc31d803b000e276c044808b13ee280c0088833107220d450789df13fe07fc7d492e113ae489c57ccfa90bea13347a18328940709ec4f789b58c761f224cac6250f9109ee00389db16be27dc312827a921327dc01d8b6f10961864481d2c913e524064f581b713c600ec20f93d0912b001c4ed8011107220d44ef89ff0e9e2be20dbc895000e276c0db86190c7e18ec31289d713de24044fb41b7836e229645289de912b06dc4ef8839112a1f22452c8390f91225600389db0c4a18ec31889f713de27cc9ed80fb230e2d6483b859d1efd1f2601d8b6e836f06dc01d88610e36001c4ed837f036e00ec5b7883522a627fa238c37f2aed06de9ed81b70c4a27da0dbc619000e276c1bf90130c7611c201dc00713b60d3c01d89eb06ea0d744eb89e3036e1864312863b13ee11c662989ee836f022c04781b704634e2c4fb41b7800e276c01d89eb06ba278c1ba89d706d2277c11091e280770d3c00389db00de01b40358051009a013c01d8a070462283c0db84710f92278c1ab836313be275c45295552be11f2648189088aa307fc3f94471800e276c30c863f0c4a404c31d89d713ee277c4f78357008a278c6b980fb20b62c1c0e187c90b3a0032118c03b140e0d3c00389db0462277c1b7835713ae278c48193430c32189431d863113ee27bc4f980fb18b62c1c02284e50bc508c600389db0076281c809847713fe07fc1a793430e3646ca0dbc03b140e0d3c0db89df07fe0c8c1188894836f06dc00389db06de0d5c4eb89e3136a3fbc30c86250c7627dc4f780fb230e11c458441b78076281c1a7806f00da01ac028804d009e06dc4f1835713be0ffc43b8b27064608c600389db00de01b40358051009a013c0ee81ff046257c20dbc34f0aa2275c1b789df07fe12140db848c8aa3022c04789b50aa227dc31286d69213265480445518076281c2a8907720b60044325922d13dd15461a79061000e276c07d87c924823c844fd403b8076277c1b789d706ae278c4848a0f0aa226d6353887913f5242601d89df06ae278c1b789d710720d3c4da86ab121227dc4f98def0d0232fc4f349b58076277c1b789d706ae278c2a8cfef000e276c31d85510eaa27ba2a8c00713b6189431d89f70aa227ba484c6a10d56242201dc00713b60bb41a7803b13ae0d8c4f182212e421cf464c91cd009100ee809800713b60bb41a7803b13c6280c50787f32a9e0ffc68588bf18c207ec06889911efe327c00885b71369280e00389db015627bc8098a0300ca2d1c9a14a03800e276c809807d1fe500ee501800713b602ac4f79013069e0cb45a482130076283c9a18723168e27fc0ff852080770bb445f8c61091a4d2c0e281c30b7a00ec4c892909693280c196800713b602ac4f7901305da0d3c0328b472686283c1ff88bf0f621214246949b2696070c2b7929100752d1e00389db0e361c8c4ff87bb228d280e00389db015627bc037806d00d60144026804f1d7a5284af849b5a05e206a4cac7c5000e276c044808f04421c6460584d90e86)) (q (ReplayFast.packedGroup 6 0x211c43c8f1f137d19064e1811b135e1a2425289cf0c8222944cf837706da0d844cd89a31dca269a452c4a5139e20d442388a512f2266c4b989b713460d5c4d390e1121226ea4dbc689023626bc96f9455046221e44dd89ab134e59844df4979894a273c1b1836f134e08c44d14641938612944e788470c82268c4bc912892e712944e7862512e525e625289cf12f218fc312863b133626ec59489b292f312944e7883512f242dc4cf4979894a273c41a811b135e2294aa24641894a273c016802f12f2266c31f8e4f023626bc25289cf108e00c4017954f134e0cdc17f864092f3046c4d783ff08ae1a2208dc4a5139e046c4d38031005e107c9064973937618ec3e489b2823712944e789b71376046c31d863f13662ca44cd411b8236267c016802f12f225cc4cd4979894a273c4db89bb0236267c1b98b2912f126de25289cf108e1894484497997c226ca4b5c4a517c2273a08dc96b0e6e046c4cd838b21c2454c4dd89a3094a13844e7411b92d612944e7837512f218b434484a5139e311408d89a292f312944e7837513762cd41bf89a3107253824b5c4a5139e270c4b589b30e4620d44bc8c031e5e268a4bcc4a5139e25ac4d98723106a26dc4bc899a936f12944e780fb132b318c4dd496b894a273c41a82210e864acc4b584eb132a266c1c58bf51e2d26564dd84a5139e0dd46e6496b8e862c0a344c4a5139e00444db8689133618e44b58d2f135d25ae4ca899f13de270c39b896a93df27bc4e589b7094a273c344899b0c7227ce00891a093df26dc25289cf0d12266c31c8995133e004439e896b138642745b794a113460d8c4d989a704424734b9049eb870a2cd24b5c9b7094a273c344899b0c7226544cf8011213a2dbc4d1834f22a51a264ca899f136e12944e786891396367c4d987c912d51a264ca899f136e004425289cf0e7a1a244d9863516de310c1a787231386279c4d7836922a6268a4f3c73d094a273c4eb89a706ae268c4f1c1ff2b41275e39e82211976300495895a88d1326544cf873d136e12944e787c9008a26ec42589d7135e02ac17689a319361a224ebc73d094a273c1b4835d1346269c1108c032db647349314995936e12944e789950e361cbc392872b1366270c4e589d72aa1277e62f89dbab52497a4ebc4a5139e0ddc1b683731336268c4d789b5a116564464f4995936e12944e79703094a273c4ca836106ee0db41b989a71336268c4d78c7f065e3c844df4995936e004425289cf0c623472480c4a5245a273a452c4a5139e1cf43a189cb245a26ca3e4c74309da192c77044a5914a26bc3e489b3094a268c1ca89d1132a26da252c4a513761aac42688a5135e00cc4808de7136d2656252896b93761aac42680331bcd240625289bb0f9226cc39f803120063d243279775117a25ac4cd8f0d134d22963e489b3094a26ec018802f114a269c4288901133659544d182f706a20cda484c02f00664792480c02d005e06ec1ad86270239229645289b7089a1f244d984a5137600b4017861b1202268cb2a8383133625cc4cf8b8f10f6545a480c8a5136e1f244d9802f18d627b44cd48a58f9226cc39f84a5137600b4017924304be267c4cd862712e51f2625289bb0c4600bc01980e08b2b1cccb5744a5805a00cc2ca89c3120243044d98909133612944cf87270f9222944db47c9932a26bc484899b094a267c1b88901218226cc2ca89c30e4e00c4016864517f61f22252c9951212266c48090c1136600b401797290e8239244d19041167612944db499592022ec448090c1136616544e1802d0066267c39389950c3219147f389b6932b240486089b30b2a270c393890913362fcc4d1836b201d242648090c1136616544e1823b0c9a365c4d389a322ea267c1a98727201d2406480890910f226fa484c995120222f44d78909133608ec8d389a69213240435388bd135e0284aad89ca920316544e189010c8a274c4db8681107638ec4e588c1029e26bc89089a2920316544e189d3107624044e588c1029e26bc4d192cd137e2424599899e921316544e189090e4e26568e489b2921323044d78595138620ec0a789a3006200b498149018fc224044cf9023118d24063f089d3120226bc48189b3121226fc43e859513861e2474289c69213165404b89c292071cfcb178d3c92031f8422688c6914b18dc7f345958b2a22941c489af0476266c4b4899f0e6612044d9802d005e18f44b948a5934e16541a788a51346213c89448a58b2a0e544d7834f006200bca334595806200bc2ca89bf110226ac4528e29134d229645289a300ee16544df8c391eda21e44e948a58e662ea42ca89bf110226dc43c89d30d02262a2cacc390e662f044cd8ba9136e004430c8eff1366165433985c7212e176c4d184a100ee37e44e5872d133d16563998ba91dfe26dc3398c390c32380c4e580a11d5600844e98595135d1f266ab89ca8c8321ec4d5411b805a00bc0ff8471299e33144d980af1336190408d468986ae269a2cacdb51345151688581fd164114ae1b6824688bf1cd42768c050a56165493c427b94ce187c534425d8ce62ab2124d5ad155d08c611097aa836f4fc454f86351559023e3aa91c6811b2b2c0508acc811755ac2c8881881133704063406f818e01b658d81cd115d01ae9a6888c80a341e4b14404f8e06126459f404d8b86) (q (ReplayFast.packedGroup 6 0x2a4a574cc33151d283e3338570941759ec50f4995932a2a7a0dcc3d90371281e46588dc94072b4c0508ad6800f001c58749fb800e3fb2016c02d000e2f2a16bc02d000e0b5a493c02d000e249a038c02d000e01c213bc00704ed27de016950493df00b40038f70816700b400380b2800700b4003800287ab001c1ea49e7800e5baa16dc00705b524f6003802d1279010e016800700850b7e01682de93a7001c016939a939f001c01692fe939700b48bc49c3805a001c8d743e5800e0f924dfc02d200d26ee0038f6091fb00b400388fc936f00b484a49b3800e00b481346e1805a1b82158c02d000e0ac2002c02d0009233e01688ce91a700b446948cb805a232a4d7c02d000e2c32476c02d000e23b2474c007005a23a246bc02d000e235a472c00711c90156003805491c3001c47049ab800e2c9246ec00711b9237e003802d11bd269e14c954293471aac547499f898a0564917499b9f0e031a4cacc09151525e6abd8a5292e7295c5498db515ad25ae963888c92a35a6483f8a3e8ddf1c9c37745058a0a24ae56b8ab92d8e3a7c37841078692041c1a240ff81fe2a62484cacf15ae2aac5168ab90b8e3a7c31b8e768a134c8c543445f8ce2369a091c84b2add04865338a7b23d23e1a018d1bd261500be09085090c9602ac01792ef0062048c10989090992117a484c3c30022458c787801109ae244c8e94901838603e40a0412392021424325861312121424018892b0c9603e43628fcb024643f2484c90112121422495c71b0a124bbc008802f1e1d00c6284864b125600c4589492ba2c61422484c64b0c1d240627685088063048428492ef00621a8444084ed12a23e1c792412190f20ffc284864b25de0e4c48088bf16ae0c9464f87b10b7622a42b981211f264a444958131835a32e2090c64b038604c4090852d0c2213a4362490192020ffc28480ab072631b419181211212020c2749489168a51da484c901072631b409081c30a12192c36284ed0c292406055850907fe192c1c9887b06462404484807f1972496c0d684829213192c3628b129203020c9a593088a1300bc3208508914b030c19242b5856a2bb2344d4db15811906068865108ae180685d82128a57214c5b788d915d114264298ae728ad129651d872b1581094e008825308ff28ec2ec8ac084a700444258f0f14721cac55a4031805e094c53a88331e1e02ac518871b0e4a00c2129c3ff005e115caa88a66805f11fc22b802f06c2299c318801104a511fe017836107860ffc1fd8a75106611fca54891314d511fe017836107fe29d441983c3135a2242129cd552b4e1c6c018c72b14da26d4538402f815600bc51c86310061062e7c38a328067216c1988914806300c41c98325015e02ac019802f1472046c43e8879148e094c6c8411b9472004451e8baf1a6500ce0558031005e0e4c191832503f208040618c9f147246b438d8c97129e04dc8ec4031805e02ac1ff8a47078628e4008915e805f02ac1c9865101a2115c63683c30426291c2638833230217da016c4a5139e046c4d7802d006211fc01789a706c20d8c4cf80ab133500be344847f031600c41a7802d094a273c32089d31066046c4d7802f13360ddc4cf807b2b0a4d5c4e191a1139500be23f8689031600b425289cf023626bc423802f00664bbc478881713760a7ca5489bf0b9a180223fc031069e00b408d89af094a273c4d1836d06ae267c4d3874304424a620c5c4a5139e062c31289ba83171a24018802d023626bc25289cf0c7e266c977897316523f52018c031133e12944e7864113a620cc5b7863f12e6266a018c18b005a12944e7864113a620cc39289c3220a2422016c4a5139e19044e98833023626bc34489b3005a14244d1807b133e1cbc23f84a5139e26cc016811b135e1a2428489a300f6267c3978031139619044e98833069e0ddc1b0899b134e23c47de900b25c22652284c52b0062272c08d89af0a12267c176873d094a273c42388a50092326c89448a58062272c25289cf136614ac0c587231386046c4d78509133e211c4eb91288a5700c44e5811b135e14244cf84a5139e0d5c94d89a68a1326cc25289cf0c82274c419872f06da11fe31d8d1c831712944e78641134a274a018c4a512f2273a016c4a5139e19044e98833136624044e5802d1366270c25294a1139d00b64d984a5139e00b4019873121461bfc250863b006256a4295818b0b4a14220c5c4a5139e18ec34487310dfe131485189d9023626bc4d58811102a2294176847f00d24ab41014031936612944e7863b12d61a2439886ff098a428c4ec811b135e26ac29580311346062c917403183ba046c4d786890a5600c44cf81fd00d2062e0e0818a93571a244ec864113a6046c4d784a5139e211c10983eb134626ac9dd8e27188a26da295c1dd03e607e44cf80311345062e0648151031500c625289cf006200b4397852a92d71a2439886ff0bda179c4f3896b1365279e08d89af0d1212944e7834f1afa268c1b6836f133e26de4f3899a92d712944e7863b0c82389c4e948a5894a273c31d87312b2207f44d1899f06da25aa320c11b135e1a2432088a5120e26dc4e589c7917e276439889852a8622a41758b20936f12944e786410d1222944838979936618ec3948e0292131a244dd87352589229625289cf0c821eac4e587a1138e) (ReplayFast.packedGroup 6 0x25d444c88f889cb139481649758dee1a9c41c85370dee0bcc422849b20ae20e429b86f705e6211424d8b9500b6294c40e875b175e22fc4ba4baf9072293c179885311922ebc5e68be1145d2f36179801113b2428c3a48c570dfe07f40f98069124a13140648cc8975f214c1a79237166a3f5a5cac839108a14dc37b82f3093620743d087ab0d4e25d202dc8450a6e1bdc179849b10ee016c3d586a7107220744bad74714b5016e37b853705e6211424d8839002221dc52c881d00b622a43498b210d4e25d4457873121d925d641c8011103a305c38082992a86351c52d405b9072211429b86f705e6126c529801100b613344c286a71729016e008805b130a0fdc4ba8b21053e1c124bac0110f4f17d4204870480b700440328693223615e42fa85ef0c8e1bfc8eb90df00b61d242e08f950b22185a24dc01109361e9c28cc0111f5225d224dc0110cc21d8c28c84cb099a13145d7849b00223ea4970889b0ec6214c7d788c9226a4dd4429801110c21c6c917870101a64ab40fc83ab195a2f2e62b95a91b8600325d7c01110f620747e88a7d175e2de47d74baf80221d8c28c84c5117e2f2c560484585e61bdc42985370022208440e85f90d4617ec26c902d108a2ebc3b18519099613345e6849b889a22fc24d8bcb00fa33441a78be114852f364298baf113621dc008876310f63ebc4649135179a0d3c8a69374979b214c00888610e363144380865d03f2205c808476380223ea43b14bcb80223ea424d8763069e0e4428c886109965c025d7c0111f522f1434f84cd1e8625d63b188a8893700441ff8c6d09360c8a422c6f70d4620e44ba884516932074457497585e62d240088baf12ea261445f88a926022c8417587312a8525d617986f70d462d24410881d0bf6136441c8a4d002221ec52584192e3225d43e28ebb145e5e348fb8a48975f27640084b95907220741fb906e969f1ca45274b4990720bcc3d58a5b0f422964a7286f692eb214c9a2886123ee48da3d3cf43099a1ed428c476397663edc00842f3906a0bcc37b86610f7a2eba179c83500221e9c57b86931e862c8437b8661103a1ef44ba8a9305e62b4443f876285e720d4549828715ee1bdc008881d0a7614e4a4682b305e6205caf88a251ed655fa4bac83500221e9c57b86f70cc21ef459086931e860bac45f887b08ae2a04a95837d20d11e9e57b86f70cc200445a78b9516921e9c3d8899101a617c490494010bea190c4ba47a7906a1ef441a8af715a6004440e8bcb14da553c06987a6979720744598835085221ec5404b4990f62d225d7c835103a21dc84f47a78f4e56d25cac6f70cc220d47fe887b106a2d3c57b8b95150220744598f87267e553c5364b95906a2bdc008881d01a61e9c4c8909e92eb25d4150801704092d3e41a86f710ee2b4457b887b0cc220743de8b4907fe22a445f908096931bdc41a8a81103a34ac5494b478ca217da37bc6f710f22d2437b8839106a14dc52a8ac7168e14660088fa90bea034c9178705040207e4190806900f222a42bc902d101a14642c885c0968f1bdc41c8a551692004441a8ac7099613345508f43168e01a491782010e362be419180d1069e38245114b47906a2b1c37b8011107229547d484cd1e86132c55080d3168e17c419281ff0c320d3c5f08a3c96931bdc41c8835002221e452a8ac71f5240524cfc6fd0be91d8e5bc8a808def20cc567853716921bdc419883515ae21f456e8853271200444118b3728e61d8c3dd87ad01a6349c37e8da106522a241e183b28def0044419883515ae214c9c486f7236a080482c46f7969e2d244298011106620d456b9389103a19bc43e905915ba07e437b86ff0e6251cc45846f78dee267a5a7cb490d4220744594b4990a620cc41a8ad7271200445a48b4f1102514ca24837d1f7a2e5434691b504024d6a5cac01120b248bc10086f70e621cd40348f950af12d3e44084150022514ca24837d1f7a41645cb82011a1e46d43374b49969220cc41a8ad710fa2b744299389169e1eeca3989f4970715d437e935a969f2d3c0084b4990a620cc41a8ad7271200445a48b4f80ca034c69388810dfa4824a294b498d42214c419883515ae4e243dd84151102514ca24837d172e343c337801d118645c22abc87b14fd01062ab8040961f04445874b4781a62be2599c7c52e092c9e3d68706964b07c481c462d944a18b455e4b1395b629641ab8a6e874f050409f825b074d2c3eb2f8ada961b38fc0564463aaae39c21dfc7870f0a237215fc17f019e0ea4bd942959faa2914a6c8a7282a313d4279815100f2034c58781f9057e1c0c382807f0e1a3a5c99d83bd297d054627a84f308c61dc4b1687330e6e054408094a50c1635f42f983ab099a1bec904415189e6118c3b880ad077e05442fa817d0cd205a20a8c46309ea13cc266815105291dc671f940c88c713d40fc9251057e0ca457c8463069e01fc0d481ad088a0eec9c88611052a186432393fd0bea1dc43f1933b044e0eaa3b8d3fd00c613b426c82810ee25ce485187010e3659344d28b0d14552c3e03c85eb057e06a40d68610857f003403982bf26750a5603482010652368457c8295054648bc82c870917aa220a586ca99148a0dc427a84f3082a034c2f8860b037605440fc8be906510546056817b02a20ca437d962c960707e48994aed9812))))) (q (q (q (ReplayFast.packedGroup 6 0x2764ac8806901a607e462d84c50dfa180c2f8865d18ae40442de8cad0d4b49c4ad497668c0700440fc8c5b098a1bf44ec959100d2034c352817d075602b43018c571c7e40442de92712b520b9440a4c5b80222764ac8806901a6303c2fa817d0cba321c808860b01592c9e02d871b002220844ba86430c322b0c9958b2a8b3f139418f938d03fe016c5158a730e3600446fc859f099a2a645938ac318b619a46d09159150d316e18f805b05892c9e9c6871b058a00446fc84c5099a5ce40ff8669124a56444be879918ae3684140800d0fc632b2334c01101a625f227fc4cd164d0c7e18f953309ca0c7c33480111bb620fc38d8821103a293450a81bb18a618643278645149e294c7f486d709fe17ea629c011107e293443890c7069e29246048a53199a3842334c0111bb620fc38d8821073e3c745d48619093628543348a49130f261c5294669873e5dba18fc4e5107e1c6c00886690c32193c3228653063e2fa45fd8c531a0a301451d4c5380220e540888fbd2201301654f872d15812fa64108b632c92294c50a8a49130f3fa4595431f8cd2139441f805b063e261c03b8a4c930f004441f86190c8a194c40e8077142a3fa40dd8b79018e22045fe8a54863f0044322864f107e1c6c5fd88c72a420c7c51a8a31181228ea18fc71b0022193c322883f17f6231ca908603063e1ad6545872d152d180e00886ff0e0213140fc90432022180c5a2431f8e360044463883f0c9e2feca908645103a1ad418f811110fe21f4ac746b58022194c38d883f0c9e2fec46395211ede13342f586fd1b421ad43969392863f0044463886d2a42194c322864f0c32208438195f7063e17d48b791b510fe3f449c9828926b91ad60088a37154e299454582d9083e1ad46d080d322022c3cbc646b58d6a2a2a334c71b10e221ac272883f17d219a44c38bfa8cd3139441f8be900ee004438d886b1182301426284cd10e229340fb86692e321c4c22a885500d21fb600885f10d2205f452a91a71492089c5de41f790d623045268a4f145e004426284cd10e20d3c37b90a3004a56a43f681d503ee538c0348445019e1b0c4c047ed815e004406287ed1429301638d887110d630148778c0f80223d946074c058e3600443818bfb063e17ca5fdca2f149e1cb452d4be98e3625d2272c05b15c6004427293d715ae2fa43278aab0e4e1c7c5238b411b292fa69eb871b185e21c41cd83950599139602d8ae30e3600442728ddb17d2506478e82cc853b0a747a34be98022376c51686190c8a59a453a8491958a208424845858436445a272c4e50e3600444108a470b0a186432786450ca62aaca71872d04462b8426285eb17d24ce45fd822725cd2fee2a7917f281e00dc88c9557068e1eec433858697d300443228ac50c32208440e84d92c6116162728a5f0e36004440e8b69187216146b489d927722a6c87784c5108a19a4b8c8713041a115442a8be9044e2bc453a4be9953600442f8820317de46d40be8cb5171a2ef61a080ac90ab018cb8f829912f919a60088b6921de13149dc89d918721fec3ec95a90faa428c42a904303aa2d1410183410be2018c05686690d3921564dc80111cc2111442a82031c7e018c5a186bf0d39215600896b300d22ef48da817d0782220a422c01116d243bc26293b9155627646b48c39148e297c37b90a3004a56a442294e3088a2154b5980690d86033c1d2485580224c2c062834d13012116057801103aa0314516939d0c7a31ea012d0a32e321c4c0ea820326160a64b8f8e9b004a184237bcb6900221eec3fd80cf01921c4c11389808b0b291c0088ae10e5a4b2455544e58e36004403b8ae10936291c3968aab0c9e25d224dc1ff18360e649348df880b7004440e8853106620d402d938915ae126c55584e50e3621543978729148e2b840ff8bcd13b2428c53a87bb00f6034c54d8cc11b420ca40248a890786105c22d82cb04da083473f44e580b620cc37b8a2d09ca29d424d8aab0c760d8c430457d8b0a15f428646f79066016c2728a75106a2b5c42993890022034437b834f06c2211419346f780b620cc24d8c591555139602d883309362aac31d883515ae214c9c486f70022139454d8bfb01a2533c5f44bfb953618ec8624be998d2291a5e7c0d10702191c6be4bcd8e924962272c853271220cc41a8ad700220df47de8baf13b2214c9c48833106a2b5c008837d1f7a2ebc27284cd0bea19c4a678661296a28b496b890d2d3d2ebebb8935a89cb0044419883515ae1334419883515ae214c9c4866109ca3af4990888289cb20cc429938909ca00425cac06300ca00442f98c9f0cb91be600e85f489cb0344a5d449b893620cc41a805b15ae00442658853271213944ba871b0df21d3c5ca80d1065200742fb4b95945a18fc42c4975a07a0042272c05b1066126c41a8ad70022132c42993890dee198430c86430ca224342728ef108e2291c42c872b15c217d406987ba908b07fc52344e58dee198402d88330022190c4868ac50ca2126c33885e9003a1394419939d1e29139602d88532712472c778449b9066016c0088835120e2b5a179ca490a222e6202dc2f31072214c29b801100b6189431d849b26ce3ddc5278fa925c1126e00886191072132c88185f316423ea4a6b94a314a61394062405b85e61bdc41c85370022211424d8a5300b6) (ReplayFast.packedGroup 6 0x50ac64892f1206d32462d882891f1a286a49bcc871b1a35f41448c908b1339047048aab1b2a03a42c493791c211626008864527ae2d5407d8a2d1c9254c42fc887f10fa031c65a8e031b2a03a440e8b49085605d42c488d7126e391a704d3d7002239043228b5501f620ec7048a249c23044466c4e099b2a20ec55180e91c2221f47044e41802219149eb8739185d2d563088b551772184c0d68da29c5329b441d8a749c2320ec3de8f691fb93826551908315a13736410883f142a37345294e03948e20ec51f48f391e600426f7c83b144935f66be8a929bcf031c99f84191af937367f489b09b872a5c695808c826b077c0508d83026a011a2a2c74f0d2a15124ffc74f11f227fc2a2cbb30a8936a68d38a728637019c18d4da78c5639d26c6caa31086293a6bec843149935ce52c884315a1355e0f882ae9a670e5c96e4d2f80f217c2687c1c90f19222641d8aa3152628fc2d88e4111125b4a2cfc83b0b3e29b2685c39b072a30bc23d82cc99a3231ca908efc999b2b3c41f8a549993020c03f966c98a7314c1664cbf948e20fc5174cb995c220fc52d4c9194b6210c5014c87947e210c5174c7fa082077c5d488bd074931c652a8843158d31ae536884314910ce619c8a4c98d30e945d44c6180b630245614aed8022084c2668703134f0c842fa42bb8bea133410940e980b62bb415d80e9134e1eac16249a780b603a415d8aed18c20b1438d8011182e1c0437f84cd18d2269c5904c6995da016c074871b0576318437f887b0022133443c8acd115226146348a9898c303a443d8c6098d3016c57697b7150d318602d8aed150e03a440e8879058a2b3445f8d2b15312bb600880e915da077c62dc0a1103a263643b887913192e5608888ae86730ce45244aed802203a438d80a1103a2bb45be88bd10ee4104088887b00dd2bb600880e901420aec57680471b062a0c35a4b27818e106487290489507028443b8111103a21ec54146b58d6a28d2576c01101d21c6c050881d04be2bb443b958c95db03a415d801101422c9c5768125151e28d409a872d15152c9e092871b04be28c4534872d026a2992576c0e90142107c40e82ef90ee04444584135826a360a15dc0e900b60aeca3780a115da1c6c0088c770c9e21ac45e8fc705de207443c9071158d2bb6008871b05de077c23a8b2712ca161402480db14da58845764b278022193cade957114da22f457642ef802202844218a5b0e3e1c845278a2f0c9e56f40ef9023149211d46048a4c857703a402d82bb05de2a6415d881d10f221ec7e78acc89cb03449d042ef81d20aec02d82ef10f22b3400882bb07fe2b0c33086b109ca3dcc56f8ae588ae27265158011117e0ffc56188211ea62cac539954f06fa034c2d5c99111522c84175952a89cb004415d84e515861c6c0558a2b1ea608c48a480e714e50c7e1ff831e89cb0ffc56a96fd155222fc3938a45063f01f403d869311510bbe02d80e905762b5438d801105de2b7c18f8aa90e4e2914272931907fe16ac176807d2a0222a2439c277135d1396074805b0e3622fc63a8a99046230cc539431f8e363dec00842ef80220aec38d8c912d4a38ac5728b6c85771c6c00880a10576077cae58bdd18ed0aee38d967500220284177831f0c9e194c63b80490732139438f8a971582302415d8a7089cb2a2c54f8c090576299218fc2ef0e3659d4050882110e22e04617839b1f8e139418f956d25d1139651d872115810c7e18f91430c4e21ca18fc721181228c2177cabd0e3659d4549887b018e20748ef40e98e360044272883b01d24fdc9eb82ef14da0c7c1cc8b811752051430c8ff5144a23ee41088fa8b3f2bb47fa431fa7ae4fdc18f82ef08f720ec5368823107600441ca8a9315da2af41a78645083e2e6218fc71b002221c4327802118ed0bbe9fb93d70e360044617864f05de486463b42ef80221c6c617864f04be0124a90838316823aa415d40e989ca1c6c18f938d01d24964272831f271a03a438d805b0a6e29142cf8aa90e5a2b7c00889d92b2201a406989c9098a076c85181f92aae2f2cb3695a901065c6492a8e9b10220bbc23d91ca83b7004426289d92b2201a406986fd0f3223c49fe8da10be219745e5807f2aae0a0411381da939300444ec959100d2034c60787030dfe17d40fc801d0a4619745e5955712eb13cc816459f80b60c7c272938d0e3600442cf80d3182e1eec162459f80b60c7c00884e50e3625d43288a2b0c864cac30c84cb01d217d437f82378ce2016c9c6801d2396358c54c40e989ca0c7c9c6871b0022167c11a80e90ca225d211ac0d12a5903a602d831f155213949c680110b3e1c6c522872d15be2764ac880e9193e2314075d5e12a8644b42de40e98022167c38d805b063e2aa4522872d15be13949c69591046a2764034804b14e61bf43cc8d2725ae2b6c5668ac30a7a14ec0758a8728aa562c1a7948f01d103ae008938d25ae2b0c06885f5030629cc0758417172a2a62075d38d00220344411881d01d20d3c11b813d01ba0cea074c823103a0ccc19a820f042203a40758006846b2aa452280110e5a2b7c4ec938d01a229cc411881d1b420c9c543834f07262a6420b83cb066608d44e4459f80b60c7c53984e5271a1c6c0088a2b0b3e29145938aa90e5a2b7c4ec959100d2034c301832724120eaa301d38d0022)) (q (ReplayFast.packedGroup 6 0x4e244ec873100fa084cac8845700d2480c131451180b600940ed8a99046e11f456f84b98022124e3d589c689230ffc28c447d804a016c5618adf27ee21e404686b100b60094a37801127ee0ffc5724237804a016c56181db15322b7c008823727ee51bc43c808d07fe115c35889c8846f016c0128ac303b62a6456f8011104258343a384cb182e20ac8459389207a1eec64f86191a4e28ac9958237165629ca131c05b004a4fdc9c48ae30022276439886030cd248220edc05b004a2b7c1318a8710f64fdc23e8731089a009402d8ac3092221ec9fb9389002223140ed823518c229cc1c08b052b161eb42c341db804a016cac88ac3089a004432e8c09181e29cc2668bcd03b603aa248c02510f64fdc9c4888100221d1c2658c17211640f438187bb227608dc32881ff01a6512a23ec02510f64fdc008847d004a016c4408acd10f62b8c7e693f727121244012805b110236a4566449180b600943538011179e28ac7ba8d6284c71064131423780b6009456686a327ee4e2457180110e8e132c60b903d0f76186432880d3145608dc2fa447d8e8e4b12131c05b004a2b7c40e849100b60094131847d148912466958acc88fb009402d88790e7a2b8c9c493f72d5e454c515834f2255098e012805b00225edc566887915c64e249fb87312b2246d47d28a2b239e191c9aa40258922098c012887708fa028443c8111103a37ec54844919506098a23ec0110c9e22f48004263804a1cfc01291c9002200949dc93d70c9e21c41ca839b185e167c16642458e8a2fa2020ca65143a34345454025804a20740208491243226341228733008239240258491004a314c1c1801104c6194c80688171da211f46de42638e663fd43119219115a3924701838301d214dc008830d189635ec03c86790e1a353424f424580823924248921907060094008825f185e54841868245118e3ef41318469068e037404384930cda48bc00e8aec8927186429b8011104220742f48aed23b617fc7fa4263861a392490c83830a6e0044a1a93590bd601e424f867909e208a49c79285001a496c0ce848283cf02841c187f3117a182413181e6892309142488041004a03a4648893727ae1cccb348cbf29c6088c25084930f8a40ac26c84b9107e369c52944b981d2369c562449389264ce45a44493907e417a248c0410022097c122873327ad09160128c5a80830094008881d00820914050887710f2044469c829b917a2d72122c0410022091432988a30f19091612286f68083010414d84911c521bdc249807714e1124e3558011103a341c537873310fe4404063976516f2298a248c0a110ee568a14dc0410d56208414d89b114390a6e02086ab1042188c248829b18691246355881d014221dc43d81111b72031a020c025103a29a4020849104890106012881d00822b14248c0a110ee21e45608abf1fa2351a020c02514d2288444280411fea2a3ca99841f147601dc8bd8ac08537009402089950536302450d429b8c4623ea020c025048a405c14d9533107600942488a21153e2b0451d863d0b6200fc07480110bae4294286857d092601044968933097112466828b7718aa044214dc83b103a312c7fa9337154618ac14d4245848a324449b80250a222b1431584908a2309146488937004a208441f8a530c56261a122d3d70e6600940088823103a194cafa9775028a538c1a7820d048a20fc2888332848b4f5c00887330ca657d401294e3041a5dd40a2834f10462074b218332804b09142e588450b12009449b8cbf192200fc9eb8cb90022191407487332f2649e426c863d12911bde53a883f149100962c485cb048a0094008887710f631fc08880c70e662c6c6354589802219142c486f710ee21ec3b1873318a11bde2c48245002219140b9858900220e542514589908a172c1228025002219142c484d90dee26747018c4b1216314e555883b1545242e07488ad1215312e6f78a2c921700fc31e850c91e73e1c6259044915b16c46ca46f7802222b45d28025048a207437b88c6915b0e540088245108a172c012864501d222b46ca8889059922b60128245072a21dc088887b103a5e12422c0110c8a306c122801103be4f5c3a681648b97004432285cb03be376c45193d68b970914092802500221e342e593d7190e363443b93ad02220a246be45cb8022172c1d084a28b970094122881d0b961bde43b887b02225e122e5c01105e719140b94245804a004412295e300961e34179801101424f5c3a297752bc6191407a8c57108a3ba4730813f03064552179c2450142004401295e30f1a4f5c3a28bc1069e1914bba8823107e0bca122c0a1004a004432288f3048a38943a98c5327ad091605080110c8a09149eb85cb0e72342a2c4c0110c8a184c456890b0c1d091601280110c8a2602012c2450b1200443a28dc3098a13343228c2f218e2f2c62b8103088a1b0c93c86111d4e1c3c0d380ad0dee00926e1c0110e8a41043228c2f218e43ba2c4c011048a16241c484a2992328b441f8a14926f2aac41f8a4e8b131624008864502e609122c4c87b018e028443b8111002219145b988790b1220747028a951e3e2a42498c05512611626050887b018e21e402d881d1b850916008864501d2016c40e8589110a028443b887910f6077c5b98111018e012c122893717ee22648a884a11b86) (q (ReplayFast.packedGroup 6 0x43c3018a5507321efc3a08ba915764be43a0863d1a0a1f1407087108c07045c08783071c9229ac3a0860315761d34548839f13a201247778cf28c0714dc33881df0c8a398456780af28321aa4535834f073e488c54845378e82180c55785372ae22a843368acb2ce6288c436839f0e1119b63018aaf0a6e1d4c76191c50b9741043368a6a8a6f1a8c52a8537014223042e58ace8a6f180c5578537159e077c45e8abb1fa22a4471c882592ca288a29bc1170d4631c429b47bf90a62a847298eea8d47180c55783990d46191435446a3ae52180c55783990d461d4c4608e95028a2a447e886191ac6288a351c6a315751dbe4268b788d472b2c3018aaf2cee38f455046038c06288c08b8ac71082374c550862f09625ec497b46038c0629543518acf10f6214c04683990d523d7c5488aff15421924a8b8abb0e9b3024535470995fe2a42351c60314aa045c56388411682142a333c0bb022e2b1c548836707b621042ef882f261d180e05d8117158e180c6bf8aa08c071d5c3018acf0cce0e7c8dc4667952213e408b8ac7045a25fc02146039aa62aec767839f0b9736cc1ed8a908a6f045c563850b9b922b2a173c42f1fb5045e1738537022e2a4445e85cb283a00444608acb159e21fc28542e78a6e045c54886030cce1a8c01cc3951dfe230445e874d03fe571c024827305ce37e48a380390edd1a8e29b811715221a8c35685cb0c060e543338eff1542230456585b1018e22f40088acf12fe28f43968fc513dd1a8e2e58aaf0a6e045c5488603072a199c77f8aa1117a50744608d851595199e29b81171522172c4608abb1fa2213433385fd0e96386c0ff8213115e3b7c08846678a6e045c5488fd1117a172ca0e8aaf11822b2c6c28aa08c07031c29b8117152222f42e5941d159e36fc52a45cb8e6614dc08b8a91117a23043338aa115965dd4511863d0b96219c3228abb0c06126ca9c8d07159244041fe80d312c24be48bf80e189b20382301c537022e2a4446085cb0c8a2aec7e88acb0d461c2430180c68e1321344578b770f8a5c1453546a38a6e045c54888bd199a23042e58645157621345658bc30c07341c38445cb8a6e045c54888bd1182199c5508acf1e3a21c451e839507123334535884f178621fc2e54137abee1bfc29a8137192e1efa09bc6ff0a6a14c43d19004826b07fcb9686a3009204dc6604117889a14dc09a8acf0c06045c4128acb0e8a20ac03b8a5521de12844228a6b04be08ec5578d35157521164278599116208343e28e5e905710540df838f04be2f0455783472aea2aea412c135089a45f429b4599909e3e7208bc603026a2b3c2268537118e1d14412807714aa43bc2cc84c5022e153e3a293b900ee428c4dc805b1106153c07482272f262f2c6b386c28a9f01dc85189b904060a7c14c854f0882504a2a7c7450a9e2f2c74d4825889a14dc09a88c7159e2abc890816314a9180e301953314a91a8e3a691768c07180c557813522422b3a301c74d0c060e345d48abb17a6105475b46039bb604d45678599093629522ccca2314d62cb42cc8aba826b214c046844d0d4624d451e86cb0c0624d405081350a491b2e05084608d4702842308abb109a53c2336c6cb157514de3518537152219b46048aba8cdb2da430c87330cda288c29b8a9110a6412c5508825011a24d46408a3c904b14dc3999041155e00448258aa10cda288c5488acf283a448452a814f2bd119b629b866c8f1b21ec5e146a394d61e3452a86a3159e29ac76985371522214c0468a3d104a415406348258d461dc643d8ace8d4729ac76986a30ee23a3c5b4477194d61dc43c6c383240d1dc65358ed30d462aec4268acb0a6e2a444428a55199a2f0c95a870990fe2b22351ced30e8a548452a874510d614dc5488b150eea161a336cb690c9a30a2334d17b147918aea0e88908c070a2455045cb95922b2c088872d2cdd14de399920716f60e845358a230a6e2d9c8258aaf15763f448ae45379e8a1ccc5d08b7b240e0e845118a6b14aa14dc8208abb0b133bbca7145379e8a1ccc5d08b7b240e0d3c1d08a5514d60bdc5118aaf2b3a0ed459f81dd23a114667c38a6a8a23044458d44b9830e2092249c83921da2964012881f177e241a23ed60d092503a6b1f870080b71cc447b402580b600940748adb10fe2a1c23e8a9910fa5edc566447d80b600940748adb10fa2b3443f8a870d4e517c012805b01d22b6c43e8acd0d4e21dc43f93f7271214dc008881d06fa3ef48808e97175e019c11b8bd7068908de184870b0ee5076e8eb85f481d3076c02d8025286e009402d82371552076c074847d21062b8a23ec1db004a016c40e8c751a8d08de00881db103a38ac3e38bf083b7016c012801115be08dc0ed8263994e38ac5b6873b0fae3ba20edc05b004a076c54c847d28de004413183ff08ae2b7c45f82370a6e0c7c25c86931642227417595432a560df4288857d129617a490481f50a3115f622a87092751146624f851929ba1dc496995a90e31146648b8edd1619144600886930bce41d44a544b987fe22fc008945b11521ec44c880d3241217d4741820488fb098c02d802515be076c25c8a9884c7016c01281db15322b7c01293f72712016c571801113b21cc403e82132b22115c03480d32412472c301423780b600940ed8a9915be004411b847d0a22) (ReplayFast.packedGroup 6 0x34b206bcfd10a2e14ac28680d71fd221b423dc07708f6053a06bc51701ae14ac28683070a1621b433a83a48a2f035c28689a32a42145c806886b261a3f443559115221e19aa28bc50d2a42035c7e8850b80222204063809d109a3fec86c8a5281af14ac8e289a31fa2142c06384190a561d6c28688851d5a19a48cd8b69240e559c32c88b10f8a5c6428b80d68cd33f4475689a30a16031c20c852b0eb61434ab8886d11621f140af89d92e32115406b4667a25628822c5c6ab147514ae295875b0222142c063858b134647ec300c81f004a1d922f1c6ab157d162e99a87790a571aac5b28abe8a1b1ce499a850d0f121ccc99b450da66a1aac38d89a30e821cfc51d8d15153d142e4408fd081170bb439e808b0e2113be9ca8cd9146d12d654b835d14e10c3e670830e88cb13bc765431b95ee51ba137c0cf04dd001641682fb05fa4dfc00284b484df0e74a5c41158c4a045208bc38b23620d2208ac8531ea62b9c5778619022e04547a891cf005e03442f984cb157a4dcc10ec045072e2e6c49c411594d20d5c10e8115147620e4295411584de29a41ab821d157a04545808ac0822b1d0c02284bd098e119403481150be207bc0624115898e29a41ab846500d208743a184bd022a1ecca228abb0636469c547447f89d616e4299431b842e16e485441158ce22b1418d8db307a20452232c0cf0be219c434a8183158a3d646d983db073a2a3a137ca6905ee0d5c10e8abd0be602bc23280450bde3d94137911f0a6a15bc03484e703de3c22232c8391ab628ea137c71b22b629a210ec839207a1d3c3a3847e822f214c5738f5315de186408b826f1ea2087423287472079119651d932d15790876560811714760874547837310a62bbc5738f5304de57247a8426f8c32473c89f8b0501a24534a0a8d7b0be606240fa84c700d108764298ae71ea62bbc30c821d1ea2115c0688600843b087455e8117265a28ea10ec8531ea60e1c560811714762b9c30c8b0508ca3d4208bcaef0e86045c4298ae71ea62bbc30c826f0369045e4298f5315de2b9c30c80cf2cfa045a0dac045071606d4006821d048e01a426385350ade17ba137c8531ea62bbc022838b0c3252f407b95aa849303dc58441b5808a0e2c0da8069047e12f412382192362178a123c26f053209c20dac4c70b6a14d208bc38b1eb102360da8a3d022e2b1c04680c70a1629541238988811b214c124808d159e045c563883b15961434123814f14a9091e02c8aaf04922b2c7a48aa1036a28f44608b5d144600fc08b8ac70e4e07a41b5858b048e08345ed4603907650922c5cacb036a28f408b8ac71e922a843938853011a162c567450d90a609240468acf022e2b1c548850b14aa0f6c43f86e71591142e4298249011a2b3c08b8ac71076053c565424980b22abc08b8ac70fc20924567850d1522231c58b90030a162952286c117158e092456787890a1a5d642868a55022e2b1c1248acf036a55a451e887f0b17522c564450d80b22abc1ca89d10a172a842d881b50096045c1248acf2ad201645578a3d12fe142c55d8fd11a0a3f143e582d51a1e23f4511450b822e2b1c3c481b52ad228f44bf891b04b6288a1eec7cb135d096e31e803f0b62143466c82d51f8a13642c58b2311f9092602c8aaf049222f443b8ac907ba2fcc322825a87bb06d451e8117211d09660888eb2849306d451e8a91022e2b1c6f5908880b3092402c887710a6023405081b5147a045c5638ac9022237ac5b58a911a362a8202cc249022e06d402c8a6b109e2b1c420878c8493045c56388410bae2b3ca0e850b04922aec7e885d7159e507402c8a6b022e2b1c12c8a551b6a45745488a23231a39f469a42598bae507402c83dc84932b3c2eb941d00b209245488db514aa0f7456785d7283a045c12c8ac684932b3c2eb941d022e2b1c12482599c762b2a124c0590bae507453581b5022e23047ef83dd123101662eb805904920e24755811704b109262eb824900b22b3c11d8a230c6650740da866714aa0e0c01084ab9d1e4f8a02cc249095621ec30193ad00b1180e43d80c70706214c04686031522079c8dc4603944606d44fe8a3c8bfb18cc258927c8957092452a84ab23922a82255c1b5147a045c563801b0476288a124c85315763f444268249154212ac0468d472111172e4e586f08957045c56384b11a6a2b3a124c5d701e2045c56381b5147a214c4f68a230b960d3c1c483831522295412484ab03d2507406e808d0bfa1054613834c8bfb06d433445cb93da1cfc55d884d1fa2175c43684ab01ba172c5be887b209e2a422e5c0f1036a045ca0e8537118e058c1244537918230342fe8cce8957434c55d41b59c9206d212dcd07157506d630181b51542374c51187410142172c5578a6b21e62aec3248ecf09da184c255860f0356096c36285a124ad06d63368a910c06214c04685cb155e14dc33f8683022e2b1c4bf81b505af1ab435782d6836b19b454887410c0606d4ae38a230376172c557862f10a62e1c04641b58b962abc31788530c0602342d88117158e19b454885370cfe1a0c4bf8abb036a1ae416b466d8c06214c04685cb155e045c563839f237221dc3ab8ac912a62a82301c5cb283a14da2e5c8250c061d045d88e490b95180e087860314aa0e64b3b80490cda2d043a092731d52326415c96888cdb)))) (q (q (ReplayFast.packedGroup 6 0xe5408f860f0c2606ac08242d394ea213c02b93d727de220452f82f700ae4f5c56b9447148e035c516835f15c2036c06b8a2d15560c5465a80af1cc219c47ee40db958a035c51680570c4e138c52387410bc62ec41cf8f550092161406d8a7501ce0b4c335ca750cd32ddc06340db873e1d0475480da8bc7231c8e18efc89c74ce457080d709c6231c801965889c74ce456288531c662c3c43e8853158a4ce47198b0f0f8a08b406b8a2d0c4e213402b808d0d82138c53a838913a241ec6f684d901ba34ec6068ccf25024e3c03c84fb8a9649ac9e444e3958a023406b8bfe88c74d8c04640d792ca035a1dac59d069206b403940d7876a035c806825f0e72231a1dac0d7071e097c329805727a61cfc11d8aab158a188c6878ccf181a0374169c88110b6023206bc78b00ae4f5c53a884f013a2a2406b873910a6220465a88af024f21fc58740d794ea194cbba81452c860d3c1cd8a5f05ee035c5cc8ac481af05141cd8a75109e015c9eb9775013a2a24b21891511022b3a02bc05705a6035c562933915362134440904e80af0b4c1da939d01ae2b1402b8aab0c464ce436982d301ae1ccc3388463024e3342231c08d08c60b4c1da80d71dfa2b1402b8aab0c461ccc54d884d1a562a24271966929c60f84113822315c217ac262885b0a9e03743dd81570159138e06b82d308c63bf402b873310d6231c87f90c729c6153c2f8822701921eea231c2d301ae0ed477e8a2d0e662b1402b8ab90cb230bc52f8d530a4e50721dac0d7158a015c555862305a61ccc42683b514ea140412f88c700222ae40b1966921de02742508a89110250746a543b585a6035c27d42d385a629d439983b5011a035c562805708c62becb078bfe88c7035c562805715560b4c53a8733076a023457086672eea2ffa169c733076a023406b8ac507124464438861905a63004110957906950b4e570873310e2015c55582d30ca6199a169cae100ae2aac523872d0e6621c430c953101ae2b145168659007e0b4c23184e30b13128428744e38e663ccc2fa8e9701a62c42231c7330bce17a4799801d12c22c421dac0d7158a0ed443e82d385a62b821dac3b50e665dd451680d7158a015c88c8ec316c629d42c48a5e876b015c06b8afb15c2138c56242d39a0e2b7206bc05701ae1d1416980770cd2118c88c8d69076a191459f81dd2e65118e06b80770cd228b452f84630a4f178c54d446381ae19a4516807714be023429380d70cd21d1462b82d30c8a0b3493c8bcb09e6040c222854f1d4e0d343dd80c908c519a606b805705a6193411d8d6914ea2a6c33491a7011919a611d83b50c9a35a43a28c5700ee012c4b892792c8e3524431966a85e750744ac805885a7035c76195e300ee25a498a88811add035e39982d312d2571c334888105e6035c98a42f380ae0bcc16989690cd22204a2480c714ea213c39995c700922ae45d88039073e28b453a8a5f06aa57ac8c48be28cd3015c5558ae105e6199a169c7330cd219345e082d316d119a657080571556291c39682f3157218bca988a2d007e3e0c28784d9094240ac79987c52425199e7498ab885e7015c555864505e63c743999775145a18f45708a470e5a1914bc990f724f1015e02b80958e96120202bc057277241e404a93392c663bf48c692e680af4ee404a8a75158a15c4a928a2d01ce015a04ad3b90cce0e0c52f838d012a28b4562884d00222ae46a9809d283a220454446678b5a2a6c04a8a2d158a1d2c4e8886d1572231c03b8a5f1aa650742f1c88129e6031a2d6c389223256144e885708b172f9c78e8a0e857b0af4b8a4581a83a2422082c10529be53aa29fd099090d14ae5238a5f288e411a293d41d12b22ae228bcaf504a5142e3d69536826f01a41098187064902267e88881018e2d9428593350bc633fc0e68e49011204dc5b285e30a164cd43bc858b0ae23a14a1e41378a1604da286c84911b9142e044801116ca01b44428fd11102053c0638fe907a2575c27ec8c122323d14453408980da02241ca8eab01122d9403686a11fa204dc44083950e6621c4a9c849b224a5d9491784fd0bd217acafc866f010e4da4040807f271e08acbca44fd872a50d4193801d133d04de5b2813681133f447f48b650bc601b427e8ec3266a1de4440808889fb13f43354137826e4cda27ec58b1fd220fc5b285e300da0274756838913a23aaca1e8ef7266904de7e8866b026e4cd47e8815f0b16178c3c4806d1d5a0e246c38ffb1d0a2744a1e4137a66a3f440af858b0e42178c36d81110f1201b444293dd085614441ca81cd21d210540cc85811e3644dc5dc88d7044e24eca75813717b25b8c71b943c826f123c99a858100da0e547e8866113a250f42d6853f0ec904d6265864f026d01b60368fd081af07fc3a08b8122ee1c0c2938134816b02d405e8a0680db035c4d18885118e220406384fd039a3ab4285875308f63fa4578806d041a1f1488492d902bd142e44080c709fa3ab406b8885118e11ec9828fe889fb39242c589a31102031c20c80d7110a231c39c92191fd2142c41f836504be0004426866688f711ec01040d79fa219ac295850d1346035c20c95211fd247142c58365183a1b346da40d7934614ac06b85e30a1a073475686690b1613f47f483510a2d19a629580d70bc63ab40e689a30a1a0d6428bd109041a) (ReplayFast.packedGroup 6 0x25c04640959d5a22142eb8681107a058c4bc8f8b0c36220404694c109b2015e7cc82dc8013025408c80db0232041402b800910fe047634085d7110a3832004c1191d5a0414440808d0d4e1d5c340800905da230430c8c3b1c61036e6e980da823302541838057107a221406b918f1d8646aa082c0c721b2025602b85d7012a220406391c901120414761816306710416340883d1f0e29c46e48a6c812b015c3ab808d0d4e0254761839f1b163ab4457809110fe1a9c0638f8714e2025c5364095811a374c3ab8681110a04146a28095118d04163538a151b12293204ac5d702c5015ea9280571d86041404a80770671041604a80db8d02022406d4057aa4a22143408057118e412c78580890672036e6da95fc80af54943ab88850b160e7c30c864901123ab422685d701ce51f402b80da81cf2dfc6fc84c90425036e50a8a5322ba292202bc681107a015c50b841b14d1015e3408057017602f45108d051e460acc3e586e10da5015e340883d00ae34fc51040578d024af2028c8c1216100e6b94803902bd01361c48f6d1871001606a8d2a8007015c54d804d01b628b432a800500a2000ca0c8b8c80a3013435087e7267100160268005239241e2001c04d01b6015c54d8051000a058c52f8ab90022039c562884d00022a2444080030119039e06d8a2d00ae2a6c11d8b8c800713e4426861b26c60acc81d8c3321ea000a06dc05700a200140b18a5f1572149c179405780a200140b18a5f009a2ae4008805715ae46344608a2d218202ec562933901b6291ca23836b22ba29d41c4831505f2567c54440db9d860146026805101af240c46390c080a30014028804d00ae02c644080a717b2333a028c005009a2ae40288a2d158a41e4310890d109a17ec26c873f1dc62b144868e3280a30144b17804c80a324345628a9b011a21345bc93631a822a22026c04d01ae0e3c06d804b01ce014432680fb20c22c1c82d8349297a368a028c0b100a2001455c8aab158a2434426861d204a13647ad40e7800a2aac02880e681b7392402640d780a2001402b858081632aac0028ab901622b1430e805101ad02c60588a4700a2015c002858100a22aac00295e301cd02c6555805715ae08b439380b1288e015cb638005157201345558ad71c6e48649bc40b180ae2b5c555872715ba0014008850480a3001402b804d014e014444080c72bba08ec99e8ac480a3013490c805729d9013653a80b101b61934026888121b6031a026c0b101b61934002805715ae2aac0288a470e4e013426c80e702c61ce4a238f990231036e02b8ad7000a2ae453a8051148e28b4aef8a5f01b621f40b18b3c81b7015c56b8aab000a2ae4046941d12210146555800500ae014402480db1ade0824073c66715c1036e0028057014f21f40534051816219340028ac50c32015c55c8e9f15560144a988d59159e220433540518e82001483c80db1f32136402840db800a2ae4008805702be50742ed40b18162036c1708a4681b729d406d82f706a6039c44081051536590c6198b9912190466008892a820b02c41d0810511821ce443a410581ce22045708aab000a199a073c0db045a29d442780050022000406340db8162297c1cd887101b62b3c002816310fa32aa06dca5f000a058c5708aab0cc2199a06bc08d0b8e015c56b8aab283a36ba058ca75145a0b348118aab00ae2b5c0588ae10e3e001455c86371d3e291c01f95310a1d02c60028ab900ae2b5c0048e0b148e577c52f400581ae02c4023805715ae291c00287271556036c39c864f1e920b348018a2d273a27441a788012672039c0578ac50c4e39cc2f840e78fc21c9c56286270ab62b14313811901ca2b1442682b303ca1b5a058c0db1d863924082400581b61ce406b8a2d00ae2b5c116804701ce29d4b24921915364e7452f93d7288e251c54480050c8a41045d482d310022aac31e86f1094217cc0578c7a800b264c02b8ad701ae28b406d822d008e1ce40738a752c922a6c9ce921914be4f5c95b944726722b14313811d0c9e175c00280b083cb160c27140b18dae156c0f28311062a16941ec80b12296237425085ca800b13e4313884d105a1bc4376856109520012271c8e90b6504760738a7501b6486452f805715ae1ce4b248a9b128e2a2408e82d380ae21fcb63411d81ae28b456280db01ce29d439c9649273a015c90c93d7045a2b5ca238a5f26722aac31386f1094231ec0578e730be9039e06d8739065a04145b180e714bd041606b82cd0c8a3bf2073c05715ae07a442180d7145a036c39c88c11ad23d248208619155600fc5168ac501ce0bdc183835f065a04741258311169a279206dc0db020a05963a08164820b036c32280d7008e041428f82cd15362b8402b950f148e191406b8a2d15ae2aac4638c0717ee511a082c0db020a0e245d482d325061c341a242d380ae035c06d8105023e0e245d4864516e228b4023851f15562b84a878ad70c1e184c0d582d32e4e0404271800d0d8a08a43318b5121a1138e523803f28f2083429542d3887650442718f7e823f0e243228b55020602e408f860f05a610eca08928509c71f6c7d342d38c8a040c08f860f2eca0e245d48b7124765c9c00681011f3e13049ad821300d20a643e9411fa50639c489b410580ae036c06b80470a3e2aaca988ae12a1e291c3228a2d05a6)) (q (ReplayFast.packedGroup 6 0xe3e9ee8c54862b044c3298c4914922d74531886b0e72169c3998b1714d9044e533800914ea044c0508a71173a29942d8862f062a5e3c1c6c28d0da10c56533800910f229d2089c34f07360e8c5188a67001229d405083a1071e0a3418a8a6514e2298c16c838d149228c4533800914ea02840898a6d10fe36021c6ca63071a29221c7c3a114c6299c0048a75014229c41d18a3105b20e6c524834f071d0bce1cd83d914ea1bdc22882f30ce20e84531839b19622922228c39b14920e8453183d914ea29ac1ed86f712250f661ec839b14920e8c20dca31014229b443b8d8087b3194c43588991bfe17c2179c65310d60e844e685f10bde21e446382f321fe1eec2668c7285e70bcc536431594c602845388a3105b2292418a978f071f22041c6c9dd14c10c560508d8514e10bce0508a750012299c3298dcb028a0e6c1798a6b0cee015a179c0a114ea002453386e310fa1b22170ca650e3e1e243f08a63110a231c68a8a312e522822169cae314ea2e9c51642cd899a3ce215bc1ff17663d0c2904279869e454c112d3752e6d085631f8e2683b30e7475f4173906e18e48f3411d8906202424341058566249a06dc41f0b31035e5c2938e8163165cb92409b81360cd2053c733044902564268f2714a6415451d409192222a7a035c55f1579017e39982dc80b31a0441e82dc8013029c340800900d62e2c41e809100be1a9c13c805881230024053868100d62e2c41e8095268d017e00480b1047601ac39c805f014e1a040488b8b104e175c41e8bcb18ae120403f81032b9e359439c90ef20d60f1c75387c50d1502c603580a70d0200240488b8b109a55cc79340a780124864035409180d600245c58009110a175c04880a7011a02c41c180d70c3218bc31995ff143a08ec2e140d78d4e1a0445986d308a244ba058c6810122029c04686a7116610546da80090d02029c04686a71b120cb450a8f3d20c20d1caba8a52814f1a0441e8881135102460358009107a175c04880591102058c063809d279a029a048c5c700122214340883d11220f0c0488a4d07060c9405785df0c3218bcaff8a8a81231a0441e888d0bae224414786a70b8e25bc0358009212e4934789838f2afa2a2c31784ad0da606444fd406b8122035c04480090d0220f42eb888501b602c403585710e66538c19e834310da21c44638659181a04940638173013901ae05886810012035c04880db110a20f46678881086a01aa058c5d70d02002406b809101b6221405887330e7e333c2e18881011a04741c48c0d01ba041442d9496820b02c4004888501ae1a0404880db0e66041208ec73301ae002444286810122036c6678881107a01aa058c5d70d02002406b809101b6221441e811d118e21ac28086590ae202c4035c06b2705047600488850bae035c048868101b60e24438861916f604742b880b10a6e023406e885b1582508c3c48abc823b00242eb80d701221a0404480db07120d141138871107a19640928173013a031c4778f17236213c48b240db910a0e34110926f118e324c02e80c70e823004af94091801202443a082308123035c2eb888517b2170c004838301121a0406d811d02e622cc45784150f8a02445dc91371e2e089c43e91b1011a1b042a584f12122168a0b9c681109a414a08ec383061a196461c8b85177210545e984d281b70e0c06a812511660c3432c841518722e145dc40d78012036c44285d70d02392411d80d72b9e07640b9808d1d1e04745fb88c70da2501420a88b3116a03543f2955282e70024340883d02e507660048681107a1a9c02c817390fa0b747b6811c81b7017c0048681107a036c747811d05ba21fcaf980c6823b2214026817281b720f4440887d27bd017e724800981b6016443e8009109e29bc02f931701a9017e004884f0bae036c02c8881018e058cb8940098bae036c02c8881018e1a0441e800902c6027476193468013036c02c887d107a220406386811ac2002402f80db00b221f40888881018e54cc9998b1b14ca29bca188e851461036e004805f0b8e175c340883d0e6636443ba8f330942176c31785c32b9e0854359405f823a023406d80090d0220f402f88c10e72223416e87751d861f548848811056e38bc11581d90ee5017e16686a7110a20f402f88af0566363c340883d1122223414787cb012e46645368a571e463c4caf842cd910a175c0b1805f05a6025c16642d3907a363a166c681107a2244446828f1546260c536862f13ed04762eb868111020474166816310fa044471d9332859b036c44080c7023a4364340883d1492213c71d809d1d86296a08ec5d71102031c08e90d914ad0476440816310fa4e0206dc0090d02047406d8058823b1a04353948d12221aca06dc83d0bae2244440931302c6501a04ac87f05b9015e5248db514c5002644280950012491c06b400981b6002444285d700ae04745ec810590fe333a02bcead01b61cfc00485d70d0220f40b1809d018e220402b84d9020a046643f8472820b36dca1140db812a1cfc00488850bae15c42c58163248e022475688af0f8a1c4438985130445025639f8009110a175c34080950ae2058c06d80891d5a25e47c5861b110202344578f192981036e39f904b09da08f48bf87150ff6308204ad1c90e7e002444285d70d0220f40448095280e2f6444089732706) (q (ReplayFast.packedGroup 6 0x5b3c3818c1703b607e417091010ed6230c06985f5003a060c0be8325015a1c4c1a092d3249212241d542f389961cd460b894f2d8a163cab042e18e6a132c38181f92d9e305c8b795930bea57e4b62807883b71cd481e865109965b3c3818c1707ce41ac170916f2b26076a170c735182e1dac389428d950e292c7818a1884e304545b7425b9d121cd4b1681a51c9a0b1c20a87c50e2a139c27689c50996305c3ba903d0ed6194428e87df0f5627643dd87fb0ffe12dc138824304b6476c45b425b831254ac07f8efd162a0982121d53900f25ad20e5c7351942132cb6787350e06305c110822707ce40f432880472d6a034c03c92f500d1065e1a18bf482b71cd42768103020212fcb31849e826b07cc39b8dd4822728ec517884d228102c63ea881480df1dd43dd888d1df25d5c06781c50ce2056c535405785da159403e404385da12145c991c7033e56a2016c1130e6601bc53280431462015c538872d005a298c0588d1505c229d2089c19714ce01bc53280431462015c538872d005a298c0898a171a2a04d4ad8917b10fe51b20cbc06f14ca015c53885b10226285c31b802d14c6010c51882d90e5a00fc6408d1323fa143c3748a6c80af00b402b80430226028439c8a75001211ec6348a6680df00b402b804302261cfc6c583a500de028423d8a7480df044c01680430e7e015c6c58bdd074900b602b8113005a1cfc9238d3c805b015c0218a310226285c532803f0c7a00b445e88c114ea29c4004872d0b62299c322825b032e143a016c057005a028439c8a7520820bca016c05700de01fc040802d14da1ccc903904117421724533800914ea21dc3ef402d80ae29c4532802d04b6299c00489530afe29d2016ca65008628c40898a171492006c5338a710e5a259c01681ca80af090c53a8057073629a2121c05714d201bc442824314da38a43c4818d12ce341477c87cb0f9a0234474888113762982121c00914ce015c3f080b114d21ccc6838a6f04865d948804243808629a402b88851a0e29bc75686f71379015e0e6804314e2028453a847b0dee3ab404e80c7110229ac02b8c3b0629015e53880a114ea19dc021847b0012299c364838f00ad01be0378a710226285c121828d14ce002453a88bd10f25e3c31983a3218229942d8838c87470a34533800914ea090c08983a31492227c32c899c874729a41468a670012044c50b8a7510f25e3c6a9428d848601bc53881130086011c518828d0e7e34f44e89003072a22f45248d8314ea333c536887f0e42522c537428d80de090c532828d0396010c5188113149229c41d18a6d0e5a285c4b3802c874701bc5328a71008628c43968113142e00fc399863d0b6235d40378a7114ca0a342d88113142e18f4399804314621cb401f94e30b12088a0e5ca4914e2010c5188a650e5a29d445e887714de04448368a6d0e662da482094e30446179c2668cd9130a072a146c24300de29c412d8a69051a29d41cdc8772c210a360378a71048616c40898a170c7a0e540218a310e5a00fc14687332a7215ec808428d910a01bc538824304b60a34534425b872a010c518872d0226285c4b3864509462e245368a750f12096a170c8772b61090e121806f016229d4531806f10ee29c40218a3114da1c8408895b11aa1090e03780b114ea298c53881130086285c43c813514ce5e3c57f852514c904d602180b114ea21dc0888a710226011c6c18043186102c6021811314e2011c5188a17110a002453380b10e6604d4532803f0c7a16c412187c5186102c60048a67110a29c453682e1118e400a037c0430226028439c95a914ea002453383150d9244247cc82bd08f60e3c1d28ba913a202c4b5d806e871f02846b486451d5a0e3a18ac0a114ea00245338739008601dc9dc89d92056397c22a885507ce428c3ba80a114ea002453380430226260432280770dee01bc27e80c711024baa037c0a11492199453a40438226285c02181cd14d2189c0378a7101422d047618a751492298c0dd86d30cee0234440977c80df01bc53a962114c6010c534887b173e2982037c7e1008629a4442806f051b29b471487891df234146f4808c80df0024533874100de5ea4532406f8fc2044c50b8043039a3ab47ee8677011a37a4440806e8087044c50b804314e202847618a7514c600240dd8a670c8a380418a92c914ca220431e8a6b051a2ff218ac0a114ea002453381eb231e1b22021c7410fc2449c533800914ea010cb108a6280871d043f0912714ce002453a8113142e010c5248bdd14ca2bfc43c978e8087044c50b844d0e821f848938a67001229d449a8a6d0c6602ec0218a6509621774bc7888114c251b486b404394ce002453a893514da08b40898a1712ce13e402142f38012299a089c1130ca60c5417988650d520c541d18a490736298c4608a7102260bcc4328653171229d43998a6d0f120f6443f975687b30bcc3998a6d074629241cd8a6314620c544608d808747044c3c58113062a0bcc43286530d510e6e18a82f310ca044c32986a9062a0bcc43281130ca630e41798a6d083629d458b873914e10bce089865305e621c218ac1130ca62d74624886b14c6292418a8a650ea243545388a6d162e29d443d81130ca60c5453290d5189259cc5ae8cfd14c10c560898b5d2ce60c5453a80a114e213e443b81111861) (ReplayFast.packedGroup 6 0x2e20bfca6b02fe157c0468acd1b3a0ea20bfc71b0ab629ac0468acd19d6088420d8229147a2b2c397872515422b1c0bf815b1cba2e5a2adca6b0ab6158429b92a115961c6c7bf857b89ea371a2b0ca6b23c6157e2878a228ab7478c51187e109a6143e0468acd0c7e104462188611e062b3c41a837714aa143c3f9453786fa0d1218acacf04920c52295c08d071a2b32293cc1f066514960468acd0c76323c08a45198a3229fa290d13b0a3b13344d387048a1f2b1c0ff8a3c8a0b124c567400f801e34ba280c249011a2b3427ec83309023c3a1c6c38d159d138e1ed81d18b320bdc0e844d395960234566872b0e5228f45af8aa0896f0e1c78b44ad8e52313a21bc437296d124e0468acd106609247874481811a2b34397872515420074563447185da0e44242445182ae0b0221dc793135510ae4d2841b8fc2023456684d7011a2b343958729147a2a84073c39101cd10460468acd071b092471341a390fe068a10ac08d159a09244198215155e2dbc0468631159908562268249011a2b3410a8a2308220e344d24215811a2b34124821487ab0df47bf8483017206749c743a3976a34ba1a0c42b11d20f52124c249011a2b341d18a3d06ee0dcc1b08a6b06822b1c39283a9082328f40468acd158e1c945488a2310660344478928103aa478c1ecc11518850d060468acd074628f41bb8a2304920d3c41983d9078610441a08aae882320cc8af438d947a02341c68acc87b309240468acd074628f41b08a6b06e62a441bb8a23069e20cc44282f3064a0c8c2918817015e07e45d78aaf114a130c93083ad81f63d3c19792831f3e185a1d1c08d04922b3441983a3155e0eb4563841114d60d741b183d91522288c55081ff011a2b3431891ad245a1c6cad08aca882309241d68ac707462214a0e81ff278e0f0c0468acd106622421d6c249069e023456683ad0e361c8c55083d914d60fe6939819718050f660468acd06ba0d8c54880ab14450eb60468acd07460ea66aa8aae874702341248acd07462a841d48a6b06c6288c11a83a487530e8c550808d159a20cc1d4922d15950ea6124808d159a0e8c5508bcd074b528456343a3849202341a78acd071e288c1ba8363152229ac1d18acb00f64d5a1d1c08d159a09241c78a2306c629ac238863f110a1f8426b9348871f02ac10ec651043a5262124c08d159a29541b4836d06ae0dbc51e8a23071e29ac54883a3036b1d0c328826f036a070c12443a3811a29ac5488acd10662a84a50922d1596275c563439b8e52318a1c7caaf011a2b341ab8a6b06da28f41b48a9100ba436453f438d8e361cac3978acb136a2a821a0c08d159a2c1430c865118861cbc5504315959a0c3e08a8e2685e7023456686310c7e0b86557845714450a360468acd0c762a840468acd022a18fca1c8a2284b7554455741cb875e072c0468acd14fe0f141b48839089a2dbc78195510c3218ec5118aaf15420be40468acd10720c4c05784950f922eea0e5c08d159a138455d4183954200bc51140ff873a030409e40938e021dac388401d830603fc39a8c170212007474b87a1099637e481e86510c9e18643ba809283071cd460b801d0f32132cb62876d04b5024e4a180c90306024a07fc01d02121cd460b876b2e0900760848943099637e439a903d0ca2193c38181dd2d9e305c3ba801d22de024c0578f2b01fe072c064930b09764e2414695ab05820f0c4478ae3061e297a160c1db07810a3639a903d0c9e132c0848df92d9e305c00e916f0126250c0e580c92bf24b143288f2b23b64e945eb41cb8e6a132c084801d0e06139c1798251254903fe0848735182e132cb67801d22de024c4a181cb01fe1cd47c0903d0ca2132c0848df9182e5b3c00e916f01263cacafc84bb0cde220a12dc1090e6a132c38184e705e6094438b40ff82121cd460b84cb2d9e00748b78093128603fc0e5c0652b26032443c810b2d8903fe39a903d0ca2132c0848df9182e5b3c00e916f01263cac32792c50e061dd4afc84bb21be1044ad593891106230c337828d2e963df47d891fb2f2a03fc127848683074e24338888d05a5007639a8c1702121eec00e84cb0f5627644a196cf03b624940bf81830396139c06480930d22220a0e5c1090e6a132c3818c172e324a943fe8eec8307220408596c50192055c05681a9078105fead483f88217165c2a9401d830a007404941098e6a40f4328864f258a132c3818c1702fe1eac3dd81832622042c0fc81d703aa04241d491cd0396220412d96470d82054c1e08181035d072e9dd828c8217060c0bf8735258a40f43278651099641ac60b87bb01a617d400e8325075605f469387990f565b3c0ed94ef015a220c085843907e5060e39a8c1702fe1e643dd87ab09965b3c0e5818320d6034c69385f5110605f40ed83f3067a110415fd5a91cbd076e160827e83071cd460b817f0f7640f4328864f09961c0c0fc8227192a0eb472f91cd001a3dfc0e087fb0ffe257437c848882ff1cd481e8651008e193c26596cf0e06305c17981830f6a1e845d98b210bea034c0648eb102fe076c0e597a5075a225cb1e843b0911076e39a92c5207a193c60b81831766132cb678b210bea034c14a87a10f6a194438181dd03b6098443d88791abe59c42498b2e83b7034c7588897057d060e39a903d0ca2011c179864f0996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59a41c48eab181a128c61c80dd0c32216c5608a3b157e2a7c60290828233023408c81a323ba3be2124c739025a2ea4220843f067a15ec1eb41a3910a04b41c1921913a2068c463886f201a2e9430c806d10fe044412480dd0d162ee2124c08d0a9a216c5478a9f2ab62b020e5c1cb04921cb460294e51549074e4dc81d3078109260e58249152a2a3c793894c849335443bc9363157d072e52094e5147506fe0889362825b21fc096414f8956000a096c87b110204b40a78003001250748f491c9001208ecae78c64829f21ec0018881011a50740048ab3002206fc77d8ab4825b21ec440800300123f8c008941d025a06fc6da814f14a106fe0048011151a446416e4091957a2ab412e809082ff031c543409f8a7a14e4503408d813e29540468acd02fe2a441b488392aa213847818b6f1e1e2abc55d8a230c76120455087c91479027e0468acd02fe2a4404f8a230c7e0dd42088b6f10c20b84567409f839629fc43d81be8137027c04d41bf811a2b340bf8a91049229ac0df96ef155d06fe0bf8249037e2b3c73c81cb14fe4b8496b8573227613942808a3c84930234566817f1522092451e8373051a2b3c27e808d159a05fc5488249147a0dcc12d428d8702072c53f828d2b1605fc548808d159a092451e8373059a096a146c249147a05fc548808d07962b32124c24903fe2b1c0468acd106a05fc146842a84930e0466283230022072c53f83c307ea18ac56741cb811a2b340bf8a91039629541248acf05e60d3c1ae837306ea29ac51e8a230912106c6628011055e05fc146808d159a310c38d96af011a2b3456384d7294239449ab8aa0883705fc548808d159a072c52a841b00ca0a340ff8ac7106a310ca5084d7154226449ab448982fe0a34548808d159a072c52a8817002210ae621871b0461106e7a1852310bd0bce1248acf02fe2a440468acd0396295417986310c7618fc5578aa114460e3ca4c8a3d1f520f2e6eb8ac6874b0e047a1852320350c561138d7b1756030a179c08d159a2dbc1248acf02fe2a440468acd0396295443082e1811a2b3441a8ac70ec6004438d8481228e28f2124c17f152210640468acd108e09241e5901f11650b263288494852f078c46941839072532a0bfc08d159a060c567824902fe0a5c713417f8d82060c0bf81ab159e0e94208417f811a05fc52a8acd0592106c56382e10e4a1c8c51e8aa10f923c0c51142e183061412164c08d062a060e0c182c915760b84179842b035a12247dd8a6b1f0e155a1d2c08d159a186431d83a50c2512260468acd02fe295441c88470f1910ae0c1841b85922aec0468acd02fe295441c86c509ea1684b8c8dab159648b455042f383060234566817f14aa2b1c1798acb117e10ac362841b05da1cf470b442b917e060c17081ad034210ac17690ab09160fbc1c2851888570234566817f14aa106e9968a3c85e70234566817f14aa20e4179893f14790bce563808d159a0b2455d82e102fe29541798ac9042a5b2453542f3811a3ad456642c9830617e43604183811a2b340bf8a5505e62aec0c182c906da32bc51e40e181ba03821c6c4151db1060e14b808d159a05fc52a883903050bce14b808d159a05fc52a883905e62dba170c6a11fa20b84179c17f14aa0234566835706da0dbc5358a3d1446088407d92c12506185a164c08d159a05fc52a883905910b860468acd02fe295441c86a105932dbc14bc08d159a18c42928aae842b088476a8f7f1db1060e6618a6a82ff02345668297159e09240bf81831c4d05fe14b817f159602345668acf049210aa0bfc297159e05fc564964f04290a5e0bf9088838f0044621417f838e106c565808d159a05fc08a82c9117e0a5c1708a6b09122e9c51142e188362b2c45f83ff0e360234566837d046228f439784810e4a2a845ab8ac70f56422c09b88a885930234566817f022a0e320e3c08d159a05fc08a852b02fe071c5358abb07fe02345668e4b0a1e0b820e3c17f1576071c5bb8a7e838f124c3b8417f838e14140bf82c9117e0a5c0e3832d030602346218acc838f05fc1968183038e023456682f30719122638d808d159a00bc550872f0e4628f44f18ac683070234566863b0c7e060a179c87b14fe122421482f289131c6c38842f3811a366c56642c99596106c565817f0a0a0ffc17982c8838f071c567808d159a104431d83a589da2a820e3c55b01060e940bf83ff05e6071c15c82c709120ffc179808d159a22fc14b8c430e3613b4ab54297811a2b3441a8491158d071e1ff82f30ab60e940bf8297038e22fc244cacb09a60b260468acd235a2184aaa8aaf06c62b1c7d492e11445071e3ad855f038d0a5e1728acb19fe155a0e3c3ff00fe0b24a358485091222a443d8393038e0a5c4ae828303ae46722afc7c51636155a2adc4ed15420e942b0855b147a0e440f8855f2306134a2afc08d159a1d6c2bf8ac70abe1b6c1ff832303ba07d4508953d1be22abc45f8775251d15fe0fc933b0646310491e456189e62a840bf808d159a158451e8361011a4aa4566456187221f0c56385610abf0234566863b07190e960468acd09da1c34550855f147a0e448a983a48ac302345668c6d00f22844557455f9542156e0468acd0e5e05fc1b08c5882ff29ac2ad817f06fa13d4279822704523ca493843a986fa0cbc5cb84830206) (ReplayFast.packedGroup 6 0x1dc02f8c1b0cb2165404880ef90f2023203bc05f183618640508041014e59dc83180ee80bf0104001800900ee017c54f8aad0112029c1798a21158218f41f1405f80ee058c0bb871b0e821ccc0258195259e06e4001814f118e2fdc2cd887d00bd06560bb87330e821c6c0b1807700a2000c4638d97032a06e4a038671037e21f4aaf41bf8e66454443e96908373000c4448d94832b00b44278051018e023411586772b7d05de0b180030012014406388c710d641042cd80112a05058e001921908f501deb2a873f00ee2f741708d8a80ef59540018009008201440638aad151e28844e8834f070633e4016404180a2031c020801100ee058c001941d0012540a0afd6570ce6057a0b1c0a110ee01dc0df808c80ef01042fc816300ee21e4092801100a2031c00188c7001230a45468195156101de43c804102c601dc2fc8b8f17b2231cab24077909a1aac02880c707063aba020c2f3008221342fc887d00a204449fc404180a2029c063808d00ee05dc17981b90936042443b800327260f8402041b980ee21dc0bb8051011a17e400186770b3e501a0bbc077011a01440638383243221dc00188c7109a19dc903822b10762edc96d8a9680ef029c4268076814f07244af407780ee186431386231836286c5138a13143a0bcc00e92e904b2289203bc5f900ee029c724838324320c344e88d7b022202bc0bb8a1b25d20cf45094177822205dc5498a3f15a60a24551417798ee044435581b92b6e06ec19b8177148631e455343378eee13ba0dcca951a0e2a5a053c077011a00b40dc967b014d06e603b86ab0bf23764179802d011a173435585f916564f140dc8a1b04b24ba203bc08d0b9a1aac2fc849b00ee04240888337005a2cac0dc8a1b25d20cf61448a1c866f0cdc1788bb8866f105448a42f385c2008212cc7e104b1029e5a09677014d0b860508003070611ea167c089057b418c00142af81122de2146c733208619e4a7142499f0e00b2122c6e5000508ae54987bd16f107ae06a8cb924a505de9748371148504b65178e9d149904662148b98821b10a4a69410b83ae5c22054c1330171014608c8051021607ac086877502ee04b400e87331e661c0426684c51372068432281d3078202a4b59869b275617c2054c177021607ac0868775025a014439987011372046400e8f33098a06840e983c110f622040ab80a883a75e4c222962c815319140548f78834303a4a718189999208aa096c10d10fe04b20bbc87f021a05dc096c473025905de086877503d6042c028801d0e663ccc38084cd098a3ac414f820307d60fdc07481891cc1043643f8119005a2204046810d0222213c6fd410d8142042c0288249003a012c39981eb0232091408686452f26260493c8d4901ea3e0436281a1034e4dc40e9897c821b01441248733021607ac08c824504b643bc262808d0142000c00e804b29c6332415e822b168a03a44be87fb205613dc0408449021a0a349b8817703020f02146c119005a373477c4245811a0284001824900a21cccbba88c11ad2410430c937d048a3be2124c24903d9096e33a877e849307ac12480a127ae000c4468249014219dc00141f398ee21a466c81f2849307b408c802d109e21fc0888dfa83e7296c56c8ad30816290a0f5c119021601443c5887f005a07ac77a83e9072a3aac4278111110222bc45886a11fa210545a18645059e25041e041eb83d607b6440808c83d721ec001811908f600b4427887f1dad06e6509967b1475042e43f8051021621ec0018c1b0c8a02245a08111023234a4016410b80a2042c3a0839f17520464756887f2c42000c0448ec31729042e43d810b239201443a090410c8a046446381eb13b2315c44089251ece0f5c26296f10346086c0f992c325b1068e0648cac82bf1b4436985b11ae1042e43f810b02be07b2085c05112ca0464016887b00061d04085886b00da186459d8ae906720464756805112ca00b417b81a3041a4a9426c88811b9e0232085c88100a2259408c802d10f6000c6e6887f011a042c0dc41ed823200b4028896510f6000c43f8dcd011a06e62398ef8821701444b28119005a1d0443f81b913b2042c0f6820d1d5a2cec672833883db007472f90430ff6378a0dcc87b118d03be1f18ac0814f044451292e9144e2dac50e405180a20024096405183da029c07780a100062204a0e91e90232058c016884f10fe2acc4aa8ab100a230ec2e440ef90fe04444408119005a213c79840a79102046401680f1155a029c077918d1fc63b1a077c119005a095c05380ef14a22ab44408a3910fe2acc0468ab520da2ac4acd8a0a81df21ec0b18bd8814f04640168aad10a2220443f8ab3014e058c55a8fe31a8d029e54e811904ae28e443f8ab314a2029c55886db0e4e41b4a8d8ab508e6028400140bf951a29441a895c50372026c65180bf11ea03ba0f6ca8d1102023408c91a70059072e3398a8c834727a419b9601151d065e5268a4f051228ba08cc881023106260c4841282330464096c87b00050466442808d025a046400e87332cd221fc0d181cb243207b4a718227044613142a787750f5e1eec0648157177a02b433b819711260b020f6c12d0e6621fc4ec810b2cd209245e589750d86153c11387af03da057416041cb910a023446381112a4241040e59382834704b400e873310fe)) (q (ReplayFast.packedGroup 6 0x140368395175219f4322899d00a2031c3a08095146e047c50e802d06be0432078c6ad13dd02fe02f8a9f000a01b433e884f005a08ec08f406d80be2a7c0028051018e293c03688bd000624dc05f8ba901e200b4399823b1c922a8c50e93d9146d03c602880c7109e438a05fc051018e001402f8a9f089a0d3c4798fd880db01440638a4f00be2a7c322800516e241045d2802d073e213c00087331b19017e002806d071227442fc805f014221dcb0e405f80da3924426809500be000c002806d07123aac2fc8051018e45045278bd32c3a105443e8bb905e2023205dc00507123ef47558733051a2ebc120922f0452133492d96b50ad6090c190902d09e20f5204ac051018e029c078406d805a00d60288668805701444cd4005806a00b402880c71f0e053c04a8011005600d4016800500a23fdc063402b812a00448e4800500a200d401680c728da02fc00189352f62573c59d94f92a8201b44b78a4d1516286c25880bb2a1617848b6802b0cfe26dc1e6850c80db01440638005006a00b48e4809528da02fc00197b100da4d7caa0893529f204244b18a4f142a2bfc61986830cfe0b5a084c051018e001401a91c9012a51b405f80032f6201b49af9541126a53e43a090d7143a00d4016884f00a2031c6d896f71dc502fe01a802d109e0144a3680950bf200146af800926262944546835122e63cfc05f409580da02543a09126812b00d40168005012a293451a835300a219146af9228812b00d4016800500a2031c04a810903be5ec40018b3b19f22852084c0052392293c0368a5b006a00b4ad98a2f0212000c43b800500da296c0888288821300d40168051018e105c00293131af1025601a802d06a2014406384170c8a00146af8b98806b025401a91c91c9208ec036800500a2031c08d812d0212293c5178a570bfa2852084c051018e001401a80950476392408d930d05f2042450d8a251c3e284a084c051018e0be404a8005006a175c8e4823b1c924c3400880bb02120c4c1e2908d1516468c51a4109806a002400180ef006a025411d8e4923920422096ca5b05f2551a08dc09504760014724930d006a175c8e48009000600440368051018e21e4046811b25d2296ca6180bb1ab9046e3398733000a509c084c6730b8e001498685d700a2031c92685d72b9e058a01ac095000a01440638109006a294454683c5047639249d9403582120254322806d000a01440638e4904764c3401a8003118e4c4c5b4812d2da62c9cb424035812a01b411d8e49008e147c322832d000a21e443b8111006a1ccc61c97932c3213640a2806d0236286c54586b5207e18f4283411b80da0144593410980da001402880c7152e392406a81eb1a5603ba078c93701390256084801100da03c40928e49000a01440638095013903c607881090cb25064008800500a2031c04e8afd109a53fa078c10900a2031c078808d2a26002408d40f180a2031c08480f10396347c12e40f1821227b498d866101e22a347f18c6481e327b4084866101e2014406380051fa2057c3b7961282bf042433080f12e62057a0b1c3c505f200442ed89a120a20c420afc0051fd2294c52680510ede031a084ce4900da0014028810902be1ccc12f94e3044612840b18a53164e2a3a0b1c07700da058c50d8a8b146a1ad480c8a9682c721343558051209d057e028800502be031a084c00500a2031c084815f82be294c90a8a8e82bf014406380050d56213404e8de7116501de02f80771441017e311805e828b065c52d406d8e720284001800900a2031c002806d02be02749ee80fd104620fc65f801d149a10640b1802d04c2096c1ac8653028a43bc26281f717320074a7181a10fda1eea0b1c0050142000c02880c700da057c04e883f149a002407e93dd02ee0aba0afc0a1000600240028051018e213c016815f151a3fec20c823b2a81057e427802d00da1ce40508003000a0144063825f261a057c526910f1429057e002806d109e00b402880c70142000c39c825f02be05dc0b1816f1525058e8728163142505de32287392082028402890ef1796074c262807f02062d0c75393cf0346153c3cf888282c7251c512415f909a3c9ca738a3a80db01b44278e49005901b6050800300120144063800502be294454684192a8243945bc8bd30d4201b4886864d2ba5057e72480510142000c7008051018e0224757414f80da0af208dc879000501de31e8a9e80bf189c50e40418ce63622002c05f0d96010402f80a1000a24d439995cb17ba21e403b814f104e0354427802d2a42090444d889703ba258479980af0942573c008811b0bc22a3450f91fd1539053e6fd808c80ef1ccc02888770c8a410444b8c50800b017c0508051018e01dc54b8879000a023203bc04100a2031c0a7823b00ed053e020805f01422f740a78879011a028402880c71a3255220a7c04100be02845ee814f2b9e21f404686a702bd053e02f887700be01040ef80a1014e2f7443c8035811a1a9c63b84ef006a16c43fb93250eee596a03bcb1b005901060208a8f00be028456080771476053c5109655153e1184144414f951e0284560805113fa031a03bc041151e017c0508ac100a2031c4bd83991836186403b8aad029e5954a8b8a21005a06ec61986ad0d5e058c2d7867f0db1058e1ad81bb05a221cc497414f8082) (q (ReplayFast.packedGroup 6 0x2ee43f817e814f108c15988e881470acc4f340a19bee17340518830812b01e469786cf0be5008601092e0812304549a14089a9422a2a036c003247e29ccb9f8a9880d70044af64051ad4611ba01cc56d1f7e16f201ac00324422b6a016c0031cde389a015c0c10159008696b857309ca331496f913b226100260018a9911a20042002c6512079000e0368009007221dc0018089011a00ac053806b004200d427c8e49017600145608abd1fea4b6a002c02b0012029c035803509f201dc01687c5061a00141ca80391c9202ec6bd807901121b0404680211b9e216c26c80dd09f64e3a016c039001200ac053806b1c9200d427c80bb10ee000c0448051005a1e242318abc805b00840168d2080a3022404680090056029c035803509f2392401080bb18ee37ec66c80d4807300e40108111011202340358ead1bf500e6044802b0012014405380391105022643e8021011203540168b948113002401a84f90056029c0358021011201b443e81111c9202eca8a406d80a200b4036408990fa022403580210222341455f408990f2000c3c49495006901ae002802b001200b40108051018e029c08f8248805b008400480050056014406382cf0d4e0234892811f10fa1444016405f87fe01367d48f368073001401581e72ce90086002901700550026002802b072a0084002802b001259d43a08005005600241ff899d117a00e41ca809519ad0026001800900be2ab4682811110fa00e40928003009a00245588789178d017e01c8125000601340048ab10f120144063823b005a2c6c088887d178d013601c802b009a1cccae5404d807204940268003001200d427c96e30b862ab490d808d10fa552a026c00500560e5409c4039800a00ac1ca80390012000c05088bd0c12013471088cc809b00e4004800310f20134a9787bd00bd0136015800500720024001967510f202342e3803509f2267432c871b07fe22f4ae78395190a1b6c0d980a1206500e6002802b072a0084015800500a200e400188792cea079c0904039806a13e4ae78e43006a2ad4002802b009a21f401c8ab31dee28e2026c00500560e5401a84f900a2031c0448ffb0cb23e1c4598c1b18722c64016402b80d600ac0088035000a0144063804d10f222f4b10808d01224eb404e8b4b109e00b41c48b7d240e1c6c8b48a5114722ac450f949306d600fc41492cb04960c443ba82cb0786046a048c005009a22f4015803509f2567443c808d2c4200440968090809b01ac015803509f2000c0048ab5009a170c7fd80891c86351c888404d80a2000c015800914a200d427c804d13f2262a026c06b0056000c0048ab514a2001402880c701fa213c016895b009a2ac2035c0051d560e8401580a10006002400288c114a201ac9038ab100a2031c1e882f9006a13e40248a1f0412524c51c836b2a2101ae0028051018e0e241cf8fff005900ae084800500d63924b10802d0056000a035c109017e001402880c700d6028439c964927ae229a035c0bf00a201ac52d8ad310862d2a072c53f091501ae08480bf00a2333c035810d0ca6186405f803509f231dc084887910ee02340888113103e009423a8d730b621aac0998843144a55fc3b2877d0ef6216c35c8fc501ca57c2099c03529f63362089c877021a044c08480bf026604b455e414592623d2a099c877021241b455f812d80a244f4063411baa5622a2086c0bf006a13e463b8a3f021a21dc0888239148101ae03580bf190e28fc0848a3b145e014408d808d10f2333a08dc051018e1734122800500a2031c43b8b7314822c2c016406b82120014035810d10f221dc14d8b73011a00b4089906d157e59ec5134113817e00d427c811129f607ca086c109017e0144667406b817e042402880c7199602fc0848005000621e414d8b7300d5042600286450212000c5b9802d109e014406384291ad20bba084c0bf23ba0144063803509f200143228d69110a042404e884f005a08ec2ae8c7703d616c4086895b144a18f43228035007e0aa2086c051018e221451f96d51b81042600286451ad2059205fc03509f2001402880c70e665dd405f88bd1182000c08484a30c8a449cbc9838903d649e401684d9109e45049438a2f17f63e12084c0050e6600d405f88bd000600ac01688c100a2031c0848a53158236fc37a887d2cd22afc77b81128213001401a80bf117a000c015802d071230e430c88c100a2031c724884d228207ac68385b114b221f490d808c8057022401540bf800a1ccc5bd8f45006a13e482094e3041a00b4903834f00a2031c7568d2c80bf002401a8d85140500d602880c7006a02fc527805f153a0024001800510f2023445e80112c4202744268a9f1fbe4c7205fc00500be00d454e8009000621e404680a1154e22f41ca967517e60ffc39987410366335c32c809582660c9201ac05f0022001402880c7006a0254016884f017e15c47d9809c817f01440638005073e388477f800301123e1a04ac5ad000900d602f8035000a0e2439f9239012a00841188bd8812b00141c49239000600248e48ffb155a01440638caf27b900d68e4802d012a000c02f8009006a2ab204acead00be00440028051018e588444f809c80db0924063405f800a017c7a4806d12060012036c0051e92014400e900313a222f41cf8395199d017e05f805f153e) (ReplayFast.packedGroup 6 0x90c12c82632542550c28c92a2813f065c04f853b0ed1027e0df88dd02fe065c37189b3077205340a588e9054e0a140e7809f0ed105264218307117e1dd44548b2105d61a4c43d817f01de077c3c18781037e052415e81c903d20c441a78295090a54ac20a8f7f1172520c83b8242857b4a6ca1782bc862f21ec0bf80ef03be1e0c3c086e3037e0f0c45083ff02420c6c17c831702931f3c3af83b7076605244d9431785f2049436d8585104e173445c81390852098c18b81948b0b0be409286db0b0a090c12c8263062f4a6c0af81c90e4e07a437888e3062d161636d8e5684ef1b8c146827701dd160e5e981388b030fd440b42778dc60a3413b857d90f605fa125c1210496029465d81c884ef1a9c0dc81970f0206fc20c8d2b116a20a43e787d10ebe0ecc1dc8277029626ba2bdc2f9083222d43af83b2893b0bc4418448da686110eb808a430e5e2a9a1dec32118850d660cb81770eee044a1a8c1970ef205da18ec0f716dd099608a8860849f10340064249aede28ba060caf3032a0d640e440939d5a06545f1817e802b0044098819f03520204b57953f002a2ce40228443066e04fc43d81ed10fe0ef43f1809302662dbc1244093a116153c05a860501810056a9f96af0262067c0d281ad03520204049801508720e74a5e814104ca1eac3cc87bb049e15740c3831d0325099685186ff04a25a32127c2ed0f761fec1ce848d030a0502049c13100fe0204049824f20861c54389849d278637843b597948127013c0499618802b06a40cf8265026206940408415002a0d44127c24f04a252f21a8c703214e013c4be8e5506a25c6200ac41520861c54389849d002a0d463e2818723b60af2132c141027e0d44132885c8ae3049400881390ce63a3215fc073057d15b607d8b07076a416a2b5c73b19410b0e8f182c3065d010e39e80428a331cec28c40f3886a03ca286c5c70a19158639a89b489475a5c251455f8cc21a722aec6611105156e33086c48aaf198434c40138cc2004a0b3c66102cd154e33086968a9f19842a941698cc205a2046ca010119036606c808c82b3056404645498a9202322a6c68d0119151e348808c82ab0554046416182c202322a1c68f011914fe2a3808c8a7b1afc04645398d7a0232295c5430119149600b84f32021147e401880480870e44021451980ce15f2074c01701d11446008896a8a1f213481d40f3870e03ca119c7430465143611d92e48a13020c6414507910a575a282c603127914061d795f289fb1cec4ef44fba976058a27bc6471ad913be32380f489cb0964bc244e1ae3a049226bcf2502fd134e9978162896f2fb408944b584b21ea2258c2591f1502d63a496f0803f007c05a44ab9066244a252c83d19b5128eb82904c85271d3c14942178e86085a24dd39702c512669cc8162892b096475744939efe12da137c65104dd11fe39d847e89231d0caa2448b909e34b2244c37d271d12063eb95a488f71d3caae44758e6a253a231c73718011186a4f8162889318b40894445896a05da21fc693223510ae252813884f709ec0ca441ba746065220bce8b02ed104e626812488234fec0b1440bad8604821fbd71102710f8eba181b887c35bd40bf43d7ad46058a1e6d4a302410f2e856815e875750fc08943a79cca04921d0cfb5032d0e7ea2e817e8733474c0b143959ed6044a1c1c4991c1d0a4614881c8869756a465d40f79fae0cdc1a780f706d20dbc41c8a1b06962a5c123922d1515091e0228743048d0d2e19b8fd701ee0da4110836f1436211c65d90e12b52268c5eb92b0832719bc04640f79fae0cdc1a78a4d06ea28540c98fe9069603dc1c18a4f008a1d0c5d182472bca348a1c1c19314a60d2c7f4838315ee3f5c19b8389966627d20c9cfd7066e0d3c5268375032628521c1ca4d1fae0cdc2fc8fe901ee52849168a5714b656a4b82434b9fae088419b40f7866e0da41ba8a1501ee0d3c1a58369108e0cdc220906e848f08846d68247216a3ada1afd301099619447b287ba86b7099c9b042e5902a2044172816486a729d466f888c8057529401542d39f0e0652001c00305a50d4600183a6867b000c5894337800648da14ac00305290c6e001831a8643000c866431380064caa186c00319c50bce0018ff885e3000c28442ef80065dea003c003000d0b860018f96858b000c16240198006006216bc0032df90b46001925c859f000c73742bd800622da157c00327790aa600196fa8537000cb52428d80065a6a136c00327cd0986001942884bf000ca47425d8006493a12dc0030d3d0966001937a8497000c575424980064cc2122c00327ed090e00193a48483000c9dd423b80064e9a11cc0031b3108ae00193888453000c9b2422380062dd2104c00326cd01d60018074814b000c05241f780061d820f9c0031ea107ae0018f7483cf000c7a941df800631d20e9c0030cad072e00183aa8393000c52241bf8006263a0dcc003153106ce00188c88343000c32d419780062b6a0cac00314e505de0018ade82df000c4614165800623120b1c00315c5057e0018aa8829f000c32e413980062b0a099c00315cd04b6001865e824b000c55b41218006297208fc0031455044e0018ad48223000c3ac410d84da0e7402440bf800602fc57141098206304206ac6a7018f21f404640bf80062adc3408011176e)))) (q (q (ReplayFast.packedGroup 6 0x104089877526020d440d9816310f6334c5e28222820b0c0405181250082044c082887b02fe0be409082fb859a0e92082c10f06020cb4051812503ee010408980a11052208c3ba816302ca0d441d4812105f60bf408243a9846a205c478838107862c1444885870ce21bec12d43018146049405081b90082044c3ba819505e20bdc090823501a221ec0b18351260205941d492d706010ea62668da10df60c1610080ea8603302409c40a38082044c05185d7057704cc317889502bd05361a8814c856719cc07740a3814602840a6c16310f605340bf40a3814602840dc80410eea0d443408db5110a059408981212e721cc4ac88c572bc2225483340a3814602840b1887b062606e4414826196f205fa0bac2f90af902ce264976c80ab01544a28796814f0c4c6a340a3862604e405081b9032e06fcac183bf1052065c68287cf014d0286414882f0082044c059810f04c20494050817f05e20c1417f82f902420aec0b183510d02028c0a4817502720c4c1598dec82eb0be4090882908660cba0a4c1250c5e15840af40a382c60be40908125014618bc099815f058603ec7a783152911028e34082f902420bfc182810f105205d40a490c901460b0c18a91e318be49b2051c829105e04e418980a30bfd0aee178817f05f204841c3812507fe553c3f983a5015e07e445284c3075a04e409980ef104619cc69f40a190f602840ca82f70242010408980b307260fa43ba8b03114a562c26186ff0752058a050c1ed04c2049433980b31c5a04cc1898139065a043c414882f105a208c05090af05670acc864850f13cd098605988290082044c0cb81bf0eea0c041f2826105750f961808041022602cc0f682bb82fe0bc417c83870242453406882ba820b04e40208113032e06fc3ba83511e264c041df815f04120412180c0b30602150c2a681ed02fe0bc48c582f902410c06059804102261dd4180817f05e20be41c381211f7a3ea40b1922f07531cc41a84301816620a40208113032e06fc3ba8261a8aa048417b82fb05fa06547168387086a04e4189887b02c60d4498083a902be09841df810591fe232a059c10505e207b4082819505e221ec0b183510082044c059844d032e058c33b878505ee048417f8823037e1dd4398922f02d60f9444840b3808204140ca830105e2047c41788230226065c0df8775024a0b3c43d816306a21e1c34081ed0166176c0af84a11f450fbe6838138877304e4189915c860716ec62e42f58c320b3c88181ea820b0ee40b18351065a047c22688290082044c3ba83030ce20bd409082f902fe07b42a986a7260207ac8f690c9020a22ca17ac3030772058c1a8804102261dd41be82f51f7a1cc491742f585ea04dc398850a86070ee40b183511046010408983cf02420c0c1e183fb04260ff41f7915f02490fbe26689a717dd0f3e0cb816306a2047c414882f0082044c0df877505f205fc0f686770d4e2704457812511be4c040f591ec8753058c41184dc86070ee40b183510082044c0cb837d23960c8c0fc83a9220e0c0c1e7930b07de2eb42ae43ef975e422c26191bd21fe096c081860b2efd0f3e1be8c0d0ab90c0e3ba81bf03da05fc182830307de2ebc1e7930b091216dc3eb873110210f3e4ec91bc87530104089837d064607e48e583b902c60d440cb81bf0eea0ea42ae817f060a0c0c1e783ef82d633c41df848f11950f3e1be832323962ebc84581eb079e04943408b30879f07e403c922f0a7e203488e43a9a3960df421a8c0d175a4c2c5d784c3237a422c37f825b101e0ea21dcc8290082044c0cb877510f605fc17c812107fe077c1ac88a9117e0ede6a3817686b31fcc10081ff03f2553c1be83ff11323ea425c8137023646f42b9930b0dfe0d24398924880831b8c14680410af90c5e30c905b02650b4e413828504b10a96211823b938622c20a5c8bf07de09d422788a90fae3a82020c6e3051a077c020409f8d4e03ba020c775032e1b8c1468359013e052c1d7823b0bae1b6c16982a502420c5c0218041076749cc601873d04425c8c0818dd12c8e4a7c080404183720ebc0c3811f008203ba18ac53d0a7200320c3c381065e0b0c8f180fb1d220c52021c8bf07fe1fccaa780ef008622a40c3855700ce081484d91e328990ec620a841924e60cbc0dc837d172e4f2c29b43178272090c67642a585a60a9407782f38b8e19cc14282bda12e047a153c34f06d6418408f42a58dc608ec09c82432e5d0a1645d8b2902bd09de0ee81e905e6072213ac8bf1ead081e1b5811e839f36c40dc414981ba03ec0a4414b8dc6052c0a6c1b91052077c5bc414b875e0bc417c81210bae22fc1ff91cb06fa1fcc454804301de061c2ab8067213608141a4944d01ba478c0a4d0d30271027e3718359051a065c3ba812504ee22fc43d817f062e22a459082eb013e0bc417c812108ae0df408d409f8dc60d6413b8125051a22fc3ba8197062e22a459082eb10f605fc0ef809f0242115c08d834f06fa09640ca8429117210a417588bf0eea1f1440985190a4d027e3718359051a09dc3ba8197062e049443d817f01de1e0c3c081bf02920f3c46e809f0f9e1d7c4e189b302960ee204fc8bf11521a4c43d817f03be0af443d817f079e0c1c45f88a916420bac07781df0dc6027c45f88a916420bac349827507620a9410381d51172) (ReplayFast.packedGroup 6 0x2f2c081853d19121844177864b18be06e405283c522d602f40fe8db500a907f608987750aaa433a0ebc307050e0a2c3c3828f0efa058c0bb8fc30e622f2c10183e7020633ec75392a1069e105422d81b883ab1a9c03f81250082044c0ea87310e6a05dc6c2815e83ab065c35381d50372028c03f801100020964121812501b70cfc83282bc8147010408981970eea5ce409080a306a2058c06d81b910f6077c0bf81d5878a15ea06dc0410226036c12189eb04b1036e020877501460d440b18177032e036c87440ff838a03fa0c4c2212f29036e08981310e6e1bfc73d80db031221ec0bf8429032a0884b044189882a044c39b86ff03124f0c7dd887b032a10a40bf418982261cdcb0c40db882a1cdc24884bf09760654201842908a205fa051c0410226028c014877500fe049400880db031204e418981330b8a044c3ba87370dfe12840fe8029187609d20c4c4150e6e3eec0ca842902fe1bfc0c4908b097e0fac17e41898e6e315c01482ed03da419c3538c3b1029054e6fd81ec821b0bb4086918280531cdc121825908c608840148bca81b7036c0854029820600a2085c3131165036e17681130eea1cdc62b88b10f8a205411e90668147010408987752e72048439b807f0372028c65d819501b61c4a051c1132e72048409287c52b521f5c05181b90442042c0bf826d25620d3470e811e8217106486b8bd3023e438409c40db841a036a074c7370fb2087c1718717102a0e0c37f40a384be028a064c5c703d9028ebc6819480ff01040898775014606240b1835101d205fc00e89d90e62082c03f82ed016a39ec064810b02723a6c5bb91f70329042e3988e7b18ae2494833800d102a555c3e28b1b032901fe851873102fe01fc0fc81d50482090c12c96092542591a03fc731041627640bf807f0272090c120922f2b2201e41098fbd193e472c1a7811f2352065203fc73104161bfc0858bcb00fe1574046410b803a1cc462b9067041609648088241060a068c917407f8e622f2c080807f015a17ac2ae83150c2103a60c4816306a2028c020811301421dd400e89d90e62428c1f5820b01d2315c21b906705fa054c188810b1795054e85187312d66075cb23806902a60f02188d011060a042e03f815d02160f02182d5a905ca49c217ec731026202d473d845081d31cc410589d907d6007412180e9032a0bf409882ed016a39ec74d815701920b040568415087203746e3820d06750bf600e89d90e62082c07487310dfe428c00e82fd27865a8480842fd81061f5c5a2871281d30fac8518731086a3324074810b078205740ab95a92cda01a4b8c859110a9082e26286fe831321ec02081130eea065c05080a3031211f458781770efa1dec10584a101de0b1435382fd0392561425a42fd803a057c2d88dfb02ea047c17a90a48417044c07786a704161bfc38285f50e6e077405781c905fa0484457881d02ea329408f42fd82261bfc39b81c90bde186423e82c502ee00740af85b10bae06fc22b811f007e3d2cabf893084170ffc20089850806133437f87050bea1cdc10191d702ea22ba0e5ccff0329062605180410226065c0c4811f0a861a9c338847d003a05dc7ee815e8313150c353847d02ee351c0bac259048605361c3903082631cdc78040a3829a047c05181630082044c0cb887b02ea04840dc817f078a04c42a186a70af504c60dc817f083203bc0c48131122a04e2098c647055a367483b80fb21fe031427a8ea70262156a0c4c1df092a05fa0bac01d046a0344166820b1e723ea457c82ad074a07e437d81892085053605181630082044c3ba810f02ea048443d8fa9029a06cc00e97391f86276439881f91e861bfc9178c51098a4ab40a781cb03462f2a0bac0a302c606e443d90e502fd0536026851d1e85028e020811301421dd4442835102ca05343388887111605d417e80a302410bf60dc83670622077485142a583da05fa0bac113023e4c04442816513b21cc485186ff2a86131414c80eb00d2093406782ad208505361a8804102261dd41d4888502ca028e00e9739060902860208113032e1dd405080a3023e05341df8175054a07ac17a8fa902c64c041a842a58372208c0df82a5083210840bf887b05fa058c3c381bb13a61b4a152c1b91052208c0df83c902fe21ec17e81630f0e22441ef82a511b90f264148823176e058c0ef88b282eb028c08f80a1037205d40e48041037e158c219817f08320dc40dd922b22f644ac22e83c900a910ce43d816307cb19dc0f64305a14627643988304879f1a9c0f643bf824220a40ba8823013a05fc051887b079d0ea609083019b6a06e217ec785055721ec0b1414d81420534020811301460b3c092882f10461dd439886ff09420aac0fec1fd02c50aae41788230566176a0fec6810bb505d605180a1037220bc411804102261dd40ba83510e9207f409282cf22421a0409081ff1aca1c1a0fec041022605d41a88775188e0104089817506a21d24050822d0372028c08f81970eea048412e8367185a07f41558069099a1bfa155c7850f0e1de408f81bb037e05ac472891f055505d60b182fd02ea048217ec04102261dd4b9c41058c86132c26d96cd1eca3ea460980670abd028e18080410226028c09280a103720bf40828bcf02420be40bf81ed10f64b340b142fd8146049405088291046)) (q (ReplayFast.packedGroup 6 0xa546708005066e085c18887c907ed0c46165833d1a0e5c3a182cb37059700140308295066e0d3c090835505961eac3dd822b02c6047c3ba8311038a0bb43ba8f0685970b2c0b1822b02ee0964030877506763be4182433ba1d222cc06a8196862310dc6e0817e85971e84151c33d00c20a4e0bb8cff0af905560e18e1901f20a8ca6481ae800b05540308295052605dc0908355023e0b2c0af874f000a0e9c18887a1067a1f241f743118eea36440b142cb85261dd416587a10456058c172c88d0cee031a165c155052601840908355066e0d3c19e8b0f05ca0b2c0b1877500c23be4149825911620c1621482a4859705dc2d8811f04b22ecc0e288b10f6a1dd403782cb0fe90b963ba8600852705543ba806106ae5c3c14983cb0e5216c417287a121da1fba172c22b24590a4e149806106ae33843ba8337052a09bc1d382e50f42364452f42e599c20a540aa970f00c20d5c19e87c91a0e294a149c1552e1e338414a8337176608ac39b922d0796011423d8293081a01a2119cd9f0795063e20181d882ab1eec3d68259052a1d2419b82ed00c20554670835718ae0cdc0e28061069e05c65298bd316ee105452583eb090505561a7812106aa047c0e2806f18ae042a037c4150852120c1f5817e80c30a540b8823314e21d2419b82ed00c2259c524818f14ea01bc0aa87c5102a0b9407485bd031a159446f833c85cb01bc14a8171046629c43a4833705da05543e288150b22128a0aac06f00c206540c7829502e208cc538833719c20d3c17288eb02a90b960ca8ce1066e070c0378061031e08cc5388171052a0c14074c00d0e9256a407482e513b216f2182c29502e208cc538874918ae34141fb41558e920bb42418305039a315c0aa430593ea06520aac6a1039a1a9c3a48925001a03e40d786110c2e05840aa864709e64c1c03484cf2b5d01be0ca818f02e208cc5388ce1066e1dd40ca8a75149220e40378352831f0a540b8823314e21d2419b82ed00c20654670844d19ea1eac0c782e399ee419a155d4a1075508ce03083cb032a48cc524417182e20eaa0c8d22d2e1d05c603083cb29420652030c311032a338414a87c9039a0fdc08a874300c20aacb878a4906de211c19b844d08f600741d381bd135a22bc36981710f9a1f2c0c886e0837b100c25d4061832a338414a87c9066e06546708061038a070c14a8045069e08cc23d874f052606f40344233860a0652030c2e3055606546708295008a0cdc1a787430f920fdc188847b052604d400e8069081a12ec030816f0466121a188c19519c20a543e48305822a0aac17e970e85c70654155970f19c20a5419b826f074e18c417182fdaaaa0eaa171c19519c20a54022834f026a06546708337052a09bc1d386310556011442387c907ee0734a42806108ea437407f42ab832a338414a82ab06be292441c8337057a1eac3ba8352857b0aec3aa82ed054e2052155c337052a065467082bb069e1d5402282ed0556236a15dc7d7042d0aae02287552d620a9e2dc8216849f070cad441bdaf02093a0c7c8bf05da42a43d88991130a0762030c0112e1e01841cd83ca80c306f42c983a70b4a32f40c7829519c2189402283a7069e356435580610dae19c40d88ef3032506f6b878625037a27cc1d541bd852a17042df874f192d063e31285f9108e03740c78357039a42ba0c7c5f901ba3fa48574023808a043c22684a10dc613e425490af204a136429785a50ab21b4436b80230d06063c0de428f8642106c1ab836308160e3c512955514510a2e32184db25ae13b471580470a5a15bc2c985be85130c1c1b68290814f065c0538176850f1d3c0024275a47657641a3415d811a05742ae426d8702562a12ec7311795075e21788e883ab0d5408f40db824a19cc6c481b88193422cac892f28147396c09c407fa6021d241768f910dfd00ae96b84c50c8e4b5c8e785730abe4ff40be81f90055015642a8815049a0f9a020c0410226065c3ba80a30392015409080c902fe01fc0fc90a30e020d440bb8b0f0e6a058c0af81cb0fe60a240dc40bd8e6241f437f407f808201fc0928055024202f43ba811301b60804851870106a205dc39a816302be077c6c240db8082065c03f8125019205fc05e8113014206fc06d835102ee2c3c0b1877d0ef6077c0778d850b5222d40af89b30e6a05ac25d40db808201fc09280550242032405e87750226028405180110e621bfc25081d501b61cc437f8c571caa15740fe81d7045213b41c18c8b060a14f4046819284534044b0581030911075e3988c570dfe0594af08587070649e20eac1130eea1cc437f84a1017a241407740db9a9604e2064c07f024a032406d86810555036e02081130eea036c39886ff094201fc05093b70249028609282bb059d015602a817f0142036e1a882aa81431dd4020811300aa05fc18380a3039201fc092819701421cc40eb8c5703aa096413682a7214621ec0ee816303da036c12e951083ab065c050807f00aa05fc09280c903a907f62928c890a7a2f2a0eac3cf002207520ebc125002204e418982430b8a0756457875d1061015603f812500aa02f6340867301de058a02ac0410226028c1d7830703aa015439880bc80ab028c03f81d5075e0c1c02080a1032e015405ec35101de08a202ac0110002090c089825903ae072409281bf0fc2) (q (ReplayFast.packedGroup 6 0x1cf419b82ed00c20d5c03f8fe900460f2c31d803d078600141a787d7102a16940628f1109050316030835700fe30f4529407f80c20d5c0378a4b052a0cdc03f8439086e13d4062873d01ab56a438840c580460f2c00a822b032101fe01183cb0c760a5400a822b007a0f0c0028071066e0d3c03f84851c3205bcad4873d1886031462b80e880ff008c1e58295002a08ac19b82ed0321008e19b829500e2001415e970f00c20d5c3e48a530c4a008c1d3801d05f9008e030835700e20a543e48a530c4a3fa419b8005057a5c3c3a1801514be08ac423868108ee0eac0118d4a80df0a54030835700e201bc1e587c916ee294a037c07f2e1e01bc6cf83a680ff0a540028071066e0af41e582ab066e01840388357052a005452f806f074e00f41e1834f05da001415e873d0c621a0403f906721d6205203fc3af0fae4d2c40a84830b4a3d32037c061085201bc03882950e7a01841ab8c230d4213bc7f4406fae1e01841ab801514be08ac4b1920501e23e1a00ac06106ae005201ec03d07560a5403880d9063601bc3e483d8807b0a5439b803d00fe01841ab80d52e1e43b443b801d06750356002829501b201fc3e2833705da204c45f80d481b301fc3e2803d052a01841ab800500e20cdc1a7871b018a007409883cb0dfe1ca42668a5b00d20bb440a81c520ce315c0b840c58e3601841ab800500e20a5419b83ab08161c8c1768815054e0f2a03fc07f007a01841ab871b052a211c0028071163622bc52586a11fd21a9c32380ff041639eca5280d9018a02b207fc71b00c20d5c03880f5081501fe01e829500e201fc1158c43022a18ec3e483ca81ab08ac6218071022a18ec8b183ca80ff0a540028071066e035445f807f06362d4c1e5808f8576023a06ac06106ae5c3c43b833d10f603fa01ec3a7002201841ab801522be297a00ac87b210e03ba002c03d052a0cdc0388015000a0eac1a782ed030a01bea5083ca807b0cdc14a8071002a063c0b18775007a36441d3403d866e0a54038801504b20d3c1768061007a1e743cf81c500de0354459403d866e0a54038801504b2042c09a834f000a0bb40c2812107560c6c3ba8061067a0b8401e8f890de61c6c0ee826b1dc2086c10f84f324e205ae0628900807b057c17b81bf069e04e418982090e7a20c437988ff0ba200f2085c135066e0a540388015031e058c1a7800505da06140af806102420bdc0df83ab06361dd40b5880304b23644092864702720c4c08582e11062173c2e886f3007b07740f182731166233c01e842f0862265c4d7410b869e1e743cf81c500de042a0b5c337052a01c400a818f02c60484176816b0f3e07641f6821782fe1b94063416b866e0a540388015031e0d3c00282ed02d62f24b74813b00ce1cf446d416b800a0cf419b829500e200540c78163075610546c381250c8e3ab40854135869e0cdc14a8071000a00541768185055205ac323813483ab249418a80f482d70c4c09c8259069e0cdc14a8071000a0054030812105ee0bb40c2816b02be0eac25384af031e058c0df831b0eea07540d881c52b021b5c3cf8503067a0b844ea883111c2174414b86ec83ab0cdc0388015069e096418981d517ae04720eac337052a01c40028015031e058c18d835e831f0bb44c888bf031d05ae0388015000a0d3c14a833705da05ac0c2c0450eaa236c150827282d7186400282a9041204d60388015052a0cdc1a782590e7a3b8462b892509e63524006861112021a8406288af04362e42038c06119c207540904015800a1dd400a817700e2057c16b8135161e336209ac259000a01c416b801502be05dc1d5877500c20a54116833705ce05dc09081bf089a16c43fc887702c644e43018f1305b504be18982090dad01c612c801502ee048400283ab06361dd40308135025e0cf458782e10dd61fc46a38b1b0dda27543b389f1233e078c038412f852a0184002801510ee04ba0aacb77027104d600a82c4825f1f2409c87b916ee02ea00ac00507560a54b8780150f920454aaa40ff99fe292a00ad70f000a0c6c1884005852a0cdc1658ce1002a1e6474b87a12e1e09bc14a82cb002a1e64b87833719c23a5c002834f074e08cc39b80452f0204d4ab0800d08ea388c07f4015825e0a5403082cb06ae33844238005066e0d3c87682ed0e921eec0e2830502aa00542418353030a292c0a0842911663fa46a48ee0802b1d2400a82be82ab0d3c19b829500c200141658ce106ae04bc87687ab14be0c143dd816b042e1eb419e87d10f9e0d8c2268355001a0634370836d07960e9c31a8295066e0bb467081d30d0233740aa436d842e4a5c3dd87490f8a06a40e9871127824b64027825101fd0d7e3ba8f0486ab0a5409787c52d2d0c163dd81c50f5a0bb4182864702e10c163dd80cf038a0504bce8f65023a1bf40d48073230504be18283a7025e00741e5412f860a0e9c03082cb06ae338414a8337069e0d543d58a5f0f76033c115874905da1dd477c85470bea17c437e84c5230609cc10d812f02b202b21aac2cb0eea5c3c3948cd884df09bc19dc22b062348b41e5430580c20b2c1ab8ce1066e0d3c18287990f463a5c3d081c5166e10542148a4b07d605bc2434305860a0cec18883ca86770b2c0308357069e0cdc67084150852292c19d83538f7607141f6811c8677367cb8743118596) (ReplayFast.packedGroup 6 0x21dc134881703d6009c43d809900e20a5414e87ab10c21c6c37f8c51245e1c0410585eb03f232b412e429d902e0a5e0f588610e3608c44a84295902e07ac04c8071052909ce5bc90bd115d009e077887b04d2205c04c8071029e17c406982731322205c03b814f052e009c628429780ee556458f933e84e7211c139429590c21c6c16b9259088509ce1398a95151e539454b427384e62afc5608287a3f229f2139c6b1122a2de4a2894e5150909be16b886084d725444304269813206ee43d80ef28da556209dc9bf11d9026643b809881db03440764099837204ec04c8b21080a06ec0bb8fa9298a07240898deb032d06ee09d81b901322c842028817023e06ec2a186710d4e09a40f386d284d3026409d86710a862c8420288170372047c0dd86a704c607ac36942619e860fd43da84cd0f4d08ce79d815e8277026409d80d10b020ab409c817f037247c4077413b8276078e0dc8b0f10f6077c654817e834b090c189816996f215f209dc13b037221ec0bf841904c6160a09dc1b9023e01c409d83c307ea24bc0bf413b8276044c04c81eb02be06e408f81bb00e205a405781a518f207220d2c0af045a0dfc03a901d069105a60af8041121e17d419481c909420774377413b83d6057c0dc811f037602640388bcd039200fc91385f1029e1eac57c85f524021bec262922f0346097208bc15f05ae336204cc1950372469c077407180e2045c11280990d2606941a7887b027603bc0b48f2103c508660f8821883c70d1c9328103001a34c41d180790bd6182c5e8416980ca355c2fa84c102023d8c056940f02d104ee1a781a500e2045c09d8415068e03740f180ee827704ec1ba89a3184504ee09d8a2083c7079c0f18375143247c451041e3908e268c0c6cdf7151d045e04c8693034a0d3c47880d1102e06340f885f5098246c40568e15027a094408b418d81321a4c06880ed00e24b840d282cd0b0202241b98a3b14661aac20c8c2281db131c5a3409980e206941a78f43102e0c9419180d300d207ec1124071834a06e40f1834f00e2037411988f1102e0a7c04c909b0691026611980d1034a205c478829f1642101c7a18581021e01c406e832d060e08b40f883790bea248426088e7013202b4076818d02d203ba119c1a50372047c1b881c900e2037460141e385f6047c1b881c9299e07fca9d80d31f5a3d0a038c1b9034a01c40f181c906e2047c47880d1102e194414f8f4316423a8a0f1c34f034a01c41198b212932078c0698069087e04e40f3885b01dd078e19285f5098e3d0a038c1e3027201c407742178a7e01e2038c1a50372085c068804910f601c2119c405298901c60dc81a5042e034408f837103920d3c1198071180601d41a297231ba24a7a119c1b9034a085c068811f06e207241a7840918060724081823300ea0d12119c3432836111a10cc2191a620d2413481a90572111a10bc34f064e0c9414f83f51e86101c59082ad0be217d408f84c106e207246ab8f6302025e2c0b480ac83c706e40d285f9109a03bc358885b00ee160413041d9880a34ca0d2c06d01824b7c1a781a5039a0d3c03681a501824b7c0dc8139173e05fa0e6d46d184606be18989a306ba07320d2c3f5229902260dc8089152503060608af5037106660cc9216820f089c0834191832a096401e417187fe115a0b0c87b044504ee3558c22826b5564077401387d20f0400981ec8217034cb9c87371bf21334262806900f2086c14e40ff8e6a13b480840e99a9e183a038d21d00f101bea4e87ba80c31304176873d102a4f042dd856f04b50056030801500de3ab400283131be60a9201ecdb902fd00160378295066e00f40308015000a01c415e8139041200ca037c01500de21dc0b1812110fe085a06cc2ed0e7a02167cc856508aa02c2037c25900de00f40028071052a0cdc1a780d901d203fc3e295a90fb237ec07c8439062a021207fc34f066e0a540388005007a01bc06c80e9029600540b1822b0e7a010417680f1086e3c1a078c4f50e2103a60a5873d05da070cad4881501d2164c2ad81ec81d31cf4ad488150e2203d427a8455027603a403388da81b30cdc14a8071000a00f400a804102fe03c47ab824f01b103c609088bf1b82058a06cc061002a05fc2148337052a01c4002803d0e7a096403782ed1eae206caa18bc90f8a56a4717856f035a0694bcf819280ff22fc233934b089622a4750929080df0a5419b803d000a0af4038403d802a00f4038829500de2c3c3e48d05027101be01e8071052a1f2400a806f02c605dc1158071052a00f403f828707561e24172407f802a04e40378163045604841d381330b8a1a042ef830b112101be43b806e807b00f40778015007a21ec0bf895700c101be00a82a2807b096400a817700c204840388337007a01bc35786ad00fe0b9c4d7407f802a04840b18177037e0364343868500fd036600a812102c608ac0bb81bf111a1e3c3c880c59e2626aa042c161035d01be0bb815f0b62058c0df8f130daa1a14037807f93c226aa037c17705ce3c8c1ee88ae807b058c7898177021e113401e86af0d5a0b9c370403d82ee043c226802385ce3c8c45787cb0dc1005600a822b00460f2c0c8802300c20d5c0378a4b002a00f41e18295000a01c419b834f05da01fc21b8e192b520034074821f232e02148c1407f852a))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c002804507fe042440b826b15620aac1908d54855700141ff8817002202ac9168aa284d7001402283ff0546042440b871d06b62ca40604109856e0c84084839505562892084c2b7106a0c841ec82a3008a001415b837d04d6089c67d81090a6e0d2408893af082a366ca08426b85460adc00280450fe6553c1ff820505320f5427a82bb0c320b3c0f59469097a09aa15dc2b7106a0ef215bc005054601140f8d54f0fe607c49398c032e42088420a930b09e2366c38c42ab9a1228fa0d9cf7f1e2d01161518847000a0c6c1558877056e2b4415d8a81013a0e1c18d822105721c6c16b804503663ae215dc8471c5a5d4a15bc2ab06360a8c423871d056e0ae404e42b78e3a0aac18d82a3000a0aec15b8a4b05122c0215dc71d05460aac18d82b9908e438408a8856856f38b41ec42ad943e0dbc52842ab85560e545128c4514ad0aae155818d16010aae38e831b07b20a8c18d92b3054f07ac62142a390ee0a8643d809f09690a763e48270852b00440e396a716de5e1c20d428f8c7e28a2143c28f188509ce35384b483c71d0c7bd41bb956a18d4553418d9cc60a420c4c689156a105c31a87c9154d028667d8d3681130054038405f80be0012032c37f0f85003e3ea8e5e800b0014044806501420194002812501de19cc2e3800f01121eac0088d6516b50196044800500ca05a61678267112a04ca032c87b037603bc0448005002205a40e38b6f01ee061c1a780650f862a2c3978a34830f211c353818882d3211c60c40db844a2dba044c089000a049407786730b8e044c0c681690486036c09089c105a6047a06dc6a7000a036c08f90e110f6061a0b4c6a702d10636353825904be22ca0b4c1690371060e36d8783288102260028011013e03bc0c18a8d152602243188d0116de28d407b955916de211c20a927314c65aa419887c90319060e077809f108e00140c181e31561060e002800f013e03bc0c1884703c718c4aa881898ce622cc22986d28307375c0088a39196e52846198a1f153a299c1c582210ad504d6736815e818304540e3400f90ee003a026c2d9058a1fc2007c1e3108e003c85e809f115d003e0c18005009a062406095511aaa5bbc31880f706e61c6c13c8135112a003a060c011196e48b450f8a9d0f922ca451c80c10bb104d65d987b5080e148c15b8a30809b21ec0268134831321ec1394183800a21ec1438189052a211c3188182850f06241438295952e4fcc5494183a35a4d846b583210e3a42fc0c1428783120a1c318801116de4d846b58445165228a2143c847052a09ce423946504e6341c1434273a66a09cc54242979e3e296214ad0bd19dd0a2e19783810ad909be1ae8a650e4629b2032c34f0e6a5dbc7eb82250f6e0e9403284ba84d3076412941f5ae762ad20c4c8472c2e4d4a0c1c4e51b62076450c4055a0aa0482007c0111966071c5b7871b08860da48a38a4e80131cdcb828fbb058e0622002c1f5003a21dc004887b02fe003c09081b903ea060c0778055069e00141b28b350391015635384190242065c0208269034a27647e1873103ba315c2de8da50c021f1402a8e5e84d31a9c20c87ab034b2c3c45a4183834a002600780f7108e07d41348009149a21ec53b800103062a2c4ff826e830709a40078a4d01ee060a137c115185509a600781f5003a09a47e181dd04de21ec58e80f7073e30aa137c00f10f609bc5254269801e03dc43d826904df106409a426994962a142568a7884730e8451387c9148107d643d81f5047206e40bf841904d203bc35384b104c222d2134c239034b06940dc423983ea21ec11c80ef0d4e211c45784b104c31f14123cb6d1c5613b459481031a76331c2ad8101008e3d7211cc00f01ee0c6c13841f590f607d407782390226003c1238121037205fc4a381c921c2439408f42478d4e12c211cc08910f603bc42382391a5629e211cc00f063603dca6541f590f6090c0fa8209001e0c6c18e41f5837205fc1898b7883b30e2c12341b38e360c841c58cfa81db5aa49bb84490e3a4bf204cc01516dd01c66158861169e296a013d7770271003e0078f430d26026401392e101da0984038820904d2218438d953f12a1009e0078f43036610fc0f3869304c20fd404c8071004e079c5b7883503b106ce134800f1e861a4c130809900e20a5a026c4191509009e0048b6e801f21dc04c800f102e009c2a1955910f651b2013c00f2932009a007c027001e01340d98543164209bc32185f3097a0ca411c81f502022d6430880ad09d2069c2ad426f836619c4013804d013201c40f38b6f03ce20d499b8c9c8367009c00781b3013203bc2f885f50a26211c7d081ef8f8a37ea0d9c04d036622a475285f50652131cbaf400f801e17b401381ef04c6009c135c64309da0a2c3a180e8801f009c06981ef087e01a4321800f03ea09ac1318fab09da34ea135c02703de190c7a0800e83df009c0f7804d809a58340d941ef90f6079c04c807116de20d400481d9957a347c5404027804e3ea4590809900e207bc068881703b225440448f0f1d9220d455141ef804e2c847d4809900e207ac0f794c504d507be0138fa9164207bc11cc32903ea0a720f7c0710132009c7d481eb04de0a5459085e90092252c279807903ea08e439e81ee853b0ca40fd830c852b01c404c80271f5221ec0f596d0804f) (ReplayFast.packedGroup 6 0x23c0448099000a01fc1ff803d117e1eac7e188a916b602f40fc84a1191603fc2b8409990ee023c170808f024a022400880ef10f6171c24e408f90f603bc044803d0132023c002808900fe024c00880af06c22dba057c005003222fc1ff87ab115221ec0778011007a299c53086a718861c6c39795910e02142c53281f9026e03fc1a78122811f0014044807f012621ec077803d011e026651889571465023e047836109660ada049c2cf005e099a047ca6d295e299a03fc8770126023c03f8089032a065c149847d0009024e43b808f024200f40e48113063601fc0448015032e026417080410226065401e81c901de1a9c43d817f0852396438d872702be098c5b0809281433a140af407f811e004403f4099a0da05da047c0050032026423e809902d200440474099811200f418d887b1c0e02640658a80813321ec00a803d019628cc3928c4e811f0264044c005011222fc04780ef07fe553c1be80af022e004405081250ce6171c08d87ab11520d640a485de8237001443b8041007a0724170811b02263dfc303848102bd0286044808f000a0df408b87f307fe22fc050811502621eac10088a9026e499c28541318112023c0778f21023700141be87f307fe22fc01e8537090a0bac84d40a18112023c002837d022e0ffc45f80a10f5622a41ac8c5f04b9045e00283ff117e115c7de85aa814302240478043800a0df43f9803d0086147c050408f81120014047847d0112023c077811b022e1eac5ad84a10ae1046e044808f000a21ec01e811b0112023c002847d007a045c43d8289019629f44258a7a8237292c04e847d0021045e0448005011e11f4086c005117e00f412e8fc3087a040c753820319d2317c0318fb105dd023e43d831b007a381c047803d0512032c54088d91465028e30c82cf062e2c1c07d8387076a4192047c31b10ee048408982e1011203bc051808e8153425c09240a381460bcc09240a3807a07240f488770082098c873815e811f15f407781390b9a395a045d06d032d01fe0b0803d807a090c05480050116028c3d58749215239ec45f887705da33dc7cd80ef021a01fc60a808f130a153c45485450aae56ecad4860502fa31bc056408f800a22fc0c7808e8147022c054807f06360054051803d04e101fe00288bf07fe0e445c9847108da21ec0cf899100fe001417688bf0eaa305404789850235028e05180a9032a00f409c81250116001445f8313022e1f147ab818f22ba047a08bc03d062621ec0c840a981164a6c00240a38116001401e8139117e21ec077817f0d62028c0ca84290e7a0c7c00a81911bba024a051c005011621ec0bf887705c20e14054812106360be405140a9800a0bb445f83ff08ae01f43d8811a814700f405180ee8117006401e831310ee0edc0cb403d822e00f400282ed04b21cf495981dc807b001408b88bf05da022c01e87ab0e9242a4086808f0151043600288bf0f560b8a054c117011600f43a487ab000a42a445f82ed19ee3e6c23e95a90262419c0de814a8117001445f83ff072211c45c9887b08da067c4c88325017202a4055828b00fd00f6002811705da22fc39e810d04c6249462b808b001a1f1401e84ef035a52b201ec73d000a551443d80ef007a07ac00a831b056e0afc14e8a4e857f07ac615403d90f606540ef803c821b045c39e800505da22fc08687c909da30544c2814b2b522064b4785b90019052e63790ab05dd043608b873d000a0bb40ee8015021a099c0a58c2b14a1052e086814b022d0ade536895715010a763918c4282970014176873d03ba0054aa8410d800a045c176873d03ba005415b831b02260484154804105c2065414e818f0296043215dc20d091507761c290e100923262086c17f08521cf45f1820d0de6077408642b7800a22fc3ea879b1ead0a8e66c815e822f045c43b800905450a76092811f02e3425c0774117803221dc587804102ee022412c92b3022d022600c8877032e03bc00c8f1f02ed01c61c981c5019a051a00cc005003201c40448171053a553c3f983a503f21ed406184c30dfe0eb438d80c0853b01c40448171000a00bc15b844300d505c60b8800483cb110c0e34053a1921b4436981e500a61b82044c0ef053a022455a863114b6004400c80051fa62dbc521958500290a760448011108e0a7404e887b07c20aea14ec019053a0aae5998dfc853b0224038801504d6004414e426b8022099c5b74089800a01c41358019003a2a9c7e0863b01110a5e2218f0e84d721dc423826b10720a5a135c6a7003221dc00e89f5245a58da038c0711452006400282a30556154452183770fe607e4aa7837d2aa22ad47d48fbd04d501c607782a3000a01c415580190aa2211c43b86a7115e1f1cb0b975514810aae03882cf00220adc15542bba06a28ca15bc2a30032561400242ab831a2dba038c2a300320014038954f0fe60df47d48fbd03f209ae5d78079074606d600e814f12ea1504084cf7f04e901c60778019003a01c40c6804480e31a9c1518389003101160f5807080330014151804515a620d4084801907fe205c55a863114222a9c05583bc803301145698a5b2d2a001402282a302120e1c00c8ad310ee43845608ad90db620d40da924b156906d60da8fc083e30b5c6214109808a2b4c41a828f077a0a8c00281f1008a28a47818a5a808b)) (q (ReplayFast.packedGroup 6 0x7840f48175023e048c065415d85da1cf40424005800a0572015c00500550a6e002855c817f001405f4293800a1182001c00500050a3e0029130851b001427d428b800a590a142c00509ed09ce002850c848f00142704245800a0f5a120c005051908ae00295928423001424d420f800a2162101c005267107ce002849883cf001412241e1800a09020efc005289107560029348837b0014a2941ad800a4e420d2c0050455067e002839882df00140b74165800a05920c8c00514e9058e0028162831f001454d418b800a28b20c2c0051571060e0028ae082fb00145554171800a2b120b5c005081d058600287c08297001456b4149800a1ee209dc005148d04c60028a88824700140b1812102fe0f440df811b111e1e5421d411b87a21a1c6d940cb807e032a08bc00511b2291a04cc0050132000412280430e360a6c7bd8270821b521c54540f5883e138a077c9511349026600280ef0132091408682711e1e03d45b7410d800a0004122873d017a098c5b7861903aa07aa077c00101de2b4c021895104c602f207fc0c708e503be0028245000e02f404780430e4a25448b1863f1425038e4a88f0e8133001404c80e315a61cf40008245017a3deca658aa281c7001404c803b000209140718f0f16de1c8c0778115021a1f2407f828e821b4b3454540ff84c60452077c005048a3c3c38d8b6f0132211c000811501de03d616b87c9051d03be30c8f7b03d637ec1ce80f51dc21f142ce84f31c2605ac2ad40858eea021423940e3800a09145708f0f16de1c8c555841122c6118205ec005048a09c204cc005048a026477c800509a5026600282451e1e0014122839906422544239918f04e100ee52b8b01017a026452b80010076010c3918a4f149a29246198d25067100ee0028a5b14ae010c3918a4f0076091406fc3cd16dd02f652b88d9145d026652b8b01000a295c1228099149a010c3918a4f196e2dbc50a8b2903e5026652d8a57253628bc3928043800a11ba000c0050086044c0b1800102ee1e24092824519cd01fe002816312b60a92021c0050002010c528841300fe0054156828921c204cc9a4407f80862ac40008b011569010e002800100862b5c9a78a571b6a2a4caa880150512017428084d68087000403f809901ee010c1ad409988b2001400083d7093101fe0028a5f270a296a028c00500a1010e05e8014800f0c84787400181320014003801500fe0494089824500860aa40004043800a001c00a807f02c604943408121048a12440e4836b023e2ca40998042800f001403f8163024a1a04090800706010266002807f0372058c090801ba2420492003c00500fe049404c81630d02048412280070036007e6dd80d8803700140b1824505b9001e002812502c6057c31782a90226072400f80df0b8e031a000c00502be18bc0b18681024234d409c80070002209c73b40018392000400d817f1c5a047a04cc07f024a0264099800502c61a04122918f0082223201dc03b0579037e002805902c502a68c782dc813300140b18681048a010e16e918f008604e203fc09900fe03dc00a80a901be295a054c07f01ee005404c80a901bf0a24003c007009208841a5843d256102a6a508a4e80ff001404c826700fd026604c80f7002a02a405e8a508153026400a80f7015202f452b40a9813203dc00a80a9017b124414440a98152005459492b3031902a631880f7002a294c68090d3145e037494e40998132023a050d163059d027e318808e81330b3c8b18132811f001403f403b85da0e740c2401f8e4e023c0f4831921261b7c36e803b003d023e3ca8d7680ff09145b740438faa031c3f58fa0807b1c8c54e4025891605fa003c2ed0e7a326a002c03d000e211c0e4802502ee01fc0218005000e009412c8847048605dc01e8321013221dc07781df00822c3c0478cd9082a057c29b8f7b0e16091a04cc007108e010c12c887b02fe090c1d8809f10ee023e0128007108e0692044cb0f0fdd010e0038847007a0724021802502ee01fe43b8041032e0284003824304b2009411e84ed0e6a586467585a102b63b02021c007108e0484089803d03920094190887700824b2a012c007000a22fc12c802507fe1fcc1be80430f561cc410088a900bf142c09b4043800e001412c802506fa090c08b8042804b001c121800504b2211c0128175021a0494089800704b20094423882704860acc1424025800e211c002811f004a044c23e8007108e047c07780a9024100960038847024221dc020803d039200940928243015e4b2a012c007108e05c40904019817a322c5ad400790ee01fc0478089000a001c02f88bf0541001e0778019032e0b8408986a7076e023c002807f07fe115c00381e704c607aa003c005089a01fc1ff808f0112065401e81c910f60bc40bf8457022e0d3c04c8821023e1a9c595813904c6057c012882108522fe4353848b208a31f445c820d0422083c06f87c5000e1c6425384968133047c2149157027202bc04c8830815f1c9c131815e813310a48ab813917f21f840df826302be060c01f80ae8033023c03f8089007a006443d8117069e0262065c91d1fc102be2e985d505fe02bc19983350422083c071813a815f109c21289cf05be0784467409981321a9c0c586a71f0e2364540409994622364536408f90ee03bc43d808904e6) (q (ReplayFast.packedGroup 6 0xd3c0bb81a502de02241218139040e07241118075086a47d460684932476089c8d880e509e206c40958129014e057c2d8812e814f1cd47624089808a000401180150242058c4f581c900ea38b408c82ad02fd00060228023002a00041218313011201d40e4805d015e05fa044c0450002090c00d811300460054090844d034a043c0538089018b21fc1114089865a06fc0b1822d018a0dea000c04502c6006c0bb81130f12000401180150196057c16b85b1023201d40e48215011104660118015008a06940ba90e11c5a088a065c023002a01149598b2900ea0722045d5530249009604586b90681008e00d804502ee048403f8023004a07dc0bf402582c60ab40b1824304b227ac0e486e3037e175c0ba801d023e07ac0af811b0b621cb401f82d51f8a00948508144804b22ac3e588fc8047069402280230446049c0a94023808a058c08c81250d0201fc00d8177024211340128139062604cc10381950772484401186d2804b01fc02289eb032a00940ca8b1b0195009600d80248233011403f8119039206941118127003605dc00e815f0e5a058c43f835119b107de00d8163034a0f940fb4127808a006c0934119808a006c03f8121023204e468280450242006c03f8119062604e410381951be6049c0bf42079a865c1208cc01d02ee057c2d8816313d6065408c81eb004a2c6c0bf921b03d900963e28b0f25b221fc10680248233191c08c817f10fe2c3c0a941f7911a21fc1a841e1ab8205f20c6ca650c6a299a0b4c1a50526000a0aec5d90275037e20a8c22808b006c0ae8a5b01be00541a78045022a0694621871b0e5609220aec0df002a0a240228115034a310c38d954481bf0aa4022c84701be0784022801505124f840c640458132006c0d280450132037c00d81a51e1e04fe44a844281bf006c0d280df069e005487092b3166a07ac0f840df834a04fc06f801b14b606943e4922d149d04fe04c801b034a04fc022cb6f008a00740b4413f813227ac116801b108e069408787c916de3c3c30c97490e52299408c839f027e21fc3538d470471046617b8118827f1f240f6839e81171aec21688b280eb398c10381208037006c00a808b01ee06e4125812106ca0d9cad481c900ea047c95890e1082a160a045c2af0036005494d829102420dac08f834f01161cc409f817f092623bc67d87d7236213c4b8c413f855e0484045813f0082057209fc01b002a4a6c09f408b855e006c00a929b052204841b5811f02c60cb40d2800103ee05d404542af8036005494d8289031a211c1a781e11496124c8fa88ef0fae089c8d884f109fa5c6452794a114ad03160628922855b436409242a394c6337c6da429d981647dc1c58e991d6d09de0db8b6e84e31adc53c400b8882002a0feca0d030907be98d81d6816b087caea409b830a00a642581708037026c42381630242006c33b8301013601fc42380290036058c0d281ee8037026c12c824300fe0974423812102c614f405a81b90036058c83b811f03da443c0bf40b584b2090c12e81030a7a185c27686110052317c0fe812c8137026c13880b483df04fc0f742718242058c0d286e502fe21fc0f7c0411df1033e09280c704ed02d604d80c70082058c0f682ae813701fc04d829d00fe007404d80cf02ca1cc41548c570a1202d40f783c6816b1a9c39882710e62276405a8c5710fe24942a7800d12ea068c0f78e1284e312c445787c51815026e0d2809b014102763e283c6813701fc00e81a504e202740f6809a84e3069405081a5054609c2154c1a504e10a8e03f89d9016a151c3988925062a13bc17a81d6854355440c2429d83ae04cc13381ef0479033e06781a501432dbc09980a104cd033e0d2829d013a01fc0678b6e83fb1cc412e833f03fa040c29e8ea70c2241ac04685eb015904fe02d89b9214d033e00e804b13b21cc430c811503d60e7c62b83eb01d210dc6a481ed0c22156c0d381c3078204fc4dc80cf12f90a7603f81a5053a05a45b7429d80fe1cc40d289d9003a02d45b78619022a07ac074839d038a033c6a4814084ef01046c841d7834a2dba065c15302fd026e0d2839f16dd01fe03f80990242026c12183130372058c5bc80ca813701fc04c8121013606e40b192bf01fe2c5204dc09900fe17e40dc812102c6000404d80cb819605fa04dc42302c60be46d8841916f2163486b917303ee026c15840cb90fe010458a40c5a272180c06240af9be622cc1c681948117032c057817e80ff0264090811303ce022c0b181770f123be403f408b8132022c1218313019605fc0b1812383ce02ba065cdf303c24a6c0ca40af83d221fc020408b800202bc045871b1ef60b5a045c099022602bc0bb81210002048c0e4808b019602ea091c113019605fc0b181770f12017412c887f032e2c3c6a386a11c560a8a065c16312b605da057c099022600040658123015e0722091c0990002044c065812304ee05fc43f819702424a6c12c819502c606fc89c86031e26237479188df115e22c435681d684ef0264090815d9b82058a091c11302c601048c780af02ba0722065c09901960104091809902c6079c0f4cef903d9048e04c82af02c5032e43f80990226463c090816302fe0f440658a0504ee078439e929b22120aec0ca40cb8132058c090817f02be079c00081130fc211343ca815d0392) (ReplayFast.packedGroup 6 0x439886ff0426325c26189290fae00dcad4412180020df462b833f04e900ee000837d0236012c398803b0366315c0e9411b80021cc4ba641198002186403882d0821f00044ec82130e62040c03480d324022f942a385f5064a17c4262839302b2053c0568c570c1608a2058c7310206016c184800e80ef00041be8349172e185c21e8e7080ab02c402a8473005a20cc4d2807723f604365458723152502c605880ee81d3099c71340e3a69e1c8c6c940b1800201542398833111e0f0c22b80a7805a029a03bca790e462a0202ac02d106603a401680e300aa038c0588001005a20cc5b78619021a01dc1388ddf239d038e07180ef805a09aa071c0b1005a20cc07180010faa1cf462b91091c264f040b2956b00f209541268326816300b441980b101d30b5c78740b1805a02c402a802d01de015e000873d00ad02c601680b101de0326000879f0faa1cf44928c571c264f040068cf1195902c601680ef0e7a0bb462b80b10aca16f2039c001065e478c11380730186503a016c0c9005a0074074802d112a02f2074c253000200b4ba280bc805b032401680e901db20cc7138f0f0d12104c580861f157903a6016883309da389c7878619059e1c6c770402d8002032441980e9005a0e3c003402d805a043c064883301d903a641984ed0c86531c074410f819220cc00380e780021d0c11840bd85a2389a016c001017a0324087802d023600040a480e70e6a08ac5c18baf192e094c2768b292d8100b6000810f017a04643d287a3193e00b208cc001021e046408dc02f0059046606488330922001a087c001017a0324419801d00f6001a082c0012e4201f429584c70b6a15342bc40bd820a00b40648833003a001c00e81e30179041608280010e6a5db468b8700820b000406480ab06422692081d591000103f62398dc4819303241879163005903de39d84ed18ae582c423864b01f22f7c30a40f5800200741c780d1070233ec6bd40d7800213f406e81a10e760df467d80f5008e11fc06b40f584620002072c0010e760df467d8f990902276c2738037806e122206ec0010e760df467d84ed2566032e0008c5704510326131830e818b000427e873b06fa33ec00e823126b21204102829907a902ee00080d1059102e6000953910663be425587750786082c45240afa55205f2053c1eb1c4d02962fa84c5236102669768000811300041c9828480ff1f142724055836e389a022c579042e17d201dc00106fa54e403887bb175e1bfc261814280471d1c01d81a1008e0c0c000803b008e1d1c1be8213175e4ab425f8535047e008c37f403b80020df43a380c8806b00041be8029175e019c29b9065172e040c8f780b903fe1072014c00106fa018c1fe949d2a765eca011c80b07a9006e00088f90aee041200ac0010726191c58240098a9a446a000c01b000200240b18121037205dc0118015014a0d9c0e4811f21c200ec04440238012006c01182c50051008e01186e3001200040dc812102c606940ca825f09c500a60d28009006a008c01d80290486031201dc0090272090c39b8c0b0f8a00ec0bf829d008a049498d85c5014d011600482430e6e302c3e2803b02fe08848fb8e99069a037414e8139003a07b403b885a8077000400481ce806b002400d82c5001200040dc812102c6069401a819500fe1b8c07a40358012008c01a81c9005202ec00d800902ee000402a81b8806b000400481b902c643847dd80e5023e1054895817e805300240b1800100362c3c01a4023803600240bb8163000206e404481208013000407b80090036296c01d80230e52293c00e955114a1002600080f7001202640c280450051029eb82822123ee3a6426c896c808b029c00d8009030601143958729027605f43e48168814f002400d8183000203dc0d28f0f0e561ca409d92b302f9026600d80090306000407b8099034a00740f0400981fa032c00480af000203dc0d280a7008a2dbc13d841f166e1fa473440fd821e0024057800101ee026437181a5023203f4022411981960024057800101ee026411e87c502da0a8a087c0cb000203dc04c801b034a5c6c5b788950375032e00080f70132007400480af0dc6069402280cb01fb1ca407a8a648197002405783db000203dc04c86e300360694a3881d114e101d622189a48013002403a800101ee006c0eb81ef04d206da004c00101ee026400e800900360114155844280eb01d4065800101ee026400d80450e561ca407e80e5088628e45948d1114250396b8291f71d323eea03ac0cb001202bc00d80748197000407b8099003a006c02284432e0a3eec3e288ea801307b400440a7800203dc00d81f4801301140538009000203dc423801b034a032c395810f01ca076413b40e5800203dc0f740a78012000407b8099003a08247134009815e000407b809900120114072872b014e448451c40fd800203dc42380fd021e438495992ab03ad043e0d2907281fb03f49598a9c81cb0024057801b22422ad2065c00101ee006c0d28b4b03122dba004c00101ee026400d801d008a002422140af8036000407b8099152e01143948a8b003a2a34a66800101ee026400d8a97008a1ca4545801d151a1cac51a87c9213a286a053c01b0013031c0044089962e044a03acfe51569011600080f70047069478740018002008c00a80450036)))) (q (q (ReplayFast.packedGroup 6 0x1f603e800080c3000439e807b05da205403084550e2101160068019069e005c002804503a6021408d8059022a079c16e80e3038d021600082ed0e7a03643cf80cd038a510c0a087dd2ee5011600b80050236016402b804480b3077c04f404588e6079c0008f0508ad0036000811b000a005c00c834f108e00bc01181a1008a1f5400640458032005c05680590209003639e800d008a139c7cc404580020bb439e8565042600b47d091090a36094440a832b19e21e7a006c00105da1cf42b2821302364bec05a96b708fe0c24006806903822e4c02284e717aa13544038534808b14c429988070acd008e000802d05da1cf403d807d000216ec26388150f8a37ec2a68044800b000400b801900463ee401780850e62040c00a80b1193e1eb414d8004810b000400c801700463ee40178951010a024c0e34085800200641a782851f7101ce09d83610321008e00c8017004602b408d834f005a079c176873d00e6012404292fb016a00e4096810501ae003430680d481af13d430791e10629035609681eb05de184c18a84f324e209cc0d3959880730354000805700f60bb408d873d00fa023401c800d0e1e38fc260829b02010356000805700f60bb408d873d00fa00e4387861705360c5201cc001011a4f0440a8079012a15bc01c85f4811b1f5c2db881480e7005c011826300020064082918f09da02b408d8073090202340d4819d187e0f0c283407380e60bba056c19106c6062a039d18f09da11cc039808d2aa614f2046d5a91f1d01ce8c784732aa614e2011c73d004603e46a480d4804700040558019069e00b408d802300df052ca50817c805b000410d914e8047000408d82ed01561cf4042802300320d3c01695a9001a4f04ab587dd043e030c8c1832503f611a41419196805b211c01684f32782185c3e28bf0805b00040f380c3015a3be404640238e7a315a00bc0010032008c1a7802d2cce089400b8731020646cc039804b01d61eec03786fd019a051cb5a81d280e70d3c398812f044a47cc42380f5090204a478b8373082a268c4594017800200b408a801900460d3cb33812f23e6089403980d1102e23c46bd81ad051e005c113856b09a2096a039c12906e63404549405f8e7a0fe2016c001004600641a7802d044a00ee83082c32e463a4407d8bab00e500b61d98000804700b494d8019069e05b406b802301620a6c000803b0e62040c02f87bb0f5a01bc1fe8137255a472c08e8179087a3e04b31819281af05b4008802d2536048406b89511db504860b68011005a4a6c08a812082db000400c834f1f7a05b44ec8bae82db00b494d811502da083c01b895082db079c94d812189fa03764a88c42805b00641a78109010209740908019005a0d3c0b482cf01ba254410741698002418462f91e301f6053620a8c230d4249b2090c73d25660bb40ee402d84c600b494d8121029a1c6c107415d82760ddc0c5415984f60d741f14153835e12c20a4c1cd003105169ff835d0319050e0c7835d032104f600c806d00422bd2098d1f30c3e0f8c1b98a38825f063c1b9813a825328d41178a38814b029409e402180420002082ca6706c6287a080c53f093d03be29c8ecc8147000432391cf25ae15cc03e40518002028c97780091f7a084c9ad806905320f5429c8e44805b00040f5826701f63d3c83b859d18cd006600c802d0306014461b817c8143099400080651e420004197828c813700041bf82211806438494f804904320402028c01900a20074050819103be026c26f823c81430004028801d00220064016818300ca0572028c01900a200b601680b10536006401680a102fa07f40008019016205f4398810313b201a406985470bea04bc2628127192a0a045f087e30275031600080b10e62040c4ec806901a6151c2fa84c5024e089c9008c95247a4cea050c02d003204c4423801d030a02840c7884b02e2505c11e40a180020064016801d030a046c2b0813b02e6062a016c01903ce052c062802d03ce0282016c019005a06f4131809f8406308a016c019005a027c0c2402d8032052c0f3802d018b558c0be405591ba26cc11d402d800200640a5802d00f6045a01bc0010e760df427e8263018a041c023821313b6120497a8036805b0064098802d0d4e01547c3819080ab039414d402d805a06447c386a11c56080a016c0010e760df427e8263020a031408380472502084c97a8078803301540168833025203bc0948143003214420a1c00100aa00b4398810300321dd4b9c80eb82ca33540754129825201540168833052e000411a80bc8253015409480b1053504ae0b280ea825304a4095801900aa20cc74386711c4e04be0008619239e0b42094c00100aa04bc0948e96825f000402a812b005a20ccb9c82968257000402a873102062764034812981a6151cb5f85f0824f056405684790326590477481ab2cd903be0008f0f16de1c6c22186192b9e06dc77081ff009d01d600087372e9900660778001005a006402a8be500e903a6000816f06fa00a45d7854d074617d406881b500f1006601680e9005a01544ec8731020601a408d804b0232389a002c00100be1cc437f93ed1c6a046c62b82290a4a006483386a5000a14f40c9405f80021cc4081837d00be000439886ff27da38d401d8121024e472c0bc81932c821b1c0d58488824f) (ReplayFast.packedGroup 6 0x2083cb250001041611a80008203054400040fd975e000207cd1cb000103de900800081eb2f3c00040f3a6b20002078c817000103ae880800080f301e400040e791e20002071d22f000101ee03d800081bb5ce400040d9a0ba000206bc3f30001035612d800081a7515400040d1a5020002066cda1000103269ad80008187084c00040b9a4e60002057cd03000102ae8f18000814b44ec00040a3975a000204fd1bb0001026e7de800081333af400040939bf20002048cc3f0001021e1be8000810b034c000407f81a20002039c325000101c61f8800080df0fa4000406b87f60002031c2010001017e0fc800080b307fc000405187220002027c37f000100f61c0800080770e5c00040338726000200fc0010026087400f400d8076003401e8013025e04ec057803b001a00140098017031e00cc8d3819080770034002803d0076013c38d81031066004c075877503d1013e00b803b001a0244000802b04ce4d0a023c00104da205c2a68520807b00041cb8098807700040028013001a5d140198af5061e00340098005006602ec01d8a8d14ce107c07b403b80020014009800d2e8a00cc57a8458806b2bd44d240338002422c136400d80260034017814b025e045a017c0170cee001443f80fc803304a451d400d800200340098017072e556420a8eb7051500360178019002e079c0098033007600346f280348077006400b806b006700041cb81e724ee453200cc017005e0004009821d00321f2408a9457030e2a3c0198a62806b00f4558402f80020e5c02f401fa686003471340198002004c10e8a8d14ce1f246fa8c32802f07b400240138002006400283e9002e5c1ca2a816f002600bc04981e48033000400b8393000a562c1f483251606030c26187ad16b5005e000801700320014a2a816f002600bc1ad401380020e4c1f48435175a03cc24281c3056a0f0400981ed064a059c061401980020014a2a80ab06b6005e0008005002e515400c895100d5006600084fd005d005e00080ab00de000400294550156095c008806b01c6005c16e921f01b1005e00080050156515403580e30022002607f888c800b00641a780050012005c1128af5003e00d422180470076000201ac04f0032002400b8af5044a007c0028035108e2ca409891f3038e1cac51a841920422454063404f802e002400c8a7706e628ca023c131038d00d654b83731485007e00080190012005c57a8225069e03444788817053e0a3c0b58181003e02ec928804b0149007e00080190012005c1128af501a200141a78d7b003e044467d401f80020064004801715ea089440b88f1053e05ac0c0828f01a20d3c3288dbd0bee14a467d40178002002400c801700da019400080190012005c036800503ce49cc60180e72e46374416b809b1db5005e0008009002e007c01a81ff2e8a1cdc027807f094500d600f80190012005c0a18005006a05649a18045888a106c38e96f2806b007c00c8009002e050c00284450f920b5c25b81452aa9007e00480170292002409e8017800200240028019069e43843e181d9044249cc60182d72e46374438c93c3003e00044788817051e4aea004c0010032001400b80511f72011c0228009069e05bc1678029175e00d40d0820f0e36110c2649028806b042401a84f5082a0cfc39a8c23025a3b9a028c0010012005c002801900a200bc02c80631b3e28dc1b08a6480c7500c51c405994e20d84521405180320d3c0d9808318be01140048017000a211c0b4805100b21c6c221842b0e5611ac355903680b3045400481c680a30454028801115823234621871b0886325c275960480a300045d78063193d011600280170642002402282cf03a901160028017064201c4004800506b6000400c834f005e418407d8f4f082a3094a44401b8002041c7de8baf099a17d403c853f205a13c47bf84892476021cbd681928013014400c8017008a057441980050012006c2218eda80370074028400980020d3c7dc8fbd175e002422181eb041d002600d800880a3005c00c8045000a0c84107811503d60c847dc834f108e083c02882611bf501160008017000a00641a780d100b20c9c9288201008a01cc64f80850366133414d96b5012b020c3ed827c808b005c002804500b2005408a848c810b000407484cd193d01660028017008a110c02c8071822a075202cc00100320d3c14240458c82000200fc1b703a9005e03a800503ce007c08a81f10002007c08a8017000a00bc14a8019002e007c08a800503ce0a1a00fc1e7000a007c16b82a7000a007c051835a803f000400b8005005e078c0498294802f0004002806503ce005c16b82a700020014032801705ae079c15c4017800249cc20a972104421d0c2758d9b0e2d0036137810c800b006400b800528da05940a98001001a006457a806d069e1f0c6cd80010e7a4f0470980c3003e06b49d0401f8e7a007c40c881105d203240b0401f81e216f2006c01915ea01b43e48152800b0004006801700323ee4017804b00e60d3c0028115003e074c03893510e36254408195390f7601a45ad8c970986030c4528147049e24a200fc11500320d3c00f87310172043a00fc83301b9003608d81e700320d3c0168005002e211c0068059008a053c03081050d02007c16e40618002046c04a80610f8a37ec03e854d0745)) (q (ReplayFast.packedGroup 6 0x5e00980fd00ce3a5c04380eb099a04dc00b81091efe035408b8569046d005e0338094802b0024002800302de004c00e80c7024a005425281b8802b0024009802901fa3a5c059400d80060032009c003018e003600681128023000c0058005022646dc092400f92ee06e2006c00b012e0012005c009000605da004c003000a004c092800b2aa6000c00487310206010402d800f10fe0c22005c003000a004c0674009800a000c0068003000a00540098133062600447568139089a065409280090cf6171c3f0891500160664217915d00a5005600180090226004c0928015026900460088009000a000c009808a8023000c00881b9002602fc1204011800a000c0088013024a002433d80b68023000c009824101ca057c08981251cda0022006c1b900260494008800c802b00140018013024a1a0400880a88013001400180090027000c00a81b9003206548d38003000a00540b281b9002e2764398810300d2004c00e85470bea131400f8197008207b4093817f01ee05ec28484790502064c3f191fb2c820274300401f802e21fc0584019800a000c00a81b9002e1cc408189d9003a00040958799003219dc353829b0252047c1688d628033005c00e81ed018900560018017003a1cc400989d9018603e40ca810300d2046c0258119021e005408f8027002e0074398801313b2030c07b80f9021e046c081806918ae1494065906703461a943cc803505350056001819501a600540bf96610271005e00180050246000c002817f002e047c00c81c9003e3e940dc401f800605fc00f819504b2255c0018005032a05fc08981e7018e065c301800507a62fac00384290bca3c8c02a401f800600640e4817f002e047c00f8139006e057c0018005000e044c393803f133214145e9401f810e026c08480810fae13d469d80d126d201e400f829b0f3e11942a584c10ee62354064401f8a7203bc2a485e903250066002800302fe005c08f80190372007c036910e803f013cb3340198e7a014494d802d04b2008c02480b525f600e40a78060802f001400181e7002e006433b888d10fe090200cc1ed002f000c002817f002e06e40f38bb723f619dc07f40178006005c0ca80d302fe05540698088802f000c019807f01e2039c94d84fd01a2317c035909b01ea4a8c1a4813904120382006c0bf0d020b72005c0031cda044a004c1250d02079c0044007800606fa002c16300070014003800b0e36005c0018183048a1cac168813b0132006408e94568007001c00b818b0006063c1ba801f001a0a8200fc017000e0a4c001818b031e0dd4047400d802e002c002801d004205f4397813a8007005c0058007000a000c168809902760574397817d003a515a001c017000a001c00581e7033e017400682cf0005005e0038017003e3ee4053401f805e007c00382d1002e20cc01880da803f001c002802f0016005c00e844313b2029438d801300e60d3c05e4019800a016406e80930aea0334003801d0092042a00bc833000a00bc04c800700020b44b54400d80ae0032009c0850f76038a005c0070016062c00b81850c72004400c800b000e062c00b8185002600c400f40178016001c00b80ad00260b4443040178016001c009800102ba00140f6801d0141002e0098007134a0d3c005810d1f7200c4112400b934a0d3c0098007000a00ec00b810d1f720894005802a807726944198013000e00140108fb9044a028c3dd9301054d00c6002806f000e021c05180f9015e00c4606402b80ea01bc0438435014603e4079802b181a48ec02f925b261609fc24183c10336059a01ac06f0e62040c4ec8069010a03dc0518075019614940ed810102ae035a015c06700c6027a010c0590e9204c427f87bb010a033200fcd6b031d00660568d1c802700bc003829303a90036002806f000e1cf4083807d01b20bb403d808d086e0b0476e8090801721fc0024007801a001c0c1800b048a1cac010813a8017007c00381710032004c00581430422218405d862902f9007e00380170026006400581430056145200cc0070016004c0a180428017001c009801f003200d4008800a806b003400381830026063c08280bb02764b8c0be401f800e1dd400c81f3001a001c0c1800501e2011c05d812102fa1a9c22f4019800e004c0f3800b802e006400390e102e21ac40054019825e3c3a005c0df0171001e41980171df2006401a80070016007a01ac01710663be400680070eea037409f80130016001c3ba80dd0069001e0068019000e002c009803b008a03b201dc00d0032001c08a8d55048d001e0058013001a20cc01d87c915ea001a01dc019001a0d6a010c03b0219007e00680130eea037428b4019801620cc009800d00322bd400f80bb052d007e005801300322bd4419800d000d00660058013007604340108115003d002e009800d00ca01c40058019007a1cac2158a97045e2ad201ec0650182002e01e80050156418407d800b029901c6032803d0026003408681d906b50196006800501e201c407a8115027a0194002813d001a03c403880f5022a0c849a1413d81e20eec05c40f581ce03d405590e1044e0812032c0bb091900060328000826f5b340004131988e0002085c10b000104a61368000805700ac00041218a42000208ec2790001045e29b8000822315fc000410d8f86) (q (ReplayFast.packedGroup 3 0x6e2003c00302fe003c0088125000e021c084853909ea01dc30780fb015e056c09640118012004c001800b002a00040e48b0f003a057c39680111aa206e2008c0090026021c04d80fd0a9a13342fa807f003604240748083044e0442007c00f0021001e001800b000a001c09c82430049003e002800b0006044c0bf800f0006002c00b83ef0026000c004800b000a021c0898b0f021214e4715815f05ae3cb200bc0130006065a00ac013000a00240018350802721fc0018013032a05fc4ab80c680270024001817f02de005400981b9000a031c33b8d2b103a2eda009c0090006002c0af80130052031c00b91690249) (ReplayFast.packedGroup 2 0x260024001800104b22c3c6fd8003054a002c00180170396000600280150006003c04580130006002400a800b000e06e4006800103922c3c00e8232800f004c004800f001a00ac003400d801a003e0f6800780260a6c009800b002a000c0048b0f001e00040e48007009a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473645 : (runProg 6 (evenMask 217) (s2473645,get4 s2473645 0) p2473645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h63 h64 h112 h115 h122 h123 h125 h127 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2473645 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2893,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z4002,Z889,Z889⟩,Z1522,(R Z2194 u171 171)⟩,⟨⟨(R u71 Z312 71),(R u125 (R u121 Z3150 121) 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z4083,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1633,(R u48 Z2341 48)⟩,⟨⟨Z516,Z3428,Z516,Z516⟩,(R u57 Z1231 57),Z1806,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3922,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,(R u7 Z1967 7),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2917 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u115 Z933 115),Z4022,(R u115 Z933 115),(R u115 Z933 115)⟩,(R u63 Z1543 63),Z2227⟩,⟨⟨(R u1 Z377 1),(R u125 Z3194 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2382⟩,⟨⟨Z554,Z3581,Z554,Z554⟩,Z1312,Z1836,Z2660⟩,⟨⟨(R u71 Z721 71),Z3946,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1420,(R u71 Z2004 71),Z2784⟩⟩,⟨⟨⟨Z162,(R u57 Z2954 57),Z162,Z162⟩,⟨(R Z972 u148 148),Z4043,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1572,Z2243⟩,⟨⟨Z448,Z3308,Z448,Z448⟩,⟨(R u71 Z1152 71),Z4128,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1724,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z576,Z3756,Z576,Z576⟩,Z1356,Z1879,(R u115 Z2682 115)⟩,⟨⟨Z768,Z3962,Z768,Z768⟩,(R Z1475 u89 89),(R Z2062 u112 112),Z2804⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3078 u64 64) u188 188),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z988,Z4063,Z988,Z988⟩,(R (R Z1613 u64 64) u160 160),Z2276⟩,⟨⟨Z478,Z3375,Z478,Z478⟩,⟨Z1194,Z4163,Z1194,Z1194⟩,(R Z1769 u51 51),(R Z2511 u51 51)⟩,⟨⟨Z622,Z3906,Z622,Z622⟩,Z1384,(R u6 Z1924 6),Z2707⟩,⟨⟨Z849,Z3984,Z849,Z849⟩,Z1499,(R Z2141 u170 170),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2900,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4008,Z896,Z896⟩,Z1528,Z2203⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3176,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4088,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1637,Z2346⟩,⟨⟨Z524,Z3470,Z524,Z524⟩,Z1274,(R Z1821 u164 164),(R u115 Z2626 115)⟩,⟨⟨(R u70 Z679 70),Z3930,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1408,(R u7 Z1974 7),Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2922 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u115 Z942 115),Z4028,(R u115 Z942 115),(R u115 Z942 115)⟩,(R u63 Z1547 63),Z2231⟩,⟨⟨(R u65 Z399 65),(R Z3210 u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4110,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,(R u48 Z2387 48)⟩,⟨⟨Z558,Z3611,Z558,Z558⟩,(R (R Z1320 u89 89) u122 122),Z1841,Z2664⟩,⟨⟨(R u71 Z729 71),Z3950,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,(R u48 Z2019 48),Z2788⟩⟩,⟨⟨⟨Z189,(R u57 Z3002 57),Z189,Z189⟩,⟨(R Z976 u148 148),Z4048,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1585 u127 127),Z2257⟩,⟨⟨Z454,(R (R Z3315 u112 112) u127 127),Z454,Z454⟩,⟨Z1158,Z4135,Z1158,Z1158⟩,Z1731,(R u48 Z2436 48)⟩,⟨⟨Z590,Z3824,Z590,Z590⟩,(R (R Z1372 u89 89) u123 123),Z1889,Z2686⟩,⟨⟨(R Z789 u112 112),Z3970,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1484,(R u57 Z2072 57),Z2810⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3098,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4067,Z998,Z998⟩,Z1617,(R u125 Z2312 125)⟩,⟨⟨Z490,Z3382,Z490,Z490⟩,Z1202,Z1777,Z2560⟩,⟨⟨(R Z630 u69 69),Z3910,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1388,(R u70 Z1940 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z860,Z3988,Z860,Z860⟩,Z1508,Z2156,Z2866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2906,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z4012,Z903,Z903⟩,Z1532,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3181 u61 61) u64 64) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z4093,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨Z528,Z3498,Z528,Z528⟩,(R Z1291 u154 154),Z1826,(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3934,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,(R u71 Z1991 71),Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u57 Z2929 57) u61 61) u185 185),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z4033,Z954,Z954⟩,(R u63 Z1553 63),(R u48 Z2235 48)⟩,⟨⟨Z424,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z424,Z424⟩,⟨(R u7 Z1129 7),Z4116,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1707,(R u63 Z2394 63)⟩,⟨⟨Z564,Z3641,Z564,Z564⟩,Z1328,Z1849,(R u115 Z2674 115)⟩,⟨⟨Z739,Z3954,Z739,Z739⟩,Z1430,(R u48 Z2028 48),Z2793⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3015 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z980,Z4052,Z980,Z980⟩,Z1590,Z2264⟩,⟨⟨Z463,Z3320,Z463,Z463⟩,⟨Z1172,Z4148,Z1172,Z1172⟩,Z1742,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z607,Z3896,Z607,Z607⟩,Z1376,(R Z1901 u69 69),Z2690⟩,⟨⟨(R u1 Z795 1),Z3974,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R u57 Z2080 57),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z4073,Z1002,Z1002⟩,Z1621,Z2329⟩,⟨⟨Z501,Z3388,Z501,Z501⟩,Z1212,(R u115 Z1784 115),(R Z2565 u178 178)⟩,⟨⟨(R u6 Z648 6),Z3914,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1392,(R u70 Z1947 70),(R u125 Z2735 125)⟩,⟨⟨Z873,Z3992,Z873,Z873⟩,Z1512,(R (R Z2166 u105 105) u122 122),(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z4018,Z926,Z926⟩,(R u63 Z1538 63),Z2223⟩,⟨⟨Z368,(R u125 Z3187 125),Z368,Z368⟩,⟨(R u70 Z1095 70),Z4099,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),(R Z2377 u112 112)⟩,⟨⟨(R Z550 u140 140),Z3524,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1295 u154 154),Z1831,(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨(R u7 Z706 7),Z3942,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,(R u71 Z1999 71),Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2950 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z4037,Z963,Z963⟩,Z1563,Z2239⟩,⟨⟨Z434,(R (R u63 (R Z3237 u61 61) 63) u191 191),Z434,Z434⟩,⟨(R u71 Z1144 71),Z4121,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1718,(R u63 Z2399 63)⟩,⟨⟨Z569,Z3668,Z569,Z569⟩,(R Z1347 u155 155),Z1860,(R u115 Z2678 115)⟩,⟨⟨(R u48 Z755 48),Z3958,(R u48 Z755 48),(R u48 Z755 48)⟩,(R (R Z1454 u61 61) u157 157),Z2043,Z2800⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3074 u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,Z4058,Z984,Z984⟩,(R Z1608 u160 160),(R Z2271 u112 112)⟩,⟨⟨Z472,Z3351,Z472,Z472⟩,⟨Z1181,Z4158,Z1181,Z1181⟩,Z1746,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z613,Z3902,Z613,Z613⟩,Z1380,(R u6 Z1918 6),Z2699⟩,⟨⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,Z2126,(R u115 Z2839 115)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u125 (R u121 Z3137 121) 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z4078,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1627,(R u48 Z2333 48)⟩,⟨⟨Z507,Z3422,Z507,Z507⟩,(R u57 Z1223 57),Z1799,Z2580⟩,⟨⟨(R u70 Z664 70),Z3918,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1399,Z1952,Z2755⟩,⟨⟨Z880,Z3996,Z880,Z880⟩,Z1517,Z2170,(R (R Z2885 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2896,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,Z4005,Z892,Z892⟩,Z1523,(R Z2195 u171 171)⟩,⟨⟨(R u71 Z313 71),(R (R u125 Z3155 125) u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4085,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1634,(R u48 Z2342 48)⟩,⟨⟨Z519,Z3443,Z519,Z519⟩,(R u57 Z1234 57),Z1811,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3925,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1405,(R u7 Z1968 7),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2918 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z4023,Z935,Z935⟩,(R u63 Z1544 63),(R u48 Z2228 48)⟩,⟨⟨(R u1 Z382 1),Z3198,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1103 70),Z4106,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1694,(R u48 Z2383 48)⟩,⟨⟨Z555,Z3582,Z555,Z555⟩,(R (R Z1317 u89 89) u122 122),Z1837,Z2661⟩,⟨⟨(R u71 Z723 71),Z3947,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,Z2005,Z2785⟩⟩,⟨⟨⟨Z164,(R u57 Z2955 57),Z164,Z164⟩,⟨(R Z973 u148 148),Z4044,(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1582 u127 127),Z2251⟩,⟨⟨Z450,(R (R Z3311 u112 112) u127 127),Z450,Z450⟩,⟨(R u71 Z1153 71),Z4129,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1725,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z577,Z3773,Z577,Z577⟩,Z1365,Z1880,(R u115 Z2683 115)⟩,⟨⟨Z771,Z3965,Z771,Z771⟩,Z1481,(R Z2063 u112 112),Z2805⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3095,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z4064,Z990,Z990⟩,Z1614,Z2304⟩,⟨⟨Z480,Z3376,Z480,Z480⟩,⟨Z1196,Z4165,Z1196,Z1196⟩,(R Z1772 u51 51),Z2541⟩,⟨⟨Z625,Z3907,Z625,Z625⟩,Z1385,(R u6 Z1925 6),Z2716⟩,⟨⟨Z854,Z3985,Z854,Z854⟩,Z1500,(R Z2142 u170 170),Z2860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2901,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z4009,Z897,Z897⟩,Z1529,Z2205⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3178,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z4090,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1638,Z2348⟩,⟨⟨Z525,Z3472,Z525,Z525⟩,Z1281,(R Z1823 u164 164),(R u115 Z2627 115)⟩,⟨⟨Z682,Z3931,Z682,Z682⟩,Z1409,(R u7 Z1977 7),Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z4029,Z945,Z945⟩,(R u63 Z1549 63),Z2232⟩,⟨⟨(R u65 Z405 65),(R u63 Z3228 63),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4111,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1701,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z560,Z3613,Z560,Z560⟩,(R Z1321 u122 122),Z1846,Z2665⟩,⟨⟨(R u71 Z730 71),Z3951,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1426,(R u48 Z2022 48),Z2790⟩⟩,⟨⟨⟨Z190,(R u57 Z3003 57),Z190,Z190⟩,⟨(R Z977 u148 148),Z4049,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1586 u127 127),Z2258⟩,⟨⟨Z457,Z3317,Z457,Z457⟩,⟨Z1163,Z4136,Z1163,Z1163⟩,Z1733,(R u48 Z2437 48)⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,(R Z1373 u123 123),Z1890,Z2687⟩,⟨⟨(R Z790 u112 112),Z3971,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1485,(R u57 Z2074 57),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3099 u122 122) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z4068,Z999,Z999⟩,Z1618,(R u125 Z2318 125)⟩,⟨⟨Z493,Z3384,Z493,Z493⟩,Z1204,(R u115 Z1778 115),(R Z2562 u178 178)⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,Z1389,(R u70 Z1941 70),(R u125 Z2728 125)⟩,⟨⟨Z863,Z3989,Z863,Z863⟩,Z1509,Z2158,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2907,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z921 u51 51),Z4015,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1533,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4095,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨Z532,Z3501,Z532,Z532⟩,(R Z1292 u154 154),Z1827,(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3935,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1413,(R u71 Z1993 71),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2947 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z955,Z4034,Z955,Z955⟩,Z1555,(R u48 Z2236 48)⟩,⟨⟨Z425,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z425,Z425⟩,⟨(R u7 Z1130 7),Z4118,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,Z2395⟩,⟨⟨Z566,Z3642,Z566,Z566⟩,(R Z1344 u155 155),Z1850,(R u115 Z2675 115)⟩,⟨⟨(R u48 Z746 48),Z3955,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1450 u61 61) u157 157),Z2034,Z2794⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3052,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z4053,Z981,Z981⟩,Z1593,Z2265⟩,⟨⟨Z466,Z3321,Z466,Z466⟩,⟨Z1174,Z4149,Z1174,Z1174⟩,Z1743,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z609,Z3897,Z609,Z609⟩,Z1377,(R Z1902 u69 69),Z2691⟩,⟨⟨(R u1 Z806 1),Z3975,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R u57 Z2081 57),(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3103 u123 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4074,Z1003,Z1003⟩,Z1622,(R u48 Z2330 48)⟩,⟨⟨Z503,Z3390,Z503,Z503⟩,Z1213,(R u115 Z1786 115),(R Z2566 u178 178)⟩,⟨⟨(R u6 Z650 6),Z3915,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1393,(R u70 Z1949 70),(R Z2749 u113 113)⟩,⟨⟨Z875,Z3993,Z875,Z875⟩,Z1513,(R (R Z2167 u105 105) u122 122),(R Z2882 u184 184)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2911,Z35,Z35⟩,⟨(R u115 Z928 115),Z4019,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1539,(R u48 Z2224 48)⟩,⟨⟨(R u1 Z370 1),(R u125 Z3188 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z4100,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),(R Z2378 u112 112)⟩,⟨⟨(R Z551 u140 140),Z3545,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1306,Z1832,Z2647⟩,⟨⟨(R u71 Z714 71),Z3943,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,(R u71 Z2000 71),Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2951 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z965,Z4038,Z965,Z965⟩,Z1565,(R u48 Z2240 48)⟩,⟨⟨Z437,Z3301,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4123,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1720,(R u63 Z2401 63)⟩,⟨⟨Z571,Z3670,Z571,Z571⟩,(R Z1348 u155 155),Z1866,(R u115 Z2679 115)⟩,⟨⟨(R u48 Z758 48),Z3959,(R u48 Z758 48),(R u48 Z758 48)⟩,(R u125 Z1458 125),Z2049,Z2801⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3075 u64 64) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z985,Z4059,Z985,Z985⟩,(R (R Z1609 u64 64) u160 160),(R Z2272 u112 112)⟩,⟨⟨Z473,Z3352,Z473,Z473⟩,⟨Z1184,Z4159,Z1184,Z1184⟩,Z1747,(R u57 Z2493 57)⟩,⟨⟨Z616,Z3903,Z616,Z616⟩,Z1381,(R u6 Z1920 6),Z2700⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3981,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1494,(R Z2138 u170 170),(R u115 Z2844 115)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u125 (R u121 Z3138 121) 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z4079,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1628,Z2335⟩,⟨⟨Z510,Z3424,Z510,Z510⟩,(R u57 Z1225 57),Z1800,Z2583⟩,⟨⟨(R u70 Z667 70),Z3919,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1400,Z1958,Z2756⟩,⟨⟨Z882,Z3997,Z882,Z882⟩,Z1518,(R Z2191 u171 171),Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z4006,Z894,Z894⟩,Z1525,(R Z2196 u171 171)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3158,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),Z4086,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1635,(R u48 Z2343 48)⟩,⟨⟨Z521,Z3446,Z521,Z521⟩,(R u57 Z1235 57),Z1815,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3926,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,(R u7 Z1971 7),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2920 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u115 Z937 115),Z4025,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1545,(R u48 Z2229 48)⟩,⟨⟨(R u1 Z383 1),Z3199,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1105,Z4108,Z1105,Z1105⟩,Z1695,(R u48 Z2384 48)⟩,⟨⟨Z556,Z3602,Z556,Z556⟩,(R (R Z1318 u89 89) u122 122),Z1839,Z2662⟩,⟨⟨(R u71 Z726 71),Z3948,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1422,Z2011,Z2786⟩⟩,⟨⟨⟨Z187,(R u57 Z2956 57),Z187,Z187⟩,⟨(R Z974 u148 148),Z4045,(R Z974 u148 148),(R Z974 u148 148)⟩,(R Z1583 u127 127),Z2252⟩,⟨⟨Z451,(R (R Z3313 u112 112) u127 127),Z451,Z451⟩,⟨(R u71 Z1155 71),Z4130,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1727,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z578,Z3817,Z578,Z578⟩,(R (R Z1370 u89 89) u123 123),Z1881,Z2684⟩,⟨⟨Z777,Z3966,Z777,Z777⟩,Z1482,(R u57 Z2067 57),Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3096,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z4065,Z991,Z991⟩,Z1615,(R u125 Z2305 125)⟩,⟨⟨Z481,Z3378,Z481,Z481⟩,Z1198,Z1774,Z2553⟩,⟨⟨(R Z627 u69 69),Z3908,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,(R u70 Z1935 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z856,Z3986,Z856,Z856⟩,Z1502,(R Z2143 u170 170),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2902,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4010,Z898,Z898⟩,Z1530,Z2214⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3179 u61 61) u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4091,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1639,Z2360⟩,⟨⟨Z526,Z3475,Z526,Z526⟩,Z1286,(R Z1824 u164 164),(R u115 Z2630 115)⟩,⟨⟨Z686,Z3932,Z686,Z686⟩,Z1410,(R u7 Z1978 7),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z4030,Z951,Z951⟩,(R u63 Z1550 63),Z2233⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u63 Z3231 63),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1126 7),Z4113,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1704,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z561,Z3632,Z561,Z561⟩,Z1322,Z1847,Z2666⟩,⟨⟨(R u71 Z732 71),Z3952,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1427,Z2023,Z2791⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u63 (R u57 Z3011 57) 63),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z4050,Z978,Z978⟩,Z1587,Z2259⟩,⟨⟨Z459,Z3318,Z459,Z459⟩,⟨Z1168,Z4137,Z1168,Z1168⟩,Z1736,(R u48 Z2439 48)⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,(R (R Z1374 u89 89) u123 123),Z1895,Z2688⟩,⟨⟨(R Z791 u112 112),Z3972,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1486,(R u57 Z2076 57),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3100 u122 122) u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z4070,Z1000,Z1000⟩,Z1619,(R u125 Z2322 125)⟩,⟨⟨Z495,Z3385,Z495,Z495⟩,Z1207,(R u115 Z1780 115),(R Z2563 u178 178)⟩,⟨⟨(R u6 Z644 6),Z3912,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,(R u70 Z1944 70),Z2729⟩,⟨⟨Z868,Z3990,Z868,Z868⟩,Z1510,Z2161,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2908,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z924 u51 51),Z4016,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1534,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3184 u64 64) u190 190),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4097,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1649 1),Z2374⟩,⟨⟨Z533,Z3517,Z533,Z533⟩,(R Z1293 u154 154),Z1828,(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3936,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1414,(R u71 Z1994 71),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2948 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z4035,Z958,Z958⟩,Z1561,Z2237⟩,⟨⟨Z431,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z431,Z431⟩,⟨(R u71 Z1139 71),Z4119,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1715,(R u63 Z2396 63)⟩,⟨⟨Z567,Z3645,Z567,Z567⟩,(R Z1345 u155 155),Z1851,(R u115 Z2676 115)⟩,⟨⟨(R u48 Z749 48),Z3956,(R u48 Z749 48),(R u48 Z749 48)⟩,(R (R Z1451 u61 61) u157 157),Z2038,Z2796⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3067,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,Z4054,Z982,Z982⟩,Z1601,Z2269⟩,⟨⟨Z468,Z3327,Z468,Z468⟩,⟨Z1176,Z4150,Z1176,Z1176⟩,Z1744,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z610,Z3900,Z610,Z610⟩,Z1378,Z1905,Z2692⟩,⟨⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R u57 Z2083 57),(R u115 Z2833 115)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3104 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z4075,Z1004,Z1004⟩,Z1624,(R u48 Z2331 48)⟩,⟨⟨Z504,Z3413,Z504,Z504⟩,Z1214,(R u115 Z1789 115),(R Z2567 u178 178)⟩,⟨⟨(R u6 Z653 6),Z3916,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1394,(R u70 Z1950 70),Z2753⟩,⟨⟨Z876,Z3994,Z876,Z876⟩,Z1514,(R (R Z2168 u105 105) u122 122),(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2914 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z4020,Z929,Z929⟩,Z1540,Z2225⟩,⟨⟨(R u1 Z373 1),(R u125 Z3192 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z4102,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),(R Z2379 u112 112)⟩,⟨⟨(R Z552 u140 140),Z3546,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1307,Z1834,Z2658⟩,⟨⟨(R u71 Z717 71),Z3944,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,(R u71 Z2002 71),Z2782⟩⟩,⟨⟨⟨Z141,(R u57 Z2952 57),Z141,Z141⟩,⟨Z966,Z4039,Z966,Z966⟩,Z1566,(R u48 Z2241 48)⟩,⟨⟨Z440,Z3303,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4125,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1721,Z2419⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,Z1353,Z1869,(R u115 Z2680 115)⟩,⟨⟨Z760,Z3960,Z760,Z760⟩,(R u125 Z1469 125),(R Z2059 u112 112),Z2802⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3076 u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z4060,Z986,Z986⟩,(R (R Z1610 u64 64) u160 160),(R Z2274 u112 112)⟩,⟨⟨Z474,Z3372,Z474,Z474⟩,⟨Z1186,Z4160,Z1186,Z1186⟩,Z1748,(R u57 Z2496 57)⟩,⟨⟨Z618,Z3904,Z618,Z618⟩,Z1382,(R u6 Z1921 6),Z2701⟩,⟨⟨Z845,Z3982,Z845,Z845⟩,Z1496,(R Z2139 u170 170),(R u115 Z2845 115)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u125 (R u121 Z3148 121) 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z4080,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1629,Z2339⟩,⟨⟨Z512,Z3425,Z512,Z512⟩,(R u57 Z1226 57),Z1801,Z2586⟩,⟨⟨(R u70 Z668 70),Z3920,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1402,(R u7 Z1962 7),Z2757⟩,⟨⟨Z884,Z3998,Z884,Z884⟩,Z1519,(R Z2192 u171 171),Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2899,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z4007,Z895,Z895⟩,Z1526,Z2201⟩,⟨⟨Z315,Z3175,Z315,Z315⟩,⟨Z1057,Z4087,Z1057,Z1057⟩,Z1636,(R u48 Z2345 48)⟩,⟨⟨Z522,Z3469,Z522,Z522⟩,Z1269,(R Z1820 u164 164),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3929,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1407,(R u7 Z1973 7),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2921 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u115 Z939 115),Z4027,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1546,(R u48 Z2230 48)⟩,⟨⟨(R u65 Z396 65),Z3200,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4109,Z1110,Z1110⟩,Z1696,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z557,Z3610,Z557,Z557⟩,(R (R Z1319 u89 89) u122 122),Z1840,Z2663⟩,⟨⟨(R u71 Z727 71),Z3949,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1423,(R u48 Z2016 48),Z2787⟩⟩,⟨⟨⟨Z188,(R u63 (R u57 Z3000 57) 63),Z188,Z188⟩,⟨(R Z975 u148 148),Z4046,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1584 u127 127),Z2253⟩,⟨⟨Z453,(R (R Z3314 u112 112) u127 127),Z453,Z453⟩,⟨(R u71 Z1156 71),Z4133,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1730,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,(R (R Z1371 u89 89) u123 123),Z1883,Z2685⟩,⟨⟨(R Z787 u112 112),Z3969,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1483,(R u57 Z2070 57),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3097,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z4066,Z992,Z992⟩,Z1616,(R u125 Z2310 125)⟩,⟨⟨Z484,Z3380,Z484,Z484⟩,Z1200,(R u115 Z1775 115),Z2557⟩,⟨⟨(R Z628 u69 69),Z3909,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1387,(R u70 Z1938 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z858,Z3987,Z858,Z858⟩,Z1506,Z2154,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2903,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z4011,Z900,Z900⟩,Z1531,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3180 u61 61) u64 64) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z4092,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,Z2361⟩,⟨⟨Z527,Z3488,Z527,Z527⟩,(R Z1290 u154 154),(R Z1825 u164 164),(R u115 Z2639 115)⟩,⟨⟨(R u7 Z691 7),Z3933,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1411,(R u71 Z1988 71),Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z4032,Z952,Z952⟩,(R u63 Z1552 63),(R u48 Z2234 48)⟩,⟨⟨Z421,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z421,Z421⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1705,(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z562,Z3635,Z562,Z562⟩,Z1323,Z1848,Z2667⟩,⟨⟨Z735,Z3953,Z735,Z735⟩,Z1428,(R u48 Z2025 48),Z2792⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u63 (R u57 Z3012 57) 63),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z4051,Z979,Z979⟩,Z1588,Z2263⟩,⟨⟨Z460,Z3319,Z460,Z460⟩,⟨Z1170,Z4138,Z1170,Z1170⟩,Z1741,(R u48 Z2448 48)⟩,⟨⟨(R Z602 u5 5),Z3868,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R Z1900 u69 69),Z2689⟩,⟨⟨Z792,Z3973,Z792,Z792⟩,Z1487,(R u57 Z2078 57),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3101 u122 122) u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z4072,Z1001,Z1001⟩,Z1620,(R Z2324 u105 105)⟩,⟨⟨Z496,Z3386,Z496,Z496⟩,Z1210,Z1783,(R Z2564 u178 178)⟩,⟨⟨(R u6 Z647 6),Z3913,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,(R u70 Z1946 70),(R u125 Z2734 125)⟩,⟨⟨Z872,Z3991,Z872,Z872⟩,Z1511,(R (R Z2164 u105 105) u122 122),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2909,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4017,Z925,Z925⟩,Z1535,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 Z3186 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4098,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1661 u161 161),(R Z2376 u112 112)⟩,⟨⟨Z534,Z3519,Z534,Z534⟩,(R Z1294 u154 154),Z1830,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3940,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,(R u71 Z1997 71),Z2779⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2949 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z960,Z4036,Z960,Z960⟩,Z1562,Z2238⟩,⟨⟨Z433,(R (R (R u63 Z3236 63) u64 64) u191 191),Z433,Z433⟩,⟨(R u71 Z1142 71),Z4120,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1716,(R u63 Z2398 63)⟩,⟨⟨Z568,Z3651,Z568,Z568⟩,(R Z1346 u155 155),Z1852,(R u115 Z2677 115)⟩,⟨⟨(R u48 Z752 48),Z3957,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R Z1453 u61 61) u157 157),Z2040,Z2797⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3073 u64 64) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z983,Z4056,Z983,Z983⟩,Z1604,(R Z2270 u112 112)⟩,⟨⟨Z469,Z3328,Z469,Z469⟩,⟨Z1178,Z4151,Z1178,Z1178⟩,Z1745,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z612,Z3901,Z612,Z612⟩,Z1379,(R u6 Z1912 6),Z2693⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,Z2117,(R u115 Z2838 115)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u125 (R u121 Z3136 121) 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z4077,Z1022,Z1022⟩,Z1626,(R u48 Z2332 48)⟩,⟨⟨Z506,Z3417,Z506,Z506⟩,(R u57 Z1220 57),Z1794,Z2579⟩,⟨⟨(R u70 Z661 70),Z3917,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u70 Z1951 70),Z2754⟩,⟨⟨Z878,Z3995,Z878,Z878⟩,Z1516,(R Z2169 u122 122),(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2916 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u115 Z931 115),Z4021,(R u115 Z931 115),(R u115 Z931 115)⟩,(R u63 Z1541 63),Z2226⟩,⟨⟨(R u1 Z376 1),(R u125 Z3193 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z4103,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1687 u105 105) u113 113),(R Z2381 u112 112)⟩,⟨⟨(R Z553 u140 140),Z3550,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1309,Z1835,Z2659⟩,⟨⟨(R u71 Z720 71),Z3945,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,(R u71 Z2003 71),Z2783⟩⟩,⟨⟨⟨Z161,(R u57 Z2953 57),Z161,Z161⟩,⟨Z967,Z4041,Z967,Z967⟩,Z1571,(R u48 Z2242 48)⟩,⟨⟨Z443,Z3305,Z443,Z443⟩,⟨(R u71 Z1150 71),Z4127,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1722,Z2421⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,Z1354,(R Z1874 u5 5),(R u115 Z2681 115)⟩,⟨⟨Z766,Z3961,Z766,Z766⟩,(R u125 Z1470 125),(R Z2061 u112 112),Z2803⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3077 u64 64) u188 188),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,Z4061,Z987,Z987⟩,(R (R Z1612 u64 64) u160 160),(R Z2275 u112 112)⟩,⟨⟨Z477,Z3373,Z477,Z477⟩,⟨Z1187,Z4162,Z1187,Z1187⟩,Z1751,(R u57 Z2497 57)⟩,⟨⟨Z619,Z3905,Z619,Z619⟩,Z1383,(R u6 Z1923 6),Z2704⟩,⟨⟨Z847,Z3983,Z847,Z847⟩,Z1497,(R Z2140 u170 170),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u125 (R u121 Z3149 121) 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1631,(R u48 Z2340 48)⟩,⟨⟨Z513,Z3427,Z513,Z513⟩,(R u57 Z1229 57),Z1805,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,(R u7 Z1965 7),Z2758⟩,⟨⟨Z886,Z4001,Z886,Z886⟩,Z1520,(R Z2193 u171 171),Z2889⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473645 ok2473645)
