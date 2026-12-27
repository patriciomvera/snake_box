import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13577312605488242360368) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 57349) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 123709622493337)) (node (node (lf 1433759) (lf 141304224751809) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 1785991) (lf 129204361732267) (lf 129204361732267)) (lf 46734412161093) (lf 1004422578034032798)) (node (node (lf 87421443301523) (lf 3522851) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827497287824) (lf 16912678936) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314784459) (lf 131407143526599)) (node (node (lf 12684861595) (lf 3424597) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (lf 14430134419) (lf 131407411962027))) (node (node (node (lf 1613957) (lf 9445818463007429755056) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 1523717) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405487) (lf 14698569931)) (node (node (lf 10134659219) (lf 3227907) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 10201735192) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 141302345490593)) (node (node (lf 18143619768341) (lf 3309873) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447603) (lf 100067638165556) (lf 103916265447603) (lf 103916265447603)) (lf 1679557) (lf 66528037642343)) (node (node (lf 10805829787) (lf 3490145) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297257) (lf 126458065109076) (lf 136901614297257) (lf 136901614297257)) (lf 1540282755513507910) (lf 132507057873069))) (node (node (node (lf 6198790635083801870468) (lf 206716307046488) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 15435874309) (lf 57727649128487) (lf 57727649128487)) (lf 96716463925156082222497824) (lf 16980386005)) (node (node (lf 46731190542357) (lf 3195149) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 14362484822) (lf 11879702695) (lf 11879702695)) (lf 1035945575865442438) (lf 1603340847951945796)) (node (node (lf 88520954929289) (lf 3211583) (lf 88520954929289) (lf 88520954929289)) (node (lf 1396149973103861798) (lf 109963377180726) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 16040714443) (lf 108807751488355205353373736)) (node (node (lf 53328528777241) (lf 3178861) (lf 53328528777241) (lf 53328528777241)) (node (lf 9150449853405433495704) (lf 1917146) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1777753) (lf 9298240007368015970476))) (node (node (node (lf 1417373) (lf 1153058410315055288) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 11275395112) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728441) (lf 6510338127)) (node (node (lf 7822122132367603810436) (lf 3162391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 2064529) (lf 62126769446957) (lf 62126769446957)) (lf 128107668906183) (lf 1062977070777794724)) (node (node (lf 1269787) (lf 3211591) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 15033909344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 132505178595533) (lf 128108474212521)) (node (node (lf 8265006124671624741008) (lf 3408249) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221977629) (lf 131956831289446) (lf 35738221977629) (lf 35738221977629)) (lf 66526426865689) (lf 131407411994831)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419363561) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026919682362613892) (lf 139269) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 9298023808194401632412) (lf 136904298930377)) (node (node (lf 1187857) (lf 141303956250849) (lf 1187857) (lf 1187857)) (node (lf 128654538801323) (lf 15301927012) (lf 128654538801323) (lf 128654538801323)) (lf 97926090784102505085681668) (lf 1585320401457315872)) (node (node (lf 118208171548823) (lf 3211559) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550856883) (lf 105564391079976) (lf 12550856883) (lf 12550856883)) (lf 1679437) (lf 135805189808295)) (node (node (lf 1319069) (lf 3359063) (lf 1319069) (lf 1319069)) (node (lf 35737953443865) (lf 14631370824) (lf 35737953443865) (lf 35737953443865)) (lf 186922882998340) (lf 1071986469458690218))) (node (node (node (lf 319495) (lf 1859795) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 13422362629) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 122610245001371)) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 12080783412) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 17248821457)) (node (node (lf 48932092846103) (lf 3473717) (lf 48932092846103) (lf 48932092846103)) (node (lf 103915996881045) (lf 116560312827956) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 66527500754985)) (node (node (lf 10671579287) (lf 3391845) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184565) (lf 16913170516) (lf 136902151184565) (lf 136902151184565)) (lf 1540282755446259734) (lf 139104127639757))) (node (node (node (lf 368657) (lf 1693419987324829752) (lf 368657) (lf 368657)) (node (lf 89464347826474012186542088) (lf 16107044869) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238511067168) (lf 16980287693)) (node (node (lf 83418980732527781374738436) (lf 3326221) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 15033573472) (lf 12819226795) (lf 12819226795)) (lf 99135754527527676485877828) (lf 130307766132963)) (node (node (lf 119307280507017) (lf 3408193) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (lf 8781650092566125297862) (lf 128108608659625)) (node (node (lf 87046200935750735069642768) (lf 3211631) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916399648939) (lf 125359358771296) (lf 103916399648939) (lf 103916399648939)) (lf 48934106603545) (lf 7584211047))) (node (node (node (lf 253969) (lf 17249050861) (lf 253969) (lf 253969)) (node (lf 128104447385737) (lf 12214919222) (lf 128104447385737) (lf 128104447385737)) (lf 7121298999747529801888) (lf 12913153249393488019486)) (node (node (lf 30238247673875) (lf 3375385) (lf 30238247673875) (lf 30238247673875)) (node (lf 97318524526761) (lf 12483493912) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035269) (lf 1612349146718330950)) (node (node (lf 120409073885339) (lf 3375433) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558581) (lf 16107651184) (lf 35737953558581) (lf 35737953558581)) (lf 123709085556937) (lf 136904835670185)) (node (node (lf 1351717) (lf 3506553) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 16644915320) (lf 106115557187757) (lf 106115557187757)) (lf 66526426767385) (lf 1080995317913600174)))) (node (node (node (node (lf 1089541) (lf 141303419347177) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 10200743941) (lf 30239321546787) (lf 30239321546787)) (lf 35738356211743) (lf 9150593986187843240136)) (node (node (lf 663569) (lf 1157563659344281824) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 1917063) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 15101321433)) (node (node (lf 118209782145171) (lf 3408169) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 14631108648) (lf 1482805) (lf 1482805)) (lf 7315497029) (lf 9076843046387410583718)) (node (node (lf 1302559) (lf 3490135) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 15705112648) (lf 106115288719541) (lf 106115288719541)) (lf 1531272257522401300) (lf 1941613))) (node (node (node (lf 1368199) (lf 16712130791) (lf 1368199) (lf 1368199)) (node (lf 819750800968704134) (lf 14362001413) (lf 819750800968704134) (lf 819750800968704134)) (lf 864796144299262110) (lf 16980386011)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 1523857) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 141302345375905)) (node (node (lf 48930482233353) (lf 3408183) (lf 48930482233353) (lf 48930482233353)) (node (lf 828761849185206420) (lf 125356405981236) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449731143) (lf 62129454227497)) (node (node (lf 14966579351) (lf 3539301) (lf 14966579351) (lf 14966579351)) (node (lf 106115288604825) (lf 126458199326806) (lf 106115288604825) (lf 106115288604825)) (lf 118211661586583) (lf 132507057823917))) (node (node (node (lf 630829) (lf 136905775456441) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 2064389) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421857) (lf 1135030266031145116)) (node (node (lf 117108257235091) (lf 3260687) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 15436226662) (lf 16040583343) (lf 16040583343)) (lf 99135754527527676485877768) (lf 125909316706469)) (node (node (lf 119309428007061) (lf 3522881) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505339063) (lf 131953610063926) (lf 135802505339063) (lf 135802505339063)) (lf 62128917192783) (lf 136904835915977)) (node (node (lf 123705863954585) (lf 3375473) (lf 123705863954585) (lf 123705863954585)) (node (lf 102816351084699) (lf 136354475212896) (lf 102816351084699) (lf 102816351084699)) (lf 66526426882121) (lf 7449927759))) (node (node (node (lf 647199) (lf 140754468831420) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 12886007872) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 123710025162959)) (node (node (lf 47832447000599) (lf 3490073) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607919) (lf 117657945423896) (lf 132504104607919) (lf 132504104607919)) (lf 7969930299079227113608) (lf 1612349146650951718)) (node (node (lf 837756402579759250) (lf 3490121) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558569) (lf 116561118134336) (lf 35737953558569) (lf 35737953558569)) (lf 8265082710607389065360) (lf 9150634525732254580904)) (node (node (lf 29140078370853) (lf 3416479) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665309) (lf 16913465464) (lf 103916399665309) (lf 103916399665309)) (lf 119311441764505) (lf 62129856946257)))) (node (node (node (node (lf 565253) (lf 9445818464107210014896) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 12080021509) (lf 56628540153895) (lf 56628540153895)) (lf 4228309039) (lf 9150593986187708924056)) (node (node (lf 1712273) (lf 3162371) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 16644104312) (lf 11879686315) (lf 11879686315)) (lf 1026937276696404100) (lf 141302345490649)) (node (node (lf 7896026202252887867526) (lf 3522857) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1387141674337476628) (lf 15704850472) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 15906480331) (lf 62129454243941)) (node (node (lf 4228112411) (lf 3375457) (lf 4228112411) (lf 4228112411)) (node (lf 106115288719529) (lf 117661971955796) (lf 106115288719529) (lf 106115288719529)) (lf 972894631594852500) (lf 1639370194458083372))) (node (node (node (lf 79790579942186610048679940) (lf 16577781943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 15033171973) (lf 1384489) (lf 1384489)) (lf 35738356260913) (lf 14698586269)) (node (node (lf 46730922074131) (lf 3227913) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 13422960712) (lf 4228243495) (lf 4228243495)) (lf 127008023109831) (lf 15772475619)) (node (node (lf 84628054252200188107210760) (lf 3522871) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638441930791) (lf 136351522422836) (lf 34638441930791) (lf 34638441930791)) (lf 14966989007) (lf 66528037642313)) (node (node (lf 35736342749209) (lf 3457383) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084382990303170461848) (lf 16913186902) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 9076798002144061571222) (lf 139104127590573))) (node (node (node (lf 1679505) (lf 141303956054201) (lf 1679505) (lf 1679505)) (node (lf 101716168335497) (lf 1187975) (lf 101716168335497) (lf 101716168335497)) (lf 106115691323553) (lf 1826911)) (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 16107315312) (lf 62125695688745) (lf 62125695688745)) (lf 110514274869385) (lf 1062977070778040516)) (node (node (lf 7969822190145161576596) (lf 3227973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642742935) (lf 13423296584) (lf 105015642742935) (lf 105015642742935)) (lf 62128917192777) (lf 132506789388489)) (node (node (lf 123708011454617) (lf 3482023) (lf 123708011454617) (lf 123708011454617)) (node (lf 846779546229620890) (lf 131956697071716) (lf 846779546229620890) (lf 846779546229620890)) (lf 66526963769429) (lf 132507192090831))) (node (node (node (lf 1695889) (lf 7449862207) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 14228185172) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 1008928926708973774)) (node (node (lf 47832447049751) (lf 3244321) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607913) (lf 126454038577176) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443753096) (lf 131407277777095)) (node (node (lf 4093911069) (lf 3211601) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136297) (lf 125357211287616) (lf 66524279136297) (lf 66524279136297)) (lf 14430150867) (lf 131407546245291)) (node (node (lf 88253503491431971867082756) (lf 3441023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138605) (lf 136903762043081) (lf 62129454063665))))) (node (node (node (node (node (lf 286739) (lf 13577312604388730732592) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 1105925) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 136903762026697)) (node (node (lf 1695903) (lf 141304224686305) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 15033171975) (lf 129205167038635) (lf 129205167038635)) (lf 55530505183301) (lf 1843297)) (node (node (lf 100615582834835) (lf 3195173) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405043) (lf 98967321215016) (lf 12282405043) (lf 12282405043)) (lf 129207314800843) (lf 127008828350631)) (node (node (lf 1286299) (lf 3473749) (lf 1286299) (lf 1286299)) (node (lf 31339638497305) (lf 16913006656) (lf 31339638497305) (lf 31339638497305)) (lf 14698569875) (lf 131407411765419))) (node (node (node (lf 1105927) (lf 2023651) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1523845) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405471) (lf 14698569883)) (node (node (lf 10403094675) (lf 3260675) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 11274616849) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 15101272273)) (node (node (lf 13745439023113) (lf 3375413) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740197) (lf 12483723316) (lf 101716973740197) (lf 101716973740197)) (lf 15906480325) (lf 62129454243913)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297241) (lf 15705210964) (lf 136901614297241) (lf 136901614297241)) (lf 1540282755513507862) (lf 139104127639781))) (node (node (node (lf 7379382255801213173892) (lf 206716307046456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 15436128358) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238779568176) (lf 15101239453)) (node (node (lf 46732801155093) (lf 3244301) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 1785873) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 1603340847951945764)) (node (node (lf 101715631349911) (lf 3277119) (lf 101715631349911) (lf 101715631349911)) (node (lf 1396149973103861782) (lf 116560447045686) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14966972615) (lf 132506789404901)) (node (node (lf 53330676293661) (lf 3195245) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405299277976) (lf 16107913328) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 53332287348821) (lf 9298226494919463764140))) (node (node (node (lf 1679517) (lf 1121531562716496056) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 12080021511) (lf 128104984289445) (lf 128104984289445)) (lf 106115557105825) (lf 6510338079)) (node (node (lf 7822230220957683957892) (lf 3211543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 92369177608216) (lf 62126769446953) (lf 62126769446953)) (lf 119310502125705) (lf 1892455)) (node (node (lf 102815008792731) (lf 3227975) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651826838) (lf 15302344804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709085573321) (lf 136905372803273)) (node (node (lf 8265006124671490523280) (lf 3424633) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1423172670715166748) (lf 136354877866086) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 66526963769417) (lf 131407411994799)))) (node (node (node (node (lf 1204357) (lf 132507192074449) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049348) (lf 1187845) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 9298023808193998979228) (lf 123709622395033)) (node (node (lf 139273) (lf 141303956250817) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 15435874311) (lf 1417261) (lf 1417261)) (lf 97926681079912863791333380) (lf 1585320401457250336)) (node (node (lf 118209782161559) (lf 3227943) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 109962437656616) (lf 12282388627) (lf 12282388627)) (lf 7315497035) (lf 9076870068535266394310)) (node (node (lf 12684861589) (lf 3408215) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023593) (lf 123158724870216) (lf 66524816023593) (lf 66524816023593)) (lf 186922882998292) (lf 1071986469458493610))) (node (node (node (lf 581639) (lf 1859763) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 13422862408) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 999919527894007962)) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 15906349229) (lf 12214255633) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 15101206689)) (node (node (lf 18143619751945) (lf 3506485) (lf 18143619751945) (lf 18143619751945)) (node (lf 6936804533563976614036) (lf 117659824472116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6376005711) (lf 57731273269289)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (node (lf 101716973658265) (lf 14631485526) (lf 101716973658265) (lf 101716973658265)) (lf 122610110881991) (lf 139104127639725))) (node (node (node (lf 630801) (lf 141303956300009) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582280) (lf 16107217008) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208974138999439392) (lf 16980287645)) (node (node (lf 83418980840616371454885892) (lf 3162383) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040452267) (lf 15301640209) (lf 16040452267) (lf 16040452267)) (lf 99135164195684672269221896) (lf 128108474425541)) (node (node (lf 119309428007063) (lf 3440961) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107957911) (lf 125356540198966) (lf 101717107957911) (lf 101717107957911)) (lf 1712209) (lf 136905372803303)) (node (node (lf 106113677910173) (lf 3285391) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399648923) (lf 126458870415456) (lf 103916399648923) (lf 103916399648923)) (lf 53332287348809) (lf 62129856897071))) (node (node (node (lf 385041) (lf 141304224653501) (lf 385041) (lf 385041)) (node (lf 101716705222793) (lf 1523719) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545776) (lf 123710025195735)) (node (node (lf 47830433718291) (lf 3408153) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783085) (lf 105563317338136) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906181) (lf 1612349146718330918)) (node (node (lf 102815008776339) (lf 3408201) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813353) (lf 16644522104) (lf 31339772813353) (lf 31339772813353)) (lf 132505178579145) (lf 9150666052579048063176)) (node (node (lf 29139809902627) (lf 3539321) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187741) (lf 2064618) (lf 106115557187741) (lf 106115557187741)) (lf 123709622509781) (lf 1080995317645164718)))) (node (node (node (node (lf 73733) (lf 132507057856689) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 10201636888) (lf 56627600613411) (lf 56627600613411)) (lf 4362592311) (lf 8265118743802991411352)) (node (node (lf 1187977) (lf 1157563659344150720) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 16107044871) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 15101321425)) (node (node (lf 118209782210711) (lf 3424553) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638464533) (lf 123156577386536) (lf 31339638464533) (lf 31339638464533)) (lf 14027432139) (lf 9076870068535266164902)) (node (node (lf 2214846487) (lf 3539287) (lf 2214846487) (lf 2214846487)) (node (lf 101717107974313) (lf 131954818023496) (lf 101717107974313) (lf 101717107974313)) (lf 14564368581) (lf 62129722662989))) (node (node (node (lf 1630343) (lf 16712130775) (lf 1630343) (lf 1630343)) (node (lf 1035923583082487942) (lf 14362386518) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 864796144030826654) (lf 15101288605)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 12885426193) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 9445746397715736690848)) (node (node (lf 84626873552489231146975240) (lf 3424567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 846776247694688404) (lf 126455917625396) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449862223) (lf 66527500738633)) (node (node (lf 14966841503) (lf 3359079) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184553) (lf 15705227350) (lf 136902151184553) (lf 136902151184553)) (lf 122609976533143) (lf 139104396091597))) (node (node (node (lf 9887797121271134814212) (lf 136905775325369) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 92919941079177) (lf 2064517) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744829) (lf 1135030266031079580)) (node (node (lf 99516339626131) (lf 3293455) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 1916945) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527527676485861384) (lf 130307766132933)) (node (node (lf 101715631349897) (lf 3547567) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (lf 53331750395977) (lf 136904835915945)) (node (node (lf 123708011454623) (lf 3408241) (lf 123708011454623) (lf 123708011454623)) (node (lf 855787295844221098) (lf 16913268832) (lf 855787295844221098) (lf 855787295844221098)) (lf 48934106505241) (lf 7449927727))) (node (node (node (lf 9961593105864873607174) (lf 909407) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 13422362631) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 123710025162911)) (node (node (lf 30238650327059) (lf 3522841) (lf 30238650327059) (lf 30238650327059)) (node (lf 106114751766697) (lf 14630977560) (lf 106114751766697) (lf 106114751766697)) (lf 8560226109437932765320) (lf 128108608643271)) (node (node (lf 981871590655615122) (lf 3539273) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558553) (lf 117660629778496) (lf 35737953558553) (lf 35737953558553)) (lf 8855378520966094717072) (lf 9150666052579047833768)) (node (node (lf 55528357437477) (lf 3359103) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 123709622509769) (lf 62129856946225)))) (node (node (node (node (lf 1122437) (lf 8892402629997261095088) (lf 1122437) (lf 1122437)) (node (lf 30239724199971) (lf 12080685108) (lf 30239724199971) (lf 30239724199971)) (lf 4228309023) (lf 14967070931)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 2064391) (lf 11611234469) (lf 11611234469)) (lf 1026937276964839556) (lf 123710025179297)) (node (node (lf 7896026205551489900678) (lf 3195179) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1387139475112755220) (lf 131952670539816) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14027432133) (lf 66527500755045)) (node (node (lf 4228112407) (lf 3408225) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719513) (lf 14631469140) (lf 106115288719513) (lf 106115288719513)) (lf 1761367) (lf 132507057873125))) (node (node (node (lf 79791760533807327459983364) (lf 16577650871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 15033475168) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260897) (lf 16980336845)) (node (node (lf 46731190509587) (lf 3260681) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468967) (lf 14227767313) (lf 7449468967) (lf 7449468967)) (lf 963883583378350214) (lf 128658297356515)) (node (node (lf 84628054252200188107194376) (lf 3178813) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638441930775) (lf 16912908340) (lf 34638441930775) (lf 34638441930775)) (lf 16040730831) (lf 66528037642281)) (node (node (lf 53328528793625) (lf 3506535) (lf 53328528793625) (lf 53328528793625)) (node (lf 9150449853405433594024) (lf 15034171488) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 9076770979996205891734) (lf 9298240007368016167116))) (node (node (node (lf 1286277) (lf 136904835801273) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 10200743943) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744817) (lf 53332690001999)) (node (node (lf 117110136316053) (lf 3195157) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446959) (lf 16643981329) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013063) (lf 1062977070778040484)) (node (node (lf 7969822186296669536392) (lf 3260741) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 14228602964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 101553310987325458780586000) (lf 132506789388457)) (node (node (lf 7084274890716363292816) (lf 3506545) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 855786745484361882) (lf 136354743648356) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332287332377) (lf 132507192090799))) (node (node (node (lf 1302663) (lf 210014103650366) (lf 1302663) (lf 1302663)) (node (lf 25841543503907) (lf 14362001415) (lf 25841543503907) (lf 25841543503907)) (lf 46734412128323) (lf 1008928926708973726)) (node (node (lf 84022336846697872777953286) (lf 3277089) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7084346957107568115856) (lf 15704719384) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 181424653697099) (lf 131407277777063)) (node (node (lf 4093878293) (lf 3342673) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136281) (lf 126456722931776) (lf 66524279136281) (lf 66524279136281)) (lf 14698586323) (lf 130307900334251)) (node (node (lf 88255274378863047984037892) (lf 3473791) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138589) (lf 119311441666201) (lf 13577312605488510992464))))) (node (node (node (node (node (lf 548883) (lf 132507192107241) (lf 548883) (lf 548883)) (node (lf 810742502202318980) (lf 1089543) (lf 810742502202318980) (lf 810742502202318980)) (lf 139100905971869) (lf 119311307448473)) (node (node (lf 1695919) (lf 141304224686273) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 15033491552) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 53332689952801)) (node (node (lf 118207768879251) (lf 3227941) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550840499) (lf 100066832859176) (lf 12550840499) (lf 12550840499)) (lf 119860593524939) (lf 135805726941351)) (node (node (lf 10805813397) (lf 3490133) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 116561655005256) (lf 66524279119913) (lf 66524279119913)) (lf 1744981) (lf 129207851638955))) (node (node (node (lf 73735) (lf 2023635) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 12885426181) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 14698504347)) (node (node (lf 12013707411) (lf 3326211) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 11275477032) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 17248821465)) (node (node (lf 18143619768329) (lf 3391797) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447589) (lf 105565196386356) (lf 103916265447589) (lf 103916265447589)) (lf 1941709) (lf 62129454243881)) (node (node (lf 12819112095) (lf 3539297) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703145) (lf 131955623329876) (lf 106115288703145) (lf 106115288703145)) (lf 1540279456911376406) (lf 130307900350669))) (node (node (node (lf 7379454313395251101828) (lf 206716306915384) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582308) (lf 1916933) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779568160) (lf 16980385997)) (node (node (lf 46732801187861) (lf 3260685) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 1786001) (lf 16040468655) (lf 16040468655)) (lf 40136939708425) (lf 1603338648727093284)) (node (node (lf 119307817394327) (lf 3350935) (lf 119307817394327) (lf 119307817394327)) (node (lf 1396146674501730326) (lf 117659958689846) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 16040714439) (lf 136904835916005)) (node (node (lf 53330676293657) (lf 3309933) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559987) (lf 16644784248) (lf 105016045559987) (lf 105016045559987)) (lf 48934106603593) (lf 9298240007367613317292))) (node (node (node (lf 1679533) (lf 9445854497302006923448) (lf 1679533) (lf 1679533)) (node (lf 101716168319113) (lf 12080701492) (lf 101716168319113) (lf 101716168319113)) (lf 141300197728433) (lf 6376054863)) (node (node (lf 7822230220957885309060) (lf 3227927) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91880723694654925561987088) (lf 98966247473176) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595147913) (lf 57731273252903)) (node (node (lf 102814874558611) (lf 3260743) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653868811560468630) (lf 15436562534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 132505178595529) (lf 136905372803241)) (node (node (lf 2617548835) (lf 3449251) (lf 2617548835) (lf 2617548835)) (node (lf 1423171020843745308) (lf 16913317990) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 53332287234073) (lf 1080995317913796814)))) (node (node (node (node (lf 1204359) (lf 132507192074417) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1089553) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 136904298930329)) (node (node (lf 270353) (lf 141303956119745) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 15436144742) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 12986944728738332016672)) (node (node (lf 100615985488019) (lf 3309863) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 116559507521576) (lf 12550824083) (lf 12550824083)) (lf 5436448837) (lf 9076870068535266394278)) (node (node (lf 1286293) (lf 3424599) (lf 1286293) (lf 1286293)) (node (lf 66524816023577) (lf 125357748158536) (lf 66524816023577) (lf 66524816023577)) (lf 1531272257522401300) (lf 1062978719843958954))) (node (node (node (lf 1122439) (lf 1728691) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 14227767301) (lf 127005875314855) (lf 127005875314855)) (lf 864796144299327662) (lf 15101288661)) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 12215001142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98530627489893313900199942) (lf 17248821409)) (node (node (lf 48930482233365) (lf 3522869) (lf 48930482233365) (lf 48930482233365)) (node (lf 846777897163571364) (lf 14631206964) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449747535) (lf 66528037642341)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280873) (lf 123159664394326) (lf 136901614280873) (lf 136901614280873)) (lf 122610110881943) (lf 139104396091621))) (node (node (node (lf 368645) (lf 141303956299993) (lf 368645) (lf 368645)) (node (lf 89464347826477860678565896) (lf 16643981317) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421881) (lf 1135030266031145164)) (node (node (lf 86321931657363) (lf 3211535) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 15302008932) (lf 12819226791) (lf 12819226791)) (lf 99135754491495030974873608) (lf 128108474425509)) (node (node (lf 101715094446217) (lf 3473729) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (lf 53331750412361) (lf 132506789404873)) (node (node (lf 123705863954589) (lf 3309935) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911276715) (lf 15705309280) (lf 105015911276715) (lf 105015911276715)) (lf 66526963769431) (lf 7584211023))) (node (node (node (lf 647185) (lf 17249050813) (lf 647185) (lf 647185)) (node (lf 128105521225897) (lf 1523847) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545760) (lf 123710025195727)) (node (node (lf 30238650343447) (lf 3424537) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783081) (lf 109961363914776) (lf 106114751783081) (lf 106114751783081)) (lf 128106595131529) (lf 1612345848116068390)) (node (node (lf 120409073901723) (lf 3424585) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 2064570) (lf 31339772813337) (lf 31339772813337)) (lf 132506252353741) (lf 9150666052579048063144)) (node (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (node (lf 139101174472891) (lf 136355548954736) (lf 139101174472891) (lf 139101174472891)) (lf 119311441764553) (lf 1076488969238724782)))) (node (node (node (node (lf 172037) (lf 141303419117745) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 11274616837) (lf 30239724216359) (lf 30239724216359)) (lf 4362592303) (lf 9150593986187843240088)) (node (node (lf 1319057) (lf 1157563658807279808) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 16107233392) (lf 7315234853) (lf 7315234853)) (lf 954875284611965060) (lf 17248821471)) (node (node (lf 6715326495144419672198) (lf 3457321) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 125355600674856) (lf 33538661720085) (lf 33538661720085)) (lf 13758980293) (lf 9076870067985174806694)) (node (node (lf 4228128799) (lf 3318163) (lf 4228128799) (lf 4228128799)) (node (lf 101717107974297) (lf 136352864600136) (lf 101717107974297) (lf 101717107974297)) (lf 14564368533) (lf 62129722662957))) (node (node (node (lf 1122313) (lf 16712130743) (lf 1122313) (lf 1122313)) (node (lf 1035927981128999046) (lf 1785861) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 860289795624386718) (lf 14698586317)) (node (node (lf 1220629) (lf 3178761) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 12886089792) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 15504023779)) (node (node (lf 84628054252200188107210772) (lf 3473719) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 846777897163456660) (lf 15704948788) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 66527500738601)) (node (node (lf 8191210140627843104918) (lf 3408231) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184537) (lf 131955757547606) (lf 136902151184537) (lf 136902151184537)) (lf 9076798002144061571270) (lf 139104396091565))) (node (node (node (lf 1286289) (lf 141303956185305) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 1187847) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389089) (lf 1135026967093543068)) (node (node (lf 117110136283283) (lf 3326223) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 1917073) (lf 1450033) (lf 1450033)) (lf 119310502125765) (lf 130307766132901)) (node (node (lf 6789122479188201341064) (lf 3490115) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015642841239) (lf 16912924726) (lf 105015642841239) (lf 105015642841239)) (lf 62127843418185) (lf 128108608430249)) (node (node (lf 106113677893785) (lf 3441009) (lf 106113677893785) (lf 106113677893785)) (node (lf 855787295844221082) (lf 126459138850916) (lf 855787295844221082) (lf 855787295844221082)) (lf 66526426882073) (lf 13503521126143398363182))) (node (node (node (lf 1302673) (lf 909375) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 13422878792) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 122610245099727)) (node (node (lf 47830836371475) (lf 3178785) (lf 47830836371475) (lf 47830836371475)) (node (lf 132503030833321) (lf 123155503644696) (lf 132503030833321) (lf 132503030833321)) (lf 8560262138234951729288) (lf 128108608643239)) (node (node (lf 1286173) (lf 3195211) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 14631305280) (lf 66524816023607) (lf 66524816023607)) (lf 8855446076609906966672) (lf 9150666052578913616040)) (node (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 136904298930391) (lf 62129856716849)))) (node (node (node (node (lf 1220741) (lf 9445818464107209818288) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 12214255621) (lf 56628003266595) (lf 56628003266595)) (lf 11732417495893667069982) (lf 14967070923)) (node (node (lf 1543675923) (lf 3195139) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 2064519) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 141302345490641)) (node (node (lf 7896026205551422750854) (lf 3178801) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1387141674136010772) (lf 136350717116456) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1712333) (lf 57731273498697)) (node (node (lf 6375596055) (lf 3440993) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184567) (lf 123159530176596) (lf 136902151184567) (lf 136902151184567)) (lf 48934106488855) (lf 139104396091627))) (node (node (node (lf 79791760605864921497911300) (lf 1117028512710705334) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 15301640197) (lf 22542605918217) (lf 22542605918217)) (lf 35738356162593) (lf 16980336797)) (node (node (lf 46732801122323) (lf 3293449) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 14228267092) (lf 7449600047) (lf 7449600047)) (lf 1035941177416278150) (lf 1876069)) (node (node (lf 88520954929301) (lf 3277117) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772698647) (lf 12483739702) (lf 31339772698647) (lf 31339772698647)) (lf 13893198023) (lf 62129453998121)) (node (node (lf 53330676293663) (lf 3539303) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150449853405433594008) (lf 15302606948) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 9076798002144061472918) (lf 9298240007368016167084))) (node (node (node (lf 1417349) (lf 1153058410315186392) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 10201653272) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744801) (lf 6510338135)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605737) (lf 16644186232) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035271) (lf 1044961022799544484)) (node (node (lf 7969822190145161576584) (lf 3342661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653869361651925158) (lf 14362820694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 101553901283135817486237712) (lf 136904835899593)) (node (node (lf 8264866511433774596240) (lf 3252619) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1548349) (lf 16913301604) (lf 1548349) (lf 1548349)) (lf 66526426865737) (lf 132507192058063))) (node (node (node (lf 1433735) (lf 141304224751857) (lf 1433735) (lf 1433735)) (node (lf 163830319906859) (lf 14362402902) (lf 163830319906859) (lf 163830319906859)) (lf 55530505150531) (lf 1008928926708908190)) (node (node (lf 84023517438318590189256710) (lf 3359011) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855234388183685070992) (lf 131951596797976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416455883) (lf 135805324288199)) (node (node (lf 10805813403) (lf 3375445) (lf 10805813403) (lf 10805813403)) (node (lf 35737953542185) (lf 15705047104) (lf 35737953542185) (lf 35737953542185)) (lf 14295916691) (lf 130307900137643)) (node (node (lf 99517413531813) (lf 3506559) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 136903762043033) (lf 13577312605488510992432))))) (node (node (node (node (node (lf 548899) (lf 132507192107185) (lf 548899) (lf 548899)) (node (lf 1026915284316102788) (lf 1106053) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 7084401006900703232156) (lf 136903762026649)) (node (node (lf 927837191354318982) (lf 141304224555201) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102266259734699) (lf 15301640199) (lf 102266259734699) (lf 102266259734699)) (lf 55531042086981) (lf 1585320401457315920)) (node (node (lf 100615985504407) (lf 3162407) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170899) (lf 12483625000) (lf 12148170899) (lf 12148170899)) (lf 128656686547147) (lf 131407143297191)) (node (node (lf 12684894365) (lf 3539285) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119897) (lf 117661166649416) (lf 66524279119897) (lf 66524279119897)) (lf 48933972254741) (lf 1071986469458690250))) (node (node (node (lf 188423) (lf 2023603) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 12885991488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372703) (lf 122610245066907)) (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 12080021521) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 15101272225)) (node (node (lf 48930482233367) (lf 3424565) (lf 48930482233367) (lf 48930482233367)) (node (lf 103916265447573) (lf 109963242962996) (lf 103916265447573) (lf 103916265447573)) (lf 1695823) (lf 66527500755017)) (node (node (lf 14966595743) (lf 3375461) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703129) (lf 136353669906516) (lf 106115288703129) (lf 106115288703129)) (lf 12617996333166656798742) (lf 130307900350637))) (node (node (node (lf 237585) (lf 1693419987324829752) (lf 237585) (lf 237585)) (node (lf 89464347790445215167578120) (lf 1917061) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11806208975238779502624) (lf 16980385949)) (node (node (lf 83417800140907063963435012) (lf 3293453) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 15033171985) (lf 11745452199) (lf 11745452199)) (lf 44535120437257) (lf 13134568226422339960868)) (node (node (lf 101715094462601) (lf 3375425) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437260579666835849238) (lf 14631223350) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040845519) (lf 128108608659657)) (node (node (lf 87045020344130017658339344) (lf 3342701) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559979) (lf 2064602) (lf 105016045559979) (lf 105016045559979)) (lf 66526426882133) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 1153058409375531192) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 12214255623) (lf 128105521160357) (lf 128105521160357)) (lf 141300197630113) (lf 6376054815)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 100065759117336) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311039013061) (lf 61029808136231)) (node (node (lf 120407060603027) (lf 3342663) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515577) (lf 1917114) (lf 1515577) (lf 1515577)) (lf 132506252353743) (lf 132506789159081)) (node (node (lf 1306066984232058915) (lf 3473785) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 106115557187765) (lf 16108044400) (lf 106115557187765) (lf 106115557187765)) (lf 66526963769369) (lf 1080995317913796782)))) (node (node (node (node (lf 9798992004) (lf 141303419363537) (lf 9798992004) (lf 9798992004)) (node (lf 25841275035683) (lf 1187973) (lf 25841275035683) (lf 25841275035683)) (lf 35738356211759) (lf 136903761928345)) (node (node (lf 401425) (lf 141303419248833) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 1916935) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 1585320401054597152)) (node (node (lf 118208171532435) (lf 3375401) (lf 118208171532435) (lf 118208171532435)) (node (lf 837769598330101906) (lf 117659019165736) (lf 837769598330101906) (lf 837769598330101906)) (lf 7315529805) (lf 8781695141208057757862)) (node (node (lf 1548445) (lf 3473751) (lf 1548445) (lf 1548445)) (node (lf 66524279021593) (lf 126457259802696) (lf 66524279021593) (lf 66524279021593)) (lf 186922681532436) (lf 1071985919098699946))) (node (node (node (lf 1237127) (lf 135255098540210) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 14228168788) (lf 127005875364007) (lf 127005875364007)) (lf 864796144299327646) (lf 15101288653)) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 1523729) (lf 1433647) (lf 1433647)) (lf 98531217785703672605851654) (lf 123709622460577)) (node (node (lf 31338296188937) (lf 3359031) (lf 31338296188937) (lf 31338296188937)) (node (lf 846777897163571348) (lf 123157382692916) (lf 846777897163571348) (lf 846777897163571348)) (lf 6375989319) (lf 62129454227529)) (node (node (lf 12819095703) (lf 3506533) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280857) (lf 125358687682646) (lf 136901614280857) (lf 136901614280857)) (lf 135804250415255) (lf 132507057823949))) (node (node (node (lf 368669) (lf 141303956299961) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 16644087928) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421873) (lf 1008926177527169180)) (node (node (lf 99516071190675) (lf 3244303) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 15435874321) (lf 16040452263) (lf 16040452263)) (lf 99135754527523827993837576) (lf 130307497681093)) (node (node (lf 119307280490633) (lf 3506497) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015777091735) (lf 15704965174) (lf 105015777091735) (lf 105015777091735)) (lf 62127843434569) (lf 132506789404841)) (node (node (lf 106113677910169) (lf 3342703) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911211163) (lf 131956428636256) (lf 105015911211163) (lf 105015911211163)) (lf 53332287348761) (lf 7584210991))) (node (node (node (lf 385055) (lf 16980484285) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 12885426183) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 123710025195679)) (node (node (lf 47830836387863) (lf 3473689) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849705) (lf 116558433779736) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769540) (lf 13208364209916567142438)) (node (node (lf 120409073868947) (lf 3457353) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 109964048269376) (lf 66524279136309) (lf 66524279136309)) (lf 132506252353737) (lf 8855486620552901755048)) (node (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399665325) (lf 16913399920) (lf 103916399665325) (lf 103916399665325)) (lf 136903762043093) (lf 1974385)))) (node (node (node (node (lf 303109) (lf 9445818464107210014928) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 11275378728) (lf 56628003282983) (lf 56628003282983)) (lf 4362592287) (lf 9150562459341049888920)) (node (node (lf 1450129) (lf 1157561459784024256) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 16643981319) (lf 7315365933) (lf 7315365933)) (lf 1026932878649892996) (lf 123710025179345)) (node (node (lf 7895918115861830975622) (lf 3506473) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387141674337476644) (lf 126455112319016) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1679563) (lf 1908841)) (node (node (lf 6375612447) (lf 3342687) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297269) (lf 16913072200) (lf 136901614297269) (lf 136901614297269)) (lf 14295802005) (lf 1639371844329504812))) (node (node (node (lf 40134926082057) (lf 16577781975) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981531652230) (lf 1785989) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1581121) (lf 16980336853)) (node (node (lf 29138736029715) (lf 3211529) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 13422362641) (lf 4228243499) (lf 4228243499)) (lf 127008023060679) (lf 15772459235)) (node (node (lf 84628054252196339615170568) (lf 3506487) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (lf 14027448519) (lf 57731139051561)) (node (node (lf 1318945) (lf 3424615) (lf 1318945) (lf 1318945)) (node (lf 136901614182553) (lf 136353804124246) (lf 136901614182553) (lf 136901614182553)) (lf 8191327264458147414166) (lf 139104127590605))) (node (node (node (lf 1417361) (lf 141303956185273) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 1105937) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 1135030265628426396)) (node (node (lf 99516339658901) (lf 3522835) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 16107044881) (lf 35737416622121) (lf 35737416622121)) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 7969714099905612644488) (lf 3178821) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 100617327796375) (lf 12886425664) (lf 100617327796375) (lf 100617327796375)) (lf 62128917192781) (lf 136905372803301)) (node (node (lf 123708011454621) (lf 3457393) (lf 123708011454621) (lf 123708011454621)) (node (lf 855787295844155546) (lf 15705342052) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332287332425) (lf 132507192090855))) (node (node (node (lf 1433745) (lf 778303) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 14227767303) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1450199766641705027) (lf 122610245099679)) (node (node (lf 47832446984211) (lf 3211553) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607917) (lf 125354526933016) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443769480) (lf 135805726957799)) (node (node (lf 2214830101) (lf 3178833) (lf 2214830101) (lf 2214830101)) (node (lf 31339772715033) (lf 123158187999296) (lf 31339772715033) (lf 31339772715033)) (lf 8855446076609772716176) (lf 131407546245323)) (node (node (lf 55528894341157) (lf 3408255) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 123709622509721) (lf 62129722499121)))) (node (node (node (node (lf 1351813) (lf 9445818464106941382832) (lf 1351813) (lf 1351813)) (node (lf 56628540137507) (lf 12214902838) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405495) (lf 14967070875)) (node (node (lf 1234000593027235859) (lf 3219847) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906218155) (lf 10200743953) (lf 15906218155) (lf 15906218155)) (lf 47833655337027) (lf 123710025113761)) (node (node (lf 1253401) (lf 3211569) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608667668) (lf 16912810024) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 57731273498665)) (node (node (lf 6375858207) (lf 3473761) (lf 6375858207) (lf 6375858207)) (node (lf 101717107875993) (lf 125358553464916) (lf 101717107875993) (lf 101717107875993)) (lf 52232641372183) (lf 132507057873101))) (node (node (node (lf 110512261243017) (lf 2039929) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 15301910628) (lf 26940786663433) (lf 26940786663433)) (lf 35738221944865) (lf 15101239501)) (node (node (lf 29139004497941) (lf 3178765) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 14362001425) (lf 11879702699) (lf 11879702699)) (lf 1035945575462789254) (lf 59930162274341)) (node (node (lf 119307280507029) (lf 3309885) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307581975) (lf 105565330604086) (lf 34638307581975) (lf 34638307581975)) (lf 14966972619) (lf 66527500509225)) (node (node (lf 35736342732825) (lf 3309929) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150418326558640242840) (lf 15436824678) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 9076798001593970114710) (lf 8855504637150434525356))) (node (node (node (lf 1679493) (lf 1153058410315186360) (lf 1679493) (lf 1679493)) (node (lf 101716705222821) (lf 11274616839) (lf 101716705222821) (lf 101716705222821)) (lf 106115557171377) (lf 53332690001951)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 2064401) (lf 62125695672361) (lf 62125695672361)) (lf 114912455614601) (lf 1062975421309026468)) (node (node (lf 7969822190145161560200) (lf 3162439) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9076653869361651925142) (lf 1786042) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 114912858317001) (lf 136904835899561)) (node (node (lf 8265006124671624773776) (lf 3375481) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221977645) (lf 15705358438) (lf 35738221977645) (lf 35738221977645)) (lf 48933972287513) (lf 132507192058031))) (node (node (node (lf 1695879) (lf 141304224751841) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 1785863) (lf 102816082665643) (lf 102816082665643)) (lf 55531042021443) (lf 1008928926440472734)) (node (node (lf 84023517546408279781031942) (lf 3391779) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 136349643374616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509478091) (lf 128108608413863)) (node (node (lf 10537361557) (lf 3391829) (lf 10537361557) (lf 10537361557)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (lf 14698602707) (lf 131407411962059)) (node (node (lf 125905692598437) (lf 3539327) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 136904298930389) (lf 111225344864161882050265136))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x15fc51a4d999066350450a8017002608641a0892f1166243c1248d710e4a2174524887d14a1334e2f285df1472334c5164d978032005c3624d9589221b626c9c7af104135763d98d5c9b1f0d9c41a801900260dfc1c48a19142a3234116885f14821c5c3b48a291953363c2538ca9137536463e486e89b1f1c5c106822d0ed2290451484a70dd936366958a2c9b171f2438c86ea9a5f107c6974d89845a1c32692c8350032005c0098c8d072e083442f87171ae209246928a289b0f20d400c80170026218442e83a1073a1c5c3b1875d142a28945248a3d05c609343628d859abe24426c1c4b70e15360666789989aff20ec4304d7d859a021a6bdc9810d1e35e6455899c9aef1d2c42e4d75872e21826b9cd6b129124ee49d83e29a5b17044198017002635cc51485e51472342c4308717076634b26b9c83310ba35c600b80130e2e1da46964d6f87522182656c017002a32b26b6c9e9108935ae4f88924996f005c00a8cb69a87006400987171a86134c6b4c5591491359e39388469acb19ac2dc4cad995a21826b1c8330bf2351442e4d6192d6357e4f889a89abb1ed40334d5b984e243a6acc13b1aaf27a4478c9a311e135564198c749aa7320c4cc4d518ec621726a7c92f13ea251a6a2c20d190e35126a6c8ab13c5352e1ee84449a93278c6a3c9e51295350e3a587651a8629026a2ca410ed2350e10c8a149a831da466b4d3f836610ca69ec717002e004c10c824d14820b8c3a58a489a7734ec20f8a209a7729445108d3986120fb41ea4d378eca292269ac835073a220442f8a0b00220ff41818c8d065a11cc12a82a105fa1d5c1034d3385f211c2698c3f307a934be184835e9a5b092450a4d2b803200542c64d2990fe349e41a8019002e00540098c8d072e218442f85ff0c121c5c5168a290b1a25fc454891112d60924692c4cf142a348e253822d148134864f38d1f98b61baa68ec49300cd346e2c68a2c9a3320d4181839706bd345e45689149a2b19d4281862a9a2729443188a349a231ee40334d0f8ea634361d9885e9a1720cc2fa8d09911a2172683c5ef10c134161d4885e9a0715e42dd4d01802e005418d8341184e248a67fc30307220d7a648cc91049132f665e891499931c6c6644cfd85f211ca67bccf7062d24b6458892c99f70be413b4cf58b1a33d44bf4cf9863633de4928cf5915227844224cf387fe019a678c84719df2784676c9f1124a0c6a675c30307260d82674c8af1309339e440886099cb1634671c9ad13b2260a670c88114a1337e18d898519bb268c4954cdb92d633664f8897e99af0eb44314cd598a624a2669c5790bd616e43358a3499a3277c667c9f513e533363748ccb9906277a664c019002e1b146328846998f2004662c9e3198727944ea4cc1894a1ba265fc96f197b27644f34a0990fe2942500c9f31166277c4224001941200045008073044e233c485c9dd121532ee4408cb9873a217a65bccad10bd32d65058a03085610a40434cb3802e005418d4cb1896e3252648cc91122932be24884f8995b0ea418d8a1899571d1442e4ca9899e25c64578970994f1e8c4384ca58c062172651c4ab0b4214cc3744ca1931a27944fc4c9f8752222c42f4c9d896e1c4264dc8cf193327744b14c97893a1ba264ac5790bda16ea649c96f192322b44f3884698c7318c4924c898032004c6444c8f87fa11ca646c303106a0e5c1b04c8b91122172644c4cf0a52134a643c837096e1d442fc8711105216ea642c36b04320c6c3768923190727d44d94c81904e20942cc832f031e31fe290806698fb12143624c7b81b60ebc436832f18f30c1c0074c77831e194c28b85250f1931d62bc85ef0b7131ce36e86db0a461ec40334c718dba1b6c291849498db15146364c6f906220ba636c2d1010d2a165428bcc98d70da438c82e3043207d4375824518d326cc4fa890e98cf09fc1eb4c659352318e4f889e098c303e407b8c5898bf0d043758c5d926a316e4ec89b898b3087c1108c17982e002262bc42307a9315623f86c098a722b44d64c5181e20d0a627c4850b8a1622626c219068130fe61f8988989717042da8bf298931dec4174a85950a0a0c5dd8ac914762f4c623c63b0c7a019a622c8a9124a0c62621c6b9105d30fe459897c985b00240fb8c2c986b160c0074a85959228ec61a8a8510560f645e98bbb07ee0fd461bc63b00cd2a1661a8ac9150a28ec5e98bbb187e30dc1ec8c41861a003a61bcbd307ee30da61fc78d187b18f460f4c3b8f121e3c155851900cd30d661a8c3994762a140074c37959228ec5e98bbb07ea14040334c3582de2eea466c8cd1867014c44fc89f118130c644c8008985f0024616c053113227b445f4c2b868230a64ef8c2793ea24ba612c72d0d85308e46589ed12ed30864d986e8983f1eac3d48066983b0c141f383d4983720ac4138c0a983312dc2da4c1780e622744f788cc982b23340394c13873e0572608c581001d303e08585ba981b1c844214c0b845a1c42604c72d1085301e06d8598980b0dd44224c038e422102600cb330e422cda5ffc381167d2ff65fe8bad0bc62e1a5fec5cd0ba22e2a5fdcbf9167e0e045904bf986de0dd45924bf797ea2f6c5f1871917d92fd65fa8bd50e422f625fac71b0e5a2f825f9cbf317ea2e642e68b9c97eb17642e38bac97e72e9c5db85c317a1) (ReplayFast.packedGroup 6 0x21545048a39000228440738a0b1406006400a80110252363c5188a290b96163451680db02b60114696825d1b0d04a65268ce1144a34046c280011422039c00c80151a4a04a45168a2918f616326c2c7170032005c4bf89831a8b22a44568911135a33e43628a49147a1d143af8a411b0a285263dcc7b14a104a6094820d1a8a361a692c0e70af23492680ca4d0002284400c8017002a34046b88a19063624ac457898510c637062e086071a3535c65268ce1144a000450880e70032005443185c10c0e183c30685fd145a28a451c8a310b1a25f4459898913e635c432e8a450b4221ec24e84a70f8e29046dfc6b90e1534065268ce1144a00045088017002a004c1d783a3076e286450e8a150636248c49288b3115227cc488841314a22914680887d10fe083410c8a491472290417186b90e221c3412687c70e7a21ec514865d096e28c26deccd90b2136ee10683609b731c5c00c80130b82181c307860d145a28a451c8d691a5536de4598db5931216826d9c001142234d62fe8862867b1c5c19e8371142a1d7c3a98d41147a290451484a71b2e34d43764db18e2e1d746944daf808a05740ad8185034a077a6b4c97f130622a4456896b135a35a42694dab8432104c6804d8d8b82181c6c64d3d802e004c38b8d3c9b5327c44884d6999f235a26d2c9f5134d368e65085a09b3f27944c64d9b987e16826ccc9f5131134b638b875f1a8228f45148d971abe34b26c7cd410ea204a450a8a41041a08646c3cc8d143934f669e82489af717040008a11075e218c6408a2d0b8635ea6c2c01700261c9469d4c81904e282c00880db19020cbc15383309ae310342098d19143934ee171824c9a6b320c4d34c7b90660ebc2fe886110fe31ec51c85d7145904a638b875d025235c267cc7170eae34a263dc833075e17f44308a03002231ea094cd8514790006008811f0002293467c80f1143a04a41b38387071a286451283031a7628845288a3507e605a40b7832f0c6e0382694cd971479250e039841d11a2272c4a14d27894e1ba2689c6b7105d33e60008a4d01ce28c4094836706f60e3450e8a251076344a094c001149a04a467c4d25940600445108a35060a003c06a816f016533e600c801514a228d442289e1115225fc2c68da8996b005c00a8cf89913165c1994c1185da11a24cbc30507ce0cb246ac997114f01cc45388d4800304a40738c1101e203bc50e88351a4a2864000836706fe32d2000ca1d1a4a28646948835002e0054009831b0002249449588a9115e23ac4c2813b1a5628b42ff8a39038a3222692cd29106a0e5c5288d251b1e32d2692cd19191a0b3410680150026349c51c8d25115a23bc09d81b7038a34d45124d25922a25bc6924d29802e00540098ce1144a34a450c837f0636249445488eb027607146bd4d2999c228945058a0300220c0c1cb8a5110fa29245108a3507e60cbc1968d290712003c50a80d3186f07f461b4d29991a083468c840d002a004c6948a39038a197409d88e911da22cc45589f3129626746bfc87b1acb11243fa868c9ac315643464ca98e2e20d400c80131a821d4c5148ca91481000650e8835000232240e28a39106a35d450c8019002e0054009886110ba0e8438b8a151ac2093448888a912fe29443208d1a9ac31c5c00b8015087e0b8c18f8a4912521d5c4568a3d135a365a000ca1d106a0004644ca25073a344a000c013002a04ec47788ad12de245450e88350032005c430885d1b0e0e8438b8a29142a32242678249049a0b5c2538000995b20ac3c44c118252039c5188833195a0d9c6d18a1d1822358465acd13144930466568da3143a280c0088ce1144a0dfc50c8d191822288451a8a45196a003c33a85031ac705bc3154cad906632b451c85f5146a32de2bf8d64995b358c4198019002e00540098cad0bde17e45168a290b1a25fc4c288a9115e23ac495813b0636071450c8a25075232dc50e8d139a5e2882656cd63106600540098d7f027607145128cad125224ac45688af1a2626146c64d7f8032005447588ef115222b44bf8d131a35358e6708a251ac635ee5048a389ac720cc00c80150026071409d88eb11da22a4455897f133a16345168c750cb21a226b0cd630bf228a42fa8a3906ce20cc00c80130712285442f87170eca1d7c5248a3d0ab2365c6b084d29ac70d9c41988609a8735ec2c84d3792fe27c44cd4cb7906632dc696c96b1222006400b80130e2e350c12484d3142a156469b4d139066217438b85790b76127400c8013122a25bc2678a291b0e35c46b18a1c99a7156432c868c825317040948cd301e217542e785d31b4a2872669ccd3149a179c6898a3899a728c409485c101ce20cc6698a2519c235fc6568a1d124a367c45489111a59334e0738a311066366c5208cd3145204a42e0811f002e004c21b8dab10ba361c6cc87170ed21d7450e8a15147a0cfc1248d859b0a365a6ccc83310c221746c38769143a36641dc4dad82de0f6a6d5ca51146a21fc51c85db1b5318dc5164da78f5e019a48cc8b1123135fe1ce8d7e922727944894d479a8e244a6d2ca4d147228a45048d869b4720cc00c8017002a0d9c1bb836d06e6285450c8a2519c235bc42f85ef0bf21c5c3af8a2d145228f46d0cce518f9367e4198cd3145235142e0885c9b3b198443d4d9b99a628a42e084b70b76)) (q (ReplayFast.packedGroup 6 0x22cc45488ab136627cc4bf899d0b121a1c2a88e9f15a21f24390887b0dd61ba415c841b08ea12b464dcc9b00e53a7e52c8a0f106e1ae4620882e9d3b02640498841108a1c5c1bd84f70bf62a8274dc5d90e723a1474ccd7910813a5e04c80931d2b12dc3a885f909ed3a4e2fc88629d2317646014e8f875e0ea45508ab50bb63a360e286889d17030c18d4e898e2e1da45528e8784321baa742c5d71d0715643434e819caa19ac562493393ca24ca73fc9f91cfb27944db4e7b83ea0c5c66a8c7c9cf30c6c2c386c49cef1e743f64e7582160e6c0ae4de18bc2030c6f088469ce7025c04a836706ea323c55a4e7182160572737c5e1071a2112736ce5500b2015432b866b0ca939ae24e8db69cd3015c50782049ccb0c245584e439322268c49b48af95a22af456085c3159a399c55c860f1cca2a8442d87690ec607145528ad907120b8c344899b134222a4457897f129e162c22583dd1c85399e25384850b4230fc2c44e658132024c03c8a5900b2283c260849b09e5398e52c8a0f001d39860ae8aa09cbf1c6c5664e5d883e2ac272dcde1108939661c681c5108a395e3448d799af2278a72ac07900ea19fc3408e538c622b826cdcd9b0b15394601b81f51a75393e0fa86c49c9b0b8c1254e4b893a13c26bac8351ae939262d18e479b32277a722c73f108d390e05a80c3065e2aa2720c0f10b4538e671c83189baf375c3c34e3f85c61ff271ec4850b1138ee1ee83169c7336644914e37893a13ca71ac3a106c133863998ce118f938ce1d6885e9c6319743434e2f833a1a32716cce10d8537be04b809306ce0dec6f74e2b98ca1b0a714c1c51ac12546283862a916322c44a84e2788260d02712c39706060cb2711c5590ff538862ac88029c3f1c6c4204e1d881a11bc1f68ab09c371c5c4204e19872211ca70bc3671089385639a88409c2708643764c2998520d0a708c4870d81383e3a5887d10bd383649789f511d1382e20983429987330c4764e098bf217bc55c8485157902fe0df80bf026922764f7889c9c0f070c466c8cd00e5381632e85a2984327d46104e03837a10442244e01875a09e26ffc0c30b1937f64d988b31bf7277c4204df9841a1baa6fbcc61155937d632e85a09be71d5438548bf917e014a6f8c1f518f937be13b822d155937b62e0860f154237ae061858a9bd31ccc24286c09bcf33843604de5870e2112618cce50d81226e44d8c309bc7129c2d04de193d233a42c54ddf9156278c4224ddd89e62ae26edc4850d82376667185889a2b15fc68a4dd7905e18846e14dd599aa1b0a6e9c515093537464428dcf0c9233ca6e7c8710c9635726c9c56d1b25373605581149b970e646e4c22d04ed33ce2008cf29b8f147c28d86d89b8b191468888710c8e33ca6e1c5170a09370629280670c8e1f0a6dcc521092936ce290849a9ae335c46d98b0b0e622e326d9c73d0e5e2c526d8c7df103d35c66b88bd89b5f36146d5c7b9188d36a638b801f004228ac39587371b1f290c51f8d8d8d6a1b726c3cd850f6a311a6c2c87107fe311a6bdc383006e04ea6b8cb930e6e2c6a6b4c3b103b205726a2c60b0d6534f61fe832e9a5b12d43854d259b522492681c5f11a0524563e3887a915b245445689e7108533f60ec8cfc9a4721046de89e09a3706246ae4cf985f211aa677c3811089338663288409953171c6954c818cba1a32501ca030022003a63dcd4d108130f64ec896e986f33bc4214a398d420572504c33d109126b6106834093530ad4224433d99b22782123c2a700cd04a60008a1114160044526812906ce091c19e8827106a28745108a51146a291468d8a1906d228941f68c3d10e10cf642f8db910c1091e0948367149a00045088a0b002233845128247104e20d450e836906e2286450a8a2114a228d41f9832f065a035c61b4247949a282451c8ce1144a04a40738019002e004c1238a1906fa285419e871710aa1d7c3b48765147a28a452486c50ab226a4454896b09a613342e585d7093a28c46818a2c867b039c526812906ce3384512824714320da450e837d142a282451c8001142236cc51888630b82183c6c68a2912fa19744598a2113120c242d08d2306c1091e5268a0914723384512812906ce000450880e71416280c0088d7110aa091c51489ad14620cf42e58a1d1a3232346548dae935b039c526812919c228941b38d7110aa091c5148717141228e40008a11003200540098d25145a31ec6b4858c848f1c5c00b80131a821d8c6d88a15149226a41b882e3115228744888c8d041a091a094ca4d0002284400b8015025232044138835106620c450e8a31148228845288a451a36286418d8923125224ac45988ad115e26cc4d689851b1a34b4433871719f236c45248a290f92349a696c3b5076e28946d58a149a37282c00883af07e621c4197818d183d320600b8015190236e46808a1906362494454886112220e8c1da83b7143a289469e8a149a030ebc4304c818032005c00a825d14320c6c49588af10ba26146e0425d875e217a094ca4d0002284400c8017002a33845128a09147204a441a88331062212c426884f143a28c452084130cba294443e8a490f9221ec4f988b3124625f418d8a19190235ec68d4129949a33845128019002e005468087170252286418d89251a8a24a2094ca4d19c228946808d8510ae) (ReplayFast.packedGroup 6 0x27d44bf89b913f224bc56a8f0510f6198c33086e90dd616242c58475016a316404e80b906862a841b381549e0b2b14206841315622ad470e83ed10d23c124b7cad51e3e2b145708f1712de20ac2bf88a900ee01d45078a59001e10d4219816f07da18ac3c283d89e3f2b144b7857f11523c764158a0f14b22ac456a800f02de18ac3c283da9e371ae456a4f1990562b145078a59081a104c5588ab507da3c361ea8f0382de003a0a5c40d155a025c04a841315622ad41f6846902963c0a4b7cac50afe25bc41788a9158a15fc2df80e71e2e2ab4570863115922af47508097012a01d452c8dcd0bf6052c55c87391d46277c4fa892f15620c14554836f068610342098ab507da11a2734cc41156125be5628ae10c622b2455e8ea10b8215fc4548a0f14b201e402c849d1e3212dc24a8ab90e72156475189e7105e2764620896f099212145668f0d015e18ac28387a30db21b7c3a48e68815f01d402a80af02e13c665628ae10c622b2455e8ad11d22279c4ec89b915a21c8478d4f17958a2b843188ac9157a3c6456887211d22279c4ec89b91e3622a478b8ac49e3712746c847f58fea112278cc83b158a15fc454807900b2399478c882f0c561ae42834f199cc605bc5584f17941e296478ac83b0afe3c2c2df4f13860620ba750cea115c13c463c887c70f113c3e24285909e1b283c52c8c79105d3c261d884689e0b1e1c31283d49d433a84562857f115218c431b8ac9157a3a8c4f389d913723c142db85b9093a20dc7844f05941e29647828f0b8222003a784cd9115a13c1e74d815e9e0b2ab45628631159218dc55e8ea11d46277c4fa892f141e2964782837b154204140074f05955a039c1a18aad081a104c5588ab507da3bfc781c07514b204546e68f0181520f5277fc1051cc53a8639c8ea115713b0641b8ec09dfb129c77dc5a10dd23be662d898e9def02640498a5900f23bd626084f69de70c3c4174e778132025c03b8079136639dc4104d77906235da778c099012e1f1c40e879d15a9387604b80951c393a0e2e58e829ddf17a44244eed8eba32ba750c09901261c5c3908ea109ed32be04c8093195d3bae4008ee993b2275a773c7231a4d3b962ac84c89dc7057c5504ee18e72177476fc841067b0cf42c44edd9d6a168276dc307105d3b663d68099012e21f43ab88209daf15e42da4cdd8d6a08043a486dc930b261466e83189dab03c41b98e410826390c1a14ed3812e02541d48c8e9da3309c4be4ecf87ba21c2766c7490db139ce7398aa8919f233c0394ecb999a2102764c0e702a936066c086889d8f07143448d79109137be1c78def15493b164f48ec38d1e26864d189a09d8315e460c4ebf82de254275ec4f115713aee07383429d7307147208eb50d113ade5528dcb15a13ad66cc89989d671d9c5524d079066341a758c30507a93abe06d815e915322a45704ead90c60e7444a4eab87460572454c8a900f201d431b86410cf93a9e2f187391d133a64740c5590bc61a1a736c79110e1369605a8da49cb303541994d038216340a72ac5e71cb1369623c8598916707d436148ab9b4a24ba454ce6d1caa2af432c805900aa3a04564864f0afe187430f88ab15b22b5474487170f3a026404b88a9103a1f1c7538ab51d5227cc45989a713be3a8c56e87630eca1d5c4388ab9154a2b341fe84851c9e2aa2754c097012a387443d4ea7812e02643ce881d0f8e3a2475388b313e621ec206841315622ab4184883b105e1e041ed4ea78e2e26644d389df1d462b7441987630eca1d5c55c8aa5159a175c24286890d8a07140fa8aa115523a962fe8d009d4717644204dfb916617646fd48a99d121c5c3ce8a59141e202443e88850f0e2b7455a882b001e17644208e5913c22a84454810512fe02cc74dc0b50b153a263ce8099012e024c4d987c70fae2084568886d10fa221456e8ab50bb226dc4f988b313be21044228e1f0e520d9c1c08acd154a2aa41008278936f21ec206841315622ab418483d49367026404b881f10d2206a455c05900aa3a04327861f0c3a39542bf8ac91cda3a24556883b11563a8c56a48ab9caa39b47408ac900b20154327857f0c3a187c7448aad0cb22af441d8e9b157222ac56e85d9159a1cb442089df116626cc4f98ad5107626dc35c8e65105d26de41d86590132024c02c8a0f15a21f24375887b0dd2083424d840d093a2ac427883090b5a0d92455c83b0cb20264049807714b2016450785f91d2e2b443e48ad51d462b3438c849b09e212742d986e9136e22ac4fc887b081a2ac4184835f06ca0e841194e9b8bae3a144cd88a912fe3a6c56a4ea380ee015c3d186b70f1a20bc18482869d37162455884850612344c5664e898fde2af432c807900ee2b5474d8add1d122ae42eb8e85133622a44bf858908f2121456687a30d6e1b643c387450fd53a264198ab115aa2af404a809314b2283c2fc8e9715a21f2474485db15423a8c2d9815d18820ed41d783b7105e2ad45548aa50d6e31ac5664ea38132024c02c8a0f09e213dc3ae849a9d3f1e443604e899d2e2b442fc88330132024c74f84f109ee11e47448e9d9d3a162274fca59141e12742d98c41105e003c35b80b3159a02d438c858b0dd23a76641897c9d37176474d8ab91d3e3a4474e8ea1896e2b4274fce9b0bb22ac456a859b14aa02244ef89e113c6))) (q (q (ReplayFast.packedGroup 6 0x127456286370242166c3188add15922fcc4db86110c2a2b3438d8abd0132024c4d98ab51c3e3b7c4f08479090e27c4279897f0b1602d456e8acd1c3e278c4f2899d13ce27644dc89e113e223fc25484ab023e1c6c3718a55012a024c0448a0b0cba168c343868901ce02740de81c302aa09ec56c876d0f920e7c6fb86ea84f7130c52a808914161fbc3b3855d154a25dc4bc89ed13de226446588c111b600240398053018e084c0f7827b03cd26ce5628637024202bc2cd863115ba2b245f989b70c221854566871b0dc62af404c80950126197470f8edf0b46278423c80e713e213cc4bf858b016a05541cd83b1155a26cc3b649f38b12338c36249b7959a2af438d865d1c3e3b7c4ef847913ea3af46da41219cee2b646428ad1136e2b3438c8121015e2b145708637157a18c456485c3141e016432e87c91df6126c75e49b7824239dc0578ac515c218dc55e86311592170c6428ad10b3602640498a5900f23b0455c84a71cbe197476e498d98ba0d024c0c719090a1324457ccdb0b1104860578ae1158a18c45648637157a39dc56c85c3141e016432e88af10da220442a8ab5136e27e44f98ddd13ca27d423c8495130226344cc85910c1e168c3448121154126de6428ad11cee2b643e48ac515c218c456480af0cba283c52c89b71e062ac2457cc8515a239dc56c87c9158a2b843188ac9015e197431b8abd115e2ad47698ea91bae2aa2457c0af15c22b1431b8abd0c622b2473b8ad518922aa46eb88af1561375e4fc89f313ca27d44c089991bda397c55c48af815e32145688ae1158a18dc3188ac91cee2b5403c80770fd6197456c87c90b3621ec2098aad106a0c247478dd70d6e22ba747cc85158a2b843188ac9015e197431b8ad50b361e8c4574c49815e32145688ae1158a18dc55e8e770c622b2432e8ad90f923a3c43d840d08262ac455683f306120f5441a887107a6188c6244e8f8b86025404989f913e627944fa8981131a26642c585a30d123a3c05a812101ce05545504e77958a2b8431b8abd1db22b3443e80af0c622b242e18c8515a239dc32e87631cce2ae2776c2e310053af604c8093093a129c75e4ed18e321b02760c75d1de930d65078a591869377604c809313f227cc4f289f5131a26642d08e83093a377263cca0f14b231e2642cad50d722b144188a0f14b22ac46208c849d67180c7764e739ca62b12732c9e51301397e56c865d1d093826184882e935727944d54c85986a20ba057cac5158202bc56e8c850bfa20cc2bf8e09105e29644548e5f0b7e01d46e68a0f1e29382656a88a9158a2b042bf8ae1015e2b744198e5f0b7e3994568882b01ce32142fc8ab90bfa2a842e08637157a283c52c800f0d6e04440508acd155a382438e8f191bb231f40f48e731552030c1b683431da21642739cae1066639a61f98ab09ccb01e402c8e630d72254272fcac1015e2b7464285f914b201e472f8f1b0979397e5628ac10afe02bc56e8833105e283c52c8e68990b2b14560857f115202bc56e88330b72283c52c8f0b190923b64f288ec990b22a45628ac1015e2b74570857f106616d424e85b90c6e2af403b8075141e296464284331cbe3c744174e5f8156003a642caad00ea296403c805911023b4c430885d15520ed41d98717154204546e68aa50186254441786b70d722b3456881f51909393e4458d769c3b222c6b74d4f888a353c1a14ccd8f0a18aa647c2e3089130a638f8e4e92db27944b640af815e2b824b7c5ed1d8124be564862d1579052e2068eba815f2b044b78ad900ee01d40578827106e20ec55689b30866052c4368ac5141e29647868ab0829726cc55a8413158a18c45648637157a17640a5884513c627944fc89e713b226e44f089f112fe2b4452a8089141624ba4d9cac50c622b2431b8abd0bb2052c42289e313ca27e44f389d9137227844f8897f15a229540448a0b110a3874497ce771de224bc38b887b0cc6198437486eb0b16162423a809d18b1052e04b8095185102be5628631159218dc55e85d9158225bc56c857f1152025c04a8e5f155a02bc2da85bf01ce052c4d98c2986ce0dd41b78ab51552221464749b398522112497cac50c622b2431b8abd1cee1c5c75189df13ea24bc1a1836f1ce524e64a98938815f25bc56c80af15a212745628631159218dc55e85d900ee01e44d987c70fda1e746668e77110a2ad41ba884513c2279c4f889d912fe26e437485890e3611e456686b70db13336568849d199926ce5628631159218dc55e89b30e2e3a8c4f389d913721c5c568849d14b201e437684bd04323aca057cac50afe22a403b8057141e296403c80591e3e20bc62080af0c56141c3ce87d7050e1e2272fcac5158225bc56c857f11523c5c2df85b91cbe39944178f1f8de61c044d94e5f893a2b143188ac90c6e2af44b78ad915a2397c7788e77199b1c5c6668ea29cbf296403c8e5f0bf612f272fc96f15b2221455a8ad1093a2b143188637157a20fc2bf807700f22a8430c8e6f09c2279c73289b313b220bc3e387ed13721adc72f86e89e2f2b045078a591e153c164d987d715a92546054895092df2b144b78ea18c6e2b824b7cea10b821fbc5628a55012a024c0448077141601e455e8ae10c622b2478b8aad12de208c41388370b5e2b443f587211d221f244f089e713c6277c4f889d913ca) (ReplayFast.packedGroup 6 0x23220f3c95303cd027e4a9809e91a7254c4794477934611da468c9a3132111de4aa847683cf24040f348c991fa079a04fc8d7013d01ce4698072918b234403940539192014a461c8c300a5229646280528013229400448a391460022450c8a1001139ee39b8e7a9bb71c746ed4c61804e318262cc02918b1346e04a8d1a92a3160c4a84de1870e378275fc5831d7d361e4428d869edb1adc7b640bf86fe02fa7a1c3b71e8539de0198e769a1b1d7c6864f35876e3cd27c9c8391f253aa641c8ea8990b0e6c6424d31860a34c27d0c71f116532d61b78cb499df173467740fd804e03f2173c08f05cd071e04681c6839302340e440c9802a0322065c01501950b9604782e483f3005c0fc41fb802e07ea07fc02701fd03ee01380fa844b00a411242238052088a113c029044d12b601584ac896300ac25844af805612ba245c0190915122600c84888ab702442ad403b802600ea01cc01300711576048855c807b004c01e40c7802a031a749c75d1d2510b6419842c9f3f22047a24f9d8752265a7cac0971f293c0e1d28f029da722047694a59813229626dcc0211b7136ce0108db29b9b00bc6e64cb1906e32c2260c033098112ee01984ba897f00cc25f44bd806612f224cc0210931011601680448aef02642bb4571813215c22bac0990ae915ce04c857281bf007406f40e1803a0382071c01d01c50bf604b82fc85f7025c17d4301812e0c020edc09503b5078604a81e0808300b402041e3812a078a021c02d0085077604a81dc98db00cc6364115805e045208bc02f022d046e017811a823300bc08c4231806208c208ec02f02391256010849481cb007407242ff812e0bfa0efc09503bd08d60188234846f00c411b4233806208ca24dc0210935125e01084968417007c1054207803e081a104c01f0411081600f82049e33025478c4f3d803a3cf27cdc5150a0d374e0108dd29f331d7c4314f978baa39027cac29905fd3e4e1848ea89f2307141bf84449f1f063c32b8f8d80ca102a7c5c03f02b93e2625c87149f0f1e744384f858a8e14e440f4f83903214ec4104c4197462ea41f68c409f03140c35c87e10f0d3dfe35c87149efb00fc27b4f7b8a06152248ec66312393de61b68c509eef00fc0af4f75841a360e24e87109a1f20dc6c149e59062343a493c9e5124d3dce41b882e9ee307fc36d4f6f891e1b827b6c7a50f0e145436c4f6b835a0f5268dcd1b10e13da63cf87a100cd3d9e60f88709ecb0a0c1e94f638ab21a3a465c8cb00e53d8614f82889ebf148436f4f5d8cb23d6e2a5868c9eb31b9c1a04f57857a0aec1a04f558cba3a9a463c053132a231a7a9cd4d10853d46357882093b3206428f881e93af275c4ec899e9e9f069c2384f4d81e20db41a28e430b4d247e0eb846e913b2274004489f85ca014c44f891e995b32b41e9495993ba25627a5c2b305620d027a4c28507a53d1e23c86c09e8b0fb44384f438ed23d0630788669e7f1da442f4f3d814605fc0714f3b807e055279cc1b708d13cde3e3849d0e153cd601f860f02b93cce0788aee9e630dec1a24ca199423902797c60f10c53cb614d83d29e5739244204f29843e1baa611c55d184601ca793c29b04153c9641285b690cb20cc4324f23860a0f4a790c76910c53a4e4198e929e3f20cc4314f038402265a780c30d1e0129e653c8f029e3b15fc4174f0b893a3c2a78cc1a102fa077278bcdf906b53c5625385d11bfb37f43764d579aae04e2786c4a70ba23b2a785c54b09e13c163af885e90cb1da44324f03945e003a77ac88f0ade207a4c4c9df13ea26247024edd891e1b620c0c3db07a6060461d4ec187ce11a26d3c79110051ef63d88da68f771eec03287bc98832ea45cd8a79157a28bc623828318823c0c1ec491d85ca01cc465891c92bf27b44af4ea9845a0d7263ac7311c7d10be03180610f7d10b60d781b318e90d8e217808108590d6e1b1882706b5362641c8d889d1f03c42e985a4931b26343774e77885631b272fcc63062d37ee325864900cd37de322864700cd0996133826509f137d632d868d1bdb14a42d0446188c2114c1ae4ddd836610c26ebc5c30b1136d638d88431afb332c3764cdb86620cb40c580e0990b109c083835e98e331c4624c0210db9296628f857093e31d9471949e3806235f24dcc01d004216624dbc8330bf235424d9c7570dc1258e0fa8963116525fe0d785be919727b4465496399aa0c5a492cbc50c062e22460cae104f7048456e8acd04f62b4446087170e5a3c1456c48c182422b745628631159202bc31b8abd0b362fcc04c80931d463b7c46089df08f2121430a89f5157213c44c4849d1be923060578ac50c6e2af42cd81210c622fcc5648add1d463b7c4f089e313be11e4243848508fe27c44f289f512fe24944ce89890b16197405a8ab9023e2b4452a8099012a024c0448a0b0b42168c3438689093a039c04e8529032605dc2798155095e1d541b3896112c62a944f789dd1182236c47c8053018e071c47fc1f111330f7c18b427b815e2b1431b8abd0b3604843188bf315922b745668a550112282c38d89b70c2a047c13d8e1f1dbe27844f389df08fe27c44ec89f512fe26e44c4858b0dd2328c37685a50b420aec630809d0cbe01cc07d88d11396239a13dcac50c6e04843188add15922b3438d8abd04f637ec4c4427b815e)) (q (ReplayFast.packedGroup 6 0x232c8588c14a18720c438a50c1890e233285fcb370f922cca6d5cdab10e142f60e28ae4a17717644658c151cb61624243847f117e02ec44e50b9890a133a85bc74d1a1d42d62428edea16717644658c151cb6030405c90b1917e11ec44e50af896e16fa856c6b717993fc641a8ff0a15724ac67485db1c7942a635b86daa14f031405e88bf1186226c45c8213214b00ec12450a38c7a307c6c2507b8c1e41ea850c9850b15400e41985fd2005427e41c810b2135427641d857f213216fc33a9068a13717ec25b85baa13312e483450978116023c1265095856a0aec12250918bb221144f08cd92121424e46588bf090e1642848c8cb119e22fc23d88a1211f02f472d447b88f616227f7c3431eae3fbc07e508d907640fa845c4790dbd42262ec8844a00f287c5098a2b0c1e401a843c5c30b1542162fc8ffca1071f245bd5081947e41fe3d18a46a0fb0ed41ce8ae6a0ef21c483b83ff1256311c674800b1466287c419839d10c217042fe85f91426268c0618f0ea0f71d7442e50798bfa284a83bc87107ba0ffc0908319188e030c83aca33142641661da883320b141ce3078ffca0e317e427c506f81863e446b98318a0db06f4222506b818a0c62834c00d0061419e35b87a70dbd419601b84d2a0c71e4c2ab87faa0c31e8c56a505f83ea1b1a82ecbef0f922f9282dc7d70e1541662fe8860a0af1d143ab8bcb0f922f3a82ac13720a7234c4de48ef987a23ba828ccd50635413e0618cdf209b176c6f5504b8f2238824e3c79700a6271a824c4750961303e41d8c0ea08f17bc419885ca08b2b3c54588cca08707d46d2cd5f1ad61b146d2831aa08315e42f8903f821616e281ec2170426305a81dc73f108540e62a98686a06f1b7436c82a9040940d63d68816a067371c2b8503185c6110a817c10b06bd089e126824b03ca089a816c2e314e1370e6e18dfaa0572f9c2ac8b909b871ee435b8871053a1e243c685411b8540a61c28844a04f34dc2c44db79b6e277a812c47903d23632811c6b70f4621c436c85212043063c327501fa03e2e742e28b8aa03f170c2e58b84a03b1d5c36d501b876a219a65cc835197140662a284baa02f1ad43a288310e1540563d686d8a0271ad436c5011906a2182807c2d910014036415835ea0171d2c42f5009906a400a7fec8311ff9401e41a8861073a0e8c5755005906a181c801c3a310c14006073835e9feb181c7fa4fff8ab213427fec75110b93fee048808d0d193fe63258649183e33cc4384ff7958a00344a94009891600244ae4ff5876a21827f9c47f095d3fc61d1885e9fdf23944674fed838e3fae45288fa9fd300244b34fe7890e16227f2cfe507160e045814fe596120e145924fe39fc60de41c28b209fc72c0c1b78b049fc32eec7efc65d17553f76140878a9fb714e42a184f69fb3155c2a888cc9faf03741fd832e9fab3f54582838f15cd3f561bd837915c53f4e0d381dc9fa33da43c34ec78e6a3b1a7e7c033005e16ea7e6c1b102353f2e2a184c09f93020433e4c49803e31227e3c6790a8e19f404081b10fd61be42dd4fc58a8e1fac7e1c0810cfd19ee00f801d066119e633d80830cf13f0603f807b0cfd204640488110f0d390e2d18e4306893efe7df8fc10bc617a457a4fc19716179c5764fbf97a22bfc2f28b949f4f3eb47d34fbd8e621cec5ed4fbb840e0cd2022c09300893ee67dc8b0506e62b8a7dcc38906e22b9a7dbcaf301e22d1a7d6cfad175a175457a4fb5831a16627d9c3070afa20ba54ec8a90c6a2a727d8c11106bd3ebe14c87889f5b17342f38af09f5730e42e689f495330c1c54c4fa98e1a1c5427087749f4f2f445db85cf15fd3e965978b2b0b9a2ce27d1c30f005e00c41ad4f95803e007419a4f27806600c438a4e678f12371653686de9b231cec4214d3995ca0e8c5904a9d8c3a18e453a80669533035454ac331065e0a9c1034a918c062a363a88862951307d418b4a818c0629f63ae886294eb1e1c14f878e94e307141c4844a94db0a6c1024a6983e61b0a4b1c71f12c529964438dc494c317147334a538e323642007ca4b001d27d651989f493df289c4f749ed943e27b24eeca5313b9272e52789ca9387291c4e149a39456268a4caca1b13292646509899092eb290c4ba4965947e25924adca1712b52556511895492a728dc4a94a5d883e34e2043ca0f010d25165068944805b006c0164023940a008a52bc01f1e4d281e15f8f94808b006c022404180360102021c01b008500ee045803a8073022c01c403d811600f201dc025007500e60128038807b009401e4087940e021a006c00d010d003e54a800e93eb29f400749ef94e2003a4f6ca69001d277654e800e93972a6400749c39522003a4d1ca75001d2656532800e932329740074975951a003a4b2ca89001d256e530800e92ab29b400749539502003a4a2ca57001d01f603e800e80f701ec00740338066003a018c031001d00b6016800e8047008c007407f80fe003a017c02f001d014e4a28052801325140044073932a01ca45ec995117923164e588c4914b272c45248a39396228a48dc9cb12c9241e4e5895a9177272c45d48a193ba2282482c9dd120923964ee88e491bb277446e48b993ba22e2481c9ef138524064f7897491fb27bc48d48f393de240a46dc9ef11b523864f6890691af27b447048c993ea) (ReplayFast.packedGroup 6 0x2c51d89dd0cba0f2c73688610b3222044368a2f144e3e544ca91f5142647ee0af815b23db068c0ef4e6d879628cc51d800b13ba197441591f9145e47ec0078e6d148647f45158e85133a39948ff91ed23de28fa8ffc82b1892313c51f51fd8cba209c0058a8d0ea2264442f888110da289c7ca91f5132939b651d800b001e28bc2e0865d1d6a268c30789911cda288a75acde31d6a3a128fdca2f0cba209c415887d10be47b43b18a3f23de28aa8fcc00b204e27728fbc79d0f0d0f2e519800b13ba0f2c813c63712a50f2e51d865d10560084005801f145e170c1e5887d10d2216442b800f0dbe28fc88c8a2b090a409c74151198042006c02f84f5223213e28fac5c323e707146f58c6b9a6e1a221e5ca3b145e170c02f805b0c9e0d9c32e882b001631ac4c883cb10b6312451f8e6d23e62654187904f074207d44ad51f386060ea450f8ed5144d47c64f68303143539b60058305061226548ef8a1e879728ec51785c30cba209c416882b00b6008400d805f0016217438b91ed147e47bc4d187630ea2003c4ba87c91df61274278854b0aea14d434380830a72267c774862b0ff605c41e58e6ca3df170c0058a61090a290c2c4874b19b2003c4cd8e82a3db017c00f91d18d7a42048954c6b945e170c413882b00ba017c005801f07460ed48e883b7143e289c4ca895b138647b442e8c6b147e1e8c8954c6b8e2e002c0fa89f3090a268c3b18751001e25d43e48c6aa3db002c1db895b1056216c3078c49145636a451f91eb890a07d44f951e994c228fa8f3c00b0eca1d8c4ad8e7b1455479686481f703de03148f1c48708fe30ba8f0c6df147d477e2e18e41187e41328eec3051445476e1848a22a3b3286c1828954a3af002c1fe83ed061d475641685ef1371474e0d381dea3a30ebc8e8840507e618ec0908a2300cd47467ca8121188d473e3d387a500cd47361d791cb81b60cba8e4c06300c21f0a8e3c5a51df21bb2747c21901e2129c39580371d1e263c4c98d1711a624e41258139087a0d1a8e2c76309f1470e29b84c0a38312a42558c16a37f100c202806698ff21c4201840518fd091e43886db031e091a8dec5c91bfd46ee2b784f6a37317246f54c45988a24c28dbc82707aa0f6c14e840aa36b0f5414e83daa3671fec6628842a3633ac41ec82c91ec146be10086daa35b0b8c39d8800a35731d48d4cd5f13a5469e1cb8835191a0d74050842b022d46961cb83951f4d468e10087a70f4a0cb4198818b00cd46865428b60a33f2b240068c38985b07bc616505b8d72416a8cec39706b9466e1d38996a33306a408a519786860ae41a25195845a0e8413a40b7816e0c62808c88b202134762cc818f1a39464e3b0803f09e9464639a8842a31f07640af518d8fae1c328c5c5bb2313150c25e51878e52210a8c2c5450979460e2ff8014a3030c6c66a90d6a2ff024404584d3156d45f605080dea2f70bdc40e51798c8245de3168bc6a2eb17840618de518c7318c18c51738b8e168a8b8c72d162945be2e88840a2db171c2d18e47108945ae0618136a2d302f4450516791a6264a8b2c88d0029458e2cc863f11ab135c24b466991aa19a28b0d151146f18c451b4cab906232aa532c7870a7a12ea454c88d0c1222a43ae885d104631243238a64a2a3191c8a8515f8ce619c4834515d88f202d42c6515b804a00a454381f504913446048808f10011ede3db8d10a2b3425c0fa8acaa2af10045e08a471b5d1006200914f8d6e1e8c00f80210dbd22a6454914ea2ab1904517515383b217dc73a51519ece0ffc6fb514f812a0264359514d8056009c2d2455b8ab6452e029897aa0bf121c3c9905e8803329c2008a64a1eb1ad487a4c198be630628a4c8310e96218a824c5e52091451e1c481c5089145162bf91438bf642328a0c7950ff944fe10986eaa27b1ae43d18747221f443c3c450dd8e8e437289dc4a7099144de45c88c2a24b44942644f5f8d6e3d7c89b51398aae14443fd508b83d2422a89bc6b70dbe1b6c89ac759092944ce24f85a0a263070c344512f813a03f247dc8fb039144b63078a7ca2571b6c36f875d092944a641a8a7ca24f410455f4fd981223f62892cd9912d1448e4188835169944860ad815d030a077a88fc35b223b08346c54a8d8c1e2a32755c10b0bfa3aaa88dc5f918312a464188a90a23314dc2ba511786862d5288ac79b0db1444e36f911194da1e32887ca6d0db544362ab8686a217160c185882e9a0720ec68151098e861ad43d686da9fd71a243438193038e155c7f55107806e133a882c1ad0165440e0e388fb918a23ea880c22f0e2943fe0bf80a301bd43ce8798844a1fb07d45ee5049806e134482484d2a1f700ac0128fff14e543e659f888516a143de41b85b8a1eb1d1c68750f393d226847fd50f1893a1342877c7a30dbd43b64f38c5b0ddd43ae2e085d917e62bfc874c57f2119403e3e7900ea1cf179c42250e58e520864871cc2b10854386289857095532aa40068994a1bf40f437550dd8d6a365286dc5790b314366085883b06bd435e38f86c4a1ab179c6f24cb5996a2872869c09d0b4540463ab8cb88a9b15343464015873a4042000c0150026000409b50d189221b82820c83b2081433e085815aa19b1ae438650cb817a0c7281fc8350afe17f481f50c9817a162a863c6650b45431629885a0a163)))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c005812f139620ac010801f0fae25d4374879d0e364782917c49d184e333c0058827105a104c1a1887b01ce19642cf85bf13e948b6005812f139620b4010801d003617042cc84f9145e1774515522b89e6268a7a2c00b138627744aa879d1e8948a63eb90b6a44f0c6c912c6bf0b2148860e0868ea437002c09788451395475638b8f11989228fa1abc00b13ba002c1ab8d4fa04e29e21abc00b025e272c6a791d523ba2654415805d0036007c1ab89e113ce357c62d921b070a0dbc50b89ed05f244643b3874f061209bc3ad8a2b12ea08341148a3f090a1bac14386c11e22270a90dc00b23ba26546a7835713ce316c4f08d5f23aa20ac02e801b003e486c910875b05f21d9c3a78a3f04de28ac4ba820d090a1bac36089c30f8e1e443c482c7050e0c2411b5221801647744ca8d4f06ae27846b5882b0042007c4ad922107ba0c5c0fa9223947e1b7c3cd8a46a443002c8ee89951a9e04bc4e5835713c2486c4ad922113d223c46b58473036e488c4c880c30bc235ec18d89a303ea1d6451f52239a9e002c8ee8995025e0d5c4f0921b12b648842358473034a10344ef8c270b0a209c415801d003607644aa83090842287c1188087068208641a18a4301ce1d343ee815b0e2a12e430852219ad6002c4158021003e204c36f8a3f03ea0c5c1ee887113b9486e00591dd132a353c1ab89df184e279c68b89e11ad64754415801d0036312451f911912b607d418b831b07ba030c509922105aa091491181d908da057c0aa921b0bee0d5408e5223841a002c4ad8585104e20ac02d805f12aa0c2450f821914861c3440388710cad4886005911912b6209c415846b08e610340e789550612108450f808704620d0410c8a430fba1c3288cc01b003e44628eac00b025e272c415801b003e1c5c6248a3f0e6a47521abc00b025e272c010801b06ae211442185c10bba176438b89a3147648362b784f886af002c09789cb003a006c00f838506de0e1c50b89ed14260be413c826f0e2e0d5c42085c102b5353e0058d4f07ba48344ee521f896e290a90ec73503ea38ae71588429a9f002c8ee89951a9e289a90dc01d003607440d781549a9f002c09789cb070245d45098d4f2433476c4f65217a40227d26a7c00b025e272c00e801b0826353c2e0884513be27ac61388b10686111490ac0e7242706dc0aa4d4f803a006c0af815b036e039c6a752118016409a8eaca1722330be413c4985a2e628ca097c12f23fd0f2e2fa888d1add0c8638887df046104be1e5800b13ba04bc43e888110fe0c8450985fd2302215c88c89851455460602d801d0036057c0ad90778212077a4c2c3cb23aa28bc00589dd025e21fc51d887d001e15642618321142617f483b8881144e166c413882b141a28146248863147e0d9c1db83a312b6287c1718413130a02f46f889a71362357c61388b113a60d0c224880103261f347f7498583ea41444c24321825e0f2c8ea8a2f1056460419085f910aa28ac6248485147d0c8600589dd025e21fc43e8321134644641e591d5145e030c00589dd025e2204513837f20ee21f4007875d0ed21d4451f895b12ea07d4171831b1252255468b8309048a086450f4321a302002c4ee83cb23aa28bc415805f003e121419050ab83ea42ac18d520f80ba006c00f91e784ea09e416082fea3030f2c8ea8a2f00162774097887f1476176c0618881144e071443e800f06fe460483c8a2aa303002c2fc91190eba1da43a88a3f12b625d40fa9180a0ef002c4ee812f10fa003c43f83cb10561c5c6248a3f0e5e268c2fc9118825f0f2c413812f10ba17d451d800b0bfa264442f91d5145e20ac6248a3f0b8217e40618a2b090a33944c28a170766289c0e2907723a3003c83cc5591a8541de413812f10be0f2c8ea8a2f1056312451f885d0b8217e41b3800b0bfa264406189dd145612146728985142e0e8450f83b3144e17d451d841320de0f74438879d1385261651581f51b5231f2097c00b13ba0f2c8ea882b00be007c0978321a3a228fa097c32114561c5c00583cb23aa28bc2cd8827090a261483a80c320ee0d9c1c18861142e17d43b28a3b001e15642ef85911306336461e899b09a604bc3475077864228ac1e591d5145e166c4c290750bbe030c2428717001627744138a0f00b6017c6728c7d03ea285c1d988610bea1b043c888710c9e475c19b90769853002c3a5876512ea30a44ad498587964754517800b13ba289c83c89851496479c1ee920d90e248163ce8a46a0f30f2c413836706fe41e44304985864228ac1e591d5145e121438b800b13ba481490689910186177c67286c10f2221c41ee89850b214836413920b8bfa48261db8860a40b289c1908a2b079647545178717001627744ad81f505c637c44d88d5f125a274c18b83dd10e21e447108e6d14750c8638b800b13ba0f2c41385f90eba1da43a8876310c228fc4ad8975001e0d9c0fa920513623e843c8887107ba0c8418b8a1f23ae24a410c8a271a2e481e1718244a40b0d9c1e591d5145e166c48c892d0636030c50990750746289c50f82e304320912901c0830979480600e801b219d0f2e00583cb13b9479e3ab91e7147d47fe8ee8a1a9c7317240618e391c8147f62e48ed486430c8402e805b06120e7420343cb946e0f2a736c63112a50f2e5198827105a016c010801d0036) (ReplayFast.packedGroup 6 0x28ac2aa854f182a30cc0df80c10276131c2c8523f8d32002c09789cb216e47544ef8c270d420d0c7a28a3b244648cc5178fd313d622c46cc89e119b2283450280110b8e48c491e88bf119614ac6f6523d8a1a1622918d231088a05dc2c5523182f6162a8f8c827105a47c2911c0e7104e20b400580f901da488a7a2cfd3086e002c85b91d513be309c350834301ce0d0434c8349001e209c4168a0500223d142ac89a322c248c47ec80f901da27d450985fb0b7148c6350800b216e47544f588b1038611148ecc3e123b14586106805d0036007c157821504420bfc50b8a430eaa09ca7a2c00b025e272c85b91d513d226848fc8a2f1e8a3f4c4ef8c270d420d0c073834113c235ac66c91ff1e220d24007882b141a2814010801d0036004400f868f0d0e06dc0cb81c50386284c0aa92311e960b8c21f8a170756265418b81e5216214cc32d91b301fa1e448b088e2a463002c85b91d513be309c4f38ee91e220d24007882b141a28140108011003e20044018f570a661e4460a91618dbe30cc3c98a3e9fa71a8400590b723aa27ac4588349001e0b8491e8442941f27a44d089e71dd2200421e868e8d43002c4aa8305132a104c20d841910ee254c005812f139642dc8ea89e9134248e47888349001e283450286310c6e28ec5178f450d0e1a2472d8de10aa203148814699801604bc4e590b723aa27a44d089df1b32333c4f08cd924720d24007882b141a281432c89c3141e1a644f7888714763d1443492410d0e3a043c3878d0aa21f1c2a382cb10f61fac04384190836254c3718677119e18dc5198c99145e16846eb8475095d1a665078659001604bc85b91d513be309c1a48827003a006c21b8413112e0d0c350869912a6039c918815f196e26445198c491da9283e005812f139648e432c8349001e42dc8ea89df199e270c92287a3147e1e444f489a1184e279c77489e119b2357c7888a0d140a00445078a27082648ec1a1834110f61b0c4aa89530f9a07941828631247d283e922923910de002c09789cb0cb20d2400790b723aa277c66789c30f4628fc3c889e91342309c4f08cd91abe3c445078a0d140a00447e98343068221ec3e787cd0d8625544a9916103ca0c1491fc637147626545178f450d1207dc0c990ba9fa721d40058955060a265420692390692003c09789cb216e47544e192450f4628fc3c889e71dd20cdc7888a0f00b61ff416a921d22c211ac91f8a1707623f4a922c00b0cb242dc8ea89df199e270c19b9239105621c48eb9241144e1e1c2098914a483017c920524382aa284a920c53f0c3a141285bc3372472002c09789cb06ce42dc1b789ef1436475c7ca523fa472475c237523d80160f7c8ec523b85b63d5c3fe5239801627728ffc00b23fe4862624c00b025e272c4168021003a17042f08c48a46f3d8c515521b845210941ad51ff801604bc4e5921b06de47fa90dc82d0016486c07b80e913ea284c91b8a790be226e291bd21b01d2284c00580f713ea0274073800b104e48dc2fb8cb712a548de005812f139628ec7a28e5aa437002c09789cb1e22210c005812f1396486c51d9233145e20ac010801d0036007c4f089df1ad6309c1a18345246e17042f085dd1426268c20989ef12aa0764182815f132a0ec405e895b063607d410c8a3f14861d1c36e52378016278466c921b147648cc5178955060a43244ca5233801648b63168952a437002c4168f452436277c6138d99068648b44d1923314f226e42f692359c0a28ca919c00b025e272c7a2908f23fd48b60058349001e1564916522f890a3b82916cf45243627a44d088770d0d3c460058349001e04bc4e5882b0e2e1cb4788522393ea284c8f8c5f70b7147560058349001e04bc4e5882b108630248ea51db9436284c1d38f94869347e4517800b025e272c1a489dd110628ec7a28885144e42dc42289e11ad633644158a0d140a0084008801f10d21b7c51f8955060a26548648e5b0b120314243847f23b6228446191dd83ee22628edc00b1056008400f89dd069221a436f8a3f23f228bc4418a3b1e8a04bc4e58885144e42dc42289e119b2162424289a3138625541848a1f0826277c6138341041a209c108821f142e290c3b3918ca16f002c09789cb07020dd48f84f45801604bc4e5882d004200742e085d91893166453c4357850a1e221a4c82b0042007c911835706ce3d14513922d216e277c6138c4913ce30f44f08d5f0692476c50f84130682477450f922d1e8a289c1ab8367001604bc4e583bb23f209b43b3874f145e28ac4ba85dd090a1b043c8881d0a961324373922e8693002c90c800b104e48b441583571e8a289c85b89df184e0d24386897513d622c41b3801b003e104c1a089c30432285c13982d508860f747c389dca463039c19b812f003a006c0ab91dd0779049e0db80e7003a006c2e0812702ae284a1a4c367041a0d249184c49801604bc4e5882710561c5c6248a3f0e361cd45218a170e1a362410692319c4e287a85bd22d06ae0d9c005812f139620b44158021003a210c90d87170b8231242cc8a3f145e1c6c39985c71486268c85b89f4a45b0d5c1b3800b025e272c416882b00420074918884324361c5c2e0922d1892166451f8a2f0e6617644d1856f147548c67a28a2700161f1c1ab836713ce277c62d89550612287c91789dd148e)) (q (ReplayFast.packedGroup 6 0xed4303860f145e3f4c5155219801647a46a7521180b6008400e805f0b3215ec3294e0d826e38341a251ff894e3d328f8c82310b947a632e91de9e23183478851e191161d8c43351db83ea1cdc63e51d98eca44622d7c00b0b5e475e50d855513b94756118870ca31f08c438a45af943e002c2d789dd0016256c8c78a3f2102008400f86df0d6e291a8c7c1f50e6a0dbc42189e11abe35ac90e831b062e05ec21b8a0d00220a5c1f1893f118e14443625175876238ba8aace470b4942de010801b0ade17cc27c45af943e0dbc00589dd0b5e2644908904b945e1784669c0c31cb526160058952927b0f8c452c8a5127916be50f836f00160ec48aa800f0b5e261442145af80160ec48aa800f216e28ec51183ed143e0dbc41f8125141a017402d801d0036004400f89e713be27a47748c5b184e36644d085af02aa056c0db81cf0b82334c16a845905da119c1ea83d30512021c65381730a4e140c51f872d22ea09d482589750ed61f246c586e90bf628cc32e84a918c2168a825c7550d721f84515904b0f0d45d616a80210036002c12b82370d721f843c387911006152c2ac89a3096a13ca669c00b22aa003c51d8a2307da287c092805d00b6006c02f801f04de09e41068341081a0f541e98173058e0a2404382370a061d543f086ff145615dc6698548a2ab288c1f6801b003e0be488c8cf904de1d3c210823699f3221467c45af93d226844ef8c27076242dc51d8a2307da287c1b7883f024a017402d80210036002c00f80e706860d14206820d07aa0f4c13a826f03520afc17c811d02e60a24043800f0c6e28bc2ec85af036e0514347854b0ab2268c25984f08b5f002c02d83ed024a0f540d481730afe007400d815f0bf616bc689882f0d721daa85bca2307da007400d800b110e0764717846d02aa17dc211811ca0ff171c422449f893e305a7ffc9eb108926e62bc89b89fa71974010800b003e21c47e9885f104620c436e91e912e93f4e32e91ef21013d1600e801b00160ed482c815f02b6073c08e4f11876a38be00e801b231d363e198844d0665348649c834498bf03e42d149858e2e008400f872d0e42363a350c03d026d1a6610c83791a4236422a7c2190a9e317a2aac125003a007c1fe83328a9f04941b3836b098f19ec50d434981ce042c4c2412f870e45d2092c00b243248e451b800b216e47544ef8c270d420d0c4138699098e039c416855513ea16fc09781930b72170424e854f0682333c4f38c3d1e220d240078a3b1b3a3d1408f812520fe1f2452184b71ffe28aa097c699001642dc8ea89df184e1a841a180e7104e20b42aa89f50b7217044f489a1199e0d24007812f142647c42fd8a3b145636742ac8e2f1fa536763e68d9c825f002c91c811f1cda1a64005812f216e47544ef8c270d420d0c0738827105a15544fa85b90b7e48e41a4800f20fe1f2452184b72422186283fc00b025e42dc8ea89df184e1a841a180e70d3220b4413855513ea16fc24e85b913ce316c91c8f1124221ba490f86189fa71a6400590b723aa277c61386a10686039c413882d0aaa27d42dc89e71dd247fc7888349001e28345028a1301fa3fbc8f885fb11ce28ec51588c50ab23d2c40045558a9e48e400584c7025e272c85b91d513be309c350834301ce0d046678349001e166c07c80f118923d142aa8fab0b8e45527a2ca13001627bc5068a05003a006c0db910302aa08541d88a1698931f34332887a8aab002c26389ef025e272c85b91d513be309c350834301e2284c07389e913423c446248a2f1dbe15544d18f45147619743444f45803a006c0ec860b02ad155691c882b0042007c24285549893002c85b91d513d226841a4800f105a26e491986051e89153e005812f139642dc8ea89e119b2153c0bd91f9145e31245198f958b8e162a624c00b216e47544f08cd913d21a644ef8c270d420d0c2a7817902f647e462480e713420d240078827105a16e48f885fb0b823d1691b8a3a9893002c51789911892162a2a7d239066e002c26389ef23ae42dc8ea89df184e1a841a180e706821a644f488f113c235ac413882d0a9e47e45178f450632286c7ca83a5074e256c4c88219148603c44fa85bf189204ec25b803714553d1606280c123b5153e00590b723aa277c61386a10686278466c9239024e05dc2c58d4e898f42dc8ea89df184e1a841a189eb1162278466c8f45147648cc517854f098e3f4c222812724613f4e00591d89c2311240bc84428a9f42dc8ea8f45147648cc51789e11abe48e44158021003e153c2aaca3f20fe1b7a2a7c54f1e2238422a7c00b0692003c4158021003e1e443c991e0898f002c1a4800f1e2242dc8ea89e71dd2277c61384c70a9e1a6435083431e8a28ec9118fd3141a281400888a5117e239c465869914761554005812f139642dc8ea89df184e1a841a19223246628bc66791ff1e2221ec332895501fa0c148b0cde11329155600583490f9a003a2a7c2db1eae2002263c00b216e3d1451d9233145e10dc8ea89df184e1a841a0834313d622c44f38ee913c233647888349001e20ac010801f098e0b6c91d916108921e4451581270dbe38f451f44c78d32002c85b91d513be309c35083431e8a28ec9119233145e3f4c07389e911e2278466c8349001e209c4168a0d140a004491f89f50b7247c42e085f31322) (ReplayFast.packedGroup 6 0x12743e38712846b17040938a33243228ec32e85af144e287c20980ed14260da4005820d068224dc499893911a227e44f5887b19de1f1c52785a11386214c1db885b093a36fc11a4fff8b5e289c50f841301da284c1b4801d0036002c9268081035e06940ab81550b824914106823106820edc49c8fff1395491692681a501da284c00d801d035e055c2e08155010216bc5139219024e28cc50f8413147619741b4805d0016491417d83b704da272c42289df199e309c6cc887b068216843e386e7093a270c521924f8d721c3a922d24d034a03b4509801b003a06bc0ab85c102aa064404185af144e48640938a33143e104c51d865d06d2283450280110016492c51592490c0e0edc42c8a2f12b649143e3887b13f227f449389331b3e268447f906b0682481481c8215119949362d79219024e03b4509805b003a006c00581df023a10cc91f815702aa021416182cd2496492442c9245a49628ac92488532489492609392192491492e2e081271466486451d865d0b5e289c50f841301da284c1b483110036002c00f860f13960eec422827313be1d546678c271b3225d443d83410dce1682922c127243203b4509805f098612ec2b89245142e0edc924d1f90c21491626185af144e287c209812714660da4188800b047236a41dd885b0e26207c4ba800f094e08643e4898ca3030b8c86dc5591001090650f921901da284c2d78a2706d2016c00e801b0686039c12081569e8b0f7c18b854f851a110a04fc0bd013d09060db81df034a07ee0d08d4a824f288c0058241024e05b44a941278b5e289c50f836901da284c90c8241021212c4517800b0a9e17f44e585c1147621144f08d6b20d627ac45889e91342277c61389e7187a33642fd8a2b0322166c188801d00363d1420681a506860d040aa83bb0472423c09383df03f53d162d78a27143e04941ea83dd082616bc0768a13144e287c1b4800b0a9e17f44e585c1108a27ac45889df184e352c1a181b7024d352e2d78a27143e0da4092800b088a0f74922454f8b5e03b4509921904820424005805b003600740ab91d31e8a03b45098241021216bc90c801b003a055c0d081a5036e12c45178a3b144e287c1b48125001620cc4e584130bb221144aa89eb07aa22c46a5443f8be2436a120c0ed1426002c12084b114f109062d78a27143e104c90c805b03be03b45098369024a007400d800b13ba254c4e1857f048220cc2fe882f1a2646040ab86b9147e0edc073897512b60d0c38f81f51262153c6af87c918fa292c4d1887d136d09062d78a27143e104c90c8a3b00b6077c2cd80ed14260da4188801d0036002c4e585d9211e396c42280c513c2279c4ef89e913d6336461e8c27134222c41a18341024e039c1ef815702aa09042fd83bb087e28ac11c86890cc607ea89bc28507b522ee89b8038896317c44dc4241907e166c90c8a3b01da284c50f85af144e0da4188801d0036176442289e113ce277c4f489eb19b230f461389a111620d0c1a0844901ce06f40ab81550bf60eec5158239211e07ee5068a05002203f447188e7186622ec48d85532072120423d8039113a132c10f852f0961049e90c8a3b0b5e289c50f8369088a06f4221859b01da284c188801d0036002c073812702ae05542fe85fb0be20eec4e58a2b145e08e4422908f13c2277c07e8d6b184e238c18b834111e60a340f28241216a07ea923c2c70f1149161ea8954a483242c112523f85a210ca919c28907b148361b4841101f20d0a835c3e120d5090616a820d0036007c38b824104e6285a902c665094616828f4c63102e5382e0738e0aa163008400d8767241941e60d1811ca0971d4c43140ed801616bc5138a1f06d203b44e591f92095353e31b89dc81db002c4ee800b1a9e27d483c85f9145648cc90c8a3b244628bc2ed80c30b5e289c0e28a1f06d247a483780ed01d20f741ef83e1247e21c48589205149542c62ac90b10d1d48fe513800b10fa215442c800f241e256c1718d7b089248de478894ea0f316bc5138a1f06d2486451d800b1a9e27d49118a2f246641e483783e107be21f400785db018620cc0e291e901ce03b407490b10d1219647a2cf450b7142c650f85af144e0da45068a05002226744cc89a51cca249c4998ccf11620c6c1a08d9d0892079416d90b0a0f3002c6a789f5243228ec9118a2f0bb6030c41985af144e071408f831120ea218442e8a3f07721d943b4800f1456121483c52338b5e289c2098a1ea3d3486451d800b1a9e27d49118a2f0bb6030c2d78a27038a287c1b4813523d223a2911c5ef1371353e90c8a3b0016353c50f80f10b9e16bc51381c506d2030c09a88eb19b237aa90cca37247147a66138e0aa10321fc4ee507590c221743af83b89e8b15fc4a94ecf8ec642da6eac5df1e1d30c63c88ece8b5f002c4ee8e6d1446002c4ee85af149e22047cf801f1f3a265450f8021003a28ec6188f45132237542cc8579243228ca6eac36d14761e44092805b00be002c517864f018647a44fa88330afe218442e882f07661c5c364895b147e07d46ea831a986328ec4408f9f0016007c7ce8995024a016c02f85c1244627d483a88330bde17e41b68a2f0c9e28ac061857f105e30c442f83b312b64204855c0c3215530c63c887170d9228fc2428c30a4470fb4440800b003e3e744ca92191426))) (q (q (ReplayFast.packedGroup 6 0x26a451f81251c2a264406181c520a626744d288ed1cfa22c409a80e706be0d84206820d0892362c1718a430c2e285a829ca27001638544c881c523f228bc91589950186277443e800f01da20d41a489a9147e008400d800b0d121a3c32c854b0ab2254c4d1857f0bf213e427885b90ea212740738975026a414c5295215803a006c32e8deb1c0a1a2490a8a12a4d30d244d48a3f01da04944248e1f0e6a290c7548a16828b03b4092805b028a077c0d2835e8693002c1a49211a3f229e28cac00b11022772803c0ed00b6007400d90050c0e057c0ad81a30d5a484444081de9c2b4654076434986ce26a451f80ed024a002c1a48a4f106a48ac4ca8e15136a401c4c8838306fe285c4f7861723b225d40078d8b041a0d7492bc41f12a9401e70a89b513160d2452780ed24ae499480351958bfa4802803c00b06ce48ac4ca80ed00b6007400d8a2706fa285c8ca9006a4af002c1b3922b132a03b441a89a9147e04941af835d01ce042c1068a331c0a28ec7888a2706fa285c30b897524ae362c3b28a4aa00f017400d801f04de09d43b2924e9fa726a451f871d01da04941af835d01ce042c1068a33094e471a70ac00b06ce0d24527922b132a03b402d801d0036007c7e99007144e0df41bf8a171426385413a919586b205540ad81a50c1a077a803d2671fa7002c1b38349149e48ac4ca80ed106a0cdc092835f232a256c1be838313de284c788810b147628cc4aa89dd11020fb47e99006a32b03b41a48a4f106a0d9c0058e15232a483c930c9dd24bb220442f519586ce465292dc7d90f0d495e010801b001638142d28a3b093a129c4d1860909e948ae092867aa32b03b441a800b10be21f44ee4e1b9b16003a70ac9a9147e002c66c8d5f06ce049438b87691456121463e867b132a0c4c2c6461781da006c00f84c78ea646521a4c34906ce26a451f80ed0036007c70f8a43098e285c1168e1b04e9131e4d48e15147d0d261b38125003a007c92e84c71476185c50989df1b32279c62d836701da049400e800b003e48ac1958995070a285c932800b13ba002c09280ed1d5225d467c800f223e042c1a4865d1465447e4d48a3f223e03b2915c00b1ffe277230bc00b071a0e1c8eb89ee898f277c6cc883f0b0a0d9c00592571496131c4ba922b0c2e27ba915c367024a007400f925aa42727ac45889e718b603b409280210036002c00f827904ea0b54177820d0dda1274223835f0216041c5198087094e159c915444781da007400d840d06b2484c22344c786ce03b400d801f098e289c1c58a170e9e08b413a44c786ce131c50b874f2231495e6cc836701da049400587ef24ae290c93092691d52256c1c291d6a4d31fbc930926781da499620f8a22a4c703b441c812506c21c54073849d09721694519526186ce03b4092805d0036007c513838b142e497e1168ea9249e09ba92bc367024a007400f925724bb289c92dc38124b30cc450d5257907e16141b3800b0c2f185c4c8838723ad185e076801b22a638bc3058616a4ab182c71752538a8e1e1a927c2c305fd49361cd924b821634ba924c10b0bee32da922c1db0d6545d61668232a29f07140618134a1df08341b24da985c636a27ffc3ed1445131e0928367070a131a764c7c90ddd185e515801d003628cc30b8611094e076476485a49b531f243fe4d8d8b82002c5198fab0baa45d45094a1f8572287a6a5c1e5062d287e15884429353002c4ee914f148d253e35b90ee8b1f163c4ee485399b238f23fbc68f0a5615722d7ca1b0b1f09b4511449f8fee112a136c125003a007c120c3f3066508d62e48e4083f7283450280110dda1bac2988c151866121c2c4812d0b1d03b60768a1b024a0074005801f066627741f98a22824f22246bb40ed846a03b4509801b003a287c0938a330b5e289c1b4841303f60d0c0738157036e486451d865d001609044ee8953129e18dc4d08a2f0b861a220fdc2351ffe049c5199219147619742d78a27143e104c0768a1300b6007400d800b126e24cc468894b13ba254c31b8a2f0b86168c07381fb02ad08d60938a33243228ec32e85af144e287c20980ed14260da45068a05003a006c00885c1046a09b46778a4f0c0e183c5178a2b093e24c449b893319b235ac46889a1129627e491885a3240a40e47a2887b01ce03e46198155182a06dc4d4449f943e48640768a130b5e289c11a8fff08260da402d801d00360d0c0738155036e077c0d0849f13fe22c46a5449f8b5e486402d8235003a03b4509801b143e049c5198a2706d2104c1a180e702aa077c0d081b701ee0d049068a3b04da33bc527860f145617047ff865d024a28345028011001621ec4aa8f5707aa352c1ee894b124e367c18b92050b42079424f426d9ffe16bc5138a1f082648640768a1306d2016c00e801b13be27ac61388b10686039c0aa81fb836e07ec0ef42358b82049c5199219147619742d78a27143e104c1b48311001608d442989cb077621144ef8ccf184e366443d83410f8e168492489c3093a1b9c9258a4304da493a429c2350b82049c5199219147619742d78a27143e104c0768a1306d20084005801f10a6181c30783b710b628bc515895b1b5249141a082191486363451f848503ea49343e3887b13f249464d586c4a49b1c3435c8a46a48b24dc49988d113f2378c2d0887b1486) (ReplayFast.packedGroup 6 0x3c444468991230628bc24280c319ca002c076888d230628bc4d48a3f090a1c5c18ac6c113ba1e447cf8a22816f02dc527800b24c2017a05bca2b00be0d244d48a3f01da006c005801f0e6621244f38c5b016e285c13a822d2232083470d8974816f02dc51541458a960b5440d40b7801648441a489a9147e1ccc42489e11abe017c4d48a3f001627742aa8df11329017e1a489a9147e049400e800b003e289c61489cb08f6017c007920f0e5a256c42489e71dd2316c05b814514560c5492c432b841a36d20a2ca27001630a44e5847b00be003c907895b069226a451f872d1092279c7748c5b016e0cac24e814514a6487c4fa432b8042006c00584f30a9646b43e387c9138636fc5214145801630a44e58a2708f6017c007920f12b60d244d48a3f0e5a21244f38ee918b602dc4ef8d9901da049424e8a530b4a290c07384b506be111c51140b7935228fc07680210036002c41d8839146625d43e48a53094e46b424e89a30a9613ca02fca2308f60494010801d0036002c00f805f0656265405b814513ea0c544d190b7147636ec2238565096613ca6ddc00b1852272c8fc8a2f144e0d24076812524d20d7c4f488f12239111e076842b0852021a18ac47b001630a44e591f9145e289c1a489a9147e03b400d801f0e66121442489e113d6357c4589053142e09d4116827912ea0b5463e8dbd01860c5450984471fa5051602f80b70016007c092801d0656265423d8c29139626a451f91f9145e0d24076801b20fe27844ef8d5f1b320514515873320a6285c13a822d12ea129c6dd4145a3f228bc0058c2913960d2483f89df1b32017c05b847b01da04940a2849d0b4a36ec0738a4306be0d8411784b50856021a0a2c59b0042007400d84f309ea15bc30a8145147605548a7c0e71c0936ee1a489a9147e03b409285a51b6a039c6dd40b78016007c092801d0656265423d8c29139626a451f91f9145e0d240768021003620ec41c8845146625d44f089e70e36336461e80b7147644ec8a789a309f2182c6f58990a29f26a451f91f9145e0d240058c29139621144f08d5f01da20e44ba871b107628cc23d801b003e414c2538a171b6a083413a513b935228fc2a5856f1456121489d40b7a3f228bc1a4800b1852272c42289e91342277c6cc89e119b203b441d8a33003e049400e832b242a265202fc47b001630a44e5834901da049402e805b0042006c00f83dd016e208c41d88390cf621145198975132a102c4f089df13d233646cc89a1229e1f1c4e1879d0f121e1c1e3828500be220c51d865d1c0a16846f180e7093a268c1ad84f30466205413c405f8016049433d899508f647e4517805f102e14d490a850523a318c451d514f935228fc1a4800b1852272c42289e718b61c6c23d801b003e1bac106827512b607d467b40b787ba48e4005826d132a11ec61489cb135228fc8fc8a2f144e0d240768a0d140a006c008801f108a27844f389eb1abe35ac62d88b1229e220c523879d23a228ac3999053142e09d411682791486083416a86eb24261f446da844318fa1f4c4c884a1082e07bc46780b711414746010801b0ade42dc27988170a8a1f5c260514fa3f228bc1a4800b1852272c42289eb116227a447889df1b32289c51d914f01ce447491a514f9476289c076812500b6007400d835f081a10ac7c881df24854476076800b01ce042c8a789909ca3071409a447b824a007400f92590692002c61489cb0e2e21244f38c3d1a2e27846b58cd91abe26a451f91f9145e289c50280111ca2292c88e8a170ece1d3c5158975090a1b0463e829503de36f405e80c3018a4744287847b09a6226c45a8038a3a328345028011186622fc45b889b00721284267511d8e2e26a451f800b03ea414c4d1874d12ea435c24390a788fe26a451f81f5141a2814008831b11fe030c8535053935237c451f4e518692002c61489cb0e2e21244ef8d9913ce345c4d48a3f144e03b409287ef1ca2256c3b681f505c620e412289c312aa083435c835d085610a404387e124c539463f78349001630a44e587171092277c6cc89e718b63ba44d480ed024a0174010801b003e39444ba876b20a6447c073911d06ba09bc41d82d505fe28cc04280810f9238142608117100228ec2a5860b09e144764d4911d147d414e00587ef1ca225d44f38c5b135228fc02e801b003e493c88e826e9ca303b4092805d0036007c92f4c29935228fc8fc8a2f144e0d24076800b106a48ac4ca90531476277443f886110be183430485f50e2e26445158a33018612142c6897d1306320c6298d171852003c7288a170c2e25d42538a52a0a7002c915899501da20d48fc8a2f144e0494829886110be47bc4c8926b06be0d848e889a30ed21d448ba51d1801626a451f81c5018612149368d7b142e1d948e8526d818623ac66c8dd4a4d7071406189a9147e0d2400580e7026a23ac4748cd91b3238144fa85f91baa28aa8f7c0ed106a414c42f8861135228fc8fc8a2f1c2a183c5198a2b0cba47ba829c00b13ba1a0c915899501da20d44d48a3f23f228bc00e801b10fa003c8298a3324d6284c936860f028a21545158155241e1cbc073895b1c0a262c6af8df0a4db016c00e801b23f549ae8298a330cba47e4517800b245626548fa8a26a0a7002c4ee887d001e48ac4ca80ed106a47e45178a270692)) (q (ReplayFast.packedGroup 6 0x272c70f89e113ce277c4f48d5f187a36644d0805f132218540e2847b13460af42d08f0b0d190af61368a3300b6197451d423f84da28cc0fd805b1476002c4ad805d144e007c1a480ed072e0e8c4ca89910186071419588eb1316266c6bd89a30cba007c010801b0b421a3424e854b09e2216c27941fb801648420dfc65d1ca9016e005805b12a506e64d48a3f0e3e007c1a480ed0016244468b89e71092293c1cb83a3132a2644061832a80bf26a451f800b12b61c7c02e8a27003e0d2407683a3072a272c4ca8e1f243a07d44f090d718fa35ac2aa405b935228fc005895b0e3e0174513801f069203b43168a2f00b60e8c1ca89cb132a387c90e81f513c2279c6af8d6b1a2e185a02dc26d146626a451f800b12b61c7c02e8a27003e0d24076899100b60e5c4e58e1f13c2279c6af8d17187a316c23b81b90dd61f1c0df87d300be07b436182450f220b541718a4b2276207444189dc837f26a451f834900ba289c005895b0e3e007c076805b072e272c70f89e71a2e26440dc824304da28cc62d86eb08ee277c6cc8ca313d622c44f488f113c233646af85a30cce08fc0df87d303f5090e16e81f3048908fe1368a33135228fc005895b0e3e01745138349141a281400881350272030405c823f0892091415e81ed238108fe4d48a3f141a281400882dd05ae090c86086c4837311dc1368a33135228fc005895b1c3e277c6cc89eb116227a447889e119b201745138349042e084c02f85a309f606e40cf8139047e112227dc217042628345028011238212c605c858a80bf2834502801100bd11de1368a33135228fc005895b0e3e387c4f38c5b13be366465189e11abe27a41a48a0d140a00442d28db501de03ac10b903d182a11fc23b89010d82142c27d405b801626441368a3312b6017400f8349135228fc4ca83c301860cac4b5847b1346182402d447b8e3e129c242910680b70d2402e8a270016256c4ca899101860cac4e9896b003e0f0c1368a33135228fc38f86e308f6003c171805b0a961f24400405b80b6008400d84f909e2215c2608fcb0106491223dc021003644ec8e2426d8016007c076834900ba26142bf826d147619ac41d92490b1e002c4c880ed1076256c4d48a3f132a0f0c91185f5145e16e42da80c301ce127419588eb136a04dc529803714963b3c4d1426d944626142bf80ed1076002c4ad805d144e007c1a48021003611ec3e48a4b04da26542588a4f0746488c4c88a2f038a030c19588eb133644746bd89a30bf216e47ae91c4896326a451f800b12b6288c136899503ea1c7c02e8a27003e0d2441f8e1f243a0f0c4f089e70962357c6b58d17145e185e86b90530aab1444853426d801609b223dca23001609b451189850aaa19d4223805b0d0601748e989a9147e002c4ad871f003e0d24076801d0036265423d81f50746042c2588157139628bc2fd8e1f145627846af8c7c8aab288c4c2857f01da20ec4d48a3f0016256c38f801f06921554223834f0b7e127425986e91456316c4f38849149e0e5c1d19223132a26448558a2e8aab288c076883b00160174371801f069204942aa808504660d9408586168aab1b8c51189850016017400f83490aaa185e23d826d84da27722aac57f01da20ec08590e90b7e17ec25e447b80162654076883b135228fc4ad871f144e04944c883c3244628bc061832b11d626d488e90ef0dd50cae4d48a3f062b07d4676405d935228fc005801f01da0e744e58391132a1c6c1cd805d1321017e07780eb2381017600589dd12a6378418a401f81da017c932800b00be007c02e8a4b110a277202ec01f001603b402e883912ea26a451f88351396387c4ef8d9913ce316c41d8a3300be447c4ee80e70aa9007e00580ed00ba20e44ba89a9147e20d44e58e1f13ce316c4f08d5f024a19ec4ca883b1466017c1a489dd0656285c00f800f223e039c72489530cba4742195c9a9147e3e843c88fff10e1007e4d48a3f0036007c23d82f9145609bc253832a8aab221c7028a3a88f71d9c88c40b79b7608ca02ec00b13ba288c005805f016e49744e589a9147e0d2442289df1b3211ec4f38c5b01da049402e841f14ba0fb41e9835d058e083451b8f1908da11a444282fd001e08b46c58974816f017c00580b701da30a45278769110221842fc860f0aaa255430b8d2e98531c5c02f834901da21244ef8d9908f628dc51d8c2924ca016c0ee80ed024a0d74511812500ba0fb41e9846d08d20b1c442825705f930a602f80ed024a109c1af80e7022648d223dc0b700be495451d805f01da0494933835f01ce042c91a43158c6e29e205bc349003a006c0058a2b016e1c5c18a89cb1092277c6cc91f9145e11ec5199219147618446148a13229e056a6dfce6d13b911ee51591f9145e02dc38b800b062a272c076812508f60d7c08589911853017c0058c2923ad36ee1679246985326a451f8485069221244f08cd91bfd11ee933805e862b02dc515805f001611ec18a92108c2f03b402e800b022e0d6404081a3046611c43a582fc8aab03b4092800b06ba0d842138116862b26a451f800b2456265438b8485062a256c6ec89a923b628fa18ac9a9147e121451d800b0c2e47644ba800f0ab20c544d48a3f090a002c9158995135e33a44b884c9094e27d470a8dff132111ee4d48a3f001648ac4ca8a2b01da) (ReplayFast.packedGroup 6 0xfc61f783f100cd3f4e15580669fa31cb44204fcf861a27b27e0c82707aa0f6c0c7829d00cd3e8e1d683af00813e4e1d4907d23722c827b4c525031e019a7b3c6471876293c1fa88709ebb08ac3864f5b955a00344f643cb90660f2a793c96f19623c460d881149d9f221417c88208d8f006400b86c69c5f170c06291311a6e162a70dcaa1001a264270ac369068137ee2ab8e309bef20b4412835d06c206bc08b4df189f2470c27a4ddf89d636e26ecc331014e30b26e8c27310b609ba6e7c2e1119931fe23a85a08017002c63f4dc3801646fa6e0c00b22bd1ede00587b69b77002c8e74daf80163d9a6d5c00b1ff1363600591a2848f002c1234d1d801634726c3c00b1b55361600590a29af7002c6c24d5d8016426268dc00b20d133ce005909c99e3002c6e1407d801601f2676c00b1f8133960058fd0953b002c54e407b801601ea017c00b005d337e0058fa280ff002c03f4031801600c2019c00b0065336e0058f2699a7002c7e74c738016346a623c00b1bf51ef600587bc9877002c6fb418180160602617c00b1ed130b60058cda9853002c6e74c1f80163702527c00b1ab9292e0058dd0948f002c6d74a43801633ca51fc00b1b0d28ee0058c46946f002c63940678016019a519c00b187528be0058c1e9457063c0c183d6944f47942c54a238a46125a28cc5190a0d286e30281569427002c413882d1425285e28a8504930b002c413882b006200cc38b87211309284e2f78fce941b377c4a54a058f8e1c524d4c73b0e5a256c10089648b0f002c018802f1352161c92b835a8b0f27b42c3895493730a6c143467b801619ea4c2c71112e9161e4d485871102272c4438c3907fa0c144cb832f016a002c7318953188e18dc0fe8a7912b617644c249a98b0e0ff41d3845712aa002c1828d3100f6398c4d4818302e60f4c623829b066526a60c6902701c126161bc8e5a8b0f0ff42c3887092530614237490183120772459c18302e521961b78e5f10851a8635c88390e2919ee3e387c91e4e25d230bc32f06660eb410345af8d72163e41b871485bb002c16e45878016398c4e187ab188e254a2aac667082e21ea285c48708fe30b2223c6b90fae1c3a0fdc2bd03f60d2422341fb8d8629a40fd447b81de199c2d14447a07a3054122829118650d2610b90950dd50cae07785a3032e04d216ec88722a10af60f981fb83da30ba098c1f5063504961cc841f1f2503b61cc835a810f03c409a405b8ec6007e304885c803b18247fe401b818611da008c76510cd002e076800b0022170400d8a1b003a0e5c1ca89cb132217842ea8a79137227d200ec01b2456286a00dc0110b82002c00f83670036293c00e8a13200e28bc043805b134628ec7178a2706fa285c8588769241d007600e8a330036293c076800b06fe17242e789ef14f228ec010c88d2305007600d8a4f06ce170400592231c2a28bc4c8808700b60e0c1bf89a31476285c4f7888d10c9006e1b385c101da007400d800b07020e141c389ef142e284c8678d8c803f00442e080ed0042007400d800b03f6007c4e585dd0bc217642e389a3142628ec4fa810b1076055c0928a43096e16f434f84f0824b26a451f800b003e272c00881fb0bc2284c07685c10b8e27d4900839f12b61cd40fa884313c2357c195858721ad007e0fd80110b8203b4005805b1476007c50b83a1010e268c8588769241e4654433405b81da002c2ed85c3142627d41d18e14803f00442e0801f00b5021e2e080ed0016177c2e292171425016e076883500164204430401f935228fc0fa81fb002203b400583a3073a264451385df0b92030c4d189f5057a25d4195871f122225248288fa10f22007c4ee887f136e003c171824d0262112a00fc00b07ba277443f88708023291c00589a901da007c0088a13073e0e8c4aa805b148620e435c8087069a111c3f087150e1a12d429e82dd0ee9021e00589a9147e03b400f801114260e544ca839f12b60e8c4e583490e6a21244f089551abe016c521898508f61e447c084fb024a021a27dc6b90fc60d5a092c0ed0022284c0058349003e0e8c4e589a9147e0e7c4ad8395132a07d44aa812502da0f541ee8cf688f726a451f873511650b763c3879d13b9004600589dd002216ba16bc74f1b1100460058011242109b6288893c802326a451f801f069203b400580c3002227bc1ce83991396256c39a81f519e1004606189a9147e0c4408f805b1486007c1a480210036002c21b801107be08fc4948d6b1dd2345c4a489e104da256c1e182dd14e211dc51d89a30c121d4427c854b0ade0b5c0074011818626a451f8349002207d466f8dea88ef121467291da85af26a451f81f501da016c52188390692002c1718731100209144e187c7041a433215ec7510042006c25b85f909e9004602d8a430692285c13689e113d223c4008426d801603b400f83a113960d244224011942e030c4d48a3f141a008400d8011001635ac18d906b03de36f4243848508fe30cc4d1826d116e1d544fa803d096e04ec27a81c50be628ea02dc00b01da007c02d8393132a0e844e5839f132247e4517834919a509b65068a05002222fc619889b116e03ac350423f87be07dc18f41b98cee16e202fc4bd0b7d01767ad84f080b709b4519800b12b6017451389a9147e008400d805b147607ec2c281b9047e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2122308c22704f62b3430890a5a4fe1b627aac03707120932308c27b159a1c5c9368ac10c222b743ab874515b22b442538e73159219743e48c2113323a0a308ce7324da2b04261827b159a20fc852874315b202247aa8610a4ff49f456a4c7b98f6275293ec27b159a1e8c57050a59ce62b24568926d1582172c38b884113be1974852527b82163ffa93ccc27068949de181883b02160e541b0527584f62b343d68ae0a4e7086471350b7a16e2ab2938ced3156949be2f1911ea4db166c057405780f201dc03a8aa91ce62b242ec89e119b220fc5708deb1bae2a8423c859b0b0a09ec566822700ae2b543d186df040a09ec5668e73044e1b6436f876104ce184402a526b8eae327a934c27b159a025c04987491b95499e0aa926581ce3812931c0c306da0c62700c27b159a1d7c04b80931c01498606d83ab066138061008e00a4bf08041d2832ca4b3104c70a4d219a4226f2452c7451062218a1f2c8a507c9495664b84f0a48f02d419a524599b21622921c44508960acc173523983ca1b0a91ac6371fed3b061c88ec09ab70d146ad82489da73b4c570522b8e6e00dc1c481c505c61564346899d133e244c4b68ee9049a419435f8e20a447181c8a4521f890e3b7a90cc291052e112a90bc50f0d1d485628883e1138d484e14782e68a9b19842a65211916e00ea907c227106a30d6417807700ea01e461a8ff6a33b0c0c8ce52058afe3fda900c30923f315fc41d882e9c0b170c70251ef871646428f2c795117d47661b8871f23af086437589bd1272389a778c7c915b221f477851d3841a389a8e8c581105d473e4f08cd91c7935fe20989931b3e22c44ce89f91afd470e11b826ea37f02944174e0990763822760c41f1d81015604a809300aa057c0ae80a101c546a61d18862a3470dd41a34dcf85b6373a8cac0c70392065c86951838e8a217a8afcc8d0865454611380590f8e2b543c48a6d225543161cc8ea89d6f025c04987170e421cec75b45338a66431269dc73d006e0e2469d514f88f21b628a5c82d0b020384199513b8a5614cc3fd511f8e722102605c74918154476171844a84b71c54385825b0ee944662098c50a1df030c55050df8e7638fa860cc2718a142de41d822700ee01d403c8ab1061242c678e8ff6a14f19ac7fb509d86620284616509583761a22460c2910885089e11388c09e3702245604ebd908231943624e619bae2af272ed13f11352b160b783d8925f2b1405785cd0b8e24ba6f7c15101c9323e415882307320d7a52ac177229615724bcc9790ab9282e33e85b885b308dc13942278d6e2b52107c559090a1fec8d486c081df357c4c540899d7a2b4404485c70ba22af455c88c10e8e32ba044cebd15a23b8c55c8def01ce3c6c38b88c10e922a94730884913d2234404490952265022678d87171bde039c75e8ad111821d245528e611092279c68b90a70e862b647718ab9012a024c03b807500f20b6405a8157154202241138aa901863d5455e40899dc62ae475e8ad11e3623043a18ad90e2e37bc0738749154a398442489df05b242548308093012a02d40ab8aa1006e03bc04e89e71a2e295404488cf041e323a16ccf1b0e2e37bc0738ebd15a223043a48aa51cc221244f08cd92139089e4858ad1155a20e40738a55141642c455080eb006e2284107822705c62ad472e8cfe841f0b64107824aa1630254049839502b9323e6f780e71d7a2b4478d88c10e922a947308a55141622744718c8e9cc302540498e60991f3b8c55c8ebd15a23c6c460874315b2418466790a70e922a9438b8def14aa022442489e713d6345c4588c8f01de00dc46787cf05b221ec15c824a991f2ab4073809501262a8407d815d0336064c1cd8c8f1569429e78d87171d7a2b444608749154a0de442489e119b237bc0738093012a03c45508157016a42763a18ad91dc62ae47aa858b1579426620c87cf10f541866cc92049e373af45688f1b11822b848308ee30db2016424a8e538c6e2b126f7cee315723af4568859b012e0254049807521323a8455e8e53108241fc39f83671bde2a94550827702be0574116909c9ca701dc03a80791ca5428e0af815d213b028408e4ea19d422b12389c8230e25426638b807700ea01e44208e5393be36647028ff71ca62b227aacac50c5a3d545644ef7907220ba771cee3118139861b3838f1cc13b8e75e8ad1013202540498747195e13dc27c8abd093a11e477b898b11a233644f4858d108a02d41b38def1dc53bde75e8ad1012a024c2d280e70b1233644f0884506ce05746f78aa09d7b166c52a8099012602245059099212a42744f089e713be336462d8ccf1b32428c46090a515723bdc55e91730b42127425484ab1d7a13dc23c87610eb216345528ad921a61f2443d819b21bd42966cc8de29def1b8c2cd8ef70eb2124456c8ebd0f92308284ed09d2147171c2e68abd159218b4562509d8b36210484cc6e30132024c03c87170e4e41f455c50958cba39cc564508181ce168a13dc27b15c141f626084f684f71af413d4ec1812e02547605069883e41a40bf8c1ca0d30e44197505385f22062828c8350eca401e1d0885e9e470fcc79141ed93be309c1a280f701e20d040cd89e718b6345c37584a71eae470446581ed116a429271ec5dd1c793ffe1b0917506bd3f4e198832d03163f4a7fcc305065a) (ReplayFast.packedGroup 6 0x1e6c7af4ac18bb643aa55ec5e71d8d2ae6014903c956b17746704ab18612469a556c38524392a861b68e38951b02348814a699482411247fc37d11fd288e398905e93c7175c81c492f8e3e29a2495c82919a51b3e41b909a8c2320c454643bb90763ec213dc83b2491089e1cc921a82430b1c14340af8a7a12f204cc6cf1445025e0549198812b1ae44e1409389ea14dc27c408980aa00344ba407980aa00344f740779a5a01d602a800d19b5016602a89e280af2ea47028bb880ab09ec5668059157201543ae8add0eb21d1c3b0807900ee022202ac12100f201dc03a86111552015402b838106fe2b744978aa080af024c56e8055106a015a049cab51ce62b242ec80af1089015e02a8ab1061230d202ac07900ee01d43088aa9155a04841b4892b15ba01542e0884500b22ae47508abd012617ec02b8ac081270484308892b154201e403b807515522ab41b48add00aa170442289e11ad609ec566822701863a2c0f486dd08f236f202ac92b15ba016455c8099012613dc02a84b71e350156495827b159a016455c8caf0132024c27c847900aa2ab4090807900ee01d43088aa906d22b747398ac9157a176442289e11ad613dc21b8097012a130473083bd1dfe055c05a831b03d20b6202ac12100f201dc03a861115522ab41b48add1ce62b2455e85d9108a278421b83bb1b7a0154877492b955a09ec5668227125607a47344aa591a6261a495cc791ce62b24090827b159a2b8403c807700ea1844554805915723acc55e8369044e3fdc5528aa101860714745892b156223c409a80f1158220cc78e830d1cc52a960908d7f13f239cc564827b159a016455c8eb30c22183c02a83b7154a2b645688e971582104c32e887b15aa49f48a84d7f80f201dc03a8611155209ec566805915723acc55e812106d20254049892712660c6c74580b51542183c705815695b309ec5668ed915b20484171807900ee01d43088aa906d21c9410c8245121e309c7134c799ce62b24090827b159a2b8476c8ad900b22ae47598abd00f201dc03a861115520da404c80930b82170c2ed84f715822a8424e84b71d262b441db8aa50e4a08642098ef1131924be02c8ab904f62b340a5c835074644b2090c12100b22ae413d8acd125e2a943b0814b156b2af493f8c78829709ec5668059157224bc5528761156a01e403b80750c222aa47398ac9012e024c2ec8ae11afe2b640a5836706de09dc556820d045a3adc5688e011081052e55a892f154a39cc564827b159a016455c876115c235fc56c85d9012e024c0a58aad24d20e6475b8ad104ee21241068e0193ce1f2468f414b9ce62b2413d8acd00b22ae43b085d900f201dc03a86111552089c04b8093108a27844ef8cd9184e052c0f482790dba0ec423c8dff1541052e6b5807900ee01d43088aa900b22ae404b80951c020c6c18b8aa1016a0f741d88f3b029611a2730c27b159a016455c8761012e024c03b8e53846e09da497c92f15c138066b5807900ee01d43088e8b155131e602c8ab904f62b341138d94925f24bc55a8d7f18f22b62057c61100ae02ba6bfc099012e49d4442882098f324bc03c807700ea184455483850e76210c4f08cd918f22b5413d8acd00b22ae47398ac9044e49f436c90dd015e11e47304c798fde24bc11c861104f62b34113807700f21fac56a927d221d24be03c80770472016455c827b159a1d643a380898fd602bc13d8acd00b22ae4308822701122b54275927d1ccd1846308892f15ba31e45528d7f07162ad26bfc92f15ba184463c8aa506f22ab47608ab098f318441b38059157209ec5668097012608043b08278925f49c47008aa50c22483c1b88aac8c23184455a8ed30c222ad44978add18f21c5c42489df199e09ec566805915721d1c3ac8761154a1c5c7508ad115b21f2456e8e731592025c04a8d7f15821974044887b0c2a2b8420683a707fa11a26bfcad115b21f2434c90b698f3016455c827b159a49b46bf84911cc62b7455e8ac10c222ad44978e73159202540498089108a18544ef83a7019e36649334a01816a0cba308c6110243048456e4611925e28040578ae118f22b747398ac9125e18447298abd108a278466c8d7f1dc711e46eb4e69a4fe1b6a6bfc27b159a089c852461198f22b743088aad125e09ec56680591572089c38b87610eb21d1c4248aa515b22b444f382e30432345c122927f03d21b7c2758ee298f31844556827b159a016455c8c79158239a4858912d1afd42c67398ac910622b84568865d08263bc443d4e6995820ebc6bfcaa115c209ec566805915723acc55e8aad125e39cc5648ed915b203c40e2865d1afe381263cc22700ee01d403c883318f242c2497c059157209ec5668e73159224bc56e8eb3157a170c2ed8ac115420ebc749461180b22ae413d8acd0c2217044978add072e44a2308cea115c209ec5668059157245743ac927f086e39a4308515d8606089c03b807500f24574560883b216145769078add157a39cc56480591572026404a80930b3621144f089df19b23664771865d1c0a18542d080e7072a1274279915d02a9483e181920e986b089c61a528d86d20c5a945c41304323852944c75b235d01667508058a50f129c2648c2112d1184673988710242225a02cc61100b2130c24a4e07837a381a942c65d1d054a0e3fd9281998a)) (q (ReplayFast.packedGroup 6 0x302a990cda513c14c7e64c88c2a63b107c1ea531b822200ba98cc2c310394c5e0c281dca62b04442c085bea627109c02c8303072210947348360a6231f8c3f08e68a61f207c40b82a505f5241648288c2a61b345c125530b86060e4c754530989724c1e0068032a60b00344fa530386060e4c7925301a57a01d437988290b7d4bfe1178d5d0b7d4bf646588b500790bfe13b827505420bfa97dc303072638e297cc38f006e324297bc70d045e01da97ac2a105f94bce3aa870ea5e314dc25d52ef896616f28f4c52511024bbc237846b03120ed4033829f07ae0f4c78c81a1061a47a2977c525054a019c51582bf05fa1e7414452ed876611ac23682f30312019a975c74f1d9d45562e3915525654ba606b832e9e4b08b441c83608b7b3c942de52e78bc23792972c3fb07f2019a971c58312e94b8612e8d010c1e1dba6b9c4431ae60c5a96fc3a30742010296ec8330bde3b5a7b2c3f51ec94b6e3b486030742218a96cd2d915d60dd457352d9871a0dec59f52d795f60e345be4df7806237da96ac8710c92370a3dfc3fd104e0cb443882a90a4a1efa969c8811b554b461719146a0331c3480c8710a59f15e42bd8baa82e70f640d58172a59b0fac1f48066a5970fdc1fa80669ecf220c7b352c9883e0d72963c4a71711230614b88c08a9f0a4c2a7421186e2084471352c58fb21f6c0064f6997ba1cd458f405580aa3da27d1c0551f453f0602a8fc09fa701547e94ff980aa3fe27b3c0551ecd0b7602a82dc801701540054dc380aa370a6e0c0551b811ede02a87b6a2af01548ab4dbb80aa36ea6d7c0551b5d36ae02a8daa880301542004d8d80aa3632123c055048d347602a8d1c9b0f01546c34d8580aa36126bdc0551af5357602a8d5c99e701546794cf180aa33c2672c05519c9003602a800c988f015462347bd80aa1ef273bc0551ced30ee02a8c3a830301540c04c2f80aa30ba614c0551851307e02a8c1e949f01545274a4b80aa292a523c055148d290e02a8a42947f015451f4a3780aa28da020c0550081010e02a804298db0154636406780aa019a519c055146528be02a8a2e91670f641e981ab11654b0e18b831b0d8a05ec28888c2a5831c6c0fb86c3052e0c5a95fc74d0fba12d438752bd80aa2b7400680330e1d4aee38d86c09ce30e7c73852b98f3a1e2a95bc0550c7218d403352b587023032959c5c710814ac6153820aa05f0e7c81752af80aa370c43892ad85520cca955c8ff18654aa602a8c470f814a9e02a8201235e1b742918fd2a54b177488f52a388262dfa950c5b31f994a7e411882522a14a76359851d0ae54a6e2c08114a53322244db43f180aa0fc294bc2a7031e102294ac2ab05520cd27ddc0d7074e3eea949c0550ea213cc277860f00814a4602a8a2f0f1128ee02a8a3aa51f01541fa8a3a99c3015441c83610e223384386527f830605c293ecb4d16922d4c7488b509ed7028408a493b83663daa21cc36b04321c7c0fa86c5134e26c46418c27123224b437586ed06820d141a48245062e0c6c298819b051e10e40bd88cb127549d61678230a4e3126c032820aa4db015431f864300cd49a61858c8d072e028454a52678b96378a924c87b1cfe1baa90ec41310f5486e5e3858313b9483e32e8ed4a2bb01548cc920f0f221e8c3ce886f145e1eac0c6921b060a4574199836703d2185c5de8bc5178638ae3968e2aa43746645af520fa33221c41f98b5ea3e71e343c382cb050d45061709140a38301540068954a34f236c471519980aa18ec31e8dc31b5d457602a83f31b5e0634197514b80aa107c5af8b6d1b0a2d9a894c0551102361288cc3b320962ccc8a58833165644a459387692232219a8a8c05509221b6436e8fb50a4a0aa4033514b87664464430504b9062412a894c011166e129c3e487230dd2015459d9125165e0b7459a5125937623442e5865d1bc544664408b3aa21f086439586ec80230ecc4458010a20b20ac41481b12209440e29e8504993b1d5464e50ef82220d920b8c1a902e143ae0c281daa1c31d0c38650b78bba1ccc24284c8a16305a41ec50ab896616d263cc76718f142961bd8b20a13722fc91d88caa0bf076435950458ece208281ec10f00f540e60d780b29fd741f4135c05504d601027d8c3b71eed3d7e29a90e09e37206414c82fa9dff015434f81d7185e2072778c1bd1fb13b962fa85b49db3150c02c4ed382de01f2763c0550ade18248f083b5076601046d991c49d83145c2834eb796c607d45834eb386d20df45824ea180c2195a0b8c0a902e13a5e39784850bae3b92747c71d0e322e4a739c0c315d139a602a800d005d399e374871f0e322c6a731ce610c56060c28e86569cc314d428985749ca3176c8f94e3984520d72705c0c306fe39420f0c1df03c2061401f815a9c03062c2054dbd874208ca6bfc5c30e32129c2428559224a378a622cc4518a134b602a800d13b9346e27a84f70a36126a670c1af18d932be01f827898f300fc13b4c35859e2b72570c1130b712b7602a8d1a95b30e0c8554ad18ba62b42560c58515812af61c58abc925715e48a547e786e644623f2c82312550eee18583ba8e2701540bf80668e1f1c4c38746518fca02143f3464d8c9a018c3284ad59ff63faa107c72f041d0af600b82bc8a17005c28546998e521a62568c3711d1d2b3601591c09593) (ReplayFast.packedGroup 6 0x2149e1931887870f3c31b862d256e165c6ef8d8f0a4211e438b88d5092e1d341e1841f07d24e1418293ef234a4e2c0f4829b1f4e0f640b789651d7a272a8d2d2b707d20c149f7938b05360f6430f80970b790f0e29084970e9a13a427688d5079e4adc31b85970c7218b42bd8ddf1b1e11e438b889326324694a1483c3107a10cc0d7816d03664fe4a168209157950b641593fe957b0a0c4178789101a0f121e1c42b0612077c9ea83c317d60a0c8ba942b06c2208c3c687890a064b149828079233e256c70d8965157a272aa15ce6926aa140c3c55429a78e10cc0d781b30b794f1e21593c92731469631692b70af60c141f8832f27de07a414d83d902da05bc30f843312ca272c9e391a51d794fbe18293ee879f377c6c785210e2e36cc6dc86cb0dae135c27487470ec21d641e7863300ce5084a13d39f05061e243c685030fd550863188bea879f36cc2908479079e20b42bf85830c46188430d9421273e1e1ca12c07f0fd550863288beb0a9228ec1fa8d8707b2225c164842323ff4c144e593f114f10f3ea10939f283247fca1285030f1a0f3c3155425a73e1fac3c483cd1a2620f42de9423835e39a28ffc42b083e0c048ff865702d218ac2818d2ca8432fa45e68ba3283f176476f540b94760fd46c351ff94764a3c14182ac878b0f341e282ac9b1f1484a0186cb0dae2d9c9cf8ddf28161d143af875d225601142bd862d0b2e507c1b18435035e06942168d8f02ae2d8459e8b0716462d645b28b5d15d2086432e85cb23fd507e2bd8835105e0c2c4aa540b96ce500c365939f281615ec3108db90f0e1d1c3ac93b10fd5502e6ef8b6728061b2c9cf941f0c5a502c0d98a9d086a151c9e4867ea83f377c5b394030d964e7c23c87171b72135c3a387592832508421a81af0b7a507aa10d399283f2d6c5b593f116b9506630e87870a8e1faa6efc5931bbd502e5b394030d964e7ca00940a9b1f50644138d8ea81711e438b8db91bbe135ca0f8435035e16f4a05541fa732502aa0ec32d066a0c1c070541b86f24392a0cc82f060e01eaa0bc881148d50563198066a827209c1838cd2a8230ccc196839501c1503e0c6818f06654f3e1c993cea81b2d740788ae8a6b34b949ac540b97e62dac76f8b5a88ab115422b86b2a72b0c0c9ca54098bc2171c5785407872a0cb2a02ca090b11500e6d994018c6e2db255ec65d15794ffe059807aa6330b4498c53fd8c6e2faa0b8c5bd02e218aa9fdcbd30b9a2ee29fcc08303563e6e7cd862aa7ef220400a53f591024162779cdc31de54fce5d48bb917e24fc62e38edea7df0fc419953ed86ea210a9f5c7630ea21faa9f4c57f27914f9628a93e509294f9e5a5837b15ed4f9603291f2a7c705bc4ee4e59860e3962883cb9116322f7c5d9910715f54f862df85b50bfa025a9efc5c714f101d63f480748a2b145424a53dd96ca1f245b453db9fca210a883c4a7220d4f66181909d06c14f5e0008a10a7ab055c1a7815ea7a7224c40e876aa7a301fc7cd53cf86060cc29e6ceb716454f2e2f593c6a79319d441d800d19a54f1e41d85b91dae044401953c587560cba9e1c4e90a3615c29e0cd99150a2e445ef92671765463e3a98831231d4efe006800ea77b175c5d653bb805e3ffa9dcc00d13854ede83589c697ff2ffc5a9836917012ffe5fc8bfea76b4acc2ee8b869097212c41753b3860634f29d8c58300fd4ebe2c1807ca75b2ea47518bd2a7572ea49598bb8a7534acc5d1440980c6019420453a78f122faa9d2c89510c14e8e58791ef16e54e865b58b5b025e2ba29cfc2d105921e229cec78716cd4e6e5fe8b95176e172c5e853998afe20ec2da539782b605740c280e2a72b4b949c9c39106594e4659a938f83ea2c629c6cfe310854e2e1d391caa7133f944245387875a0cb29c2cbdd15362b7c5f28b1f16aa10e459d5383977219745e95379a6f22eba9c0cbcb0cba2ec29bfcbb50cba2f3a9becbe1094e2e4a9bdc2f305594de632e8bc8a6ef0cb419983ab01c14dd69ba937715de173c5ce53778b86172457a5375975a2e642ed8af087ef0fdc033537389ce146c24a467b8cf61f2404a8974a6e320dc2dd536f98b20d029b6c5010a4a1e1a672c0670a0233929b5c3050f121e7c61790b187e242c29b4c1af03520f6a9b3c2cd08654d960d480a902394d8e0af8f9900894d860fa837d0491417e447905ea6bf1c6c3758ccb10854d763ac8d94a6b70c341ed535984020e9419a518990521ad42dd91890b714d5e17c874f04ed326e20187b510e10906182824083db08644f38c5b0dd614c44ef8c2703da0d141a08f57095a066c64d53558fb21f6c73452e980ce4b9497453538a424b926a2c56f1a894d46417830700654d3e4158330a69b160408785bea69711e466e52818e720e2c1719280a6934d0406d8521188e370c9a3c1fd06694d160848e68a687070c0e288baa683036c21f4ef19de21122940c5e32502388299fc7150e1e1ad43ba533d8d6a1d243865031871640c2979c4b725e54cee1668230a673374c27953378d6a1d1c8a85335835a0c241ed893b053a0a22999c30b001a08bc877533180620d92997c3e108954cb6085932b87360d6a855c5ed21554ca6490924281bf16647da80dea64f08a41ad5325820e0d6a980c5e10bba2bb273bc4b91cee10a42159300a64730d43884c0b8d6a))) (q (q (ReplayFast.packedGroup 6 0x8248834fc58c6e06fc36594031f8a2faca51c637256e1e3431294af2369441e17b92cd05593f1631b9107256d164ea5185210b263f143ae849a9f8b36e42c9cfc50cd6528c419861f0c3606fc2c992b729b6500aa6ed2cd07ad4e469c88bd6a93f3bac4cf4fc59f8a28ec31894dc9af722046bd5391a72227ca7e2c5211f8a126ca4f92b729bb187c0df94e0a93f50e47e2d4dd294618743658745293e3f12a70d403236a537e1868ceca93f528c3a286cb29ba1874a4f54dda9464ffe29093fea9730b2c163858ea947187c30d8521037e11e438b94031bbe3f04a6e943b0c6e52e41868a791396334ca5154dd8a42187c7e0861b29ba126ca5794b8a9bb148430f8fc11bbe186c95b862d29b746d41869474a9a7534c59d54d981c22a528cec835233946962f791a4a9af151c3f454d5860a20baa69cb9717522c7c5ee8bd315b22c02a68c30507ce0ea4a67c3d3057e11aa175d2cd05d6019aa66c2f108dd532e2e285c915d9532641383d2a98f2e142f18b9ca20320e488054c5964a104c59054c3965207d458654c187e20f4aa5fc3e905d709fc17542d384520b4aa5ec5dd171552ee8928d26a9731b2c417547599a633b21e4c30d079251d2a5bc18b016531964e5899512ca25d44ad93db03ea3192a5acb4f08262df2a59c16d07b552c6186882ea95f0c344ee54ad82de270aa55c5430a8e1c52a54c827294d50f6a1e8b1ea94f01f403f807b00e94a8e9518b50a9372dec2098b4c9e5b500c0df8305293614842cb92b707e23cb49f754a5860a0f9c9c5549ba80606fc2908db31b720fc4758816f2935528e9f889f4a94301fca4e549f8cda2faca4ec78728ba1faaa4dc6d7060a123c1f893ef07a63ac438982831385500e9f294029f8702147e1549997ca2f745f78b1f17062d54a4bc7c923b15256117835ca83f51847ff4fc59f8a1e1c5f553e596da18dca0f875d0d964f945b3549396063a1c590549186060e5c54a53bd8b8627ca80fd01f170e4ef45cc548f86660cb41d780e0a83f1c5c5b68b6b0c6218dc23c8b5b283e2d82a46d45d16cd522e0838e68a9132c3c9598b0ca90f2b74734835aa90b02a4017548392e2276aa40cb490cba2d12a3fc41316ad51f614082eb85d60ab2a3dc02f006203b2929c50324a551e65b0865d16b9420e8418b7ea8ef0c0c1c9832ca8eb1e24a39c07d0fd551c602183bd04dd51be5d88e4115f151b65d98e4115f551ae40082910ff55026a048bb7174e172457f5409a8122e642ea8aeea23b2dec88e8b16996732cc50c4929831624a2a34cffb158d4e869d08b22a8cf3af43608795120b24140fc54658442518e07b8acc98c7318c4215461814200baa2fcb3b06de2d52a2ec78705961e32a2dc36f070e2b9a6ffcba9167637fc580545981021faaa2bc30b00f551560fe832ca8a719ac76b545181e22d52a27cb5708262cf2a26c5bb0142334aa25d1d91eb5319663290d6a8934c6ca21544797722f946f18b96a88b00bc1af5443907616eaa20cbd115fe176c5d3543f97f22ffc590507982be2a6483c815aa87b07d459d543b8c6e36caa1cc62d1b6550a65f387c917bd363e7428b6e9ac719b42a441bf837e363c29093ff2852358c36586d70e8a44aca1392b69ac750a429081bf27fe363c23c849b092e15ec31b92b70ed21d4414194271056358c281862507b20fc49c293eb885610a46964d638f160b449f585471ac601faa14c521037e50a436586d727fa44aa8d2c57b25ba20cc8d285baa86b0c24a16c835105d50a629093fd09354ffe3ab8763092d4f5616482c3055948ce214830924654f1e41b85b4a22f2d2c1b78b3092030c2477b43cf85061e321e1cedf174506fe6c78521079e18dc95b83c3078a06fc365874904cf509c5f541bf879e18b431b852107860f1444892b70b2e377c6c7871711aa125c2768755037e108c20f83e905e6445c5f58283284e0ab4415826707b211cc9b2815b1201445e95b83e90c6e15ec5f58283284e208c4158ac519a506fe31b862d256e18e42bd81bf17d6509c411882b278e445c21981af02da4ffa88bc40d17d602041688fdd00fa077c31280b301ce046c7bb8367222e210c5f8511793be309c88b53c7a56e15eca1482d11fba187476b41bf8c6e18b431c857b085610a49e381df27aa2fc45428bb9170606fc58043c58eb61d9c24b43c3879e18dc6c783c3078a10842119435092250b43b95437976619745e654359b1e0f141e7842308420f0c31b876d285b2fac7c08d2ca34b19d473443c587860f3c95b86370c5a15ec6ef8d8f0a424694a1686cb0dae12443b99433286a0a0c27d878906021bdc1e28d12a86b50d49fcc43303664fe2a1ac085010219fc75f807ca86720dca18c82f285f0c34669542d9b1e0f3c95b8637078646942bd876d17d60a0c35c84fb0f1210cc37b93c3905e0c3403d51a58af60c248d286cb092220bc41c8772a34b0c243b68839105e2af635c8bea87870f3c31b92b71b1e0f0c36b8abd07d20bdc156910785062faa7cdcbdf163243945a74abd879e18dc6c7859707861b5c3a184910d9618b495b86390af6377c23c8717112646949019107086620f4041816d03662af47cd5107808a10ac0ef93d5220e0a0c3c687890a064b149828079233e386c0df89caa20f4e6c5f4884113ce30f48835203a40250a49018432a34b) (ReplayFast.packedGroup 6 0x1e243e3863729fa279c62d8b65167a3a1c58354fba9f60a9c10282a70f461adc6e1850123e553fe30d8b66a9fb2d6c7518b60a9f7361ca7cc631112d46c618291b08c3736a430d863d0f6d53d658c8b4f1d0e2f7a9c4cda924021eb49c494f50d6e4f0436f54f78cba2dcaa7acda90f5a186c5b353899b521eb430d920116ce1eb435b86df2712361c1538a3aa9e715fc33585f30b6d53c60758acca9df18146034d8d84021adc6c686dea9db040c01753a9a7522ecaa75c3030dbe0cc4411941ea9d31b543d28fd2a9cf035c19a4c078af6301a270c5bf09c216e2a5ecb2706de2d02a2fcb2906de2d0a6d4cda916d950de1c2838f15c94f6e58383791679480636982ea9b531c5c30d87910d921b54a1b8beb0f4a36ec0b494e728be4c74900876117e24f6c4f38ee917ca2c7c5c18da917dd48060b4931d24022fc4a7394bca63b4b3498e54bd97ca2cec5c18bef0f9252f495a54e7860a503aa2fc61b17d61e9ca1b945f0ec22fc45f28b1f16aa2fbca56c7c90d31517e5f887910e2e5054a2f94aca9cb2fbc5f28b5517061f2490e54e38f922fbaa56cbe5172e2fbc5e987c9295953861f4829f07a552b62ac91b2a86f186c3cd8beaa63b0c2498e53e592663852314cb97094e2ee230dc1bf0c3618a435b86df2782502c9c483c994761adca1383c8a7131adc3ad88091f3729b43c4462997d250dc9c494290c361c5c31487611f3628ec31b83f527c6361c44b8c411082279c4ef8c5b199e4f94206841f10f62b4c5228bdf179a270c5a786610cc63b7c37486eb013611d462c53e5905652b27cdc6310c3518a6a1b86cd10564e2430d863114760fd46c388970c52161c4cb816f08ae46d2314d4290c52103420f8fe31f3518a641593e50c5150de30d81bf0dbe50dc9eac1ff14754e265f494e10d9a20ac30d8f670eb24e241f982410c6e0cb405a93e306ce396c5d15389a9c21b34415861b1ece28fc3ac875b0e2e4e24a718a3b0c3e0fd48da893b27aa4ee2a71c675273653929c4c82b1052208c9c4863b1d7e270a9c4c083010a01fc0b7862b147618dc05791b527c610cc9c4931529c553969c494e3a76a277aa70c75b286f186c0df86df278229b410282a713862b161868ac4a783080c51d53b5a86e4f0230dcbeb0d6e186c9da9253299b1874a4e53b597d6186c90d86b713ba0c340b78ddf0c56509c9cf85010a06019c9da800ca5f30b3c3f552e984f62baa314c6291395377e0b791b507aa18ac95b9415031e145c32b46299056208c017800f12ea00c44ad83650d3227b230dcddf17d61adc1ab875b037e18a418286df04664be40d981b10cee24ec192835b107a186c4174dc5874e4ba2314c6b706ae496c6e2878d0c5234b40d994af07b5377e6ef8bf0a76b06bc9da5355801a272a6efcbeb0d6e1d643ad81bf0e2e4d5436f81e904060c146ef92f9299a536e2c1807aa99b05b4689862b107a14042158fc0a5f31adc1ab925b1a59377e18286b706ae496c2bf8ddf256e50549f18be5163e2e5c6968b5502da086431592f90a022c04033807b02124ed60c680b2a6ab2fac3ac875b037e1c5c9aa93b529b5522600693050ba2268a9dac6b70dbe5224a6693b4a9b71adc42086df299b29b43c487c7297b279c62d94e29f9f0c247e753558d6e1d643ad81bf297a17046e2857f24b61e2425e85b50b7a209c9b4935486af1f6c1ab4f49a73e3d22a0ac62f282952f6a5e8be4a98f108c69654bd8e2e21044ef8c270eb21d6c0df857f0d6e496c6ef86df1fc607a45368789163e2cec5aa87db04322194696834107ba05b420683d680bf39a402f525b8a06496a995c41f2655528e21094cca91318b45fe53b59082522442193b5070a2ca2a41c38f1601500e214800c9bbf48046ef93d190764c549e848c9a36a4ada0f5c1eb042623229f2c16f07a93a860328ea0a7c7531c2ec94bca7a3208c8ffc02f0b7d44d675883d905920a227e2cbe5163e2fc45c18b5507164392772c2a70815377e057862b02de00ca2c9c3a915290f16a419064837f06fc31b8521093606fc31b83c4837f2db42c981bf1dca15ec95b8ddf0c4a46d4a70882b1f89377e6ef8ee59b66164c0df86cb078a15ec95b94031dca1894a708fc58506528a772c3c52806377e2bd859327c618aa1e2c2eb0e8e36e2175c521078a126c17593e48daf20b431191b489d72e742ac8b8485d71b5c36583c50a4244ac17544e987e20c14a4744d790663b92175d1350dae1b2c1e285930a4206fc6ef8a3b0c7a18c41fa8d87112e0bac24a84d709d20f2432894db08f21c5c75f91ff09d63cb26efc3c50b2614840df84790e2e3f140338169031e28ac7e083d5105a0c3431593d10a060a146ef8cd323fd536e2a486210c4a53827e2c1bf0d9644d47e251ff80f647fa89ac3c50a4244d2a60c6ef094e2e426b1c5671ac50f16a0183c50c6e06fca6d53ffa7de0c1414d94c0878b4ffc1e254e397722e5c6938be4878b18dc0df83c52806536e5f58637256e0f2441593e323693f165f583c9879e0a0c3128503236a0f241eb4f2d806600bc2de4c658cba2eca1e2d4db0c6e3f1429081bf08f21c5ca018f2d078a31945f554e18c5646d418693d098cb4adc14194a3105646d40b78c64a9b73f1431b92b70a4206fc23c94031e5a0f14966910729b652b6a5683d4a9b70c249c251078506)) (q (ReplayFast.packedGroup 6 0xe141c781d30cde19b438941d383a6279c62d862f1706203459d41d38e2e21048bd85c103a5084e1e1861b0c5e1c5c109866f0cda2b7c25887129c334b941828e1918391c4e5b68b831a5a223c96687db05e2108477f846e89631fbc5d4884313ce316ca8089e11abe365c5b689c11a5a2cec14283f1060a1c4c1e990e508522d52109c61b0e2e210c4f588b113ce345c1e1877103f612c41098ba90e2e210c4f38c5b2a0227846af8d970c5e2e0c40690bb16761f1c8b453fd87aa38661e981692a2512c631787172a225042109cba90e2e210c4f38c5b2a0227846af8d970c5e1fbc25882132a1d12c638b884313be333c4f38c5b2a2a54044f08d5f1b2e27ac4588d9919b218bc3f789c116761c4c43d90e50fa22d5470c8bb927e645cc2e3923107ca30cc22281931829084e38989c1167507ee30d83c30ee24ff40fd821316ca28ec14183f5158a25d2109c213160e28ec14183f5158a256a109c6310e2e12c4109884289630e2c1bc838f147e12c2109c7170c62084ca81950d947e2dc2a81cb9d0cba2e644f38c5b2a0615fc3ce865910e643945ad86e916860c2451d8283093a20ec1fa8f6507b216fc21481ab2855540e206841316b62d0c90bc309228924be4f489a113c2357c0e285e7242e1a3c28692ba842727a44d08631042602440468ac70bb21a3a109c71713ce316ca8a950113c2357c31884c30fde084c0f990d708fe24bca81865d0cc2198c4678c99095a545aa81ca3f16ed24be4f08d5f125e279c62d95011b2e27ac4588d1719b22704460950d2a062cba109c6310e2e130c10991a0aa0710345b08305228b3d9451d41fb97ca07ec58f4e198be6540a0fdc6590c361dc438b8e1903f621044218bf306f20e3ca858ea32a3107ee70c93fd0cb2186c3b881fb06f20e3c9c18b55228a2c02a8cc659173a2d0c577865d228a2e62a85cb49228a2bd2258c65916ee2cfc575865d228a2dca0fdc71713ce316ca8a950113c2357c6cb8d1719b2130c56f8ba917a6198433185d90426232c0278051125e07cc14888b50d8a093423f803b096207eaa81c57f10764e8e2dc81111e59084e4f38c5b2a2a54044f08d5f1b2e336432e86610cc6542410988ce9c334ff432c861b07861dc438b8e1923de210442185c106f20e3c0e9917b96e24ba495993a283a715bc44790bb20be1acc3ec87db03a6386a70cc61b0ee24ff432c83c30e2e279c4f58d1718b622c4a81862f22f654544068b830e260e2ca85480d8e2e223c97290bb0f8e20343ec87db1d0e34b45aa81d31c31545610b87d30dd51c4e2068b6d060a0fc41e983d50506081c3898332aa17279c62d950113c2357c6cb89eb1162336432c950f2a2a17cca8c950b16a954565dc86652a29546632c85f327321274a8bc8730dd154565d48bb927e6199c2e392311199543e4f588b113c2357ca8753f39752121c9f9517b8ade54441c5838f156645ec54f5511811e022c38b9097049607a410c8aab060654449ca8ab2aa23023c046951108914ba69748b3ea0d34b94181841f20d20f4ca89c28300cd5446047808d081a112c55783dd07a60a0ca0a55038e2e279c62d950113c2357c6cb8d170fde504459d8ba922d227043e390bb1705540601580290dd95046553838522b14ff630d83c317ba4ea65b18a3b05060fd45628964a2f7182c82f42139932084a85dd17b1d3f1e84a0a43c38c361c5ca8190bb27fa0f0a175c71708f23a7c17543c396322f7c5eb8a45151e2b4c1888ba3275227844ef89e913d6357c66789a111622fac3188a3f179a2df42ec838b22622d9ca08887b0fa21f4c1e1950f20d90f0e2ec8487078541b661983e520da3052a08c30507e61034a5a8f231a6205a40b7941129f70a6c10353a99746210442194fb275217042f083790afe2bec8468b4ea1772c645ef861b17ae29145478ad30ee2130c38b950113ce27a44f58d1718b62fac6298ce9116218c451f8bcd16fa1984331838b0c6e2e8ca8688730dd644fc10b90bb2a1f2304497550d8716198c3308879082a44fca8488cf125e07cc148829711720934538803aaa03196458c8841108617041bc838f169e2bec87493a92a022ecaa85c9df184e279c62d82190dda0d1c24e80e70b79542633190ba8427001c10984ad0dd9541e0e1868eaa0b223c0ec8d44aa07186c3f7871717d62b4c5228bd7166a2c6455681f5070a210c4f08d5f1ad61b1431b851117464b0c9dbc28b14754b0e1c28797138a231c062831aa2d307d41c2884313c2357c362847f13ce316c6b58aad227e4b048b449c183ea0e1442189e11abe1b14556851113ce316c68b834913d622c46b592c30fa2270420b88c1276d27061c288cb13824b043cb52c383ea0e1442189e11abe1b1423f89e718b635ac556913f11fe45a6961916906350c7e06283e1063d05f60d0817d03b5540632e862d179945ee447856f22f65052a7fcb151d0e2d2aa7ec5ed27314c069808aef0bd22e12a7dd3a9174619ac7518bcca7132d642ee8b5a9b530e2c1c68ae28c37186c5b592011b5253fc3d186b70dbe4f549008da929fe1e8c35b86df2712186c38b94fb086e0b749e08a6d2a021e243c685030fd628ec31b861d051653f45b48b5b00fa27844ef89e9061633646cc89a114422c8c5b091f915822d742c58de10cba38140628ad4aa030b743d186b714da) (ReplayFast.packedGroup 6 0x1ff444e8795017622fa1e1c40d08262d541c983c297f318b40e9861b17e21db438b8bf90cb219ac336866f17ca4ba45ee8ba917724acc4f089e713be357c6b58ee918b6333c6cb95010e262fbc3e48d1117064fcc59d8d2d0aaa0e0415792c120d62332974cbf117ba2ea45dc92b313ce277c62d8ccf1b3253948b9839301ce2fbc5b68d8b1a5a0834214835a97f32f9430d8bdd26ee074c30d876b0e2e2ea45f8941505162fe45dc92b30b8e4fc44f089e713be0064243847f19b23ba462d8ccf1f2a54043898bef0f9234446c58b831676155486480c5117e226c10e88ca97f32fc4a988841108617845fc943f25d209ec1c08ae4aa6317cc4f389df18b6333c6138bef14a62e0c59d849d07024e64a7994e516aa039c43b8342a6ef4ddc5b64187830a061c19753778c36074c9bb876caa5f07f4a0a537797d60c14319862f282a0fc40fe8283158a4ddaa96c49d0dd954ae16483d4aa5309fc1e94fdd985e1f6c7ee52c3a59a10842375215874a07f413741d3a42a074c5f448538d7652c2229c5e31081074e22987170c36074c3b392150c6218dc9f1884117ae27849f18b9110a62e8a90ad2c3242a114aa93c79d2a4728ec30e861f27530fd414183cf10560f62961c45303a6186c9d487170ece18dc9615411970e19745c552c3a82221044f08cd925862d6471e8b5aaa370244046868ea5871e7451d83f505ea0a0c9618ac514f15046318863727c5114e5f5845317e1492e206835a88a72db4a9181d30ece1c5ca93951b08a627e46a688411086178c9cd8fbf06ce2cbc1c0836f16ee2d246efc83b2495114ea9395231bbe074c3b3871717a6178c42089df1b32511c22993d39c262772229d5232a4e2f4c2f18ddf0e2e21040e9941113d22684206887b0f8e2f4c3b3861b256e1a1c3d082f50506152c4ee881d27a6114c562551ba822546c0e955278c5a5042a92c09101162afc25384d0aa47074c3b38b96a793089c9e455218612107ca8fd2cd27f95046a088bf0aa3b08a456e452d8a6214b485b54118c36074c3b3871728222f726efcddf17e1546e95b917b8f4245ea6efcddf17d554661f781fd060a0cb2a8bc19f0cd1377e6ef8b6ca48f07a49235511890a2dc2a87c3b103b211ca6efc61b03a61d9c38b8ddf0f221e8495b941527c621044f08d5f17ba2e5c6f48ba89bbf186c6ef8bdca9fb1404a38c18d00cd377e0e9876729fa18b432c92b722f60bd414180650af627740b7830d1bbe2b1431583e9054e140c4498571103a4c6496290390856034411b9470a0730c346ef90390019543685885010f19540e0b4862aa1630c148588066a9fb074c3b387172821520e4148621079d50465cb8ba90bba42d2961c2ad158a07a455a89a2a2f70fbc17a828303fa0ab20e9c1d317d2074c90a917a83f707ec51d521596d628ec1fa81fb850607ea8bdc1d317e145a606081349c2715fc0b7830d1bbe34541ed8a558cee0a14006493d861a377a389c7d109561ba21e1c83b06b907ee56289ca83a7074c31b861b17ba074c31b83c303a629545f283c303a618b40df81fb0c361dc431a87ef0e2e384c21b8b6d14a22b7c58f8713167650f41c28aad108627846af8d6b21ae4b0418d83170a2205ec49e4713a9de520c389510790764932872c03b049942ee2f38a9e9c2746845288adf163e2e0c85d8b3b287a384a85dcb8329de386672a8b00992f0c141f893fc83f7074c31a8be50786074c0fd8a558f424ada0fdc61b0ee20f0c0e9862d0e2e2db44398b1f192e2e0c0fd87d90fb634b42118e1914a9325e8f791d913ce084c62d8c969dff0a2c03341fb83f6295688392b6896302340478448842719649c194fd16a907ee1f88305256e0a0c109878a83a70f0c30d87ef0e2e074c5678a41162e2f545d08be50c7618c45e58ea30bb2278466c8d6b1fce2d9452a8b3303ea0e145568cf7052e4b0a0e9c1fb0c360f0c3b884c30fde1c5c0e984b1147a2b2c5cf86311792270675189e91342279c62d89e119b2176476f86870a1a270440644b18c761c5c31884b1161a2c4c75185d913c233647f38b0714aa2c0c77f8a3f161141b6006895a9dff3a8c4f489a113c235ac6af85d91546297c50a87ef22620e0496088c7138a1e5c95d86c3211e142a258c6310c76130c3f7871709622aec5168b5b14aa2ca4a61950d1c272ab41c591ef13c2357c6b5831711fe485486b4a559b860c148ae8a3b10120a0c10992b8896346843f78ea30bb227844f389e91abe336462d89a11b2e3f9c258880d0d0e27063e885290dd1203651d858b0d121a1c1458a5487ef14a434342138c4a0f620f6d3fd1eca0fda0e9c61b17ba2c7c0fd871703a607b455d8ac7096235e475141ed9752084c0e9861b07861dc438b8b6d23424eb45c185d913c233647f381ed06ce0de41c28b55167641a40328207132d07b64f38c5b13c235ac6af8a9b14a2130c3f7880d07ce1c4c03282071cb63b7c05a847f066a0e445aa81ed1c2520365288b3b287a3e8496092c28e273864834840d21ca2d52109c1d303f6186c3b8871723de27a44d084b1175247bc4f38c5b2a2a54044f08d5f1b2e27a44d08cd90716130c3f791a1138217648988fe70426105c43a86e90d0e14a461144b1a8d22aec2ec8ac68427277c66789eb116221eca8787d120d9074e30d83c30ee218bc109838b06f2)))) (q (q (q (ReplayFast.packedGroup 6 0x357c62d8d9905d61ba4702849d176a13c468a857498471c5c0df8bcf0c6e18ec51d8ba505e63a8c4f38c5b0dd61ba4106849d04de13c452b8e610aea14ec3c549c18c622f3c5248ad709861c5c61186050bf62e949bf89c098471f4c3e88631179e0ec401f8a9315ae130c38b8637174a176475189e113be27a466c8d991342308c0738e05176a04140074c2382b6057405a81b70b221a2434784870cc6308a659ccb317d2433c65980bb0c764b2c5b350cf99662f7c30d81d30eda1dac6fb8cb317ce02ec867889710e21e44a14803f14760a2c59a8b7d256a0e044ef89e924aa4d7c7158ccf134217042fd8029002e4d4e5e68bb30cba38c42aa913110f64a3e20a8fd8996702ec6599353251e2daa9ccc63d145d4dde15382a304dd4ba632e921ca4ab1f2438b89e113ce357c7748c5b0ff6152c8a5c7170f920bac92a4f0b8f921b0c4d38d5f1906274c3748f0b0ff532ce6fb80bb0c36074c3b5876d0e2e18dc51d863105164ba49a983f505462da49bb8367073e210c4f089e713be33646b58ee918b6333c65993dd22954dde01f937704dd4e565bd838116654dde5b493dd16ca083401f8d8b26be316ca1f89e7108200c42e08bf3020605741dd81a503c14d4e0e980bb0c62225c31e8daea29734445358b6516c22d5c5ad8b3d0dd6104c794921d0442452a174c7ab140e0ba4948878d0a821faa974c1d3017618c444b8a3b0c7a0a9c6d7514b9b3a54226fbc0bb0c36074c3b68df724964ba25fcc57f17f137de6fb81d30176186c3b5876d25d2452c5f452e983a637dc05d8be929f246626fbc0bb0c36074c3b5876d1bee492c01f9215874a0ff431d8a3b03fa0bcc90a9395046e0b34163846b10d20ab2925c3a507fa18dc51d863d23f307f4a0e514b807e46641fe863b147621a40fe82f3242a51f49ca8236a19f18c405d4df7817618c431b80bb03a6225c8cc8df716ce46841828afb17464b5c2f3863b1476396c05a92ae9bef02ec0e988972332186c3b683ab0c7628ec0fe8ff916cd14be35d91f884274a5495b40bb8c362f7429780bb03a6186c5f8876d0e2e084c5f78df727f62102859cbcb0b9a2ec26fbc9df199e279c62d8be517a64e0c5dc87c91b1617347248df710f5084e0e9852f112202ec30d8bf10ed61db438b914b042621045e985e71601084e38b90b317de433c5f28bd316022cec1c390d513ce277c62d8c2714a612741098de11751452e30d81d30eda1dac5f880bb0a5e224485987170bf62cec8a5884306de2d54874810b0cea19dc1138d2ca297186c0e9876d0ed62fc405d852f112242cc5f787172296433e5f287c9219d452e2fd857f0cb242345288a9b15be2f945e98b3b16aa1f24330836f26be210c110821f13c2279c4ef8d5f19b235ac62d8c272582294ca84849d04262ea2859c3a52166452c9258b6ca2972fbc38b8be50f924eb4867c9df199e21ec5f58b6d081a4f4a2dbc5fb282616da859d0cf17de2f941d283110b36130c11c87170f92294454d8adf17a62c0433086630bce21044f089e71abe33647748c5b20c6294c6c5820d22962d548598b6d1752492ea8c92b6a2970c0c41d914b06b942ce2f3837b1e52088485988cf009e3264a33847f0959433e2bf85fb007e504c2db8be50bf619642bf871717de4eb44f089e71abe316c1758a531cc6392a2dbd34126a64e2a297c61b17ba2f9405d81d30c362fc43b687170a5e492c42088430b6e18b49d545b78b6e2c042f090cea4972fbc3e489e713be316c6678d991b1621ec5f58b6d081a4f4c5dc8df722e6433e3168ba89bef103410680e7067e03b45aa452f8c5a074c05d861b17e21db438b8ba90a5e210442193ab0bc22c042dbc27b16aa0dbc2db8b3a8a5f074c5d48bef0176186c5f8876b0eda27844f389df19b2316c6138a531b16127429785b7167637dc5dc90cf23722c02867c3b103b2182c01f815f016a3e526fbc65915be2a6c341859b0be653cc9cc80e716aa0874110951697f3160c6fb45b7874a2db4a9789968787295c137421d86de0d0a05dc1d30c362fc43b5876d17f202ec5ee8be50e2e2fbc5288a9b15be2e0c5e987c9043a2cec1c092b513c2279c4ef89e91abe35ac7748c5b199e309c4d0906314a62db424e8beb2582084ca72887b081a105c20a83c31772173438988cb226222fa1e1c57b0bda20ec7098cd2842719649c1821310ee17b475d85bc843b2f4c5c187170786210442193ed0b82179c2e6836716aa087458043c397de2f4c5c189e113ce277c6af8c5b199e0bac5298b6d29de12745808beb0786196472a43c3860a15ec95b80652a320fbc1418c9707260f6456281ab022a53949c185ed0b6d08765dc80db007e433a05dc61b17ba186c0e9876d0ed62fc45fc821d17ca1c5c5d493ad13c2279c4ef8d5f19b235ac7748c5b199e2db45f78a5317a61f248318b8316760e049af8adf1536294483592c1117e02ec9c18bb910f61c4c2aa8415119502ee10687c90986166c05d94e510f60c2441d840d21de277205dc7c920c6176433080ba843b2f945ee871717522fbc5c193ad17a61f244f089e713be33647748c5b199e36645298d8b16da083410e80572706039ca72887b0726492a10ec305041a2fbc3e490630bb22b7c54d8a510986166c1e1887b1b3a02ee331858b1dbe11fc256896112ce257c45382db043a) (ReplayFast.packedGroup 6 0x52ec5b051f980ba0eb43b48b6d106654f431d863d147617f46e191f8aacf19746bf55598f922dbc5b994bb16ed4b86aad8d7b11020ea431e83fd0f7e28ec97082a9252a55641965561aac22d9aab2cba3176638145e6556380ba2db4aad8b68aac301745b6955b22522da4aa1955f96c62c1c59e949716ad55765e48b131692525c5bb555b90fa326c51d5559814a0382aabc36b07062b9aaaace69001a4e5aaa9cc5d1ef155465ee8b971772538c74e554f859a08daa75c7c917b1516652b8281140e470a9d0c08328b149569d08b009e1714943e246cd97ba50f478546c98d9a1b24a754edb8d6e1b7c10191f30a0649549d78edb00f949563f59254aa9b39f46938b98816f1adc3af8835072e0c0c78994e90b0602dcaa5c02f19195526a308a949d3b12142e28e9d1a4d26065e98bb90b862fbc5cb84a70ab22602aa3c00d12c941e606d83af0c0e41e2aa2c60d2011550e41a941eaa830764306815d214606bc2364da1890a0cbc19680b503d23682a22c30326265112a9ec57f2a7a16e2a0fc3970606507ca48553f8cba298265bc8330bea15fc65b953d8b6a02bc93f4a098b8e28247ca553b86d62ce293fd27f0c5554e60ff82acaa6f2da45838e3f16ad54d62a08506aa672f340e28afaa79f08049e7553196fa0dd45a7551796922d0c590904d15cd542e2808786aa1328ec43694ef83fa51da4a8c0a924fa2542a33c1ff20cd495635b9254a87f140c53a541d895231829f9cf5b27da01e29e4c1a5035e05729d6c2f308d14e865d48bb923722cea49ec58312794e6635b925aa4fb145c31552558f1226e436f5161985e496a8a5cba90b8e2ee2867cacf2a4a2ada859d0b31719232630f88c8a1672f546f18bae9f5b2d945ae8de316b137de5d08b991a4e2e12666c82902de33345624ad58f1220ac1ed491d904e0cba30dc105005d074e56a85a28177064c0e4405d8c3601745eb805d0c36074c05d8631123a18ec51d8a4312ca3a6c5b1491d912e2d8c0fdd3991239017602e81fb17d132ce66c904c83f702ec9cc81fa8a171b0c28586c083f7017405d81fb196505c62bf883b06160444270861f0165017638b80bb1bee01740b8863714761eac7d6417182e201746fb80bb0e2e18dc7d6cb3515f637845d144e58bce17845ce417180ba37dc05d871702e22ccc57c86371bc22e820b8c05d1bee02ec0e987170c6e18ec51d863102e23eb442089e119b242cc52184e4a16718c47d6884113c218dc44b891d15d22c8c5ad8cd923722d72725ce610aea14ec3c34171817628ec318863b0c6e01746fb87171966290c0b885c11082278466c84e589ca2b068d0876d96462ba48268b5a8ed703142c544e598823a6c8b0899082e302ec31d8cb31486186c0e9876d14761dac0df857f0c6e37dc02e863d01ca18c40b886750c3e187433b8575293a208c4159475016600342d9947d04d213c20b8c0bb0c7632cc521861b03a61db451d876b0afe18c431e863700ba37dc38b8f2d1c963a6c56090cf09ca09a42de817128fa043c2818e689583387c42190b3070e516c5778ac115e942ce59785e715c93a6e1418ac49c972cdc57e8de1174932ce0e98df7017618dc3188897123a017443883dd2741247631d92cb10e1017602e891d17d1308e1638236923b017448e8cb293eb27e443d49c1836219fa48ec0bb03f72dac1f681fa81db392c529405d8c36074c3b6876b017632cc076863117962f8421b811f0e2e01742e085fb10822ec44f089df13d233646cc89a1138101763188bcb076200fc38b891d27022ec4859884113c2277c4f48d5f1b32268417585a301ce16840ae849d036e01724e0ca410c6e28ec5d0828b275924763188bcb007e1c5c1d886371742176475189e112ea33640828e9b02b503b64fa89c10f92186c0e9876d0ed602ec65986310e2e308c48e85c10c0a21044f089e713be357c7748c5b199e36646cb8d111b16294c9e4820d179a2ecc32e8e050e2612a443d80e718c210340768b4e923b27d44e0861b03a61db43b580bb196618c401f891c984718c401f85fb123b2f343e4843704721c5c31b863b14760a2c5d185d91d4627844f389e91abe3ba462d89a11a2254046c5914b0a9615d440086870a4e0ac448e49f59382186c0e9876d0ed602ec6598631007e37dc92a85c10c0a17ec61187171082277c4f38c5b1b1608344f08d5f1b2e27a44d08d99076210dc08f8a3b05160bcc1378a5713ea49f49e4cc4116b549f666c93ad24f927d64fa8ac516b94eb632e8e051f2a1a240bb8ad4a4fb30e45628b60a4ab270430d81d30eda1dac05d8cb30c620ec401f8df70e2e18dc31d8a3b0c7a1eac179925517e621044f089e71abe316c6c5914b041a39842ba826f0a76295c3c552559382186c0e9876d0ed602ec6598631007e37dc38b857f219e387c421927d28be39d4085925521d149f62bf83b1007e047c2ec8c39165e04141b7815d24fa542c92ac1cf2791433e2bf89e113ce357c62d8a532296127473085750a7218ac0b8816f00fd270630d81d30eda1dac05d8cb31bee27045f34c238c76290a4e0ca4915ae18c438b89c1184617042fd884126fe2ed44f389df1e56308425484ab18b6039c5b486eb041a31849958b50984727043188bcf076200fc38b8c230f5228bc0ea815f02ba03640bf80e7174a3a8c4f089e713be)) (q (ReplayFast.packedGroup 6 0x3147ca4dd3811a023c2254ca18f4642a250fc65f037a1a22270c7cb143e1baa1a5c4150fa621ea187c79b273109962708b6d2b7e2d9c8948631194220cc132919928b20c3ca9e85c10bfa2164a848a3b10da0d2c8388b5b16ae2ba45ac8b6312aa07142428559060e374a838cbcb2aba30e40fe83070659374e5008d42869756fc5b4430f8afe20cc2fc85b910c649fc7d18e611ba613e2132c4e116da56fc5b38631194220cc89482652a7a50942e085fd16c62da45ad8b6116ae2ba4591937716b109ae0e280c3090a350a132c57f106618c489485f90b72218c42e927f1cc20c3c6e9907125be051c1dc826b04ca28ec4368869055a3cb43c280ab1e390c3e41986b71e3a02ac1a5830e994356fc5b68b6719421384a128b6916ca4a1e5b18e8f250d509635b87a30db2565c36d4ca196ce56fc5b684e12a7e466465083af0c1e218c51d886d10d2208c413891d065a033c14d878900fa5092650cb6d16ce54fc89495bf26ea2da4ab08b6516c22d745ab8ae9167a1f2432e8ca1243955862708b6d16ce5164a84d1992a12550aa9fcb6d16ce44a4adf84e12a7e1adc3d186d90db6123c0f48e4b2ae64f543078b6914da1e243c687c70a82130427b803502962d845ae8b57160e2cf432e82e3243a333c5b28b2306fa1c94487824caa7f130c5b68b67225256fc27095cb27aa2d8c5b48b6516ae2c1c38c95612a7d572e5b68b672ae744a4ab95571aae22c8aa2cc6b70f464f0436d53d5876e183c431882328b21e8c9ea86daa8b30edc3078863106a208c01f8f43225218ec51d88691c96516427c8dd30f19572641685832b8f00c40178360ab8b2cbc5728b212b8703c4702546fa8de2d32a0ecaf915ce2bdc38c941d0dd54e8e41a85f9274534d64198d34ab832f6459b8afd17262b6458d55bf96da138443e955b147e2d9c31895bb136e56f48fe8ff12ae556f635b95b6a3fb1e7443e887114760a7431895bb136e0a8c7c184c1287647f4307885d10ce13d44118825104e051c0a6878d0c4a02cc01651fd90fa18c4add89b7147e47f29b9c87d1b0e1eb451d82a7054626cc9b98820ab7718ec31e8a3b149e21c415195b990423e0c2b851fd96b62d845ae8b5715d22cf432e91fcab6f18ec3d682469cf72f5c5c88e7b16313cce7998b9898bb317437755b58e562c7aad9d5b30e561c8c58d55b397261c9458555b1840209e413a82ed046d56be61a8276ab5b0804a3b55ab8d6e3c4aaa6c7c90e465532622c0c306da31127d8c60f1f6156a6445801105f2139c41055a78c1a567aad2c201075a09e413a82ef046d568e30683af10cd46a641a860d2351568635b879b0db21b6c28a9110ab3f0edc433559d904a208c31594150a2a1ec436c559bab060dcc57255998f221feaacbc5152b2b51744dc878cab270edc42f5591875e44b2ac7cfd90d1d56361db912cab1720d44314d45911218244338d451fd5406e446860d2035562641a839710bd3516444856f1a8a054ca1c91c49fd722242b786b3031250540ed808301023facac3c821103e1e843f6558585f209e4958820b08e60aa47a846af85f209dc11b82cf059a207c3578470ab070da41b68aeaab032f942fe860f130155fe1538066aafb028c0bf80e0aaf70edc431557981863752abbcbb927062e0c8fa8b00aaeb29845cb557396462d745ad8b6116ae2ba4ab8c65d23e955beab5956f0cad55ae292956aaadf063c0c48472aadb30bc32b956b8a3a2082aafc3fb031a2472a23d383288d13865b6863709c1485631d8a3b1b860aa443844e196da18c45b6805d09c21d749008e73106654f442a8d8714760a9c8338b66a3f304447ff4e73a82e1d5c3af875d0e2e2da45b287c916ba2c1c5ac8b6116ae129c2ac82e3184330844e88800996f2d9c3d18eda8a33361c31d8dc289c32db431891f916da017490a883309c21da43b2953d1476170442d88550bfa39cc5b444e1a42a15fc02e8833196e2db4aaf876309c217e493f85b50a7a1464ab1cb63160e2cf45ab8b652ac3525c5b445199af622046c28518aabf017490a883323f254f42fe9562a42b017438b92150ed21d945b28b69250e2d8a90accb716da017490a87632ac22d945b391292abd5586ab08be0a42b48545b24cb796da18c402e956b07421da465b883523f22db4ab6903f2a7a170442a8a3b1ce72d8c7398b64a6ef12142ac80c3038a350a739cb5b16c2010c5ac87c9090a083c3c8887126ee08346c589b519b216447398b22aadb2d8c02e956b0ed232dc5b28717250f407c3e48df72ada2d642428559250e2d72ab6cb8b1d3a2eb26fbcb8517322e748928df6aad732dc3f7833723f201745b687170ede130cab586312ad155ae41a857f09c217e408880330b6955a65b18b652a7f2d6c5b39129164628845578b5d160e4f345b08b570f920b8c1be85c30cba28ec9de91f51c5e0a2c24388c31172239401d824d1222243c66c8ccf1b3243242aa80fb1c0940263079008996f017465b876516d132de5b2805d2ac254fc02e903f23f232dcab1cb6316462d6c5838b5916c22b64574556180ba4854a9fc76316d148565b68631242a2d8a925c48513e548565ae8b5b16b254fc5b051f996da017438b86312ac648543b491f92ad22d9290ad56116c91efe1d6955b1af6220492592150f7e28ec680814f252955a63e48b5d16b2) (ReplayFast.packedGroup 6 0x30c07395ff25562bf45a888b7074620d4184803b06c208349b048bb800a37dc5e7937f1c5e170c5f08ad7149208e4997899d17ce58049be8e8f1726168424289e31316263c6af8cd9187a1b0463e91bd099e0a5445d5601800a4dfc5e795f527aa3a3457e53d58ed24f52ac5c40d242e4a8a997c5c315ae29244998d9f24ce16845c995f9095612a43b48afd2bfe0edc307958b16a137de00295f5107e37745cc8ba1145a2aec53b8b9d16e22e7c5d287190cba1f246fb84c32c022c34a61837d05c646ac3ca895d129627544fc88010aaa0d2c7ec81c3265d25763e491ab0f2a1e4c171837d0e3226ac4898e7d0d8a0d24529871308ea12244ab895d1196014c20b83e11ae546ae8d58fa0ac032e943e4865d0e322dc455d8a2d0ed22e8cafe89f911da24cc73e8a530e26362c254820d2bfe2d0c41a83090742218c1ae83610b82183c21480e715de0bfc1bf81c5006a04e2affc41306d24dbaafed21d10f62d0cafdc40d242d4bf60e280c319661a244758e0b0276067497e55f99cca4132afbc2db0ff9471e01580270052471aafacb3b000a20fc6ee8bd3112a2ee45f28ba91706294454d8adf29c62f745f793830b861c6471789811df6450425584a9124e367c73e80571b16039c630820d16aa20d41849009200e0d84580943d06ce3a2aabdc60f0ed255ea8a0c5c30e323bec255899d13aa27e46fd834b0aaa232c8a088beabb73a847854005907e377400295d990fa18ec31e92cb149e21c2abbc30d127646d470080b29b7b20d4184835f1b7a0d92002cb3b17722f4c5f28ba917062f749c180052aee2d52002cadf153629443f78004a8cb0da44998d9f241a38541a194650b4100161b484130b862984aec899d13f21a1c50f834b10f61f4446589770aba48f44be8c272bb600149b755d99cca24cc6cf90c9241a38542d082212bb155de41a938317a62ee4abb8a6107462e5caf9c7631e5d540e281950322c157c6040816d0c56145c32b818d2bdf40e403d55ed8c121d7443355eb8c1a428aaf4c5152939579644486090ade219c7d1907cabc7182453e4ddd9bba2daa970c201222b09e413a82c1046d39ce35b91149bbb39cc6ee8b2316da1efea0b91290f7e4b826eecb6504ca39cc5ae8b2316b62d84af295e316d23f0c6ee87c9233a346410680e71c0a263c62d8d8b0dd62db45b187172bcf51645b355e596ba2d6c5b085c316ae2abc51082650cb22cf4af18b690f92104c43d89f91b3e39f47028e411f5a168457484ab095257446308b070e4a1baaaf1d55b16d93cfe1d68f3eabc356acaa155df8f222062aeed2fb2a8539ce7398b6aabb7309c6cc920d1c2a1684aecc21f1599575e1cf9326abab0ecc3b48866aba71824444876310ce15bc41086db0542097c1024e739ce657363188b6cab2f2174433883507715566304856f0022010483e4929911a406c0ec83b50c1a4a1c3b280452146057c0ae81031cd2038c17884251251518e1d9955900213e1617795cc9e9f222c1d982f91f0a19fc0d98f4e94b3207c52c88189ce72d947398b6d22522d9a803c835200d4a1e1da860f23c147f60068a789ce7565c32c831123fa2d745b68b6916b62d845ab85c32ba6518c19b883507464a1c739912d2ad350945b3528796c22da45ad8b6d16ba19645b192871afe1c64ae89568a8c71f245578a21167a104c1b4921d13f224cc6cf920d06820d0c2d08221043e518aae9cb6116b619645ab8e5115d15746307803f0ed23f6c33f81b1034e3cd2adbc00d13454dce1db8f04a00f1da480351fdab2e19645ae8b6d16b62d5c43e91f116c64dcc57491fd14c22d629b9cb6116b647d45ae51fda3e21d8c80491fd16cd47c643e875726e647c4adb559390fa1d94ac955cfa192142a28fc51f0ae957363b28818ab970bcc0ff8caeab7f123c03355bb8c6636ea7bec60b0ade3df2acdcdb309f1565e1328b6aab0b3f9cab9876b186555ce3ca922b83ee1b0a513c5c7144d1b2e2f2922a8d931b2c36454a9861a52a29f4c67727d14d0e0469342a66b06cc99a486f90de3e7a7ddc3fb1f754ea63d593a8aac31c74693534987564d22a4ac7ef292943be18590ee99e318dc6784c9b9106326c61d536f868603e407b936ea1371b1c84d41d38b86074a74ec72f1d39480e2bf9202944f00645134ef3a5963bcaaacc88f2b0954fe38c9558a07305bc81c506f86fe41ba75ac5d71d69533e31895baa3f30c2c8fc46c98d6a1b22a22c391288952a641594a8a80b1084a675135860a44d29e5c5c728094d8e2bc93caa687004c9a14e77907639da97fc83b25fd4cd60409334a3d344b49b1486f90de47a2957c065255d3eee0308fba9bf7170c6fd4f93873a3e4aa68c42129a1545638f9514a7ff01949ff53e190664f8200dc5df003539162ee8e44a66720e49994e0b8bb6382a907c5cf241d33ce1178cf2a04733c48115413905a504a7eec0611fb916de2bc85b6aa7b17146f154958dc650a2a29c83929294f4641493d08bd717aca294c19906e30628c4c823231142ae2bc90aaaa131c6c42352a98a4a4aa2817c83b205d43be41d90ee993b20dc64e5157910e455a6aec22f1ab94ece21b959a97ff0c445ff539987224eca98ac83b2629302e41c8c0aa5b720d496d4401910e100202ac2ab00a932be1d88cae891744e4245527f900242a63428448a0e3))) (q (q (ReplayFast.packedGroup 6 0x288e9ea8ba28ff30dfc0e2868d0ff2112c22483df07c2105c94749af8cba57f45d142b78aae527c34442b3800a20fc6ee8ba1017a55345c28ba916e20adc159431d9bf2258a159d37505650ade73e893317422ca455d8a2d02962d0c38986e9095257fa159cb9d0cba2dc457781c50d122e8c4cc8ccf2bf90666a1a83a117f102f65d291f11751001641f8ddd000a02f45538a6314322ccc5958b29165e2c945988b370e32170c85f865d1df606644ce91312281066625484ab0b861c6450c8aa71b3e39f47028d8b01ce08346308b21106a0c244b18361160634e4a8a913f08f653c205ec0052bea20fc6ee8df7017a2f5451e8a8715962ebc5bc8bc926f253ac5ec85c31c5e066458a872503ce27e421e855506964edc7ec41e785c61c9471785c31cca249c6cf8e7d0b4244fc0f389fb13fa3ba44d087fd1bf623fc4638217938a1e620f3c5c30aaa0d2c8648acc833306644fc921d10f62f5cafd8b4a83332ebc2e18acb147a2f544998d9f216616843b484ab095257fc5a588350742218c30791f515ed03be6e788b1089102f66fb8005017a2dec5b98b77144a29bc5598b7f21061c6432e85c301de2c240fa831f133a27544fc8dfb10f60acc3ca8199018a1dac344898702f20c720ccc1f50b86197477d84a9095630cc46388bf127e0f8c0cc8c152a2a085c15b89b5137a079c6b590cb113506660cd81991c0a263c4c98c5b013e3972159c5c30e323e843fd87fd134e26bc15982df1b3233a4702876b03363f6218fc7190b86197477d84a9095626ac7328d9f1cfa55cc51195850ed63814a8a913f1186305407a88a081df02f45b98b7b000a2dfc38c8df716ee170c841865d1df612a4255953f15662894afa883f1bba08e4077899d13aa27e46fd887b16fa10349ea8aeb018622ec18f87fd0f2a231c49f83e31542485c59f431f85660c7c44f48bb83821a2218fc71903ee55cc14789b1063b24b418e40ef956628946cf8e7d1c0a362c0738c61041a258c59f40bd9bee001405e8a31157e29ec5d88bad176a1c643e480ef0ab2175c1078793063e127e4ce89d5100210f433186612a0e373a21ec9f913aa267421e868c863f175c24281299cca1622077c005017a2ed45d887c90e322eb46fb95f5107e3774094894b13aa27e40778bb3161e0df417191d910022d141849145081a42a443d40ef970e0c7c0779374863f2eb45c3812913f20c7c330823913aa26744a58bb517621f2453d8abf1176070c1f0868f0a962844578837f093e38d2508c769007e183cacd48bb975a19843318bb517621c643e4906314f62afc5188dcf10021ff4342879526a63f649ea841515e20dfc224431f975a03bc098ce5115e104a65da8bb10e322afc51889ab1226249cab98129161e0df40fa82e31446093418f8c33116e3a2c01d412997622ed473e8d8b041a2e1c3b48129007e0edc13a8277054228ea094cbad2bf22bc2077d3d5176502f66fb80052bea03bc0948a4115162f2c2e1865d1c5e02f458b82e30e6204c457c899d13aa22ec6fd8e210f9e1f345084af9890a07d49284131962e1cc417181f506fa197471785c3159e2a2c5208131129626746fd88bb0f9e1f3450886c3134e26bc4d88d9919d223c448c892d049a2be401d80c3065608fc8494af9962e0df45678a8b148222d445b88cb186606f41ef911c94231e543f88a6913af06f434648bb93f2275439882e30cba155443d88011c7e10543ca8fd882631cc417181f506fa26ac4898927144604c412680c300764aac45b40bd9796197471785c31516290411c88bb0ab21cbc05e899d13aa27e46fd868d037a10f43e787cd14d20b843ca8e20887b21ec21e8800817b12144d58e6512da367c8de858d09a644cc05e8039116a226c0f78c7c91772f2c32e8b8f17be4f548fa8af8825320fc6ee8a8501de1c646fb883f1bba170c8e3812913ae19743e48e2f1afe22ec4ce94692281275e6958ce31b2d22ee38c89ab1226365c45d8aa306fa456245dce7d1b1608346cf8e0501ce24cc38c85c30cba1f2477d84a9095657fc45d95f9160a2b8c41a830907460d8245dc37d05c607d438c85c31356399448989270262561412680c3242104a66fb80ef0e32170c8e3883f1bba04a445d899d0cba1f247178d7f28d228a48a048bb8b861c644d5896d1b3e39f46cb90cf194622ec7028a531b16039c254820d18c2258c5a048bb894e3a5a094cdf701de1c642e191c7000a57d441f88bb133a275c9ea865d0f9238bca3491410252278c5084e3586fe1c643fe82db25f9278e2e18e0b22ce168a4ebc9d50e32170c8e394951a2219747178a45228122ee38c883f1bba26ac6cf8d9711764f5432e8e050f92039c6cf85c30e3239f465186e90dd608344b189e31ff6275c68849e39cfa57e4a0e4963906a0c2471a48bba92a19745698d9f0b86168c73e87190dd212a43758ca31356365c3b495f918c22d3c57d883507423cba077cdf72bea001441f8ddd17c24dfc45d8b1b03ea1c7c4b1953d01de31f24b1c37d179e4dfc71785c315ae29245f089e3129626744fc8be72b1621ec4b188c1138e143c71849638e3e07d41be85c31f42258c4d389af13620f7c6cc8ce9123224b42d08fe71d161b9c619921126c1278e38f81f506fa170c56b8a491356399448989271266367c73e86c51fce04c4702871308fe) (ReplayFast.packedGroup 6 0x1b6c3c48d2d092a29b403d8583286a57c45aa95d11daa2c0207dd1f1007a50a2000c005107e37740008b8323e22df401ec7a3079100060008956801346d41444001801227e4002800125d22cd459086b7106a442c4ca4001800a000405e803d03ce56d407d41e7898647c4ad980fa807b02f4000800913f2001441f8ddd03ce4ba44fc82b705662c7c392803c8567197443d8beb17de2d54580840d0d6e1e6c1ab89e301ce36f201ec9f913aa267401e89d51a22170c4fc899d129619742aa834b1bf610f47178a51163e2a6c58085511b9e3f641ef8a7083cf000400489f9017a001441f8ddd03ce4ba42e1899d12960acc3928c59142a297c571865d0ff10ace4fc89d5133a00f432e91f513f22b9c43d830915f610348a2403d9a22170c35e811f18b20df471f82e30cba15541a58dfb100238bc2a891c700e6232c4e28799009a23fc69281f0800302f400489f9000a20fc6ee8001007a2c9c07d8b3b0e46079a0ccc40f05b6112201ec001001227e4002883f1bba197443d8b3b166a104c8f886b727aa06645904001800a00244fc883f1bba000401e872303ce03ac15983a116a90ace5aa8beb106a0c24ae48d1283cf47c49bf887b2b162f9a01ec001001227e44ce894b017a001441f8ddd03ce0acc0e2837f018608e42e186bd107e46e44be89871b32234c8a68df5065604ec045803d116a22f446589bf0e820b6c245c4150891079e002800913f24ba441f8ddd056e47c46fc83b7106a0c240a58a22800302f400080fb8b86197477e4001817a001411c800913f2267441f8ddd0002047c0f3897d190636642e1914d01f5079e41f8ddd000a02f4004899d13f200042e1865d0aaa0d2c7fd8efb238e12ac467895903ce375a18ec83506120d7215bcb5502962e5a0f3c0090cba02f42e18efb0952275400286bd08f2122c0f38be717264f545f740fba5d2197470285550b423fec1a584ab00e62314375890d11ce088c00180fa81d74e0c90e40018472170c15980c306fe071415b897d130e320c6cc88d3125a2be48a680011c1604ec075803d116a226c37581e51d150ade8dc82b38cba21ec57d84130d6e066457341e7a3e2048e5d88bea801302f4002883f1bba39944998d9f1cfa002409182b316121c940f38b7e85671c5c5bb8d3916ee170c5b782b32b1a183c1db88252ba2197470285a101ce12745be89db1e6a0c3c8f895f103c10ace5bb8aeb0cba08d459f883506120e845fc8d1316f9048e5bb85c315662894592865d1c0a499c2d08b6f093a048c584913f23722bac0a58b3f06d603e410c80f706821064566412396de1d74073812315d6276c0f3d1f11705048e07380f1063a2cfa004cd9f017a001441f8ddd05661fbc0f38b2f0b86197470292670b42039c593849d0eba00243928b0313b6571418483a1200e2fe444a8963132900266cf8b2f0cba499c5938a1914c62a9c3f78e7d0d7a1b94581800915ca052ca4940099cfa44fc17185c31b3e19742d084a90956499c70289131cca07141c480eb08f60adc55c80090496048c2c646e59b3e2cbc32e9267164e1d742e185a1093a38140738e7d13b60c74ae241e7907e377454282b311461c8c39280bd1b3e24cc73280050d7a170c69586e5154619742d084ab095257fc62c91b903cd1b9605e8d9f0b860acc45187230e2e1fbc002883f1bba26bc1db86e50cba38142d080e7093a276c5a088350612288eae48d131721276e1db803f0c1e3cd48c984f703c2123c0418574935f02f42e182b311461fbc6cf8e65107e37744ed86e523722b9c70283090742039c5fc899112c705bc31e80e501651b962e183691b3e24cc32e8e270dca1682451c8a312af20fc5428ddc914702f41598d9f000a258c69c86bd135e079c51188a283e322d445f803b03e20932451ce7d18b244fc171837d1b3e170c8a68e651a56244c35e858921922be463e89571136228c02581bd116a239c01d80fb0496431c55c4a238b8639946958e7d12660da47949273154637da4d7ce652371079e73285c31a562a7c571865d03cd258e05e8d9f1a7220fc6ee8005017a33a41db8e7d1b3e26bc41a8309029657246898e052982039c4b149af800a02f415987ef0b863994695883f1bba33a44d78a231bf32d049ea8b4e9bef19742099464944739f47948d9f0b8645347328d2b0d7a16248648af912ae02345114ce99cca46e46744d398cba54f2674ce650b8634ac73e8d9f12662a7c32e8e050b42039c25584a92bfe0c7457349db912a511c5808057200e51424abc89b12ae002424585571d86276a671c479099d31f635e8009227e3ca462ccb0b02962c1257cc4a90dd1288e73e8d9f1266483437486eb194612a462c4963841a258a159c00515f220fc6ee8a85017a367c4998e65000a170c69582b3144626ba5d8c7571ce50ace05e85c31cca001415991f123722bf2159ce6517de37fc3ab82b295f32cdc8f88b3a944747c456b937f24ce16845c984ab0952052caff8b50935f367c4998adf2706511c2d0814b095612a4aff8b54856711e47398bea817b001441f8ddd174202f415989f90f922dc45ce89af17510ace0028ba1017a1f2400280bd16e22ea41598ba10e4a2c34aa68b850fde2be4511937495f320fc6ee8b9d17421c9458689af13fe22c44fe89a12a9a2e1432e87ef165229dc51687f915de)) (q (ReplayFast.packedGroup 6 0x4ff4206887b13f206340c48e651b3e49547d89446849f1adc36d81ff2436226c966806727fa3d240b484231a5a140c929862a816f1adc41a839d221600bc6974001816e00045d9419184024e1a000c0b7000220fc6ee8a23177102de00080b72ab606445f540b783222fac0c880b70d76093a23dc65d0ac1093e41f8ddd00020fcc0c88305049e160c0b78ac5105e44d48d8829b10e2213c196424f907e377400083f3032202dc182824f08f62e8c2ae8169291e53ec1038f230552103443888510c46170c182882f109e2a5405a865d0ef521465e5955d179d1dee2c5897d199e1586a14887a8abb0c1489a83d900ca0184a7d84e888f70c141cb88352a923ffa127c83f1bba0fcc1828957270d064600089592ab620fc6ee885113ba09847e18959107e37740008305016e556c4288823049e507c4ee87ef03224b14130865902de10cc00691b507aa14e402a82fb10362ea43b189768323098432c816f10520c140c88acd127644149ba83f1016a14245d4855d1b36162c253897d1b3251ba130c16f105233344df862a849f2144414800112b2556c41f8ddd22f627740b7824f1f860a1431585012161093e41f8ddd00020c1405b89592ab62144411824f13ba05bc1d6876510c6170441487ef0ef64b14219800d192e24f41ea8db300aa14242b086591f96206c5d48261222a4d3c4b18043016a130c2c5855d12fa36642d1847b01f22b9a130c26109e625de5f2957517b91dee41f8ddd00020c1405b89592ab62144411824f13ba05bc1d6876510c617048bd88290fde020c0c88acd135e2fe430991151ff202d426180350a12140431586590aba2dc45a18f3315de104c1b990c111d204da2aecc7d1b36162c015853112fa33646cc899b28d251bc3e988cb12ee15747188a84849f208caad883f1bba277412784292bb9093e45e92c5075a0c140068503049e4e1c9a7805528c21e2c1e38d18849f22f4006816f1052140c3158539258a1d941d6830513b62b14197877b28c2206c1278c8c93b722f4006816f0a0618ac29c92c50eca0c141948055016650ac40d83c7049e467245ec42b021a3462428c00112b2556c05b883f1bba0c1445e89db190629042c1816f18b229c44178083159a2fe40698d25109e2ae44288e9b05f655b2692c30513b63164041858302de2b345fc80d3016a4dd47fc806519ca1f1c63e8ba116e22e7c5a191d9161933a65f28b8317ba2c7c8ec8b54990720fc6ee800112b2276c18288bd2ab60eb48bd8a410b0605bc62c8083159a26bc9ba8bf9270e02d40c58ce50f8e2ea463ec58b12fa333c0754c5982de10cc00683d500aa496a4d7c16f0b060c140418acd17f20ca4562893b135d2fe60b7858301663f3481c4acd819e04040594a4180022564aad89dc93b71f6c142936a81d72e0c0758b5492b302dc41f8ddd000225644118a23112a29044ed4ab982de0c141f883270a0202cc7e6862a94e353ec10382a7158929065d483ad1e7e218450a861294470c141f98a3b1d363d94018807d00f600bc8af4959816e256250ad58117b9276eaa1949892b320fc6ee8001060a22f44ac89db142a0cb419983af2afa0f647588283050a10cc041807b0fd6034c9b68066942b0fc41f7850113ba160c0b78f0b0c56494ca4e49db907e377418289db040e53ec15482a7284e0f4a4edc83f1bba0c141d681fd13ba3c2ca8689af24a619fca4e893b137f14041f849af82de160c182893d0c560f1c2809471065d258e06781490165256618288bd07e646644ac8241065a0ebc427957d105e34c42c193af00f610ca4acc30512ae081c15494271ec9255e0fe8a3a917b20d488580312a95228e3d78edc8f83018c03087c0914301841018a368dcb0fc4033816922690f263d7848f136502de05b883f1bba000410d8bea816f20fc6ee800104360c1435b80b707921d5c1878bb10f360d5c36d82030a42325c1f88067086624ec03d858301a640e21e4c001107e377418286b70ff2086c05b83c9104a2d5444d8c97081a22844518367150a1b945b88ba5161a2bbc96890c1128d228e1f883051ff20cbc101947091430ebc3a0489b8d6e1e94280945d283218ac0b794a08ff31d7c1d692a68e830c141f88ff9065e080c06b80668dcb170c44a8be51706538c9c180eb13f2367c11a944716021d741d78f408793486c68942b78f4a42c205bc6b7072e20d4ad5910b17f202dc3ab879b235e4eea05bc835112a02dc12e421b860a14641f981e7043621a431d863d14764f04a478ff90b0605bc56288571a6209fc9fc86e084370fcc182839727820cb20f3c6b70f464f04002c6df037e1b6a000c00117720004002883f1bba47c401e8bb281f718941eb40bd8e46436a000c005017a00045998b7b107e37740f380fb17c9079e5e58be523e22f840f3865d1c5e170c5678a8b14824ba4209836913f227f44ff8e65124e24cc6cf89a11162483470a83430b4237ec7a280f711860adc10d88a108ea375a15bca4115163f6434341e7969a448c18481e717bd0ace63f84ae83cf4b8c6894001800a20fc6ee800101f6079c3e387c920ae42b45e78bcd0f360c3c36d83570f12467c14d816d00f633942c1830d2be224ec0d894b683cf20fc6ee8005000203ec5c180bd0b8620fc6ee8005000203ec3e394e327061d5c5f58f6d0d6e2ec43cd830f06ae) (q (ReplayFast.packedGroup 6 0x2c5c39e8b8e90a30e84782452f812e0f16760862a843700f400088330afe086c42989f50b8217f42fc94290a5e281c5d18bd710a235c41e28b7c940f00042fc85fd0b82281c32c856113fa268452b43c597ce2e4457d8b19205612141e2918094af2df45e6953320561a32503c0010bf217f42e0857f1066214c31d863d1476295c96580e1093a281a52bd42917ae2df45ef8e8f0dd2354c5e6953320561a3a503c5fd0bf2010c41993e10b7e045404081af07ae4ffc52b8a07046e374255cc83319a514be0008309043600f42974a23861210a471c4a1586d20d0a4fac001106615fc669421b807a27d410d8ba293eb00f400085f9138618ec31e8a3b1b724b2c3db8d87158a215414d86e092c707fc370421b92c620ac10d803d000220cc2bf8cd302de27d432c86750cee00345118a55142a0ee453e918901ce2ae2566c0c31c192ae62b089f911da24cc5088b7d08263ee41a14a15906615fc669816f13ea19d433b800d020a462450a907a94ab05bc2bf8981022210a405983d51483062c0724a23800220cc01e857f19a605bc4fa86750cee00343af885d142b28ec436827f158928465908b3f1692382c5734561a96a15824fac57f0b6a16e44a8853d0c55258e000857f106620bc1868e090436258c4fa85f9106615fc31d8ef31b0e215424a903693eb00042bf8833286125d67428b9092c71d7c44dc63d14761edc7b846e5812e18aa01ec001106615fc01e83051a2620bc51189dd1c2605bc1308d150cee4fac006923f050a2b141f883ef0a023c2c3c5403d800215fc01e86e517422dc45cf8ba517521f244b1889b161a25d48ec8e09168527be162827693b710a417f49af8556102a4bbc2ab1e151b9601e80010dca25dc5e98bdd17062f9459d8a5115be2a6c5f79499163e1c64a71837d13022c0406185db093e2e5c00085f90afe27749d193e90852384a4c0c3091066042c1d18ffe92ef20cc2bf8975105e25dc2fc855c92eb07ec2bf882b12ea05bc4368d1507b229546664975905620cc0078cd30062256c4f7897512ca01fc017807d00f619ec42c8361289525de4b188330afe20bc70488512b820c347e7895b13de25d44b2867b23b1258e0fd88330bfa15fc669810502de21b42dc8d1514aa2b12372c03d000220cc372889b17a622545ee8b8317ca2cec5288adf15362fbc580871929c6030c1bf85db093e2e5c4acc5f912af1da442e449f8ab2083c3c9849f1cca249c913489b83f600043df803d106615fc44d882b12ae17e4669816f10da2b1466683d5050a19dc2194957800200f444d88330afe010c4ab885919a605bc68a84bd10da16ec2da8ac503620a14734495790561efc2bf895702de21b45628ccd07aa295c503867726ce09ba4abc83319a600c403e885505fd226e3df88330afe20bc2ae885510b217e4021911514ae082c03087ab079e0ba4948850325f209da3dfc83306120e84ae383bb02de04442158d150ef701641b046e5876e17f4419857f10c61da4669810502de16ec68a84bc8abb15fca17447b8bfa20cc2bf903f021619d41f5c4bd0b7500f601e80010afe20cca578d1280af03ec1e7400180ae00045dc9129176502dea7d83d280af000402b8a3f17ca000402b8a3f1752000402b8a3f17a60fac000883f1bba015c05b85c307520c141f38a3f08f62f742ae8b9688f70ea418283e7065e3e74943957d07b211eca7d455d8e3a36821f5c00100ae28fc1f58be488f728fc44582f90eca0eccab743eb80ae000451f8ba9107e3774542805707d602dc0008a3f0b86222c59d8bdd270611ec9438b97288e121438e898b270a3bf46af82f90eca1f1caef86c087d720fc6ee80010612107c41a839d06be0c74445905119720054119876300fa040c309405780ae000441f8ddd0f7e2f942ae800100ae1efc05b8ba9075220fc6ee830507ce0cbc7ce8bdd27062fbc5aa94e30e32260437283eb29f62c7c1e98219081a4922372d57d1602307411a840d1b3e27d22aec3a9060a0f9c197841f28c2346223dcb5523be2c020f8d2ed10dd015e02b81f1179a07c45d18001107e37746bd8a3b054a07c42ae83b310de10341da865d0b8611ec4fc8e651b3e51b47c9455d8b8622041f6846b08e610340db865d1b0211ea0f8c0012252015e05b8ba917a6000441f8ddd17ca2cec5ee8a5127062b7c54d8bef29c635fc5cb805716aa477c58083b503e22c7c1f5c76917522854ae88863142220947314057906a107c1ce8d2f063a039c10680571df2362a05bc001107e3774a0b80b71f3a0f9c1d4820307d61d5c93590111116208ca68855d226a1b940b787af1b8e205c03f87ec8abb080c18789dd135e34b21f5c001282e20fc6ee80b71f3a080c1d4830507ce0cbc5f582df28e102de00080b7282e20fc6ee8beb0eae505c35b830f17621e6c36d83eb2b4229b445192cd158a27721f5c88b0eae0be4ad49033104102de000941717d60004a0b8ba90002505c05b8be485bf1adc3d2850111364ec4a4e424f876a44b205bc001282e2f4c2e1883f1bba02dc5aa94e317de2a6c56f938314a22cec0f88b1f049e209c8ef8eb5160256345cb41f18b860dac10c87251c861bac77e8efb01e203e44da89bb137a316c2558cd9134224644fd876b1bf6426446581f105be22fa127c001282e4e0c41f8ddd0ebe093c6dd87a507d6) (ReplayFast.packedGroup 6 0x62c6f74991948a2a3c56988cc90a728f45438acb11990006429800117d5017e01991fe8003000401e885300be26544c885f9106615fca3a49958bf220cc2bf85b50b7212cc2bf8f2d28c2384c21090388f7f20cca3a85fd0f7d264633b86751c26108400647bf94f2256c4d189651872264456c899480bf214c01e800100be19d433b87be80bf017c429c001007a15fc41994172252214c4e14a5586da3a2a4dbc3b311161d9442f47bf9a5a10849e9477b906617e4790405f800215fc01e883313ba384c0b784230842345402f46e59066042c1d1877b21b115c6218948687930bbc1148276864b0864584403d80020c941328675007a0f245b691f110fa26dc31d863d1476533c2b88a4f0eca21c4151881d0f8e31f45b243c987920c945b343c980020c9413286770cea00f44198b6d10fa1e744388a3b0c3a0a747ee878d08622b74734882b06c90c9601e87bf0ec600042fc88330afe57644318a550dca0c147d183af105e0c9468d84b317d615fc182882f006605bc130867725420034059832719d10c961d783050bf220cc2bf86b70a5e51d433a867702de003467483f1064a0f22372c03d2bb21b945f54ce9aa560f62666cbe516762e0c58f928b16a928462dc810519a51b9600087bf0bf220cc01e876310c6295437295d906ce1fbc2bf8a1117522f945288b3b17062c7c56f8b55270a2f7410c84871c4e24c46af8d6b1f4241ac47f89c694ab00043df85f9106600f43b188630dca0e5c18485f9106615fc66993a314aa4fa23dfc03d2bb21efc5f54cb79042205c16282fa8f7f000437287bf18b220cc01e95d902e232dc33a8677199926fe4df878a999b33a44ee8d2d0f8e0a1456283f10f3e14043c54c5990660c141cb8981a3f2571a3dfc03d2bb22fac372803d02e21efca69803d0f7e00040b886e51302314e5d48bdd172e12149c247bf90fa07ea372c7bf000200f437289b710fa2faa3dfc001106600f43b286e50bf2335c64187bf136e21f45e98ba916022cec5c18b550bb6104cafc906f133a0f7462986591d19314e2bf85b91e5a043c709830d199a31641648ac48dcb00f43b28d87000220cc37283ad19062fac021857f060a314c4174cb7860a15fc417826100fe01f403d805e98a72774709816f04c2345433b80591a5a0bbc13b46e5996e1b9401e87651b0e2f943b28d87175200043b28c831b0e2f4c28c87ef14a22c0459d8bdd17062d545cb8adf018612140e284130e3a37546a1906f1306154c1ef83e118a6271c3604d8790fa533a65bc03d176200043df8bea976321f482846e5800200f48f8857f0dca28445f54a57818604ea297c57f0b6a16e4259852e942317e4419942f1a251b9601e91f102e22faa28cc519170a176c57645198bae1794577421b8afe16d42dc80af0dc905c66dc8bb0807b28440b8821b007a558a10dca11043605c4000803d04ca19dc33a86591aa627ec4fe89ff1dd226844588b6916ca1464749836714ad2fe627b84f50a3615d252bc7c916b647045b08b57055e2fe228cc171007a099432c8d53142227d4000821b13f63ba46c3883316ca1f2428c8cb71b79146601e8a110436099432c81711aa62d9452b87c913ea00044fd8ee91b0e19d441988590a3254dc3c88beb13ea1adcaf48da09b7b20cc42e95e71129295e10d8001007a05c450882650cb2354c4fd8ee91b0e27d44fe89a110661f2452b8cb7a40232dc5f58da19db61e44a9b4cb7a40220cc65b4a5790663c7c42f85c1112a516452b4d8796d22d5c5b083b916ca3a4cad987c9162d086e5088171007a086cab14c7d96ae2c1c5b191d91679086e01e826518fa0004419907b112a086c5b34d7f875e34d263ec171007a099432c8d5316b227f44d08b6916c23a145ad4a1182e200f41328659000220cc2bf8c7d0bf21da46a08d3916d2354c4fc88ed126639f46bf8b6314220d9c4314d7f807a05c40008c7d0bf220cc6a08d390ed241d46bf889494232d6c5b28a53093a16ec0738a111b0351fc1a14d7f96ce1adc44d4d53a7ba513c43d4d398ed2320e1db8d3498fb320c63e4d258ebe0eb49704c83807a2d9c01e8b61007a3494132823902e219645ad8b6316d22d947478c8316ad34963af94249a332dc450a8b2899071f245ac8b63167a175c2428559243a10f410789fd12da1e4c3ca89a109a64d0c346417182e231f601e8b6c97f328845358b0715d21c941718e3f25a207142ed88bb1002486420b8fd8893f127c6464b1796b24604583449f80b234621f5cadd05fd05c601e8b67000215fc41983eb0bf2281c01e8265162e507c33b849f16c22fe431e80e502e2334a5fcc03d16ae2d6c000883307d617e401e82650cee281c24f8b1716d22d8c020865916ca1f2457481c50bb6346c24e8e6713762684344449f9066042c1d1849f23f200c258bc57f0d6e442c6694a0787423c821f5c03d04ca19640008a0707d61dbc58b83a31a692c5e5b18b6916c22d5c5ac8b070d962ba21f5c001007a099433b867510660e841f585ad2a3a127e1b0835b061601f421843eb8742000401e8a0704ca19d4419857f27d2218c11483eb093e0c0c67581112b8d127e5b18b6916ae2d6c8d08717144229ac5578b6516b22c8c57487c90bae0dfc061849e87d7042c1f54a0784ca086e33a86b70f46533201ec03d04362faa4fad5b317c2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef2357cddd00023d9c05b81cd05ee13a45f582f7008a18bc966951f0d3620ac41684bf2a06374435344e9906a0c241ce823306b912fe336866f0d4d0bde444876528c6569c02141cd8002222480887572036010c07081cd0ada0b6440c8e8f05ee081216cc7b12829073640f815785ee5052070c88907661abc00840b79bba00047b380b7185a00046ee82d9016e3d9c07082c90c5e0fc408ccac500f9045e1828eb107a605a40b794fb291d03865f5828501c23b4c56a40e1985e05a49ad807c816f04640ab8ddd00023d9c5688117060a550c07081cd086624f4317863307e202dc27441cd8106319a070c0011bba055c08c81172a863d9c56880e1039a15b42b384bf0866003464b89c2897f0fc4182816d07b218cca0a94fb05063afca4741cd860a3d9c44484bf100a10cc49e81cd103a18bc319941510170aa42744805860a22240418805034a1acc31786330c1a216c75f94d8900b05b41828d86897f18bc74f83f1192e207421982fb1d3601ea08bc0011bba3d9c56880e11112045c25f880b100a358c2198083034a1fb43598633282a183407294832bdd358e0008ddd1ece055c08c88892a8a1aaa25fc0011bba3d9c0ab811918a6000444483092a8a368435385671ac6207417d82a3053212fa6b1cf6706123a7c8e48f61135e12fe1ec8625097e358a08bc0011bba3d9c0ab811915a2314c0008f67127a222441a83092a8a368408b823306c92b46336866f1a59038608c8ddd0002222416c958901c210cc041816d15a2319e3f6807b0c5e50541f88e9a95a30c14987856d07e20f6478d829f282903860008ddd11120b64ad19589060a04640ab8f67127a07346338dd115a23e0c3ec91c9282a03849ff4c67860a276440c83f1192e1f0c8e482a9291d0b666ee80011ece055c08c82d90d572ea45ee8b9716762c7c00d8b008d4f386c83695472b6e47f400d8aa885b304646ee80011ece055c444954518a5073617d829905460f4a08ccddd00023d9c44487652b4e010c08c866d0cde34b417781cd075a219c13b8697059e207a0e6cddd00023d9c44490510eca569c08c866d0cde34b4177804302ae0b64206923f26ce0b247c2881f13b209cc34b82a910ba019c413816903990b66177866f0cda1d947b3888905b2217434b881f104230d413983578552082a16cc2ef0eca209c16c8f8513b21a9c41391b707b60a148e441198002377444487652b4e010c08c82ef06ae0eb4a97827886af377408c82ef0102000444487652b4e010c8288357247e4d9c7c28273055250521abcddd0232000444487652b4e010c7b386ab10ba0d5c0b48c67185e2faa633c00111123e14616c7db17d50d5e1ab941500aa319a1abc2ef0eca0d5a355c2ef0eca209c16c8f8513b23f04353c16900ce26bca9442d9810202141658c3507b60f4c13981691dc904660008ddd11121d94ad390511ece046418283ad10ce0b64219893d2a5e30b216cc083282a1a8c17a9586823300046ee88890eca569c02190511ece0464696941505ea3e0c15482d8823337743b280011112020c08c87ed0d4e1a8c40b881f054a5052353c16d0eca3d9c444885d0c66505441382f510320a7c4d783d8823300046ee8e9f0002377408c840d02da22243b295a720a23d9c3538827282a0a0c0e646a780023774444876510ba1a9c17a94148d4f00041abc8890d4620820e6c3d907ba2d545dc8ba916763114580411982da22243b295a720a23d9c49e8119036a07348db86a710b905c6161881e82af37740008f6702ae19bc3368d2d17d61e6c35b835682af37e46ee875700023d9c4448ec102e20214219893d0d56055c3178633282a1ef471a8f8307720a6415194c910bd1aae3ab88890c6650543de82f51f0505c60008ddd1d8205c46fc8f671d861aac3178633282a3afc71a4ad180f24c14adb80891eb6386c568906c8d57055c3ab8f6711120ee4696959710be208c413959d02d21ef451b8ee514da0f4c351931882af01143ab8f6711121834ad1885d1046209cace816926ca3cf451b81571dca29b41e9923f08660b0c355881e9d8700043ab88892b4e010c69682ef1b2618cc17787570f7a019c7c281ff186a09ca760c75700022224041808102da567442e81710fda18cc35187bd102d37e66ee87570002222441a885d0d2200046ee88890eae37e42b3862f0c6650543de882105423a3e24a89b29bf300046ee8f671b421d5c444883510a25624ad08df908524ee26fcc835127a37e26eec0011bba5732746d01b076a076430690a30ebe01126fbc3b503b257aa34dc88d076a550218ec88d22ca107c1ce869b08e20c7416094869bbb00043188ddd000218c4a0a8df70c6618745f58e7b8d6e0a0c6dd878c9ccf1834904876f10b939765d18e7b1669390e43f81fa9c730b7c35b8633282a36ec1419427079e1894a6e4e35840613a26fbc0010c6237dc6ee4dff93ba05bc49e862b0a064faa6fbc0010c6237dc5f54df9861200bc9984df7800218c435b8633282a36ec1e78283284e140c3128ad5127a51ca6f7d427050601541ec46dd8dba0aa436c4ddd97522f945ee8e8f2aa22f926e8c93d00f536f61db8f989b4305b4184842b1b0f46d4a0a4c7d810657c261cc88b0766004417c87650bfa296402195ae800300045b3803d225200045b649a3861a05bc00680b319d2) (ReplayFast.packedGroup 6 0x2f4c2e18bb8927b46845aa82cd170503ee16c95d901f62facaec80010e9624f49d8950285b3000416c808512a220a435c807f02de18ac28b8a411d42195e32b8289031e2b12520c2d912a220a4000807f02de18ac29e85411cc21ad46d985170d7220ac042808301f628ec9658ac51ec20a6c7cf8433262a26fc3a98751132b1bd4934901f1329270e59a80c315f526fe418870f069a08b41968863252617044cacd7117462e445eb84852721254616c87c5800220c444d807e85b3000416c88290d721f1423dc16f24fa3afa16cc2d912a22fac16c89950b0601ec23d499580020b64418899502da05bc271499580021d1416c80fb106218ac28b95db0cae4e7c0c6903900f6138a4a8c2d901f624f60008831123e31f4494c5831015247e164805918da1c321e6cce920710b6600082d901f60f34000486f85a21fa21e6c831113621bc1e6882d275e00bca53803100f644a40fd843310ae0d821e6c831113620bca1a863d294e0f34894929100f648fa44dc583296103ee07d95d9127a000404a95d9127a00043a5886f9062202e01880330e2120163668bea8f8b025400046d7860a31ba366c86f11022792357d38317722d545808aa1167511ee000883109c509962bf805e81f711ec07d882b00fe05bc49e91b5147503ee23d80fb00021abc5f5800104ca1abe7c080572bb511ee000847b127a025435746b1927a374429746af88f62fac49e80011062374427146ab90621d4c11587108a5f00cc9918cda89c7336c3f18d2c88f7000416c8001106228ec36b882f2952015e31d92cb147618f4517828300ad0b3632e82cc85bf218c271827685b31ae404a863b1d7d0b366d192e885931c4461a870a81f703ec49e807f01f624f46e8807d1a5909862a0853d0e15079e38685450e2103ee00087450d6a098416481e701f50b2635a8265906228ec36b94a9105d03ee0fd87a3194221b453680fb0f19098635a889a82fb22243b295a682af0e845114117807e0edc9cb4001800202dc419866b0bea09943188117111a41648b2821b132a14ba08bc001016e19ac13288330afe17d42dc84d70c6205f40ab8305022e12cc6a08c592932344c4a889c2822f045c000417d906619ac2bf85f50b72135c444929910c205f410d81430d66159c25e417d8cd615fc26b9299015e18ac44485f508f612f40be85670d65055e00080b70cd6099431888330afe17d42dc84d717522cec0ab84b317d6039c2bf8dff13ba51845aa8e13061a05bc08290392b061034674834307ba24c46b592631601055e00080b7022f19ac132857f09ae02bc315816f0c62277205bc0012b9a000405b8609022e09848f092870ec615bc1d495590cda3b1c22a815684c3000408b888d016e1824aea8261060a3e741f383a929a24bd4af68473065e53ec0ec8267aafa0f62130c001022e223431880b70c124594aea82c9084610841668d2d0cda158c3598455282a0764430886710461c5c130879104cd0b362108423111a1824a0b95ed059a19b469642cd8842108c22a85631c724ee2164c117000202dc304888d2baa21bc5f581170002223405b86092baa21bc07082c90cda34b414281cd13b90b2600080b7022e182444695d510de1aaa130c04117ca2fbc9c284790d99055e304888d0eba217441388232baa18bc9668fc107a605a4536806729c244aa08bc001016e182408b88890ec615bc433885d106a09840ab95e52b4619b47f5426182e219bc0d286b282af000405b8609022e1d8c444885d1046055c16c95d282e348fc0b8843282af3514317861f1f81045e00081570d5e045ca1080011c860b34130862f07e21f140308e9b1015098618286b113ba05bc130866d0cde34b491f82c9137e33a2166c6b72b761ac208bc6af059a055c16f811707e6526216fc157000218c45f582df192d1abe1668157000202dc3048835072e29f4aa142cd82ae0c1400080b70c121da46a084e9075a208c43387f910fe1abc5f583050d62201416882c3059a0b24138878f03fa14043e24805886605b46f794148d63509ca0a46af82ae000405b86090ed20eb4433887f17d618bc64b41578002508400080b702ae1ac440286af1c86216a402c6b102ae103400086311009216e5f28bef16aa333458f94e3126a1c9410c8d1e900b2ee45aa8b3b16023de44988cd924a91abe304803f076e4f2421980850d5d1ac60ab8001085610a43188d2d0cda2fac21584291a5a4ec46ff46af8c121da401f95a7076e41f435890a28d5724f44ee469b948233a2274c835140d055e000815700fa0c340b78d8685ef01f40e6c30d1b59055e31880e11a5a19b449e807e81c319bc6e840b7800257340008ddd111202dc0ab83051f3a0f9c1d4832f039a107c17b84e9008655f41ec94fb0eca0382274d01b0d361d9402242f79f3a080ca0a41cd87ce307423681d92af9055e05b8ddd00023d9c0e68423083e10840ab82f718a5055e00088890eae3a3402180e109d2055c16c8f8289d347f470d93052b6e02245548f5b20da03c42e480c306da00dc10c8e0c839b37740008f67016e13a404280811252073417b86aa839b0bc400088890eae07346c982cb259a4b0c1e981d7104e1ef47a8885c89d337740008f67016e1abc40282f709d2314a402c001111240443ab901b00860384ad087ed02ae364c7c192cd123e)) (q (ReplayFast.packedGroup 6 0x1cbc5ed425185e611a412882ac8da71b4c0df49ef81aa26524ecc1cf1e1126fe115870e9347070c2224995860a4fbc1f7829b07b125de0e28af682e305c45ee49578f7e428a48fc22d05fd226e2608bf8900b181c6de47bf8312077a380c6b722a10fae1f58c3513dd1bd606885988427036c1d782130c0e0ebc60381bf10c51ac6253855918411abe02a82a919111a9e30392088d3f0eb4a8c4099813206fa34ec60312ad1a6e3ae8ca48d2f129c10c837701e234848874691860e31ba2d6c7e31eb916ae25d82c8897f20c488d432798e240dc102806509290c7611683a119c23aa2178c87f10b90b7e5ac8b690e7a2c1a0fdcb5d16b62cf411a8ae8839b00cc018807d10161c3c35c87e882e32e0c58f8b9717a61b2c5804119875e184207dc3ad05bd03860c381de80eb000407080750d7203ec0b681b309f903ee00080fb0e9604640b8888b197105c6178811901f65764000874b00ea1ae441580e102e219d44ee800d08524cca0b8c67f1f8633b42a185390a8e05bc38780091d4208b417d923300aa206a08cc00101f61d2c03a882901c220c408c8327111626dc64f885f10ba0ed40b881cd0cea16b44d141cd8cfe3f0c3098231257d05c635a8829005e33b40188c870f7d051e35a8829106212dc2fc8d1b0b76218c0a380408233000407d874b00ea1ad4070883111122174304860d02e226dc64f8119097d05c6000883101c203ec3a58573111219b40b881fb001a073415f8db083f7000404a807481f703ec00080750d7203840fd8675012a0034210880483f700040fd80fb00ea1ae40708fc319da2fac6bd83ed1ec22b120fdc0fb000201d435a882b10520384335866d111a0c744f281fb0ea201146fb811b012a05bc538800d01663e7434d41fb80ea038433680fb063a223433580010d7220a4418901b03f6217c42e8d050236268c01940fb800201d407080fb0dea025419385ab0cea500c87745ab81f60bc4193807500021ae43a886b5012a1d4c4ca4327800201d4178809502de1ae441582f719d2000403a86b917d60fcc1fa8a3b1f1d0bde219800885e3000403a86b9284103ee00080750d6a1ae4415882901c220c407d82f10e02150c01992bd0cfe05bc25b85b30b5633a4059886307ba0c9c0c5836701ca0edc72e42f181f6000403a86b50d7220ac070883103f6021429c854700fe1c3c0b780091b6610cc116834d14e2217c44a886d137d07ee0fd805910de1c3a0fdc1fb257a1c3c03e82c7039907eea6b82cb05ed03ee000883101f6038203ac0e1000220c40fd80750e9657644458c9f05e219bc33b8697105a32e442f893b076a0f74348469781c20bc4337800100ea1d2c0fd86771e9e020441894350d2e1f5c8ea46978d3a01d2348c6af175113f6040807b061a0022178c0011062038403a874b0a5e07ec44582f10cfe15fc0fd800100ea1d2c445883101c214bc16482f10cfe16ac65584b71872247c64f86b109fa1efa178c52f0d2204663ef82f11b62276434f92c280eb01d4a6d80e100ea25dc33b866f000220c408c94df1a25046607080750cde19dc08c901f03f606cc0b680010d9a06c432c8c4100f60c3405980b517de2ee45cb8bd30b16189e69b8e828233038403a867703f606cc0b6897700021b3460e866f0362196403d830d016624eca8f80b503160394ae88db30a3a4a4c24e8ba9177225446cd407583f6038403a81190b0615fc67686270afe160c4168001106219b44468697063a27943a28751275e00b46fb86a71f3a0f9c3e2d4fb07b1046600080e103f601d489487c511361d1408c8d2d22521d142a38f81287e3c2a44dc8310a5e0b2433f85ab28651f1600086d7225220c4335866d0d2e1d4c3a287510232011456e8e690d4e4cac6fb46978cda247c164866d0d2e1a4203ac1fb01c200044188beb0d9a107c210807529ae150c8c7852e83f7000441880e103f61d2c29795d912521b5c3e287d720b60b64672816915a2226a616cb8308262d52550c5a11689226e48f869725791f160fd869dabb22faa2aecb3b24b22e0a27ec4fd039914be2a185470e1507ee00088310d3a226c07081fb0afe529c7218cec83f71a743e281fb000220c444d807a83f70004418882f1136038429789771c8607ec33f88550ab925de00088311136529a297c8310a5d1a7690d80010dae1f14070869d0e8a2fac08c8d2d02da2a8403d411989f60a144bb81188d3b1a743e280e1000220c45f58c2d0cfe0b2448f8e13006530b600086d701c220c40b68ad190162a860d881b32aed1ac633f93090591002600483da8d3b00043e280e1106219bc164891f0d222fac34bc285039a00ca348c66f001a202a32bc2c505821c322b9c6970d3a217227ec2c705961c3207dc6910d2a2172070c0fb0c62000455e80e088f7054c02040e181f618c400080e108f62faa271d4cb0b1111ee3f0943f2829038600080e101f650843eb941505b30a0c3d0878881c30384a1080fa81c303ec318921b00020b643a880fb0c6220c431794150ae603842718e9b001a015427d40e1a82a018400086d70c620204070807b2072069418680e51096183435942d981f618c4000883105b2247c35842d9800220c449493c281f7000416c95d901f620a435c809502de11ec3158ea1010a13f432b4a7d8e0e206a4a8c951175129060318f8c92a3) (ReplayFast.packedGroup 6 0x94410586b50062114603387b71db9094603081ff24e213cc38187070a35040e01f83b121b6040417c9357195e2b740e7810305520a6c15381ff04a211cc9e488850c0a49c4228870709b6314a228c4f3101e114482d8bea88a3208c9d34103807e040417c83b126ae32bc0818067006300c41d880cd2071040e03180650ad6082c24787bd14fa13ca080c3b1007e040464781030eaa436c61a806708a20be49ab852315ba073c0aa80cf21c9148e2b590cb0fba148c40d4451a0f618142288c8f186a019c0808103007e0ec43aa90db0c1633fc18380cf207200348588f3b096a432c721852320ae09dc85483e70242430401f81030eaa0ec486d8cff019e40e4006845120cd42a61d88cff019e0c1c197505788c60cba67fc45113b930d6081875521510ca672383288207040c228ce4707620ca669e83070b0d040e1d88103016a277418390b2820741ec2fd86050c16183c2e083b1007e040c24e8451215a30d417c8c79041a2fc41948be50e362f72194c329108130d65fb8ba917e22ee45e98ea313be36649c185a088a3438408143299afa2f92081cc8f065230d408180cf00fd040e6478329186a021483d86050c16183c2e08101076200fc8568f3b0206442c82b910519fe0c0c228832e991f04041d880d703aa3cea194c101076200fc19487612b620c0c2138c8f254d0ca6080803f0762073c0aa808120f61814305860f0b82040c8858caf220a0ca421389d8a217040c16a82f917ee2ea45f88bd31d462f944f38d231dd211e42798bef0a96538c4005105876200fc7294c35a0f61814305860f076200fc4ee80cf001a42b484982ed0206003413b8c35058e44142b5881b0a4613ca882ce4317d614943c550e587620be40188c78a1c3033c01950c18f162faa854c1fd05e632ba83dd07b007e0ec4080815b019e277283dc03f076204040ad8e47819e161a6a0c78f16cd146e9488b668203186c080413d8a4a193a081c05d178d0406a30813d0202040c3b4805d27322f1a09ec10102061da402e90c1076200fc28d90a3023a04f41838d3d178d16c672388408a3743041d881cf28c23dda081d0c10762040c0e78f7701ae04240808107007e020c83e911503fa147403341038202430407383b1007e51847bb90570a3642b40ec81d51a8216c473484b30a6e00bc27c8307020634f488a823703fa09dc03382f9091a42a22d8d0c10a36415c08083b1007e0bb413b822920f604142d885b300bd040686083b1007e1d5486d81011cd212d4a30851aa1b708ac17682768203040403d50cb896a157c27950c1827e0ec401783071a7a42ce81f832ea1634d642478cdca15b4f3c3b095b0a1532fdc5dc8ba917a62fc495989df214b36647024469810a0204176827700b211a228dc3b1007e3ddc27b84f503aa146c849d2e5268e019a83dc237010a1302833c7e117d5415e1d88827123a34f481fc3e716d940e608081cf1e7540de35a87470db140ce29d85470d653fe63ae8603253d037606e83af0c0e06240af4feb9306336461e899b09a64d0c3474fdd87fa22044384fcd90fe21c43228dc29f974b3c3804e0f9062383a7e1c6b70f4650947e185450df21fac057945c9f871adc3c38789015e145441b87490dbe29b4019858126a13ef62f88c0e9f731adc6dd86df040647cc28b80669f6318dc5af4f738d6a3dca7d7d1a11f2717645d14195818a05e46314193832a064c1a14f8d86f621127c5c5e715f53e1655a8b9099a34fb4668921c9ec31e847d788189ebb080c36d4e359cd22b7471a4f51a47a46cc28893ca9e9f1d248d748fb96120e3c575421585c6085447d84489e8311e438b86e09e7f1ba466593ec9e7b1d4c71943c582da0f123d8c7b110353cd635a87430e153cce1f98305065d346668c8b429e5f11e42c84f1b89ca2bbc2ec8af49e13003402f4ed38f963b4a77ec21904953be634288009de72d141b78b2a9de32d441b78b369db738447784ed585360a2232dc4ab0cb534ae6888d2b0ffa1fec91e8dce9da708843754ec7845a4cf22d2c02b004e169453d465b8cb61682761c02b004e455453d4ec18e721cec5854ebf890a348a6c3cebf17da361c5ec4ebf9f7a45c458e4e9f95a22fb4603cbd90e662e4a568cc0715a22e5274dcba116e22d0c5cf871b27d93a3e5ad85d916c13a3635a90e09cc32c9c74b8b309cbb2d6c5b08b631d2e2d62603c72d180d317e51b81ff00cd197e32f8c5e9c87398499c4e3985c6439271acaa919d641b26ffcb691d222d926fcc367264e3f92369c7a319421b4c36f4df7960e4f349034c5996c2170c5ae44a38ab2128c7108c590d1926fe3aa89be9bdf37a45ec44eb89d62e92638cc71171e1ce45f04ddd97962e745c5953d175936b609c8a9e943700fc50d4da3807e09ca6d0c74d00b9366e1cf803f07910bbe553915915450b4e17782d29b2700fc83e4d878e6a2c6a6bdc05525590ef61de827097ff2ffc5fd8b389ae3516c8528ae49ac73c642344d4583fe09c269bc7470d6a1b72690c3b11f15347e1b78b4c837706ec7ec4ced8a1a1a1a672cb370e5a2cc2652c2d9256d3226101906685631564a3580bd26be418c37482b1117e12944654c7d975a55845e44c718e421c9c5c94c678e361c9c5c64c59837a373a629c2f504f20aa440d4c39997e134a610d2d91089301e39c8b8c95a3))) (q (q (ReplayFast.packedGroup 6 0x20c040907d102a08dc63c50a996aa2cec5c18369163e419c491885b0ec62f1c2bd8beb06361c0487e49638b962e5c2e086830ea23ff4418889512c62faa833cb8316aa333c61392e90aba33345f587c7041a1d4441890cc9aa32ee434187f90b8225449fd8bf10b962e5c81c8d51076e419c2cc90778af62f1a833c6830b82172c5cb903908f212449c28ffd20af2db444a9049978e2fac95b86b90fae0b626a8ca911aa211e42489385007e3ddc0ad81a312ad354654885991aa2209401f8a812be6526281cc9dd075e036c18386f5239a0cc4290818f2afd40562f984b70b793fa61ba90889f6f0c0c9534f33906e16cc0d882c89e0316145ac807517113aae060858a9d4b20cc75246538bde0ebc06e80db0ca6056c0af888120ed03861d783031d5643640d280e09c6715642428d4316be02d47994e0fa6364c0a700c8310d6a405c93a8710901708b43a488370d6a43bc4054db187fa1eb444288709b031484199940f0b2e193a6a9d07d01063f6c0edc6b30312076a658c833106218243ae856f11125794af6808507523e8c987854509ed327e41a83a11f312af644686092ba9194e41980dd04264d04290865294e30c1406a857d14e2166430b852100c2194a538ca711cb12a66a998b7c949f440c3c342e99c1e0ba43e249638066416a36bd2bf1cd10ba670782e917a61b5c8a485ef24461d2c4188e0f193e1fe65dc896316011b5e3fc8e0f0dae2f1a4b1cb83241e2d5236bc1231c1e2db454c857b012a1b5a494c57b18dd1fe63a58e0f06062af418e47c5978e01d45b646bb905224a2348c075178d03a601b81c511da24cc4b6813904221344832904901d211d47f4432182460c8403a8bc7060a21f41f98871149e503c0c187c486432db4aad8b5e85d320c43a588891c66327c174885d0c120c8434844bb87b20f4c0d5923e864312ec978808506411a463a5883120b61a4234fcfb717551a4664d8bea8caf2d1c2098b7486431f7498742f78f36079e3d68bea82471ad43a5883110160c1c3fc82f70d22562442e832103ce180c30484d5202a048a0f3d2f10976195c11881e6824720c43a586b510160c1c3fc86912b120c8442e825d05ee184c26a81228caf195c6d843218d6a0c8479a469190fa1d2c35a883110160c1c90d882e85ef1d2c35a88311016160434842e9911217d442e41ad8eca335a08acedd097a020c7b5410fa36a38041ea40df8bde15e441990a910fe0ba44318c8319ae0e840878cb1022a192431b886d01be20ac35c84970b325184a268d55097219f449d8b6681bf17bc2bc8833105e125c2cc80a501bd045617490a9021e1ad462388691ee1043e2f7883305d2218c1d08c832152220408a81ad09223b7404b8579188e21b443481ff0db63284669882b021e2d9c67482f6835b0ba48548c4710d2258a08ac5ef10660ba443183a119ae320c8548881207215e408a85990c6e037c3248c4721fe0284052944d1aaa20bc24e91030cb21aec9d48d52822b0ba464188330bde335c34f90a910fe123408a8c951aaa12cc31b867d085a06b45af92cb094a0f526a9cd5313f239f455ccb6916c6294c5b241158c6e0ba464188330bde335c43183a106ce42a481c864b0d3e123408a88332156025c44080671572043c055800d1b0221b46748362957317bc2bc8ab89b0302ac8da8b5e822b039c43f88810cb206c408a867d010a21b42198f011aa627e44998d8116791a7e2f7906685d31d7c1748c470bde15e441990570b76041434f50b3a5462dfc59b8a1516a1415e03285ef0af220cc46a86f519a51a7e2bc8cd285d31d4c85488570ed221fc81c85ef0af220cc82b8f270c6e311c43688690d3e515441582e91aaa16ec7e380af27390ba682b8c470ea617bc3b48f272152215c4369455105607f4a3b857900861a7c7da888120723734040823704de0ba45b350ada8aa019a82bc75f0ed2415a76ec5ef0af220cc76e50a98bde20cc34e904710c21a9c3af8753075a419e79390578c92125a81cc76510fa411a793c5791066166406f80a11dbb462c6aa4cb19e4e32c44b7810f0c6e19f47ed854704b24bca37ac6070afa1bd26a8c60702be056c0c491ec9a831e4c8f24cff8f5630ea657c20300cd305e1168c9c894b0c3481344a18942129460b490591163542146c475095908ee36187fd24720a3411d8904991f14645c585df15e930d633892ee94fb21c41fa8c3a8e13015496a470790621d4c42f47058d721d4c18e451ba09608b4792875302920bfa128d5cb2b7d00c601f83b121b60944302860b0061094627b93c9260d00c6128803f0762436c0808031089e2b740e7851b05e632bc15384728a3700fc1d890db020200c42278add0846146c381c6b916cd146e0808031007e0ec486d844f15ba108c14381030a361c243828e431a81146e0808031007e0ec486d844f15ba06bc0e78155031a038c05391be889f09dc13a82f3041500c6ae58523007e0ec486d8031257a108c28d4031ab96148c01f825102060ec486d886f0e0613cc2478067006209dc227851b194e531a018c03115b91c0e29183b1007e1c1c636827708460bcc28d45238d6a3624605842718d9146e01f83b121b610d40e781af02aa01ec0668067091e40dc6dd8b6684a3040c01f83b121b6040422d8277195e2b749e484230c1e182c30289b91122) (ReplayFast.packedGroup 6 0x1f963e494ba8abb1c74006855d12a5174e2c38d2c8ae7180c48244e98c1215ca08bc00d0ba6045a0d6cff91501045e0d685c1001a00b453c84e9260a17142e495b71c36045caaa81190fc9045e006802d006617040d68a7909d24c142e1919f0b8a56dc2b9800f0b92386c08b8367076a0e8c1d783b700f23d6c554906d05c6203c3ae875112ca02240fa8219048a24446af8d6b1cf1203e0d6800d14f213a498285c91c360e8c1db802d006617042e295b71a3638043f2c0011fed15ce3b191ba89d3170400681ad1066481466941ad835a48142b941ada6aa13a400681ad001e045c2e080331cd215cc796937119a6196404487eb0f92003442189df199e25544a993b911b621ea38ec00d0ba7409c6964573a6aa4c1400685c714f248b47d544e98b820034019802d1cd20d9c274807906ea0e041c689ed1552386ca21815b260a036c9ef44e986ce17040068033005a39a4274895b0ae6510c7ad837b06de386c554815b1ad2040406d93e28ae71704006802d1cd24c147d585d51ad2386a274c3670b820034019802d1cd20e3c1bc8e1b13da0574a2181d91f5506b69aa800d006639a40d68a790bb2171c2ee919f260a56dca798ff6835b4d542e0800d006639a40d68ccd0af24dc20d6c99926aa06b400695b70bc6467ca4485c1214e3cb20d6d3550b820034019802d15ba13d427b856f233e3eac2ec85e71e5a1f9453c8e1b011212442bc8fbd0359045e2e0800d006600b438b880f0112045c9aa871b0e4e1c844d44117901e022438b85c1001a00cc0168e690ba6003c38c87230e4a551cadb895b17f213d427b84e90922349453c81171c36172498288330ae63cb22e9c7170b820034019802d1cd2174cadb871d1a36272c4198c949397174cadb85c1001a00cc01687170e3a346c407808912ca1c7c4ad84e9002213dc2b7919f260a20542e78e1a8e3b174cadb85c1001a00cc38b802d09ee15bc8cf84f5101e39a4248800114f219f42e185bd2609174e40780890e2e1704006802d0e561c744ad9547193e56944e58833260a172c2e9919f02fa386a4e5c5c1193e00446de90751c3622242f2919e901f1c5c2e0800d006600b456e870f0fca4c1456289cb1062217467d8889101e467c27b85cb2b6d33ee4188717001a0732562c00d15ba00cc2e087170fca4c140169489199a171c27a800f14f21cb424895468fcb1f9441b871093534efcaa395b709ea13dc248856f14f217648cf4985801a00b456e884510820d9c38b898500f22b141c583810112256c554871b04ea0804aa3498590821c5c1b3800d005a2b744c2808918061ca49df8cfb12b5261638b8367001a00b47348add1a9e256c9ab8275001e26a44c28aa906de3c944f64d4f801a40a41bc8aa913da20e4a224ccd801a00cc01694891f5615bc3a684f6958b00344228c0507160e044f688391c6929c60068955086627740f68952933301747fb4951904600344ee895512a2258e03082832521254600689dd1476254a493c8851f0d236e4138823081a060414188db00ce14043c387a91a59236e413840d00c607b469642eb8d0619fc006803305d646942aec07512a90bae00686830cfe01e47ad84130cb24d541ba82eb14f242244ef8ccf238221ec2ae87f98cf61f2441b80888abb4ee400689dd0933549c9df42eb801a353a0d6c67d035a125c31a8498835b4d5400689650e363d6c0d6884310824fcc1bc836f06f617044ad8aa920f6386a0d6d355001a259438d847913c2357c360879127722554a918d2c82e30eb417440e988260d0c43d80e70cb23cfc24e85bc81931f145e987f916aa03244cc89630dc62c7c2cd8b8316020dcc2098bd3153629445f7889525a2411c8428cab12961c5c5cb81710bca156433080e881932f4c3fc883301920eb40d693a4819303245e987f910662e0c5aa841316762db483a889512c60bac4998a1501ce2fac3ab85790e023b72175cb3b10662c045aa841312963e441ee8bc717d62b1453840c981922f94418875320ae2172064cbdd17a61b8c1758833177225440648b9709b2236c5f744d9894e449452942eb85d60edc90488630eca2252175cb8317a62c043fc81c516da15741068bc717d615e45ee86e316aa2cec5c1836908262b1453883dd14824ac4222894b1356249c4998319142a02d407385990c7216ec76e82eb09b2019c1518272958b10b433b8dd094e315e45388ccd1a5a0a145628cd2999b150c259821a8abb2e0c5aa8b3b17a61fe45b68b0108261574499894b1f220f745e38beb13ba2b147098285085a10ca538c5b50b7619dc33a80971cd23734674499997ca2f4c3fc85ef10662c045aa8b83163e08644cc8b3b0772333442d8863126a1c5c3b187571a2e2e5c5ee803726c126665f28b55163e08645e987f90bde20cc2bc8b83160207141b9841317d62db41a083051266344c4a589dd088a0f745384963a0922db24abc5ff127b1fe45e948db894e1a0c4118bc717d62db449e92b70f8e0b62064c7f90c0e254408f8bb90d0640e40648f43112a1da440a40c997ca161432e8b8316aa2b7c54d9067215233344cc9131126e24cc46889f921a64ba41a580c90a66236c32f8c14902b181c01f8f43076e20524a8c7f917721a0c2e0895127f6172c5f88b972072354405a80d112c642a401f87691e860edc44a881592ae)) (q (ReplayFast.packedGroup 6 0x185a133c30504e609941cb832f04ce2ac214bd20f168d09ce18280d51cb20cbc30b839700ca0aa414d8995097605ac21980850a0a1e2c5e0426797760c145798bbf241e2d1c1cb835926060cb419794fb04cd09b65d5826597762d1c9078af2839b21ec3e48bc2838307040e681ed8c6e01d20e0c3f310e214940118305038236bc03391b101464aba0e0c061038107361f988710a4a008c18288b3053e019c0e0c18d0c2d05ce18283f3075e0cbc067814580fe01f403d855c81c70c141f980e2822f2e6c8438baa80bf220402f8b7481c705cc791405f910218dc02f40899fb62fe202fc07516e9008e1f98871194e1edc3dc81832269003e0e285e50d1d0036696800d00be01e42c38aa9004641b4007896503ea15749aa8735022e40a44f08d6b1abe0e144a28a03005b33dc3618ebd063605ec14b826c801f4ee4006827301120254011906d0aba4d5402f80790b0e2aa40168e6912aa0fb44938ca7001e1cec4a980570c6e18f422b845d14f2038c0aa8de11c35017e1398089001a00cc56e843727721ae40a295470f46017c3e386a119b61e24219882712a61b4c0e681ed1371017e2ae9355004641b41c5849913be333c21b800d0382017c1754145a772003456e8e6904e6022421a855d26aa008c836838b093227ac45889df199e279c77489e119b210dc08b894514061cd42e995b7246a29e413281c10cb2017c4a9919f202a4c149188665028a1f5c0078e3f235a3d44460855a828b070402f919f04e6022435c814484cb0034139808927721ae456e843700661f1c35082648ba700342e9923514f1174e2ae9355004641b41c591cf093315749aa8117108910d64aa840d082627b47e7883906c909ce0068e6915ba1b8c2e9867b13da126420689551f9e0d944a9871d00be467c4ee82730fd610d238ec71d0aba4d54011906d0ba601e41c58729022e21244ef8ccf038234b238ec8750933003433d89ed0aba4d54011906d0ba601e41c58729022e21244ef8ccf277227744a989550e3a4c1441d857f1e12196443d87c909311c762ae9355004641b42e9807907161ca408b884913be36644f38c5b001a1c7453c87a92a7a21cc69347a9801a1c7453c802320da15749aa87290ba601e41c581171092279c62d871312a627744ef8ccf13d226844f08cd9128a280c4e5919f0cba21ec3e4880d0dcf33b42c4467b8aba4d54011906d0ba601e41c58729022e21244ef8c2724e5174e011906d0aba4d543948117001a27742c38aa9070a211c4f389df18b6309c2e98f5b1d0e21d462645d3801a254c9dc89dd12aa18eca9045718f461adc88944638432279c62d87290dd5116e3a486b50e21111e67f8a7c8047008c696443591b64ee2011c00d00460bae736919e84e73d9c4aa426599b6209c4a98a71039b1ea4a854145801a25544b19414804715749aa8117130a07343e3800d1a5a47044a993b9086a277c61381cd10ea008c03c855d26aa05141ba8341066e4ee4006895304e6366408b803315ba19ec9df844701121b9c17585a104ca4c120a2d3b9001a254c0e688750aba008c03c8273238234b44f588b113d226843e3811700662b744f68fcf0d42022402e87c9277e1e7421a95c706ce0e7c70d81c50892051434644359046258c51d427390e60736696802300be15749aa8079022e07044fc8d4d180a15749aa802300f2045c7348add001a27b40e685711f9e3c941b080891076387c982954719de2aa41f995ac839b15749aa81171c2d070603c800d238221ec206841312a64ee47e7914480bf003432c865d260a254c2bf8f09104e20ec21989dd12aa45149dc4023801a174c2ae9355001a2aa4011836f086a27b2011c00d1396467c2ae9355022e21144ef8ccf086a3d6c011895313d226844f38ee900662b7422d93b904e6111c35c805f260a03c44c4405f801a003c21a8f5b1396467c21b8239022e25145018add0afe20dc64e805f039a56dc32c87170e9235842ac909912ca0704a35880120c6227a139c55d26aa045c42289e11ad6003402e89dd14760bcc31b827314f1116e21a8f5b001a254c43a855d26aa045c42289df184e0034628930513ba28fc3fc800e80472aa42ae9355022e211421a8f5b001a27846b5802d1cd22b7470d802307620f7418b831903d202d4137846302a910d6006925728f5008e00689dd08b6386c1d88aa912a600b456e802312aa0f4c5628a3a8047272c8cf855d26aa045c42289e91342277c61380230cc6064c3444023866e10d4206800d12a6272c8cf855d26aa045c42289df199e4ee4011887b0cb21974982857f00be28ec411883712c628fc3f54023a77215749aa8117108a277c61383411c360ec400689531b3227846b58945005a008c56e87c710e63d5c6698073199a27342d086e70faa254433d4cd3801a00b456e87d10f9a02249ab93be999b3d5c1a0834304723fbc4678003013a242c18d822503d21b8c02e8274958b0bcc14d826e88b7386c1d8800d12a615749aa8117108a27846b5882b08b6337c00689dd00ae4ee222dc55d26aa00340168add13ba4ee48138d8514f2116c139826f00ba1d543a481e92b6e2ad44b249cb801a36fa4d4c56f0ece13da4ccc8d113d2387a4adc2f90ece3bd2223c74f088d09ce006802d15ba09dc1398367074a0ec40f48aa91d16386a407c6370001) (ReplayFast.packedGroup 6 0x280c7a189dd203e3d0c4ee8bbb17122ac456284850b1225f466c8d99133630146f18bbe980b3a145da4ac5975e2f6475a8bd495631d7c505c2551781280e4f680ef130a01d4326805f140625645dd8af3165a2f0c8268cd9133639446c74a0393da03bc4c280750c9a017c9ba8a0314162bca53ccd5f19b2573a505ca0b165639445b94a71885e21c2505d1df1d722c92501cb2f175a2bd48dc8c3f046927ee03a864d0e0e0edc4f680ef130a017c4f7cb2d16ea2eec7288af293db01d45cd40ef80ea03bc5cd49dd9066482a4e6c559001d03be03a864d130a017c077498992b220cc2e09209191d03be7f0895910662cb45ba8bbb1712175c0779051200621445e18af326ee2ef2077cbbb0cc619845ba8833168e195c1b480ef1786564c579906f07ba21c4135c79d178103be32b89591712175c5ba8a7f158628d42ac826b076e2bcc06181c520de003c6a183e1134a1204077495990662562135cb890bae2dd441988611e0a17f45de826b15e5261603a864d00be31041d983ed1f3e22043c8852525da2794327840d083e062423982d505f22efc5968bbb17862d1c3e489851fc21dec4198b891e0a083c5de498597861f240e689fb1dd202f45c4877b1e862eac349d1df15e507c6966888103e1160631c80008afb0f54a70818300cd07761f683d2830f061c0ee43eb85fe02041f5444d8afa01ea165d3711e664f1a129c6db0db2080c24980668143502405081118b0201ea050d409106e26242e085bb014200ba054cf1b288102864c282530eaa502441b85c1131216ec08880a9060e0b2c41b85bb00824f1c0d880a1139a0c1c4e58333040e019424d84f10a721a4c2ba42cb906e4f1c2dd81b1139620dc41795490d720f042268c1d16cd094e2e08989281220dc4c293c70b7606c405089cd01520c1c4e5852f1a361ae402089dd04a60b2a4eec989281220dc4c285c1278e16ec0d889cb1a36010429786b9014227340548307213a0964165d2f30a8e003443782cb07b62d9a4e6c9cb0e9a185c2978d1b0e1e010412c8253269d272e35a87470a5f14bc16449a9905a37624c4d409096e26169808aff174e177c5ca484d909a2ef24bfc827065925d63f089658fc600324aac4230019254e183807a8ff31fe442049518066163c4258058928b04945b3426384c611ca46dce471a7922f63cf832e9167160c03d484f8b7e16e425b8618909b1cb45e1484b836625fa406cfd127ce2112405c8811a0901f641c9313261501ee03d807c8ff32b4460347a9874a3f5c97290ac80fb01fc03e800c8f3f0c145af47818fae1ae43cf881b0a261e1a2b6c79f0ada205a237d2cd084611ba38ec1d90c163482368c839045a1d3c2c3467b83ea0dac7458cd523b519963b2860720a2010c72946178fbe1f7400645d39a2a140c0c187e10d723e0453a9161145e3c2a2c3c6b9231915865de8731162115765cf872d17490ef66d183bc8ab70e5486c45498c1600fc4d441e18f5a4a220d3c03f211a042c73881a703c112ee41b8ec7101608b46058c6d035e515c1b0449f8e66114a24cc02700520d145334435876234ca216c5cd0d110bae3b08d94853f29f4139c6470f6d09b639e8d17187a39347ba84ce84cf0ea4132c88d10cd095635b87a303831b64290824683231fcc22541738bea0bc20a2c00116bd045e3238dae81630ea4673405f87e60c140e0887f110221f40a282670dc602c4139805f0afa035414f832f0c2e0e5c7d1885710b201942cc89ef092e05ac44d80d3810a10ca02fc0b104e6070402f82670dc607b40a2888110fe05cc18283f3085a02d4abe80a701a602841ec8ce9093210d403385170a3a06444178781022e0954219808312764d342dc85f9097909561f98173038221fc43e814503da099c058805f085a02d405380a12afa1264069830507b210d403385170a3a1b8c0c8882f0f02045c1cb8c8d2a860cb412a8cd70ef617045dd8bc315e62e6c5de8b89038a38ca119c48515d9045e7f0867926ea2eac13288bd093e152424e85a11316336408b8bba832320d4419826c8163099c37181ed028a070443e888110fe05cc18283f303220bac02084bb016233a475884990f461adc1198d13286a212c426855a8467064411980a7015a0cbc646885710b2156e21986d90106226c6dc40b183da0bac25d81c110fe05cc13386e31fc20fcc18281910082051443e888102ca028c058832f072e215c42c884f0c9e147429084f91a262e8c2b08be713f227f46cf89a112ea377225dc17307e60c140c8804105d607b40a281c110fe20cc2c0882f1a2612640b280a901460cbc120885710b21b44327851d09f2462224cc3f3063644d2133c1ed028a0c1413388330b0220bc24c86b5177d12661338833060a05142c0882f03da070443f817307e60a7c216957d01a610d489a86b9177d10d6032864e885b07b40e0887f060a0fcc30b831b80ca0184327429f84e605142c0883303da0704440887f060a0fcc06a8e590bde037c216949129f610cc1ec80850152282a133c1ed175607040f6888104ce0bac14f8b7485d705141f98e590406311a14fc3f3060a05cc0e0887f028a07b4133829f065a0cbc101957d014e44d4689883504c90a7e0b981c110fe07b41cb826484cf070443f81ed028a22040b983f300be099c139c145060a0fcc69880a327fe)))) (q (q (q (ReplayFast.packedGroup 6 0x117e6cc9266887328ac0e08bbd0872091c3a58a2b177d10e643e81c1048e1d943a587631156131422f8a6f15662c2459f8b57087226cca88445f88be131449a8a2b168d24d612387651d6628ac12387650826313458844c594562cb222fca2b165a21f40e082470e2e1d943a587631156117c49a8c5b1a2e24c46af8b09167e086488781f506d61314124445f926235ac6af887d0382091c3b2874b0ec622ac7598c29160a117c6188fa0985328ac12387650e2e2c44585c93518b6345c4988d5f0432443c0fa9361098b131486b48ab971a2c9c5858b6f16822e3c0fa836b0432104c71388ab12621e446b58e3b10e12a265af8a2b848e1d2c40749f18d462d1a4d9c87d10a230a2351cbbd17122c445968af30cf62e6a273c0b300f509ae1448a2a821b2274588402f821a00ba123c24704bf1ed451d826a848f21f4438824700ca191431d86490a3a097c02f863b16bd097e43e825f09b73e7c5af425f831e32dc0778406848f091c43e887114864b2c12f84bf8c622d7a12fc25f16bd117e5908b4b15122c1212fc8310c6e00f2123c87d10e2063c42e824700ce290c96582a310421a8cadc860309b633ec01e905b16cd091e43e885f031e0194ab586450c92147422f8cb701de27c420341c190fa1d5c3d682470382208c42f8871031e0a8c22f80670a4214744d9825f196d07063d6875710fa0702123c7ad0eae21f441082470f5a1d5c43e88211046217443886a32ad6063cadc806709ce0a9c4d942479b8e091a165c5f90ea212dc25f8547059505fe18283f304820f64051817f01c535460ec888f08e533ce41b830324ee042c6428cf291471d64451457d8a4a01542be4d439fca3f8c6a18b11160e0c2458f91451631353e88f8d791ac1350e20f8b06846708cc5774d398d723bda369c6b7129e1b4c6c043ab8756539a0ddc68903761a1a495c92b1c1134d61e789630a82285a09ec13d10e129c62028a709a67045c02a8fcc9a5b19745954c3f90fe569a2b8c571187d349e1da925c9a4b1adc7db4d1b8d6a0eb41008f4f04f20a9410091e6811302245fc85b50b7a020c94d453b8bf21d7474a84b721ea14ec5fc4261ab2a098450b486b8d6a08047a787b710d6539a139c87f1f9a09cc20287b699ff1e747ee4cfba04221c2673c1111c11337e3f793e309d64a0a66dc0d7072a0cba005c0230f46329c005818f1f7109ce139887099af1ee47ae4cd58d6a20c442f83b920e60c9a669d57d065d1cf639e9180999b151c33f4caf91023432647ccaf065931ae4468d0498a31adc3cd901c85fb11b423982c305f930fe35b87a3194e063c03382a72255306e35c8745284a32843d1805f0db214540779110980f1d4c64145718a2e14842b84c0599d20c36186807a97630e7c9924b8b8d6e1b6436d959514da2b1650b85410f112ac643188610ec62252065c139027602740654a618fb21f6c0064a0b86fa0c52503c1111ee5034e04180d2940720c4805489d86d622aa23ec89d08fa30ca4fdc767077920b63ce87db0ef21f643bb800d035606cc02a89fb14060d8c1ec882d0c562f1a501c42316d922ae7d088ab189927fe18283d893f710ac5b649f7905227be3c485410f1927b63f08f8893130e646974985885244da4acc2e30e620912428c649259510c630383af01b6056a07dc2e9023220c43b4830326064c2c116909d035e07f4218924f05a203ec387464d98363c9211dc7192ae61e5411d4131861a4742077c0750c9a017c5968075177627b409880750c9a03bc43e898500be21444f78bc315e6030c5ba837f038a176c53f8a350cc620cc4ac8b890bf2281c5a3865720de0f841ef858b130e3364458899b0332563a4acc9cd2bf22672428c9ed026220cc03a864d01de21f44c28239076e34e42fe8d351f32412c38b8bbd16ea2f0c5c48bbf0f92175c2ac8485041e1e5428dc7931fd61622098c0750c9a261402f8131173610ce7f089ee826301d4326805f02622cb20abc3d907a606ac219413180ea1934077887d130a04c441a830902ae55ec5cd851b10a201d432680ef10fa2f0a28dc3b70a3521467f08bbf17562eec75a8b88826301d45cd807502622d1a349c517220504c603a898501de193443e8bbb076e3f844348a3515862dd45e18bab17820da471785c3082604c466c8d6b1bae11e434989f913fa27fc4998d9f134222c42d08c7f1d0637ec3438f450a5257fc98f84ae8d270edc209813119b207345df87530c221ae436c8b89189e2ef2098cbc3133627dc74181cd171218445df40ef80ea2eec4f680750c9a017c4c280ef10a225645d88989168e01d4326805f13f61a4c0988b2a8d2701d4326805f0d26483c572469380ea1a4a4fdcb73164a2cfc8ef8aea931327b403a864d00be2614077885112b21d941db8f430e0e2e245d58bbf14c2282c5de4959973627744f7485180ea27ec42883a1168d214650180750c9a21444ee89ed1312256441980ef130a017c7828bbd1e022cb42428af316ea030c0e28c6b0b21280e03a8bba90a327ec4f680ef14062d245d69007074221445c58707179229845e54a0393f627b4077898500ea193402f8ab1140620c43a9870710ba0edc3094ab19e86401c5738b3f164247d45a24a0380ea2efc03a89fb13da03bc5c48bab14c23ad45628b5110a320d442849fb93da03bc03a864d13f6) (ReplayFast.packedGroup 6 0x1b8403282049bbb1f243928ddc8d373fe434d4e33a41e386e6e68b609c2f17bc78f470980f64f3a038c70900e1384e00d8b6c9c03181c4314df996be50040004ddd86fa475a6ecc1d9073611c26e6c4bf16d903a63e480e89b7f50045af4dbb9b32197a6dbc22d10720c2c1b242b58ab2388c401913b056a232a6d1c5d70e5e12143ca82e1248a274c7104821822249dc66d82291b811ed617c856f0ece20843ce87ad0f6a307a6c7c1ff18750eae51b83fb0755361633981092029360605a84e69af31e540fb8c249ae7198c84a4d618e92148c8624d4f873e343e2fd81a688fb1b0c36081ef08f933fe39882e31c06384476d88cb1a823bb267dcb4b0e5a2d4266dc5f721190ac638d82b0842b0dc410a423b80a208ea66ac7192b09038601980e0902b4a1c40a40fba5b603ea355c3690d552c2e39b8b0a996f178c6a747f9907e1fe264bc9532a9131fe2f18d608cb7170c32d4bfb9bf22fea27ec16b09f922ee2ed88ba98db1c64ab94c358606336a190c171064130a638c8ed2982704449d14985861226122adc3030ab50356894887c80f7035403d416582ca01ea0b5c16b00f50336066807a81a3034403d40cf819e01ea052c0a500f5029e053807a8147028c03d430b861601ea056c0ad00f5026e04d807a923b2c8c5b28b0716ae2da48188d4925691e9e60688430e522c6a3d2c03f18251df605a8d228ef30c3468945ad9f6601ea2c1c7a300fe2f1a218c7c91d0d0f36239843108d90d462d6807682d31f240b48bd2856f2f4c5f294e302d32ee45cb91251dcd059e0b3807a8167171c6db907e80ff01fc3d18b6c80ff1e9c03f92b700e901feadd82b70f461e6c1a88dbb0f4e1e945f78bd317e201fc95b8ba880ff2a6c59d8a510cb205d42ec80b300fe2d541b7884513c2277c4f48d6b199e309c4d090990d121a1c0c985511fb20f7c1498a55151901fe0b4865900fd02ce32c8169079a2d5403fd31d0612160c5c193b11a2a0e045dc818d22da039c059807e879b176456f8a9b14a205d41b783cd025e21144ef89e9199e309c4d090990d121a1c0c985511519160e0b48309130a00340c7893a879b0e0484489eb1162277c6138ccf13c235ac209928d213238546ce84451e8a07940de909086a336ec0b4830d0f4630a403d8055031a160c1e642b79b7605a43d382b70efa0d4436ac8b30c550d463d382b70ef236ec0b487a507e20c14674893b001a4ec468a83510a86344c78190692abe503c11883a90daa1c3c41e42b78d6e0adca8643518d6e0c149d892531a261e946dd83f1192e063448e835101a530a69d885030c5605be0b7807a9837171c19e907e80ef00343f08076971717cc61a40e3831a311c31b80d50536038a37ac3fd10e2063490a87b7055228bc2928c1f2552193a20cc4191eae21ea2d8c5cd0b42375c216868718fe071c29488f512be12ba2b8c0d7273110c616192f4860f05e421641a3972607b45f68be10e4e1734341859b26fe16c42e68de2823b45742b840e182160e8c02291f901c24e5a082c0db075e181c02280dd1d5e10c40d186f5020a047483c83070926472cabf8330820b041475246f588620ebc3038eaf03461bd49a0811c8e3f0dac38f904290a32144038c64b1b5d01be03780710fa9077ea12887c81b30d7c0ae815b279203640ef49518e8a3fc44188cab26e61d14303825d19a91b9641891828ca7186c3674105875e17f432986ad1d5d025604a86f3020a4dc20f6cbef16d207b45e143bb864621f2019c83102220e8c2fe908d181e12e401981b312a220ac3724033877600ca4a8c5fd181e12e484681b30dca31b41858950828f1d440a38111059528ae06f8a2a9513036c8fd4a598eca0ecc008888b05f2180c332808514b128ae2f78833208e284e43183b3112927c630b870e828b05145738b2106fe2cfa4d9c607076e412a0dcc57f0bfa04240dc42cb8596343a49ac75307421dec02184c71b920a8410548ab95d22d8459e920f16b921f65e08beb03da2d9a383c3b70e0d0a7e43f829e90ab07d42eb924a8d57104c6b942338a3241342c4823315ed136e00d8bc6898b21fc5e344a582e62f1a0b1c16307b502ae098883300361adc3d183230e8a02ac00084a50ae2215443f84db0222131226dc7a30d6e02bc8c28786898b16d42dd81b11f8e19f429f8786894b02ac19186b71066006c02f800b10aa3f0c0888d131e2616d42dd83071e2102ae19188330af2344c3a28edd0156284a191c7a3026220cc65082470bde15e44318d130646129431b8b8a848f1adc3d186d91942509428a805f2221070605a93ce826307040984145a766560c59241318262037c0a241318262070606f88330ebe05cc07741318d6a20cc3af80df003604c480b86ab02220b2ca1294d70b7e01ec0558f1d16bd04c625b80df0d6a1d7c03d883302e6306c419813116cd006e00d8a2b151226cc5cd401b848e006c515887d03820ed426241c18382091c3b287631156161426d8a2b13e122ae00d805f19fe2d9a409c6451485136e123887d00360e7451584c589b61ecc4098a4318e611ca00dca2b048e1d8c5c48a2b003610e602f8b5e803728ac0e08bbd10fa10e426290031456091c3b28b11165a006c57944c5887228ac123874b0eca070443e8bbd17562c445df8b2d090a006c0fa8af321ae55144d38bbb1fc2)) (q (ReplayFast.packedGroup 6 0x20cc0a1904710c235d41d6863f0ede135c37986dd92a620ba26bc5790bea20cc26b85bb0ce61ab67b58497892e16620a1c87f22ed02562fa8833012a34041d78d7f02864d0406d86ad0d2a18fc8f488d525b9050e01d8075012a17d441984c51a0102562fa88330222050c36e8a3910fe399c04a803b0bea50ca192c325178d28e608885f5106628443358bc68dbb050c08885f51066342c0b98c83235200eca4c8beb097b1ae4a1941438bea20cc6de814302e646a425e86b5178e18b4a0a8db90db912f641981731a16216a192c62d0001050e41985f51b7a0114088814310fe223442b832502161d1442d4325947216e20a1c745106617d408881430b7216ec33884bc853f19045e34143906617d4430811102860a7c32c929d0d6614dc26b429fa0b220cc2fa8dbd0e8a5514073886100760a7c1b38b5529ca27e449983450686104c192949a98b30b44a1140a798de029c54a4c4f84624062570caf301862e6a4f8c5f522c926fe3a98d88935753b40ad49838ce242aa49ac83b0ce62b82457c395239522ae41985ef1c39218e2fd803f1b3639d408881cf211a3f6c006480b911e0be42b790448e7b10ac4f84703845a4afc185874d1d523c940d7800d0c2e0b0c1e489bf09be206a365c6770cea003233dc8191f061fb2308c39f0a75174e088861b26e114ee085843586163c92212c87d17d10cae212842700190c9e0008bc68647208c80642c98d0e1a242878e0684cb33841ae425d8eaa017212cc7d1198102260ec888f086900ee5b68df900762cf404481b915d236fc5ad823d16c22d7c43e80d50d722d5c4598d3905960c0cab88b5c847b21fc00e41b987461842094c75110623ab47fe40899b9a37e401d8b3d037200cc094808903cb383c49a408996b204a45b18b6101122c1a0efc3a1097504a60948b6c83732d647098b691b7e2d6c6fc8b5d1b9a2d8432e8e85133a39946eb848516ce2d8c69d8b6c825337e43a28dbf2ad102ae1ce82648113384c5b4873100762cf46df8b5b1bf212142ac85d70b12260c66c8c3d133641947188ae900662d7201dc08916ae37e401d875116b236fc5ad8e1316d21d145b180ab16c2368c3a98b0714422abc53586cb0252104c1b8894b13aa1cf43e78cfe825337e401d80ab0ea236fc5ad8b590e8a2d8c2428b610bae04a2055ce1316d237e401d8753160e02245ab82e306e236fc5ad875116b21d145b184850e2e0cdca278b6716da21fc08b83dd0886252c4d586c50d824f343c88fcc811300ec71f8df90ea22d646df8b5b0112177c2e28ae920b22d72044cdbf16b637e401d875116b21d145b184850b12386c6fc803b0e8a384c5b487511b7e2d6c4c18cd9133630f45ac8b63090a1d4c58387170ab23a148328ae90cba2db49fa8b5c807737e441880ab007606e4682403b9b7e2d6c01d8ae901122d742e4940d1bf21b8c5578a6b1646030c1b691b912fa261c6138d9911a624b41a29197218e04dc1958a5503ca233c11e9240837338fc0554089815600ec19b8e131bf206e441885f9210a12dc446808900820ecc82541b983be2d8c055803b15d236fc5ad8df910622d6412c8b230cf62c1c1d981b884b337e4418880b16d9077e055803b1c2637e44188d0b03be2db44058caf1bf21ad46df832683bf3a4c29d83b3008102ae5b68b5700762ba40558e3316b902ae0ef803b066e384c6fc883102e602ac2fc84b70112010412c8703193902ae01d8df9106205cc5b081df16ae384c5b48ae916b227344d288b1133a399419b8dbf16b6513c9688b67160e02ac1d68b632af22c8a0efc03b15d22d5c1b983371c262da46fc883110c6217c43f8b61289e071445585f916b2010c4e6899d134a24cc45892d108922c1c16a91d304ed00ee7098b691b7e2d6c6fc883100762c8c6bf825d075e04645ae886316b217043068b610ab2077c1648e3116ce2674a128e65189e2d8a164ce131129077e6fc8831037349745b6403b9bf220c45b68d27007637e40dc86530afe2d7a0dccb6d1bf220c47288b611c262da46df8b5b16b22d9c2eb86b906462d8c2428b5f0372174c164849d115e397201dcdf910622db47288b611c262da46df8b5b16ba316401d860f16b2077c2ac8b63090a0b7e2c48cd91c8d00ee6df8b5b1bf220c45b68e5118b20cdc5ae8b5716c20c4408f886310ba0edc32e8e2f10fa1ae416f803b227a1f1c3f182cd0462360a01dc4c31bf228845ae8dbf16b631645b0865d16be21f435c8e1316d22c1c171836906222abc5b193cd0e621aac9de83df08f2121c46188b90c7621a401d8e4b049a4a4c735890e85bf37e44188863076e21741888e1303be0b7a728c60d05e1077e6df81df16d9391e4cd8e309bef17fc0934d098bfe3422532c7510e190b7e5918b5905be2da45ae8b071bf22d5c1be82e316da21fc5b085590b9619745b386870d7226744cf89131dd237dc58b8e21041a1f1c3c88a652185094e32182529c7f22045b64e3b864640624e8c6031ff91b2e58387cd0cc2130c6fc872f162e1b2c4e88ae9199e487459e803316ba172c83049d78cc6275a251c72f1b3215642eb865d20c2168421e868d09461f3c0de88cb1a8134ee3a2942485971d442bf82ca84db0e2401b86b51a2e09b48128d3a954b1634552813681c317f40704c8b8eae322a71ad31b1db9147e248851f0aea) (ReplayFast.packedGroup 6 0x209c41888390dee20dc56d8aab157e0de437e8ab70e9a2b5c42189e113ce27a44f58cd91dd2345c47888b11a22200c17790970d7e07a456f8191066602d42668f950baa1bfe55d80db153d133605a84cd0b222aea0c8c08d07ba0ff40c88ab28dfb0de4024804b00d201ac036804710a608e404580910ba2211c4f389e91a2e30f447882ef212e134c0f48485157613341998055281e16ee3c387890a2e0a7403344cd811a02d406d8087153d0a1e38b87450e861d1c56d8ab7050e20e441b8aab157e0de42e886fc850f13343a3874315ae1d1456d87170d72023c0458287154e0e142dd884713ce3ba468b824b041a281468845bb956e2b6c11c808f011617042e885e31c522afc56385b50b7619cc9888843267e279c106930c850f1d1456d8747156e1d0c38b86b9050e1bf471494d5155d0a1e3a28adb071e0a1c54f46fd95ae2b6c35c808f0116024442389e71dd2345c61e909709a607a423c8da70dbd0a1e266874515b60d9c1c5837915662aac18194e9190a16b437d822f019e0034198832f04060f9c972828709fe1e2a2d6c6b90e2a4c441b044cd8e8e2adc3a28adb0e861c5c35c86fd0dfe2abc2668aa7093a53542d6838b071e0de40568ab3153e4cac55544cd893a2b6c35c8385099938ce64984d09c5317742e892cf1575133656b8adb011e022c048903b13ce3ba468b8c3d1006425c2668791211516b6045809129aa16b40888abb157e171c7228cbf09a138764a987a89c371ae491447f78fee1a2270bc423296522a635b807f11523652709c87f10bd383e36c86db092607fc3218066864320c419088951e79381ea4285be9bf30be44478dd8800b1adc0024df78eb6414a6ebc75b05f20e6413c4c5d989a086462e4dc987663e626dccb7520222d1a6c1c6b70d2135fe7a9894a9aeb197455f4d55997e433a6a9c9e7187a45fa69dcacb1ac22b3a680c8871b5533d6088909e9963176475189e119b2432476f876b23c5226e3b4803f220a021444d4c9582de0f62645c30d07b1315e6e1832d06660d9c05a8cf4958b05b462b4a758e9e0172527c83b1929213e41b884e923f24ec0da48ab9082331440148a98e8e0172433c255129e1d846dc449783ea1cec1c28497100f231c461893f117238e41f147ed9072514ca45835e8f8303442cc41bf854e062c03340a58af620bc05286370b3222540df885c8d230c2ca1642678c12099a00ec88d0039050e0a18b6d0d22050e3ae86af028621f43ddc6b719421e8c53686d9158a1e320a6c75d10fe22a40a646af80be00ea356c6b719421e8caca86d9142e123c04289b904e5028e62383f506120a0c0a983d913ee028c2cc46818c6a548232ac30d105d19466808916848f1d1412345eb88f2253a29bc0db0a6d13d635c85790bfa50ca274c1c5071204e2260c5ef1c9e22ac79344bf8af217bc41992dd0b7606c4356449b8e3e26d223dc87f19e20472053c3970606029a14cc3090bd509ce3c4878d0a8214120a6c14d04e629f401d42738c12217441a801d00b62f1c000869b2931076e3e3887d149e1c2a0a6c05b029a182443383a32b46007442d803b190621f20a9c3d3085610a4006414d808205342b1860900b6007442e95971066054c26084f482a7209c00e80550ad2054c3288583022e126c3578f0a82a700740a9864104e636ca0a9c5630ad2054c34d858300021f0432a415390461eec78594390a0a29d20a6c609053201040a981db0106053214cc2990a4a182402d847b106232ac4e88e511e1601840a1865488f7016c30488670746568c42d829900aa191c6d7887c853318244338299097e1acc0c4806708f613dc42e814d104614f42a28a7510f912fe304886702a63e8c96f801d09d229f425f44e980b6216a0a9c60902a50a66322862f178d054e7ed814d8c12007442e883320f9016e304805b0036049c193405b923e18243b1888910ce15bc02d882502a616640a691c482a7222402d88230ec6411c6fb891f0c12219c2b7848d191613a40a9862d24da1acc14c808501021a0214cd30f20661414ac387ed100e0a643c64c8b898202142a2930e923f15bc44487630c12010427c8521123e126c6fb90471aa5247e44487630c12322c6589596835b3fe434d81ad049e22520d6c69b035a22541d483b3098f010428f443f8eba124470b814d087d0b162638dc9058a247a0b9c83302e5349e06784e69a3b17044928af31c522dd2680c9a1139926fe1d18e00898f20c426389bf045a0e846e4882b06ba0a849274cff8d6a46ba660c3b51c012a2618685ea8d9b107c3664187884e061a06ec3af0c0e03745444caf861249ea641c87f088d31be3a2901283cb20cc35c89531e39077e0ef81e49473366484049f18eaa3722494c10b126a41041138671001914de29b82031a3a254c197453792a60cc228fc4910eba180c27c84f50a6e147a379c7551b1117ae494807489af1c8c7864403988e100c623820300f6254c19944978f2a309214fc8370d9e17ec08489cb278d050e03a803a822b393493c890e812b15e404a85f50286045434a863f0c8635548be8496822b045441985eb053d045641985f510c2411c2bc809509ae04544f883a1126a1dbc87584b90dfe4a74006830b0b660d94214803a89af15e42fa9162822b20cc8238579012a045437980a5105d050e2bc80950bea))) (q (q (ReplayFast.packedGroup 6 0x2b6c39488ad0a262b6c1778aa700d201ac024806d008e012c00a8a690e520984034806b009201b4023804b002a29a4047808b0a262b6c394824b04322aac181909703d202341968333072a02d454f85e71ab22122266c30307fa4e4a177c06900d60124036804700960054534851315b61ca411c808d01220c4434989e713d2345c4d082ef099a2aac3568883158e1a3c34585e70bb2173432c8a9f224e2aea356caaf28162b0a349c51315b601a4035804900da011c0258015230e29a2289c0150a2615c60008ac28a272b7c27ac63715851356641803a899b01a4035804900da011c025801514d2023c045836b1df90056036806b00d2012c0238049002a264223dc88b140511861c28379154e0c0c55544419b0a185c87a43c1882612c21bbcdd315650afe2ee85e90dfd09861ee83fd156635fc6e94015802a2b7a123c63f25c901c62ec85e30bce173455d8ab700e22a7a078c0f1027103764188d0481631ae43eb8788802b00540588acb194209540f480dd156622044428adb15ae1cec1238aa7070a210c65e9096848f4f0456140dd81622b2c35c80150f461b6423c8239086e029456d838b01ba254c2018abb1836281c55f419199424f0466b87a30db256543568c470a29037611c801501622b2c05282550d721e8c65087bb14da1e243eb94f8814b1e8c35c8831003611ec0c887bb01ba02940a18246832320c435c87a30db2328402f945904c103763d18ca10d721eec53687890fc6037411888b31b05037641886b90f461b6438884d51c7502c600a86b903222b6c41880b1156603741be8371154e2aac181882f0d762b0a06ec19115b60374143c05f155d037600a819115b620c406e8ad70e621af435c8239011e0244177891313aa200c6888aaf0f221f1c4b1870b0f0e28ec349419181ba2b5c39886bd0472023c048828715660afc1bb884313ce27ac7748d171162200c68882ef0f2206444384377871e0de41c28a9f15562a9c2b883fd1b5d0afe1438ab30d7a1ae411c8887057e0d9c1c78379070a2a7c5558aa70ae20c0c41c939907fa28bc41780db065a22cca7d864f05f7145c3c642bf850e2acc4438ac7107e037456b87310d7a005435c8239011e022c048884313ce27a44f58ee91a2e268445888031a220bbc84b824b0f221f1c0c881e9041a1e1c386870f0a2e25fc881951b074e18dc0504287907e037456b87310d7a005435c8239011e022c21b838b181228144f383dd1dd2345c68882ef212e092c3e381e9041a1c34413883912fe0ccc06783c081bb005411c801b15b61cd406e888515660e2c00a808f0116023442189e713d6345c458824b08920834209858710722aaa06ec6b90fae1e743c487871032205c7b082bf0a260bec5218926802b005406e8ada802b2b7c00a838b071e0de41c28ab3153e2aac553813f819e4e6206ecadf002a133414386b901ba2a9c09f8aab060620bc4598ac2827f08e41bb8371153e2acc7dd8a2f1fb9037656f801506fa2acc058c0d5158501c62db8abe802b133411c86fd15b61d4455b8045002a01c456f85c1016204fc56385d70bca2aec06e8a9e827f21fc6994071802a08e437e8adb0ea22adc3a58ad7050e1c5c35c82ef1226275456f8071022e023c0488d1110061f1c3c88789053a30ea038cac70bae17942e58abb153e2afc27a8aae802b1bf456d8751156e1d2c56b8049009601a4035806d008e0a1c42987170472023c046801505de245c68b891312e226844a689d522fe121455d8adf25a62acc5578c83027d005637e8adb0ea22adc3a58ad70092012c034806b00da011c14388530e2e023c0458015041a092c48b8d17122625c44d0894d13aa45fc2428abb15be023c04692d300e22acc43f813f8892344443c9468802b1bf456d8751156e1d2c56b87170d72022c0488015122e244c4b889d509a2127486187c71a21005637e8adb0ea21d2c56b84cd0092012c034806b00da011c14388530e2e08e4047808b0496425c00a8e3f03d204fc199411790fe045a00ac3dd1c7e1c5c3a88ab703d20054555874b15ae023c045808d027e0cc41d483af10ae2acc54f846112e6234c4588139067e1102230cab722fe121455d807115bd04fe55b81e9002a1ae4047808b011a024405a813f22fe134424286bf093a2aec86181050f8e2a7c3ff8cc3027504fe05a808b011a25ac4b98cd911a604ec54f80db1e1e2aea00ac08f0116023404883031c4a46741cb8c8d07ba10340d7833101ce16b424e84d112e6234c458813908822a7c559813f08c2005237ecc4313ce345c37e4c438092012c034806b00da011c143919110a51bf6024804b00d201ac0368047050e214c26687170472023c04582ef0496425c10681e90dfa310c42389e7187a38e456b8e3f06660f746d34e3f860a2aba71cc7170d72022c04887d70e9a1c548788ab69b4f281455983fd15bd310e41f895306660cc41ee8c431c522adc3a68ad7140a2acc1d38a9f014217549674a05981235246e946fd8e2e0a1c11c82ef12a602d438b909701160a1c11c82ef0092012c034806b00da011c42984cd011a1bf442389e113d2357c66c88f102762a7c06d8abb244a1c5c04780911bd22adc3a688ab15ad1bf635c86fd157e3c7456146fd8baa171c37f44cd8092012c034806b00da011c14388530e2e1ae411c808f0122) (ReplayFast.packedGroup 6 0x12455b82272606039c09c946111e24f3c4f488530e66211a113cab700e2061c00a8aa3011601b4035806900960234023804914d21c9c8678973187a234c4f3813b2a1202d49e78aca826701c40c380151546022c046800d25f608a4206832b19d62acc07384b1246e04e2038c303002a2a8c1c98187011602342e08071153e179c2f085e90baa2b1c55d8ab7157e4b3c49a883b1306003451192fb045210341958ceb1566039c258894b11da04cc05a864106624a5c1974071860600545518071157e17342e38461158d01c62e0801515460e4c4108ac7022201c42f181a7156d061e00a8aa306ce0984563818715660e341ba8a9f1556089c2e085cd0bc6176455f8ab71576116622681a6844f089c56b818715660dd45558261158e01b403580690096023402380910092116455f865d0d1a26746a6867b14d2210438b846a8cf70054551806d00d601a4025804700921b444c8446b84c22b1c0c38ab3011a024422c8abf0cba1a344ce8d4d07022a9c1ba8aab06ce00545518e1f15a634945654459830e2acc1c08aa706ea2aac1c68a9f04c20d9c00a8aa300da01ac034804b008e012493b822d022229a422c87271a1e2ada22cc261158e2104213c9e91342546a113c18715660e04553837515560e3454f8015154601b403580690096011c0248227084e2afc93b822d180629a2213c18715660e045538375155609845638367002a2a8c04680910cba1a344cf87bb0e721cb455b8acb15a61adc289422784c22b1c0c38ab3011a02444f489a10d1a279c1ba8aab071a2a7c00a8aa30f7619743908abf0c222b3a0c3c261158e0d9c00a8aa300da01ac034804b011a011c0488049084e2b5c56f8187044e1ffc555836f06f62a9c54f89170f922b3c43588531d8a3f42113c261158e005455185c10bce173403885e30bb22a7c55f8aa7156e2aec2bc836f007e2aac73a810b211a303c0e782270a8600320c3c42706ce11ac0c38aa707fa34f437a832c830f11ac0c38261158e109c56b801515460e1c1b78a9f15561a2c3a5867b0b8217342f18abf156e042c81784590f4911ae23583fd154e0dbc1858aaa8cf7023404886ac88d70054551818705e60984563842715ae023c04888710f2214946238067157606342ec88ab0e721cb4390874b156e2b2c5678aab21620dbc553418786ce01b403580690096011c024818715560dbc1bd8aa7153e0ff423981d51b5e26420c3c26106ce19ec54f8387154e0ff4181846b030e11ca33dc42715ae1d2c1308ac7011a0244345867b157e1734346899d133e25b477487a68cf70984563868b084e2b5c04681110cf642342fd8cb7156d19ee00a8aa30216089c3658ac2884f09845638427154e0e1c54f836f15562b7c442868b10c6005455182f906ce01b4035806900960234023809100921a344ce8d4d10821c5c4948ab7007e366c4f88a691c3e2b2c4a687ad0cf52536ade902292531c5c442801515460be456384c3093e1c9c5658acf0f5a4bac35a8dc72b711a2e036806b00d2012c02380910092196432e868b157e2b0c55d883b021615fc8748a470b7e17ec429849d156e42dc65f849e90c7005455185e310c61d9c55b4863802a2a8c2e685e3157e218c55b468b8cb219748934427802a2a8c1b382610d162a7c1bd8aab15be0be49cc83fd110a33e42398427262d1a2e1308ac70d162aba349c01515461c5c399872715962b3c3de8cfe8d1700545518101156e01c4036806b00d2012c02380491e0652944298abb0e661a4c24f426184c22aac1ba8ab30d162b4a48bc0151546040455b8739011e024448b426184c22a7c1c3838d154e22b4559491798f62002456c015154622b456f49138fba01f2456c4cd0dff07f461d426184c20d9c15f8aa707022acc37f885795ae1ffe3a5884113ce1eee7748c3d0f4f34443e380151546022c04887c915a62b3c11688390d721c546c4849d0eaa134455b474b802a2a8c396872115962b3c398c30b1ac11bfe1b38261057e2a9c1c08ab3002a2a8c04486fd883e2aba289c7611f6d0afe00a8aa306060afc06785128d7f005455187170e9235544204513802a2a8c4108abf00da01ac034804b008e01249e788530a261aee55d8ab70e6645bc349c4851aa5144e305803f1355098600a8aa304c22acc1c6837507022a7c5558aa70606208455f85c708c32aec15fd26103fa49b2130c5c106ce00545518261157e118455b8e290bd2177454f8abb12522aac1b78aa7057e190c31f909288c30054551846115560dbc1bd8aa702022a7a230c261157e00545518461153e00fc8a94461802a2a8c1c385e1154e2aec31f8e1c84c317041b380151546092e2ea85d1153e2adc01f81d90e3a51840af424794862b7a00ac51315b6092c230838506f20e2c1c78aa715562acc54f8261157e00542e385cd15762b1c12388ae802b098455f851315b601a4035804900da011c025801514d21ca404680910d262b1c32e86ad9d321a32349c06900d601240368047009626442898adb04960e2c559868b85ba2b7a130c51315b6092c1c78a9f07162acc1bc8aab06ce377c557424b84c2092c56f42ef86124b22130c06900d60124036804700960054534851315b61ca411c8ad70f9234444ea8d4d0f4d092e1778aa70496326c563424b80d201ac024806d008e012c00a8a690a26)) (q (ReplayFast.packedGroup 6 0x23c048846b030e0054551808d01220ddc54f8adf110a292c3da8ac709ca3b14422437785f21e9215fc20112a60cb2065c0cb155d09c622a8ab2849703c454f40cb802a2a8c036806b00d2012c02380490e961034138868b15661084211800d01962adc1258ad708b22b3c3aa84b50e1e1f844c8424b8e9609c4206868b15662b7c51f8ac2819710343458ab30842108c0068007107e0afc41e80cb13aa2b0c125808f01221ce440187911f022b4a15fc82300da01ac034804b008e012441b8a6908b22b5c5698a6105b21bf456f427180da01ac034804b008e01241388abb0bb2171c5638abf106e29a422c82be84e309c441b8377157d0afe37a8ad684e31d2c206806d00d601a40258047009229a41388ab30b820afc55b872708a90afe00a8aa300da01ac034804b008e012415f854390a61c6c22ac0071556061c2a1427180d201ac024806d008e012c53485c10e96209c003883f002a2a8c2108423001a20f422c8ad705f21e9c56386710ace115482f863f153e1ea42f48ab7057e1d9c405835704e11e9e00a8aa305f2178c2f38ab7153e1e961d88c7888b3061c047809108b11d2e4138ad315be3d9437eca3b1585032e6a680ca86ef17342e38377158d1bd67b38ade8d5b061c04780910e4e21244f387c91dd515f61f688270afa21c2345c187141a12c22a1d3ed0913352425844278f92109a235cad708b31f243908427998e303215fc761253d09860b2806681e3001c555818701160234078424b95ae28fc56f4007830e023c036806b00d2012c04680470092001c559824b04c221144f389e913d623c44588449081a2b7c5578309084e116441c8f6714d20afc56b4459802a2a8c045808d06ba0d941cf81f8884f11642138ad688b32abc56f8f670495109e034806b009201b4023804b002a2a8c1168a69030e098442289e7057f1c843dd4261857e2afc2e38abb04c2092a15fc24b057e2a7c2f0837784c22aea15fc24b04f62b0a125c007002a2a8c56382270b82179c2f185d90b9a2a7c55b8abb157e0e7c22c4227830e109c42241338cba01c60c390f2800f001c5638071061604ca038c07115bd07e60738dac80e3001c5638187108a27a40388856800f2b7c8ab800706122aba003c049009601a4035806d008e214c00a8aa3073207e456380070b821bf4113824b157d089e00a8aa3107640bc1ae8a9f045237042f093631575001e024804b00d201ac036804710a6061c00a8aa3000e211ca84874b0e662b3c56b8ab7045a431495f832a800f0124025806900d601b4023885303f22b1c37e89e911e22b7c0038aa7030e215c00a8aa3011602346fc8a9f0276030c5258aba83f3061c09988450266061c045808d012227a447889a103f2039c09c8a9f0216320455f41f982662b7c00a8aa3073201b403580690096011c0248f2514d21c6c4f489e70f7601c456b4133802a2a8c2e685e30bb22afc55b8abb217603fe085902f149e41042a1832a80e326840468091110a01c454f868b10c61a32038c8f1000e2a9c0c3808b011a179c09d80c309ea2aea003c015154601b403580690096011c0248071000e03fc5598101156e04cc429867b157652945574133811601c400a8aa30726001c07f8ab302022adc06589e7187a024409984d308f20c0c7818d8d16cd04ce00a8aa3000e03fc5598101156e0c0c39387331a7503fe00a8aa3072601c400382bf158e061c07f808f011a02444f489eb134222c43468449081a156c6ba40ff80e2032e0c38844800f01c400a8aa3030e022c0468a9f02662b1c0038acb279e02d409d88f113d21c248448aba800f2a7c0388311066e061c0458069011a011c0038ab7044e1ccc33d859b108e27a4478813b0272032c04e91a701fd001e54f8071060600545518393066e061c045806d00d601a4025808d008e0124261837708d629a4a84871b000e27844f389e9157e357c62d88f1027604e404e81f888d70c0c00a8aa3072601b403580690096011c024822d26161d5467084618d722642003c311030e0054045806b0096023402395090e3627844f389e91abe316c478813b019602d446c88df0662238448381e90d8a122400384a904461bb21bbc133158e2a7c0388187002a2a8c045806d00d601a4025808d008e01241bb89e113ce27a46af8c5b11e2268409d81390172039c9818a690e3607e455f865d1ff507e6034806b009201b4023804b002a2a8c073930314d20c4419b859b107603fc67588e311ce0834479891b0dda12b4003847503f21b121bbc133158e061c8444133953e01c4036806b00d2012c023804904c22aec230883b08d6214c33d8ab70be60ddc08981330ce212cc08885b48cf7061c0458091090a1ccc61c884688d7118441d8261153e01c4181801515460e4c0c3808b00da01ac034804b011a011c024820109764f3c4d4909d27b229a405a82291b8204ec2dc88f10be627a46b38ab688c3098455d8a9f00e2005455181870116023455f846b15964f3c05a8461027511ae55f826115762a7c0388187011602341bb80e70272118647889e920fd0dde54f8071060600545518393030e022c036806b00d2012c046804700924c0c534950913d223c409d80b5065e061c038950913d622c41ee88ad06ed09863168ac2844f2a7c0388187002a2a8c045806d00d601a4025808d008e) (q (ReplayFast.packedGroup 6 0x26cc5158a91153e2afc021920f058a2aaa023c0151546001c56d8071209617043a9883124ba2acc7098ac7011a02440238abf0cba1a344ce89a51b3e22c470285a10962039c24e84130c9a2aaa023c0151546001c56d904b0b82006c56b808b00da01ac034804b011a011c02481310ef6301c4298ab7153e121439780c322fe23bc09d4071802a2a8c0038adb0ea6023c045808d06ce0eb41db83b307422a9c54f8ab31556104c224894b11da24cc3f38e1506862afc10680e702e6037c6438ac71576146452b400783962b1c024804b00d201ac03680470196214c003871b159e1ccc55b8187011602340998abf022220dc25b81d715761764422807113d2196447885b50b7e17ec0fc41d78092012c034806b00da011c0658853000e1ccc55b871b159e072c5638133157e12dc4b785ed0cb2174c85d807083972b7c024804b00d201ac03680470196214c003872d15ae3d9c55740078092012c034806b00da011c4c88aaf000e2acc1138ad715be01de1f68926800f0124025806900d601b402380cb10a6061c03b820d039629a49af87c7000e308c1138ad7108627ac4588dd308aa2abc1ee840d195a1e7456f41cb844e2b5c0c3884313d622c44f488f1048e072c1e08ab283972abc00a8aa30e9e0be43c0905b0fae1ae403b822b05b24b3403381d7158e04cc55f9309061a059421181cb207a247a0ebc88f03ae207c2378566848f1f5c00a8aa30e9e20dc55f83c102662acc5578ac705f2223c4ad856d156e4b342e8950f0495089e0c38049009601a4035806d008e032c429884313be309c37e8875030e001c55589ad00ed032e0658ad700d201ac024806d008e012c113845914d1089e0658ad700ee08340038aab030e0054551822b044e2adc39c884313be309c1a280e7048e170471485e30ba22b1c55f8dc121ed091e0658ad7044e2adc39c8187002a2a8c35a82471086279c61e8749229e45fa113c01515461ad41238f4f154e061c045808d21ba2aec1138a9f0bc237940618d58844f001c555801515461ad41238f4f154e01dc1068187053e2afc099870d158e277c613834501ce1c741138ab2853f0444138c4b7053d091e3458ad2844f01dc106800715560f0420993e51295032e0658ab300ee08340038aab030e0f044a589331c4d032e065888515bd032e0658ade81e317b4248844d1f69032e00a8aa30eb61eb4767851d148621c203bc227158e03c403b8ad31a022b7a03bc24700ee2adc0658187002a2a8c045806d00d601a402580470122012455d85dd0cf6211456589e70e92116c61e849d09a21ce423540f1844e2b1c03b8ab7030e2acc0788a9f0bd209c42138de51dde2a9c39c86430d262b5a213c9eb11620f02138c077156e2acc0788a9f0bd2091c0658007030e0054551808b011a024455d8c210cf6279c4f48acb187a23c422d813b093a030c265934b154d03c612380f1044e2b1c03b8ab70196001c5558187002a2a8c045809104e22aec2ee867b108a2b2c4f389eb08b630f4458849d09621344300873915ad09c655f800715564b3c20985f7000e2aac0c3808f011a11244a589331d7612d42dc424780ee2adc036806b00d2012c023804914d21c9c213827100ee2adc24485e9153e177455d806900d601240368047009629a41138247158d159e2b3800c848f005455183b108b22b5c17c8d510c7e091a213c077156e12242f48a9f00d201ac024806d008e012c5348727044e2b1c0038aab030e023c0488601084e2b5a300c40d002a2a8c044841315651226034806b009201b4023804b14d2122456b8227158e1bd46e645439eb221ea25ac66b1585122603b86ad156d03c603b8ab7030e01b403580690096011c024859b0ba203c4534872719265492078c0f100ee2adc2e8859b0196061c0458091091212d438b8e32896b20a480c448981e220a403b8ab701960054551806d00d601a402580470092127423087150e22214c3e3874f0dfa2b5a078c077156e17441138ac7030e01b403580690096011c024848910a61ccc35d884513ce27a461e88f122fe03c423c8a9f0c021f02244c077156e17442cd80cb030e022c036806b00d2012c02380910092211435f89e7187a118426887270e722b3c235c4b515ad118600a8aa3093a129c22d8ace844f01dc55b85e3044d01de0658015154601b403580690096011c024846b159e01dc563846110a604cc55f8c9d25e612dc41486b90f8e1bf456b8617109613f4557446180ee2b1c2358acf002a2a8c35a8c9d157e04ce2e6813280ef150c23080770106020424487e88e1b061c422907f0b822aec22693368913150c56b84610f8e1bf45658015154611ac56786b9193a2afc244868b80fe2b0a244c0071556061c86e868b15762acc83f841309111bf60c3872d18123314688468b88022b7a03bc461002a2a8c2358acf0eaa032c56986b90fc601da230c015154611ac5678755019601b403580690096011c02484610e19150e024806d009601ac0238069002a2a8c2358acf0eaa032c25ac587132111ae2358ab3096a2b1c0038aab030e20fc036806b00d2012c0238049082612c44a58d4d21122aec5618ad31152150a25ac015154612d43b38ab3000e2aac56f88830826115438d8acb04aa2b4a1e0c0071556061c1e044b595ae1c8455980071556104c22a446b830e) (ReplayFast.packedGroup 6 0x4ce01280270bce07146ab8844811f04cc533808f1526109c1d68c5b06de0dd41bc837b13ce298c5378a5f14b604045358a73294a4a9453b408f8266299c0c38a5b06f6069c54182c506f6070454382870e4e29cc547808f14f617cc3ad879b0d6e3f2c9448a7714c617840eb41878266299c014802b030e2a0c0d3836f06ea0de45318a6f14be04041fd8a73150e319c3768ccb093d069e0478029005636d454381a714be07842e085d90bc629dc53992cf0eb21c0454741a7805600a46da8a870266299c013875b068a00ac0148db5150e24e44f58843108a2a3c39385d90f361adc5398d9514ed061e0998a67030e069c38b871b150e2a3c12a8a9a834f061c11389e714d6210c1b3836f06ea0de45318a6f14be0f9c67e4133826629cc39381f9005200ac6fe4133811e29ec099822b011e29ec0888133011e29ec2fd8c0f09660c2c1238a5f073e40bc19581a6848f07e4099808f14f607841b3838b21b20cac53741f98266023c2e081f9048e092c54185d914ee09ee96784910f81092e099808f045629ea123c08f14f629cc2f18a83045709ec53f41f98b82023c53d8133005200ac54381f914e6178c2ee8a8314ee4b3c82089350ce208ac6da41f9805600a438d86ed18b6279c2e08133011e29ec0e08367048e2a0c7518a772082340c259830b21b206cc0fc424786ce023c53d810b030e2e2c11581d10ce6057435984df0b7908ae0478a7b0216061c00681f90ab62fec99682c11bb107e6195805914de49dc0fc41c1805600a46da413394b6070452f838f02660786394824b108d070652d81c114c6075c099c5e70bc204cc54141d7870e00a40128027005636d46f28a8713ce27a461e8c5b11e2109c09b8a93151e030c3ad86b70f3629dc9ae8a731ce61c9c67141c183ae07840e08c031c3e21145498a87071a0fec53741c1805200ac4f389e918b623c42138a9303820e3453783fb08a907060148025004e00ac6da813703822a1a0f0c08f14f620ec014802b0bce17a42f08a8314e629dc3848983150e4c4c6da838d14dd075e1c98303011e29ec41d931b06bd061e0f0846b0456061c54b8a8303ae279c62d842683af091c11581e103ae298c0c38a97011e29ec7488a770b6e296c2f38c02848f08ac1238187152e29cc2f190fb187a279c601446b910e2a6a115c22b03c10fee1d282bf074a1d6c10082f904f24b941fd87af146e1b849a7848f019e010a123c1e103ae298c0c38a970e2e1c8439387290e362a4c5398a5f150e08041d282bf25ca1ebc7b741e183ae298c0c38a97005200ac5378a9b048e299c1ba8db5150e11ac38b87210e4e1ca45498a7314be07843d68883040220ac86886e1150629dc23c848f0bb2315a235ca6f030e2a5c1238a6706ea11aa123c2471506061c54b84b114be1ca40eb8a63153611bc5438489060600a40128a6b07e6100c53b85d9192207a43698a8e848f12c452f818703ae298c54d846f150e12245378883048e2a4a258c46f150e075c5318a9b040251dc1f98a6a891329bc54b838d0716296c52f80cf279d11be0478a7b153629bc0eb8a63030e2a5c014802b0e3636d4376838d0716316c52d8a5f13ce20849a48e1f1506176453b446b830e0a1c54b446194ce116620991a288ab2a1c38d86ec87830dbc53341d7830e2a5c0478a7b03ae29bc1e08367070e0dbc52d8a671bbe29aa213c0290056109a07fc30b01fd109e3908ec88783075c53783c104572a4c4428a9a83af061c54b838103ae2a0c11583c1830e2a5c1d6c02900561c843e490ed181908ae54988831535075e0c38a97070210dc341889303ae126449c89eb211208ac53f42c594be1ca4143c8430497279c113cc5b2a01075e0c3802b00522a5c1c08db5150e023c53d8a8f0d6e04447048a6a830f023c53d8029004a00ac0eb8a87044e061c54987191b162a6c4dd89bd110221fc4b88919127229bc541936124b2297c53380df074229dc3bd8e9714e5089e1138a6283af075c54d42478052009401587c90e4a091a0ebc22714c6075c52f8029004a00ac00d8881152629bc3e4872506fa091e3778c691c99089e54d805f14d5075e0478a7b02622a6a0b3d0d103fe311a047ca7f004e00ac0eb8a97044e2a0c2e6865d0b4e23444f4884103ae2a5c1138a830b9a00ac013865d0b4e23444f48e1f150e263c62d8a8f00fe1adc0b38a93061e023c393872914e6297c8d78a63108a4354677836706de296c5378a67007e0be41958dd71b3600340e7810713b23cec45181be845718dc53b42278c622a6a0fcc38114c5075e371880f1535072e549818780362a6a0b3c02900561f24378413b8cba009c01585a8826729dc3168a7e811f023c54b80cb8dc62a6c4078a7e8123166c2e285a4811f1b8c41f805d14fd0236459816709cd022e18183932606518419740719a5a2cba036c0810106054c0ab406b910a1e74438801b07da2daa034c76720a5012e5e1801b17890126a408aa0808f173c7a6401586121c12009c00700260094466400795be13d400a80070ae22b6a00acadf000e2b6c00a8287154d00560038adb003601c400a8aa30ea620c4709925d00922aec82585c115662b1c56b808d0122011c1bf8369153e2aacabd85fd045a2adc55f865d0d1a26744cf8d9f0f7616843978461159501265598ac7002a2a8c0038adb0ea6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c545874f00862a5c1c0837514c6299c11693031b364afca4540a194ee010c54b808f1516028438b873f0e6a1cec5398a871526032c08a812713be422483f8a83088229ea093c043152e028439d8a930e7e29cc53b808f1516366408c81239c362a3a08ac043152e045453780a10e2e1cfc5398735150e1cec54980cb047229dc0478a8b14b601040998e6f1506277c2b78d99023212dc2f984f6822b028438b8043152e1cfc5398735150e1cec54980cb047229dc08a8a5b0bc221140478a8b0d6a228c0218a970bc2009401389df13d236644788119026e03ec41b84b721ea02d453187110fbe254c972832f072208c208ac08f1516028438b8043152e1cfc5398735150e1cec54980cb0d6a048c24c830b0229048e0478a8b00862a5c0508735150e1cfc5398a77126e234414f811980862a5c53d85c70b49045641c8c850c2e4bda065c08f15161ad40218a9706f20e3c1c2838b14ce296c5318a6f0606228c4508dc4814329dc0218a971d86010c54b808f151602841bc838f070a0e2c5338a5b14c629bc6798a7e8143010c54b884314ee023c5458029004a279c4f48d1711e209240f480cb14ce0284531915b01f6296c08a8a6f1c9a2a4c8848a9a822b023c5458837249a29aa07dc043152e009401385e122d5028653580cb14ce009401489e71a2e09240f489e911e2010c0478a8b004e03ec2ad80a114b604dc05a8241153503ee0478a8b106e10a4215800d09724c6c08885bf0cea29fa065c02913be309c0d340ab82223062048c4b70bf6174a023c7332171010e0488a8300863664065813b14f5010e0478a8b008629cc3a880cb14f620c4012802711d203ec5378047157a099c3048d092036297c53180ab14ee296caab80c30b9204da023c0fb14de023c545804314e61d44418804714c604546824047819629ec541865d01f629bc0478a8b008629cc3a888310056011c53b85c30b42264c49c8a9b24ba32ec1b38498822b03ec53788811535011e0658a7b150619740478a8b008629cc3a88831005200ac4e885730c063304440812914b6011c53340fb91d2010c53980cb14f6023c5458029004e00ac07d8a6701222a0c08a8a5b0232298c1b48345126e234432e85a8822b009401381c506e6173c09c40fb811e2a2c0218a730ea220c407d860905e22a6a07dc11514ee10dc474808f1516010c53980cb14f600940138a830b86048c5318119072e296c2748a5f0642017c07d4123822a29dc474804314e6023c54580271c1606e452d411591d2023c545804314e61d440658a7b1062009401392db137e297c52d80911506173c2744091808629cc0478a8b047a2a6a021ca9b008618dc53f4043819629ec012802b14ee17140218a5b022a2a1c2428123150602444c78c3d099e1cdc3978a5f02fa2a4a091ca77022a2a1c0658a7b039600ac0918e96822b010c52d812714de0ed408a41278396023c545804314b61d1441881271506394454d41278fde023c545804314b6032c21b895114f629dc2e2802500561a0c2ac8123099611e463788950f462a3a091c027214a25a208ac08f15161d14418925d1535010e26180cb011e2a2c08f8043022a0d9c0918745114a1b943098889111a29bc1c4837f14be346c5314123822a0d9c261811f0086023c5458a870246298c1bf838306da29bc52f8a670ea608b4227412394ee121408a8367019629ec2e2808f1516009401582e9024d04560658a7b14ee1714261808f15160094013802b022a29bc0918a87090a2a940618a63075211ec093ca930e5e133c09389688247047c53b80cb14f6023c54588310e8a051453183a918d6184c45241158986047c02180cb14f629dc2e2808f151620c421b8115150e1d140a28a630246346c5498a5f04da263c8a64145804a009c061813711d2049e6cc914c822b047c0658a7b14ee17140478a8b004a009c0158485154a030c531811514be05c4549872f099e25a46cc8090822b29dc24280cb14f61714261802500561cdc267896b19b2138a065c08f151600a401280270056032c5438115210a29cc0c38a5b038229bc0a28a5f0e6e0e240eb8a770bbe1214267897311a624642748e4d15062a4c2fa812683af0704537818714b6051452f8389011e2a2c08a908514e6032c5438737005200942f78d77152602547268651150505160e0818714b6023c5458115210a29cc4188029004a009c79e875303be298c8238a67028a29dc2ef8acc8383023c545811513ca061c52d808f151604548428a7301962a1c52f81c10bea17bc5418a7715b2298c54781e514fd07060478a8b022a421453980cb150e1cdc0c38a5b106235bc531838322b624446af81c114ce0e7468391db14ed0706065808f151604548428a73150e1cdc0c38a5b0706456c4878c270052069e0138344830f023c5458115210a29cc0658a870052009401380330bfa3a945338a63034e297c1b58186834f1d4cacf41878e6e07d46ad411581962a1c0478a8b005200940138a9b003622045498a6f14fe21f435c82cb14e61cbc0c38033180e299c52f83710229061e54d801b1526032c543808f151629fc43e86b9059629cc397888114de061c5418025004e296c2f281c521f625cc46984e90272297c1b981df14cd061e43f8a9a819729fc0478a8b0e8a1ad416583bb1535023e065808f152d) (ReplayFast.packedGroup 6 0x1c45f4011800e3182002c005106620c40504005824e03540088833000a04a405b8bd3112a2e0c5dc8f43241e2c0205bc831106a20cc05b8005002203543b48815127903560088833106202dc0028ff9106a18dca4c8833106202dc95b887d0c6e00ec1418011106a209c412882305b2048c530862526d2139c068893c802321f44198831016e001431a813301aa3fe4008803b259a209c56293fd08420034281840d0252208c95b83cf16761e445f28bdd113a2c7a008c13301aa20cc41880b7000a180c31a887d025220d44138823002244645dc8bd30cba4adc179889b160200ec9668ac527fa10342108f79001a24cca1f89f9122904ce4198831016e18d441387a9000a00ec4198831016e3fe441383e71f3a53ec64a40eba9ee2dda002c87d106620c405b92b701d601fc002882705360a9c64a803a81d7208c099887d02821e8407583cf007503ae099887d027629843e38127106620d441888270f0600ec70b8be517722f745cb80eb1cfe55820a0c83310624adc05b413b90fa04cc01d8833106202dc4118ca48267049c5f5812717a620cc5dc8b970cba20cc41880b7106a209c31a813300765394a8f840d20ba21ea099c9fd13423a0c0f64127906620c40934129906a2d544198831168e049e31b80b68247209c411878d0f1e30bc416816314c100464458a5900220ecc17c87db0c06199202dc17d250e016a08acb1f16aa2f945cb86290e563172050c62d016d023e3b384ee80fb19e403e94b9046101f63c7853f0cfa020411840478eaa1ae41a8402b906e27b44b24029805201f4015862f25ca011a015c07d00562f1a023c5fb2826011a03ec08f00fa2f1a047c02900fa023c2fd85b728263a846e2408f811e01f441f8101074e01940508891207e0bf2050c0290bf620fc6d0856b16da0f9c1828ac5022a1484277408f80fa023c014883f16da073c08a80a10d9600342b2812281430c141f380a0822b0c141f384b3001a02860b78ce8811f073c014857f00fa17ec2db83a7107e224405094131cc6048c2598115011e0032091c57f0bf64f1c2de805d028213da08ac07d16d9028601486cb00fa20fc44883a716da0f9c1829404811f0f9ca02407d874e0ca2014c0a100524adc1fc80428053023c01483a700fa40fc5d4883f17e6045208cc1770b6104565b68e5b060a280203ec029011e0284080811f086e0ff451f807d13be27a46cc89a1022a28ec1458119107e2fcc8d08a2116ba2d6c32e8e5b0d1205dc0e98b6882330c141418c94822b00a4047883f17e60e9c5d18b67060a34f407dc0b51cb5036e8ae8bc08143023c01480a107f2010c07d40a1811e00a407d860501b652944a980a11b8a12342cc88290a4a145ca4640fb874e20fc5f98bc716be0c1469e80b50197396c5cd40a1874e181406d94a512a6010c1988d3d1b8a26e42468599105231dc5b3408f811e00ae443802a811f2f1c3188b6d03b2182c080862f25ca0e9c3a080cf060a0cd40ac94fb26ca0f6203ec07d161e36445da407da0fe210c586873b1749010e4a9938a80570ff408083a703b200aa014c02906f2010c5aa83a711b5011e1d380cf065d010e080830527b500ae64d802a805304040148305160d00ae4388473054a0bf2014c101074e033c69e8b1e804f1ce47114025804a29fc31b8a9a804b010c54b808f151600940138a770142297c0238a5b0bc201f4537838d0266211454189e713be27a461e8d9911e2046409b80fb106e02d4531802914ce08b49e7839306064c0c9858a87022600ac53984b701564bcc2d686710c2e21ba014c043152e01f45378a77008e296c2f0838d108a277c6138029004e116203ec0a114be023c545807d150e1d2408a407d80fa2a4c53b8043152e011c52d85e10142297c0478a8b0052009c39688411d86279c4ef8c3d184e00ac53980cb1e62299a065c4b70eaa0e6498d864c80fb29dc0218a97008e296c2f080a114be023c545874f022a2a1c0658a8302464b9c422849f14c60dec5398a67045a4afc03e4123811e2a2c0508a5f0e9e04545438a7713ce277c61e8d99005604640918a72822b028452f8a77011e2a2c09389df184e366408a8119073212ea093c08f15161ad453b8043152e011c52d85e10142297c973884514c60d9c1bd8128819729dc0218a97008e296c2f080a114be023c5458a8701964b9c420884514c61ccc1bd8a7314ce244c4ad40cb8142297c53b808f1516279c4ef8c3d1b3200ac08c8a730156256c3398616808f032c0508a5f14ee010c54b808f151600a401389df184e366408c80470c221184537404794ee279c61e808f1516028452f89df1b3204640488a7300562a1c61383b109760452015c043152e1774012802b008d045653381150931032e0508a5f14ee010c54b808f1516032c54992a514e6024453d8ec320fe1cb4543812714de1cc408a8a66824f023c54586b506ce010c54b838106ea298c2898a668197028452f8a7700862a5c0478a8b0e9e032c53985dd108a21041b38733150e1ad40938a6f07020dd453181299f6e299a093c08f15161ad43a78043152e049c533836f14c608041d541278d6a1d3c11682d70a462ec430b41158142297c0218a9706de29ac7818a628197023c54580a114be1d3c53b8043152e024401f8a7b20fe032c537810105f2298c6e583c08197)) (q (ReplayFast.packedGroup 6 0x5241f540dd886e2d1c32b8369243a0b344fc849d126626b422d40ad8e8a1ad400d831d1b12302c11683090a8a0d6ca12886e814b1d1435a801d10fe2eec579920f168e0c2c18e403780422efc3a28437014a21f2010c01d10fe2eac5968bbb003620fc02587c900422c441718ddd0e4a1ac45a38b890286052c2634021907e012c3e48bab003a21fc7f08bbb003610dc0028021168e0e8464f803715e602b44ce89f91a3a07345af8b9b081a0c2480089e2815b2bcc056892523ea2e6a056ce7d1dcd00de0108b47193e170441f804b0f922eac00e887f1fc22eec002814b100a2e245cd87230ab254f46cf843c804320fc02587c90dc6007443f8fe117562eec002920f243a2bcc4fc8dbd2b1a367c2e08320803b007441f837d178d00760568005107e343401080371fea007401d40218d36050a00ec0051a1a2c44579801d177e00845a38b890d2e2eac088877917810086002883f073a0084af18036815b20fc08e8bc6803b20fc00e4037806e00745df403797122f140028d0d01ba00dc68280ad079607c2056c00507522bcc3718b1117561a5c5a383030d923ffc056869081bb00146868b110e560ed482c886110be2eac306875717761f945e14037965a2e245e280051a1a2c443958b9b086e2bcc5708383006e177c06e8bab094e1a5c5a38db9073a2f0c3e48b5f05de34bc10680e720aa1bba06ecbc500762f140888bc1000a1de200ecbc5000a34343a286e51956037465c8367076a170400e81f1807603bc5e3401d965a2d1c57987450d6a2c44002801d1a12342c5c48ae10d3e406401b820d1c1904765af80ef978a21f47cf852503e21084211800d083e2d1c206879100be2cb41f6801b000a04749698daf0f562ef4077818916220bf444e83b504622efc35186b90fc229921becbc510fa11f408e8bbd17764574596804b16ea11ec5a38b5f10a22e6c0778b110ac207d41be904f15e64024801901f23d62e2223ec87d088e2d7a23dcbc510fa45745968b7506d2012c51a8bbb023a2d7c5de885101de2c442b081f505c611ec1ee83df07c221c43c886c3134e26c46af8c271162274c701923b030e3bb223dc2e303ea1aaa08eccf1023911be0a2890b044511ae521937a88c306cc76c445986162602227c4911be1109e29088d5097d085e30383af089d053609382168083037c00d814d0a3e109c02041678ec2192c0b340f18ec203c40b3c7b702cd115618188ae889f113429b4441810a02042d5443f855a311a213c43f0a3d102e002885d111203221a9c30b06a6139a1fcd077266d0f9614781d6878b20e476343c1810a0e641958c1080130c24006842b00110eb65f48b3506de2d3a1d5c28329b90dce0c7840a80db0dcc0b692b705060c348da842300da01541d588230f1210ac1d6863707de0a8c153862d035e1034040857b09ce1654068893d2866480c11b93a1077727ec7e243ab82da0eac31b862d061a4adc8da8423085606bc2bd84e70b2a03442dc893c875b05b431b92b7061a46d4211862d085606bc2bd84e70b2a034406443ab861a06cc4644373810615ec1e281b309f90ca60b683d5236a14040c7806684cf0c3427341ad8f9657da0bec29b06160a9c64a410d9fc62c74a9d8b52800b00140868bc682531c7c4984117835a050a086c01b1066001408b8fe1025220d4418887d23422d7c02f8bbf17562cb45e187c9021a4b4c5ba865704ce48742e589f9171224cc73e8ff9142a2ef42ce8a52821b006c0028bc316be017c5968833175620c45df8117234221f47f08129106a2e6c2e18267110205f47cf811d01de1e440868bbc84cf1f2451a8b750cae0da490e82cd13f212a4255893304cd0c865df8de3171107b61f089a2823b408c3af811c82fb2204206857d0075045e08b832105ba21f208bc329000a2e6c1b9817d000a04a44198835107e2dd45d58657064221fc02581ed165a37745888f4315e631141ee811710f907b6002832110fe036a0bec17d000a0ca40f68b75173600145798129082600141d58c45178e0f7408b8bc0875700141c7cb2d066300ec02f8bc683db20cc0028baa82fb20cc0028bab000a0ca45cd800517120cc41b9817d03da1f24002838f1d3a2ef21c7c0050ebe30fc5e34373800a20c45df4331800a04a4419883109b60cc21a8c141016d0cc60f689f5177e2dd42098bab16221f2410c8371258e2632012c025163d0ca63208321800a2f1a012cbb9172e1a5c5804007804a001c658431f800e3fb2178c007092d0ba600388068593009400382c8856b009400382b485af001c01284a28597001c012847c858b009400389428477001c11d42bd800e3502158c025000e29e20ddc02503750a960128007094100b6003802c853f009400391e2850f001c01282b0842b001c012821484db00946954267800e4dba125c00719a90926003889e848f001c4e3423d804a001c8a0422b800e00944ae4227804a001c18f41f9804a001c6e741e5800e009428541e1800e009433441df800e009484d41d7800e0f920e9c025000e0af20e5c007004a289a0e0c025000e42420d3c0251519061e0128fd882e300940038fee82c700940038c14828b009400388ce8283001c01288ca8277009400388a68267009400388c480e700940038072824f001c4634053800e014a091c007118503560038c32816f) (ReplayFast.packedGroup 6 0xf431c87bd0095007e077801f022f180c193401f8eba007c00289051b92045a00fc005111a007a077c93d22ee1f12070c2c7046100960128b5481b31a142254001800215ec00295e0815b118c42340a796fe0dd45a84087810e3ec4052cdab060a18dc62382831eca05fc22b80e31a79021e9698637178a34048d08a4b25a634040528dab014e02b46df83ed0c6e21044f489a1188e2f0c141886913ce3ba40708c5b17122efc5798a3501b215643e483871ae6200414382d5177a10fc04381ff0ee5038631b8b2c81bf34d4a3340d98c6e2eec5c48af30ab24882056cd011496028c0568bb503462f3a056c0a3014e4b4c06c80df015a2e34043805d171102b696980ad17b6021c02e8bc4815b1f2426b80ac81bf340496980de81b34b4c68080d901bf2f2c5f18b8f27023a9a06cc0a51a024b4c21b87c901b22e54a088b871452210479589e713be316c6678d991946362c57c887b0022037615c819b058903663e486bd1a024b4c06c8c7d175a2f4462d89e722dd036626c80ad8c6e2eaa053cd0125a63efc051939a814b4b4c5258717010e3a7a051cdab0be23ec41f68c4705060c34068861b07a6117422b8158810f1adc3d18ca10db2124c31b82730536311a025c49126ba20a43e04033870a00ca022c0450b9a4682022c83f1f4e2fcc5fe85c10096011202fd3211085012e13d8bb928762eaa022d2cf0f8100ce39a81f5186d008613a82a104ed00761cf8f76803717dc085855b24ee16f473b9174802b008400a8b11003a2ef441f868300662e6c43e8bc716be4b4c025801b00be2dd42b08b2d03ea02945df94970f922d1c8d583090f22029c57980451712249404380a308f21b144d38ccf188e07342068f64814f0014184801b25a6181c4df83a30ede028c27694ed01b102965af805f003621f442892d3002a0074623886910da0a0c27d8301041210fa04ac7cd02c5021e341865918263f82022c2e30ca23d52019c83f178e012c00e80150ac200cc5a38bbd0d062c4451a8b5f00be01145968b7503ea0daca4b904f177e2bcc42a8b89010e170c0488baa810f0b8c0fa86ab07c20f7c1b589f3090e0ba4488890f19b2309c8648211053d011641f888101dd00ce5e386af107e012c00e80150ac201145de8585162228d45968087171217e49fb8b7500662bcc5708095028e2efa04ac2e30f92282c8d588eb129226d44e987951c1640b496895151002066c1f08186806700540028033074632bc5af40878b0a1a0c00a8b11003a2ef400284c315b22bcc9fa80e0808b00745de8683002a2c4441f8bab0b86021c5c48045178e012c26c8bbf0d5e2cb45af8ad90d9a2bcc23b80b507460c2400294ed02aa0d7c0d287be810f1a0c7f08bab012a2f1c341883f010e220408e4087977e20fc0258015162200745de8a3516ea021c3e48e2f044e08f204acbab0d063f842c2801d177a00545888005107e1d440dc8af3014e0d9c1ce839716ea2cb40528ae103ea2f1c01d80e700960c2404a840d06ca08344ac8315122102562e1801516220014968894717821ae404a40a783722bcc3a88015162200745de8005107e02940738bc7009632ec5ba83890076017c1848b2d06c20d7c0fa820d081a25646a392d0814b1a0c7f08bc715e62eac00a801d000a32ec5ba8bc113c61ae40538b2c812b333c6cc887b1e6e1682043c6af165900865dd84c508fa2f1a00ac01d177a00140108b9b06622cb400a869d0d4e2e2457984db1786021c3a98bbf014a2eec2ff809510c22eac3e483b3074255845a386572aa5029600280211736005434e8b89010e1d4c5df84db17860cc400e8bbd014a13645d540a58ea60014353869d0bde341c79383a1084d021e0108b9b000a00543538af3208e217442f8bab0bfe0ecc1d08bbb052e2dd200ac4db0029010600283b71c0100560108b9b003a2ef45e18bc710fe037c4408bbb17562dd400a8af3076e26cc02084d9177d00560108b9b003a2ef49078b470742010426c8bbf1782005401d4041800a20fc5c489251e4100865e3804117760084579801d177a08e4002883f009655ec5c485d7090a021c4408b75014a2efc6038bab0b123f8431340a5803a2ef46d185590e5e12142eb87c90a36083a043c02115e60014abd8b89107e012c0208bbb003a2ef438389dd177e559c5d5404180422bcc002860d178e21fc9044021871e001401085df0b92176c5c48bab17761da42524021818600745de883f00422e246ea8cd9133601045ba8bc7009627345e084d5177501065e38bc1107e220416e80ef007500860028769178e00841d9925c80432f1c0618311023e00745de8b7506fe37ac4be898719b2309c469892d1162266c11f8021175601045a3900710fe10ca020c37f0186021c7bc843b24c500865ba837f107e012c3b48a3502e61dec5dd8d73074207145a3865703321a3c0f68186803b00740108b7511022f1a010c021178d00de0a1875d0c06124435484f8804310e400e883f00960014596802102622c440208111007600dc5df8ddd168e50d422c931b10b24622020c1310082050a01bc6b500420014088882f061a00ea010c00500422efc35a8745006e1f1c43e8f6d0f46076a01bc021177e1d1435a801d10fe3f845d58b2d1776006c21b8005006e02941db8dbd2b1a26cc2e080dd1b12302c11680ad0a8a))) (q (q (ReplayFast.packedGroup 6 0x121405a8ae1062e2e24178860b162231241cf801d007e056c0db80e7089245cc33381f881bf00545e2828704c22eac2e387ef0a1202ec5de884d243d02ee5af8bc717821e8c35b8647047d02860f88b75002a2f141c08287054209845d585c720fe278466c89eb116248c44ef8c27199e279c7748d6b1abe2f1c3418a15241a3de470a80f71e8a067c91e80df017623d447b81c9189208540a08bc116220b6c3e780a10e2e200206fc015178a07c45ba826116be2f1c0cf828717560e0483f89e11ad627ac45882a11e8a277c6138a1501ee48342e38cd92462333c6af844903320b8c5888c4902c62f040e487a30d6e037c61d41c98fde00545e28a35177a21343c982ca833f0a1c00a8bc503e22dd41308bab070241fc4f08d6b13d622c41508f4513be309c7bc920d0b8e33649188ccf0d0628d406a88f70392112462481f88337066c0cf917284f70c0c13d8b5e85432f1c61d840d03e2195c5af83091eca2f0214cc11119b50a5e08985be84c309845e140e9802a2f145ba8b4706ea30344ef8c27199e1c8432b87c919a23cfc1a180e90b3e2eaa143d179173509ee0f88b75002a2f141b3838b07022f1c5888b2d07e61bfc1964261978e3d9c5af425396be2f1c34a84471781093e5e18015178a1cec39c8721109a2c445c48bbf0d6a327211fd51304e508ae16882278366151c006421b995a005440b881d05f21dc435c87870426085e18683d484270a14141816b001a13fc130421188422552107cbbd0e362efa104c015178a1cfc394873517122efc0a48bbc804b1fbc00a8bc5109a00545e2873b0e722c445c483a5004907c65e382dd1781079e1fd8b1083c700545e2837506f62dd40808af283b748e41a040e98e4203a2021c015178a17642f38b9b00862bca0e8c1a510021ba4294816283732eec00a8bc50bc62e245dd8015178a01142f3809d15e5069640087fd052a143c06a41a381222efa0c2c015178a1cd438d8b110da22efa0b9c0ab171105a64ef8d9913ce3ba4299913b1bda46ca0aec0f90686067c8b64159876203340aa414b896e04442df41498e8e1ad46ca81490f4611348a8860311522f1a0a4c4910e8e1ad469b8d9525521d1c35a81e71b29051e1ac8ce082872fc45aa8f8d160104c61818d3882531ae4a6a404b8c0a012a08ec79d10461e241e38870822f36a447d41158442103c1a0410593d622c44ef8c270822064c22240ef9cbe3032064c0cf269d02866c78ca0813b04446a740998e3623042a78e2c806f00dc3c5407f819e2a5202dc09d068501060e8810702b900f60fa8a54804b0afc66e848f25c9007e0c281e2800b05ac1ea40018f8a007c0128001007a01040028b9700b617bc192807f019100160208001004a001430185730ec6102a03fc5ef000a222c260842710b9016e0208b55007a2f940128b011772016c34b8b1e80b701040008025000a26dc3b289570815010601e800110fa2db45e3806d0b024adc5308c2f050605bc3c58985006f140c0064001802a15ec01b8015000a01045cb86030c5a000434e8769142500063168bd3003e01045cb86030af62f745f78be50e32417458f8001167650f45b6805b16aa2fac184806d17ca00945808585003e2f7452892b70c6a0a0ca90816f192a2e0c4c283dd001a40b468a894b04562ee202dc49b1d0d0006316801f00822e5c301802517d600040648b6d060a01ec2c94041808218b45e9404189862f94341805b1c6a130c5f2868300b617bc0128b010bca2fbc2ac801f17ba001431a84bf093a294c4dd89a10d0e196410d4025800a181c012957b008226cc3b28be500fe45dc02d8579002a026478e407f861a2db2012c025200a01fc5e380a10c5a2252050c02516da2f1c2bd9435000a26fc3038763013302643e0407f804a2db45f58681178d009658f8607003e2f740028b55007a2f9410c80251fea222c5f78d8b136a2f1c2bd82130e3e2cea012c03d004a007c03f81050ec6526203fcb83163e2d545f28219003e2f7459d885b24b21d8c5858b96807b41dc01bc00517d62db435c8654804b2d540028e01075e2cec00f860706ce33046168b1f17ba2f1c2bd802517ca04a46264025800a181c42e8cc1004a2fbc5b68bc70c7221f42c38c2f09f608c2012c7ef112a18b400a401f800a007c01b803d01421d1435a87c5004a46a44028114804b028435a802501de2db2012c0a1007a1f140128745022e17fc45286b507722f1c03f8252822f028401e87c50d6a1d147078bc700ff01fc5f540ef85320052050c037007a02845e3403d804a00dc002803d127a1f1400a857b00760c246898bea807b00f400280ef16aa26fc3e2407580ea0052077c03d022e03bc58f80410f89045e10b87c481df08e419b803d006e007c00280ef17ca1ad408ac441189d03be0128b8306e208e42098337006e007c371805b022a2fac3e386b70b063e6c6284025978e00945f286b515122db2012c7c5000a18b401e8cc1006e007c02d9011136e009202dc16917dd00f601b801f0eae1d1415b8bee806f1f142bc800516da1de45f5401f8f8a007c2fc875d0af21c0443e401f8f8a007c30183f8803f001400f8037073a2a043e24037803e1d74002803d2bc618241d092df006e217201ec117003e1d740028ab125be113c193401f800a007c307957b2b22093c42d805b178e) (ReplayFast.packedGroup 6 0x277c66c8ccf184e08741a08bc1041a088408c8663028a239403b824f2192378407e4119881a0fb449381cc813f2f1c0088015178a006c5dd80a1173617645af83ed0dc600945968a350232208c413883b02460f541e98b47178605843e487211d22279c4ef89eb1dd2316c6678f29025621ec84c8bc108363d9476586eb1d0e084c19f8b11013e0a945c481290a4e1544acc949c8253006c5dd8015178a3a444f08cd91abe176451a816304962ef40b28128825700545e287210f92006c5dd8e9113ce316c7948ee913c233646af836f07aa176451a86630cc22f047b286eb1d0e088458881630ed6092c0e08bbd28d615640c18b8902531d842284119978202845cd801b177600545e2811917863a444ef8ccf13ce316c77489e119b2357c39080110bb22d7c0128b2d086e28d408887c902520734375876b05721de45de8c6d20c6049c49f83e3025e2bcc9268b4708363a1c432824903a104a65e181290ef22ef2094c6590f922e6c00d8bbb002a2f1474889e911e2279c62d8ee913c235ac66c87210bb203a45298b89093a16d42df85fb01ce2bcc5708387026a1a1491387fa82470c6c44283ed027a249c63994a304d504665e3811916bd00465e38b5f002204661f68927178100460508b9b00362eec00a8bc517863a444ef8ccf00223f840e64011975602845cd801b177600545e28e9113ce316c390843713be36640cd87c915f2196c51a8e050dd60ae400882c481432f1c3718015178a006c5258bc30e422f04043811918b6279c42080a1008904665e38a4b17861f2400a8bc50e4210dc00d8a350dd61ba424e8119175601147f084a90e26210479589df0022333c06e81cc82332f045e386e3010e2d7c00a8bc514962f0c3908025165a17b405089df199e309c07b81cd081a0c3407fcf65188d03de00a8bc50cb221dc76b85bd1076039c10e8b4681d312142f1833d24dd028600a8bc5004a2cb400d8bbb21aa210c579836f070a02845a340dfa8d60b92065cbbd0d6e0baa012c025178d02ae1f3830506660cbc1d2820680871e1429f853d1c0e27fa012cbc100362eec00a8bc507fa03a40218bc3004a0c0c055883b01be08340888d1302622ef45df8e1f1996362a055c02501fe0e445e080e91786006c5dd83fd00862eac7f080ab13be36640568bbf1072168c0738d2f16bd02b64ef8ccf13ce316c3e481cd1c9210340738f16804b2f040748bc300362eec1fe8043086e00545e28b47015a1b8c012811901ee3f847538b5f171202940f180ca81ef2f0405686b901ed04665e08119014a2d7a08cc015178a10dc5e083fd00362eec02180e917862d1c056802516220de435c86e3019603de41b879f022220ba065cb9b002a2f1442489e91342277c6cc89e119b2006c5dd8bab1fc228246dd8e411d4e046421640ad968e2f040748bc300362eec1fe8043002a2f145df80f70f92032c58883790159032e0658bbd1e062d7a065c123016a0e945e08b4700362eec1fe8043002a2f145af80a5132e2e6c0f48ab51712078c0654123874a0ff445e40ff81ee00945e183fd002a2f140458b110e6a36c45de40ab860600545e292b301562e6c9c58af281ef2efc00a8bc501ee1c845e140f7802a2f145df871b0e52079c5de40e987fa249a06fc83b07220bbc5af40ab80362eec00a8bc50bce2102050c0ff1621007600d8bbb002a2f142f1804512de2e2200dc01d01562d1c0508015178a0a1c00d8b2d04a60a646f08af281af20ec0888d128157028400a8bc503e22dd4130801b165a0e0442189df184e333c4f38c5b003a166c3f78683066e104c1a180ab177e03a408a81cd0be606745c4825903c102ae00a8bc504c20a1c5af801d04a602ac5c4922f177a03261868a06803700545e281f116ea098406b8b11071636444ef8c2700362d1c5af80c9177e195c62640c99782007405dc83701bd006e5e380d7003a094c5af83f3003603245de86471876080c05d892a81932d7c00e80c9177e2f0441d80df822204a2064c0d716222d7c1f98303002a2f140f88b75071609846c889e718b63ba400e87c914a631d424e8791019229f45e0815313ee1a94a2440d796be2f1c37f817f01932f041418c3a81771adc5e040a1803a09841298015178a1c8439c8173177d00761308015178a2f1c00e8b2d01762ef4050873b0e422c445df80c90d6a1ee47a740c998762f1a050c01d165a2f1c05d8bbd002a2f141438bab178230ec05093f0817702ec00a8bc5050e2eac2e382610e5a1e4c2438de68177032400a8bc5050e2eac2e381f116ea09843f780bb109a21044f588b113be36644f38d1713c233645de801d178e0a843418a35246230ec60d8f95051611fc06a812311ee237406b8b1105c611248ca80b90256074c12640d793c233641438015178a2eac7ca80b5178e00745968c3b0c8a07f49f78b5e819300545e281f116ea0074596837504f62d1a05dcbc7003a2cb400a8bc5050e2eac2e381f116ea02ec1b3837507160e345a38b1115e64f3c10080c9016a035c7db87b70e2e1b7c23c8d22817700745968bc7002a2f141438bab178230ec60d80a188f2322200ecbc7003a2ef432280ba803b037c0508b4703e22dd400a8bc507020a1c15082611756171c83f89e119b227ac458923113be366466789e71a2e35ac6af8585146a306c7ca91b90396)) (q (ReplayFast.packedGroup 6 0x2bcc01f815108860b5417382791e960e7c5a3415180222dd400d8bbb038a2bcc0de8bc1178e010c596811913ce316c32b84150da2061404e8141177e1c4c5d540db83da21dc898400f97822f1c0218b2d023227ac45889e91342278466c801116ea00545e2801b17762d7c1c08a351c7a2e6c42888970fde003c2418c4702a20a2c06d41519782004400a8bc50036010c5968b5f178e04644f08cd91c7a2e6c42888970f3a311c141886d0e6638b455681e901ef2c44071c2f50559003e008801b002a2f045e38a35178a2eec5ba8043165a04644f08d5f19b2279c61e8e3d17362d7c42888970fde1ccc4f588b113d226844ef8c2707021b1436081f701b6154c0078e310d0e13245798bab093a17c407b40db848e1e5c0f681c3138a105c20a854d00e502860fa8aad00660c5c0bd82bc8087028400a8bc500362eec0218b9b0bb22f1c0088b75146a2d7c06d830507e6090444b832f0fde0d9c84489e113d227ac72d8cd9134222c42c4847901c6195c0a893c504022bcc5de81c50182395471e8fe70d1e11142248661051e05ca0a8c0110cae2d1c5e38bc10f3a2d7c00a8bc51622506c5df84fb02ae056ca7d40e3802a2f1400d8bbb00862e6c2ec8bc716be00445ba80a107e60c1419783672112278466c858913d622c44f489a11cb60c4451a8393072a2c4457981c50182395434788770a1a451c1f28444814300545e2801b1776010c5cd85d9178e00445ba80b516be2f0418283f3031a396c2c5864f06ce0dd41c58cd90a422d1c58889e11b1a02845de404380862f1c6238b5f1782038c141817e80872f1c623828b0c92370c2018bbd0c96113400a8bc500362eec0088b75146a2d7c5e080db060a09049ff8995050628bc44b832f03d207f40d5827306ce2c4453088230d72464439a92b9177e27844f389df13d214146af8d1718b636644d080430d860d245d580451fc205420b9c0d512f1056e3a18e7282a31a1c2d08529059104f638d838103de48e496091311d7a1444123412b90720c2469c84fd26364bfc1b24129822204760858309106e42342df8e7721b20d940a8835302d63572063c01b177600545e285e715e6178c5c485d91736011410480c6823300545e2801116ea0e0400d8bbb211233bc86a884510862e6c5d58af30bc608245c480c796220244078820e80b7046446c805b018e05ec4d1411991ae050489782bb068d032e2ec8e5a814300545e2801b002206e470f808b177d027e1818dc3186a42b203ec3950606370c61a8c8e805706f40cd8444804f176489881e4804b00545e282090e36032c588401180222f1a00ec8370e15004600d801d002202147e44011803a00940088b5f07da0c3449d401180222efc00e802b175620dc08c8015178a006c5dd867d0972151c79a89cb02b62f0a012cbc1004a2f0c4428011177e00740158bab00361ae43eb879d1c3647dc7af853f1fee2d7c21183ed043500960088bbf003a00ac5d58837003600945af8bc10d72009c33e84b90a8e52ac673807c804f2f045af83ed0106108c04f4025977a00445df801d00562eac08c8015178a009459680270f8e2f040948b4706de30244f489a116be0fb403b80a100222efc35c87ef106e006c5dd8015178a19f498480470a5e52ac5c4825b04ae3ce463f4027802a2f140088bbf003a00ac5d58837004a2cb45e08129168e0dbc60489e7023a3ba4013411d80562eac0088bbf002a2f140128b2d178204a45a3836f16be0fb403b80a18106027a013c6b900362eec00a8bc50cfa011c2a3853f17121e1c3c880268057007400d859b0cf100760088bbf002a2f140128b2d014200741c2812b1621007600a8bc5004a2cb40088bbf003a21144f08d6b1abe028441c802b1756046421b8a35023a2f0c5e086b916be0fb420f8309024a29741e98f6516220814109873b027a1e1c72480e706ca1bec6508bbd02c307d4016413d802a2f140088bbf014200945968b5f024a2c445e087910f462ab45de411d978202840088bbf0d721f5c3ce91f70f122d7c1098a5c814300ac5d58011177e007408c8015178a00945968b4706de21145af89df184e04f4525888501422e6c206842301660d0430b849d1782083408e8f7e827b00945968015178a00445df801d023200ac5d5801b177628d45e1813d02c22ef4426836f108a277c6678c27083227a44d08dbb13c235ac6af8e310d1215440a08173030e0af49154173860e05dc18c4161823200445df8015178a006c5dd814902b73a9c5c4413d823200545e28025165a00445df801d06de21144ef89e9134200ac5d5801b177636ec6cc89e119b210dc5cd823520e23a9c2d84123830e0c7c34640a180362d7c5258122805700ac0088bbf16be02845e0412b824a2d7a015cb4716be00ac5e04119978204645af401d80362eec00a8bc50bb200745cd4129906e1ae411689ed06560c2c862411980222efc00d8bbb1fbe19640158b4701430c240888d3880570fb40088bbf002a2f140128b2d06de01dc01584b9013d00ae088836f106e1ae49e385bf0b82039c42289df184e0d141068715005606a410b409f861a0f541e9816b050a3fda03bc8370d72103410887e1097227b4385820d0e2e438a008c015178a0094596801b17762f1c5af80a117361764008859b013e103420f8211168e149c1b7884513c2) (ReplayFast.packedGroup 6 0xf6416882ab0f1a20a4113862a80f700045f89415256e2f4c2ec8ba880c705bc5b6405596da05bc0008b6d061a2fc402a8063031e18cc0c6863919d24ff45e9808d023600340698b831a2a53b49c18e1880ab00045b6830d17e222cc0258b8300aa140c68a862b177219643368bd31caa2c0403d84e701ce53b42d18b5511a20dd46b6407b81a2049202ac00100962e0c04d807b16da0c345f88a51001a0abc1428985180a031c1ed8b5507ba015451983f100b20b0c1ba84fb0d6e2cec772885b108a33dc5f2905d00ba2fd45ee81ef077a041479f82a5172d01ee0008b6d061a023c617816f009601ec006828509f62b5402e82c31032206c3548892811f2db40c7818319d201ec006404b96da023c025811b80022ea407388b316da2fc40a18211083e108c2818d1500f62d5408d862b17722fbc32c866d22da2f4c1b78ea7167600a45cb414380022db418680e711662fc460e83d507b6547c59d83dd050a145c097862b1602196436594ed17722d541b7916c811f2db4025808f0285012e95b804b0c6a0eaa047c001016a2db45f88ba9024a162c72d8d1519b208444f08c1d011e21020a1c8b304ce2db2092c00117522fc45dc80b51f2a33644f0914b16da396c9d5808f019e2c040a1838d1706107c60e408f80022db45f88b3b070240a41b78b831a862d54092814f17ca1c845f7408591663e5405a826680f700045e388b316da2fac3f78bf114a2149c3ec830f0a0605fc0428bdd0c562ee47b48b1f0cb219b45e98045108227844ef89e91abe33646cc89a10b461a1c073807b22c2496c54e81750f222ea47168de9243e07cc0b9407b80022fc441584e7016a3e540198ba900f62cea042c00117e22fac5b68bc702fe22cc281862b0cda011429c865917720c3c5ee814f16aa021441586b917ca05b470f89df1b32168c7cb80e71602139c0688db3011d02160008beb029e2d545e38bf116da02140bf88b30a0618ac3368bd3010619645dc830f17ba458492d936d153a063c3c88ba9061a4ff40c28d3f01ce046c702916d13160dbc6af8b3b1bd204045cb4185978e2fac8b0818d02af22cc273414f978e2db40a78a6102ae003428188b302de0614336862a830b00045b68bc7029e29840ab800d02de05fc5dc8bf10da22f941878bdd0e360c24022938302da387c24e862913c2277c2b28d5f1b323dec2d180e7030a496c54e87911e8e023a0c2c001178e22cc5b6830914ea208c4c484e711260634617881682ff05bc68a416d80022fc45dc8045270626642d0414f80021b445f2830917e20204215806d02da37445d483d5236a196433781b10d960114194818f177230bc03385210a3a023c05985a106ce263c1ad832318b608343c387c70de1023e00088b314ea1274314808f09e6139c0a7861482af0a1421482d282a70fbc13f89fe80f3000438b8b810e522c246cd8079001e0c3c5be415186122d5a08cc605089d03de116883906161ad413240e391fe061a03fc97716f100ee415807e8003000401d407584c60f32000c00100e90386070933b07ad031e29285170f15017e0b7800e80030004007404b8af608442818635256e18ac966828304560f64415943e800318dc0004043837a105c222401b83f20da4225819907be0d4200ac03b16d500461fa828301c5003e00a8bc500362eec0088b75178e010c596838102322d7c4f08bc1001e17042ec85e30bce01140638b9b17122bcc2268851112e21a40258bbd1b4a07d4588830d01a2186c50d84e703421efa007cbc1178e010c596811913c235ac0088b75002a2f1400d8b5f0702003c5de805f112e329c1ee92cb062e07a4290894e80bf2f040218b2d16be003c5de805f05062f1c3d186b70232278466c8c4717362b242c48a6d08f21d6c36c405f978e2f043d186b700862cb408c89e11ad600545e2801116ea0e0400d878d0f12150450b894f0db207a418b83dd194e202444b400f80362eec0088b75002a2f140218b2d178e04644f08d6b17822d7c51a86bd02b6003c44b884d00be02c44288b9a816307bc003405f802a2f14008801b112e2f0c5ba8043165a2f1c08c89e11ad6357c1c0831718623092012cf490f1a1e240ab854102a5003e00a8bc500222dd40218b2d178e04644f08d6b02b6003c5c48bc119b22d7c0a885091fce4b2c5cd8c47050603dc012801116ea006c5dd8015178a17b43028fe11caa2bca012c043165a2f1c00a8bc500222dd41c0844d17821e7402f80b1004a2efa07bcbc100862cb45af8283178e1e740f481f501ed056e1c091dc82a31fbc0078b8900362eec0088b75002a2f140218b2d07022f1c08c89e9134227ac45880db13be366451a8247016e049c0298aad124225ec5888151030a2bcc0ad817f082e195c21d8141013a37d45d54185838a1fda0bfc01b177600445ba8015178a010c5968381178e04644f489a113d622c406d8a35016e1fbc5c4815b02fe05cc4eb814082ff2f1c0218b2d0232277c6cc8ccf00362eec330887b0a661f440d18baa82b72f045e38043165a04644ef8ccf003600445ba815b168e1b4404e8bbf1fc20d2a0adcbc700862cb408c89df184e333c00a8bc500222dd41c0801b083204540d18fe082a32c443b387ef178e010c596811913d622c44ef8c2713c235ac00a8bc500222dd41c0801b17760c5c92181e9038a)))) (q (q (q (ReplayFast.packedGroup 6 0x1adc0c8418d8ec2572a0c4ccb50319029e053817e82fb33ec0c141558aba04920a8cce50235053e779814e820f3a3c00a40d3aa621092066d4bd02ad02b688b80d2811b517c0924085a7120052040d2d7084901e6664818c80bb300408d40579a860672020d15d005d0086654818c80233f940e4836700820e041c38b7715d600845bd801116fe00e45b785e324de277c6cc853b01d614ec5b9822d16fa015c07381072622169c24e86a080af05447924039807e1d540f840218042004602083811fca07245c18b5716fa1e740078a3b02fa0042010c04107022ddc0108b6f0bc61c9c42089e91342279c61e8ee9070e2bac7f2823903922dfc2ac80571076042c088805d0cb241042df8b71093a3a5c26484d1090200e445a88b71172240c47c868f032e071c15a804f0f310176020838100422dbc5bf8b770bc61c9c744405796ee178c393884113d226845b980eb1d050086371804107020e1c5758fe503920d9c04e804516e603ac010871700ba1d9c5bf80ad108100860e4804107020e1c57594ed0042083402083811fca07241c38aeb013a0114040805700823f940e4856507020e1c575809d16e600fc1b38083224218145b880eb008a2ddc03c89e113be33646cc85a1093a3b8c2794079813a011470f884100f22de202bc0211fca07241148add041a01041c0838715d60274022805701032dfc60189e718b62dfc39086e321061baa02bc0570081008602083811fca07241c38aeb06ce02046cd8021001a015e02b802e80430d9c0e48fe500820e041c38aeb29da020401f8021013a03ac5b98045010615948908605010a01e44208b7113c2277c66c8d990b4212742798479091e16341858067016a0234007408580820e041c38aeb06ce3f9401f82750042082a040c03f004209dc04e80eb16e601145bf82ff249e300caeb8a3913bd01067f281c906ce2c941c68ae501020114595807102aa03340428b27007e06249ca8041166e30046018f2b015a039c0d98b2313b60d6a0c4c30b0eaa3c940f883c90dad02160408b2b02aa0212040cb25071a2b945978fe50392027459380811fca07241068367164a0e34572810b086a4e543938189093a35f40f341899fca0724114810b022220ec2df816f8d96003a040c1c91fca2c941c68ae50102078a042cb2f0bc62c947f281c90b3601c4066816f166602144ef849f24de2cc459b8617078902167f281c906ce36642d180e7010905be0f3845f13bd05567f281c9041a08b49ca8155164e1c9c78a41559fca07241169395041a2c941c68ae50b3601140208b371802300c4f38c5b217e1baa066c1c907020e34572810706ce0d6c1c081c908562c8a042cf2501030c24591406d8c56003a02bc1c907020e1c575810701020d9c0078b5708562df41918056808307247f287671b3600fc9ca836703ca021403680410ade3df44418aa90a8a205c81a8c530f3a307a036cb2506ce07247f29395010a00fc597809d03422cac066808f13d226840aa806d010653b489041558a9638c2066c0cd1669021659a85fb165618145948b250c1601c42e081c91fca0d9c59180cd011e27844ef800f19b236642d180e702de021202bc79d24b600342158056819b00fc3b386b71146317ca7680cd031205520f8c22d061627c4010924f1d51079e393845283cb2cec01b83811705078e41d810b073e0d820f0c82b107608bc0e641d38e421baa0e8d3e30ff1073698d836480c7186c031401d8d720072000c001075907260008bfe821b000408641b98002361a0d9c00104b906c6000884e8357000474f41a98002312a054c0010151068e0008ad080bb000402e41a180023e920cfc0011f5106760008b1c833300045e8418d800229320c5c001112d061600083be830700045a9417f80022fb20b6c0011121055e0008b94829f00045db414380022fca096c0010c3104960008ba68237000459c410f80022bfa082c0010ee503960008be281a700045ed40d180021dd2063c00117ed023e4228e1f07022cc203dc38d21cd01b63b38d92805f00bc5f54005861a0012031c0cd09cd015609d89ce80970dd461593ec805f00bc5e3403780022fc2017c06300022db4186806d005e30141ea83d90506505495b8037001a34545f98054806f22cc0d981af0c5653f4273402f80022db41868bf100962e0c01b838d07020dd45808b3b16aa00bc4598d26806f00040258bf100da2db4186803707de0fc42808635175222cc03d862b00aa396c0d88d8080972db41f4807b009500de0368b6d061a023c4c288b3005e139c0c5810f135e0f1c2158036805f00040368bf129da00bc98d8b011772175402a408f97062cec1ee806d16da0c346168b55011e00040638bf116da0c3445984e701ce28544998939129627ac2228845025a2c0430d914b0c5a4fea063c00117e22db418683191246309c10e80e702ad023e0008a4116762fc41ee80b5031606fc0878c6300ce26bc1e3871705461e2435c86b72a9e3f145f283bd18cd01b60008b6d061a023c28085030efe1e0c3bb83db07b24e7c206821118b208ac1ee83f1001a01b42158bff1166063c7c783731dca0a8c27380b501ca2fc459d8ba9024a42842fb85dd0b722e5c41b87eb046e0eea047c6d516da0c3404785471166505495b822b07b60a1436589c1024a139a047c283236a) (ReplayFast.packedGroup 6 0x156406f80bc81bb176438b810d0e921d5405690b50199020e029836f021a0ce40e98b330eaa020c06640a393be3664667805306de2cec049808d1656081459780711c0a098c19d887a812701640e4802f110a08fa034c0531ae2043c08d4059805e000410d8a2e80a72d5402c805316a2072421b90f90f5a08fa029c053019a060c0498b491d4e01640e484371642060c1c38053019a01a40498b4916aa49bc4ef8ccf000227a44d089e71dd2278466c85590bc61af46b88a1d021a5204051808d0436082434780dd00ce05dc797946681bb198c6ce85590bc61ce434781c7034e23d43e782b528d605342888ee0812700bc0e4805908020002034c059039200bc8ab8053019a060c0418b4880b3060c6b881c900d20164086802f00eb221ca8782f3187501a6017818300a6033403a8ef1169249bc4f08cd9015a35c40e4800101265204051806881273a9c0c1408390ee3a9a03ac0ad0306014c0668d7106ce01640e4810d05f235445a4849f13c233640c18053019a00bc10580699c7a0232029c05300b307245aa83ed1679014e0c18d7100ea07245aa80ed0392060c6b8808303aa01645a4807501222d340348ef1012602b4390859b00a60232049cd710bf6043401f81c9031a1d840d080670a3a13e203ac1c9030635c404181d5039e043401f8367012606343b081a100ce01d4081409383060164a408045010606dc0348ef1169202b472b8fd08107060c0348ef100b2072421b8083169a1c843e48093015a0464022814f2902300c79589e713be316c6678d8b0e26037443d4119830635c408681c90bf6186c69040ed81460002049c08301da060c6b8810d007e07241b38761034211a408185fb1a42024c9a24103821a1d840c180691de22d343e487211ae201645a4803f008a053ca40811902b238dc77d408381da01a40c18d7100b22d24086803f03920d9c3aa8091029e020c0c681a10d6a052403390cb08a205640b6803108d9020e0c18d7100b2024402280691de202b47e889df1b32020c24e80488107060c6b8810d01221d540348059007e0d9c08186052146020c5fc4103830635c402c810d012201140348ef1169202b47e889df1b3205f40a78755007e0d9c04681591c0a13cc07384790efa3cea076c21b16a90226100878680d3060c6b8810d00d2072417b80891bee22145aa4069839204340c18d7106ce1d9c01f82f904f24ac41ab806881130ddc3b382f9059e44143ee810280d32d541bb82f90fde10dc87c8cf908e601a4aa781cf0c2d01d686d822a80b3060c6b8808900b204340e4836703b201d41798c3b16a901d6238888716a901663058367021a00fc0e481d902be35a40d780ed04ce04340e483670ad2158c00682ed00b209dc13781bf16aa221c03a42678c1600fc27b84f10b2e1d846d940ed821a00fc3058367039207646b481af214612cc2d9800d00b20bb413b84dd16aa221c35940899ae204340e480892a0a1524230837680a735c40a785fb021a00fc2618a1d16420d9c75185d913c2279c4f48d5f19b2316c4d08c6d04d6099c347854b0a56155c07680c506260ac40298ebd0fe2259c23f84ad0dd103b62c8847901d9099e75189e119b217646b8836704cd09ae2ec868904cf06dc78342639ae20434778808d0b9a21044f489a1250a033401f89df1b32168424e81590f9214cc3e782630cbe2d343aa84f308f24fc2131c5a1028a32641598ede82b31a0c0ac851d0aed0566046854b1de21734718899d1a9a3a44420872d015a056468f8b3282b31a0c2a5810d1ae200440ac85cd0b361a0c073826706de520413142678b36039c69682638b46367c4ce868682b300fc3b086b5031a0564033855f0d06371c2ba426186220e1402b416782ce00ba12ec3950e81043e1b6810e82b307540ac425b80be1d6c036821b0412141ca9a80670a6a0bd43d8425984b2017c7e0425984b220ac02f83d484b320bc36d86df07a21d8428a806c801304441848e0900be33a4004816f27a201b425980ae84af21c410492ca84a71ad43a48f7084a3086c1264249aafa0922127c50f0a220b7a126c20900cd09264ff8ce91da9065e1f98f231a6255f41978333072653ea0a9c11104360824033805f032e054c067946102de06c2120c1b101ce382a089c113036108fe4388209148508f622281c3838606f41a840b98172006211dcec116361cfc5c9403b86060e54a768f25007508ce70882bd1c4108ae865800c811335c4044810c845308340e941479d46278466c8f9480771ad401d408b8e9a0c0c41c836106ba4afc0a381af0d6a51840068c97065e10a4381808b0f66102207bc7fd0a1e2002045c3930da203dc381929500ce1f0c202808a844f1ccc75f421d88f23b7a0d2c9d505ad013e32e81a4809b013c0264147869e051a030c0611cf5003e30e800e843718f400742178c4a003a10ac61f001d084e311800e841f1884007420b8c6e003a104c63b001d081e33b800e840b18c400742018a06003a0fec501001d07ce459800e834b1f2411e404d809a08ea00bc017034907c648e801483cf1614119412599be0492018c7550061079674d8124810b02147d640638222018a0f1c75b18bd051e1aa8146836720ec22c406580ca11aa0d0c76104a1040e3aa81028033006414f419d9bfe00520cbc0651329027e1ca809e8323)) (q (ReplayFast.packedGroup 6 0x14c04a814102ea03b415e805100e900e60c1820504162e9404889f91a9a01ec7518fe903a22bf401c81b88123060c1058ba50bb22f640278205014e2da40688091017627844ef8cd9184e06640b68e3d172505b641b84b702da1f8c3f0816f001a044414b4199906e4a8c859887b01ce38f40888659215e2e4a068cb69174a1764524818b26fe2ed443d8041081a4a8c0088b3710720c24844916d1c5e27840738cd91ad60d947f3815b045a091c5568b1a814f013c06880a702220c2c69c416d906e054425b822f022205bc08cd31b0b7d029e1058183174a176404889eb116227a44d089df184e279c61e89e1106e1f1c5ec8a49009e1ae437192a3014e05b410682bb0e2a054424e8b93216e14b408c855300aa23043319131048d05b65a8804f16d2496405d8b368233357c6f740d18f8e060c1058ba50bb2292402786b90dc608140c5937f176a2da40cc81a1023203444f389df13d21e441278d171b3226840b685a12262004424e82470d420a54148820d045a091458d41a18e2e36240dc40d190721f1c5d285d917b2292435c86e3023227844f389df13d2357c66c8d171b3226847f385a10a6644c424e86a10e1608341168b1b01a20e2c261824301aa258462a84ae83332d440538fe90166277c2988c270159060e10291a0809f013c2124177a262443405b404f809e08140c5816916cd020e1028bcc809f020c102820b009e05da0bfcb710bb22dda0bbc0c7179a3a8c5d14119979e3a8c5d2404f96fa2d9c102808317ce013ca1489e718b62f7c0e9820d0232004406992770101046610280832852031c4f08d5f1a522f9c027859b179a277c66781570bb22f5c4f38ee917be316c0e9804d1d9635ac66c8d4d02322cd483580e9049625840bb8417082a21dc0c3843c82ef36741468588823308140c5830502da29c429280671cb602d46bd404f840a020c5f380c713c2357c69489e9134235340228157179a2ecc5eb8bdf0cba44c4027408381062d9a048c8450ff239bc0538cf515f9020e102818b04ae057c08c82050316082c041816d0121020e08c8205041610bc04883f3060a14940338d7b019e020a048cba302ee02a404893e282ef00444228bd7166a278466c8bcd1c7a41345c8809115f505b61f98870823308140c5811902d3095c0afc21b0f6d0466102818b04360824965887102ae0814022820b0f22046403382a925960c141998fd3016a0d9c72d415d861605660f98d3882af082c5d14151896e16ba0a7c449242611120a4c6b910721d54116830b04c905160b1814101aa0af42438ed08143105416d84e11c2203dc0eb406b981227846b58d5f02820284237923900d6352a095cb0d2986256201cc03902f9046e105840d296a0236182808c823310945d98be717ae1cb45d18b350b8e4acc4f08d5f19b238b40e586c0821f3c8c985819729f6501a086c14103f20af43fe410382820af413640f98cce03e48b640ed857a03542a78e2a80a728bc02940dd88520602056c15d1eae015602a87d4811b156c0cb403f83e600fa041d57d236101d642289e91342277c61389e71dd227846af81690d8233b40ef406b87c20af2034d0bd1649016641d812b085210ac98d93090b7d00e61cf8038807f1ad4480403184a6311a00ecb7d148a1fbc460824680030724018801d000201ac01740378222020a018c01d006e072408682090436019c17980dd148601a402c808d00ea00fc00e8367000200c400a80ad01cb03944f780a281cb20ac02f83d8806300fc3aa90db0d720224725800d0062276206ec1c904120434034808d031a02f610d8066815b308c1e14075902601d2046c08d017a00040e4801d0436082403380590d72022400a80a385060f3c108821729b9023605e801d02ae05fc0e480e501ba221c0cc801501da02342eb8723003a016408681c9084a086c10480670506028c03280ad03d2492a076c1c9010e000206ec01d017a072406e83ed0029037602c88710179033635a8ecc817b007401b40a385e60fa41419538812b1f3c04a40898d721f84044405380a61e1a049c49d1cc1020e02e8823142101763c382d900a707f4033401d803a014c1b7820b16750076086805306de01a40e4808d01263bc459d801d254a033402e8ea325662cbc0a7861b0e39017638b805c803b014c1b78b3b01263bc4046805900d2279c61e8083017a2cbc06e87c7166a42fc35c878700ba028c048801d0a2a127436c8e6081bb014c1b780831676024c06e805d8436017206ec0ed00a60dbc59d80931de2023404189e718b6278466c80a30412086c0e4805306de043459183ed00b20d9c0818067015a0724029836f021a01a41b382f301ba38f406641038412019c17993ad04a6553c6a240ed80a60dbc0418b3b012601a40e481d501da0176778805306de01a408681c90e7201740a880cd0d6a063422840ed80a60dbc0498b3b017a2c8c04189e91342279c62d80a303920d9c086806900b2014c1b78b2f011a17641f6887108ce06dc77880dd1ec6033206ec03f012209dc1148b32817b014c1b782051675020e029836f1676024c04687170146166c778805306de081459780dd217e014c1b780dd1666176438b89df199e279c62d8ee9021a08e40e484370106367443d866303a61ba4110814500e6326449080bd01bf12b423a8ede817b) (ReplayFast.packedGroup 6 0x2dc45bf8b790bb21cb475189e11abe33646b58025007245740088b25008238f40168b6f03ea305c58440418e5a3a8c4ef8d99199e27846b58d5f0bb228940758b7310f63814016840d01ce07d46db8b08804b060c102820b00322dc45bf8b79009e1ae40c58b3f007245745ab8011164a010408880f30fc61f84006816f02d601b410487770f064b2c186802480831cb475189e71dd2418c4f489a113be333c4f08d6b19b2357c2ec8a2501d62dcc84c91df1b7641c401681f7024500e600c804f0d721f1c0798b568033060c0278205041600e400c89f91a9a07440208ea3211203b40dc8367029101065cf8155181247bc9f68367161a05245a140198072060c02786b9040a082c0288019008201a45b180bb002242244ef8c270126068c0dc8c17193a474c5a54093a11227a44788b3116c61ae408880930612029c0b782850fc60372053c11d04822bda049d08913ce3ba451e85d91696104c90e809322723b7a034c0410032060c02885d90072013c102818b04161cb475189e113ce27a46a6915d1abe3ba44d09063014e365c034807f90f610f48988417082a154408640698e5a3a8c4f38ee920c600444f588b113d223c44f08cd90bb2044443b86630cc201fc33186610cb22c8c08e8ae500d206c422480e722d207e2053c72d1d4627a44d089e11abe35342ec801b014e487443d843d22622c8420b84151af2061a053c72d1d46279c7749063002221dc049c6630cc2196475189eb1162277c61389e7187a3ba44f08cd90bb20444049807f8ed601fa049c83716420d0c07381b10b7e1b3c0494041840a00640c180510bb200e4027818b008220e40248a3d175e4de45b1855510f60c248ae840d082a0044598908922da38bc4f08d4d01ce35ac1b2822d03722c54071843c80931764027820503161cb47518d4d22ba0044024872d1d46279c774906313c2336401089e913421764053887b2262105c20a810c814f1cb475189e71dd2418c4f08cd9004227ac45889e9134217643318d2d012b036c43b807f83f249fa020c20501da27844f389e913d6353466c8ee9134222c40208b4b26f24872020c5d9009e08140c5872d22ba004402080498cc2154421e4041a0c60084020887b2262105c20a81028083198ca408d2d0826029a00cc18300a2176401c804f0d7208140c587c70032068475189e913d626844588041002202540248a3d166221cc5b18309022605dc17083df0886112c206807f030204a4142816e82271f3c3e6814110ea06f43fa89d680933a8c4f489a113c2357c3e787cd0bb201243ca87930fe2365c09540499d4627846af86c70091025635c87c7034202545b180f392c6086c02940959d46278466c802113d226843e787cd0bb221cc0798795012903ce75189e119b20084024c87310ea3a8c4f588b113d226843e787cd0bb2487c715854f01e5006601c82050f9e1f343e3818300a2176402786b9031603b44f089e713be27a44f580491ad630f461389a1116200645a5841306ea457459892591e8a07b410681510b1e06ac5c6849d0ab2132426889d70902004a00ccd5f040a1f3c3e681830bb2013c0c5872d0032287403a8011164235e44398875243e03ce0e18d6480eb013c102818b22b900663e787cd0bb2104c1ba915d00321e543c987f30892070c00dc189143100661ba84130e5a357c3e787cd0f8e176437186c703b601d44399131243e012c71586c1068608342a7801902a2070c079801b164d03b67518fe902f9012601c82050f9e1f340c180510bb2013c0c589e113be27a44f58cd91ad62684458804916962ebc20983751b7637ec918915d10a63d14598404993c2336401089e913421f3c3e681830bb201243ca87930fe204aa010c0211461012639689e91342277c6cc89e11abe353410287cd03061764371804f03161b1c0768b45009252046fd9131034a45745908d7902ee1b044af8ff281db27846af872d0d8e27ac45889e91342277c61387cf0f9a1764209837503b621cc8988e2b0d820d0c2a7801902ee03cc0a040518072060c02786b9040a062c1058b9f02aa01445ad80d1168605b405d80111812279c0888ee901da1e4427d808902de003408e811281db437c076812482db28b40228b99108219742aa89e113ce27a44f58d4d10f6357c77489a1116210f4020841520c615440088b2902c635e406d80d481a328b4209837519a24fb46ce866313ce27ac0208ee911622ca483180a783da006c0fc8ef880a3082c0aa8b9f0072060c02786b9040a062c02880a7168603440e891ef01db305c58640d18f9e1f343e38a2d13ce27a468b89a101da4f8c5c284eb01a21e543c9812b83861a3a076c6b9182e0544586820d02220e2c098812a81a327a44d09281161a18444e68aee814f082c102818b009e060c02887cf0f9a1f1c51686e308260dd49f689e113ce277c4f489eb1abe3ba468b8c27134222c405393e3170a13ac4eb814104661fcc0ed8074814f20dc02786b9041612dc0a88df3041a2d6c05d812a80eb0dd43e787cd0ab2178c94089d700e624341128e2680a31f3c3e687c7145a1ae40228b99108219744f089e91abe26840288b43250a2e143798b0d00822ca4a618d7900ea02563c987f10123070c3464075871638aa028c7c70cba2d6c4b1884113d622c44ef87cf0f9a28b420983751b76))) (q (q (ReplayFast.packedGroup 6 0x1c6c010921f004e2cd471e815b1722091c7d08b19209a027457d4027840a082c02080191746004c3f7801d16ce2f345ef871b0bb2487c0108111148a27a44d0913113d622c44f38c5b0622046c046842902de016c0408a990132075c2224021840a277c66780410032082c00987ef17462f345ef834b0e3629142ec89e9134244c46cc89e11ad633646af8bb32aca196c7f38021166a056c123899101ea009a010c20b040a004c3f78041003200744f089df199e27a44d08bcd174617645b38bdf06963664ab28bb319b23f9c073871b22620c244f588b113ce316c010887b0dd610341068197072a0d6a010c31117be21d4010838b01022c64015c209013d008632d8a450bb202644c881d7005500765d1801d179a01447f48b4a803b27844ef89e913d633646678c27134222c45b38a850bb244c45228bd701a652d45a78bdf1fce21ec04c84190fa2506c093806a80332df45eb815703060104009820500d220e400e807b093e42241b38011060607cc417803b022e0064576401d8082060c0ab80691072004c00e811116ce0c2402c820702de185c117842906ca07842d99100803b1764020820513d2268489889df1b3227846b58cd900261fbc105802117662d9cab285a101ce3f9c24e801d166a38f40ad8b91048e1d345568b19045a1cf46db401d8bb2278466c80411fce277c6cc8205041655940738b67061227a44d0913113d622c46af8013260601241f98b19081a10a42158735071600740068de90d862e440f492bf069a0cb2034c5d900d2044403f849f1fd230843298b4080ff01a42ec80130fde081410589e113be27a466c8d6b199e309c4d09131148a034ca5a8b4f16ce21ec0a987c7166a3f9c0ad8e271c7a091c1068b91155a4bcc58c40698dc6004c3f7806901a64222034c5d913be333c6138d991766034ca5a8b4f0b4221ec29880ac80930c241f9810e80832df45eb820b040a004c3f78083009201040088ba3211227ac45889e91342278432e8873148a2cd45ef804f8e3601a2020cbd70106198433180490416081432c804102222e8c00987ef009e01fc43b883b0bb20c445228bdf0e36387c76589e713d227ac24e8c5b11e222c42df805b01ce020457d8a99243e04d404c84450182075a03fc0130fde52d45eb85d900a227844ef89eb19b2309c4588a4501a62d3c5ef809923b204547f3807580e601ae0e18921029d01462ec8e1f1fd22d32027c5d90622198c330865917ae21e40278bdf0fa61c6c70f89e718b6016c040805080b720ec93b810b041a54b42df40518bb2387c4f588b1013227a44d089e119b204ec4bd8afb153224bc22287f7132205ec6ea404f90f2198c330865d01a62d3c5ef90890fa6277c4f58c271162013c08f805b0195013e2ec908913d622c404c86610cc604ec4bd8073138a27a44d08afb153224bc3fb87971bb501265eb80410222020c32c8205041601240088157211227844ef8cd9184e013ca5a8b4f068638f40738b910ca606c2027c05916cd0126102820b02a62d9a020cc6501050066116808a8027004c00a804f040a062c0204013840a062c009801902d22d5a00cc2050316013c00980490f8e095438b820b0016004442189eb1162278466c87a3194e063c1ee86b700324684021816916b62da40838a211646101c3b5828b053a0a9c4f788670fd607c41578187141d01263d18ca7031e1adc2dd40138032013c102818b0416031c0098a2516e22ddc5bf8b7916f645740088b2500733a8c4f08d5f18da35ac2ec8017816200b2009c019018e013c102818b041601d4008884313c2279c4ef8d4d1abe33647748ccf1a5246840288039002617640248bd516621dac035887b087a0d2c20b807f0aa2058c0c381f9002e0f7c077406b9086278466c8d6b0bb21dac4f588b113ce3ba4330866310ee3d1403582db035a03dc0a6406b80d644e42c4407f8aae283a035c85303f251ac1ef80d88093082c102804f003201d400891a10316031c02880390026176442189e11abe34a44f489a113be333c4f38ee91a9a418c024859b00fe210c4f38ee920c617644f08d5f1a5227ac45889e91342198433180950cc6198442189e71dd2418c2ec89e11abe34a44f588b113d2268462d8b3326be294c02680a1027604ac4b3855901bd004e008884313c2357c69489eb116227a447889df199e279c62d8ee91a9a2e7c5d08b2902da2d6c06890631af24d7c52981111686083424e883b0612004c1a5887b081a105c03583650aa2042c054843c802720ec32c86610cc616fc0d480e702162bbc0e280bf027207e4245801280734684063884313c2357c69489eb116227a44d089df199e35ac5d28bd917c22cdc2ec935f0072166c0349131069621ec09e921f08264b040938247121a0246556822280d317647658d6b19b2357c330921f1c7a036c96080d5048e258414692ba80732e9442189df199e279c62d937f176a0d2c389803880a308140278019031601443e4804116c90146102804f03162da4020c21b04124b2c6d740398bb2210c4f489a113be36644f08d6b19b2357c9bf8bb524ce44c47f392c102e6024200cc04f040a062c10586b903060064005825500221c5c3a387491086279c77480250f8e05a45b48b1716ad00963d187890f0e29b428a894e8033060c02786b9040a062c1058019144a) (ReplayFast.packedGroup 6 0x40f4023403f8026082c10280a9000221144f08cd91581005e1058003002e00fc1d28b670083000c1fe8305132e092469e403f802e2d9c00182050416005c05487f913c22cd45e68cd903ce310201bc003074a0ff435c821b12a65154029402ba8f207ea010c013003f51e46cc81fa803b04442da85b9015e006604b806c802f0814105801316c22d8c5b48b5b01d22d62009c00307da086c1048a2f00ce0a0c0724011822212f2007cafd0bce2f3a005d43700ad002600183fd24bd000e004800f001a005410580130012000c007800d00160814008830b01ae011442289e91342277c6cc8ccf13c235ac66c8b5716c22c8ca3c8b5d02ba287c5b2834b16b61dac5b28a2116ba0214373865b0eb2058c65080d503d22262007c00f002a082c00980090006003c00582050022513c00480130fde082c59e810714422d5c5ad8b6116463fa44f089df13d227ac66c8d6b199e309c6cc89a111623d148358e27068601541068b5d002e2d94a0d8115043e2c1c00c875b10f650943e884c30dce07040b989d680333fa44f588b10041005e3eb804080171adc00581910eb220440fe8515191202f2001c003002a003e104800900be4b2c12882831915000e0048003001a2d5c00980090006003419b87ef040a082c0078b6116c610540838a2116b6005c0088b23108a05744f089e913d62d946af8cd91ad62684458871b0ed6006443a921f02b64d7c06a8247027a007a00cc65d10f2013a00bc00d16b6041c00b838b071a00aa00bc00d00322d9470f89e718b61c6c20b8415002e21d43748e1f13d2268489883f70436082477f803e802f0c0c206887928f24d7c41d820d0399003e0098009000600343f78205001e005c00e80370022176404789eb116227845b18b2314421c6c04c81ed243e012201bc01d001e005c0048003040a00dc1c5838d001a00ae583802b15d100de2ec800d006e211201fc1410bb201e438d921f016d00de4f588b113d226844ef8ccf13ce316c18885d916c6288438d8099243e00dc1a5887b22621f440eb823c806f196443994790dd2044441d849d023100760048003001a05745b240198f3a1f5c35c8131041e1e1a00bc009000600341028b60801f0024001800d04162d6a006c05f04120c2496583d9050602f2001c2050416000c0bf810704160814001800f08260032007cb430bb22d22006c205000600342ec91a0801b08140098009001e00443ce805f0416000c9f181431c36166c27280a90b821fbc5168b9d173e2d0c5d081e5165227844ef89eb1abe35ac6678c27116204541a18c4d2582006443d87c70fa20c3404d806302e200dc021816f07ba33a2001c2050416003400e8003289e2d6c5ab8011108a27ac45889df184e006c8d08b3d16c62c8c5b283410e36026410f8006800700741058205001a004442289e11ad6357c00d800316e22ddc5bc8b2516f61c6c9608016800700741058205001a004442289e9134227846b58cd91abe006c00987ef150a000c43a88772936105420994c516862d2c3b592c10dce1c6c9af80d5048e48e400fc9090121000e1028a85002600740068011108a27ac45889e119b2006c3f7801f000600fc5a58b210e363f9c04c876b0093091c158403f80be21144ef8c270686039c18681f301f6139a010c6610cc604cc03988e71242053c0e2803e800721144f588b113be36646138ccf13c235ac66c801b17aa2d345998fe700aa0d041a1876b1e8a035412388e3121227245568021009221ec20c806f00060892024c663007f44bc72d401f840a2a14009801d04160034008884513d622c44f489a113be36646138ccf00361fbc5cf8b43174234646268099022a0064344854310f606f40e285a10fa2026c0b8401993d622c4330865d0cc60064099892f11ce026c07e401d841608140068011108a277c6cc8c27199e278466c8013001200745ad944f0fde468459e8b6300aa38f45ae8e1b16b1007600480130f3a1f5c35c821b00b90036004800f16ae004c004800f289e082c10287ef001a2d6c18891a1167a2d8c5108b6506ea3fa4a0d871b13be27a44f5804b199e26844588221243e026400c887b22621f440e1801c803319843318074801f017c1f989ff04360824a89400d802600243ce82050fae1ae404491f70f1207f44a98dc30436003c10b805300ba0a6c1408363066600340679461003e06d2004c425041608147d78b6700a2006401f8059001100fe0288205179a082c5d18b7d148a004c00c8bb3007e19745ef805b00222cd442280b31c5e27844ef89e90956129c6b58ccf13422e441a58a1f0092058c58c88fd11fe09f40f581c080b7082472a825d15f501465b3820500261fbc1058ba3179a52d45a780d316fa3fa44ef8ccf184e366402a8bb3003203245ef805128362c6202ac65d01f221ec05985331eae150c02a40498eb21eb402493350cfe33342b2881b05ea0942004c16910da002202cc30b140d000e00180fc80a305a4088825b02de08544368ce90436082441581e2809307cc12d4041906e3a3200cc019084900ee10d82090b12162c033828b0171009e0b781090b7d008665989e0803b075c093932880332df400c820504162e8c00e8bcd1d462f7c38d8bd6803b2f5c1058205008200645d18bcd0bb227a44d0913113c235ac66c8d5f00261fbc00e8a4517be)) (q (ReplayFast.packedGroup 6 0x1e00280070013254c0044007840a001c022800b00324684632802a8033002c1028007008a00040028167108a277c5b393b5000a00c43dc92a88017081400380450002001400588450042277a005c6b70f46000c1758031010d001e0028017040a001c005820b015200ac32c8019000a2d9c088800307da05a400e876110d2094410482f3297e019411b825908ae351200ec12d003a21a41048823092a1b7a015c001108a27a44d089df184e333c4f08d6b00062d9c0238c40803300143a480170d6a057c36d400b8106001e00280070016005e0ff82508017001400586b70f4608144a78ca10ec204b428a949d0f0e151c2a285bd02220062005c00301e2021a003c7a3019a094c29080bc800b001c5f38007000a00345b4400780162f5c001800707fa001400b8455001613340f48303006e040401540178016001400383030006133400b802ba9f6007c5b34017800a002c102803a8017001c0158017000a002c5b1402b800a04fc00140178e5a00140018007099a4e6405a83910606081400b94fb003e2d84015820b16b6051c0d98b5c80570014003830302b1007e001841f03b9005e00183fd29de0942005c003083e029400f400780162f5c396800b000e00141028003002e2d9c8838045108227846af8d6b166a098401540178016000c002894516ce002c3968007000a08140019107008a21044f389df18b636641058bdf2aca362c073820d2655002e0058b63001a0012005c00b040a0014003872d03060034001839b086e28845918b5b020e3a8c4f08d5f1ad6005c13093cd0059005e3968b5b1d4627a44d089df1b32333c4f38c5b13c233646af810714420cdc00b8ab916ca12743e480e91b162d641258941007a51e45ae887b03360ae420e403d8bf6044460740178c2205245ae928516b1002e002800d1b7d001e002800716c600345eb4007840a001c054872d108227846af8d6b002e00f4005802a807b081400b800500772d9c001839907da107c52e8f1902ca4eb41264017840a001c054872d1082278466c91a100261db2003c01717ae005c002800716c5005e6df8005040a000c1f6841f14ba0c2478c81dd000e005c1b3800b07824eb41444017840a00140018a5d000e2f3478c80171f1630244f08d6b1abe1cb401540178006107c1f68399275a311a003c3090006107c07f4005802e2da400b8b630006001400383a700520ff400b82051b7e4f8c5ad8b59156a491c1134007840a005c0008c0913c21cb46af8d6b1b2e468401d8003086e2c8c083800716b500ee6df8017802e004c5f340178026005c5eb403797222ad45d1402b9b2e000c21b8b35271e00b200bc013000a000c00b8029233652940f48f851881005e0098001040a30244f08d5f179a000c3968d6b1b2e082c62085d9086e2cd4003c02d03de07dc0034011945e000c35c80890412028c0334005800a2d9c0028b69000a2d8c0028b3d002e3f541028c0913be36640dc8005002200dc0158fd51812279c62d81b9160e00ec2188b648077044435c88370db900de0028dbe80233f540018437271a27845b08b6314422c8c5748eb71abe35ac2f3802c800b00145f38005169e00145eb8011000a005c7ea82051812279c4ef8c5b1b32082c5d18bcd15f600dc0a995c3176500de0dc8033a85253d2008c005169e005c0dc938d000a082c5d18bd7166a27846b58b19007a2bea002c20b0072005c0dc8205041602a442089e11ad600ec00b820b002200cc1028017041606e4054884113c235ac01b865d000a01c49bc8b99161e00f45784033802e06e4102820b015221044f08d6b007200cc01dcbd916a22c6c5d28b37007a2bf201cc00307da0c148ae821b0412019c1418f6513fe115c6694033840a082c05480171faa06e442089e911e24f5c4ef8d9913c235ac6af8003086e004401c8005006600fc57b4033846a2c3c595803d175d00465a58b4316422b9c58280c3006500161028017041606e4054884113c235ac01b81851faa27a447893d713ce316c66c8d5f000610dc01c80050076004401fcae502c22b8a01dcbd50f9253fa008c011007a42fc34c8b3280234134581400580060fb47ea82050d7201dc00888370076067c0028974807708c41608d6301c100e642089e911e24f5c4f08d6b1abe000c21b8b9f1652530c016403797922d245ce8af5165e00f4589401f80060c1460e8f652afa02aa00bc017007e2d9a00bc03f16d200fc102820b015220344ef8d990056081400b803f003e082c054880d13ce316c77489e119b2357c01c803716c2198433180c701522d6c6948b63167a2ba45b287c918521bac0268eab0289007e01f8b69040a082c01f80a9101a277c00f803f040a082c054880d16c227a44d089e718b6278466c801700722d6c5b18b3d15d21cb445d803716ca1f24794803a806f00dc02187e302dd00fe0018039074a082c0098040807300fc5b3803f041608140548001108a27a44d089df184e333c4f08d6b000631045e680490cba2f9c5d98205041602a4000884513c235ac4ef8ccf184e27a44d0803f000631045e680490cb2005c478801b166a2f5c025872d000610dc5eb803917bd012e088800101521d5425b81b101ce025c0368e43006a2bec4e1813680932f9c023c01b00022d3c57d8b35083204bc74588bb052606ea021c8370296) (q (ReplayFast.packedGroup 5 0x45f3801916d100060028007041600040c1800b13f2353400b80030f46006400d819d16b5002e0c180010416001c00282050006002c008800d16b62c8c58382611b22279c4ef8c5b1b32003c00e8b6716ca1e8c00d400f8cb2003ca3c401d8f920e6c43d840d03a60834996835b24ca2d7200dc39b01120cac18587ec801b00140058007001a000a007c1112285002e0c180010416001c002820527c6002c008823b108227a44d0801d16cd002e1058001000a003c5b3800307da107c52e830902ca007c3db82510412085410981ff04b100060058be70002082c0118021003627e46a68d91108a1764586401b804a008410580230016001c00282511f260a2c000884513d226844ef8c2713ce316c00d8b4f166a2c645d1873b004e19745d9811104e200ca013c6870d1210640c98195030d0096000820b040a4f8c42289e91342279c77489e11ad6008c11d80210016001c08f8003086e0094331866100022cd458c8ba32056403c34781a7018a05e418c40259d022e42011c00700060014006800b16ce0004105820527c6006c0108003000e0ec4005800502d23104128886904a607fc1798065184609bc01a8b35211e31c4a14884513be309c4f38c5b187a3ba45a78b9120562f7c753880109a23ca43318f4b05490086041800b800a00645b4800500321e8c000820b000e08140058b5b16c22c1c0838b3d0e7636444f489a1003a0084a568b648043087481b401d80321adc0128b59284a4a140828b5d0fc61be437b89750222009a00cc7a30006094410480188017000c1d8800b001b0634128400b8026000c3d1823f0d6e4f8ca1288450e92279c61e8b5916c21564006800b04a207fc179947d2385003638b803504d217ac2694007801a001c0088b68801b001c0028003001a13341018250801b001c006801796ce0046001805f14b900361058007000a00340088b5b16462ba4583873b1bc100460078761002e3282007c25104121254a33400b8006290c1ff846505f607f4090959504dd001e0038be70416001c102800f16a22bf41bd884513c235ac66c8ba5000a002c59b803916d1002e061801114a9001e002820b000e002c5b3800307fa008c020830508ae0f54abe93ff04a1002e001800707fa081400282510406254c3694007840a082c003800b000a2d9c0b4886917462cd40548fd5108a27846b58cd92a2e2bec0618a551bc216440f48f408017001c1058205000600143d180a91faa21144f08d6b04a2082400c8b07167a279c62d8cd900162d943e4821903a5006635b80a304020182005c0a900162d6c5918ae91d16030c008c1e91e5e253a005c21b0021) (ReplayFast.packedGroup 2 0xbc0008003110a097c11f400180021094000801300290006002800700020024104807c80130014003800100122d9c00183a704121d02004c0070006000401483a707fa0014102840327c6002411d884113c2336400c82511912080c23c8335016a16445ad4001800a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h61 h63 h64 h81 h97 h110 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2884 u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z886,Z3895,Z886,Z886⟩,Z1523,Z2262⟩,⟨⟨(R u71 Z311 71),Z3303,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,(R Z3962 u45 45),Z1034,Z1034⟩,Z1704,(R Z2434 u127 127)⟩,⟨⟨Z501,Z3486,Z501,Z501⟩,⟨Z1214,(R Z4030 u62 62),Z1214,Z1214⟩,Z1886,Z2632⟩,⟨⟨(R u70 Z667 70),Z3710,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1388,Z4099,Z1388,Z1388⟩,(R u121 Z2106 121),Z2739⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2911,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z916,(R Z3911 u29 29),Z916,Z916⟩,Z1562,(R u110 Z2307 110)⟩,⟨⟨(R u65 Z396 65),Z3321,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3980,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,Z2471⟩,⟨⟨Z528,Z3550,Z528,Z528⟩,⟨Z1296,Z4048,Z1296,Z1296⟩,(R u110 (R u70 Z1949 70) 110),Z2652⟩,⟨⟨(R u71 Z714 71),Z3762,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1410,Z4117,Z1410,Z1410⟩,(R (R Z2191 u41 41) u59 59),Z2783⟩⟩,⟨⟨⟨Z188,(R (R (R Z3073 u58 58) u59 59) u64 64),Z188,Z188⟩,⟨Z958,Z3927,Z958,Z958⟩,Z1608,(R u110 Z2367 110)⟩,⟨⟨Z434,Z3373,Z434,Z434⟩,⟨(R u71 Z1142 71),Z3996,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1798 u97 97),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z558,Z3608,Z558,Z558⟩,⟨(R (R Z1344 u25 25) u59 59),Z4065,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z2000 71),Z2673⟩,⟨⟨Z752,Z3810,Z752,Z752⟩,⟨Z1426,(R (R Z4135 u45 45) u53 53),Z1426,Z1426⟩,Z2223,Z2803⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3101 u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z3946,Z989,Z989⟩,Z1626,(R u63 Z2390 63)⟩,⟨⟨Z469,Z3422,Z469,Z469⟩,⟨Z1178,(R Z4012 u62 62),Z1178,Z1178⟩,Z1833,(R Z2593 u122 122)⟩,⟨⟨Z580,Z3644,Z580,Z580⟩,⟨Z1372,(R Z4082 u29 29),Z1372,Z1372⟩,Z2040,Z2689⟩,⟨⟨Z790,Z3859,Z790,Z790⟩,⟨Z1493,Z4154,Z1493,Z1493⟩,Z2239,Z2844⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2890,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z895 u81 81),Z3899,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1531,Z2266⟩,⟨⟨Z315,Z3307,Z315,Z315⟩,⟨(R (R Z1053 u69 69) u81 81),Z3966,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1715,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨Z507,Z3500,Z507,Z507⟩,⟨(R u121 Z1255 121),Z4035,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1905,Z2640⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3716,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1392,(R Z4104 u45 45),Z1392,Z1392⟩,(R (R (R Z2138 u41 41) u46 46) u58 58),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2942 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3915,Z929,Z929⟩,Z1571,Z2317⟩,⟨⟨(R u65 Z405 65),Z3331,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z3984,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,(R u110 Z2475 110)⟩,⟨⟨Z537,Z3568,Z537,Z537⟩,⟨Z1312,Z4052,Z1312,Z1312⟩,(R u7 Z1965 7),Z2656⟩,⟨⟨(R u71 Z723 71),Z3776,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1414,(R Z4121 u62 62),Z1414,Z1414⟩,(R (R Z2196 u41 41) u59 59),Z2787⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3078 u58 58) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z975,Z3931,Z975,Z975⟩,(R Z1612 u64 64),(R u110 Z2372 110)⟩,⟨⟨Z443,Z3380,Z443,Z443⟩,⟨(R u71 Z1150 71),Z4000,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1820,Z2568⟩,⟨⟨Z562,Z3615,Z562,Z562⟩,⟨Z1350,Z4069,Z1350,Z1350⟩,Z2005,Z2677⟩,⟨⟨Z761,Z3820,Z761,Z761⟩,⟨Z1459,Z4140,Z1459,Z1459⟩,Z2227,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u110 Z3198 110),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z993,Z3950,Z993,Z993⟩,Z1634,(R Z2404 u45 45)⟩,⟨⟨Z477,Z3432,Z477,Z477⟩,⟨Z1190,(R Z4018 u29 29),Z1190,Z1190⟩,Z1837,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z616,Z3652,Z616,Z616⟩,⟨Z1376,(R Z4086 u29 29),Z1376,Z1376⟩,Z2048,Z2693⟩,⟨⟨Z845,Z3863,Z845,Z845⟩,⟨Z1509,(R Z4159 u53 53),Z1509,Z1509⟩,Z2243,(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2896,Z35,Z35⟩,⟨Z900,Z3903,Z900,Z900⟩,Z1540,Z2270⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3311 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),(R Z3970 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,(R u110 Z2462 110)⟩,⟨⟨Z516,Z3509,Z516,Z516⟩,⟨Z1269,(R Z4039 u45 45),Z1269,Z1269⟩,(R u6 Z1924 6),Z2644⟩,⟨⟨Z686,Z3722,Z686,Z686⟩,⟨Z1402,(R Z4108 u53 53),Z1402,Z1402⟩,(R (R Z2143 u46 46) u58 58),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z3027 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u81 81),Z3919,(R Z945 u81 81),(R Z945 u81 81)⟩,(R Z1584 u127 127),(R u110 Z2358 110)⟩,⟨⟨(R u65 Z412 65),Z3339,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),(R Z3988 u29 29),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,Z2481⟩,⟨⟨Z545,Z3574,Z545,Z545⟩,⟨(R Z1319 u122 122),Z4056,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1977 7),Z2660⟩,⟨⟨(R u71 Z730 71),Z3783,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1418,Z4126,Z1418,Z1418⟩,Z2211,Z2792⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3087,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,(R Z3935 u62 62),Z979,Z979⟩,Z1616,(R u110 Z2378 110)⟩,⟨⟨Z451,Z3386,Z451,Z451⟩,⟨(R u71 Z1156 71),Z4004,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1824,Z2577⟩,⟨⟨Z569,Z3619,Z569,Z569⟩,⟨Z1355,Z4073,Z1355,Z1355⟩,Z2019,Z2681⟩,⟨⟨Z772,Z3826,Z772,Z772⟩,⟨Z1471,Z4144,Z1471,Z1471⟩,Z2231,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3206 u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3954,Z999,Z999⟩,Z1638,Z2413⟩,⟨⟨Z484,Z3437,Z484,Z484⟩,⟨Z1198,Z4022,Z1198,Z1198⟩,Z1847,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3658,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1380,Z4091,Z1380,Z1380⟩,Z2059,Z2697⟩,⟨⟨Z856,Z3875,Z856,Z856⟩,⟨Z1513,(R Z4165 u62 62),Z1513,Z1513⟩,Z2253,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2907,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3907,Z907,Z907⟩,(R u63 Z1552 63),Z2275⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3317,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z3974,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1743 u97 97),Z2467⟩,⟨⟨Z524,Z3515,Z524,Z524⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4043 u53 53),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1941 70),Z2648⟩,⟨⟨(R u7 Z700 7),Z3758,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1406,Z4113,Z1406,Z1406⟩,(R Z2167 u122 122),(R (R Z2778 u53 53) u62 62)⟩⟩,⟨⟨⟨Z162,(R u121 Z3040 121),Z162,Z162⟩,⟨Z951,Z3923,Z951,Z951⟩,Z1589,(R u110 Z2362 110)⟩,⟨⟨Z425,Z3353,Z425,Z425⟩,⟨(R u7 Z1127 7),Z3992,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1789,(R u121 Z2525 121)⟩,⟨⟨Z552,Z3579,Z552,Z552⟩,⟨Z1327,Z4060,Z1327,Z1327⟩,(R u71 Z1993 71),Z2664⟩,⟨⟨Z745,Z3789,Z745,Z745⟩,⟨Z1422,(R Z4130 u62 62),Z1422,Z1422⟩,Z2219,Z2797⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3097,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z985,Z3942,Z985,Z985⟩,Z1621,Z2382⟩,⟨⟨Z460,Z3412,Z460,Z460⟩,⟨Z1170,Z4008,Z1170,Z1170⟩,Z1829,(R Z2588 u122 122)⟩,⟨⟨Z576,Z3635,Z576,Z576⟩,⟨Z1365,(R Z4078 u29 29),Z1365,Z1365⟩,Z2028,Z2685⟩,⟨⟨Z784,Z3830,Z784,Z784⟩,⟨(R Z1479 u125 125),Z4149,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2235,Z2835⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u63 Z3231 63),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3958,Z1003,Z1003⟩,Z1693,(R Z2429 u127 127)⟩,⟨⟨Z493,Z3471,Z493,Z493⟩,⟨Z1207,Z4026,Z1207,Z1207⟩,Z1851,Z2626⟩,⟨⟨(R u6 Z647 6),Z3690,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1384,Z4095,Z1384,Z1384⟩,(R u121 Z2093 121),Z2730⟩,⟨⟨Z866,Z3883,Z866,Z866⟩,Z1518,Z2257,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2885 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z3896,Z889,Z889⟩,Z1525,Z2263⟩,⟨⟨(R u71 Z312 71),Z3304,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3963,Z1039,Z1039⟩,Z1705,Z2435⟩,⟨⟨Z503,Z3489,Z503,Z503⟩,⟨(R u121 Z1246 121),Z4032,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1892,Z2636⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3712,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1389,(R Z4100 u62 62),Z1389,Z1389⟩,(R u121 Z2109 121),Z2742⟩⟩,⟨⟨⟨Z88,(R u121 Z2936 121),Z88,Z88⟩,⟨Z919,(R Z3912 u29 29),Z919,Z919⟩,Z1563,(R u110 Z2309 110)⟩,⟨⟨(R u65 Z399 65),Z3323,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3981,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,(R u110 Z2472 110)⟩,⟨⟨Z529,Z3563,Z529,Z529⟩,⟨Z1297,(R Z4049 u29 29),Z1297,Z1297⟩,(R u70 Z1950 70),Z2653⟩,⟨⟨(R u71 Z717 71),Z3763,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1411,(R Z4118 u53 53),Z1411,Z1411⟩,(R (R Z2193 u41 41) u59 59),Z2784⟩⟩,⟨⟨⟨Z189,(R (R (R Z3074 u58 58) u59 59) u64 64),Z189,Z189⟩,⟨Z963,Z3928,Z963,Z963⟩,(R Z1609 u64 64),(R u110 Z2368 110)⟩,⟨⟨Z437,Z3375,Z437,Z437⟩,⟨(R u71 Z1144 71),(R Z3997 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z559,Z3610,Z559,Z559⟩,⟨(R (R Z1345 u25 25) u59 59),Z4066,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z2002 71),Z2674⟩,⟨⟨Z755,Z3811,Z755,Z755⟩,⟨Z1427,(R Z4136 u45 45),Z1427,Z1427⟩,Z2224,Z2804⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3102 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z3947,Z990,Z990⟩,Z1627,(R u63 Z2392 63)⟩,⟨⟨Z472,Z3424,Z472,Z472⟩,⟨Z1181,Z4015,Z1181,Z1181⟩,Z1834,Z2594⟩,⟨⟨Z609,Z3645,Z609,Z609⟩,⟨Z1373,(R Z4083 u29 29),Z1373,Z1373⟩,Z2042,Z2690⟩,⟨⟨Z791,Z3860,Z791,Z791⟩,⟨(R (R Z1505 u29 29) u62 62),Z4155,(R (R Z1505 u29 29) u62 62),(R (R Z1505 u29 29) u62 62)⟩,Z2240,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2891,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z896 u81 81),Z3900,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1533,Z2267⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3308,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3967,Z1057,Z1057⟩,Z1716,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z510,Z3501,Z510,Z510⟩,⟨(R u121 Z1258 121),Z4036,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1915 6),Z2641⟩,⟨⟨(R u70 Z676 70),Z3718,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1393,Z4105,Z1393,Z1393⟩,(R (R (R Z2140 u41 41) u46 46) u58 58),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3916,Z931,Z931⟩,Z1572,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3333,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1103 70),Z3985,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,(R u110 Z2476 110)⟩,⟨⟨Z538,Z3569,Z538,Z538⟩,⟨Z1316,Z4053,Z1316,Z1316⟩,(R u7 Z1967 7),Z2657⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1415,(R Z4123 u45 45),Z1415,Z1415⟩,Z2201,Z2788⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3083,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z976,Z3932,Z976,Z976⟩,(R Z1613 u64 64),(R u110 Z2374 110)⟩,⟨⟨Z446,Z3382,Z446,Z446⟩,⟨(R u71 Z1152 71),Z4001,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1821,Z2570⟩,⟨⟨Z563,Z3616,Z563,Z563⟩,⟨Z1351,Z4070,Z1351,Z1351⟩,Z2011,Z2678⟩,⟨⟨Z768,Z3823,Z768,Z768⟩,⟨Z1460,Z4141,Z1460,Z1460⟩,Z2228,Z2813⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3199,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z994,(R Z3951 u29 29),Z994,Z994⟩,Z1635,Z2409⟩,⟨⟨Z478,Z3433,Z478,Z478⟩,⟨Z1191,Z4019,Z1191,Z1191⟩,Z1839,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z618,Z3653,Z618,Z618⟩,⟨Z1377,(R Z4087 u29 29),Z1377,Z1377⟩,Z2049,Z2694⟩,⟨⟨Z847,Z3864,Z847,Z847⟩,⟨Z1510,(R (R Z4160 u53 53) u62 62),Z1510,Z1510⟩,Z2250,(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2898,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3904,Z902,Z902⟩,(R u63 Z1541 63),Z2271⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3313 u127 127),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z3971,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,(R u110 Z2463 110)⟩,⟨⟨Z519,Z3510,Z519,Z519⟩,⟨Z1283,Z4040,Z1283,Z1283⟩,(R u70 Z1935 70),Z2645⟩,⟨⟨(R u7 Z691 7),Z3724,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1403,Z4109,Z1403,Z1403⟩,(R u110 Z2154 110),Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3028 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z947 u81 81),Z3920,(R Z947 u81 81),(R Z947 u81 81)⟩,(R Z1585 u127 127),(R u110 Z2359 110)⟩,⟨⟨Z417,Z3341,Z417,Z417⟩,⟨(R u7 Z1118 7),Z3989,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,Z2486⟩,⟨⟨Z548,Z3575,Z548,Z548⟩,⟨(R Z1320 u122 122),Z4057,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1978 7),Z2661⟩,⟨⟨(R u71 Z732 71),Z3784,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1419,(R Z4127 u53 53),Z1419,Z1419⟩,Z2214,Z2793⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3088,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z980,(R Z3936 u62 62),Z980,Z980⟩,Z1617,(R u110 Z2379 110)⟩,⟨⟨Z453,Z3388,Z453,Z453⟩,⟨Z1158,(R Z4005 u53 53),Z1158,Z1158⟩,Z1825,Z2579⟩,⟨⟨Z570,Z3620,Z570,Z570⟩,⟨Z1356,Z4074,Z1356,Z1356⟩,Z2022,Z2682⟩,⟨⟨Z775,Z3827,Z775,Z775⟩,⟨(R Z1476 u125 125),(R Z4145 u62 62),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2232,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u63 (R u61 Z3225 61) 63),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3955,Z1000,Z1000⟩,Z1639,Z2415⟩,⟨⟨Z486,Z3439,Z486,Z486⟩,⟨Z1200,(R Z4023 u45 45),Z1200,Z1200⟩,Z1848,Z2623⟩,⟨⟨(R Z628 u69 69),Z3660,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1381,Z4092,Z1381,Z1381⟩,Z2060,Z2698⟩,⟨⟨Z858,Z3880,Z858,Z858⟩,Z1514,Z2254,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2908,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z909,Z3908,Z909,Z909⟩,(R u63 Z1553 63),(R u110 Z2303 110)⟩,⟨⟨Z368,Z3318,Z368,Z368⟩,⟨(R u70 Z1089 70),(R Z3975 u62 62),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1744 u97 97),Z2468⟩,⟨⟨Z525,Z3519,Z525,Z525⟩,⟨(R (R Z1293 u25 25) u58 58),Z4044,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1944 70),Z2649⟩,⟨⟨(R u7 Z703 7),Z3759,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1407,(R Z4114 u45 45),Z1407,Z1407⟩,Z2170,Z2780⟩⟩,⟨⟨⟨Z163,(R u121 Z3041 121),Z163,Z163⟩,⟨Z952,Z3924,Z952,Z952⟩,Z1590,(R u110 Z2363 110)⟩,⟨⟨Z428,Z3355,Z428,Z428⟩,⟨(R u7 Z1129 7),Z3993,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1794 u97 97),(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z553,Z3598,Z553,Z553⟩,⟨Z1328,(R Z4061 u62 62),Z1328,Z1328⟩,(R u71 Z1994 71),Z2665⟩,⟨⟨Z746,Z3791,Z746,Z746⟩,⟨Z1423,(R Z4132 u45 45),Z1423,Z1423⟩,Z2220,Z2800⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3098,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3943,Z986,Z986⟩,Z1622,Z2387⟩,⟨⟨Z463,Z3413,Z463,Z463⟩,⟨Z1172,Z4009,Z1172,Z1172⟩,Z1830,(R Z2589 u122 122)⟩,⟨⟨Z577,Z3637,Z577,Z577⟩,⟨Z1369,(R Z4079 u29 29),Z1369,Z1369⟩,Z2033,Z2686⟩,⟨⟨Z786,Z3831,Z786,Z786⟩,⟨(R Z1480 u125 125),Z4150,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2236,Z2836⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1005,Z3959,Z1005,Z1005⟩,Z1698,(R Z2431 u127 127)⟩,⟨⟨Z495,Z3472,Z495,Z495⟩,⟨Z1210,(R Z4027 u53 53),Z1210,Z1210⟩,(R (R (R Z1876 u5 5) u45 45) u53 53),Z2627⟩,⟨⟨(R u6 Z650 6),Z3696,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1385,Z4096,Z1385,Z1385⟩,(R u121 Z2096 121),Z2733⟩,⟨⟨Z868,Z3884,Z868,Z868⟩,Z1519,Z2258,(R Z2880 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z892 u81 81),Z3897,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1526,Z2264⟩,⟨⟨(R u71 Z313 71),Z3305,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z3964,Z1045,Z1045⟩,Z1707,Z2444⟩,⟨⟨Z504,Z3491,Z504,Z504⟩,⟨(R u121 Z1249 121),Z4033,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R (R Z1900 u69 69) u97 97),Z2638⟩,⟨⟨(R u70 Z670 70),Z3713,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,Z4102,Z1390,Z1390⟩,Z2117,Z2745⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2937 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z3913,Z921,Z921⟩,Z1565,(R u110 Z2311 110)⟩,⟨⟨(R u65 Z402 65),Z3327,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z3982,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,(R u110 Z2473 110)⟩,⟨⟨Z532,Z3564,Z532,Z532⟩,⟨Z1306,Z4050,Z1306,Z1306⟩,(R u110 (R u70 Z1951 70) 110),Z2654⟩,⟨⟨(R u71 Z720 71),Z3764,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1412,Z4119,Z1412,Z1412⟩,(R (R Z2194 u41 41) u59 59),Z2785⟩⟩,⟨⟨⟨Z190,(R (R (R Z3075 u58 58) u59 59) u64 64),Z190,Z190⟩,⟨Z973,(R Z3929 u53 53),Z973,Z973⟩,(R Z1610 u64 64),(R u110 Z2369 110)⟩,⟨⟨Z440,Z3376,Z440,Z440⟩,⟨(R u71 Z1146 71),(R Z3998 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1803,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z560,Z3613,Z560,Z560⟩,⟨(R (R Z1346 u25 25) u59 59),Z4067,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z2003 71),Z2675⟩,⟨⟨Z758,Z3816,Z758,Z758⟩,⟨Z1455,(R Z4137 u45 45),Z1455,Z1455⟩,Z2225,Z2805⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3103,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z991,Z3948,Z991,Z991⟩,Z1628,(R u63 Z2399 63)⟩,⟨⟨Z473,Z3425,Z473,Z473⟩,⟨Z1184,Z4016,Z1184,Z1184⟩,Z1835,Z2604⟩,⟨⟨Z612,Z3647,Z612,Z612⟩,⟨Z1374,(R Z4084 u29 29),Z1374,Z1374⟩,Z2043,Z2691⟩,⟨⟨(R u1 Z795 1),Z3861,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1506 u29 29) u62 62),(R Z4156 u62 62),(R (R Z1506 u29 29) u62 62),(R (R Z1506 u29 29) u62 62)⟩,Z2241,(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z3901,Z898,Z898⟩,Z1534,Z2268⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3309,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z3968,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,(R Z2460 u64 64)⟩,⟨⟨Z512,Z3505,Z512,Z512⟩,⟨(R u121 Z1261 121),Z4037,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1918 6),Z2642⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3719,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1394,Z4106,Z1394,Z1394⟩,(R (R Z2141 u41 41) u58 58),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2944 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3917,Z933,Z933⟩,(R Z1582 u127 127),(R u110 Z2356 110)⟩,⟨⟨(R u65 Z409 65),Z3335,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1105,Z3986,Z1105,Z1105⟩,Z1768,(R u110 Z2477 110)⟩,⟨⟨Z540,Z3570,Z540,Z540⟩,⟨(R Z1317 u122 122),(R Z4054 u45 45),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1968 7),Z2658⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1416,Z4124,Z1416,Z1416⟩,Z2203,Z2790⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3084,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z977,Z3933,Z977,Z977⟩,Z1614,(R u110 Z2376 110)⟩,⟨⟨Z448,Z3384,Z448,Z448⟩,⟨(R u71 Z1153 71),Z4002,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1822,Z2571⟩,⟨⟨Z567,Z3617,Z567,Z567⟩,⟨Z1353,Z4071,Z1353,Z1353⟩,Z2016,Z2679⟩,⟨⟨Z769,Z3824,Z769,Z769⟩,⟨Z1465,(R Z4142 u53 53),Z1465,Z1465⟩,Z2229,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u110 Z3200 110),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z995,(R Z3952 u29 29),Z995,Z995⟩,Z1636,Z2410⟩,⟨⟨Z480,Z3434,Z480,Z480⟩,⟨Z1194,Z4020,Z1194,Z1194⟩,Z1841,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z622,Z3654,Z622,Z622⟩,⟨Z1378,(R (R Z4088 u29 29) u62 62),Z1378,Z1378⟩,Z2051,Z2695⟩,⟨⟨Z849,Z3866,Z849,Z849⟩,⟨Z1511,Z4162,Z1511,Z1511⟩,Z2251,(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2905,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,Z3905,Z903,Z903⟩,(R u63 Z1543 63),Z2272⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3314 u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z3972,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1741 u97 97),(R u110 Z2464 110)⟩,⟨⟨Z521,Z3512,Z521,Z521⟩,⟨Z1286,Z4041,Z1286,Z1286⟩,(R u70 Z1938 70),Z2646⟩,⟨⟨(R u7 Z694 7),Z3756,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1404,Z4110,Z1404,Z1404⟩,(R u110 Z2156 110),Z2766⟩⟩,⟨⟨⟨Z141,(R u121 Z3029 121),Z141,Z141⟩,⟨(R Z948 u81 81),(R Z3921 u45 45),(R Z948 u81 81),(R Z948 u81 81)⟩,(R Z1586 u127 127),(R u110 Z2360 110)⟩,⟨⟨Z421,Z3351,Z421,Z421⟩,⟨(R u7 Z1120 7),Z3990,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,(R u121 Z2516 121)⟩,⟨⟨Z550,Z3577,Z550,Z550⟩,⟨(R Z1321 u122 122),(R Z4058 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2662⟩,⟨⟨Z735,Z3786,Z735,Z735⟩,⟨Z1420,Z4128,Z1420,Z1420⟩,Z2217,Z2794⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3095,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z3940,Z981,Z981⟩,Z1619,(R u110 Z2380 110)⟩,⟨⟨Z457,Z3390,Z457,Z457⟩,⟨Z1163,(R Z4006 u53 53),Z1163,Z1163⟩,Z1827,Z2580⟩,⟨⟨Z574,Z3629,Z574,Z574⟩,⟨Z1360,(R Z4075 u62 62),Z1360,Z1360⟩,Z2023,Z2683⟩,⟨⟨Z777,Z3828,Z777,Z777⟩,⟨(R Z1477 u125 125),Z4147,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2233,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u63 (R u61 Z3226 61) 63),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3956,Z1001,Z1001⟩,(R u1 Z1644 1),Z2419⟩,⟨⟨Z487,Z3469,Z487,Z487⟩,⟨Z1202,Z4024,Z1202,Z1202⟩,Z1849,Z2624⟩,⟨⟨Z633,Z3663,Z633,Z633⟩,⟨Z1382,(R Z4093 u45 45),Z1382,Z1382⟩,Z2061,Z2699⟩,⟨⟨Z860,Z3881,Z860,Z860⟩,Z1516,Z2255,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2909,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z3909,Z911,Z911⟩,(R Z1555 u29 29),(R u110 Z2304 110)⟩,⟨⟨(R u1 Z370 1),Z3319,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),(R Z3976 u62 62),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2469⟩,⟨⟨Z526,Z3545,Z526,Z526⟩,⟨(R (R Z1294 u25 25) u58 58),Z4045,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u110 (R u70 Z1946 70) 110),Z2650⟩,⟨⟨(R u7 Z704 7),Z3760,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1408,Z4115,Z1408,Z1408⟩,Z2179,Z2781⟩⟩,⟨⟨⟨Z164,(R Z3050 u127 127),Z164,Z164⟩,⟨Z954,Z3925,Z954,Z954⟩,Z1595,(R u110 Z2365 110)⟩,⟨⟨Z431,Z3357,Z431,Z431⟩,⟨(R u7 Z1130 7),Z3994,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1795 u97 97),Z2541⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,⟨Z1330,(R Z4063 u29 29),Z1330,Z1330⟩,(R u71 Z1997 71),Z2666⟩,⟨⟨Z749,Z3792,Z749,Z749⟩,⟨Z1424,(R Z4133 u45 45),Z1424,Z1424⟩,Z2221,Z2801⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3099 u122 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,Z3944,Z987,Z987⟩,Z1623,(R u63 Z2388 63)⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,⟨Z1174,Z4010,Z1174,Z1174⟩,Z1831,(R Z2591 u122 122)⟩,⟨⟨Z578,Z3641,Z578,Z578⟩,⟨Z1370,(R Z4080 u29 29),Z1370,Z1370⟩,Z2034,Z2687⟩,⟨⟨Z787,Z3854,Z787,Z787⟩,⟨Z1481,(R Z4151 u62 62),Z1481,Z1481⟩,Z2237,Z2838⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3301,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R (R Z1028 u5 5) u29 29) u53 53),Z3960,(R (R (R Z1028 u5 5) u29 29) u53 53),(R (R (R Z1028 u5 5) u29 29) u53 53)⟩,Z1699,(R Z2432 u127 127)⟩,⟨⟨Z496,Z3477,Z496,Z496⟩,⟨Z1212,Z4028,Z1212,Z1212⟩,Z1880,Z2628⟩,⟨⟨(R u70 Z661 70),Z3707,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1386,(R Z4097 u53 53),Z1386,Z1386⟩,(R u121 Z2100 121),Z2736⟩,⟨⟨Z882,Z3885,Z882,Z882⟩,Z1520,Z2259,(R Z2881 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2889,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z894 u81 81),Z3898,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1528,Z2265⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3306,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z3965,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1710,(R (R Z2456 u46 46) u64 64)⟩,⟨⟨Z506,Z3498,Z506,Z506⟩,⟨(R u121 Z1252 121),(R Z4034 u29 29),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R Z1901 u69 69) u97 97),Z2639⟩,⟨⟨(R u70 Z673 70),Z3715,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1391,Z4103,Z1391,Z1391⟩,Z2132,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2938 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z3914,Z924,Z924⟩,Z1566,Z2315⟩,⟨⟨(R u65 Z403 65),Z3328,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z3983,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,(R u110 Z2474 110)⟩,⟨⟨Z534,Z3566,Z534,Z534⟩,⟨Z1307,Z4051,Z1307,Z1307⟩,Z1958,Z2655⟩,⟨⟨(R u71 Z721 71),Z3775,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1413,Z4120,Z1413,Z1413⟩,(R Z2195 u59 59),Z2786⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3076 u58 58) u59 59),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z974,(R Z3930 u53 53),Z974,Z974⟩,(R Z1611 u64 64),(R u110 Z2371 110)⟩,⟨⟨Z442,Z3378,Z442,Z442⟩,⟨(R u71 Z1148 71),Z3999,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1812,(R Z2567 u58 58)⟩,⟨⟨Z561,Z3614,Z561,Z561⟩,⟨(R Z1347 u59 59),(R Z4068 u45 45),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2004 71),Z2676⟩,⟨⟨Z760,Z3817,Z760,Z760⟩,⟨Z1456,(R (R Z4138 u45 45) u62 62),Z1456,Z1456⟩,Z2226,Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3104 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z3949,Z992,Z992⟩,Z1633,(R u63 Z2401 63)⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,⟨Z1186,Z4017,Z1186,Z1186⟩,Z1836,Z2613⟩,⟨⟨Z613,Z3651,Z613,Z613⟩,⟨Z1375,(R (R Z4085 u29 29) u53 53),Z1375,Z1375⟩,Z2045,Z2692⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3862,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1508,(R Z4158 u53 53),Z1508,Z1508⟩,Z2242,(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2893,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z899,Z3902,Z899,Z899⟩,Z1539,Z2269⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3310,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),(R Z3969 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨Z513,Z3508,Z513,Z513⟩,⟨(R Z1263 u81 81),Z4038,(R Z1263 u81 81),(R Z1263 u81 81)⟩,(R u6 Z1921 6),Z2643⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3721,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1395,Z4107,Z1395,Z1395⟩,(R (R (R Z2142 u41 41) u46 46) u58 58),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z3918,Z942,Z942⟩,(R Z1583 u127 127),(R u110 Z2357 110)⟩,⟨⟨(R u65 Z411 65),Z3337,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1110,(R Z3987 u29 29),Z1110,Z1110⟩,Z1769,Z2479⟩,⟨⟨Z544,Z3572,Z544,Z544⟩,⟨(R Z1318 u122 122),Z4055,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1976 7),Z2659⟩,⟨⟨(R u71 Z729 71),Z3782,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1417,Z4125,Z1417,Z1417⟩,Z2206,Z2791⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3085,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3934,Z978,Z978⟩,Z1615,(R u110 Z2377 110)⟩,⟨⟨Z450,Z3385,Z450,Z450⟩,⟨(R u71 Z1155 71),Z4003,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1823,Z2573⟩,⟨⟨Z568,Z3618,Z568,Z568⟩,⟨Z1354,(R Z4072 u53 53),Z1354,Z1354⟩,Z2017,Z2680⟩,⟨⟨Z771,Z3825,Z771,Z771⟩,⟨Z1468,Z4143,Z1468,Z1468⟩,Z2230,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u110 Z3204 110),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3953,Z998,Z998⟩,Z1637,Z2412⟩,⟨⟨Z481,Z3436,Z481,Z481⟩,⟨Z1196,Z4021,Z1196,Z1196⟩,Z1846,(R Z2619 u59 59)⟩,⟨⟨Z625,Z3656,Z625,Z625⟩,⟨Z1379,Z4090,Z1379,Z1379⟩,Z2054,Z2696⟩,⟨⟨Z854,Z3868,Z854,Z854⟩,⟨Z1512,(R Z4163 u62 62),Z1512,Z1512⟩,Z2252,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2906,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3906,Z905,Z905⟩,(R u63 Z1544 63),Z2273⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3315 u127 127),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z3973,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1742 u97 97),Z2466⟩,⟨⟨Z522,Z3514,Z522,Z522⟩,⟨(R (R Z1291 u25 25) u58 58),Z4042,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u110 (R u70 Z1940 70) 110),Z2647⟩,⟨⟨(R u7 Z695 7),Z3757,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1405,(R Z4111 u62 62),Z1405,Z1405⟩,(R u110 Z2161 110),(R (R Z2777 u53 53) u62 62)⟩⟩,⟨⟨⟨Z161,(R u121 Z3039 121),Z161,Z161⟩,⟨(R Z950 u81 81),(R Z3922 u45 45),(R Z950 u81 81),(R Z950 u81 81)⟩,Z1587,(R u110 Z2361 110)⟩,⟨⟨Z424,Z3352,Z424,Z424⟩,⟨(R u7 Z1124 7),Z3991,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1780,(R u121 Z2519 121)⟩,⟨⟨Z551,Z3578,Z551,Z551⟩,⟨Z1322,Z4059,Z1322,Z1322⟩,(R u71 Z1991 71),Z2663⟩,⟨⟨Z739,Z3787,Z739,Z739⟩,⟨Z1421,Z4129,Z1421,Z1421⟩,Z2218,Z2796⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3096,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,Z3941,Z984,Z984⟩,Z1620,(R u110 Z2381 110)⟩,⟨⟨Z459,Z3410,Z459,Z459⟩,⟨Z1168,Z4007,Z1168,Z1168⟩,Z1828,Z2583⟩,⟨⟨Z575,Z3632,Z575,Z575⟩,⟨Z1362,(R Z4077 u29 29),Z1362,Z1362⟩,Z2025,Z2684⟩,⟨⟨Z781,Z3829,Z781,Z781⟩,⟨(R Z1478 u125 125),(R Z4148 u53 53),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2234,Z2833⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u63 (R u61 Z3227 61) 63),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3957,Z1002,Z1002⟩,(R (R Z1661 u41 41) u49 49),Z2421⟩,⟨⟨Z490,Z3470,Z490,Z490⟩,⟨Z1204,Z4025,Z1204,Z1204⟩,Z1850,Z2625⟩,⟨⟨(R u6 Z644 6),Z3689,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1383,Z4094,Z1383,Z1383⟩,Z2063,Z2729⟩,⟨⟨Z863,Z3882,Z863,Z863⟩,Z1517,Z2256,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2910,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z913,Z3910,Z913,Z913⟩,Z1561,(R u110 Z2306 110)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3320,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1093 70),Z3979,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1748,Z2470⟩,⟨⟨Z527,Z3546,Z527,Z527⟩,⟨(R Z1295 u58 58),(R Z4046 u62 62),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2651⟩,⟨⟨(R u7 Z706 7),Z3761,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1409,Z4116,Z1409,Z1409⟩,Z2188,Z2782⟩⟩,⟨⟨⟨Z187,Z3052,Z187,Z187⟩,⟨Z957,Z3926,Z957,Z957⟩,Z1601,(R u110 Z2366 110)⟩,⟨⟨Z433,Z3372,Z433,Z433⟩,⟨(R u71 Z1139 71),Z3995,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1796 u97 97),Z2560⟩,⟨⟨Z557,Z3603,Z557,Z557⟩,⟨Z1339,Z4064,Z1339,Z1339⟩,(R u71 Z1999 71),Z2667⟩,⟨⟨Z751,Z3799,Z751,Z751⟩,⟨Z1425,(R Z4134 u45 45),Z1425,Z1425⟩,Z2222,Z2802⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3100 u122 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z988,Z3945,Z988,Z988⟩,Z1624,Z2389⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,⟨Z1176,(R Z4011 u62 62),Z1176,Z1176⟩,Z1832,(R Z2592 u122 122)⟩,⟨⟨Z579,Z3642,Z579,Z579⟩,⟨Z1371,(R (R Z4081 u29 29) u45 45),Z1371,Z1371⟩,Z2038,Z2688⟩,⟨⟨Z789,Z3858,Z789,Z789⟩,⟨Z1492,(R Z4153 u53 53),Z1492,Z1492⟩,Z2238,Z2839⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3302,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,(R Z3961 u45 45),Z1032,Z1032⟩,Z1701,(R Z2433 u127 127)⟩,⟨⟨Z500,Z3479,Z500,Z500⟩,⟨Z1213,Z4029,Z1213,Z1213⟩,Z1881,Z2630⟩,⟨⟨(R u70 Z664 70),Z3708,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1387,Z4098,Z1387,Z1387⟩,(R u121 Z2102 121),Z2738⟩,⟨⟨Z884,Z3886,Z884,Z884⟩,Z1522,Z2261,Z2882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
