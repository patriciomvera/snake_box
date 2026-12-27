import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2456956 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8523833435) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 442375) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 68725718605853)) (node (node (lf 139273) (lf 3293455) (lf 139273) (lf 139273)) (node (lf 90673421238059478307651620) (lf 117657945423896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687883331) (lf 15772442819)) (node (node (lf 963857191877664902) (lf 3342663) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11363464594523139899412) (lf 126456722931776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906513101) (lf 15638241449)) (node (node (lf 4228112411) (lf 3219847) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 990910679573217428) (lf 16040943847))) (node (node (node (lf 565253) (lf 8523604031) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 15435874311) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691421873) (lf 1135028616763637916)) (node (node (lf 12013707411) (lf 3178785) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 11275075624) (lf 4228243495) (lf 4228243495)) (lf 14564253893) (lf 128108474425541)) (node (node (lf 119307817394325) (lf 3539287) (lf 119307817394325) (lf 119307817394325)) (node (lf 11437260579666835947558) (lf 125358687682646) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040730831) (lf 109412288167125515646877738)) (node (node (lf 1318945) (lf 1089543) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 122609976533143) (lf 16040960233))) (node (node (node (lf 9740061023700435124228) (lf 8523620417) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716705222793) (lf 442385) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 140202699612375)) (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 128654940913716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1044953874766004360) (lf 108202919607636519910162470)) (node (node (lf 10404368998033204142098) (lf 3539301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953542185) (lf 16643981408) (lf 35737953542185) (lf 35737953542185)) (lf 6107603027) (lf 59930565189677)) (node (node (lf 11208532131) (lf 12885426181) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 16711884953) (lf 679987))) (node (node (node (lf 918828892453732484) (lf 3514795) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 15435874321) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 6913040483)) (node (node (lf 7822230220957683957892) (lf 3522875) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 105565599039546) (lf 3557187603) (lf 3557187603)) (lf 1053955576194228418) (lf 66527500755045)) (node (node (lf 4093878293) (lf 3482023) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280857) (lf 139654620758136) (lf 136901614280857) (lf 136901614280857)) (lf 14698569875) (lf 15906676941)) (node (node (lf 55528894341157) (lf 16643981317) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 121510733373595) (lf 2039929)))) (node (node (node (node (lf 1597573) (lf 8255135803) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 12885426183) (lf 56628003282983) (lf 56628003282983)) (lf 864796144299262110) (lf 68725718556749)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 126454038577176) (lf 15906218155) (lf 15906218155)) (lf 13893165251) (lf 59930162520133)) (node (node (lf 10330320810210796666888) (lf 3244369) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103915996995733) (lf 139650862661696) (lf 103915996995733) (lf 103915996995733)) (lf 8707854109071898132676) (lf 2040041)) (node (node (lf 86441664369572614550798358) (lf 3441021) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911276715) (lf 1761367) (lf 17114718439))) (node (node (node (lf 1613957) (lf 140204310257855) (lf 1613957) (lf 1613957)) (node (lf 57727649128457) (lf 16643981319) (lf 57727649128457) (lf 57727649128457)) (lf 106115691323553) (lf 53332690034767)) (node (node (lf 14161207443) (lf 3522851) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 14564335813) (lf 1062977070778040516)) (node (node (lf 6789122479188201341064) (lf 3490139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579116744491030) (lf 138552827412566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972615) (lf 130307900334251)) (node (node (lf 87045020344130017658339344) (lf 1089553) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860061) (lf 9076770979996205891734) (lf 15906513073))) (node (node (node (lf 368657) (lf 8120967233) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 12885426193) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 140202699579599)) (node (node (lf 86321931657363) (lf 3522869) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783081) (lf 12482723894) (lf 106114751783081) (lf 106114751783081)) (lf 58829979607107) (lf 131407277777123)) (node (node (lf 120409073885339) (lf 3457383) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119913) (lf 128658162139236) (lf 66524279119913) (lf 66524279119913)) (lf 5839151171) (lf 68726792429613)) (node (node (lf 11476983971) (lf 14362001413) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 51133398278171) (lf 2023603))) (node (node (node (lf 9961593105864873607174) (lf 3211529) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 16643981329) (lf 129204361715875) (lf 129204361715875)) (lf 13758931139) (lf 7181492323)) (node (node (lf 47830433718291) (lf 3350935) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840803) (lf 12483035194) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 15638257893)) (node (node (lf 12684861595) (lf 3473779) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 46734814781461) (lf 139104127590605)) (node (node (lf 99517413499043) (lf 17046683653) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 999920078253867162) (lf 136904835801273)))) (node (node (node (node (lf 1335443) (lf 14020088513050138345532) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 14362001415) (lf 56628540203047) (lf 56628540203047)) (lf 1581121) (lf 121510733455517)) (node (node (lf 1204243) (lf 3490073) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 139648178307096) (lf 12684992677) (lf 12684992677)) (lf 15503843527) (lf 57731139018789)) (node (node (lf 10330428900450345582600) (lf 3473749) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 846777897163571364) (lf 125358553464916) (lf 846777897163571364) (lf 846777897163571364)) (lf 5302214727) (lf 1925227)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 1540282755446358038) (lf 17114718383))) (node (node (node (lf 319495) (lf 140204243140798) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582280) (lf 17046683655) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7121298999747529801888) (lf 53332690001951)) (node (node (lf 1220629) (lf 3522857) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 15637979273) (lf 1062977070777794724)) (node (node (lf 7969822190145161560200) (lf 3440993) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772813337) (lf 126458467762266) (lf 31339772813337) (lf 31339772813337)) (lf 1712209) (lf 1071986469458690250)) (node (node (lf 106113677893785) (lf 11274616837) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 136903762043093) (lf 130857723101360))) (node (node (node (lf 1417361) (lf 3195139) (lf 1417361) (lf 1417361)) (node (lf 58826892337187) (lf 14362001425) (lf 58826892337187) (lf 58826892337187)) (lf 15235326147) (lf 1144036915530088606)) (node (node (lf 117110136283283) (lf 3473719) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686313) (lf 14630469686) (lf 11879686313) (lf 11879686313)) (lf 120410282221763) (lf 135805189808295)) (node (node (lf 120409073868947) (lf 3441003) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023577) (lf 128658296356966) (lf 66524816023577) (lf 66524816023577)) (lf 14430150867) (lf 16980484331)) (node (node (lf 8338730055520019054755) (lf 786437) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472861) (lf 104575551798932480008470554) (lf 135255098540210))) (node (node (node (lf 1302663) (lf 3244301) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 17046683665) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840311491) (lf 7181459491)) (node (node (lf 47832446984211) (lf 3547567) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 136351925076026) (lf 12148170899) (lf 12148170899)) (lf 5436448837) (lf 16712016103)) (node (node (lf 14832378013) (lf 3375481) (lf 14832378013) (lf 14832378013)) (lf 1116994424494424216) (lf 1531270608053633044) (lf 69826438324327)) (node (node (lf 125905692598437) (lf 1105937) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148527) (lf 1810525) (lf 1121531562716496056)))) (node (node (node (node (lf 1089541) (lf 16980345020) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 786439) (lf 127005338443943) (lf 127005338443943)) (lf 4362592305) (lf 139103053717661)) (node (node (lf 1812127763) (lf 3244315) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 105564391079976) (lf 1433647) (lf 1433647)) (lf 127008023044291) (lf 13134550210374361710628)) (node (node (lf 119307817394327) (lf 3408215) (lf 119307817394327) (lf 119307817394327)) (node (lf 846777897163456660) (lf 138552693194836) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 59930564976683)) (node (node (lf 12819095703) (lf 3539327) (lf 12819095703) (lf 12819095703)) (lf 35738222026805) (lf 122610110881991) (lf 140203773485231))) (node (node (node (lf 1368199) (lf 8523849825) (lf 1368199) (lf 1368199)) (node (lf 101716705222823) (lf 11274616849) (lf 101716705222823) (lf 101716705222823)) (lf 869299194036617376) (lf 69825364451415)) (node (node (lf 46732801122323) (lf 3522861) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (lf 972891882010476680) (lf 56631493189671)) (node (node (lf 50031738724379) (lf 3391845) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023607) (lf 139652607492186) (lf 66524816023607) (lf 66524816023607)) (lf 1712335) (lf 1071985919098699946)) (node (node (lf 1335331) (lf 442373) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 136903762043033) (lf 1007699))) (node (node (node (lf 1679493) (lf 3326211) (lf 1679493) (lf 1679493)) (node (lf 58827831861283) (lf 786449) (lf 58827831861283) (lf 58827831861283)) (lf 14161633475) (lf 6510338081)) (node (node (lf 117110136348821) (lf 3359035) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 15704342582) (lf 1466419) (lf 1466419)) (lf 129206509461699) (lf 9076843046387410583718)) (node (node (lf 981886983818403986) (lf 3342701) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115288703129) (lf 136355146301546) (lf 106115288703129) (lf 106115288703129)) (lf 14698602707) (lf 130307900350669)) (node (node (lf 55528894275619) (lf 15435874309) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697964) (lf 104576584825607806998102042) (lf 17114783975))) (node (node (node (lf 1695903) (lf 3162383) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 10200989720) (lf 4094042157) (lf 4094042157)) (lf 15369674949) (lf 15369789603)) (node (node (lf 118207768879251) (lf 3342661) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 117660629778496) (lf 1482805) (lf 1482805)) (lf 14832738507) (lf 136904835915945)) (node (node (lf 8117414157133615939732) (lf 3473785) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665754) (lf 121510599237829) (lf 69826438324271)) (node (node (lf 8412490009117514285188) (lf 11274616839) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96114251527134608856825886) (lf 51133398294605) (lf 8389615723))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8523833403) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 1105974) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117023) (lf 53332555767885)) (node (node (lf 270353) (lf 3522835) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 119856968712216) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 15772442787)) (node (node (lf 963857191810515078) (lf 3342667) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11363464596172608667668) (lf 128655746220096) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738501) (lf 16712016101)) (node (node (lf 6375596059) (lf 3375485) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 972894631594852500) (lf 17114718443))) (node (node (node (lf 1122437) (lf 14093884496544365527102) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 15436144742) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 1135028616360984732)) (node (node (lf 14161191059) (lf 3211553) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 15637995717) (lf 130307497681093)) (node (node (lf 101715094446217) (lf 3359067) (lf 101715094446217) (lf 101715094446217)) (node (lf 11437260579666835947542) (lf 126458199326806) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13893198023) (lf 109412288176132714901618730)) (node (node (lf 53328528793625) (lf 1106053) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504349) (lf 9076798002144061571270) (lf 16040960209))) (node (node (node (lf 11342651529) (lf 8389599329) (lf 11342651529) (lf 11342651529)) (node (lf 6789194545579406164104) (lf 1187894) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570601027) (lf 122610245099679)) (node (node (lf 83417800140907063963435012) (lf 3424565) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215908654132681342992) (lf 136351522422836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1663051) (lf 13208337187768711561254)) (node (node (lf 102815008792731) (lf 3359079) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953542169) (lf 16912449632) (lf 35737953542169) (lf 35737953542169)) (lf 5704933443) (lf 68726792478797)) (node (node (lf 11476967587) (lf 12885991488) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 1117012018962530456) (lf 1666398938913718322))) (node (node (node (lf 253969) (lf 3547567) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 15436226662) (lf 129204227498147) (lf 129204227498147)) (lf 55531042021443) (lf 7181475939)) (node (node (lf 7822230220957885309060) (lf 3178813) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 116560715481146) (lf 3959873587) (lf 3959873587)) (lf 1053962173398221003) (lf 57731273498665)) (node (node (lf 6241624093) (lf 3359091) (lf 6241624093) (lf 6241624093)) (node (lf 106115288604825) (lf 139654889193596) (lf 106115288604825) (lf 106115288604825)) (lf 8043744303020015894674) (lf 15906676909)) (node (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244535) (lf 122610245066907) (lf 206716307046456)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 12886007872) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 68725718556701)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 128653061865496) (lf 11879686309) (lf 11879686309)) (lf 14430036163) (lf 59930162520101)) (node (node (lf 10330428900450345598996) (lf 3375445) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 99517816152213) (lf 117661971955796) (lf 99517816152213) (lf 99517816152213)) (lf 1695823) (lf 16712016041)) (node (node (lf 10805829787) (lf 3473789) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 47834326425623) (lf 16040911055))) (node (node (node (lf 1105927) (lf 140203773386943) (lf 1105927) (lf 1105927)) (node (lf 89462576903014139050622984) (lf 16644104312) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557171377) (lf 69825498701915)) (node (node (lf 12013756563) (lf 3211559) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 138549740404776) (lf 12819243183) (lf 12819243183)) (lf 15638077637) (lf 1062977070778040484)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515577) (lf 139652339056726) (lf 1515577) (lf 1515577)) (lf 16040714439) (lf 130307900137643)) (node (node (lf 87046201075363972919820304) (lf 1187973) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738221977645) (lf 9076798002144061472918) (lf 130857723298000))) (node (node (node (lf 630801) (lf 1729451534465302592) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 12886089792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 140202699579551)) (node (node (lf 99516071190675) (lf 3359031) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702697) (lf 12885426230) (lf 11879702697) (lf 11879702697)) (lf 12175256455500821782594) (lf 128108608643271)) (node (node (lf 102815008776339) (lf 3539303) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119897) (lf 136354743648356) (lf 66524279119897) (lf 66524279119897)) (lf 5839151123) (lf 13429720636300764741676)) (node (node (lf 12013854883) (lf 14362386518) (lf 12013854883) (lf 12013854883)) (lf 106115557138589) (lf 51133398212635) (lf 1859795))) (node (node (node (lf 1302673) (lf 3227913) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 16644186232) (lf 129205167055019) (lf 129205167055019)) (lf 14295802051) (lf 6913024067)) (node (node (lf 30238650343447) (lf 3408193) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840787) (lf 125356808634426) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 136904835916005)) (node (node (lf 14832345243) (lf 3506547) (lf 14832345243) (lf 14832345243)) (lf 864792845361676440) (lf 51132995510293) (lf 139104127590573)) (node (node (lf 125905692565667) (lf 17046741118) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211759) (lf 999920078253801626) (lf 136905708339416)))) (node (node (node (node (lf 1597587) (lf 139104127525053) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 14362402902) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356260913) (lf 139103053766861)) (node (node (lf 1543675923) (lf 3522841) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 98967321215016) (lf 15906218149) (lf 15906218149)) (lf 15503909063) (lf 59930162274341)) (node (node (lf 88520954929301) (lf 3490133) (lf 88520954929301) (lf 88520954929301)) (node (lf 846777897163571348) (lf 126458065109076) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449731147) (lf 67627415085163)) (node (node (lf 10671579287) (lf 3408255) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 1540278906820018198) (lf 140203773485287))) (node (node (node (lf 581639) (lf 140203706269886) (lf 581639) (lf 581639)) (node (lf 89464347826477860678565896) (lf 17046757502) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 869299194305118384) (lf 69825498701903)) (node (node (lf 29138736029715) (lf 3162411) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 105565196386356) (lf 16040452267) (lf 16040452267)) (lf 15638143185) (lf 1892455)) (node (node (lf 1269787) (lf 3490145) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 128657491050586) (lf 66524279136309) (lf 66524279136309)) (lf 1513254010252525584) (lf 1071986469458690218)) (node (node (lf 725166411895472272) (lf 11275378728) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570810909) (lf 119311441764505) (lf 130857454665904))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (node (lf 58827831877675) (lf 14362484822) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 1144036915530023070)) (node (node (lf 99516339658901) (lf 3506487) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 786486) (lf 12953460909) (lf 12953460909)) (lf 129206375243971) (lf 9076870068535266394310)) (node (node (lf 837756402579759250) (lf 3457387) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279021593) (lf 136354877866086) (lf 66524279021593) (lf 66524279021593)) (lf 14698586323) (lf 15906726093)) (node (node (lf 1351717) (lf 1089632) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 104576584825608357357961242) (lf 17114800375))) (node (node (node (lf 1433735) (lf 3260685) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 17046839422) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377182403) (lf 15504023779)) (node (node (lf 47832447049751) (lf 3178821) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824099) (lf 138550948364346) (lf 12550824099) (lf 12550824099)) (lf 7315628109) (lf 1908967)) (node (node (lf 12684861589) (lf 3408249) (lf 12684861589) (lf 12684861589)) (lf 1116998273120665752) (lf 12544200348022960848916) (lf 61030076833871)) (node (node (lf 125906229469349) (lf 1187975) (lf 125906229469349) (lf 125906229469349)) (lf 34638576148511) (lf 53332555817045) (lf 1121531562716496056)))) (node (node (node (node (lf 73733) (lf 139104060407996) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 1106016) (lf 127005338427555) (lf 127005338427555)) (lf 4362592289) (lf 1135028616763703500)) (node (node (lf 82814444134824463330082835) (lf 3277083) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228259887) (lf 116559507521576) (lf 4228259887) (lf 4228259887)) (lf 127008023109831) (lf 13134568224772871192612)) (node (node (lf 101715094462601) (lf 3424599) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638441930775) (lf 139652204838996) (lf 34638441930775) (lf 34638441930775)) (lf 14027448523) (lf 58830516477995)) (node (node (lf 14966579351) (lf 3211649) (lf 14966579351) (lf 14966579351)) (lf 35738222026797) (lf 122610110881943) (lf 140203773452495))) (node (node (node (lf 1630343) (lf 8523849793) (lf 1630343) (lf 1630343)) (node (lf 101716705222821) (lf 11275477032) (lf 101716705222821) (lf 101716705222821)) (lf 869298094524989600) (lf 52232909938719)) (node (node (lf 29139004497941) (lf 3178801) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 12080382004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044949476048404616) (lf 61029808136231)) (node (node (lf 50031738740763) (lf 3424613) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772715033) (lf 15301640288) (lf 31339772715033) (lf 31339772715033)) (lf 1712333) (lf 1941613)) (node (node (lf 2885984291) (lf 1089590) (lf 2885984291) (lf 2885984291)) (lf 106115557187741) (lf 16711885013) (lf 1007667))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 1187936) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235375299) (lf 6510321697)) (node (node (lf 6641530511650192507012) (lf 3391803) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 16643981366) (lf 3691421747) (lf 3691421747)) (lf 129207314800843) (lf 9076870068535266164902)) (node (node (lf 1286173) (lf 3244399) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 138554169589866) (lf 136902151184565) (lf 136902151184565)) (lf 14430134467) (lf 139104127639757)) (node (node (lf 29140078370853) (lf 15436128358) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 122610379350227) (lf 17114783959))) (node (node (node (lf 1695919) (lf 3211535) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 102264782405656) (lf 7315267629) (lf 7315267629)) (lf 125908377247941) (lf 15772475619)) (node (node (lf 118208171548823) (lf 3162439) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608782372) (lf 119859653066816) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480331) (lf 15638257833)) (node (node (lf 1302559) (lf 3506553) (lf 1302559) (lf 1302559)) (lf 94905178115550791936065562) (lf 121510599237781) (lf 69826438291535)) (node (node (lf 8412526037914533249156) (lf 11275395112) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405487) (lf 68725718605909) (lf 8389615707))))) (node (node (node (node (node (lf 1204357) (lf 8255266907) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 12482723847) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 68725987057749)) (node (node (lf 401425) (lf 3178773) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 10201333784) (lf 11611234469) (lf 11611234469)) (lf 12027664488512300269574) (lf 8634112179769926238370)) (node (node (lf 1253401) (lf 3178833) (lf 1253401) (lf 1253401)) (node (lf 103916265447603) (lf 136352327729216) (lf 103916265447603) (lf 103916265447603)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 4228112407) (lf 3391869) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 990909030104334484) (lf 16040943823))) (node (node (node (lf 1220741) (lf 140204310388959) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 15704342535) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389105) (lf 1826911)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 126455112319016) (lf 7449600047) (lf 7449600047)) (lf 14564335815) (lf 128108474179749)) (node (node (lf 119309428007061) (lf 3391835) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437233557518980268054) (lf 128657222615126) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966972619) (lf 131407546245323)) (node (node (lf 35736342732825) (lf 139269) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860085) (lf 8191327264458147414166) (lf 16040960177))) (node (node (node (lf 6198790635083801870468) (lf 8389599297) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 12482723857) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644342851) (lf 140202699612367)) (node (node (lf 83418980732527781374738436) (lf 3473717) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 138550545711156) (lf 106114751783085) (lf 106114751783085)) (lf 58829979623499) (lf 13208364209916567142438)) (node (node (lf 120407194837147) (lf 3408231) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023605) (lf 17046683744) (lf 66524816023605) (lf 66524816023605)) (lf 5704933395) (lf 68726792478765)) (node (node (lf 12013838499) (lf 14227767301) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 1794139) (lf 2023651))) (node (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 15704342545) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 6778806339)) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 117660227125306) (lf 3691405347) (lf 3691405347)) (lf 1053962173263995074) (lf 66527500754985)) (node (node (lf 10805813403) (lf 3391859) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 1744981) (lf 16980484301)) (node (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244527) (lf 122610245001371) (lf 136905775456441)))) (node (node (node (node (lf 1335431) (lf 8389501021) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 14227767303) (lf 30239724199971) (lf 30239724199971)) (lf 1144019871287591070) (lf 121510733455565)) (node (node (lf 1450129) (lf 3375385) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 136349643374616) (lf 12685025453) (lf 12685025453)) (lf 15503777987) (lf 59930430971973)) (node (node (lf 10330428896601853558792) (lf 3391829) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916265447573) (lf 119860995244116) (lf 103916265447573) (lf 103916265447573)) (lf 5436465227) (lf 1908905)) (node (node (lf 10805829783) (lf 3506557) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 52232641372183) (lf 16040911023))) (node (node (node (lf 73735) (lf 140204243271902) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582308) (lf 16912449543) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171361) (lf 53332690001999)) (node (node (lf 14161240211) (lf 3408169) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 139649252048936) (lf 16040468655) (lf 16040468655)) (lf 14027366537) (lf 1044961022799544484)) (node (node (lf 7969822186296669536392) (lf 3375457) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558581) (lf 14630518874) (lf 35737953558581) (lf 35737953558581)) (lf 16040845519) (lf 131407411962059)) (node (node (lf 106113677910173) (lf 10200743941) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977629) (lf 9076798001593970114710) (lf 130857723297968))) (node (node (node (lf 9887797121271134814212) (lf 3162371) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 14227767313) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 1144036915530088654)) (node (node (lf 117108257235091) (lf 3408183) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 14227767350) (lf 12953460911) (lf 12953460911)) (lf 120410416455883) (lf 131407143526599)) (node (node (lf 120407194820755) (lf 3359083) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953443865) (lf 138553766936676) (lf 35737953443865) (lf 35737953443865)) (lf 6107586627) (lf 13429788191944845393964)) (node (node (lf 15235080355) (lf 14630469637) (lf 15235080355) (lf 15235080355)) (lf 139101174472885) (lf 52232909840411) (lf 1859763))) (node (node (node (lf 1433745) (lf 3178765) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 16912449553) (lf 129205167022243) (lf 129205167022243)) (lf 15369543875) (lf 6913024035)) (node (node (lf 47830836387863) (lf 3440961) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550840499) (lf 126456320278586) (lf 12550840499) (lf 12550840499)) (lf 5167996997) (lf 15638257893)) (node (node (lf 10805813397) (lf 3539315) (lf 10805813397) (lf 10805813397)) (lf 1116998273120764072) (lf 1531274456545771588) (lf 9298226494919463764140)) (node (node (lf 125906229436579) (lf 139271) (lf 125906229436579) (lf 125906229436579)) (lf 35738356211743) (lf 990912328639266970) (lf 136905708339384)))) (node (node (node (node (lf 1597603) (lf 16980476124) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 14630469639) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260897) (lf 139103053766813)) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 11274731560) (lf 15906349229) (lf 15906349229)) (lf 118211393151171) (lf 13134568226422340206660)) (node (node (lf 84122774184073) (lf 3539285) (lf 84122774184073) (lf 84122774184073)) (node (lf 828761849185206420) (lf 128657088397396) (lf 828761849185206420) (lf 828761849185206420)) (lf 6375989319) (lf 61030211084331)) (node (node (lf 12819095707) (lf 3441023) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 1540282755446259734) (lf 131407411994799))) (node (node (node (lf 1122439) (lf 1148553160883421374) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 10200743953) (lf 97318121824421) (lf 97318121824421)) (lf 869299194305118368) (lf 69825498701855)) (node (node (lf 46730922074131) (lf 3195179) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 14564335753) (lf 57731273482311)) (node (node (lf 32437673631771) (lf 3514795) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953558569) (lf 136354072559706) (lf 35737953558569) (lf 35737953558569)) (lf 14027448525) (lf 1071986469458493610)) (node (node (lf 864779649745649808) (lf 12080021509) (lf 864779649745649808) (lf 864779649745649808)) (lf 95509714830349899919622172) (lf 16711885015) (lf 129757943038128))) (node (node (node (lf 1286277) (lf 3227907) (lf 1286277) (lf 1286277)) (node (lf 58827026554915) (lf 14630469649) (lf 58827026554915) (lf 58827026554915)) (lf 14161600707) (lf 1144036915261587614)) (node (node (lf 117108525703317) (lf 3522871) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460905) (lf 15301640246) (lf 12953460905) (lf 12953460905)) (lf 129207314784459) (lf 9076870068535266394278)) (node (node (lf 981871590655615122) (lf 3539307) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 94300641436780481642561560) (lf 138553901154406) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 14295916739) (lf 15906726061)) (node (node (lf 29139809902627) (lf 15301640197) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 104576584825608357357895706) (lf 16712130791))) (node (node (node (lf 1695879) (lf 3293453) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 92369177608216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14295867589) (lf 15772459235)) (node (node (lf 84023517438318590189256710) (lf 3195205) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (lf 14027432139) (lf 15638257833)) (node (node (lf 14832345237) (lf 3424633) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 1531274456545656852) (lf 61030076833839)) (node (node (lf 125906229502117) (lf 10200743943) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705591) (lf 68725987057755) (lf 136904768684216)))) (node (node (node (node (lf 172037) (lf 139104060407996) (lf 172037) (lf 172037)) (node (lf 783718705347707014) (lf 15301640199) (lf 783718705347707014) (lf 783718705347707014)) (lf 96716463925156082222497824) (lf 995415378645057692)) (node (node (lf 10134659219) (lf 3326235) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 117659019165736) (lf 7449485359) (lf 7449485359)) (lf 8486466157489704943750) (lf 13134568226422339960868)) (node (node (lf 119309428007063) (lf 3473751) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638307680279) (lf 119861129461846) (lf 34638307680279) (lf 34638307680279)) (lf 14027448519) (lf 109412288176133265261609034)) (node (node (lf 14966841503) (lf 3277185) (lf 14966841503) (lf 14966841503)) (lf 35738222026781) (lf 135804250415255) (lf 140203773452463))) (node (node (node (lf 1122313) (lf 8523817057) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 12080021521) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 69825364418591)) (node (node (lf 46731190542357) (lf 3211569) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (lf 1044953874094915720) (lf 13208364209916567371846)) (node (node (lf 50031738707987) (lf 3457381) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136297) (lf 15435874400) (lf 66524279136297) (lf 66524279136297)) (lf 1728595) (lf 68726792478821)) (node (node (lf 6644080675) (lf 12482723845) (lf 6644080675) (lf 6644080675)) (lf 139101174472891) (lf 14564368537) (lf 811091))) (node (node (node (lf 1679517) (lf 3449251) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 15301640209) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8338874188302428700867) (lf 12986944728738600452128)) (node (node (lf 7822122132367603810436) (lf 3440955) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 16912449590) (lf 3959857203) (lf 3959857203)) (lf 129207314768067) (lf 9076870067985174806694)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (node (lf 101716973658265) (lf 139653681234026) (lf 101716973658265) (lf 101716973658265)) (lf 14430134419) (lf 139104127639725)) (node (node (lf 55528357437477) (lf 15704342533) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 122610379350219) (lf 16577781975))) (node (node (node (lf 927837191354318982) (lf 3244303) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 105563317338136) (lf 4094009381) (lf 4094009381)) (lf 8412670172895966150788) (lf 15504007363)) (node (node (lf 711652314142883974) (lf 3211591) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11363464596172608782356) (lf 12885688384) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432133) (lf 16712016101)) (node (node (lf 4228128799) (lf 3539321) (lf 4228128799) (lf 4228128799)) (lf 94905178124557991190806554) (lf 121510330671253) (lf 69826438291503)) (node (node (lf 8412526040113556504708) (lf 12080021511) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405471) (lf 51133398294557) (lf 8389615675))))) (node (node (node (node (node (lf 1335429) (lf 8255266875) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 12483354682) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866527) (lf 53332555767837)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 125354526933016) (lf 12684992683) (lf 12684992683)) (lf 12027736546106338197510) (lf 1876069)) (node (node (lf 13745439023113) (lf 3211601) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740197) (lf 138551351017536) (lf 101716973740197) (lf 101716973740197)) (lf 15906611405) (lf 15638241449)) (node (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 990910679573102740) (lf 16040943791))) (node (node (node (lf 1351813) (lf 140204310388927) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 15704580202) (lf 22542605918217) (lf 22542605918217)) (lf 106115691389089) (lf 53332690034775)) (node (node (lf 12013723795) (lf 3457315) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 128654135607336) (lf 11879702699) (lf 11879702699)) (lf 15638143175) (lf 130307497435301)) (node (node (lf 119309428072601) (lf 3440987) (lf 119309428072601) (lf 119309428072601)) (node (lf 11437260579666835849238) (lf 136353804124246) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714443) (lf 131407546245291)) (node (node (lf 53330676293657) (lf 1187845) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860077) (lf 9076798002144061571222) (lf 16040927409))) (node (node (node (lf 237585) (lf 8389402689) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 12483436602) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033746499) (lf 140202699612319)) (node (node (lf 83418980840616371454885892) (lf 3506485) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702701) (lf 139650057355316) (lf 11879702701) (lf 11879702701)) (lf 58829979639883) (lf 13208364209366475784230)) (node (node (lf 102814874558611) (lf 3424615) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638497305) (lf 126459138850916) (lf 31339638497305) (lf 31339638497305)) (lf 6107619411) (lf 68726792429645)) (node (node (lf 15235063971) (lf 14228168788) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 51133398278219) (lf 2023635))) (node (node (node (lf 647185) (lf 3178761) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 15704662122) (lf 102816082649251) (lf 102816082649251)) (lf 11953940561512599404548) (lf 6778806307)) (node (node (lf 30238247673875) (lf 3277119) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405331) (lf 119859250413626) (lf 3691405331) (lf 3691405331)) (lf 1053962173398212802) (lf 66527500738601)) (node (node (lf 10537361557) (lf 3424627) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 51132995625029) (lf 16980484269)) (node (node (lf 125905424130211) (lf 16912523388) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244511) (lf 999920078253867210) (lf 136905775325369)))) (node (node (node (node (lf 1597575) (lf 8389500989) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 14228185172) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196232862) (lf 139103053766869)) (node (node (lf 1712273) (lf 3408153) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 138548666662936) (lf 15906250925) (lf 15906250925)) (lf 14430101703) (lf 59930430971941)) (node (node (lf 10330428900450345598984) (lf 3424597) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103915996881045) (lf 14227865684) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 16712016041)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 1540282755446358086) (lf 17114718415))) (node (node (node (lf 188423) (lf 140204243271870) (lf 188423) (lf 188423)) (node (lf 89464347826474012186542088) (lf 16912539772) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557105825) (lf 69825498701911)) (node (node (lf 7748434236364146507923) (lf 3457321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 12080037940) (lf 11745452199) (lf 11745452199)) (lf 15638143173) (lf 1062975421309026468)) (node (node (lf 7969822190145161576584) (lf 3408225) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772813353) (lf 125358956118106) (lf 31339772813353) (lf 31339772813353)) (lf 8781650092566125297862) (lf 131407411765419)) (node (node (lf 106113677910169) (lf 10201636888) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 14564384981) (lf 1071986469257216176))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 14228267092) (lf 1400875) (lf 1400875)) (lf 14161584323) (lf 1004422578034032798)) (node (node (lf 99516339626131) (lf 3424567) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 14362001462) (lf 106114751766697) (lf 106114751766697)) (lf 129206509478091) (lf 131407143297191)) (node (node (lf 120409073901723) (lf 3391851) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023593) (lf 139653278580836) (lf 66524816023593) (lf 66524816023593)) (lf 6107586579) (lf 15906726117)) (node (node (lf 15235113123) (lf 14630821978) (lf 15235113123) (lf 15235113123)) (lf 139101174472877) (lf 104576584825608357357961290) (lf 1728691))) (node (node (node (lf 1695889) (lf 3195149) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 16912621692) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747289283) (lf 7181459523)) (node (node (lf 47832447000599) (lf 3473729) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 128655343566906) (lf 12148170915) (lf 12148170915)) (lf 7315497035) (lf 128108608659625)) (node (node (lf 12684894365) (lf 3252619) (lf 12684894365) (lf 12684894365)) (lf 1116998273120764056) (lf 1531274456545771540) (lf 1957999)) (node (node (lf 99517413531813) (lf 1187847) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956087) (lf 999919527894007962) (lf 136905708208312)))) (node (node (node (node (lf 873787397950718084) (lf 16980476092) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 14630838362) (lf 127004935774371) (lf 127004935774371)) (lf 4362592317) (lf 139103053717709)) (node (node (lf 3422724115) (lf 3195163) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 102265856147496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486173379) (lf 13134568226422340206628)) (node (node (lf 119307280507029) (lf 3359063) (lf 119307280507029) (lf 119307280507029)) (node (lf 846776247694688404) (lf 136353669906516) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731143) (lf 59930565173291)) (node (node (lf 14966579355) (lf 3473791) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 12617996332616565440534) (lf 140203773485263))) (node (node (node (lf 1237127) (lf 8523849849) (lf 1237127) (lf 1237127)) (node (lf 92919941079177) (lf 10201735192) (lf 92919941079177) (lf 92919941079177)) (lf 869299194305052832) (lf 52232909938767)) (node (node (lf 46731190509587) (lf 3309867) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (lf 1044953874766020804) (lf 57731273252903)) (node (node (lf 32437539397651) (lf 3375461) (lf 32437539397651) (lf 32437539397651)) (node (lf 35737953558553) (lf 138553095848026) (lf 35737953558553) (lf 35737953558553)) (lf 14027448525) (lf 1062978719843958954)) (node (node (lf 864779649611399312) (lf 12080685108) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115557187765) (lf 14564384921) (lf 1007715))) (node (node (node (lf 1417349) (lf 3260675) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 14630920282) (lf 58827831894059) (lf 58827831894059)) (lf 15235342531) (lf 6510338141)) (node (node (lf 117110136316053) (lf 3277113) (lf 117110136316053) (lf 117110136316053)) (node (lf 7084346957107568115856) (lf 15435874358) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416439491) (lf 8781695141208057757862)) (node (node (lf 981886983952629915) (lf 3244397) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115288703145) (lf 139653412798566) (lf 106115288703145) (lf 106115288703145)) (lf 14295916691) (lf 139104127639781)) (node (node (lf 55528088969251) (lf 15301910628) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 104576584816600607743361050) (lf 16712130775))) (node (node (node (lf 1433759) (lf 3326221) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 98966247473176) (lf 4094009387) (lf 4094009387)) (lf 15369609413) (lf 15369789635)) (node (node (lf 87421443301523) (lf 3227973) (lf 87421443301523) (lf 87421443301523)) (node (lf 837768498751226002) (lf 116561118134336) (lf 837768498751226002) (lf 837768498751226002)) (lf 13758980293) (lf 16712016103)) (node (node (lf 14832607389) (lf 3449251) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550665770) (lf 121510599237843) (lf 69826438324303)) (node (node (lf 6641602578041397330052) (lf 10201653272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672799) (lf 53332555816989) (lf 8523849851)))) (node (node (node (node (lf 303109) (lf 2089087) (lf 303109) (lf 303109)) (node (lf 1035923583082487942) (lf 15301927012) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691421881) (lf 1135028616763703452)) (node (node (lf 10403094675) (lf 3440927) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 119858042454056) (lf 4228243499) (lf 4228243499)) (lf 14027382981) (lf 130307766132963)) (node (node (lf 101715631349909) (lf 3490135) (lf 101715631349909) (lf 101715631349909)) (node (lf 30239992635415) (lf 14362083414) (lf 30239992635415) (lf 30239992635415)) (lf 14966989007) (lf 109412288176133265261609002)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 118211661586583) (lf 9372022478413690945710))) (node (node (node (lf 9739988966106397196292) (lf 8523817025) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104984289445) (lf 12080783412) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 122610245099727)) (node (node (lf 46732801155093) (lf 3375413) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605737) (lf 126455917625396) (lf 35737416605737) (lf 35737416605737)) (lf 1044953874766020744) (lf 13208364209916567371814)) (node (node (lf 10404224882845128286226) (lf 3506533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279136281) (lf 15704342624) (lf 66524279136281) (lf 66524279136281)) (lf 5839167571) (lf 59930565189709)) (node (node (lf 87650737709102135901454371) (lf 12483338298) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 136903762026649) (lf 811059))) (node (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 15302008932) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 1859683)) (node (node (lf 7822230218758660702340) (lf 3473723) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187619) (lf 17046683702) (lf 3557187619) (lf 3557187619)) (lf 981897982156300482) (lf 1908841)) (node (node (lf 2214830101) (lf 3309935) (lf 2214830101) (lf 2214830101)) (node (lf 136901614280873) (lf 138555109113976) (lf 136901614280873) (lf 136901614280873)) (lf 14698569923) (lf 16980484325)) (node (node (lf 55528894308389) (lf 15704563818) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 122610379350171) (lf 1144050661371723990))) (node (node (node (lf 1187857) (lf 3260687) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 116558433779736) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 15504007331)) (node (node (lf 963853893275631750) (lf 3227975) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11363446580124630417428) (lf 125357211287616) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832771277) (lf 1908965)) (node (node (lf 2080595991) (lf 3187075) (lf 2080595991) (lf 2080595991)) (lf 105016045559987) (lf 990910679573217476) (lf 13503584176538449985582)) (node (node (lf 8412526040113757855876) (lf 12080701492) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117051) (lf 68725718605901) (lf 8523833451))))))
set_option maxRecDepth 524288 in
private def p2456956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fee1e6881697f31f7424986f70b6a1b643e585a897ef0b741d282fa97eb0b6c197820b05fe1b0c5f9c8bf17e326444a14bef8f921f1c2c08583062605dc5f6c50300c12fae330869697d320142a087c297b313e45ec4be78d5a1aac282876300c12f6e2958bda97cb085c37c86d897c71e0439c4be18faa1f425efc6630e7a1c724a6c99112992f6e15c807c97ab1f4c4164bd38cfe005a5e6c4fb05120182394c729167e1fe45a18bcd10322f4c5ea8bcd0e522cfc3ff8b450ff22d0c4028b2d14b6286c4e983c7078a01845ed85e90bd61f1c2668bd110692f6e3948b3f17a62f543ff8b45070620ca5e9c729167e20145968bdb0292296c5e687f91686274c5e983c500c21d9440a4bdd84ce0e525edc729167e1fe45a187ff168a274c52d8805165a2f345ea8a1b176610145d8882f102a0f1c1e287c700c213ec2f64bd78b222a140778ad297ab1ca459f87ff168a2f5450d8a5b100a2cb43c88bb297ab2f343948b3f0ffe2d143fc8b43100a2cb452d8a1b17aa2f4429385eb070620625eacbcd0e522cfc3fc8b43100a2cb452d89d317aa2f4c1e3806117ae1f1c2f38bd989f620525ebc729167e1ffc4188b4497ab1ca459f87f916860f145e9cbcd0e522cfc3fc881916852f46203840500f92f3e2b6847f08be11725e6c729167e1fe45a18805165a184c52d89d30c2a01845e5c3c517931d9c40b4bc78f1e20b25e2c9391787261c4b94bc181e603c45c74bbf950a02fc55d4bbd86421afc5dcc8d1172325844a44b8f841e08445bccb7900051cae058856e8e532e445a18b8f0e521cac1328a5b13a62ee41e3806109f220525dccb8f0e521cac5dc8b918e522e3c135826d04ca296c50d89d30fee1fec5a28b2d09ba136c26a8b91002e01f40308bbd02a20bd42038177071d2ef63948b8f04d609b452d8a1b13a61fdc3fd8b45165a13745d9801710f705442f44729971e09b450d89d30e521f2c5c88b2d0ff62d0c43d8bb69777217c49e4bab81de0c8a5d2c20b06412e8e2e08a84973f16442b78b939746245a43dc9d314362e3c136872917222e4a394cb8f04d6099452d8a1b13a61ca443d8b450fee20045a18b2d029e05440a4807d17121d7403087310c2614b42f3487b8e522e3c135826514b6286c4e98b9f16861fec596814f02a205245d9887b171201842f385070e612e7e5cf8ba50e522e3c52d89d302d60e2c3ae8baa8e531ca42f78b2d0ff62d0c3a88b9f0e5217bc59687fb1773205c5a14b93965a20043c18b448e532e7c5c7826b04da09945c98b2d0ff62d0c3948bb5176f1d443984bb58e4e205a394c729102d2ec61c787c9105d2e4e52d8a1b13a617b45d98b450fee2d0c5c9861500c12e7e5c7826b04da296c50d89d3070e2e7c5a28bb116861fec5968b910bde2ece323864500f92ec65cf8b45171e0e0452d89d3174e2eaa5d7c85b11820bf25d6c7d90cf61f425d5c783105e2ea63e28730974721944854b85800607845c24b9f971e0e1c136826514b6286c4e987f710022d0c59683c700c22e4e30985ed172315842af8016971f296c4e98b8f17221f2c3e6839317262e7c5a287f710022d0c59683c7078a17b45d0c61300c12e7e5c98b8f17221f341c983950f96296c50d89d3080e101443d807d0e6a2e9c5a187fb165a19142f74b93971e2e443e68393072a296c50d89d317262d14203840500fa133c26d8b9e97232e3c52d8a1b13a62e445a28ba910f61ce45d1839307220bcc17a8ba1002d2e8e50d8a5b17222d145d4887b0e721ccc5c789d3174e2e8c5a187fb165a136c03e8405172a0e525d4cb91168a2e3c52d8a1b13a6101c1c883950f9e0bcc17a801717461cdc5d38b430ff62cb432385ee974f0f1c3ae4ba394b6274c26e84d3173f2cb43fd8b43078e0f140304b91971e296c50d89d30fee20045a18b2d172213745c98393172b0bcc17a801697271fdc5a183c717292e4639b875d078e18541c987cf0bd92e3e52d8a1b13a62e440b48b8f029e05445c48b9710f62d143fb8b9516861d745c94b978e661ce414a84fb00c12e3e5c8816914b6274c5968b970ff62e3a5c8ca5b13a62e440a88147165a1fec5a18b9d8eba205a5c8ca5b1436274c5c48ba3029e05245c8801705e60e345ce87330e721d7426d8b4300fa1fdc5cf4ba3974605540b58b2d0ff62d0c5d2c75110352e8e59687fb168620045a289d314362e2452d81430eba2e6a5c8ca5b1436274c0a78149171613743ae873916861fdc5c84ba194b6286c26e84d9165a01f44008b9f880a2d125cec19514b6286c4e982b900fa1e5c2938b4517261fdc4008b43165a05243ae4b97965a1fec5a18b9314b6274c0b483c500c213e45cb4b9b8f061cca5ccc7d310612e5e59687fb102a2d0a5caca5b13a61fdc4008b43165a0f1426a80609727296c50d89d30e6e1cd43408683002e05440a58b2d10022e465a2887b8f321e5c03e486f90f6214e026885310dd2e3e3ae8b42971b21340014b8b8d02137439b4b898d021a0c00b4b8780062e16026884d12fe21b25c1c97117032644465475d8eba1d6c0304b7f89b619142f34b7d85da0edc1c74b7b8926168a5bcc06910a2260443d4b7790f601a25bac963132225c25b9c451089a1cc25b8c2170db12dbe06b858296db0d145654b6b95962da61a78a9496cf2d945658345155d2d9619983391565) (ReplayFast.packedGroup 6 0x140c23e4cf38f1a1eca678c05100a6023c3b687b499df1fb43eb89cb14a62cac58e883919d62ca2674cce50ed21dac6744ced8ce61ab2675cce50ece1d94674cba100c2339e1e8881899cb205440b83cf1741338e0c68199086d2e8630a8ba099c3149c28d87b299bb1e3c29c87b299ab0f341894cd389221b4a65fc7cb0b0532c65e187e2995b1bcc36a4c7d98fa1f8a651c1710a0e32b2650c46d0d59327e386824c992b0794649c215049132463c586d2990b08041904c7d991a310c4b94c6d85220182629c65f04021b525f7c3610fdd26c61b087ec8fe727843f9832b1362314c4dc8bef136a0cbc6484bef8fae272432d89ad17de3252629c65b135a26c45f7832b0fdd2fbe2df85b9138a32144e449b18656196c64d89ac8fe727845f789b50cb626b400f801d0fe627244d88c530faa26e44ec82db05fe2314463885f10c224f44898c930fea1b7c60a870313a9314e32d89ad17de26d43f989c913621fb43f78c7d192526c600f801d06ce0da44dc89c113620b6c17f88c1118e216c43088ad1226314c64987eb0faa1f4c4ec89e904160fbc6364c938b7e32fa613c78317a91fce5f789b50cb626b400f801d0b721f5c64987f313720b6c61382fe99271f5c32d89ad0b722fbc4da801f003a0da44dc89b105b60bfc460885b115a1fac629c01f00361b7c6294c27984e231263dc991126d31464bb891a97df314432d89ad06c2007c00d8c7b1382326c36f8c93196a1f545f789b913b22714646890d1222216c42f88ad127a30544ea87051362082c1174c938cb626b41b08c9b0b7e27144e88c931945326e2e087f499332e4c2c74c979322245a63dcc510cb626b41b08c7b193227a43e987ef0b7e27146468c93921a216c64989b8992b2fbc4e28c85991a31f64888c2790be24f46134c7b8fda1f4c64d4c53992e08ba5f7c7c9134e006406b8bef06260a4418a4c5193921f5c32d89ad18670d84616c5b90fdd309e36f86f10dfa300e60189d88cb7309c32d4c03982a27525ffc87f12ba239a3cdc76707a6205a32dc9c9185a26e466989e10696007c00e801b05b60bfc45f88c110ca216c465888f12e604443f18c3319a6278436f89a7133e2ffc4e08c7b13d232541f0840108060c8403e8201180626c432d848f13b21e6c36d4c2d9372334c4f089c9185a30ce3ed8c7c985b334c4f089b51942270419f8cb113d233744f283cd103217c461689d91392269c4cf8c510802100c64f8c52985b0f34010801d18661f8c616897313aa216c642890d19a9337e1ab8c7499bb210c4e84cb199a632c2631c35718b530ce63189b106ae30ca66dc2ed076e0c42631c20b18c5334e6138cd299b30e941bc4cd78a8e189c2e94cd58aea2712669c9c90b6a334a651c9a70042007c00e80190aea17c430289e5103220541cb83cd07a20f3c39d89b500c20c0c3b48571118a27543de885f127a1a6a649c8ad003e006c36f8ca31925334e4e48cd18fae329a667c3c3103533360a8839499971d8403048b1879a2062431c86311613056010801f1829332623c86a8998f1d943da4cc58eca32b2661c6610d79330633086c2997f32344e24cbd995e22b265dc79b105932e624986d298671b7c3708c32996f0ad403e4c51934e267c62848e391c60ed265ac35b0fdd32ce4c388c0996331ec4f04caf930e24e2656c76700c132ae4bd8ca9926a2242653c7090fd532963b886c6912b25fc44a4ca38de22764387820b1361328642489d0993f192403e4c9d85da0e3a64dc9e9193321044e848979302225a64bc20b0de2276264ac9a7133e1f6c628c82f1062192c3248c50992708bc648c70b1361323e1e1838e991b008400e8c8b8a7e15c2457c85f115d32263e18c87917e26444b14c85934e006440c88170c2e1864641c76b00c1320637c8c5498ff218c48a4c7d93d231ee41e89d098f31e244174c778c2e205263ac2d5087131ce4c3898498e316d43f54c6f86be1fb2636c01f003a0b6c17f832118d72e0445f4c698e163102633c3ff16f9319642d8944987f1c3c61f4c638dca007c00d8c61981608ba62fc75f18bb0f0c40b4c5b85aa10ea62cc4dd0bdd232643188c898af0d946144c5586ca1fb2629c789105931463c8807c8cb71b7c10089a70042007c00e80190dc227545ff89c105aa274461b89b505fe231c43089131086196c4f285750ebe271440a88170f6a186427f8c4f879e0182626c8611225312e49e89611221312617f8c479226311649a88c69887261c4864c418fae1fb261fc35f0fe130f65dd88c498771f5c3f54c398ebe205a61bc35703e6091261ac991131d30ce61989d4985b19846164c33933e00640f983110f9a0bc417786ad08da005a618c2d5048930be5f88970985b008400f8699178b2f143f14c2b8c8216b2614c2d50495305633086989807080460a89e101ca082c6014c158dca30544ec4c2781de26e2612c37711b3219446c4c23803e007417f4c2189263032605cc0b115d307e23c84c0983b1bac3f54c1b8b761faa28cc4830b1e146435e4c1992ee265260bc35b0fd9305636f87dd0dce27543398c1389261b6247fc87d12de23fa608c6690f85303e2a386370906163a606c5510b5e16a2605c85f12f21f8a604c86512e21f8a603c7890f6530163f18bc31181300e5fc89d898030f3421d4bff834e27425fec6f10fd5)) (q (ReplayFast.packedGroup 6 0x22c044898506560d5c3f18a3f14861b7c37082db048e298c1008d37064229cc695c3e107ea10dc1de8a46930b02340458089049a1b7c3f1843b079a34b451f486d8ee21afa360c08d0116077c3738a3f079a1f8c195843a82bf074c53386630d0e014c028876d02be28ec697808f011a02243f1832b0486093410086f50f62298c3b786be82bf1b9c3f1833d1485031e5338663127225944c286c11476077c51f8d5914d61b9c4368d5d018e0e5c186815f14960f341db8a4314de291c3fc873d1a9e1a54408853d1b09057e3608a3b1ab229ac6ae815f08220dca0afc1df1a6228fa063c86d018e16f451b40c79ab229ac67f86c114761b9c6ae832b0fc625ec430889112e22194465886d0aca077c51f81d712ca074c533866313de269c6af831705b2352452185490a9603bc19280031a56089c426810f109e057c0634d5f9ab229ac67f86c114761b9c6ae832b0fc625ec430889112e2219446580b11b0234ae195810d0216089c52d81a71496290c19383e11a5535764368d5914d633fc2c486c114761b9c0ef8a3f03a6357c51b83530fc625c44bd886510c2232c4488d5d06220c6416c80b1148603bc19282270219360e39e88109b0303bc5214d7785b2290c6b9c0ef1ad30f8c1914d5d8d8228ec6ac8a6b1aba35ea6afc08b011201ac4f980d7062a04a417881029abb077c6b98a3e90db35645358cff0d8228ec37381df147e075c0ee8965127224345338a4f1ade21b452d4d578e762052436c66314d6293c29f8d490b12074c2e1886d0ade02c418a8d5386b235d2436c6630a7e35244f789a700fe18143038a6f009a21b4427884d1aa6357c18884630786355c0014d53824a354c18b4cff8d8228ec6ac8a6b03be28fc5298d6919fe34c61ac8d6a99ff35645358d7b03a624e43608a3b03be07740eb8d5914a635a46c38a4f146e29ac3738a3f121a299c0378053009e26ac67f80b1061a037400980910146027c2708a5b1ade27bc4d3807f1a62118c001884d109e21b402686070ade150452b85ef0c8234ea698c6630d2a357439d85f1103533fe53389391ab229ac3608a3b0dce074c0ef81dd03ae294c6b48d87149e28dc51f890d14b634c467f845f1aba17c46bb88189a63077c51f81d30f9e35dc18b4cff9ab21b0451d81d303be294c6b48d87147e33fc6c0881899ff1b0451d81df147e356453586e71ad234c453381d30cc601bc03589f300a6013c30e8d830bba13842298d77062e1f2467f85ac9b0f294c51d8a6b0dce28fc533866300de014c2a88a5b1a620dcc4218a6f079a20642bc860f0af6138c6c14d858be2117c2c24d83947625c443289431afe0c5c6c0c3cd06e535fe4f989ab0f9a0bbc17880171486117423f849914c635f610586c29ad335645358d691af729bc6bcc84314b535a66b485b7146d35a63608a3b1ab229ac0ef8a3f03a635a452d8d77063215ec40c4d77879a35d64248a4a9ad304140ef8a3f03a635a46b9c3cd1ad735ac5254d7185de0bc400b4d6f8cc61cfc23286949ad7212452d4d69809e26ac188831905e203726aec6630d2a15d42b6873f1ad535663608a3b03be28fc4b2890d03a635646ae8d691adb16d45294d6b8a8635526b4ca671abe359e2dd8a4e9acb1bc43f64d63821e358646589911119357e331853f1a9215c405883149abb1fa452185bb0b6a293c529853f14ce198c343808d0ae2352405883171a9e291c6adc3c319e135663608a3b03be28fc0eb81dd12ca24340e98a670cc627bc4d3807f009e26ac2da8a530b7617045278a5b146e1194231853f1aaa15bc302860714de0134436884f109a000c04880dd1a920c5c1e18d579486291c17388070f8535564f789a700fe02d405e8b869aa70f0c52388070f860b8c5214d518de234da6a7c80705c61f0a6a6c1a71495352616c82ed0f86201c52346c183a6023404486c114c6352453586f9049a0d945258d3714e6352e4208a5a9a931b0453186f51a8f34dc6a2ca731a8720f452d4d19811e023468c41a5834a02ec085485193022142437c86f00d1031e44280c69a8303bc19244ef85b60c8a265c7230e3e13bc2654d3d86be0932360c90d011e023469e86c10e761c343da4d3f81760bf269ec1d3011a022436f86e10d220934535835f0b7616d42e08a3f149e294c51b8c8b817e322a360c93903a6299c331869508be1b0269dc83d14e51b06359808f011a0224037806d13e61c343d98247097609343b7820108fe0cac360894310ca25c43f18a6b0b6a088400a849c9a731dbc4174d37811e02346034d358f121ec2699c86d009934c619587e29a5f023c04686df0f6934b61998a429a57023404584369a530ffc21b4d278b6a17045298a371a4b14fc691c0bf0add348623f845f09752e364278b8c9a3f1f8c68ec33f1485346e21d8a4a9a27344c4bd4d198e761ed268bc6df1a2b02346784d13989a15ba688c0bf05f9343e625856c9a1b094c12c85d30b9e04e409e84c9098a2e1a685cc3d0d2d0f6e22684f708f90f661ed805b07b134262a985e898ef341c627876518ed341e40c88171a0b18646624d038cc2198c5a9878116b1340617f830106560e5c21d4cff814e03f2627c3d1189d33f628084fd0d5133ee3c6821b0da933e65ec84de992320b4418840317b5126e24d8c9099ef1f7400a84990da61b643c6821c99eb) (q (ReplayFast.packedGroup 6 0x3666195853f06c20d7c1ad8a43146e28ec52580ef0b22245c48e891f10ca217c430890b1292234c6cc87eb0faa1f4c5318a7304160fbc1934d998dbe023c04487030dee297c5318661041615b46cbc6c31b2b117c6c9c47f0971363629f80bf1b192e7e0728a4f14a614fc31285f1011e022c0448d95147e2e7c53585911b26245c05880bf10ca28dc4858971026215b4195845f1b2d2e7e52785f10c4a365451f80e514a614fc6cc8a37017e2e7a6ccca3f01ca293c529853f0116022403589f31486040c16d8011013a0294053813106560da41b38a3b149636644698861123e16426ccc06d00a20c94191820b07c20fbc1f18a6314e6291c3ea882f072a1e4c1384d958116022403589f31b2a3664535810106c204c26ccc0e514a614fc047808b011201ac4f98591122e219448589710ada117c08081310656365e3f186df098136560728a530162364e29f8b9e9b23014c02785db0c39363e64b89709b1b33c4643890a9b1303bc2c84d81809e26ac05180e09a93242c0778865122e1642680cd0105f934663f7841f00da01ac1e18408931f023c04687830ea21ec218eca670cc6031c3848d190d2e24dc432896312860c743e9869b0d0e023c046808900a626ac69b87b314c61dbc35e847f0b76170425d8a4f146e11f4227853f017e114451f8d490fa10c7652d8a7314ce1c240638663011e023468c8697126e219448b8963131e1ecc3b785bb149e14fc18e4d478a7e15b2690c1c70fa11a6e384869b1a4216ec527853f018e299c331808f011a022468c8697126e24f4432885f128624442b8845f097611fc69b87b314c61dbc35e4d218b8228dc06386df0d361f4c69086251a6e1fb44188a6306560f843718a3b06be290c51f80ef05b60bfc63583229a431b7c34d87d30b76293c29f85c1146e031c69b87ed14c60cac3718a3b06be290c51f80ef05b60bfc2c88d01992e22fa34dca5b14e618bc2dd8a4f0a7e031c5338663011e022468c8d0112162444432885f122e24f42c78d210d3534062dd8a4f14e6296c2c4806f00d6195429f808f011a02240368053009e33c42b885f10c0a17cc22f8a6f14ae12ec3d988190f3e123442084e11496179c2f583bd0ac2054a643c865190d0c763ff862f0f86208c2c8831d1485321e48b89859b0216420afc15f146e170452d815f146e26142db8a52930b29ac53380c702be28dc2de8a4f0162261453781250cc60234045853f107a21245398a4b087610e41ff83cd148e28fc52182dd1a9e321c6804d17932222fa4c2c5c10fd335e4535415f818e1a1c0af89851a8e345c53587e914b533c629f856e8fd329bc046808b108e292c21d87e919e1345e537868714ce198c046808b108a345c5258697087624e41958cb09adb25cc3f14d478d0e04140af8d471ada29ac533866300da014402789ab103215ec52780e301ba004400980a305e2027c1388393148e201c6c487d10fb61f645218a5314c60b8c19f853f1b171b845bac7c316ea1f8a6c4c6851b0f1bcc69b4d6d809e26ac3e988190af6038c06e80110026028c17887d11aa21a126adc8411495351e0af8d5b1032014c0278d469ab704140af806f00d6014c02789ab103215ec06e80130146027c27085ef0caa35146c54d478af61872698c4e10bdd26160af873b14ce1cf440b8a6e82bf04140588a670cc6023c046804f1356057c5358d470e761cf45378d5b061e0c341e68985149634c44b8897310ca216c4a1890d107e29cc40a87b10be215ec3b78789149e0374531856f0146027435e853f0a8211fc5298a5718571f6c6154d5b9a8e057c53583970162031c51f834b0606230442d89730fc61b7c68c4d4782be29ac1cb80b1018e299c3318d5b147e0d2c18188c510be24f434b86df0dc2351c5314d5b94ce198c187830d130a1a5c49c885b12e635ec698c3cd14960d443f14985811a022436f86e7049a28ea0afc15f1ad91b0627085ec82bf0414384815e844b261451d415f8b121a1c047808900de27cc029804f135616ec07180dd061a004c3f6847d0faa127425d40c783a6031c42d888f119a23ac0af8a6b1a62292c6ad86c11476077c51f822505da0c5405885b514a617046c38a36844b074c3608a3b03be28fc11285c1146d08965258a3b148e089405885b514a6361e1a68d811b2108960e9808b01120c5418c82d9072e290c19a83e306460c840728225025210746c78a369ab734c4525815f14d6031c42d88cd0656362451f8361148628dc6ad8a4707c60b8c6c383229ab7057c53580c710b623346988a4b1b1228fc1b08a3714861fa4195888f03a60bb46c68a5301de36440588d5b062d36460858d8f834e296a6adc687011a356a6c6c15f1b1716d45354d898fd20cac0e9808d0112077c51d8369048e290c51b820105b60c946c3c0ef1ad934c60af8a6b1a620d941ad8a3b03be28fa698c15f14d6074c3608a3b03be28fc66d8d310dbe3612698c1d302be29ac3608a3b03be28fc66d8d311b0b0234045806d00d61fb421c87d3081d34c60e9815f14d61b0451d81df147e1a1c046808b00a6014421d83cd0eda1bc46984d5f81de28da6aec0ef1ab30b8c1914d319476031c42d894514ce198c047808d14c61ec43b78d2f8d7e26161058a428d830234044870b0499057e063885b119a25144b98d6b03a6057c3608a3b011a) (ReplayFast.packedGroup 6 0x174c3e1813305b60b8c51f8c67148d35fe3c4878314c619a453343099afe1f4c1848da78b76329a365c6cb061201bc035860f0c9d1b2e3658d7f94e635fc6d2ca6f1b4720e452d4d7d8cc235f26cbc08b01120cac199833f147e28dc2d98d9581ae04c26c8c08f011a1fac36f86f10f621bf4531873b10b6297a6bfc30900de01ac30786529a730b6c17d4d2f87c220ba432c0b110c933fe465894306421afc1f08d3897e7034418b437386da035c1b946cb8612296c3ed86cb1496212453585b1194d219622f858290bf2eb43e8485b83be2faa365c06f00a619040278621131e138c53383090fb615442c4808f011a022c5f98d770f6220bc36f873b10261d7c1f083ff0876297c5218a470656198c171885f14c6354c37a8a6b14761f8c4b8897310ca216c465894312720c8c34b869501ca33fc0ef845f0b5228fc3658d7f0fa131ee63d88ca90bf0b8c52f866306561c3452f86df011e022451d820b0b5e0c8446588d110ca217c49b89491b2e1a525f9c641009e014c310898f14ce023c046808b0ede20ac3c48439086e298c195839710260ef41e686690f6a291c51f86df05ba2fcc535870d14761f8c4b88865128634ba49eca5f0dbe298c04780891476077c2d782fb117e2314432885f128624f435e8d950d312fce36f832b0e161bf451d8a5f1486077c10582fb17e61afa184c053009e0c246c886410c3936461848d9114b536663a8808f011a1ed26c8ca73107a29ac6c6c7d70e1231c26bbc08f011a1eca6a9c08f011a1bc43d948ff91fe01a2689c08f0112124c37b85b5097d319605f82fe979f082c35f4b9f99a229aa4bac70b1475251e10587c30d7e31944b248cf932a22864bb88ce90c31bf452f485d932a213e4bb89468e271d443cf46a3817e344c3f1450f811a022c19583391802292a184c06f00d61954029804f0c4636445278a530a7e18942f8806f00d6296c32788610bba177c18487c50f921f4c4148a6b0b86290c287871312e2219448b859101ca1a8a389c08d01161c4c21c8a4b06723632389c32b06b2363452546a3811602244b9885b121a33c40588d530251143e0828a6b148614fc31285f1011602244f989ab147e0ccc6bb897112e62284432885b122e24342c88cf101ca02c409480af002e06e4287430980d601bc32785dd149e294c52d88611b2218942f889f313561a8c3e6871314d6170c427885d05e2005c08188a106121f8c4248b9f14950c26521808d0116022419583390252292c184843a90bb290c51f810514d61f3431285f1011602244f989ab066635dc4508b95002e217405380a10251228629f897112e6219442d8917121a2f3c2c7485d948e29ac51f83330a7e18942f88d7712e2143c4c7886514ce258c3388d4e909f21842e18105149e29ac0358a5314b618942f8808b011227cc02789ab002206e417780e1147e290c0818333025235dc287ca43147e14fc4f789a7011e022403f897112e625d4432885b10ba245c48689310b22163c2b68cf1012603cc23f843f08be030400184bb109a213c45089051b3210440d4865d09e2143c2994d998e1a0db26bbc8491b32292a389c5f10e26349e38487ec8e2717043894bd38ebe1aaa5e1c051135607140fb47138656293c529853f146e1c4c51f82ed06b6290c5238a4b1b121b246bb47138a7e290c6a48d268d93247c49a88d28d4736443e8865f00d601bc32785df149e294c430853f0c4a023404589f313561a8c3648a630e2619dc33c8675002e299c5e98a6b0b86366c21c843b07fe0f345218a47147e353c6968965178636626cdc125023a02ba5e9ca53149e14fc03589f3009e26ac5e9836706b6040407180ae97a70234045843908761fb41f083ff079a1c145218a47147e28ec105832f05ba353c1908965130e2332389cd9b0e261c245354713949e294c6cd86df10c214fc3f085c3131e297c531865f01160224533815f018e2eb45e9812906560d8c1ac8d991476290c51f897112e6082c16d886510b6250c4b189390d7e1f0c389869697a701ac4f98102975b004400986848d931f4432f8a4f14a614fc5d6867317a6299c52f815f015e039469b86c9105e0ffc5218a470b22353c6cfc919130e2592351c7d100d627cc6b58a6b0d462eb43398bd314be057c05787090fda047408046a380de27cc6cf8677093a1a8a6d0c20b14751a8e047808d01121c0c25d86a30f69367e3848d9b811e02246cd8d9d88ae114425d4d9b811e022403789f300a626ac24e847d09751a6e36f86e30fda28ec4c7836906be1a6c51b80bf147d2f4e4f989ab0cfa2f4a6c6c83f108a29cc537808f011a1f8c643c6df0f661ed43c4875f14c61b8452f4b9f8dbe023c046808b079a10dc41587b290c3293c529886114d62e7c29f86250be201bc0358053009e296c32a86231092292c6c68a371a3a366464389709b33023c046808b0fc61b7c3d987b51056204c21b4d8d8a7e023c0458089025e04ac19580b119e2242c486886510b6245c4b9858f0fc611fc36f84be90c321843f7806f00d61f4c32a4c7f876e103a430cb9f14a6293c31285f1011602241958d99147e363451b812b06d20d9c0588a431476292c16d88610fd61f543e98a6314e6082c1f7832111aa31fc6784861949e294c3818a5f03be0bfc4638861122633c264ccc9919e136366cc8d8d147d)))) (q (q (ReplayFast.packedGroup 6 0x31ba6edc9650f8532de105891b0d79244e05f89130add2fa601c8cb69227244c5f4893512d537663c88405105d375e3248bc69bab0b2c3c887b29ba719fc6e8c039056a08726e3c0250052160a6d5c6fd0d6136a616e82db15912f4603e8bd11b4b192c4184d7583be35d442d4d9f945601f26c8c7d30fb62c9a6bfc013002a346222cc5e90bd611642704d778cc2198c5a84d4f9a9e367c6c4487992fe21e26bacc3d05f52fd622684e0934f16ec59a4939804a05cc662490d8f86367c2c7450f804a00a42c2407f8e2629ac1848a5b00fe269c531407f8a1e01fc307871314b629ac18485f1121a29ac424883d149629cc52f866114d61b846d987e312e6261c49c88c1131e031c34b873b102e0e5c1e683bd147e291c5dcc2dd05f526162b68c4b0d31243652f86e1149e14fc046808b011201ac02789ab00a620f453988491496261451b890d177235dc23e83db0026157c2f7815307fe0ef421b4bb9977203942c9490d9232245c4c38991121a25c42b78dd10fc52ee6330808b011204ac09780b106b20d8c5218a3f17ea28ea48dcbb906411c4e03f8d750c1e293c48d8a630a1e372452f87130fa6263c6bd869b06391c4e6ba891b0e121c4a6bdc7d3194d35d6287891b14c60c245378d7514b620e44238a7314961f4c5ea8d7f0ede290c2dd87eb1af62ee46c84da1931220426ccc7d30fd5364e3848c089af71f4c41887ef196a290c1f08a3f05b6357a6bbc08f0112364a6bac04f00a6188a48dc91b1aea1bc46cc4d758de21f5402780531836188a6adc7810da534de2dd8dd2921f25dc487491b8de2246c3ea87ea92371c2448d8d36927725dc49d4d37811e02343d987891b4a29ca5cfc83914dd246e53387091a6e29cc3ff807f14b6143c317860f149e14fc2e08a371236356a287ca530a1e29ac2da8a530a1e2e7a5fac1df17e92dee2d78b7a971301b402889ab13e62e226b8c6690ee22f3a60cc0d10625143e529850f1a89235647888d48a1f01fc2ac83091af6321c49e8a5b1b86298c6bf8d751b861dbc3ed8a430a1e1f8c4bc897112c226444a488cb0d7a306423f80e50b59307e3708a5f0b5e307a5c4c1cf171209c269dc9ab13e635c43e84d2d86c610c260cc8310a1e0f841ff8daa80ff013c029807f0c392dee3ee8b7a80ff30645358a5b061201fc4d3cd3b127b1e2468d407f80fe24f44d38c089a2f2e4448e4c09811e02244f9806f097e1304235849c934f24f46bb876f183229ac5318dc714be1984370807f0612154468b89a71b9e11fc35e89439812250a68bc93d0e26375249ecc1914d6298c6e38a5f0cc21b846ea8a5b14ae17c449e8d1714a61f6c69d4d17907a29cc4c78a4314ce143c4028d171ae924f660c8a6b14c6371c52f86610dc2375452d8a57061217c441e8a73131e20b4533876f0f42201440b83971092292c1e68a3f148634b416d8d1714a61c3449e4d1985ee1f4268bc5470c4e30246d44cff811e02343b787710f621d445334c199baa371c52f807f0612306453987d310621fbc3f5882d06561b7c3c48d7f0e161e845318a3b102e0e5c68c8a3f03be290c16d820b05f6345c67f4c1994b630646ad4713811e0234036806f1aee1c4c3da4d918dbe1c2c6d04c1980fe375452d8bfd1bae295c3158801103e34ac4118c191b2134ae6958a4297fb1f545fe4d919276375403f808f011a364438487b49b23300451f808d011601b403788130ea210ec3cf83651aee28ec3f28d909baf023c046876f0f62354c3a88a630ee2299a695c08d011634aa6eac04f00a618826e3c04f00a6371c3104c1f8dbe307a6e9c703183d3746058832b0261307e0478089183d36866d086be9b9f1f6c2d14dcd89be1cda6e5c6ff199137263af808f011a1bf43da4dc78ebe023c0468db8988b244c62282fc9b8b117c2b64dc38fb620b2658ccb11219370607783371b120fbc6dfc6c906453006046808b06b630026dec011002a158a6ddcb81121536e637f87b49b6f0e5c40b4db58cc61a5a6aec32317820c82287cd2d0a1e28fa43ec87d00d1261668e808d01161a8c3f18a3f12e20f344c8843711960f841ff8a431aba291a48dc08f011a022c3da8d7710261dbc21b83e1104626544bb891b130936ce6968a3f0a1e290a03fca57009e014c30e86210b7a01fa68dc7d9105901fe52d807f1a3616ec5354d1b946e15dc52d83091a8629cc4248a4b1a3a321c3f1897912e225844c889491196245c68d87db1486294c6cbc5470c4e362268dc82d1062290c3b787891afe0f841ff8a63148e1af4171847f064616b40778a52990f023c0468c8680ff01fc5398d970b7e346a6cbc07f00d627cc0808a730b62346e41e8a6a80ff17c46d98a470b5e01fa4f7cc091195269e6cb8a42823b1c2c3f6407f94a6189c2a3880901ca27bc046808b00fe01ac4f989a71486040417185bf023a16445358919123e261c49a88db124a234c4c78a671a1a36d41bb8323072e0ce468d4db5811a022c1f083e30872292a6d9c30900d627cc6d988310fb616f40804db380d627cc1ff8a4b1b6a04042df8db29b6b0ffc52585b11b6721245354933926a24ca5bdc55116f536c600981511a6136be3ed85a69b2b022c04483610b7e36526d6c5471b11357e19583671abe0c8a6d5cd59148d1b2e53387830f610c263658a6f06121fa26d4c92312c6) (q (ReplayFast.packedGroup 6 0x6fe4b081be8f8725b43e1489f92d61f0a441c9670f8522064b187c290ff25a43e1428191720a020dfc8a7037d21de45481be8313227c0c4409b9106026a034c88100d121ce43f8068809b21dc026487190e2013242cc8730099000e42c800290af215c001485590aa000a67bc8071a19328e0078cf6978300bc5e04b8f80622e3a056c08b194502ae05580ac8d470d2c3514db18ac236c2648c03b1921364e2dd8d92834b0d0c0d24ca58cd23292715c3691c5538961b48e2498f31f6463c4c558e0a3152647c2ed191d216e371885a99f719fc67d40f5805e03d2161c08505852f8e33d8be28583021416041a9810606a20d5c0830355031600e80c4842700c4109448580661212243c033090d119e010846697cb19fc5f2403f803600fa299c0870a65010600d8040818700740614bdf8ff22f7a711c2851c45392e1ad8cda9c030d5c7004cf5805233d2610c7dd1841127601d849c81b7009406d40df804a037a06ec02501b9038601280e085af023416b4045806a01120dbc08b036d06ce04581b297b700ec5ed40fd806e03f2080c037020103fe01b80fe843f00e410f421d80720872081c0370205038e01280e283ff009c0ff41b5811606d2110c039044111f6014847c83fb009c0fe41f9804e07e20fdc02703f507de01381f69bff022c6ff4bf589ee2fd21edc02907b539260f281ef04e139160bb86230eb3017c1ef417d949e271c0be83ff16360b5471d8b191c8a0d943ac4c11808604ba4b2c98712ca3042723c751102d39161de8ca3087538f60d8843a91ef14b428f87b2909b1eb429087b48e4f0cc45d5417d85aa1c9c0be87d90faa2c6c3acc6bb162d05f6393817d0dbe315458b8c7910991c9e39387c90eb22c5c7228363149e2c3c71e88f69c8b10cc1de8e439632210c5874759949e271c1b287590fa6390658c8e3f963638ee41c8b0e8e4f2c4c0be86df1c76315458b8727163620dc58c83bd18711c9e0be86df18aa2c5c5078a4f138e20bc58787271c7b210c1de8b189c7705f458886e1162e37ce1b2811c92a725844a94237846e12ea5cac04302611c9e219836311ee1f342198363086e37fc47b839105e60acc5ca87271c352e5635486ab172a11dc0f8806089371f7424d4c818faa320265cc7dd19712e5635486ab08da079c5ca8df3002d230e4bb88c2929f261c4a74e3982ca10d271bc7d9105d38d63e9882e9c6711dc3584e3183160e3a717c197071d38a62a38b0a9947205c65188189c4f1d4c3aa806090f321e40344e1b851209c270bc7d91061383e3128832854b0a9415183209c0f02ec1d982fc9c0b382c3584875809a24ac43a4df78a8e163a6fac7bd0d2932ae2fa8b0c97ff179c27d87b497a31eb428087b292931c2c1b289178fa61fb2465c1910871224616d80ef06620c9436485948eb30ef440b8819086610d4147850702e201820bec22308222b343ac832b06ca2c5c1b18a7f06ae2ad40be884d96361aee41e8b0e82fb0b6c1ba8a4d138a283440f86bb17a203bc3f1897912e225ec4b08991126a2524465891711220c9419182a1109a1f645898e111bee120c2408cab02fa2ffa655c10f021601040598bb390d22146428800291ef383c21b484d81de283c52689c5141a293c41788310c4a36242ca85490a96151c5868bb30f3a2c4c708848300062e3c426817d12fe043c43380408d771dbc41788330fb61f643128b0b162603bc3f189711322232c48b83250d761652460c96f11ed1d6616a8acd1182380455a8e2714fe0cc46fa80ef0e0e293c4e3843308720e5c1dd83b90342018423b8e1b19562c5c6fe87c50f921aa43568dff03661d640f3839500ee09c2655c7e31956385a460cacd1bea389c53f80ef1c0e2c5c19f87e312e625c44bd8987132224d446088cb11220b547024907920e23d64c088f49c0b2b342198439072e0edc0d08ab51c2e0b6c17d8e050649381e7138e290f92283c52789c70faa1c3c16a843308720edc1dd83b91bfe06cc1ca80771c46381c1224e2785aa389a716c3bd102d389e7158b1700862b342198397076e2ad416d83331c4e1f8a715c70f193538a616a8acd1bea38a453f80ef086610e41cb83b703422ad416d8331023a2c5c3f1897312e225ec4c38991126a2304465889105f60c9470b8e0583a63812714c2d508660ef458c8b0f1c4a210c58b4e2792e6261c46082fb03a6327a712c70f1c29388e0e181fc9c43010c0944e1f839607241c64e1d8f9a19d433c82710719386e16d824d0496074c10082fb18d60c9270cc0ef14fd385e01e804314fe03bc19f810e9c2b17043f84e13850a0e32708c20f0cda1afa5ffc06917fe0fe2707cdff071d3836136838c8b4b1f1c2d24e0b83a60bea704c7d70fe138060f98cda9beb380458b8bd11bea2c6a703c1c904412f4658587db141e293c41788310c921e445e84e058402090a701c5590fa138066348b0a9bff062c0b281b29bef37dc35e4dfd8e0a1fb26fdc4d908b937e62a38b0c9bef1ef42c94df5906e2c6416a83bd086537ce0a3838e9be311dc3544def872a0e340b48b9699971634192485f8ec6332a056c0ad10bd23ee4bf88fa9bdb0b8c1fa83789bd7154c30788191a1237a62f3829502d22f640304de7856609c26f2c6190c2e01826f1c315062205cc06e4de180521ab26efc33505c60f8c1904ddd8e16) (ReplayFast.packedGroup 6 0xc027a1c545017215ba230c87908c22dda7a0c66315813cfe40c88170ed62e8279ec6f319711186699846110a13cee3178f0a9e731dc459f4f378dfe1eb279ac5430a8a2142799c45f0d593cc60e4826e9e5f030405c8d3310e22e3443582051e2f00fc1174ce59e2e1d746724f198b823c62796c53f16553cae6228cf09e53220449b86969e4f2eec34b4f2596120f8c56f4f238b6e124c2d442338102021411942a394d6278c675429d853a0a8c1164f21888a247a230c54308c215b278fc5b517f93c763318b249e370d9c53c4f198e061faa78bc61519cd3c563eb8c70985b0d9c3eb8c2c82ff05fc1914c9b86ce326a789c5c117f93c463af89d69e1f1bf43f64f0d8a8619bc44142638d06098c3994f0b8a7e1642784c53f11053c1e16e83a31e0b030417e4f03832210da780c00f001600e2771c6ad0d5207047714eff8ce61ba43554de9903220546f485e89dfb14945fa4deb8c1e206440a82950aa6143c6f58efd02e601845ec85ed013e398a77ec5530c1e3bee2dd8580920b24142994ead8bf23ab277cc6070c06214a77bc34911f70b7447d456985fe1ef42b486989deb31ac5014ef3988e15d2624c0bf1892348a778c5430a8a2e324acc54f10a91d363a6804d12b130ee2d88c3a9ddf2984510886e90cb077c6578cb30d32219417f4eed8cde3bae2a6891e9dd308241028b789dcf14c43da4ee58d5a1aa4771c29303ed3b863af87aa91f70e840ed82fa91e723ec4794edf91ba249c67b83769dbb05dc30e4edb817e17cc2b74ed98dfa1aaa76bc3670fe93b561fa83229da71d7c3544ed186422b52767ca911b122b7a766c6df0d2d3b2e09e8b869d931d4440a4ebf8b7e3afa763c3f515b93ae675c86190c2e1d746278816913323c42e988990b9d295e52b800f001600344944ec588ce000c47c4ec385c62aba760c2dd123d3afe1b387ee9133163c2c88ebd02fe247c09f82df10aa226275ec6610cce3aca75dc80310122ce275cc81510320f443ae4eb797b21174282850310293ac633386650cc200cc67880b91d613ad60d4885911493ace01985111d63121c00189009d5f180c756c4650ad93aae330891e9d532ae43138ab6868b3aa41a7834515253aa654c834915653a9e753833d06922aba753ca9306662a52501c39914053a96401880115cd3a8e7518ea5165a18e458f4ea58c5618bc58e4ea3968a2cac3138b389d430b8c1904e9f84be1cd274ecb410bea2cd274dc6490c96003a74cc51f0a5212fa74bce7108ae16a274ac26d1bdd3a4e06c83cb06253a4607785949d1f3a3c54a835314f13a3e19f833d14e93a3656c873d15a93a2e0cb81549d132d142fa8b389d0f2d3c3738aac9d0b06440d9447b90be018423d86ae9d070acc15b81d09d03086c36e4e7f9c4e1cc273ec07b0a4a1ce44f9826e9cf71bcc3694e798ffa1fe45774e778a52149422e4e7580b20154310850e9ce701c403a864e9ce300ec01b85a89cdf066c08044e78a4a139a736c529093939ae3fd87f9166521b6334886c9cd32cfc2fa8b329ccf0fa41fa8aca9ccb2d7439e8b4e9cc7065c0a94e6182be297a72fcd770e7a1a526f0c0271bc135f65a78aad16ae35f456f4e5d80ee1952328c027004a0c52326c65100f2193272dc07500e2195272cc7fd0fee2bd272bc5550d021f4272ac7b90f761644729c6c9064939460cd81029c9f19f43694e4d86260c6417781f891a306fc4684e239c462a5419b8a749c470d3419a8a789bb7001400382f69aeb2a0c0778ad09a1b160c0ba857e941f0bc42ab87d086130c243068a0e99471fec3fe8ae697cb0a0c3994a33925217d44b74a2f80ba054a515c027004a0c62513c03b00721b72511c6610416287e48f86c31437162c1924a178d5e27c60e189f09427077c5fb4a0f8bba18444f9806094170c54189829103f1281e37b87f094070b741a089ff83be0bea4fdc5bb13ef1c0c3f849f38e620a2439c49f1850a07da4f3c1dd17d51a6e3e9869a939f1b8c6ba49a38cfa328a00bc9cb002d261e4e389869303270c4c0497f937625fa4bbc9e712ed25be4e9896e92db278c4b6496b93d625aa4b4c9df12d1259e4db896692c726bc4b1496193b625824aec9d712b924d64d98934925726fc4954929939e24a24cfc7d517c901f64d5807c924b26ac49249239352248a01ac023006900ae4d0802a91d300644744991804e388a022c023008900fe040803e80830204020403f805a00fa020c02d008101f64d1807c801f003c03e400d801a01f2005c00b00f9005e5098016930f283c00b49819416005a4bfca03002d25de517801692df286c00b496d9456005a4b5ca33002d25a6513801692cf27fc00b496393ee005a4b0ca23002d257650f8016926b27ec00b492b940e005a494ca17002d24964f98016924727c400b407380e6005a038c071002d00ee01d8016807300e400b4035806a005a015c02b002d23a64cf801680eb01d400b4037806e005a026c8e90099000e4748002913b23a444e4069925601a2439c95d10e521664ae885890af257442b485592de2152443c96f110d21ae4b7886a916b260445a48b392fe22ca441c9771105247e4c38dda91e3261c49248db930e236a440c991110123864c88922850323c4140487791e221da04dc8f1013522e647888e0912723c444948a9926a24a2453c935123d))) (q (ReplayFast.packedGroup 6 0x3bc19188d3114e36247858547130e37ac4944fdf8f92349a7eec5b5002d3f6e0c881b49fb30d847e983d5079a0f0c309871300c2001401180250ca2270c4e987c90fde16e442089eb1fb2394432381b502513f665ea8831057210240cc818f02513f4e51588190e262e826dac1e11b693f3e105866b064a03c442a4fcd81ae0c4a68bc5931a2e1b0a7c4c70909812fb622a851d09391f96240848316f110561e983d500c10afe40b881507a60f545f642bd8faa1f5c59587e50f8a0cac53989eb057a117c7c4841515220da415f8b4f08ee1d7c636c817102a1aac0bb8c6c882b3e2415e87d516ae2b7c3eb8b2b0f920cac7e78b0901de117c16d8fcd1fa62c6c29f80bf1f8615c448589151702224c191841502153f4e5a7866114e627ac7e98b390a8e3f6457a8d071fab0f141e38fd49fb30f8c75d83231faf23543e14fd59bca018428288149fa737ac3078819102a0f141e3850500c13f3622f8fcd01de0b6c53989eb0a7e02fc7e18571072e0e64485881710322bd45c08c8302d60c8c1f0838e9f9f1f5c5958adf01de3e2415e845f05b61f545ab832b14e627ac1b28aad04160c944668c43057e2d3c674847916722d1458d8edb8a823b6a7e6c47916353e267c48b4f057a117c56f82db0faa2d5c3eb8b2b065611e458d853f075e2c241b3836515222ab407780bf04160c946dd8570875f0ebc5b14fc78e9e1eaa7e1c53f017e31142b84f8996c60cac3ea87d716560af422f82bf06ca3cbe1d78b089afb112c24e48c58c5a3a421d7c84716890afe5ab86610d0e2b7c16d8a7114622ab410581df0dc63d7c49b894117e22e044318d7d0d7e0c941178483054a03cc0778f88857b2b7c16d82f90faa2d5c3f287c90f8a0cac15f8b631f9a0da41b38aad1612082c7e383af05f6231445f88af17222e0419083e107c62bd47978b4f0cc2273c371873b045a1afc15e876f0f593cbe3568ee503d627c41c6839502d20f7a15fcadf05b61f545ab87d716561f943f387c506563f0c556820b057e2bd4797873b0ebe2d3c4e7885b073224dc5848b8106ce0c940778a909f93251435f4f2f955a3f1c5ab8adf04160b6c40b86a9072e2d3c17d86e3118a22bc5c88fc8857f1f143f28fc3155a3f1c3ea8b5715be082c16d82f90fae2cac1958a7314e228c44f589e91f9e205c40a8e2d0d520e5c1e283c70be22c241b58b4f05f6379403081050dc623144638b1b09d222bc6268d47045a33c423182bf1e5d3f3e7e18aad15be0b6c3ea8b57065629cc4f5873b1f9e0e5c1e389cf19062d3a7e7cfc30f8a1f9c3f287d50f920cac7e788189f872b7c3eb8b2b0fca1f9c3e487c706560d941b48fc316113f3e39d8adf05f22d5c53989eb155a082c7e38fcf169e1b8c42d893712822fc44318fc99afa3f241174fcf8d5a320c4f88fcb82d60e4a7e3c1d303be3f3a7e1c2db05f229cc4f58a9101de3f0c7e98af51faa223c466832307c23f1c58d8fcb0216105417e4fd595223f0c17c8a7313d6310c65982fd072e205c40c85f11faa349458d4fd58b0637947b4828907253f4e16d83e307323f461918baf975e23327e7c6ad169d3f363e387e715223f0c3eb8b2b15be03bc16d82f90faa2d5c3f2832b16c63f3445f8fcb17022c6c19283230b06343410583e11ed22ab41b28fcf16120f8c57a4fcf8f920e3c1ca828707bd3f3656f82db0fca1f1419582ff05fa074c1d786ad16122d3c1b281df15593f2e29f88bf118e325c6548593021a3f2623f803d09793f1e2c1857f1ed237947e2c38f050e0e527e1c0b1017e160c58d4e1b993a0e4c1588e1a9f8307cc3554fbf8f7e0bea7dec72910122ba27c9cf930d293eee3fe872915d13ee652d800d001625ba5c2c1d91709356e33d8d5a9f6f199c16f891e9f5f00cc4298fae9f6b0e942fd8c4785fa311c2b74fb386b2336a7d8c19301f93ebe28a818716ed0a8619182a106493eb605982e105f93eae006800f006d3ea63c086d49f4f074c5fb4fa585a607da7d1c75f10293e8616984369f3f15042e94f4f85a61ec23f9c01d00361fcc6118f4f13593e7644989209f37313444f4d11868634427ccc53f15353e5e335891e9f2b0e5c5dc4c1d8faa30727c9cbbb10fd3e460168031143a3e3e0ef822e99071da46414f8d8466077c52e4f8b806600bc2c94f8990f200fe433803e9e8b0b741d18f449f0f082c75042058cda081435f4cbf8b761c0c23c8cbf0d593e1643588709f0715442d7857e85370a6c11849f78b8227da7c0c4f70bd93dfe1a38d109efb11e42c14f7b8a92163a7bcc7d515ad38262dc8e089eef14fc2c74a078b82281a7bac66111053dce2dd8f4c914b22942f34f71865e2b6a7b6c74f0d512f4e374867317a517de2fb8f6c9edf2d643318b4a9edb04e42e94f6b832e02ba452c1970bd906a60d4887311493da60b3809f01b52e0e5c18ea09a7f0b741d18d3e9ecf1d244f34ed585c63b527b2c33b155d3d8e51f800b001e00344b34cab8c0a32aa7b0c5510b05144e289844916f13d7e33086e30d313d7653a833115293d6e00689349eb300344b640938126152c2c84f5787ea2b327aac77116a53d4e2d885bf1501196e00e801b0cb604327a8c4790d613d3e4638ca902193d3623c857e9e972ee447d8f4983aa2e1a04cc54b01321642644cc8914253d1e1978ad2984b309445f4f458182) (q (ReplayFast.packedGroup 6 0x34044f58a2b06561f2437387e312f22e4480183591376258c802882d105e18940ce83e108023fec03e8649002d40160048007000a1dbc3c4878312c235dc5e7500394560cac68089eb0012001c002830512da400449a86e70fc625e45c8897319661f2416c89a9134200644b38ddb03be20bc41882ff0ede1e243c8878f0f0602e44b08d7700fa1afc35e820502f6192c10487e51395400668089eb14560cac3e482d900aa0024003800506ae0d8c16a89671bb626ec17b8963105e20c46ec878f0c4a3a1403e84370c960e5c1bf89ca9a03002400380051a013ffe49587511c593c463c08f3c8d13310c48f86890ad937862a385ce9a030c14602c96d107a274a515ca2b0f923f6c60289eb1a02376c41788310f221e3c3d288cb00f9376e1ff8dda9a033c443e68029004e1abc4eb8fdb000e00140048a2b12ce0c144b68fff1bc200240038005060a25b416c87e312e632cc17d81df1a0226ca788cc0513d63f6c0038005001228ac4b387c9072e205c4bb83a512560ffc6ec882f106210d43c7819100f930167ed8de10012001c002830512da28ac4b382d90f9a00a4013883712ee400449a83491e221abc40b89d7072e077c60282fa9e2300240038005060a25b439d875113be3c441a481df0cc62f1434b50019fb634063868d009fff0ccc4bf4d018046009c6804de18012001c002830512da1f3401180270dbe37844eb86e71ffd3fce0ce819707213f6e0048007000a0c144b68cb7938621244e94a2b996e27ac7ed8cb713d600240038005060a25b47f98a2a9fff34044d94ff3879a20dc4bb4fdb8012001c002830512da20fc4e14cb78f923f6c65b86490c96274c03e8791105e10044e18009000e00141828fed909225b265bcfdb1fda26ec0048007000a0c144b687c905b21f3c3e68023004e20c4416876f0f121e443c7878312c2088403e89df0806066433489c30b4e16b419c847f094e378412489d7126a1b8465b4fdb9fda00240038005060a25b44dd8a2b072e0bb44df87c905b21f3c4d489a1004a008c00c805913963f6c418882d0f121e443c7878312c201f44ef84e102f6100c0c78199032a201c2f789c3025224a419c89630a8e03bc19188cd11a6236c453837706f2164c12c8257027a1f927edc9cb1fda26ec51587c900aa009401180050c4a39447f98ffb135e04a47ed8423105e3ff63c88ffc9ff700240038005060a25b416c87cf00520094077833f0646234c4538d891e163fe62a389871252161430789771feb210c4e94ff38c4a272c0048007000a0c144b682d9004a008c3238191125204a42a389631b1203bc19f8dbe9fdb26ec17689bf0012001c00287c9004a008c1f083f513d620bc41887890f221e3c3c1862512c201f44ef864b0c8e06440cd8669139624a409485471a9e258a7f2c6d31fbf1b643c6821c9fb319943338b8c860b1f243848c7106093f4e42089ea8aeb31142ba4d27905e192c324840100f9340616a824c86ff14fc05f8d011b110c167ef89cb060a27ac1bf87cf1fca274c4e3853f1ff617c40048007000a349c4b18fd305ee0b641ad89bb1b82270a7e9c009000e001417689671fe226ea693c3671fd90c164e589d3000a001c0048ffb06fe17c402a80250046349c18282ed12ce26ec7288fd31fb2271c7f889af06ce3f6c7f54fd98f9e3f927e9c9cb060a0dfc002800700123fd44bb8d271ca2274c7fd87c90fde16ec4dd8007000a002417689670be21f2402a8025004601644e3861d1fe2191432385df135e01f40948405036a20bc1de82b307210c161bf8d270f9e015402c83050c8e3ffa182c9cb00120014003837f1fea25dc69387c91ff220bc29689d31ff6193c4df82d900ae002400380051376376c1828fd91fa63fcc4b1832b13860f8c7f04ff993960dfc002800700123fd44bb8d2713a63fec16c805707c206747fc90010c9e26ec6ed83051fb23f4c4b1832b1fc140060ce807b0811349e3e7805500b2349c7ffcfe50c393ff63c7807c9ff7002400380050c4a18bc31389eb1a4e24a27fcc3ff1bb60c147f94ff787fe20c27fac37f00aa016440587cf0c463f962dd8dc69a4f1f243e7800900b22f5461388310f221e3c270807d032a17ba360c6fd0d590dfe002800700123f944bb89d306fe211c4e1450f88ca118c5c3437f8f920dfc4db838586b6349a1bfc9d30f9e143c4e38005000e00247f289771fea26ec30289cb0f920be417b838506fe20e44f588310d8218941b38ff112c51b064dd87cf0a1e271c4e587c9004a008c0048059000a20c441786251ca214b47f889af025206bc03e864f0f321b027fac9bb0c0a272c3e480250046002400380051fe6259c17b883913d60ffc418882f0c4a39442968ff1135e0d9c0948433035e0ab403e4ff386b628aa7f8c53f1fcf36245c98d229fcb3f9c7f288189fcf3f9c4f58fef93a63fb642089c29fd314942f64fe79032272c4e987cf0a1e271c29f87c900aa0024003800513763f944e18fe9060a0dfc4188e511fb63fb44b180ef034e36247f389209fdb00940118feb8b8204aa182cddb060a3f7a7f4c8191fca1f243e78009000e0014312862717aa20c4494837f057217a40ca84089fcf0cdc16c8009000e001444988d502160c8c05f83e3136e0bb44954fe5800e00141e683bd05ed3f8e6c680169fc326ac0048007000a) (ReplayFast.packedGroup 6 0x9bc03e811d136e0c5420f8316823b001400480070c8a24a432489cb0a8e28cc2928529137e1ff41718625023a0e9421389691cfa1cd432f873b11063682213c2e31352268400c8edf1142220c190865f0cd2080436e89da87f30014003800900d225dc0c88e351fea25b2034c191137601a480389e31c6a3694002819110e639444dd8069200e278c0038009201a259c19889af202e40244d98c810656008c0138401044210a41214069937606446d288731396001472886250012001c806896705b60fe44b680690a7a1f1c41783e10802100c03e86450ac6109c4b180ef1b7e3622213c0250046239c40c8577025a109c09548e7804a008c211841f02510fe60038005001240344b382db10e6272c312805500b21f4c41783e107fe1004201807d0c8a3f844d78ebf202e1874211881880d3001c0028009201a259c0c88da510e6272c31289bb00d20fe44b148738fb6349a1fcc2db01de0fe449088a711aa25ec19187e307c2401441743f981de00a40128009000e00146c48f0b07f101a60038005001240344b389bb05b636943128191103e00a4012901d07c220bc3e287d90fb640144b08e6d139639443f1897312f225c46598b91192e3f6c801807d0532376c03443f98a8e3402034cc9705b610444d489a1003216442c780f301e2120c3f2887300d2384433688e712be247c1fc88070efd400e0038005001240344b382db0c4a26a44d08055004a008c00c805902f606bc3239003025604a42c8858f06c603c449a85bd0c3a20641cb83bd05f626fc0ea90209fb7015401480230012001c02c80050a3e19144948547097216f430e8819077a26fc73e88091fb540760038005001240344b382db0c4a0c1480e87d1105e197c1ff8401080626fc03e86490a5219144e589291012151c3e1891f121a23544b983210fc6080436f86b70db6276a80ec625135226840118009000e006400280270fb21f6c802896113961f8c4b88b81192e0c8419182010422082c10780f301e21f944d9858f06c6090c8018549059201f42858b8e9b4b06444dd8025004600240038005004e36944b382db10660f84200840317aa20b46e1896d0fb2272c0819007200a258411087e312e22e041908323041603bc4d989af06c6090c21481289f6b15047da50198f8e20b208ec32b06660cbc4f189b30fa604727fcc0f30b2136961828025004e0c5418b841f106506464dd8ffd1ff236940c85011a0221f8a0c8c9b70012001c002819112da40644e9501b9b1e362280cc009000e0014806884312ed40464b88b81064936960048007000a3ff42019011002e1f6c6d250118012001c00289bb1ffa3fe40c8896d00ee008c01390110dbe1e244b082210dca26cc16a8246a00b002400380050f8a1f648028960a023001c0048005032225b42c4833305b6100c0bd876f1352268402a801900b21f8c4b9897912e2310c5c88b81192e40444e39019203a17c430e86a31e86191c4d78831035e1f644b08e112046406c0cf50239c2206bc0bd89a9134200940118009000e00640028193029e04a44df8363126a082c3628ea120430fc43f2501d800e002400287e312e2325c4b98cb313a6100c03c830500aa3fd44bb881510320e5c1de82fd137e02fc4d781af203a407c49481590c4e20242c8888101ca197c0cf88250fa1407e32385e6a03b002402c872509c140662018009000a1f1c2b18647106140460048007000a06444b683330fc625c464b89d302f601dc3b78025004640442a989290c4e36242c889af01ca06bc095901d203140460048007000a25b419987e312e60b6c3b7830500ae371c80e89db0fb21e4c3e889df04e2197c808891ea03b0024003800512da0ccc3f189791722384480e85bd135d40764bd8ca912e2325c5c08007001200144b689d306660b6c4d489a1003203bc6c482a1064a164c316820b0fca21e405988670082043280dc0e505421f942c950058052009c36f86e10d5a275a0c8c4030012001c00287d310621894325819b0322272c80b89631b12248446a80ef004600240038005004e40144b382db06620c94100901b13660d943878248a037082c80cc78913b5405e012802306ce04a27dac0bf1f6940161828025004e40127fccffd1ff2400c80ac40310613fe629e8029004a002400380050fa61f6c4b689cb0a7e3fe2801c009000e0014323864b2005404e4408970a0230c140048007000a1fe44038977201e24aa5dec20b20122ef2807c3ff077a0e32806c305004a009c805c3cd062d401e182832b0666401a804c30506560cbc803c651136d40161ad8314a00724a42a389caa0030edc1c6416382c605846784ffb8b6e169a7edc96513bd39d613587329bb7151c29f8d019252261c3078584860b0c147ed4a2b85b22dd2182ca2b065600240038005060a25b43e482d90f9e1f340148025004e34044f59001130e16146ed87890f221e3c3c1896100fa277c3348403106206443258647139624a473a8547100a3fec40986af1b16275a7fdc4370f4a205a6edc7c90012001c002882d105e18940ce83e11bb610044dd835900fa258c3248ffb1395400668089eb14560cac0048007000a0c144b687c905b21f340148027200224d480189d70d5a1abc36f86e90f421f8c4b0882f12e20f845c08ba51375400e0048007000a400449a830512da))))) (q (q (q (ReplayFast.packedGroup 6 0xe2668c0051ce100ee002803a944f00145134cc5800a3a5a056c005015932de0028de490bf001442f4c77800a37ba627c0051c4d31160028de2986b00146834c2d800a3312602c00518ed2f9e0028ce8979b00146274bc9800a33aa5d0c00517412ef60028bcc974f00145f34061800a01825cbc005172d1d76002875c970b00145d34a33872e0c024f5c17702d60e424edc005124a276c2dd896f12da31dc424898093b700144ed8925198a1f3c4f5858102e62062515c5bd01b527ae00289db124a34124f1c5bd0255277e27b84de93b7205400289251a0e0014492896f18ee26044ed884112d5276e00280750c2e183c26f87cd124a3794143873712d20f1449583970be225bc63b898113b636347f649db800a24a4404896f0f920b64015892311d2005c73985470c4e20c449e83e112c23b7c334888293af0a141374935879a2f241e689351031271e0b68436926b00144e3835b12da0d5c49a832b124a33ac49483cd1bca261c2a088170ea233143af896902ea25740fc88050cc61b9c515831693a705c40d949cb82d605524e3c925079a271c16a82d3102e0014662875f1c9a05d440c49c7800a0f34056843a938719ec3ec86dc937f0c4c18b835f03f126ee29f8dc091db11942318b8484f719844d788ed053a09ea4dbc5930a2a1642476cbeb13ce23b213dcee916ee08b413d8852853b082414e86be935f0774476c1d7170d1e5616d897e8d3b076416f82fe8ca303bc08545138e161fd21d9c70b0fd50c1633d87951ce90c0e3c9882e84531edc34b41918a8e189c2c7405787320b744e74055876602ec18140278a8e18e42c84019834e042a004c5470c4e1642003c53f0b2500160048007000a006434e896c80470b9c2a2891e803300644f580231fdd00960778f0a8033144c1828025004e00644db83150fce008c4e189bb00ae0024003800500aa0f841f1892b1c6a37644188ffd0f0609c40cb839480ab002400280071fc6274c0048005000e26bc4b089bb003226dc1828025004e0c541af8935041619441b0896301de0c9c02a88a111da234c6548317072e008c4e181a7083a043c423822912ee0f0c7f08625184e2f544ef876f032101560048005000e00644db8023138601544dd49af93a626ec3288305004a009c00c89b7062a36344e58009000a001c1b0896313560c5c01189c3108e25dc1e1893d137e18941718fe093570f8463c405585c624ac02a8305004a009c4d4c3c3062d259e3fc89648a271a744f180231386274c42085128ca300644db8305065619423f7c7db0fa11a7e2a085fb0add006601189c313a63f4c00c869d1af6278a34ec023196d00664e98023138600644d788490b82278a2d9c5b31ec1144e6bd89ea883f09ac202839487f320ec4bb43ad85b60cb41f680f30645076e0ed8f48837b0eb4782407d87c220c200cc9d30012001c002801912da008c42489c28033008c4e18005000e002400c805592ee211c4e940198012001c0028fe30046270c4e989bb05b60cb4182805700aa002400380050b1203bc00c89870d3a24a42a386271b8216444f589210fa6235419183e107c620c4417892b0a5a3a2c327839500ee1e0c1384019937603bc01189c3034e0b6c19689a9003202fc29f810b111e22346218cb31702325c69282fd06460a8478585930c06181c1d58fae80d302fc6228d2480b31cec6db40298a82349431c8d48804706f40028007001201f44bb83bd07f2278c40c85f11c5a009c725896700d227ac4dd8029004a274c20f802312c601642c185510a26272a02cc33113a617c439d82db060a0154004800700b200144e3861d017e26ac00b87d70ab21fbc3f587d106ca1b7c34f865f126a275c0ef8d0b05fd107e4e98007000a00247ee83bd103217c400380050012009c7258967083e144e31782db060a00240038005066203bc4d589870d3a24a440085470b22246449088d5064623c428949b3821a358419249ab8c5e3fc24d0c3670b8204724afc21d0da9239e3bb887890e7025409f43f980d20fe2348c89f0f86247c62688c912e615c417f86910fc51a7601480250c1e158e2a985848a27174c1f08133071d109e1da885911c906f603481bd084d13ce279869c87f30fe44e9442793d60014003800918090fe641e89ea837b0014003800900fa25dc4df806913d626ec806896713a60fe42b18331084e005c0de89870b6215446e341bd866218ac40183f505c626a44d080190be615046918c49121630d45c088e11102208c19185cf037a0a9407580e70a25158e4d785c100450fe64dd8005000e002403e8977201a259c1fc8331065e26bc71589b287f30014003800900fa25dc4dd8069135624a46f589c7201a259c4df856307f202fc20f45778cc224322b1c007000a002403e8977137601a44f589d30046258c2138cd1002d109e4df83f505c618bc7f04023804a008c0028367185a04c409681af02050fe64f583f9083f17044d743f9800e0014004900d12ce24a440183f505c60c141fc82fd072e20642f8841f1a46242c5c088810646197c07780170fae380a20fc009000e001429f8fdc87f3001c002800907ea0b8c45f8b81064603bc7ee41918cd22ef208ec7090fe901f603489eb1072274a034c9bb060a015c0128009000e001401381911b4a01a44bb83f907c20ffc20084031052) (ReplayFast.packedGroup 6 0x296c036806b00de33fc1138f6303be28ec3858cac844f014c5318661147e29bc48d8a731842292c3658cff0dbe1a5422f89e7044e296c68e8cad0f061b34035804f00de1c4c3e98e8b17aa283c3278e630aa622f42f64d1d876e2e22610ca3f1fc229ba45ec6cd0aa6137469d42c1917a0b0260fc78318130ffc41749e7947e29bc06389e714b61c4c65649e7947e29bc533873d044e014c53186610d0e023c044806f184233fc36f89e70d2928fe1138053123629cc343807f102a1cec4c78a63147e031c2dd8a6b0dc22faa51fca3f123629cc343807f102a1cec5318661011e02246cc84c1181229ac22f8c1f0d2928fe343807f123629cc4c78c21102a1cec5318661011e022403786df17d61a5406389e788be359c25c42278d0e34ac03f8a5b149e246c5398d2b00a6298c3308d4b14d6347437087e312f632a44bc8b91131e299c6b7808f0112355c5f58695018e117c23184c109721c3423f8a3b0d86216c4f381d7044e28fc6aa8111116235326a5c91b14e6263c34d8d7a9a5729bc3f48d158e1233fe48d8a730d0e023c04687b30f063452656c84314d525d63e9832b0fda32b4525834d12e932b6036806b00de0f3452183311ec5014e3798052980f37d42b640539a96301c48d8a730fb2041434387890d9a023c04480530da632e424685c308fa1302610c55508d634aa603ca5b1a9629ac67f891b14e61f6408286cd00da01ac0378a43195a308460389711702325c6c98325147e0b6450787d11c06154c529800914ad301e48d8a73195a023c04687e30dbe301a6c9cc211abf0b6c1924d4b923635445394d4385b6262445083249a5715fc73085849a27193c80c4cff8d9a246c539820118fd32b619b833b067e292c51d8c8114d531fe3ec87891959308607280ef1842294a48dc91b1a8629aa600c08d011601b4035843918fe10ea393c2db0e4d246e48d8a4f180236346c94c019236293c5cfc5bb17f9246e52d8b9f1236298c3ea8d4b149601b4035806f180234ac6408f6314761bc43f681df06560d9c5218a3705b6319445f8d131702357c529491b80de01b40358d4b1496368c5378c011ec634ac67f881f011a022c48d843908760ef4207491b86560d945218a3b1fb60b6c371891b200933fe52d8cff173d401633086bea0071f5c3e84ffd849a092c7fac1c103f9351637c8d449d2318bc5d586c91d213fbe16d82fc9fdb06142c84131811602240278131025e02740704fd59aa2298a7c1c6eb0fd918f6076863d0b2121ee2b0887a9b9307b418b4db987de2eaa6b5c4dd0bcd113e22787d088af115c24e4d679f0612726a9c1510725049639e869681c704940714d458442090a69ac5c10b76038a694c45108f92f160a885ec8d97023c046873b0e7a1b2a5c4c08d011634a2366cd3514de2e245358713102a1d443664bad865e273a366cd3514de2e245358713102a1f143668a73175a1e843f58d670d3735445318d8d14a6372452f869b06392eb65c48a6b011e02345d646cd9a6a29bc5c48a6b1b92023c0448053178a19f45fe8d530de21b342dd847d09752f165c48a6b103e023c046806d00de1e7c5d6c7090f652e266a28d3514de023c0468b890ebe36e25c4cd6b1a6a29bc03f88150e7620641cb898f1b0e2eb45c48a5f14c6321c3e6865f011e0224036806b00de36cc458900f1ec6291c16e89cf14762f1434a869708be031c38684c09a6b023c046805100a6202c6d18a731faa19ec339876d1a693f567ea87e89fd3247c4668baa9fab368c5398fd51fc7292c7f0c84714b53f563e28fd5070a28fa7eacfd51b1a294a7eec43907fe0f727eaca630b123f5429f8d93149d3f6e04680890402082c51d83650e16092a7eaca4305b61f1432f808d01163f5421c8831105e0d9c3c18a3714ce259c31289191b113f5652182db05f2202c046808b00a2013c1f083ff148e0f743fe843b123e23346af40a98152040a7e9c45f0d511b6e3e286da9f5704bc098809d02053e1e06b85809afb12fc6be84c09ef70b543d64f1787a21d72181c7d90605286e3e08a1a8f6f25c45c087bb064a03c40778321030a1edc4bc8b91115e1afc15287e510f2075c4338f169ec309b439b4f05862a0c440b98f049e930bb418883c1877e0f040304f3f85de19e418a83110d561ab40b985051e0b0a540304f01906a1f143994eb98f920e3c1ca8177050e018274bc35f06c20112273c45b09cd3a2e2a88e8a9d2b19e43574e8b8b6215fa73fc50702ee01824acc54d12b139ce1e288169ce3206440a83c718590f563ae83d5103106b67388435035a0182738c2d30865396e32590149ca31e74200882e9c4f290c006800b001e25fa701cb7b1842066c07e4def85aa1ed26f4cde5160e20fc5b14de5906e21145844de381a203640aa4ddb8aa63fa46844dc7946e0034007800b12c515de16d857697db0b6c196832081bf13045f684bc8147028c06f4dbf82e6036a6dbcda506420c8c10580ef151136965918f8715c90afe21f8f7a800b001415f4da1800a3f5220ac005082935260028faa990700146414b9d800a2e72693c0051d7131b60028c6c9a1700146f44d07800a3cfa672c00519c934160028f0088f7001423d4d01800a3a52039c00500e533ae0028e5a99d3001473f4309800a0c22038c00500e100de002803680eb001403a4039800a)) (q (ReplayFast.packedGroup 6 0x13c23c8f4d0d521ab4686850705260182289c3650a2535be3e687cb03363daa6b4c52308a6137a05bc01509b209c204dc85310a202dc09b809a98271bec6094cc5832633126b3c6ed0da935763708abe9ab3123c2d14d578ee22b02531c70d14c522ce19f8aae90e722cc69941838bae173c0c188729aab0b1c3d84d518cc62dd26a6c40308023d8a6a5c199015d09060278241008935261b48b949a8b14fc2a08ab70c822ae269ec217049134ee1fa8d39923e34de4c988229a570a441c64d1f9d862ac268ec4f909c134561968d689a272bac0ef8a969a0b0cb41a08a9499ff06642044cd380b6188a662c0a502a529ce027883114e620b2656c04f00163522655ccab161e17ec5964c8787b617bc2f3816b0a06188a615c4631ab9006605f83430031308629f890d0f86120c24088d51ab9301e3248797105930063cc882e82170cb416d80ef017e069c5d58d6102152fbe5558e25151d2ebe5d78baa97d3013c006800f001625da5e1c49d171312f425f84fd08f929ce0cc8bda94df077c6244a6b88be12f2533c0430499298e021824a94bf0adc0984a5b908e2b2a098c04f0261294e3c18b24949f211c5804a238dc6288a525c3371b710dfe16d837e941f1c4472f49af8e8236d236dc7c5141d1b5e027816700c1187e36d86d68c37186c02e861e9133151c44c401f803e26ba476c01f11d91f9601987e4948f00c47744a4385ba3ed21bfc33106fd06a604181a8947f276477740578682015a2fbc8090bed111e2238eb28893112475e4a3b900a3bb251bc52d1cf9283e3e58cc4940f1b8c7b349e78fba3c8a4ebc7d5140d273e33f8e809387200c6f6498f8d063d824b0c79313850af63e982bc924b0abc798491b8386275a430c0a51f611fa6027800d0016003c4b04713809e0034005800f13011b3666986cb809e002c007800d144d1b060278be882630034682408f91262452046c3bd103101463028c48809f0144047808d009e1ed2070c2e30649029e1fa8ea081431c0c78a405180a21bfc52f407f865a34e2037c2f30fa101b63ed85510fa101ae3ec86d2809f014452f873b0ebe29bc3f48fe3009e014452f835b00a61f4c60040538dfa305a027c06d00d601bc7b1804f00a6246c52540538656202c52d88390d9629ca027cd7914d6014c523804f00de01b40358f6300fe293c52d880b122a23244238839149629cc3898a4314762e2436582db072e0d9c7bf8a36809f35e4535806f00da01ac7b1804f00fe293c52d860510161b344238a4b107229cc3e987d10d9614f41b38d23146d02266de87d080a735e4535806f00da01ac7b1804f00fe293c52d86050d9a1ff41d288111312243c46180530a7a14fc8018a5280a72fdc0e98a5b0c0a014452f86cd00a615b2027ca5b195a0b6403f8a4f14b61814036806b00de013c05082f5014e0bc45238f6314861ff41d288111312230c0448a37011702fc19882fc8113022c0448fea809f013c176805114be296c4238a4b0dfa0d6c6c2404f931e296c03f8a4f0c0a014452f86cd00da01ac0378f631786013c51b80bf01c21ab422f8ef30d9a263c5e1805114be28ec0278a3700fe293c037806d00d63d8c07086ad05b23dfc1d28a4705e611b449240e180a22182029c45f0d81013e03f8a5b00a6013c070808b011201ac098498f8f92014452f8fe118aa292a48dc32d14851c4e38983650d9504c609889cf02511c4e0288a5f0e0a023404481f31a791a6e3ec87d080ff296c03f8cac863b072c3e8415f94363622054c1c1043901fe0288d3714bd014603f80511a29014e1b388471495014648d8a7300fe1f4c0298a37131e01446ca8bef0d36293a028c07f123629cc6c68a531aa2298c4c780510fa61b343e88053146e022c044806b02be279c51d86e3063a02a4095415f80fe246c5398d8d131e1c4c40a80510fa61b343e8806b00de057c6c087eb0aa61e8468949e7923629cc03f87d300a6389451b405180a2246c539807f0fa6014c51b8bef00a628dc2e0807e939f16e40814051923629cc03f87d300a628dc0288a4b1d7e0d9c2e0813080a3283c03f8713123629cc40c8397102a1cec037806d00d63d8c52182d90d0e01440278411065a0f5c17981fd13ce28ec4e78fd4941f29bc03f8053146e246c5398fe114960d9c36549e780fe014c51b808d011201b41b48d45049925d60e181f8929316f42c0407f94d6246c539807f0dbe321c67f407f94d6296c03f884314dd22f62ac8c2a8d9702340458051009e3f7421d407f80fe29aa113cc43195e301a112c3e31ab1031e1ae85bd01ae2e5203fc07f14c6246c6c38a7280ff246c539898f14ce198c343807f011e0224113897312f232bc5c888150e761a5434b845f018e12e4260847f0e1a089436142279b661f8a029ca5b00a629bc4218d1514d5014e1138bbb12f2014c53186cb14d61b8468f46cb923629cc343807f044e2504464805314c601b4035806f102a206439d839712ea263c3658f6314860b6c17d89cf018e28ec3858d988d97246c53986cb14963634343807f103225d43e98227126e2e040298105078637745238a3b14860f8c1718db68d97246c539868700fe205440c8975072e1cec0298a6300da01ac03783cd077a3d8c6d489cf129228ea113c05314c6198451f822714de246c53986cb1d9a33fa113ca3f14de) (q (ReplayFast.packedGroup 6 0x376c848c15302ce423e257858099b30b7466c431d8fb20c7436e508b8f9220b27d5c6ff1f55421e33486bea1072c543348b129c9f393c5504fcd8ab2373a7d9cae50a7e2b8a7d5c1ff00f601e400a801108fa0f6c02e8153081e0dce32285ea83ff01ec17981ff1bb60e2c1b986790d4a1c04374907a86e71c241b94f5b80f601e4206437383fe376c1c1881b06e642223fbc7f70ffe2d6a7aac4250f6137961ac8fcc9b0b37946c24d219eaa2d621b9cddb0292154c03c80150c8a41bc2668523095e12c43868dcf00c20ffc0da858106e63eac7b481e91de507fe38486ff05e601ec00a845f08fa0f6c02e805f09fa1bcc3868d210f9641bc7ad852d0bc63ecc0ff81c307260edc8414fb385e60dd403d80112116206c7d99086a1170bcc1c0907a9eb700541ed906f1eb642268449085a10a422a846c07b20f541be322878f20dd34862f685e7070618fc3228d20a1172d7c41e8b42a1132d145b0884316c5348617983750022206c84387df1a423eca843c27921034204842c83710722d02841c2d70f6142065a2884316c13ece03d8079062e03747d9840c84f32d345168a6d16aa2aac56e8ac505b609e283fcb63165218bc5a1507d8cfe2f8283dc21f03a12d266bb8b490cd22d1a83cc7f70ff22d7283bcb270c5e2d0283ac7df0fa141ce188831706ba03727add073099a3d6a839c5eb0706206a838c60515f932ee3ec8cbaa0df179c2a9847d09fa128c2974f4d9faa3d32836c7dd0b5141ae5c783208327018426a8ce8814b064c0528102a0d32d542fd8b30a0cf017402f83dca0cb077c1a0822e9ad7157c6b5506387e20fcc5bb5061929e251282fc2090eea1afa81fc00d207d26a616a86f5049523fe17689a88f6f082c4bc8b91200a145c4b88b810f761edc1928321054a12140c288fe82bf2464466815ea0bb154c6ed8bf50bd90a0e3d887ab054e0a0c38082d69bcb3794582883b16c1416e6a3856d0a822c7282cc469097613d422e505780c2409c2d54d3d83ca34f282ac503204d414e3e68314a0a307bc18c45b381ae16ca765c1391d95413e40a881907a2320a826c791105d35662d78d58a097160c68680daa0930b241214f339e6615c224cc4990075411e52f86d8a08b3a1421b504385561ec2820c4c30b9d40fe005800f12d540f63c5878d19590a3e3d987ab051e0b5a81dc4dd1b6d005e007800b001a005a81cc8490e2540de0ba80dca06b19fc33e8036a06707b418a503185e20bbc4b5502f9fe203bc632837f0c0a181c301801903c2109a816c6e106661f8a815c507205610dc219817106ce01841448dff072140ae283828f00c205ac4f5838f054e0bcc3a88270839f1cd439881cf04dd239e3bc88e6a053100c41745ab81a60c4a2d2c5a50b55409e1e583c900c1408e81185e8a04b154c68490238bce052426a8060a04327cc492501da02e29f419c8a78a02f0d4419f8acaa01b201c4028ae69fc330d47f0900ca01f16ec6bd500d902e205430b8414a0130a1c139500783ce1ab27d8c24f1f61400e1718ace9fd707941884fe3903220547f0c76508293f760f686ae9fab15447ea8fdb9652210c58f426984d200327eac551180a3ed657c8849163d3ec646e83769ed71f1c4174f679906206a7b0c3bb077201827adc81b1eb30f1c1e280609e9313144374f3f9ce230d41e28cb69bc7378c18b4949819a2522798cf3115461b945a34f318dc21b9c5524f23969a1b9c5554f17968217cc59a404f809e3c5a0d6c04f035939fe0278e7e9d2f013c74b4eb9809e3ae2782c04f1e093bce0278f489ce3013c7384eef809e3cfa002c04f000936860278da0882b013c20a4c83809e320a5cec04f1739349e0278d2698db013c6364d0b809e342a683c04f1a0d37ae0278dea88f7013c23d4d01809e3402674c04f19d10036027800c8017013c005400f809e003a65bc04f196d217e027885e98ef013c63b4c4f809e313a49cc04f127130d60278c34985b013c6164c05809e30125f3c04f17cd32460278c90979b013c5e64bc9809e2f225d0c04f17412ef60278bbc974f013c5d34045809e01125edc04f17b501860278060972f013c5cb4b85809e2e124e5c393071a06544e54eed8dc207845f5827f05f53ba6379878b0922187a766c04f0262002c007800d0076187a761c7890fb231fc36984910d813af633086e10d293ace3a887349d37013c308860d00c1049633181249d170a440fe4e81809e105440b8293062d39f6027800f1eb1367e02786450c8e367a730c04f1cc2192c324800a9cc718943138d9110613986027864b0c92003474d896c9cbf013c0f98fc10d5a14147824e4f95a6082c59e4e2f8f8a1f1c6bc43c1809e0f02701c29505260c626fac0d306b239323aec04f0eba1cca6f6c04f001e3d6a471c04f082a1d7c6f840fd813a03f2209c19d1c5d09e6197820b0dc619840ef8699126e25045f88b8110c6232480286c306420c9414e822d05f60bfc28b818504f2104c0b0887911c537a63e487cd0db2393c15b821c9b8318bc6e04db99b722d8c3fd8b389b731fdc4008b369b6f1cdc39882b304dd36d607f819e9b67013c006800b001e24aa6cac7311b2a1cd2413c7c5104e1cc26d1c7c5105d36563418d93856209ba1eac04f07aa20526c3c175062536166f48b5e99cb013c6724d81809e1d7c6f88c6c9af3) (ReplayFast.packedGroup 6 0x9bc84442698d0609a43994263828a05341318060a1cb179c87285ec84df02943c1826f19ea3a6c2558f4f21a909be052878301fa2dfc25590d5106620bc7a787b10c8e1f141668733001a09ba131c26300e1347e6d48d1ea1cb065c84940a5a1ca029250dcbf11702286c361485d90ba208a763cec715e5029684480fd014a1f1c2a9883119ea205482690dca1cf077c56240a5814a439640a90e38c1e33d2052c4ab01fa435405290dd21bf1e4416687b0a1bb19143239098814b12bc2518fcd0e1a12c46438831106611d43e487910f1e1e9c86e8bf50c2215f42f780a521be43840c5843913c60dc2870c00b02a5437e8138de51bfe10da86ec5e7145e01e45fa50db87c62bfa86cc35b062503f638480fc8e5b1144226855f0e6e426c5b9838b0bde067439650d79ce62e82868ca371f690e0e3ee85a281fb4344228844d070603f486c8ba121ae099439b50d7a1b20e0c25590d1089611342af840b1792435c84b840ca1b30e0c868844d089612ac84490d7880a101c00786450f1e14ba868c0fd21a2183c86b9088881706742054f1d9e3a2c8286bc0fd21a2183c1c183ff21ab434c5a18b5f10922c1a869d0d3160a211c5a050d39086211457e4fcd8c823f320ffc2ed03fd434607e90cf8dfe33d2866c1991959432e5d083c51a0d43262ee882b0e61431e58c853f165143163e482ef05e23342852cb1715e22d645938b53158614fc6a3866905ba3e6a2bacb1715e22aa45468ac3017e0d1c16e8574a11705d40bb8316a0872b940778a7a87071bfc1c14a379962351a396c52d001d0e0e1c180fd0e5a1774860819d146e3a6c255819d081e06744158f4f081128de2818cf51a52005451b800e8e5b03f4396904321490e7e1d2839f1565410e07e83830956140c3c18b7308fa154c2be8e9b04c63d3c3c19043081233fc0ca8071211602ba711c3451c462c12821c7832085430e8138312a17b183c84450b9a04a429e5a18841160d409641d883915f90e0e07e8383204a429630790c6a04b03f41c1860f204a12ac384864510560674821909997d236dc6cf50958cbe1b745a450258706154c20580fd1d3612ac84c9025081241e63c78f4ea04b102c5fa800b06e617ba205c079032a2fd42f7438381fa140c1ed84ab19ea34a4009855f06e60e0c2f79025033a2e8484b800f081614b47a750258abe00540098829141f283c40b4f819f6a1f8c4b98caf18861a646a38b10941f105468c438381fa33d425583db0706431a396c3db19ea004c1b9855f0bdd0e0e00983730abe17bc0ce882b0c8a410c007437382d606540a940fd8dfe03f20ffc3c1062d03f650790790aa603f440d83c5078e0e0c7c0806081fb431c83c90a5141e1cb407e90bd06e607fc415864516e6205484a89499b6e2fa207ec72d20f242942a98a0f06e607fc03d84052136430c3e284af094625242c080fd181a1952396d079214a283c1b981ff1ad621ec684807300ea0e0c40d8be90e5a25ac38490a68e5b0dcc507902504ca154c2f38b9b0f8a1cb44165079941e0dcc1ed90b9218a20ac86390790e6e0e0440d50c78e124222862c7310e6a1f2c1c585eca1870ae45b98072a173179c2f587cb07161cda507c6ff102a42640ff8373141e4294207909903fe0dcc50790a50aa62dfc5f481ff06e6283c85290990aa62dfc007800b1b6e4256384896c9b6f003c85c4a2f8aa617a4849908e941f0f6c84a90c1145e283c2f38a370a5a34a402f8d94945f0f6c517800f0bda11f43e5805f1b6d430615c8e9f1b2942fe43d90b10bcd42f60058525178b15845e24bf3a04e0bc45f943738dfe0dca85dcacf1b4a2a7285cc8431f7142de5788ac305ba0de232dc65b1359343e7d98ae51b1229ea5b6c2dd07320de21b9c1ff06e6154c8528b6d20ba05441c18149103642c42f38d0f07f60ffc85b865519d614b428f846f1e9e018285bc63f207e003c5f490b5907225ba687c37316da07fc82e815121620e0c40d90a51a1e10342358072a1671dc44114d0f880a343c0078be90e26211c4b750b197ea113403a4d139a262ac26abcd57157d42be5ad8add158a2ca45aa8a8f0ee21c9c467c8cf104542b656f8333158d42ae3318aeea1532d6c3b88b5496db0dcc82e81952126154c8474373902a07fc1b990990e122db484450a7906e39f25b6c3db212a0ffc687871300162fa442287091cf92d965b28adb065a2c125b2cb6516d90dce0ff9099102a0f6c84a84a30dbe103c1ed8d0f08be28bc1b94d0f8c8a179c507c55f0ac201d21b9c3730bda17ac007800b0d822fa43e5853d0f8e20ac4c38fb912d2257436e86051a1e283a517c00f001628bc23e50a3a146200c3ff8aeea1472bd44038b5ca127027c8494e799cf22bcc4038b5aa1330aac15c84ab0f6142462af856100e507fe0ff9099214a003485187092122426482e8383103607fc852800d080a0fec6c2509183fe42648529091001942960ce81951a11424684890a38d06426a848c0772132154c008909120b9428613381d0a13f1014203800ca0f31f2c40d83830bd91fde83c87f6a1331bfc84c509d9cb2200c579509b85720ac4399509983fe12ac1ed909521311fde3fb8b62a133003484bc2ab05721ec284ac19d032a17aa849c16702a509ce02d82729f5720e459d4ddb957620e456341ff9f56154c0ff80790022)))) (q (q (ReplayFast.packedGroup 6 0x261c302896e993b0bd464e8d4b0015361e6c38060a26f05242f75135877e0b4413281ef052d39d63c28e0d829e3f1473a4d018d060bcc680498f931e383426a8f60a2670bd464e477b8ef6120c35e47538ea6135429d84750c1a1422898c00b1bd944b61e082ed071e0e340a4912a841308243be9004a25709940305115806600c436150ed9bbe2b524bac28512e9439e23287470d29436e1de881ca1af077c09250d1891600ea83cc7711605415e4a989969f2f3e5c7a54b6f8b7a154c5b74fcf8b5a129c2d34fcd82d617ba662c55301b233127d0c3a505ba0dda7c0c87d0cda3f3a14dc20905353c063a18f4a9cfb0ee4144838c9ceb3a6c6844e7389c22f1215dc791059a0aea711c645178d14de29b87b09aa72e8440a4cd385ea354a662ce9b0b0932760a8887b1f8a0e3c2f78e9b02ee13e431144ab8956389a45dc35920ad1e160058e7c8aeb1e1c73a44d789b61e1439844b187f63c02161c87911760b0a255cd7112d10f6e26b800e86db017c6694263993a0e4c158827083271d14437412f86b6282a07ec55f001e053c2f740a58de61c2405286ff07b6064c281847d0abe098c83c85ef1742185400984af094617c42558fcd1ce633140a9818b096212bc23e845f0dbe03f43868817169200141cb8bcd06da04bc711857521a23e045b58b108957029437f83db0326140c23e855f04c641e42f780130c2a435c0a9807700f22e847d084ab0f3e3d3c6c250d78326435c83cc0a50dfe064c281847d0abe098c6434fa1971636de143881696e7399c792472f9f420182352ca9b04162b32052c7090149176e0ff82ed050a1cba052c46b014903f63c18b72814b176c07e82631062064c28184790c1e3a6c22f80a50d4a1c341ba8eb9095609e40a8814f21aa437c83c8db71cf9432e01d80370b4942f61698f61052d098e384826290db3d841c8426390da098c6aacbc91b09098e0c9886d1742098c32286470956003c3c88d5490db098c844864710d9176e85e819284c7064c07e80a504c6432c87142638a06098c37f847c84c7140c2ef8eb9095e176c74d90db1f8a0bd413150db85e609841ca426380e6437413150bf95a61814566508d85da0edc1ad8f2f871a0a9c2194f01859a10da741d0b9114b3cbc5b141938e12064c226855f114a179a709cacd1a8229fa6d0d0db15d5229640a88a49b0b36145b08b0510822d026c2cd85107e20f457e4d85968a21245844b6b956a077c54d48a5832611342af88a5211221b6322800f21aa12ac86f483581de357a397c3c107191a860128a7c8bcb2dac19c833d1531178e28f852d0f6113de41c8b3f1c9e21b459e41938e12064a1c3c7d31bb10a0e56c8b2506fe2a2a131ccd119d5064e07e80a50bc6098c2f28193050617b41c38735102a43b2141c4f707b636847b090d4832703f405285e304c61794350881503260a0c6c284f71ec11796706881d0bca21ec811896d12ee099441b883512d5179670685e5178a44b22f2c5e507221cbc5d890889c1b0bcc70642838bda0e1c39b41938d4202943c18733095609940c983bb050534ae1798e12906b1e0c7804263902a422438680a50bc642fc37986a501fa12ac1318815222a052417990dd0f22099c1c690df1aaa0f7a131c0a505e6178c07e883521ce1f141308d2b014a178c1798263211a19142558e82a11b0bcc2f390e717ea098484650e78bce17a427b814900c142fe2f180a5217e3bf45e2896d1ce244aa850c14f07291b76294852d0db9178e384881501fa02942f1908897bb439c55545e38ac21f3c3e38831225a178c5ee90dc98fb31f44e24e1384da0e52352c0a501fa0bb435290a10a0615f474d83c11c2607fa850c709095e4282897c2ed076e3792867caff0e7a2c0a850c0a50d4a154c07e8ccf0b020364068847505da0f04030838d04c244b2352d0cf0e121a92837cb4d10862cea352c0a5199e1a948444e83801a428474182a90f611a9637f80fd014a1a946678bc5225a0bb48378263001a099c1c683b721a944b64b6912b92ee210c4b750a1a1420032858c78303251a9617684f707b60f04352838d193a07fc0a886d704ca09848584e5d80f63972894c55321ca41745fa80792125449e5a38aa51602280c55f512596020f8c56b40a58e120292891c433086e0d9c0d95107a20e2ca2890c31706220d8406e511f95b6377e1058ddea23b03bc76a511b86e210e2792cf2515e944665798ae90c0a2b8a88bc3ef15c141de83b8b609e5b3cb458d428385061cca88ac5e90bda19145fa5113964636245445111964a362454550eb961e2c7c55d8c8b150909761bd8379053e097280fc7fd21d5098e323807901fa20c43e3901f0bd213dc5fa878304c5443e12f8060a21b1e0c419510b984626d271cc1691c7142ee5728acf15f20f8c85d510985c624324e3c173138d441e58f860516154416219843706c637fa052c6ff0149440e45088dca1f743ec566510185c62b6a4e7c6cb139e289a87fc21121fb03c43f24d0f9a1e2b2204ec09d006d43ee1f18af6a1f31cc41598736a1ef0ccc1a58a78a1eb2ca458c8ac519162a3a12fc79904be1cca41ac83504de179a879c1ef062143c63ce8e3684df149c5fa40a5814a09bc8718ec8a1df2b841f78ac884df029413787cb0aa60f6c39890ed8f064222875c3a506f543a619e8e2684df) (q (ReplayFast.packedGroup 6 0x31228e7d1691a3e33bc8e68b6323973b1c8e551cd9bb620e48e48adf155a0cbc82951cb9a3e27945168a6d169a2d8c56e8aab20fe2b14330909d065e30828e4c3a51bb545a68b48b18a077376c5624c87828a0db460b835b0f8a1f1c3eb87f5190e170402291c7189e188c8ba903b0a76127425d51c7879605d48b051c5963e01a454251c395fe2be45658af7153229f40ef853f23830cbc62440ab815646fe0098561231617ba8decd070ed210528ddcb3d10822c028dccf9b0ad946de4208ae0a36b2d3c57f8841167546ce58d8b0f10822bda79dcb15164a3cec59f51b18f362e847f151af865e0d1c53c51ad856a08828b9d173151d414e58d8b2b00d22a42701c1f520a6380c35751ab80e201d40398d30820304040574a7394e6373a8b2c00b22c946a61718acaa34f2d5c41c8b3ca34b20e45ab51a390762bda8d0c8a7113d467e0e08038a33b20ec57e519b967a2d5c8ccc83916a93eae7d58b4ea31320e458f516990722c6a7abcf5715c5355e6ab8ac6828b1c240a24fcf967a293c5aa41459aaa05143d38fce81370b8c330853f10fe1f0c7c98b9108ca118c35e86bf1c22120c1088bc101362dda80cc7c510593f3e6aa81451f331e0c80c8b7f905a1f145bf8cb190664354899915d22f62ef6006800b001e25bc4218784868b32c46784145828a35547e786ff16922ef40a28c2b0dfe2d246aa8fcf0e1a1b7c5e491691f6a2e843cd83451a3e1f8c4b98cb322823e64893514195d221245704f9992e22e044b99189100e3e648a0891e9857154c3078d0a8ed31da43098814977b2bc45a98b27169630ac5e48bbca31f212458041459aaa1b7c73c81451f9e1c343d091971fb6463c1ed519795ba210c569518fa31e210c8cb8b5aa31f2a848c78b3e9f330b8c4b98a1f1f32247a8cbcaab231f19a419e8a1f0fc5251e4218b3e8f432bcc251c84315d10f6e59e884316a9051673c8d550dbe2bc45a98b5916be19a47e78b270e1a2aa44a386ff16961cf456d82e304162eb456181450ede1e845e780a512962dbc46a9192828b355486a91330aa605148ae878507b6128c2538523231e160a8cac32f1585251e3868aa91aaa3f3c5938b530cd22d7c57886df162e14fc37f8b4b232a1dbc56d82e3128d465639e866914d227844198adb07c20b8c105896710fe23344a28bbb0652417c6608beb01e603c40eb87e4a3272a348c8c0ef06760c928abc0c122ad3f4607880b91fa13c2620084030f091dae7848b2683d71dac0f586aea31f424c2f7518d95d22b8c5588ae1003229ea8c5c52709c146265a88b0315b2377c5535187964a2eac5454d19802a19dc68c5185959a2abc6918a78a3072af43308abea3031c4c1f18e26a2ff0ae42018db30fd2003c00680170016389c3fe898712ba0b8c29f8661110145f61ab81e50631430e1ab90c2a2f710042018be8a2f30b3c218516795e62c648b38b289ab31f6c6ac517780f601e4204517396322ca46928ac4a23f447c5a951338f22100441950e18ac244ca26bc67509ad05960c5816521c1453e27c85ee8d4b2b8c3528ea11599429658986a51c253f367b183a51b653e863fe8fa09a1334242b1819521252f2e5e58ba096ff136c8ba8fcd16fd354e3a88d529857451458b853f229e1e9c4a28b5915b62fce40391728bbb0ac475985dd1d912ef66aa8adb07c23f3c8a286df0f4e45a42f88ba10f362b0c5b28b530cc22c9c58b853f15e20b8c5ac8807123e251448c88cd14d228a44f090a50a3230aa3d3c7830ea2354c41643db8f0a14e46aa8e230f8a45d43e4878f1b3e14bc3d383db099a1ec43b68bbd052641ec5f98074975b0b8c1d28baca2eb313c26b514f8dbe20cc3b786bf15b6082c8a75149900e45228b9c2e3123d45c6200904c943f25c45c08979172225cc19e820b05c6287a8b7c34914254596006800f12b93f3e3208fce863f1b0c18f8880a19b2c1c5a18add165245945474fcf8ab21f6c8af8fcf1c4620c43c890cca2db01e403d878f081220ca8b5c013002a116c68c4d31a1c2003c6985169a2d21f1c6855169905a1e8440a50ed95462bfc8768aeaa2cf14fc44082e315b945960d38650a11f154c4e3908f0ac5458e1b18438828b18440a24a2f880a340403941458aa617a40a28a2f1b6f154c2f490930b09354e6a9805b0f061f146db875c998b016c66251618f920c4a15dc4010575457e3208dc2a2bb100c3238832a2b7101c84f800f0016261a8acc0f9006d455e05c88eca2ab19845f588ed0d29431615781c9044141560a880749d83200c76050498b7a15fa7c3c2b50865134626684d1093916ce2db85b31f0e11ac8624f878b663e1c82a8de4842b0854824416d82da05bc1895153903a10ec0d88c2c9f0f16f47c3515195220cfc56f426984d240fc4b5826b19a5453e3868aa89e070674781514d85b61ffc33081df065e35c42b48944a2970ac41c7514985ba22023d3c7a7059a0b4c3c28061099a14ba8a3cc4b10b545163078c351d922054616893902d241742b151439ed2158a6aacd552111450629f8acca27f1d9c1e7881c9f73003c7dc4e9f989e1e1c74f513d9ec20fec21b4569995e32cc2b4891e84870d5c0f78242a2772b9416e8ab6a2732ba416e8abaa26b1d5489a4683877e07bc176831084d31a0c26b8269001940ee00a8681207509a63c382689a97) (ReplayFast.packedGroup 6 0x2a22777c399164a2a0470cd149117e34426f6cbaf1fa22a1451a89f515162a1c40391491842242c45f86571e0e2ee44768d469ae72c2c55a8a7f1ae62c523b4c7690ebe31b26ddcae315d22b945708ab114f6042c5644d83960635ce3938d4b900e3f5a507c8950281182670c8b0a8157388c3d38d0b0bde1824309861501561384616801508b6283a01ec1451e2a00f26a4c98d03e6093412482c9044131065698ddf154126360f68eee814707cc72f86ad08da40c201ec145007a028c4c6835b122e305c8ec87c5238e217c31185030d512ebe05f8331175d26364c68b2915ba2b14051803d028a31045b1907f213a3b1c6a486750e9e1aa464d845f151e43d46dd87269a933b1c64d90ae98831f4c5cc8e2322f5293e2e08d48931b347c051803d028a26341808a4f234d0c0668f86750e9e1aa4355845f03a6326c68c830114f62b8c88c8fb315622b241988c488603347c1809107239a2c7a180cddb188238ec41c8ad306022a1268cc51305aa31ae25487b498832c6c5638adf06022a42527c1450146347c4c68a4f17df474c5744a4f828a028c68f898d149e2c7c41c8b2a949f051401e80a31a3e263472c8e3f0a7e293c64d88391bb62b4c59f8a8507ea259c5d1c8cd0e4d296e62a82d506ca1f143e391d50bce17a46708dff17ea10ec354816910bd293e5a28ac716ba18141d286692372220422f890b1306348c4088a910e760d9c35487c50fd926363e98b9922661fb4711840306560d9c7e6800f1a9a005c006800b1b8e352c03489868597093412482cb0441262e0e9807e91470da43fa484f8ec61aa2352c109066e29da0bcc28b0f69028e741803d01461a945ea87910f1e05e45f446a59d06028c5838b43028a2b145948b191b322e6456e83e102161704547460b949e2cf21eccae9108e2b82139d0f912361cda051c0a31d05079e53e83e314f1028e01e814517aa36643c8878f0b822e641f080a315c62ba45728ae11b6629ec0bc8ac902162ac2051cb990fa600f40a287ed17aa1e3c3c88c270812063c0ca856b014605e65cc87d3028a1fb45ea878f0f22309c6ee821f02f21f2c3e785610abe01c40f68ba704e607420bcc195081617a42f784f909c219dc3e883070d59028e73c83d9073e0dac30487cb0ac2157c051807103ce2e9c35586ad02f21cec22f85f110222634626853d0ad918262f485ef09f213848df8d188ad72c3c4238af686030b8c1d283311f8506ae17183371ae50426196833114f9026e2e08a88807b00f43e9814517aa2e6471187910fda366419585b501360d6c1b2917b080635348bf800b001e36cc00688bf1bda284c4ae409b807a2e643e981451b3216d43f6832b07c2309c5a48e7901362bcc5aa8b19160e2ca456e853f05c61f0c46a8bab1bbe2fba04dc03d17321f4c5ea8791028a36642da87ed06560f843b78c27169239e4084835f081205ec04d8b0f15d22cf457e8b1f15a62a8429f812f85c63f5c6ef409b949e2d2473c812f108e2b8457f8af7138229245048b0315f22b2c54c86050e7a1b8c40883a7013504be4c489831142213c85d86a50a7e22040978ac9152e2f3c3718aea825f0b8c52d4109807a1f4c0a28d990b6a1fb41958c27169239e40848b3b161e2ba459e8afd167e44e458f8abb073e1cf429f805711022a844858983117e0da487588110ad60bf2084c03d17322f543c881451b3216d43b78c27169239e40848e79108e2bdc302812e8213262468f84090212220c0ca84c30a7a17ba097cae115fe2c0c1cf8d82821326244c5888312a6042429f8b2117be2c92084cb1117be2c5201ece83025e05148ec803d06560d941b3919b02122d0c59d8ae9168a2aec5508ad31c9e284c1fa8c6b1d41042678a9169239618148e8403d825e476420881450fea31048e78b4313a2286452c8b3b161e2ba459e8b451f762aec58f9139074a198429f8ec11102223c48c890b117e2e8c30586090b822a1487580bf0c7a3dfc1808aa103a6078447682d5049a214c074803d114606ac0844ba3957634945d151cf9882473c8cd4c41828a31028e7c1450fea04bc8ec85c523ba1f1c2f485e71a3e473c88385c123b627945168a6d16322d345b1907f158a2a3c56e8ec70cc242748efc3311841473e3fa91cf0b820b546ff8ce1087610e40b4819507ba1b041488244a3bb05143f651db8c0a45a28ecc145182e0d6c3e387f50bd2179c8ee91db23b1477606e916123b7409c26a84fb0a7613343d587b5055a1e7a06ec09f02ce03728ecd1610242424c0ca8434990f1b8c092472b85b21f043958312825f3a0c2f88c87025e0cac1ad836506ce466c8eb8d8d23a1475e59d8b0f168a2aec5508b3f15a64536371914c825f051409782d523ab054c8ec862282a7141c8ea412f828a1fb43eb85f10b8a04bc8e7919a825f05143f687c90f8e321c8e386230a0e13e427f85ef0f561ed4156879f00f2424c0a98011025d321e0a28c8705aa0d948eb91d982ee05c421d51d7989e188c8eac4ff0f69321e6c68c86a3a720e457a4c87828a321c8cd8d1f0be217148e7832b06ce47445a18b0f15d22aec58f8a85074a01a28e8cd1f22d2472c8e68fb31562344c6248a7aa3972d8c8e58b28a39f347c3fa85c1239e2d0c5878ae915762a8458f8a85074a46bc03451cf9a3e45a48e78fb3152e2ac46898a7b235e))) (q (ReplayFast.packedGroup 6 0x2c44160811b8fa63b9c826410b8f0e046c59e810b1b4a2d5c5e491989b4b191432387e9137a042e59e8b01021627164208b5682172c8c32386450fd22c0459e87d3162641341f08ad70216414c544411b8f0e271408d4c01880230024e2cbc90c4a27145728ae3223236944d08a7a9b4b3fc456449c98c8a191c4de8db2938b26845e48625138a27247204d4b9a4a2a424e4c9c919172cac58f8a3390722ca24e4c9c9150a2d0c56983a506fd272616e89c913ca29b45168b63151e3b1c56e880323bd272629f82dd0ffa247c41c89191d9d271631286450c8e26f400b8dc70582389c1bf83a517922fa24dec7d322e10b06005800f058124ce4038c2086870d0c53c48eb86d237f2160c00d130d046e3c3811b15ca2b8c5748ae105822ba44208af485831f4c32286471b6641341f08ac90216414c53d411b8f0e189417c893305823a0c67088eb19c21c2408d89bc91d723ac2f5c5eb165523ae74182dd0a7e23ac5848afd1412292453e8aff10063b0405f87c311022464464890b0b223f446458d2501d217c44768a33103123ae29f82dd073223641a18d1100d222fc2f8914911023b244018b5c91b32a144208a908583414c3c3903105ba24cc322864720be33843e982f9138a27245088b1f15f2005c540839905321e448268343034e34441f085dd117e32cc5678d4b164a2e0446c88eb1b4a1ee45f68377083a083c1298f350581271632386450e1214fc3e982dd05f21fb41b587d30fda0cac67089c51a960f848269180a0bf1f4c5a18b0716522fa43c8882f07c22b740859053151d3b9e3a7909a97672b2c6a78b02938b3b243a8878317420b443d64933a062189458c91b320a62c3c57b8a7f034e0d0c6708b11073228344e28b0b05ba1c244998acd0156182446688d3196632a44538fad05f6043c6c481d9008215245d949339406015c463873b1266205440b85f1174219741468ee699c31bf467050538e1217046cc50339e864552818c3d910163a0c3fe82dd0fa615ac80f853f1102242c45f9031205e1c242e087eaa0630be41cf82dd1a2241c4692502f950a211c53e502b8a921204486501f963e211c57c4fc392a621fa3c3c03d16a63f0c3c38bc90cc22d2c3348b5909ae42243c18cb09f8700f458b8af1028a1e1c59382a31f85331e29d8cc69fa30304303856e9f872d0416e853f16be42243fe83a50c0a44cc44091b91216260c45f845f15b634944088a8d0e763f0c5fb81d30d261ac45a54fc386560cbc55482d5109a1e1478481af08713dfe060856e8f0f00f45a08b05108e00f417c8b5f007a2bc46c28b0516822c5c3d387868f6f1b8c3db4baf85b62eba409c8131c59360637f8d8091c71bfc4714df5879637d2603c7db180d3cbe19180f301e241aa13dc6e304f53c56198902e9dbf201476f4a1f8dca287a64ec151193933be48b8cee858702141614eef87f63cba131c2ed04c50c7633f831c9027204c8154e8180be3a026fac05b1be9386e1768e1a9d870fec84642098dc6082274fc05f2179176e02f85da9cff15f48944e678cd2417a6f4c0151bd139463798ec29c33016c74f45b38aa216ca517c799145d090e16782429bdb1d9c7a74dc185ba407a66cc7fd19b1359e3398d669b771b843f14c138fba304a5b9c37516e51a9620886a483d719e40f54b6585f22d926b9c2ef206502de03d80b69a2b1f6472849df889a277a685c2951cfd341e1b18a669a0b03043038cf08a3319a43708eaf1dda1464699887917171dd410890868f0f00f45618b5316b219a440382dd164e14fc44188dd123e23348a488bf12160e645348a2913c22d9456d81bd07c60eb45f68d15184203c41bb8211041e18b432b825308c11786587884915ed135e3a784d68483025412e421fa2262b5a055cb0b15ee29fc0d58acc807b02ac01e81450482046c33a876882371d4440b8ec917420a1c5c58d8d051a213424e87ad0f0e0a448718d051c56170410f87eb0fea12f43e287c70f92046c091873703a2178405780349a0b3b243a88817174246c468f8d8d051a0a441cb85f11792342c6c18d071a0a470a685c7b51a160cac6834d0b8fea12d41264d07a366360c82991c510822be40348a7c848300f45e491b10156051412085c10fd61f143b48d8d137b38ac6838b490b821fd41958d1f2146342c4de8a4515da2b8c5028ae515c22bd4564862f07de3082685cd1f21462dcc5a48e2b0b821fac3fa91b31b060cac15e8d0710822c044e08a4914122be4565862f1841341e8eb8b3c8483363401e91b11a3e02ac5e481451b762dcc1208ce19a0e1d7c3b488150f8a2e843f5828d05221ed42548daa84832f248d887e1048217c430a8ba1185a205c1cb828d052235cc3d6884d0f3e0adc122832b2366360c6a590530a7e17ae57c8841163d090640a8d0b103230b43b287c70abe05a43f6847d0bd6116467085230a36090425d4dbb95d22b947d98ae115ea29ec6e08ac89ae7360c8e18d051ae6399c8294d8395762acc4208ac69ae746cc8e18d0520a6352c420853f163d02ae01e8bc923621e9c6c681450fa61fac3f6832b17aa2e6415c83e10fc2347c204819501561f2c29e87690b8236ec6a5cb491a962b345658aaf14f22b641cc8e189a972d246b98d4b1bda2be46c18a7c9a972adc53b8ac11a962eaa6f6cb490fe60e647778baf1bda) (q (ReplayFast.packedGroup 6 0x334c20984d4993b05442b080af1cde32726c3c0cb01ee02ba26ac1510ac20bb481190e10bde0e0426a8d869be31d846f8508780b607d45d35071878201840a48262a0bf14ec25d4fab8e0a0d7c72f4ef385da0f04779831303ea034c0304f9d8fa60e1c7118da5002d3db67e282709dcf1f4c1c38e231b4a371a701c7d31c05385637e811a9c070e1c7118f631b4b191c677c4071061312e3e983871c4633bc1608647173130566468c4b1829367e00c8f9d1e153506019802f0062345a517ca2f05ea054420f44dd89ba03f2517c79904d628bc34084dd0e7133be202915a86031f8401e830117972f2c738430186023a0a5f6c32d114231441d68bed064643fc2c74c8b8e1238525ffd15705f52fbe16d8ade86031f8401e87d3070e388c18086471dcd0c061c38b99080e0c045f444db89b644dc8ba49c990822c6a180c3871732101c38988471f710a8e07990fc8353409c21d410b8ffa200c5b1403d807a06a46d281a9007a042c5618b2715e20a8c5a983010cd22d643c184d722ba27143c2430195b62c5c5a08af105462f9c5af86050ffa14fc17188812372242c22f856f01622bc45f38b5f0ffa2c5c29f82e3123e23345a985310f8a1f241808625028a1ab435481f303ea1d8455490271176082c1898a8d06563502180c53f0bba2a341ac86ff1c061aa43b088ba85472b6c5a982a305c62d2c3308b170a7e2d045af87fd0c0a247c44088cd128a24dc485856f016214c43e387c906022aa4371820b0d7e1dbc8c98aa90f921f145a583591bea0c548b081d312ea321c5cb8b5886032c5c5a08b5f0c0a14fc17187fd1102242c2b780b106ae1c3416a90c30602475429d862517fd14c62988e231b3e3c2482645319062388c78443018a7e0b8c440890b0ade02c48dc845f123e24bc48c890d0bba3c2c23f8a8d01ca010c71084bb034206b6298865c835300f40858ac3035246c45af41a9807a434a08dc6751ed900f6085803d0236322c4e483010236042c0d48c8b1392197c01e86610cd233845f78b4d16b60d6c0d64bef8216046c0d48ce117de042c08d8c8b03523384330835b0f7e1ef401e85c51f561bf4835905f19de2c7a82fc03d0c4a26847e7883915a62a147278aa107ea0cec6c486c906413f3e56f8aad15223b3c105833b01de394a0d6c74f09ae1bf4354865508ee067481381ac991706a467091b119162bd4574883915e5351641c8b4e9917351467091b1191600f4312853f1f9e2d8c56e88030bba40c64d08a8e9f9f00f4312853f13421ff481888391f9d40c656f85dd15213f3e56985dd1509351667091b11c8133861ad8709122d097e2e08a86835300f45e48ac51bb6191432389bd1ec5046e0858d450216097c0d4810b02363384763d1b11d0533867418ce12305046e334803d0c4a191432390311d8e19a432f905f1f9e2c9408d8016a0bf198482f8b4c9f9f1f4c32f86fd13623f3c581811b0e253f3e3de865f1f9e046c56c878715153f3e71387871b8d3b1e32f91831582046c7b141a9821606a46a2cabf16022cf48d8884716a906a608581a904bf2ac45748ae12362211c57941a98216097c0d44bb3950e2b543c3cd890d9206aa12fc25f1d0646c46c145dd85c646846c4425f807a18943e986450c8e097c8d889b5147a27f455b8ab31a8a3d8c826879107c2177468f8aaf1582201c6a78c2114ee0cd47128a9284bf00f43e9862504be37743e990530e121fb41958bb3165227945368a2d160e2aac56e8a8f05c60f8c3c34bb38ffa407c817853f17661e0c41783e11d8e2bf4550812f15a53b1e3fe8847138228245248acb05c630825d9cbb3108e2b4c6a78b3e8f0f082c0778e551841097e55d8ab3108e2b120d4c10b156a15ac8d88b188217042c5a98787035219843348b5904be36945a58d9f138b1e64166874f1e6d097e0858b53035219a45ac86611696197c3c38d851b3e43543ab825f17423b220d4c10b16822bc458b8787138a06a46d2cb61054642120d4c2a31b3e0a6420882dd164e14fc5a98a290c4a2d7c1d287fd0c0a1dac44f890d1262262462688a7090620447e88d251e161cec56d90df01e614c40d4865c938b042c58b8b41164e2bc4582878716a636144238b5f1b3e2c1416e8a2914d22784312879115b62d941f18c21100e2d646a989638bba4132451c703073d0f6638588a2873f1fac15e87f485072c246888a9082171e1c0858283167a0e7c4e48b01206227121cfc2831f9e0c068cd86450c8e26f43f4428385f21984334839f07b227241418aeb15de2bcc37e830085071ef41cf83d90cc219a43128bc912c626846458bc905f2369437e828306022d8c5478add1d8e3624364872685072d6c1d28282a0d70d9416a88f70caa06744654da59f562d324b1cbc91c810f661cf86611d0633848da439f8cc21f4c3228647073e258c1ec49c997ce33945a449638c8e19143128bc9137a2724005800f002e00345f4906b12c60e941bf8e2687b3420c60082c0873f369432386450c4a40c41cf83d915e50e7e3e986690cc2197c1cf8f19169a2cec330884715fd41ae3e9800b001e003478c895ca0631f4c32f8ce116921e0c7648751219220ba1cfcee7073e40c4594439f85f20e7c141811b20bf2bfc4238b3aa0632c1c5478add07320dfa773c7131f72211c5f44da58c8e1914330865f2106) (ReplayFast.packedGroup 6 0x2f2c74146cf8a5214b436946cd9eda0e52311c2ad05521b52266c2af05661b5224bcabd08b32c8456a8727150d0f7e7098b0a86db2c6c6a58b2a860b09943aa873281fb078c5e580fd0f9619fc33d830502a221ec1ef85ef06da01ec266845887bf05441ef887a81fb078c37887d5092e33ec07e80790f161b322afc6cf0f5d137602e8758892f078c37887d5043603f43c58e030da617bc24b905481fb2f2c07e81e30faa1bc407f83fd1d051166311827102ee334a216c36713ad0f7e8a78db08437157c2b086ca81ff381c3608bdb0da903f60f187d50de22f2c87080ff0ab2390424d8e6f043603f207fcbcb21c2078c37887d5060a03fc3c58d6b0da6125c28e80751c3e3a0c3d9842b0fd90c1633e867f17cd03fe5e590e103c61bc43ea80ff04360bcc67d800d029e0e3c3f68367085a36d210dcbcb21c2078c37887d5060a1b2c2af84dd06da26cc2468e0681ff2f2c87081e30de21f5407e82f319f6086c0068781029e3f141c78395038603fc02e817708b103fe1ef8a2706c203fc0db819e944f322c62240fd979643840f186f10faa0c14365855f09ba3b9c22980fd0bde1e340a486d50c460aa428384ff0f5d1b2e01c803b0db113762f385e9029e381c229803a860b438426e83050f02313c3658a270292424462c4ee797960db40f186f10faa1b6436980390f1a297c2af8271029e3b9c72283909dcf0bb45f04ec381162a12745d07f16522b74547837f158939be179907c9c93003c0068a6e9c8319f433f8a6e939f2af416d8ad4860b438426e8305001e003401d9047139d37a62468de884371b5410d81c921423b3270acaf715f22bf45848ab3159629f4317837e9c0f1b6452f86d29c07149c29186d29ad71b5429586d886871a941a14d458cd21c7a350caf90d422b2a666c2f5199934763e487c504d631da68cc29303f9312e15e8ac698832c6c5958adf158e0dfc548408b85b6022a26ec4dd029e4384695807089bb01dc03c84dc81c70bd40a8800b015e1dec0b980e297cf25ac85a897697bf27745128a6510dd27564ea8a1d14ba21ba537c03b006e16b24c8c0431a0e092c4c881c11d160e3252dc33118c928ce110824a936701e403b814f00e203f413884f910d9204e409808c931f2ba46208afc83c736340f1496f908240fa430c67900dd1dee8a583928e5b1ed43d582ad05ad136e39e8ac0858315642d185a70582123c26d457586463b5488b44ef95d22c3c57e8a8515760e6468844db90c2135e2f78d1d0bd1114625e845117110fde19684ee860302fc4d942c18ab2168c2d3845310c217ba134c5b50765078e3f0803d03c63e740f18b1f06022cac5e48a3284133e6c69141e386021f8401e82c103c60bb472583b704120ffc64e8975071908260f1830106b61f8401e82ed076e0c4c7618e4b05820824134839313420372134ce4912e908261ad82ed076e0c4c72589a10e12037460b83930f8a1f1c104897483c70c045e487e1007a078c3e983ff189626f471188311c0636945f486251c4e3ee43028ff113423b9a0f1c3011792466c0f1830117920b043f0803d06ea39043fb8b490a7e09a455d89d114b22cec5a28b3f16862b4c3b882db12ce21fc3e18881119a24644a988c9121626845ef90eb150a13b419880ef1b12022c5d58e070542164c1d88fae84d314fc3fb8b4909ae181441c8ac715be0b6c440890b1342352a0f1c3011792078c8cd420997920b54385836520d6475426d90230bd2016c3aa83b9029e15d421d813114c606ca0f1c301179239041608301179210443f0803d0a7e09a455d872914322cec5a28b4315a6198416d891f110222b44668945126e078c5508e4f03be1b8c1978209140e08b4190877b07ee0b0a0f1cbc905aa1c2c1b2906b23aa1fb443d8d6b0f8e25bc811826d03c61d5474f42698a7e0b041808bc90fc200f41ba84d70c0a09a46a2872d0c5e2b1c5568adf03be0cbc16d8c4913422a42396c2690a7e376c41c89a117de3f3a134cbc905aa1c2c1b2906b0fda47546b587c50f8e136c81185e90eaa0ee40a7883904d1135e5628b4d13ca41fc4d08a6d15ba11c454744d5955a29bc548447185b614fc6c48919124232cc4498f1485830c043f0803d17ce0b0472583b706b607b40fa86fd00a6245c3e28ec309aa098c83881510ec233f435487ab08e201d43cf44d583ea07b426b8e150e9e1cb44c78a5b107225bc26a8fb894b725ac26a8268931f25dc26a8be885830c045f387e1007a1bf416087d307fe312c4de8e03122e388c4188da506ce18947138be91f72371c3028ff085830c045f387e1007a0b0452d8e410dfa14fc4c78b3d15762cfc5a18aa11c9e2b4c16d8967065e23346af80ef19362a124c7c98f234a263c29f86fd1cde376c41c82db16ba2ab44b3832f041623346af80ef19362a4252dc3010dfa2f9c8358c9b14b5263e29f87f716aa2b1483f8b5b15ba0b6c334889f114e362481842c18dfa2f9c33a84d71c2a1d3c2ba86ab1a3227c44d08df108da3d84669909d215e4234160898f130d42be7dc898f12dd423629f86750e9e1aac0e9908d0c0a20e45638aad15220b6c8e0509d97d225dc4c7c3fd131d346637e8d18a11b2b74737c83915bd361e16d8adc93ef0d9c4fb472d88e21cb48964c9d8fa6377264cc53f193113560a8856105da01e46c38c9d061e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102c0388437087205145a48831072e342c804829106561f143e487db0f6a074483d84ad04020d8c15d8ac316be2c9c5138a8d15b6350c40842bb87b61af483742b3918a3372137c47508f245145fa88c504dd049e06d847908be403c8a290d50aa6190432286471dfa049c73c815119a6099c68f87c90fb220a43088e9b0d360b4c1b887ad0e76342c144843708663a14195836310da3cc47ed8949232e0f6c8378ebd05660aea1b8c55301b611e40a88cd30f921a6c1338e9b0fb23bf40939145201e435468f86411cf2117c36f80a50e1a437439d828910da3a9c15d8fdb232e0f6c8378ebd056708047c98a1b126d05463238645228a403c0a890d484cf3bf40938e7f08ea11e48a2900f21aa154c2c084a9095e1eac3b687b2824f191c322847508d6451480790d51ec20acc5e2826700e625244b640dba01e451486a855301b617c43088e9b0c1a0b4c0939133104a39e468f895f0f121e3c0a28d3102f6100c41887c50fb6213c5a485df06e227845348b4115862bc45a58b5f164e289c5468adb16a60e94198881101de262446188a118a2220c5dc8fad054215221b8c127228a403c86a855301b6183430888252266257c3c78d31080620c474d82d30f121f6c0a287c5109e177c0a6904b16921f240bd876f1a3e39e47ed87a1232e0f6c83786e10b16342c80482910f6a12d435e83711d4e41ec21c8dbb2356068450f854a8d7b1b84123824d04020cac35f8c2f1b750536009814c8b1705ec21b84330342062c195837109ae088c2a5c43d0fc625cc4bc897b1966247c5c88ca92216152c70886bd0d7e445442884830b1621a45c78041021e28d22efd0d5035e10e41b1886d1e62177a4afc825228a403c86a91331962384c462c643028920968a2900f18564352093d145201e43543228647024e0546412879102a1049e06d82b30c8e19048a2900f21aa3a6c16986110aa6334c3ec8829024e435436f86ff0e1a177c4e9911a8bbf21b486a85bd0b0602c408f83970bbd21b65618af116962d7c51388c48bbf2d2468f8e791fb61e848cb83db1d4e1f8c4b98a1f196615ee17e8a92823f10dc08f84328567177c32386450c1a3a6c8a2900f21aa0ffc1dc886d1d722ec41598151929214c206dcd1b228a403c86a86450c8e036c2988cd30f22252206dc6470c8a05448a2900f21aa154c414857f0ac616f4872895f059a036c009857a99a7191c3229145201e4354298882f080225220a8d145201e43540a88c2b9856334a0a8d145201e43541ff86450c8e05442988dd91291054632285530f9215fc2b185bd1ed217b41c7895f02a236fa1b9c14d02ca0dcc21b472f93a610da268c4d1204e1cba268c53b09f613443da84bb05aa0112722c28b0f5d39064668d5e84df09bc5fa853919ba1eac3b6c2d30ed9387e02189e29c27154c8ae8db70c223a6c30682d319ba34c20a6c14d1a61383629185ee85831f6c2d782c089bb010c1234151802645140a88bc505ea10141c784e10a7613ec86f84dc975b1e24379861e918b2b6c5548bad16a5049e3d68d0b086610dc7428127023e160a22cc459157915262a481d91189350e0778d42906b2ca45478ac515ba0d2c41a436f86de0912701cb6516ce2b0a6dac707200d22ce87b88b314ed36c63768673109d148e291845309ad30461b18c109a37154c8248d1a9b4b07b474a4a2b834e0cdc328495f8c8e19144af800b145613826b5cb5b0cc62d326a5c48d08b91a6e32f869b1691116656a8da108b134b602284ba9457017423a8a2a9a5719f433f80729457154c2bf8a2b0ac5346e2a991430bd133ae335902a985730ac80790d522660ffc41988310f1e1f24706894899a7403c29887c922660ffc419878f1ce90b4616881ef0499099e179800d04ce427c1c6414d829a135a666c7931a35322e33e867f00e131663ec879d1059311668a90d4983713ec40d4bdb835e34b2513cb5916961cf45af43ab875621624ebc2190c3d26063e98d6492d71e245ea46f98df21fb24afc6450c8e003a462c7e501de23145c78d5e9057102441581950bde45ac26b47598fa62f54417864708111a868938aec876716ec1d946438c8a32ea31fc703183515ee2a99093138e15ec0d985ed086e419c27040db938e036a1bfc6f106fd166e70184531c0d10363508af687f3078c3ea806f1b4a01bc0f187d50de20e1c711837f8f123b3207ec36113ad038e0b681b480df078c07e806f0cfa19fc33d80e3029e06745f340e383c61bc4037867f0f9603f43ea837f1be6305c3f687eb07f2103431f859b01c5103632a8e5d043a3ba21fcc67f0cfa40d4675803917f10dfe5e581e30de201bc33d867f0cfa1f343e580fd0faa0fe40a8840d00f61e3472e877b0c861d6430f86c106fd1d662d08599015e0c343f8464389ba391473943f98cfe19f44b583f91301103620686cc86ff0abc666406f81fa18940f187d50eb21bc45e58c17144e190c03787cf0fda104c1b38397188231141bf8dda80df03f451381e30de21d64321906b033a053c03b87d500de1e04695895e80df078c3ac8a2700ee03f4321814f033a1bc48358bdb0faa01bc5f34c459d162c621bfce3f10722c7c569837f15092f9e03b807105ea1b325edc6f10faa005410e848d0db1289e0f186f10faa03f43678e07092619524d9c975072521ee10e86dc8eb3) (ReplayFast.packedGroup 6 0x25cc44089370a9241bc2b18aa10caf0cf437287e28a931b846dd812506560cf419f81d315422a1416a8a6689af0f6c8cb87a10eb2435426b8531108614fc5ad8ac50cd20ccc8a4890b12e21f8c3728aab05aa33744a4917b0a322a3c8b986571a9d14660d7916289af2c3c5a18b3f1576134429f8669074a0ccc8a489730fc622fc3728bf701162a840e98a8505aa341a25ad0dd21aa0ffc41888330f8e1f243c784b5029e25243c244b589ae1b320b2c26f0eb209d486a80db08021e441669133105e18943e481650a3212d401e87a1232e0f6c2a48531108614fc5ad86691a9e2a3c1ac86ff08662f448134549961e2cfc29f86691a9e2a1437f835917a20a543d6451982ca09bc86a84010f2220bc3e491330c4a0b3414c875904ea036c28c803d1cf2347c3d0919707b6152429888430a7e29b44f28b5b158a1bfc151866906662f443d68d4f0fc60a5454786e506c62aaa2a4cb0f13a2296459f8abb0a7e0a8c33483331a9e1f8c54286df0dca2f443d68aa106c60a5228cd0d50dfe0b345e887ad1ec244f442f877b036237fa0b2c26f21aa10043c8882f0f9244cc31282cd05321d6413a80db1692059425a803d1cf21e84837919707b60b8c37085190a62210c29f8c1514da2d6c8848883113e353c15188dd114e2a3c3f18f0b07360d6418d80f108661f941cb825906ed146637082e3161e274452c8b43167e14fc15188811a9e1f8c49b8a8506560cf40928aa103a6010c64f44b5876e2df4777843702920d64742416584de43542008791105e1f248998625059a0a643ac827501b612d401e919702ca146429844b58eb212d42a485308eb33f6c593454986ea2d2486a853f0a3227845348b5915b62d4c5af8a2716962b0c3fc82db08e22204546893710b62aa41b1870d1321146629f8b4920de465c1ed88430dc2350453689e516b62b1416d83330a3114c658b8843163112d659e8b0f1682274452c8b1f0e522b4c59d8abb205a0b6c1514275a1aa1f646228643127a14c4323894884df2f2406d826f03c6190c3e98bcb0de22ff44b587890c8e1d6441786c1055609d2137cbc904dd059655d833302c909be06d8bcb236212d449e803d028a2d9c13785490ed21e4480c426f9f6a2d240b2884915ee2c0c580826f15fd12d68d880db179618943228647109e1e44434803d117a41343e28d8122822d9c7da8b4902ca21b442490fb224a12d4581826f8a7e36ec1378970917b00f41f082ab10da1d7c79b486da2822d9c7da8d1f169205944248af7141227045818a49160224cc5654165967a2c3c59f8b3b157605944b88dba90d31914323884f0f22189468f80db0fb243c415a8d6710d22bdc57c8b0516062b8457f853f16ce198c137886c90d3036c3ec86450c8e213c3c890f1056a359c3128d1f10d2197c45e8849162e2d645938adb16962b0c57888070a7e1f0c88488c908fe280c30f86f5155122f668f8b0f16822c7c5748ad3167e2cec55d8165067214fc436c971061a1f8c23f86df0c3d21a63228647109e39448784519a05a25cc4bc8971195e310c6598b91192e34141cd8518909f1e1481c8fb890570ffc63c4829a1164482412caf916062eac3318fd68edb229c2c947638ec61eba3a9c6730dd21b4a35ec2ed06251a6e07d8ffa8c63263c59e41958ab206640ca8e0d117918b60058e4889af005426b45e7988632cc5ff856c8393072410e45df85aa162e5318d07038208822b1c2d506ae30dc4c682208aa719fc505454b83e61ac2142c28504e115268b691b10ed21f143e58831105620b2291c4830a45134659e866909a1001e019802f000e2842291c62d1eed134658f8ae915a614fc5f94165963e2ba459d853f02c912d66d08ad48817005c005800f001a36cc8b28f630a7e05944b443dd8e9e19d47e9439b8c623fe21b9c33916d10dc61cd8852861b201c331890c86131bac3398e06858f1e0c7e342c181b6078c33d87d30c8e191437b80fe854714fc4b98971123e325c3368f7705463c2a15dc85512b50ace6a9879912c50a5621984391ec2409c14a816f07b90a5e5fe82758c3e1294679426f95c2452455942678bba2a320e8cc850c3d0596331914880ff0e5c03f41518df6275a093cb0f19e22c7a06dd145201e154c06d878302a2049c5bf415181b61e0c8a2900f21aa1d4c89982cd080230040b287c50612423c0a841658ea61e0c2a982cd080205943d98611138e158c254858082cb313c03082c70f590546627910e81b74514807855321aa036c0a89133104a0594235847504de409c2f385ef0c223a6c16982b306e505968a28151104a39e480790d52266036c2a98cc516de257c160876f0f121e3c0a281651d36183416983c91a62100c418843708661f143e4818b06560d5c84385ef09ae011434d84c30a46005425d82750f460a5c0e981d116b22d2c5138adb16a62aa438e86e320c22f3a0e8ce791fb61e848cb83db20de3cc46dd8973143e32bc5538125155505960a28b6f198a154c6db85e70bd234240c584d082a3036c8a2900f21aa054466987c91052049c166816508ea099c81386111bca41120b2ccc516de3a1421b8439204e0c343068562824f191c3229145201e426206dd145201e43542a980db08f211ac23a81272266209473c826f0bce17bc2f886111d360b4c1598cb11a6205940a6876f0f12)) (q (ReplayFast.packedGroup 6 0x1f3c75b42c98f9a1f3c22e423f847e10ea160c11f079a0c3c08c85b70b7a17041b18043081e0b3c16480610852032c090809d126a0b442348d9d058212ec22a842f20ea100c21a442f86160b2a214c3cd006e0d8c0218cd51c4245f417881af058224d2207c11f079a0d8c021824b1f0e04b2168c3cd09fe140440d42c188d2003c244840e823f04642e0811f094e129416a90891baa04b208fc30f05a2047c03d82c0861f00dc1b180d303623882168c07705831c3410ac2d5025b0d8c2c5411f86c6010c08f80cb00161674164870d0496297c29d8868823f1c340218363042a00e61b1804305a201841b1804305aa14ec53184bb08d200e208cc03706c6010c09681191822032c0d78429085e0854218811f061e047c2178037182206bc0218363025a035c37d82c10432003c5c4430f8e1a35f425e84fd05a2018208fc70d006e30440218363025a032c21781af042a00ec246800f05920b2c125830f0d82047a218c5a50916432a0f7c1ef059e341a217c03700860d8c09680cb0e1a0d8c02182d50a72092c68384bf0382122401c4429808610a43868e98885300dc60881af00860d8c09680cb08460854868804306c600dc60881af042a108c214842e842b079410a800c885f010c1b18037025a032c06b86db0072304c3868d49171110a6211855b0b521f6c3eb8d550ca5108e327803d0ca906a6283861c82330d8c06981b1172900de3868036822700f46aa40f7818e1da42b740c78a8214fc58e409d83ca0bbc1e69072806f03dc01b83630086027403c80fb035e35240638113002a2f0a089c03706c602740d78b9501ee010c0cc82cb061e10d204ec0f7006e0d8c021809d172a108c3218c3f022632b42478e990a56040c00882f119aa0884125842910664222089c0370c86108c07b836300860b24683824b03ca10bc07c848b0b3e1684537409d81ee00dc1b1804301ae032c06981130352027408c84bd0916040a0d4c01503ca2634649800d0206123c5c44119813a11a48138061059e195a07bc03706c6010c37d8d3d043203dc65684910c8612fc25e80d701960274290846d08a232e408140f78df60d8c0218d3d006e03dc0cc81af00e22e5424680d3097e12f427e8117a04e45e4030403786c6010c21c86fb1a7a045c03c8431204e00dc316411780860d8c21c86fb0432045c2118119195a1244322902703520c6411a86d90f9a430a322c4390df6010c01b853484330864164824a8c5b03dc038848d20bd10c608b84390df6108c1b180431a7a046418c8645195a03dc0cc8071206a10c424682350db114d6248840f8a6a12ea01bc11708721e9c37d8363008634f408c8469006e0bc431683130df60edc16a824b0432103a434c4bb0ff314143d7443988721e9e1b181190e1a0b5466e8a6319be100c360443986c6045c2e0843906321b461e6908888730d8c2e081170b6e1e9c21c9089204e3354178810303322f6c11f86d08f4f1f343ce44398b8242240f287a7006e16dc08b836300860f3466a87cf020606645ed823f087241623d3c1170b820d8c178879d99aa42223b4ccab0be62cda368c1e502320d8c021902705aa195e519864580f601dc164824b0d8210c2321c36300862e5425f84bd036213f42ced02720a2018221cc363008610e407c848f091603ec01b8c95195910e61b1804305aa092c68381c1085f088403d80770c85108e1b1804318520d8c3e4831503ca45841db90c30f8a1f1c0218235084616743ec82190da24164217862d081f103c21c459d86c61f2418a823503ca1672211c3630f920c5411a81e522c2430c02181af084638ac322812d0b6e195c110807b056e1f7c3aac03d0c9e20ca32bc3630f92335471586478fb24222322c0430232191410c86d1026214d425f464584420adc5e84643893a004c081459d86c6010c5278129172a16743ef82210c83100421c442f86c6010c01b919f1c4210bc125462d81ee06bc71045df812e05845c345638e0616ec717454985ae0a9c155838c8a6331ac35444d78a822ce215ec35f158e0af43f540a38e1e0d7c05144d183c612d63ea8d648793080430f42c18ce61bbc1ae8e5f0f92381a159cacb15fe29f4171882485471d545f287ac85331bbc7e04297908a2c0a13aca7b01162ac20cad01d1b7505963a1874510e10516007800b001a25a206dc91f18a60c8201ec0db028a00f40f187d306061e4c160882c807b05140b2879922be00f20b2c14502ca43747cc4165828a1e9c322864719ca213a01ec0db028a01ec14c8a2f0f3205943ac90d504ea32c41668c01138a100401e86250f8a1f2483787a1232e0f6c37082e3032a14c4421853f182a29b4516826f158a0a5c19583591b76406c5474297828a10e4219816d079242c2137c53f066640b44b98971195e310c6598c971dda34147578523073621ba0cacb0f13a229645a18fbb054640b46dd8abb06560cf421c8aa102da1c346278f7a82cb051415987a6828b05142ac86410fb6370c41882b9032a388c316414581b605140f1864302ca0dfc323896a82cb43c43ce82b505561bc414b414584de1d6413a90d501b6059486e84b5028a00f473c919707b6135c268884316b619a48b389710a9241bc2b18657155515266dd832b067a0cfc55585df151d13463d0919705c60f6c73c8b0f16862cfc268853f0cd2) (q (ReplayFast.packedGroup 6 0xfc41f982e3192e303c7c08a1e807f25c45c0820b067a25e45c886e50d7e1efc1928321030a19ac3628205115e03bc07887e5171a00fc14d46ef801e003400586ef0e261fa43fc802717791fa60138785001a003c0058987129200f452b8541006a44c401387850dca1bbc389800f001a002c49188e9005624d47b18fb906921e543f185f312e6310c659875f1e863f4440b8397077a2f3449584e910123e5a377c0270822213a125c6ef0ce61b6210ac6611b150516013884e806b009c42780270f0a3ee401a883d207d00d67dc80270f0a0034007800b006a04c401e8a57042a1b7c16a824b048e0cac1ab836303a63d8c6e387950b4a05144c345a58be6150462442159c4e009c3c2800f001a002c10a87e30666169210ac131001a003c005803b042a1c9e5d687e88ca7003c006800b0f2a0b8c7b18c67125508563298dc70e1a0852329c971192e25cc6218e27007a295c7dc80270f0a0034007800b007632b46cb80170fb630344c38edb0b4b3d8c49a8948842b1acc10a437f8f9e21b20a2cc051291041e013881b0f09009e007800d0016009c08385a4804f389c00b8423004e1c4c0a29131066a3ee432985c11b8e03bc420903f007a1f4c1bf8a570fd2365c105892111aa01f419346539f721c2401387131b3225ba0a2c1450b4a005c3938e2b1b8d1696384800d001e002c01d8cad02622fe42da81e30b4a36643294727801a003c0058145130e3ee401387131c4e210481f803d193a295c0638f62828b3ee40138713201e25ba083c7d7118901fe16d87c32372232422f86b103a601fc40b4027804e363400b4027804e1f4c3848c171ec600f452b8e27001a003c005900f13423ee44c38dc7018f17cc3138ff0804f04c4007800d001600d406380271ec640fc49a8932818f1c2c62b4027804e40fc063806f14ae0034007800b130e389c4d08fb90ca6371c2f98029002e16d486540c79c4e44c4197800d001e002c01d80351b4e1f543f4820b0e1226842dd84bd0ac6371c22f895d03be1b8c0838f5e804f389c898903f001a003c005892b07ea031c0a288c51d7e005c6e3872701de234c453802712522f24499cbe9081720e47dc41459c4e003c005800d12560fd419782db05f21f5460287e917d2082c7e68321119a32cc5fb8a1305fa074c8b280b1197d031e81f800f0016003449588031c4e0fd4898832f05b623a40158987028a1f543eb87e903c6005c1058a57018e18e4190893319d6233462188f11d82416c7a185cf0cc219b42768ec4828b0034007800b130e24ac7139131065e0b6c17c803b028a0c243788d5b12ba1fb40ef83671b8e256c632840b117d0516006800f0016261c713903f07ea44c419782db05f21fa40f1820b14ae0c842a088cd1d82197c330866922ca051437e874f0fd61aac7d28530918b16c4462495b995a04c45fc493383c6295c006800f0016261c2f98fb8918b154466848bd8ac627ea436c3ff071d21a619e897e904b0d6c3fa481b907a3ee23fccc0512ed1e9e1af84b48b432c6c3028b6283371f742d0819b1c0d1da63eb8c328df3279c79e80fb20791b6e1e68c38881f2b7c5958a91081e2c22341cfd50b01195e26387730e3919561ab86828c9f295401e8a708c8b18bc3138adf0c8700f4568462d9b2e2a1a1cec25706ed0dc61ce83708b3f2d8c3158b3683572bf45698a8503562ba22c5c67f191634ac03a8ecc8abf3a245b1453587f207f2257c84715f5112e33e844b1fc910a678f83070de21f5460b84291d060bb473883c3102e30b4845816b136510a618386f10faa305c25780fd085246c425a8ea3065612fc2808b1f15fa2b4c3c38ae88a0312fc22e8501236e2bd2280cebb0a022b2c5848af905660b8c6ad847f1d21140675185eb0f0e13f64208ade897f2a44542884114f910a637887d5085112be763830e894f2c7c29f8b0e891b3cb401e830e891329f44128afe861f0c3c0638b0a88bb3c945b990ee88ab3a3456e44519d42410c19344399cca2d8a218cb2f166e1cf4599442f9aea2c72207c78715e90c1e3ea840f0ea61e24378830703da3bfc3af8429982e3a0a207c6730de20c1c0f686ad0faa12843f5430f818e37e2183c40f0ce61bc43ea8c6f0fda0c3c225845519da0c1c5f0440f8ce61bc43ea86cb05e23eac3f5830f09423b4c3ea86f10ce61b2c1788fab061e1fac60b84a5081e087463f8e82881f188c679430f8ce63f7c3a943098faa1d4c3c58308811f023c08842d195a6210456542cf8ffe200459942c1a1e60182121c32b096908fe3c38ade820f0b6c49b89411702218c4648d5f045e041c17f42199e2e2c5a0feccab166e2d0c2f98b1883df19c448f41738e4e3584515411f8faa1be208cc47f14d5045e0cd8422813b2c5c78b80c70add00e6021836304320b544d48d07026206bc01c8291087500e6021803705aa0d8c4d48d07042e00e40d780610a3210ec0cc8173025100e602e805f0a7607f423b885f0abe12ea01bc363008600dc187809d0df6086469e811700c20b544d48d07023204c40d78129019600e4246919e823314ec29a878b0ff1045e04e86fb03dd027618781190b7a0d8c021811f058212bc253823f0b3a01840658121048602748d68116847f0f341b1823f19aa45f41788935059213e460d423f8196027449a8121079a0d8c11f83110f9a) (ReplayFast.packedGroup 6 0x2b1c0518b1b0e1e16ec1cf40a38e1e01fc5638b450aca028c1b48365057a2b7c5488b090b6a02fc595817301de11746cf83f91d45028e2b284d10aca31a403f8ac7168a2ce475185f31c56183a03fc70f06be003c6348af51656047c71587f50fda2d5c5488adf0b761f1424681e301463a8c75d8b4f0cc2177200cc3f90c36003c2f887e904d20c3c059801915a638ac427401981660fe42f8861b001e1e543f48269061e1c2c1118e2b034a00645688aaf14f213f48c280bf0686069c485891518862384449892f0542044432e804107562b6200cc5f107f2186c00781a506ea1a9403f8b1d156e2a0476d82db017e069c48589150bd6238444988c9003204440de80e701d60a840208b2510ce201444a813f1f3d01fe1fc861b001e1a9418785f100fe29dc55c884101de365c0d38ac71232248462888f1112624c4087865d0542010456083ab90d6201448485cf09d6131c299407f87f2186c00786a5061e17c41ba87e105b63fc43f98a83146a27d4420860f05422a2c402807f150e198c44f8c4d114e3d0c1cd83aa80ff36043af865f00fd0eae4028663113e46e44408c4d1152119445f856f1fa23e7c8ab813f05f60eac44d42a18ea21e0c40b87ab0a763d620d2caf915662b2c7f88a7c81670fe42f8861b001e1e543f48269061e088c1ba8ab515ee2c3c5868acd016638943e989c881672c2c19682db161e29345068a7f0c1236240d3891912423144478889311aa24c4515810f034a0eb4150865d01660104433889510f204fc28685d090f719a459f486d995e310c8194869976a3fca427cabb163e3f9c5424829880e1014005481b8c96002a3f4c6250fd21f4c41688310572101c5e3800a8ff319a416d89128fd30fe475182698fae09a23cac3f90c360d941de8e2d0a0e18740b88c5a8f0b18440f1477f871e39f40b580608efb0b6c52d472796ae2c2456f8aad1bbe2bd2392ca9b16222c4c33086e30d2d19ae3358eea8e27100c20080348707155c2aa80710f9611e46da419ba0da066c1c146ef90f6002a36bc29303f11b2e3678e06884f19ec3c9842712c113ee33d84fb1ad21b5a342c2c9062116b63e483108b3b0ff41c642b19b260ac403ac3fd001501ce03983cd06ae0b546168c6302e2454a039c3cd06ae01d41e6835700e622c4283859d02e2318a039c073206e22c203ac2f119aa0c44067829300ea01822cdc4930b59063e3ea8c1680e7063c16085050a0e166c1ab8073042e079437a8c308b3703442ab858480e7166c038c07100e5166e0c785550582141427d867d1a950b061ab8e93204e0b020c7c7cd0f920bbc17886f50d9611ac37a87c905e20bbc3e686cb0f9e1a1460286f505aa1f2417882ef0f9a1b2c3e78357204e352c0c7859a80eb141c458407380ea01cc005418f8876063c14a46d78e4a1b4a342c4fb1a95194e7b083fd086d18fe1b38e088c1f1234595836d17263b3a280c78d0f16002a25fc67b0f161f646668c1f0a4a1b748108be28923124473d41318cf63ea2084cea5061e207c22e8da90fc23a8c09885eb236612fc16881090fe614045048a49160219846104501903e26ec46c44bf903e3a8c18786f10faa12d41958501097e2bf44dd8ad289bb1924325849302a2002a1b7c4dd06dd177e8018ae48a2f1e2479e44ab961200f457d4427924a1ce200bc64b0c92005a205c02f0062357c50042bb86c631d214ec705122d0a6e2b1863e851319d43ab827f902a1aa42818c6c82c334440458aca82af2284441866121d904c65908aff17662baa083d177105e14b4418410180f2055c080409f85da0f0c1c9826300b6017c144861d199d01be2bf85810a0a1b5a007c3c31032027c007803d0c1e01ba04fc3c3102e20642838c5f05da004401d8b9d00c2386c04f8e808077016c0ba89be801f0f0c40b88190a0e317c17689cb051232dc030882902ea070c4df400d8fae300460380270806192c5cc400b8262041c81f800d001e002c01d80170e4d051637390d680b30bfc17d816104fe109a00bc0270f0a00d43898017107e40fa01ac035001a003c005814512ee01647ff4035801e002c00680270f0a00d489886e5028a25dc49a8f6306921f8c4bc8b91002e12ac81f4059804e1e1401a91310dca002c007800d028a25dc49a8f6306921f8c4b88b81002e016481f4145802e102c81f405992fe0cf410580a680571efc16f82e110aa291c43e877d0d7d005e01a9131004e1e1437286b3001e0034005803d14ae1bbc02c87e312e600ac29e85470a82005c4c387db028a25244ed87d11a4e1a1202cc0352262009c87487848057009c3c2800f001a002c01a91310dca00ac4bc88690fc500ae007800d0016009c3c286ef12ba198401e8a5700b22fa43fd891f195e207c01a913111d200ac4578b910536321c7af897f0cc21b9419e820b179e0b9c172829d1982145c21f82bb0efd0a6e007800d0016009c3c286ef12ba198401e8a5700b22fa43fd891f195e00d48988a0718e6310c372892311d200ac0e981d70536261c7138145001e002c00682e312561e547b182d9007a194c1db8de285371fec2fd869f21ce15b423186930bbe204202cccb3195e003c006800b0dde25740138785006a44c414d8f6306921e540ef885b00b20bea14dc00f001a002c49a8144840b20144b24185867a25c45c0820b1d42)))) (q (q (ReplayFast.packedGroup 6 0x187a0ccc30f07c21dbc3c485011d460ff468f81b50ab6208c69c8995121e22848c284970113198c8c3403b8fd61fb419580e30ece32dc5d0823b0ea2342c2f88c2d0eca305c0078ddd1362022440f8d8d020e123401d84e30f9a1f3c17782f100e206642258d4a833306d45a48198836b403457788091665066616c87c3113e235462688a70c6242ec852905b037a117c23f82c8811310a48518b490b6a0222090c4d716350226751830f081e00ec16c889f0f86229c46a840d108218c201dd08b0076071c044410181c630b40ba8767196e08ec68587650f920404090803b06c20c4c0818015008a1f9c23e8f88824304043d980e30ece32dc5d087d7061e08ec3a887d31d461f543e48c2d02ea05c40b58d0b0be21d9439d8121033204ac03d852b071e0e4c7ad8271087600543f3847d096d04861878ea304762d24090410181c61d9c65b8ba104761d446168765020206d20dbc7ff0ee2208c82b8d44836b038c3b38cb717421f5c187823b0ea21f4c75187d516921f24616817502d6342c2f8873b0a7204840cc803b06c20c4c00a80450fce127425e41998fae0c3c3e98ea30faa1f24095838f07261dec1f0824f00160ff40cc84fd158d066616787d516921f4c0a68995132624ec441894f139e055c0cc82db10b62a520cccac11aae1c7a0abc7d5157e0b6c7bc414d8fa61f5c75187d5104605343b891ba829b2c0c4208b3e82572d248518d1f1106227c44087c3132a313445388bf11aa04ac4d0845d0d421c9c3188823108241e2095d0a3230a343c10f91110ab604a61fa90b2824317c400c8e2b00fe428c0818d1f1106227c4ca8c4d114e4614687821f07ea42cc888410386be0c4a080c7d7061e1f4c75187d516921f240ba817102d6342c2f8845f19ea12a429c84ad002600543fa803b1896040c080801907b204244914103886e268415883931a3e428c48991b9124904065a4836b0256039408181991d72347c22e90a302ae227c4408995114e22fc4118f3b0ee21a82071c23b102a205c1cb8177121205343e987d50fae038c002850300c22f347ac828705220a3468f845d0f6a1eb4426876f020245142bc857d1d46277c21587f50e6e0cac62584ad21461e7c411824700ee26541b581b5118622844f182f701ca15d2080c50303c61872071c14d0faa1f4c3e48909102a205c0bb821b00be13a45ec81530c26185c27f87ab055a11445fd800f0e5a0d7c3fa807f0202038c0db807902421e7c139831482031f4c5fd87d70faa1f243e391bb001e20543098ea51d462fec22e876f1046265430b830f047604042ef8f7516410406628890f06be003c5fd88150c2e184c1878ea317b2205c0bb85f10b22163c072847f1d6e04040588cf123650406156831504e6079411e879f00e204a408044518f561dbc3eb830f0fa63a8c1cb85f10476114471682d50af63a942b0457b934231022b0cd1f0fae1f542b08abf16262c8c7bc8b4714c228845528aed065e3cac1fa85e71a6d15862b08abd15462bac56a832f04160fd44678ea08ac3347c3eb8661113e220448f8c4d114e22fc4c988231eae46e4003802108c6158455b8a9d14a22b94567832f1e0e3d0c7a545619eee11fc4d08d2c88a305dc396801907ad086e0a68815102e05dc1cb8061082a2f347ac828d0435055e68f88c302ae1a82215c8e904421e7c00a8dcc84371eb43b78d1f0fa611743eb87d50f8e08ec10d861d1d4616ec3fa85830656312c0588ea51046265446188a1085638ac16882fd14ee2acc5258ab68857347c35082f7174a15ea17bcaaf15aa27fc54a421b8faa45140f1414d9212205440b81770fda1fac215832b00c210545e68f59051a1ed43d6884d0ede16d42e085bb094a1db40f18d5b0f1a1b640a682f70fa2086c4cf836a85ef072c17b414d840200f485180110ac2053410e845d0c4a01fc4118995114211441684909902a205c0bb87c50f961fac2158061082a3d6414687b50f5a21342dd8d35094a1db40f18d5b0a021e346458d6f029910ae3f6817700be054c30b84ff08561cb400c8ddd07ad08ee37e875f121224a43e287ed102a205c0bb828d0856018428184ff1b5608ec39649298ebe1bf413f492595c62c2c56690830bb9244e53f8a8b151219a48dc49098ebe1bf43da89131211248e5638a7715662ae45588ab7155e18e43c349138ebe1bf43da87c50fd6205440b815302ee018425482911b55242667e8c6c91d30adc15487ac91b31f4c60448c59062100c00548958dfe37c2320ce8f1d4e225455042cd859a190244ac84910862a64555886b879a205c36d8df51859219e553873d154511ce23986ae8eff141c685877e835320640d4881690c32adc754862f007a2b1a364c0ef067636243648ed48fe7067421147e98e0a31ba3cac0ef1b2e0cec1058e528edb205476e88168d4b19e40fb460985de0bc403840cf819e01c22f5cdbd10c114b629684228a631f1429845ab8d92365a1b0c3610b55174633a874f1db10bd617a80708abb1db444f455b8c1e2b1a27ecb4f16ae2b7c556832f09f90dbe386836e89fb0b6c42d8c7b174913ae176839289a30b8c7eb8ea0875b2cb441c8b388757151c2a08b2918762c621a1c55d0ab601c2150c82d105e37640ce800a837b163c2c986271ae905ce7ac86171ce102ce2df8ed6814717cc59c407f80fe) (q (ReplayFast.packedGroup 6 0x1c20aac55700e1024604880708027004c0aa401180220562254c01102a906164048184893b18ec0798f0a89332cdc5a186271651125e3e9801719de009a244c7d3180220b441887970806009a23ecb43160e069c547445da0d22c4a22ccb6315e62b745948aab0d922a3a228c5a116890bd63028d228217042c72c8af285e70bcc17a444f8dce3542213c67b13e6109a225c3cd00e6205a21dc2db0cc20cbc3718864885f082c19786e31f1d10ae09d886e884b174c2e7815d08822e1a1e2c425078a2e1465b8814884b206430c8b9c881f0b6c0ef8f2887fb0ffc21a43f78faa3e0a07cc0f9206903fe0ce80fe87a32cf479c8b44879316ec28942b38f9a3064159436d950a0cc456942f795a6191456742f18faa37cc01e82d180323a0a167ca7b156244647d9820882d30bbc0b442b38cfa19fc03842b1856200f400c87f68563006410d411f86d2047a154cb25151616ac8c34275973232ec62c84070015086e735821b16b5097e41c8aa0847f0b4c1438f02847b19243c78dc284772a3c6918b188437201459b421785b616920f3c78f0e25028e0518b1a837b2b7c58d8b39152204845ae8ac70be61fe20dbc217182505a617884991fc9055e2638f48829b0c0c666812b833a041c211410985ba227a081c831178e101c1b0410187c6134200cc7090031038e59885411625036e02f805b0c3a44fa057cb2b0a8e2ce204dcb49036a247a044caf5152208fc584403b80f201dc3cf4019807600647f180890fda038c616881907a21fac2e0836a811300ec0718c2d0032206449c83d11fc639c43a8823b0f8e3bec68f87d516921f4c22e90a30fae078c18788830f86265446a814d0e4d00ee0718c2d0032206449c83d11fc639c43a8823b1a3e00ec3e987d50fae428c22e8b490112078c18780da81131f1c77d403b8766022429e80e3185a006440c83d11ce200ec3a88e251fc605a43b2823b0136363408440ab815e01c204dc1e30bda17a429284e10cfa35fa044c0e3185a006440c83d11ce200ec22e875121461fb41958e250fd63f8c68f8397047616d42dd807f1c2a0b4404488bf108213ba044cd1f17022204044845880771fb41958e2500323f8c73880e3185a20641e883970ea21cec807881f1b1a123401e81b5020e347c11d836106be1dbc3c48b490f86227c46488d5114e0404055803b07c2079c41881610c4a2adc6c48aae8077347c0da87c3119213bc46a803b013617cc55c8ad1085e0fda080cac904ea2b8a04dc2b315c100ee68f81b50f86232427788930cb6227c4538c4d11aa220c4a88931124e0bdc8c281bd064616341b6401981c61d9c65b81010f4a00ec3e98d8d105e20b41af87ed084a0aac21182d70032041a01dc10101c630b40ba8767196e2e8411d87511a16363404d801905aa040c01d8e250211040e00c845d036a0c3c11d87c90faa040c5a48d1f01b7220c4ca814d00fd026e11d80e30ea21d9c5d08d8d196e04043d487a5185a05d40b58d0b0eca1cec06d809b1c9a3a5c1ad803b0fce0b5c03d8d7c81373a8c18785f102ae026c3f581b70255026e10d8b49061e08f45638b3916ba201404d423d96920c3c167891f128a026c55e8ac115262afc55786e31ae1026e04d8b110412097a04dc87f1776026c5b587248137227c626887f1776349411e885b013508f62e08a7484372cac55b8b0b153a2c845918acf229a2c920dbcb490c9a3a8c18785f10f923ae42a4877b072610941fe82710fea002c00a84e50a5e170423f82b1059e243417b415785b2347c4e783750a920e3c1c983e1084a093c3f687f502ae170415881b713ba299456c8ac1167e2c9454584711629036e11d80e30ea21d9c5d08d8d1d4632dc18781010f4a30b40ba816b0be21f5425a8bfd0852036c16b82ab05520a9c311861f13d6197c3e587cd0cfa162c23f81b5015e366c072821b2276163c4908893231a0b746c1421b8aba0bda06dc32b0faa3a8c187842506ce204c68f81b505ee086c06d8b4f047a2c6a10dcaaf15aa3c6c56c821b1599036e68f83c91b1224644908c43123e23541ec8d251eae036a1eccf4115790f2653d8a8715160fd4331830d09a211fc1e442f7956e2c2c5408f1d0411066630f86d3039a0872080c0e30ece32dc5d0823b02021fac01d81991c4a00646f982f70b6a04261878ea31246042420742f781c61d443b38ba1196e08ec0cc8019036a040401d87ed1a3e37cc712832b0be21cec40f8d8d05ee12341b0835f0ede1e245a4891f0f8621fc441889f111e233448c892f119222e44a98927189a196c277918506da18944308b9907c20c8c2449187085e410c38e85cd16d90db60da840d1a1e4444112871f005e10bc67b8087010619721afc82f033a20b20ccc10100761fb407181991b1a0bdc829835f06c3002c211879117a90d7e61681711a160dac201843685ef23dc5e3419981c60664080803b0ea208ec5a487eb0fda1d9c65b8c2d02e22e8468585f10eca1cec2da85c1061e3a8c158804506d604ac1678437227a194c1f0800b0a721ecc3b7852b1a7212ec16c8d29089e33d2158cac7155a2d3c5ab914706d90ab657a82dd158d091e0ce882e847b13545634199820200ec3f6832b0fd6038c61681710ece32dc5d0823b0ea2342c2f88f1306d610dc2da81988437198c104419983321ecc2528e7b1ba6) (ReplayFast.packedGroup 6 0x193c2a0868914ba144452e8541123e27b4033806500c6012c4d280470092310c3748a3f0cd608143368f430e9621544ab45118f3e29a43fe82dd18e61db441b864f0a82247c32f83a510221cec354845f0a211e7e621879f14aa150452c82f5108e28d44d08a488f3f1714327883914b11db63028a588ccf0cbc520461786662902288cc430ada20dc2a0864e889300f450a444388863c82222c4450b9e3ddc27684490a22119c47984868b37358c6af458f9cae01c228acc81001d12160078aad06922d821d7c7dd0b35060e24285110a2a173a0afc66705d22202085c85910e2226c42a8441030503360668582814736e41fc810a81131c0c3a786750d561aa44f8847708da149a028c84f161d003e0078051158e0b4402ac30700321c0c5a2835b182e26846c688bd0f8a1f2456f8a9116562c6c0f1889501de2ce4813800921b22464058858e80a300645b18aad00a22c2402a89a11b1a16ec56f91af15222cac58d845105b602fc7f88f2b1d460e9430b405180320eba007c00f158e01442dd80558e120e7a028cb4f01122d5c3308aad0dc6003c56381df168a29c44f48a311636078c59c80a302420b4400c8b6313422a441a380511db60b8416f89851222245423284631776232442a8a0700aa21c2044c2d11e3e26843ea8aad169e003c56381df168a2a441a380191b4e2d8c58d848d17de0142007c0890faa1bdc78f8c17011203f400791b1114902be6f486088113057c168400f96562c245a28ea3015e211c044800f16c5057e6c689a106b62d3c5ab8661155a1b8c5488adf0676082c0af85bb0239057e59580ef168a0d6c5ab8b1b091a078c0518d171d46057c72a87379886247c2ee872b076e0b3a1a6c1a7069a043a076c0ed15bd1c9e14387348e4b0cbc7d091031749149e39987370a4e137a076c2db110103a607680e916f11b2e47a84668d731f545ea80ff1c69156e58f8ad3165a2aec2ad8a848d4314a45ea455786ce155a33ec4dd16f515f61ad89168ab7151c19882db1fd112ae3c0873287a71b941028d6c8483189c31784aa818b0314000824083d732dc1e98619196e320c0fa81eb062e1f34239860883d732dc0fa8619190615f435781eb0ab519663ed8dc3105e101426d465790922aca30bc3f9059d17b68d78f6514ed177e5498a9f1536290c53a45cd96662c545458ac1154e0d1c52145a3950602fc58645a18416332c363458d841604022c5c83915a510c621886168af7151c31d80ed0b2105563ed84db02aa1a6c0054497870e08f424b44db8c92206a218c80b0862173451344398a8e2dd2218c58d101610c441c900f087110c64d0857b0e1210c222ac7d3137a08f472d802688631684405858b03c610c42a0880f101a163441c84390fa6305c26d8d23122a232404584548b17202c2c587890b45162e2c585df0b19162e4058657144e1bc439d87ab0b1a09d42c582ce84eb1f5413a851f0541162e4058657144e1bc43ea858b09b6305c2f6465790161732329c53900151936155800a8c8b1404360861e8b4b1eb4426879e8b171c2442390cf1016194c2c582f90cae15ec2ef803d0fa610c432285a51876193232bc80b0b460d9c48b45df9016177a329c80b0bbe1f4c4238df3219d193652185a08c8b16342fa84db074a0b7430b89a11b4e15ec03485a08c2f16342f6c847219d177e41c8438811f02fc04745a3887220e42c641ef85ca07ba07cc7dd0bbe41b42d180fb01f21b2a2efc7dd0f962dc41a145ab8a021eba2c6c5ab1675162e2c6858b10cd173683788430b571cf459f45a5964a1cf459045a1962a1cf4588458d9556162e2c6858b08aa0cf44d08a268b1f310c07b458d8b1e2aac2c68b068b1f219c2c7858d15fd163e433873d1606163619a845489b7136c55e458b88aa162c555833b151d162e433833b0af72a2c39e8a868af30b8c19e844e8ac31bcc29c87aa89cb1bd47bd44e38a4a1fca167c4e509c60b3c378857b15c615e43ea8c170a262ac43fa8c1d1a260d9c53d8ac90efa231c6268f1f1a4a2b92271c58b0af616d47d985790b8229ec57182cf0de21f542718ae1182e2ac46918915119237cc2b08ac88b1715ec2da8fb30af2170453d8ae915c60b3c37887d509c62b8460b8ab11a462454449890b192e02fc57283f71592343c19586590ca115ee5cf82ce8af32ba400c8af30bea2b9c01e91d28a5f07040fb42cf859e268427242cf9b1a2b242bc8ae314f62ba40f18ae700322bcc2fd82cf0a5e1c0c5728ff1108e2ac45708c1710721f4c57a457985360b3a2adc67700e10b3e2ad900f059d15d63848824859f0b3c2adc55b15e91586689877c8ab72ba441c855a859f2bb45758661003213946bd85c10b6a15243e98ae30e12305c68f82ce8ab7006457945578b7e1fc22aac7bf0d720c92295c1d909de3eda0dac52b03691526579810b007a328a299c467120e14ca297cae90c4e363457244f389e615b2295c03d214513f617080b905fd13be3dc87bd0f8215a2272cae109c70064579884715d1135e2d78d78873b0b8c42a885110fa418c1ce408f811e15ba212c01d084903de2b280f689ab323475841298ffe04a2213c793084d12b633486568853052c5f341598f4e10a20aac5511ab103462aa815480e303440384147828e01c20a5c14b00e103260648070819b033403840cb8196))) (q (ReplayFast.packedGroup 6 0x2ec59f86750f060af4399824f06ee0f841fb910c817706ec65983a505ba009c0598b41023e2a841a482fd17ee075447d880b21aa031459d812113a2286401e82f10a2223c446d8c730ffa28ec14188110e860584765891f1b8214f42a085470a9e1c64587875903b6175405d8625150a44cc0aa428393a2286428888db05ba17fc30088711dfe0dac4b38b3c837702cc08f8aa11966009c5a0834917ee075447d80c51676274450c803d05e2202c28888f111b631cc3fe83a505ba1cec3a7885f102239a40ad85ff147621c4765836b06f237044b3891f07c20f6c38d8e170c4a176208fc02701662d040628b3b13a2286401e82f11016435428888db196631cc3fe83a505ba1c0416a811f07c2100c2008fa119b2465c7dc813b027a0ccc285884d17ee1cec3a781bb102239a451d839c823f202c01390d5018a02cc59d8cb31682048401e8c730ffa0e9416e82f9023e0bf405882830e7620442f881fd08f20e0c2c2428385aa1c047bd884d06da1e447dc8b0f0a322efa090c3a51016074c14140b3804e00f4178880b21aa031463987fd074a0be442185f51696204439d80b302422d6433a87830e6627c40c9c7011ef5048663983a50ffa009c01e82f10bea2044421880b21aa0b743a187450a62009c01e82f105ba142c09083e108b9048601389e11452144446d8fa119b2095c09c842a816731cc1d287fd004e00f417885f510221cec062884316962784514880b21aa144446d82dd01662d643a185310a1604841f08fa119b2095c09c813b032504863c788330c923bfc593812116a514c6784845d98f214c45a9845d106114c663c8b530a621e447308121164d14c663c8b53105e11760908d90816731cc1d287fd004e00f417885f510221cec06288431696202c86a867501661e0c886873107ef14944ef86ae86db1c047a8416191b628ec38b816086d717244ac81bb1b81031601e8027018a0bc659a884316590316343802711e2236c63987fd074a202c16e90d5018a210c2fa88110e7610c43c182bd098602cc4178e631bc23642059c2dd074a1ff446d8783057a00f401383e11e123e8411e84d9099e093c05987c50a4d0af639a8731049e1f146978376818b202c0138cb3074a2d0406281e105072ee408fc333232d031663983a50ffa0a0c40885ff0c02274450c803d0a22253c16e8871018a39a4331891f0b8e256412c8720818b274463983a50ffa0a0c40885ff0c021444438888710ea22dc69985fb004e2d0450c880b11b632cc16e8711232e0ccc5fb82fd03b203144ac8fad023d0a0e405802721aa32cc5a0916f15421a1c39d84310f0609763868f7a82c33b2c1bd41218a8e259a013c027201e003208fcfd9123d02ce141882c804f047c006c0b3001a009c048c00f0e160af43fa402784ba024446d8c730ffa0e9440587d303fa204439d8431184e1e0c41783e1033a3e8412787330e6a1a04292802709be13d484b400d84ba02440598c7318861ff41d2880b06ea04843e981fd10221cec21881610ad6309c3c1800d205220bc211851f0a4a3d3c6ca4161988602cc048825d024231cc1d287fd101607f4408843119660b74178800d0b72058481742f1874a02cc0488c4304ba048440581fd18e61ff4408873b08621f4c46d8c270f060a0e41783e1033a3e84211824f0a4a1cd2090cb39163604842fd8d2305050976059803d001e0bc412e42838b822a4212ec03d03c6047e0598b45001e211c1e48b08812302cc048803d001e0db465983a505ba16ec0f18b1b023e3204141409186da02cc3f08cb30ffa0e9416e83f70fa602445968ad1108e2bec62a8a9f0dfa0cbc48b82fd06ce269c2d140ff8d9e03fa048c36d101602442dd81fc812332cc1b683a50ffa02cc1fb8c7310221cec04886fd122e1aac1958fa68123117463983a50ffa2044059836d07ee1f4c343851119660b7417c865f0ce619dc33c8675012214c40718c2317ee074c1b5845504ba247c2a3848d1ea6284454e8b251a7e3c021b5c36b1e1d14c62df85b9091a247a22ecc73074a1ff4408873b01660db41fb87d319660b743828dfd18aa23ac195902f17ee05840e9856b0d5616c432f891f0a8e407a1fbcc731016003c382855f10223a0c39d83ad85aa14c46f9436d8166228a12ec66b14762d1c2e88b5081c70be42f68f5c8167038c41d8cb3074a20e457e825d16760eb45dc8f4715421c2c059836c875b077c1e48aa084bb0a6c071ccb3074a038c0f190251c76097441c8b3b07ee2b4c1b38ec284bb32cc07181e3204a20e43ea84b51be60cac5098aa081c7038c41d881f18e61ff41d2880b03fa0eb440888391c7e28644e8854104ba2cec339845c81c7207c1d680e31c7620ec2a08ec10cbe11761d285410bf6117457f8cb315aa022c4d08a8688bb31cc1d287fd10221cec62186fd1b8a1aa2071cc730ffa0e9440587a913b22c4c5108b3108ba038c408825d8e7a1d1c3a4851111b632cc3fe83a505ba3b047db86650d163b2c12e8f4510e51ea640f87fd05ba198448f83ad0a8238fa255c67b09551446288879f94921db64238a588a231444526874b14d202040418cb30eda2fdc1e48a3903be297437e8c3b016629045288a350f3e03bc6b1911c8f3f403c538476d948226841988a348e97210c52c451198e61ff41d282dd0eda20443cf8a69106e) (q (ReplayFast.packedGroup 6 0x18c00c8d27162e2f240258541077a2bc416e83971006220445f8f7105f5018e00c8d030cc2198c5a98b590de61d447bd81bc8097006459a40498cf61e4c3ea86d30d421ae2020cdf315f9006e023801b1f0a0102023c04714d20d040238a69010228e43b68a4906ca1c2c52c8839122e29c2023c0811472019c03280630096011c02480830152275404386df0dc2298452c83ad109229c452487890fb224f463c82d506be23dc360408783aa02a4041808114720b540438a710c9e00f452c8843026229b452680db010a15042f98a3d0d461c3451a8ff51a0d021e0a48a4501060804520808713de029a0a4c3c5010620ac86283ff007a2964421813114da39c41de88170a0e27ac30e40a994b2020451c87011092210c5248a6d01520b543af8153179a205a098c849108629246028a6c810729641d6864f010e020451c8849108629245368085180a05540418a3c824b1c1c0f983110f9a32843044111877a1f24046877f102d034e0a38060815b2f647ac4083810628d2054c8431f4629b2047c9731b75021e0438a4906722902043c0870c2e28f2043ca59010228e4042884314d902161e680ad18c502060478a6900c601940248067008e012c0438a3f0dca02140408a41067a082c6058230811f02a41a040838102020c52685410be6023a054c76d149202a451e806300ca012403380470096021c51f8081010626846c68a35235e294452080ef0416166a054c76d14921c242be839f14b1021e0698a3d01520124033804b00ca011c031813117be088c0438a690222275416b8a6d06da07140fd4111810e29a4088875f052d044637480d3010e29a405487cd04463bfc0e281f700be1d2c6368a6c810f034c00c808681a7034c15381d501a6088c3a5886b14d9034e15e8a69022228d409880a905da06d406982d90092019c0258065008e018c5ef8223029229b47f0879b1fc629345d087e314aa25ec2a08ca9089e04943748a5c824b29043e487cd0102020c0b4822b14a1044605482230dbe02ba069c161048629a2054c0490096018c0328067008e02a44ea811114d21b9c0698a3d06920d3c7c640d3824a29b4024804b00c601940338047015227540888a690dce0a0c0e9836b031e29245e483cd06560d4c66a8a3501ae034c0d441258092012c031806500ce011c05489d5022229a4373828303a604c45ef81251282218c0b0823282230204041824314b20bd44478f13173e28d45268111017e05e217acc43003229b46c68f13173e294451a8a4d0a7e0bd40bcc2bd1479021e0438a6c81530a0c339822302f20c2453480a90fb20fda054c223050605e437686731cf61b643c680a886131bb433987d506121b6403b80a882f319cc0bc87d50fb229a41fbca71106e360453641798dda0a0c339822302f229a400c830714b229b41fb86d51dc60704353849f1c8a07da1fbc789073f20e453841798ce60a0c44a86ed04461d2c536875f0d52127c1cf83f702f201821fbc05b03ee070463f83c594e20eb641e8a58873f1d7c471881685af0d240ef86e7028a32f4119428385ae29a414b8283147a0b5c534836d86920124033804b00ca011c0318bd313aa077c373836b84660d3e457897905450b5e16b8341803229b216bc283010f28f43b68a490106021c52c883914e2193c3c4882b0bea291452084b5004e0d9c48c892f0cba28d46cb86251b862942141c28314d20af63ea80190de2305c3cf8a6c854f03f4534428385060a5e3a58a6c85070a0c058808101060a5c0c78a49079a0c441ac8a350222223c6548c4312f60a8c52e8673237a29541538a4d0fc6150436f8f32854f03640f58f6685471b9c3f1429786560d3c18883cd14910a0e0c78a490e96402c53641d59492063e4248a5882631bcc0ea818f026108ae077810e831f29b43cf818f02931d2c53441318292075453682970de619ec1118131099a07220a4c781147a075453686f30cf6019c03280630096011c024828313aa0a9c0a482bd0456080415142bd872e021404188ad115e14444778a4518ee2e5c1f083bb14920d0420e42a78092012c031806500ce011c379828313aa075453687c91ab604c45f1845304020bcc1158a45004e22b20a4c0490096018c0328067008e1bcc14189d50f0228f40ea8a6d0cf60a9c100822b115a23c42888a4507262f8c09984c30e66313c15e81490fb21f7452a8db914e229442a386390bb10af6627814909f508ae0ef80850102199c11542a78de6075453682a382620a5e3ea87d914d220dc53842838e9e12aa0eac6f3044606f633d87810ea21ccc39887ad0f560a8c15384f505ae06ee5e68e4682c30cf452040ed88d6160a048c67b1e2101fe1ab8cda801f003c0484055878a37aa007c5bb05a2003c03f80a316c6170454885b5091a2c6c5a28055169e058456382f5121614542468b570cc203b20b0c00f06ca01fc22880a3152212345958b1b168a14545ab81e315be198459c8ea31b2e177448c8af51886247c1db872a80ab003c03f8b6302c20154563416190160be4382839f168a3a0c0b085150e9e2d5c2dd8e2b03c606f20b0c80b0e0a0eb4741415586c60b5453140278166009c840411f823e28a2090ca2913c22de208fc8451411031614b8b58817719d45cd40b3807a009c46d8cb30ffa0e9416e80c501662d0459d81210376) (ReplayFast.packedGroup 6 0xb643d083b707fe20bc1c689750b5900b60238007006e063c7ed81fd06b21bfc01683db0dca31f40de8b37022606140d341bd808e001c7ed81fd0fc20bc44218185024e069e3d080b1076e1af20a9c03702a5066e06d803712e6054e0a987e30dfe00b41ed86e5031f043c5554153a0de1f8c1518f23021f210c5504033807a00dc1ac85bd01ae44bc0198315021e335481384750b06161c3e5853d01a2342c27c8d73038209cc3d08c7f05c63cc404d8d6c82931f848448bc90fc205240a99089006e1b6c6fa81a882c31f8484441538fc21b420a4c3590fc216f406b80330f39050e2de810e82272ca41a28b18821f00cc6f240fd806e21aa06dc0db067a03b601b886b232d036e01b8640806718243e780d701d900be39d84c30e69001e0198a29000e00bc5164031a266002a017c8431431001e0178a09180a001a017c03302c1001e0198a29000e0524518402d8ce602bc44a90871175001e50c80071422036c510802d143a19cc28b402d941a00cc514810f13f2280419e811313fa03f401e8a150a8200c4016802f05461b9c4b9897118c2310c5c081d30ade0c9405882e3140a23fc0a14113821e27e40198a290692102c50c810f13f200cc5148349141a23544be88cd1886001c508803d142a150406d8a210be63b6c151856d13ea287422f85b70151043e0038a11141a00cc51480db144200c4016802f021e27f407c8a0113ea43dc0c7410f9432036c510803314522124504844b028503e637d84930b6e03e207ec03d142a17cc50c4007941a00cc5148a01000e0cfc19c8333067a27d450489fd006e27e2003c589000e248446a80db144200c401789ab064d00ce50c8033192e044c0a98a10806703f4504890b01b6288437b8a19006600f42be8a1513fa2e7c5068edb085a27d2019c0fd1412036c51086f70faa00cc60b89fc8067044c5088a19146218bc07e8a0901b6288437b87d50066043c5068f77124223540cd87ec821f044c5088a19146218bc06d8a210dee1f5401880330aae06f44fa40fd911a044c50880db144200c40178a011432043c4fa80fd13fa0b6c196832511a6229c0a9c02f00661654004862f02a5043e016802f034e0cdc08741bd912228020a9c4491461044e06d8f1f1441036e0a980db1422044c0de8a1d0dc609a44fc41bd81b628440508152831f0b6c180411381b628440a981130cc2028450e4179905e370c84d84da8227054c06d8a11006200b488a894b10c605e450e818f037a27e40898f9120ca0d1c504863f13e906f60c79115129623540a980db142231a40cdc32b0815063e06d8a1102a609a44fe9115129627e450080db1422054c3b489f511aa218c018802d005e0cec1928327045e0b8c0e9819a82f3252c46a886301b628440a987d7006200b4017817913fa1fa44fc818f045e074c5008325064e0b8c0cdc2cf1c9628241f784971461063e06d8a1102a61da44fa87d70fd227e419d8a0082f3252c46a80db1422054c3eb8a0108160cac1978dfd13f105860b08a2882a728a40a98a0902c3212450c415381b628440a48a310fb6054c0b08169a2e2136a0b0c0db1422052451887db1061054e06d8a11029228c43ed8dd70e25050e4218a2c82631f6c3c18c070e2620ba092c357024a1c040f990270ec238ca08fc5af1ef9036e0a18a150a8e00bc019811f02c2165c49088d5112624646218131146228643e980db005a054c4fc9053201e27d45068edb069a27f42be8a0882a71fb41958c6f081627f208fc143142a151c7c5815314521b8450e8143142a1b944fc8169145a05e43a78a250ec2151c48c820505b2047c0c789fc823f07cc7828357023d05e60b48a2d02a61b8450e86e513f204c45188143142a036c0bc8a0d19923d4432f81f313fa066c2a38f8a8337050c50a8169145a1fec2a38919123e063e16d8a0082f3162400385fb1232310c6a3845f0d6207cc4fe88451a4a009c50489f5140a3dec16a83ff02aa1e3c28c8a5e82d3054c3708a1d0dca27e40988a3101b6162401880330ebe20546c0865f0f8a05a45068007123a2e44363876f105a3b8441787ad06be147c32641699ea207c465b413182a6050c50a8547006200bc01986390b2e24745c88ca5144a04c451486e1143a20dc0328a2c82a7050c50a8547006200bc0198153145a05842cb8919123a23c45c88cc10d861b1450e865f0cd21dbc512874f0ff6286439885f5208105863138a1882a7054c00c8a2882a7050c50a854701b616240a98a0d000e350448c86690cc2310c5128a1d02c20a2451641618bf60f746a341539432210c4248a2d180a28220a5c0cd1af1052641e8a188287050c514803d14620524516883f179228220a4c143145200f441b8a30828700f451881319432006441c8a2c81b7036c3848a2882272874016870b13f210bc50040db8fc2044c50a85470dbe00c401780331a2e036c3308a1d0e0227e419e8a00819b19e433b80cc81b71f8c6c78f8a81531bb433987dd092632e436c84b719da070429083430335029e3798cf3055631e2043c4010f8e4132041cca310122cda040c8611575019e13682650296050c269806080c71d4400c8bfb1586205c5e68751003214ec0328b4b00c62aa43868dee80cb19d46c0406380322f3429d806500c62d82032c3cf179a0ef43a8878321be2f640e7406383be))))) (q (q (q (ReplayFast.packedGroup 6 0x42a091c1230089016e02d876305162e9a0eac88703a90d9e3e58fdd01a10d6e38c837a84e719d413986ae86b31bfc7a840e984ae096407440cb8cee19e406541e583ca01fa193c05d11010c7e5a08b2720ee189c01e8b3484bf3a9c554919515b505b6507819e82230ffc088411d92e2325c4bc8b9102270c7c2c940558fa6006402a8e82819f12bc59640558fae006402a8b290fa646240074055803205b408e80cf206200645a187d516aa151c08982db0fa601546dc8d971232310c76d8b190ac63aac5a6416d8fa6003c0b68839064d05b60678113066203bc0b6811d0a8e0b6c3e987d700aa3a8c00787d51072164449088d5064a0f247274207887623320b6c055003207f4067811d0a8e044c17c87d30fae3a8c00789a11072014208ec7d300aa045600c800f022a2cb208dc839001d033e02a80cf165a00643e9800f022b20e459b40cf84be1c241ad854700321f4c00787d50f921f1408a8895131a421c0b6902700c24364067846d023642a441c83d0822b015400c835b023a16ec0fe89a10a8e1f4c6dc87d71d46044c3ea835916aa2d0c5478b19022a081c6cb435980aa00640fe835b0fa636e43eb8ea30226003c3ea88391c7e2cf45428b3b004a081e3308737123105b602a801906b604742dd81fd13421c243e98db90fae3a8c00787c90f8a3eac44a898d210e409c03090d902da033c0588167086a11b41f0811b1046098c4ca8459121e20e409341f3840e07ca12fc7d3003240ea118c231113504c60fd819e822b00645a6406f90ba401202ac7d503c601bc02a87d3001e0b441e4812113420452090c25f155504563ea87d703c61f4c16883c90226003c3e3811510722c7c59e8e4f150a03bc19d85630b76047459d835b02422aea08ac7d70faa078c037805502262ca454780ef0676044c3ea81e300de01545aa820b0fa61f1c2b185bb022a2d34562812188763902037c7d503c6044c3e9800f0f8e006416881310a2601bc5aa90a916b62aac334820b0ac604545a68ac50dc610ec7e4406f8fa61f543eb82d10262144c089800f10722c7c5508e4f0242252c46a806f1042053c193c9a11509053e077833b064d01be0908b91132e1f5403787d3001e20e459f83d1167a078c74d82d105a618343c282b10226208c09483e1059e3ae40a783b9224504863e9800f10721f5416881310a262a8459e81e309ee1b8c2b18b3a80df00643e9806f1d05011e02381208217011c75a4007800e011c08540e9800e011c0744353800e011c1ce4157808e001c0ab434f800e011c212434d808e0dc21a0c007008e21b20edc047000e076a01fc007008e00fa015c047000e00aa196c007008e143a02cc04700b10c6602380070bcd09be003804704dd059602381648623011c2384309808e3cba180c04717d90bee0038ec485eb011c3a642c3800e0b0a16bc047000e418a162c007008e3b2a15ec007008e239a153c047000e308200fc007008e007a14bc007008e23b213dc047000e09ea141c0470fc909b60038f348487001c7784241808e3be2119c007008e1182001c007000508c60038856845f001c428422b808e001c76f4207800e21520fdc007171907de003804716ed07ce003804710f907c6023800710f107a60238858809b011c02641d5808e21c20e3c04710a5067e0238d328337001c44c4161808e291a0a4c007008e33da052c047178101be3ea81e30f8e04c42bf858120ba01bc05287f506b60d9c7b4406f8faa078c3e381310afe160473f905d00de0a4c72589a11ed104c63ea85bb03c504be57e824115f104562ba8e82822703b43e9858b001d036e06d8b5281fb38d41ca81970a5903ee5698acb108e03b600c8adc81b72bc45828aa9025e2b6a054cb3d231e2d4a043c3c31f9606a2041c849235101768808af08023066c2db85b301da036c01b87e101fa075430d8011204e0edc1e5805d08ee02a484483db02621f6c29d86ff10be225425b850909ce324203ec0830a9101763f0805d0de6069c3e58517211101763f09089031e0f6c83787a10fb6082c0988d770436017429e808709a2136c03e405d8fc242241ed906f031e082c3ed8f310b6e01742d4847f1286330202ec7a105c60f6c0c7820b1e620394808401183360d6402e80110916044a008c35900ba16b418c801103d2066c2db85a9022a03ec089c609062103ee23484b909ea1a1202ec1e900be00dc1ac805d03f203ec33b889481f71824089405d838e0bbc008819b0fde0522008c1e903aa03f40cd83590fc21f3c1a1831103e200440d78031211100460e1805d02c200c420180fb0b3a00440cf4031847a00c20f8c161010e136a0f4c19b06b207c43e78343062207a445d41f1833605241ac81f109b610040f981b100c20b1421941f389b610041ac843483e31f6c2db8dcf0d36123c01841d581fa1f840dec03d2111069e2db86f90926268c836867f22b1066e01b886b0059061610382111549054e01e8359076e0bb463383ff006638e40d780130952044e0658312815f2c343138b0e805b052406d80ed005a066a019c3b707f900b66218033007a00dc1ac81fd1fb6054c0c7802d20de1b9c63e818507b61bcc05781130162154c18a8a0b038231fa089c1131086049a0c2c047000e063c83786e712e22e044bc8b910cc2082c01f86c30ede12043db8a23143e) (q (ReplayFast.packedGroup 6 0x173c2e9832507da02d405e844105ca08c409f40a3814626848ce40a3801a15940f18cab00821c2481280a1894e015460b80a0801b15940068cab094e01047dd80a3022a2d145fe8f1302b212940538c9d0141056602a87891e262eb473d882f0cbe19fc1f082b50ab6377410e4115a04a028e2b2800d0096129c0208b1f0e1201544d08c17177e1a7c4858c97014500362b284a700822c7c405803d07f205641678abb001a246474180a393422f5a050c05115a5014e4a688810e3a1c7c17484c9098a094c098402b803200a60d78181039200a40ac8ac51632014c5a68b6313ca26845478f1f1652431c5a1907f01422aac56e86c9062100a60c0870916c601540148ac5182e42e2014c1c9163207cc59481e303022d0c2cf81fd022a15040298b4d16aa19840518b6305f200a45558bdd0dc62614231802b134242e2015cb1913ca2a3c11d80bf0412242c64c8bf1192e120c31e802a805307cc59481c903c607f458c8181022a2d8c7158a8f00522b720f9c1f30392078c0fe8b19030204542a08053169a2d54330870901463a0c31f8a8f1b0e08220f9c5b500aa2b1465a81ae83cf0af40cf41c980aa369a091c2db040e2e92050c0551be5014e0508053060e2b1414d90c716322b74594818120fe048c0d789a1151e116429a8ff08247060402a8df31d05014e0c08b6300aa014c4fb90a680a72b74594818100aa2a3c0d7907f039216ec0f18b1902463fc40298ac48393015465341af83023a0a091c5f103fa16ec09141ad855e07220c0c0550e1206045558c6f158a0ecc58c803d03fa012c1d58e2b151e348c48a8893017e1fb4134832b06ca43320c0cadd044606045aa8f131e3e2ca401e8499173e2c640fe87091686012c5478d971fe2314456289310afa11f40d680a6830300f4025870907562d0c4f2805504161fac3f685b50b7617041958499165207f458c8a8f1fe2365c0778ac5123224846288e550afa310c47888d512622c1c23e80f70ada3e7c2e7814f064a197404b818108820fac172850d03e506ae378878917fa31e45ea823d0c961664322418f80ee101c366412f8cee1134354412185de3722081c8b503ed02be05c80c1026101a602a81028083202c312806b00aa01040978e83108e040c58f8709108e1894034860b059e01543f6832b015e2aec01388cd0c620da40d540af908e202c7418625184e2cfc334803d165a151c7dd805518de2a842c680fa80d3202c4b58e82808301ac02a8411015e003c41c8041101601ac0578ea3001e20e40c78055182e376c0d78b1f104204845cf89a107f238fc54282cf22720d1c8e48069175e42fa0d7c0551b4e078a0c7c70900d502be03580550c4a02bc4b58b23020b20c40f3882c815f01ac3128b9900d6189402a8103059e0bdc1718489007a012c3138b3f0a8e202c03e8105167a19a4440890b1342403c38480af195615f45df8cf0820b189420084031976002a035c80b0c4a0c7c3ac90d52112210c01e8b2d1f7601ac1c6893d232e0414199811d805a2aea082c6252266063c1ed9197007a2cb431b863b0a8e27443f18979172206bc886840b020a2cfc08e82e705ca0c265c58282835f0f841ff81af05c61e8215dc4030a31063e1ed86e50576063c389800b05aa146215dc3db0dbe1b9466e82d5031d06be4b989710cd62e0418441058c4a465c8998e171066102c1ed876f0f1e247c00588cd128a06bc15d818f067a1682035c54710863ef44059197020a274419f806b05c60b6c3d08abb18ce0ffc41583b71bfe20cc1ed8c630ede063c01fc6e5007e1f8a035c0ef067e44cc1fe865f08160f842018bab0016234c46a878f114e25f42c987e308fe1b7c35a806b1679102e70b910d10f60f6a1fec0ef067e3fa448f855d07c223344b98e17064a1f8c35b83da87ef1e0c886882710590fbe24a8dfa87cb186461643d188f2372c066c7cb0199033e61a90d48167151c7de891e814f1bcc3c480a7051d012e5968019166e12bc0678ab900322cdc08a805513422a0c1f28b1d00962ccc3218c1f0f060b3c41780b307c22e8a025c0cf15720fbc54f89a115060d1c1e88b2f03be006459b81150096198c86b893712822fc44648bf7059e20ac46c8b310ede2f3c56843e588aa0452067c11519c22bec00c83e5166d012e08a8b2d0fc21b7c0258b37019e2ae42be84ae819f0f441f78115153e2cbc3718b3120a62a0c4c0832b201e3c7c18787e1009607f45868b3703be033c624882b1b510fbe02a80191be6033c59b43e5908e2cb21e8cb2d07a22bec00c8847166d0f7641784e30e610f461e8805518aa1f8414d8f1901421c0c5418b1d0afa2ae456880e300960b6c5868055166e07f40348ff1074a18947fb82ce87a301543f0804b0dfa305c5688ab900aa0a6c78c80a1161a07f45418b1d1d463fc21e4c74f0e021cc428d87aa85930b2417943c585da40021dcc07b00ee108a1d6c7d919763c244184303999a0c0c1ff8f090a4a14a4213439f87aa36143c18751102e1e6c0bb8415078613e46ca8da319d1044e3e087bb17e2325c089439d8ba60e564788918853b0d9414e438d9506189c5424371809a23e206fc479097a130428e845701be35e21b6c7271b29048e23c88bd1ee61c0c06f85870706048a1b5c3e502ad01b60368b26869b0d341bc428b965e18b456a410b874e) (ReplayFast.packedGroup 6 0x2d2c7b78b53024614f42c640179b0a00f486a8b4104320194053831f002e0f842038405001602b404f80871fc5027e01e8b3516b2201456d8b170a822c145618e0305b602ec49e851f0a52027c7b7891f119a0c841008bac815b101c202800b0f1e1d4405a8bc70a4a02b439a40b58ea21f1439980ad8702205a00bcd8500ca029c18f803d04322cd486a8b05168231e400b87c51ce22b6c05a8ac31c060b6c05d8b590ea21e0c40b80ad176d02ee5a98b27162e15044f088050cd202f4153876b121a24bc20d83eb07da249c241865d03e2026448240b59b0a00f486a839f010d005e0328d8518f2029c18f8375007a086486a8b41105e20c4296817b032e323c5618b53105e1e0c5ac8669007a2cd44028b27162e15045828adb1c060b6c00b876b121a105c1f5892709063cac0fb8f9f112e0452053c7db047a376400584db19dd01966c290d5017645dc03280a701fa041c5ac80fb016a19a45a94107807a1d443c1835f02f2002c3408cf9218102d66c280a7160a2bc4561839915b60f8c02e803d166a202458b854104322d044f08b59064e1f0c441890b117202d207ec0fd020d029e6c290d501f6029a083c03d166a2bc44048b170a820174441831f164e2c1456d83e3043227847018ac307320a9c5a9822b029a2d6207ec65f01fa2d6433480fb16a503f63a8878307ba20b2032caf1160a2b6c1f1805d1b0a00f459a8809162e43544f087d90fb636445a980a7063e380c15386690cc22d640328b4a81772bc45828adb07c601746c2803d166a202458b854121aa2d044f08c791cc62d4c0538e0315860e6400b8d91054e19a4330866d16b22d2c18087571f6202ea00bcc7916a600f459a8e6315b62c5c4f08831105e413400b8783164e2d6433482a6813f1e243748ee0810f0f0c17681a9010e422c0b581c3013d029e56d839f16b22d4c3348b171b0a00f459a8541100a3c5c7f18b41160a2784578805d01b60c9c1f187c31106242c45c80b5072e205c3af80a7169502d62a0880506f20ddc1158139027604f4129825704b218a411940a796822c5c40285410cd2220c4a880bd123223341f1873b185a12b40ba817101fa2a3419b856d0ade134411280a708c602d410780eb008d03f61ae8b951c4216dc0728009164d03ee63c87d90f120d7c49e81070d82108c071c493175902f658b85410409029e10883eb064102863cc84da813313142fc85ce80d30d8c71e40498b5e3d32006c00710162bdc8078e82800f001c02480a300aa327482987091b1a01142be800d05da01a46ec8099082606741e083bf105e03f429d872d0f0609c428280151cda12ea006c0070146363402087090afa414c024803d0096150400682cf0142309c3c18055020e091c1b040a1908e2be45658a7d1606353c3348b00813301546ec80690e120d842968539051d001e6c6800681130cbc0504007800e414c051400780920104051803d00961fec2a0800d0c0a029c0448aaf157e26d455b8847004a03bc0d289191242310c47888d50ade15b42e780b5088213b40038687053a2a4c19d820b05f60b941924007814600f4025800d0c0a1fec0208541014e02245578ab7004a246447885cf188615b4276856f017a02d46578847034a26d40248abf00aa460c55e891f0bba0b940038df3140e2a4a044c0a70aca012402080a3007a012c3fd8541001a181402a80bf1db6242c48a8bf1192e2384449821f0b9e174c42384c30266103407d80e31486196c16788d907fe3fdc3b783b90a5a05ec08d80251932148c04c8a95090205840448ad50dc64012044c03d0aca01542f5808882372b3c16d82090cd2294a044cc9908fe0224366842908da0b2207dc0a3007a012c053800d1db6242c64b80410aca211c206829d01f60a2c59040fb814600f402580a7001a3b6c4858c970082159430287fb108e10341b285410092087c02a8661041236a416a810511b20ffc465852c814f012402080a3007a012c3fd8541001a159402a8a79151229dc16d80a701f62a1c330870f123e2464423840d05aa0d9466e81050e26232c21140fb814e028c14e902e814f29dc4d68a8100922a2453c8041014600f402587fb0a8200343028a7501c6028454380a70cd2022454540a7807a012c2a08a79151226b453b8a7501c60284543820b05b633ac48f87c3110622048dc8919124e242c1cd85cf1e863f4404484ed05f6076c545887704aa09440ab40a185b633ac330857703be247c43f87c3110246e424188ad123225145dd88c9121611941cd84fd1fa209ea024c00d0c0a3c4c08d8041014e049c37880a7014204fc789856502360104051803d00961fec2a08049130220ac19582cf1a3e17342ef80fb150e29dc3318c8881f715045218aaf156e0f646a740a78146029c37b857c814f1bc4050813f1e26046c02080a3007a012c3fd8541001a1e2442380fb205e01240538af916062bfc13a86630bba0b3a050c3070ce61bac09f80a300aa30743c48e7b0142359a09fc7a71e26046c020800d0c0a3204093c8470349046e0d580a2822b02540ae813e8147046c00640a189423b8a044c03d011100366c680a3168a159400681e3195601043848fbb00aa414c3f680a106562bf45428b1f0aca078c02584a713a22b4c42780ef004a1e1c64e891912422a847278c4311e223540a781271a8e))) (q (ReplayFast.packedGroup 6 0x2346028b39061e1f64069810518f21e245688ae70806108c2948101097e1d4c54f8b33036a03b2080c2d50dea23da069cd150fb232ec4624087811a040459b8087020a012c59a80d3165904161de83ff022220c4417852d1e061e94716409b877a0ffc0888ff7105e21a4296408782022cdc0258b35010e2ae457382dd02122cbc5968105161a023408d8b39163a026c59986b3139a190c3a88783066609bc816825d07e206145c1411b965a012c41e8b34813704143888109165e012c59a808715722b9c16e86b30236026c4b9902d15a1046e046830e8213021c55c8ae705ba040459b804b166a2cb4082883d1672413c3af8031102e0c3c5e68bd90a0613fc1398b33036a19a448f897302121bfc3f18def06922a7a084c101166e012c59a86df0dca2a7c3af810785aa205c6638bcc820b04046028b368203012c17840ff876e0bb418b831306ae07e2043c0871666012c17880fd166d021e02582f1010e2cdc36d8b2e810f012c59a808d0e220bc459b80871fc2021457381b5061e2a7c2bc8ad081e308bc16b40318fb605a43ed901500610236596804b166a20f407f8b390fb6136c0784087811a301404340ff965a012c59a883d16721f6c8b840fd879a391a07dc2f1166d03c649e8105166103b62bc8b2e81a720f459c40b7a256149a033c26b04ca019c00584cf016e034a03ac3fb00e903a616a8357086501b6376867301d235e42dd8cc90ebe191c3768673199201b40748d790b7611e43af8ced01da12940788789211103c66b382350f6503b603686ed08f233b43398cc90ea6092c3d1823680db1bb433980e91af216ec23c8ced19921d7c03681c101d901b6376867319921d7c0748d790b76135c036908881d30e0c23c8db10dda33b4074852f0ce633243af8b9f01db31fc84440e988f203440f68cec80a7201448f82eb00a5036e56980bb15b621248cb8c051595030e3ec8d66817b02ec8cb8ada817702f405d8ade817b162c07640bba01e2b3400380ec80db1f643c48d671ba208741dc8e1680af16f41e8404f900a015a017c00900da2d641818b531e121e5c02783ff00ba2b6c578840107c2018c5af802f0cbe19845a583c90e9e2aa43998731049e246c292851b0e4a04147aa85ad158500be01e8b5f1d3a2cd40048f0900da2d646038b270a8e0c7c3cb804f07fe2bc402e8adb07c2027440487c3113e220c45c88a913120ddc2e78811049e00ba04ece9d166a2c9c2a3831f101200245a089e107520e941d3891f113e2b0c48c8c4d1152365c2e785d3151a04f40a18b17013a416c06184ed03a901b6027803d166a00241ff8af11012017456d8f090a16100c20083e108222d044f0823d164e0c7c2a380bb00da30145af8e9d01b6249c4a8822b0bee05242e785d3074a0e9c40780bd0e3e1324262813b123e2b0c162819f11ae07c4466891903720a943ba8d9706560d545a98223075a1f6415986ee81b700f459a854707fe2bc4404805d110502f640483a9074e227c0f488a9098a173a036c03d166a2c9c2a38009063e0ffc578880900ba2b6c784850b07c22d044f08b170432247c3e1889f110624348dc8919115208ac21f8591073602642fb814901e201b4442888903e207ec0f4820d04fa21da036c00915b62c9c01e8b350a8e0c7c1ff805d15e2202448f89190b2203c45a0889f115217dc626809d07c2278410c88830456353c40f841100da030c4ce83a5109502ee388865f017501b610c8b17166a2c9c2a3831f10122d044f0891f113e220c6a78919189a22a41158591013a02642fb80f103d20e84061404f8012013c32f806d16b202ee7b7866916a60eb43ec809f8dd203fa036c04f0012108478483030f2e2d4c3308b4b0e9e027a027c00908420e5c01e8b3507fe2bc44048f0900da2d646038797164e151c0278b5f1d3a027c39d8811064e260a04fc5390f61013e5e683cf009e133c6ca406d80123c2411e803d166a2c9c2a38009063e10841ff805d15e23c243c7806d179a1d9429b406d872e2cd440483e113c22d7c74e8057910608aa004cb41160a43546c2803d166a005c7f080cf072e05cc5788065102a3e8c764873b185a24e47b78b5902de015c036831f001224f40ce83b9081101b62a885af0b01015e7f0803d166a31e473180090fb6413426d883080132d2c5618b5300ae2aa416e880913c22c9c2a381091106229c004822b07ce01b2004c5471012220c4a884ad0f8622e44f08ceb0012039470f8a8d01d20dec2e5872080db2d2c5618809021222a416e88830f8627841158149017610640f0828080cb05cc578861907ca32dc14682870522019463c8b53013e2d64334806c81772b0c16e880913c2042444188a9045617dc1b585ce816b178c8b6406d960a2b6c1f18fe11c0631e45a98ac3016a1e441ac8e0315b600f459a880915862c145a580bb15520dbc1008221039a04040e5854700d902ee77a911e816b3dac3d687b10dfe12cc3868b4b02462aa204fc7831b461d72032ccb705220a1c14683e50c323f840b9803d22ee01943c1836d0eba116c67c406596b20f841f28af1160a380c8bb8065001633fc0ce893d013e2d4c3348e0315b62bc401e8b351012134406d820106dd027e01e8b350a7a151c5938d910b5e169a032cadb07c200f459a880915861e4484b87ad0e1a1bfc37984b31552) (q (ReplayFast.packedGroup 6 0x46a0b9c5ef009505be02b84790b7a0e0c686885e800f001c690402f800e00ba00bc007002d0026003800880cb001c03240cf800e033a0b4c0071c05059e003825e82c3001c18f4159800e0c9a02ec00700b9011e00380468153001c05440c5800e03120abc0071edd053e0038a26829b001c3b54147800e361209fc00716c904e60039088825f001c85b411d800e421208dc0071551045e0038b4081f7001c4f040f7800e2c12072c0070b85037e0038b588193001c56d40bb800e2d7a05ac007164d02b60038b16813b001c561408d800e2a3203ec0070fbd01ae0038b5280cf001c5a5403d800e4224016c00700d600b420890d4805b001c03e806b006a1e0c01e804b005a2c145af8b4b006202ec56d8b2716a6151c330808d0e76313c04e806701be2b0c55486e3081d02760038adb1d3a01745788327130620441cb809c811b001c03e806b005a2d2c58280bb16a6198401e804b00622c9c2a38783006a02b402e808d113e3d3c4548055098614e470c83f70e6a08fc00540ad800e01f4035802d16962c1405d8b530cc200f40258031164e151c18f878315b62d7c74e8035183e019c3e28ac30e620b6c261889f1152173a046c00700fa01ac0168b4b160a02ec5a98661007a012c0188b270a8e1e0c01a805d113e22a402a84c307ee0ee40e7406b8f0602343a88ec9102e02b41e7806b179902b676480ad0ea202343c1803d02ee0f5c1468287016a1d743408cf91d6502b63a8808d0f061e6c40b83d5082a01ae05684f91b2900b600390d500d600b403e80310176019c06488431589032601e804b016700d47ed83db232e41bc2a38661205a0b6c809406b805a01f401e804b16762bf401880bb07fe2b4c59e910d0c4a019c55d82db00d5019e3c18c1f0f8a0c141ff8d0100fa319c07f806702ce313a035c661163e151c5698035123e04444b980ef019100b6003807d007a012c0518031017600b45a18b3d15a62c7c59d8ae90cc20b8c2a380b3123225cc0358d89019340b408e8a84805b028c3d080bb006201f401a803d0096032406d8fdb07b6210c83782e30a8e189c33085dd123e2a3c4b9802d205a2b12064c0bb006201f401e804b103e1234072910d07c23f6c31380c881cb207c018848d017601f401a86251fb60f6c8cb884320de032433082e30bba279458c83f1151e09bc0088ac4819300d47ed83db232e210c837866105c617744f28b19151e0a9c008811a817700c43c187d9127a12fc8148422816f211457f40ab800e2b6c593826715e101f637f82c70f061d3c33a87310dfe00f427a851b025e137a02ac007007a012c5938547063e00d45af8e9d0b9d00d601a821b007a1fda01ac0551b721e0c00380551b7201f405b803501561a04399826b09b61cc42928423080e134c07290d51ec22ec2055c055006a01f46dc80ab0e621f1407d40ab80aa36e403e80b701ca0bcc02587fb083e136c3128139169a02ec29289df09be108c08b84f9080e001c02587fb16be01f41798db9105e38dc56e87c716aa02ac05880f7205a032486a40f780961fec594807d0e521ee44b989711886325c07b8d891632412454740e580aa01f46dc865900aa01f405d803500ce1f1405b81971b72039439a85250845019e39980670e6103961c5882e816f01546dc9019016d03266338ac4816f01546dc8833000e00d4399805500fa02ec398806704d6012c3fd8db915ba04e45a68b5f07c2101c1ff838900162c1c26c84cf067202dc09f87c70fb61f645948b550dc227bc3dd8323175603940648a8e827f01544168db8819303240554139814604e402a8db900fa0ffc886413980aa01f46dc80350cea1ccc05d873100ce319c29289df0326285a01ac74f0069046e1998ac4806b001c02a804b0ff602ec404807d1b7203ec86a87d916aa1f243e387c5189e0ffc1dd910d01be34741c784130dae00d40a381671cee0c5c22f827881f7001c60f90d481bf0ffc1dd82d5220a2ec205dc05500fa340402a8db900fa0ffc051c00721a9015600381bc80571e440054019800e27845788b59027a04e407d400d8b7a037a003c0bb003207243848055001a31c4003400d9936046a003c81f091a046c2be802b001a0b3c0038041161629fc55a81271b1100660e480190145049e013891881d700f402540298616163a007c2e3034603ac1f9813b064a22840c4400d803200a4003800d00aa003c6d38a9a801f00640148007001e01540938da71625049e0a680bb065e0064014800702360b6c0078d8d024e0ac410581c907f20c3c841891f119a26841ef400d805604fc02a8df30019053609f80190052001c0a682d1201e2bda0a6c055070a006401480071bb6403c55a414383860a1209fc4110235040e081825a814700a40518e3e801f072400741319b5a2c7a007c00f000e00aa007c02b001e04c402a86f10f1225ac1c382a104ea0a3c4c087b30a5208e430f41318262003e00c882b005238ec0074131a346003a093c1c900aa006401480070236307c71f411b803200a400381c90ad504462a391a10b2104261678af08203003c5b040fb89921314098409f8fb224f404f8c7881db19dc23940ad905e2f645d4408d8f061d4440b80ad105e3d641e387c517b233a2043c5550b25012e0258b35165a021c4248afa810f012c07d808716622cb40258b35107a) (ReplayFast.packedGroup 6 0xb643dd800100ce045c39d808d0192017416d809d076e009403785f103d6018402f808b0095017e39d800100ce017406482db013a009403781eb00c20b64845821b0e760004033805d01920b6c04e802500de07ac03085f1076e02343e087bb022e017c2818da504c6022e09980f9016a058404b406183fa07e403081f51d3e09840ff80ed00e101be02e80c905b6027439d8ccf00de032416d809d00ba1cec66780bb011a1f043dd81170bea022c0188c67016a05840998097873a365a045c0c900ba0b6c04e873b199e04e2012c0ad022e032416d809d00ba1cec0458ccf017618141db808d0f820b643dd80f5012e0c5c025813301f202d40b0839d004903e6018813881eb0b6c04e873b199e01ba04bc09d01ba319c09c408b81920b6c04e873b01162fec05d408b90160844037c0eb0271019616d80c8809b07c4030404b89d61dec0a140018d0e053c00081090e76005e716800880071bcc07c40018d0e063c06f806502021ffc0a787410e7e198c08b80fb0e760674000862502c218ac31a8633039a0274045804b118601bc00b81f704ae220c33185450a86000c02681e91206226c265814102ee2552001c5430a8a198c1d18f4506ee076446f800312a6240c2654017918609040e380171e8a0764136406f91861ffc331877911063c342a2806e809702740f180df0ffe03ec46e895100960ddc07a83a303cd012e04e81e306ea045c06f80fb04ae09640fb826d0482071c0ad80c1074604bc0998137009605cc02381f1087a0184270918b0a3637b404b8c4681eb0df43918133098605ca037c0fb03ee011c0e381d91e89000606f8687029e01940c7819d000201ba045c3e901ee008e40b881503e22f3200bc0c1121e230c2b986931e89000635981010ffe1d0439f866301f61cec06483f5040e0274000801704ae1c5469c88230a8a14fc1368243132a264c44588ab033e230c45088db07463c1c4e1808b065e04d410980f50651005e000809d01920fd42b287ff0cc603ec00b802310461dbc3bb877909ca046c0b381df02520e8c6128f448253071c0cf81f70486220c3e188dd11aa05fc1be4023932a264c78688db004607ec1bb83a3033d000604e80c907ea15943ff866301f6000412c81d9025215040b6817b09ca005a0bdc0c90236059c10188d11d4105b63b78501104605ec4ca89931186236c7a2816d06f904a61fa87c31a7221dc004876f0406139408d406f8e76037c343814f00ca063c0ce810100d6001c0e6806e814b09640dc406f81921ffc3318129132a3c3446183f51a7226643a0873f01f602748a6811b0386090c00e819f07463d14045868f011a01bc10081550149070e331825903b206e61078876833b0dd402e418f8d0e053c0568183980a00220bbc8b906f904fe02e8d3a814b027406481691fdd025e09f809c80cb1a1c0a7873b012e02b46028c3500ca205204bc11701d617cc343854101be20140a787410e7e198c07d80a50ede1e443c4878f012e01ac00580b51b22192c01880a71062032407b810900ba0f8448f91b90f86220c4a2868d08c622e44938cc31c22060c162834d11f9029605286251b860582052c565014a02d40188016814b1cec2c480a5105a0d7c1dc800b0a3e1eac103809d033a01ac38681c30235029608b80eb0be615042b2880501f61cec3ec8815102e01ac0648177043213fc3d5870d040e046c044809c812f045c07585f301be1d0439f86630b1205843c8878f00160294075854701be201407d8c4311e2247c04a8cf10ada3e7c16c8109012e0d3c09981b9031d0296343811701d617cc2b2854701be20140a787410cc616240b080a50d1a351c8dc890b11c2173c7cf8225020a005a112c10905d20062052c78900d603ac2c48161123237dc24085470b22303c4a2876f0cc603ec35f80a50191070e075858902c2201408b85f30a8e03ec04480c8833b24f463c83b9033a070c00542078e7607367f08bfb002d025640288f1012a13242e741ad9606212459f409591e2247c7cf82e90589013e0278aba802b06b410e87330e7200543ad8525040d013e02786570139014e4b9805312e10206338866f188623c46788d4701323e7c04a81cc809f2aec075809d10862b146028ab50be600c40408ab7020a347c558881f091a00b45608805155e26d411286ff0ebe30e46c08397179a197c339804f0a76044455f831b1bde0f4c5494225813a2aec4218ac50062020455b81051562207c602848d01d600b45608805155e2af41ec81d50bba2a4c53b82d502aa1c3466e82bb1a9a297c3aa422186e6032419a811a843f1bcc1a180f882271efc0894099900a0262082c0310209086e2e286208433171430e40138b8a004a108c5c50c3508362e28dbc840f171426f404b8bd2012a0fec60d009507e6308804a83e7185402541f18c26012a0f1c5590095076e4038352834f0c64623403f867a00fa028c4a700a103e607c81a683ab201c2bc41cf906a02ea057c4f10a6502662a08098803b007405740398df600e2010c0210659073601082fa8093162402441c98d020fba0e1c78b0ac106f63c58490836f2014256411f8aa2047a061c789018506be33f81b6835719cc14c41a9a0de019a0d2d1410211068e3d08108832f0f6c03541939fb602d20c4d0ad020106167da80b483033a1c08041799d4e)))) (q (q (ReplayFast.packedGroup 6 0xc7200ac7d9000a034c68a80eb0f2619ec1af80150dba002a04fc7db180e300426d88c4812b2b4c0988a848107150471440098a8e113a002c0050011010e7e1871e802f310c0c38f430461001600b8147000a013c07580cf02d2010c0168c391f461d7c1cb85f101062b2c57b8b0116060b6c2a088050cd20f4c8dc87c31532117c46487011c09020e4248ad3013e020c04a8017028e3e8c2f88c39072e1d7c0168005009e05a407580e312e61f8c36f8b3f0a82201433491b90f86117c464898b0d61038e04f8083012a051c0758541005a081459f409f828e001402782db15a502560218b3c8107033c5874043802e051c339809e802f00240a3802d008600140a3804f01d6207c067801701c6051c07580cf103e00140278043002e02542a0816901ee25cc5a4891f014e347a00bc48d010605a407b89731692005c48f40f7831e05ca00bc2db002d038e05381b48087051c02187d918f21e2411e835f0d82038a021c14701d6020c021812a810720140d64043828e1f64021865f18f206f44144043819e051c40f848d000a05a402780eb18f21e2449e83e1105214a400b82db123e059c46686df03a1005e565884915a500160048147005a051c02180eb012a150400b81ad01523f8c3cd8c5f18721d7c0d28415000a13fc081872d01ee1b7c3f18973014a020c10240a5967e2b4c59e8ae905c6081200bc14700861d7c00b4095819e1782021c147005a010a029c66312e625c462188f1123e325c0af80db0ade174c2e782eb1bee02540ae813b088e1d0402987750505010e0b6804b035a051c7f185f101d6033c3318805034a17842a0819d13822b2c0ea82e31532247c44088830f8646e40aa8973126e242c46e892708ca118c054856f0dc2065438680b106ba010c0cf81d3014a1a5c39d8741102e0b141cb835b0bad067e124831503960b2a0cec14701d6033c2f08541034a2014331884915a60ce40ea82e31542247c0aa8973031f36ec054404b9fc60f0c1768c5d185a422c0b5804a830f1504621818683131b9455041858cc61d040c2418791e215bc08a8f9e830b077434b418383be20142a086630fc6113c4b982df05c232bc62189af0d3205ec010417f8fc628dc4b985f119663e5440e417b8a8217f47bf41798e7630b434b869502b60a5a0b2cd5d157904de58a8663162104be2a081d48247007417f40db8a823ab2067c0cf005a051a067cfe1028e03ac0278009035a05a40678f3f02ca20140b9866302f216242a887db0b5e04dc06d84db209a0ad415583e101c602a4091817b025e1c345508849153105ee40a89390d0505e60d282dd001203ac095816702ef1b840544173801205b657f88491675059e21c818482cb3e8c61c875f196e0a441ac4155927a1e2426e812b8fb231e4095893c829f02d406482db1219053653d8d9715c905063708b4e827f189c3158b2a826f29cc6d740f78442179407b4135830e3fb2097c79107ca1eb2094c0c9027e042208cc6df0dea103c08d41038e02152a012c08d0192009410b809c81f31c3412240718c123fac038407b85aa0aec386802a80df059c0b4806f01ea009203cc6070c060ed40f488e4807300e403c807a81eb022c12e40ed907a2aea037c32b02ce009403780ed02d101a616a806881db0b54072c0430e1a3ff4149824c80df01bc0b3816905aa1d7c3b080e5023a0622072c32b009e0ccc017829480570b547bd884d0055025e41e8ad280df0324569806f107a0622045c1550e1a0b5415b812d0f1600e203dc70d05aa01ec29c85ab025901be06488b302ce010c0b4832b05aa1c340aa82bb19ba093452f8bd10d8207047bd82950ebe3462034c765185a2f34034405b85f20d240bc402591660274046833101910036383806d00860032003c117015a17cc2a0806b01f602d40b0814d237233ac49388811f3e242c2b7846702ba0dc2000c0df00b601ac3348007020203ac40280250002019c08b80090822022c05685410be601bc4058c3900622f3405a8161237213a4675884b0d96266a037c117000e0404075808b015a17cc2a0800901be0004012805b00d619a440280670e761bfc03782d5024a3dec426809d0f221c4c005851904120232037c0670dfe02ec08b80eb015a17cc2a0806b0cd2201439d80e5013a00c48dc806f1102203c22f8109117e1ac404b8e0a81cb019c075880500d619a40728153021200c4037c743022e02b42f9854100d619a440280fb016a05840a691b919d6249c23385f700dd039637f811701d602b42f98541008a00c405a81612372039408c890c819717cc2a082088117001c08080090002019c06f805b004a01ac33480eb100a045c39d80c9006202d42a3889f114e015c6cb808c80df23040b2405b8002019c339800702021f6439d806f0dd23bfc06187890d521d4c24f805b0f5e08d4297406f8002019c00381010e76005e0d586730fb21ba477f80c30f121aa40f6821d0ea6188c24f87ae800f000403380070ce6207c39d81390dd209fa003c73b004a01bc04580df00d619a4003881f015a1ffc08b85410c5634e409c801702120fd406440978192046c195833b02ce02341db82ed1de60c4c065889481170024011811c80df060c08e40618416464202fc29f020501360f9804c804b002402e873b1c5a032416d809d004a054c09c40258f82) (q (ReplayFast.packedGroup 6 0x8c005801b154220f4556401b80362d3c56f8b1b16ba04bc57a401b812e006c41e801d961e2cfc0978ae8802f001407e804a8007013400e8002802b04140024003802e02b404e81170016046c06480fb000a019c00180eb0be615040108015013e026c03580b502c204244048088804303ac00b8067013a032416d800b0236001400080df02ae201420786df0dc604c4082806b016a05840848d150f121f64186847f0331000e00b800500c6005c0808067015a027406481170016046c07d806f01be055c001810900460fd43ff82db0be6150431591b9113e220c268822b189a080c1d183a11e860082001c01700ce037c0ab8001022e008c1ba80c9015a0274005811b229a01ac3ff81df05b617cc2a080250c5646e408c889f08c6313445388a90ade173c2e984c7000602d40a7839b090e045444e89008007002c00187dd043e124c3e587cf19f6066401d849b0f4a038a00bc017003b00143af800b209e30e45e683cf0a061bfc35486a50d61005e0028c05002d006e0818b4e802f008c037800b000a0074041801700360414016804f1a3e06d402c87d91a2a034c63c878907c2100c211850b0a52066436f87e312e6016c09b891e80b717cc4b989711886247c5c08c971e3a42540c8820109aa3b4202ccf3116922dd200dc017003a020c002806f00161044405813f00be2d3c59589e915be2b1c55681811636016c15182db03be17cc3a8897312e228dc0d38345003632bc6218cb3192e119415f816301260dd402c82290335017e41e8017803a01bc0058b3b13a22a8458f8ad31f7a2aec58786e70546077c0c182db12e625c42b48b3f196614ac64b86651f7e00b43a8849d072e2d1400d881d0c720dd42f88016803b0074098806f001601a40c0809100b500760378131003a017c388800b1e62202c3f18973195e310c6598c0300d22d3c56f8ac7155a2c6c5ab82db02f6036c42d8eed05e901a641e801c80bf002c798883d00b72d3c5ae8ac7155a060c58d401d82620014037800b16762a8455d8b0f00b62cfc3a88e2d0039016e3738182808715041e9403b9c5a001200ec05b003a2d3c5a28aad03022bd41568b1b101217cc2a082a312e6310c6598fb70d12089c0bd8f431dee008200ec83d15d20b7402d883d10062cec5508b0f0dce077c1518973195e310c65984ef1f6e247c17f8ef71e0e13f4332802109e6007200dc0830016006c5a78b2b13d22d14563848516362ab40c08af5055a189c0ef85f3054605fc404834512e625c406080b911e215a43448c970682111200dc83d15d22aec16e800b00b620f44018b3b15422c7c2538b0f0dce077c151817f12e6110c2328cb31f6e3bdc091400b800a002c3af8701020d002e0218005007602140058b2b163e2b3c55b80eb020a301401682db036a2c2c78e80cb00f22a02005c0430046017c0028073020a06d468f804f180a01a4037854705aa088c3868cc719ba2f3403d80c7003634540698f030015006e5a4891f12e6006a063cb3b16222b540638a8680371f8c6dd801b162501ee03c800480e700ec021802300be151c0028b4f168a2b7c5ae8ac7027e0b6c4028663113e229c03c8ece80d3010c011805f0a8e00ec002810102c2037c0ab8105100a02ac034807a80bf001401d8c0501fa00b43a88b1b158e2d142f9813f01ea183a021c0430076017c41e8b1e80bf010c01181031002017c00285470256198c602883d00e62c3a071c005077a03dc03a8e31001501ce569808515760b6c59d806f008600143488079177d017e021805f01c620f459e405f800a30143a880fd00860b5401d80230106017c86d870d198e213410c817101ed017e400806f1a3e08540814043800a018c0338157009a017c03580c9007602d4056853f000a018c06f80fb022e0584021876f09ca01a4039808d013a353c18840438076058402f806b016a02b429f800500c6037c3ff80010252012c02180690071017e01d80b5015a14fc002806301be1ffc000877102c204a4716804b00d2010a026cc050009010e064809d00de1ffc05a808d01de0b6c05680bf0a7e247c3e18fe900862464464813507ea26dc34e82fd04ee017a01dc00502620214026875f0e020a2407a810d007502160428004809b00146028005009a01e603480f4809b043409880050822202c0a88b4900761cec616815b009a2d745a2810113d22b1c5a78b1b15222d5c1a580bf0dc236ec4b98971195e32cc1a081551d7a26bc17e8567229201e2026c131021a054401d8767000a0b543868cc7179a039c02688188077001416a870d198e2f3412e85a5103a00ec15c872e81cf054407386bb021a15044008b49044601bc076816500362cec54389cf0195006e3708b3d15ae006c54440ed80de15044008b49000a1f8c4b98caf123e273c68f8e2d01da0556170817881cf054409880e682a3001416a870d198e06ea098c031000903e60e9820101f1043637a800505aa06bc2498cc706862f3408685010f660544329410d99c63c0c1d740e7813a040405681570192045c046880105b6032a00dc0bf05b6227c3e18209189a32a446486030c0e15c43be81e1052e006c073810c825720f459f402380460012081c83d1675008e0118767185a013467340f7800a0ef403a843681c700143c0875109c9033e3ec80eb001614b43778529041a) (ReplayFast.packedGroup 6 0x337c01e8205079606cc0c6853d0a823a146d785af00a5006e00a804f00361b94051401b800e006c092810e809f008c01680eb00721f8c4b98843163e151c05240498022001a013c177016d006e00a80a300363cc43f1801b1e62210c011802d0862009a015c3a90069009e4b98caf180625c45c0894f005a03ac0058ae9167e2a845f581b703ae393c56980a51d42153c2a680f08037210c00d86e11675006e3f1800700460b541ab8843005a10c44b98971170202cc00d8caf00162b4c5f580f91d41006e0038023005a10c45a480b312e632bc6018c73108603ac1f080e9072e00d44a788db014a2cfc569854f0a9a171c0db83f303b60964039400d8e1a3372004c14116ad001e03780070029000e37f85af023e11e40248175098214ec00140078046013c0048039001a02d403180eb02c2001c3c487d910561d4c084847f004d001e0758063022e17d405a8547005a000406f806501921a1c0358669040a022448c86ff124e26246cb805501ca00d404684c502660e5c1d283b10166001c1bf84790b7a052a006c0390046013c01680eb00121a1c0068083003600f4029802100d2012c16d85f30c4e3fc402d802b009a1e243ec882b0ea6005c23f80cf0322020448c402b807a189c01080790cd20f4c049802507c21c0416a836301ea022c5e880ca803700e4011804f01d6002400d87890fb220ac3a9847f013601040598027824e37da00dc02301d600b40278039128e003400d80a30106210c5698aa105b60f4a00dc009004603ac01689470056009c0be85fb108602e40208050801b00e401180eb0012003401e804b0c4e006c036804c8037008c027802105b603ac01c803d0a8e00b403480090cd208141e9801b00f6233401287e30d6e05bc060400d801201b401c800d0146008c075802d009e00e44a386691086026c05c8041150a0b6c07780e2804f210c051809b016602e40208a850cd2151c6a7400d801211e437f8023009e16f40068057019a3b9442f86ad038a03544f885871a1605ac1c980270fc6023e4218189014500ae38082d506c60aec015885f03620b3409640398062008a013c973004e128a00ecf2701210026004809d004600b4032815701be00040178015022e018c07585f5006202d42a38091011e00744a988a91306039401a8133072e0e9405983911762093c3b7803880b31f6c603865910520284418400f801e0162003c00f000d03960078cd68103003c04040038006086a055c00f01550156001805481c7003c08840db801e07ba069c00f02b1033e00791088197000c14a40c7800635aa060c003039d02fe0078cea817b003c8dc40bb801e177205cc003017902ce00181a28147000c0cb409f800645ea04dc0030325025e001811c8127003c1534091801e21fa047c00f113d02260078882810b003c48f407b801e243203cc00313c901ce007872080d3000c5ad4063800602ea02fc003160d016e0018a8e80a7000c58c404d80062d52025c0031685011e0018b62807b000c594403b80062d3201cc00f0e3d00d60078810804b000c555401780062bca005c00303510026011804f0012000c05180eb006202ca004c0030352000c01e80030016008c075804f01461e2441581a30012005c33e80bd0326007c42180270082246404a401f8006003c2a38d6b1686009454740098006008c051882b0346013c0048843167e007c55040098006008c02780a31056068c16e80eb16b62aac0188003001e00240c9401f942630f40a2401b801e000c00d401d801e055c0328880801701bc00180a3001602b4001800f0176045c302809d00ce007c0358661004603ac0168541000201941048881011a24dc42d811b003a03d200fc003001e02ec08b8605013a019c01180eb005a20ac0008109074a290c408808d1312005c4618a130235005e00e8038802b000c051400b80de000c72180030352000c051801f0016003c001802301d600b42a08b49002a247c0478196802b000c16d80bc80171bcc00f802301d600b43c4882b0a8236a400a8017001625cc1518843154200d45424015801e000c5ad8015089e2aac01ac01d1ef5008e00181388043000c56e401f8006013c09c401d85aa0d8c072401b92e6361c48f4017801e009c855891e8017003c2a08a4315d62bbc331800a802b000c0078b4d1ad62a3c579834b017e0b74348400f800600d2005c0bf0d21000e0268002800b0b8c1059005174a399c007877305ae0b0c11781d70459000e00580050db6000a005c01b000a018c00d80ad0006002c00280df02ae005c0758bfb026200542a08805185a05846fa80aa802f006c0ab80df00ce04043ff801b015a045c005811b019203ec0018023002e17cc2a0862b00ba0424094888310fe1de43bb8927013217dc0a485cf0ba6132409e813b008e007c10181be8037001400183cd0016008c07e8017036a006c40f88b117f604c461c85f1185a12346fa8e8f004200745518aa1154e2a5c54e8a750cc6009631385dc803b002c0018023000a03f400b801b02620f3461c88b10be2207c2468bfb185a37d47478021036a007401282e300b234540698c7907c2100c15480cf03aa197c5908fe9150d0096575814d1b1e0a8a00ec01d167500860da89b9152a2b6456a8acd15922b3c17b80530545006e00280030db60014001801701fa))) (q (ReplayFast.packedGroup 5 0xb9408982e71722325c2bd801e8023001c02f883f008d003e0148007009a00cc0638069007600ac02d80790006010c01b83ff00620084008809b007a00942a380ef0416003c01f82a31a2e0b94173877512e20a0c64b857a806f001c0238007107a012a014c00701d600a2019c007005a00a604b8046800f008c0038003002720ac00a4007800e008c001802b1d1e03ac05387e312e2325c421802b00820252003c00700460054001802b008a010c01b808101ba0122003c02b00b2001c00980eb108a02a457c89c114fa00b42a39017018a2b2c3f180ef12e625e44b8800d01b62e4464b82e702262e2c2bd82828027051c003c003008a010c01b809100fe01940378007006600a4075808107fe004c0458077028500a60198b490006024403780b100fe074c0218059005200ac41b8053169e2a4459581a10d2e2b7c8a8893f19521942019c003008a010c01b809100de001c03280591cae01f407580810026062c01940598006029c0114029886200b402c8029028d0166218805900e2051a02cc059000501be0398092805310c4001806f012201fc049807d005101c62a8800300de01140218037012201ec049800708de072403a809a800f01c400340298052001a04dc0e9000d024e07f800681230794003408b878a001a043c121000d00ce0198006810b0494003407f80fe001a041c153000d0206633800680f70b0400340738caa001a037d135000d01b62ed800680cb3a4c00340579c02001a029cc63000d014606c8006809f0c5c00340498626001a022c2ed000d010e1db8006806f0d5c003402b8092005200fc6e10611002e00382d5076e319c1ff910480070054001800b00923a3a005c003002e0044421800a802f00dc003401180b60cfc010400b95a60cfc54240038046002c015803d0006005c00a80070042004402d80ef005a03ac025801f1b2e030c490820111aa0382015c0390029006e300802a801700540038023005a03ac40f80110062002c2468843016602e404d8041167e2c3c5428095017617ec48c86630101002e0038003004600c4008802d01d601b4421800b016602e459f8a850cc6026c0208547017500363f1897312e202145c08c97010d0016003847901ae16f47be858701a20d9c68581208007005400d8023002e001c025802d00d20134075804900b600140928025008a0084171800d00061e5401e400d8086014a002c04d0092016c0258411005a01a4334807901d600ec3708dbb12e625e44b88caf115e2e445c0800d004a061401081d5179e0b8c5d2854f0a9a1dbc1f08e0f00090036003802d00d203ac16a800d0042027c00f82e301d2) (q (ReplayFast.packedGroup 4 0x114041804301020ffc04580dd0286013a003c003000e002406480ad016a151c0b081170bea01ac334810900ba034c6a780cf017a022407180bf130624b424180af124e03cc00d80350cba026408540058006008c01c800b010a046c01680df00d60324002805d010602041ff800d011500160758007000602d42a38967119a0014030808c8017001c001802301d6045c2fa803902c202d42a3806700d600b406f86690016046c37180c90022020c040808d026636241ca80e48023001c00180eb022e17d405a854700020174044801d124e07740eb80e500320152005c0030072058401180eb016a151c035802d01be19a400580170155002600180fa800f018c001c0070006004c0114007800e004402686e500120092008c0070012023a007c3b922650026004800300ae0052004c007001e009c0038f310006002c00788370012001a007c00700761b840264007802a000c01183ff011602040218007005601140168031001e0374043804f00da379c0a183b91065003e011802d00060ffc0458081000e00ac006cdff0086011421b84b105a638740a1804f00a211ea003c015000e000c4158022800f001c01980690056016c001804d0052003c02f83510022008400680a700790036003803b0056016c03c854701de36ec006897912e2) (ReplayFast.packedGroup 1 0xc0008023005e31e2000c0150006002c3438411004600b400080df01d600e40078005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456956 : (runProg 6 (evenMask 217) (s2456956,get4 s2456956 0) p2456956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h91 h100 h112 h120 h122 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456956 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3117 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,(R Z3949 u91 91),Z898,Z898⟩,Z1569,Z2339⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3388,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1079,Z4022,Z1079,Z1079⟩,Z1760,(R u121 Z2531 121)⟩,⟨⟨(R Z525 u91 91),Z3651,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1294 u58 58),Z4096,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1947 70),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z700 7),Z3868,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,(R Z2166 u122 122),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u64 Z3221 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z950 u91 91),Z3967,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1615,(R Z2379 u112 112)⟩,⟨⟨(R u65 Z402 65),Z3469,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),(R Z4040 u112 112),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1827 100),Z2570⟩,⟨⟨Z566,Z3724,Z566,Z566⟩,⟨(R Z1344 u59 59),Z4125,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1994 71),Z2725⟩,⟨⟨Z739,Z3897,Z739,Z739⟩,Z1486,Z2214,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u64 Z3274 64),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z994,(R Z3985 u91 91),Z994,Z994⟩,(R u1 Z1647 1),Z2420⟩,⟨⟨Z440,Z3564,Z440,Z440⟩,⟨(R Z1186 u56 56),Z4058,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u100 Z1851 100),Z2617⟩,⟨⟨(R Z602 u5 5),Z3783,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1386,(R Z4144 u112 112),Z1386,Z1386⟩,(R u57 Z2070 57),Z2760⟩,⟨⟨(R u65 Z821 65),Z3913,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,(R u100 Z2269 100),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3337,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4003,Z1035,Z1035⟩,Z1698,(R u57 Z2490 57)⟩,⟨⟨Z472,Z3596,Z472,Z472⟩,⟨(R u57 Z1226 57),Z4077,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1901 u69 69),Z2649⟩,⟨⟨(R u6 Z650 6),Z3830,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1417,Z4166,Z1417,Z1417⟩,(R u121 Z2109 121),(R u120 Z2791 120)⟩,⟨⟨Z863,Z3933,Z863,Z863⟩,Z1534,Z2311,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3124 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3953,Z905,Z905⟩,(R Z1581 u91 91),Z2346⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4026,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1773 100),Z2547⟩,⟨⟨(R Z549 u44 44),Z3691,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1301,Z4101,Z1301,Z1301⟩,Z1952,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z709,Z3876,Z709,Z709⟩,Z1465,Z2170,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3256,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z970,Z3973,Z970,Z970⟩,Z1621,Z2384⟩,⟨⟨(R u65 Z409 65),Z3486,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1836 100),(R Z2588 u122 122)⟩,⟨⟨Z574,Z3739,Z574,Z574⟩,⟨(R Z1348 u59 59),Z4130,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2002 71),Z2733⟩,⟨⟨Z760,Z3901,Z760,Z760⟩,Z1491,Z2220,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u64 Z3283 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z3989,Z1001,Z1001⟩,(R u1 Z1659 1),Z2425⟩,⟨⟨Z448,Z3570,Z448,Z448⟩,⟨Z1194,(R Z4063 u91 91),Z1194,Z1194⟩,Z1869,Z2621⟩,⟨⟨Z616,Z3789,Z616,Z616⟩,⟨Z1390,Z4148,Z1390,Z1390⟩,(R u57 Z2078 57),Z2771⟩,⟨⟨(R u65 Z830 65),Z3919,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,Z2283,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3352,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z4009,Z1043,Z1043⟩,(R u100 Z1720 100),(R u57 Z2499 57)⟩,⟨⟨Z478,Z3613,Z478,Z478⟩,⟨(R u57 Z1234 57),(R Z4082 u112 112),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,(R u120 Z2674 120)⟩,⟨⟨(R u70 Z667 70),Z3839,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,Z2126,Z2796⟩,⟨⟨Z876,Z3937,Z876,Z876⟩,Z1538,(R Z2325 u125 125),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3183 u58 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3959,Z916,Z916⟩,Z1587,Z2362⟩,⟨⟨Z368,Z3437,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4031,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1778 100),Z2557⟩,⟨⟨(R Z553 u44 44),Z3712,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1317 u122 122),Z4116,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1971 7),Z2700⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R (R Z2193 u44 44) u59 59),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3260 u125 125) u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,Z3977,Z976,Z976⟩,Z1634,Z2389⟩,⟨⟨Z421,Z3515,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1841 100),(R Z2593 u122 122)⟩,⟨⟨Z579,Z3760,Z579,Z579⟩,⟨Z1378,Z4134,Z1378,Z1378⟩,Z2011,(R Z2747 u125 125)⟩,⟨⟨Z777,Z3905,Z777,Z777⟩,Z1499,Z2252,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3319,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1011,Z3995,Z1011,Z1011⟩,(R u65 Z1676 65),(R Z2431 u112 112)⟩,⟨⟨Z457,Z3577,Z457,Z457⟩,⟨(R u120 Z1202 120),(R Z4068 u91 91),(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1883,Z2640⟩,⟨⟨Z625,Z3805,Z625,Z625⟩,⟨Z1394,Z4153,Z1394,Z1394⟩,(R u121 Z2093 121),(R u120 Z2781 120)⟩,⟨⟨Z840,(R Z3923 u112 112),Z840,Z840⟩,Z1523,Z2298,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3375,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z4013,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1725,(R u57 Z2506 57)⟩,⟨⟨Z490,Z3620,Z490,Z490⟩,⟨(R u121 Z1252 121),Z4087,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1918 6),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z674 70),Z3858,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1425 u91 91),(R (R Z2141 u44 44) u58 58),Z2817⟩,⟨⟨Z884,Z3941,Z884,Z884⟩,Z1545,Z2329,(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3207 u122 122) u125 125) u128 128),Z35,Z35⟩,⟨Z931,(R Z3963 u112 112),Z931,Z931⟩,(R u64 Z1596 64),Z2374⟩,⟨⟨(R u1 Z379 1),Z3445,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z4035,Z1110,Z1110⟩,Z1786,(R Z2565 u58 58)⟩,⟨⟨Z560,Z3718,Z560,Z560⟩,⟨(R Z1321 u122 122),Z4121,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1978 7),Z2710⟩,⟨⟨(R u71 Z729 71),Z3886,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1482,Z2201,Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u64 Z3267 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z3981,Z982,Z982⟩,(R Z1638 u128 128),Z2394⟩,⟨⟨Z431,Z3534,Z431,Z431⟩,⟨(R u71 Z1156 71),Z4054,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1847 100),Z2610⟩,⟨⟨Z590,Z3776,Z590,Z590⟩,⟨Z1382,Z4139,Z1382,Z1382⟩,(R u120 (R u100 Z2043 100) 120),(R Z2752 u125 125)⟩,⟨⟨Z792,(R Z3909 u91 91),Z792,Z792⟩,Z1509,Z2259,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3327,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1022,(R Z3999 u112 112),Z1022,Z1022⟩,(R u65 Z1684 65),(R u64 Z2445 64)⟩,⟨⟨Z466,Z3589,Z466,Z466⟩,⟨Z1216,(R Z4072 u91 91),Z1216,Z1216⟩,Z1890,Z2644⟩,⟨⟨(R Z631 u69 69),Z3817,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1413,Z4159,Z1413,Z1413⟩,(R u121 Z2102 121),Z2785⟩,⟨⟨Z854,Z3927,Z854,Z854⟩,Z1529,Z2302,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3382,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),(R Z4017 u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1733 100),(R u121 Z2523 121)⟩,⟨⟨Z504,Z3641,Z504,Z504⟩,⟨Z1269,Z4092,Z1269,Z1269⟩,(R u70 Z1940 70),Z2682⟩,⟨⟨Z682,Z3862,Z682,Z682⟩,Z1451,Z2154,Z2821⟩,⟨⟨Z894,Z3945,Z894,Z894⟩,Z1558,Z2334,(R u57 Z3110 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3118 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,(R Z3950 u91 91),Z900,Z900⟩,Z1570,Z2340⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3410,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z4023,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,(R u121 Z2532 121)⟩,⟨⟨(R Z526 u91 91),Z3670,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R Z1295 u58 58),Z4097,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1949 70),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z701 7),Z3873,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,(R Z2167 u122 122),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3237 u59 59),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3968,Z951,Z951⟩,Z1616,(R Z2381 u112 112)⟩,⟨⟨(R u65 Z403 65),Z3470,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1828 100),Z2573⟩,⟨⟨Z567,Z3733,Z567,Z567⟩,⟨(R Z1345 u59 59),Z4126,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1997 71),Z2726⟩,⟨⟨Z746,Z3898,Z746,Z746⟩,Z1487,Z2217,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u64 Z3276 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z998,(R Z3986 u91 91),Z998,Z998⟩,(R u1 Z1649 1),Z2421⟩,⟨⟨Z442,Z3566,Z442,Z442⟩,⟨(R Z1187 u56 56),Z4060,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1852,(R Z2618 u59 59)⟩,⟨⟨Z609,Z3784,Z609,Z609⟩,⟨Z1387,(R Z4145 u112 112),Z1387,Z1387⟩,(R u57 Z2072 57),Z2761⟩,⟨⟨(R u65 Z824 65),Z3914,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,(R Z2272 u112 112),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3339,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z4004,Z1037,Z1037⟩,Z1701,(R u57 Z2493 57)⟩,⟨⟨Z473,Z3598,Z473,Z473⟩,⟨(R u57 Z1229 57),Z4079,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1902 u69 69),Z2651⟩,⟨⟨(R u6 Z653 6),Z3833,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1418,Z4167,Z1418,Z1418⟩,Z2112,(R u120 Z2792 120)⟩,⟨⟨Z872,Z3934,Z872,Z872⟩,Z1535,Z2315,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3954,Z907,Z907⟩,Z1584,Z2348⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4027,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1774 100),Z2548⟩,⟨⟨(R Z550 u44 44),Z3707,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1303,Z4113,Z1303,Z1303⟩,Z1958,(R u120 Z2691 120)⟩,⟨⟨(R u71 Z714 71),Z3877,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,Z2185,(R u120 Z2838 120)⟩⟩,⟨⟨⟨Z88,Z3257,Z88,Z88⟩,⟨Z972,Z3974,Z972,Z972⟩,Z1624,Z2385⟩,⟨⟨(R u65 Z411 65),Z3500,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1144 71),Z4046,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1837 100),(R Z2589 u122 122)⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,⟨Z1375,Z4131,Z1375,Z1375⟩,(R u71 Z2003 71),Z2736⟩,⟨⟨Z763,Z3902,Z763,Z763⟩,Z1492,Z2221,(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 (R Z3286 u56 56) 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z3990,Z1002,Z1002⟩,(R u65 Z1670 65),Z2427⟩,⟨⟨Z450,Z3572,Z450,Z450⟩,⟨(R u120 Z1196 120),(R Z4064 u91 91),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1874 u5 5),Z2623⟩,⟨⟨Z618,Z3792,Z618,Z618⟩,⟨Z1391,Z4150,Z1391,Z1391⟩,(R u57 Z2080 57),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z832 65),Z3920,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1519,Z2285,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3353,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z4010,Z1045,Z1045⟩,(R u100 Z1721 100),(R u57 Z2502 57)⟩,⟨⟨Z480,Z3615,Z480,Z480⟩,⟨(R u57 Z1235 57),Z4083,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),Z2675⟩,⟨⟨(R u70 Z668 70),Z3840,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1422 u91 91),Z2135,Z2797⟩,⟨⟨Z878,Z3938,Z878,Z878⟩,Z1539,(R Z2326 u125 125),(R (R Z3099 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z3960,Z921,Z921⟩,Z1589,Z2363⟩,⟨⟨(R u1 Z370 1),Z3439,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z4032,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1780 100),Z2560⟩,⟨⟨Z554,Z3713,Z554,Z554⟩,⟨(R Z1318 u122 122),Z4117,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1974 7),Z2702⟩,⟨⟨(R u71 Z723 71),Z3882,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),(R (R Z2194 u44 44) u59 59),Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3261 u125 125) u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,Z3978,Z977,Z977⟩,(R Z1635 u128 128),Z2390⟩,⟨⟨Z424,Z3517,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4050,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1842 100),Z2594⟩,⟨⟨Z580,Z3762,Z580,Z580⟩,⟨Z1379,Z4135,Z1379,Z1379⟩,(R (R Z2034 u36 36) u56 56),(R Z2748 u125 125)⟩,⟨⟨(R Z787 u112 112),Z3906,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1500,Z2253,(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3320,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1013,Z3996,Z1013,Z1013⟩,(R u65 Z1679 65),(R Z2432 u112 112)⟩,⟨⟨Z459,Z3578,Z459,Z459⟩,⟨(R u120 Z1204 120),(R (R Z4069 u91 91) u112 112),(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1884,Z2641⟩,⟨⟨(R Z627 u69 69),Z3806,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1395,Z4155,Z1395,Z1395⟩,(R u121 Z2096 121),(R u120 Z2782 120)⟩,⟨⟨Z845,(R Z3924 u112 112),Z845,Z845⟩,Z1525,Z2299,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3376,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),Z4014,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1727,(R u121 Z2516 121)⟩,⟨⟨Z493,Z3632,Z493,Z493⟩,⟨(R u121 Z1260 121),Z4088,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1925 6),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u70 Z676 70),Z3859,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1426 u91 91),(R Z2142 u58 58),Z2818⟩,⟨⟨Z886,Z3942,Z886,Z886⟩,Z1546,Z2330,(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,(R Z3964 u112 112),Z937,Z937⟩,(R u64 Z1597 64),(R Z2376 u112 112)⟩,⟨⟨Z391,Z3446,Z391,Z391⟩,⟨(R u7 Z1118 7),Z4037,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1789,(R Z2566 u58 58)⟩,⟨⟨Z561,Z3719,Z561,Z561⟩,⟨Z1328,Z4122,Z1328,Z1328⟩,(R u71 Z1988 71),Z2719⟩,⟨⟨(R u71 Z730 71),Z3888,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1483,Z2203,Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u64 Z3268 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z988,Z3982,Z988,Z988⟩,(R Z1639 u128 128),Z2395⟩,⟨⟨Z433,Z3545,Z433,Z433⟩,⟨Z1158,(R Z4055 u112 112),Z1158,Z1158⟩,(R u100 Z1848 100),Z2613⟩,⟨⟨Z596,Z3778,Z596,Z596⟩,⟨Z1383,(R Z4140 u112 112),Z1383,Z1383⟩,(R u120 (R u100 Z2049 100) 120),Z2753⟩,⟨⟨(R u1 Z798 1),(R Z3910 u91 91),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1510,(R u100 Z2263 100),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3331,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),(R Z4000 u112 112),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1685 65),(R u64 Z2451 64)⟩,⟨⟨Z468,Z3591,Z468,Z468⟩,⟨(R u57 Z1220 57),(R Z4074 u91 91),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1892,Z2645⟩,⟨⟨Z633,Z3821,Z633,Z633⟩,⟨Z1414,Z4160,Z1414,Z1414⟩,(R u121 Z2104 121),Z2787⟩,⟨⟨Z856,Z3928,Z856,Z856⟩,Z1530,Z2303,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3384,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4018,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1736,(R u121 Z2525 121)⟩,⟨⟨Z507,Z3642,Z507,Z507⟩,⟨(R Z1291 u58 58),Z4093,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1941 70),(R u100 Z2683 100)⟩,⟨⟨Z686,Z3863,Z686,Z686⟩,Z1453,Z2156,Z2823⟩,⟨⟨Z895,Z3946,Z895,Z895⟩,Z1562,Z2335,(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3122 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z3951,Z902,Z902⟩,Z1575,Z2341⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3412,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),(R Z4024 u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1768 u36 36),Z2537⟩,⟨⟨Z527,Z3689,Z527,Z527⟩,⟨Z1296,Z4099,Z1296,Z1296⟩,(R u70 Z1950 70),Z2688⟩,⟨⟨(R u7 Z703 7),Z3874,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R Z2168 u122 122),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3254,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z3969,Z952,Z952⟩,Z1618,Z2382⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4042,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1830 100),Z2583⟩,⟨⟨Z569,Z3735,Z569,Z569⟩,⟨(R Z1346 u59 59),Z4127,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1999 71),Z2729⟩,⟨⟨Z751,Z3899,Z751,Z751⟩,Z1488,Z2218,(R u120 Z2889 120)⟩⟩,⟨⟨⟨Z188,(R u64 Z3277 64),Z188,Z188⟩,⟨Z999,Z3987,Z999,Z999⟩,(R u1 Z1650 1),Z2422⟩,⟨⟨Z443,Z3568,Z443,Z443⟩,⟨Z1191,Z4061,Z1191,Z1191⟩,Z1860,(R Z2619 u59 59)⟩,⟨⟨Z610,Z3786,Z610,Z610⟩,⟨Z1388,(R Z4146 u112 112),Z1388,Z1388⟩,(R u57 Z2074 57),Z2762⟩,⟨⟨(R u65 Z826 65),Z3917,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,Z2276,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3341,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z4005,Z1039,Z1039⟩,Z1710,(R u57 Z2496 57)⟩,⟨⟨Z474,Z3602,Z474,Z474⟩,⟨(R u57 Z1231 57),Z4080,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1903 u69 69),Z2656⟩,⟨⟨(R u70 Z661 70),Z3835,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,Z2117,(R u120 Z2793 120)⟩,⟨⟨Z873,Z3935,Z873,Z873⟩,Z1536,Z2317,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3172 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z3957,Z909,Z909⟩,(R Z1585 u91 91),Z2360⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3432,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4029,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1775 100),Z2553⟩,⟨⟨(R Z551 u44 44),Z3708,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1307,Z4114,Z1307,Z1307⟩,(R u7 Z1962 7),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u71 Z717 71),Z3878,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),Z2188,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3258 u125 125) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z3975,Z973,Z973⟩,Z1625,Z2387⟩,⟨⟨(R u65 Z412 65),Z3509,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1146 71),Z4047,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1838 100),(R Z2591 u122 122)⟩,⟨⟨Z577,Z3758,Z577,Z577⟩,⟨Z1376,(R Z4132 u112 112),Z1376,Z1376⟩,(R u71 Z2004 71),Z2738⟩,⟨⟨Z768,Z3903,Z768,Z768⟩,Z1493,Z2222,(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3317,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z3993,Z1003,Z1003⟩,(R u65 Z1673 65),(R Z2429 u112 112)⟩,⟨⟨Z451,Z3574,Z451,Z451⟩,⟨(R u120 Z1198 120),(R Z4066 u91 91),(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1880,Z2632⟩,⟨⟨Z619,Z3801,Z619,Z619⟩,⟨Z1392,Z4151,Z1392,Z1392⟩,(R u57 Z2081 57),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z834 65),Z3921,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1520,Z2291,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3372,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z4011,Z1048,Z1048⟩,(R u100 Z1722 100),(R u57 Z2503 57)⟩,⟨⟨Z481,Z3616,Z481,Z481⟩,⟨(R u121 Z1249 121),Z4084,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1912 6),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z670 70),Z3841,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1423 u91 91),(R (R Z2138 u44 44) u58 58),Z2804⟩,⟨⟨Z880,Z3939,Z880,Z880⟩,Z1540,(R Z2327 u125 125),(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z3961,Z925,Z925⟩,Z1590,Z2365⟩,⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),(R Z4033 u91 91),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1783,(R Z2562 u58 58)⟩,⟨⟨Z555,Z3715,Z555,Z555⟩,⟨(R Z1319 u122 122),Z4118,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1976 7),Z2704⟩,⟨⟨(R u71 Z726 71),Z3883,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),(R (R Z2195 u44 44) u59 59),Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3263 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,Z3979,Z978,Z978⟩,(R Z1636 u128 128),Z2392⟩,⟨⟨Z425,Z3519,Z425,Z425⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1843 100),Z2597⟩,⟨⟨Z583,Z3763,Z583,Z583⟩,⟨Z1380,Z4137,Z1380,Z1380⟩,(R u100 Z2038 100),(R Z2750 u125 125)⟩,⟨⟨(R Z789 u112 112),Z3907,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1505,(R u100 Z2257 100),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3321,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1017,Z3997,Z1017,Z1017⟩,(R u65 Z1681 65),(R Z2433 u112 112)⟩,⟨⟨Z460,Z3579,Z460,Z460⟩,⟨(R u120 Z1207 120),(R Z4070 u91 91),(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1886,Z2642⟩,⟨⟨(R Z628 u69 69),Z3809,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1401,Z4156,Z1401,Z1401⟩,(R u121 Z2098 121),(R u120 Z2783 120)⟩,⟨⟨Z847,Z3925,Z847,Z847⟩,Z1526,Z2300,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3378,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z4015,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1730 100),(R u121 Z2519 121)⟩,⟨⟨Z496,Z3633,Z496,Z496⟩,⟨(R u121 Z1261 121),Z4089,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1935 70),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z677 70),Z3860,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R (R Z2143 u44 44) u58 58),Z2819⟩,⟨⟨Z889,Z3943,Z889,Z889⟩,Z1547,Z2332,(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3210 u122 122) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z945 u91 91),Z3965,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1608,(R Z2377 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3449,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4038,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1798,(R Z2567 u58 58)⟩,⟨⟨Z563,Z3721,Z563,Z563⟩,⟨Z1334,Z4123,Z1334,Z1334⟩,(R u71 Z1991 71),Z2721⟩,⟨⟨(R u71 Z732 71),Z3890,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1484,Z2206,Z2850⟩⟩,⟨⟨⟨Z141,(R u64 Z3270 64),Z141,Z141⟩,⟨Z989,Z3983,Z989,Z989⟩,Z1640,Z2401⟩,⟨⟨Z434,Z3546,Z434,Z434⟩,⟨Z1163,Z4056,Z1163,Z1163⟩,(R u100 Z1849 100),(R Z2615 u59 59)⟩,⟨⟨Z599,Z3780,Z599,Z599⟩,⟨Z1384,(R Z4141 u112 112),Z1384,Z1384⟩,Z2064,Z2758⟩,⟨⟨(R u1 Z802 1),Z3911,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1511,(R u100 Z2264 100),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3333,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z4001,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1687,(R Z2457 u44 44)⟩,⟨⟨Z469,Z3593,Z469,Z469⟩,⟨(R u57 Z1223 57),(R Z4075 u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1895,Z2646⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1415,Z4161,Z1415,Z1415⟩,(R u121 Z2106 121),Z2788⟩,⟨⟨Z858,Z3929,Z858,Z858⟩,Z1532,Z2304,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3385,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4019,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1744,(R u121 Z2528 121)⟩,⟨⟨(R Z521 u91 91),Z3644,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1292 u58 58),(R Z4094 u112 112),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1944 70),(R u120 Z2684 120)⟩,⟨⟨(R u7 Z694 7),Z3864,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1454,Z2161,Z2824⟩,⟨⟨Z896,Z3947,Z896,Z896⟩,Z1563,Z2336,(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3123 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z3952,Z903,Z903⟩,Z1576,Z2342⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4025,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1769 u36 36),Z2541⟩,⟨⟨Z529,Z3690,Z529,Z529⟩,⟨Z1297,Z4100,Z1297,Z1297⟩,(R u70 Z1951 70),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z706 7),Z3875,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R Z2169 u122 122),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3255,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z954,Z3970,Z954,Z954⟩,Z1619,Z2383⟩,⟨⟨(R u65 Z408 65),Z3483,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),Z4043,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1833 100),Z2586⟩,⟨⟨Z572,Z3737,Z572,Z572⟩,⟨(R Z1347 u59 59),Z4129,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2000 71),Z2730⟩,⟨⟨Z758,Z3900,Z758,Z758⟩,Z1490,Z2219,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 Z3280 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,Z3988,Z1000,Z1000⟩,(R u1 Z1653 1),Z2424⟩,⟨⟨Z446,Z3569,Z446,Z446⟩,⟨(R u120 Z1193 120),Z4062,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1866,(R Z2620 u59 59)⟩,⟨⟨Z612,Z3787,Z612,Z612⟩,⟨Z1389,Z4147,Z1389,Z1389⟩,(R u57 Z2076 57),Z2770⟩,⟨⟨(R u65 Z828 65),Z3918,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,Z2281,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3351,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z4006,Z1041,Z1041⟩,(R Z1716 u36 36),(R u57 Z2497 57)⟩,⟨⟨Z477,Z3610,Z477,Z477⟩,⟨(R u57 Z1232 57),Z4081,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1904 u69 69),Z2662⟩,⟨⟨(R u70 Z664 70),Z3837,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,Z2122,(R u120 Z2794 120)⟩,⟨⟨Z875,Z3936,Z875,Z875⟩,Z1537,(R Z2323 u125 125),Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3173 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3958,Z913,Z913⟩,(R Z1586 u91 91),Z2361⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3433,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z4030,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1777 100),Z2554⟩,⟨⟨(R Z552 u44 44),Z3710,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1312,(R Z4115 u112 112),Z1312,Z1312⟩,(R u7 Z1965 7),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),(R (R Z2191 u44 44) u59 59),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3259 u125 125) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z975,Z3976,Z975,Z975⟩,Z1627,Z2388⟩,⟨⟨Z417,Z3512,Z417,Z417⟩,⟨(R u71 Z1148 71),(R Z4048 u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1839 100),(R Z2592 u122 122)⟩,⟨⟨Z578,Z3759,Z578,Z578⟩,⟨Z1377,Z4133,Z1377,Z1377⟩,Z2005,Z2742⟩,⟨⟨Z771,Z3904,Z771,Z771⟩,Z1494,(R u100 Z2251 100),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3318,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z3994,Z1004,Z1004⟩,(R u65 Z1675 65),(R Z2430 u112 112)⟩,⟨⟨Z453,Z3575,Z453,Z453⟩,⟨Z1200,(R Z4067 u91 91),Z1200,Z1200⟩,Z1881,Z2639⟩,⟨⟨Z622,Z3803,Z622,Z622⟩,⟨Z1393,Z4152,Z1393,Z1393⟩,(R u57 Z2083 57),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z837 65),Z3922,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1522,Z2297,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3373,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4012,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1724,(R u57 Z2505 57)⟩,⟨⟨Z484,Z3617,Z484,Z484⟩,⟨(R u121 Z1251 121),Z4085,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1915 6),Z2677⟩,⟨⟨(R u70 Z673 70),Z3854,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1424 u91 91),(R (R Z2140 u44 44) u58 58),Z2806⟩,⟨⟨Z882,Z3940,Z882,Z882⟩,Z1541,(R Z2328 u125 125),(R (R Z3101 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3962,Z928,Z928⟩,(R u64 Z1591 64),Z2372⟩,⟨⟨(R u1 Z376 1),Z3443,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1105,Z4034,Z1105,Z1105⟩,Z1784,(R Z2563 u58 58)⟩,⟨⟨Z557,Z3716,Z557,Z557⟩,⟨(R Z1320 u122 122),Z4120,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1977 7),Z2707⟩,⟨⟨(R u71 Z727 71),Z3884,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R Z2196 u59 59),Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3265 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,Z3980,Z980,Z980⟩,(R Z1637 u128 128),Z2393⟩,⟨⟨Z428,Z3524,Z428,Z428⟩,⟨(R u71 Z1155 71),Z4053,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1846 100),Z2604⟩,⟨⟨Z586,Z3775,Z586,Z586⟩,⟨Z1381,Z4138,Z1381,Z1381⟩,(R u120 Z2040 120),(R Z2751 u125 125)⟩,⟨⟨(R Z791 u112 112),Z3908,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1508,(R u100 Z2258 100),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3323,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,Z3998,Z1019,Z1019⟩,(R u65 Z1682 65),(R u64 Z2438 64)⟩,⟨⟨Z463,Z3585,Z463,Z463⟩,⟨Z1210,(R Z4071 u91 91),Z1210,Z1210⟩,Z1889,Z2643⟩,⟨⟨(R Z630 u69 69),Z3813,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1412,Z4157,Z1412,Z1412⟩,(R u121 Z2100 121),Z2784⟩,⟨⟨Z849,Z3926,Z849,Z849⟩,Z1528,Z2301,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3380,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),Z4016,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1731 100),(R u121 Z2522 121)⟩,⟨⟨Z501,Z3635,Z501,Z501⟩,⟨(R Z1263 u91 91),Z4091,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1938 70),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z679 70),Z3861,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1450,Z2144,Z2820⟩,⟨⟨Z892,Z3944,Z892,Z892⟩,Z1553,Z2333,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3211,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z949 u91 91),Z3966,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1614,(R Z2378 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3463,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4039,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1826 100),Z2568⟩,⟨⟨Z565,Z3722,Z565,Z565⟩,⟨Z1336,(R Z4124 u112 112),Z1336,Z1336⟩,(R u71 Z1993 71),Z2722⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,Z1485,Z2211,Z2858⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u64 Z3271 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z990,Z3984,Z990,Z990⟩,(R u1 Z1644 1),Z2419⟩,⟨⟨Z437,Z3563,Z437,Z437⟩,⟨Z1174,Z4057,Z1174,Z1174⟩,(R u100 Z1850 100),(R Z2616 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3782,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1385,(R Z4142 u112 112),Z1385,Z1385⟩,(R u57 Z2067 57),Z2759⟩,⟨⟨Z814,Z3912,Z814,Z814⟩,Z1512,Z2265,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3335,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4002,Z1034,Z1034⟩,Z1693,Z2488⟩,⟨⟨Z471,Z3594,Z471,Z471⟩,⟨(R u57 Z1225 57),(R Z4076 u91 91),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1900 u69 69),Z2647⟩,⟨⟨(R u6 Z644 6),Z3824,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1416,Z4165,Z1416,Z1416⟩,(R u121 Z2107 121),(R u120 Z2790 120)⟩,⟨⟨Z860,Z3930,Z860,Z860⟩,Z1533,Z2306,(R Z3050 u91 91)⟩⟩,⟨⟨⟨Z315,Z3386,Z315,Z315⟩,⟨(R u6 Z1077 6),Z4021,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,(R u121 Z2529 121)⟩,⟨⟨(R Z524 u91 91),Z3645,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1293 u58 58),Z4095,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1946 70),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u7 Z697 7),Z3866,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1455,(R Z2164 u122 122),(R Z2830 u56 56)⟩,⟨⟨Z897,Z3948,Z897,Z897⟩,Z1564,Z2337,(R u57 Z3116 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456956 ok2456956)
