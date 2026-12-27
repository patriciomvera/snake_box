import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2473970 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 130857655943338) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 3440961) (lf 3422871587) (lf 3422871587)) (node (lf 35738222026797) (lf 16644522042) (lf 35738222026797) (lf 35738222026797)) (lf 132505178579145)) (node (node (lf 1695889) (lf 62129856946281) (lf 1695889) (lf 1695889)) (node (lf 128104984289447) (lf 3309923) (lf 128104984289447) (lf 128104984289447)) (node (lf 11806208975238779568176) (lf 16913465468) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 136903762026697)) (node (node (lf 5838675991) (lf 140754468831420) (lf 5838675991) (lf 5838675991)) (node (lf 4228243499) (lf 14227767301) (lf 4228243499) (lf 4228243499)) (lf 8412634141899923931268) (lf 6376054863)) (node (node (lf 2214830101) (lf 3227927) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447573) (lf 15033171985) (lf 103916265447573) (lf 103916265447573)) (lf 129207314768067) (lf 131407277777063))) (node (node (node (lf 1597603) (lf 68726792429645) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 3424585) (lf 55528894341157) (lf 55528894341157)) (node (lf 95509714830349899919622172) (lf 15436677192) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6107586579)) (node (node (lf 1712273) (lf 132507192074417) (lf 1712273) (lf 1712273)) (node (lf 58827831877675) (lf 3285391) (lf 58827831877675) (lf 58827831877675)) (lf 106115557105825) (lf 52232909905995)) (node (node (lf 10330428896601853558792) (lf 141303956119745) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8781505959783715651750) (lf 2031621) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 1585320401457348640)) (node (node (lf 2214846487) (lf 3277089) (lf 2214846487) (lf 2214846487)) (node (lf 4362543157) (lf 109961363914776) (lf 4362543157) (lf 4362543157)) (lf 100344827939109294114947140) (lf 136904835916005))) (node (node (node (lf 1237127) (lf 139104396091597) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 3227987) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971885) (lf 15436791894) (lf 139100905971885) (lf 139100905971885)) (lf 118761551593620)) (node (node (lf 15944596496403) (lf 9445818463007429755056) (lf 15944596496403) (lf 15944596496403)) (node (lf 837765199746654370) (lf 3252619) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 53332555817037)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 14228185172) (lf 106114751783081) (lf 106114751783081)) (lf 12101532530700077006856) (lf 1153045214564843680)) (node (node (lf 12819095703) (lf 3162411) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 117659019165736) (lf 106115288604825) (lf 106115288604825)) (lf 6375989319) (lf 136905372803241))) (node (node (node (lf 9887797121271134814212) (lf 7449960527) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 3490139) (lf 1384489) (lf 1384489)) (node (lf 4228341807) (lf 16644833376) (lf 4228341807) (lf 4228341807)) (lf 14967038103)) (node (node (lf 117108525670547) (lf 141303956185273) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 3506559) (lf 11611234469) (lf 11611234469)) (lf 55531042054213) (lf 105181121531399715726917660)) (node (node (lf 102815008792731) (lf 3211535) (lf 102815008792731) (lf 102815008792731)) (node (lf 483379) (lf 16912449543) (lf 483379) (lf 483379)) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 123705863954589) (lf 3522869) (lf 123705863954589) (lf 123705863954589)) (node (lf 11584834534455804051498) (lf 125356405981236) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 53331750412361) (lf 61030076801099)))) (node (node (node (node (lf 286739) (lf 62129722712141) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 3547567) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504349) (lf 117660629778496) (lf 33539064504349) (lf 33539064504349)) (lf 8855378520966094717072)) (node (node (lf 1433759) (lf 62129856913457) (lf 1433759) (lf 1433759)) (node (lf 101716168319113) (lf 3424613) (lf 101716168319113) (lf 101716168319113)) (lf 11806208974138999439392) (lf 123709622395033)) (node (node (lf 84023517438318590189256710) (lf 25636356158) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449600047) (lf 14630469637) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 123710025195727)) (node (node (lf 6241361941) (lf 3473689) (lf 6241361941) (lf 6241361941)) (node (lf 103366442524820) (lf 1884177) (lf 103366442524820) (lf 103366442524820)) (lf 1053962173398212802) (lf 16040911047))) (node (node (node (lf 172037) (lf 132507057873125) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 3195211) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187741) (lf 117661971955796) (lf 106115557187741) (lf 106115557187741)) (lf 51132995624981)) (node (node (lf 3422724115) (lf 141303419347153) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 3408241) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 12765570287955625000986)) (node (node (lf 84122774184073) (lf 1157563659344150720) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416622121) (lf 1105937) (lf 35737416622121) (lf 35737416622121)) (lf 8486466154191170060422) (lf 123710025179345)) (node (node (lf 4228112411) (lf 3195173) (lf 4228112411) (lf 4228112411)) (node (lf 4362543129) (lf 123155503644696) (lf 4362543129) (lf 4362543129)) (lf 14027432133) (lf 132506789404873))) (node (node (node (lf 40134926082057) (lf 9298240007368016167116) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782947) (lf 3473749) (lf 2751782947) (lf 2751782947)) (node (lf 9298010295745849426076) (lf 138552827412566) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 52232641470487)) (node (node (lf 46732801122323) (lf 203416228479026) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 3375485) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 68725718605909)) (node (node (lf 7969822190145161576584) (lf 3547567) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132503030833321) (lf 15033171975) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013063) (lf 6778806339)) (node (node (lf 1318945) (lf 3522861) (lf 1318945) (lf 1318945)) (node (lf 864792845361676440) (lf 15436415016) (lf 864792845361676440) (lf 864792845361676440)) (lf 14027448523) (lf 9150666052579048063144))) (node (node (node (lf 1679517) (lf 132507192090831) (lf 1679517) (lf 1679517)) (node (lf 31339370061863) (lf 3342685) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405487) (lf 131956697071716) (lf 106115691405487) (lf 106115691405487)) (lf 119311441764553)) (node (node (lf 117110136316053) (lf 2072701) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685025453) (lf 1089553) (lf 12685025453) (lf 12685025453)) (lf 97926681115943859833552900) (lf 53332690034767)) (node (node (lf 120409073885339) (lf 3326223) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 12080021521) (lf 1482805) (lf 1482805)) (lf 58829979639883) (lf 13134568224772871192612)) (node (node (lf 106113677893785) (lf 3473719) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584834533905444192282) (lf 16644472884) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 62127843418185) (lf 13355938164705535475754)))) (node (node (node (node (lf 1204357) (lf 59930565189677) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 3227973) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738221977645) (lf 15436611648) (lf 35738221977645) (lf 35738221977645)) (lf 5839167571)) (node (node (lf 1187857) (lf 13577312605488242360368) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 3178857) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389105) (lf 8265118743802991411352)) (node (node (lf 963853893275631750) (lf 141304224751857) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819243183) (lf 15301640197) (lf 12819243183) (lf 12819243183)) (lf 47834057990211) (lf 122610245099727)) (node (node (lf 10537361557) (lf 3195163) (lf 10537361557) (lf 10537361557)) (node (lf 4228325399) (lf 16107315312) (lf 4228325399) (lf 4228325399)) (lf 6241755211) (lf 1071984270166769830))) (node (node (node (lf 1220741) (lf 139104127639781) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 3342667) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021045) (lf 15436775508) (lf 139100906021045) (lf 139100906021045)) (lf 1531274456545771540)) (node (node (lf 3422773267) (lf 141303419314353) (lf 3422773267) (lf 3422773267)) (node (lf 129204361732267) (lf 3506545) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933327044768) (lf 122610245001371)) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (node (lf 62125695672361) (lf 11275395112) (lf 62125695672361) (lf 62125695672361)) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 6375858207) (lf 3211559) (lf 6375858207) (lf 6375858207)) (node (lf 31339638497305) (lf 131951596797976) (lf 31339638497305) (lf 31339638497305)) (lf 1695823) (lf 128108608430249))) (node (node (node (lf 110512261243017) (lf 9298226494919463764140) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 3408215) (lf 96218610196643) (lf 96218610196643)) (node (lf 35738356244511) (lf 128657491050586) (lf 35738356244511) (lf 35738356244511)) (lf 1540282755446358038)) (node (node (lf 46732801187861) (lf 16644882646) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 3473789) (lf 3288703013) (lf 3288703013)) (lf 42336097181763) (lf 53332555767885)) (node (node (lf 32437673615379) (lf 3227913) (lf 32437673615379) (lf 32437673615379)) (node (lf 8855234388183685070992) (lf 1884167) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906181) (lf 13060772240729089523746)) (node (node (lf 35736342732825) (lf 3211569) (lf 35736342732825) (lf 35736342732825)) (node (lf 1116998273120665752) (lf 138549740404776) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 13893198023) (lf 9150666052578913616040))) (node (node (node (lf 385041) (lf 131407411994831) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582308) (lf 3375457) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 105565935485086) (lf 16108011632) (lf 105565935485086) (lf 105565935485086)) (lf 136904298930391)) (node (node (lf 7822230218758660702340) (lf 208915598639164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906349229) (lf 11274616837) (lf 15906349229) (lf 15906349229)) (lf 117111747289283) (lf 6510338135)) (node (node (lf 120409073868947) (lf 3490067) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538930286629) (lf 12885426193) (lf 33538930286629) (lf 33538930286629)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 7084274890716363292816) (lf 3391803) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (lf 101553901283135817486237712) (lf 131407546245323)))) (node (node (node (node (lf 1335431) (lf 62129722662989) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 3227975) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311901) (lf 138551351017536) (lf 68723839311901) (lf 68723839311901)) (lf 6107619411)) (node (node (lf 663569) (lf 132507192107217) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 3441003) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744817) (lf 52233044189211)) (node (node (lf 18143619768341) (lf 141304224686273) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 15704342533) (lf 16040452267) (lf 16040452267)) (lf 127007083520195) (lf 1843297)) (node (node (lf 12684861589) (lf 3522845) (lf 12684861589) (lf 12684861589)) (node (lf 1396146674166186006) (lf 92369177608216) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 7315529805) (lf 57731139051561))) (node (node (node (lf 188423) (lf 139104127639725) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 3178833) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138589) (lf 138552693194836) (lf 106115557138589) (lf 106115557138589)) (lf 119311307415701)) (node (node (lf 10403094675) (lf 9445818464107210014896) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 3424627) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 122060489179290)) (node (node (lf 119309428007061) (lf 3260675) (lf 119309428007061) (lf 119309428007061)) (node (lf 91882494649641645491191824) (lf 12885426183) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 57729796874309) (lf 141302345375905)) (node (node (lf 14966595743) (lf 3408169) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184565) (lf 102265856147496) (lf 136902151184565) (lf 136902151184565)) (lf 7449747535) (lf 136904835899593))) (node (node (node (lf 630789) (lf 62129856929871) (lf 630789) (lf 630789)) (node (lf 783718705347707014) (lf 3539287) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 532543) (lf 125359358771296) (lf 532543) (lf 532543)) (lf 122610110881991)) (node (node (lf 86321931657363) (lf 16712016089) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 3383707) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 68725987057693)) (node (node (lf 10404368998033204142098) (lf 3260685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 434227) (lf 16107044871) (lf 434227) (lf 434227)) (lf 7969930299079227113608) (lf 59930162520133)) (node (node (lf 87045020344130017658339344) (lf 3391797) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 33539064487979) (lf 116560312827956) (lf 33539064487979) (lf 33539064487979)) (lf 16040714439) (lf 61030211084331))) (node (node (node (lf 647199) (lf 1080995317913600174) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 3490145) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356162593) (lf 16644915306) (lf 35738356162593) (lf 35738356162593)) (lf 136903762043033)) (node (node (lf 1677910035) (lf 140754468831420) (lf 1677910035) (lf 1677910035)) (node (lf 3288719399) (lf 12482723845) (lf 3288719399) (lf 3288719399)) (lf 125907840344261) (lf 6376087639)) (node (node (lf 2214830107) (lf 3227925) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608782356) (lf 14362001425) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 2617548835) (lf 3277117) (lf 2617548835) (lf 2617548835)) (node (lf 103366643761306) (lf 125356808634426) (lf 103366643761306) (lf 103366643761306)) (lf 123709085573321) (lf 130857723322570))))) (node (node (node (node (node (lf 155655) (lf 1941613) (lf 155655) (lf 155655)) (node (lf 6644097059) (lf 3473729) (lf 6644097059) (lf 6644097059)) (node (lf 35738222026781) (lf 138550948364346) (lf 35738222026781) (lf 35738222026781)) (lf 132506252353741)) (node (node (lf 1302663) (lf 62129856946257) (lf 1302663) (lf 1302663)) (node (lf 101716705222821) (lf 3342691) (lf 101716705222821) (lf 101716705222821)) (lf 11806208975238779568160) (lf 119311307448473)) (node (node (lf 2080563219) (lf 7449862207) (lf 2080563219) (lf 2080563219)) (node (lf 7449468971) (lf 14228168788) (lf 7449468971) (lf 7449468971)) (lf 8412670170696942895236) (lf 6376054815)) (node (node (lf 4093911069) (lf 3375385) (lf 4093911069) (lf 4093911069)) (node (lf 101716973625493) (lf 15033573472) (lf 101716973625493) (lf 101716973625493)) (lf 981897982156300482) (lf 15638257863))) (node (node (node (lf 873787397950718084) (lf 68726792429613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 3457353) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 95509714816837451367415836) (lf 128656283091016) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 102157552558725185994768402)) (node (node (lf 1204243) (lf 132507191877809) (lf 1204243) (lf 1204243)) (node (lf 32438747488291) (lf 3309935) (lf 32438747488291) (lf 32438747488291)) (lf 141300197728433) (lf 52232909905947)) (node (node (lf 10330428900450345598984) (lf 141303419248833) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1450033) (lf 2031749) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 12986944728738600452128)) (node (node (lf 4228128799) (lf 3326241) (lf 4228128799) (lf 4228128799)) (node (lf 3825639465) (lf 116558433779736) (lf 3825639465) (lf 3825639465)) (lf 14027432139) (lf 128108608659657))) (node (node (node (lf 1368199) (lf 139104396091565) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 3375445) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971869) (lf 128657222615126) (lf 139100905971869) (lf 139100905971869)) (lf 14295793812)) (node (node (lf 29138736029715) (lf 811091) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 3449251) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 68725987057755)) (node (node (lf 7969714099905612644488) (lf 3449251) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030849705) (lf 14362001415) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614661) (lf 9445746397715736690848)) (node (node (lf 14966579351) (lf 3195179) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184553) (lf 119858042454056) (lf 136902151184553) (lf 136902151184553)) (lf 7449731143) (lf 132506789159081))) (node (node (node (lf 1286289) (lf 7449960495) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 3178845) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228341791) (lf 138553498501216) (lf 4228341791) (lf 4228341791)) (lf 14430036119)) (node (node (lf 117110136283283) (lf 141303956054201) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992683) (lf 3539327) (lf 12684992683) (lf 12684992683)) (lf 55531042086981) (lf 105181121517887267174711324)) (node (node (lf 120407194837147) (lf 3244303) (lf 120407194837147) (lf 120407194837147)) (node (lf 417827) (lf 16912539772) (lf 417827) (lf 417827)) (lf 1663051) (lf 13134568226422340206660)) (node (node (lf 106113677910169) (lf 3359031) (lf 106113677910169) (lf 106113677910169)) (node (lf 11584834534455804051482) (lf 15436513332) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 62127843434569) (lf 61030076801067)))) (node (node (node (node (lf 548883) (lf 62129722712109) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3424579) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 119859653066816) (lf 68723570860085) (lf 68723570860085)) (lf 8855446076609906966672)) (node (node (lf 1695903) (lf 13577312605488510992464) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 3457381) (lf 101716705222793) (lf 101716705222793)) (lf 106115691421881) (lf 136904298930329)) (node (node (lf 87421443301523) (lf 210014103650366) (lf 87421443301523) (lf 87421443301523)) (node (lf 91277957943850287122169894) (lf 14630821978) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 43435608825923) (lf 123710025195679)) (node (node (lf 6241624093) (lf 3490073) (lf 6241624093) (lf 6241624093)) (node (lf 101167217803412) (lf 1884305) (lf 101167217803412) (lf 101167217803412)) (lf 1679437) (lf 16040911015))) (node (node (node (lf 303109) (lf 139104396091627) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 3244363) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472891) (lf 119860995244116) (lf 139101174472891) (lf 139101174472891)) (lf 46734814781461)) (node (node (lf 5570207763) (lf 141303419347121) (lf 5570207763) (lf 5570207763)) (node (lf 10994520702001000833058) (lf 3441009) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 12765570287955624935450)) (node (node (lf 101715094462613) (lf 1157563658807279808) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688745) (lf 1187975) (lf 62125695688745) (lf 62125695688745)) (lf 8486466157489772093574) (lf 141302345490649)) (node (node (lf 6375596059) (lf 3227941) (lf 6375596059) (lf 6375596059)) (node (lf 3825541145) (lf 125354526933016) (lf 3825541145) (lf 3825541145)) (lf 15906513101) (lf 132506789404841))) (node (node (node (lf 79790579942186610048679940) (lf 9298240007368016167084) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154452519) (lf 3490133) (lf 3154452519) (lf 3154452519)) (node (lf 9298023808193998979228) (lf 123159932829786) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 47834326425623)) (node (node (lf 29139004497941) (lf 2040039) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 3391869) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 51133398294557)) (node (node (lf 7969822190145161560200) (lf 3383707) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607917) (lf 15033491552) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147913) (lf 6778806307)) (node (node (lf 35736342749209) (lf 3457327) (lf 35736342749209) (lf 35736342749209)) (node (lf 1116998273120764072) (lf 128654135607336) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14027448519) (lf 8855486620552901755048))) (node (node (node (lf 1679533) (lf 132507192090799) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 3277151) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691405471) (lf 16644866148) (lf 106115691405471) (lf 106115691405471)) (lf 136903762043093)) (node (node (lf 117110136348821) (lf 68726792364093) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 1187973) (lf 15906250925) (lf 15906250925)) (lf 112713432342723) (lf 6510338139)) (node (node (lf 102815008776339) (lf 3391763) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834789) (lf 12080783412) (lf 33538661834789) (lf 33538661834789)) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 123705863938201) (lf 3506487) (lf 123705863938201) (lf 123705863938201)) (node (lf 105016045559979) (lf 138550545711156) (lf 105016045559979) (lf 105016045559979)) (lf 62128917192781) (lf 13355938164705535279146)))) (node (node (node (node (lf 1335429) (lf 68726792478797) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3342661) (lf 1351717) (lf 1351717)) (node (lf 35738221977629) (lf 128655746220096) (lf 35738221977629) (lf 35738221977629)) (lf 6107603027)) (node (node (lf 139273) (lf 13577312604388730732592) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 3211625) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389089) (lf 9150562459341049888920)) (node (node (lf 963857191877664902) (lf 141304224751841) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16040468655) (lf 15301910628) (lf 16040468655) (lf 16040468655)) (lf 12027628456416746422278) (lf 122610245099679)) (node (node (lf 12684861595) (lf 3244315) (lf 12684861595) (lf 12684861595)) (node (lf 4228276247) (lf 2031633) (lf 4228276247) (lf 4228276247)) (lf 7315497035) (lf 1908841))) (node (node (node (lf 1351813) (lf 130307900350669) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 3375437) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021037) (lf 128657088397396) (lf 139100906021037) (lf 139100906021037)) (lf 1531270608053633044)) (node (node (lf 5570256915) (lf 132506789224625) (lf 5570256915) (lf 5570256915)) (node (lf 102815948431523) (lf 3539313) (lf 102815948431523) (lf 102815948431523)) (lf 9445602263833815416992) (lf 14899962058)) (node (node (lf 119307817394325) (lf 3195139) (lf 119307817394325) (lf 119307817394325)) (node (lf 62126769446957) (lf 12080021511) (lf 62126769446957) (lf 62126769446957)) (lf 57729259987013) (lf 141302345490593)) (node (node (lf 10805829787) (lf 3227943) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 16644243480) (lf 35737953443865) (lf 35737953443865)) (lf 5436465227) (lf 136905372803301))) (node (node (node (lf 6198790635083801870468) (lf 9298240007367613317292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 3424599) (lf 127004935774371) (lf 127004935774371)) (node (lf 4362592315) (lf 131956025983066) (lf 4362592315) (lf 4362592315)) (lf 1540278906820018198)) (node (node (lf 83417800140907063963435012) (lf 17249018089) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094042157) (lf 3506557) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 68725987057749)) (node (node (lf 50031738740763) (lf 3178765) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855301943827497320592) (lf 1884295) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595131529) (lf 1876069)) (node (node (lf 53328528777241) (lf 3244337) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531963) (lf 102266661453876) (lf 1531963) (lf 1531963)) (lf 14966972619) (lf 1925227))) (node (node (node (lf 647185) (lf 131407411994799) (lf 647185) (lf 647185)) (node (lf 89464347826474012186542088) (lf 3408225) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 105015844126878) (lf 2031846) (lf 105015844126878) (lf 105015844126878)) (lf 123709622509721)) (node (node (lf 7822230220957683957892) (lf 1711436585126035516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8707709976289488486564) (lf 11275378728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 53332690001951)) (node (node (lf 837756402579759250) (lf 3522835) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538930286613) (lf 12886089792) (lf 33538930286613) (lf 33538930286613)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 8264866511433774596240) (lf 3440955) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 104466222637226) (lf 117660227125306) (lf 104466222637226) (lf 104466222637226)) (lf 101553901350691461298487312) (lf 131407546245291)))) (node (node (node (node (lf 1597575) (lf 62129722662957) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 3342663) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810925) (lf 117661166649416) (lf 68723570810925) (lf 68723570810925)) (lf 5839151171)) (node (node (lf 1187977) (lf 132507192107185) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 3457387) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744801) (lf 51133398278219)) (node (node (lf 31337759301653) (lf 141304224555201) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819226791) (lf 15704563818) (lf 12819226791) (lf 12819226791)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 846764701413228692) (lf 3178785) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1396149973103722518) (lf 98966247473176) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6241755205) (lf 62129453998121))) (node (node (node (lf 319495) (lf 139104396091621) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 3211601) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472885) (lf 119861129461846) (lf 139101174472885) (lf 139101174472885)) (lf 14497259716)) (node (node (lf 10403111059) (lf 8892402629997261095088) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 3473779) (lf 129204361715875) (lf 129204361715875)) (lf 5570601027) (lf 14698496154)) (node (node (lf 101715631349897) (lf 3293443) (lf 101715631349897) (lf 101715631349897)) (node (lf 91882494649641645356941328) (lf 12886007872) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 12101424440460528091144) (lf 1153045214564909264)) (node (node (lf 10671579287) (lf 3424553) (lf 10671579287) (lf 10671579287)) (node (lf 101716973658265) (lf 105564391079976) (lf 101716973658265) (lf 101716973658265)) (lf 5302214727) (lf 136904835899561))) (node (node (node (lf 368669) (lf 62129856929839) (lf 368669) (lf 368669)) (node (lf 1035920284480454790) (lf 3359067) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362592303) (lf 15436873824) (lf 4362592303) (lf 4362592303)) (lf 14967054551)) (node (node (lf 99516071190675) (lf 16712016057) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 3408255) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 68725718556749)) (node (node (lf 10404369013426501156891) (lf 3293453) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3959857203) (lf 16107233392) (lf 3959857203) (lf 3959857203)) (lf 8560226109437932765320) (lf 59930162520101)) (node (node (lf 87046200935750735069642768) (lf 3424565) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 33539064422427) (lf 117659824472116) (lf 33539064422427) (lf 33539064422427)) (lf 16040845519) (lf 59930565173323))) (node (node (node (lf 647215) (lf 1080995317645164718) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 3514795) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738222010401) (lf 138554169589866) (lf 35738222010401) (lf 35738222010401)) (lf 123709622493385)) (node (node (lf 47830433718291) (lf 17181941948) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228259887) (lf 12885426181) (lf 4228259887) (lf 4228259887)) (lf 125908377215173) (lf 52232909938719)) (node (node (lf 1946378261) (lf 3277077) (lf 1946378261) (lf 1946378261)) (node (lf 11363446580124630417428) (lf 14362484822) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 127558718357668)) (node (node (lf 2885984291) (lf 3350935) (lf 2885984291) (lf 2885984291)) (node (lf 104466155389082) (lf 15436562490) (lf 104466155389082) (lf 104466155389082)) (lf 132505178595529) (lf 130857723322538))))) (node (node (node (node (node (lf 286727) (lf 62129722712165) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 3506497) (lf 3422904355) (lf 3422904355)) (node (lf 68723839311931) (lf 109964048269376) (lf 68723839311931) (lf 68723839311931)) (lf 132506252353737)) (node (node (lf 1433735) (lf 62129856946225) (lf 1433735) (lf 1433735)) (node (lf 97318121808009) (lf 3375461) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238779502624) (lf 136903762026649)) (node (node (lf 5838659603) (lf 25636487262) (lf 5838659603) (lf 5838659603)) (node (lf 4228243495) (lf 14362001413) (lf 4228243495) (lf 4228243495)) (lf 8412670172895966150788) (lf 105784551419033653416149022)) (node (node (lf 6241394717) (lf 3408153) (lf 6241394717) (lf 6241394717)) (node (lf 103915996881045) (lf 15301640209) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 15638257831))) (node (node (node (lf 1089541) (lf 110016382146554406048989228) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 3490121) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187765) (lf 131954818023496) (lf 106115557187765) (lf 106115557187765)) (lf 1744981)) (node (node (lf 1543675923) (lf 141303419347177) (lf 1543675923) (lf 1543675923)) (node (lf 58827026554915) (lf 3342703) (lf 58827026554915) (lf 58827026554915)) (lf 141300197728417) (lf 50033349713947)) (node (node (lf 10330428900450345582600) (lf 1157563659344281824) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 26941189365801) (lf 16912449541) (lf 26941189365801) (lf 26941189365801)) (lf 7896134315035445444742) (lf 1585320401457250336)) (node (node (lf 6375612447) (lf 3424547) (lf 6375612447) (lf 6375612447)) (node (lf 3825639449) (lf 117657945423896) (lf 3825639449) (lf 3825639449)) (lf 13758980293) (lf 128108608659625))) (node (node (node (lf 1630343) (lf 139104127590605) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 3391829) (lf 1368103) (lf 1368103)) (node (lf 7084401006900703232156) (lf 131955757547606) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 118761551593620)) (node (node (lf 46730922074131) (lf 811059) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944578930204834) (lf 3187075) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97322144410151951708749891) (lf 53332555816989)) (node (node (lf 7969822190145161576596) (lf 3482023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132504104607919) (lf 14362402902) (lf 132504104607919) (lf 132504104607919)) (lf 119310502125765) (lf 1153045214162190496)) (node (node (lf 14966841503) (lf 3260715) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 123156577386536) (lf 136902151184537) (lf 136902151184537)) (lf 7449862223) (lf 136904835670185))) (node (node (node (lf 1417361) (lf 13503521126143666798638) (lf 1417361) (lf 1417361)) (node (lf 31338833174565) (lf 3195229) (lf 31338833174565) (lf 31338833174565)) (node (lf 516143) (lf 15436906596) (lf 516143) (lf 516143)) (lf 999917878962077846)) (node (node (lf 99516339658901) (lf 136904835801273) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 1105925) (lf 15906218155) (lf 15906218155)) (lf 97926090784102505085681668) (lf 1826911)) (node (node (lf 102814874558611) (lf 3260687) (lf 102814874558611) (lf 102814874558611)) (node (lf 417811) (lf 10201735192) (lf 417811) (lf 417811)) (lf 58829174317131) (lf 13134568226422340206628)) (node (node (lf 123705863954585) (lf 3408183) (lf 123705863954585) (lf 123705863954585)) (node (lf 11584834534455803985946) (lf 128654940913716) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62128917192783) (lf 61030076604459)))) (node (node (node (node (lf 548899) (lf 68726792478821) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3178821) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 123158187999296) (lf 68723570860077) (lf 68723570860077)) (lf 8855446076609906933904)) (node (node (lf 1695919) (lf 13577312605488510992432) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 3506533) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421857) (lf 136903761928345)) (node (node (lf 118208171548823) (lf 210014103650366) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702699) (lf 15033171973) (lf 11879702699) (lf 11879702699)) (lf 47833655337027) (lf 123710025162959)) (node (node (lf 85837127663781805736280084) (lf 3522841) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103366241058964) (lf 15704662122) (lf 103366241058964) (lf 103366241058964)) (lf 5436448843) (lf 131407143297191))) (node (node (node (lf 565253) (lf 132507057873101) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 3260747) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665325) (lf 123159530176596) (lf 103916399665325) (lf 103916399665325)) (lf 51132995510293)) (node (node (lf 1812127763) (lf 132507057660081) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 3457393) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 12765561280206010400794)) (node (node (lf 119307280507029) (lf 1157561459784024256) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446959) (lf 10201653272) (lf 62126769446959) (lf 62126769446959)) (lf 8486466157489704943750) (lf 123710025179297)) (node (node (lf 4228112407) (lf 3309861) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542185) (lf 15436283928) (lf 35737953542185) (lf 35737953542185)) (lf 15906480325) (lf 136904835915977))) (node (node (node (lf 79791760533807327459983364) (lf 8855504637150434525356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436131) (lf 3539285) (lf 3154436131) (lf 3154436131)) (node (lf 1564735) (lf 125358956118106) (lf 1564735) (lf 1564735)) (lf 52232641372183)) (node (node (lf 46731190542357) (lf 2040023) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009387) (lf 3416479) (lf 4094009387) (lf 4094009387)) (lf 111063963566275) (lf 68725718605901)) (node (node (lf 1269787) (lf 3178761) (lf 1269787) (lf 1269787)) (node (lf 132504104607913) (lf 15301640199) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013061) (lf 7181459523)) (node (node (lf 53328528793625) (lf 3522863) (lf 53328528793625) (lf 53328528793625)) (node (lf 1116998273120764056) (lf 131952670539816) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 14966989007) (lf 9150634525732254580904))) (node (node (node (lf 918828892453732484) (lf 132507192058063) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128485) (lf 3318163) (lf 57727649128485) (lf 57727649128485)) (node (lf 105565935583406) (lf 138553766936676) (lf 105565935583406) (lf 105565935583406)) (lf 119311441764505)) (node (node (lf 6641530511650192507012) (lf 208915598770268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992677) (lf 10200743941) (lf 12684992677) (lf 12684992677)) (lf 117111478853827) (lf 53332690034719)) (node (node (lf 120407194820755) (lf 3424531) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834773) (lf 12482723857) (lf 33538661834773) (lf 33538661834773)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 123708011454621) (lf 3522871) (lf 123708011454621) (lf 123708011454621)) (node (lf 105016045559963) (lf 105565599039546) (lf 105016045559963) (lf 105016045559963)) (lf 62128917192777) (lf 13355929156955920744490)))) (node (node (node (node (lf 1597573) (lf 68726792478765) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3162439) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311925) (lf 131954281152576) (lf 68723839311925) (lf 68723839311925)) (lf 5704933443)) (node (node (lf 270353) (lf 132507192107241) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 3359083) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 9150593986187843141784)) (node (node (lf 963857191810515078) (lf 141304224751809) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11745452199) (lf 1884165) (lf 11745452199) (lf 11745452199)) (lf 113812943986883) (lf 1008928926440472734)) (node (node (lf 10805813397) (lf 3277083) (lf 10805813397) (lf 10805813397)) (node (lf 1396149973103820838) (lf 2031761) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 5436448837) (lf 62129454227529))) (node (node (node (lf 1613957) (lf 130307900350637) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 3457359) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021021) (lf 131955623329876) (lf 139100906021021) (lf 139100906021021)) (lf 12544200348022960848916)) (node (node (lf 82814444134824463330082835) (lf 141303419117745) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204227498147) (lf 3359091) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 122060489179290)) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (node (lf 62126769446953) (lf 12080701492) (lf 62126769446953) (lf 62126769446953)) (lf 40136939708425) (lf 123709622460577)) (node (node (lf 10805829783) (lf 3309863) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703145) (lf 138548666662936) (lf 106115288703145) (lf 106115288703145)) (lf 5436465223) (lf 132506789388489))) (node (node (node (lf 7379382255801213173892) (lf 1957999) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 3473751) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592303) (lf 16644784218) (lf 4362592303) (lf 4362592303)) (lf 1540282755446259734)) (node (node (lf 83418980732527781374738436) (lf 17249018073) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315267629) (lf 3539325) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 53332555767837)) (node (node (lf 50031738707987) (lf 3195149) (lf 50031738707987) (lf 50031738707987)) (node (lf 8855301943827497287824) (lf 15704342535) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107668971721) (lf 57731139264581)) (node (node (lf 53330676293661) (lf 3309873) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638710399019) (lf 105565196386356) (lf 34638710399019) (lf 34638710399019)) (lf 16040714443) (lf 61030211084387))) (node (node (node (lf 647175) (lf 1080995317913796814) (lf 647175) (lf 647175)) (node (lf 89464347826477860678582280) (lf 3440993) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1581121) (lf 16913318012) (lf 1581121) (lf 1581121)) (lf 136903762043081)) (node (node (lf 7822230220957885309060) (lf 141304224653501) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1433647) (lf 12080021509) (lf 1433647) (lf 1433647)) (lf 125908377182403) (lf 6510338127)) (node (node (lf 981871590655615122) (lf 3178773) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339638464533) (lf 14227767313) (lf 31339638464533) (lf 31339638464533)) (lf 120410282221763) (lf 129757943210180)) (node (node (lf 8265006124671624773776) (lf 3522875) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 104466222637210) (lf 119859250413626) (lf 104466222637210) (lf 104466222637210)) (lf 114912858317001) (lf 130307900137643)))) (node (node (node (node (lf 1335443) (lf 68727060930637) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 3375433) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810909) (lf 123158724870216) (lf 68723570810909) (lf 68723570810909)) (lf 5839151123)) (node (node (lf 1319057) (lf 141303419363561) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 3309933) (lf 1400875) (lf 1400875)) (lf 106115557171361) (lf 51133398278171)) (node (node (lf 18143619751945) (lf 141303956250849) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 16107044869) (lf 16040452263) (lf 16040452263)) (lf 127007486189767) (lf 53332555735073)) (node (node (lf 1302559) (lf 3211553) (lf 1302559) (lf 1302559)) (node (lf 1396149972701069334) (lf 102264782405656) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7315497029) (lf 1621353596925313064))) (node (node (node (lf 581639) (lf 132507057823949) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 3244369) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472877) (lf 123159664394326) (lf 139101174472877) (lf 139101174472877)) (lf 118761551593620)) (node (node (lf 84672462880915) (lf 9445818464107209818288) (lf 84672462880915) (lf 84672462880915)) (node (lf 129205167055019) (lf 3506547) (lf 129205167055019) (lf 129205167055019)) (lf 6644342851) (lf 122060489179290)) (node (node (lf 119307817394313) (lf 3326211) (lf 119307817394313) (lf 119307817394313)) (node (lf 106114751783085) (lf 13422878792) (lf 106114751783085) (lf 106114751783085)) (lf 12101532526851584983048) (lf 1013431976446263456)) (node (node (lf 12819095707) (lf 3457321) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280873) (lf 109962437656616) (lf 136901614280873) (lf 136901614280873)) (lf 6375989323) (lf 128108474212521))) (node (node (node (lf 630813) (lf 7584211023) (lf 630813) (lf 630813)) (node (lf 1035923583082487942) (lf 3391835) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4362592287) (lf 128657893703776) (lf 4362592287) (lf 4362592287)) (lf 14564384919)) (node (node (lf 117108257235091) (lf 16711884985) (lf 117108257235091) (lf 117108257235091)) (node (lf 90673421238059478307651620) (lf 3441023) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 46734412161093) (lf 68725718556701)) (node (node (lf 10404369013426501148690) (lf 3326221) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3557187619) (lf 2031623) (lf 3557187619) (lf 3557187619)) (lf 8560262138234951729288) (lf 55531981545509)) (node (node (lf 87046201075363972919820304) (lf 3473717) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 34638576115739) (lf 119858847760436) (lf 34638576115739) (lf 34638576115739)) (lf 8781650092566125297862) (lf 59930565173291))) (node (node (node (lf 9961593105864873607174) (lf 1076488969238724782) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 3162467) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738221944865) (lf 16644964464) (lf 35738221944865) (lf 35738221944865)) (lf 136904298930389)) (node (node (lf 2080579607) (lf 140754468831420) (lf 2080579607) (lf 2080579607)) (node (lf 7449485359) (lf 12885991488) (lf 7449485359) (lf 7449485359)) (lf 125908377247941) (lf 6376087631)) (node (node (lf 4093878299) (lf 3326229) (lf 4093878299) (lf 4093878299)) (node (lf 11363464594523139899412) (lf 14630469649) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 129757741613220)) (node (node (lf 6644080675) (lf 3375425) (lf 6644080675) (lf 6644080675)) (node (lf 1548349) (lf 128655343566906) (lf 1548349) (lf 1548349)) (lf 132506252353743) (lf 1071986469458493610))))) (node (node (node (node (node (lf 548871) (lf 68727060930667) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 3522881) (lf 6644129827) (lf 6644129827)) (node (lf 33539064504365) (lf 116561118134336) (lf 33539064504365) (lf 33539064504365)) (lf 8265082710607389065360)) (node (node (lf 1695879) (lf 62129856913489) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 3391845) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238511067168) (lf 136904298930377)) (node (node (lf 5838725143) (lf 25636487230) (lf 5838725143) (lf 5838725143)) (node (lf 7449468967) (lf 14362386518) (lf 7449468967) (lf 7449468967)) (lf 8412670172896167501956) (lf 123710025195735)) (node (node (lf 4093878293) (lf 3424537) (lf 4093878293) (lf 4093878293)) (node (lf 103366442524836) (lf 15302008932) (lf 103366442524836) (lf 103366442524836)) (lf 1053962173398221003) (lf 128108608413863))) (node (node (node (lf 73733) (lf 110016824881924623227781164) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 3162443) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187757) (lf 16644636744) (lf 106115557187757) (lf 106115557187757)) (lf 51132995625029)) (node (node (lf 1812111379) (lf 132507057856721) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 3375473) (lf 58827831894059) (lf 58827831894059)) (lf 141300197630113) (lf 12765570287955625001034)) (node (node (lf 88520954929301) (lf 1157563659344281792) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695688749) (lf 16912523388) (lf 62125695688749) (lf 62125695688749)) (lf 8486430125394151096454) (lf 1585320401323032608)) (node (node (lf 2080595991) (lf 3178789) (lf 2080595991) (lf 2080595991)) (node (lf 4362543145) (lf 119856968712216) (lf 4362543145) (lf 4362543145)) (lf 15906480331) (lf 136905372803303))) (node (node (node (lf 1122313) (lf 139104127590573) (lf 1122313) (lf 1122313)) (node (lf 25841275035683) (lf 3424597) (lf 25841275035683) (lf 25841275035683)) (node (lf 9298023808194401632412) (lf 16644751446) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1761367)) (node (node (lf 29139004465171) (lf 679987) (lf 29139004465171) (lf 29139004465171)) (node (lf 1417261) (lf 3219847) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 51133398294605)) (node (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751766697) (lf 14630469639) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 7181475939)) (node (node (lf 8191210140627843104918) (lf 3309867) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614182553) (lf 125355600674856) (lf 136901614182553) (lf 136901614182553)) (lf 100949364644900102929465414) (lf 9150666052579048063176))) (node (node (node (lf 1417373) (lf 132507192090855) (lf 1417373) (lf 1417373)) (node (lf 57727112241189) (lf 3277149) (lf 57727112241189) (lf 57727112241189)) (node (lf 516127) (lf 128658162139236) (lf 516127) (lf 516127)) (lf 123709622509781)) (node (node (lf 117108525703317) (lf 1153058409375531192) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 1089543) (lf 11879686309) (lf 11879686309)) (lf 97926681079912863791333380) (lf 53332690034775)) (node (node (lf 120407060603027) (lf 3293455) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840803) (lf 11274616849) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 13134550210374361710628)) (node (node (lf 123708011454623) (lf 3424567) (lf 123708011454623) (lf 123708011454623)) (node (lf 11584825526706189451290) (lf 131953475846196) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 53331750395977) (lf 13355938164705535475786)))) (node (node (node (node (lf 9518817198302440767492) (lf 59930565189709) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 3195205) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860061) (lf 125357211287616) (lf 68723570860061) (lf 68723570860061)) (lf 8855446076609772716176)) (node (node (lf 927837191354318982) (lf 13577312605488510795824) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289417) (lf 3539301) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744829) (lf 9150593986187843240136)) (node (node (lf 711652314142883974) (lf 210014103650366) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702695) (lf 15033475168) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 10805813403) (lf 3162395) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163456660) (lf 16107044881) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 15503777959))) (node (node (node (lf 1122437) (lf 132507057873069) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 3293515) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665309) (lf 125358553464916) (lf 103916399665309) (lf 103916399665309)) (lf 1531274456545771588)) (node (node (lf 3422740499) (lf 141303419314385) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 3482023) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595480224) (lf 12765570287405265141786)) (node (node (lf 119307817394327) (lf 3162371) (lf 119307817394327) (lf 119307817394327)) (node (lf 35737416605737) (lf 11274616839) (lf 35737416605737) (lf 35737416605737)) (lf 1646665) (lf 141302345490641)) (node (node (lf 6375596055) (lf 3162407) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542169) (lf 128653061865496) (lf 35737953542169) (lf 35737953542169)) (lf 1062963875027697860) (lf 136904835915945))) (node (node (node (lf 79791760605864921497911300) (lf 9298240007368015970476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10846892702916925472774) (lf 3359063) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4362592315) (lf 15436824666) (lf 4362592315) (lf 4362592315)) (lf 1540282755446358086)) (node (node (lf 46732801155093) (lf 1892567) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 3441021) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 68725718605853)) (node (node (lf 50031738724379) (lf 3211529) (lf 50031738724379) (lf 50031738724379)) (node (lf 7084346957107568115856) (lf 15301927012) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035269) (lf 7181459491)) (node (node (lf 53330676293663) (lf 3178801) (lf 53330676293663) (lf 53330676293663)) (node (lf 1116994424494424216) (lf 16644374568) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 16040730831) (lf 9150666052579047833768))) (node (node (node (lf 253969) (lf 132507192058031) (lf 253969) (lf 253969)) (node (lf 89462576903014139050622984) (lf 3342687) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 105565935583390) (lf 15705358442) (lf 105565935583390) (lf 105565935583390)) (lf 123709622509769)) (node (node (lf 7822122132367603810436) (lf 208915598770236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218149) (lf 10201636888) (lf 15906218149) (lf 15906218149)) (lf 125907571876035) (lf 53332690001999)) (node (node (lf 120409073901723) (lf 3473683) (lf 120409073901723) (lf 120409073901723)) (node (lf 29140480991253) (lf 12483436602) (lf 29140480991253) (lf 29140480991253)) (lf 12175328513094859710530) (lf 130307766132901)) (node (node (lf 123708011454617) (lf 3359035) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399583387) (lf 109963645616186) (lf 103916399583387) (lf 103916399583387)) (lf 101553310987325458780586000) (lf 13355938164155175485482)))) (node (node (node (node (lf 1204359) (lf 68727060930661) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3211591) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311917) (lf 16644571200) (lf 68723839311917) (lf 68723839311917)) (lf 5704933395)) (node (node (lf 401425) (lf 141303419363565) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 3391851) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691323553) (lf 1794139)) (node (node (lf 1253401) (lf 141304224686305) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 1884293) (lf 12819226795) (lf 12819226795)) (lf 118210990497987) (lf 1004422578034032798)) (node (node (lf 12684894365) (lf 3391773) (lf 12684894365) (lf 12684894365)) (node (lf 1396149973103820822) (lf 16912449553) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 6241787981) (lf 62129454227497))) (node (node (node (lf 73735) (lf 139104127639757) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 3490127) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138605) (lf 16644735060) (lf 106115557138605) (lf 106115557138605)) (lf 1531274456545656852)) (node (node (lf 10134659219) (lf 9445818464107210014928) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 3391859) (lf 129205167038635) (lf 129205167038635)) (lf 4765294659) (lf 14899962010)) (node (node (lf 119307280490633) (lf 3227907) (lf 119307280490633) (lf 119307280490633)) (node (lf 91880723694654925561987088) (lf 12482723847) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 57729796874311) (lf 141302345441441)) (node (node (lf 12819112095) (lf 3375401) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703129) (lf 98967321215016) (lf 106115288703129) (lf 106115288703129)) (lf 6376005711) (lf 132506789388457))) (node (node (node (lf 7379454313395251101828) (lf 7584211051) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 3490135) (lf 127005338427555) (lf 127005338427555)) (node (lf 4362592287) (lf 138553095848026) (lf 4362592287) (lf 4362592287)) (lf 12617996332616565440534)) (node (node (lf 83418980840616371454885892) (lf 17249018041) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094009381) (lf 3359103) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 68725987057741)) (node (node (lf 10404224882845128286226) (lf 3244301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8855301943827363070096) (lf 15704580202) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443769540) (lf 57731139264549)) (node (node (lf 53330676293657) (lf 3375413) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638710399003) (lf 109963242962996) (lf 34638710399003) (lf 34638710399003)) (lf 14966972615) (lf 61030211084363))) (node (node (node (lf 385055) (lf 1080995317913796782) (lf 385055) (lf 385055)) (node (lf 89464347826477860678565896) (lf 3473761) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356260897) (lf 131957099724906) (lf 35738356260897) (lf 35738356260897)) (lf 119311441666201)) (node (node (lf 1237015) (lf 17181941996) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 12080685108) (lf 3288719403) (lf 3288719403)) (lf 117111747322053) (lf 6510338079)) (node (node (lf 1286173) (lf 3195157) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608782372) (lf 14228267092) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 129757943210148)) (node (node (lf 1335331) (lf 3195197) (lf 1335331) (lf 1335331)) (node (lf 855787295844155546) (lf 123157785346106) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709085573325) (lf 131407411765419)))) (node (node (node (node (lf 1597587) (lf 68727060930605) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 3408201) (lf 55528894308389) (lf 55528894308389)) (node (lf 95507501207548606221221916) (lf 125357748158536) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 6107586627)) (node (node (lf 1450129) (lf 132507192074449) (lf 1450129) (lf 1450129)) (node (lf 32438747504683) (lf 3342701) (lf 32438747504683) (lf 32438747504683)) (lf 141300197728441) (lf 51133398212635)) (node (node (lf 10330428900450345598996) (lf 141303956250817) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040583343) (lf 16107217008) (lf 16040583343) (lf 16040583343)) (lf 127008023060679) (lf 1585320401457348688)) (node (node (lf 2214846491) (lf 3244321) (lf 2214846491) (lf 2214846491)) (node (lf 1515577) (lf 105563317338136) (lf 1515577) (lf 1515577)) (lf 7315628109) (lf 132506789404901))) (node (node (node (lf 1122439) (lf 132507057823917) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 3342673) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472861) (lf 125358687682646) (lf 139101174472861) (lf 139101174472861)) (lf 14497259668)) (node (node (lf 1220629) (lf 9445818464106941382832) (lf 1220629) (lf 1220629)) (node (lf 129205167022243) (lf 3539315) (lf 129205167022243) (lf 129205167022243)) (lf 5033746499) (lf 53332555817045)) (node (node (lf 119309428072601) (lf 3350935) (lf 119309428072601) (lf 119309428072601)) (node (lf 132503030849709) (lf 14227767303) (lf 132503030849709) (lf 132503030849709)) (lf 12101532530700077023240) (lf 1153045214564909216)) (node (node (lf 14966579355) (lf 3522857) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280857) (lf 116559507521576) (lf 136901614280857) (lf 136901614280857)) (lf 7449731147) (lf 136905372803273))) (node (node (node (lf 630829) (lf 7584210991) (lf 630829) (lf 630829)) (node (lf 1035923583015338118) (lf 3440987) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 516155) (lf 131956428636256) (lf 516155) (lf 516155)) (lf 122609976533143)) (node (node (lf 99516339626131) (lf 141303956185305) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 3473791) (lf 11879686315) (lf 11879686315)) (lf 55530505183301) (lf 105180088500219139439820828)) (node (node (lf 87421711769747) (lf 3162383) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557187603) (lf 2031751) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443769480) (lf 59930430971973)) (node (node (lf 106113677910173) (lf 3506485) (lf 106113677910173) (lf 106113677910173)) (node (lf 32439015923739) (lf 123157382692916) (lf 32439015923739) (lf 32439015923739)) (lf 1712209) (lf 59930564976683))) (node (node (node (lf 1302673) (lf 1974385) (lf 1302673) (lf 1302673)) (node (lf 97318121824393) (lf 3228003) (lf 97318121824393) (lf 97318121824393)) (node (lf 96716463925156082222497824) (lf 138554572243056) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 123709622493337)) (node (node (lf 47830836387863) (lf 16980476092) (lf 47830836387863) (lf 47830836387863)) (node (lf 3154468903) (lf 13422862408) (lf 3154468903) (lf 3154468903)) (lf 7822338331541218279556) (lf 6376087583)) (node (node (lf 6241361947) (lf 3211543) (lf 6241361947) (lf 6241361947)) (node (lf 11363464596172608667668) (lf 14630920282) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 16040927463)) (node (node (lf 2886000675) (lf 3408193) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026805) (lf 131953878499386) (lf 35738222026805) (lf 35738222026805)) (lf 123709085556937) (lf 129758144315562))))))
set_option maxRecDepth 524288 in
private def p2473970 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c2651c00f1946266a728c88b15af2b5c56c8aa69c9f21ec3fc4e4d81d2052a725cd9311e139264768e479b2624124dfc9bf04ed391639088f11c872b2c5394e4186b20dda71fc0e3071911de23b87209c7b0f2c07483d09c77028404f89110f4e22fa71cc7a110f538de0eb87209c6b033c1bd4e338bda1c7a718c4591b0e0e54717cadd13cf2b0c4f34e2d843e0ddc6828cea9c5706043904e2994ae29ec4f54e2794a22b3455b4e2587fa23c24a3c37b13be251c5258e0a9b0336047054e238c2238860678e0b1297252c5214e199c320de270fc3351119387642a88ba9c3718443174e199afe275a70bc857120938563a388051ae3215c6b887649c27358c3b24e1187fa23fa707c9e317293836378871e9c1718443184e098bda215c4454e078b0a1aca702c5850d79345e2298d16949f23345bd4a0795c6120c4a4c949140d252e4a58a4f1c0704043284e0190aa37fe37889049bfb04046fdc361072d32266448a889bf317b44454df78bda224a5b7c44d08be12bc2158b6e9beb137c3b14df389aa143429e4df18c3624ba6f7c1011bdb113c1cb4deb922e24026f4c80311fd379e30a86171949278e4658b8a9307278c56c89829bcb20344774de3922223da6f0c361119133d61ca8cf513cd14d63298535024132f600789b112672b1c4994935926a136c65e4ddf83aa32be657807c9bbb0d641cb4ddb839e115c2434dd981960de2691c0cf1a45375e37286b692a7254c0304dd58dca1d026e9c6111ba3033c3184dcf89c21d8a498ca8b0ec524be498892e9b9b10544784dcb819e0de2551c07d10ca259c5368aa29b930a8415486a90d4e053c0aa856b0ace3292485c4531215327e64f856c944f2b145134dc7899216942824db5923236d26e2c74718e6219c63c4dc391e22b244a58ad7192d35763018d5c9a2310fc6884dc18b5616a43ba4dbd9b7a36fe42288f69b7b347c47b4dbb83da1cfa6d6cc590ce230fa5decdad1b762ef43cb8c1e9b771e6c3ca8bc69b7302740508b7b170619c43a14dad9b5a31a26d9c8f7108a211c6d94db78f2600cc01a8aff0f321dec5894db591ee210c4208db380da36c621f88fa9b5f0ec402481249b5b30943cc8bcc9b5730843cc8bc89b531bac62a4da7878207bc0a44da58d121d0a6c6c43b071127666c689d89b470c7414c4da19182367e18988b69b3b094414b4a23955e288a6cdc8030ee9366622f8d549b2f11644834d9591da364e6808ac89b23200c4474d8f9afa2c826c6cacd1371362e3788d869b13358c3b44d8788b224226c2ccf70c9d360e5618a529b0332fc3274d7f95b2293a6bec8cb162935ee11b8d798f6e1dda4fbcac713ed35de11b87b710521dda6a3c5b71a8d34561da8d149adb00b40148d6c9aeb10941c34d1d9a3a2c824b4ca6f127f01f449f89689a3b040468e4d7388160f8a6b8cd63120935be4a18636948b29145668a729adb1b4c31b4d6b886223fa6b4c17107f5359e21588fa9acb20f403649bf929226fa4ddcac31375358e6808a849ac3356c4784d5f89f61dd26aec83d118135064208d409ab732244ed4d599912291a6abcd251601355637889089aa724146a8cd0114e1353e6a289849a9b0c6c0474943948e1c9c4a18a74997732ec56b4d4b9a8a27fa6a4c6351601351e2dc89049a8b2b344ec4d439a02241a543cacd150d3506421806c931729ec4c54cf599ea241a69fc3fd07e934f627b863a9a77278c56c89fc931f2b144c74d39838a11c269bc9090b8a241a69ac07d02b225844c8cac7132134ce21d88fa9a63193c2e189049a5f21744824d2d92962b5c4844d2b869a12c2694c43107e9349e1c2877c9a4b00b40148d238c2218ca4dec40511e125164a289bc9a4313c431d4d1f908e01b268ec8cd1609346e4c88ac712fd2b2e5668aca9a3334044eb4cf1805a00a46784d178dd6242268ac34d0965344e1bd89e192922782688c43d00d9343e4a38a4a951718cc524ca8b155e2922686c37b1a17292c684ca7b13bd341e5668a449a0b33144ee4d0389f618ea680cad915ad33fe36188f093672b044d94cfd87c227be4a589ee944b251c5124cfb906223e267cc83b11ed33de5298cf595862b7250ccac1143133ce48b88f699e3184c3194cef932a271655089c499db0d6c205837699d713843b34ce986b22b5c56e894b1286275c4fe89e706f2120c08c839699cf0bdc1554ce5944e2b145064ce38ef61ddc2d6883f00d933863bd87770b5a13fa66fc2bf100133763a388050fd12a5656c8a9499b7169c172806c99b3169c35d4cd78d6633562d388f699a72ea40678bde991b32340074cd1817e18c2667c16107e9333605f837a99970fd4664c1c50d6d331e0b886b6998b25145454cc382020e5a660c4e10c5d32fe65d8a4e928325044ec8378997b24cc0074cbb9296290a65cc77d0eea1eec11d4cb7886a326a65ac7fb10020bc42d3806c99670c6c1084cb184260842657c961195b0184655c93512a932a649880c9125f24bc0074ca78b021ffa652c00f00c224bc562895299472b144974ca195b2278a64fca27158a28e264ec2e507e5326e41c883700d9326621283f4992f117c4834c95902e324e20a88ee99231454647c57b0999323603e8933158e2582645c96100f932264a18ace990f13243fc4c85846e1dea641c031017206440b9807f00d9) (ReplayFast.packedGroup 6 0x272655a88c8934b2aec464475194fa1d424ccca830ea1265e53f875092e72a043a846239482188a2e3ca350b8d25c651b85c68b4328cc2d044c594161312185c9cb061525be4e6830a85bb272416e4209934a08220c6c997031925ae4cc818c816b25ac05a496d92da02d24b3c973016925964b880b492bb25bc05a407d92ce01f24acc96500f901864ae806092af255c030493d92b20182007c93d001d24ee49d800e927324e40074937926e003a7c2c6111c0533a61d28ce89c5b1e647164eb9808a3ae2789c3c71e253bf61e38efc9b77246c6dd41098072042219cc09706710cee04b833a83b302540ec41dd812a07720edc09503b5035601480d481af00a406b4337812e0cda111c02b044508960158224849f00ec1274513807a144a273c02d09cd139601684e48bdf02642f7404d804e0132025c027009517ce04c85f28be302642f8404f804e013a069c02901a53c2e1708f0a9eff0ee46ba409f813e3dfa76bc3b51dad3abe0508eae8c1b0284306452d808a14b2292c0450a4914a602285288a5701142954527808a149a281c0350a05015e01f80568c1f028430746078142181a305c0a10c151826050860881db00c407640f1806203c2077c03101dd03ce01880f286a3027c1a8434f813e0d3a1aac09f06a90d5e04f835683e302740f84053807e014a02ac03f00a9339e1648ce683e702740f9410f8082043a089c04102250446020811084bb010c12e42598086096208ac041022913fe01a84fe81eb00c407a4353813e0d4a121c033048507d604e81f484b7010c12d425f8086097a282c0350a09140601a85008a0f00d428342418066090211ec033047908fe019823e847700cc11d4ee3813a3b8a787c0311e1d3a8e2d28ea29b8f00d46e34f83845208cc1614f81918a0d8c11187649eff0b7c1a94f7d90661dda7bdc1d7075e120a7bcc05102913dde3a0873b03de1a4a7bacad7120d3dce0f484b29ee3176c2e688be9edf22e42e788c09edb15fc43887f89ed70e946614a9b955e2a6a7b4c6e50e793d9e0b486b69ecb169c35c4f6380a2052a7b0cd011c2d3d7e513856c9ebb1fd435d4f5b86ee276e56189da9eb31be46154f3f846a1dda54bcacd152d3c360c784ac92c3091478649559e86218403e8961158e255479f8815102601827abc2af06413d5641987f90b4a1dd27a9cc31119630da7a8c1bf07e93d3e30c8c289e9b180c3a04f4b905a20bc0364f49856e0fca4afc95f00f93d1e2b987f89e8b0b94161453f8bbe1c92274c53f0a8212dc2744f438db23d0620e88f09e7f23bc476841d08361b5c0304f3d86120c1c1ca4f3b88ce3ce637b89089e6f032c20e83789e6b06241bc4f33841a0fca4adc06114da256a798c6f91e5f18643274f2d91861d8a795c80711dd3ca63618c2a9e4f1cd44604f25917216ac45f4aad8bda39446ff4a77955a2abc53b4f2395962942510cac3144214fa769ced311153c8670b8d931cb53c7e36b88ec9e3b253c499c933001d32ae19b806119562742508cac114213c6e17d82f907293c661fe83f29e2f231c7014a0f958e283a78ac42b11f13c4e3e28f118d1a239a786c85512063c32787c0b9032203ca786c6550a121e42785c20d04813c2602881409e0f232c6184f05841e0fca781c2c307e53c066ff8eff95ae223277ec0510d1a052277dc6c311d93be60808ba29def33dc7014ef59b2623ba779c2e107e53bc64678c309ddf17fc39e4eed84260a6a775c2bf07e53ba61fe84aa9dcf10942564ee5919a30a2771c1b3031e07ca770c1e702de071a76fc18f07e93b7630c8c2a9db7248c30288be9db320b43fc4ed7846e35d276ac88d1da723bc768cacb15513b3e27c87749acb0fec1f981931969212e41f8d6490932124035884a942b2b1450a4ecd8eca1dac3a484e49d971e5c70f4ec986c2117c1f14ec780d2019c4264ec591f611be35b86b305e2064c66a806c88db11bc044846c9d872b3c53a86d911e2060c3904ec188ce3afe38189089d7b394464b4ebb978a317c5fb833508a6120275cc5250b96176445d4eb786320b0a377c6ef0e4a16d43274eb580d201ac2224eb387160e1c0cc80ee99c33384758c0350ef53abe2d58606956f2adc4644ead84561dda6a6c0431a992fbe5f88bef17ea33063098cc09d570ba42224ea98cd618fa753c74718dd389e0c986ba9bc337847138e0292bf2b144af4ea59a0a0dda751c4c90b093a8601881991a813a7e4648e270c9d3a7601880350c853a6e1ad83769d3318bc52487669d2f11644864e958232382a53cca7914f62b846c34e93901a23b2748c33511253a3e40b84e11d1b23b46ac862e948f2b0c5234a8995862a224c3cac3130d3a2e19a84869d132b3c743cac314413a165678e8393ce0e5a4f6ca0913d93a0642a87fa9cff0f042544e7d83ae1c9a73dc21f06f538ee42a8e3b17152dbe04f809d16dd294e4768acf1586294c3274e7990aa241a73bc8571ca2385a73acadf112239ce5578aac9ce3232c43d4e6f8f6a357a684c2370f4a1dea525ca4b1a120de2736c453120d39ae4028e649cd32b3414e89f107c136166c289049ccf04041d48e0308b238a41cb4e658e8e1d92731c7a50ee9258e4b1807c9cc31e7c3ba4e5f9aa21c8272eca7b14f1396e40388ec9cb3075c7018e530e41395e40187769cab102c4784e539afe)) (q (ReplayFast.packedGroup 6 0x184c5168d07146a2fbc3178e0b0d521a9c29784db01a203247f58a0b1afe2b845388909120a1c840d185bf06123fb67dd81569fd7193c3288fe5034e28dc0ab835d1fd324dc4c94a2d97e22fdc5fa86130d7e2db459b8a5114e62b6c32786510e3e1c8448489050b6a0684184893f12b2286c4ca8fe90d52297c5238a2c9fd30684056817902ad28b65f88bf50c262fdc35f8bef0c5e14bc26d851287bb3edc5168bd917be2f8457a8b3316d22f745ed86bf0c263f3c6838a350c5e1aa435384e109b6054c0aa8fe90c9e282c5708909120a11841ee85bf191628dc3a589329fd33f9451b83671fad3f963a58fd6945b28b47834fc191ee23ec21f8c9a945b0d6c7db8a2d169a2e1462c8c3f189a1afc30c8fcf1a0e28d451b862f1c161aa435384bd019e054c2c78fc10c9e3f947f3c5bb141b139c5068a150a253f065058d7f15c229c4484846108a63f027f2c64f0a621c7c5388fe39a022d8a7e8c98112c528b67e88a2d1fc3232c5e44fdf96c63f7651b8ada945b3edc7e98a2d1f8d3f6e66a84cd0b5a23da7e3c8cb18b528b630986bf145a2944539864f0ca21c7c3908d8f03420e8c04c85b5007a087c3098fdb0e921d2c7ea8a43149a28244f086a90d4e3a6c0a781550b1a3f1a7eac74b0e9200f43178e0b09c203247ea4fdb8132087c309835b139627344648a5f1a1e278435486a71c162b3474d814f0b1a033c2038fd983b233c649e89a0945b1afc309835b1a0e351451a8a3719e218bc7058acd0d521a9c3a4874b0e8e138427180d1019e03240a98fd70c9e35fc538871f0e4216cc0ec856f145a26827ebc03d0b763f56289800f14353f4e4658c409fa33edc6258bc318760e8c308821f16fa2d1c5848fcd1f9f2b6c5b14fcd86b6341c6a28a3706f63a6c3a4874b01a20324203892f12a63f2e3688fc989c618ba7e2cfb7186e2c846308bcf16ba31ac62a8c01188e2fa435f861306b63efc7cd8add15b62b8452389cb146a39747e28e0a928f033c4a34fc7880e32927e2c7490e961aa439080a702f6033c49781531f87266c0ec4fc18c261afc38f87211a8e25644d081d902f206043548631148e297a7dfc453159a3ef668c89089f7726446454fb9945215ba566c3ff15993ede7da8c4b0df230f27dac6eb0de230ea7d9c36107293ec663086c318a93ebe2e685d70abd3eb615f8d6483a72c846308b5d172631f45d987210e3e074c0e68fab8bd617946574fa98a9a154445d4fa781d610e41c44fa5820219527d1c4c90d753e860dc81f29f3f212c03684fd0ef93e7618c831d04213e6e5b18c009f330afc7a587fa9f2f3d2c3fc4f95811a174c4008ac305813e4e2eb85d309993e460e181129f1f17343064f8d8bae14b27c0cb631f013e2e0df81728103020403f87149f133a9c7c3c80d0ec53e066c38bec9e1729fc5308eb18e8e1d8a5a2cb4518ee20346344dbd80663ac25b1c45f12112d7e2ed887b16b7022438a4b57810e020c38a4b53913a22943fc4b4f8386045204dc79718d5015e04d805696970e9c1d48b98968b201c40b8c669683039c31f4b2d979e30045f48b2d18d52cf60808ba6957b2af447688ef08162f7c3618bdc96770d441758b3585be1fea598c4c909e22ca2575c01d15d52cb6205881715e6356c4774b2b80d205ca325c64b07312ca63fc8ac310a52c9e3be8abf841a2afa579c21f19d92bae0718ae587160e24176823c95b316042bc85010c752af655e88ec959b0d6c1d6821f06ed2b1e22783a709012b162c084cc95871fe417288009583075c1d98488957f0b8411d4abd97ee1b0c5fa4a778e4629dc4494abb86b23e0255cc91b1b79008e58f8022956f2c1c55b4ab596062ad2557cafd155d2a865938aa095072c3c5414a8196462a0253fcb1b14fd29f657f8a7c94f72bdc53d4a6d95de29b2532cb1714c929865898a6094bb2bcc52e4a5b95d6296a52bcae914ad00fe017803e93f700944fd409f80663c2a047c30d013d015e017805680a700bc0294055805e0152026c0930099012e049804a809f024c027404d806e0132025c0370095013e01b804e8037006c04740198032023a00bc017011d008e5ad8022956f2d140114ab59682008a557cb3b00452a865b1802295072d2c0114a8196be008a53fcb57004529f659e802294f72cd40114a6d965a008a532cb53004529865a7802294bb2cc40114a5b9656008a52bcb290045021604280228107020c0114045808a008a021c043004500fe01f802293f72b940114087810e008a020c041004501864fd8060801f27ec00749a393f6268a4bec9fb12f901f6536807c927729b449d4a2f94da28ba4accaa112b124f6550893c92732a8449c4a2d954228b24cbcac1132d188e5608622926f2b0449b49ab958226aa4c0cac1130125e6560897892a32b044a84a41958e2992514cac71451270e56389c293532b1c4d44977958e25da3a8cac50ea1270656289c0935f2b144d749cb9586272a262cac309890826561820892db2b0c4b64a37959a2ada0c6cacd031902d656680b4946b2b3452e49f1959a27c24e4cad91391282656c8a5a92df28244b742dd94120b724b5ca0912d5259e504896693eb28244fa498d941226324b8ca7b12e1259653d8964946729ec5304a0b94f6295a2e3caaf0b8d0c2e557830a91932afc46449cd957a23224e5cab91191) (ReplayFast.packedGroup 6 0x1bc4772446f91f611bc47b4b7796062ddc1ad86971c4e30bc6d98c0708a60ffc1d690091211401605390049c4f2c0c5bb821f1f7e301c6da8c350f2e38547e08c3280c70d6c1e98b6f119a018a5b7c8fb11ee0bc474e8ec51c4e20c4422806d0326066435d86430103174c751406391f623dc17883fd07a6018c5bd8081088a1adc5b7814d1aaa415682783e29c4f23ec47b82f11d3a3b14713819900da335435d905381723e2a713c2f11d3a18fc32186810b5a140403684c91c4d2f5e2708bd6a0a3215c64b504f93ea2b8a826c7a118b5412e10f8fcc9a1b1afc309835b1a1a374410a821b1486341c50489c914e61aa4353871f029e0554261858d1949412636a86d11959408e1ad9022a08f0dec461862b0ecd379e10a821b1bcd262651189889a1b033c6868dd0864b130c56d8a3515c637243a785670ad21f6c499892f12a6322c203821b064a0b72822c4c31f7e1d1c3a58933001e267451881d90e4616342d9856ea087185430b892ea083303c3d08c10a07f40d451b903d8c4224da73bc8050bda39da81dc8cf179140e65c48b51195d40de298871ea06b1d3430f8a36a067133c80fc66d0c750f5e80f902d07ad40c636085e78bce1c7a817c2130eed40b64678c72a0571dec3ba82ef047540a66e08606a04f2f3c8078c7ca04b0cd42405023880e408610d8376a03f23341eb4b6d866a2b024bec02900560dea1eec7a10f6640342f68c7087af3edc1ee875307ae25f461c8c5718c62fac62486bf06b62d8c4cfc61115ba2b845238d8316da272a4bec97d188e25f45f48fb712fa3154630835b0ea62d8c30c8add15c2291c6c189cb1cba193c4cf8c36966f397438f499f8d7e2cda4becfd30ea63edc80d899f17ca2f645ef8bdd0c221afc5b18add15b62b845238d83146a3974318862f0c9e194435386a90e3e1c8405284b70ace053c298811909ce034c4be8a12933f3ff44cf8fc6a03b18cc1bd84cf04261dea80dc83111ed267e7db899f14162b845b1499f8c321d4c32788cb06b630c435f899f16c5406667b8904a02f033c35f8630933f2b745708a471396397459b43d787ba267c1eb8fc4a02b35547bd901392922b8a1ebc3d72023232c5f143d787ae3f1a807c335075a1202806c7a10f723082805c3c511cd0f5e7db8fd307ae3ff2804cadd15b62b8c4ed89f11292401e1bc83e31ef6120c0bc80a7033e40160ac80d512f2264a801c45f072d3ff64658c4e87af0f5c7f04ffb87420de25c5cadb12090f5e30c835b0c4a0f5c22983ad07fe355456e8adb15c6276c6c189cb13e2252474d83790c9e19441f18f7b00560854052803d0982053c5b443d79ffa232c1eb8b17171630447fd8db518e13fee5c586190c4a385c42b8add15b62b7c57089db1b0628d47398e5d0c9e194428490052006308434084fb1ff5400e58a8b5117121d3c3a686190f36400a802cb1516a22e243a7874d0c321e4c3dc8c21200717b4287888b1fd61f6c0aa86ae9ffb232c7fe4ffb91ce15741e2805287af18641ad86251d3e28dc4e489cd14a229cc56d89d7146619444848d8f07ae084c4658ffb1ffb2c5c5c58c111f8231ba7fdce1718e220ec7fbc7b30eed267e640899f17d13fae007892f143625d42898e330d8a1b047f5821b12a5267e6238bcf1f6e3fdc7fe8c6118aa2b8c4a48ffb13e235141ad862516422d744cf8453075a0ffc7bd837907c60f8474d8481029e05540fd821b065203544ba89c1125e1d34156499f9186305c7f8874d0e9e267a800c0e70c89267e60b8b9316ba2e545918b2115c2397456e8d8313ce0d6c328845f1b6a31f41d18e03020e04141ca89370496267c4b185e50dde1c7c0c281d89fff13d42664ffd87a63e6a7fdc3d315b63e6a1eec3dd1feb31ac57ac8cb18c90f761e983dd15ea32046238be91f6e3fd47fbcff718a93fe62318461195d3fde1ad86191fbd2c2e1ad8619146e2b6c4848453139a28cc50589c913ae29c45858e9e9feb3edc5e78fbf182e1d1c7f8cb23172a2dfe7e08c7896170f5c3284af58c4a3edc57a8b0718922f045828b7b16f22d0c61d8bdb187a3efc10f835b18123f04621874716c62b7457089db13ce272c72e86210c3e117c1d18395072e3a6c1bd82490812101c49b892f12ae25d436080d502321c8257ac62515ea2c245a38b0b17862dfc5ee8c571f7e087c1ad8c0b1f8231443a38b6315ba276c4f389cb0c36187422f83a3072a0e5c74d837b049204042048b6981aa24e44bd4b0f9196304257ac619161e18647f88bb717d62bd422f8d5515ef2b741b089ca95eb2dac57b8619118a1d243a5874717ca3f045ea84531aaa2b7456d8adf1b0627c47398af50c9d2cce0aa8ca495eb2da45998af511f623dc1fe880310560f8c1f08be702a6055476589370b860c0c4b14ff19fc2117c7f84ff395b624227f8cfc5043e355456e89db11f60ff41d18e9a9fdf25e44ab43d7835a2fbc01e8461120a170c4ac895f12f626847f586a90e42053c1eb4feb86b61b143608953080e0df474d80a5076203527e2c8cb18e90f5e1eb81d907623a6a5f7c099012a1c92587cc63161e2e0c5e28bdf1f7e0d6c6068fc118ba1d1c7ef4b6d9cba193c59bca0d0e3d2be6273800f1425283626085b50c5e14c42ca8a0c945b0d6c51b43dd9f8a3edc1ee8bf717e22be459b8b6d17f22f4c5fa8bf30d7e))) (q (q (ReplayFast.packedGroup 6 0x408c72a83e30db642cc4c78952a1570d6c205895912be26548558e5511de1b6c36e895319fb408c1678cfd13ad42ae1ad8acf1592276c4f790b307c52cbe1ad840b0da6395456489ef1a020f8c1f0890712120c0c85886d31caa2b2468089090dea1bdc483840b06b627bc1f0830307c62b4c72e8acf13b6291c34b8d6d215e42ac5b38b2f12b2322c4ca815901a20df431881fb213942ae1d190aaa16b03441be50ab948e42bc48486f7120e0c0c6aa89db1d3641a48118215215542c637a86f7179e1a5c85850b386b641a41bc80c902b142c63698e55159e276c523835b081635b45ae8b9319162644857815901a20df43188215213942be30b80c90c6134c63808d30a15723345a18b79215542b63698e5515a639745648d01159e276c523846108c60d6c2058e9b20d2408c4be8379042a03245ae8b932157135c7f1c6f51fc5135e4af84d7191500be01790a8a0a723dc47d905308dd42a68088be8a14f1d1c5f244d792a6135c49950a58e961d2449950a38de241b2017c02f21433f1c6304a6f875a0ffc229835b13ae277c6a289ef1a02343c4ff83e307c2241c4848483090206ac18185c502f20cbc4af8c8b127e266c4a9899114de076c0ac8705019e1874705859b0c6500be0178062a13f41246e8909d8c2a185c49943d7841e0b02031cfc5190100be031802f07ad41ce4e48a850ec900be0178bcf074641ca84dc85718f1423e2708632a0e700bc839908f179d4256049809704ed423e22f9095211e355484cd02d188d425e27087990c5e230c675508fa1222e4c5ae8b2106b62b7456d8a8913b6412c847837aa12b087c848409195d202446d98b84a12712f451b509196462e546d98c6aa11f230c31587692117200c47b5073805e41cc60b44d78c2a135c31750738d2e00bc5e7908b0dee1bd437884531f9a241c1ad83ff20e60d6c5ae8b93211e275c65089ef072e3f4405683e2a11f0d6c834837901922d745c98fd1211e27927e8c3971e7a3f44084508f93e20f8c80483e0a11b18bc267877ca1171a5c7e68909210b114c60b4fe39a8e1c7a7e6cc17170f2b744ed902320d20d6c4be8ae312922b6c4f8845307fe41ac24083e307c23a6c1bc832903f603240ac8b5d163f264c4ca8937138a293e83b82ac805f3f841d1802e930314c4392402f9fc200bc58f8981170e1bc447b8a4f211236c46da8c9b1c76215c5c6c8cd18852e1e5c68b8713c63f845c68b63100636c41ad8add15b62b8454489db1cba25f4842876511861d1c5f78fcd15ce326c5aa4b8d91f20ff474d8fe313ad26067f0802f163e0d6c5c686e5120626044f988fb07fa41ee1f18f11829a1ada5c6cfe1163e260456e8b9096ef13843b54afd95fa350464d8f10963f087c5c68b77043e2e4437289e311ee2c7c2374cef82b233bc1564e3b919a31125c8c3d31f012dde10f8b77171b23dc5c3cb1f20f62e1c71d88311722215c5c64b1f962620c441d8b1b10ae2c7a83dcdb11b6636d464d8c6910ae319a5bbcae312922b7410f907b181e2ddc418883b1e23304c42b8c1496ef087c607821320821dda017c02f192e2b744c0c9db211500be64b8fe1043e00bc37886f50dee1b944c0908913c636cc83f49819302114c788498195ba276c834821f0d2e26045bb8f1195fa2dcc2374b7795c625241ff84830902025419a8b77169a20ec5ac498195ba276c8348adb13e2279c1ad869711f20ff41bc83e30192033c0ac8993130204241cb402f9fc2241456e89db20463c44017508b9d360ff447d5089919a2c1a83fc8cd187d3c46231890515ba0d6c56d89f113ce23ec1fe83e3034e0e5a017c45f0d2e3f844828add15b627c4571894920f6276c834835b12fa23ec1fe8e9b06f20f8c10f80c9019e05644ca9089087e278c10f8add13b641a41ad897d15be39cc017907f1e2223da017c21f04262b744ed906906b625f401a8ae9162624f4368802f0ef941fe83f88f6a1130d6c5b8893d0da2267c843c8cd18113c463c98d411b662ef45d583c51e2142163cb90811b6a420e4658b16a103232c638467597de3f64390402f95ba276c834835b12fa279c10f802f04ce3eca017c80315c2397456f8e7320fe00bc01a8b13133e20ec5838b1f1c66222c57f85df0f7219d42b0507f900635046d98b4d170a31a483ec88d11160cac7d5507b93b6279c22983ff20f3120474d82631f6541de30a874d139541d64668bc0a0e7033c7bd8d4b06f141c664d906f856a1fea836c6110ca141ae1ff81cf090541a61ad84091f7703441bc4b7795c6252456d89f115ba276c1ad845307fe0f8c1f083790902029c0ac82f71f75018e1eb806316ee3202833c1b9095d419600d80170085418e1bc817b07c541864c889c3055a0f9c82fc0a702b1416e4148ec4a0af20d43be4ef180921502762c79f0eed2dde7628bbf16ee1bc47788c289d8b3a745e78ec5075a2e5460b8ff108de36cc6da86e518d631f410f809b1c293b165e788f71d3a415c82d86e5172a3b1282ec8311d45416e4848453182e3a745ca8ff11b6a385c63e5059843e1daa82bc8fb07fa3a7434b8add200e276c60b8e9b172a36cc10f8c6aa0a710fc6888cd50b5a1aec829864280c70f5c0318fc4a00f2b8c4a48adb13e22b744ed835b08a60ffc8034ee580c229a4371406380c63b945df5009860634d2772cb771c4f) (ReplayFast.packedGroup 6 0x2ecc8a48c17123231f422f83a3072e0e5473d8c730496309c8879123919e311a887c79b15ba276c1d1902322922b8472e8adf1ce6041c715910f224621748974e7b8d0618fc68180bf1cf631aa8a4c3ad200d451e2f68e33030a1c92887d07d221e45162cf8ee49c572b8472e8add13b60d6c2048f351c560de28a1d02d223a2f3c1d88add13ce0d6c623914188be330a89fc5e91012222a89ec14f0d5144ee35485910d5d44e61ad8d45146a0df406a800b02aa44de2b786aea26b44ac35d5133837e1aea898c1d9225f25644d0512d8e4a165c390512b832202e4076512986b60ffc7bd83e3224f27c44ff407f9d3a18ec31f86b70d6602fc0c880b902e613242d28379011601fc1fe8585193623fa79ac35b1e69447688e8c60a24b20c447f4f3588123cd2891c1d91f561c92890c59f1959447e4e182aca23b2d8c88dc6f12131446610a837aa22f20c43be4dd986b610246ec4093813202540498727024a261c53a510b853a1fea003c0072022442a88ac40d11de0b3c1f0511388c61184645511188be0d841d58cc2a21f1c8438f81d90b3233c2801c361200544362299102a217001c5f451099212118423188f111da1c7c7f1840d0b3232ba883c6831a0544162d18606a207101487cc1d709052dae5b580170036006453d402f83420762003c007005e440c1d190f89e531b4c79450f9800e00bc87c9103978a2f0c87fc45f21ed43e6003835b005e102c87c8c4b08be43fc4eb89e113de340456a83e312121a6472a50ff88be31842058e9b15e6084c62c90ff22030f4c55e8803209a1dda87fcac91a0243f648490fb919a3eda87cc007005e117c87b8c5521f243dc87d8ac91a0235544668c3aa1f743dc31290da9f872fbc7f1872112be06047e1458da1ba030c3758fe30e3e322c65689330b1a187c35350f986b6102c22f90f716122d1c5be8c2b0da6395456489ef1a020f8448389091a6e0c0c37b90aaa1ef1b0c3758e5521eb364c48450f38da639545648d011b522422856d0ad186d43c60d380ad02b12cbe2f0850f0a75001e5978697005e001c5e2845f074634d65c08b0d16920d6c2058c6121da2b3c56489db13de34041bc83e3120e242469b817b014e395c0d58d34a1db0d6c2058e5511de167c67e8fa302fe06241f190e986f2276c4f949d986b6102c72a88ef0b3e27647d1818503123cdc6a781249f471b7c49e8a6693b3086c81182d513b209da003cb2f0d2e0d6c017840b08be001c5df90ed21d2242456e8adb13b627c41f183e1029a0a745e78fa321cf0e945cc4fa38d0a18fc31d88cb119a3e8c05f80dd0d6e1aec52e90e706f943be00c8a5ca1db2bc45b3835b0816418c874890915ba2b6c4ed8acb13e23a6c1bc8e5507c60f8416581fb014e1b5c4ab895b127a26ac4e38995044a05646f290eb80ee0ab2874c6f1207740ec5e040078746001a873c5d304261c54108808904b9438e1be80a701a9188e00c8a80800f1a5c1ad840b20c6438486d8acf1592276c4f78d0112fa3a6c811837907c60f846aa89071212085405383030dee05644c9899512f2271406a82ad0fc6272c311800721ca402286dd06306b6102c72a88ef0dae33f4001890915ba2b6c570898713b627c472e897d1d360de41f183e1042a029c5f78cad12ae256c87140038de2363c87286f7081623bc67e8e550dae418c1ad90db127a000c01c8995072e05644f289f107c543964668b78a0c70d6c2059062a1c31a5c1ad840b21c22b3c56489db13de34044be8e9b20460de41f183e11aaa241c4848215014e0c0c37b8159132626544bc89c501aa0ab43f189cb0c46001c5c99008a1c31a5c1ad840b1caa23bc36b8cfd1726438487250e3a17e28ec4bc89c721c5438659090e0a1cb242456e8adb15c2261c4ed89f11cba25f474d837907c60f846568953127a085405390bf147627044bd90e380ee01e40d3819f01aa0ab44038725024601242f850e196ba436a86fc3a31c4f0d6c2058e2720c73d0c5678ac913b627bc8314e2796ea2c0434b835b0816389c4848add15b6276c4f38acb13e20e5c72a83e3034e1b5c85f50dd9e86356c79b50098dea1bdc1ad840b21b62b3c56489db13de34041bc83e307c2241c0619008a1b71bd437b835b0816395447786d719fa32b44ad8c8b153a436c4838add15b6276c4f890bf07c5436e1ad840b10c60c0c42f83e1104a27cc4ed8af299fb0d6c67e4fef9fde03522f3c6d70bcd436605f837ca1af322447750d5814a187432850cf995a433c64550d38bc21c92868c66b0d0a2e92867c6f51fc6351c866c6d71fb21c92865c7dd0559347601480271a3a0482864c63f186d431e74d9023218b085465250c38c3a02b432850c189ea18ea85fc35b20460de449e80a7132a056285ec1a30e4142de0ec86ee965f0d6c017840b08be2cbc5868b8118c242dc03b88cd187a184438190bf121142de6308bc50d2e42f41d18b81161a0d6c2058e57216e241a72bc35b0816217c1818c5f18b60f843d389f313ea276c56a8e9b15e623bc1098e5718b142f65e28697217942fe56e8adb13962b2c4f88e5511de0f8436d86dd0fba081c167895b138e0ab285ecb49161a2e041d190b8a1770d6c5678ac913b6272c4f783e307c2081c3f182ad00b6086c0ac80c906f942e61ad840b215634dc85bcadd15b6276c56589f120d2)) (q (ReplayFast.packedGroup 6 0x346c8784e9d8662207c4464e3b805200ac1be49c58dee1bac48f840b06b60ec486e8e3b08be000c5678ac913b627bc1bc8ced20460f8c1f080c3042a05644ca89c51a02241c42f8857055938ee3788e3a99070194205835b07a6320c74e8b6315ba2b6c4f38acb13e239547a18abd0dae1b0c40f8b0916fa254c4c7845f07c643c47e65007813202543914e9d800e00bc0328c83123e3a727f5ce551c861c7a7e1c3791f5702fc31f4e9da1fe314a641c02f00ca2d8c56d8acb0d2e189422f8c058746436a5c8c0991f55019601780651fc10c961d0900680cb00bc0038065064a3f1258fc6110c9d0c961ad891512222c7c641832508a60ffc1d68335090228044ff89fd13b627c468083791d36408c1f18909120e34dc0bd821503561bac42f8857168e2df48308c8a864b0d6c6038c0b15f62dc459c86eb0c261afc5c88add15b62b8452389cb146a39746e88cf10d4e1aa4719856302aa054c6028325208a304c60788310f72135c3ff4b918dd62e42641c35b186a314c5ac8b1d171e305464186eb0c261afc22983ff15b63efc4f88a3518d20f846e486a7053a31dc2b188310ffd2c7e34b8fc315ba2b6c57189f112922c7c74e8b0e9f9b0e8c1cb45138982144a58fc9db06b630d45ac8b1d182a114c1ff83ad20d612041bc8e9b07c60f848118329014e085458f90b29f871a5c1ad8fc317221bdc378908708a60ffc1d68335120e120442f8857140227fc4ed89f120460de474d83e307c2029c0bd821519dd3f0e60a84531aaa38ea6f3c8cb00ff23346204065805e019403f8fc49baf0ec46ec9023195901fe312802f000e2454488807f1bae2b7456d8ae313b625246f38e2b1d3b114c73dc3ff201d38ae48a8b0e9bcf27c41ad8c5316b22c7460a845307fe0eb4241848106f23a6c1f183e12046075419480a7042a03544ba89c1125e40d41564dd7805e375c22990fc9baf001c017891507a6302c3758f809907314c68b8c1496e7114c484407f800e00bc48a807f15c625248a18b0e95fb1c9481881cd839a32ba335c5cb0c1501fe1d88911122a117c1ad8909120e34dc37586f7168e2df46058c5307fe450c894885f140225644ed89951bb20de4061815880cb00bc7e2845f0d2e00bc312835b000e24544888065120e2b7456f8ae12292276c4f38e731cba30546f3807f173e1a1431f80bf07460e541bd837904c60ff46f4888c80ff379c5b88afb0d2e18941ad83d307623764811807f0cd61a046048c050de217b47199145111501fe1d881170c7e18ec03f80bf22560dec1bc86bb043e0ff42e98c0f20ba23fa032c007005e245434b862506b60f4c42a8dd700ca2b748a489db16e62e7c34283a30c7e02fc073837915fa3842032ce9d1212355437290d10d661adc31f863b0b4a132489580e701ba320c0b980650116020c8388ea29baf001c0178915161e1a5c3129149225224240a68dd69bcf1e6c3cb8c05181e36a63408d028b1b44cc359402f800e00bc4748929179e0e8c2c64d0d90521dd25c3c97901a916366308bcf08160d6c2c690ad186e43cc3698e55159227bc68083e307c2241c68689088b1b2e4c5ae8b2118c22f3c23a840b06b62e1c62a8fb10dd643dc72a846308c22b3c5648ad313b628246808e5d19da0de481182150b1a3f0a686c30321612e1e22f90630c4a117c870402f98c22f3c1d1802e942f2afc3ff44d7957e1dda017c02f223a30dc5c98b5d164232045e78ae11cba2b6c51a8add13b6291c1ad906909ae36a462a86130d7e343451b86a70d52158c0aa8153064a411463c8c6b10621ffc55f908c89af001c88e802f179e320461b8add142e2e4c5ae8b210dea1bdc4ed90692046279c523835b08be0e54124824b1916412485784d6942f31cc5e78c370d2e3f3448c8c7d15ba276c834835b1bce30dc5e78697170e2b744ed906920462e4c5908ae11cba279c1ad8a17184e38cc2f690490e4a26740ec8463161706841cb4a178d2e2e1c56e89db20d2408c5c98b5d16422b6c1ad852f119e311c308904b15ba360c56d86110c9e267c51b90490982267450b8b0b0a25379e5c98b5d16422b7c7398add13b6291c067837b0426087c6358de7099e1dec3be87930f46200c4188c271c1231e26f3c6370c661b446f3402fa236447473d8c8118e62f3c56e89db000e00bc48c8c1707fe0eb47df8e9b18d6084c0e9c79f10761dda017c1d3179e001c4968c7d2246315423a802e99e31b1489e424798f21d1c635402f95b60d6c30c8a3717262c8456e8d830c9e13041d18add1b061864327865115c239744ed90231c56091c3608cad133a285c58585130bda00bc3924b0b95c2397456e8d8300f242da123c7210e3e06840ec85eb19e1074e5718949000e450c60b891918e631f45e78c550c4a2c2c4678c7d15ba276c1d890231bb22e4c5ae8b2115c239746c189bb15b60d6c62386190ca228dc32780fb01fe13040e9807b06563fac10a824704e1074e63e83b1022e2e4c5ae8b2115c2397456e89db03a63eac360872512a6046488c892e96170ec462a8b9316ba2c843128ae11cba2b746c189db15b60d6c3c9879b0136309c27d88cf0eea1dec62388310426186463c8b0b06f6194432790350e9e030c08c86ef1fd5450e229910f87fe3dea73dcc810d2e189488e8add13ce276c1ad8007179e2c845ae8b932286) (ReplayFast.packedGroup 6 0x2c8c5ca8c8111fa311c5bf8c6b0136087c2378c5521b630dc3098fc118f21d1c4029072a1b719bc7f890db0e76215c4028a870bbe2aa44454b7f988e19bc6dd8b9516462ae247ecb9516461b9437c8c5520a6424461b821f0c2223f43448bb30762033c1bd89d713921d1c5bf48fd843e2e545918dbb0e7e1cec0f785ff176634441d880cf11fa0dec64d89d718f21d1c4e44b7b960e2dec6d950f9807a00e432950e384ee09cc17c83389f37436463e8c8107a63e6c56d9099211a0f4c1ad90e3186e18445438d45146e43e4880c753212143f62f78061147d43e65c98b5d164231ac04d821f0e921d2c87983a321ed42d61ad8409216943de1ad902320d20dec654cca912a543ce271881920b1438e7f890e315b6385a67dccfb087e2ae286dd0db064a3fc4635809b099e43ae3a390e9900a1d8a871cb95164619ec7f8905318aa186451b87471a0631aa86cc35b211a436487090dda1c631f45ae8b93182e114c86e50e58d8e18ba871d0e118fa305c86fc453204a42168098908a04f421486f8d4513fe409a870c3ad182d437e84290df120e2b8c4a49026a1bf31f442a8857182e31e46398acd09ae31aa86ed02707fe024e50089ff13fa276c4f88d0120463a6c1f1809307c140961ff9024a1b719bc6814c4d959a313286cc91b1901434644883fd064612a2865c67b1a05409e60b83ff204d39d642f832b1ce942ee20788f0a11b000c808908c839b17b471985e70e4a1b640e650b78662224a859ca751d86179c4a950b1881a42b640f88ee9d2b360c5238e9520d942360018be89ceb39d448350878766075c24344d790621e8c26b87faa0eb18ec838c4c920c71694280505d8d6e41368958642a077114c87c50079c861c8a7dfc6130c5d395e3a689369a6b14344e24ccd89f60c96334863a805f084c66640078cda18fa001c35b000e00bc0018b49161a2e045e2832518c6102c803891f181a114c1d68d35185a3efc4848d37120e395c82e903b159e2b2456a89db13de252483483e3090606ac825d12f03b540ee5868b81075a102c5a48e5511de1b244018a6f159a33b462c82131fed3efe1d6840b06b62b7456d8ae313b62b2c4f8894920d239541f184830d921b6c0cf90be9a6b0eb422986251a6a18941d6845317022c344848fbf15ba2b6c62c89db159633b487682130d2e4402803c003000e00bc1928c6308162f145c08b4906b6317c22f9007185a412c4848d37120e413456489ef07c606ac81d9004a09b215c62e8855081623bc401881718b21fec82684d6a0bb102c1ad83b11906275c4f089ef15aa0f8c72a81ab0d9242aa825cc2d08162e04586835b15ba2b6c4ed8acb13e2395447783e307c2445436486db0dba200c4038817053a312c49e895b18ba31644ca89c7194e1ffc2bc8d1b04260df4064862902b2272c03b9045840e432a803c3a3200e189469acd3520771a5c87d500f86b61a6475483e3017e43a2804c9db06f1401e312840b17022c341ad890915ba2b6c4ed8acb13e23954477911507c60f84401881d100e205c0bf8fa312ae256c0308c590d3a25e44e38a311396081c156807b18b61e843bb821319da0ec489c4fcd81a213747fc4ebb88c611844af8a390db61b747fc8e9d103e0cc43cd8e278bde223a59cc46108c6444c7fc913f20c10c965e28b8116920d6c1e989151222303462f845307fe0eb475d8a0113fe27f44ed89f11a02408c74d83e307c22424049cd37120e08540d5830300cb322c42b911e800701940018093177e1b4c72a8ac91a02117c6aa903a8127000c032802f000e117c87b8093179a2ce448f8bbb0c4a0c925b3c5a50d75024e87b80931673355483a4af195962792049cbc315e22d9c205835b15ba2b6c4ed8acb13e239547a188ef07c60f8488a86d71006201c40b814d053a255c49e895b179626ac4ca89c70ff61adc35d85d50126056400480a7044a0df2049c19d00ee1c541568ea903f64362001c065081600bc1ad80070006117c87b8093123e2ce43698e55159e2b2456a89e713de34044a483e3121234dc48381ab200e401404b8ac716e12ce687b8c0718560eb47134093a1ee102c1ad809316721bdc37a86f11f9a1b4c72a8acf1592279c6808907200e43948025007807200ec1ce500586b62b244f783e106060f8c56789db1c7601f44ac8c8b138e265485d8617213a056410a90b49f9b43dc86f8c2a9673102c1ad890915ba2b6c57089db159627c472e8e3b1caa3d0c47783e307c2445459c86d70da63ca4401829d12ae30d44bc8807102e30cc6178ca70ffe15e468d821321c5346e3bb877d0f7213fa049d0f708160d6c68d890901261b4c6418d5b1ca9024e1d8809306b6437487b8b01167e402268dc3b101260d6c86e840b15ba2b6c4ed8acb13e238ec6418ced2046395447783e307c230d410a86d7100e256c85f89c721d5320e1d88dca980b356c1bc409396ea1b4c067809296732dd4369900680070194205802f06b618940018c050dd61bdc22f8b390746418c86d8acf1592276c4f78379200a0f8a59cc6eb0c4a0ec486d835b07624374375840b159e2b544ed89491c76440c5b88b3920113016312845f21ee242456d8acb1809271630d864e800700bc032800719061bc437b86eb08160d6c4e2845f0746000c8318acf1592276c4f389ef06f20e5c1f180a70212)))) (q (q (q (ReplayFast.packedGroup 6 0x199c6138bb3186e02446ad89dc89a3240c5c98b5d1642102c1ad89d9159e2b4456489db1ce627bc6768379204608542688c37190641a45d986890ce6309c623879b0e022ce2268c66709a21c0462349d988a6118c5c98b5d1642102c1ad87191caa23bc858881d13b2277436e8701127a311c4d0866f0ce607746138bb3019e320c6a78dae93b32e4c5908719186e19ec33f8c2717661e6c02489d880cb0e8c22f8c7d17262d74590840b06b62c3c37e86ff16262b3c56489db13de3404676902307c2436c483821500c92c4e37f86fd08160d6c72a90b10d321b3436783e3195a27d46458ae321b52c3e63e8b9316ba2c84205835b161e2b3c56489db15fe0de47d58c36961f31f45c98b5d1642102c1ad87191caa23bc876881d0dba2bfc4eb8b03160f06ac0d783e31d0627ca581c40b06b642e485f905521b52bfe205835b13de34041f190db1a6e06ac8554aef902e222a55cc3e10fb2241a268c46108c62e4c5ae911304eb258c5c98b5d1642102c33d867f184e2ecc3cd80c31bae24dc40e85e909a223bc7448ef084e70094205835b211a1c6463e845f12122b7456d89bb13b62b2c4f88e5511de42c41f083e31006207440383a302fe0d6c2058e3b07a633b41bc8213042a2e4c5968cad12a624f451d89c112f61ddc156879300ee01ec1958e7505fe42fc2f782750d92012413949dd9caa42c436e86db1ff126265648a090d4d171e4fa8ad484e705540a780d4804b171c0128fe08143343c4e6409383de1cfa01ac3af1b9500962e3835b211a009401a80a116c22e5c63f8c1908a60ffc1d6809281431b941ad83d3122609cc050868b0cfa19c43438ab9131230246148ba507fe0eb44ee8d4b19052ae647b88fb1d6a0bc42228193032e1ae43a08a6f8b9218224eec453204926261ad87030e021be46058b4716fa114c1ff83ad204a28044ff89fd13b627c46808e9b06f2408c1f190db120e08540bd8c8b10ae4182139c35b0e322d6458e8b8f182a0ffc050868b0cfa19c45d88c35188a320c37c8a6e8143244c37283d30e7e23dc47d8197013b0bc42224035806a3f12048c79b019e0ec48348dd703ba17a426e8daf13123bc201ac9210dca0d6c38c908115721a2c33e86710d0e00d45de80911b7236b45d28c29160e087c1d880cf1f820dec62189dd198a278a048c03515721a1c33e868b12421b9438187010df202741d187190122215c05089dd13ae277c6628e73128a3404687898b13c643dc13990db175630bc60f8c8b019e374c89f8a411b5e061437040a186b625f45778add151226ec4f1827301422eac6178b0f183d2bbe1ad897d10ae436c4838aef043e278c74d8a8507aa2a5466e4aef969a2e145d58c2f183e322c6eb8b0f155644fa048cb131636277c6878091175e2bbc7e04091962e3f04581809115fd2c5e6198c2301231844067908e806b2ae4338868b12420d6c58b83b11b1e2dec372809d006a024456e4b1796ca2bbc6d94ab98746248455c8b171b762b745448b8d20fe39ae3cb89e29b77248455c8b17192e215c5c6c921204e2e348448fc092d325a43824b17a04e0d6c381870108be363c58b8add13b6279c1cb8fb300721924082824b0492272c58d87470e9a2e146464b1b962623ec10f83fd1d352c5e22f87010e060d6c86d8c9710ae2c4c10f879711f60ff474d89dd13ae2514650909504e60e5c6458649020a42944e44b1396263f046334ab99242232c3728dbb204e2c5c55c409193ce1d4c381870101222c6c22f83971f6600e43248105049609244b18e57139500d68288b1a804b171c0128034961f012430880cf07620d6c523898713b6272c319812106f6376481184dd097a03ec8624ae989961744292403595d200d257ac73f0e8a17343044ae9961e0eb486f4035982a114c1ff83ad12122b7457189db13ce252483c40258b8e42348408fc5212200d45de8b6315ba2a240124ae78e9e24da012c02500622bd44f1c21f1cd500c64658c6e804b42444908b6315ba00944f18fc0804b276c1ad8aff1626087c012868b0cfa2bbc58183b11c69009610f8ae915ce00944ed8a89006243cc67583a31f3536de6858632806b2d8c4f18adf1ce62b744ed909112420d6c1e980351b662dbc58d88fb11ee36dc581885707fa200c641888b15de177c0f7868b0e8900d6465807f15ba2b6c56f88cb13ce4264848835b18de215c22f83a3072e3ecc6c78c2117122d446278105020e092c1249035006a323284cc92113c600ca848c9210d0e232c8138db118ca087c3cb8b171f8236f47538add15121d944028c6e9b7b385c6374db192421a1c81387b91b7a36c455c45c78b8e2f3a591cd631c2d23f605f86328b8f171c870835b21b9024e04990248b8f23f486c8c7d190242342e38c2707a60d6c3cd8b2321312e5666289a496472e5459186e50c8e1be462a909120a630dc3088f770bbe3f0463c88570e8e20144d28e73111509ce01b803b169a087c13950f78132025c44850db88c2385642f89069a3f211468f40a1a12a087c5c2409d813a02843a04b1b80662c6c6d94cfb832a1d122e3cc270f364404635821f1c2a3fc201ac5e30a1e15a42e3403399f620c401980350ef900c601880350c8a2c0a813c09d01421d127cdc7490e9643da5bfc4fd0c1123f647e9027190123f686c835b211a0f4c7cd86e518fa) (ReplayFast.packedGroup 6 0x33c369837913b62b3c6e6517586320fea29ac0cf0c223f841bc89d713be35fc4c585349297184c6e986f9129545ce5288d83159628d456e88f107fa459a8b8c91f0f7e239a6dbc21f0f3236da8b7cc0511dd45b6430895e835f119c1cb81af121145ae41090590b3623b28b4c0a702ad42b620d90ac81fb119c07e8396a2cf1bac48486a9089a05341fa51658842458e49e89f8a2c3232c532515f8db623b257fc68b15fd122e1c5848b0719457625c856ca17b1bcc85e515b820e19428acc93d13f2107a8abc16f0d6d278e3cb89e2a2ab10ac1f95153884a0fca835c31306a11146228906aa2a3121c0c18480a29f16542cb8e1aa29b452c24181850302382a8a5c18b030e382a8a4c32d1e7a2232032c70100c9451612a913d86820c82537c1ef0e7e1d043448a6ea2731b9c7195133857a1fea897c45907291d66565875911d944a6316837a8eb3341c51b87590c5d447e0e281bf07ed447607b81c90281446e3a4874b125d36de2708ceb06f6230c6db4ea59d4a416288cc7490e963292880c071024143f63a088df0e7943b619a8ac6a1c31ebc5324e198c22033c70c8e02a1bf20ac3fc50dd9aa238ca335c55d0cd6158286cc1d71ba6431e52287209d33138410f8e98a17f1e9c53250b989c6136c65250ab93922b2284cc1c90e4142563d08a64a123174c35d508f837207d2844c6f11f0141fe333863e9ccb08847325079906a20cc0365061820a24da82ac0e9071140fe034806710a1409e3df8560a04b1104221806ca04727b4464501796de23ec807c8f7086610d42d6806ca00b184c80b4fe18c22033c525ca4b0c653f36302855e9f8b131c2964f9b8c0a1d1275dc85511713a261cb894192822792742c3f507f60b8c2254e8387ea0b8c1fd4e7583661cf271dc2ff03fe0aaa6ebc3f507f20c5c7a24dcb846e1dda6ddc415075a087c6be4db988b20d647428c928b731e5c40b833515b62b7c5658e730b72224a6d7c7970e8e215c3b18dad9d962e565438aa893c71d1c5ca89e28b73205c4778417083210144768d850b2e01e42d985b50b7216dc7d189531d9618644c78aab1552360c51a86af02ae02b432b4d8591de23b420c84170b2e43f26beca8913b61d946adc8c506ed2b6631f912b15b21aea6a7c1b903e1350e2c784e49a172e543b14b839706006400b8a8299fb1d2c1ae89ca971f106c41188ee971b1d2c1ae8a36967300f46568b3896f70de4685863096c30edc6ba4b598376043a59cc5c1165b06c46454b1d872e0c141cc4b1b8c3614343294b1781860d7c1bc4b138f7a01442ae4b0f8ede1dc42d74b0789ee0c92581c0190036010257fc1ef02952ae630d893294d713f47304a4f8dfa24124eec9d706f527663018744932f184c3544705869622f2151c00501233f845e7406f83f60b2c156406590ba143c6c2402583fa0892002c025211a0194037809108be0012139cd43159100161d1800480eb05fc7d1400584ea09cc6be840b06b601d415182731afa00144eb8704800b395436e90b10db6256c4e3840b11de201c364835b13de340457f83e121b60014156470584e6395436e90b11afa1b6c49e8a6b08161b2403a835b0e320de43148b07217e2c0c38283e3007a00e44f984d19b06194a03ac07900ea01ec37e90b884e735f4139827591962e22139c40b06b61c64139827505472b3c56489db13ce27bc6808ced20460f841f190db120e08540d58857055a271c03e8039072d09d62058e5521da1be45898b3f201e2d0a139c6fd1a6e364c876409180de2d6458e8b8f08be0244345867d176230d41d8827281232e3c58e8b5901220e8c139c40b06b609cc5678ac913b627bc6808ced06f2408c1f083e3120e34dc10a80c903560c0c4b1807d126e271c527427388160d6c72a88ef0db61b7467e895b195a2a74139882515e6275c4f78d0107c20f8c4838d3703560c0c645427386b609cc4ed907706f20324863427393e62b7455c4091874630d4205835b0e32024456789db1f85024661a8b8f163a102c72a90ed0df2403c6224073824601c64c68a5880df102c1ad809108be242456e8adb13b62b2c4f88e3b1caa23bc85883e107c62074403817f00de0e8c139406f80de01c403988cb207109ce4ed835b081633b410a817f1c76279c4ad89c7055a0bfc7d9427183fe09c2048c40b06b61c645ac8b1d171e117c4848add15b62b2c4f88e5511de44541f083e3074605fc2cf895b153a255c4ed840b06b62bcc6768379104a085405387dd126e40fc83b8fa280cb0094205908d04e631f45908b5d1726019404884d104ea0ec45d986730cfe311c61b87030e020a8c56490051a850a8e308840b06b6395447790b10dba1b6c40b8807127a255c65689951916436c56e8adb139627c41f083e305460564005899689a302445c98b5d1642102c1ad86f91626311c56786730cce276c5d98c83186d09d60488b9316ba2c84205835b09a22b3c56489db13de340457f8ced06f20f8c86d8d37186e08540d58275191513460488b9316ba2c84205835b0e32395487686dd0db62bfc4eb8c8316062ecc3818673188d02465c98b5d16421c64481809109a20ec45d986890ce619fc6138c47186e1e6c38089dd159e2b445238e731d3a3aec70d8fcd1c150246229846108c62e4c5ae8b210e321bf437c911312be311c4cd866f0ce6)) (q (ReplayFast.packedGroup 6 0x4ac63a581f90ec94abe1db90549ed70d647b552ad803e03b2955ce4b120d4aa636988eca54f390c4764a538de218443698a5289130b5416d84888e4f167c2cc8726a1a71bd486952a5848608428bbc3af22ed4a8e40687471bca1d941fe8213070d4a8640d8952a53f215c7ba8ecaa53b236431d529b85360a641058240a5331bac6c345278996149a94bc82b11ed46566c19194a52b0d641bc4b3189ea2cc2949c01d02e54a4648481ad835a1942947c419251b1b74478528b8db613743175289a306361a80bc32d202d4a1e35388ed250b158c40187f8a5071d6427352818752033c20a8359128249ba93fc85f24fb119448340ff81fe1c0c3284d319afe3404698527b84620e3293ccadd120949de56e8adb148e2b2c6cd862ea4eb1014477527381de0e32938c417090116de2db85c5111549be22c8cc2a4db1604359526b809e0492934c3b11fc1499e4cd81daa4cb0b5424048859006221447f83fd0901498e0b883f8a4c320343b2525f827203d292eca3b0be1494e40b92529d1b201c746525ba34e120a92cc6d31cb5373e3ca8dcea4af05c435d52558bda13844458b950ec5494e3b19251998a2b44476524f946e2794661524d94a2380a925c6191fba46ea924c46510be2432923cd011a5d25be232885f0656092c4b75245899e1dd26cdc4cf1b3623b2921c149029602dc08a524181d218fa91fc55f1f8a158291ec52d09961fe291dc34d117148163d29204a47310fc64d523788620fca91ac8050fcd192e463864aa0c7321c8315233889e0d845639231a24e0f82917c2bf0ffd489e1c583870332489a916c387245710b4217806ca4530e2c1c387770ef606642d6922785e201b2659c7f105de32cc6b25225857a0fcc18f87fa9c2b0fe435887fe85f70bec70a522391da23c440e840f12a548861de83bf00a5487e34880530ab548765198ae0a4370c7c239808b10f1373e4028dcea07b187c81e5219946a1a9c4cb89090b7e06a4053817b061225644b18c8b132a24dc852815706ce28da7f6c6af0d4e06a40bf8feca42f23ec47b84351a81485664d844311f5484e32187730719484654489db1ab61d9a907c6050cf61cea906c8211be9482e2f3871f0e4217840c18caea41324641a688c0a40f241c69b81a505fa322a902c7ab10a5480e30289230e894806016802b0ed547fe8d28363126d47f60308a9f104947ee3ad8d5aa123424435b51f981a247cc5228e0a96cb2d9400c801b002e29b28fbc35907420e528fac5eb0da238328f9c1d50daa1c828f8c19901d947be6208397239304045d65017866632ba4e2c4b7138900460089016a01f0044807502580224092581c0111605347e0088d1ea0f3004483c446f802211ba832c01120c9414e00890529f3f00447cf4fc180223f027ccc0111f313eb60088fac810b00440424b5780222d5a7cbc0111f2d020e00880828083004402040878022021a021c011008501160088044909700444254d65802235927a5c0111e953ace0088eb29a8300446a04db3802236ca688c0111a2136d60088db499b7004466d4ce38022338a65cc011197101b6008806c996b004465a4c9b8022326a65bc011196d427e06781d723ae4724092909f129e013a8f6c5ad0a0147ae37c8904a3d31a0c0a151e78b4a160a8f1c2e906a543860c98172965b0b841604a5b9a6624545404a03832a12ba471c5b7165900fe54080110086296c64d8443105620dc41c88311006021401f91e3155e0d4c22c88e3070e08f4870829891c70044221802314c2011401f8087077e0ef45368a5d047a0cd43cb838d01d6141447d891311c62a0c3058559210e29f45018e731bed47963088e66a3c7110c540891511f5476e00891daa3c307fc12751df8e06117448651dd90ce1e422e0c6530b8219428edc91b1f81476610e82171949452e3088633043e475c26d837b06fe23141af914b0eca24dc16d8956a3af08641ae837aa3ab18448e9c0cf2395474634391709de31f0447345f390e644ca29ec0491de217cc29e51cf8df2385a8e6c8990e8136ee3cb8dbaa3971e642708a8b1b6d4726208822106fd1bee07f86fb20d9471e25684a9116224928e0c619238136de10f8db7118a33aa8e2c4d50e921d9a8e1c51b0ab5470637c8650a37f17f445b411f83ae047a8bbc6d322ee231c6e851bd88ba32ba8ddc6f9121146e630c86e70ca146de3698e1aa36b1a1c2ae51b38c22194a8d8c6b3235f176c3fc41a58346069448451ad819e465a8d5c48111de469e56589fe860b0c148d351a9840207e41bb51a785f212028d2c3650c2e28da4e9c9b313a517ce2da85f2a3471c9c2db85f0a343134c652519f91ba0e2a6eac04913d227ac511898b14163bc4091906d0bbe07246ea519d88620e328cdc4db0c5d466636488f0a32f184c3648630a32b2b746c550218822408265eccbd049d464e208837723230b4424049678192259a8c7c2cb194946363698e54a31719b43205189935608928c3c9b3049d461618f8470a307105422c835907422b7457190c593b6279c4a48377072a098c7dd50838d921be487a8dcc8023420c0084fbb882a120222bc3590742115c08383968437086c862401588263eea009c7010a1e193a008c01500260044540518190ae241a8bfc1b5022945f626d8936a2f7242469b8968a2f31b9c7015177882a) (ReplayFast.packedGroup 6 0xbac1a753e39356255a9f0d32907e54f7e19a8ed4a7bb005c02253db832e07c29ecc01b002e006455b435385320a5c1738352a7af01b427e863aa7ab01a40ca86090e794f4e5658efaa7a30b9c1a845cb8b9614929e7c67f0c7d4f36118838aa79708e4913877ca793146c332473780ae051c0a087370d1d4d8e3859362a78f0d0c45d520783f20bfc1659206a78b0f040f78144a7870c0c8f04d539aa61c8a8b2ce23020238d470c86d30daa1b4408f822122c94f061878350a2db218c8b653bf81ca0e229dec4311ad60e240728d40a7771b2435653b9887210dc03653b78d6e1acc0b4857900d94d1e20a830509020ddc8c98263240f093c9a38224a24310545008acf15ba3eec2418c931b9a0b54903818522414ed624093b39a960dda9d8c4331e91353e3a28d4f0e754ebe115877aa10f0cd484353ad84520e1a9d5c8fb11ee210481253a99c66306a1eccadd15b62a5c4e583d90fd14e9e0298558a74b0aec00c53a3915e1cfa9d0c3f9037a05d29cfc6c322cd4e76214842700d94e6e21a9399886601b29cbc8fb11ee10d468f53958ace32ba9c9c3871c7a0e329c8c917242d499616d9264a3230b5c8c8538f874e0d8c124912ea71b2b6c9c5c9f11d914e2615983f2a70f21a44358016a573037495c523998c21afc62a4e0f9c1e48e2659ce0f196548867079220a44f383c913522d9c1e48b290fce0f243d485e7079216a453383c91451db9c1e476a008ce0f0021403e707900ea04b383c8124d1f9c1e347a83cce0f20f100ce707803288df383c2374b6f9c1e2dba829ce0f20a53e7e7078f9e9f83383c7e04f999c1e3e627d6ce0f1f593e5e7078f968033383c00c40179c1e005a00dce0f0035212e707884a9acb383c6b24f4b9c1e3d2a750ce0f1d4135067078d409b67383c6d94d119c1e34426dace0f1b69336e7078cda99c7383c67140539c1e014a02ace0f00a901b6707806c996b383c65a4c9b9c1e326a65bce0f196d4e1616d9158a7071ea4436851d0f214e060cb9054a4c31d1c930537f85da0902311ce0f0036188a9bec933195a0d74810537b9c1e08dc6e5877b0b5a489a9bcc459182948ae707922aa6ef03941db8388a6eb1b4c74953739c1e326c3fd51cd912e4732877ce0f003643ba9b8ced11115043e05b810e9ea307147a8536f803e0074282806b04814db631f86430cf614029b5c6f11ccd4da63ff87f906320b024bbc97712fd4d9e18b82c0a42b383c90a88f6a6cb383c48a8fc09de30f0c48f8ef08afb00842be82c2a6c7383c2bc806d02c61ada9b0c22b1f394d7e39f87410cde1822984c1bb26114d7639f88a90e794d6e4038be4a6b307149aa53578d9223b29aac1bd0d6d4d4e0b483f8a6a30adc3fd534f8f864bda9a6cd0123754d2e491923aa69310148cc5347935e269a8a4c95312ae257c4d58abb22914d1649d89aca3ff47fc1ca8397146e0294101892ea2d31ab435381ab22d14d0e3e188c0a68307143a052a7917e22e42ef8803254e1c7a99fc3c71ec544162e49104a67b2b6c64b533b88be0d841ce53398c223a3a99bc10b01054cd6304873aa66742345e9533191da4cbe6c98d86a65b0b7c1a7532b9c1e1cc40f68f4b117902c60588156a6530a743f453279cda364c93a532584a60a5a991c45f264328dc56d890ea63f0bb41f9531d9c1e16042bc816902e201b46598084a63749d498ccd9316e54c5e6808a091212241435383090b7e2a8a7c3c7471f0d4c5630286870e754c4e3df86870aad4c461b08bd2a61f1b9c38f4ded874237b2986c611261742ac4765309817605ca886c3a922194c1e5f880cf17392c0e707801716053ca67948c2d0d92312a982c5c90b46182a981c1d7218e374208fc0cf075e047a4a0c94119854c0670780190036005c55052ff8a5a4bf62ae855f0b52141297dc31105314be6028829aa5ef014414c52f5863a419670790649b7736ec5e44a0d918628327eac6111fa9001613080049b5f20146d7508988ea4222001c369000549be1d4926e9c330d6470c4f898fa63e22732c8111cc921de707819100d921d643a808d10ed47fe46291fea4ab1e5492a52f3902e3b52959c795256536de3cc8db6a3b300ac8ec42a386d20a8a6dcc3a11b7138661d28e18a26302548985039962a40e291ac747246940861d6902094d720f453550f38f2e43ca7ebc4bf1fad3f962618fe49f2b176c7ca4dcf8e8e373a471c09911c5350e25c8d42a08b0b3c82243d7862a0f5a293c5d10a4d2cb61068b2c96b302ec5ac52f19c1e006400b801b14c94bbe7078019002e006c5574d4d9c1e3532832c01920c94bb64c68a4ca5d713ec32152e988be3eca973c3fd017e0e22972d2451c354b8e00e82311d654b86369861124ed4b7e20a8e41874239026efc1cf1bbd35466a88e0ca5bb1bac361871ea5b7341c70d52d99d461aca96bcabf07e54b563bf87faa5a71bc470b52d18caa33dc6aa52cf803a03b2704c79b1c114b36205916ea597033c1d28378a59310148764d3f889a34fa963c0e9258b0eec1c552c3881623ba960c45923ed192e3258e02a57f247c80551a7880a49d48d390eca2c7083411e4423a2c6108a95ec0e90c854aee15f87faa5731a0c31f4f2d9a0e2a1c7964dfb889e37ea95bc3bb0d0603a47b14f1d8096032478e4f2d9e5a18ba95ac35907314ace27086d324a5))) (q (q (ReplayFast.packedGroup 6 0x3b49ac80192932503c1f688ff1d461acc10986e52549358e6358c791212358c930548581da4d6400c83171a9a52143b882108cb319642925485a9125212a4dc807258552160448c69003a52142a8863f28fa503aa42c0ed1d460084a428500a9272d14a498c6ca54b11343c9890915ba31ac63c8c8115124982634c0ed004231a49528771293200640b781c50d6a3a8c2bc82bf09fe1fec3d187b510f5526618d949185720842952cc6901da008422684cf0f2614146e3850300d648bc35981c50032353415c8469292231cc3e287bf292e35ac95254978dca5256a1d8c6512122b745448763168a524e63d880518fd52463d487ad0f6231f46358bcf18f236bc60b548798ca2f246388c6f1b5e3042634c0ed290e1dc46348ea3291200640e2948926aa0062a47d08d1801522ea268908a9130c7c18b87fa98d331a4a4581c5291152360028be8a9171ad40b194898032353418b8210a90f00842828dc7290b01a46345483924622f2a40cd2d150931a6634947f838a06f435a4c69803a31a2a3ec19102e503b604580ed28f702342395479a11a2feaa3bc5510c7d51d61ad8d7297732d149618bb920b22fe2a39c8071da951c60a38149032a03caa37cc5b17f630445f1910f175951b661a8611188951ae68888fea88b2fcc3088bf0a86f1d8c4769445185d31a60b986ba81db0234076909107e231a43b887b70f3e1e02634c0ed00421134267879318d21efc3d385010b4a48bc35986e5286e084ca33d46728d350ec544876718c950de3d387c1011a50daa33cadd12115196544946398ca5186a1d8bcb8ece3e245f2821f1795517e3d58c7298d342441f688ff28be174c91787930e221c242268c69042651827c3cc7918d63e1c640546198f231ac6408c4718c249846b18d54a8bf03b401086b30ae21404a2ec7a918e50a061a78929117903b6046828121220fc446580ed0ee2516e3dd878081db0a04465909107da23fc26780ed0dca174c91794598f26515e5378c7498cf0ef49d64a6fa8762d146388dbd15ba1e1e544876318c90d561de838681db0a043c388cb21220fb447f816907e202340458021003a133c3c986b30ac615c42bf850100da23342a885530f8a18fc1aa8213045a03b4469847118ea29bca268c7128762d146de8add15b62a2454b876b18ce215c3f3545598921bc4631544d98b61bc46204c5f988a1bc462f4355811a022c17983550922125c7bf924301d91e1e140808d00421e1c3dc87710f421eec27f85a5286d512e6088c5b18822f246378bad25a6404c8435439889a50e44848add1b0647268e48650a86f1aec1f887808f0f0a0401084cf0f2614146e3850300d616a42a387ad0f8a50dc3c3543b9d4e3192a1bc6e5245e113435d83f12866084c1218d6b18ea2d144848add15121dac6325433811a1e0612e82108503022c14087710f02424427d84fd07e20fb40b4821100da1e14a0e82f3068e1f3a3c0c2810ee21e0438885d318d331a44684c7798ee31f2634c6bb0f0a0fc41084781850231a43c087a311a131de63c8c37286e31823c3d22f10ea17723c0cc690ee2008427f87870b4a48bc35c887507e21e041084c698ee2023401086b30d6e233c2b883f109fe08443de825c850300848488c690ae21ac42e485010aa20a0439d873d093650ca140d09107e20fb4634857102d201b4a1d857f11fe133c1408c771901511e62386f118c131de5a28c7d089a1e4c63b87850422084ca259447188d50ee046808b119e1f242388227068e0bca634d43b21220fb447f816907e21134267922f0d661c44384944d09ee01b4640844d0dca1e4c5a2945518d10a0614087c8a8ab2d14372844d0f2631de63b82132896514e3b58c6a98ef0bcc191890915be39cc84d888c98d331dc634874728a32424a27cd630ec551363c987c70fa2094c1088213190231f4a258b45188e1dac6338c1f18b2215c556544b950a34048c08c78a877008426785051b8e140c035943aa89323fc47b842b1259511e3b586f118b150ee35986bb0e221c241f8943b11a151163698c58a8830e1c1c683bb01dd50ee372844d0f6250f41218d6b190230dca1d94412887184462354418c5e50fe3698c60a87b1e14108543b9a5a290aa1ccc3d1852311462194378da63a32a1ad39b11fd1e1e3b8802109fe16942d486b90bba0fc4294878704210a0611382f305020842a19c6b707da23fc4698926a8631534a17c5a909fd50b6446888b11de23b42f4818b05a63e8aa15c5971f4550a60b4819907f1509e0b488cd0d6e1c4ca12c0170c45508e03685791f2d50863fd882d1e964d4e9159352a83f07040dd83faa83b0c6c238541b837602ec08a541998ea1b24627541780d201ac2245415923623ea4ecc92313b1504e2d48744a8230d343d582988c9729444f2864aa81f424475186baa81b23ec47b88311a3e064c0cc940ba1221aec7518642a81322f445b830d05be1edc1a750639f2e3d2c831540789d6156c2d184cca80b01b49dc93bea80708a49924da58c0a3692a00c7a5045633829ffc66d24814ff6119838e9667053c599518b81d2462a9fdcdc70ab536b673588051b594fe620592c327ef171c1f153f58e5618ea9f9c34105214fc6067916e8a47148c02253ef882a120a9f6ce5d0e494fae3048744a7d30c4445e53e78ac61a9a9f2c8bf116e) (ReplayFast.packedGroup 6 0x1c2400d54ef862e0c441794e8d986e31e463e8c471d1a3202a76c8071829533626487ff2912321c1f886bd038a5332875c48b18d631e48758c7ca9d70adc3ff54e98f6231caa73c7b70f86140296ac2b725a95396042847096b32d6433254e398922fac7b58bb4a9c3522415b87fb0ffe15fc43d54df83822c0aa6ec66511a1536e171838ca9b324546d954d7810a5092746c6111d1953565f38e5b17c951ee045947aa9a74ee41c354d1892612543a154cf84220212a66c5db003551de205840517a9509e05e8082a7d30c7c9f453a9a7720e2271cc91f0e09122e5468d0f186e386c62340ed81da122ca3b93a90ee2522471c84f526b213ec27e94cd298e021ca6587b30f42182443d87fb056e01b4469942711b21c5467dccfb0c7d5336a448cc7276e1adc04382b707da1fec17988a10efe21ea9aac5a50ffd38e624593a9291251dc0769355038a531c71c87b909de2a0271cd355038a122c9d4948901da52ec3fc85db003638e4a65535589164ea4a44877128ee03b49368cc70d664d5404385791a36188aa64d22b07194ea6a66935928ee533c9d494c7091603b4a6484ed010e2a043d692f0a99341c4a644bcd979a30548c18be6a99f4d64a3b848b01da49b466393b70d660adc83887fb010a021ca598622a99b51dc2458dc729931ffc1f886baa9671efc3d6887aa8ef4d64245948908e538e63d98e38891f52ec24784fea8731acc35b907128fa51da9d4d48909151236490848ca5b3300460b8be916e60d6c5b3d00915b9123e03593688917122c24788ff07da10cc21a8b6700d9123e076848f09164b6427a940f02e2425454052d981da123c3b8848b29664b6422684cf29921ecc3d087bb0f72015ca5d925708e23dfc532801b298a1aec38486e50e222d3c7878d2d18ea290c53888db11b2051c62d9439186246dc36993a928d95326076848f0ee2122ca5992d9099e5324a6694c5298e40b4540801b09e61aec38483f107da05a403682f3069631daa66d4c50e22006ca65c0171501532696c8470a967023418b83111d46495c35d808507da05a427994b2a98f005c2e99256a98b331c81686b2a68f46a49a3549b980231e46408c7d29362fa2a60d3b91c7d122e23692d9091e1dc4239808d1d4653043d987a10f761aeca3e848b29872f8c1518bfaa7f30d6c9fc54c1a5b211cc0468ea308da123c3b886bb28fa122ca5e948d297f1e9463954bd8f3e31caa46cc01291a2f3aa5dc5a5099213faa5ccc0317a200145f554b7a7720e32a5acc0117d20d6c1f154b385e601b2a33cbf305462f6a68ec0df01792bb668e8aeca8a351145f98e0317394b660458ea328fd2ee61ad83ff07c5123e076844d099e1e4c5dc9359091e503c0b883ed02d223fc81686b328a211a496c94b328ce1c24a52c8cb25e1519e37284cf0f261c545ab85db0b9a13c403688cb11a61c14a2b52d98dca1c4496c54519772123c076940f02e240b435986e507da23fc0b483f126b21134267847106220214278806d05e6514446582130f26519aa28c6e50f263e1a96cc01b28a140b675184c9010d123e247902ca24f0f8c893903aa05b2ee49ac844d08e64b6481694b50cfa5292a5ac7932967133c3728f86a05b4d64239808d0e2a23349ac8473011a40b438a54b1919e1f1aa28d30114c229fc3a3880d28a152ae83886b2a94f51f4a0754a5a81e51f431f54538e521cac45e52d9811a4b625a2cb45293e2b3c5449452a943131c292549787760e22a4ac54f21d316a43034bb99772371c87486bb07da23fa874d0e91b8e51fc22684cf0f265294a5094970dca525400d87091196529aa4ac6e5099e1e4ca4a8502a94303b45dc90e9294a371ca3f9485089a133c3c987bf0f821e9c2818507003601ac35985db047a1b9446988bd069e3dfca5054a59b8e51fc22686b329525092a4bcdc70d6543a65dc8dc7089a0c7c23483110d761acc1f688ff21d151a61d08c16a1d35214267879328d252ac87487ad292d43a637290e8a8d31b943c994ad21d2232c3c987cb294a24241aa8add042651a2874c24721d152b63728793117a234c7c354819696305a7c3d4811f0d2ee65dc8dc728fe11caa54c6e50e12242456d8acb186e31ac63c8c8126ea31825dccbb9091f11b424788f6891b12343a2448f891e23fa874c90915ba2a246358c7921d231f25dcc0891b8e03b435d8b2b0d661b9422684cf0f2652b42368bb9292b1eb4a4a4bb981122cac2a886e5011a52148168715295231cc0448b2b0f62133c640947d089a1e4c572890915ba2b6c5448acb17722fa2a54c495295151f605c947ca95f27d44644c77986e3204623861118ed52b60448b2b29571ea43df8c72817702ec5ac947d029552a62498744a94f50ec4848add15b62a245658c6d168a50da636cc6d18f643a463f549f968a23ba595c5030a0e007c59554858a9e16a428352a58b5222f2634c06900d6111a076c0ed26b20064a4292a5291231a2952c771293131a6a4280ed18d24d6400c940f07da23fc75186b30dca05a42348311062e0c7c22684cf254a232ca4f94a5a8761e4ca5087c1294a31b463d8c7f12122014a2754a5968a242456e8adb15122b2c3b188ef2947303c20a8be0a94331d44848c6515ba2a24a30549f91960084469949d18ce1f2c27b806d045a0bcaa4ec7bf117a16a428052a5a90a)) (q (ReplayFast.packedGroup 6 0xcd4a6e54e78efe1fe2a6ed0ed246627f414e8d010ff6532e42a8c96a9832dcc608416d82e652f40b654a7916612c2a4ac67f24811f3e63d8c4318ba46dc619448f914224220b6c48f02da1f3c0b951ff900e3af23e7d1ff26b652fc3e754538e0e1acaa04d2c317c51f3e46787cea70f201c44651ffa3fe52fc9c38771291a13f4a5394b6a3ff52fc9ad84ff0b161dc42678bfd96422d745c98c0118f2320461b8c7d1d1a311ca46836108be215c36e861104e6325c79590b115ba2b6c1fe895312ae291c4f390770c6602fc8ff839f071d0ac65b182b117f94e1e6008c79190231f460b845f100e215c1399274a6b71e8c6394bff97fe0a8c5f35309a6b62f9a73acc0317ee1b4c5f848a197f6114c608448f82da123a3e4c1c303761ad2382c70b2abe1ad2247c08b1d461632158ce1717fd05b60b9877101da1f243cf848f09fa46c40b688a11cea1fec8bf82b10d6e1c148d887151cea1fec32d94e68e0b248c3824e7590d64bc2450c16d02e6123c8d887c90ee239d4a4a938682db05cc24791b109fa1f243cf87b70ee203b4a609495281205b4984945282db5304044825d0b1a228444e87f702da1adc0dc84af2772523aa04c7b70f3e022412e94c10b1a24a4a0487f702da514ea6e86b682db05b41088082a70f4e1c49494088e0b514c38282e306961cc42575453858254841a294530c7d39d68d893870ff645fc15886b71cea18fcaa394ca9ceb1cac3949408856339d47cf82b12a015026a0487faa9831c2c35b93090366227444f8740891f05cc3e487b52976123c3fc87ff10d216349d247c982e61dc4aa98c730f461e947b687c909fa555c7b695610efe45fca4694c11501555e0b987712aa631cc3d28f6d01da1e8c3e484fd2ac2558c492877f01124c24aab55638e161adc3bf9308aac34e4ca46555f83661d02aaed1c7051a12baaadc0e7279d46c62bf91b0aab30cf41795557967612bc0dc86b6a99f4e94a6751af8afe46baa9ed53d28f9554e0b9955318e61e8c3d28f6d0f9213f49dc948caaab0ba422447c9a97616343e4555387fa05cc63987a50efe1fec14e8c01179e31f460b9551866a48caaa7d3cf07a155365af86b2aa9715fc38486b2a99f1fec97a94cf10f5546e1f081a902b1545e8e48c40aa0f310c7018bae85ab224416a888aaa0b0f9c1f18301055953f620a8bec9e1b064c78654e98796050296cc3611d3d280e0cc8a029ceb019c0b3808505811f26a5d848f2a6a00622a9c4af07823b8a2a3d3e3044505cea74854702e6022c2c68ea30af241c447f8d110aa2153c47b892d0e1639d435b4173a9d2151ca8394fd02e623fc47b943923b60ff439586e50e1218fc05f951f033215e4838806d204a154c17482ed05c654143e4937325ea0a441cf92d8aa0b53a40b9950729fa50e447b872b0c7e547c2bc87092a0905cea8385051b8e01a403586bb2a2e05ca733c3611ccd53f6a8394e90a8e53f43e3951b09ee23dca35892c816f02dc02054fdaa0e3db4a7e94392a93233c38a55459c322ecaa83d4e92a0e1b9447f940f07fa0534600938d16c554363698c5aa9d35434a74870b29561adc2a8854f1ce953a6a8695450e0e53a44685547aa6a15e48bf87fb05625482a9ac7f906321ffaa74d4e92a1a5514384854729fa54d43e8855109ee5416aa380172a09551e439917f0ff60ac4a90863eaa8b1acca1c8dc6aa1b53a4a86953518e5550e5b18bfaaa830944108553f989230e45f58d23176947a68f48147078207d2a9ec08910f64c22a88c6b30afe18fca1c95112a77022443d553982da020aa9bc817258554d63d88f6d20e21404a5587f90d7601a443981bf2a015436a7485470fa21f242a894fd119e13dca86948d0c7e038c075877f16ae41bc036550da9d2151c3e887c90aa253f427b863f0efe5442a7ecf6d0a0a371c03587ff0b1a4e949b454e9aa1a133ca74950f29f954ce1198386aa6351a45f454e9a9d2140aa97c6111a1554362a387d10aa25434a96d51529f954ae2ea8ea2aa1b133c3c98dc70d661b94a8655298e161c2400c552788b22fb2a92c1e72405548e82783e0aa33102c1f3550580322a02a73c63f2a3e15fc8bf952105624bc28bfd3a50ff5151e8bf854729ce1f0c034806b0b4a5464a55530982c605b4a82806c8a8f45fca8e87a90a8e1544a91858d1b8e18fc98494dd8e262342984c6b703224c24a6e5523a2fe54742a8951b0c7e547c2bf84f72a464e1e43593870c45548e3fd93a52a420ac4a12552180da0b040708084aa3f1acca8986baaa3b41c43e688670ff1546e2828dc700d201ac35995198d763e2ca8bc01d26d1544635b943910ee02e4a82d06f01054c461ac9310a9f7310c62e95051aa945fe8bf95072a221544a8a850500d6371c35d80691f16007416287a90f8603b412d88d1037e1c44a8088f7113a53eaa8ad40f0c7e544e0df947caa2345fca8386e520e21aec47f8db5029a0ff47c08adb13e23b24600550f8dca543aa41c86f068a520a8bfd17f0dca133ca87c7932a1b300422f8f86aa17117c601517fa8ba52aa575c14b15d645fc0a355098aa2153c39d55078d6653f46e3550597fa114c6095503868a22f2a80c01702e553fe9dc92af1dc612baa7ec6b32872022c75154fb91620c82a7ccc7110ae31baa7bc3b9071153d638485dca9e71ecc3df8500a9e3) (ReplayFast.packedGroup 6 0x31c4382c4151e55188e15f83fa850348ac77994c8827f0a0446c8281119604fc31f80e30e0a05b4140862301da1f34a5588cd16ae0a04267816d027e35ac3118705248203b431f87cd29561b94838922f28b203ac7d0850100d6163438a808d0bb61f0446988db293a3b9c1a747cd81c603ac81647058502232c09f82810cfa18fc07180eb01da52540b68623205a41c428094ab0b1a16a43848a6500320ae41f984252ac9188e3b884fd11b648b2140c16d027e188c2a886390e0a41c428094ab24ae01ac2d487cd18e62a042c68d6b2ade1a543bf8715011a36bc140822925890a0614087d09b5f109495747cd827e188c2a8816d0c721c14a5585010b5201ac838858d24ae35ac3c994950e121f348e387ab2a3a36bc11e8ae5071a10941e84daf8e121b9400c8daf2906084c6408c1708b2358a8e3d3cd0fa11f3609f86230cce2342382c77109fa5322311c16d1ad604fc07684cf0c7e490405f80eb01c61c1463987cd0c4641c428094ab0b1a01ac2d48fa129fe1eaca8e87ab0f26233c3bf8715011a0a0421291c7073e554e5e78c81184e31ac6238c79176601243a3880d02021d8c090898d151d53fe09f863f01d61c1492080ed02da35ac63987cd01c6188ca558fa10dca41c42c686bb099e53fc0439548a9ff1f443c9822904a648bc108892507de5574a39cf871c7b116460b47cd81d61dc427e879f0f4a48b4915806d1c7a24941f983f505be53fa382c13f0c7e038c075924102da03b438287cd28e61ea48388501295616342d48a810e1255cc00c88b1068a353aa39c0ed02da04fc3e6863f0e0a038ca3990710fa252ac2c68709279b2a04114825329211f3631f870501c649049e6947320e21f3402a94ab0b1a1c24532822900320ae4128834307e60e0414854738c7e038c075862389ee188a9e6c70501c603ac3e3902d89ee48ac03683f305662992382c0e301d613f4311d22b00da0fcc1598a80827f03b40b6902d0f2635ac92b87050aa250c428184ff0ee201a403592732ade554c3d0879f0f4a1a3c3498357208255a41fe8623124e04fc52e802315422abc53f833510ae51ca09fc13f0e821c24ab9413f826604fc9e64623a4ae3db4311555382da03b481687050aa255bcaa988d90d1d55be32d86b2aaa71c142a885030ee205b4076902d24ae554c472868b1d6555a61c68139070d36be384872b287d1c160b680ed205a495c6b584cf0f261c14282850300d236bc3df87ad14ca48bcab483fd2876524c6328763198a2b44a4f8c74aad30fcc10695009b5f1c14281816d01da40b492b8d6b099e31cc3d48daf150248bcab44daf8e0a140c639850500d601a40b68d6b01da40b492b90412ade36bc21283f32aea02141615575884a0fcc92b820d24e536be3d887a9099e0d5c49395090e1255cc52e8a7f14c2008c6d78aaeaae7006412b82b92ae31dfc190556f82da03b481694e69f133e246448de4a87f0064a488f9d061e22f2245cc6b0ece122c61b943f190141060b7870b0d691c160b680ed205a495c3a987710e0a1ecc3d08d1b00d254041fe8f7f24ae35aca8894f918de55b44838459208155b656d8acb18ea55ae7958c708e0b1dc40b680ed205a495c6b58c731d8a1e8c27f80690b5249cc38294e7099e55a64678c768e0b1dc4762892702da495c39d87050e12535e3c294d72923524400c4623aa6a188aaa9c16d01da40b4a2988d0a4e710945b09272aa2348bc04394d38ff254d443d502d8b4a371c915877107e60fd4a64817110ee0adc159902c82db05b4ab1816d119605b4aa994d32ad254425adc08d16b555a63df9568aa2305b4aa994d32a2255a6838956894df31d4a268a6eaad32364ab3d51f0c7d54460b687c52ace5444a3c556191b655841768388aa231544aa9863f2abe554c27b816d0aa218fc075806d01c6559ca699511119a2d5c5af906eaacf05b4465816d2aa619f431f94d32ace1efcab4556782da554c33e863f29a6559cab4d0712a3d559e0b687c52986554c27b816d0cfa18fc07680eb00da559c1dc93b9124212ac1738386aacf05b4aa9867d0c7e03ac920854f2acb234c6a75553aaa605b4a6985030f5a1f143df94c2aaa705b4a6985030f5a1f143df8505099e371caa983b92aca547c1c4556587fa393ca498c7529f223bc5648d01192e2feaaa9c06b18d2554c11e820d0ffe521aa69d4d302da558e46988f6aac3236c1c554d3a9a605b43dd87a10f66530aaafd51f281e3a8caabc08b28f954f61518be2a9a7555c27e816d0ee254f41dc94d2aa7b555c0b687a10f6654f4727858d2abd393ea9a91b11c9d54f60b687710f661e843dc955709fa54f4751808b2abf503ca3e88d90c7d54f62bf860911b2233446988db0c7e49041c380eb2a7a111c6a786b705c62d7c3fd555782da1dc468d87b929761eec3d087b30ee2555ca6187b929761dc41dc951f0715555e3dd87a10f6631a4a619553aa3e0e32aa3cc65179230445668be2aa4330c4a86d50d18e954061c68387077e03ba98cd319137953764de8d931cd905cea3b94fd17a505b60b9816d11ee23fc639879f0f4a5374496843b291d53760b98c7329ba05b447b88ff12361e943cf83fd180231e463e8bcf182e215c7368ae3129243b2a6ec17302da23fc639879f0f4a30045e78c7d29ba476c21d908ca9bb300447f83fd182e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b94a498c7918d631f45918eb09ac703b4267877109ea1e94279806d1ac648ac1f982af119e4f3400d4d638dca2fa46408c79186e2f3c63e88071c2e215c8c18e49182e1b4c213848b29e23182458c427091522be48485511c2e4de2245c2af2ab10a3601184c902da163435d80ed099e122c457889d116231cc3cf8d63051a109485f428d89921aec3cf88b1113a05a42c684cf0f263c0c03584f10896248c63c88cf0e2a31ac2d8828d29513c0e26486bb07de16349ce89290e123c0c00d4d6398e61eac3d4879f1162227445781690042007c07684cf0f26358c1f98f5f00d613c411e9273217f38f4a564f5f899e01b428382e1055e0e1c00d94c9073e1c4405f80e92aa5358e3728f5f0b1613c45908b5d17262fa46408c7918d6309c61b8bcf043e0d643a383a324c2358c7168a8508ce106c20e8d0112a645b448250b39f0a2e7a7afc021047e1b9425a84cf0d2e01b416382f3053a0abc00d85b10e122c845c98be9190231e46358c27179e3184406874720b22a145468a89152a397485987ed0bce3d7a84ac25b064140b65f18c751f0f10546084c6d9f1231d2245c023099205b435d81690b1a1b9407684cf0f2652f42458c6d084a51ca689c01b069e1e02636c3f318da0a1e186828698db008463682c2891731cc3d5802309921aec2c6816d297a05a407687931a26122c00d886f1f0e01ac2d4950308953e1e6398023099216343c986bb02d205b4a5e87ab01da344c245801b10de0fbc03682e91e071e14190448b8dca133c2d887110e121e041748f8700da13c46358c79051b0a343a38be90432122a689c021047e344c03685a91e0621bc45e8f0b861a0fca781c0211e05344e636833f050e0bca636c01b14ff1e0416f83f293f70abc1f947818b9a176c45e45519b0e304a143c2af06324a94036416d8b1a46c4a9a801a827f0d0496a4023850e05b42a889fb00461acc35b94c515723a8c1f788cb05da0234a2d94ab0f8a1e02011c2872ac60a1c4fd855107fa232c37284cf0f26008c09f8a5da87653e44828add15b62a24565949f18d904fe37283fd0f4204fa52bcc431c322eba09fcc711b7a55b463740238aa205b409f828713f6008c04086bb07de05a42c687b30f821e9ca79806b0b52112c1219433123e50fa011c081217e008a4fdc551050e05b409f80ed11fe27eca629389157127ee04086bb02d2163492b84cf0f26344c01183f305660ae400c87110e12232c53788d300da1eec3dc84fd06a2015c079811511b2236c0a384ab238d008e0409257099e1e4c34b8a7f13f6295c550802310ae201c84a8a651e161eb43d7902d198a2a1c53e8a5d0c4a2b445548e092859425692b90949a27133c3c987b30f7e1f043d3850311b218fc05f8bc917c63194944821f151e0d641d18d12a87b495c5324551850e05b4a1e8551198e1acc35b93b702de0fbc17685a529e615fc0b69463156e533aa31c5a529e615fc04294630ff515461439563287a05b4a13949d01da05b409f85a50d62371c838939d0aa2520aa59c1991d095276076816d050e04fc3dc942729761694358939d11b2520e74281990c7d50f60b680ed287a3d249db546390f652cc3d09070a87b03b40b68eeb050e50f492b9160a17f495c85f543d8d620fd2a13c6bb07de1ffa96ac25106414a26a318c74996353e44824b45a8362fa40a18c372a8a311a143c28718e52ae635986b70b4a29ee0b4806c94db5164036428782da03b41438f6d0be629b455c8a7b057e00640b783fa95731ea43d5951c94f70a1c5368a7b0f6241c4a734a7b850e29b40b680ed0fa2154453d877f15721fec2d28dc70d620adc036863f03320fd253dccc7150129b6143816d01da29b43bf8fac94db0a1c0b685f30f461e9402b879f1eda04fc53d912511ee512421583fd086610d41e593b700da1b9439587330e0e1c2c27e94c716d64f649218ab51c3229b253dc28702da17cc3d28f6d027e03b453d8ab90b4a1ac41fa83fb05c601b42148199168a070ca134b458dca531c5b5930121de4a249774ab9a4ae2a0253dc28702da4b549db428782da04fc53d82870f521eac8388501281e495c035824315022ae447f83ef28792ae653d816d050e1ea4a5590710b1a1e4c09f87ab24ae2a04280806b04862adc38885b103ee1b942678f8718f20a365908b5d1726311c5f48c8118d60d642338465101a1d1c6858c8b0c3a2ae2143ca7b02da03b426787932906503c0b78171150252743d8825329561b941439449292632044928f8708b2535c1918c17051a0ff41f78cb116890a3614684aaa9af31e463e85539c2e215c77f428d851a154c60b428784a61c2400c8ab705720a1cab8549da81e05a43e884f700da0acc1f982ed0f0a512aa41ca7b02da04fc26785050a06371c03587b124ae1634359824315022adc3888709289231da55bd49104ae006253dc16d0ee229eca0784fd02de05c40b4806d0f0a512c55b5459886623faa25c2b304212ade04394d694f71e8c3d2805702da1e7c3b8813f099e13fca5d806924ae1aec2c686b301e61b944678785289623dc47f94490e56246c39983fd07de0f2c0a5821114da2ad453d8e19156d512e46794d7279b1c2463b4e47a9f2391a8e3cc711de6512a816c7a10f5a140a7d0c74d146215b272bce5712c53dde4918f769de7116460847cd9822) (ReplayFast.packedGroup 6 0xd644e55587a45e3bac2bc939ca37b2b3c890845b237956164ed91208be317c438f558388d211aca125581991617c40e78722a5131604944557fa95201b2abed39d2add55ee04a8097090d55e6226956ea1df005c87755778c0216baabad02511fd55ce51c85f0aae348acab7c3f507e605a4aae5271905a008c938556d9046105c47755658b3e1d8aab1c06d03da1552aaec2b700d949c641685790b5d0cbe1979270a51b107494655598dae208447655538cf618ea8b1c2e122c546f694791bcaa8b138c4108762aa5b16f48ae551d950e2b2c9514da5924607bc6d2550f8826120aa81c1b3031e07c2a7fc6050cde1ceaa79c359146d53c631d86430d0644aa8eac21f24c10f6656d83d923a94f2e03593caa9db180c03654e981c6190aa73d12505da20c411890250af24da2a6bc70b0d6d535654d8adea99f1b7436d8952a7bf10149ef476f8ede20cc91354c781ca0e3aa56c803293952a60758642a93b27cc56e83e1120e3a0614e8e80a907102c1ad83e0a9031db40114dc38816370aa39cef31211518ea7c8906a8b7109c64e54578b4e1acaa21cadb159631d4a1fcc11286f324c5f154338b0a495aa16d4c7198d501600c82c2a79b513469653a384760bb496b5399a4560fd29c4d22f057e08442bf87fb063a21ea952cd95120d4a2628b84cca4f31adc35981690aea01b2648cc91010d49ce011877ca3ab2b2c79551c7884e3c14a2545558e82155439f5133876e5012870c86b226542fe2bf88690ff142562348550a05b106c4784f8b8c76190c07486949ebf08e43be433992be273c19c4f578af6006a774c3f507f20c5c1614e8d85da112a6b1c01b02de1af2689c233288131b660b841517d12ff602b94e897973004a6e8c16968b2b2c72d8c6e95cb48aca804a4598ea291453fcac91a023044536d4f91b2d291647888ed29aa291420a94ec948b2f946e68c1291c317f4a7a47d19de647ba3d6c045008219923d0c34b273a0bca347d39d07ed0d5e5228e1a851b245447b40ed895e2384254402380461324146956301da1aca143c685248108fe33e868e81db08fc1438023099205b414680ed14da02340448a7f15ca29b4264801f099e0d5ca4287a10f8a1eb435d8b45290d1e8604487d08f0f50ec3c3435794da1324010801f09de13cc04686090f761e845e588750d763e2c03382c506ae42525e5c6bb168b24847c58393031e23943a24a6d8dca29bc5368ae589ea2b92595c5db10f12b9646c952c94df1c24385801a847f08fc01184c90b1a0a1c0b6828d15ca1b94264858d00361c4453684cf0f2613d44658a6e95cb023453fc8cd0e2929b646584cf0f2632c456e8adb15c22a245658e5d18ea29b4a49943b286d29b662d8c71201a30c4a868e3294bb30d46228e1917611ebe21283b9091508fe01184c90b1a1c2400d816d01da0a3435d8169050e1b942678793047e29743dd87af28ad2976264858d0e12006c35d8169099e2974465948694bb00843d084f310ea096c03682af06421f3e17483f2847f1b942678793124229b411f87af07860d047748a5c847f1f3c11f448b87e60c34255423f94da008400f823f084a49cc1f982e1047908fe53686e5004208fc4658a6d099e1e4c3e58a5d09d60ff42454a6d8ee213cc9ce848b891601b23e7c4f116460abc0364551868a12ba143c02309920a1c14687bf0f66007c2a8828d11b20a3401184c902da0a1c3d9952c8aa3141c0348f8b0d750e4e7868f8a850f0a346f1828d0f661efc1c9850700d6008c264858d050e154446687c10e2a02344698d128aa30a1c14687a70f7e1ecc01184c902da0e4c3e080210a0e01ac11e84cf0f263dfc4668c75287651945678c6518622f2c5468d0f0f9e4dd462d43938046132435d816909e201b4146858d02da0a1c07684cf119a0e4c3d387c10f661b943c987150aa248ac4698a7e8aa3319463a946515ba15448168c6c872701b448f939d0696236c2554287851a247447b8023051a0a1c264870b0f7e1ecc1c987d196561aea1c9c67d2acd0a1e011870b0e12006c146891d09921aec0b4828701da54d43d387b328761c1c3e087bf0dca008426787930fa21cc4536850700d608f45a281f117fa0efc57280bf186231043088633148634046bf89c912120e4c8364bfd88960fca5a2c91d068a07bc7bf88bd10aa241456e8a4728ca54fa536c91d099e13c4036833f055e22f442a8b2303e2525463a946524f11f4626486bb02d21c2c384801b123a1ecc3e8948511b21d123e8c91d0f4e1f04010867d09e21d14036825b1166227c7ab428d8046132414686b28d1f4e8c39e428d8046132400f828d0d1e1aec2c690e111fd1f1ea218c368d1f133c011828d099205b4a8784cf0ee213d4a5e8c730f4a233c6408c371d1a1b6c5fe428d851a1a3ca24828d01da008c2648a6d0d7605a46b184eb0d1e23fc1f783fd1e0635ac00f80f30b1a1c24383801b0dca1f1c3e882551ad623dc39587330efe0c841478b448d1f008c53684eb09921aec0b4828d1ac63c0c6b5858d18e61eac47f93910d1e0234aa4468f82d210ac8478057003e03cc00d87110d1e506c0a1948118d6309c61b8bcf188e2fa48ea8bb29e0723fc278939894db008c26486bb02d229b41464d6389e629b2591d39d07e50a3601184c902da1aec2c6828d18e61e4c26781691ac6)) (q (ReplayFast.packedGroup 6 0x58ec11f800317c508fe2a78c731aa25204b1d8c5b07ba08fc63a8bfb18e21e4c8d38c6f29f247fa8d3c54f2ac231ca2a7c23f18ea35446388bfb18e6319440b854f234e2f8c96191ef95923404466944d2a85153eb1d854f2955469e6a8963f2c7a354288cc335276938166188c752a424ce26a8cc311aa22f8c11f8bfb18e6381463287bb0545381663a8bfb047e31c45c48b51162a31cc3c9881725862b3c5448a4705461f1461088cd09c22ddc62087630442184499c928b0c661b7406491189aa308fc6388c731aa231bc8d3963518e62fec11f8c7118ea354463794f9100e30c45c48b51162a1e4c632943b1c0a1f141de8c212a3a13845548adb1f12494c89f888b031610342f18ff9120d38166398bfb047e31c463a8d5118de53e48d388070f261f2c5e493df1c0a30428d3cc75100e30c462d92a915923404969807e9aa308fc6398d512c6a31cc03f8c3118ca31cc11f8bfb18ea35448d387c518421384638881706c22e245a88b150f26184468580650e921d2c8f78c11264e4fdc98d927510be06ac5678963148e24dc0538632a3df31cc3e2823f124223649b8954b2669469e63a8c7118ca205c3e58bc923de469c6084d5197f6117c6398c5b2a4250e41ee88cd18823544a45543997f6117c11f8c752c1e2b24680962b2915153eaa9854f21fa1adc0d99438ac8b0864677538b829a4e2ab21c4e11a1554ee045953aac832484255560bac162ed2b1fcc730f8a52ac94e8c72ac7b08fc3e58c732c7a008c27b885305de236c913563d847e31cc3e586810c7558ee33e863aac734ee4aea84acac6b1ee446988d90d66581e39d95638b92168c3045561847e233463987bb0f72015ca4088db11b249b49e5876f0efa08c49b4857f0af255840368089010a575406f81672486044c05e556190f6581a702c68712420ee4ae995632772019cab0838705ce12ac259947b03de079c077947d003e38129b8c5790d6549a69b888eca3df1a1c49083b92ba6558c9dc8387045a0b8417782e7194e1fec3ff84ab0966299418f857f03ce005a530c01714c108fe63987bf0f661f0402b8bfb179249a411f88cd289a4234575954308be0d845d68add0756279c8f7526998ea31ccb1a88cd17f62f8c205835b18e61ecc63287bf184230c427087c1179231048469269175a529cac2cbe317122d4458a8bc917f630444509547075a5612b1acc730f6631943df8c21186213843e08bc917f6015c3c99635123a233422f8dd5077e1a2c35b873f28360794a3e8146ac6f386c6ac95989bab2fec1b08c41175a0eac0808dd523dd58d663a8c73119a30c463987bf1842316c3d98c6509c2513462091b7148658ce680954295d703a41df868515d558c650589cca94f24743df87c100ae0f140f7868b02921d0c92181c1294d58be0f7868b0292490c0e084acac5b082c021562b919a31cab04cacf11dd51862709460847f1adc33e823f2c1218fab14c45f17e15896a1d8bfb18de589463a562785ce0bb4257562598ca30c46208c21101a13841b0952eac47180c9dc562187462fa2b0fc23505e53a2608280c91d114c36369930ca7ef0d842029275089e4fdab0ec6432952347c693cd2711fd586e68f88ff0efa0bb422256199886330c5d75617a24a1adc1769615832601b2677c48109060bdc0cf8ceeaacb166cab24d7386b627c47888d72ac2715fc5944447996a0b8c2235611836e07040a453a9876a4ea2b07cc7118ca548440b88ecac1b0d1c254560b987231246e98beaac1306cca3e560398222fec2029602ac0f1fec596877cac0b3d2c85f510b880a2b2c4f8927507c2200c8854a618032006c530560386c20f8ab00c1ed0e8157fe1e084b0abfb51dc4775439a8721adca3e864282db16040b6559f8e3e567aafdc0e5292d57e60d081daa0a7359c82955f791f623dc21890250b5a169cafad51f0c8532de65b88faabe744aca0755f1a60a182c2e787f8abdf0adc93155ed862a083c12f55eb83861c525c5ca2d171557a6341863aabcf116c5c84e978de23a5aaf2cc9b11fd527622983ff06b652727aec1691eba4d4aaf1c5710aea14b2af0c689077603940f58f62abbf23fca4b80e519355776119806c86df0dbc3b355dbaa6601b29f9c25127e557660308a690dc1575e15f8210abab06540cb8388aba717fc39d55d19d4223daae7c0ab01a9573648c8901096607a46a055cb8d064902ae4c82d2b25571e11e820d2b1d571615b83f8ab870c3445e5595914e56546a055c182d21aec2e995c0a0cf071483355c1ab060fd2adfc31707e922562b888950b5d4cae1a2886b2655225644a85dcab7b02fc705540b91f64a5c47b8d411d42064ca0553a78e5a07bc9d355bb952a2a12adcc1930d6d2e0e00d8b82ab6f4e7423484aea08f2a1c6a29047146d56d600e80ee85230ed41198290ab67253cace55b1a4ae2ad2ad7d20d11864a2aad6c34d076a248c9dc84aaa4e3180c93855ab9cca32245c7558d905e5632ad4c42d2a65569e411840d11dd569647692c31ce9568e5c78952a2ff42fc00c886b22fd56864918d14ab3f2fdc72a8bdeab3b012c2a0559b878207bc259559997f626f460855979246079c68a5595832e1d02ac9c579245d564655a86d31505563e9a985790ffd4d4e9a9806cab1b10b41a482b704660bcaac5d02511f5560651d9580ab13) (ReplayFast.packedGroup 6 0x2fcca228bed26d62e7229acef9185104ce4668132881348a411b829b052e0d0412f4133826608fc29a840907725664490900b11ce1a1cb1f93b90d6652ec2d38774ac7f0e2407786b69be318746f85229846248a2b12d521175a39546ac8dd2881314d411f86972622566438c900b2c4a300c5928b97187231245f58bb5074a0404a8590031282279420384091a0e374cb1bd53f0b365762b12cc4117f608fc805931118622f8c5d6840b08be250606783a51281566663a8c41026608fc6188c5b0c221b4c378933fa4ee550a885c68d267d3aee48f8ef1069a153446045358a6a31d273cc68b2c6d14d65fd8c11047e04cc46f85351d7658f4acc845f18e22f241b092c913fe27f48858d011cf13aee11f891d1ae62fec3e8cc112b322d2c75d89e706c21f4275dc453080a28045678add090249d4483832310063aea6b9c68b077e239a29ad62511be04cc6b98bfb182208fca3b9311162a2d445c48c3117c63a9c45082a307422eb429a91210d160f1c07b89db1c820de410980bf0eee05140f590789ae72fec60896251ae62f8ab1ecc6f18e253e4b1e4d73a9f2114c7368d7315b558f64039326ac4b237cb128132942f20a43ba87772976285ab12c23f1baa4c445fd8b1516a22e246188c1117c651dc22793df0742448429a8bad13b603dc1bc80bf2c4958de1e388e6ac4b247434588e7078e015c0a181eb2c1f212c3ba94bb0d653a9e2298ea6ac0747bc1d48b9aab7321544485599877a4deaacac8290eea1ddca5d823904624da29b8d4bb0ee94b1611b92c4a56708c4670518fa976404ea9a8b2d0ffd37b68a190131aa934ee69d8dee826704cc63a4dd58d0e554a099c8cd026514d61b083a11bd904ce6328bfb186204cc29a918f256630842708c710f2a08fc8058dd52c49402e490868b2015375622f8c41186224845d68dd51792530c5f193710d6e03bc9d454c386c2102c1d28fe0a567248411f868711ce0ee41e194c2a31f31945fd8c310a6a4acc58a8b51171231c46088c411842205c308879509c24ce493a86dd0db62b3c5448a4716ee1d8c31988c50e921d2c93a8ac913de101422793f707c2029c8c752b38a6a04cc11f92b318e2304440b927515aa252434392c917920f1c47395858d661adc6e3941b0d0e014477e87390ac14ace29a8c71182231045d68817080a23bc56789e71bdd3a9e202835b27bd37be1b083a91bdd307e6e38557099617442964bf98a12177c2ab453582662474959839f18623a9c98a83b907860f144669311295a2fe461f8be11756307c080840b0a6952b66208be317922eb48e98c209d4f23345fd92b318620e7c6328c111882113c1b086111d4e330c5d683bf078e5612753c40513ca279c5658a371d4e52b4477556193ce4482aa9c91d0c0a1cea959d2b317f5474e30883b123a54aceaa992b29e4f0d3414c829b04164dfc12084b305de3c9aaa9c133047e247447386710d161a1c02a9457179230c46328c210f32117c2708dd4a8af0d3414c829b0416097c18e831b117e1cd425852b398ca1a5c099823f123a239c34386710d1630c46088bad18823084202844f07520d843088cc309c227944f396371a0e2b2c4f88a3714021b743198de52c0644541f0874b018a33ba8f7c3a1074a2e7a03ad11500ea0f8a099c13318ea47bcb074fd5962a3104a268611261a193c7f18fd49d1f4acc4618e8ea873272c8904deda242279c6f653df875e033c953d009224104ce0998c5aa3ff0d8451b89e524dd237ea9088dea3f72dcc5168ada826704cc63a9521114256645648d011aaa01fa700c2ed00d91a463088af716e504ce62d88cd047e247c0998bfb18ea30c4632952117c651e4620944d06b618441a68759254e2b6c7004133923e08fc1dc88cd11ce1adc359869102664ee42bc85a70b4647ea348c69101de0e249dc85790b4e18048fdc571116e2304189887c81df02e40c880ee82670e24099947d037a12b28d3c8c719a20e228bbcd5922ed237e5fd8c75289a4c646084555948634046ff423f98e608fc2aa8b6f11be18fc35b863b0322008c64d955ea2932f845db8ecb17a91556639823f0aaa452448988fb11ee56e468f5149847e31cc2aa8cd78f7651e446986b991f636fc812455598e608fc8d39149122623ec47b959505e2335c75a8445109a064c0cb86b90e8215fc2aa860899af23ec66b8d10a29331cc46691a7262208fc639879327be09843e287c118e22fec58a8b51171230c46328be318b63104610845f0c2236648ff806515ba2b7c5718c111512291c4ed89e7139639cc4a483ff07423f2c8a6919308ae47ec8a453dfa34e51e299ad013228544765238e871b063974319911d0a8147fe43f828d122a3f04401943b29f24952050c0a10c5d469e11f8c730f26469c8ff93350f8a0ef4b158bfb1862319462d8c211882513422f84e10bda18446aa8add15c2291c7438d831cba18cc2a09517223b428c39280bf008e447299ad1ff18e608fc8d383dd0f261f2c2978bfb186231945e4836108be58ac62d8b8916a22c54620944d2916184456e8ae1148e26ec6c189cb1cba3f2c8518e031d4e1d243a5810526ca24cc608894f066a0e9c8f9804d23b209da8ffcc73047e0f7463851a7922623ec47b945720493546489846e8a9f245469943dd92224eaa11fcc731aa22fec2a794810f76))) (q (q (ReplayFast.packedGroup 6 0x1a463488c729fbf0d847ef4d9b8da6341c5658d9b236d4b9e1da937a99af1ef49bd4b8b846e48a4187c29b052e0c3c12f4691971604cc372869119ae59b45f183b918623104a868c75282a341c5658e0b25ce23c2a0acadb2a85335e09986e5186231043088af797f62bdcaa148df8f66247c1dc88b7107a58e4425469182661b945c586970d22230c5a88c5b18622c545c48c4117f630445f1941518e2237c5b98add15b62b8457189e71b0627c472e89492146193c8fa91f309820414a608c6519ae2f249c790ed126e10044ab54c18e96446c49b8953132610048788ec8a82b0f7446f469182661b946188c4117f61a4460851a795ba360c8514cd7877a04cc5ad8cd7046e48a412f829323c60e1a712cd07159628dc71291a69cab25d40694b8b80ea31ca146c923068a20a443588b880eb596c72a828d17f61c2438586e500ea59b463a840b1716505463882a3298223bc7958803102e31bca698c6529761eec3ba54c1ac662b22a0acc4118621b94b3a4b8b92421a1cb2e82a3145b0f0c3e288e6914307bc345924280eb231438486e506d201d448988fb11ee0ff41788eb5088a065c4508c31182253041518add13b600d45d6868b1e264faa450d66107274a5ca1d4075918a1c2438587190dca1a5c03a8b1517124bc46088c7505ea228498c931b12121b6c36e8adb159627c488a948312b6271c82242838d0e24743df88e70c0a3684460877700320b9c141823a851b596c72a870b0dca30c46208bfb0c220d6c51689c915b62a14a608921171631d4a6c9365051a36d4a0a8c6518de31c41788d111b9e591c2d685ab072630825c5cc31188218445fd840b171659d67f596739c322eb25c5cbfb08160d6c4e48ac9145a2b6c5c48b1516a231c49618b8b11e24a3485689090b3e21747fc448dab122b721c9c7090d0e1d14246849d11ce1f149d386bb0a5a007c1c943c98792239ab38c78715b93e6e3438f9aacbb3fac3df96258d0e181477891fb80a648fa7f5d00b03de0f1434596690f82015c9214f2787863c9c7784da1923a1efc3028da09757303c01a8baa9fd30d0cb2e407586b6301c5ba8b0118720ffc98c845326362dcc2cf8adb159627c403a4e55acb61b9434b91fb118623145a88c5b18622c546208bfb1caa59b460883ff11422dcc8fc8add15b6360c4f890a30c9e0f8c1f084c1218643c41038fe89cab31046188c5b17f6230c37283692a1a31d4a3c96251fd63954b328acf1842291c6c191b70a62193ab37cb2d0ff559b6a6c936528753abe45f8eaf117147eeb2d86e516a2316c6188b1518822fec308835b23f628b44e589cd14e62b6c5678d0f2b8259b4a86910918e959b69b28db52cd731bc9698c70a3f73104618861117f61b948fd8c10acd30f143469170accf364c5b15663802e006cb3156658d1a01443e28faf0e2a070c0dc8efc94fb005c00d801914f9598e00c8ab496d30e84720837904322da2b30c91119f1597e2d5860aacbb1f0445c565b826631cab2cc347046a3c72b2bc2ed0ef1595654d89a4aca72b6c73656518d12079439f564f89f201b2b01c95312ae24bc4d580c906f20df41d68224ab83034436a8630aa5b3204b258c6aa417184c90553df882a4f7a4aac86312a90f6640383d8a44742c491151e980a247a294fc805253d25061ac8940a6ef10e49bb53bb8c264eea4b3c35f12cd486648b93aa9b7f246ca0a8dbf1a2144265f79108a13f0ebc84f520b805248628a5cd25229545961d29164a0fb2fbc9054d85a1ee41f204cc0991b09546621495c09e4f248c7934f5d9eba01b28f4c68323d13b369008ecca94f019c9db52478e02491a55dd20115754e9e39893a68673529c8054097812e0ce2245c469091502ee0dd80baaa2b545431d531d8fea4c7298ac91f262932ce15f8cb2a3f31b548fc400586d20012995c73326551ebe23487ae8f4301ac3d0428180d60a02a00c02128014c3e35f930ea59b0d6c96649678c2e259a844c3d321110a461a38290a6270d6ca8c52f98c0a4c4a8f3c4752c0545762c7952c8cb3175c32c457d811a15f288ec58f22b900ce48d8032a17f13248f34f1d87824be277cc8310eed35463798c1f839e1c825f9c19f02b111be41490be847f029ca82413382663544466813308de4d9477c823f183e592c5f98c7117f630c462d8c41114251346108c652c9e17b4308948b0f2a13841df8add223a2b825f9cbf3022e31c46208bfb162a2d446188c5b17c62284a268c2118ca1844002948b0bda13843ca8add148e3a1c6c18cfd0c66150469a8f1cac9720c48c7c775231e1dda60fc46f1df204cc11f964b29ce307c5fd964f88be522c6188c41289a2b74308964d9b06545ab25c13308de3be411f946d026611bc9b28bf3a6222fcc22f9617a9162b8c4a4946ea9cf20c4a738776a8db307c41887750eee13e4b0b446f919a11ba827c4531cda413c5dc446f826611bc48989151df253e45fd8b1516a22e246188c5b1822310463888a1289a31bc64b861106c22b7456d8ae11b0627c472e90a30c9e47d48f98107020a1adc0a683e307d2100415382a912ae40e42888936983f1a343599305183d317ea368c451762317c70156499852301c6f78ba2ac8f169c426559984721ddaa22c5d10abd11be2378132a4ab201492a536b91823dbc3034ef9826624442374bf397ee) (ReplayFast.packedGroup 6 0x23b45648d010de251caac8c6f12b1950b63b28c71235f1e5461050858d2201c42188f5d235e05c49318ee91bae0b8484288f8a35f1a4403884311eba1bbc8d7942d02d2540411e82ef1ad55636a7c890ca85b3ba41fc806b00ce458c57251af8d2210c41aa8233287a3ba46b585ad0b4e05bc35995b116ad3d7634880711eba46bca10c2bf2c0a5084434801902de0fe4ae4922aa35f01c47ae86ef0d225814ac695c702e250b48d796652cea56446655675a45a15e492b4d818c223602ac6c69100e23d74b0283bd2b1a571ca16966d06aa48b44168579284d59b60b896652cda0e147a893b6acdb05c405e8f91198d599606d810b0179571e34880711eba5814ae38a64ac0b21ac15e9420ab8f16040388f5d0d22163400d84712c0a01a4ab8559182e248ac1c08579017a3e4435e51afa2c608f417692629ebb1bbc34880711eba0afcac88211235e097418d831d1ac946be3488355085a10bc8d78cb4ab231a4403886ef1eba0afc114822d2b8e4d4c2d38cdf235f2d7c9db4f5d8d2201c47ae9665235e0e1c1c683bf01de0fe41fa82bd26b211c28d7d22b085a15e4ac88a6502e2597435e91af29a559963489665047a458c17782ed29c20fcab32c6910466564453281712cba4edc8d7871529a63d442bc922aacbb336442955918b02564442985ad24da1634ad8cf930e2956462c08e4e9ebb10c490a8f5d210b235c1c34f5d9eba08f417794e127613d761198d6b106e3d7272cc83d1d9d2abe0348067109d1bbe34880710dde396484287b32a1a2abc010823119c601a4217816926a60fd415c847101161614a3f4aafaa1a2abca1e550d80ce08e4671543da45601b40b48ee8955f20f43ba943d107a2abaa1ec5a509e656c2557c6110eea1694279925715422a0c557959124ee362a842ce590d2201c43778b4598ea30c462d94f918e237fc3698b4515b5396634880711cb21ecc6dd882921c21ddc11890852ae248aca6684711ea2331c04150858af213cca1e4e5980e21a44a6086ef2b2a55c4226965b18b639646038c35177e2e8c3789085210d3966308950d18222eb43788e58acb70efc8a55595906615e4727514ba45648b41c4823901ca01b274bc83326a51bbe3778e05886235ac68f8845108e05a49a98d291bae0ae466484708ddf20c46b544b78efa008c3bb4071988201c46188be318b6304434884b70dde452c63a46ef90aa5984a7c88310ff215e4a1a44b798b612dc63a95211c0912deb308c710de247e45c48b51162a184474b845906b20e8456e8adf15c22b8c52389db13ce360c7398e5d1292115c8fb83970c9e47d48c9810512ae1bbc126832d126e364425b8e1a8ddf2e2458a89570c9e2d4481c8b910a221bbc38f89371b2211f48d4546d938a4df61ae8af89b23120424383fd0e3a364447f5211a4ee361a8a5c6f10da6565284fce830585115622a832d090d36ee3d98d0c926b05a41fd447988ba579a038cbe318ca30446208c31126a36ecb2d8b1516a2316c37891f900e22f241d683350f2e11e49088a751556427c8fa8df710be21748a5521189c2087c544921116ee0ff46f4447997921bc48fc8b8916a22c5423c91df95ba51ca8a5c81b110640e40e78724a13f2b745558797066a1bc48ef890d1122387c22d881b172111e63cb8335043e0eb43088a89148e26ec4ed8d8321e6452c13b864f0192033c026894d129e446c9be84b70ecd01c662d86f123f22d4458a826100e217b43ca909f14ea2aac56e91f50e4a073c23c885f10ba40e4199881b1bed11e648684791121427e27086111512291c7438d831a4618cc2a08d350192012c4a6911b125e0864675407198b61bc4610909f15ba4b4c637946d00e22eb284fcc210f8a09843788b8916a22c543088d83213e428c3278bad01ee142402883c70d1a4bf400f9470823f1844ac440718202047c038906cacb724d4638546d8f8a5994a36509f948e261c4ed909ea1b30cb44464dbb97c624d463a892b18b630c46dd8c649c0b37346c98dfe9ac716046b14dbb8da63104a268c1118e243646e688171c0a2eb45678c211e2636ea49ac691126a58f64889216ab2b4cbc6e6493597c631d46208c3118ca184443f8c5b182254846e68acf1592291c67e8d011a6246dc8578d5509c2116c49a558192122414226943990aa3eb2995c35908b20e84a1c49358de21b4c3088dcd159e2b4c5238d831cba3f2c8db8d2521f22fbc49a9580a2ff1a1c3dc88e691bf04cc3858709077224843d9917f11ce5654396872911be0d14258831f117d237e43e847311bd2bde099870b0e12153c1dc89210dca2bdc9788c311882319463a8c710c22205caa18add15b6360c5658e0311de2eb41fe81ef09660c442564af782661c2c38483b912421b946188c4125e21844995943b15ed4cae1a2886b265612cc9dc92711e491f463e88bfaa2ff1efcb1947d182661c243728be322fe58e46088c7508a64c6c484880315c625243e88c712c7a05b4a6985791a3608dc9648bc88fa358e463a891d0f6635cc3e8563992261ae2b19c91d0d0e18144739221247d53061de87bb26f545fe5f181330dca30c46208c110c2245fc63a8913242a50ec7ef517f986231940998c410c221c2c38492f117122c545a886e526324c6c36d86dd1006205c406882312a631c4637917f02da0214051911b15ed)) (q (ReplayFast.packedGroup 6 0x385452b92f11862524c63a8c411f0650fcb03861115ba2b6c1fe8a891b0655e47018c6f02d205c43588bad2a020efc1098a5d14ca08a48be951d18c92976a1d84cd099e1da46324a57827e1b9470a8a4500e21c24295870b122623ec47b83fd086a10c49cd85a724ae2d3c0798a570d163f6c35d83ed07de21d4532801921c20f1c96a88e7051e051a52bcc6514ae2b747c14a5798622a245f18a5714ba373c60d8e19174138565228071027e1c2c38486e524ca4bc461882bd18ea51cc62095c915ba18446c18e03175a0efcb1a922b26a648b41778e14ac6b01ac2bc958f1002200c8c28f192c0d5726a398adb15962f8c6088c65192a31c2932c9131505291609f86e500e21d4c9c495c918ea53e4a398a4515be5304739917d18e2304463788071c3e2f22522cc7528e62914a1f8add15c6167c98488eb13b6279c4a483592c9a11648c191f7074239040fc84832af625f49328225030a4f8aae4c071271204fc38586e52b2a1a44a5d86b12b9211c4a44957910060ff4b03d47315b62b2c4778c74a87f32c456d8acb287d4e264899396827f01c4ad8960718624e24b1a8cc70d6e1acc0b781692cfa03bc09f917d2c8659fe21294f6827f01c449083c3027e10941c4413f80aa30c443a96430f2604fc9ce806d09160d1c7ab829b044e299209fc06b0ae251fc9788469057204fab3ec92103de1a2c39f564398821844a1d949318ca2f8c61083592c85581e03896351242581ab3cc0550535581e35b86b302d252ecb3a88d92c0d59d6ae387750b4e01b2b32c3c503de1a2c0a255119a023b029c4c0710d6e05bc9c452cb86b24b2a7aed26d198e54447ae86b4ac6b01c4ad891572c6a4e24a49943b29f23bcca318adb152e1acc2b187e718dd4e2666386b32a964edcb368019196648941769388ac6b331c03895b122ae59d435996792cca0084118963519c15996a5d8c75148a3bccb329463100623ac56e877d2c9a276c1098e4117c559e603895b122ae59d4b3c8a64acf708e45725679a98a49e4b1a95c6aceb59d423894892cef20d49db5675ab2a331cab7957124da2994311816920f23a3468d566da4da2992b32d4f92886241ab26cc15182629fc79555c98c4655c474183fb19731fd465c55c78ef60bbc3ba55bf82de535a6b1cd6302de331c31180829ac702240458d62ab63244c47d88f71ace10d49cd85ab19aa1d0439d90410d1607c2ac8c06900ce214a92fc31d1001391e72388ec802f05c400b80bd2af2066492f558d84be0a62038c8cd00e1561e0b49579ab7e0fe2a90c8c1116e0c4c1a751778da645daa66c343053151fe120830ea2ef45dc6e64ce9974630e45ec841519d14f7e1ac93de8c17157c2ae85a90c1550c61cb90032a4d50b681d8b9a97171eec1de8b8aa7c341941a9517d98e22f243cd8c20a2cb200c47a93e0a1c3304463294f91f06426656f8e7318de31c45e488051d953f561d083a7176d37761d08ddc81eb066407a4f839de6563265bc31305313016178844a970716b42834a83996e23da348ce4f1eba1aea038c07118810f7660288f080e30f7403883b90d2210941c480bf150636d448f8c3118b631d4a90944d1c163aec683844d14e642642564aa39f06458a1eec3dd00e22a0c6da8aa3287630c462d8be318ca31bc63a880d06b24c32551c3dd00e22a0c6da887f0fa62d445c48c3118b62f8c6328c752a4218441ac875913ca29445398adb21463f8c6ff8f3b1aaa0e4479e8aa295072a0c03883b90d2210941c480bf07ba153c5a2cc3118b631946388c752a42205c7058d5925512a0e1ee8a83168a524c62d8c3118ea1b4c476917d15912d160388691156b24546b34aa1ac9a2b72541c3dd00e24d9462d8c3118ea1b4c3088be318ca31c41ac88170eb24aa45288a7315b62b3c5238fd48aab0d644cf446f86b218447018a5114b235144c6916487bb01c434894d90aaa3dfc21283b9046208e45a287b3123e1ebc1ee8ee9287a05c441e8dc10eea22dc279808710f90f763d988e7047208c42378dbb1052133c1ee9431116e21545508a831bfe2b7452391b7156a59b4b314a83950659b45c14aa1954259b49804b4580e2536434885551efe08e41dc8425071243845a2517d9a0259aa870c0bf084a5654ab78877089a11ac2348ae726022e0cb318ebb8da61bc44848cbb1c152b9e2bf86ba8aab01c48be94d90d2215546188c5b0c221d4c63a86d3162a2d445c48be318de51341ac899f1bfe3b04430886312aa258c5678a47139641dc8578ae68aab1ecca6c846f1b7620a426790e10eee3aec50b8abf1cb213bc9ce926328fe53342aa9663285a2ad2a66cb83285a2a0a2aac8290eee2afc3fd88550aaa46daa3fd301154250b623595869d77247c3d9834d1d7640a4460517da2fa01c4a6c8b44a2fb30c403886912b2a4e74a6c875318b62f8ca90944d06b2267cabc948aa10b5654abe4f5d82d241e2038c07118811bbe52389cb0c5e0d941b1917c87bb13cca66957080e31bbc038908507ba3d746088c6518de31d4a90944d101a4cc290fc365126d42167ae86ef2b621bbc84280710d2210c46338c5b1eba3194010801d287635ac4018ec72a02084c116820d26a6591c91b85ad0b561134a3f84712b22023456e852d151250b43b287930aae1a3490f50859eba1bbc84295b1a926316c6188c750da6) (ReplayFast.packedGroup 6 0x4d4c931806715c9096e58c83fd06421e4c5aa8c7518ca308412d8c30864301c458c922b0c060c8258cc3f507e605a40b891632a010c86038891d117e22dc18683210a0f0fcc1fe8c75184230c4283852b9b563192283cc6504b713847c48c6e84873fa452b813300e24e44162824310aa21aca1d8c75184230c412d8dab187d096e9718add1de6241a121cfe914ae04cc0389391058a096c3728b19089a0c4418d831718ea2d3c3c9890915ba2b6c5448acb048630c43fd92e31841090e3c9808d0a56200c47783fd2946498c1218c2128c230c2121d2710a0e090a5a7c071272231d43728057123a22fc45c87310e52200c1e48b4f24c6367e1fe8b6b9dea242258cc25b0dca3fa452b8057026601c49c882c5123a2c6439886030e522dac04683c917ca2d3c00f9432969f2d3c0a18f0f01e60664abc4be5857a359258cc25b0dca3fa452b813300e24e44162891d16322dae3c98b5518ea3084618947325c62b725aac2bd06421fea58cc8bf116e0c3419088b3a07e367a190c9351e95096e7f48a57026601c49c882c5123a45d43c9825b089a0c5c63a8321114e1fec6108c3118ca4b8c8f28c1114022b74411880d10423f54abd8d3716322d548de8be486434fa44018a7d184230c48e98c6484b745d47f4808d0a56295c0998071058a331c5b588b30c065214877808d1fb60c8412d80211c0d4b8e544946118c945d67f48a57026601c49c882c5123a31d48ba83111172200c53e8c2118624796a1d8c3f1b56474e270946518222b3ca1b424381120234562882f010a090ca48517580e22dac3019391123a3f6c35b816900da0cfc45c8321180a3c1412d50ef9f5a2b140424fe980e204cc70a8b6b0bfa56fc9784b6b923a2daa572c2ef15c93aceadf8470987f30fc6078b11169a2e145f086112655336e61894ad18c92dae971868b0e752d967a28cdb00420064470c52911c129f6a538f4a94c32d948778a6127b229f4b3191d316d536f68ab84708f9f1f3c1a74b8b8116358c43e4a57826601c448e87c11cf201545c587090e164bc41a18a57077a239c14c8729063a22fa52bc13300e24e4448e87c11cf22e2c37287090e164bc41a18055058a36f42269185283a0c5c7f48f25052a200c177806d02d20fe41fe8a57180e30e45ec85351b71295e5228a571c3247946084dbda72224746de4e8585de09026dec3430f823acc7f48f2522ea3a141fd82bd207d2e2e0388133123a1f0473c805517160d0c97783bd05320a6c1288233198e36f2977c13317160d0c0448071123a1f0473c8055058a4e449779185283a3fa4792829505de4edc42852ef82662e2c038891d0f8239e402a939106861f047598fe91e4a1adc8bac16900da30144fd4eb38112023418c92f507f60fcc14a81691d192e2e0388133123a1f0473c8b8b077a331c7598233045249e45324b8b80e204cc48e87c11cf24e445c5813f0bfa4b8a6cfcc0507e52e2eadf807094af2c145bc8b4318122f6c9ef8ba4948b312461c8beb12822ed20f0ccc70222071c0f08e84858b01c4099891d0f662914384870b058a2e2c9788a571b3e461418883171aba22e441f93529b3f45d40b480ef10960a0403686031b3e35728bac3f507f648ac1868d5c94af1c2c3d9891d07921ca452b918519d30c4445f4b8b858a01c4522870b0e1204cc3d9891d1ae6285c9788a57230a0c446ae88b9109605a435d94bb0b0a00848154a57a722295c0b48ce31d1a4b5a52bc3fb05721aeca5d902a858b01c4522870b0e1204cc3d99391123a39e402a8b8b027e0d0c6ae82c502d2295c0998071272229143858709123a1ecc73c8055171604fc1a186e522ea4614a0e8fe90532200c6745175826601c49c88a450dca24743d98e7900aa2e2c3858709027e0d0c6ae82c502d245d440183fb062a0a64674c39f19d238661ac8be299d331d470c8c0708b233a46c34e199c322f6c9f88ba49c3347945cf8e1917a947968f28baca2eb24748ba8fe88f9f0b7c3e752e38e82540c35b4a45948a04ca7edccc705720abc6ded279010929163d986b702d2583a162c3430f66212c0368fe9046a4bd414a413fa5de4c049ec966316ca4a045b5413380e204fc03a87d117c62bdc03880750fa22f8c1dc892102661c2c38486e529b232e402a92e3171645f46188a4529f2385463a82c51b7a0c8cb20844d1fb6243a96ac8070aa536f6a7c8c711b7a2b7c739938718dd0b16a7c887522fa096c1fe8437058a4b541918321089a243c56d8acb2ad631ba96ad4f918e23b545d0c80718dd29165228ba125aa0c44a4484b303da41e296ac4ad095607b4189830d20f21fea5d0c47310f62cec2554a45a77210dc2bc883326d10cf619e95b6827f01c409f87090e16291449086e517424bc461884690f5e310430892d5175a380c5288d071a8a2f8c6918359019e0e9451b837b0eba319296ac92120160f140f7868b24861f2c14784b0974301c4522813f0e161b945d08cb9186231c46de8fdb95ba360c62086112a2d3856385870925e132e680583c503de1a2c92187bb00ad22861e288a0974301c452289212b2a4e745d08f7f07723b5c3d7823927a20e24036819509652e86522813f2b2a4e74038870b0e121a44abe94bb0d6211a41fc8019056e32e252ec921078a58ba52bc3fd2af12916038813f0e1214ac38586e5148a)))) (q (q (q (ReplayFast.packedGroup 6 0x30445e48611082e4e3c32b906112ad04ceaca9570821f03d403880170d0e1f141de88e72982244c618810f089a04cc15c8c7518822eb4a31861115ba2b6c6c18acb1c06527c37283fd2c7d0ae60f08eb3063e0c4418d831705262004119857910a50786a4494e108e21c2c9db410f81ea01c400b810f03c21f1434383bd11ce244ca6088491de6518c56d8acb293e0ff41aa83f518ce08cc0b88a65287a13ac2ff82518aea16ba0f0c071077a043cab8825b00d615e49db954b29a61aec37282c5100603bc1c483fd02233bcc5b5410f8d0e1f141de88e7122631d207ac01700e203d422682b9021e04cc0f08111122623ec47b939b07da33620f0c071002e03d408781330572499463a849703c209445f18c111926105456789db1c82319410f8bc884a3200ca4441e18dca36f2087c0f5089a005c03887190d2e043c128833903c10ae607a844d00e24e2463a8507089a3acca44880320f205a435b86e51b3e55e2128cc49164a2e5c60c8beb176a09447b584130822279468396372c1504ce3438051078e5844238808d05890446a4994f918ea241c56d8adf159639cc4778c11082a45245f340f581ea01c400b8111021e30c46208611026650ec15c8ef30a0f518c56d8acb0a0d0ae660c8beb091a29b2099c11102660af478c81e1988230c45d68ef312822f8a088c1330112023407a801700e2078461882c518ea3bcc6208611092e1b9408882b8892f31d47799473179a319440b8b6b0673304420a8be282230af41f98cc724da02140888f9d1f590b1634387c500a239e41e3923f0e72490a0f0c0f500e2005c48995b115063c4c37290e0826701c400b81330d0e078497887090bf20b141fa95030e790b169ed873c84a3306422c8a44848717e428a8f5729e9078608781e0826703d400b8071026630c4121825d18ea3bcc620861104a20ae6a1d949329f2518c56e8adf179a272c73983592291094612d92f10e12331c1288eeb057e044410842518e1259b2121c0710f8a014473c83c706a65614a94825e82673854ad8410f8d0e244c47d8435273617fc6a740f580e2005c34387b92712043c07a8053079204cc046923f0e5e331c15c413381ea043c0389389002e1ee4121825d058a04fc3848cc70265090e08780712712090a07ac10f00e24e2400b87b906720224089849704a205c405e80f52af10946044808d0d220214128822b29211a4638c869709de1dd4ae3880324f2213c372858b28e631d456e8adb1b062b2c47788ed03161a445808b75180e105c7d146918a52324c5ed8f85173514a68598c088a0f2f8c3e68c6e892f0af424b85071ad20212283c5810d21125e9b08fac8673005c038810f27121ee412182c5027e1c2466383390a0e08ac55784970ef63c1427c944b00d9141e7568338892f2abc6024339992213bc04342c5a7120786385816f03c1090e12d813f0e12090a12dc70b1ac5043e0389389002e1ee408795bf04b6023419c82b9003e05c4abc8e8307f6112c034858505890ae624b82b907e60fec0888169180a1dda19cc08d057a2f9418e83391ad2125a19cc3391dd5125e81584ef01090ce6088949084b71ee49c495bf04ba4bc43848cc70266552c97842438afe3d72099c24304b60c8427784f90ee604cc0434321a5ae1dea12dd2d70eed090e121877b0eea2abc746424389de13e404381110eee04cea25884e82232afc49a8e8c821f1ee4038868700a239e41e3810f0112490c3998cc7022a51c2087c35304be08ac78291e30535005e0388133002e01d43e88be311be2bda00bc0710266090c00b8f7f084a0ee41c4810f0222015407783f922c61f0412d4111a01629743e08056821f24741dc810f08d610947bf8cb9046208e40778ee90d7652ec6dd410f884a326425681ef01dd005e121813300e2005c23584690222043c02b833919b50446038891d0f664bc438483210bfa1c2445f84970e81005e09982430222005c038810f01123fac66d42c587de1aea00bc34500e224743d980171aba0c645914111826601c408882430a0e043c02b8339058a2e2c1908a608a0f01c43d9900b00aa096c50b887d0e120c862ea86b2822304cc03893910486005c08780570642238419c82c5198e04447708a610a5240fc5b28b2300d6141a294c5fd123a38e401192790e8214a40f6889500d90ce619c870b11412386938957c864301c400b810f2722247480582c5198e0c840888ee114c217f445f88b706962144283d2790ae22382190c2c51ac629842fe8a7d116d0b16384870b14c1043e48e87c11e4e39e402a401780e224743d9900b00aa096c00b8603273a043c96b8ff6821f180c9ce884b115a07b40b48a030335005e45b883d10964e740f6816903361d043a284ad29ae03c40878709002d096e48e83c328ae3bc2121c13300e24e441628a571fd2090c4358319063e141a121c071026624741628a5704863fa417a939104b61134188831706421e4cb028b4f0c06229c9159353058e53bc1098c75287631946108c3119d62a145468cc51a0235fc6878ad1121231046088d370c221c0c94790f91a4a2e249458cae969f04cc03893911fd2090c1628a57123a096c18b8311064258143c993e910062d3c3728c65184230c42708b558f0e477a5a7cb4f2af21cec3a0868b2a052d3e91583ed1ec90c8679288b92456) (ReplayFast.packedGroup 6 0x44ac3368b5b04b62d5c6b882130422094c84d8a569ae329846358c790e8e35c2870cc0f173e0d8487043a987522eca59ac82f166a22e28afc7a51b95456e5ce92cb17a54526409881512ad443640e915ea1f3076c2434abb95760d8c9a2504b866a092c8258486a1ef078caff50ef93b63902870cc091826330c3a39022a16742c4a679222a13f083c12c50999e3a4216105825e9fb7255c4a989371fb6041458e4407925e24dc4a989930542101c83dc15907cd418617082c2a0af0ccc405888ca08343dc692888d1116453c80b4feb842612da01ec03d007246cc5a14fe990160cc44464fdb92be24bc08285c09fab31f47c6c09b179d3de663e8a6194c2309a7b2cc2709c231aa7aec40520f53d5e75196749e4f316c6388c7524b231ba78ccce3046a01b2379c6f322b53bd698293fa880355ec80b8cad08021202770c40119593ace41892731df13a3625584b1273a4ee41788197089139fe6f08bb29c97399c5cc4b4f8bda143c6fb8b4f0e49027647d809d11ed38e61a588b8985f22ac6174131895e04c42554e1580a20a52703c3cf09510f361e682929bdb1ef49d74cdba81a336a6eac235052536f63d195c69b770f047bc4dadabd241726d5cf9101792bde57b8bfa9ad352cc1fa4d439f4a2eca672cd4319ca447266dd5f711ee23ec66d82f11099358e2cd85950e3d34ee28c84cc9a37014c2ad4ceb8d0618f2674c49f094a490a66dc4f70b4e53c435d4cd9965a536a65cc321276d32de11c9056993b20e4a2c4c3f918e0f8a612d0710a021ff42d48c24985f0c343fd4c25861a22ea049c67f0125308e838863c980b212c45d82e719c52f9e1a4823305352f362ef8e1c9757015414a4b97845e1dda5c5d3b9255d2d9668f806d11fe0bb43bb4b4f839e405a592c0e9071d2c8e1a4829b05de22ea58cc3bb26f52bde5f1840b18e92b962569555096129fe32180e72c3529f647b88fb2bee0276763809c94db403c47d4a65a73a0fd2530c79518d529761a384a904f60bca52bcc7d18f231ac5e78c171b5a2fa212dc25b003529160f18e7e942f31e4635880d1901280e28c8556926b075424148b39166490a470cfc50c15237e1d68b98916707d40ca863e91631e5c9294895a7c24bd465b487981ba1902325cacf1596360c3258fa490eb34ec88647d1980630646318bb517d637b462447cda0e220023d7d54717f50046008863a8e7357dc47d801123e2190a399cce1205608ec03584fe8a5314a4603473190e62002099c13317c11a463a392548a0f279c6ee449799aa495a245ce4b120910b68b183f887db427c1fd4339919601d2099cc2f02662eaa190c2b7105e1fea18cc78d11750b1618f88788573215c402874705071f9ca6a890684b7148464742439836307461292d3184504fe6e88bda82670d645f0410f8f8a0f1c97b40f5923a1f0473c4075919a005e038801701ea01d43e88be312420ee48bf8af681eb01c400b80f5021e59a43df96250e124c52087c07101ea248400b8687145a043c7bf842507721ebc9e8917f09660e248b181ef01de0fe2087c07101ea248400b8687021e11ac23492f102231c242fc873a821f01c407a8921002e1a1c5168ab5021e044442481330e121c2c978813f03c2008c46d848b273a16bc3a295e3274d07864908687145a402c8fd413f8bfe1cc49ce833d2b0e01b2099c0f500e2248400b8687156a043c088884910ea331cae9939d0d6e0fcc0b78169013e01b48e388b114ca090c978411181ea01c45f18c3104b60444372870925e20af46b4811507e60fec1fe8f0f2cca59cc620411180e2005c07a86871242574cabe410f80e203d449080170d0e28b43dc900b00a6421408787090e1648fc2ff8731273a12bc1f9830d05be5012087c68712421ee451695d3273a1adc19083f302d213bc55f806d28b6346a07ac071002e1a1c07a891d0f7e1814088810f2c661c24aa9411182661c2c0db8742821f043c03880170d0e03d43df891d11ce4e4430281e11baa1c24385923f02221efc789828b027e22fc46083191165078648e8dd50e121c2c141884b02d23e6c0cb83f4821f01c400b80f50f7e2474302810f1baa1c2c099d18519d211c2087c071002e1a1c07a87bf123a239c9c8860504b63754384923f021e04461e4813b1f35043e3df8f13051604fc43588be81eb03d40878111089a04cc0f08c6529f2518c84c8c1083c303d40888133002e01c49c482b9155e0784915884f2cf60b9493141e180e2005c07a810f022204cc15c8803271231d43dc844d0d0e162c2ff84f90b4e56fc2ab84710a12023429686b3096a1b940f042b98f720ce20f0d46315ba2b6c4f38d8315962dac476818b057104ce038926502660784162922b10a6019caf78ae4858b15e4820918508e20c5c4004133ab2a078441a9353057a1fd482084708223043c07a813316320ff4218922b085a31d40888a7f293d044663a857924ae0b144018ef3022223bc3728ac924f234045329439120d0b162bc92572b2605b45324133821e03d403880170d0e1ee49c4813318ea0ce41f685ff09f21584162805287db48ac64e884e86731ddc3ba8231047213e4a1e42c58f7201c4343965b00d2162c2ff84f92cea1dd42ab86b3100614247c686e5096a53e44828adb159623bc476818b15ba360c4f382b9962a2d445c48c411862)) (q (ReplayFast.packedGroup 6 0x1e442ad887104bd04be1e0838b04520e2421293a91b1a014413c812f22163d8c344865d04aa1e2c3c794071ca638fc2399065096217d4492855b0b5a3ea2097c3c1071609e41148389275201440f781e3094a3c4c09781470cee234402883c127520e2c114827903de078c1c484a5025e051c33b843923d236347898437084a0f5c12a878b0f1e419465a8f250bea156c12fc4cf18ed04be028812f04be09543c790650bea157a12fc25f011a0c74792860b0cc614b4772c01f022919761e08051221605047b1865d11a1394e1e08051008258b478484a1053138fe08581e31e11381628c94069ae32a1c93082191cca2b2c3a38e931bca55941b5841d146e255c81e8fa29a871e8c3ba4cdb9ca61942651c3b91f4d324607583bf0d0a4e040a5454d96561dd404683130a9a22da595c7751ede23042a6c54d2051274e48988f692e30e2491680eb05de01b235cc1f905f20b4412789d3066d18ae20a84591b9a44848628ad48acb0ebc22c956124dd0cce30c917885ab30049668be8830b066468f402f86661594640802f030a30dc63e86e518f2385c56e8d831b7e18ac16a86b88c571e4c61b8c7d0dca31e470b8ae11cba36fc6308add08ea309c3cd85ed1c6631cc5e787250daa233c31592e717d118ae63c835920ee360c4f38b5d16421b945ad8c47165618448368d431c06272c08281d90e9e328a0c2cc3718fa1b9463c8e1715c2397456f8e7315b627c456e8d8313b636fc42b8185184e18ac35ccbe918e61b943d188cf16b6311c5958611163e380c2848bb30f220edc65e922904b118ae3728c7d18f2215c6df8e1715ba276c56d89f115be39cc5708e5d030a309c16acc7318fa1b9463c8e1715ba0d6483b8ae11cba2b6c4f88d8313ce291c6df8c6117262d7459086970f46233c5ad8c47165618448fa906d1a8628dcae081050e9e101c60095191a3e51220c2cc6118fa2e4c59084750bda38cc392888b05aa1b54401904911fe51244ce83fd087630045f48ec92596067c0ec402f98fa1b9463c8e1715ba276c6408dbf18c211d431286b917d20d6466d8c91005e1e4c63e86e518f2385c5708e5d15be39cc56d8a9715ba279c630885717262c8434b8c270bda31cc38f8725030a18ac44788cf16b6311c34a8b2b022e350c4b881d9064e0bdc4ce8cad0b221faa6a1c19d08ce041c38a839d0bae3396122879092e3309c5ae86e5188e1a5408b91310b62143c38a89710ac6163266dc63b0c7e5454a0794490322347a648c3590c4a385c5708e5d15be39cc56e89db10ae2e4c5908697192217b46138d03005f1a0c5d983a5005e31ca648cc910e3d2c2e0d18b0a9923222c39281850c552aee46786948d7310ecb0e88ff0102503c68f8773071a05a4a8f402f8f4613ec3bd802f0c8518ae404880b1dc9159619986e518f2320463e8c6b1c2e1d1c56e862b0e0e246c2b28c471a6630dc308958917d118ae63c8c7d10ae31ac3728e1715b62a5c91a8add0e8e3184639862b186e1a448d288cf186e360c5908c470c222c7c4e583631fad18ae6358c7918fa1b9470b8adb15ba360c54486970c561e4c5308f8d0f2a233c63c8c7d10ae2a5c91a85630b1a189466e88050e8e1b9434b8b5b0e2a2cac2d885d719ca1e443b48253042607ec35c843b1c7e324427680868d73311c2b186bb16422fa4a78835909da28dc043861d25723f5c6a1462b8c4a318442b8e1715b62a5c91a8adf1ce6201444585e50bda33945ab45659236414a199cc7318fa320419986e50c5615945908b5d186e31e471e8c1718020ac41b08add15b62b8c4ed89e71b0627c44a486b9125a1c6438387090e16311ca1286111c060bd455d8397020a041c1b0885719ea41dc7ef874f127624e44da89a1049e335e19a915121f132f61dd8cd696331e9458c4abb982e0e7ca3483a717d22f3c52bc7a526f51ae61b08c171c7a1d4c47d86b907fa2fa41f090ed28d20ddc90391f68acb0ccc31586e507a64e5c49687070e121c2c7028b2116ba2e4c61b8c791c7a305c623942517d2385c42b861105ea51a41ac8add15b62b8c4e58cf520ee276c4f38a9712921d3c8c980151bba115c082893b126624dc4e38c8b12ae38ec40485650fd518aea06892d0e564fd4a8a84fd281e52040b48b64866731f46408a570dca18ac38387090e1631ac1998a611f1a32f43c98c3718f2311ca128747100a385c42b861104aa2b7456d8a371b062a5c1ac8e030fd22fa45d9829d0776014497d9236866731ac52b862b0e0e1b945908b5d186e31e471e8c17188e1d1c4028e1716ae4a7c308855315ba2b6c8d28a3709b60ccc5448aba8c571b943158c6b197b30dc63c8c010e8e3f7c30891228c5724b437288fb07fa10c43158c7918d6026c3a38b2116ba30dc60b8be92a62385c1ac8add15b62b8c71891a513b641dc4a491a9060a32f2315c92d11f60ff466d8c7918d61d1c61b8be91c2e0d64a348add15b628dc4ed862b06f129f67b28c3694af295c640951514fa1cac4964a5798fa295c6408d712bee29b447d863b0c864e6c33f8cd5226935c638587090dca4fd439584cf0102503c31f92571ae2298466d4d7189da13dc9cd887711fe0b9417783f3156e539266dcc7918d62d5e3a38805289e385a52bcc7d190224b43728cdb2bee29b4a2488fb0c76190c401939b19aa163435d925707de) (ReplayFast.packedGroup 6 0x1f6c9dd45179a0e18bc2ce90af0a2e24ba78bc00b014e4eec4cb85bd0add2cde59b8ae09deb16b46884ee1a90258ea76ec1c302913b3e64490589ceb35f4b044e5f8cfa18fa729c4031dc1306660c8bb494f3302453c8a809833394c60c4e059c0a362a729d4551c0a361a71fcd012531381656e89e71b0634726d3cadd13ce400a68ecf1724dd344e5da8c1918ae075c3758e5f253133a63788d5518ef33dc58f4ba58df22c7a5b8c3f907e606f48c24afb889a0fcc591412f95f604bc6144b2388be549a498c4e112612c6622c8c0a95f704bc76e4a81974a30f471b8c0894bb301c0eb8ba294b702341a7415f82be3472454d2ed024921e696694fd22dd1f265678a5f16c62bec5b886c30c321aa435387ad91da23c42c9817d2709141e6c384590a0e2b723c5d39b07e9199664b9527120d182e34288788beb2064950454b843e1e5c40b8d7c8a9348e461b45459e52315c63186bf187114b62a580568a37446c3a688248a2f2e341ae882509971d3c51b449b882a4a9a204ce1f15ae325a158c54509fe149431c907e84830f5c92f40f3acb2593a021c0510782198c07986830cee1a2402140f38abe584428c93dc8087010c02883c10cc6006c158824120ca078c07983471e3a0bb425940f380360ac402883c10cc60904832846b058207040f18141017e06f40e280431e2601043c7878b1dea2004079424185320a5c1a38240856359640218f132b06010c7898051063201041e0866308e6078c0e081c5037a050405f808301b201b427c8d432cea41e4079c6b51f6e03cc56d82b081e7341c0854043808201441e086630036126424d82991e3a4194b0881c10d1a1a243418141124a03cc120810f008658b418cc51909de156a087c06d1a3e3b3a079c067046a03cc9b7878f0ab5042e61b9239025e18c2020c0510782198c00d834d28223c7483281e30082019c17782e105da08d452e84b32c220704235891912461a0c33b8141017e03cc9b7810b0f1a1524591410b8ab6177c22693591f6e242456e8adb15c2291c5658e5d021630e412f8c6282173ca4acf404180a2006c1a683c128223c74129804103c601b412080432c5a1464277855b021643dc25981c103320502085c8a91a85010e1e080d91c7d0106034806b0c02090427c884b0632156a00dc3c100a2042c08784090f62198ca0184cb00da006c1a694111e3a010483281e30282036c02185192c590106300865d10da16b445d401b88121ec400d80db0081006e08784cb00da10241e080510f62500c00d868d0a36145c28c8a808a3713ac540451788120f0402887b12806006c3468a810036014420487b10d061a246848ef51a75132e20487b119d1129e2bb87f8881314b400d410f82160f0407281e91e1101161e0805121320a62021c3c100a22f9c03683c100a20d34300934f0ab613ac021401b82160f0402881471b4e146c6dd80bf01d2036c0e481e3021e1f242538a5b0a2e011400d8d130811006e02284a7021636ec0f180510782051c07487b11632198c00d92fc881317d491f855d0c1616a45f3806c808b042c02883c1028e036c3e48dbb03c6129c52d8517021e072407480bf1b4e011426586b3081217d63e28c768813042c6dd80510782051c06d8da70a3603a408787c9094e078c52d8517008a146405f923f061e1024119806d0c022d1462045178cca145c3d644a78f92042c9e485f5094e17d408580511b4e0f040a380e91a2701c463945f58a3601443d8851d0abe17d40368ce984660d1c78e44a7811a042c6dd81e30782014468987c51e2633a42538c672b19344e087810b1b76072402883c1028e03a405f8da718ef318461b8c55188e48e412f86e7218d1f2602887c91f5e2c0e3d887c518e51f26028810b1b76078c6d387c894b708a49f980188f931c54098c8cf2c55043e3e4810b00a20f040a380db01d2146c0968a5b1b76078c28a801b0682145c28c81311a9a043c4684131821636ec02883c1028e036c074851b025a296c0f1851500360d0428b8519087604c448a88d08f9301441e0810b028e036c074851b025a296c21d8da70f92344c03647c989d615742ac87c30bea597c47f451b8782039413cc1e91ec5049e148806c8217049c3e2810b18e5097e09782790c6104be3098611187504b6114843b2881049e085812d07820144093808b021a078c20492b7025e008497f412f825a0f0409381e31ec6039405f92b7021a042c0288409011648fc0dd81c1016e04bc187855d04660e1428484cb00da17fc2d587c907ea404c47f943b1f6e30c462086111b024b6473a41278082042c09683c100a203a406d80e5024e097c05b812f0aba145c08a425f804208a49148d9d0032045428d92fc825f02dc27593b900da0d1c12f410b825a0f0402887b10cc6042c581851d025e036c467811482171ec41e08051280604b408581c103c6020c7b1851901ca157c2ae85a927725834036466384aa0d0414c465d8a3a17d42ad412d8a5a1ec409680408a5b1a3463942799e521afc62b425fab1a0234044834105323534254412f878201447b1855f0aba07a42d493b927fa01b2020c3c100a20e240978299094612847898f630cee23441e0838900a204bc14c84a11ec619dc3448141256e128c7898341069a0e2c11493a91b1a097c581810b1c0a010212fc51d0bea))) (q (q (ReplayFast.packedGroup 6 0x50de06f8082a867211cacc542f9b825482a12c543285d504e3cd8e1ea8234b4c56b8e08a81b176c38a540995ae385a9dfc3bf277d3fde4148ff6a80f12b4259831106a150163ba877720262afc9fdd0bf0baa1fea9f9c123024a029406b53f190d221ac8de53e1a6c616329efc7b9021d26264c488ec988b1d2c1274bb1976231149eec101254d39c60458e70967b2f745ea8bdb17b21be4364933091372cf46dc8c0a89b324cc26c8cac84e720ac4338c7510ce20ac4358869237a4f743f9827288db0d848118fb284e706dc0de889b112e2154226846d08d612cc13993df077231ca9efcbfb10065022236c3f908d94f7642a880307fa113463a827311dd4f6e3fd85d50ffd4f663fd88010b4e160a9e4c48d1b0d4eee0e291bca75f193c32986e71679051e34283bf01d2051a9d4c3f907e606f423853a79d8e23e2710cbdf187a38845d44e7d8bda39f29d0ce5d1c654e063758e48a6cf19f49eb863f21824d060708082a4e301d46188c4f12962ad4a0c4cc7a4da331c04151a19e1e35a212fca4718b6097c6184d59a6ae35648cb40cd8c26465c317928b019a03148d04f91857e0fe26f6c6c313123bea44ac9232c010d4e1a98089112932fe27d8dec97971464276855697072f2c6404aa38eee1dd411c84fd00d9152637596668a474804588429188d60fca0afc87110e646f2096d367062e042e23591bc807f00fc096810b268a326a096c43b076a0d34ae6410b876a10ec1c48d3312360ed401f801b119610ec04280e501b604b468f8b83010623a4467838705de591c26685090216375c0af802f0d65057e938817501122a8a085c0bf2a3e3edc2a48c471b0230da01fcd33119e232c0af87b100aa1e9448d8919087602141da878507121e0c1c38291017e03bc114810b0d761adc2d38dc72c8e2d6c2e98f9100da2b1401f415f92362464465843b010a0ed4467838925ce0e1c05f80ef05de08a408586bb0d6e169cb238b5b0ba63e440368581007f46f40af803e821731845d98c470216315465f8332810b0ed404385ad0b4e16aca74808508760e1c82a8229010634ec26680550a42148c3c18663237a4b1c4658f8aa58f246c0f39341095944de42b8c7c810b021c2d694e90b4e0ed40428425226e08a41c592c71196547c4678ef6a6a71eac1a68292a26f021421280870b5a169c04184cd26a6148c07488cb2a3e3bda042c0870b5a169c1da8389070e038c1148083099a1e0c89b40838106021289bc8cb226d4d8656e8d98a26f021c2d68d09076a41542d38d3b0c760e2407183870452133429180550cc614848de936110921f4c0ce84b50b161e242c68801165a11ac1fa814d17262d7463e8c271766315462381010df218648e0901900ca294442f893f146a28c489b536f933607729b0c8cb2b2e1a52043c3b51f4e4ee4aed4085810e02148de4ef7976631546008c470df2186477b8b62a6b323b437c9666a6a74ea49a8c5ad0c854d1603490252bf5168e433882d1176168c3fc5315905a180c45b4e35a73a11ac2574db783de1a246dd4d05819e087c1d183591c6a34146db50858f821a1402a908505314c0661b86c918a94bfe437886d23791a4e3a0873f0c0a1a4a79ecf3d10c2258a97ec91b1a2212b297bc9f314be2b3c1f183e10d4e23cc10384c30b260b3c59952ef97f630446f78bac9c2b122c64043cd9c2a0f32971c02100d616b49b452d981d601b283ec6eb1e760c2483e52d79a0232845b186492005477e344805123bd4ae61058258a56f184c98552a7a37633dc8e04fef843200248eb8377030e3fba01dc6c311862b2c51a88ed0fb61a9a01cc03900764ad2184c90506122422695c3c11a554a163de8d5ea32b0ee449088e6989b302c6268bc29ce302342384e2ba4be244c73892851c56232c4668bad188230c48ca8c5a8c8b1dcc32252a18b5a18ea942d25f1ad610c446b89710b5a4a0e46a863aa2c318ec31f85ad10ed39c621888fb08620efc1c480e520aa0ce406d9271070e08341708915250602241618c9b22c201b404589110aee39c43fc528382ea55e423883f4a4e310c4938527381d618fa938d3a1246d498e6808a0922cd497e21888faa4af1bac38f5255902e3bea91cc815083623ba911c6db2417204c47651fb9ac618ba8f4c8290ff547967f191e3a2621c828efc6050f86157a8eec34d0f863b6a8e9c7ab23b946f6a529424a033470437c9018a3671b945b1519582024654851456586b21592702c6f11c094616309862f1c7e290a7e6c6871f9945e622c83a106b2126a8bac6f91c613f363df8fcca26b039c0f58142a247504c31d510b90aa1e4287bd00b124244ac1dc88e6a1e73bec94286a6a1db019c15b9372a18f20d49a84d138c361d3451b48b598c6151468948b38d0a014478983c71166022c044923f116a4d3c842d0850535306660c8c48a18b16a43a0509b8cfe4302654c3ad066a087c22c8d8706b238c456e93b504922a244ed89cb0822104c879837b0e9232a2773c44d1dcd42669058904a0cb4f44254505381d6484a814d23f1f5e1cea78ec5d90abd146e49086871459145e1da95a886db2b2c6838613233223b431782db030e16744a9893d00c225ec5098a9f1e3a40a4069836d0a2e146c51b5029801602a49414f1d9a0e184c317859d146a138426988250a2e034c05480a7146e) (ReplayFast.packedGroup 6 0x3e426cfd67720f205a435d88310dca367c6404eddaaf246f26cfc8030fea0fec1fc844d1b3d3936b3b907902d2393274bc8311901393635d90910fea0feca1481c50c7e196c38a4ae7a0f205a441a8e4d0fea1af483c8169106648acabc8f5115ce46f2726ce972b1d280e2778a029c03230c47686270ec5372e21d803f11f1086e1bd8633138a086a648c4ef01052bae18893d091431e9401f8dca8c1702148af41b5919a0f140f788a11dba59f20a3c0e9077e015c6488147119a2bac27e90551c020e2a0a3c147077e1a1472681b50c16462c08a5217a0e2485a93cc6c32701485e59891ed0ff147be0a98caea3cf55848fb515b874e0d648ad4ca58d521a9c0bd84b91949478e2218388a35f1a14018863f01ce57928adc21f1eb53e3e3788a431a0e291c6808d3114e63b0c760830923c5292652490589f0f0d6410f90729ac335841bb4f5ba24210547ad4eaf8c7618fca0784f710ed36e603f87c1067219f448e88e706720f1c1de8db884a31f041e18ef1123e0d343409085011a3aba03fc8cb067200c442482510f261f1401180312c76316c03f830fa92653e46108aad18e1094619c8251078e0ef41878db99cbe57ccb1d430f8062232c12883bd17c60f1c5d683c32926233460c8c41020236e460842518672232c7c3803104a22f8c466830f0d02239c495863b0c7e13dca0784ed10ee02e48958083068e0144113c22705350c3e0188c4118b6524c63a86f12cd6308456e8adb15c2279c6c18acb1cba527c20d830f0d0a18ec267878718e20e163ca8c64861f0d645d683a50202363c01c8b1d1f4a2fbc638850f0399094601888cb06723e1c1c28c67061e239c342868104a10c3e1c2803106723e1c8ad892a84a30154424830f046646bca7486432952020c036857504a23e3c30692792aae1ad28d7c6390711456e63388d50712021c0718d2101053e1e1c283390cfa397cb1d88e72abe503c05c8f872a66319ca1e84f101053e1e19c963b281e00c446589211cbe19f4a498be3225631d455c86b30dca36767798f8716d52ae68388ea30b920144a2243858062232c63a803110920ce48ad963b0046397caaf940f02de02e48d79495077a0e14ad4922b157213dc278870900aa020c6ce91bca35f0ce48ad867d00622124b1d80231cbe232ca4983fd017e503c87b8be306b245bc8c2c3a11821456e1fe88cb0062524c62d90d711de2b2468088cd2cd6310286bc8cb1dfb00c463a4739a1ae1daa24bc3a5175107d697f8790806300c419c412ba30253ea094c19905da0e14222403180622dbc094955f11aa18fa094c03125062dba018c031025202548404129892e235424b8913156a38ac04a863b0c7e133ca07816902de44ac0fa8739119604a4a438efd20e21acc3728c65235e2d5a094c63f1c5618eca07912b025204ac24b891302de2ad40b481f5119a490a870c6e50a0d1ce627e8d1f2869125e19c801111f61a149cd84970e710c6e18d825ca14f0d64315c3ad0c553cf61d68c95082a152c5674ea1a6224ccc846930707b91276a0b849d27d5237e7508b9f11be2e6a750cea107620ebc5dd4ea197aa0ecc5db4b9d85462e726f1d1e723de2f52488c5692729025648893ab0129304e62788cd0df231025f8cc4f0c2630c23d3cc410727186462740959b6a233404a87a7188258f498880950f4e2fc43e096611222313c3d7861913ae0e4c4e44bf1812a1e9c488940b00e92fb647d95d10c7d2f86528833297af1afc8c2447f8116022443e41a797be2f4ca168bd4812b02546f18d41122223ec750843f2756485c41588032cc2232c0d3940b0c7e1a0433e86430a56133cb3894e0834f4c44465943b119a005c09794da812b378c6a0891111f6065c750843f2756485c421882b2cc24c4446588cd2876069c00b812f13962b7404a8f9b29c102566f1882b1222485c9d593112cc2210c47d8ea1034e232ca1d88cd002e04bc4e58add1a8210fc04a8e7929c102566f1882b1222485c9d593112cc2210c47d8ea1034e232ca1d88cd002e04bc46489ed13c2272c56e8d41087e065c1fe8bf12c9253840978095287e479c9658b9e834f232c31f86810c862374342805523da0084a3f4133817a020a04acb2317da4c44401813317e22f8446489cd134a27b45058cc52c9200f45eb8213139627cc1f083e3119227b4500826108da0e5cb0c8245034e533c19188ad08fe1d0404a86e526423cf44d993c297c32f84099874718262ebc01a8c3297af1da474d8bd697e3456c5f84beda1c22fb25f0d0a717c133962848ce4a9cb49c45d64e1991963862a70c8cb1822316c94c8c4ea9b727244eb87aea9b3310437c8c4ea9ab276c3d754cf81ea2eaaa1fcb9b17aa2f745e98bdb22bb1be47334a2f965650fc3bb45bd8b7a0aac4e38a2f00fa1bfc8ae54c783de248c2594e598f6a3962785cf0b06a152ce0f786890e8952b642b8ebca94f0eeca634d51874e113c19a8a71136e27f49878d510bca17ac200894f19160134137c24b04dd524648d8900a90b175485f5471839212129d3c443274d2cde59b8b72a8cb04041d58e031c52400a8d3d1a725a539e64898e78a8c3040480c52b380424acaa2cd21d0d4d515e279806ca8ab1ee4a1993df08864efaa27c23722be347c47a94c6a883071438a543f8a9a0b9c1a75439922e548448086032049)) (q (ReplayFast.packedGroup 6 0x2d020efcda901c2006441a9079106620c4414880306a2381c33e93670c7e458405f81991f22378c63a931110f22e7c0ef861917b50d4662d8831003231d47db8803189e1b0c77d8ac915a6340472e871f1b52006441488032916241463888871b29077e0ef8bdb1812116460141df83be1be444d8bdc83bf2a84a39418f832e063c7c840ed9006006441880ed03be31d44668da9189e31048dd8adb15964d5c61841df98ee20c400c80e1106a41e441988291006077c63a8e0703da24845f182a3189e30c45fd9357273a2b3ca038a47078a46b45d641df906231d407680191006077c4848adb1596316c77d8c4e83bf006487d40ed98ee20c400c80e1106a41e44198829089a36ac5d880ed093a51e49ce8eeb1e1640ac39994bb098e077c1a888d70951077e3078545100607240c781df0d1e0af43f994a50bba1b9455d867195a639743908c5a893b03b45a58bb11b56113463b80e1003241e44188829124223340f68b9d06a320d44198829273a3bac257902b06a241ac18694bb100103b65a58bb11b56113463b80e1003220d483c8833106220a424e939d1e163b7c076449d889a2fd424e947903da501c07688e506a202349f5449d97ea0ff40cb867109620e7c472849d0a8a3a8463a449d893a1d142e6873e8ce30d4404680890c1251e43a290fd0ce21c5a5a5c8291762015c2268c7701c220d483c883303d20f145a58bd317ea12b40cc8aff28f12fd6490947897a70f149ce88d3280d2d2e63b83c520f207a45d880571b561134418801901c220d44198829201623342a28fb7025e2f4c9ce8b4b09523c3c1a8830d0d1d2f4eb14933f29712ec66d5844d18ee038400c88311052200c3dc8c9117a6402c4668bb129712f4e3dc8dab089a31dc0708019106220a44668c91173b58a4a85953d173a519c5e98bf51c9b1b244a54c91a0f220cc9ce8eeb07ea40ac0b28c909b5736a4414883320f231dc70380191062200c6d54e07924219f457ac1ed15e936ae63a917d18e2316c6cacc211b2a1b0c6274d958bda23b49348ad312064e8263bc831100600640708ef318ea30445f18c03882a304c5b54bf78ba642fa5cfcbdd259a2fd25a5c19b2836050253ccb4b173e0eac5dd464597ee30345d48e671879097e118821081c3097c0708833003241e44188803119a29e43228ae697a31be422c8c0895cf31d46088c3128325364998464581d619f432294c894f3097c41980e12cb620c49158bd1119a306400c8fb7106a41e44018ae707ea0fcc43b81650fea414ca6480830a8a04bc3b988ed14f213345678c5b0a12360c9d74ae784be113441980e12cb620c491588cd1832006483c880320a62b9a5e8c2bf04623baca4c93a895d73edca39425f81c25304419922b1062006483c88291006328c1dc8f7f2baa0e2457580bf12421514466825f159e2aee4768c748edf506461840e1803220d483c8833106220a440180e10ede489c3b994a92baa5304466812f15764ee48998aeb12423edc5d88c0318922f44a328bb4976315147db812f15ce550c93b962895d712cc57584ac95cf522c2a28d94957723345918c7529b22334aa18b6b15ba2b6c1fe8d8315964efca2892750a51038646688310032200c1dc8c7517f6536498d8c1081bf2ec46294071a5de310200cd0790032038406f8abb00e252a40758773233e18fa55dc8cb01bd1cc622684ac81bf31cc74b80e100322b9c83c88331006233c6008c61288e2d8c56d8acb255230dca5480eb0ee652dc06f40e19b5620c463b8ae7003241e440180e1168219b4a2391f081c32b9c414948d106a31dc398801915ce20cc418920501c208ac12988cf0ef6084427d87f50d2a559a070cae718ee0904398801920f2020c07086430c7e13ec55d4dab91961cc263bc731106231dc6d588cb190136ae401883115ce0064ad28ac91a02232c6008b63119e511a63bc8cb17d12bdea8594e28e6320c400c8ae7100631cc4668bfb18ea2bdca26845f16d502f622f93f88033006405e42bb81ee36ea12bd0db06563bfa00cd07928a61c1c00c86b70b02059e0b38082817b03c405e88d0803303c405e883515ce41e441988311052514c383954b26c61fd435b801910ee064c0c7935f124e095c15d873104625232398c211296e0c6c9e08e06857708acaa04257a6be249c89986730e7a1824a4683c11ec502f641480f115ce02f415d857f0fea1cc412b4b9d973a2e6a12bc01904ae0844118822b29191cc615d883526c50aee05e82bb2a96163400c42bb85761cc2562ce4d003102f65739079017a556c120808302ce038435b907f1b5509062c084f52be902f6078883515ce02f4041926d0b0229bc3728707048221cc63b8ac529021e4263bcae70a12300461b8c4718ee2d8a05ec83520f203c44188ae71066200c05e40dfa636305a05ec1670d6e1c2c38386e523e2037c05e811303d644cc0cd8b2307fa2dac64051f199022fa4600845f08162daa078c83501e200749b3833881e341e48f880f1119601d40758e5ea3e320d441988771cbe0ce2726d3a50e6103c683c86b70dca1c1c46580752ab6397c83c8195017e552c5738833106220a440180f11b5219f43048745119624846cf8beb17aa4c6c5e94d9faa860d645918de315ba21e44f394e295cf20d483c816915ce367c19c8e4d2ab6397c9b380e123e2) (ReplayFast.packedGroup 6 0x1ac2d69520826b2de409a862b0d0e1efc48e88e70c0a3e6c39d813b03ca07ac7d78fcd237a131c6d0884b0a092de648e86050d0e1efc473862b204e2d0e09d8744826b18ac34387bf123a239c3028b430c8204d48134b43923a1efc46688cb0c561a1c473860516863f3409a93ce96873f1404685d927c918ae302891d0f7e1a1c02988cb119a40a22aacc29160a30ec5bc8b4317821b2431542438aaa18941218c390aaa090c78586250f72232c8058075119a3ca46258fb518353c2e84085550c4a232c6edc075277d30e619c8c568aab15546d48c388aab36a484086791865090e1218554983742043dc8cb11c8e2b6c46688071b36310a2aac5552102232c63a86250cf3201c7854555a1021ee462e8c7b20161b244658ba084871bac38c88cb19622b6c5658f26807300c47fe8039122a3f1c57e88cb0d7e1bac3098f8315ba2b6c57189db146a25243538b1517122d447798c1106b20e8c67a83350496376c8c98015122100e67e3900d00623ff437580391ec2290a01cc75315fa184c37586bf0486232c47388cd073e241456e8adb13ce28d401c86a90d4e159c2b58c41234e386c692899f015a4df2121c6bf0dd61a3433c82430aaa306a536c913192258ec536809ca82b244cb1d88fb13a616b4812540b83921d12a03c08d29414b6e58f92db14a14cd699a8d16a80b290c6bf91c0a7d72f4c67b80fe9d2b11740e593ee91071bc4706872111063a5456792a880e701cc8e04e299c52330a57ec8cb29f11b9e373914715f94b2e6088b5117122c54779915aa46b102c965521390ce1fea3b3c4db0ecd3a5ea1b81329997332cabc86b70d76174c8de4ccb82de332a5dec8572469293e74b895f22da293a187cbbd061d08fe06a8009047d349e6938d1f01d6110c9094d27a7d64f4469353eb8c864f4627e9574a78735ac8298d1ea05b1b0c81653c1846a0a5279ecf3d17914efe3b78ba19de653e45d092a4a75f54f472b53a5a8e62b744f38ef3072d4e86036873b0b5218ea9cac3fd08160fcc72b5381863e537a6fec81724e92e662028acf15aa279c4a48c7109020cd46fe8b98a6c703d4840535f83ce46f25cdc3a307562e6a066c6c901994d0e5d380cf18552f561518bd4a67f387c56bcad723d54cce5678add1e762552983c6c30c3237b43f0930aa5e3247433e88e6a5df1b241b64f3988ba3ce292dd25b11e14bb6011963aa5a336543e08146a57f248c1a6860526853d063678f40a40b481447488cb142d4a46235816f07e94a0e97f8d4d0f2149b619c8db904a121f645c8f6f10f94816632880d18dd47c627391bf9c5e36628d7c92325fe46fc8d751e792461c3438791afa5fe46f41a288b889970d8c26551ad84524d4a8cfd2ff117545f6122839ca2831a2490151298e064a4287ec68b036943ee49193b9095a12ac0f6906b869601b2825c7a90bf622da785c8cb00ea233463a876f29f25364724401d98ea23346208be3100631c40708c651e1653646ce8921003a214c2d685ab2c7630c4938876f175a4ce4a598c20803b2334a6c8c4100ce0bc4172945b07f20a44226941b003e007448480b915ba59944f38f6b17593c2e0708c7517122c545a883392c76397c2d680bf2a96214c8bc82f105ca3044ab7829108d24bc22a1c63b0a8652826efc71f0e4216646ef4eff92a617d4110876a9deb245c94b459780be167c2cb84d920b256ca0d2c1a503b93b7e72b8c009d7f1eac1a6923b1176248c8824ea18cfe18f274bc6ff08ba2422744c1ef124634aa3aec75d2251399e56b8e1e95831ddc11c823126cd2ac6403941088f30cd40eb8ab1156639744a487251582421c20884788417082c11d4e5791962fea4dfc9bf151d381e07d80c50c664bb40904d2f8e0234ba6d5c0ed2809365634292be994b19f4778966900ae06d2648c9130cfa18ec47d8ef511ed31de3428b41078e00c48d7863b0c7e559c64d8129088a008c1748ef9053601448384c2f850e01d25a5c21916962e3260fcc1f15193096505906c983f343c70d4c038332326a17ec5c505fa257a2a0c5e90a812fd66ae883b120334444804bd388ba3afa5d8c85f08b6241a5cfc1a503b10db6683836d232d2e761af80c906f52d2e46188c7208d2bae4da824e89b342943b287630432136255dd07915452a860d581b12969171e96185c7290521663f587ed10b6216472b49a3847213e489948e58cfe18fc86080dc916714c431748a9915218c244dc3a72095221e0148ca490f31bc4a0a47c98de21f223f9c3a123cd1cceb3488b28d1f1bc4968467190d63092307c3591d11139e1b0914086270c4c617417590ce3e5a071d3650061020e071808282cb0594041416b82d6020a06cc0d90105037606e808281b7036c041417182e2020a05cc0b90105028e0518082803f007c0ba401d803a05d208ac01d022912765d18ba723322ed20efcbc30d922efa0d0c1c90e7904fe35f8c1e81c3006483c81771062200c07080ed03be233409f8c750f7606848058ae686a31be472441a198622f8c5d680cf1ab2313a09fc13f0a8a31d44768ac91a022baa09fc5450ea611d463a88ed18823d4c7db8c5b15a639745678d83148e15140978e1b0c9e194409f8671138a358c81b81a109ce07644d18a12827f15140978c7511da30c47db8acf0ce2291c74a813e83bf233483c81df0d0a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x37e618885718ea2fc4a0c8bc9189e2c545c48b5118ca205c06f80ec86a320849289544848701d4609421b98ca03b640b941911d9037e4c48ac9141200e6354881711da2b246808acf148e2414484830910ba06a46458a290072163c26d856e807322c431a80a7214900763dc801d007a00e412180df119a0ce446580ed1f6e15140978c7519622b7456d8d831596317c72d950681db1a1c8ca40df8672232c00e80390486014c57e803d0f72233406f80ed17b22f749848bdb0d920d42076c2a31cae2eb49388c4080730ce401e80390f720ee491488cb01da1ddc3ba823909f213bc9dc855500d900e646587b901da00e207dcd9326ad037e62b8c7f189231ec8e78add148e360cb05953f1e6215142678509236900f601e87b90672037c01c88cb01c1037e00e87b915fa232c61880df01f500f619c88cd007903ee63a8ddb18a5037e63a86130d922e849bc9277120d00f607d8afd003a00f406f8c57189251845da40df803a00f406f805301f6153c38c8afd0a5e14a410d8679120e2b6c56f8acb1ce61a345e18c3b16123144380880718160cd404c888e8d1b1be43648e5b188519e65e88b1881bf4de406f452981f6007401e88af15ba360c56d8acb0a521a3433c8c510d9230ca346c45901be396c6198baf1f0a310a2a7cafd0f72151445a88cd025e3edc4578add15b6291c6c18acb14ba317c72d8c5c81f7232c07d44798bfe13e42b0421b9eb230a207dc0ed0f721ddc3ba82390462086c27c806d09de39c407d922b02ca0fd207dc03d003a03b43dc8775043601d40298e5701f631d460887fb10aa17642e794dd0abe1a1c794421b80ea42fca6940fb9cae0a7463a8c1118e21014aa88bc8807b00743dc8243007a232c07680750eee1dd427c84ef2cb604ec8098b2d011a42fa01ec8cb003a090c3dc80ed00ea00e63bb8775157e13e4277813a803b23343dc803d0672153c5a68afd003a2b9c3a9852f025e3edc576803911be2a0423c8b81161a2d246258bc5185a2ea461e8bdf19a647ac80c86c70d962b7407d8a4713b6360c10d946d1a4511e646f812f0d1a1b4436a86bf16fa2d1c6058bc318762c246298c5117ba2e9c9a1833508f24b4c8d38add15b62b8c07d8a4713b6360c54b89490436348c6278d91118a133c6a1844d22c91a3646f812f186a301c6198b01167e2efc5ec8c29174630ac70b833503ae4fac3628ae115c611e472e89490e4a2db46c884112bcd00e619c801d1f6e1ee401e8b4d15fa2b9c2979081115e2b7c5718e7312921a345a18039180e2efc5ec845907460cd46c84039a1021afc5e18c5100722f725a1d08118ba2f145ba8c2c8d1b007457387b9007a0ce45a68fb7115e2b8c4a48adb146a2b744f389db210214bc3468b4318ba2f145bac03917bd2d3677c8831157e1dd49fd87fe8d1b42043468339003a3edc573803d0f7222bc56e8adb15c22b8c52389db13ce360c51a8e5d12922d0c7e98e1b099e1c7c5fc8b1e968704bc6038b7518662c0459f8bbf17b230a4615845907460d648fb8457066a1a9c810824b22a22442576d3970a9d27165708e5d15ba360c5238e1b1a4a47d44e290af26fa267a540cfb7025e014c5408c4b185a2ea461e8bdf23d632ec6e94a81920a32ec52ec90515ba2b846c18e5d15021c8438f864f0bbe14242ad84cf0c5e2972573cab50a9d19167108c2c8a9f007401e812ba11a395a00ec7b9122636c400e403d8f7238ac01e94e7006100f63dc943327be110c01e838711ae23ea01ec7b928664f7c0bb82130a9e58e43dc8e2b15ce515429788cd15fa395c53c8b2301be04bc7db812b0c8a2b7456f8ae115c634044c389e71b0639cc72e894915da5924294803d16861afc6c8833517852d0e7db8bef0e422a040eb8e4b1aa22e9a573cef91062404c3ba90bf09f213bc0468b2d02752b5eae5807493a708bc036462b8c7e18ec0738c9b1e051556a1b94f68703037431f41dfa18e4d9a09dc7fb0ffe17542c1401d803a274c34388cb003a04ec2fc85ff11ce04d40ef80751b5258ec72f84ed017e304463a838117c6420479e8b85169a2c448bc4381a4e60e041c1808300da122c837955f28960c6c782448b9f3a21ea0efc135210204d434388cd1196007409d85f911ce077c42a8afd18ea304491e87f9189e3bcc6208bc9217e46ec2ae918324422f8a0efc8cb189e232c63a8687119a232c00e813b0bf217fc473839f03be2f8c1df92210916310437c91eb15ba360c1df8bad1f0a30c2245c1350d0e36a49398c41175a01b437c91eb0c32040456e93a51b060d8432b8e570a12157426790bf29d6521a0efc8cd1196077c6d48c41182247ac8c18f3d178d077e24591eb182210548c181de891730241ac855483bf2f040ef86f909150f2656b8890803b04d41e486871ae604ec2ff88cb15ce2d0c315801d275d2d0e4668011275e49949cd943b109a29b45f182e5025e2bec24694628023004403a4ae7826a03b41218be327120a8c72b43c9900604ec2ff868711ce0e7c09a88cb07922334ac5801f1b5201d4573401f900621244298c4100ce0bbc17282f1071a2bec5a183f316e24ea41fc94991586022405c931d003d2d0e72b8c7518222e6493a462b8486212209dc6870e761a1c473862b0d0e04ea315cb4300a504ee7d786871196233491f41358f7e24743028b79026a) (ReplayFast.packedGroup 6 0x9601a827513e23514565840b06b64b0c4788f2b215a200c2cf881708c2189432d86970d9e009474d837d005202fc656893d12b625ec4e3823f02360ec45ae8c6b1f622f3c9428b3f184e311c30c806522264a9a012c65b13e22b2c205887f1e5642b447892c30b3e09d4367802b12b6271c5a3869d135a0d6c51b800500492c0638c8fa28cb70f4c1b488e9159600d443f92c31006205c20588f108c218942cf90ad1e5609d44f88d4506b62c8462a949b18d652340b69285297e1ddc3ba8b01042613f4864837d0a52062449e895b1f4625ec4e38719047e045c32d869488c32b2c13a8035164221fc61b90b31382263c9468b43081623c496189f11a8a0d6c0028b4d08c20df25a6c02b15964b0c40b840b11e2167c8568f2b04ea27c41ad893d12b60ce44ca89ad138e28dc1128b47016607eca8d449d95964a3420588f1258627c41ad8629019228dc0ac81a90939118631480c9146e12742308463208a41ea24ed48328ea12748224b439596102c01a88f10d2e4c02338cacb081623c436792c30b3e09d44f8835b0ce22d0a5a4c06f29052d1e205835b07c64c4c180806e96870ce451b4b3fa0fe4c021c0c2751596102c96188f10d9e45242cf827513e2102c1ad83810ce228da1c0c74f102a0e022a1c7290a852c465ae8b21191929a63db923a92fb00d45908b5d04ea27c4a419475054e053c8f7438193e240d43ee83808ce31a7481e81fb26250eb62f684e887032ccc1f3433985b24f8c01240359a8a102c1ad8339075a19f47e183ad006a248419c86710cfa27c4565840b073e239c1c0845f29060a74961949f10061ffc3fd963b25da52121c0c67d12420e7c4738da90f76015c0da8496806b19c419c83ad0cfa00d46a28acb06d2305496188171006303c860897d05461eec3bb8de304560e024bec36919da084c3bb87bb17a919c6465803518220eb419c840b06b6351433e8ef1194a125c1bc80bf1cbd125e1b48b9b21cd0eb619c80351a8a102c1d68671181a25f462c8a691d360e8c5e287c11b2a125a534c213043e2cfc5e2497d875a00d43388c0d161a2d2419c89f11a8a102c3d98da91b2a233460e8ba9187a3b2422f8101074a520c7b58ced1bb22c5c0fd89eb0426262c5058b3f23822c6c5e289370092264c5f981228ce30eb456592c3100619c43d9902f075a19c4565840b2586200c19c8d4506b63a6c1be80bf1b520da4321863f09fa1a146f187b3123e4dac1a680028ce32b2c20588f12586167c7a183ad10fe09d44f8835b240a1f4c3388b1123fa1c1622f91148ce32b2c96192050fa6102c478859f1e8633fc1d68339006a09d45c786711612302c4ad893d138e25ec3828213043e2cfc5e147058c4a27c46a2840b06b63a6c1be83a5047d19c656592c3240a102c40183ad067235141ad83d302da1c141be80bf0c863aa431f80230d0214048388671295601a4035868d0d7616342ed929305821f32382cacb2586102c4788b8f0fa6167c7a18cff04ea27c41ad802b04321d6c4ad893d138e2654a82814d0d6e1b9422f8fdf290602cc382490b874a369c5b143ad95960eb4a9b90808e0b01bc24ec07702b10eb64658c5b11962b2c20592c310060ce46a2835b07a633fc63280030f7623346278b010c8613f427a83ad0a521ddc5af8b5b2cdd0eb619c8acb081633fc627835b1a8a4b0c4018b010c8627c4764814d281d0ce619c88cb189e30c4565840b233100d64f88acb1926114c4019483053a0eb43828753240a00d44658c3108a627c45658c930e0a1d4c902890b06b63d744019483053a0eb44658d450dca114c23a840b06b60da43fd8b7327e22b8c385894912fa127431f497d87a61a14a37490b86b62b2c649880313e2114ca41829d075a1c143a992051a8a102c3fd87ff10d242fc321849d817e3fea01ac4751a8a2b2c205835b0c4a463401a9199093a484c03a449d9a8a2b2c20588e9189a312c07a849c8e0b0eb443f8acb1b9a27c4229947502fe324c2cf880306b6445413a8d4511d20e844be8ced12b6084c54e88250fa6481476287050c4a01d43b747059596324c1d6887f06b627c422991151b9a167c13a947502fe35141d0897d12b62a744128ced29061f744d681fb044a09840308a690cf32b2c6e689f108a651d40bf8c930b3e0d6c0018a370e321a7436f43ad959637344f8845328ea05fc649859f29060d6c88a82751a8a102c1d68029014e256c4ab8953135a271c4bc898f2102325433c8e9b075e03549a4862902b201dc8228a368cf307ec1128dcd02fe114c1b483d304c22ffc3828e7b00de27f403b885f1a02056434c890a875b0de41be83ad005607ec840895b192a19e259fcef10f820f0c1a686850d0259e213ac27517252c663d5923a960302fc7f5837c804b1d6c012464189f619ec32044bb8976424a2c7c4bd0d4e2c7c2c78fe51fcd2bb6922862e95cf589c3bc4a818be646f252ec17107f1237ea6280810d7522d67b38d1e8dd31794374871e8a3f19dc2ac851f18e522c623495350af255f2457c4b90add14a629484b68ddb4d6c6af468d8b1a1c54359413f8dda04fa343c74b06ce272233cc9ad044915562bc8837284d153e176819900d914a6115823500da059c35b40df9196037a121c4592375086e4828679120d037e00e80751862090c84080df120a2b6c565821b18e9)) (q (ReplayFast.packedGroup 6 0x2f249658c748f5f23443458057036a0794372870b038a070c0df81431ad22c8c4878add13b636ac3d7474383ca247434581490e86239a5fcc1e5123a1a2c1df8d7302921d0e44f81c30e852fd6212829097e71a2468d4bf18c3245725f7d2d926d92f6e30c86f928c92f660df940c97ab0d846004bd183c604340a24bc5811a51ec8324bc381b60e225e0c43b26ee57925dfc1e106123b0c8f24baf87c20fa40be90f0807309d40f086c90c26205c4c488ed159234045048e1700711ff60e287168e1f200c2b187fc8e1b1c3438791bc975747041c891ba96bb07bc8a041e183c22d725d3c34d0f562fd25d0ce59173754348994b5194e61c7a0f0c8cb16a101d613a86c31df623c435386a905b6164c0be91fc802301d433e89130021044648e80751cbe19f43028f9b022206540f08d4e97330d8c90f4b9382ce04ca5c4c2bf056e05ac0b0857700d92e1604493a897032e04415891911f2219c41587f9123233546884b81812a31ca5bec7c324752de6857810528092bde72b8c9715ba2b6c4f3803515ed2dd6518856e96df128c3c6c2990536094c9bf43538f1a0d4a04fc09f1d0a1fea5b6c77b098e338201bc6db1f91009e13a8027006e32ba5a4c923095e22fc0f38b48969b20ec6888dea969317f48de4b478c8613f4812838c967f0d3459f4b4380a20f040f78db72486070c0494b3f87824d3a580c16500d92b9633f93cf1543039c9eb4a9d8f6e35724d6c4ed0c7526ae77c88310eea404c2d2957492fb244c47d482585f60cda3e3d53929ad1de68d187208e0b0edca6346ed80325714b2e46798cfe18ea338c3b51ae9198600c86ec8cb70d1c03646418cf634f2314cd3d00d912760b48cca88c326c462243e78eee08ac11a936686ab2a14564876511de084c1fe8354844f1f141e38b4100a20374113806c87632a0c5b742cba256332a0acd55b109502ae33d9202804b2b2c01a82cb2586102c478859f01560b64015802504ea27c41ad8b5d182e114ca41947503f605fc4ad893d12a62a7453383b1146e1a74821815904c219e21d8c2d90eb61f7441243818cfe19cc3e342cb806a00945ae82cb015600ac13a89f11596102c96188f105b2167c1d8845f290607ec1f38261043e47f43ee80ab00562b2c961840b11e2167c16c827512a60d6c1b48381146e42348218b0087cf2b2c961840b11e2167c05582d9005609d44ab803516ba0d6c19c867102b228da1d8c035004a31f44f88d45081623a41ad836907a605dc36c817f1e6a31841f1839f124607bc2268ae482b302ac56592c305b2102c478859f04ea00ac4ad89c712ae26ac49e899513e20d6c1128de52a0a02cc0ac807703522d22165c025006a31f4565803505964b0c20588f10b3e02ac015827506b62ecc7d88c610d2e3d0c1d88339146e02ac0158acb2586102c478859f05b209d449e8995006a27c41b483d31d9202cc0ac90f11542242a1d8c36904c24232165c475006a2ecc1658035081602ac10f8c6b1a8a0d6c6418c3707620de405f8641184e012458b8f37042a00ac4f88ec9186e2d7438c907f188e139c08089eb1316282c0918b1b033e24bc9b742cb806a2ecc1d2803517663514205835b06f2033c58b8f3716ba11841f38719015600ac13a89f115963b2422f948303f60b2c24e88f30c52255c7d189ab126e1a741128749146d18a6565840b06b609d401a80ab07ce11846a28bb31e6e2c5c1bc80cf186e27c4764845f290607ec165849d11e602fc5e7834d04260da41e9858b0d9a18a44c98159033a2a8407e91bd13ce2b74487885518e63b6c12a8baa8c532d7401589ab126e089425a875326d912765e7834d16ba248c109880324764afc02a829525ea067424e88210eee31aa24ec02b127a255c19c8995126e28dc30f815888c300d4230945f179d118601a80ab043e52f463543e7924617f41f3803516ba16c404580ab0056009413a8acb08164b0c47888030b3e0b642308c550d9e3fe44be8c7923fa4fc410f88bd069a2f3a230c803297a31cc7b6920487cf00d46a28bb307ce48d461b43e7806a2ecc2fe808b124602ac1098d45074a11841f38c6b15e62f3c1a688bf25fe31ca230cbb312461b94384870d1ee23154623834d0c3251945e743e78bfa248c1f38f6f0ef20d2c27e889500d90f9e44a884a8483219c8f4423f828205143448056823707bc2fe8f6f117e3dc48e640ab84ea0094565840b11e24b0c2cf8d4506b60df4014823f0ea6062408d91fd015627c451b845f0fba520a08dc35b13e22b2c38240ab847e35141ad840b06fa2b2c47881892586167c401811b017e3a6c01a827513e20f4c31480ab08c22054167911507ce06a40a6869d02b2264c4c7897914c6035436f811707621c6463c8c3718aa2f3c120945f219212dc6af86b704561a54330813288c302ac31481890b3e00a449e897b093908fe6a2835b08160df456588f1031200a474d823f0c5202ac230849d874a0352230cacb081623c4961859f04ea27c41ad897512f6263c49e82cf222a0f9c231869d02b108fe6a2835b08160df456588f103124b0c2cf8029006a09d451b823f01862d74635911b2b4508fe1ad8acb258648143e98d4508160df401a8c6b1596102c47881892586167c014827513e20d6c5c78b8d127a256c4ca897b138e08fca8286c90939046e012803518f9) (ReplayFast.packedGroup 6 0x18ec31f940f09da557c05c922b056608b45fc407f919a232c00b801900461efc3408eaf00fe1cccb34908d1dbe02f41c2863a817b1efc46688cb002e1a0404685fb1ce209743e78e83017a155c276817105664c7ca2540bd8bf614542ec817111760bbca25407f8032008c3df88cd1196005c3408eaf00ce01ac03f834b123e3bc4029908d1cae4e7494881f3067a46f42fd8f1d117d01fe46688cb002e00646d490d7240a1a0403f8ac91a025134a39407f91de0ff40b982cb0c7d00c61dc91708047232c77e88cb119a00c400b80191b52316c62086f119622b6c5658add13b62a24424949300fe1a04757806b287602f45f194791b3a23bc1ac939d0c7618fc66584cf004613b405f912b01720f1415988e7272a1264179821306f61da41d18bc6817b232c466801718821a04757806b15ae2eb47028c1107724ee41c48387045a18ec276808280332334465801705be006401881a70256200c41f82f105ca0bbc1758c75017a0e1c1c688db0772571c27a8bfe817b2bf44658be3017a0fe472b8c97006a2b6a05ec8cb17c6053411a80bd1cad08d646688cb17c60fcc22693cd1592324c608823522563b8c31f88d511ba12ca11ac275119623349e68ac911de1074a318add13ce324c57e92a514e20d6416381170d0a420431f90c10172512c122839d1b1e3084620944d18b617b408390cc8257069c16f84b7045e0b9c11c823500322334465801702565204a0784f5017205c431f8e5711aa2caca9e41a780320b7c46688cb002e0b840d384b702565204a0784fd09ea01b443b816702d2058c31f822b1cae235446e953d0a9a28bc2398f0c834f0b7c00c82e1119a232c00b80311006069ca0784fd22c201b446a88dd0d0a05a418783859d461a32187ce5708be053446688cb28f63c3460c93f917c5069e40182df00320b8446688cb002e00c4321863b017e235446c88dd0d0a1dec82e912b0dca2d6c35d9091237a169c2c281c50372153c01083ed095a395c59187d1091e378c0b98ae3259a25240d342e1919a232c00b82e1061e1aeca0785a72afd0c3e46688cb002e458446c88dd24520c1ca5486432cea02e43468f930d650c1e27e8773244d0b8646688cb002e12dc118812b2902503c27a8167154504ae94e877480330b7c46688cb002e006425b82e102da46c4346857900da04ac07582311726059caf586b682572334465801705be006417091b10d1a15e40b684b70a5201b411d812b276e05a4a20862285c30b7c00c84b7046a08e4170822f05da329c52e812a85bf2334183830f05be21a43468307061e0b7c9f887f7070a05bc66483fa870b0c3c16f9071060e21a41c2806b0c0e20bc46688cb002e395c31d88d511b22374460834905ce0ba41c3908c870b0c1c18782df27e221541d888cd1196005c2c6857920e21fdc607806d2952039ca148af717c50b7e1878307119a232c00b838505be1a3435987f92bea1ac47ca42df861e0c1c16f9423119a232c00b83851cae117c1d8910520e2303c31d94a901ce235446c908d20ba22dc12886e510061f44a3b8b6a85bf20bc56187fb220a0b7c45e88d311750e1646688cb002e0c84a1181690d76332c0cc8c0e861f232c6f38c5b0762232c63a827503c21bc4465943b060e233400b9205061e1e4c2958261070a51cc56e8adb15122b2c60a8c13185e0f1cafe88ed11de395c36c86d707fa528c31d84cf15721da4346821300560b5c0468953275257b41498349058607dc2a38df129e530563428c13975a2fee7028c10861f481437888cb28760c1c466801718ca0c3c1c2947315ba2b6c680878715960d5426788ef07fa190c31d8685059605ca1c2c7c11de249b41e1834d1b2a421402a8da2861f232c632830f1cae481437888cb119a005c1c28c1128e6116456e8adb16d62a243c38acb07fa31bc2678ccb0c8618ec46e8685254644aa1c2c27503c2481437888cb28760e144848905089a2fec56788ef07fa0fcc8b18f7f17c631bc58a933297f72a243b282131efe2f2410f8be2870b4814465943b119a005c56e8adb15121e1c5658765099e23bc10986430c760ff47bf868505950c3e4658c65240a1bc46cc908d26362b7456d8c1115122b2c1dc92a318dd0c1e1d888cd1196310462d830700fe0c3a183c27503c20ec44658c5b119a310461086f1002e304c3428bad1c0a04046088b5f17f6366422f868f15ba2b6c56f8ae118e2143c4f38acb1ce639742f68b1518ea319499d95a7039a0e141838aee96bf23344658017182a01ac2bc86bb276e393c3468b5f0bae16b466f8643191e02e260ac8cd119655f4234846b237a584c2bf954c98270ec446688cb002e18ec90b90712a990ec646688cb002e025401883b111aa18ec8388e4f0d7620e48b0449d886a1272435cc9d00d909461288ef107860d3443586812109303e321863f0d0241c2358c02123d914a62948235045657ac358806d268204ca43ec8cb05da0b9c5b883f308d221f23e3c13b0ff64fc43e38b9727c111fe465847f27e130263d98c0790962a8a5ffc0832abe2fe69d4949907e52eee07a966902692ede48f87bf07723964a869277277201b448494f7032a1cc23d7ce570f5e2edc5dd80352ca51ebe5f18c11230639b23a1c5db0e2d11fe3458057123a233404a885508fe07945fc874311b61ebc39f48d197c6))) (q (q (ReplayFast.packedGroup 6 0x239c46583930f96190446588cd00223244490867d14de2ca4a9d87432a1218ea537c63b17ee54221c9c73b04c2004433e88cd119636a402b81b51882313ca6c8bad072604048e094652032360c72b885515ba56040ef473b91962f2433e892111ce1e4c0088c91119a232c51687bb18ea53646388c6514de2154a9d89050e862b7c739873b0bbe2bba537d2172c7507860f08b9884eb09d4588433984ea0ce252ec27523f9293e13a8fd8938b07844e2459783c209d42cb4a2f84ea50aa4b4c1e104ea4bba4b1c2751dfd257e0f0827522f5256e0f082751bbd25660f08275149d1b9e0f082750dcd255e0f082752665216613a81e110b1244613a81e11221136613a81e109b10bf613a81e105f9221e0f08275110d255613a81e122b51fce0f082750fe5254e13a81e11eb524fe0f08275214d24f60f08f8e86db078413a836c8b7b078413a85bc927709d472945f584ea17d249cc2751fdd24de0f0907c9267078413a92f6819b078413a80cc925f078413a90989257078413a90b891c7078413a91788937078413a849a8f5b09d43d648e184ea07846b8456584ea07842b248dd84ea0784654440784ea0784203454784ea151a46cc1e104ea3f6a200c1e10801226e13a81e11135235613a81e1169d234e0f09040916309d4859487b84ea4522237c27508dd21ae0f08df090d3078413a96028fef07845b447d183c22be23e7c27519551bbe0f086ee8f8f09d40f0932a8f8b078413a90168f0f078413a8ea68e6709d4aec46ed84ea456204bc1e1012d1ac613a81e112d1188e0f082751665176613a81e1224116e60f0911a8a9b078413a916c8a5709d49c2452983c209d498b442384ea108a28ac1e104ea3fb224ec1e12079123e0f0827523b1111e0f088e2876309d459c41cd83c209d40e6438584ea16e219ec1e121390c6e13a9048861f078485242f383c23612170c2751f450b7e0f08275219d0b2e0f09130854707845c8425d83c24422128c1e104ea3f4211ac1e11275003e0f0800e844f078449c41a783c224ca0b6c1e1126d04d60f0892e8257078413a8c8a8223078413a896281e309d40f0895e81c7078413a893e817b078413a895880fb078413a807c80ff09d449e406184ea256a01ac27500c100c613a8956804709d4656401f84ea254a00cc27503c2255200bc1e104ea3722008c8cd1196005c00c8e5f2c7619f400f940f2abe05bc008880322c20bc417782e507e6008c77090c121ee02e4a0e8210804758ec2678db90636512c0b894c509da29bc372852b08d22d52008c8cd1196005c00c963b003e503c267867d1cbe004497690f7006236e4011813520e214ac35986e528e631d456e92050f0d00c60c890c127ae2e5c05c4023803e23344658017003258ec2678db9290d007e46688cb002e006472f80bf2c76008c018801f00fe2f8c1ac80bd1c9e00d48388e570a3630441d0949d07fe402205ec0310032008c46588cd2a96005c33e963b002216b442982f1017a21ec3f8831f2ade559a05ec0190046232c0088031119a005cb1d85ad10a60bac1788803003e01fc5f18e5f017e19f490b8b310a36089c89586b719961b946cf407f919a232c00b867d2c7649cc1de807f0b5a5774913407f877a233446580170cfa49cc011954b1cbe0044976816d1c9e465404185790452319c916848b088d007e01880190046232c466954b002e19f4b1d8e5f002201fc9399495003e05b472780830af201b4116848b20dd007e46688cb0b5a01b417882ef070e0e7c1dc801e80ff00c400c802311962334aa580172c76397c0088be30546395cadf91bd057a50a401a85ad00da0bc4376956f263a0c7c594403591962334aa580172b7e46f415e80231cbe00440b68e4f2912489445887fb0af235a42a7848b017100c600c802311962334aa580172c76397c0788ee109fa0f9c25b8ac1157e153c3fd887b244a4eba011c8cd1196005c33e963b004603c477090c109fa3fdc1f38ac1157e1f1a011c8cd1196005c33e802301ea1f049788111077a2b62011c8cd1196005c33e963b00462d045dd847f20c5008e46688cb002e58ecaa58fc50cfa014c7e68ad920e249cc2c693f11f2d006646588cd003200c40118ad718b6304405e8c40804700c446688cb002e00643408d3d004600d4071807f164631dcb0b40e3806a00c446688cb0032038c62d892b1822310478980bc81c7232c4668017003200c401a8be30f8a1ccc60c8c1103c209d446680e3161a30f42b28ba881c709d40f08681119a232c05e8b051f5645e205ece05175900d601888cd1196005c00c86811a7a008c6d4863f017e00d403f8b232916232ca6a8adc80ff1274435403584ea07845f18c751822363c8bc4031919a232c00b80190d0234f40118da901c600c401a908d1cae4e7431f8b5f199644ac3df8d94806b038c46588cd002e00646d4802304a2310462d86f10d0200c480887c50c7618fc5af951f1cae550c2bf845f15ba2b6c47089e7006a0144a714031919a232c00b80190d0234f404388cb119a005c00c8da91882316c56b8bad004601fc72b88cb00622b744f384e707562f2203fc8cd1196005c34083b922e2038c6d48b5e80631bc446688cb2916550c6ff844d1efe21548b18d6480472334465801700321a04011807f0062006403f88cd1196005c3408eaf00d6) (ReplayFast.packedGroup 6 0x2b74038812f139623344658c41012a00740089081119a04bc7db88cb28e62b8472e8adb146a2b746c18b1518b6313c6188c1121461afc5eb81052272163a038c0df119a004400e8fb7119651cc56e89e701ea38ac143807081eb037c46688cb1882232c77988cd002200747db88cb28e62b743d38ae312922b6c62d90111b1e272c6c189e713b6007446680111f6e232c07a8c4f18224b046ee8203020a04d42608f3081eb46147b58625146a0e541cb8203020e04146088975232603b400f80d506f20ffc62786c122761a9c0ab84c3044e2652076c4131269037e466801111961e9c0768915012a037c7e08afc81db245422f8d671cad037e4668011003a3edc99089151b6624544658fc128750076465801d01be36fc8ed943b012a2bf449088cd002204ec0978ab51a66395c988845f29b24c8206fc0df00220074490813b119a232c6208c4f186231d43b78e1917c6252c5d6868b201603b45e48a2d01ea1eec610908126723192076c3a304c2313c6188c410ede252c5d681ef078a1a2ca6c8b15025e2de40768a43149a35fc50489e123823cc435380f72cca052405f805706f614bc10a8fd681db098480583c50ede31d461894d9189e2c54490812f232e18bc05f84cf15fe14b402b92f922fe420401c8c6481bf00744668011027604bc46580df022a03b402b81850726379c8e48a511a0e313c63a8bc9175a465ca3280bf2cfe395a1c9c011119a232ca6c4307989e31d43b78172830b43f400e417394be2b3c56e86a90d4e2d8c3d640ed822a04ec00e80df119a004409788cb29823104a6c8c2118ea1dbc63284e11c36290c5238d7f159e47240769362822b04ec78340df8772146c8e880de807b04d400f401d822a2334008813b119630447798185175a2eec840801d12263c4c01e8bc918ca05cc94f8be3242a31ba00ec8cb119a31040088c4f186242048dd8adb159631d4076908318ca2f8ca60801c830b233400888cb189e4f746204115919a004446581151882313c77993dd1759051622c92a6822b045407a9081078e2334008813b025e232c6208c4f184230c46088ef300ca4a9c8dd80f7020e2b745718a471292051463287bb298239e45f1908318e905166188c4f162a1a2c2708e1b0c661dbc36386cb017e25f43e2814507fa51c208ac68b022e04ec00888cd119604541df818510fe025463a8b151882313c6188ef3237625a456d421b81e2007a0c2d08100ae310462794d918223bcc5e483a7066a4a9ca3980f715c605244a481c9090d045609d8011119a232c08a908117c606146208c4f186230447798bc92106001463a93891cad06166328173825e2c54a6c8c31182223745e441159196025408a88d118c9045604a80570276004446688cb0f6604546708ce31fee1ddc4018185164605cc63a418583d60254345813b002223340c2814323424d7473887fc830b00844668ee501123d14a0f417382e653645b541158d1624743d988e7073e004404a813b119a232c55f8185100620f408a854f017e3c3c1fc931118ea05cc8b78b3c830b1ecc48e813b0eea061417395210476180c01084fe822b1a2c48e8057119a212c41f81eb0476050c08a81c30e7d061648e87b31aba2afc04a813b11961dd445c84ff10aa11fc010823b10fa1ebc63a413b802223344658185292a31046278bad020204ec77992a68277232c09d818504362f24a4a8bad0756233462081010022313c33e9195060e1efca7b8c21017e01241aad10123810c1e33e92730276247400888cd277210dc4ec93a1028e079c25087810e2d086e3e083bd25e1077e30c93c8830b23344658c41119604ec33e863f017e06140ef8ca51821077e465813b0cfa18fc05f8185182219f431f912b119604ec05f81b51de22f8c4658497175a04040ef8a592381077e1ac89e113da0de41cb900307fa11341fa8e56836b00447fe41859b1e025463a88e317c504ee33e88cb036a04ec6088459030a2f8c1ac83a11b1e18fc05f849b18e906160da88cb119a0044a6c947315ba360c4f38c1118820a1c68e8bac828f4a84036413b827619f431f8913282a23dc47d8c0314d904ee33e813b0c7e244c47d818511ed04ee0da8011119a232c09d87bb29820f9c40180e115fa510c10d413b919a232c62088cb036a00441aa81df036a00446d4867d24e6051c31f93d714f201ac9e5823909ea0c1c91683870106395c59182e304be0d8409d824515fa33d21aac8cb036a004433e88cd11ae236c1aa92731ae62aec57e873a86ab232c00881df97c631d47798c111792313c8c191ba836b004446688cb036a0ee41e183c506aa31046278bad0e7654f4080885529f2395c95381df089a3eb21aac1b50786232c5e481b519220ee44658be3073e233462083c5175a04041ac8011162a31c463a8c65189e205c3cb821f0c323e1c73a874b0e92107420d835514a247021aac21f150e2b2c6a2916b06f600c4061816c836b232c4668011192206d4a6c83930cfa2484473879319622b7456d8a8906aa146c63a8bc918ca31bca8e91d517c50d560da83931922524c33e892111ce1e4c00888cb119a53646588add1512148c6808adb2876189438c87cb18ea3194637835511c22f8a0dac39315fa19f449088e7002223344658da90f76015c0da873b9882313ca308bac87271cec130867d1242)) (q (ReplayFast.packedGroup 6 0x12dc8ed9365289219b433e93651801083e25b91db26ca51241078685a11a3b7a107c3c11f824d9447f863b0c7e128c68884f109fa169406e87ff2026083ca5882928cfb19f413c95e5160e344233ed1db211909e607383c104f106ee229924a836714742fd855e829306cc0dd8148801f003c5094297852e0b9c14c41b99f5e57ac38a81b90291095e42f82568c8b205c19a91aa86172174095420184020814185460783ca4cdc0a145bba59e190a2c9c3ab09ce38bc828458d9a2252422aac83b123229ac4804545854e0a8448845358dca1ad47db452d8db21c82291c3e70add146e6a088fe807f10ec01f88fe89830eec9fe44bd810618fa25bcb4119351286a7789fa892f34ec041447f908213dcabb447181d2525a21bcc610dca1bac3598c5487cf28a409543c781d24b121e2d52126d6296c30342eb85d64f021e1c06718090efe0758f5f00d90ef6073819a8773073c3e243a3923634ca1d0c7730c850a1e57e8286872708a4338436da45655e218bc18b05c10c1e90288ec850f44dc63c423b99023794635421580420224161858d0c86447c2ba939b03324e74225402f87a610c42198215005e08eca5f939711ea4e6c2aa877511be13cc0b8402f980210c45f48215045600bc5e741fd82e21aea017cc0111d207f425b8eb31a3e20ec0174215a72e23d425b41fd86b20da413080df1802084c10a828707fa4e6c21581fd06ee305c71e8c7d13ae4ed4a5e8d010646370470e8906850f0da46008261042a23fa113c99f1211085655f9397108a211c47a8215047500be0178f66842b08bc53d83f883fb0d641b4826101be0ff42158c171c7a44620dac8151026007a097c6af0d561274362803081eb26cc08840dfac422f3a04acd1906fd01c68de8d4d062e097a00ec23116c10046465807118ea00744658c5b012a232c6088de71b162b6c56580f5025e00443618dcd2021004609780df0d0a00445848bdd1f56238a097c28701bd03d66f38d8b15b62b2c56e8a4701be00740388011119a3edc2a29319266223c46e683fd082e106407a8bdd18560efcade838881eb0074038809500222b6c565854511e20ff472b88cd025e28d456e8a4701be045c7db86a90d4e05342c983f52af211c40ce80f502ae264c4ca897900fe034c0168d4881eb2b746c18de7119604148518c3081bf007404a88cd00e230646f388cb01be03d45fd8b0d17be15946064145833a055a07ac3691bce007404a8011020203d40a28e052372360c56e87c8828b04040a28c0c81eb312c7028c0a812b23344658c4100e2232c04a8c7481c30ad40364095812a06d430c8011119a00747db88cb18b61b0c87f8e5701c245cc70140e1803a232c62d81b50d862c540708625012a186423a801100e223347db8bad0d0a03d46108da92cd2319484088171c92262472388550ac61fe49508b2881eb1b0c07a8a511b062b2c53a8add11e240b449b40f586b21b0c07a86191a6a004c8dc86f303fa2b6c5708acb1cba3d0c81690310ce907f608283591aaa0c240c283910222276c4bc816d03fa356c1bd841d01a9038604a81b50c320d6423a801100e2233400e8fb7119615140708b1518b630c461080f512962de449e95c11982386c945899f097a35547608309030a276c6c180132372044481c839102da106c0fe8376830b29d45df411586120442070c01d002201c42a28095036a18641b488cd1f6e232c07096690c8a43fca728e5681eb18649258a371396119c5288a7315b60ccc5df40e18a5e007400880710a8a02540da861906b223347db88cb210203843a988171862316c5a28b1513124c3452980c91fc9038600e80710022151404a81b50c320d6423a88cd1f6e232c62d8c3118ca267c4a587b9196224f407092e4812b00447fe8071003a232c30c901118ea025407a8c5b066604543428bac81eb007400888cd1f6e232c5288d83146a2b74aa18c5b084a4e7a04ac071119631d400e861908ea00444668fb70a8a02547018a511b06341c6ab8172812b232c466801d00e2404404a80110a8a31d430c84751f6e420458a8c5b060e30c449e8d830c622e9405f80f529ee109443c4115919649045d640f5946a2b2c2a28e5b11da23c435486a7103e20740be84bf0b7600d45ba40df91962eb204ac3b90022233400e8fb710fe037cb3491710d0203d404a890520322b6c6c7810112d214d207ac01d002201c406f83b922e21a042a296690c32318c5da810106664a9c5288d832a1628d456e842522cd025600e801100e2037c1dc91710d0215144668fb7012a0ff421288f12cce395a04ac0f510aa037c1dc91710d02247c46594f7070e02fc08a80951ab2200c5be813ba2c61fea04ac0df077245c434096690c3200746168ba3012a2f8208ad2051ab230c207ac01d002201c406f83b922e21a042a296690f7e247c30c88cd1f6e232c72c950d277201b4aea84ad089a4a9c63a8bb70a69037e00e88cb18b6247c1dc8619002201c4466801d1f6e232c63a86c301be03d45398adb0e423554aa181c91dcd03d642a88cb00e231d436183b90022233400e8fb7159628d404a86a718de1f847498e2518ca30c46518c0881bf2c5443f873b120a045c9688adb06da30c204ac6c30022233400e8fb7159628d4879407180e20d8472b8e2b1c3101c64668011003a3edc46580df28e6) (ReplayFast.packedGroup 6 0x30025b4c5ff0ab52d7e1af8b0c8d1b1a343fd4aa581c62a925aac0111642300463c8155029e2c325a7c43127852d1e1b090231bf52d160088e03188d1ae613186b8967b114c80a4b398c4604ba599cd8304b90ee60ea83b8966303948f1412f825e1b0435545458fd215143f3420786c23b241f0820702da188c14f811092af2b744ab8dfe96570834830476f8ede0aaa3fbc3590fed2c967ba8e1e92ef130c0b645db92ee04222e7c5db0b9e1cf2591c6192c62194258ec98f003d25c6915897091cf239c8dd4b159e8e01b2588c1cf08ba120a45ac0d506f900be375821500221b9401788b511fd2c362b5856700792c2688e87ea90b7216c86c4b058c862d1c27e87732ae92336011925c815302a44664b019a0e2a1c31786371186185c069897b00fe0b5c16d876888fb425c3bc804d08fa09da46dc8db0ad92bfe10c816c95fb0d7c0b64afb949e1c9257cd1e1175d2bde3fc910511752b66212838d07120ed411e4ad78a9a325a561c831046255d427e91169583199c9eb4abd80d219fc073863d0c56140253cc38d071208dcaa749ad935a29e225ec9ad09791cbe45c872f11752aee30287b5117d1fce20a87f306b24d1a55ac9231e9a163254ec34d15391fc6667806c8d1b1fe42b9c2bd056e2e248de85730afa2c0232dc91b1a224bf425581ed0cb5042e234810a8d03207410d4661817e08fa2e4cb0b03b9051e035814726aa18ea2ddcd210979161e0f7867f13b22e2a24bc7a525cd124686d80f111610fde3b2831986e223ba161c34d298d0a268c3811084f74ac41b1839484b74ac41274187830e1bb210ac01118a9082e1e080d9028107f6129822b1516124414a41958f46357c1058cbf032a41e40fe934125d507f63d18d5f032a20a427d8d3b0fe2096a0cac20b197e13ec68487a31a061a0c34090cb199a36f46af8803042a4bac895819504f64d04b3a810f0a6a07f41fa83fd190209f64778ac91a020a1c48241fd8f46340c34084fb041634246de8d5f25d632fc13d9341021e0654b3a81fd21963334341912b0a6a200c226890915ba2b6c4f38acb29c63ec4476427b832a340c34184fb041634246de821525d644ac65f8d3b255a096c24b8eb70baa0b141fb4195832a113410584fb1a1232fc3d18d5f1b7a08549758d030d0644ac34090cb199a200c90d825b268259d408786bb0a6a300487a8abd0b75096e10587a309f61dec28c831904fa1e420cac7a31a061a0c27d820b1a124bac8958681199a0654b3a86bb1ded065610587a31abe13ec10a92eb197e340c34090cb0ef62abc24b9341032a23ec18c892d05120a1425442158f46340c3418681199a357c42584970b0e085412d83f51ded096e0c892ea842b161c3d18d5f1076432c68186810416212c24b84fb1a1232fc3418ccd0ef636f44018dad25d61b945ad9341032a0b0c28c825b042a30042dd85c915f622ac1a684af04f6225c3c845c9a1ea4b0c5f445bb97d631245da81011215161e3d18d5f109629ac1058cbf09f6342468186831b7a1dec97593410a3234ec2dd92830b0e07146d645bba8f615f42dd449783324baa105c7a31a061a0c34090cb09f61dec1058a6b092e08c4106948f0b77190c895854f07f1125e3d18d5f0416212c27d94a92055082e3d18ccd1a061a046af820b1a3e13ec32180eb1062211434180530632432c3bd8497125a4e5ca46449781d60f3c55f81950a9e44ac1fc8bc50b0a1a3477b420b8f4613ec105849729522aea18cd0cb09f61e8c6af83191a761724b2f44978f4613ec3bd82311abe2abc3219675092d082e3d18d030d06014c27d8dbd0ef6357c105902b157e00843308aaf0b7519863d18d030d02432c27d8d5f0cc22ad43c8851d27b12ad6438965f0f12156a545c22b0f4a4c9253dc867117529e631d863f09ee4d040364a6f81ba181a536d1c700d9296e5a386390ef9168e1a685a3010d06de1a684ab1a2a48ec0db92fe8a5718fc31d80e709fa2d9212eca75159e2b74761871f11da23c412e85990a5528f627e92bc8e1f23244e689cb13ea28cc56783e10d4e23cc14e870e945b264443c4a2b9076074c3cf8239287127ee11b8d1f204a529a4c1c03103f24622093c5fd0c06248cad693b91a2a06dc0f68d4d024d25f60088c72926f0d2c71a493586b22c72497c07d13a92486a108cc6923f4e6c892491d8ace1b1c353491587823dca489c34d2b3522ae25488ab095924461af815692031b5c90548e799ee3cc246fc4590fe5236e0b68a2a91af078451e48d181f646ea466c0a5072d232e3fd932d1179138627087991d611e1e1ad8787075e00b47f08b0490fb28244cb48378da62b7456d8ae1148e39746b6883690f3029c0bd8156907f264409548378e42075c4b447fd872e260c09045a18d8e13742f485670b411f2e52189d7203911bea32846e8f9329446c18d0715ba386c31884db125d05ae0b583f48f832b6c51a8add148e1b2c318817b0d511efe42f824b19e91eee2a6801e8f73351c07895728f6746fc80146e78f2e29546c18e7314ea1b9c40d90b68f5f17bc01a8a3e8f5b0b2c3924315862a427a3d3c4e115162dda3c0ced111e11dbe4e1812a8e870324068803c8e7708d457546b5876e2c92345d1db26ca36d4a248fc11062326c41b8fa701d6021c24a919d22c648da33ed36518e5083e336820f0cda)))) (q (q (q (ReplayFast.packedGroup 6 0xd9c76f90a10dd624a44908811101e1d1c6c7880308fe15a44828add15b6276c54b87ef0a161b1447f8d6b00fe01841fe90a912f6271c155800906ba07ec1bb837d075e0352285c9210dd6241456d8a350ad201e476f8d8f0d4e1aac285862103aa2c72285c9210ad21bac4828d5315b6178451a8a970d2a1a9c35587ef0c32053414e851f160e4e6c1fc447f87be11fc7a941cf83aa073c10d447f8ea6285c1b38edf21422484408880f100611fc5d6892921421bac6c7890d15c239744ad447f8dd624a46c786c511fe35ac01183fd025611740e7890d17aa281a1efc92110c621843a98a171ea60d9c76f8811101e2eb485086eb1006242457189491ad60f7a1f1c8cf0a3d0f7e4948d8f21522f540768023025638445884367a14224a41b38bfc87b70f841f4893b0a150d9e494845307a642843758753142e2484408880f0e8e363c40189f1146a2d541ed87df0d4a0f7c354836726410f7e34f88ff07fa0f921edc92908a642843758d8f1242203c4088b55121a2b7454b8a3513e20f4c3a98a17100a1d1c40187ef17fe0a9c15486c5167204bc47f8023096a054c1ef83db02561a741f185b1204a1a542c4847e96ab28d44f886eb10c2218c3ec87d716aa1b14011812b02a61abc46383e88d4b231c35283e897ff1fbc35382a90c3e2ce25aac86110c61f5c3558153029e086a285c1530255131651a89f119e2053c61f43e3901e204401880230e8e0f841f187df054e0aa40a98623093a04ac26a850b09891a764948edf08a6204440787472142363c854835b16aa2ffc4f883e117721f6434e932097ff24a476f8bfd21412d562298b5517fb2b6c68b4b5586b627c451a83e11772005c154861f0c450d9e76f836716a922be51a88af0ad61a9a457ca35146e265c1b38622900b248441b88051fe91c764908807106d1c6e90292748b2b16540e7871d0e3604ac3538a29115d2e863648613159628d49434b8b8e9e1d346838a351c16386c3a18997014e1f425bec1bf23790e9e1d3809096df22342cc8890926707ac39e459b8cfe24aa2cbc8c30b35016602c8596904b231449947c98df21f22237c61108dd0cee412833a80030d74000475d8db22e2a0dbc7ab036d1c5e462875c8d771e8c5d0468da5761a3234bc6970e2d160e34b85828b131a5c2c442158d76085235bc6b7042924e6a9c821482e305c410a416782ce08522bdc57b0429058e0b1821482d305a410a416f82de08522bac57504291c4e38982148e171c2c10a47098e120852383c707042915fe2bf82148e231c4410a45718ae208522c0c581042915e62bc82148b3723145be45978b36165a203c35b080d1f2630c87c888df1bc42374001800224e23c3c3ff0f0d06de1da81b68f7f11943df4b438d062d0a24fc49f16dd2fee3cc8e9889b3480426c4bf38d923c5a021c7b100851f0630987c08b471f0c2d1411b9246046a2a1c5cd0a852fb61d78e94970b185c7034af580d22bd2495c91717d90ac626382b08c5319ec314491d8f6e3c623a1c6131239168640485a0805300a43a1429185222e122abcbf30aad00ee375803a8a8f0eeca2740f38f7a03ca020c7b1008100b6016892a805700ac2a347d1805a1f4213cc68304f106ce3d481b2867300ac19c4bf990da412a501c7a314052fde2d292e297d719ec7774be98f7a59625f1c67f22692f8635f8cc08ae70afc2b94bdf906a56625eec4c728492c4e2778b128d671acc10a46bd8d7a08525ebc6d31d1d0b561ff95228023004416a4a79802229e25eac0112a61037e00880de979f00447ea4bc98022511a21bc011086d08ee008823a978f00445ea4275802209d21c0c0110701091e00882468d27004434943cd80220f325e2c0111c292efe0088f7894fb004453e4bbb80223d92530c01114c12ede0088f8c942f004450b4bb5802254b25d9c01117f92eb60088e3c975300446364ba580223e2a5d1c0111eed2e660089468972700448754b91802252d25c1c01129352c86008939296030044a464a5d8022512239bc0110e6d026e008809a947700447f8492d802237121e8c01107a1249e00889269253004460b4925802224b2490c01118f10f2e00883ca879f00441e74837802231f23b0c01112491d7e00889288d2b004461345b580221a5228fc011188d11f60088bb288f70a541e08054851700442da8c61190230dc369847512520a2c37286eb042a11ec42a93f122ae2e0a23dc01108ea24a46308c810b6a0a2c37582150dca11ec56489ef1972300422984051e2200446008bd507c511ee0088c610dd608543728c81186e1b4c6e689bd17d2248476f428b9b0e004461b86d326323b7c5c58b210fa621fc56e8adb15c220dc5448a4713762b2c72e82151b9a23b44788e370e421c7c5f48803082e2ecc0e4847b0bbe1664a10802314ba2c044a78a3b0ea61d84267875f14fa11f4a2e92890cee147c5e788c101b60a2c7b145b5802231846408c370da621fc623944717164c6476f8b91042a23342da80690af205d463948cd8da64cbc47845b580221b4c590847518da105cab8844d121233a456e8ae1148e39748db8d630e3e14c42da88cc9723184436987d310fe20dc79c89090a522b24538847711e12e2e20c81d51c892c7658e8156971318fc321866923d92df63a4874b11b10ea600883a9182d2dd60088c471cfe) (ReplayFast.packedGroup 6 0xa9405f864309f61a5417383770767084c5ff42e783ae277c6a28e5d13fe434c5f68f7b08b603c2152c9291b1e238a0aecff502ba42a44be8e6f11d21d7c49486251b1e29ac3cf8ec50eea4dac27a82e7078a08ac05180d511c5009e4908813102a1c74494812f1fea189400e8d8f1006009c0ae90a91752373456789db054a02443db897d14d63b1448e8775042608ac0bb84f506fa028c5c38030854b24a46c7893e82bb23a43af80ca804f23a43af89211026205438e812f1fea00748508803004e032e065897c824b045c1d440cb832a457c2ce40279252075c6c790a917520ebc722925b07ba1bdc37a845b0196086a00ec12f12420074288847d1766024401387a1024a24a422c83690c4a24a41d990a103ae3fd46c7869f1dbe2d3c0ae8063100e205492d84190062007c01a8979054a28fc56e8ae1130e39749f980490ef104963d08369004e1894288847d003a24a45d98091076604bc7fa90a11242363c2cf89431dbe114c201812500922cce34a8a9f832a25f2201c3b303ae122484391030906100c362412583ae28044fe89871a020494152818912ea4fca4a1c12f1fea1e84013801d1766200c5a780630ebe1c744be81950b3b3b14535879f166510561fe841511fe018a2ccc41108261b120aec8030b16204ca1a8062804f144423e801d12522ecc04883b32142075c09789211ea6250c854908d019e057401385990b3e16746b7415d85b20b6c2448d4b06fd009e0ae887f214224a48bb835f118e363c36286d5004d0576850892922ee018c76f880314b9009e013815c9287007440189430e3a249447b8062928704bc7fa85111ea62ecc00e8929214211f40eb88c71006300411c897d0f3e1dd42678a9f00c61d7c36995210c5e177c4a14c01825e3fd44018bff9d8a25f25d9cbb30f412ff60b88214976704bc7fa880316bf457c4be4b5b88622d561c483870ebb03bc41f45118a223d4c00e8929025e3fd44908803178e0d641b1836521520f1c0748b4f00c61c7440a88131cde1a543af8b5523161d725aac4fd29921dc4599c23907891d768508d8f0a3e2f246c5875d15ba00c46c18d3502d92c76730897c82bb018c46390a11b1e200c1ad835f163a21fc0ae86c515ba291cae04b1d94ba3b7a288c1310a220d64854806310062a7e6b58bc686af16642cf859d06ae3832413c80b1012007a362c035153e209a2f8c87f14b914465e4851f003a24a485089211b1e201c40a88130eba00d403f8031147e25ec1ac86d30eba045c6c7836503c2034c7058d811a0e14342888a730be100765e3880306b242a421288ff06b242a40978ff50d8a0edc2128803003a2f0c8a584f30eea018c43e871c8f430d6485446c58d8a04bc7fa8bc706b242a4212836506c611f423a90a11242363c4018d6b00c61c745998911163a1b640da8135096a1e841fa82150d6e174c08547a182d205c41188f9f05661e8258ec359118e42846c78b1c966711d45e383592152200c6b5806321421b0c23e88c71b1e1bac58ec25d1b06380c454487d8f3e25f2362cbc708ea3d4c85083592152200c6b580630da61b12407c6eb04b91b1623e813106b242846c7851f17922ccc7c241cf8ac61aca0c6c87d148504be09783590d8905761b489291b1e241c79c8d3712120a944078863039e1bac00f89910636256c068841302ba06344ff46c590061d4c50b86c5149b3b7c503cd6b215125ae6aa88a987c625f2407c90710c6203a41fc3f92af22caa407cf391a6e04aa013c45d08b64c0c01386eb0dea20fc0ae4027819e0ebc0eb845d08b64c0c6e888a90dea2934013841312d504be4be8753025e24844028a171022203c3a390a11b1e200c467851f179218444e58a7515ba24344948bd323e61eec482495b925242a46c789071a6e0a9443181cf003e2f54a8742a59e721534483424d92323c52104c747054a086412682088d8b1b14488c97d0e27233c5e446c5924204bc362897c8e231c4c38891bc921b246447b42d588be0f4c49482d51f011fbe8778adc8fbf246458c46c58e8e3f7c352c61107c51a7e1e98bc6825f1d4c4028a171b6a1d4c50b8f53100a200c097836712fa16264948edf08a623fc1fe87532142162434e86a50d6e0534467851f1aaa2b6c57189f112922e44074869e8d4b174caa480bf12523b7c22983fd21421c4c28f8d5515ba2b8c4ed89490d3e03a423f469f87fa24a423e83a920751a763599513042917860408ea32aae1ada2c4c92911fe0ff4321863f0b123b7c229850a8b1302042d290712a561adcaba8fa903263aaa285c215086e05349c6890886cf23fc1fe87531ad64e6c21a836708fa04c45e483ed12fa142c321863f20e213c43598215211e19640b7817128362ecc3d5825303e9142e05f8bad093b3ef423fd0a917aa4a521f6c6831a790d9e4948bad06cd0f7e1f68b5b0d6d0d9e85490a1022e3dec4fe8d0112121b9421b86b70b4a4132097c9290ea6285c7a989211022203c85088030dd60d9c1ef847f08b624345708e5d025e38dc375892908b62434571894915ba276c76f89210e8e35ac37589291b1e42a45ea93c9000203b424e8030825f1bac22d890d15b62a5c51a8add1dbe24846c786c51ad601fc01890a9132a1b143a3812f0d3633f45af89ca825f01dc3f782a5093a04bc48889ca88ff0f7c3a98a171ea6)) (q (ReplayFast.packedGroup 6 0x14bc4018e61099e007411b8a2b00c624a41d3809104723b7c06b8f531242363c23e804902f212d427988cf00da147c0bb861102022e140da8b470e9e04d20bcca2b08fa398449483a71dbe113c5e384ff18d2009c05f87fd02020f8a06bc01d1242363c4018625059e1a541ab85cb125205e4679806306fe0da44be8a6b0f3e3b148af8489154608c404883a7010605dc051907f14f24f3c43d851f245611f44bc81011dbe2f1c02480d7089e1ff21bfc803003a0d5c2e5817919e6018c49490a917aa0dfa1d9c4cf1cc10dfe1ac8d8f100611641d9895282f3172c4948357003a2484401871d106e018c5d6918115ba279c362863b09fa55d41ab88030b961c74031801d124220dc5d6918115ba276c49489e70d8a18ec27e8ae312922b6c4f8880910161d4c8548bd5258218fc05f88ff2152363c1fe939b090612045c8837f066a05e44c146c58cce19fc28f847d1bde3dac52645cb86ae00742e5869f8e3a36fc03145cb90060d5c58e8357059e0074490880309fa2d3403188151026172c333867f0a3e11f434f939d27723b7c8548025074a2794273469f8d2a2ffc33f847d0cce147c31c84fd1b1e1dc434f834d0696024403683ab009205dc0f6819b004626740bb8771020211d438c897d235e06740b181dd00e51a7e08089231ede22e44608ea30e521cd425784b302160c7c1cf8edf237a139c0de89eb0d7a282c8e045cb86ae007416788030d3e25f427a879f1d8a46bc0f3808912461cfc3a2906723ce228c1a685cb25721e4234fc357100613f431f854f17fd166637c88a886af00744018356859f007440182cf06af285c6798804859f432c00e412f87fe3b7a013c389071a08dc1e8401d825e007449080271ea625f41ab90a90b323b7c1678ff50d8a20dc38988cf2142200c28f869f0c221bdc2678a711a860b9a362c12f003a24840138f5312fa0d5c85485991dbe0b3c4018ff50f3e1dd42678713119e1a7e28f86111c361bdc52142cfa142363c40186d300c623fc21d892908a60b3c4f888cf15b6422428f459986ae42a44be80271ea6428440186a50d3e1b4c2cc469f825e3fd44be88030d3e1e7c3ba84cf004e3d4c00e89210c5e290c4678bc90ded1a7e1ab90a910061c742cccd6b00c50d5e401869f1dbe0d5c38e88370be2018a1abc12f0d3e3b7c2cc809112fa009c490801d119e21fc7a990a10a3e2f2430883570dee290c53889d72b821b1470d8227133e1c7c85e890506121ee429887d51d3d1b1643f8d8f10061b4c03186c5049a408449446f79a0227243ea89048d3f000c2ccc8030b321c7403188370d3e24842cc8837100604bc013897d0e3a018c37b8ff50f4a1ddc404915f21520074490883723022b744ed82131ea642d456d89f120ee42846c788cf0a3e089c30891a7020e041435f84cb080d082e0f4820a8def20dc22f869f8be23b7a2ccc12f12fa16640138f53003a2484467851f179218447fa88030f4a42843ba84cf121a018c369899f01421f546ff447b869a11ec9a94227a142147c5e482268b3321fc4be812f1fea200c8af90a904c2009c00e8929175a233c7a990a11b1e147c5e4861123f235544cf835727922b743698599067243ba2aac7a510de09541a1879111762f743ba42db8f6e3ab2167c8e91006167c36a88f711fe24941fe887f07c20b3c3624027825e3fd4401802705b6018c38e855512fa167676f8063214229ac2ce80872152009456d88cf1b32147a2cec79f14d63b7c85088cf0a3e4234551950d1f4e44cc1cf91f108f9155616d80630e3a009c0978ff5003a4284401897d119e14463cf848914d64e740ca89211b1e147c24c8ed7069a247475690a91d7205949a0895707ea04cc4f3844d08d603dc8be81f489330654535879f09124e74762851108d611a497f92b903ea172c75c8499116d14463cf8ec51e6612249d183f502ca2a8a27dc29d22a50c06180876e891313d43ba42db804e200c16d8403885623fa173ce330d290b6e0138921025e3fd4401815d12f9025685086eb1fea23fc1fe843b1a2242a427e87750efa1e941098643017e241406f809482bb155441b8edf11fe0ff421d8d11215213f432187750efa02fc3d2821301be025482840cb8f4a3cfa013c97d019611f40138063025e3fd4401815d272e249416cca6b286905764948edf02ba42a41ff84532142200c47b88ff124a3ad40e982130a9e001c28f87ef1aa90a9634a90a11b1e147c69a90310c4505760748b048197009c031812f1fea200c06590a911ee2494092c97d14d655d2065c9292142032c0928bad1ef5049649488030829032e0978ff5004e018c0658125125242840eb8d8f140a39745d6815d0e4e16620aed0151151049649490a110fe24949cb8edf2286281472e897d1cfa065434a40cb804e018c40180cb124a23da065c929025e007401380cb21520ebc2cf90a103ae018c7fa8d8f100621fc2cc81250d8a0b649d98488824b24a4850817f11fe04949cd8a6b12f904968548edf2286114c4ff89f11721032e2cf806312523fd48508803169e3b7c22988f7124a0494065817f0316449a065c87f1b1e032c16d86c4819724a42298d8f10fe0494362903b059e48c2013c12f1fea007485089211b1e200c474871d102a204c3af802711d61b64018801f12f2057415280cb21510a9649490a1075e) (ReplayFast.packedGroup 6 0x147c5b583fd06e6102c75d8edf10823d4a43dc6eb24f225f498383e290df15fc434c7090d6521060b483bc904f15e435948159246344421f842b1a82180ca3d93e927762ad2292c08d063e1e444678524902721549b942bb8d060aea0a5c67702963c3c10a8dc7260a156218ec57f0ff1011659f87c3069a0c74022886d008117ee3e1834d011a17ec8cf80449017246c3a2480992320d3490488411a82344448a420b82d20852079c05109de082c0794807924a23ea3b7c76f21510636490883700c62f24790414f8d96053c0c6862e899315d4264965700d920160b886b686230c4418f872e8fe3184c6c78a35115e265c76f814d07f11fbe0f392fe8fbb2b947a945cb92462a7206bc79f235d033608584ac814f033406b801d014e0d5c6df80630e3a200c3eb887d0b951f6ea5d96748faf05bc38586b68f4317f438487408e6b46f437bc16f07e910561e784ac841b42a449180df074a1edc1a6847d1ede042c74440d7814e007406b8a172722201206bc20d21520d645ea8bad1252248405380d71ea600746c788030ea61cd40319391082a20dc14391811016202467a8add13b641dc00a86f68e6b42a41ac89291b1e20544098ba90bb2237c47189db20ee46a40688868841b083440180a7019a35ac031871d142e48ac58e85a509e608540b8823117fd098e3cf81f4841b200c00e80a7019a35ac031871d142e098c10683f305220fe4738807102d205c403685750c0613cc2d7420d84c6200c05380cd1ad6018c38e8a1712fa3b14730820d107e0ce60b4945702e1098e40180a71ad6018c38e8a1704722ffa066c0a701ae3d4c00e87191242363c40180cd00c61cd449487a1106e2eb4503918115c625243098adb09962b744f389db1012202c1ac8b992582377451b9035002a00a4413802306f604d44ce833904c6040c07c90f88f43029c06680632722007239ac0a7019a018c00e88030856524234fc6f90a3d05e684a91bc819b007440192050e3a05e443e80cd03ce172e8d7897c819b248406b80a707a63d4c30992050e3a205436487351b1e06d44c7887d02f20074401897d235e06742e58d07146a132c066847d0d3e147c37c86a90d4e055c3ed91a48d3f479c3ee40cd9ea6363c34f80cd0d29172e00e873502f224846c7871d01ae3d4c90281b510fa200c2e5897d235e06745288adb0f421a543eb83e28fbb248c339873e8faf184c37c890f00261f5623280f08f4305e400e871d014e481443e880312fa1a7e491860511820d2c8d7869f08d64e743f8473592fa05dc38e801d02f2248c90280a710061e7c8d781e70e6a24dc036473582f2007438e92051006029c34fc79f235e11ac0f3808912463b147308b2b218a06fc1fd45cb8e3a007449192051242363c401885512fa1e7c8d788b9116e06741a586030a9a01b40bb81b482f305e406b8f530d92248438e92050c26029c1e98d8f100624a45d683a70b9625f43eb8e61099e1a7c0da928f08322b3c92d8a47030218d234fc8630a9a256437f94588b972eb449486c9102a184c6c788032556241c4be841915ba2b6c73081b5148e279c51a84cb099e263c31a80a9161a45a20bcc17911510ece3db8923069a079c6ae8e3482f31c7490280d71242007437c817912fa1be47a986c90c26200c8af90a906b2252c23e83b30d4e1f6c990844d1d122eb21d9cf530d92204c40a86131006297c523907713961d3c01483b282f3035c7a986c9240a184c490880312fa1f543eb915f0d4e42a4ac48a5e814f1cd40318a170b9605e45e38edf01ae007449088030f4225f43cf91af0d3e1d343a787d50fba1e7c22f80a7192d0ece7a983b30c69029e7a98d8f10062b7456d8a4713e20fa41f0817d11d61dd40da84cf026a029c31a469f833a363c46489cb13ea2b7434f845f07d20f840be8ad703691f660b186bc8f43035c7a987798c2222a23b7c3a508f91cd60bc801d0b96248c84547278dca1ada34fc9cb15ba1f6464b45cb82f2007434f880482f32f1c76f80d71ea624846c78929089e05e48548bd507fe172c40288370ea6202c4048287230233d456e89db20ee41a437bd1a910d1172e0bc8bd521523b7c494844f0b96285c0318753004a27fc362c0631252363c2ec89db0fe5172e00e880319e513fe383837e859f35e47fa4179803a05e450b9219100905e6401817917fe0b3a1bfc14d0d6d0b3e76f8929089e2f1c06b8f53003a1c644908803106e202c404918115ba2b8c4f3907712922d7c76f8929089e2f1c6c78091074e0cd49c782ce82f33b7c494844f178e035c7a9801d0e3224846c7823701220e9c0bc88371016202419a8287230233d456e8ae30492279c83b8949059f50c45639151090e24ec00f899d026a03e4afc417992fa24a411b83a7046208e476f844f178e035c7a9801d0e3224846c78a2b00c62054409840506fe05e434a8e5900da05dca1b8023133a233c28f8611059e03dc08095f90266496c364816682f3248406b8f531dbe2f1c11b8239003a28ac1bf892900c610144098815074e02441188d8f02f2036c1f1844f0c220b3c07b81070266053476489f313e2291c4f38d8320ee27fc9c7914d11b10dfe03188031cc224a41d38091089e363c25a84f3119e01b428f81770c2206d41678105020e04d42a6824919e90b3e6fd8b4713ce1f5456e8c9682f3))) (q (q (ReplayFast.packedGroup 6 0x12cc25882f1089a042c48484490dca1bac0c986b68113010c03190a9074a11f4046880301be2f541cf81ef011246f41a081d915b60b14254844d038d0b161cf8bd5100642a40218063074a11f40f7808d011246f406f834103b22b6c1628edf08be071a162c0431006018c1fe88ef15a62b24567839f17aa42a41d2847d03de023404491bd01be0d040ec8adb05ea20dc1ac8429273a41e42d585a71242460470b839108ce1b9439e867f0ce60e047a9851f1a62272c83b82850e9e1af413a814d019225920eccacb004a23bc76f83fd08d212a20e3c909120e1b9442a897d0f4a233c33182550a3e01443c886f9021b2ba43594089a1520e9423e8bd503de010c031883706b2023440180df04c206740ec808907fa23bc5678ac913ce3404086883320f24e740c98edf08be171c48490db1a6e1b9408881c7136603dc8f0839c821b010c401806301120ff44778ac91a020bc485483a508fa2f540f788371242213c70b85ab0b4e1b9439e867f0ce624fc7a9408997aa037c04690a9074a11f441b804300c607640f78803073e5834044907900da24842d585ad021a2b6c5658b830dee4d5c33c8f52821b414470b8edf0dca1bdc39e91cf0ce6147a044cbd5073e42a41d2847d03de037c04688370086018c0ec80891006058456d82c50ce61c3408693d517a10b1628f82c5192e47ac37b8ede82c342a41d2847d17aa07bc56580251dbe058437b83bd26ae3d4a162c177033a363c42f885d02560b1456d8acb004a42b44768edf00461b3437b42c58a3e0b1422f8ccf1dbd0b1648491bb0dca07f60b186b683b306741ac8803089a042c76f802508164b0c9fc85c715b62dac56791811a6e436c4ed8921017a04ac4be9079132a270c467817700de147c1be86f920bd010e85483a508fa023406f8bd5073e347c422843f0bee010c48d959b068246f496381c11b6e1822021c831011a17dc162844d17aa347c143843f106e200c850965f120e2b7456d8adf15c2360c4f88e731cba010c34a85ed1bf2223c3c9897d119e42845ea810b1dbe42a41d2847d06b2363c28f8bc91c1a1c940ec8d4d0e2a1e442848ae91e5e1aca0ecc44d17aa07a40bb8475033a06f40ec83bd133626747a9898f0636428c98782c9175d010e85483a508fa037c5ea80510f7a25f40fe80428bef20c44908bd521520e9423e8d1f03d20a1c21f8845106e0d646c7808d0ea6200c06f8261073e196c25490a106460d048de85f70bda1a5454f8f53005e2b7456d8adf1b0641dc739888d021a147c85186110f3a04142658135152104360868326805f4144482802f1dbd17de401888f12863dd2193c6771b750a3e0f18a45021a0bc4b0a81c684ff0d1c178959a811b21ec3a980df17aa0e7c13f8719106e42a41ac83a508fa023434a91071ea60a3c4188d1f124207a4098851f17924b4c30891a7138a2b7456d84cb01ee04143688a4720ee3c243e888fc851f1ef40288be90e32200c03187610da64aa45648d01051e213c0c685ab0b5a470a147d07903d20c9c4848b63089a3b7c21484ac811b42a41d2887b106e09fc38c880317aa0e7c04690791062018c3b0828f064f1b94375890c851f17b40bb85b108ea0a3c42f832711da2b245698d011cba3cec1658722864f1b0c2bf820b042a51ec786428fa4f224142bf8adb004a082c76f408d84fe21ec41b85ed21520e946c7880301be09845ea8475073e2484143808d00c625f42fb8f210db20a3c19345f784fe1c6438943279c2e3c8456d8adf0dae2b2c73990ad0f9e223a147c5ed1b1e1c6403b8465120e4a9456d8ae10dae2b2c72e88cf215a2f2457d408d906e17b423e8d8f0b620234045880304c211d468f8845087e05dc0f485f71286241c56e8adf15c2360c7398e5d111e0c8c4be84a908e600bc14788c30e9e233c28f85671c1a1bcc3928651064e293c17b81050b2221622b3c51f0de61eb2147c5f702ee363c23a828f0ac61fa416482f70f9e159c1054943908a200c22f88a31dbe0c8c447802f281117de54d8a9715be2aa48c0888f0646228a147c2830fce228c54b83231552223a13fd0a104fe25f443d9079050e248468f806317aa42a41d2847d03de0d6441b880301be0e7c3d2828f00d60d1c6ea88a3048a094c48392a515ba2b6c4f38acb073a3cac20e88e52152363c7a986db126e0f8a147d0791242347c031887b17aa42a41d2847d03de20dc03685f70b4e16b433c8f53051e1cf4339893f906e147c14286b2926f18441ac81050722241c56e8adb20ee2b2c2658135215a007a457c61106b2385c7908add15b61b746c190771596132c83690ad020a00f2142c6f905090a3e3728709050b1b24790427fa1422f5485483a508fa07bc43d808b1006037c1cf806900ce24dc6df884f00c604c428f827f248619fc7a9897d10e222bc1c8886f0df247045d08a5084ff0144147828504fe25f4438879115ca2db249bd0a9074a11f406f8bd5126e246c49dc43f122924de034806710f6200c4278063073e2f5403490a9074a11f40f788a3026222be28f8067115d24362bf86b2915f42a41d2847d10de2b944688f5290f7200c06f8bd5069a1edc41d884b107a20a443d90a921420e9408d847c90f7248406f8bd5069a0e7c854806306b20e9423e81e910f6228c098887c9147113422f84a9273a3b7a43ec7191792) (ReplayFast.packedGroup 6 0x2b8445f8e5d0a7d10fe1a68d41123224ea1d2c0510f864a6c177829a838f2a1c0e3431995ba2b6c54481c795960c643b540898262022204fc107020a09d2044cbd508ea037c13080431fea42a404f851f038e2efc34a8359106e363c40183bd07ee0e9423387031d82041c56e8adf1512276c4f38d831ce60e74958824f136226bc04489cf11260cdc35c82d30eca0df486a830e87ef178c42e8e511a5d0ef6401885f24fe2b6c56f8a971ce637e444690a106460bdc48d8cdd2b36383c49043a597aa11d406f826100863fd4854809f0a3e071c5df8359106e363c08b880301e204ac4ba89cf01120c9c1d286110c3618740d382190eca2a145478a871a022784554889306760b4c02d95cf06f90e964d289cb198a39cc56e87651126088419d4327822e04ac28f8d8f08ea230c123830f193604140bb82cb23b60a3e28f90a11792336c392408997aa010c04f8bbf0d2a42a41ac88371b1e3fd440180df0bda17a485081ef123609fc044867f07023d4c53e8d0b048e0c3c64d80c902ee1e9c1108022838f2efc34a8359106e363c40180631092052c0e38d01194235fc7608d2f24fe03c4088812b139e26cc147837104320884477824f06762b3c76a83271396186c30e8274864f230c1878105073a240c328428f906e34bc07889cf0256018c5df86951b1e200c14787390ed6106c20e8a870676008c55485e911250a3e0788a6300c62efc34a8837022e200c2678a7d1776137c26a832700b62e3c14782cb0dbe2b4c2f686f127d90c9e0788d8f003e10744778acf1512276c3b2837d0e96031e6c780f104ea031c00f428f9006018c4768ad31cba2b3c4ed8837058e106c429837d0b4e02fc359863d0dca19fc71990a0838f2a145648aa7171e23b44778371083a1dac5bb84df062e008c5568df713a2217c19b414b80c60d6441b8d8f01b21b34367814b150a2b245c788ef003e0dc40e38765020a16e20e3c0232032217c42e812b08ce4a9a0a5cd011afe2eaa06cc6f90c321f4c031883711da392498589891592215442f885d0e92158c6808b291d82162c29140bb80c61a5441b90a1179217b436193d316a102de4b381a6813f037c0218bd5073e027c34480b323b602dc4be40b383de02cc424409f906e42a40218ff51006037c5ea839f038e027c49082871d8e091c05d80510ef23d4c1f6806d068e0bbc581829a81770d6451b89c9134a342c5548adb150a2a6c4468e17192e1d9473287e9177a0bec10c85bc813f071c5ea80df00863fd404f88372152200c1cf8c9b1c1e20e413c8f530176428429783591b1e200c30986eb0d7e25f4467851f01b22de479687c9146a163c51b40bb84f207a40288837011a0a3c33b8327029602ec32f86b6851f3b7c8508d8f0a3e2f243088d9912fa3f7c56e8adf0f62360c739929b21461bcc19181051126223418785e510be04aa0e3cbd501be010c7fa809f106e0e7c3c9897d119e071c147434183d20232147c0df008625f44678bc90a3e428485483591fea2f541cf80d91a0e28dc12387551936383c0f482791ea618cc05f8f092836066a0e3c51f00a2184430c8f5304f21a0c31d8c9b03722ae435940d994a22b6c70b8d5512420e4464d90a304f23d4a04fd0a100a214bc8548359106e363c401839f00c621244be87b1119e147c5e481c7051e4c347a98683067a2b6c4828d991aaa215476f844d1f5a027c14d834710a616ac06c433da61a2a1c5658a37171e23bcaac8f430c3600d41b88a13058b13943b4428f9792147c850852f06b2363c1cf88c30e921d2c3aa828f1a0e2b2c9e991b7171e23bcaac8f431ea600c41b9868302da06e435b8105016b053405a41c7906e018c29790a91b1e200c0e3828f150e2b2c5c788ef255255647a1803506e2284c766428f9186294456d8d2f1e76355492481110722089650c85130cad071e424806300a242a41ac883710060e7c9868f530d0603345548adb120a36646aa88551dbe11347d6809f05360c8c1a3889310a6177c06cc5ad0ac103365438acb07ed02de467805103de1a246db92432c22070c3d8873f0e7a127c2ff960d10a502ce48d827f109a16ac405408d82d23e440cd80d90b020852044c91b10162bd42d5806c80df01447b18dbb151602dc28c8b12808702343a980df17aa0e7c8548359074a11f4021834d1076212c41e882900c607a4451892102ee11f46c7880304c201bc0858edf004a102c96193f90b8e2b6c5b58acf03560a8415482a7120e34dc4ed80f102561f8c4ba89a71396089419e80b3116901be0f4834d100612a42588e8907fa10a444b8b6b1dbe1b945e485c7051e0a748de914512f9010e85483a508fa0d64046880301be2f541cf88370086018c04490a10ec203340f181e9237a41e41a08921050e49e40e38ac91a023cec70b806f0dca3a342d386b2838f018c4778b8307fa042c25540cd808602243b08063215202344018bd5073e071c56d8acb004a23bc76f83fd0199071e02180890ec24284031883721520d64046880301be2f541cf8f3b038e0d048de806f095a0b1422f8edf08524e7483c85a712420a1c70b927906371b9435942c5a142460448489210dca1bac0fe907880df200c226810b230224244838d371dbe2484375885f017a04ac20592c327f2171c83c899513862b3c037817713b6417c1be41c7a142)) (q (ReplayFast.packedGroup 6 0x18c6e18edf06b2363c3e9858f0a7224145e28e4915ba2b6c20d841d103a28d403f8035132a01e22d3c22b0adf094caeb4079946225f429c88cf0a3e186435386a91396130c2b7899900f215f600481568a731be41f141099b863b7c0f78d8f022e098423a9269014e205c7fa858f056e042429c8adb15be2b2c73990d111e114e693f89050dfe1bf429c4109a4d2029c6e18edf103e20741ac8d8f08ea1134085890725562b7456d8adf083a279c51a8e73004601fc448897f132a1f3c17c8077073a4f6c15f81090ff221c44be41098ac615f4051815702121ab432486aa856f0d1c21382b72c3d163e0f7886f0216163c213960c8b1f07bc29f8579273a0234036453faa6a46f438586b28a7349a440f881d00fa04ac4ea8023066e10743c0889089ab2f5402190a900c6428406f876f08ea1354454452d8be64aec3fc857f0b0215e408591bd273a05aa185c85f0615149693f8f3b06162412291c5230e46354c5398a7110be21745658d01215a23b479d86808a473d0c36c900689d349fc79d890510ba0b2a26ac8370d2a17b41ac8d8f022e098432386f112fa148c2748793177e149471992dd0e4a179c36981c909aa3d4c56489d7091242b40658ead0eee1dd40518031149e084c27e897908ce01b406a887d11d60df2292c6f10a4629cc5388acb1a02491ca8890ad24fe37fc09588811e3e008a274c6f10a4617b4274872514e629c45658d01248e5444856927f00fa04ac4ea80230676207436b8a768a47451c7218f4289d31bc42f684d5159229c45538a1d215a38cc2f3802300621b4c527894f13a2284403b804b066e13a440b8df689ab3404923951124fe0b2a18ec8710639112622487f88957014446786892c22490a037c1ef0d1201ba045c041011617ea239c7f9064211262bc806c887f490c0e181c117d601b45a1849f2c1909fe0d5812b12be0554351830f139509ce2448ead100908260b793f10d1904f64828bcd0e3d02263b1876b0e960b5c015404384e642841048bd501be1dbc044843f00c6010c8548ff5100604f413f8f52827b2f5406f876f011210fc139813d2142018c854839f00860d341d28803089220b47a581e901ce228c2398b6b12120ff42058adb1dbe4f4c04644738dca1bac61186b288932f5406f876f011210fc139820900c60e7c021834d074a42a47fa88031242091c098837485bf119423382de86eb428434a83591b1e0e7c28f8bc912fa255c3d58448827b09cc850820917aa037c3b78089087e018c1cf8043069a0e9434a90a906b2363c7fa8803027a229413f8f530cda147c5e483751242091c4ab844993962a24743861b0c3a1da4109837104320a6c5b581a7008e11942338b2f02550dd628f8803073e20b47a581e9114621f426a8d5484ff1b4c9548acf1512291c317863711860dd43b4413d84e642845ea80df0ede022421f806321520d34401839f027a20b47a581e9122a10a40c988a307fa3b7c5b590ff0e4d04f61048bd501be1dbc044843f00c60e7c021834d1fea248413f8d2b1d1a12ac09e806b07fa4a6c3c987ab1f1109fe0218247124209cc850820917aa037c3b78089087e018c8548d8f1fea200c226827f1ea619b428f8bc912ae2dac54483710ed109fe3699375159e2a24523876906ea18da139c20917aa037c3b78089087e018c8548359073e010c1a6892303de3a24a63827f0a463d4c239838104e63d2c22482470216028436487a084e71dbc1cf8bd501be010c04490a906b208241a683a5087e3a24a63892304fe148c7a984730ce6147c1c083fd089a07bc03186951b1e40fc214819304e63b7c01289e5143e14943a085df114e4a6c023897d0a7614243c8824526761adc32686c90e1e18bc52388248a4b1ca445f87ab12f911ce1a694c712463a240f783a513b24d743a2939d038a17f445384731a9a0a4c9bf80210a4a25f2291c1ef0cfe2764aad806c84130e7c06f876f008602245ea834d074a133c53e8209124607bc33f827f13b2400403644d5a7a62b6a104c131073e2f5406f876f00860224854834d074a428434a8ff509be10fc0318d8f0a3e2f241048a7514e629c46c18acb1a0254445c78f431aaa0c240118391025612c6287865484132f2428f839f17aa037c3b78043011242a41ac834d074a428434a8ff509aa137c21f80631b1e200c10481c903d214b43928f4b0a72248412389572b56272c54480310c3a2bfc3b2420997aa1dbc0218ff50112037c21f90a9073e0d341d2869500c642841ac8bc90962148c28f84d509be363c401811708ea22ac2268b6b1aaa239c347841b083a2b7443e8107020a00c400f8f4b149e05b449090d3041203c2291c51f10060e7c299853125ba1c940e488ab089a355443e8adb1e96091c06644b19792147c258839f17aa037c3b78043011242a41a683a521421a547fa84df087e018c6c78803022e11d41fe84a511de2dac4518acf15922b4c1c8846508ce20b45448d831a02397432a89210a6640dc73286d905bd12c61cf8bd501be1dbc0218089069a0e94850843f00c61a5440184b107fa23bc5678ac915a6360c6808e5d0a46147c5e48d55089a0e44695865503922602291c39f17aa037c3b7804301120d341d2903314f912c61cf8bd501be1dbc044834d096612ac0e481e3089a04c4850851f179225f46aa87ab25fe) (ReplayFast.packedGroup 6 0xe7c0a481ef0d1236dc92181c1038606e4b28873d0bfe0adc7fa897d102e1ec424f960d00da09e40b08f5315b61b245b1808d1dbd0ade025876f01be2f541cf82b68373012c3b7814901be0e7c5ea81bf00c620dc0dc88171fea0ade037897c8373052428f81bf00c6012c854835900861dbc06f8bd5073e23b47248ac910aa34044be8b6300de3b7c7fa80d90a59052628f81bf00c620dc3b780df00960144854835900862f541cf90a1056e1a0c8838ff512fa205c3d886630372052447680d91c922b2442a8d010a5a2d8c76f41498d860c7435b814923790ade850851f037e018c41b90a90ede045c5ea84751ea61844369893d0c6257041b98e4511e2364c27441bf80862f54a35806b00d2012c06f897d0f6206fa0ecd0a906b224841238fdd1c2d06fe0878bd5037e01ac06f876f0086012c028839f2536128c47f41bf808623da04ac91b292252cc2ff8d108097012c04a90a117aa010c48d88f682bb0c742bc9369042a1acc0df8ac4812b25f40258695106e010c3b78bd50e3217b40ec8f5314ba025447f8d1102ba248410785790ff208545ec86b282bb3b7c3e9885702ba029c5308ebc812b1c64025804303b23d4c52e8edf106e1a542f6897d0ede2f5414f8921014e0a1ca56879501290a7e41b86eb16c62b8472e8adb13e22b746c1845f0d2a17b485483591b1e045c23a820f11fe147c1fe91470c321bcc009872520620f842b3829f149d076641b869503b209ce37586130d7e38cc53a8a7314e2291c51a8d010c5e1a9c70b89050a4a137426985bf1f7107664be804b0086037c5ea81d90096189441b871912fa1a5402180df12420a1c3488ff51cc600bc52e88ff29762b6c76f83fd271608520ecc6250e32297418e860d11fe344421e85790b5e4da45fb94010a05052e2bf810a80ef19fc891404ba152010c3b780df17aa13540258855050e25f402d8ff500c620dc40b805b00ee1fec14e88cf0a3e052c2968edf038f117c2e3405b8f4a016a03bc793177e016e3fc8775019652ea025c4d500c61a5441b90a91b1e010c3b780df17aa0e7c02d804b0f262efc4be807701963d4c36e86c90db6008c0ec8447038e241a0ecc0df0ede010c0658f5300c642a46c78bd5073e2b6c57080251dbe163c03c89210dca1c1c28f89371849071e03186c90dba20dc6c7826108ea113422f846508ce3b7c0e386e5120a2b6c56f8acb1ce644343e7858f014e223a065c67f0c7e032c55041c783de363c1b880790d921b3c7a98023025619fc33c85b116fe1cf203cc27326e21aca03bc97d0f2607bc031839f215a207c5678ad11592360c7398d01120a241c64b86e5089a0e4476f8077111e0c8c2d588a3095214e403484c880ef177c29b873d070219cc329851e8097016c3b78bd509aa07bc0318695106e42a41ac8d8f0086037c1cf80790096106c856881f1daa2b3c5648ed305a2276c6c18d010bbe111c1be8905120e325c37283911dbe1cf433f83810ce63d4c4e5851f0d92032458d858f034e1d3c490404b8ede2f5403190a90086037c1cf804b15b62b7c0128e731dbe01dc44580a70b1e0adc36487dc80ef018c854804b15b6009476f8adf1ce62a5c56e89e70ede2f540f7804301be0e7c2ef85e30bd2071c17b86c91ea619fc84d873d00ee029c15b8ae480ef1b9433f8d8f00fe26540188025146a07bc1ac826108ea223419187cf03b201dc23282f90e1a0e7428f80f70c32041492593c502ae037435781f712ed0bde6c7803514621c6403190a906b2010c3b780df04c22f5423a839f0b1e0b8449080a720ee4e1c2b687cf05ee1faa0e3c26108ea107436781c70b31012e3b78bd503de018c8548d8f0086037c1cf927f120a241c64b86e5089a3b7c1b8804b0bbe111c39e80230cfe1b747a9404b889a0dc46c7811704c211d418c804a86e307bc2c586db273a3d4cb068ae4863310743678ed3038f163c053404b8f9e0ec40118891129e2aac0258a2080f3016c3b78bd509aa07bc38c80630d2a20dc85483591b1e010c06f826108ea3fd44be881700f23b4c445837306e2106c20e8aab15522a9c7398a89038e03346808b77238a137c461874b120a241c18b80310d320e444ae816c80f3018c40b87190d2a363c2ef85e30bd201e42cc841d0816008c76f844715ba2b6c18c8d83019a29f45dd8531048e19fc51785f30e7a3cc4386851e888f49fc4828447120d16664778ed51592340493f89070676119c497407980c6205c20d90ad04422b2439c8d0114fa241433f8f6880b713540318695106e42a41ac8d8f0ede037c1308bd508ea16f42f185e900f23fd4530881711da4a945678ad108ca119c54489db1ce601f4078888d13aa0cdc02d841b05a2258c1be84cf14fa02fc7504079906e018c85480430ede037c5ea839f0b323c8403c89208b3320dc2cc85fa80f31d4c03c45fb8bd2178c85480631b863b7c3b78bd50e32010c06f826108ea0e7c2c78921014e396c79092a5159e2b44372839108ca119c6c18e731536038c03e86b1146227542fd9387066e0b240e787ea8bf714dc58d86530ada17de46187e68b7b42a40318dc31dbe1dbc5ea84d503de1a5441b804301be0e7c0848793177e1e544be80791242029c72d8f21254a2b44372844d1ce6223c19184a9085216ac29c84c98d66132440245ab8456094c149407992fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158c05382470716249447d90a108b2363c1fe843109062c4476f81d50a8a142a11ed21912524284098851f1c0a11f409293ab0962210c6a088f52b9603a4920864323da00849a2823d2ad112c64908929214204c428f8d8b15b627c456e8d8313ce381423e80e9179211640928ff51b1e0e2c6b5957511fe2f1c76f858b094a0ff489786951d920f844be8d3503fe0a843118588824b04948928831160a2b0c21890250252296c2dd41259242049441b892908b2460456e8ae313ce2524258949508fa132428f926f169e2f1a264d07f0cce03ac31d8d1f27a112c6494838b21422d3c4928edf11f60ff4812903b147a11f2092c83b024912ae22992a6895316d431f44a589ee33aa227c57501050e2e1cf83a91a4e03a49ff95cb094a190c83889290a3e3b7c254844f07164a9ca0d8214895303dc1c5c39f07521294251949527fe03a44948bc91b0e2b6c4f88edf20aa0ff48128ec9029a190c278838b045204ca252c43120a9128e1d38928822b004c21d811511fd127e38084b0891b07bc33f89d8835b06c40d641d183a21f1223cc42d2256085435b85a527e910b631f86430e56169435943eb9cc613f4a3540d5815203521d8c06d0c7e066447f42bb9dbe2f1c991429f9f0e0242107cbc7139506fe6da83b1087e10b46da883707623fd40df83ed0d2a2efc10789211cee2f2421b85a5203d083e03580692bca326c215815c837f10fc6da806907d6248451d95e51936083c252842b0a3e2c0476f81bf0f660aec14f443f88764aba1f5c3eb07da1a5221ec837091a4b4a1f5cdb5106e0ec429783eb203e133c2d284fd086e3fd45df8b5687d736d41d88bc9085a0fac7fa442d908a13f47318a5d16010fae41b87951cee20da1d8c91b03de01da1cec4ed1a750e46371807f14cd0e0647b88fb05e21acc35b8cd52c290dd6212838d07120ed42164373814e248434a8ff51ea629f460f84e0831f17f47cc8cdf031e174c3a042eb88be2d8c7ef8add0e92279c7d990030496027a15bc0211f32337c0348582849b03ac8af87a51a1213f427a806d0106094c17541e3925a1fea0c2d3ad010505862bc87fe822b0e7c042905501220eac23e40df8d924ada066c68d1931012e212831d008717cc0858734807b2154143852d12f9004e06f8bd50096010c3b78161009600f4009804590ce25f2009c03d10aa004c0988185179200ec06f8bd500960d34854876f1242029c4be92ff120a2b6c5658a970fce158c022891900c605244778edf07fa0ada022c1e31a5607140de86bc807b004c09881850096010c3b7811701be2f5401e892112fa029c850851f069a42a41ac84750f561f7c45d80630bbe4c347a980451fea14442ce40458a3e0d648508d8f12ae272c30e8bc90d2a360c69a8a8906ea137c02286550a1e14cc3b280cd04322b6c0b68f3b022901161c881071aaa2dac570841b083a397457d403d8096010c06f824d17a9004e02580430ede037c5ea81610096037c1b9803d0f6e004a01ec043030a2f5434a88c302622f24850851f009642a46c7876f01be21544828add15b6360c56586511a6a25f40828867124201143a7923912023d0c01e401380962f5402180df247624640318185069a22ec8828695118604c45e490a10076147c8548d8f0ff224843a7874d12ae360c3288013013e1acc10a82f50b9a2df21b9c04b0086037c5ea8ff5048e24b4126c97d041b3afc3fc41b9927a46da0c2cbd50096037c0218923030a2c644be418597aa012c1cf80df0ede0b0c0f7803b1d12205403190a900ea4e7476f802515b651ec226892300864afc42a831f121e46f437281bd0e7e024c3a086bd0702227c2b194bb030a24b43ba8ff4830b215402590a906b2272c54c897d10ce248405387e680eb248ca0b87a1021500ee06f8bd500961dbc1cf803b00c601d40f781b9058501d64be813117922f5406f876f0086012c01d8063008a147c30c90a906b21f7c126885526463b7a022c06312322e041a682470f6e29a44be8e6110123dbc0228ba721d100ee0988bd5009621fc854876f022e11d41b98edf073a083485086c30a3e1be430c8d8f030a360c3798bab15b62b845658a3500764f4c72e8f43205a01d44108674841b012c021876f01be2f541cf82c31d1208341f5810b27b6091a1cec3731dbe2f5406f876f21520d6402581310a3e18641a6811708ea272c4be87ab030a3a2408d810a830b2b7428f86f921421b0c79d818486e704c428f90a906e31be419ec0251f9d0c662c087f885ef08843b242d1aab2322490642b788d629120dcc8151d110586045897c8293009499e404b837e018c025852f21520d646c7876f01be2f541cf8149014e0a1c0b08ff512fa091c467851f03723d4c0ec90a11bfe0cf456d41d98d0609e446787b100a207bc21f8db683731dbc06f804b037e05844be88cf0a3e1ec40a48247014e2484031883700a242a41ac8bd5073e1de4142930d03b2272c85086e5159e07bc34484ab0e7e2e0c921849f0ded05860a480a7124206fc03188370ede037c025805117aa0e7c5f487bd153e3d4c0dc8f211c2e1b4c56d90a1159607bc344847902622e0c921806d273a11ac0b0414982921b94025876f01be2f544be88cf0a3e2f2437c8db728361ada0dcc97d119e01bc5e44149826206fc03188370ede037c025805117aa) (ReplayFast.packedGroup 6 0x191c04e801301a9027604e81470cd20494854892901ba3b7c1ff84530c7e02fc05c86e5093902e619284ed0cd218fc2458b070d6e0534a3e80b910ee058c82782b51025051e09290a91252037476f83ff08a6001c850809d1792147c5b9901515ba11f44ed8683024a42a44948edf07fe18fc05f847e81db16041ce40dd8262001c8508ff5024a42a4494809d0a3e2f2406e8a83028e249430c882b1c0a4f2423e892d0d0643b495d89ac81bb0274123812521520e0428f80dd0c32001c5e493c912510376571894915c239740038bc92142049485489291b1e189447482e308fa0ebc0eb81df089a3dec07680dc8703001c1b3cbc9026d037620880dc85c71a0c1f6863f2736039c25241df828e04940ef939b086a13dc1f6864322564b3c1ef41df894a05d60b483f4828f2a0c492882b11fe0c149cd40d58dd624a476f845321520ffc7c08367266a2b7456d8ae30a0e279c2628949014a035422885da827341c434e409d8262027209bcbad12110376390912d0721027606e8175013a04940038137105624a4854851f1fea3b7c5e4835b07fe114c5b9924b15b639a40f1413782ea0374092814681bb077c0ba809d000e049494b882b11fe03742228eab05c60bb41c086430c7616d409b8139196a227414d868483bf05d404e8007024a122c2da892921523fd476f8bc907fe114c5b9897d15b616244f88d411722039c0a684d482eb02740ef882b11fe0ff49cd8435060a10b405f864320e205d44be442d800e42840928367925211fc71f89d6860b15e4104821483bf049400389292152147c1238bc903be001c7fa809d02aa35041b341bb8f560666129879082ab05a404086430c76039c2da409d82aa2efc0038925013a23ec47b8803193605dc06e81990326190c83885351b1e24a434a88370a3e3b7c850845316e617b44738adf15c22cdc7398e5d0d82235204ec12501390556003892515062efc34a88371fea24848508bc91ced051e49490a90a3e3b7c123835b037504760b48d1e81bb06640c980678c8641c410a400780ce19fc00380dd122e18143a281eb1a8233ca06ec131028e04948548929000e019c33f93cf023a02fc0738edf2bca18a41ff82e308fe4dcc06e89d6828f049485483590a3e20dc5d68929000e019c33f801312420a1c8c08cf515ba279c6ee81051a0624848c08adb1a262a5c6c78ff5253e337417f812f83fe1cea08ec3ed096e50d2003c0070b36019a06ecd0110aa1992003c0670cfe04940098929175a42a40aa811d1dbe037428f8007203e039caf28c9b088a3ad4171838121361fec9ed87ff10aa160c27f904e81bb0494854892900ce2eb4009867f02aa047476f812f024a449475a883121360ffc1ac867f00264f3c1d880bf01ba0ad43fd885516ce1992097d0a91dbe0ffc1ac867f279e18ec05f907106f21a749a689d6823b19fc315812f0a3e001c80f811d01ce03740a38500825f24a433f812500260474541867f0c5642a41ac8d8f022e18947fa8abd2bca326c1fe939b025e46ec37c924b15ba2b8c283874913b6252408287f706f20604241415586b220dc6c78921050e460467a8add15b62b8c4ed8949085a122c76f903507fe413c00291a9060a055439d442d906e24848c08add1512029c216901f023a133c5df8eb11fe910b641b892123022b744f3839715b6029c28f8d13023a20dc8c08adf1ce62b744f38a890d2a2efc7fa83f710b609ec04f4381a0e21ffa0e5c70720ea1aca0a3c2bf028d04be2bc842d245e037208ec63b0a5613f43b6943480cf047433d8067122e181467d8d4e80cf0474092801312522eb441b88a921520d6423e867b24de27944f38d4515ba4604490863f017e019c097837880cf44ac033819908664b3c4d64067abca3e4403389ac823b049408e89172722072c494847d2152147c0e8810121c20e020e5c667125504765d68131024a42a41ac883708fa1a54494851f1ed604044f289e913d6279c9538d4513e2288c5058a0115ba127c8c08921023a449441883fd08f23b7c1f08e811cd9047609290a906b220dc34a89291b1e004c5df8ff509620ff424183790396047426f85408963049485489292bca23ec27884b11dbe02fc1ff847e89e3082c0b4907127ea1ada26ec19903261356040864288f34e6c23c8cd5201e413410a44c9860233720e8c47d1dbe2fc428f41cb8902120c0e581d08917122c31f4081842a020435b44a58a36201a245c69d0bc218ea11ec57b10d107c637281ce83ab16ec0364125894a525411e84a5024a19ec25e81d50882110c31441d5abca03ac1c6838904520f42092c47d047a48542528bad03aa049425880eb2bca326c2189025025207c428f8101254e15e434e41f18cce18ec2dd90710ff2233c245953b03e2173a258d07f0a3e0404953863f0c861cac83886b2894b075411e838b924a48520eac23d0fa624a41c58ef510562eb425880e9214235acaba88ff000e2f1c76f84a507fa147c5e490890f662b7456d8ae115c604144f38d8313e239744a483951d920f84241848103fe075416482a519dd12c611e8ef5214224a423e8e05115108f649081251fea24a422c823d106e460415c8add13ce360c25894950ac611f4098851f24de231c5a286e50df21aca258c23d050e04947fa8837124224a422c918115b62a5c57189490572)) (q (ReplayFast.packedGroup 6 0xe3c17582ef0df60e7c598847c871f10c428f8bcf064b577c68e847c85df05dc37c86111b1e0f4c175845d0df611f4072919d020e084c1cb88c50ec90bae42f885d061603c44c8816109c61b1c89d88790c690b665d691ba841f363c5438d45171a2e74187876704e9081e2bc85ae83bf10c46b595e5107205a419295791ea21c248de41258262049400389291ea60a1c123851f1dbe1844736820f15b904960988125000e24847a982470a3e42a408f8add106e2eb48c0412592fa35ac01d8007125220dc1438ff5048e2eb428f8f530c2224846c784310a5e460494f82b915ba2b6c0488d8313962a5c0928cdd08fa081408091a51fae194a0b0ca39072104963d883bb292e01441c39403107e0bbc06d88770a3213ac5b4403b807625f202ccbad120d00ee467812500b224a40038bad1ea61a5428f8611106220dc01d964b0f261e945808091242a0cd40a791bb11ce4a9c56e8adf15c603dc5238e731292058431980bf224a0ff4242848102320e7c39b847c82c3024419a85311d2222441d38884829f3b7c47f957507fa058414e92328077184441882d923761be44738add15be1f042868a471ce635ac0a78e1b0d8e42a48dd8ae312922b746c189e713b64a9c37c8d8f00760d649e491f7020e464c10188d8829f20c426785330a62445c7318abf01221fec19a95b880b325f44678058814b1d243a58613148627f44eb8633075e464c0144059975a25f40038f530d2a147c3088ff517762efc41b89291b1e04940ef8edf00ca01648dd84ab0df2239c56e814f0a1a2a245238633075e029410390a919fa0fb2103cedf0a3e3d4c255861123762b745238633014a02fc7fa83af15c6252454488e70a1a485417588ff07fa46ec56d89f11dbe363c5e3924b020e081a175c369100623d43b18b770e96084c247802b071e0e7c8c84059800e049434a88371ea62efc5dd8ff50a3e077c76f82eb215200145cc83e51032206c00386951ea6147c0ef8edf125242a41ff835b0c22363c38c88e914960164068873301410f9600386951ea6147c0ef8edf21520d6c3088d0b1732016600386951ea6147c0ef8edf125242a41ff835b0c22292c06887490e963b7c85483ff0c2201946c78013128211243078a851486287409a8e1b00b2258a175c0070d2a20dc7a98bbf17763fd428f81df1dbe24a490a82eb07fa23d4812844308820c742bc8161070254d414e8855237a39b43858adb0d7a27c40a683e485d7001c34a88371ea62efc5dd8ff50a3e077c38c88e911fe5794401817708663b7c048825712520cd43088065178e128c2048d0b0e961d24175809f0e06400c18589e513d229047968e73088a1b82219c2610c22019476f8929178e342c3a58449150a27f45bb82130866529c1d4919088931d243a58edf1a0232845e98bb10222027c4d98c45267510ce130817706d2084c0158223294e17a44d4847d1d7a4fac18541df8c22363c0ef90a907be46ec37c88e715ba1f042868a89148e360c67e8633075e43541f6c13512c5077e308843107da46ec56e8a89148e18cc05f88ff03be0e321f6c43107da57943858709086511162f4859f11250f7e1ef90ed07da0e043858709086a10ce0b48edc87bf21cc43883df085b1c2c8de44118f5e22421f6c3df21da0c921efc87310e20ec68de816f0d6d0e462fa8390875f184c27190e4872317bc3e288928703326c22443258d6615e42c0939b00da20140b48f9082d70afc0b542d9906221bc47f853f0af24e6a0c8caa510c904964908131024a0b6441b8857000e24a405386951dbe3d4c28f8e6d0c222b7c0328e7303220bb6a0980908323147c4be87a510ae24a476f8e6d15ba279c0038f53178e06449378c8522be11f42d689fa85b304940038bbf106e24a40538edf1ea62eec7fa84531d622a146809180824b04c409242a58e0e1aca0efc80304262dda092c007024a029c490851f106e3d4c34a861100ca06463088857215224a46c78013175a241c1ac8add15b62b7c5718d13148e276c4f38d83099639cc4a4914d2326115c6ee88d9013e453c78d888e824b04949cb8007086224a434a851f106e0a1c0ef87930f364acc4be80910a8e457c0138d1f0322375a0efc97d0d2a3d4c308892100ca029c6c7939703be47ac37c933f15ba34043e085530122360c2d087c50a8e03fe07f847c83bf029c2188d6b023a211c7748d29280211345928090823b04746b54125800e04920d8ce172302215c2db81b1099104965df89291fea029c4908695048e147c41b8f5314fa373c14383f70c222d5c5c98a8d150e24c438181891a1e2aa4469409dab6a03bc6eb4007813a2a7c00390a1024a42a4494809d054a20c480d892505b23b7c1ad83ff08a6077c68b8adb13e20f8414e87ff0ff64f6c44e84890eea13f42c141df85b2001c04e82a5203624940ef897c85b3001c04e82a505b2406a152c97d119e24a41768edf08a6049485483ff06b6248400390a1013a147c5e48d55167a2b7456d8ae108fa360c4f88e5d17220f840a682a105520a940408a7e85db001c04e939705b3249416c897c85c70d7457e42d9813a20ec16c41df8f3e20ec24481d314d6065447f8b6505da13740c983b12426219c35b865907ae1e420a3c23512e503763a4873a81ab17442c140b9903237d204ec0dd000e049431290a1028e) (ReplayFast.packedGroup 6 0x1afc09f408d919e064c0cb8ae312922b8472e8add1b06279c4ed81291fea001c7a98837002e4284494804d0a3e47cc8fa808d175a057c0ce86112152363c00983592792464c2cb408d809a24a4046844d08a6050c76f408d802e01340038f530252004c0c9819715c6252456e90a91fea20dc850892901ba0cb4240848707fa0ffc0e481d71dbe11f4876808d0701054e0268017124a406c0a9419782a624140c9c0170e2504fe4678f530c2642843758adb146a1a9c4cb8add148e2f845708e5d1b062b7c6c7851f0f820ebc09f92571e621c8431786e921861f147f285951fae272c22d820082eb47ac1f141539fea20dc00b885f0252244409b8add12fa42a40038f53106e233c06ec9e70a3e184467e80dc826f005c4888136828743b41c0843502e904a60268017071501364be88cf009a2b8472e8adf1ce62b746c189db148e2b6c0948753002e248414380a7000e3d4c41b90a11252363c28f8bc90c22469c8fa91f30c9e050c0a98611152e363c702810509963f5c3f388c50e9a069c0b687d1026a2a4c018863312ea1e7481080d282a72b8472e8adf1ce617b4032888f07721c920a1cd8f20ae216c44586f3054504a600b8921050e029c0038f53106e42841238ff50d22013456e8adb1b062a5c3f387e9119e3d4c8508d8f0a3e2f2430891a70c9e28dc05782051fad01361438058807710c447c401780763bd401d891719f225f47fa824712422eb40038f53125200ec02683e3178e3b7c3088a37139223244e689e513ae27d45198017243242a400983ff1bba4b048348acd17720f848d490f1054e461c4c940178c222f1c76f8d8f0df20aec3a1886110c60f6c15087e5002e1abc36581530f7504963d588ca81ff0e7c009937b0945023ea8186b6809b4e4401dc97d119e013401d808f00260ea465e84a2811f01343a9803b0e32001c49488371ea6147c5d6808f1dbe2f1c07f8921024a46ec8ba8add15b6276c4f8812921520ffc0028e9b240e0f82094c9ab0f4625f2092c04d1062001c7a98929007623fc1fe811d204a42a458089410f7a11f477c8b650d12014409481970326050c35b80f721c104762ff84f9040d03fe3088d8f2302047456e8adb15c642a44f39077099625246fd8def020e041423e8135197a266c66b8090811f023c07f897c811f0f4c5d680071ea620dc4948d8f009a00ec38c88e9014e2484143918115ba2b6c57189e71b0628d454b8949023a42a404786f90e863e1423e8cbd01220cd48a88481090e108c16687e90fd623142b491751616226a08ed18115c625243088adb09962b744f389db06b2115c6ee92c11ed6344c00a8105026a08d44cd89b5041e076c745824e81ff0134418803b1a8613e448f408f886204746b583f52af2375c4228d391ce200842c286bc809b01344be407b973a0c3a026c8cf024a00ec03d804d073e24a4003801307520e9c0b0868900a2326c4be87b1011e1fec3ff8dc70aba4f6c1a9408f811e0a6414d823307ad013641b807b01fe147c0038f530c223fd401d852f0e3224a476f8e6d15c6252456f8e7315ba279c4dd84531b1e2f1c67a89cb286249bc1018749020a0c3c4a7899d009a083c39d8797066a387c3ad8276841f0cb422a91512bf103fe28f8ff5106e01ec092803b10aa217442f897d01fe2b741078b9921520e7c4f380071ea6184476f8929178e0ea41d38161139601443d893730e961d24047809f0532091499d420f8a3e001c7a986111fea053e4f38bc7139650c43a582ea81ff049442a89291dbe114c01d91bb029e2e6485480ff02c30ea4af083a6829f20dc42f885d12522f4c078899b0222254476f830b08a6001c7a986111fea363c092803b0a5e1c64192814f13fa026c444848722a2100402781db09c62e1418791fe829f20dc42f885d12522f4c0788edf08a646ec1858855000e3d4c3088d8f007614bc38c820f04c20cd458080ff029e05dc401832514862a9c0b0914f1d210c965e38edf19421a1c4e4943105d71d2404f420f9dbe114c3088d8f041e2a1452189fd135218448a685f50802017c27187630c661dac3a5830f0192088a107cbc7089227220efd5f9090d047e101824e81ff326c1c0806b2ae901ee03d897c814b3d4c28f861101fd01ee28f82eb03be0c9456e8d012152001c7a98ff51252049401d871907be2e6403d811f118a1d545d680a480f73d4c28f861115b62e345cc86f915ba279c41b820f00f6037630889291b1e2eb46ee91f711ba4f2408280dc841f2b744f3851f1252115c2978d8f125220dc56f8e7315c625241c7851f15ba279c56d8f530c22083a1c7c45b065a4544446881b05dd083e5c68929025601f410789b5043e093c9604325824a47ac1ef897c85df2dbc20841df85d63fd449481251b2e2b7456f89e71b0639cc28f81df0df210c441b89291ad6200c765832501210bae0038f530a3e18447fa88371252363c1e9812500761c6442f897d07be1be416c8add13b60bbc8548cfd17320bac04d811f118a1d243ab8e31173a1cea175c51f15ba42a44f3892908ae42a456f8e7315b628d456e89db148e147c37c88371ea618444948d8f0a5e0bac20980d108fd0bbe01d81250a3e20dc4be83df05b22b7c7398adb146a2b746c189e7148e2a2437c80071ea618447fa89291b1e0f4c2978719086235acaf2880302ee))) (q (q (ReplayFast.packedGroup 6 0x14bc0988bc921423fd428f8d8f00063d4c30880b321463e14327810508fa006c854801306b202e41038edf1b32117c7ef8add15b61d2c3a4830f13ce27c40b689b125d2264c0f882ff175d02e66c7883700061afc05c89cb1fbe297c56e8edf0856459a05ccfe5061e1a9c90e8524816704c47a98bc92142147c41b8a511b062b746cc8edf0252081a04ac13100ee2f248508ff5106e2efc34a80951cee248204ac695177e01dc8508ff50262147c6c78837000602cc08b8095037e0c9468880130172081c47f95e51dbe200c1de80e71b321ecc1fb864315ba041c08284cf151204e409540b9822e0c948548359214220dc34a85ed02622efc5e4851f000611d430c80650172068c51b8a5114e6451c2b341a3906e04c428f8bbf21421a542f6832521520d6405c861900ca000c7fa874b0e92027c953828f03460c9c47f40b988ca217c1e482f919e9025685088370d2a17b40988bbf17923fd428f8d8f04c23d4c53e80950c2209cc08282071dbe36647ef8add0b723a1c4a6959c816701dc059803f000502ce34a81310a3e11f40808095177e42847fa90a9002602cc8dc80b914a1025685081310a3e20dc7a982732146081c6c193611dbd01de0d680770d12025203bc1ad040642a41ac81310a3e2efc0eb80a7048e0aec33f807685773fd47a98a7d2a5d06b61018013000642a448d8ff50262147c0eb80a71242091c143801d008a186437c8d670575007628f847d02020d647a980cf0c2228dc464924f003a29444f081ad08be17048eb8379059a0c021c5c6f916450bde08584ae82ef1eac4d2846d198a09143b4821308f504667fa90a1106e1a5408c8df9086e2aa42b18a97177904667fa88370d2a2efc73b40f99602081c1398695071625f205cca351a8a2a1c85086eb106e17b41ac8d8f01f2230c310861f017205dc76f8b6312162b8472e87250e3e046434d837906f6475c16b8b3882ef0d648508837000610ac52e95e5100605dc1d782f709b103e685086eb06b220dc6c78d45146a28dc1d88edf121633c407c85b9061e17d41d743b186b2428441b8d8f000611d447483d308562974af2880302ee0ebc4fb830f074e2c5c02f8420875f149456e8adf13ce39cc07e830b1bf10e9e1878023018608841bd43a3800610ac68f81e902d2066a1cfc4f502cd02ce10380030cfa02cc1c8c8cf0b690e3e00183b72296211452e405d9fc61c7c39087b900ba0b2a1c5c8310f46135c6a18ef910e213e42778abf0b061ffa1c0c0030876497c5ad849507ea05a468f8a5c86c320c400183eb0cf90d4e284910a8683000c21d80eb2bc90cb621f8002864b000c01f867c85d7326c52e42d5800610ac1a042cf8e2209da094c6bf1e7614944c88128854f184c35f92628543460442b844d09f6337214dc00308563bac0018c99276203bc56c4299843e41646b18ecc85234ba4801836108be2be213bc90d076108d608892b1230d083e35986b70a4e2d62103c003085623fcaf2820b0afe1fd40859154834f18740d34205800610ac7d695e522aa0fd42b9839d02c904e61878762816718ec09c863e812b000c04a91db016501de001891b03de02cc03b858c8407000c48d8dca80df0f0403742019142000a0f1c1e30c6507c6002811f25d1078e4b180c90b71076e70b81f11779075e8ed800283a7184c7a74197820a47020c9ce1723021b9422686b328b6591a0a9cdbf000503767148e02809b0e8c00140458006246c6b391db11ee36fc47d82f12c8e344434e9350803b59543f440178a12155a00ac3d116a9001e4df876480070074001804d002e001c49490a11ea61bac35f92990c262b6c51a86a70ac6011486f4003803a0054026882b002e001c0a980dd2152004c4948edf07fe000c3db8ead2c963be43ba8e59042613bc48e8e9b02ce275c35b8d01236504de1208555165903764159215135603745a940159fea001c7a98929009a007441587d3175a04dc854801306b2064c0a98edf07fe242416a8add15b62b8c14e89db13e225240f18e41002a464c76491a52c89054e026801d10560c1400e804d105608240a9878b291234e20c9c0171221054e41582090d6d050e3728826826f04dc4be413f918e466c0f04137809a0074415886721be03762bc9574815f1b448fd401d9252013400e883b0ea6005c09b8add13b602bc76f8bc701ba42a4009908d07fe0ddc10982ce81bb24840038f53026e2b740578bc720ee3b7c00e804d15c625246c189e7148e2eb400b89291b1e20ec1b48d7b0122128c4be938f1bf6398446784cf0a3e2f248a68d1d0c22041406e40af803a013409b8add13b62b6c0038f53027e42a4009835912fa02bc3528a36827f0074026883b1ad504a63098d07025102be41d81d3042638446ad401d92fa001c7a986a50326091c4908017003a233c7fa80071ea6005c85081430a3e3fd40038f531252361c56e8adb1512360c4e58a97163e142400b90a1000e3d4c85180af1b1e01345e38f8506c610c423e813f0122138434a8fd70f521fb43f3829d10aa48dc148941d0f21050e8548929175a004c1ac8a37139227fc56d8a4313ae464c7e5895a827f0eec9de408d8e8e20440464129946a18c443c899681bb04d472a8632811b08743b2404d92fa005c02689252036065c7fa8153000e3d4c41b8017214224a402687d3011a) (ReplayFast.packedGroup 6 0x104048403f8c0a00fa020c00300c6363c5ae8bad12aa24a200bc0130006091c0538f530a3e18448548ff500c6363c00e801714fa010404883590f8e028449486c9124607bc1a683c11d12244c03a88a3273a05dc76f40418d2a091c0538f530c223fd43cc8f86802f000c28f861100c6363c344801700a206cc3e380411251005e00186050f52147c30880631b1e024410f83590f8e26944948cc51b4a1da437284cf002e3a7a01fc6890f52219c02891df0ac214646e38ed90a090076467801c80671acc2c08804803b000c00980631fea42a47a9847d0a3e4a044948923003a219c0198091069a1eac58c91dd117e3d2c53e85fd03da00eca618ede807710a417b403380060d64031821f1a0a251c34a86c9005d00761ac8f530a3e184423e8ff5014e2484123801d146e493c481924c805f248c43387a90c0a3b6c98a8b35068a01b40f688950f4210b2007c6dd0059000e001800f1b7e003c0268003001e246c019802f23b6359c04890a91fea28ec76f821f06b600fc41b80451cd6278c5428a8f0c32340454a89e10a3e41fc1438bbd017e3374350837d07aa243a017c003001e476c01f8ff51ea642a40198bcf048e20dc0198091124239ac5428a95014e003c5de8563005e184430982a50a3d00be019829e801f003c017803b1a4e4284196847d00d22f243758143086e0d04aba8581171101a6007802f000600ec3458edf16c62b744f3803312fa117c0488bc70756330c1f1403b801e00bc693800f005e000c21d8033007600fc41b8bcf1a6623fc05389211fea091c42b92af023211f403489210066024476f848b0b2619a428f406990ae02540c9821315b635d454b849509f61fa201dc921214200bc001800f08761bac01f88371c2e4abc56e847d1b060ccc454402f8006003c21d802f224a003c0178f53214200cc0488003014e248401d8edf007e20dc8288adf1ce638244be86950f4650cc08788cf00d2147c5e491330c22519423e403b924200bc7a990a1001e497c03b88370076053404e838f0701027635f86eb132e487470b403b800610ec694883f092a35d2017c97d119e2f240078f53005e000c01d8edf00661de44be8bc1012211f446794650a3d00ee0178207001e000c017843b1ea6428435f8613054e290c66880030dd63d4c35f83751b1a05341db8997053628d42268ff2805f091c49080a71fea3d4c85080330122363c007803f106e2f3c143802f00762f1c76f845f295a414415c85e50bd62b7456d8e1320ee469410b88da807700cc5e78003087602541098b61070e0e340778d29092a4e9c04e803a812b384c3b295bb054100be01f88371ea6428401980910006003c21d86bf0dd6385c2a98b5715b60cc42718a9726521fc2007c0330006003c0178b81106203e4580402f801e025485080330122029c490803f106e0a1c0178adf1ce63824599400f812a1894854835900660244009800308ea3fd40598b81106e2f3c0988b010a3e081c30c87bf017203e440187490e962f2428f90a11b1e03cc297800e81f3100c001400f8e921d2c0078525141e0c3c0cb8a511b062a1c53a8298801f2b745708a891b0639740cb800f053103ce28f8619179242846c786950bda019404f91c1254e0a3c6c186e708ce0b2c53a91468173000c2158de91f0d02ce854803301223fd410f90a1014e2484123803f106e2f3c70992d3115102560598f53214200cc0018095170203e441b409580661a1449080a7016642a485080330122004c03b88370262147ca08897d0d2a1e8c04a40778006246441d807681673fd47a990a9214200cc0488d8f000602cc5c08131106e147c5e48b0108de11f405c82d505d502e630883590d7e09cc3e48b7901723cba059cf53215200cc009803f1242091c05380911fea087c1ac90a11b1e20dc5e782870f7e278c7358e13208e3cec48286170c2a2a3c55486f504ea27847f491d701a20bca03bcf15000500ce019803f9b6a000a019c03f0262000c03b8033124225f410087a52152004c6df809586b2147c7a986110ea6363c41b90a117924b4c8d38add15b634044cf8107020a040483b89f109961f2c35f86d10daa11f405f84071dbe0e8c2f8403380ee3d4c01f87530262147c41b800311d200cc41890a1179225f43d28e631d5a02cc8518f8501ee11f40798695176a09cc1034077807e04c4001847506c22a7c0538921050e25f410090a900260d6403b81530a3e1be430c8695106e428496985ed2032019456e8adf15c204044f38d831ce6397444791471e36159a03bc03f02620d844908a9f0d2a25f410080130f4a0a1c0538837000601141f590a1005e347c2f68add15be05544f38e731dbe122c974888f0b6a091419183c101ce0e84149403f92fa3fd403b80950252029c490824703461ec429790a10262147c41b8003050e4b4c56e8adb1512279c6c18a97177a1fa401f83c100a206fc34182790cd601b426783471dda1da201fc1311792147c6c7800308fa04047018fa50c3a3f5c01f811503fe4ad485441a38262147c0018f530c22428441b91a7087a0404854801b08f904a604a87b100ee4284001812903460f0402881bf0d0609e464d806d2be20a5c3c7855e83474284098851f000611f408081a3040e04543d98ede834704c428f9019254e2154226845f040a3b7a094c077012a)) (q (ReplayFast.packedGroup 6 0x3fd441b88170a3e2f2485082df01a203b40618adb159623bc1fe82771ea21c540af857f19be2ff2061c909120a560422680c281a3018c7fa8837102e1b0c06c40c390aa359401e80ed0fea2ff200cc0010262147c5e490a121523fd40318d8f002e18944be82f31dbe0bdc1018921048e006456e8adb1512276c6c18acb04762e3caac8f43006a01fc00f8a1312f604a43b48359146e344c1bd95cf09ca14cc7d24019802e018c85081311792147c854897d05e63b7c17b8203048e24847fa8d8f0c4a0c24482886100322b3c5688a8913b62a6c1ac8ec113964c1c16a811101c601f430d861d12ea28c44e3816d0432475c3b48377223a106c20e87ed2b9e38ec32540199792241403190a10a3e0bcc76f90a905ee080c4908d8f1d820062000c13121523fd400b811b00c620dc40b851f179211d48508d8f0c4a069c5678ad115922b4c54489db13ce360c0688e731a0239741848d2f06b214947608001043e152c3b2837b083a230c18782a30186159a000cd2f1d8204444d980f1139e0d6440b833b04b6224c1cc85eb0546040408286d900020c3c0b6861b2615069e0318837102e11d46c78625171e55647a1801f004600d44d78a13034e2b7456d8adf1512279c6c18e7306b20a9410f90590f7e1d9476684bb11861d2c1fb809f0ca10a964e882a5111a3c6c19b42a590be0c2c12d84670729069e0318837171e363caac8f430046149208dc1310a3e2f2485090a91fea018c6c7897d05e63b7c17b82031242091c08d8acf15922a2468092610612241410c886106b23b044e4812b0c36069a08dcff52152018c28f82f704062484ad582471b1e08ecaac8f43003e0a9456e8adb1512498410c811a854b018c7fa95592152147c17b8203124256ac6c78f430596007a101c87f0fa60bac5648d011212113410186c30c320a9217bc0631006029c03a88670d86186434687f90ac61a9c51a8a3315b62b4c4848d3f11e10bce15390a885d73bec0a542df84aa21cc23482bd22790b562a6927d01e10b2e79d8019120a241c37a87d4854f0cf403142a5941214a40d486a8831b091497440038006063206cc00301b102ee00180ba853f000c362428b80060a2a14dc0032b2108ee001823a8533000c90b429780062aba149c003207d0a3e001884e8513000c493427b80061d8213cc0030ebd018e001806284e7000c225420f80062142104c00310a5081e0018848840b48145658a971e820c1c91c87e70d9a00c42b5869b05c628da0a5c0290406052c10a40939246024a101c02914ca0806416830483ff208c47782d70ec9078e4918913091a4e72049c6670e0e024c907820e83b304041c541d7863a2a0208ac115116d06fe076886717f211cc34692bb0d6e4d04af5813283730d0c397408f811e1cf20d6c4590fe5068e401920510ce1fec3fc81930f524414ae188ca83271fec59a88b9061a0d3a0bbc8670ff61ea4302803f11760c4c996415388be4ba469b827b0511050e2c0880080eb200c03a9204825308643ab811b86d621ac51b4119802e0f040ec4115a20a1fe2087cd7f1a02186437c91eb1a6244a4184819081f31eac401920510ce4d2a079c5c3032102ae05587ef23b903262fe803b83da00ea05cc18b0eca559416b82e080f71ea433d8b5d2a4a014c97f81b31db60d148de403f8c0a1ea445b401792fa004c00b803f1ea642a47fa883701922b6c05c8acf13b627946c788cf0a3e18446978359035e49fc4e5812b0eae01ea05cc00300c6363c94680b9119e147c7608d2f24fe04aa064c00300c6363c5658d45251a2e3c886801f119e147c3088359146e16e43ab8b9c807f000c01f8adb155227947fa8063002e20dc40b8f532152363c0798acf1512291c0688359035e49fc02380b30046136436d84e30c2e032431a40f38006018c6c7928d01720d640d7927f0165034620d82211af902e65c7910d004502ce095830b1a8e2bba01fc0031fea018c00b88371ea642a46c78acb221a205c476928d150e38046a28d07007e1c5c0f140778616223200bc01300ee25f4001801700c602865d48f531252233c04ec0032142018c5e488cc80ef25f400b8f5300ee29f423a90a9119e000c03190a10da6147c0458611037101de7a9801712fa42a403b809100d211f4467808b8006018c85086d31792388c28f406980d2022a03bc00308ea018c85086d31fea087c1ac80471ac2106c467800306b2018c85086d31b1e2f2428f861108de24f43ac8fcb14e62b6c16f890880eb219c296400f9512291c3b4800f0c61005e00b897c80d30d341e083a4809b1b6c1a84047883a1b7406883dc808b106c1108e748083107436e80d116f500fe5438d0715962d2c51b8b8f251a0d7c016836f0c6500a60b48f4b04110076383866f0c0a53fc39e86b71246540a00bc8cf00063d4c28f861121523fd40318d8f003a005c01f869514fa004c1ac8041012201145d68929093617643e38953148e33f43a48221006e00a2022c0030f5642a41ac886700c6248c0f7834d07823a2448993150236228c45f810b0f1a177c76f8047004a279450f83950a76091428491d28083000c53e86951ea618447fa80630f32472c020874b0e9201140148821149200da022c21f1046106c752404180061a547fa87991ea618440318bfb1c5a23ac15d403f802e42a47fa801d007e) (ReplayFast.packedGroup 6 0x5540c6816904162ba43c89283062a0fea0c6c79f10961cbc188833f061a09cc1f941798f3e1c240aac6b70d6605a43ed4079919e1e7c03c91bd04aa15540fa884b15d2082a03cc7090f3e01e435b81691095054e97f80e702961e7c30286891406054c72c83c3023601b4499820b0e1216120a9c6890c0a1e7c8ef80510a3a15848de82550aaa0d0c3b983cc82971f5c09ec9230f3e4bfc0a581ed0279052e491879f25fe049409ec84b116e22e4301906a824b248c21487a102f1045649185cb273a244a073ca6b0cfe056431f8ec511ca039c4e940c98f3e0904414828d165a3b12063c4b90fa1028654b81cf0fcd01760ac82db11c9000e4be806300ba0284001805d1ea6184c85086eb00c61b0c854897d002e032408d8921014e031c954927927a637b41ae835f159221844318adb0ad609d450489090352265a064c05d1ea6000c85090a91b1e018c00b897d0f3e0d341ac80c710520322063c6130dd6018c49080a724f2037c3f08dec80bb428400180630d8642a46c7801712fa1d4c08a90a10dd6018c854805d023624840539279119e147c1ac930680bb065485086eb2152018c1a68359119e147c0638921014e4c1c93c4003a14242a46c78063002e1d4c0018f530da6017408ac9291b9a2b3c56a89db129206b204ec09d1ea5017603190a100063d4c36990a9002e25f443f8475022a046c46780a70a3e2f24954861114a62b3c5648ad3148e360c6808e5d236e374c8948309206e017208ac06321423d4c36990a9002e1d4c08a80a725522b3c5698a471cba233c28f8359261a294c5068e0c800742848548d8f00c6005c4be879f024a24a40018edf175a0d644a9821320b61dec0348ce2824b005c4be813d211a046c0928ede827b005c0ca8a6b2152018c1a6891d018e233c5e4833d02aa3b7a09bc867032504a60da801f0d9a23b2092c195119e12640aa884a8237090455f905a822b219c414852d026e416a063c79f10ce031a064c87f01922b7456d8a47200a25a2064c6eb0da6241409e8855174229ca001c063004a114c56d8d550005031e4148af680d305a4040404586b2205ca9b8025038e052419e845f159e279456d830310ba4fe4273827e802f25f400280012152005c02280c71251011600090a91fea005c49180d106b201a476f80c903c6233c123804508fa076428f40698002248c03483e281a3024403d87990d2900160028929000242a400b897d018f363c03188e3017e233c9e7851f0157159423e409786422c52034c063215200944f284e708fa000400b80690125011600080450a3e005c854834d0f5602ac0498edf0fae4bfc8d78f25117e083c2fe82e5021645148de409386b21eac1a68063004a117c4f28395072e330c12280f708fa11ec33f848d2b36153c9e240458126005a002c47500021c648548ff500c6363c00b86250262147c00280a7124201144708aa915b6025c41b8287239e385c697888d0e060bec07889cf067639ac5428a9503b5025e00b86252152363c00087191fea018c49088e115b627940538045048e025c37c8619237647ac184885512fa21841798edf01a2024410f91d51cea41cc542841d06ba0d7c5048b0d0a29025e000887f002e18948548d8f0e323fd4031892111c22b6c4f289b9014e0114123847512fa031c76f87d725fe0344048821f23aa39d45428cc5152a2b4474983170b221f9c3f6886310c23e1c760861b0c3a025c138827481a3000449190a9002e078c1a687ab163211f4792820f1ed64e74172844d228a2d22063d0a900c60d6c9618acf15924b5c4e540058262147c00090a91fea018c6c780170c4a034441b897d102e011400280f30c320454048821f1cea10741ac87bf1f0e03643a587490d9a008c00f803501f216e45098add020a2a244ed89e71d9a0dec1cb83f708ce031a08ac0631fea20dc40b804508ea363c130835901b21b343678023136203e456e8adf1512279c73982a481f347ac760830a81e71f5c437815f237a042c5f2400580c63fd4854813101a220dc40b8edf06b654dc0128005159e279456d8a8921b606bc0a940d18fa6147c23a800121523fd4031801710fe25f406886f901f20bcc76f80c9012201ec34a80f30d9a137c76788ec81e718647c3835900c6087c73a841d008a363c011801f13a216e408280f3150a26dc4eb905921c60dec2678049017e3a8423e40f38c321be46808d7f23d60c2476080f30cad03264338923069a1eac58c88bf01923d2a07cc86710fe1f4c28f8ff500c6200c07c807b0122087c3fc907106b2190c05f810f13b9034600090a91fea018c017814b1dbe009420589e501a239d4109821f01221eac0c6847a81a3219c7fa8063100603e43fd8091053a2bcc22f89d713de520a061c6ff1211024e467809280033fd400080c312fa24a403190a9106e32545648d01119e2f246c340c3800209e40318ba9125242848548017026225f41b38adb1596009411d88ef1b9a3b7c49088030d8606fc00cc8670be61fe408a91050249000e79c80631b1e0d6c0128e6d08a62dcc4f289ff0b8a443c24d80a904a1000685090a91fea018c6c780170c4a04c45e4851f0002006441b8bcf177e205c3ca82a71dbe0d640618921048e000c969843d12ae1b5c36c8adb0c362a24565823b171e00d400f8a1302520b12061c97d00c6)))) (q (q (q (ReplayFast.packedGroup 6 0x11c130851f0ea61c646c784750a5e01bc23e80cf020245bc20d80430e061c040278add130e279c49a805c809f363c031927f05aa0524548879c80873c8436d88ae80831e9438c8625032a054c02086e50d6605e457485d50af60664402404188fa000c143892100c61c7441b90a91b1e385c790827d15ba2b6c20d8d83152e0c5c5a285910bed0096022897d000200940da939d008221bc0214041836a4e740d69078804b04c428f8003106e42a40318b011dbe09841ad802513ca2b6c02090db1a5e01f405e89b5132a0cf480181f105221924a57404592fa000c8548d8f00c6013c0228921050e091c1028adb02e901160278d8f00c6000c41b8005176e00044be90a9177e1c647fa811908fa011476f8359102e026c467851f01b2040430c86cf0d9a024c8f58add13b6279c4e58935256a0e9c23040938df218641ac87951b1e018c42a885f10ba222407c8add13ce360c4e58cfd01fa1d2404940f98df2205c48480f9089a008c6b28b8f0836088414e82dd15a9013e6c78063000620dc0028bb7000225f48548bbf0e323fd408c847d008a3b7c1ac8795013611d446780f30a3e24841438247020204bc6978ec105aa076c4a6899b1532013c4c389db13ce3cdc2e48122825f0d6456e8adb13ce272c54b8d13126a4ad430e812f19b906d6419857910de14fa0d6c1692af202aa08ec8330239069e2138f48829301f409589d501be0cdc5688e7305dd022e2268cf4807b42a40a4806280034284031803d1ea61b4c0008753000620dc8548d8f08ea04c428f8bc906b2022c1138047133e119423384e90a46391420d82a2807b25f400087532142000c41b90a91b1e018c31281950d2a17b40da80910f3604c428f8bc9007a37fc5568add15b62b7c570881d103e276c7438d83159639cc72e8d351e862244719803111d62844171837704d60eb201ed0a1036a02440318003106e00044be81950d2a04c428f8ab112422f2458085ed04f642a46c78855037a069c1e785b5007a38cc2918a7103921cc4696403d80c61b0c01e81ad106a45847c841bd88524e7465a907909fa2c9a0dad0a1000620dc000897d032a1a542f690a91b1e018c23a88cf0a3e2f241ac81b51bfe2b7456d8ae113ce360c5658e5d1e8642b439285e71616293c080849f126a07320dad0a9000600044be88cf1792018c850851f067a3b7c0ca87a50d2a20dc42a82870b4e3d549ce81a708fa16d408081ad1c6629d453889e71b0634b44b092b4835b0a1c03186c30c7e430401e934120f1069e854800300c60cf476f88370bda363c23a8117034e38cc2918a7314e22b2c6808f4309d1069e14380630d8600f483c81e9108105260a48ede8187118c061418da27e0c5a065c1630cfe032a0b1c5a711c90566011830a82a70f043d288e50b560d1c57240cb91ca18ec06582530456512c27e828e802f49fc08a8016823707e41274115903e223416988ee821b2f9405540e78cf626b206fd0ad221a4a3401140ab8fae21bc8de405d817a04444d089510b9249aa020c70308c6242200bc0230f9e111c44840118d9223b45648a090d51000e0098003002204c40208063215224a47a9851f175a420a001c011026201040018063215211f47a98e4d0a3d000e0b18041026200440e9897d0006005c08a811b21523d4c053892100c60d6428f86f900b9024e04f822502210176364898901be1f8472440118262005c4be8003002201741e580ab032a015c049405d8022005c098800300ba02ae6c78063015642a2049c0e714d61e7c33f924303d6212c0368b9711c900464be801714d6000c491801103ce054c04983b308d60432049c017000601044be81310022054c0c68017000625f40988923032a024c854415394d619fc0738b411239039e33f81950f3e015c0ac8ae509122e5c53740118006248c00b897d14d604c402081530022058c9ce8499109607b484a80e7237a22b444a85d704c60c541f9844d034311f40c9d3dd0a3d0636048847d1dbe2f6c28f41638262010403190a91dbe00ee1b8851e8023005c4be81310006010497f892314d61e7c1a6891d163222fc0f688030bfa46f434b803b04aa4d740fa82b10c8602fc00840939dbe024c28f40118022018a0a9d2ff12461e7c57281591c71052e3fc8a0927cd03ee07d8904821b4e7420a40e7879e12ca020c003002e25f40318d8f21520104467814b02a602ae28f80ab125101064be806321523b7c01289e50082069c23e4041802e000c4be90a9032606340ce80631dbe009456d89ff06b61c6408b88cf01ce147c7a986110082043449484531f762dcc0d68e6c821b005c3cf88cf03ca039c385806321523b7c01289e512462e8c30192e9048a043444c86b70d66058c0de94bb15ce01b2086c79f021a1e420c6cedf032a3d4c467870b00c6063423e87871252248c0f38692832742a476f801712fa000c0c981a0835b4fbc17e9266834325f40d0847d00c642a401289e5034f233c273851e834325f403190a9004a29444f280170f3e000c46780e70a3e3d4c30892e9048a07d42848ae90636193a0c9c0631dbe00944ff89e50ea6233c28f845f09ce11f45ae829e831b1814031802515b627fc5ae86891252114c5b993ef0dca06820bcc6b70d6605a47ab415584aa53320a9c7d701ce054c0bc92ff0f3e46f403c814b119e) (ReplayFast.packedGroup 6 0x412991ac83331b94499418da7e23d2c45e41878002161c1a281750282588c5d141758e1210b207cc001277256b4ad0947b063e4d7a06ec00122be02140ba408f81ba03e2005c00b011d05e613c942f078905d6000915f1a120f1c14b85ad00aa01b412682f1004d059e899800080d7125c000404180022a8c035816700da010415a878504bd0386000905320f1035e000806b2772035c0b3804124f61e1407580e104bd059e00083bf0c85035e000877709122f7c1188083119e44cc254408b9006022a067c79f0eea52ec3cf87750232248c06b870b03ce033c862806c82c700043cf92e680bb000453593b90f3e046403680eb24f601741c4863f076e0e420aec79f0232219c120905b1a1a0f5c59688cf280e1e420adc0870001055e00086250e8e3ac405c84cf0e322e920a0c00112460edc38281ef068a0d2c3d084ad237a0704385814117460394a764153a55e00020a4c06b010d04be433831d0ff20c6457481bb23a609548de89390d6d04b60008867025a3d2c41780eb0c8647b43e684c707ae474a096c001119e219c3fc87fb06322ba40dd91d30106095466c83d680430004433811f025220b47a5882f277203ac9bb84a910de190c491936d03da1f3401082c1025a1542094c00100d61fec18c9163296e03ac0708082823f00044338085041901ae035815c823700043d18d4313461dda08cd50d000104260b38080820f00043028689197a0eec0288be70ac216b410740fd800218143d48689077601448ef94030366146406f80db0c0d03ee53d834910ce0c743fc80df0af207f4036408f800218143d4867b24e600eca4a863b0c5208b41e8808f09ee2c84913870b05d2467a07cc0010cf649cc7a5817681bf4bfc9e391bc8017000430287a90cf65254047927300761c2c005862904a64bfc108834905ca1cba06ec6050f5219ec5e5803b0002065412982290c82084415a8bee819f1c2c3ec40cb80021ea4a868e5900da07b4467892300f6026c3d092ff237a0d1455d40b78f524bfc8d78edb05260d141a5806d237a16b432e409b9246079c3858692812700048ee87ef2b4101ee000807b010a4afa045c61315d901bea4a800080bb016c023884b00ba010600084fd09ea1dc4020405d80021df432183bf0106180c2ba8b0e80b700040f6843901d6066c321927b073d011e6038000808b16bc227864280870e1c000400580060012020c083296d00ee000867b0979009636e90ba8027000c8cc8187232d0046401920527e222f2005c001046608a40ea4009a7fe0002002c6c3101d000e1b48001802600143a981310a3e000c41b8001125242a46c78063175a238c2ec89db13ce1fcc22b89ff13fa2b2c6808c931b9a42b46978bb100110016098851f000620dc00089292152363c0318ff5000a026c64a8acf1592276c6808bd31a5e2ec408889b311be046c96f4009903a062410d40018026000c41b90a91b1e018c4be80450ea6009401d83d30262147c37c80011ea60a1449083590012011c01e4001804a04c428f86f90022024401d804512fa000400188372152363c03181950d2a1e6c02091eb15ba2b6c4f38acb215a3d04005871d12420fdc2a98129065603c41ac810708ce0e5a005c0632152147c8f58adb15963d040018837215a28d456e8d83032a1a5437c861907a61f4c1ac8b45139611f40058e490d4e200c2b1922f11c9002e30c87531b1e018c36688e5003e07dc4c787510016143426186570d5e041c0ab4041802201144be819500ae1a5401281310a3e1be430c80910076000438c8003106e42a4031847510aa0a1c42f885d037a0d64020847d009204045a280dd00e6294452c8467159627b40788f4113361722020c8e525763e4483c941b17c500f63e986c90c2603ec482881d103e2b7456d806100fe272c51a8ba1132a265c353815f098606742be897280130d6402386c90c26217442f885710aa2e844f28adb035e0c2c03e899101be2b3c56489cb1412265c3538157098600244b9401180760094022875312fa00040018837215204c428f86190df200f434a801123d62b746c18b4508fa01040658f5280830f0430c835923d62b744e58d83148e1be403186c901f62c7c70d8803141a14cc08440118a3e1be430c826107a6000c41b90a900c62154143885f10ba010402d880302c63d4c00888d11ab206a4516830a8083147c37c861906b211f40808b45254e0e2c52c846713da01f495a89b5023d00f6031819500de3d4c726847c807700944be90a900c63b7c467803a804b022c7a98041012204c428f8003004a0a1c01e83d3124220dc854806300861c0c38083590f7e011c02e40438262147c0458f530006009449088372152363c021806281170104048800112fa01140018025050e00f44908719106e42a46c780630c4a065434a8359009e1b9435b86b302d2558c049912b0c8613f427a939d00da2014159822f28960fcc122808a812707bc33f873c809f1e6c70b8f2125aa2b6c56f8331159639cc0c68f2a808304c428f800112fa01140018025050e00f41e9892100c61c7441b90a91b1e0d640208f530c22011c027869500ca010c381805d24fe119456e8adb254a279c6c190771596132c36d90ad11b1017630883591b1e018c095899101be056c5678ad520ee272c3a7809f016d013e03183591ea6)) (q (ReplayFast.packedGroup 6 0x4c428f8101179211d4850801907a63fd44be807504062484123802101220eac014869500921e641688045159e2b245698a89130e360c68095111cba3ac404681210caa37fc2a690370312007a022c0631b1e3fd4476823b0db208dc16b82d3000d00a6004847d12fa0064098802101220eac28f8101179242843d48029159e2b243258d831a02091432a83531bfd00a60318d8f12fa006409880210a3e2f2485080750406248423a83d31fea5564476823b0db208dc163802900da03ac0348642805325f43d4800900a607c427b86010cba156c085878f07ea0fcc8b18200804302140ad401980c6363c004847d1fea189476f80190e320084494840508a604c428f8def13ca279c56589f115ba49d4ab689bd1d9246ec410817f05c10086014809100323b7c004847d1fea25f403d80d10d2a01245e3845f075604c428f810119862f6c3fe89e50252008405f8a871242190c2678eb08053018c00c8edf001211f44be80291252114c098851f1bde27944f38acb15ba1c6c8dd808f025900a64be87ab069a0214491934b1182180c07c4019803202448508edf001211f41d5813123e2147a00cc06321423b7c004847d12fa0064494887507c50066031897d214207640d48045119e16d40d9400980de018c004811f125225f48508279027600a436186eb2662200c1ab80190f5204da014c0631b1e04ec08f82792142002404889291fea25f40e288cf034600a434a851f179224843cc8bad1b164cc45b58add1512055a09dc0630012047c4948edf08a6101413c897d03461c4c5b5400980de018c0ea811f12fa071413c813b044200245d683fd17922dac401801906ad04ee031811f038a4284494897d1dbe101409d8adb15961c6c67f812c827724a476f845312d6428208fc063045a3b7c15a90a112fa047c0de86c30dd62d8c56d8acb27a623c4183880307fa219c09d8292837b018c08f822d1dbe117c15a812902622f240de8b6a825325f4401835710ce04a208fc06312fa047c05382b503a608b476f845f01d200245e48b6b07fa07e2117c22307ea05a4077822f00d90c360318d8f0d9e1b34011847d0a3e18649f5812a860b018c6c786db0dba008a17fcadd15b61b3c34d89cb1596132c1b2956d16190bf66c38ba115b50076333801c800b0ccc6c1800485f7018c6c78ff5004a569c00f42f990aa3392045c6c9011623b217bca391c4d0bce5e9854c85e30d8c57542ef8eba07e2175d57907ea34e435b412583da0492023c0eb008d0ba60f880e085cb0944165c83320f2088c0b49579039d09063cf82e31052052413c813681ab01ac120879f1052219c18a8d0d00961fe43c88f55190e0352162c5750d650ade11183f507e605a4aae425b8cce096c56041a7858202aa073c1a71dd6039a159c2b30365093e05f81fc812f0c8404b82c501d63d2a0c7c18f056d06b6abc81750d6d06160ed856e82b707c40ec82b302b6093c16e81850c7215d42d784cd073a1acc2a181ac84ef07c40ec82b302b6021412782dd030a18e42bb84a70f121332138c0850095073e13b82151a7215e40e7420182de1ea49c181f5156e14640b840978642033495d810b058a03ac04b411f8596047a0e5c2a322c607f200ec01d039500a6100802904460fe48b1822882d707c4138846b02d50b0623482bd0545093e12782c485431bfc233890882c30754160400182c2000204ac095000102261508000802b0054000400380060222025c04b000103360668000830b06140004027804e0002171cd7700010b7e238800085bb16ec00042db997a0002093c12700010b2e2d18000858b2b6400041b7836e000212ec00304b90b0652b8000856b161c0004173800605ca159c39300010ac61e38000854f32dc000407180e20002152c4c100010a8e8a98000853f49ec00042938d6a0002147c60b00010a365e1800085031c14000427d8d760002139c671000109c65fa800084c72f7c00040838106000212fc25f0001036e06d800084b749cc0004253a5660002042c085000109468af8000849f145c000401b80360002126c971000100ae001802a84735784000423780061bb2119d51d000108c65d28000845f0a04000422d9b5e0002115d4c9000108a65908000844f500c0004225a7720002111d22b0001088682a8000843f48a4000421b9dae000210ccd750001084668a8000841f10e400040eb81d60002074c0e9000103960728000841b3264000420b8006107a102c003044507f61c6800083f30e2400040d38006034a0fbc42f000107c6212800083d70e0c00041e9847200020f2c22d0001078e11b800083b708a400041d9876a00020eac3bb0001074e1db80008103074c7308149067202020e9c0011052212c217816901ca49ec6eb41cfa73200020e4c14900021ed472c950d245601b40b480e524f63ba20a4c1490001071e4018177240905260148148838b572c0004149842a02ac2bc836c820f0004042814881fb00043d595e101fa3d2c08341c1800207bc87d806d2702039411f41bf8f3e248c0df8603107a22da0dfc0010f3e2e6a0dec3fd02a506d60008923069a1eac00d85871d120b0c9dc86031e4a4bfc0e28ba2836700042dd815a835b00042d48ba4810f3a5c0004045800206a41a681630f5602142d19205010e000430084f71176215493c80448353) (ReplayFast.packedGroup 6 0x20bc3d4931502cd004e491897d0f5607641a682c3042201540f3812725fe22fa008c06308ea00147a9800f0d92184c4be880306ae219c0088923007e29f4098851f0df23efc0a58a428023018c6c78ff51042208c40680051ea6003c364861312fa21fc85086eb02e6291c467851f000e043c1e98ac90025003e0318ff5000a3d4c0088929008e003c23e81310a3e18445d683a9020201d434a8a7d005e24840538247011e493c36d86dd06ca0d8c015809100f61382015c0051ea618444be82610f5600b4015402f8d2a147c38c814900ba00bc04840759b1e04c428f800f08fa040400883a9175a24a4002897d1ea618449f580471fea1ea404b809d1dbe05244908247249e0d941b1802d00ea02142a6813515ba0a0c25f84d0805b2eb45678ac913ce360c680839b0ca60be402c402b80c624a47a9956d00ea00ac0168d890109027603184e715e249d204bc063008e18144be87a90022200c1ab81c7063a037c38580fa80eb018c6c7956d251e488c00f400f80c6011c00889291fea00147a9897d10fe045c098851f0c22003c53e8bad00ea1f4c433814900ba3b7c04884a3012e0a743fd880327ee4c6c99381ab0e020c0c0c8409780c624a476f8405178e48cc1f0832913e627c40a78adb1a6d01d60318bad1ea618444948ff51242029c123808f0db61b7403a956d159e2b2452389cb1a0218cc1b2808512ea034a03acd8f1ea61844018801f12f2021456e8adb148e4694069863280bb018c28f887f0fa6052476f8bc7080a017440193f724ea4c6c99381ab15921c040c889ef06060f8202ec97d10ce1eac09781b902e9003e03180051ea604c428f8611022e011c00889291fea25f407e81c7175a0174490824700ea003c047c0631b1e091c4908f530c223fd418392a526622b3c43188610e061bbc088400f80c6128c048860512fa1ea40028f530a3e184438c89290db61b74047862d0fae133c26d85570a3a14648de82f5012e027456e8adb15964694265956d001d02766c78063175a24a469b8bd3010a044400f81e1215655b204bc213091e2adc051408f80c6363c5d6851f12523d4c36d86dd00f61d8c3b48267043a09b4182801f133a021456e8ae313ce25240ef839a810b24a4179805880f7018c5d6851f12522a145478d011292016469b8bd3065e218c182812a80eb018c1238edf178e42ac38d405d80c625f407e86890c0a24a40a481771dbe3d2c0cc931a808f018c850897d000a0044494828b1ea61b4c183801d959234045698e5d0033233c0318f5321421b4c28f8bc9013a11dc6aa401180c6363c7fa80051ea625f443f800b0e3204c428f801108fa040400e869514fa015400c80910f3200bc0a480751242091c1b984e105761b6c5428a8d1afe289458d88d70a7900be6c78063000a3d4c1d58049170a1e64308887f1dbe2f1c22f84e7249e27944f485b9150e341c5118a392b5e14f200cc923000a25f43d5834d024e006445f401d802211f40028f530262147c308800b12fa00bc123801d0122014c1d580b70fae3b7c5e3845f249d0076005897d002204c400291dd0033026c97f401180c604c428f800b12463fd4002897d03a606d40488b5d0d2a015c3cc8187050207c41078225178e180c5d1870b0022063412382ba8017018c6c780051ea6428436984751fea002c23e81310a3e2f247c28d8304b9002e031897d000a3d4c85086d308ea045c0e988cf0a3e184449e8e0b017e001c0f881f8800f018c30886d31dbe2f1c6cc875915b50016002897d0f3e046400c825b0a3e002c30c80071252011c37c824315ba360c5a293cf08f900660318007214224a4002897d0f3e04640ca800b25322b6c9e9880304a205e2005c97d000a29ac3cf811900da011c32184f50016042426e829e8017001c4be8005032a0026120815c800f25f40028a6b0f3e04640368047032a058c02e822501220a7c003806f04b607b423e851f0c86066c5ed84f502ca3b7a003c97d000a06543cf804714d604640b38131095100160038bad000a002423e81310325001603180071252001400c800908fa3fd44be8149003a24841d48bad0a3e0404005869500aa01ec04883d100921e64119898513ca287c5288adb02420e6c9c78df3093e2f4c054824b04e901ee4be800b0fae4bfc0a480a700f601a40ed81bb156e2ba42eb86b280d32eb4034817105d501ee4be87ab047a46f41a1825502aa0a540fa81eb098e190a034c06307fa088c5b586e5058a2012003c063000a0064004847d1fea25f4491807b03e21a5400381310a3e1be430c81011c06294452c8a87131a01a404880d10756012409080bf03fa084c930892110ce063c04b406992fa02140db400780c600144be807b0d2a0064491800908fa3fd407988cf00ea008412387d70122034497f812507560124034808f0426458c0f28007054601b4191810b0c063c942b887090f061772047c7d7024a248c4be8219156e1c243d086b3092615c453640698fae04940f881ad124605c411e810b237a0fcc84a82af00da0b1439682dc808b018c544898724c20484109824e8053018c6c7851f0202248434a8ff5060e08ec0c58157150a2a346808d7f13163b0424f812305aa4dba002c00908fa25f48508005125238141f1400580c6363c850800908fa11d4098851f000a018c6c7800908fa))) (q (q (ReplayFast.packedGroup 6 0x217c42e81ab13ce27bc05e807d132a26d407f8290800700040028d8f00c6003c13087d31fea000c0048f530c261b249ab8acf15a22b245448a471ce63404504927f054200ac34a8bbf14fa2ddc00580b30c6a1d2c4d48a290272081402f8bf28057018c4be8003001e00247a9935715923404015892904860f8a015c06312fa003c9ab8acf1b06006c23e88cf0a3e1be47c24009800225f4001802b001e233c28f8009017601bc13b847d175a4f72004c97d119e147c0c28ff5038a11f4004803b214100b67a988cf11a2147a015c0051b1e018c0018ff5001e1f4c76f802d1ea6184c3649357159e2b2468089ef178e117c015935924fe325c5b18687054234dc185827f13863b241f4840d055900b64be8edf00063fd422f802b214201bc46781a080570014031854924a9000e000800500c63fd4007826100561a545df802d007e3d4c53e8bd72142069c5d68003254a011c483400392fa018c0028ff517ae42840c280030a3e1c1c019400392fa001403181851fea2f5c85081a71252003c1309339006e1b6c36e8a890066000c3728b6a807f25f40168271007e057c439805182de073a01fc97d005600b4467851f04e224a40c2800f007e11f470290a100d202ac15e8142807f03a416f806703ee0fbc65a402d800200ac5df8edf178e00b47a98a7d007e018c22f8ff5001e09849528c97008f1b6c36e8add15b62a24565800311dd00fe4be83e30002001442e885f1ea62efc7fa800f04c2184415d80190e921d2c54489e71b06027c328933b0e0608d2016c0631dbe003c016892926364fdc372837e805b041c4be402b80c625f400788cf0a3e00ac5d6802d030a00bc7a98047254a241c3698add006642846c186e50e163e140af803f08f9011e4be8005001e00ac5d6802d030a00bc7a98929119e147c7fa826110aa217c42e803713ce360c01f80a508fa0ea403e810124de0bc41cd403f92fa003c0c2802f1ea624a401f8ac91a02361c3728032807f018c4be81d500a21ec400792a9214202ac5f2825525f500de0318d8f000a2b3c56e928f2ada44347608158805f25f40768068805b0014031897d000200ac49488cf0a3e1ec47fa800f1dbe2f1c6fe8405264e4c6c5678ac910aa2f244f389ef24de0f8423e829d00a2075411c8801028632d43fd82270af2036c1528208805725f403188cf0a3e003c00d847d020200ac0d3802121423d4c9548f23214500ae4be8063119e147c00d847d020214bc7fa82611dbe041c5e38f530c2200ac64b8add15b6291c6c189cb159617043298513142a00dc17d402b800a147c7a9861108fa04047fa885f10ba00644f38d8313964cec05280f51889006600280631b1e2b3c56e8ec10921003e002806312fa200c40b82511fe9002e03180051fea3d4c53e86c924a50026002806324aa3c8c1994005906e0006031800f1252002c4be879f000a3d4c098851f0c22000436486f92421000603180051ea604c428f86110032003c005897d0f3e046400082530012029c01580810fae03fc23e80790202005401683fd11dd00ae0318009014e24840078bad000a3d4c098851f0c2224a476f8bc7080a49d49938acf1592272c4f787e307c10026000800f12fa0024005400180c6002c4be879f023200640028f530262147c308800f125239640368001005611f4080802f014e00b4477927507fa3b7c0b4822f0fae3ba47388070805f0064007800b12fa20a417181768057018c005897d0f3e046472c806d0032181400789290d12072416d89331dbe1b9498d880302ee029a00cc063001e24a4002828b014e3d4c85086d311da2b4c72e8ac91a0200644be400f80c600ac0538921000a3d4c098851f0c2225f4005816301221e7c01786c90df200fc34a8253001e11f40248f85020251941d5835500e6294452a8edf017e03146838acb146a132c4a281f103fa386c94588f30d521a9c44382130972067c2b482d304de09d2007c00f124625f400581630f3e04640e981ef037e21b497f81c1107a180c730874109e6070c06d823e807f018c098851f005e1be40028f530d9200ac490861100161d4c4be852f04fa11f47c28a511a0e28d45c584cb234a386c3a180c70d4d00be0028f530262147c308800f124625f40058163012200bc02b80cf1096083c0f681410d2611f404d86e528ca04f476f402f801e002c4be827d019500ae007800b12fa0354064400f9b1e018c0028f5321421b4c23a897d00161e7c43f81310a3e2f243088d9b04ba49dc5288a73148e0c248948b1f1c1a02bc45987b88017018c6c7800b1252003c0028f5310fe2eb4098851f04864a9c56d810112d1004e46287628023018c17e8f528017018c00581310a3e00440028f53001e1b243098ff50df200ac34a8a7d1f7e4b6c5218a470a1a35fc5048acf168a41b40cb86a911e611f407b83fd02fa074c0f78013298e08fc048834b017e03943cc87a700da162c247402b9b1e018c00781310a3e1be400580051ea61b243098ff512fa00ac123802f08fa2dd47c281011bc207c4528838b0126341c51a91a500a6465c09f86a9016e05ec4c98144805f2d74005402b80c625f43d4800f0262147c37c800b124600147a986c90c26219c8ee8edb01220d14015847d1f0a2f6c5288edf146a063c3548259029a4e0c085820c8057248c4be8867007e) (ReplayFast.packedGroup 6 0x28d44a49151065e004c7a980110d92443442a815f132e01fc01e819d132a02c2009c97d00c600140058929175a000c2518091066a04c428f800f04862b8c4a4848107fa2b8472e8add1b06186437c8007032a08a434a81e9168a11f457290a10d8644e2007c00b0012001c165897d0012002c0eb85f300a1002e6c78063001211d40f881310a3e002c37c8619001e3d4c3648173148e360c7c2847d03a656f40fc400f801604c428f8009000e08b423e8101254e4064226885505d20332005c97d00c604c400481f1000e012c0d38803106641e441a90a117920adc0b48167089a11ac0858f91022615fc0438d2d0a423ffc56492a91ea5002600280631b1e3b7c003800301222f1c22f80091252128c202833525921efc9198a0113fe27f414e89e7159627c4680938f1bf644bc7648d37035e03dc122814d015a124412f82751ea612d404181328013018c76f845f178e000c004800b001e3d4c30980130d2a00645238d83139600740f781d30262147c8e0919701ee198200ec0631b1e117c00c89e7148e1b2430980070ea6000c04887d308fa0eac8cb862f25d202a42698249028d006600280631b1e2b3c56e8d3701861242009c06312fa3d4c3648613000e1e8c098851f24ee46ea007c97d00060244037847d17b60f8a005c97d000a002476f800700060244467851f00161a540078f530c22019400c89e7222211f40098833106a059a009c01312fa001c3bf87f90af252ec15381668027463c003400f92fa001c02d90790081002e4be8007000602443d18195023a098c7a981670c2211f41d5946509ce1c044f380188013018c0028edf2142002436186eb16c62b7456d8ae1148e2b2c72e82e712fa018c00387a3032a022c7a9400980c600148508edf00121a540058f530da604c428f8bc921ba3662005c97d000e035c419822501c100264be8063000e1e8c0ca88cf1ea6147c9708d98800f363c4be8063000a3fd40018091001e001c0098f52800f25f400280630002003c00590a100121a547fa881700062f3c04888cf0a3e1be41fb800712522eb499f933116d6215442f8417053219e4186400792fa001c467851f001e002434a8003012207c4116847d009204041d58355254e02fc22681ca801f001403180071fea000c048800f034e0074494400f92fa0014000806300121a547fa881700062f3c8508bd71ea6233c28f8aad10aa0a641184009800a363c031897d001e3d4c0048ff500060244009c5390071003e6c7800500c625f4004800b0a5e3fd400180910c4a233c28f800f12520e1416c400f8002018c002897d0012001c467851f0df2002c850867b1fea205c0018bcf012208b423e80530756003c226810b237634b428e85f915ba2a142ac89e7099e004c661400f83e2039a005c00500c6001c7fa881724aa4f4c5648adb00c625f436188cf0a3e18648dd926303e22eb2004c00500c6001c7fa8003012200240058929001e007600e844d094619141fe802302ea4ea415f8032804725f4439897d000217cc15e9579028620040b885791966082200ec00112fa0014031800301220cd45e78ff5021a21540af92f307fa1bda007c06312fa0014004800b12523d4c7fa881721420074954400b800a018c7a980071fea205c23a81a70582428436992a9059e2b3c5648ad30a3e2f245238d831a0239743089129061224143188fe30e4203c4441818113362e7a004c97d000a018c0038ff5102e000c04888cf01da071428f847d07560024494802f175a0f447028645057e42841fe8b710ff61904126400992fa0004003800301e607c4160804b02d609ec14d815f237a07cc59d857f095e20041f88214800f002400381310a3e018c00280011dbe000c5e78ff5102e024412b869507ee3d4c5e3845f00320aec54489e70e921d2c5bb809f267609941cb40078002018c6c780050a5e00247a98edf1fea205c0018bcf01221f4c098851f0c22095c5e3845f000e1c640058add15b62b7c4f389cb159627c473987490e96443417d80252b4e270409a8023055a04141f4933b072e05441348076801700040318d8f000a117c0018bcf1fea205c04882570c223b0469780f10922006451c8ad115922a244f389cb1ce61a1c3a4809f26760e5c134826511261dac27185ee800f147c7a9800721410026002806300121a5476f8ff5102e2f1c098800f1792002c98d8928801f000400181310a3e117c34a809100de11f4024810107561ff427380bf13ce190c56e94cb0531002e0008063000a363c7fa881700062f3c28f83f71dbe024412b845f21422f246cc8b6b15c20ff42068e5d02a6073423e4009800a00040318d8f00123b7c7fa881700062f3c04887d3178e117c12b81310a3e1be406c91bb24962dac36786cd15b61d243a5840d003e27c431189c1055a0fa2004cedf178e00240e2847c801300044be8063000a363c07688cf0a3e18947fa881700062f3c04881010756400c3d989e513ce42845438acb15ba190447688ef192e2d8c760936d01720c2c37280bf11860c3c05a86b6800725f4031800f00061e9412881e31efa01ac83c800905ca08ac05f80eb1ab23d4a004c06312fa000c0358bad001e0024016897d0012000c03589290562233c0e8400992fa018c002800300d624a476f84050f4a003c13088ef264e4fdc98d8acf1592)) (q (ReplayFast.packedGroup 6 0x25f40008007000a0a1c00781950d2a0374048879b001624a473380588017002c56d8acb0021002e002800912fa002c006401192fa000400180071b1e00240318005001e0a1c0069279214201bc00883d308ea065434a80dd01221e6c7958e5b03161b3411b82c705a6096c34f92d4802300040018009000a25f423e800f032a03740488edf0b260f8a007c0010006001c00280631b1e002400682871fea091c0078929175a016495282ff0571003e001800100c60024002800f1fea0034143847500221a545df8013159e2b445648a891ce62a6c680926115de4e1c66e82a1120e07ec2f182c90601004e00480030002363c0028063001e091c7fa800d050e3a4ca4f86cf0d9a08dc08a8b9503fd0046001800100c6001c0028009001e3b7c7fa8287001a49e4850867b056602445e78011159e2b445648a891ce62a6c680808d24c2085c0d8401180060004031897d1b1e00140038009001e3b7c143800d24f2428433d82b3179e11d41238ff51d26527c36786cd119e08dc28f82d71c26473a006c0010006001c0318009000a25f4143800d002224a402c8adb264e2b2c76f8f2b07fa004c00a8695002e1e6c048816105d603bc0134017801200040018063000e00144be800d002224a414388cf0a3e004c7a98611002a1a54032805915b62b2c795841915be39cc56e8d83148e387c469809102c2029200ac0090002018c4be8003000a001c0088929050e2eb402c8adb15963cac20b92a500263d4c1828a930da642841fe93271dbe2b8c4a48adf1ce60a2400687530a5e1e8c07f80170f3a098419a8015111e121c34485df2815005e4be8001000600140318d8f0012001c0088929050e2eb402c8adb15963cac20c8417254a004c7a986db003e270499388cf0a3e184426586d315be39cc54b93871116339c04c85b30fd5004e001897d0002001c00282870022016456f8e73125200340ca869501ba0bb2008c001000625f46c7800500c60024003800d050e004410d81f1119e024428f80131ea6184400c879b07ee005c5678ad11592291c7398a9b1a024a2c7f4888b1d82241c16a801f088e113436e8a2907e6386c14e8b08803300040018005000e00244be8011119e147c0098f530c2207c41438019159e2b445648d831536340493f8d2f1d82241c071844d14360fcc14e87e90e9a1d3c289809f0ca50066000800312fa018c6c78009000a001c0098f530022233c28f83d308ea0a1c7958e5b24b244340c58237059a0b4c00c87eb0fd21d3400d8adf1ce6223c2d98c9f0bdd006e002927f1a5e3b041f3856c803300040018009000a001c1438a9b152e2b7c5548d2f1d820b5417b40178002000c4be8d8f00c60014003800900263d4c0068011119e147c10d809107a611d41438f2b1cb644340c58237059a0b4c74e92d515522acc3808703152e25bc3f587e901c63e82009c001000625f400380631b1e0024002801103e2003410d8091032a1a543cd88cf0a3e0a1c55690a1035a0534116847d0756040402483f70c4a0f4c23a804f0e06004c46188c50e9a1d3c3df8275017a299c4d089f9002e2b3c564898712da340409180c10349005e0048063000a3cac72d818b0dbe017c10540139b1e0004001897d000e018c00280090022003410d8091032a1a543cd88cf0a3e0a1c5568625009e1b9435985630e0608b423e83ab020201241fb847505061f9c05084651536261405e8ad102462684795818303b90046000800300c6001400380091b1e00341438edf178e414422f8add15b62b7c95289e7159639cc8588f2b081e00447a9830520ee1b6c4588031144e004c04880170d2a1e6c75e8257270e178c2b6812b05061d3c0b68103267609a4801401780c600240028003000225f40068edf20a22b6c5658f2b07fa004c04887a3119e147c2c9847d03a6046c021821f052e1dcc14696751a75004e035897c80230004001806312fa00246c78005000e0a1c22f905115b62b2c795840f21622b7c73992a5001a18940ca828f0d2a0244704879b145e3af2006c0030002018c6c78009000e00141438ff5048e003c76f801112522eb402c92a505722b7456d859115122b2c54b956d293e33741fe8419053a018401a93a9138e284c17a82ab001a132c0fd8e130ed21e5431384e48023000c0008063000e0024002800f1dbe091c7fa847500223d4c0098091179e013404a821d002e2b445648a9b1a02022200bc009000600040318d8f1fea3a4ca4f86dd046d004e00180010012018c6c780050262147c0078edf050e091c0088f5308ea3fd413080130d2a2efc6e79339009a2a146628a870dba34045688aa9002d004e00181d903e2006c1778272802325f40008005000e000c004800f1dbe07c423a8247040e3fd4116847d119e147c010810101222f3c1d580950426004438c80130d2a01240148045159d004e4be87d703e207f407580430cf618a401d84a1156e471c0ba85f929a100460008003000a001c004851f08fa0a1c85092d31e022b741358044801f000c0318d8f000e0014004897d0002091c7fa828720a2117c56d83d9254a0ae45658a970b22527cad38cdd081e007c154886b07c5002e8e783e28013000c4904007814e000e031897d1b1e001400483d3000e1d4c0018091001624a419a81310a3e003c37c8bad0946090c56d8ae31596) (ReplayFast.packedGroup 0 0x4be800500c60024000800d1ea60a141f140018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473970 : (runProg 6 (evenMask 217) (s2473970,get4 s2473970 0) p2473970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h27 h44 h51 h58 h60 h61 h63 h64 h110 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473970 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2752 u113 113) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3616,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1483,(R Z4087 u60 60),Z1483,Z1483⟩,Z2049⟩,⟨⟨(R u71 Z303 71),Z2860,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z984,Z3773,Z984,Z984⟩,⟨(R Z1609 u64 64),(R Z4165 u60 60),(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2263⟩,⟨⟨(R u27 Z484 27),(R (R Z3210 u110 110) u122 122),(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1124 7),Z3917,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1742,(R u63 Z2399 63)⟩,⟨⟨(R u6 Z644 6),Z3425,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1307,Z3999,Z1307,Z1307⟩,Z1895,Z2627⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2770,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3654,Z863,Z863⟩,⟨Z1505,(R Z4107 u51 51),Z1505,Z1505⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2892,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1013,Z3823,Z1013,Z1013⟩,Z1627,Z2287⟩,⟨⟨(R Z551 u44 44),Z3309,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1158,(R Z3933 u60 60),Z1158,Z1158⟩,Z1784,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3472,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1376 27),Z4020,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z1926,Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2793,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3701,Z896,Z896⟩,⟨Z1525,(R Z4126 u51 51),Z1525,Z1525⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z422,Z2911,Z422,Z422⟩,⟨(R Z1051 u69 69),Z3854,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),Z2331⟩,⟨⟨Z574,Z3331,Z574,Z574⟩,⟨Z1194,Z3958,Z1194,Z1194⟩,(R Z1825 u44 44),(R Z2485 u110 110)⟩,⟨⟨(R u71 Z729 71),Z3517,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,Z4038,Z1418,Z1418⟩,(R u7 Z1976 7),Z2691⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u63 Z2820 63),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3739,Z951,Z951⟩,⟨(R u63 Z1549 63),(R Z4144 u60 60),(R u63 Z1549 63),(R u63 Z1549 63)⟩,(R u123 Z2215 123)⟩,⟨⟨Z454,Z3096,Z454,Z454⟩,⟨(R u70 Z1089 70),Z3885,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1707,Z2353⟩,⟨⟨Z609,Z3384,Z609,Z609⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3975,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1851,Z2560⟩,⟨⟨Z769,Z3570,Z769,Z769⟩,⟨(R Z1450 u61 61),Z4056,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2016,Z2712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3620,Z814,Z814⟩,⟨Z1487,Z4092,Z1487,Z1487⟩,Z2060⟩,⟨⟨(R u71 Z311 71),Z2866,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z991,Z3778,Z991,Z991⟩,(R Z1613 u64 64),Z2267⟩,⟨⟨Z496,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z496,Z496⟩,⟨(R u7 Z1130 7),Z3921,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,Z2410⟩,⟨⟨(R u6 Z651 6),Z3436,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4003 u51 51),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1904 u69 69),(R u123 Z2637 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2780,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3663,Z873,Z873⟩,⟨Z1510,Z4113,Z1510,Z1510⟩,Z2124⟩,⟨⟨(R u1 Z376 1),Z2899,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z3827,Z1022,Z1022⟩,Z1634,(R Z2299 u61 61)⟩,⟨⟨Z555,(R Z3313 u127 127),Z555,Z555⟩,⟨Z1168,Z3941,Z1168,Z1168⟩,Z1796,Z2466⟩,⟨⟨(R u7 Z700 7),Z3489,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1381 27),Z4024,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u70 Z1944 70),Z2679⟩⟩,⟨⟨⟨Z161,Z2800,Z161,Z161⟩,⟨(R u27 Z900 27),Z3712,(R u27 Z900 27),(R u27 Z900 27)⟩,⟨Z1532,Z4130,Z1532,Z1532⟩,Z2183⟩,⟨⟨Z431,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z431,Z431⟩,⟨(R u6 Z1060 6),Z3873,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),Z2335⟩,⟨⟨Z578,Z3339,Z578,Z578⟩,⟨Z1202,Z3963,Z1202,Z1202⟩,Z1830,(R u57 Z2496 57)⟩,⟨⟨Z739,Z3534,Z739,Z739⟩,⟨(R Z1422 u91 91),(R Z4042 u51 51),(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z1988 71),Z2695⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2835,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z956,Z3749,Z956,Z956⟩,⟨Z1562,Z4149,Z1562,Z1562⟩,Z2251⟩,⟨⟨Z463,Z3158,Z463,Z463⟩,⟨(R u70 Z1097 70),Z3901,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1718,Z2384⟩,⟨⟨Z616,Z3390,Z616,Z616⟩,⟨Z1269,Z3983,Z1269,Z1269⟩,Z1866,(R Z2566 u58 58)⟩,⟨⟨Z777,Z3577,Z777,Z777⟩,⟨(R Z1454 u61 61),(R Z4060 u60 60),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2023,(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3635,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1492,(R Z4096 u51 51),Z1492,Z1492⟩,(R u57 Z2067 57)⟩,⟨⟨Z315,(R Z2884 u64 64),Z315,Z315⟩,⟨Z998,Z3793,Z998,Z998⟩,Z1618,Z2271⟩,⟨⟨(R Z524 u91 91),Z3301,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u71 Z1144 71),Z3925,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1757,Z2419⟩,⟨⟨(R u70 Z664 70),Z3443,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1328 27),Z4008,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u6 Z1914 6),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2784,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3670,Z880,Z880⟩,⟨Z1514,(R Z4117 u51 51),Z1514,Z1514⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u1 Z385 1),Z2903,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1034,Z3831,Z1034,Z1034⟩,Z1638,Z2317⟩,⟨⟨Z565,Z3318,Z565,Z565⟩,⟨Z1176,Z3946,Z1176,Z1176⟩,Z1800,Z2470⟩,⟨⟨(R u7 Z706 7),Z3500,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1389,Z4028,Z1389,Z1389⟩,Z1958,Z2683⟩⟩,⟨⟨⟨Z187,Z2804,Z187,Z187⟩,⟨Z925,Z3718,Z925,Z925⟩,⟨Z1537,Z4135,Z1537,Z1537⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z440,(R (R u123 (R Z3050 u91 91) 123) u127 127),Z440,Z440⟩,⟨(R u6 Z1069 6),Z3877,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1694,Z2340⟩,⟨⟨Z592,Z3353,Z592,Z592⟩,⟨Z1212,(R Z3967 u51 51),Z1212,Z1212⟩,Z1839,(R Z2511 u51 51)⟩,⟨⟨Z751,Z3546,Z751,Z751⟩,⟨(R Z1426 u91 91),Z4046,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u71 Z1997 71),Z2699⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2844,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z973,Z3758,Z973,Z973⟩,⟨(R (R Z1585 u91 91) u127 127),(R Z4154 u51 51),(R (R Z1585 u91 91) u127 127),(R (R Z1585 u91 91) u127 127)⟩,Z2255⟩,⟨⟨Z471,(R (R (R Z3181 u58 58) u61 61) u64 64),Z471,Z471⟩,⟨(R u70 Z1103 70),Z3905,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1724,(R u63 Z2388 63)⟩,⟨⟨Z625,Z3408,Z625,Z625⟩,⟨Z1280,Z3989,Z1280,Z1280⟩,Z1880,Z2583⟩,⟨⟨Z786,Z3591,Z786,Z786⟩,⟨Z1468,Z4079,Z1468,Z1468⟩,Z2034,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3645,Z854,Z854⟩,⟨Z1497,Z4100,Z1497,Z1497⟩,(R u57 Z2076 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2888,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z3805,Z1002,Z1002⟩,Z1622,Z2280⟩,⟨⟨Z528,Z3305,Z528,Z528⟩,⟨(R u71 Z1152 71),Z3929,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1775,Z2435⟩,⟨⟨(R u70 Z676 70),Z3458,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4015,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u6 Z1921 6),Z2663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2788,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3689,Z889,Z889⟩,⟨Z1519,Z4121,Z1519,Z1519⟩,Z2158⟩,⟨⟨(R u65 Z399 65),Z2907,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z3837,Z1041,Z1041⟩,(R u1 Z1647 1),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z569,Z3323,Z569,Z569⟩,⟨Z1187,Z3953,Z1187,Z1187⟩,Z1811,Z2481⟩,⟨⟨(R u71 Z721 71),Z3509,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1414,Z4034,Z1414,Z1414⟩,(R u7 Z1968 7),Z2687⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2809,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z945 u91 91),Z3724,(R Z945 u91 91),(R Z945 u91 91)⟩,⟨(R u63 (R u27 Z1541 27) 63),Z4140,(R u63 (R u27 Z1541 27) 63),(R u63 (R u27 Z1541 27) 63)⟩,Z2201⟩,⟨⟨Z448,(R u123 Z3086 123),Z448,Z448⟩,⟨(R u6 Z1076 6),Z3881,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,Z2345⟩,⟨⟨(R Z602 u5 5),Z3376,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3971,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1847,Z2547⟩,⟨⟨Z760,Z3564,Z760,Z760⟩,⟨Z1433,Z4052,Z1433,Z1433⟩,(R u71 Z2003 71),Z2704⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2856 u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z978,Z3762,Z978,Z978⟩,⟨Z1595,(R Z4159 u60 60),Z1595,Z1595⟩,Z2259⟩,⟨⟨(R u27 Z477 27),(R (R Z3206 u122 122) u125 125),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1116 7),Z3911,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1731,(R u63 Z2394 63)⟩,⟨⟨(R u6 Z635 6),Z3415,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1292 u58 58),Z3995,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z795 1),Z3602,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4083,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2042,(R (R Z2747 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2753,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z808 1),Z3617,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1484,Z4088,Z1484,Z1484⟩,Z2051⟩,⟨⟨(R u71 Z308 71),Z2862,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z988,Z3774,Z988,Z988⟩,(R Z1610 u64 64),Z2264⟩,⟨⟨(R u27 Z486 27),(R u63 Z3231 63),(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u7 Z1126 7),Z3918,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1743,(R u63 Z2401 63)⟩,⟨⟨(R u6 Z647 6),Z3432,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1309,Z4000,Z1309,Z1309⟩,(R Z1900 u69 69),(R u123 Z2628 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2771,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3656,Z866,Z866⟩,⟨Z1506,Z4108,Z1506,Z1506⟩,Z2086⟩,⟨⟨Z368,Z2895,Z368,Z368⟩,⟨Z1015,Z3824,Z1015,Z1015⟩,Z1628,Z2289⟩,⟨⟨(R Z552 u44 44),Z3310,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1163,(R Z3934 u60 60),Z1163,Z1163⟩,Z1786,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z694 7),Z3475,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1377 27),Z4021,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u70 Z1935 70),Z2676⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2794,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3707,Z897,Z897⟩,⟨Z1526,Z4127,Z1526,Z1526⟩,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨Z424,(R u57 Z2926 57),Z424,Z424⟩,⟨(R Z1053 u69 69),Z3861,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),Z2332⟩,⟨⟨Z575,Z3333,Z575,Z575⟩,⟨Z1196,Z3959,Z1196,Z1196⟩,Z1826,Z2486⟩,⟨⟨(R u71 Z730 71),Z3519,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1419,Z4039,Z1419,Z1419⟩,(R u7 Z1977 7),Z2692⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u63 Z2821 63),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3742,Z952,Z952⟩,⟨(R u63 Z1550 63),Z4145,(R u63 Z1550 63),(R u63 Z1550 63)⟩,(R u123 Z2216 123)⟩,⟨⟨Z457,Z3097,Z457,Z457⟩,⟨(R u70 Z1091 70),Z3886,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1710,Z2354⟩,⟨⟨Z610,Z3385,Z610,Z610⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3976,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1852,(R Z2562 u58 58)⟩,⟨⟨Z771,Z3572,Z771,Z771⟩,⟨(R Z1451 u61 61),(R Z4057 u51 51),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2017,Z2713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2757,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3625,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1488,Z4093,Z1488,Z1488⟩,Z2061⟩,⟨⟨(R u71 Z312 71),(R Z2880 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z3780,Z994,Z994⟩,Z1614,Z2268⟩,⟨⟨Z501,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z501,Z501⟩,⟨Z1132,Z3922,Z1132,Z1132⟩,Z1747,Z2412⟩,⟨⟨(R u6 Z653 6),Z3437,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4004 u51 51),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1905,(R u123 Z2638 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2781,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3665,Z875,Z875⟩,⟨Z1511,Z4114,Z1511,Z1511⟩,Z2126⟩,⟨⟨(R u1 Z377 1),Z2900,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1025 u5 5),Z3828,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,(R Z2300 u61 61)⟩,⟨⟨Z556,(R Z3314 u127 127),Z556,Z556⟩,⟨Z1170,Z3942,Z1170,Z1170⟩,Z1797,Z2467⟩,⟨⟨(R u7 Z701 7),Z3491,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u27 Z1383 27),Z4025,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u70 Z1947 70),Z2680⟩⟩,⟨⟨⟨Z162,Z2801,Z162,Z162⟩,⟨(R u27 Z903 27),Z3713,(R u27 Z903 27),(R u27 Z903 27)⟩,⟨Z1533,Z4132,Z1533,Z1533⟩,Z2185⟩,⟨⟨Z433,(R u123 (R u121 Z3027 121) 123),Z433,Z433⟩,⟨(R u6 Z1063 6),Z3874,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),Z2336⟩,⟨⟨Z579,Z3341,Z579,Z579⟩,⟨Z1204,Z3964,Z1204,Z1204⟩,Z1835,(R u57 Z2497 57)⟩,⟨⟨Z745,Z3540,Z745,Z745⟩,⟨(R Z1423 u91 91),Z4043,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u71 Z1991 71),Z2696⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2836,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z3754,Z963,Z963⟩,⟨Z1563,(R Z4150 u60 60),Z1563,Z1563⟩,Z2252⟩,⟨⟨Z466,Z3178,Z466,Z466⟩,⟨(R u70 Z1099 70),Z3902,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1720,(R u63 Z2385 63)⟩,⟨⟨Z618,Z3403,Z618,Z618⟩,⟨Z1274,Z3984,Z1274,Z1274⟩,Z1869,(R Z2567 u58 58)⟩,⟨⟨Z778,Z3578,Z778,Z778⟩,⟨Z1456,Z4061,Z1456,Z1456⟩,Z2025,(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3641,Z845,Z845⟩,⟨Z1493,Z4097,Z1493,Z1493⟩,(R u57 Z2070 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2885 u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z3794,Z999,Z999⟩,Z1619,Z2273⟩,⟨⟨(R Z525 u91 91),Z3302,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u71 Z1146 71),Z3926,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1769 u51 51),Z2421⟩,⟨⟨(R u70 Z667 70),Z3445,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1334 27),(R Z4009 u60 60),(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u6 Z1915 6),Z2647⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2785,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3671,Z882,Z882⟩,⟨Z1516,Z4118,Z1516,Z1516⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u1 Z386 1),Z2904,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1035,Z3832,Z1035,Z1035⟩,Z1639,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z566,Z3319,Z566,Z566⟩,⟨Z1178,Z3947,Z1178,Z1178⟩,Z1802,Z2471⟩,⟨⟨(R u71 Z714 71),Z3501,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,(R Z4029 u60 60),Z1392,Z1392⟩,(R u7 Z1962 7),Z2684⟩⟩,⟨⟨⟨Z188,Z2805,Z188,Z188⟩,⟨Z928,Z3719,Z928,Z928⟩,⟨(R u63 Z1538 63),Z4136,(R u63 Z1538 63),(R u63 Z1538 63)⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z442,(R u123 Z3083 123),Z442,Z442⟩,⟨(R u6 Z1071 6),Z3878,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,Z2341⟩,⟨⟨Z596,Z3372,Z596,Z596⟩,⟨Z1213,(R Z3968 u51 51),Z1213,Z1213⟩,Z1841,Z2541⟩,⟨⟨Z752,Z3547,Z752,Z752⟩,⟨Z1428,Z4049,Z1428,Z1428⟩,(R u71 Z1999 71),Z2700⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2845,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z975,Z3759,Z975,Z975⟩,⟨(R (R Z1586 u91 91) u127 127),(R (R Z4155 u51 51) u60 60),(R (R Z1586 u91 91) u127 127),(R (R Z1586 u91 91) u127 127)⟩,Z2256⟩,⟨⟨Z472,(R (R Z3183 u58 58) u61 61),Z472,Z472⟩,⟨Z1105,Z3906,Z1105,Z1105⟩,Z1725,Z2389⟩,⟨⟨(R Z627 u69 69),Z3410,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1281,Z3990,Z1281,Z1281⟩,Z1881,Z2586⟩,⟨⟨Z787,Z3593,Z787,Z787⟩,⟨(R (R Z1476 u89 89) u125 125),Z4080,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2035,Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2766,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3651,Z856,Z856⟩,⟨Z1499,Z4103,Z1499,Z1499⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2889,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z3806,Z1003,Z1003⟩,Z1623,Z2281⟩,⟨⟨Z530,Z3306,Z530,Z530⟩,⟨(R u71 Z1153 71),Z3930,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1777,Z2444⟩,⟨⟨(R Z682 u110 110),Z3469,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4016,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u6 Z1923 6),Z2666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2790,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3690,Z892,Z892⟩,⟨Z1520,Z4123,Z1520,Z1520⟩,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u65 Z405 65),Z2908,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z3839,Z1043,Z1043⟩,(R u1 Z1649 1),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z570,Z3325,Z570,Z570⟩,⟨Z1189,Z3954,Z1189,Z1189⟩,(R Z1821 u44 44),(R Z2482 u110 110)⟩,⟨⟨(R u71 Z723 71),Z3510,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1415,Z4035,Z1415,Z1415⟩,(R u7 Z1971 7),Z2688⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2810,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z948 u91 91),Z3733,(R Z948 u91 91),(R Z948 u91 91)⟩,⟨(R u63 Z1543 63),(R Z4141 u51 51),(R u63 Z1543 63),(R u63 Z1543 63)⟩,(R u123 Z2202 123)⟩,⟨⟨Z450,(R u123 Z3087 123),Z450,Z450⟩,⟨(R u6 Z1077 6),Z3882,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,Z2346⟩,⟨⟨(R Z604 u5 5),Z3378,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1223 57),Z3972,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1848,Z2548⟩,⟨⟨Z761,Z3566,Z761,Z761⟩,⟨Z1436,Z4053,Z1436,Z1436⟩,(R u71 Z2004 71),Z2706⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z2857 u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z3763,Z979,Z979⟩,⟨Z1599,Z4160,Z1599,Z1599⟩,Z2260⟩,⟨⟨Z478,(R (R (R Z3207 u110 110) u122 122) u125 125),Z478,Z478⟩,⟨(R u7 Z1118 7),Z3913,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1733,Z2395⟩,⟨⟨(R u6 Z638 6),Z3417,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1293 u58 58),Z3996,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z798 1),Z3613,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4084 u51 51),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2043,(R (R Z2748 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2754,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z809 1),Z3618,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1485,Z4090,Z1485,Z1485⟩,Z2054⟩,⟨⟨(R u71 Z309 71),Z2863,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z989,Z3775,Z989,Z989⟩,(R Z1611 u64 64),Z2265⟩,⟨⟨(R u27 Z490 27),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u7 Z1127 7),Z3919,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1744,Z2404⟩,⟨⟨(R u6 Z648 6),Z3433,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1312,Z4001,Z1312,Z1312⟩,(R Z1901 u69 69),(R u123 Z2629 123)⟩⟩,⟨⟨⟨Z35,Z2776,Z35,Z35⟩,⟨Z868,Z3658,Z868,Z868⟩,⟨Z1508,Z4109,Z1508,Z1508⟩,Z2117⟩,⟨⟨(R u1 Z370 1),Z2896,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1017,Z3825,Z1017,Z1017⟩,Z1629,Z2294⟩,⟨⟨(R Z553 u44 44),(R Z3311 u127 127),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1164,Z3935,Z1164,Z1164⟩,Z1794,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3481,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1378 27),Z4022,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u70 Z1938 70),Z2677⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2796,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3708,Z898,Z898⟩,⟨Z1528,Z4128,Z1528,Z1528⟩,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨Z425,(R u57 Z2927 57),Z425,Z425⟩,⟨(R Z1055 u69 69),Z3866,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1661,Z2333⟩,⟨⟨Z576,Z3335,Z576,Z576⟩,⟨Z1198,Z3960,Z1198,Z1198⟩,Z1827,(R Z2487 u110 110)⟩,⟨⟨(R u71 Z732 71),Z3522,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1420,Z4040,Z1420,Z1420⟩,(R u7 Z1978 7),Z2693⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2829 u51 51),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z953,Z3743,Z953,Z953⟩,⟨(R u63 (R u27 Z1552 27) 63),(R Z4147 u51 51),(R u63 (R u27 Z1552 27) 63),(R u63 (R u27 Z1552 27) 63)⟩,(R Z2218 u105 105)⟩,⟨⟨Z459,Z3098,Z459,Z459⟩,⟨(R u70 Z1093 70),Z3896,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1715,Z2382⟩,⟨⟨Z612,Z3386,Z612,Z612⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3980,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1855,(R Z2563 u58 58)⟩,⟨⟨Z772,Z3574,Z772,Z772⟩,⟨(R Z1452 u61 61),Z4058,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2019,Z2716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2758,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3632,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1490,Z4094,Z1490,Z1490⟩,Z2062⟩,⟨⟨(R u71 Z313 71),(R Z2881 u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3782,Z995,Z995⟩,Z1616,Z2269⟩,⟨⟨Z507,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z507,Z507⟩,⟨(R u71 Z1139 71),Z3923,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1748,Z2413⟩,⟨⟨Z656,Z3439,Z656,Z656⟩,⟨(R (R Z1320 u89 89) u122 122),Z4006,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1909 6),Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2782,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3666,Z876,Z876⟩,⟨Z1512,Z4115,Z1512,Z1512⟩,Z2135⟩,⟨⟨(R u1 Z379 1),Z2901,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z3829,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,(R Z2301 u61 61)⟩,⟨⟨Z557,(R Z3315 u127 127),Z557,Z557⟩,⟨Z1172,Z3944,Z1172,Z1172⟩,Z1798,Z2468⟩,⟨⟨(R u7 Z703 7),Z3495,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1386,(R Z4026 u51 51),Z1386,Z1386⟩,(R u70 Z1950 70),Z2681⟩⟩,⟨⟨⟨Z163,Z2802,Z163,Z163⟩,⟨(R u27 Z909 27),Z3715,(R u27 Z909 27),(R u27 Z909 27)⟩,⟨Z1534,Z4133,Z1534,Z1534⟩,Z2188⟩,⟨⟨Z434,(R u123 (R u121 Z3028 121) 123),Z434,Z434⟩,⟨(R u6 Z1065 6),Z3875,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1687 u105 105) u113 113),Z2337⟩,⟨⟨Z580,Z3351,Z580,Z580⟩,⟨Z1207,Z3965,Z1207,Z1207⟩,Z1836,(R u57 Z2505 57)⟩,⟨⟨Z746,Z3543,Z746,Z746⟩,⟨(R Z1424 u91 91),Z4044,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u71 Z1993 71),Z2697⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2838,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z964,Z3756,Z964,Z964⟩,⟨(R (R Z1582 u91 91) u127 127),Z4151,(R (R Z1582 u91 91) u127 127),(R (R Z1582 u91 91) u127 127)⟩,Z2253⟩,⟨⟨Z468,(R (R (R Z3179 u58 58) u61 61) u64 64),Z468,Z468⟩,⟨(R u70 Z1100 70),Z3903,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1721,Z2386⟩,⟨⟨Z619,Z3405,Z619,Z619⟩,⟨Z1275,Z3987,Z1275,Z1275⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨Z781,Z3579,Z781,Z781⟩,⟨Z1457,Z4077,Z1457,Z1457⟩,Z2028,(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3642,Z847,Z847⟩,⟨Z1494,Z4098,Z1494,Z1494⟩,(R u57 Z2072 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2886,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3801,Z1000,Z1000⟩,Z1620,Z2274⟩,⟨⟨(R Z526 u91 91),Z3303,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u71 Z1148 71),(R Z3927 u51 51),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1773,(R Z2433 u127 127)⟩,⟨⟨(R u70 Z670 70),Z3446,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4010 u60 60),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u6 Z1918 6),Z2659⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2786,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3684,Z884,Z884⟩,⟨Z1517,Z4119,Z1517,Z1517⟩,(R Z2142 u58 58)⟩,⟨⟨Z391,Z2905,Z391,Z391⟩,⟨Z1037,Z3833,Z1037,Z1037⟩,Z1640,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z567,Z3320,Z567,Z567⟩,⟨Z1181,Z3948,Z1181,Z1181⟩,Z1803,Z2479⟩,⟨⟨(R u71 Z717 71),Z3505,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1412,Z4030,Z1412,Z1412⟩,(R u7 Z1965 7),Z2685⟩⟩,⟨⟨⟨Z189,Z2806,Z189,Z189⟩,⟨Z931,Z3721,Z931,Z931⟩,⟨(R u27 Z1539 27),(R Z4137 u60 60),(R u27 Z1539 27),(R u27 Z1539 27)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z443,(R u123 Z3084 123),Z443,Z443⟩,⟨(R u6 Z1073 6),Z3879,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,Z2342⟩,⟨⟨Z599,Z3373,Z599,Z599⟩,⟨Z1214,Z3969,Z1214,Z1214⟩,Z1842,Z2544⟩,⟨⟨Z755,Z3550,Z755,Z755⟩,⟨Z1430,Z4050,Z1430,Z1430⟩,(R u71 Z2000 71),Z2701⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z2853 u127 127),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z976,Z3760,Z976,Z976⟩,⟨Z1587,(R Z4156 u51 51),Z1587,Z1587⟩,Z2257⟩,⟨⟨Z473,Z3199,Z473,Z473⟩,⟨Z1110,Z3907,Z1110,Z1110⟩,Z1727,(R u63 Z2390 63)⟩,⟨⟨(R Z628 u69 69),Z3412,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1283,Z3993,Z1283,Z1283⟩,Z1883,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z789,Z3596,Z789,Z789⟩,⟨(R (R Z1477 u89 89) u125 125),Z4081,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2038,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3652,Z858,Z858⟩,⟨Z1500,Z4105,Z1500,Z1500⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2890,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3816,Z1004,Z1004⟩,Z1625,Z2283⟩,⟨⟨Z538,Z3307,Z538,Z538⟩,⟨(R u71 Z1155 71),Z3931,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1778,Z2450⟩,⟨⟨Z686,Z3470,Z686,Z686⟩,⟨(R (R u27 Z1348 27) u59 59),Z4018,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u6 Z1924 6),(R (R Z2671 u51 51) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2791,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3691,Z894,Z894⟩,⟨Z1522,Z4124,Z1522,Z1522⟩,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2909,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1045,Z3840,Z1045,Z1045⟩,(R u1 Z1650 1),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z571,Z3327,Z571,Z571⟩,⟨Z1191,Z3956,Z1191,Z1191⟩,(R Z1823 u44 44),(R Z2483 u110 110)⟩,⟨⟨(R u71 Z726 71),Z3512,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1416,Z4036,Z1416,Z1416⟩,(R u7 Z1973 7),Z2689⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u63 Z2814 63),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z949 u91 91),Z3735,(R Z949 u91 91),(R Z949 u91 91)⟩,⟨(R u63 Z1544 63),Z4142,(R u63 Z1544 63),(R u63 Z1544 63)⟩,(R u123 Z2206 123)⟩,⟨⟨Z451,(R u123 Z3088 123),Z451,Z451⟩,⟨Z1079,Z3883,Z1079,Z1079⟩,Z1704,Z2348⟩,⟨⟨(R Z606 u5 5),Z3380,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u57 Z1225 57),(R Z3973 u60 60),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1849,Z2551⟩,⟨⟨Z763,Z3568,Z763,Z763⟩,⟨Z1440,Z4054,Z1440,Z1440⟩,Z2005,Z2707⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2858 u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z3765,Z980,Z980⟩,⟨Z1601,(R Z4162 u60 60),Z1601,Z1601⟩,Z2261⟩,⟨⟨(R u27 Z480 27),(R (R Z3208 u110 110) u125 125),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1120 7),Z3914,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1736,(R u63 Z2396 63)⟩,⟨⟨(R u6 Z641 6),Z3420,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1294 u58 58),Z3997,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z802 1),Z3614,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1481,Z4085,Z1481,Z1481⟩,Z2045,(R Z2750 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2755,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),Z3619,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1486,Z4091,Z1486,Z1486⟩,Z2059⟩,⟨⟨(R u71 Z310 71),Z2865,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,Z3776,Z990,Z990⟩,(R Z1612 u64 64),Z2266⟩,⟨⟨(R u27 Z493 27),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u7 Z1129 7),Z3920,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1745,Z2409⟩,⟨⟨(R u6 Z650 6),Z3434,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4002,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1902 u69 69),Z2630⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2779,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3661,Z872,Z872⟩,⟨Z1509,(R Z4110 u60 60),Z1509,Z1509⟩,Z2122⟩,⟨⟨(R u1 Z373 1),Z2897,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,Z3826,Z1019,Z1019⟩,Z1633,(R Z2297 u61 61)⟩,⟨⟨Z554,(R Z3312 u127 127),Z554,Z554⟩,⟨Z1167,Z3936,Z1167,Z1167⟩,Z1795,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3488,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1380 27),Z4023,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u70 Z1941 70),Z2678⟩⟩,⟨⟨⟨Z141,Z2797,Z141,Z141⟩,⟨Z899,Z3710,Z899,Z899⟩,⟨Z1531,(R Z4129 u60 60),Z1531,Z1531⟩,Z2170⟩,⟨⟨Z427,(R u57 Z2928 57),Z427,Z427⟩,⟨Z1057,Z3868,Z1057,Z1057⟩,(R u65 Z1670 65),Z2334⟩,⟨⟨Z577,Z3337,Z577,Z577⟩,⟨Z1200,Z3961,Z1200,Z1200⟩,Z1828,(R u57 Z2493 57)⟩,⟨⟨Z735,Z3524,Z735,Z735⟩,⟨Z1421,Z4041,Z1421,Z1421⟩,Z1979,Z2694⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2833,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z955,Z3746,Z955,Z955⟩,⟨(R u63 (R u27 Z1553 27) 63),Z4148,(R u63 (R u27 Z1553 27) 63),(R u63 (R u27 Z1553 27) 63)⟩,Z2250⟩,⟨⟨Z460,(R Z3104 u122 122),Z460,Z460⟩,⟨(R u70 Z1095 70),Z3897,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1716,Z2383⟩,⟨⟨Z613,Z3388,Z613,Z613⟩,⟨(R u57 Z1234 57),Z3981,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,(R Z2565 u58 58)⟩,⟨⟨Z775,Z3575,Z775,Z775⟩,⟨(R Z1453 u61 61),Z4059,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2022,(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3633,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1491,Z4095,Z1491,Z1491⟩,Z2063⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2883 u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z996,Z3783,Z996,Z996⟩,Z1617,Z2270⟩,⟨⟨(R Z521 u91 91),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1142 71),Z3924,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,Z2415⟩,⟨⟨(R u70 Z661 70),Z3441,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1321 u122 122),Z4007,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1912 6),(R u123 Z2640 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2783,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3668,Z878,Z878⟩,⟨Z1513,Z4116,Z1513,Z1513⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u1 Z382 1),Z2902,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z3830,Z1032,Z1032⟩,Z1637,(R Z2302 u61 61)⟩,⟨⟨Z560,Z3317,Z560,Z560⟩,⟨Z1174,Z3945,Z1174,Z1174⟩,Z1799,Z2469⟩,⟨⟨(R u7 Z704 7),Z3498,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1387,Z4027,Z1387,Z1387⟩,(R Z1952 u110 110),Z2682⟩⟩,⟨⟨⟨Z164,Z2803,Z164,Z164⟩,⟨(R Z921 u51 51),Z3716,(R Z921 u51 51),(R Z921 u51 51)⟩,⟨(R u27 Z1535 27),(R Z4134 u51 51),(R u27 Z1535 27),(R u27 Z1535 27)⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z437,(R u123 (R u121 Z3039 121) 123),Z437,Z437⟩,⟨(R u6 Z1067 6),Z3876,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2339⟩,⟨⟨Z590,Z3352,Z590,Z590⟩,⟨Z1210,Z3966,Z1210,Z1210⟩,Z1837,(R u57 Z2506 57)⟩,⟨⟨Z749,Z3545,Z749,Z749⟩,⟨(R Z1425 u91 91),(R Z4045 u60 60),(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u71 Z1994 71),Z2698⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2839,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z972,Z3757,Z972,Z972⟩,⟨(R (R Z1583 u91 91) u127 127),(R Z4153 u51 51),(R (R Z1583 u91 91) u127 127),(R (R Z1583 u91 91) u127 127)⟩,Z2254⟩,⟨⟨Z469,(R (R (R Z3180 u58 58) u61 61) u64 64),Z469,Z469⟩,⟨(R u70 Z1102 70),Z3904,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1722,Z2387⟩,⟨⟨Z622,Z3407,Z622,Z622⟩,⟨Z1277,Z3988,Z1277,Z1277⟩,(R Z1875 u5 5),Z2580⟩,⟨⟨Z784,Z3589,Z784,Z784⟩,⟨Z1462,Z4078,Z1462,Z1462⟩,Z2033,(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3644,Z849,Z849⟩,⟨Z1496,(R Z4099 u60 60),Z1496,Z1496⟩,(R u57 Z2074 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2887,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3803,Z1001,Z1001⟩,Z1621,Z2276⟩,⟨⟨Z527,Z3304,Z527,Z527⟩,⟨(R u71 Z1150 71),(R Z3928 u51 51),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1774,(R Z2434 u127 127)⟩,⟨⟨(R u70 Z673 70),Z3452,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4011,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u6 Z1920 6),Z2660⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3686,Z886,Z886⟩,⟨Z1518,(R Z4120 u60 60),Z1518,Z1518⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u65 Z396 65),Z2906,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z3835,Z1039,Z1039⟩,(R u1 Z1644 1),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z568,Z3321,Z568,Z568⟩,⟨Z1184,Z3951,Z1184,Z1184⟩,Z1805,Z2480⟩,⟨⟨(R u71 Z720 71),Z3508,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1413,Z4032,Z1413,Z1413⟩,(R u7 Z1967 7),Z2686⟩⟩,⟨⟨⟨Z190,(R u63 Z2808 63),Z190,Z190⟩,⟨Z937,Z3722,Z937,Z937⟩,⟨(R u27 Z1540 27),Z4138,(R u27 Z1540 27),(R u27 Z1540 27)⟩,(R Z2196 u59 59)⟩,⟨⟨Z446,(R u123 Z3085 123),Z446,Z446⟩,⟨(R u6 Z1074 6),Z3880,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,Z2343⟩,⟨⟨(R Z601 u5 5),Z3375,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1215,Z3970,Z1215,Z1215⟩,Z1846,Z2545⟩,⟨⟨Z758,Z3563,Z758,Z758⟩,⟨Z1431,Z4051,Z1431,Z1431⟩,(R u71 Z2002 71),Z2703⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2854 u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z977,Z3761,Z977,Z977⟩,⟨Z1590,Z4158,Z1590,Z1590⟩,Z2258⟩,⟨⟨Z474,(R (R (R Z3205 u110 110) u122 122) u125 125),Z474,Z474⟩,⟨(R u7 Z1113 7),Z3908,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1730,(R u63 Z2392 63)⟩,⟨⟨Z633,Z3413,Z633,Z633⟩,⟨(R Z1291 u58 58),Z3994,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z792,Z3599,Z792,Z792⟩,⟨(R Z1478 u125 125),Z4082,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2039,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2768,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3653,Z860,Z860⟩,⟨Z1502,Z4106,Z1502,Z1502⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2891,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1006,Z3817,Z1006,Z1006⟩,Z1626,Z2285⟩,⟨⟨(R Z550 u44 44),Z3308,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1156 71),Z3932,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1780,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3471,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1375,Z4019,Z1375,Z1375⟩,(R u6 Z1925 6),Z2674⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3696,Z895,Z895⟩,⟨Z1523,Z4125,Z1523,Z1523⟩,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨Z421,Z2910,Z421,Z421⟩,⟨Z1048,Z3841,Z1048,Z1048⟩,(R u1 Z1653 1),Z2330⟩,⟨⟨Z572,Z3328,Z572,Z572⟩,⟨Z1193,Z3957,Z1193,Z1193⟩,(R Z1824 u44 44),(R Z2484 u110 110)⟩,⟨⟨(R u71 Z727 71),Z3515,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1417,Z4037,Z1417,Z1417⟩,(R u7 Z1974 7),Z2690⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u63 Z2815 63),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z950 u91 91),Z3737,(R Z950 u91 91),(R Z950 u91 91)⟩,⟨(R u63 (R u27 Z1547 27) 63),Z4143,(R u63 (R u27 Z1547 27) 63),(R u63 (R u27 Z1547 27) 63)⟩,Z2214⟩,⟨⟨Z453,Z3095,Z453,Z453⟩,⟨(R u70 Z1086 70),Z3884,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1705,Z2351⟩,⟨⟨Z607,Z3382,Z607,Z607⟩,⟨(R u57 Z1226 57),(R Z3974 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1850,Z2553⟩,⟨⟨Z768,Z3569,Z768,Z768⟩,⟨Z1445,Z4055,Z1445,Z1445⟩,Z2011,Z2710⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2859,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z983,Z3769,Z983,Z983⟩,⟨Z1608,Z4163,Z1608,Z1608⟩,Z2262⟩,⟨⟨Z481,(R (R (R Z3209 u110 110) u122 122) u125 125),Z481,Z481⟩,⟨(R u7 Z1122 7),Z3916,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1741,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z642 6),Z3424,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1295 u58 58),Z3998,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1892,(R u123 Z2625 123)⟩,⟨⟨(R u1 Z804 1),Z3615,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1482,Z4086,Z1482,Z1482⟩,Z2048,(R (R Z2751 u113 113) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473970 ok2473970)
