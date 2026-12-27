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
private def s2437587 : Store4 := (node (node (node (node (node (lf 548883) (lf 141300197744829) (lf 139104396091597) (lf 131954818023496)) (node (lf 117108525670547) (lf 129206375243971) (lf 3326211) (lf 117108525670547)) (node (lf 14966841503) (lf 14497259716) (lf 3408255) (lf 14966841503)) (node (lf 11745452199) (lf 1585320401457250336) (lf 1474712) (lf 11745452199))) (node (node (lf 73735) (lf 46734412161093) (lf 132507192090831) (lf 123159932829786)) (node (lf 963857191810515078) (lf 15906480331) (lf 3424567) (lf 963857191810515078)) (node (lf 99517145063587) (lf 119311441666201) (lf 15704342533) (lf 99517145063587)) (node (lf 417827) (lf 59930162520133) (lf 13423149128) (lf 417827))) (node (node (lf 1679533) (lf 47833655337027) (lf 9445818464107209818288) (lf 131957099724906)) (node (lf 102814874558611) (lf 14966972619) (lf 3490133) (lf 102814874558611)) (node (lf 1035923583082487942) (lf 14698496154) (lf 15033171975) (lf 1035923583082487942)) (node (lf 104466222637210) (lf 61030076801067) (lf 15033860192) (lf 104466222637210))) (node (node (lf 1187977) (lf 114912455614661) (lf 140754468831420) (lf 1187977)) (node (lf 12684861595) (lf 132506252353741) (lf 3482023) (lf 12684861595)) (node (lf 837765199746654370) (lf 6376087639) (lf 13422362641) (lf 837765199746654370)) (node (lf 139101174472885) (lf 68726792478797) (lf 14228652116) (lf 139101174472885)))) (node (node (node (lf 1597575) (lf 141300197728417) (lf 9298240007368016167116) (lf 123159530176596)) (node (lf 117110136316053) (lf 129207314800843) (lf 3227913) (lf 117110136316053)) (node (lf 106113677910169) (lf 1761367) (lf 1187973) (lf 106113677910169)) (node (lf 16040452263) (lf 1013431976446263456) (lf 14228324436) (lf 16040452263))) (node (node (lf 1122439) (lf 112713432342723) (lf 131407411994831) (lf 138553095848026)) (node (lf 119307280507017) (lf 1062963875027697860) (lf 3350935) (lf 119307280507017)) (node (lf 125905692598437) (lf 123709622395033) (lf 1376263) (lf 125905692598437)) (node (lf 12617949332) (lf 15839568036) (lf 15033761888) (lf 12617949332))) (node (node (lf 1433745) (lf 127007083520195) (lf 811059) (lf 1433745)) (node (lf 120407194820755) (lf 8781650092566125297862) (lf 3539287) (lf 120407194820755)) (node (lf 792726454291169416) (lf 68725718605909) (lf 15704342535) (lf 792726454291169416)) (node (lf 68723570860077) (lf 131407546245323) (lf 16107602032) (lf 68723570860077))) (node (node (lf 1812111379) (lf 119311039013061) (lf 141304224686305) (lf 1812111379)) (node (lf 846764701413228692) (lf 8855446076609906966672) (lf 3506547) (lf 846764701413228692)) (node (lf 7315365933) (lf 123710025195735) (lf 14630920282) (lf 7315365933)) (node (lf 139100905971869) (lf 68726792429613) (lf 15302393956) (lf 139100905971869)))) (node (node (node (lf 873787397950718084) (lf 1153027620231053472) (lf 9298240007367613317292) (lf 131955623329876)) (node (lf 7822230220957683957892) (lf 7315497035) (lf 3260685) (lf 7822230220957683957892)) (node (lf 123705863938201) (lf 1540282755446259734) (lf 1474693) (lf 123705863938201)) (node (lf 132503030849705) (lf 1153045214162190496) (lf 15302066276) (lf 132503030849705))) (node (node (lf 1188959098322862084) (lf 125908377182403) (lf 7584211025) (lf 138553498501216)) (node (lf 972865490711134356) (lf 5302214727) (lf 3227975) (lf 972865490711134356)) (node (lf 8412490009117514285188) (lf 1008925627905540248) (lf 12482723847) (lf 8412490009117514285188)) (node (lf 516147) (lf 16040911015) (lf 16107503728) (lf 516147))) (node (node (lf 1695879) (lf 127007486173379) (lf 1884374) (lf 1695879)) (node (lf 981886983818403986) (lf 62128917192781) (lf 3408225) (lf 981886983818403986)) (node (lf 96768365985928) (lf 68725987057693) (lf 1245329) (lf 96768365985928)) (node (lf 106115557187757) (lf 130857723322570) (lf 116560715481146) (lf 106115557187757))) (node (node (lf 10403111059) (lf 972891882211819656) (lf 141304157569248) (lf 10403111059)) (node (lf 4228112407) (lf 6107619411) (lf 3219847) (lf 4228112407)) (node (lf 12684992677) (lf 122610245099679) (lf 15302008932) (lf 12684992677)) (node (lf 4228341807) (lf 132507057873101) (lf 16913006716) (lf 4228341807)))) (node (node (node (lf 1122437) (lf 13624713411) (lf 7584210991) (lf 125358687682646)) (node (lf 87421443301523) (lf 7315497029) (lf 3244303) (lf 87421443301523)) (node (lf 11208532131) (lf 123709622509781) (lf 14362001413) (lf 11208532131)) (node (lf 132504104607917) (lf 7181459523) (lf 16912679036) (lf 132504104607917))) (node (node (lf 7379454313395251101828) (lf 125908377247941) (lf 141303419347121) (lf 138553766936676)) (node (lf 1269787) (lf 14027448519) (lf 3342667) (lf 1269787)) (node (lf 127004935774371) (lf 12765561280206010400794) (lf 14227767303) (lf 127004935774371)) (node (lf 1396149972701069334) (lf 925797) (lf 13423247432) (lf 1396149972701069334))) (node (node (lf 927837191354318982) (lf 1646665) (lf 208915598639164) (lf 927837191354318982)) (node (lf 4093878293) (lf 132505178595529) (lf 3391851) (lf 4093878293)) (node (lf 102816082649251) (lf 6510338139) (lf 1474705) (lf 102816082649251)) (node (lf 103916399665309) (lf 1941613) (lf 128655343566906) (lf 103916399665309))) (node (node (lf 86321931657363) (lf 12175256455500821782594) (lf 3162371) (lf 86321931657363)) (node (lf 12819095707) (lf 1531274456545771588) (lf 3441021) (lf 12819095707)) (node (lf 7449600047) (lf 1004422578034032798) (lf 16107044881) (lf 7449600047)) (node (lf 106115691405487) (lf 130307900350637) (lf 123158724870216) (lf 106115691405487))))) (node (node (node (node (lf 9518817198302440767492) (lf 141300197744817) (lf 139104396091565) (lf 138551887888456)) (node (lf 117110136283283) (lf 129207314784459) (lf 3449251) (lf 117110136283283)) (node (lf 8191210140627843104918) (lf 14497259668) (lf 3441023) (lf 8191210140627843104918)) (node (lf 12819226795) (lf 1585320401323032608) (lf 12483493946) (lf 12819226795))) (node (node (lf 188423) (lf 55531042054213) (lf 132507192090799) (lf 125358956118106)) (node (lf 88520954929301) (lf 14027432133) (lf 3522871) (lf 88520954929301)) (node (lf 125905424130211) (lf 123709622493385) (lf 16107217008) (lf 125905424130211)) (node (lf 417811) (lf 7315693637) (lf 14228455508) (lf 417811))) (node (node (lf 918828892453732484) (lf 12027628456416746422278) (lf 1153054011731607728) (lf 138554169589866)) (node (lf 120407060603027) (lf 16040714443) (lf 3359063) (lf 120407060603027)) (node (lf 1035923583015338118) (lf 122060489179290) (lf 15301640199) (lf 1035923583015338118)) (node (lf 103366643761306) (lf 13355938164705535475786) (lf 15302295652) (lf 103366643761306))) (node (node (lf 1319057) (lf 119311039013063) (lf 25636487262) (lf 1319057)) (node (lf 10805813397) (lf 132506252353737) (lf 3359091) (lf 10805813397)) (node (lf 1053937981860438178) (lf 52232909938719) (lf 13422960712) (lf 1053937981860438178)) (node (lf 139101174472877) (lf 68726792478765) (lf 14362869846) (lf 139101174472877)))) (node (node (node (lf 1335443) (lf 869299194305052832) (lf 9298240007368016167084) (lf 125358553464916)) (node (lf 117110136348821) (lf 129207314768067) (lf 3178765) (lf 117110136348821)) (node (lf 123705863954585) (lf 1540282755446358086) (lf 1376261) (lf 123705863954585)) (node (lf 16040583343) (lf 1153045214564909216) (lf 14362542166) (lf 16040583343))) (node (node (lf 1237127) (lf 125907571876035) (lf 131407411994799) (lf 125359358771296)) (node (lf 119307280490633) (lf 1695823) (lf 3547567) (lf 119307280490633)) (node (lf 125906229469349) (lf 1008925627905638600) (lf 1376391) (lf 125906229469349)) (node (lf 12148048020) (lf 15369535652) (lf 15302197348) (lf 12148048020))) (node (node (lf 1695889) (lf 118211393167559) (lf 679987) (lf 1695889)) (node (lf 120409073901723) (lf 1712209) (lf 3359067) (lf 120409073901723)) (node (lf 96768366002340) (lf 53332555767885) (lf 16107044871) (lf 96768366002340)) (node (lf 68723570860061) (lf 131407546245291) (lf 16912908412) (lf 68723570860061))) (node (node (lf 3422724115) (lf 972891882211819716) (lf 141304224686273) (lf 3422724115)) (node (lf 1302559) (lf 5839167571) (lf 3252619) (lf 1302559)) (node (lf 11611234469) (lf 123710025195727) (lf 15033171985) (lf 11611234469)) (node (lf 9298010295745849426076) (lf 110016382146554406048989228) (lf 1884352) (lf 9298010295745849426076)))) (node (node (node (lf 73733) (lf 1153027620096835744) (lf 1957999) (lf 138552693194836)) (node (lf 1237015) (lf 5436448837) (lf 3326221) (lf 1237015)) (node (lf 123708011454621) (lf 14564384919) (lf 1572997) (lf 123708011454621)) (node (lf 132504104607919) (lf 7181475939) (lf 1884312) (lf 132504104607919))) (node (node (lf 110512261243017) (lf 117111747322053) (lf 141303419363565) (lf 15436906596)) (node (lf 972861642219094152) (lf 7449731143) (lf 3342663) (lf 972861642219094152)) (node (lf 8412526040113556504708) (lf 1794139) (lf 1572871) (lf 8412526040113556504708)) (node (lf 417815) (lf 131407143297191) (lf 16912810108) (lf 417815))) (node (node (lf 1433759) (lf 127008023044291) (lf 2072701) (lf 1433759)) (node (lf 1286173) (lf 114912858317001) (lf 3440993) (lf 1286173)) (node (lf 58827026554915) (lf 68725718556749) (lf 1376273) (lf 58827026554915)) (node (lf 106115557187741) (lf 130857723322538) (lf 117660227125306) (lf 106115557187741))) (node (node (lf 84672462880915) (lf 972891882211803272) (lf 141304157569216) (lf 84672462880915)) (node (lf 10805829787) (lf 5839151171) (lf 3375485) (lf 10805829787)) (node (lf 15906218149) (lf 1008928926708973774) (lf 1884305) (lf 15906218149)) (node (lf 4228341791) (lf 132507057873069) (lf 116561655005256) (lf 4228341791)))) (node (node (node (lf 1220741) (lf 13624729795) (lf 7449960527) (lf 15436791894)) (node (lf 118207768879251) (lf 7315628109) (lf 3260687) (lf 118207768879251)) (node (lf 11476967587) (lf 119311441764505) (lf 14630821978) (lf 11476967587)) (node (lf 132504104607913) (lf 7181459491) (lf 1474728) (lf 132504104607913))) (node (node (lf 9887797121271134814212) (lf 7822338331541218279556) (lf 1153054011731837136) (lf 15705358442)) (node (lf 87421711769747) (lf 14966989007) (lf 3375445) (lf 87421711769747)) (node (lf 127005338443943) (lf 14899962058) (lf 14228185172) (lf 127005338443943)) (node (lf 1531963) (lf 827465) (lf 14228553812) (lf 1531963))) (node (node (lf 139273) (lf 4899528773) (lf 17181941996) (lf 139273)) (node (lf 6241624093) (lf 132506252353743) (lf 3457387) (lf 6241624093)) (node (lf 129204361715875) (lf 6510338135) (lf 12483436602) (lf 129204361715875)) (node (lf 139100906021045) (lf 62129722712165) (lf 131953878499386) (lf 139100906021045))) (node (node (lf 99516071190675) (lf 113813212455107) (lf 3187075) (lf 99516071190675)) (node (lf 14966579355) (lf 1531274456545771540) (lf 3506557) (lf 14966579355)) (node (lf 11879702699) (lf 1843297) (lf 16107315312) (lf 11879702699)) (node (lf 106115691405471) (lf 139104396091621) (lf 125357748158536) (lf 106115691405471))))) (node (node (node (node (lf 1204359) (lf 106115557105825) (lf 139104127590605) (lf 117661971955796)) (node (lf 99516339658901) (lf 120410416439491) (lf 3514795) (lf 99516339658901)) (node (lf 1297054836638056464) (lf 118761551593620) (lf 3473791) (lf 1297054836638056464)) (node (lf 16040452267) (lf 123710025179345) (lf 1573016) (lf 16040452267))) (node (node (lf 319495) (lf 97926681079912863791333380) (lf 132507192058063) (lf 128657491050586)) (node (lf 119307280507029) (lf 15906513101) (lf 3359035) (lf 119307280507029)) (node (lf 125906229436579) (lf 123709622493337) (lf 1187975) (lf 125906229436579)) (node (lf 103915996881045) (lf 130307497435301) (lf 14362673238) (lf 103915996881045))) (node (node (lf 9961593105864873607174) (lf 113812943986883) (lf 1153054011597390000) (lf 138554572243056)) (node (lf 120409073885339) (lf 14966972615) (lf 3408215) (lf 120409073885339)) (node (lf 97318121824421) (lf 53332555817045) (lf 15301927012) (lf 97318121824421)) (node (lf 104466155389082) (lf 13355938164705535475754) (lf 1884340) (lf 104466155389082))) (node (node (lf 1450129) (lf 114912455614601) (lf 25636487230) (lf 1450129)) (node (lf 12684894365) (lf 8265082710607389065360) (lf 3391859) (lf 12684894365)) (node (lf 1053944578930204834) (lf 6376054863) (lf 14228267092) (lf 1053944578930204834)) (node (lf 139101174472861) (lf 68727060930661) (lf 14631305306) (lf 139101174472861)))) (node (node (node (lf 1597587) (lf 1153027620231151792) (lf 9298240007368015970476) (lf 15436775508)) (node (lf 6641530511650192507012) (lf 981897982156300482) (lf 3195149) (lf 6641530511650192507012)) (node (lf 123708011454623) (lf 1540282755446358038) (lf 1376389) (lf 123708011454623)) (node (lf 8781505959783715651750) (lf 1153045214564843680) (lf 14630977626) (lf 8781505959783715651750))) (node (node (lf 1368199) (lf 117111747289283) (lf 1080995317913600174) (lf 15436873824)) (node (lf 720660063086346376) (lf 6376005711) (lf 3227973) (lf 720660063086346376)) (node (lf 125906229502117) (lf 1008925627905638552) (lf 1474567) (lf 125906229502117)) (node (lf 103366241058964) (lf 129757741613220) (lf 1884328) (lf 103366241058964))) (node (node (lf 1302663) (lf 127007486189767) (lf 203416228479026) (lf 1302663)) (node (lf 120409073868947) (lf 53331750412361) (lf 3391835) (lf 120409073868947)) (node (lf 92919873962120) (lf 68725987057749) (lf 16107233392) (lf 92919873962120)) (node (lf 1423171021246398492) (lf 130307900137643) (lf 12886425658) (lf 1423171021246398492))) (node (node (lf 10134659219) (lf 936859236700815496) (lf 141304224555201) (lf 10134659219)) (node (lf 2214846487) (lf 6107603027) (lf 3449251) (lf 2214846487)) (node (lf 15906218155) (lf 123710025195679) (lf 15033573472) (lf 15906218155)) (node (lf 1564735) (lf 132507057873125) (lf 15705047146) (lf 1564735)))) (node (node (node (lf 172037) (lf 5033746499) (lf 7584211051) (lf 119861129461846)) (node (lf 5838659603) (lf 7315529805) (lf 3162383) (lf 5838659603)) (node (lf 123708011454617) (lf 14430036119) (lf 14227767301) (lf 123708011454617)) (node (lf 106114751766697) (lf 6778806339) (lf 15704719466) (lf 106114751766697))) (node (node (lf 6198790635083801870468) (lf 125907840344261) (lf 132507192107217) (lf 128658162139236)) (node (lf 972865490711134344) (lf 7449862223) (lf 3375433) (lf 972865490711134344)) (node (lf 1368103) (lf 12765570287955625001034) (lf 1572999) (lf 1368103)) (node (lf 516119) (lf 15503777959) (lf 12483723322) (lf 516119))) (node (node (lf 1695903) (lf 7896134315035445444742) (lf 208915598770268) (lf 1695903)) (node (lf 4093878299) (lf 132505178595533) (lf 3490145) (lf 4093878299)) (node (lf 102816082665643) (lf 1826911) (lf 1376401) (lf 102816082665643)) (node (lf 139101174472891) (lf 129758144315562) (lf 123157785346106) (lf 139101174472891))) (node (node (lf 1220629) (lf 1663051) (lf 141304157438144) (lf 1220629)) (node (lf 12819112095) (lf 5839151123) (lf 3391869) (lf 12819112095)) (node (lf 15906349229) (lf 1008928926708973726) (lf 15704342545) (lf 15906349229)) (node (lf 516143) (lf 139104127639781) (lf 117661166649416) (lf 516143)))) (node (node (node (lf 1351813) (lf 111063963566275) (lf 7449960495) (lf 128657222615126)) (node (lf 118208171548823) (lf 14027432139) (lf 3277077) (lf 118208171548823)) (node (lf 11476983971) (lf 123709622509769) (lf 15301640197) (lf 11476983971)) (node (lf 8855234388183685070992) (lf 7315693667) (lf 12483625018) (lf 8855234388183685070992))) (node (node (lf 1417373) (lf 8412670172895966150788) (lf 1153054011731837104) (lf 16108011632)) (node (lf 102815008792731) (lf 16040730831) (lf 3391829) (lf 102815008792731)) (node (lf 127005338427555) (lf 122060489179290) (lf 14362001415) (lf 127005338427555)) (node (lf 11584834534455804051498) (lf 925769) (lf 14362771542) (lf 11584834534455804051498))) (node (node (lf 270353) (lf 5436416071) (lf 17181941948) (lf 270353)) (node (lf 10805813403) (lf 123709085556937) (lf 3342701) (lf 10805813403)) (node (lf 129205167055019) (lf 6510338127) (lf 1572881) (lf 129205167055019)) (node (lf 106115557138605) (lf 68727060930667) (lf 138550948364346) (lf 106115557138605))) (node (node (lf 117108257235091) (lf 129206509478091) (lf 3195139) (lf 117108257235091)) (node (lf 12819095703) (lf 1531270608053633044) (lf 3359103) (lf 12819095703)) (node (lf 11879702695) (lf 1585320401457348688) (lf 16912621692) (lf 11879702695)) (node (lf 105565935485086) (lf 132507057823949) (lf 15436677192) (lf 105565935485086))))) (node (node (node (node (lf 1335431) (lf 141300197728433) (lf 139104127590573) (lf 119860995244116)) (node (lf 117108525703317) (lf 129206509461699) (lf 3383707) (lf 117108525703317)) (node (lf 106113677910173) (lf 14295793812) (lf 3506559) (lf 106113677910173)) (node (lf 12819226791) (lf 1153045214564909264) (lf 13423018056) (lf 12819226791))) (node (node (lf 581639) (lf 97926681115943859833552900) (lf 132507192058031) (lf 131956025983066)) (node (lf 119307817394327) (lf 15906480325) (lf 3277117) (lf 119307817394327)) (node (lf 99517413531813) (lf 119311307448473) (lf 1245191) (lf 99517413531813)) (node (lf 12617949348) (lf 15839568068) (lf 14631108698) (lf 12617949348))) (node (node (lf 1302673) (lf 118210990497987) (lf 811091) (lf 1302673)) (node (lf 102815008776339) (lf 16040845519) (lf 3424599) (lf 102815008776339)) (node (lf 92919941079177) (lf 68725987057755) (lf 1884167) (lf 92919941079177)) (node (lf 1548349) (lf 13355938164155175485482) (lf 15704948842) (lf 1548349))) (node (node (lf 1712273) (lf 119310502125705) (lf 25636356158) (lf 1712273)) (node (lf 12684861589) (lf 8855378520966094717072) (lf 3424627) (lf 12684861589)) (node (lf 1053944579064422562) (lf 6376054815) (lf 14362484822) (lf 1053944579064422562)) (node (lf 139100905971885) (lf 68726792429645) (lf 15033958496) (lf 139100905971885)))) (node (node (node (lf 1597603) (lf 1153027620231151776) (lf 9298226494919463764140) (lf 128657088397396)) (node (lf 7822122132367603810436) (lf 1053955576194228418) (lf 3244301) (lf 7822122132367603810436)) (node (lf 106113677893785) (lf 1540278906820018198) (lf 1474565) (lf 106113677893785)) (node (lf 106114751783081) (lf 9445746397715736690848) (lf 15033630816) (lf 106114751783081))) (node (node (lf 1630343) (lf 125907840311491) (lf 7584211053) (lf 128657893703776)) (node (lf 7969714099905612644488) (lf 7449747535) (lf 3342661) (lf 7969714099905612644488)) (node (lf 6641602578041397330052) (lf 977398781112287384) (lf 1474695) (lf 6641602578041397330052)) (node (lf 103366241058964) (lf 16040911047) (lf 15704850538) (lf 103366241058964))) (node (node (lf 1433735) (lf 127008023060679) (lf 1892567) (lf 1433735)) (node (lf 837756402579759250) (lf 53331750395977) (lf 3375457) (lf 837756402579759250)) (node (lf 96768366002312) (lf 68725987057741) (lf 1245201) (lf 96768366002312)) (node (lf 106115557187765) (lf 131407411765419) (lf 109963645616186) (lf 106115557187765))) (node (node (lf 10403094675) (lf 972888033719779464) (lf 141303419248833) (lf 10403094675)) (node (lf 4228128799) (lf 5704933443) (lf 3187075) (lf 4228128799)) (node (lf 11879686309) (lf 122610245099727) (lf 15301640209) (lf 11879686309)) (node (lf 516155) (lf 139104396091627) (lf 16107700336) (lf 516155)))) (node (node (node (lf 565253) (lf 13356277955) (lf 7584211023) (lf 123159664394326)) (node (lf 5838725143) (lf 6241755205) (lf 3211535) (lf 5838725143)) (node (lf 8264866511433774596240) (lf 999917878962077846) (lf 14228168788) (lf 8264866511433774596240)) (node (lf 132503030833321) (lf 6778806307) (lf 16107372656) (lf 132503030833321))) (node (node (lf 7379382255801213173892) (lf 125908377215173) (lf 141303419347153) (lf 131956697071716)) (node (lf 972865490711117960) (lf 14027448523) (lf 3424585) (lf 972865490711117960)) (node (lf 96218610196643) (lf 12765570287955625000986) (lf 13422362631) (lf 96218610196643)) (node (lf 4228276247) (lf 130857387475110) (lf 1573044) (lf 4228276247))) (node (node (lf 1695919) (lf 8486466157489704943750) (lf 208915598770236) (lf 1695919)) (node (lf 4093911069) (lf 123709085573321) (lf 3514795) (lf 4093911069)) (node (lf 129205167038635) (lf 53332690034775) (lf 1474577) (lf 129205167038635)) (node (lf 103916399665325) (lf 130857655943338) (lf 125356808634426) (lf 103916399665325))) (node (node (lf 1243008891726479364) (lf 58829979607107) (lf 141303352131776) (lf 1243008891726479364)) (node (lf 10671579287) (lf 1744981) (lf 3416479) (lf 10671579287)) (node (lf 8707709976289488486564) (lf 1008928926440472734) (lf 15704662122) (lf 8707709976289488486564)) (node (lf 516127) (lf 130307900350669) (lf 119860189937736) (lf 516127)))) (node (node (node (lf 1613957) (lf 1613893) (lf 132507192090855) (lf 131955757547606)) (node (lf 963857191877664902) (lf 13758980293) (lf 3277089) (lf 963857191877664902)) (node (lf 93469629776035) (lf 123709622509721) (lf 15301910628) (lf 93469629776035)) (node (lf 483379) (lf 6778806341) (lf 1573032) (lf 483379))) (node (node (lf 1679517) (lf 1630279) (lf 1085498367919390896) (lf 16913318012)) (node (lf 120407194837147) (lf 13893198023) (lf 3424597) (lf 120407194837147)) (node (lf 783718705347707014) (lf 14899962010) (lf 14630838362) (lf 783718705347707014)) (node (lf 104466222637226) (lf 59930565173323) (lf 14631207002) (lf 104466222637226))) (node (node (lf 663569) (lf 12101424440460528091144) (lf 16980476092) (lf 663569)) (node (lf 10537361557) (lf 132505178579145) (lf 3285391) (lf 10537361557)) (node (lf 129205167022243) (lf 6510338079) (lf 1573009) (lf 129205167022243)) (node (lf 106115557138589) (lf 68726792478821) (lf 13423345736) (lf 106115557138589))) (node (node (lf 99516339626131) (lf 120410282221763) (lf 3219847) (lf 99516339626131)) (node (lf 14966579351) (lf 1531274456545656852) (lf 3383707) (lf 14966579351)) (node (lf 12819243183) (lf 1585320401457348640) (lf 1376408) (lf 12819243183)) (node (lf 105015844126878) (lf 132507057823917) (lf 128656283091016) (lf 105015844126878))))))
set_option maxRecDepth 524288 in
private def p2437587 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe21eec3dd07ca18d2274c0870605139608d84e489cf0a2c10e44e582d604ba008c5230021138e28984e689bf144427244cd8a3e138a254c50d09bd016e28d84cc805314242544019803200a202cc01d09e900e600c8038806b006401a4037803200da009c05b0042004a004c00900b1001e0038058800b001402c40118a9a0042273c53500211396297801089c7151400844df8a560042266c53f002112a62928010809f013c008404d809a0042017c02f002100b60168010805300a4008405180a20042015c02b002100ee254803a800712a4001404589be0112121c4df048512262758488892313b424844cb89ee139224dc4f70999123e27f848e892713fc265444d89d21132248c4e70899123e271844c808b126c022403b892600ea240c48f0075090e248803a800712040014227805e196a082c05d020908960138242802f005c1124031802e089a009c013006101de00a807689eb05ac36942e980ce1af212bc02f04ad09560178254807300a401c42e580ce0b92173c06705d108ee03382e6811b006c046408f8036023a048c01b01210676032819c806b00a401a4037805200da04fc02b013d05060168140827f00b409f40a18056028200fc01f0475050e0168142847b007c11e4133803a04ca098c01d026104be00e812e822f018c08b428f853e0a3a161c01f0d4109ee090812702c503ce37380f30c2611ac34140f38dce066c079853b0aca07e40fd805903da1834227865d0c0a09ec21e84430586136c1ec82db09ea182213dc60d01e614ec2b281f903f6016428b82010d8a16ec2c4860b0d1206a403d83bb0242049c04280110be6010c124822904f5181e01980b489eb19ec28084f709ea11541a38606870f0e341c38115065d1386087821289b70b1c15d8442857b10f415e84448817138426d40f388161b9c2b2853b0c1a03cc32e819b041604242c44265806602da079c26501e6102e0e785ba81e703cc29d85650a2e102c0cd818f032a184430681c1037e0ee430586d902c604e409183b70756093411a8059017a010a205c20d01e703cc0cd86e681e703cc132c5f307761b22079c0f30412102a079c60d0dce11bc29d85650a2e06fc0e0820b04ca03cc06e813b027210fc36f816c8dcf18441dc86c88dcb04a41d444d989ee136236cc195031e070436c83f70086037410746c98d8a182a132c14f00661b22079c19b05b2082c079813b076e09940a746d9837e0ea40af8145076e093412486d881e7016407981c08dc703ec0e046e185c20e3236fc3f107e6010a24ac495008905b60b681628dbb07dc1afc35f08cd1b6636c80588c0f0cec30346d98db2070236dc36105e20c2a36cc0c700211b5e1a386068dab10f41528442878b0f1400144ad89d612b2369c11b02651b4601980ac8d9f04740df46cd868e1152365c68f08ad1b260e0820b022f03cc06e81168d8f11bc17184428d8b16ec361c12b0d111a0611a83a6881716ec0e7820a87ff0ffc34044098812010420546c189f2134c1a8845901ae0dfa35fc1f706ce119a35ec2a505c91396272844c8d77048c1d444fd805a13f232bc2ed0cad13be1c9863a892b13bc24a428f84320a3a353c44d0d4e0c2a25fc3df08a912de27684be895713b425b44a38956128a35cc46d0abd1ade1dc857a8aef019c03283d907be10fc20f85768933126402246b584ba0df226bc3bd0af5135626b84d48c93082c32446b380c601842ac85510636022405b46b18d1e1162357c4550d1e118a356c37f08b219ac26846ab889e15ca250c4ed09411aa6283848505f11a9e26284f709c9195632a847c8d4b104c21f46a385d60be2278c41508c511fe1ad837c88fb0bac17d447985e611e21e3c3df08ad0f16278847c852311fc0224279878e0f1414882788917122c01d447b847e087c136447988f611e2350c219053e08f2201c46b0805078e0f281e28d3f0a9415183a68d3b101422d469b884e110a201c45b0806100402181e508b90b0e16182b708851a6608a80b4871f0ca41c7469783c206a232ec4270cb91a5609b814c8d2707bc33d469188aa1a3e33284f2898f13b4263468d8256053232ac6550615130e27f84c28d1704ac1d442af82560fb41d442ad855a0aba17fc017002a0bfa344c1cf034d1a1e0cd820a85ff0d3417f468583b6117a341c1d508b91a061fe80428cff08dc1d3467d8802111233cc4010cf1120e24184be8cf70d6c23344fd830e016224bc49709f90abe15784628cf3100c0214677820207f213dc27b043919d60f0845c8ce70c2c1598462882f105c2314487890e13f42334671833608421d6c1a5075919be00b801505d60bf2336c22d0601101e20380428cd713dc27a4661802e0054330466986b2119a260c19b0425078e0f18042890b121426044bd89ee12f2333c2370601199627f84fc894b121c2524663898e13b428144b189d612c2330c2ed05f9197e1d583a9054e0ffc021465d884a016232dc44f0cb6086c15f825500b20a3c16f817f054210fa32dc2c30316016232cc0cd067d195e11182f88cab130c24bc487097512361e983d702ea0a84021447f892e00ec23f848c88f311e4001465385160f52328c1cf0381193e0f78464850b0914142821c8c9b125c0224483890613e2325c12b075519262db86490256167a324c1a70b6d191e31983b90c79) (ReplayFast.packedGroup 6 0x6a202c047080919e602386c8800f011c0034005808e0012004c04700110ffe02383fe8ce7011c36f465f808e19e20f1c04703c5100e0238402844f011c1134621808e197a01ac047006900de02380368087011c021448d808e12320e6c1690399185e212824d076d0ace023812b0d160eac15382b283af011c0eb4435869a12fa219c433086915f608086e280170034005823d008204ca2bdc18302c10a1e007828702c50c760238283008602fc19f423b87160e3418e823a8ae704042b94577869211522b9c0f9067d15c606281c28adb11bc37c456780660cb22a2c10107190ade15b85448acb07bc0cf81b88ac70264026455f82720532162c2c50095156e0cf85b486af0d5c1be448f85d6123c22a4555808e0014341434f869e18241a4862089fb0adc14e82e689c7095c160c26f04e20a8c11e42b18066054202ec033029d01260238048808b0174022421587fa19ca0c0c215056104760c0811c80cb046c379405b808e001c002800909c5012e02384fc8093001c160404780960124023805b09bd018611b830680b7155402d857100ca018409581508aa30d641a3837c882f0d6c278408d801602321aec35d082d135e00680ce885f04ac0d34419823604c21e2c15f07a50de6193830286a7002c0484063864e0224132405b8096012402384df00c6018402d856506a6158c2a88089064e02da02dc3790afa016c2b6834d077215ec1e285010cd611542bb8572878b157c03280630832073c105805b0ada07b433d83c48833016c2b6855b0d260f121bcc55f0dee1ada19ac34d08a90b361ae82cc80cf05440a781190265016e031806700b6159419a856306460e24023804b0d9e1acc1bc43c58d56159a19ac3350abe11bc26b433580b6159430b83230789016e19a855100ce018c024804700960bac176856700b60c7c1b48388866b154419a8329078b0d4c2b140f188ce03c4186435380ca0184024804700960eec2b8855502a204ac26f43358abe154435c857d00ce018c0308049008e012c30b846f0af60e24367835500b60d2419a82fb00ea02da19ac4bb096e199427c8463085e1152110c35304420be213ac33508aa09d41ec83d0802f0e8400b41f5883207d423242b5856a0f121b2c4c30cca0d9235cc6b90dfd1c06145833a8dff185c22d85510652158c1de857b07f60eec2b846cf80ce018c1c483690dfd033606681c2827f1b3c09f46ff80c6018402385510dfb02d405b806d01411bee04483028d7b09c435e82728df3066c21e46f582be0f52159c1ab034e039c15941d9834e075e0eb81d9008511fe0d581a707520eac07382a7056705d4021422586b6118c18582b3044906b618383a503590e46235819b08890b46171846f0721079e168834b08fd006e00d81e68d07006c341440580361012364c01b0d910b0600d82c0809f006c027404d80360132015c01b0055014600d8050805b006c016402f803600ba1ffc01b07fd1b7e00d86de8cf3006c33c41e38036078a201c01b0805197e00d865e8087006c021448d80361232266c36108c505b61dc84a902561332014c01b03c20134027816d03fe00a422f46f382d60582014c1e1034e006c37b81e1009e00a40b981a90dea13340958405033a038c105416d80361bdc0f080290352117c379816d01be101437846f788d619d237ac3b900211bce1fa83ef0de300441dc84cc8db310ac36c4435886a0e32377c2f106c20c32376c2db08751bae1b084668dd30d34351451185d60c3a00dc01b0a21129e1a48458892b0bb41a482fa882b1054232435f8836125205cc35908ce0cdc0f680b90381073612184a7039907ce0f9835e8dcf036c06c847c831b04ec0c7818c8db305741e943a18cd6115425e84cb07420be236bc19b02a11b4e1f783d0891f123c279431986320c0a364c3f907ee010a362c0890351079e0f381e900851af610b825682db07040e1818302d91a86019826e8d07001c004802a8ce708e41d3465d85c20e4232dc3b90b551216279849306691136242844c8c9b0bac2d143958c9a0e5424742bf84360afc12a440780ea0bf20f8c1f108321192202c405080d185e0318067072112b6191866683970d440e58458806300c4256848085e70bb417c424184820bca302c31b06050bce179830a8ad30bac18542ad855a0cea2acc44f0b490ab607d8340808b0414022849e8393119c0f881f308b211541be82ad03920a54148454d864e199a2a2c29d05c9137e2ac80050012001c26f453f893e03b4082434f869a1b5a167c34f059d0b36166838086cb0d9433943c585660c2a156c35d05590e5e2e384150b910e561cb8395078914ee1ad8534823b04740b04399877216c2156c2ad06f90bbe1778399092114d6175830c85830024002802c851f0b04147452f882a193a295c44f0b890b3e167837c8a4b0eac1d38173025d148e34f82e48a3f13541be451b8cc6118a28bc34505f5144e15c82e480bf017c02e838080b715a40048005000e016a001c017000612ba286c66506e912ce1ba84cb0a010ac601382b1044a000c25945098a1218841b086168a130d641ad861489ff0aec162827084d309a421f44f78116077c0d444f581fe027a276c2c504ad13ae1ba85cc87bb0f7432083df0c6d0dd60f78466803b014c1bb401b803a006c0d5437386ea01541b9403980c2)) (q (ReplayFast.packedGroup 6 0x82405380b30642077c2348697056607740e7811d038e04ec1d883b50092123436a826b05a60f6c164835506e6000c0ac81ef0ee1029e01980a7028604ec1da804905a609c20a1c14300ae062436a82e7062a095c177c00d01410a1601980ad04ca0c4c228427b806600ac3ab86d1040a053a127c09902121b420f3c2490de503362a685808063113c198401b852600c2001c6450036000c323401b803611b433a85c9003611b433a87688007006c23b80030c6e0eec2d88601019a0dc41b78713031e04ec0a780330b2d033631b864107260d5400e86110966176c0ea85c90afa1a241bb827b024e04840668733050a0a9c342400386aa1d8c32d83b9077a18d427885030a0e13542e181e10b2200cc001836f049e0c841734003898e12dc305862b0c6a14742a183550c3214d417581e7012a06cc24882ef0736000c20381a888ef11dc31b83bb0c02165c37d85c888ef1d8c1dc85c30df6164200dc5eb0bde17c43ba83bd00360dac1b6805b0b0a167c2ef813b00661a342db401b88ee006c2db47758bde0ee42f4471380121c4a240c3e107c612023b9c10904211dc62ed83b90bad1dbe1588119028505ae0b581628a23009c01185110a7916861de85a08acf1d8c31b83bb0c0109ae16184fd03d6159c135476387721d8a364c2b30b610e860cf83a089eb1884094804283d713f436440e5841a08440e8868302ea03940f5429789ea01ca149c29705260df23b6c24904391dae2e487698772170a0cbc197024e0542352c2cb0d491d9e34186c48bfb17f43194765832e05440b9843e8ec70ef42fd46458c8a0ee431c47618212082a39bc3bb0b411b2e124826a885710ac1eb46b18d62118a1f9c15707e60f4a205c3b3087d0f0e1e1840b08c9196630586190e1e15a2273c2490456139a2bac1c702b31b2c23341558cb205640aa8737009d152629083a70542010a22dc3f908b514861d58173074d0a4629085490aea0a4238ec51d0a8615bc148463f8286053a0c1c183038518b61ef85c6897f116422b84bf07be1c3223ec191029d0b9e138826f05460b9a13dc27b08310f96306862d0c6618f431f871d07ca11f42418334892f0d341ad8467092e11f23afc28906811c1e20986f88deb057c3af87070842001c06581c30dea075a32ac2eb0ca91d7e211815d0e0d1d7601f803d08191d6e01e812d0c411cce0eb8043018a1cca023c1d7008e06a40968085008515c61fb85708eb31a7c17344b3833e12ca0bec151029a05f40a1453b8a06131c29d470b8e161152174c44305d210f237fc48308a91a7615282e68cfb065409482b088ff08d4021447985be19f2234c03308f10ce6176833883b311a40ec41c988da1bfc34e81e280bf017c0e44479864e02ca1abc34506ad05260ca8148850f015c1434097812e14d222ec185025605440a6818f02850bd617a8478830b049423f40df825606aa047c18500ca0f52037c06f01be023a00dc45d0d3a006a226c44d05f11c4e00387128eaf0464016464d8c9a16922e8c1ef0ba11d561708682891f0d3424743ad875a117a394c0e1008502d607a80fd0169190e0ca820a897f1ca43214435897e1c3439485e1086a179a3a9c37d0b81026e04d802a81f703ec183475181fe0dda088c329010a0444132474f824e010a220c719008504de09b844081c7038c07281a88e9b11ac2308213021e197a37dc3270df51bd61f886f48307060c0e04149824e05222fec3bb0bf91d2e2fa835b0bf11d260cd846f0d0608323a3c46f09811d16237810d09811bd614186f48e8715c414183d48ae315c40214177824e05da3a0c01b08bd10660b58418871f11bc08a838e8e7f091c017450581060c1a205c40b0a091cf61ad85e2835f02140d7473b81160c1a39cc5f3069a17e2348c69108c91cde19f833b018a09fc0214285850a014239ac301060e022419847338382070c0c181628e6300bc01583168e5f0dac1b680088e531ca4317438788de0e1a396c1cf0d891cae2f483df0bd91ca61a6860e803b015c00e472781f60c0a38ec60d0e3a18fa392c3250df517761b4833a8bab17742ea834d0ba11c8e07f80f706791c8604386b68e3f0a241b5833a8d4f067c353456b80be15aa036c06d00551c761a6862c830b0f440c283d48e3704dc08f40c98192013238cc127034d1c5e08682d081f70cec1a080cf81f6033a25fc5e9097e17b2388c0fd0aa90a7e02a871082ff062c0bf42198d0606a200fc29f0432007a38ac21704a91c4e0028010819f01bc06743db87ba18e432183db0c89033e06f80ce8e23015c0ff461f85d616f2308c61105d6187a386c70d0c151c3e387861889df13bc319470f86b618aa386c34d0c551c2e1a685e68e130a8c00f470787a60fc4339857183ae15c2038c0f700e20282382c03f008207aa381c12b035d1bfe236845c8cbb11bc32e46f78336053a379c22904da0a7410e46e380861aae34186aa8dbf04842af438f85c60e3a367c127035d1b26161826c8883063c0a4425384a600ba0bfc17f08811ae633586cc85730ae412a46b7864a0c0a18ec36d06391ace0c8843e833b05f40ce435f883a0d7a355c0850351076e0ed86850352021432f433986920ce2341c1df03ba010a22dc33f06760314141804283b3117422d8401003507460e981d10085011e02381d888ff011c23f401b808e) (q (ReplayFast.packedGroup 6 0x3141fc8247079a0d0c33c80c507ee075c0c1857d0ebe0012123c5710e8509161758364845308ac36540db81b616c400185c881b716c41bd830904520caa06bc0d701b60dfa114c63d0ace1724027868a82db0d1c0b6404986b612ec25e84b70cca0d9426886c10d7e01ac024422383be082a0c3c099076d05060c381408443169c17685a2843b01cc026421b822a11bc10942118d261562103c43f040e10ea102c5af07be16aa0fdc1e103d711b423041e786b616f20eec53b082d06ae03f804c834b098438441958842108c002417d87a60f5c150828c811f0404002401785da134c26884b70cd6126c00b86570cc2088422a84a7066e15bc0474179838606fc07c81fc82db0d64357414f810201320a6c577090612520a5c15f0385052636280890d0608cc1824145868e1214366414387520e9c0968239008504a60b98130807b000c094803d0cf2159a099c1fb000900f601f803d03be02143818410825304a409981e1026f066c3a6413383c206a40948003010a10142b341298cea11ac15980f78b220ee42cb404f80a20a9c15082a50a0a013c0f081a70d8a0484026876d043a00dc1288253031e001439a846d021a1514107404f80a20a9c282864b009e04e4090811f01aa10241e583010ace053413383b681ab066c0a5404f809e0144153864b054201343b680d50112069401b86d70acd013e0d481a70106048407b804d809a013a07bc051054e192c36282a10eda0c040d48083034e048410e8253006e063c12880050ace1d14198405189ee1a0c220404f80a2013c00240d584320a9c18340b9883e0fc421f829d07a102d608a83290c0d02662138425000901de1c6838b05c60cba00cc32900660062035c46302f2119a034c665092602e202dc29305f10126022837e80330b8c138401183361b1a004c6ef06c2146a002c05b0012001c0028019009212a437b814d002205b426f401781320bcc31440018cd612f417684a708aa0be40b480d90532090c01d849d095e13740348077000201ac00b4069897a0bb417c82990936088c1f5807700d601a426583bf067102ce1ad867b0cc615a2053c6230c520f7c31240a5892a0bf404cc603044618e2047c0d50399018e33e847e805b0924115826c8053010c2028680801700cc0c7800303361bdc1588049021200a401e81710252190c10980b501fa11ac2378327064202b403a8091001600b41d982630ec900b613682cb03da15cc28484670a06141c25b84d5005a184c04c8630805b0d3c3a940298066000c0cd86f7056204e40148109008604cc0168757049208ac13680630ee6084c07e80e70159018e21b83a6805b01e41274029807e010416f8133046a0ffc205826c800700cc031808f014a063c36f81370086000c0cd86f7056200a40248109015a01ec01682490ead00a616f8189084a0a9c21f4003805201ec0014029811e04dc02180a500661b7c053864b0052092437840a7846a08a43784029814a00cc36f864b0de200a401980a5064e0ca432581eb0ed90296014832108a1023e0318085021e1b42017c0330ede053a016c033032e010c019819b05be01741368229005900a6031803301661a64052860700f6042404780a701ee050c014802f0052029c0318607021200cc05980890566063c00482c0805f1af413782e70546065c021402980c6181c01980b300f61a6405280890052023c053810901ee050c017824900ea1af40be845d024e010c16f83e50c35050e18b82470e61029e05380a50066093413882d3008604de09381950561029e0318033016601ec05382b30c8d029e019819b05b2053c158827102320914016408f806613fc0318607021200cc059807b0d320ddc07b873f0066018c30381090d320ddc052808f014d03de0908137000d029e019806301660224227845d0581023e1bb800f089e05f4379874e8053029c0318033016601ec0478029048e092422840a78066018c059807b014a023c01481e1088208a413740a5810a028e08782648143052402140998132051417d409985da0bac30a408f824207840d340638132029401980a100aa0274084845d00c6023c00784e2811f0294050810904ca021403a8063013a0264019845d00aa1af407b80fd00da029c0be826f024e069411f821b00860b7415287230382023c22f84ef0a12183430d82eb0caa1a9c2ea40a1800602640528033011201ec04280a3028601b4053826f048e02820a1c00f0242061434a80070142092c16040a780da08a43418043032a050a04cc0a50066063c04c8555049a029c03d844f0141026601986df014a026407e8109009a0994124808504e209bc15186830c86010a0c7c13b031e053a0c4c24d05a609b2052c0a5000505161a783450c51050e31f805380ae014c0c7814f0096082a053c03304ca09c4137810f054600ae34186cf0085000e01981a90006053c1028265064211440d480330006053c102826506420ca40568063031e066c0d58121038e086434b82b3014e155404c81e70055029e12681eb076e104c163833b0a1219141a786b0800706ac09081a9039e086434b8033028a000c1328329050a04ec1d883b50de609ec12781ff00920844169847104da0a9c13440038356051409081a9043200cc08a81090412029c059832108a200cc10c81ab0242051408a81090352) (ReplayFast.packedGroup 6 0xea41d3821f020a15040a1809903320094165825f089e12d429e84c302a9009601183a704620ea410a8533029e10fc012819b00860374097414380460e9c11883a90a66053c0cc852d0286041c040414f8046085429986830a5904162a38023074e08c41d482150a6604140b880430332053c35b85268333048c2944081829e020407441718a660434237819902e2084a012c75b0a59008e29385390a8e00942a5844f0a220ee426485430946008c29940258a52067429b83bb0a8614cc296812b012d008e29480250046159429886c30a5906762948533000614b20adc75b0dc505561ad8023004e0c4204ac13d098614d404a8665048a119c03581b70729054e070821c827f079c2e040bd82be055c03f80bd0502010a02ec19b00b902460488042827b15742ab8553027a15e41dc82b30add04f62ab85530a9e000c2b0813f0d060eec09e856f025606ba09fc5530006158401f813d8aa60eec2b783ff0d15001e003867e82431c841ff4119815a02c4194803881f7045416d82bd0886136c21940ed8d1e15da071c2dd046a09ca06dc07d0605036620f83d281af06ac10e40c7818e101404581e90359031e06b80c70759035e18380c784721d02053c18b0e21006e086800480030d24000401788de066c171844480270484395845307ba004c02a801702f6038c00580d8802f004c1dd801b03e5004e1ee83d908a60264082813d01da029c1a3801303e2005c002844f0232035c06d80e3039e0b640638617087e054c101813e802f0f7404c83d9020a04f4229801303e203b40538359068e064c21f82cb0aa205ec09d80d901b6017439680e3002e03ea009c3d907ba041400940ed87b20f7408280ed03e2004e0f98453027a1a4c00980db01c605ec00180d881db0f641ee8105013205540fc80050556113c08c815b01c60b6407680c682ab036c1ec83dd020a02640e781bf089e04640aa80570556056c071861705b2072c09f415b82b604f406b801306a206720aac00506ee05520cec1c50dba06720f9c44f023107c62ec83df0bad07161f383e10c690676035819c82d3026402583b681db080c21f401b8b560f741ec85c30e56006c0cd874508de03b20a9c3dd03360f6421f41218c660f7c31d410588de02643768099000a064c21e40ef82420352076c755088900ee04c843e803718d41f083e30ade14742a1813d02b6035c009835108c6122c35f835e802704f428183bb0a3a035c1a8815b0a0e13542b58635090212241f184c704820d3400d84530c66150c28084d9095612841a3829b02f60f741ec85e90336004c01d80eb013210fc165838104be03bc076823f061a0edc2258135037100ee1f18243093e00ec25c848b04820d7c0828381059a09740ce830b088e0bd40a9827881af056c09e81c50a06140428384c70cd613541dd84590ad60b3c1be837f04ba14740b480d70622090c29f41c588a605ec0ad813d07ba0f642318413038a0df416583bb0bd2072e0cd843e838b04f40ad8463038a119c035845302f6134c26884b70cd60eec22c86350bd207c40e586e70bae036c079872d0b2107c61f081f70339071620d83bb0c6904f609e862a833b067431a83e9052106761f183df0e39056e184835b02b505ee10285b282b71c3c09ec3df0c5d047e19482d081e30d9c07841198c3a0f7c30c40fb8c1e0f7c30540e38bfe0f7c2fd40db8c5a170a06cc59507be1642068c46f0d06083c10681130332010a063c2d90875030e0cd86f9087e11bc15b40c1822a11bc33840bb823204ba04fc0d90399025e31081df035d000625e80010929020e33c8142809b020c026409181820132040c0bb009901fe063804c80f301e4026407d80fa013203dc07b00990036006809080e70034068403d86c6025a018c70b0bc1001e0188007056616b2003c07300620fb40e280070b3a160c01e85cc800f00c41f686c90062001c1de818500fe13cc33282b3042216a203fc03107da001c0e2867907b2115c0e38081066a01fc02684e7013e17ca03fc0c300fe038c07440818bce163c01e85a880e700c41fa83ed0b3216cc01e85f08063001c2e0807307da19e4018808709d20de418d85bd0b7216dc1de80da806315fc03985c5000e071401881230272113c1d5811f046e0f34198872680630714039809f0b8a001c33c804d01020c1c1818237006101ce1fa83ed000e071433c80d307b217242e585c10b6a14b42dd8335069a13cc27d866509aa07c40f9835d0c9e01142188382800f01cc33c85dd06d2001c19f828b01c3030c02640dd830a06ac0d4407380e61142003c07307f219e41fb83f507da17741b4871f063a0f3419f800701c2037411d847301f604f40a0c1250b3504f608f8141033a082a07dc1230e3501ce03980fb05120f340ad8007027a047c09281230b35056e07d83f9063903ee03980fb0e3e0ab400340fb82b610aa039c1c50cf201cc390809f009a030c040833f06320a5a04fc28b046203ea039c67900e60134380828b0e5e0d0407080dd038a0fe4145842b0af605ec324407387f21c7c33c80c306820f240e283f701860cfc1b6800506d20d54123807f00e6027c371824b8566167a123c247076e04ec2cd4247847e16f42dd8569098e140c1ba85b4838b116c33c80c50682091c1fa83550b960f641e681c5038607b42ba42478cf2)))) (q (q (ReplayFast.packedGroup 6 0x10b408480e70126158c0dc8249026a0eda073c44f0b7a02d436885c1027e01d405582fc81471244175809d8a5616f2006c3210066028c04e80b7000a0034073805282070f640cd83fb0b9611943488501069a19ac2e08457038e086a04ec09d01470c84303409f82121d8404e81750e52040a031c09f0b9206bc03180d3013e17242c0817f05560f642db859b014616ec09783f50b960d3419a84f309f6199426a81f50dba1714022844f03ce0dfa097c17f0b0216dc031859b014616ec019810f013e17242e385c5049a113c08985bd03ba03c4049812f04d9018e04f85c90b02166c2db85c5077a16e4019867d00c60624021417f8b6e166c2e08581022a027c2e481af00660b5c19484ff0711027e1ec83fb07fe0ff40bf859b0b6e066c2c0809f0b8105fe2cd85b7033616042e5852b0b6e043c02b80550b7a054c280866b08ae0cd40e385bb025a082c0ff86b90189054e33d869303da16d40e8820a8257001404c81530256085417240e58336039427082e903a60a7a05ec3c10921023e23781e303ca075432f82e1053e05fc04780bc83970eec2dc41c5877a17220dfc1e5005100361a9800c8077066c02b82d9007600ba09ec109013101762c0859b0b6e06641c78019027a01720dbc46b03360e44200865f03c613820d8c0c5012d03c62e480f1035f0ef42dc40f18b7617241dc85c30b8a0dec27e82cb0b36160401985b7022606bc0d680f0835f0c24038809303ce14d426384d306ae025a0d6c0330456020c03140f18066044c1bd84fd0cfa1db4041869f008502ae01981130cfa087c1bd85350ad2024c11f826d09fa02ac0c480430eda020a055c37b0eb101ae17884cd00d603c411282b5015506ae08f81c0834b043404c416f85b605bc1c64191800a032c0e04083821e020a0a9c427027606441db843f02a60e9a08dc231074d01be03781c30306046a067c141019e025a0cfc5a10b6106761a482ed0cd6126c13a41998b0203042cd40a585da0292048c3c5012101ce1998072812f0d0404b417d867e025a064c0c9012d03860708096817f02fc04b40c5818a025a065c0cb012d05ee13f809682e30db404b416f86d6025a0b5c369012d0576144809682af0a2c04b41558506025a07dc453097d027e23780fa802b005404f40a3864e028a0a9c2170349052611586a082830cec04b413382a6025a098c343012d04be11580790da104ae21f843b032611d2092c04303560862091c5cb068e1702048c09107a5046e08d816a81db03b437540bd88de1b840a4409187a205740ab80bd000a09f41438090823f07e409940cd8cda04c205dc115064a19743b340978b4e16fc0668623017617942c685f702560ef404b8626819b16fc1dd85f701771794001858c811b066c10d408380f202b2007c2370c960332003c667000e08dc32583270b01001e11b83ab028219fc00383ff046e1cec29240078cfe001c2028237060e022c2cd4007846e001c007873b0105003e11b83ab024a19fc3ae83070a9204ba003c667064e00d411b8521075619fc05d852509ca003c003875d0119001e25682370cfe001c08f83b7049a05f208fc4290d3a0ebc13641138246157a07ac19b01720142050c19b041a130437c80f50131017e26984f90a061b041be845508b2017c14a811e80970b6c170846f0e921a0c26080f50226012c050414f841610e410740ed8cc61b6a04dc0ed0dd50036006809a80ff01fc0e040a3810e028a085c24d05b209c2057c10b0ac602ba046c08d060d05260f181ea82870d5419e8508815712c4055413d82020b12098c04d060504be3b6804c81bf022406f412d810e03a2094c01308a9025609286888043008404a409f827a027a024c0210091047e09e81cc808b0084022405f8042017a055c021027a126201ec73d0bcd009e0f68466804b1cdc2d5402380f606a2000c003015600042d980030b560ee420185b08003009400180ab004600f400084c50a02009c09485a6804f000c2d185ab077216c408f80268253000c22785a501bb1bbc0da86ea804f000c2d583b90b6200f4013845509e6113c01085a30a16169432680f1012a0d541ad838f0b51009e2d583b90b62168c00983a3073a009c37a864d0b3a067c2264001807a000c2d585a30cd6000406e83b908aa16c4009844f0dea19341d0859c81bb16ac2d1834d0b52045419482d1073100f600185ac800304f42d1850b0b4e0ee40004025804a06a403d8075000602ac2d580250046168c0d38419026204a40b785ad007a194c2d78393077216c410d844f080616a42d285b302f6123c0d88496807b00842d585a30a16169c11080dd0976130c1dc85b1089e086c2d28509007a025206ec5a70b46037424a85a903f616ca06ec5a30b4e088428b40ab800600940d381a9024a04b403d86e30b5a1a7c01680ab045100960018023039e16740cf80250d06000c0f085b3039e16740ef81c701ba13cc332868107fe19e42d8852f0b5d037611a845707b20e9a012c00303c216cc34181c7004a03742d7411f869a16a4082c115023d03762d583b90b5a16c420f82df07e2081a013c44f0b5900962d583c7072613e42d68491089e1932011c3270291008629980210a5a14a400185268043151c0108533004614b40278528804314dc1de854b0a6e00841dd8542804314dc2a38021004e) (q (ReplayFast.packedGroup 6 0x17b41c980290bc201740268585089e16dc2f182eb03b612cc2e6405d8bd6113c02a803c80b319bc28c4055800e07640264053800e0acc3ba404d8eea092c003404982d60502022c62b077617e201dc155005a025a014c029000d00be0bd804c8053161437d80c7003b17a41dd85de801f0d2437f80a4801b05541ea400b81860f42004c6d9078a0f440ae815702aa047c00281d100fd001e00385b9038a002c003803b0b6a00a42e2801d038e166c00485810b6e066c006811f0ec20264002812b0276063402c80d4801b166c2e285b7033600740e380090b02109421f82d5001a082c08780430dca00ba006c0090b3616dc0cd85c5084a10fc16a82cb000e030c005852b0b7a170401d85b50052172c0f6867b0a0e00bc26a8551036213d2005c5b70b36160400e81c7011a0034003c59b0b8a00242c085b70016001c2e0800f0ed5001e2db859b0b0200242e2800b0b9201142dd80070ed101162c0859b0b8a113c2de81e70b6e002400585c90052172c28782eb069a0ee4024805f0b861a8c26380aa8077166c01485cb0b8a16040f780450b7600ec02a85b90066113c2de82eb00a617041a680f10166012423d86a280a700ec029400f822a0ca40074055838a00ee2e285b70b02166c01485cb008a16ec00e81c70336086c004800b0b72113c2e0834d03de16f430f80b30092096c351400b8016015401d40458b3606ec01485c5003a071c00485810b6e017403085c3008a072a030c19b04360854003811b09ea1aec087820b053e0204095405d8b9217141de85b9000e1daa00fc3d107e60554021401d803a104c00f859b001216042db802f02361aec03e85c5000e1b942dc86b7074e0ea41de85c104721724021819b087e030c08785230a260aec22783b70b7a051c0a980ad0a06024c26386ef028100be00485810b3616dc2e1876b0776066c21f85b90b8a0b64005401d803e00242c0859b003a00bc2e1876b077601742dc402f864a046c35d80da803b007c2cd80090b0216dc01485cb005e19ac22c812300c6046c35d807d00c20c1c30285b9047217141de86e50b92010c1d4810f01c205f404b812d003a0a3c0e8806501b1018e2c0859b0b6e170c3b583bb0b721714022c033064e042c005402f8a0201142314029801216dc201845f03ca00a2016c0cb032a024200fc01f0b9200b42e583bd0b7216042cd8033001216dc2e2876b0052113c33e8113037e043c1d3822b035a01e401740298b9216042cd85b7077a1dac2dc867d005100b601685c1003e014e2c085b7022a166c2e483bd0b720ca42e2800f0ed500b62cd801f0b9216ec2c085b706f60d341dc84590b8613e425b84c7077a16e42e2844f0b7a04fc05586e8803f16ec2cd80090b0216dc0cd801f0436170409b802d0b95007e2db801f0b96078c2db846b0b36066c0048581036e11e415185b907760e9c2e1401f8b76007c2e0859b0b6e066c004802d869a116427984fb0cca135401680458a5604fa016c4630d4a0df200fc5bb0b3600242c085b7033211bc08a81ed011e172c01684a702de047c38285b700ba16e423780090b360eec37c85c50b8602641d384f5017e05c400f8130805b13cc332870708c900262cd85b70b0200b400485c30336072c019806702e60542017c07101d100b63b580098b3600241f685c50b9216dc2c0867900c600bc0d780330652063c089869d000a00b42b18082805f166c2db8581021e0034007c03304ca181c089806d04920522006c1af0b910026004859b0b02018c1ec85b7072e17140cd83fb07fe172c087800d0b76003c017820b033202740e385b503de0564227813e805f043c00581ed023e00bc0b4844f044e08fc12a85bd01da0bbc06780b0805f03f407c8101016201d40a6817c801f16dc2cd80630b0200241cb85c507f6172c00685bb07fe043c069800b07fa171c20e841b001e00140758045005e16ec2cd85b7033616041058199038e1704195834d013e0d54356402f80160ff41ff83fb0336047c2ad85b5005e086c227832a805f07b42e5841307b2071c100845701ca13e4279831f094a16f40de82eb0179003e2c0859b00c616dc00483970b8a002c006819b082604ec1db844f047e0afc2de832b033211bc0f6869b01da0e140a0400d87fe043c1fd85cb00160ff40cd83d90242021c2e0800d063616f40a985010cd61ae422b81c7060e053c0968715017e05a2006c4e907fd00262cd80090b76003400785b8801b00242dd85810b3616dc0e283ff001a0fec2e583ff010e066c1ec85c502da0c1c18183a5046203540a88139015204ca006c7210b8100262cd858100c60f642db82f7005e0fb41fb867907ea172408785cb077a16e4019800d0b7a026c0f681b503de00242da81d100a6064204dc5bd00661a4404d834d0b820ca405a86fd00e203fc0be402f8a1e166c2c083d90b6e171c017810301461724224844b036606840d184150786140c26383bd0b8a0604227830f0b7900be071802f0b71038e2db858103da07bc2da81c5013b0ffc08781d3029d00be2cd81ef0b6a160403185b7005e038c04e402f8066066c1ff800b005e043c0e9805281c716dc2cd85810cfa00cc0da85c70b9207742e0832901c6072420640a38b36171c2c080630b6e040c2e484150a0612dc25084c7077a16e401980a3088e17140c78113000a) (ReplayFast.packedGroup 6 0xe00080030039002e000801c8007001c019819700021bec002800d000617ac22780790dbe058c0bc81c701f613e4279803d096e178c2f385e900b20082001c007000a00b40058005005a000c0e18183038219dc0fe813101fa0f3c0ab83cd00a2007a006c00700021bec2f0400b82be052c0eb83f10019000e003800503ae00ec0024001800e002c00281cf000610bc000400b800e000c00281cf008e06a404a807b045e0ff41d34003800e017400180870049000e003800300c2001c00281cf011a1cb400180f3015201142fe800f05da002c094806909e5002e00382ed000a073c005806907b213cc2bb400f800e00140e780030e5a02342fe8045015203cc004845509f213cc27d84b7098e1354040844f001e1c3c2fd86b50cb1003e1dd874b004217d2002c00f0b3e001c159800f000a1dd2007c00f0afe001c0078005000300040cf400f811e00142b38007000a000407b4005800e00142cf82b3000a02b4007859f0b0a0074008c0070222024c339809a801f001c002806d0b3e02b4007844f007a02bc00e84eb0d1614041ec866b0061003e003859f00da161422786fb056600cc01e80790dbe065c27581610a0219ac018843507b20362002c007015a02d4002857f0002003c05d8115002202740c28017084a026400d82e107fa0e9c1c3822f01fe01ec08c401b800e04540688043014e021408c401788de005c17083fd0875005e0ad80068023001c002857f00020092007c007000a15fc0008039015a02d4007832b00be009404e818507fe010c1d3869f045e01ec01180b7027a081a007c08b0049001600380b5015a066c002846f001e019c00880370096110c22280990036013c086832f0cb90046047804d006a004400b81c70826026422b807d00ed003e003846f0336000c05d80c1011a1a0c17086d5013204041c34005815a023c05980b5005e0184002858f0662003c2c4834d012204a422a83d90015003e00380cd01550016056808f005e01840cd802b00ca004c00284130132003c0f68761038e03ec27986650c9e0292007c0a90d210016056808f005e00ac05a832b00ca018400980b30336015c01f8005054201040848063001e02c403880fd02861d840e3815903de0292020c057015a023c017802b016a0cac03280050542066c36a803f00e60bbc007804080e7001c02b80ad011e00bc01580b5065601940308013000a0a840cd86d5016601ec02080710286025c04184f30a1a0292020c007016208240d4400580ae066c056843f059602f401780c3016602d4015832b00ca01040b2803f011e018400980050212018c00780b100e21d440a1813100fe020c27d851f0089003e030801300ea033c0418073001e13cc0a185d1090d018e003807b0ac602c2002c00506ee04ec0c6818703da0ae426b81430262119c347808280af001c056808f005e0194059868300ae1c640314057800e1a0c0cd843f05ca015c14f81670d0e043c0bb804280cb001c0cd800b01721aac339402b800e02d4056808f005e0184059819b009e028c04f843f082600ac04c406180c20eec032402b8056001c0098089045a1cd2044c0070112158c362821d038e032422b807d8d1e01f2015c00702120224341802b0ec203e4074409f800e022404f802b05ca043c14f8222813f001c1518734805f001c056808f016a0004033858f005e0cb405f841f013d02fe2c780670b120d34094809189e619940488582813f001c0cd80b90d0602fc04f8249076e051c0d3409f833602e405980070d06027c0d340bf800e066c05c8683011e1bdc03c8197021604740028043020e130405f824907a608f421b8272817f09c421b80d880a3035c003402f800e02cc0cd808f009e03d40098051000e0b7c119843f082605b401740bd884a0b5421f40b5889e02b2059c007027203ba056c0ad0bd502be00385850b3e037c37d801c815b16b42c98007056602b200dc0070d061d243a3829f0316006a056c0010bf9022e00382150d060274021808b035102ae028800681531c341dd8738814b173c1dd85d680ff0d2403f400b883e002a051c007083e013c005409f824e049204ec75b000d026e00382e306520acc019819704e60a9c0314093800e0b8c194803300321b7c0858249012601ec057409381321acc002407788de04340b88076806b00440d28746802f001c01a804f002d02462c786930b15023e1598006810f0004003405980b21452017c2a9005e0c1a041c6cd08aa0d24304408185fe145203fc3470c1101f6266864f0ba501e609d847c805300b4098815d0355003e014800e80db00a42f8406780521662032c0290c05018e014840e80c300a431c403b87e200ea004c3d90012004a026c3d90026107c2b640358646041438b80350132042c36381930009002620f8008805b0314339802c80530134201802880bf043c04280b6809b018401480070002017c026819e80c315fc02f804d000d017e00380f700520176000856680ab0bb41a2806880430bac33286dd0041013601481e1085d00a6003804d00ba00a4157859e8053018402a8029000e018c0f785e105da179c2f4835900be0e7c25940638b9a013402e83ef0d0901862db85eb009a01741f7841f0da605543a0405b8696016a02fc2ed0cd20d14354405d80ba16dc02683fb0d16167a02ec5eb0bd2))) (q (ReplayFast.packedGroup 3 0x400280f3069a163a008c0010b220eec2c340038006001e0008584800702b4002800d000202ac0cd8007017a028408f846f00060702005c005001a00b4014801106aa009a001c1170d0d000600580010006014a003c04f000d005e361800680271a2400340118ca2001a007c1a9000d00360e780068007000c047800b8002167a001c0010b3e003c0058003002200042f540038016000c0008259001a0bb42f5844f0bce0d6400b80130d7205142f684c50a0209dc03585e2802f107c1ac819d098a140406e85e28007000c007c00100d9000e005800700061c94019801106520b8c00c8273042e0b0c02484ed0281) (q (ReplayFast.packedGroup 2 0xe00180010afd000e00080050006005c2c240038006000407b4003800a000c00b80068007001c0088005015a000c079800d006a00241a482ed000200140dd858f00aa0d6425d84f3099e016c24a84a7002a1152004c005001a02b401a80030012006422a84f30cca002c002800d0002004c037800e8033) (ReplayFast.packedGroup 0 0x1800100cd)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437587 : (runProg 5 (evenMask 217) (s2437587,get4 s2437587 0) p2437587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h44 h51 h58 h60 h61 h63 h64 h110 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R u28 Z1375 28)
  have u26 := (R u60 (R u28 (R u27 Z1379 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1382 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1384 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1385 27) 28) 60)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2437587 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1617,Z2793,Z4109⟩,⟨Z454,Z1884,Z3327,Z454⟩,⟨(R u71 Z732 71),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3882,(R u71 Z732 71)⟩,⟨(R u71 Z1148 71),(R (R Z2460 u44 44) u64 64),(R (R Z4016 u12 12) u26 26),(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1704,Z2835,Z4132⟩,⟨(R Z526 u91 91),(R u70 Z1941 70),Z3575,(R Z526 u91 91)⟩,⟨Z873,Z2258,Z3929,Z873⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2547,(R Z4036 u20 20),(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨(R u70 Z279 70),Z1748,Z2909,Z4158⟩,⟨Z612,(R u71 Z1999 71),Z3713,Z612⟩,⟨(R Z949 u91 91),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3963,(R Z949 u91 91)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2713,(R Z4055 u26 26),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1826,(R (R Z3210 u110 110) u122 122),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z667 70),Z2051,Z3830,(R u70 Z667 70)⟩,⟨(R Z1051 u69 69),(R u63 Z2394 63),Z3991,(R Z1051 u69 69)⟩,⟨Z1520,Z2761,(R Z4091 u32 32),Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1629,Z2800,Z4115⟩,⟨Z463,Z1892,Z3353,Z463⟩,⟨Z771,Z2170,Z3902,Z771⟩,⟨(R u71 Z1155 71),(R Z2483 u110 110),(R Z4021 u12 12),(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1720,Z2844,Z4138⟩,⟨Z562,(R Z1952 u110 110),Z3613,Z562⟩,⟨Z884,Z2267,(R Z3945 u20 20),Z884⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z4040 u20 20),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z302 71),Z1775,(R u57 Z2927 57),(R u71 Z302 71)⟩,⟨Z619,Z2005,Z3724,Z619⟩,⟨(R Z998 u92 92),Z2335,Z3969,(R Z998 u92 92)⟩,⟨Z1490,Z2729,(R Z4059 u26 26),Z1490⟩⟩,⟨⟨(R u1 Z373 1),Z1836,Z3304,(R u1 Z373 1)⟩,⟨(R Z682 u110 110),Z2061,Z3840,(R Z682 u110 110)⟩,⟨(R u6 Z1077 6),Z2409,Z3998,(R u6 Z1077 6)⟩,⟨Z1526,Z2771,(R Z4095 u32 32),Z1526⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1638 u92 92),Z2805,Z4119⟩,⟨Z472,(R u6 Z1915 6),Z3376,Z472⟩,⟨Z778,(R (R Z2195 u44 44) u59 59),(R Z3908 u26 26),Z778⟩,⟨Z1196,(R Z2487 u110 110),(R Z4025 u12 12),Z1196⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1727,(R u52 Z2865 52),Z4145⟩,⟨(R Z576 u92 92),(R u7 Z1971 7),Z3645,(R Z576 u92 92)⟩,⟨Z894,(R Z2274 u124 124),Z3951,Z894⟩,⟨(R u28 (R u27 Z1323 27) 28),(R u123 Z2638 123),(R Z4044 u20 20),(R u28 (R u27 Z1323 27) 28)⟩⟩,⟨⟨(R u71 Z310 71),Z1784,(R (R (R u123 (R Z3050 u91 91) 123) u124 124) u127 127),(R u71 Z310 71)⟩,⟨(R Z631 u69 69),Z2025,Z3759,(R Z631 u69 69)⟩,⟨(R (R Z1003 u92 92) u116 116),Z2345,(R Z3980 u12 12),(R (R Z1003 u92 92) u116 116)⟩,⟨Z1509,(R (R Z2747 u113 113) u125 125),Z4079,Z1509⟩⟩,⟨⟨(R u65 Z405 65),(R Z1850 u116 116),(R (R Z3311 u124 124) u127 127),(R u65 Z405 65)⟩,⟨(R u7 Z703 7),(R u57 Z2076 57),Z3868,(R u7 Z703 7)⟩,⟨(R u70 Z1100 70),Z2421,Z4002,(R u70 Z1100 70)⟩,⟨(R u63 Z1549 63),Z2782,(R Z4100 u32 32),(R u63 Z1549 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u65 Z1673 65),(R u63 Z2815 63),Z4125⟩,⟨Z501,(R u6 Z1924 6),Z3385,Z501⟩,⟨(R u65 Z821 65),Z2250,Z3919,(R u65 Z821 65)⟩,⟨Z1204,(R u57 Z2505 57),(R Z4030 u12 12),Z1204⟩⟩,⟨⟨Z190,Z1736,Z2900,Z4151⟩,⟨Z580,(R u71 Z1991 71),Z3670,Z580⟩,⟨Z928,(R Z2301 u61 61),Z3957,Z928⟩,⟨(R (R u27 Z1348 27) u59 59),(R u60 (R u52 Z2658 52) 60),(R Z4051 u26 26),(R (R u27 Z1348 27) u59 59)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1799,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z650 6),Z2043,Z3803,(R u6 Z650 6)⟩,⟨Z1041,(R u63 Z2385 63),(R Z3984 u26 26),Z1041⟩,⟨Z1513,Z2753,Z4085,Z1513⟩⟩,⟨⟨Z448,(R Z1874 u5 5),Z3317,Z448⟩,⟨(R u71 Z726 71),(R (R Z2138 u44 44) u58 58),Z3876,(R u71 Z726 71)⟩,⟨(R u7 Z1130 7),(R Z2434 u127 127),Z4007,(R u7 Z1130 7)⟩,⟨Z1562,Z2786,Z4105,Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1622,Z2794,Z4111⟩,⟨Z457,Z1886,Z3333,Z457⟩,⟨Z735,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3883,Z735⟩,⟨(R u71 Z1150 71),(R (R Z2461 u44 44) u64 64),(R Z4018 u12 12),(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1707,Z2836,Z4133⟩,⟨Z554,(R u70 Z1944 70),Z3579,Z554⟩,⟨Z875,Z2260,Z3932,Z875⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u52 Z2553 52),(R Z4037 u20 20),(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1769 u51 51),(R Z2910 u116 116),Z4160⟩,⟨Z613,(R u71 Z2000 71),Z3716,Z613⟩,⟨(R Z950 u91 91),(R (R Z2328 u105 105) u125 125),Z3965,(R Z950 u91 91)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z2721 u61 61),(R Z4056 u26 26),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1830,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z670 70),Z2054,Z3833,(R u70 Z670 70)⟩,⟨(R Z1053 u69 69),Z2395,Z3992,(R Z1053 u69 69)⟩,⟨Z1522,Z2762,(R Z4092 u32 32),Z1522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1634 u92 92),Z2801,Z4116⟩,⟨Z466,Z1895,Z3372,Z466⟩,⟨Z772,(R (R Z2191 u44 44) u59 59),(R Z3905 u20 20),Z772⟩,⟨(R u71 Z1156 71),(R Z2484 u110 110),(R Z4022 u12 12),(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1722,Z2845,Z4140⟩,⟨Z568,Z1958,Z3620,Z568⟩,⟨Z886,(R Z2270 u124 124),(R Z3946 u20 20),Z886⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z4041 u20 20),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z303 71),Z1777,(R u57 Z2928 57),(R u71 Z303 71)⟩,⟨Z622,Z2011,Z3733,Z622⟩,⟨(R (R Z999 u92 92) u116 116),Z2340,Z3971,(R (R Z999 u92 92) u116 116)⟩,⟨Z1491,Z2730,(R Z4061 u26 26),Z1491⟩⟩,⟨⟨(R u1 Z376 1),(R Z1846 u116 116),Z3305,(R u1 Z376 1)⟩,⟨Z686,(R u57 Z2067 57),Z3854,Z686⟩,⟨(R u70 Z1089 70),Z2410,Z3999,(R u70 Z1089 70)⟩,⟨Z1532,Z2776,(R (R Z4096 u32 32) u51 51),Z1532⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1639 u92 92),Z2806,Z4121⟩,⟨Z474,(R u6 Z1918 6),Z3380,Z474⟩,⟨Z781,(R u123 Z2206 123),(R Z3914 u32 32),Z781⟩,⟨Z1198,(R u57 Z2493 57),(R (R Z4026 u12 12) u51 51),Z1198⟩⟩,⟨⟨Z187,Z1730,Z2887,(R Z4147 u51 51)⟩,⟨(R Z577 u92 92),(R u7 Z1977 7),Z3651,(R Z577 u92 92)⟩,⟨Z896,Z2276,(R Z3953 u32 32),Z896⟩,⟨(R u28 (R u27 Z1325 27) 28),Z2639,(R Z4046 u20 20),(R u28 (R u27 Z1325 27) 28)⟩⟩,⟨⟨(R u71 Z311 71),Z1786,Z3158,(R u71 Z311 71)⟩,⟨Z633,Z2038,Z3760,Z633⟩,⟨Z1017,Z2346,(R Z3981 u20 20),Z1017⟩,⟨Z1510,(R (R Z2748 u113 113) u125 125),Z4080,Z1510⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1851 u116 116),(R (R Z3312 u124 124) u127 127),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z714 71),(R u57 Z2078 57),Z3873,(R u71 Z714 71)⟩,⟨(R u70 Z1102 70),(R Z2429 u127 127),(R Z4004 u51 51),(R u70 Z1102 70)⟩,⟨(R u63 Z1550 63),Z2783,Z4102,(R u63 Z1550 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u65 Z1679 65),(R u63 Z2820 63),(R Z4126 u51 51)⟩,⟨Z504,(R u6 Z1925 6),Z3386,Z504⟩,⟨(R u65 Z824 65),Z2253,Z3922,(R u65 Z824 65)⟩,⟨Z1207,(R u57 Z2506 57),(R (R Z4032 u20 20) u26 26),Z1207⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1741,(R Z2906 u116 116),(R Z4153 u51 51)⟩,⟨Z607,(R u71 Z1993 71),Z3707,Z607⟩,⟨Z931,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3958,Z931⟩,⟨Z1428,(R u60 (R u52 Z2661 52) 60),(R Z4052 u26 26),Z1428⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u52 Z1802 52),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z653 6),Z2045,Z3806,(R u6 Z653 6)⟩,⟨Z1043,(R u63 Z2388 63),Z3988,Z1043⟩,⟨Z1514,Z2754,Z4086,Z1514⟩⟩,⟨⟨Z450,Z1879,Z3318,Z450⟩,⟨(R u71 Z727 71),(R (R Z2140 u44 44) u58 58),Z3878,(R u71 Z727 71)⟩,⟨(R u71 Z1139 71),Z2435,Z4008,(R u71 Z1139 71)⟩,⟨Z1563,Z2790,Z4106,Z1563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1627,Z2796,Z4113⟩,⟨Z459,Z1889,Z3337,Z459⟩,⟨(R (R Z760 u12 12) u32 32),(R (R Z2167 u105 105) u122 122),Z3884,(R (R Z760 u12 12) u32 32)⟩,⟨(R u71 Z1152 71),Z2466,(R (R Z4019 u12 12) u32 32),(R u71 Z1152 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1716,Z2838,Z4135⟩,⟨Z557,(R u70 Z1947 70),Z3589,Z557⟩,⟨Z880,Z2262,Z3942,Z880⟩,⟨Z1312,Z2586,(R Z4038 u20 20),Z1312⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1773,(R Z2911 u116 116),Z4163⟩,⟨Z616,(R u71 Z2002 71),Z3718,Z616⟩,⟨Z978,Z2330,Z3966,Z978⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z2722 u61 61),(R (R Z4057 u26 26) u51 51),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1832,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z673 70),Z2059,Z3835,(R u70 Z673 70)⟩,⟨(R Z1055 u69 69),(R u63 Z2399 63),Z3994,(R Z1055 u69 69)⟩,⟨Z1523,Z2764,(R Z4093 u32 32),Z1523⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1635 u92 92),Z2803,(R Z4117 u51 51)⟩,⟨Z468,(R Z1900 u69 69),Z3373,Z468⟩,⟨Z775,(R (R Z2193 u44 44) u59 59),(R Z3906 u20 20),Z775⟩,⟨Z1158,(R Z2485 u110 110),(R Z4023 u12 12),Z1158⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1724,(R Z2856 u127 127),(R Z4141 u51 51)⟩,⟨(R Z574 u92 92),(R u7 Z1967 7),Z3635,(R Z574 u92 92)⟩,⟨Z889,(R Z2272 u124 124),(R Z3947 u26 26),Z889⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z2592 u113 113) u122 122),(R (R Z4042 u20 20) u51 51),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z308 71),Z1778,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z308 71)⟩,⟨Z625,Z2016,Z3735,Z625⟩,⟨(R (R Z1001 u92 92) u116 116),Z2341,Z3972,(R (R Z1001 u92 92) u116 116)⟩,⟨(R (R Z1502 u26 26) u32 32),Z2736,(R Z4077 u32 32),(R (R Z1502 u26 26) u32 32)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1848 u116 116),Z3306,(R u65 Z396 65)⟩,⟨(R u7 Z691 7),(R u57 Z2070 57),Z3861,(R u7 Z691 7)⟩,⟨(R u70 Z1093 70),Z2412,Z4000,(R u70 Z1093 70)⟩,⟨Z1534,Z2780,(R Z4097 u32 32),Z1534⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u1 Z1653 1),(R u63 Z2808 63),Z4123⟩,⟨(R u27 Z490 27),(R u6 Z1921 6),Z3382,(R u27 Z490 27)⟩,⟨Z784,(R u123 Z2216 123),Z3917,Z784⟩,⟨Z1200,(R u57 Z2496 57),(R Z4027 u12 12),Z1200⟩⟩,⟨⟨Z188,Z1731,Z2888,Z4148⟩,⟨(R Z578 u92 92),(R u7 Z1978 7),Z3652,(R Z578 u92 92)⟩,⟨Z898,(R Z2297 u61 61),(R Z3954 u32 32),Z898⟩,⟨(R u28 (R u27 Z1328 27) 28),(R u123 Z2640 123),(R Z4049 u26 26),(R u28 (R u27 Z1328 27) 28)⟩⟩,⟨⟨(R u71 Z312 71),Z1794,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z312 71)⟩,⟨(R u6 Z641 6),Z2040,Z3762,(R u6 Z641 6)⟩,⟨Z1032,Z2382,(R Z3982 u20 20),Z1032⟩,⟨Z1511,(R (R Z2751 u113 113) u125 125),Z4082,Z1511⟩⟩,⟨⟨Z421,Z1852,(R (R Z3313 u124 124) u127 127),Z421⟩,⟨(R u71 Z720 71),(R u57 Z2080 57),Z3874,(R u71 Z720 71)⟩,⟨(R u70 Z1103 70),(R Z2431 u127 127),Z4005,(R u70 Z1103 70)⟩,⟨(R u63 (R u27 Z1552 27) 63),Z2784,Z4103,(R u63 (R u27 Z1552 27) 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1687 u105 105) u113 113),(R u63 Z2821 63),Z4127⟩,⟨Z507,(R u70 Z1935 70),Z3417,Z507⟩,⟨(R u65 Z830 65),Z2254,Z3925,(R u65 Z830 65)⟩,⟨Z1212,(R u52 Z2542 52),(R Z4034 u20 20),Z1212⟩⟩,⟨⟨(R u70 Z277 70),Z1744,(R Z2907 u116 116),(R Z4154 u51 51)⟩,⟨Z609,(R u71 Z1994 71),Z3708,Z609⟩,⟨Z937,(R (R Z2324 u105 105) u110 110),Z3959,Z937⟩,⟨(R Z1450 u61 61),(R u60 (R u52 Z2664 52) 60),(R Z4053 u26 26),(R Z1450 u61 61)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u52 Z1805 52),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z661 70),Z2048,Z3817,(R u70 Z661 70)⟩,⟨Z1045,(R u63 Z2390 63),(R Z3989 u32 32),Z1045⟩,⟨Z1518,Z2755,Z4088,Z1518⟩⟩,⟨⟨Z451,Z1881,Z3319,Z451⟩,⟨(R u71 Z729 71),(R (R Z2141 u44 44) u58 58),Z3880,(R u71 Z729 71)⟩,⟨(R u71 Z1142 71),(R (R Z2456 u44 44) u64 64),Z4012,(R u71 Z1142 71)⟩,⟨(R (R Z1585 u91 91) u127 127),Z2791,(R Z4107 u51 51),(R (R Z1585 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1628,Z2797,Z4114⟩,⟨Z460,Z1890,Z3341,Z460⟩,⟨Z768,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3885,Z768⟩,⟨(R u71 Z1153 71),(R Z2482 u110 110),(R Z4020 u12 12),(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1718,Z2839,Z4136⟩,⟨Z560,(R u70 Z1950 70),Z3602,Z560⟩,⟨Z882,Z2264,(R Z3943 u12 12),Z882⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z2588 u113 113) u116 116) u122 122),(R Z4039 u20 20),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z301 71),Z1774,(R u57 Z2926 57),(R u71 Z301 71)⟩,⟨Z618,(R u71 Z2004 71),Z3719,Z618⟩,⟨Z980,Z2332,(R Z3967 u51 51),Z980⟩,⟨Z1481,(R Z2726 u61 61),(R Z4058 u26 26),Z1481⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1834,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z676 70),Z2060,Z3837,(R u70 Z676 70)⟩,⟨(R Z1056 u69 69),(R u63 Z2401 63),Z3996,(R Z1056 u69 69)⟩,⟨Z1525,Z2770,(R Z4094 u32 32),Z1525⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1636 u92 92),Z2804,Z4118⟩,⟨Z469,(R Z1901 u69 69),Z3375,Z469⟩,⟨Z777,(R (R Z2194 u44 44) u59 59),(R Z3907 u26 26),Z777⟩,⟨Z1194,Z2486,(R Z4024 u12 12),Z1194⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1725,(R u52 Z2860 52),Z4142⟩,⟨Z575,(R u7 Z1968 7),Z3641,Z575⟩,⟨Z892,(R Z2273 u124 124),(R Z3948 u26 26),Z892⟩,⟨(R (R Z1321 u92 92) u122 122),(R u123 Z2637 123),(R Z4043 u20 20),(R (R Z1321 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z309 71),Z1780,(R u123 (R u121 Z3039 121) 123),(R u71 Z309 71)⟩,⟨(R Z627 u69 69),Z2022,Z3758,(R Z627 u69 69)⟩,⟨(R (R Z1002 u92 92) u116 116),Z2343,(R Z3979 u12 12),(R (R Z1002 u92 92) u116 116)⟩,⟨Z1508,Z2742,Z4078,Z1508⟩⟩,⟨⟨(R u65 Z399 65),(R Z1849 u116 116),Z3310,(R u65 Z399 65)⟩,⟨(R u7 Z694 7),(R u57 Z2072 57),Z3866,(R u7 Z694 7)⟩,⟨(R u70 Z1095 70),Z2419,Z4001,(R u70 Z1095 70)⟩,⟨(R u63 (R u27 Z1547 27) 63),Z2781,(R Z4098 u32 32),(R u63 (R u27 Z1547 27) 63)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u65 Z1670 65),(R u63 Z2814 63),Z4124⟩,⟨(R u27 Z493 27),(R u6 Z1923 6),Z3384,(R u27 Z493 27)⟩,⟨Z787,(R Z2218 u105 105),Z3918,Z787⟩,⟨Z1202,(R u57 Z2497 57),(R Z4028 u12 12),Z1202⟩⟩,⟨⟨Z189,Z1733,Z2899,Z4149⟩,⟨(R Z579 u92 92),(R u71 Z1988 71),Z3654,(R Z579 u92 92)⟩,⟨Z925,(R Z2299 u61 61),Z3955,Z925⟩,⟨(R u27 Z1334 27),(R (R Z2643 u113 113) u116 116),(R (R Z4050 u26 26) u32 32),(R u27 Z1334 27)⟩⟩,⟨⟨(R u71 Z313 71),Z1798,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z313 71)⟩,⟨(R u6 Z647 6),Z2042,Z3763,(R u6 Z647 6)⟩,⟨Z1039,Z2383,(R Z3983 u26 26),Z1039⟩,⟨Z1512,(R (R Z2752 u113 113) u125 125),Z4083,Z1512⟩⟩,⟨⟨(R (R Z442 u12 12) u26 26),Z1869,(R (R Z3315 u124 124) u127 127),(R (R Z442 u12 12) u26 26)⟩,⟨(R u71 Z723 71),Z2117,Z3875,(R u71 Z723 71)⟩,⟨Z1105,(R Z2433 u127 127),Z4006,Z1105⟩,⟨(R u63 (R u27 Z1553 27) 63),Z2785,Z4104,(R u63 (R u27 Z1553 27) 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1693,Z2833,Z4128⟩,⟨(R Z525 u91 91),(R u70 Z1938 70),Z3472,(R Z525 u91 91)⟩,⟨(R (R Z840 u89 89) u113 113),Z2256,Z3926,(R (R Z840 u89 89) u113 113)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u52 Z2544 52),(R (R Z4035 u20 20) u32 32),(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨(R u70 Z278 70),Z1746,(R Z2908 u116 116),(R Z4156 u51 51)⟩,⟨Z610,(R u71 Z1997 71),Z3710,Z610⟩,⟨(R Z945 u91 91),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3962,(R Z945 u91 91)⟩,⟨(R (R Z1476 u89 89) u125 125),Z2706,(R Z4054 u26 26),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1821 u44 44),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z664 70),Z2049,Z3823,(R u70 Z664 70)⟩,⟨Z1048,(R u63 Z2392 63),(R Z3990 u32 32),Z1048⟩,⟨Z1519,Z2758,(R Z4090 u32 32),Z1519⟩⟩,⟨⟨Z453,Z1883,Z3320,Z453⟩,⟨(R u71 Z730 71),(R (R Z2143 u44 44) u58 58),Z3881,(R u71 Z730 71)⟩,⟨(R u71 Z1144 71),(R (R Z2458 u44 44) u64 64),(R (R Z4015 u12 12) u20 20),(R u71 Z1144 71)⟩,⟨(R (R Z1586 u91 91) u127 127),Z2792,Z4108,(R (R Z1586 u91 91) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2437587 ok2437587)
