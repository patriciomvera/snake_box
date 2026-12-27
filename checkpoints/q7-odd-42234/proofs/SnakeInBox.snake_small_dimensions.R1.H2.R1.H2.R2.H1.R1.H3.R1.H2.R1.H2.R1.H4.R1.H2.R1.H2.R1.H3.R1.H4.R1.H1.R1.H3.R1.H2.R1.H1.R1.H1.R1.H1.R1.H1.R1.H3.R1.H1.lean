import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1820341 : Store4 := (node (node (node (node (node (lf 548883) (lf 401453) (lf 663625) (lf 3326211)) (node (lf 100615582834835) (lf 12416639129) (lf 1558295504352788506) (lf 3375425)) (node (lf 14832345237) (lf 5033746499) (lf 130307497681093) (lf 3391859)) (node (lf 1324087980348203042) (lf 128107132035269) (lf 893005) (lf 125357748158536))) (node (node (lf 647215) (lf 12282388643) (lf 1531270608053633044) (lf 3326221)) (node (lf 84628054252200188107210772) (lf 855787295844221098) (lf 1826911) (lf 3162443)) (node (lf 10671579287) (lf 55530505183301) (lf 131407277777123) (lf 3383707)) (node (lf 10994736874783114616866) (lf 12175328513094859710530) (lf 16040943847) (lf 128658162139236))) (node (node (lf 12013756563) (lf 103915996881045) (lf 103367511432038939215052822) (lf 3408153)) (node (lf 50031738707987) (lf 103916332548268) (lf 5973352481) (lf 3539287)) (node (lf 2617548835) (lf 1026937276696404162) (lf 128108608659657) (lf 1736788)) (node (lf 3288703013) (lf 12249124497688531386436) (lf 811091) (lf 3288703013))) (node (node (lf 99516339658901) (lf 105015777091735) (lf 5973385241) (lf 3326251)) (node (lf 1286173) (lf 12819325087) (lf 15772459235) (lf 3359079)) (node (lf 1351717) (lf 127008023044291) (lf 131407411765419) (lf 109963377180726)) (node (lf 4228243499) (lf 7449731147) (lf 3113020) (lf 4228243499)))) (node (node (node (lf 1597603) (lf 3959857203) (lf 6107603027) (lf 3482023)) (node (lf 118209782161559) (lf 11584834534455804051498) (lf 122610245001371) (lf 3547567)) (node (lf 2214846491) (lf 13624713411) (lf 1062977070778040516) (lf 3539315)) (node (lf 127005875298467) (lf 8560262142083443769540) (lf 130307900350637) (lf 119860995244116))) (node (node (lf 1695919) (lf 6863008549520194945170) (lf 120960776315076) (lf 3260687)) (node (lf 101715094462601) (lf 855786745484361882) (lf 6376054863) (lf 3342667)) (node (lf 14966579351) (lf 11953940561512800755778) (lf 131407143297191) (lf 102264782405656)) (node (lf 129204227498147) (lf 129206375243971) (lf 16040911055) (lf 129204227498147))) (node (node (lf 46731190509587) (lf 846776247694688404) (lf 122060287959190) (lf 3277083)) (node (lf 120407194837147) (lf 1564735) (lf 1585318751787155488) (lf 3318163)) (node (lf 3422871587) (lf 56630687899719) (lf 1925227) (lf 1884262)) (node (lf 11611234469) (lf 15906480331) (lf 1859763) (lf 11611234469))) (node (node (lf 810733705035423890) (lf 855785096552530086) (lf 119311441764505) (lf 3473717)) (node (lf 2214830101) (lf 4228358193) (lf 15504007363) (lf 3359083)) (node (lf 1315106069726666786) (lf 1035945575462789314) (lf 1071986469458493610) (lf 125356540198966)) (node (lf 91277957943850287122169894) (lf 14027448519) (lf 1958111) (lf 91277957943850287122169894)))) (node (node (node (lf 1245321) (lf 3691405331) (lf 5839151171) (lf 3178761)) (node (lf 118209782210711) (lf 105016045559979) (lf 120960977551514) (lf 3342661)) (node (lf 6375596059) (lf 15235375299) (lf 1062977070777794724) (lf 3219847)) (node (lf 126456052433063) (lf 8560262142083443769480) (lf 130307430383788) (lf 119861129461846))) (node (node (lf 1812111379) (lf 11363464596172608782356) (lf 990910679573102740) (lf 3227925)) (node (lf 7969822190145161576596) (lf 4094124085) (lf 14967070935) (lf 3424597)) (node (lf 2214846489) (lf 117111747289283) (lf 1071984270166769830) (lf 119856968712216)) (node (lf 129205167055019) (lf 129207314800843) (lf 7449976881) (lf 129205167055019))) (node (node (lf 46732801155093) (lf 93694038668630720082395158) (lf 1777753) (lf 3162407)) (node (lf 102815008776339) (lf 4228309039) (lf 7181475939) (lf 3490145)) (node (lf 12013838499) (lf 12027736546106405347394) (lf 13355938164705535475754) (lf 109963242962996)) (node (lf 15906218149) (lf 14832738501) (lf 7986667575) (lf 15906218149))) (node (node (lf 1237015) (lf 855784546461073558) (lf 14564368585) (lf 3424567)) (node (lf 10805813403) (lf 1441185969645944864) (lf 8634112179769926238370) (lf 3285391)) (node (lf 125906229502117) (lf 44535120453701) (lf 7315742821) (lf 116560715481146)) (node (lf 12819226795) (lf 16040714443) (lf 15973728446) (lf 12819226795)))) (node (node (node (lf 1417373) (lf 12550840499) (lf 1744981) (lf 3195149)) (node (lf 963870386419859607) (lf 105015911276715) (lf 121510666338508) (lf 3408201)) (node (lf 10805829787) (lf 46734143692867) (lf 108203214782563847118798886) (lf 3441021)) (node (lf 32438747488291) (lf 58829979623499) (lf 7449960495) (lf 125358956118106))) (node (node (lf 10403094675) (lf 103915996995749) (lf 103367511432038939215151174) (lf 3211543)) (node (lf 1269787) (lf 499757) (lf 14967038111) (lf 3408215)) (node (lf 10805821596) (lf 125908377215173) (lf 57731273498697) (lf 1474612)) (node (lf 1053944579064422562) (lf 1679437) (lf 1657384043480219696) (lf 1053944579064422562))) (node (node (lf 99516071190675) (lf 93696104730988573316399126) (lf 5973401673) (lf 3195179)) (node (lf 837756402579759250) (lf 105015911309487) (lf 6913024067) (lf 3391845)) (node (lf 15235080355) (lf 127007486189767) (lf 130307900334283) (lf 125356405981236)) (node (lf 3288719403) (lf 5436465227) (lf 15638143161) (lf 3288719403))) (node (node (lf 47832447049751) (lf 3825655833) (lf 977398781112287384) (lf 3359035)) (node (lf 10805813397) (lf 4765294659) (lf 13134568226422339960868) (lf 3441009)) (node (lf 1368103) (lf 128106595147973) (lf 59930565189709) (lf 128655343566906)) (node (lf 16040583343) (lf 8781650092566125297862) (lf 3219847) (lf 16040583343))))) (node (node (node (node (lf 141841429446674) (lf 1450158) (lf 14027440332) (lf 3350935)) (node (lf 118207768879251) (lf 12416622745) (lf 122610379350219) (lf 3408193)) (node (lf 14832607389) (lf 6644359235) (lf 130307766132933) (lf 3424627)) (node (lf 1324114368627269666) (lf 128107668906181) (lf 892973) (lf 126457259802696))) (node (node (lf 148439304618014) (lf 12282388627) (lf 121510599237829) (lf 3162383)) (node (lf 84628054252200188107210760) (lf 855787295844221082) (lf 6376087639) (lf 3195211)) (node (lf 12819095707) (lf 55531042054213) (lf 128108608643239) (lf 1245208)) (node (lf 102816082665643) (lf 120410416455883) (lf 131407411994831) (lf 128658296356966))) (node (node (lf 801725406134829203) (lf 846777897163571364) (lf 122610110881991) (lf 3424537)) (node (lf 10404224882845128286226) (lf 103916332548252) (lf 193520355442768) (lf 3359067)) (node (lf 2885984291) (lf 1026937276964839618) (lf 15638257865) (lf 1753174)) (node (lf 7315267629) (lf 14027432139) (lf 811059) (lf 7315267629))) (node (node (lf 117108525703317) (lf 101717107859607) (lf 5973286937) (lf 3457327)) (node (lf 2214830107) (lf 12819292335) (lf 15369789635) (lf 3408231)) (node (lf 55528357404707) (lf 127008023109831) (lf 129207851638955) (lf 116560447045686)) (node (lf 4228243495) (lf 6375989319) (lf 25502253116) (lf 4228243495)))) (node (node (node (lf 13020446866) (lf 3557187619) (lf 5704933443) (lf 3514795)) (node (lf 100615985488019) (lf 11584834534455804051482) (lf 122060556427466) (lf 3178821)) (node (lf 2214846487) (lf 15235326147) (lf 1062977070778040484) (lf 3252619)) (node (lf 127005875364007) (lf 7969930299079227113608) (lf 130307833233612) (lf 125358553464916))) (node (node (lf 13825851550) (lf 1482805) (lf 120960776315028) (lf 3326223)) (node (lf 101715094446217) (lf 1548349) (lf 6376054815) (lf 3457357)) (node (lf 14966841503) (lf 112713432342723) (lf 1071984270166999238) (lf 109961363914776)) (node (lf 129205167038635) (lf 129207314784459) (lf 16040911023) (lf 129205167038635))) (node (node (lf 46732801122323) (lf 846777897163456660) (lf 118761685827734) (lf 3490077)) (node (lf 102814874558611) (lf 4228341815) (lf 193519952724000) (lf 3375457)) (node (lf 3422904355) (lf 56630687883331) (lf 61030076801099) (lf 1917034)) (node (lf 12684992683) (lf 14027432133) (lf 1851570) (lf 12684992683))) (node (node (lf 954848893111279762) (lf 855785096552530070) (lf 14564384969) (lf 3506485)) (node (lf 4093911069) (lf 4228259873) (lf 15504007331) (lf 3391851)) (node (lf 99517413499043) (lf 1035945575865450695) (lf 1062978719843958954) (lf 126456051843126)) (node (lf 11879702695) (lf 14966989007) (lf 1958079) (lf 11879702695)))) (node (node (node (lf 1638537) (lf 3959840803) (lf 5839151123) (lf 3211529)) (node (lf 819742003801809042) (lf 105016045559963) (lf 122060489179290) (lf 3162439)) (node (lf 4228112407) (lf 1017924579749298371) (lf 1892455) (lf 3375485)) (node (lf 1400875) (lf 8560262142083443753096) (lf 1957999) (lf 125358687682646))) (node (node (lf 1812127763) (lf 11363464594523139899412) (lf 1761367) (lf 3277077)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 14967070927) (lf 3473749)) (node (lf 270367) (lf 125908377182403) (lf 1071983720075411622) (lf 125354526933016)) (node (lf 129205167022243) (lf 129207314768067) (lf 7449747505) (lf 129205167022243))) (node (node (lf 46732801187861) (lf 93696104730989123407855654) (lf 5973401685) (lf 3211559)) (node (lf 120407194820755) (lf 4228309023) (lf 6778806339) (lf 3514795)) (node (lf 15235063971) (lf 118210990497987) (lf 131407546245347) (lf 116560312827956)) (node (lf 15906349229) (lf 15906480325) (lf 1908953) (lf 15906349229))) (node (node (lf 47830836387863) (lf 1515577) (lf 119311307448473) (lf 3473719)) (node (lf 10537361557) (lf 1441185969377509408) (lf 1876069) (lf 3342703)) (node (lf 98967590576290) (lf 99135754527527676485877828) (lf 893035) (lf 117660227125306)) (node (lf 16040452267) (lf 14966972615) (lf 3162371) (lf 16040452267)))) (node (node (node (lf 1679517) (lf 12148170915) (lf 46734814781461) (lf 3244301)) (node (lf 963870386419851410) (lf 105015911276699) (lf 121510666338460) (lf 3424585)) (node (lf 10805829783) (lf 46734412128323) (lf 108203214755541699262988326) (lf 3473789)) (node (lf 58827831894059) (lf 58829979639883) (lf 7449927759) (lf 126458467762266))) (node (node (lf 12013707411) (lf 103915996995733) (lf 103366625961301253300994070) (lf 3227927)) (node (lf 50029725442067) (lf 499741) (lf 1004422578034032798) (lf 3424599)) (node (lf 10805821592) (lf 125908377247941) (lf 7047274569) (lf 1490998)) (node (lf 1417261) (lf 5167996997) (lf 974947) (lf 1417261))) (node (node (lf 117108257235091) (lf 101717107957927) (lf 5973401625) (lf 3244331)) (node (lf 981871590655615122) (lf 105015911309471) (lf 6913024035) (lf 3424613)) (node (lf 12013887651) (lf 127008023060679) (lf 130307900137643) (lf 126455917625396)) (node (lf 3288719399) (lf 5436465223) (lf 15571026104) (lf 3288719399))) (node (node (lf 10256632915856673923090) (lf 3825639449) (lf 1794139) (lf 3391803)) (node (lf 12684894365) (lf 5033730115) (lf 130307766132963) (lf 3457393)) (node (lf 56628003266595) (lf 110514274869385) (lf 893029) (lf 116561655005256)) (node (lf 1450033) (lf 1712209) (lf 3227907) (lf 1450033))))) (node (node (node (node (lf 1335443) (lf 1466419) (lf 14027423944) (lf 3416479)) (node (lf 100615985504407) (lf 101717040857240) (lf 122610379350171) (lf 3440961)) (node (lf 8117414157133615939732) (lf 6644392003) (lf 130307766132901) (lf 3473779)) (node (lf 100617059360931) (lf 128106595131529) (lf 7315693645) (lf 128656283091016))) (node (node (lf 1433759) (lf 12550824099) (lf 121510599237781) (lf 3211535)) (node (lf 101715094462613) (lf 855787295844155546) (lf 6376087631) (lf 3244363)) (node (lf 14966579355) (lf 55531042086981) (lf 131407277777063) (lf 98966247473176)) (node (lf 129204361732267) (lf 129206509478091) (lf 16040943823) (lf 129204361732267))) (node (node (lf 1220629) (lf 846777897163571348) (lf 122609976533143) (lf 3162395)) (node (lf 10404368998033204142098) (lf 103916332482716) (lf 193520355442720) (lf 3391835)) (node (lf 3422855203) (lf 1026937276964864197) (lf 15638241481) (lf 1785946)) (node (lf 4094009381) (lf 13758980293) (lf 679987) (lf 4094009381))) (node (node (lf 117110136316053) (lf 105015642841239) (lf 119311441764553) (lf 3391797)) (node (lf 1946378261) (lf 12819292319) (lf 15369789603) (lf 3424615)) (node (lf 55528894275619) (lf 963883583378350274) (lf 1071986469458690250) (lf 117659958689846)) (node (lf 7449468967) (lf 7449862223) (lf 25502253116) (lf 7449468967)))) (node (node (node (lf 17716936713) (lf 3959873587) (lf 5704933395) (lf 3547567)) (node (lf 118208171532435) (lf 11584825526706189451290) (lf 122060556427418) (lf 3195205)) (node (lf 2080595991) (lf 13624729795) (lf 1044961022799544484) (lf 3449251)) (node (lf 100067236438178) (lf 8560226109437932765320) (lf 130307833233580) (lf 126458065109076))) (node (node (lf 1204243) (lf 29140480991253) (lf 118761551593620) (lf 3178773)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 52232909938719) (lf 3375445)) (node (lf 8191210140627843104918) (lf 117111478853827) (lf 1071984270166999206) (lf 116558433779736)) (node (lf 102816082649251) (lf 120410416439491) (lf 1076488969238724782) (lf 102816082649251))) (node (node (lf 29139004497941) (lf 1499191) (lf 999917878962077846) (lf 3178789)) (node (lf 120407060603027) (lf 4228341807) (lf 1859683) (lf 3408225)) (node (lf 11208532131) (lf 56630687948871) (lf 61030076604459) (lf 100067638165556)) (node (lf 15906218155) (lf 14832771277) (lf 7986798679) (lf 15906218155))) (node (node (lf 954862087250813074) (lf 828762948696850582) (lf 119311441666201) (lf 3359031)) (node (lf 4093878293) (lf 1441185969646010416) (lf 15772442819) (lf 3441003)) (node (lf 125905692565667) (lf 1035945575865442498) (lf 1071985919098699946) (lf 128655075131446)) (node (lf 16040468655) (lf 13893198023) (lf 1827007) (lf 16040468655)))) (node (node (node (lf 630829) (lf 3959840787) (lf 6107586627) (lf 3227913)) (node (lf 963857191877664914) (lf 103916399648923) (lf 121510733455565) (lf 3211591)) (node (lf 6375596055) (lf 1613893) (lf 57731273482279) (lf 3391869)) (node (lf 58827026571307) (lf 1663051) (lf 7449960551) (lf 126458199326806))) (node (node (lf 3422773267) (lf 101716973740197) (lf 48934106587207) (lf 3326229)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 14967070879) (lf 3490133)) (node (lf 270365) (lf 117111747322053) (lf 1908841) (lf 126454038577176)) (node (lf 837765199746654370) (lf 981897982156300482) (lf 1657385143260479568) (lf 837765199746654370))) (node (node (lf 10182836931263069331474) (lf 93696104730989123407855638) (lf 48934106603593) (lf 3309863)) (node (lf 120409073901723) (lf 34638576148527) (lf 6778806307) (lf 3539297)) (node (lf 11476983971) (lf 127007083520195) (lf 131407546245323) (lf 117659824472116)) (node (lf 8707709976289488486564) (lf 15906611405) (lf 1908921) (lf 8707709976289488486564))) (node (node (lf 47832447000599) (lf 3825655861) (lf 14564368537) (lf 3506487)) (node (lf 12684861595) (lf 1441184869865881632) (lf 13134568226422340206660) (lf 3375473)) (node (lf 125355869642914) (lf 99135754527527676485877768) (lf 7315742765) (lf 125356808634426)) (node (lf 12819226791) (lf 16040714439) (lf 3187075) (lf 12819226791)))) (node (node (node (lf 1679533) (lf 12148170899) (lf 1531272257522516036) (lf 3260685)) (node (lf 1253401) (lf 105015911211163) (lf 121510666272924) (lf 3457353)) (node (lf 12819112095) (lf 55531042021443) (lf 108203214782563847118569510) (lf 3506557)) (node (lf 58827831861283) (lf 58829979607107) (lf 7449927727) (lf 128657491050586))) (node (node (lf 10403111059) (lf 99517816152213) (lf 103367511432038939215151126) (lf 3277079)) (node (lf 50031738724379) (lf 103916399665325) (lf 6376071249) (lf 3473751)) (node (lf 10805805208) (lf 954875284611965122) (lf 7047258185) (lf 1523770)) (node (lf 3288703019) (lf 5436448837) (lf 974931) (lf 3288703019))) (node (node (lf 117108525670547) (lf 101717107957911) (lf 48934106505241) (lf 3260715)) (node (lf 981886983818403986) (lf 12819325111) (lf 7181459491) (lf 3457381)) (node (lf 15235113123) (lf 118211393151171) (lf 131407411962059) (lf 128654940913716)) (node (lf 7449485359) (lf 5302214727) (lf 3113068) (lf 7449485359))) (node (node (lf 10256777031044749778962) (lf 101717107974297) (lf 1558297154224275530) (lf 3522875)) (node (lf 14832378013) (lf 5570601027) (lf 128108474425541) (lf 3482023)) (node (lf 56628540137507) (lf 128107668906183) (lf 7315693645) (lf 117661166649416)) (node (lf 3288719405) (lf 663631) (lf 3260675) (lf 3288719405))))) (node (node (node (node (lf 1597587) (lf 3691421747) (lf 5839167571) (lf 3449251)) (node (lf 118208171548823) (lf 1531963) (lf 121510733373595) (lf 3522881)) (node (lf 1302559) (lf 13356277955) (lf 128108474179749) (lf 3506547)) (node (lf 127005338427555) (lf 128107132035209) (lf 130307900350669) (lf 117661971955796))) (node (node (lf 1695903) (lf 12550824083) (lf 121510330671253) (lf 3244303)) (node (lf 119307280507029) (lf 846779546229620890) (lf 6376087583) (lf 3260747)) (node (lf 12819095703) (lf 11953868503918762827842) (lf 127008828350631) (lf 100065759117336)) (node (lf 102815948431523) (lf 120410282221763) (lf 16040943791) (lf 102815948431523))) (node (node (lf 46730922074131) (lf 828761849185206420) (lf 122060287959238) (lf 3244315)) (node (lf 102815008792731) (lf 103915929829532) (lf 193520355377184) (lf 3490139)) (node (lf 2886000675) (lf 1630279) (lf 128108541542600) (lf 1867876)) (node (lf 7315365933) (lf 14832738507) (lf 1666396739890462770) (lf 7315365933))) (node (node (lf 117110136348821) (lf 105015642742935) (lf 14564384981) (lf 3424565)) (node (lf 4093878299) (lf 860289795624386718) (lf 15772475619) (lf 3457383)) (node (lf 55528894341157) (lf 1035941177416278210) (lf 1071986469458690218) (lf 119858981978166)) (node (lf 7449600047) (lf 14027448523) (lf 25502253116) (lf 7449600047)))) (node (node (node (lf 17717329929) (lf 3691405347) (lf 6107619411) (lf 3383707)) (node (lf 118209782145171) (lf 105016045559987) (lf 999920078253801626) (lf 3227973)) (node (lf 4228112411) (lf 15235342531) (lf 1062975421309026468) (lf 3187075)) (node (lf 126455515504802) (lf 8560262138234951729288) (lf 130307833036972) (lf 128657088397396))) (node (node (lf 1543675923) (lf 11363464596172608782372) (lf 120960574849172) (lf 3195157)) (node (lf 7969714099905612644488) (lf 499771) (lf 122610245099727) (lf 3391829)) (node (lf 1318945) (lf 125907571876035) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 129204361715875) (lf 129206509461699) (lf 7449976913) (lf 129204361715875))) (node (node (lf 46731190542357) (lf 30239992635415) (lf 122060220711062) (lf 3227941)) (node (lf 120409073885339) (lf 4228341791) (lf 6913040483) (lf 3440993)) (node (lf 11476967587) (lf 12027664488512367419458) (lf 13355938164705535475786) (lf 102266661453876)) (node (lf 12684992677) (lf 15906513101) (lf 7986798647) (lf 12684992677))) (node (node (lf 954862087519248530) (lf 855785096552431766) (lf 14564384921) (lf 3408183)) (node (lf 10478020867438799962132) (lf 1441185969646010400) (lf 15772442787) (lf 3457387)) (node (lf 125906229436579) (lf 1646665) (lf 1941613) (lf 109963645616186)) (node (lf 11745452199) (lf 14966972619) (lf 16040845503) (lf 11745452199)))) (node (node (node (lf 147339658756124) (lf 12282405043) (lf 6107586579) (lf 3178765)) (node (lf 963870386017198226) (lf 103916399583387) (lf 121510733455517) (lf 3342663)) (node (lf 6375858207) (lf 42336097181763) (lf 108203214782563847118798918) (lf 3416479)) (node (lf 58827831877675) (lf 50033081294923) (lf 7449960527) (lf 128657222615126))) (node (node (lf 10134659219) (lf 101716973740181) (lf 52232641470535) (lf 3162391)) (node (lf 7969822190145161560200) (lf 499765) (lf 14967038159) (lf 3359063)) (node (lf 270361) (lf 125907840344261) (lf 7047274597) (lf 128653061865496)) (node (lf 1053937981860438178) (lf 1053955576194228418) (lf 1657385143260479536) (lf 1053937981860438178))) (node (node (lf 10182981046451145187346) (lf 93696104703966975552176150) (lf 48934106603545) (lf 3162411)) (node (lf 120409073868947) (lf 34638576148511) (lf 7181492323) (lf 3375461)) (node (lf 12013854883) (lf 118211393167559) (lf 131407546245291) (lf 119858847760436)) (node (lf 1433647) (lf 8707854109071898132676) (lf 1777849) (lf 1433647))) (node (node (lf 47832446984211) (lf 31339772813337) (lf 14564270233) (lf 3522871)) (node (lf 14832345243) (lf 1597507) (lf 13134568226422340206628) (lf 3408241)) (node (lf 125356406513826) (lf 119310502125765) (lf 7315742821) (lf 126456320278586)) (node (lf 16040452263) (lf 16040845519) (lf 3195139) (lf 16040452263)))) (node (node (node (lf 13691617436) (lf 12550856883) (lf 1531272257522515988) (lf 3293453)) (node (lf 18143619768341) (lf 102816351084699) (lf 121510263619740) (lf 3539273)) (node (lf 14966595743) (lf 46734412161093) (lf 108203214782563297027211302) (lf 3539325)) (node (lf 10994520702001000833058) (lf 12175256455500821782594) (lf 13503516619794991923246) (lf 126459138850916))) (node (node (lf 12013723795) (lf 103916265447573) (lf 103367511405016791359471638) (lf 3375385)) (node (lf 50031738740763) (lf 103916399665309) (lf 6376005665) (lf 3490135)) (node (lf 1335331) (lf 1026932878649893058) (lf 15638257893) (lf 1638472)) (node (lf 3020251173) (lf 7315497029) (lf 974899) (lf 3020251173))) (node (node (lf 117110136283283) (lf 105015777091751) (lf 5973385289) (lf 3309867)) (node (lf 981886983952621714) (lf 12819325103) (lf 15504023779) (lf 3506533)) (node (lf 8338730055520019054755) (lf 127007486173379) (lf 131407411962027) (lf 102266795671606)) (node (lf 3154468903) (lf 6375989323) (lf 25502253116) (lf 3154468903))) (node (node (lf 87421443301523) (lf 12416639157) (lf 1558297154224275482) (lf 3350935)) (node (lf 12684861589) (lf 6644342851) (lf 128108474425509) (lf 3359091)) (node (lf 56628540203047) (lf 128106595147913) (lf 7315693613) (lf 119860189937736)) (node (lf 401455) (lf 663629) (lf 3293443) (lf 401455))))))
set_option maxRecDepth 524288 in
private def p1820341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x225a0dec1bd101923be1e288ee927f04dc13d82ee927b040c24f893b803a0b1a49cc3b1091524de1d884e70b46159249ac3b107f11bbe37e86ee8ccf1c3433346eb8e2e1baa499c5870aca0f142844623824a0a8a011c623004507960f381e504a5187e00b86c90c3d24c62e084f4925f15cc2ef492d904a1ae248ac9150b6917de2fb80028d1f1c2c347468d8e221a32495c03901e601ba494c15702aa0a82493c5930be124962e7817d09b61462491c1b3054124861a98446923f12c42f849199232145a37ac5b50dc31bd4370491d875e0c4a48dc40f0f1124662e0843e922f16dc48ac5df0fa7209437b461185520a8407a87d28b1b008c31186108b17162c00e858c8d271c3c34949138ebe17443b94911831209c2487c1270256203a075c7190d9e178407584c4921b07cc0db490b8502022448580b506fe112a485c0f90272047c22449098802165429d85730b69241e2298882920b091c12180ff00d5240e157877892030b2c12947018e02171a3f7c4d70fdd23fe25c88fd896e00aa47dc45f0812221247cc0f5003d23de10482070ebd23d6093844e91e7001c00488c691e3133c26887a28c471c3c31148ef86120eda444c5c7111210e2476c467085518a6011807b0c521bc431e481f8a6e0c8c1b9881f083923ae10387e291d315dc2ee48e78a6e13d2472c57b0646238e2ee883d08391ac638686b091c3087c2e548df8c0e13da36dc70d0db5190e386864291bb0a142ed48db8ac6124a46ac207118209d446a48d982a613c234dc70d0d35235e23287b691ab1c6433882548cef1a2433b48d3800e00f434348d18ac60aa2467c04101b1233626f88cb842e172a464c4cf0af617d238ac7170e291af637386bc918f08a42e5488f88b2223a462c2190c55230e29f852c8e2b1c542ee48c1856e178237dc6fd0df522fe20083728d6b08742e5466b8d6a19ac11848bd84aa01dc12946278c4e008a368c6d30da122ee2b985dc9173001c06b86868ff71fec2a848b7826e221c36584c4916b0aac2f048b385621782365c6b70d9522c640a87128deb1c8437a48af84320a8a456c065016d22ae26288a98bc2229e41286cc914b0a0405a48a38b2a135c28b48a1840e08ba44ec0451139227e02f824890ab022442a489d862a10b244dc88b0b95157e2af82a8913315bc27a489788d6176a44ac461112704dc262489188be223e20084c28ce31c3433846e58e1a1b92446c4e70ac919d635f86d30ce9222e002800709e1222635c87170e011f6e3ed887e910f174403a843c910b0c8c20e4883880e1072440c347071921fe203841e90fb06242994687876e124a306c60d0d0d1796203841f107a179243dc20d04a9181e30386da90f309fc10b824290ef10042da4875880216e2439c2cb04a919b62bb85de8af313442bc832509e918fe33687210c7d194e00186530bef1c442fb46198c32008a438c075087d1f061a484010b6a1bd439085cd0f8121be15682ee8c2f185c00b486d880e21ae028841e8beb0c8c27a45f38bea17ca434c3490871219e02882308733065c0ce847f08fa02f4060839d07321f1a350c70f0d410b0e18483c506850b0616180190581219601f809290c7061c296486187a20cf242fc3d10685217639f853d0e8d216e3c985370f2921663a485390e7d215e1ac852a90ab11a4225469d8dfa1a72429c56f0a1121460bc8252909f073c00f46bb8e1a1aea3edc7db08711ade39086b6909b0d2428b462b89c2172a301c0230c0618aa425c2b105151abe35787170d9921261838366908f09fc2ed484581ae0aa2421c83f0bc1210619c8508907f181c333483d8c0e1ac241dc4cf0a2d20e6267851a906f087c16e82a2906b0d6c295483383ea00aa418c6830ccb1c5c33246d98e2e1b62340c66d0e421a02322c70f0c8920be19d801e905b085c13f826a90570abc2f04829895e209e1d88492904b1c5c38a46058c0a1c542f0482388ce176a305c60b0d69208635a866b8da619aa40fc699103b1c5c35746798962113a307c60f0cf10f961a6843907ca145a40dc2e505c600aa40cc4650895205e10b827f04d9197632486f10cb9205639086e09027133c27b4811820612741e383d50ad5203e2338448901b07640cf480b85f60eec1cf832910131a84387868a900f143428583d3067920161fa87f8900716ac1fa802a900306cc2b647ff89a215c42a847fd89a215dc2a747fb8e261ba639086e88ff307e401547f7852a12323fac2e10fe70b7c01547f189ca172a03bc07900ee05fa3f7c2530a3219ce33986e78dfa1b9a0bfc17d02fe1ec63d880028fdb011420f47eb820a007a3f4c2e1097217c23f3c13d02591f9608182a28dbb035c24646098c121b723f1c07504a91f6e3ed86b68fc312d43efc4b300551f7627385ca8fb7183c35647d982e6143a3e2c00302ce1f123ebc2250fab089c00547d38ace15b40e987d18792007a3e7c3ab003d1f362d386258b4a00aa30cc6250bf3005c2fc86188f97165428c45f38be6000a3e4c4ed076615aa3e3c0030f8b005c2f9870f0c2d1f0e390866c8f831b8428b47bf87621ef6259848a8f7715ec3dcc2b70bbd1ede1ad84468f6b173428b47b3875a0c4a3d8c0230bee1c4431247af8c4a008a303c6070e311eb618583090ac91eae044844a8f530ccc21647a780ca10b23d2c0f3003d) (q (ReplayFast.packedGroup 6 0x20860288820859f0b3c4e24a7f877a220a236c46d089129f6251888e94f7134c26a85f28f6b0d2426b87b494f317443f14a77816e02cc08d813894eb101c43486cb112129ce35784c494e3150c1b24a6f911e1c5436647c7864a0c743e34a6d8c421c4a535c3ef092129a609182e6944b28941774a67823e04e24a0c1d1128121a62e688688f6b16543da4a658b12161c00f4a6380ca09123d8c34b069a1ec2530c3d3003d297e183836c833f0a8c0e582a8828f077c0a3819e94bb1b6437b4a5b85ba0a8252cc3bb064d28de51b84f494af0f1c00f47c582ca1f1252ac2e50129294e13f826894a313d4527c6090e361772410c2b10462208420f4a4d8242024a525c4e904af13ac00541e384aa078c12b482f885610b4081882e8f97135c3e54a4988960fcc4244a47881211fa522c03700d1290e0a181bf034129062bd85b4947f1c4c344847c947b19f438f486784f6219a51dc4070e8128e61bc8307067d28de304861c93e7137c4f94a358b0217724fcc22113f128ce1598a318b06177a04fc6bb0d62271c04f887e93df1ac435d86d110fe27bc4e34a2f861228b61e2833e945727dc2174a29914e132a513c9eb1165185630a861a944b183436a4a23826a1312510c4650851287e017807c943b11dc363423382d208ca50dc4010e7d2866285850f0a8a0cf241fc83f0461285e19c842c942b104421c4a139166229c2614a118a7e176a418c27b1061283e2038438941b150c41a46ff88ee1bfa452c08908de22923dbc46b0f6d282e23889de93fb27f42454a098446172a503c2ad127d28161108a0389de172a500c0bd08fd27fe4fb849093fb049424849fb831614ca4fcc18504d127de079803900d127d6079842e93e7150441a4831841220c24f8c2af026e0bba385c70b0b9527be04f84c493db2094459410d821a00cc0624117822e12a43d746698cd21a741b949eb8e3a27a636884c493cf00bc209843c93cb119c23a872e93c7172429649e1867214424efc3390851277620980330879276e199842893b311bc4da440d881a012c20f49d78dce187218dc0230f5e185c18d85f693ab1a8c3d749d389aa134c2fb440b881610342fb49d189be268c1b08806939f05540da4831855a20c2335c66b10fd2736236835b089518ee1b1802a8637102c18d841c83cb09540f2863b00f91976062865d0341272e23583929063014449f88310461272627781a90acd271e203843c938b0ab409982ee938701d439149c18e86101c32549bf90fe1d0a4dec4e10b12143a2bec57d07fe16d24ddc3ef11dd21ae230886a9373224439f49b788d226d604484489367143428481d102e526c6044826a8d271a4c34549af88021e1231ec3a10d42185a2fec5fd0c7926b60c68009029a201a4d5c6cb111d26a622984590ef5269e29f85450f0526961fa83649347137c29f852a93430ccc189499f89be14224cec5c904d5015e02b85fd0c65266e06087c69333133c26887770b421de24cbc4a30e89263e229874286e30ca4001869086070c0c1ed841f083a012c1b883bd131d265634486e9073215424c9c20b0bf6191a4c8c4cf09aa262a4c7c3290d161a4c2f984db06a118ee31d8626931b08840c7498b87ba0d444c4c0030d2d261e192841c930b1d5c251875493071e24251878693031e5c2d0879492ff06942b443eb87d60fcc1c8497d85960abc1764611836618424bdc3ff07fa18624bcc77905960a2a4bbc075088125d63b685770ed125ce0f981f702bd25c60c3853292df00a41f7856d039a06d24b6c73512121caa4b5c129013125a61f9836c8a9f16542a74967824a03624b2c8f10aee13d24b1c4d109e92526270870912912586277895f8436172a4aec4ed0b95256e094809492b30cd41c54957865a0e2a4aac1290135254e274852a92a3086c2e581530485253e39d82790e4525362b9857b0f41252e06c84909293138419983b3085e15940e684910b0e1e923b3c73100ea1d9a4a3c00902b60ed42b649458e42127421449438666002a390c42d020210a2384c4950e111c5e047826a8e230c24198870c8e0f001410e87068e1f22cc2ee857b0eb11c362b281cd0b2119fe0a7867e8e1713842b3850b02b619fa384c483092e073400f470780be1c161238245039e05d2381c3b30756120c19f84288e0311c437fc5430bb51bf6110822300151bc627083330da70ecc18946c988e21b1e2a285da839b15940e6856c8cff07240b945e588a6179200bc67f002d000e33f80028cc319fc33046358cfe18d22ffc6c90bfd180637886008bfb1bc42fe46a78de21a9a2fdc70b0bf5193e385864e8c771c2c31d46318e1618c230ac70b0c291a8e38886a28cb31c4432c462f8e2218ba32bc70f0cad194638786508c6f1c3c31b464b8e1a192a362c7170e011b0e38b86c48cf71c5c33d46218e421882344c7210d8519f6344867c81df1b4c07746bf8da61b1a355c6d30d7d0f0637e83c083d31bf40f445c78e12171a331c7070b8d192e38185c68c431bfc2e3461d8e0a171a1e0c6ab078107a633181e881df192c07740178c42005a30dc61b002d180630e80168007180400145ff8bfe000a2fec5fd000517ee2fd800292830f5400f480189de200245ec5cf117924662e6891887cb17341f2489b8082226a464c53b119124ce270893292230884488480d8a8a) (ReplayFast.packedGroup 6 0x60e0c1865102d12f3614080109797119c2234bc985c62df25e3c5870a7e268c2968b8502aa15b24d2c52d134a14ba5e2c1af00552f0e299852d0a820d9254bc4d10cda15dc3fd41c5838a2a5a5e0c1a705412efe1fb802a977b0a745c64bbb819e007a5dcc3590a612ede24b8495003d2ed620784a310d111a6234842c976701945d8c0fd08552ebe2bb89d0975b0f4c1ea842e8ce7173c451867304a92eae0e78ba982060b125d3c1d303a2092a5d2ca9d16192e8e09984ab13d50ad62a182b497431f4c2da4b9f81ee2d725cec03701252e6e16f82a103e617c2311c12b0c452e662e4852f12a62e5e0fb818c972b11644344b93892a12425c8c56b0aca07cc0da4b8f8aca15a42778b8d83e206d25c5c21704fe09125c4c1010489250619c89df0a12143439089408d7b0d2422e85cd0f6a1af42204b8789ca05ca5c2c3ed061a0ed25c1c08f04e12e06112800a96ff001c04a4b7d8b5617c25aec12116b92dde0958b7696f715042964b7986ae111a5bbc12309191946328864c95070ae410082ec8223120423e811115050236046800a96eb049c0214931880e1154472407f80fe002a32cc0d31222002a205c9310d990ad61c4838d08ee0042077c46b156d0126474871b0dde1ffc3fe87130d121bec38c86db0e3a15dc2688a510af213dc2da85b7063a050c0df83fd03b225ec3d786590d46102c2fb81bd073e03040248a01056a12fc0774b738b5600aa5b8c74f041a1d325b7c3c7076d2db622984a3098521ce13a887296d7101c5b4ca6d0bb92d9e13a873a96cb049c1734b638926122c07b80d896c3006424f4b5f8af61dd25aec03d01b12d6e3a687250e9e2d6613c82cb13e122fe29e832308be22fa5abc7530eb623243a84b558b4e00aa5a8cb510f192d3e2678b4e96a7133c4734b518eb62aa439a4ac7958e1d6a5a7c5370a2d2d360d682a087cf0f0c249848b01ee0f3424f43c387ce0f0c2014b4b8586124c24580f707a2127a4ebc9d7114529ce230813714e621aa555c05104f62aaa5a4c0ff058d2d1e1548155031d2d161c7839107960d0a5a1c56f0aca25325a0c1610e2d2cfe5468722967b173c39d4b3b83ee00aa590ca8d0e5d2c5e546873495e717343a44ab9810a00aa181c5c10605274629c8af292cb14fc4e848eb8a92259213bc27711d51c5e29b8ab88937088c38b44998932006c24d4a5d8a7a297258ac57b122d115e29e8b20813f115c04f4821841220824e8c9f313a12bbe1858b14928f17244a348eb8ba223aa546c27b151901ce22b807293170c044c54991860a26424b7c3f712dd25de2e889768f6b14ec3da45f589a217d24b8c4eb12e12b862778ae0956b168455a4a5985f6296252dc21f14b5268627189a0939f07bc4e74ab787da2c5a280c50115dd053e0a78ab6949b00f45264b39871e0fa41c94b3791ca1d8259ac5a90055215e42b802a955f00f45574b3385022872598c00502de2412597c2b7114309d44504b2d844a172a595c21f05ba09a2594c00500d12c2610b89051612001457149ef8e3227bc38e4b2785622a1a592c2b10bbd2c8e0ab818c95e7133c579458d829e05d2006c58d001924c640e86d9126121ee165887a926324c420e4b2186462942301c4d5028213da2cfc6030b3d2c7e00483648ca7194c0c041c7800e01a20e1c1c3038e0bd258ec4cf0a312aa613d8aa89637085c5294b198aee134433684f7055605841214b17861a0d9a58ac3330e2124661a48918863f0c7c20e4a1583fe2852589c583040216da4c6c26b131a09ba588c3150a112c3e2ee8853862a214a586c2af0bbd2c2e1d9848a9613091c01b8904960f0c3c1b34b058b620bc2581c30f06d92c0606b82a695ff0adc1184a518af62942471c57311c52bf654e82ee95f70c2c1a145f58a7a17d257cc0d709212bde48486f715eb209445d4a5d88020c8c2da8a5d09e92bce1918a5095e30c2c19f4aef86162b023f1c6c50cde1f8a576c03f0b952bae15b8a8695d302dc05a803701352b9e032842a95cb0e4452f8392945b1eb45164ae384da2a841354ae1836615aa379c247048603fc3794adf8432090c15fc2bd057e007a56ec21b09ca091c121850b0a1a03fc1e986f383a6007a301c6030de52b6e16f85a70be12b66141801095af11e4008838c90db115c43645f58ae217d256ac46708512b4e1ea8103003d2b4627184e500152b3e10d8acd843a002a565c52d0a560d540c4800a9593017c03380da94d729ac24646a787421a9c3244253840e09d41294ac78b2a1d72562c38310c1285610086188c270be450a400f8c26003a561c10301ee0a92560c3d3067d2afe23980ae957b0f141da4abb81ea036255cc57b10252ade0e481b4956b139c2994ab382ea09223e2c325063a1f12558c07501412abe0908094895b103c251843880e701cc25689c6955b02441384aab826e0282554ca8d0b8a21aa553c40f094610f2552c48b07ee1592551c5a5096617c2550c1f5031d2a7e0fb818e953b20943414a9b88ae221a54cc409083d2a5e0e082ec8c2b18540064a95836215b2549c1b105be0aa2169c2b705d901e62e8820704ea0b4c03c825490df09d4165886e9523046c04d4a8f863a17ea546c2b700a22a2e118866715131c644604a87907e177a542c18d0a652a0e01880c2950307bc0db4821881220824e2c0790879))) (q (ReplayFast.packedGroup 6 0x323c09587de8c4b07e41308c3d18860cb42138381070a0e0c62d83d1147218942f589c8993b1ad400549c9976e125c16489c90baa327409381230016010c38385c9040a159c64fc1930e721cf451ec2b1116628f41444c9d82720b9c05b8c47191e002c04c85c9090e010a64dc0430015189617282e30c4a24d40154c99899e294264bc82b0ee9316e13081f918b604ac24184af191e00aa62dc1f907a228e462d8383088d316e1e883450846111a61ec3d1145e30f419f42618bda098260ec94d0bba24e660e871884c307e41308379800e0c245bb4261927232240fc8bb70846109c24b83d1067e0e141bc844718b6150c17381390406098437e85cb09e2222c0ac815d02a602540ea8817058132564a687149913009c09188ef0925316e0fc8939092e00a401288ef092603642a1889a927307e442f82c31271310e161885f187b001c5bbc48f092524e6003848f0bda124a3fcc6b10fe3220c3a1448f81ee048c06c41f98fe2310c0fc87f909fa311c247833316ee316c516448f8ff2151449c81f9188631fc2474b8f857e09223fcc7f916ee07e449c8b8f1912310c3f88c931879316e644800a987b28bc2474b8f85be07e2535c57b0e8d28b636e800a92731fc462181f90dba2c2c00547f998b607e2247c7f90ad20a7424841f996ee310c0fc84fd188e1fc449c8c47091d24e64b7802a891f24e401541f983f21fc4621848f16ee32445c78007005629ac1fb8c3f187a28b25c7c7f11886123c5bb8b8f19270cb40054b8f945e124406c801b00322bc45c84a2d945a2e3c19f4c91891612345178c3f187907e63f88c43091e2ddc0fc8c8f145a0e0c2158c3f0bda1232247c2c3091e323c015848b12de0fdc57d8b8f803a2e3a647c1f912fe2e3a646c29b0b95322e36e8c730915322601583ef15f1321e02d842a913f087444f4c8584122fe2641c44f088e11bc5264c81849630fc2484c7f878a0c2419e4c7d9412002a63dc05f00ba0b040ea801e98f315cc3bc4c438bda310a63bc78f0f0e1d8c3bd878d0d7a1cb2130c0af04c202da63ac75b0ea22bdc3ae4c5980520b9a621cc4309fa1fc42e5848d091601046394c4398861fc462c8c0c98e70c240054c7197da112a637c217048d31b6005803715c531ae158873c98d300dc0054c6780be002a632c37918ad318e047800a98af0c1c1b24c438bda315c6068123187e122c1e28309188531860bb81d498bf124462ec0d70015316e16187f10922316606b829b00160c2c2e54c57858617b42454c3f807230fa62ac4f5146e18246188c538e362c32628c94d0bbd252e00d801d05891fce1bc830706811fc64a587f116ee1fca627c6db09e9313615b8758989717544a8494b8fe22ddc01581f103f220cc164894b09ca141c2b3815f040a086c60680b90e721d2c2b98bf90e791af603a86bc9893110c1b2494b929613bc623494b804a252c0048005181a036461f801b188730f419f494b8fe21fd462185451295311e0fc81f10acd252e00483430586006c4a54c45841a1cea621c009067a006c1e2894b9296123e0958123091d252e002894a988305ac00f4c3f81e60362615c4e50442172a3f8cc2b0fe2009c0028a6b01b203cc61d4c3d870610aa425c209109530ee2e9842a98731ed43708908986f1d6c3aa875d0f6a1d42616c53302ae172a615c009185a13942838c2b0746286261ac0b3016a03e40374c338f1e135c3c64c318ee6101c3b84c2f87060de42234c2b985a141c27287f1004e00240028c2b01b2006c50c4c2d8fe2009c004800506860b0c00d80d9185712cc2474c2991d61d2a613c20303a9309627585ca984725b439b4c2186921cfa60fc8f10f42135c3cf44f989f21d1a60ec6db09ea1d1a60dc4e5165930660c8815e94c32a3439947f1844a1fc42598225000a29ac14e8293019e122c2e583a302a6298260bcc1708a6116c3964c178f0e11843974c15982a17442e78794982b1d942e6876a98271d843b689090ed5304609381210551303e090803d01350b5e00980b685ab0b5416b87ae93af135c4eb4c0d94d623bc2484c0b910610742048790981316842f84c07959e172a429c5c9048d1a7637d869d0b6a214c1b94c05888e11241b180870055185609a81370c29300e03284689803020c2274bff89ce159a4cdc0bd13352ff60fa818c871b0b0c1c648858b7a22125fdc08300852fa626f854112812f9e25c84b717f6062c5f485c904422f9a5f4c18b04e22fa4222897097f7088c015818b17052fe61588b2517ef28f41454b7988ca2de25fac2e500552fce216872100d1029e21780a7085123f65f284b911f9077e015835d03bd2fc6172808b04e12ee62d48bb897df0b94042826e97db0d840054beb81222dca47ec8fd17c92fa65568b8316e6292c5f3cbe700152ab61728aac85b70adc17742d985b20b6c0154be786c214ca3fcc3f702561fe25f2c08f089d2f8e25c80910a52113a5f0c3b317212f7e0c5863b089d2f7615789f10c0a1a0a5edc02b05c62cec2f84bd98b4a17c25ebc4e900152416482806b003205d25eac18b05c609a25b9c5a916e52f4e18a8a5097a305c4379850e83bf23fc22741bf815a03c409c418385ba17c20a0c14103be06fc0c14bcf8436002a530c029004e007c06d83b10406162c0ea47cf91da2b5407f8a608ca3123424580cf0f9d) (q (ReplayFast.packedGroup 6 0x307c4a68747181e3054057896d0492081462a496d929a1ce447b8a6091b330344b3801b068a174c46c41a3896a3034003896701e22aec1848cb106160024283832f06660de410281a30657232c29f832b0502174c16b432b98ea1d2c669871b0df61d04546896c834708a42ea8c8080df0a341848491019e27f4250830b0fee07e453384b3096200ac5528bc1129a0c2c1838007062a14d460c8383070a0cac2a1801f183e1d1c47581a309ea0aac15086df0db2296c10c8c9f0c161bdc607806f03aa02bc5a881fb182e16dc2ca8cd09833253429a8547002616ac29985d30baa172c0c58ae9040a086439c8a618bba1c6436d896314c21e2a5e0c30b062a0cbc29f837911c226a460a8013040a174c2ea8ae918ee1d2c63c8573080e17745ddcce514d92d36196854695c315cc3a54aa586160c1c199832d0662007c0d185470b960a5464f81d503da07ac2994a2d880e1d0a4ddc1eb03a924e615f82a091a3101c43447f793fa2a94665428d84ee0c5429a828d145a0aac468848b091a322c5dd87f7072a23bc14b8c25039e00a449c894d195a314249cc4fd15c1234613b8a2d051a26ec248829511a230941bc8c1f129a0aac18a853512723142570c8e1183128b6146827703f228b46458bbb044a2f02516c9bb15f227f4259800b044a2d3401548d19376317a146c277145a234436e848b091a19443fb80d5039e0ec400584ef051923460fc827715c2317c0fc827715c22344677c7d50b9528b613b81f9124633bc5164cf3853e15aa677c1f904ee248c6778c5e99e315ac14f85ca99df12243ea82a295c32b842448ce091a3172424488d0924708944914ce1844a33825ddc48b091a0f145dd4ced81aa0aa2675c3f307ee14ca674c2070e75339e26b87488ff715cc3fd892e99cb238c619497392e616b2671c2b7125d33860d982a899bb309400548eb983e25343a384f50c121c6c2f3460791d6181c3364c998432172a61dc8b1125d258e4b1874a984f32c421546bd8db61af25e7c18b04d1217e4128cd28fe732c460688ef004e30fa1bcc4fd0b950d062038c7884ef09dc29f8543145e0cfc1a083d1196230ea13bc27706f11af6614874686f30c5429a874919321d1a1a1c21704fe31bc2e581530e090b0e4b08c6684ef0b0c27e85cb0a8a141c0fc83150a6a0d0c16087f306f2125c2138bb719ae217c13b876f0eee1d3c3b983490802116415b83730c0a1a6213bccd705821bf439c88b30e321c7433886d100261af41148041007e124c25084b50966299c01580af034a09dc39d46bd802600140ad81a903aa1cec101802503da026c09c85f1015e128413bc6bd0e86223c13b872a90bf120c2f88cbd0b4e158461347f3858613f42e581f90686151418a85350ba61fca35ec85f0ede1ddc3b987290ebe1af43bc486185961daa42fc2cb0e751fce66b842b0e7a1d241578045040a1bf439c87430e7e0d2420084590cd32d9c334823086871ad45e742c3862a14d4430885f06860d0416187f307062e3c66e8cdf99be1e2c64c878c99bf336438c86b1120e1e4c64c879499bb252c00d8cdb003a172c658824902a62aca430c54509fa218463f85071432006c66d85ca935326a43be845f0f0d336e24889fd119d33662f082af11821d3a66bcb8f123e0fd41b34cd5855e0adc3a74cd38bc217742b9890299a31e5c441878e987b0fcc1b34bc5807a002a552c3b115490a365e28567167630f20f0c795110e1cd20d0c28d051607840d04ccf8ec221a43b54ccd8f1a1e1c5ca877a999733140154cc985961d8a663c4ef18d133162b281f30ad5330e65b800a834b169c0d285669983034c0054cbf9812139c49b84b50bd22ad42b381ef005532f61f888ee91b32364606842b096a30fa65dc2b1051932e6634844a996f13bc5e28566835313bc0d4856a996b007c659c05d001532c62458cb109212dc6157828c91ef23dc5b84cb1824a30fa648c18b04e12a4605b8707152202ca646c60711d130de3b4876d12ea258a5dfca2f067e0f4424548d98916324401388ee8fbf325c2f088e91205098661b88b1194507e613081f9177e322418583090fbe32320fcc26103f20f4446c84fd0a0e28641478bb691b323640fc83d104c228e419f838105be0b84657c9350055236613088d909fa3292147c2df04060a3c2e548d983f20f4413083150a6a0d0c19f8bb70a86253446c83950bba32b660f87190e361b6c37784f50f42153c3cf48d985be080c6568c9f11b2172a64fc219193d32b614785cb09e2069c3fa81d509660a4c2494cab892603dc24f4bbf86160c242b58c470f5a0a74249812b177d32a627a86d90dee16da3efc2df0fbd32366468492994f06ac2b54c8982563222652c7d70b95327e1128176926b12cc2d28934971f12c42234ac584322e3a2f7c5730ed90a3e14c828f03a90de62118ac484c30de413084fd188e141c0fc83d10bde2ddc50c8bb70b96081456682c90582080c64f81d48bdf120c2f78564959b172c4b08acc96ef001c1d98b7698f31df43cb8af70f290de62f683789887329463c85dc86f307e41bc8c42994b22cc651c8bb0eb9328657b876e988707e4621849704c213f464486250b96233c2498c5911dd316e03a87289887098428384fd03f20f4450c4c3d82be002a4e4c2170491189637e85ca84c309840fc86250906) (ReplayFast.packedGroup 6 0x222c03788d9159a13c40ac8153102e294c63782e500ca0252566c2170b960364188881b173e20b24d7ccf90a8a2b3468385450baa26ba61cc78f18721dea566ccf909c21b8456649af802634343cb85cd135d343657b873e987330e43c349af93521e143c787971206101c1a485e1135e1c6438e86b10d761b4443f843f09960114038812f015a3072685c21b1661342627088ca99f332b467c4d078ba63342656c54708d60df42238921173e0d5c1a985cb0baa34142778cad1895341663487049a072e842ee4d0193a22dac106876099ff1df43c38cfd8af6274267cc73d0e8e33e467dcc150e8215ec58687190e8631162678407188a192a67cc27f0e861d0467bc4530d0e1c6436d86b10e2e21fc0b0804518dd2a46032828308ea2a4267ac46719a11aae355866299e305340054a3b94761d0a668ccd10891339613f8961042e0d0c2e58ae309da31a266fc007012533462238ab7173d33063728cc099971ff43a34cc1909a1cfa5cfc48b173e124a062c02f080e0abc2f087190d621c4c104886d00a6188426d85fb0bee191c30d8639018a160c5fb807a8f8b014c3e24bf7841a0abc58682cb17ed2c560ff859d16292aae3a0873915561c8a62cc3f1076d307609b8736918f002427188c694f31d7c3b98c1d0e510eb60138c5881b3009c00383ad01b2124a47cc1cf11f119761658a7883b30bb417781d90212197265fc7630e9a21ac3934caf8eb2133c3ad4cad92960eda2d6c027004a16b20d4c4930352330258cc8251885234e01e88d309260f1c2464a398b962b340a8800b02e6034c195848c8dc32c2c1958a38839328e42c489bd03921f22034c6e108ca0df42e5842d0e422b3c0158087007e01a251cc3b3161628e458c4cab89b2136c2fb87b1022e10e22a7c4d70a9d32a61d881cc993f0ec43864c97823a049c05a4c958d0e325a640c79f0d0f15ec2ee4497892a125c232837d171e2d741a9868698f30f542454c7785c222640054c6d878e124a632c48d085e048c61f4651876219421c0c48507013156195826e82d710bc382824702d62eda127c51b049e188261bcb0d0ee9307609b8ab098330b7c308800a91b7035c46d893891b3006446c4bfb846e25725dec82b0ee52c76041800a8dcf17b45de849283b71b9c37d859d163a076c2db47c580961f125fcccb1085d26264c4834e97c3133c40987c509e92f464fb842a97830ecc0054651839a1942597c0d7044e2cba5ddcba7176d2e0607c80fb048924864908ace96eb07c41514b619116089c2e54b4d859215bc5fc4b2f80b62fea58cc00909da2f82580c4ed0766073257dc82b0edd1af611386bd16ea00aa308c4ef044a184244cc2270d7919465db86508dc313b41d986e087b70f6c28b46d389da1b4a078c535062a2264078458d839216322c2c3250b0a13d256dc6d9104a2c62474c82511d12aee047835300152a9600e8bd094c326bc2da4a39892603dc5324a2b88e61e9a50cc0810015272610b850f048e138c2728c6c93770184125437d889e0df4224497992c62edc51548d980ce23624b6c2b104120a224b3c50301e1258e5db848c92ab0edc57c492d925a230249cc227160123665db842e84df086406b826f0db91b861a983128d7b035c36e819f0546124c5db8103078e127a27cc17115890e060cf8bb6868b0eb4015432b803a2d82137c493078e0afc0fcc8af054e07c40db406f80de0f44078853f0a860cfc004800706560d145db849715e228bc0fc83150a6a124c2e580b9040a0e045ae80d9004a30242f881b90baa14941378203129a334c60e87190e261b6c3078c3709f205840ea82ab12f20e0e2688746870303c403783d10a7e150c5788a2f0656124c18a853519e2258a13bc02b01aa124a078c0f104ee0cac5a541a38346063a13bc0f1065601bc1e8854518fe32aa0d3c4010ef503c607888d9065601bc1e880f114722f2c0fc85f10b262edc21383150a6a23ac13b8381065a0e0c06b86e1129a2e042e584f1034e0a8415585e70d7a1c62370c0d515b632ba13bc315145e2bc42498cf10b96238414a829f182a09dc0fd81d502c209844a68c950bba1bdc38c8c130cce2cba13bc94d183e32a43c087930f3e2134370887481e301bc5db832b03f20ccc13b80f101ae002c112837891d72b1410c81c912711fde267884c81e3124c078819f044e31ca1a2c53f0a860d123eac1cb0ad50cae258832a86831dbc3b88a750eed0cae25a84b303f201bc242848307a20c5429a87d5093e040c1958afb068a150c0158cc50e8e307c4a684f50c121c6c6698747129a307c27a86090e360a8c10c88eb056e328a195c06f07a21f5424f810301fa040425a84b30906128418a84fd0a0e14fc2a28379143208140038009005633141a0832b1352081460a822904960a0c63b8c7919a61d2c2038bba868326a400980fd0202128410f89550ba602bc3a58c770682238a3eac4b318ca07e418a85350faa1fdc65f8963929a1d1c52789628fef1f540378bb703f212143fb88d9969a09da3fbc19f0a8e0cb43eb47d580de12140fc8333176e09dc1c1c0f10faa067a146c1f303de14ca0d1c1ef137503c611281a7055101be146830909160a34184830b0fee002400383150a6a01bc60684b5096232c44b38abb003203c40d188d907060e14196854302ea25b44e48cde92db)))) (q (q (ReplayFast.packedGroup 6 0x197427085a70b9600ac096803f012d19f633e88f7055e0a2c05c881e8cfb19f438f8cd8903f23dc157847b091a124c1e3849f19b2038438c87130e3e1ac4307860d05120a2c5ad8437081a101c3258cbf09ae136c13a8a8303b117fe66487630e5a09e42ff465d891a124c1e383b7064e231a2ffc7870ec61cb44f884ff8d0208b610682790cb9028e1a383fb0711003e11680a304fe0a0c27f800f0e8d13fe3bb8c810e6a1dac06cc71f0c1a2d62007c4cf045a028c13f874105062b64034800f16960f9c4e580d90ede2d7c4e840d9850609fc343871f0c1a115c3958b590ec1003e3a08c17182a33ec394800f0ebd028e3a3822d00d2176c22880a308de11dc3a080d90f2a24c43c140d9899e33fc2e6840701b215ec3b78cf71a01028e11680690bb611443a080a30eee320439a857b055e04dc38e871f0da218342658b5908021dac3c18217112e21643ca85e5091a011419585fe81471d0411680690bb6114405185bd0b9e1a1c38c86db0d62221420f804509fe225c41887610656085c2ffcba9048913fe60a8b4118dd028e3a0822d00d2176c22884ff16be1ca44e8876f112e003c3af8217103e2164249832b078e2ea45c4849e801f1dcc5af827900ea04dc4e88537099e1a1c5288b6b0e320c74108820f0c8617dc00780a289ff133c3a0822d00d21a1c38c871f0db6183427f889710620cac5d485ff08ae1c5c0b08b590486085c3b045ff88ae1caa27fc7410d0e1c64358822d00d2176c22884ff040a17143f68859083e011412381cf1752123227fc7410d0e1c7c30687190db6133c116864b080e1c5c397816116b22c243b2441b999217fc3b1422d8e82106c2df822d09fe1ccc546875889ff13fc116c41b045a0a0458a8c1489ff106c11687490e82336438c86b10b9e16f42dd85cd00d213fc65f8bcd0a6e294418a874308d6226a20dc22d0e921d0403489af16960f9c58a88c90e9226bc20d8740962b1d244ec846f191e112220dc27309fe11ac1c98bcd08361d3c5ad8a9d0e1d106e47b841b13832a34394441b91ee133c15788b30e3215ec29b864b150e106c52849af8e8e1d0426789af050223dc2bd8b6b0e8526be26789c10e9e1d5438789af0e31270615b85e10e321ac4554872904121892116c069045a225c668846f138219563bb878d0eb6195439a49c1845a01a444b8cd108de1d0427fc4ff11931dd43ac86550e6513fe27f871919fa2bea27fc6db0d6213fc55488c90e5508b6034822d0b7a16fc2ed845106fa1e343cf875b11ca2a343c184770e6908b63a4822d07cb133c3a3422d80d21d0466c871d0da21c6437286bb0d621b6c4e085c507ca1dcc3ba874f08a61c5c116841e87cb17141578209042608543ac84ff0eaa176c29b847708a6220c58a83e50e4a0c7409b85f7098a12ac3d749c199b2270438c49bd841a27c439348f988ae1e0a44fc4570b82239244dc3e7072521660358245048e252c47c483180d2176c237846b0dda207e246834300d700e4079806a8fdb08142e287ed048919561048a8c8c4b336438c864b080e2c822ffc27913e1125e42c8746886f1dcc3c388310e5d10d62ec838a8823226c193c00718b2124a158c08f15c503661a48401103d01a63a480d900d215141588069082203644b3832709c2172c2e9816d885210b45db803b137a05b4114441180d2259c2a280d903920ac639e8d070e720ac439f87430e9630ec3da41c989c20724312432780d21514683832706fb17343a143278e7a036403485451a0e1ce44d4847b04121d0451d873f0e860d244598a750e3212ac35886bb0c9621fc18f889e83031384370862480d303641be818108ce203c5e58b571a0e23dc6178b7906a610a4216849718d21ce45db804509de01a439e81a50ade2d9c59341818e8e03642a3837d08e2133c2bd818111ee1cf439c8b0d055e1c6436d80f1085a01145b38a86830303641be85470e7a09342bd84cf06de106429a8b0d0e861c6438d85cd0db61b940ed871709ea1ce410481650c96104420985ff000619543488181064e146c1de8437086a284a1bec0d9174e312c683837d191f01c43a3873911ee1cf42bd8b0d0e3219c439d85cf10e5312e06c8aa4974f03645528b579a0e0df4235808f0122111c1ab83530056002c2ea82e313f12a963a387410e7a15ec58687190e8617344d7c4cf080e192c1048738913f10fc26c80c48ddb12342458ab7190513fe5ab875889f70f542c8448f8346323c13840d9935e123c4b384ff0baa26bc5db848f12ce05c44de854519ea257c46c84fb0a6a227c02f800b09c60364287836b0ade26841ca874b182a135c2a785950dda294e660874294570e9c00549c992121cfa4afc4e512bd227e0b88853174e143a404c6d301b20daa247c4fb135e106429a847b0a8e0dbc2388cad182a227c2c5806f11b228ac214842d0022125402f88090556123c625800a891f0364201838b16060c342e58493091e233c2d685f09013253460f85e30e321c6c37286fb0dde1d2c3a38a511146153c2ca857d05f60f7452c8809073d227e4b089c900de0cd4196859103a6074444f800a939325842388429085a017c0058b770da617c41a385930e8e22c65a788b10d0d13ee4d7827f042e294c4b384fb154a2edc27fc5d3085113ee27f84fb1391294e10b827f135e32b42e58ce50b16) (q (ReplayFast.packedGroup 6 0x114c26d84d9099e16ec15785e10e321c7435886bb0da2241c43f8455138e130c0178a7f06e106863a481a10e7919d63b88453001e128425984b500560b8c4168071087a1ae4412886f19a50d063b88453068222dc1b68728834300540d08740838b101c39d8723110e19d411641a1801e12840d08743001e12d425984a10b9a219c0e2486f9a123392433c27f080e114c01582e3105a01c421e86b90b87207441286c5116a1fb210ac453080e20ac38c871d0d621aec32586d1120e21fc30982150426288c26285f3026e18b402a41c5880e173401582af08a6075c2f088c90e321c7410a82130d761b4421c88d30f61068660a81a1135207143be8bbd0af3229c44841c5880e07141068a750ec1071631088890e260d2457d41a18e721d0c60a81a1050628743a38687188a1c620d0c45303421c9c415813713d50686203820d0c421c4c415410d8ffa15e41cf40c590ce1cca00ac00f03421d243a084b50966128439e84db09b2135c26785c30b7608ac23d801514262ef415687190e261c7c55286670ce2183c3068765114221cc43782cb04ea071409a810d0189284e26785c10b7608ac2298cd914261c6435886bb060610e200ac5c3182e00ac0eb8b2109b6136426785bb144e284c0998135002a25ea0d0c1a10e912e9e4f585dc86fb20f42ee41a186fa0682552c787177a1c7436888910efa2ccc5524b998b2a106a02bc275114208c40b28056971316543c74b83800e00241144647879e100a119c4c9114e2c320d0c73d147622ca086c64f046617ea062c6470cb604340d0401594661c6435d86b1002a101c20f840d083a17cc345832906920312119c04b0465014e029841e8aff15fc0b3881296af17045ab4b4d81222f6a158c00505611fde1718b4c8a7314e43fb4481881212025bdc22317e11f3e4e087ce96ef088c5c14b578b7632aa0dfcc3f037d1af606b86bc96ab13ac5e3490b88ee242a0d4c7c9035128f61048a3c94eb117c53a493188a624c2158c2230561076e29b81da83f308640fc4b4d8b562f9a475c4eb18590b5e50e82d68fef17343fb47f3803a23aa213c4270fe521362e6884c964f00245cc48d184122c9a439c20710e5115622a88d09683169c60c4b31841232ea58ccb7716151f3e0e987ce962b1024435487d89d621f256ec4df16f52b4e22c8bb4957b062c31d4abb87e6312251cc309157927060e98ad282f717e430b87af02f617ca459c20914da22ca4d7c3fd098524c6029866a91a712ac28cc133098905ee2ce817b0a31233e2cd87ae919329b466c48bd8f3e1e343d1841b0f05203656888ca81df1124077844e83c307843b546e188d6112455d8446886f11bc2ed441b8ae229720cbc4370ea9013656885ca801f01340cb800f0bae3342007c04d04e6065c007806908d61124223807106ae0d4c5cf841b09c2172c102825d007e002c0a8850b0ade15542f882c90e9219f639e8655961a1c64338873b0b9e095220dc8d311de0edc56888bc830314ec39f404d809a065c00780690bb611bc33e404d832e003c034804d0bb611bc40686550836060458c86f70dc232843bc41818302003a370cc7504122a34611441b832e003c034804d0bb611bc40688f70dc2106c4e08c74883723dc1578cd90e321c6c38f86670df6183420d8b5a8dc301a427086e10b96201c0a88229008200fc41483670cf1106e609827504620144611404d8ee2065c00780690bb611bc396878d08a2013420d8683104a336245ec3c90a11226e0b78adc90b30f4428447f98802284a3f8c8b3107a21b23dfc22d0e75185613a82790e4917f63588671120e0c6445e4197832e1d22062c8d1087e0454062437580f6136c2fe41978e7a1d040cb800f06ea13843df4375935201a43a1840710561c6438d871d0d621a6c37d86d111060c54284856f0e7e0d24200853b063e0dd42dc84cb040218523dfcd0d0e951a7638c864b09ae1d2a32ec50918fe1896662814f0ad5003629d834919b2284c38c871b095212ac34d869d06ea1674006436d850628720cbc73d001e01a41b6865d0e822ccc0c08c17055e2c6466986cd0e321ac433386250e4a1d543ae8ac7026e21fc26b87fb0336065c26584c5009e12ac4bd4625855e0824433872f0e6e173426b86248cbb09fc10b8a1d16622164684889a809b06043a9827b026e0824157878f18662c642b985950ff6066c0cb86830d9a2c9c167804d12f6132a1b6c00f00d21d0432e86c707ce231c56c8739131e0f9c46484e10b961b8447b82af00d21fe41b680b9119e033407b82290f7e00ac0a885a70a162d342f8436d80d2124c1d88cd906da1c641c486b1062a1fc23fcc6e109c201a451c850b0a1a15bc18a85df0ff21c62464c8f7182a1d2c3a184d70ae62daa463c3910726297c1fa8831875a17c232ec00f0e82114423b85d70cba19f64af867d09c21b8464e467d92be01a433e889b10b2172410e88cf0036006407b858f1062122a44dc48d09260cac1e3849f1752163c08082450b920874418cc730a1119f601385ad0be2048c644848d09260cac1e3858f076e138c284465d855e305433e82c90be21974418889711362a8c5aa489b91ee334c58c87190d06199c4338b5a912f0b2c393483180d216b406480d309c21b84532800b0b96207e0a8850a8cbb0b242f8848d09260f1c24f83f101fa) (ReplayFast.packedGroup 6 0x19d202cc0150962003c60d89d50dda0cac501824110520162120c0150962003c376832b1406238c0db891915a2090449e8938905318ac551829b105129362588b8f079e11241ae8b1c940712c416f880b1132238c568891893ab306c25882dd11c22264271800a92cf138c4654931803600642c849199836172c10c81730a16259c3ec48e387aa163a086c089050204344d848db96ea0a9a16cc449088e020c1a98ad105b11a16188830f11790906272868515a1073e10c85cb039e09fc1588b0902a6002c27183430b1a01ac12048bd9906124a0fcc1f9001522861128a028cc31cac39b8baf0e6512be2238449095e0d5c330485390a61dec230872a90a7117c231872c879f111c2248ab7079d0f2e1c8838f0796100a3edc1370e451ec614184368d671acc40b46bd8a8e176a359c833105906060c087488d0b005462a86ec8cd706dc1524661949a18662498b6f0919181660f88bc873f0e7c3b145fd871e0c2c5a245b18a6e1d221cfcc1f0b621db20a3c5b70b6a08041ec839f0d5219840a381bd029609622d8c7690ed62e643b045af84ea1ce2257c44708920c341e7ca4d09250b66596800a84df074c16341cf843e276414089b1095e0b62086c83304d90166587802a80431ac4325841d0422083c54740158e861d040e7805908f6005460a87490e8e253422984070a6e1d2c2ca88bb11c6340c38d871d063a0ff408686d111a5005600a8021043209fc595826f02b2172a137c021002a09fc59581cf00b2253410c8705031e01140f78a5b05561792129c79f0f022bdc3d0424184820a9a0fcc0d711b607e4249423f880e1f6a0e7c01500b22a4a0bac58d02ea073c49c41f987560afa09fc4b518ed016600a80210dce094c2d784e309ca07e41e78545135208fc568813f15a2139410c88530486011402c82ab057a179413784a10bde101c43f86ad0d661adc37d8a9b184507e60fc8740879f1394271801500422b441e7813f850604fc00e832b15f21b741f783b6879f139427180150432214c1218adf0bb6016415e847904de0cdc4b48511079e2b5a0fcc5af09ca094c00a80210dce2b442298171182a005410c80d704de07e425082ab0482010c03889c70c0a1ae22d7c0151932008218dc01b0032163a129c01500421b9c10c827f05ba2cac416825309c613945688c6901ae1fcc54082a884a7238400a423f98721e3209fc21904de035c4b581f9047e010a08bc059001504561418219057e2b7c122817100c2007a010c0210e85044e4d48b33182d0086010874880f32ccc39a4021804204543a080150b2613cc2ca811300f21d74270880b0fc2202c2f882e10bfa00aa03cc59b0b3a114c2c982b7040e09d449881170d6219c435d85cd08a601e44838207056e09d4335804b1262189c347813f094217c4164825302fa0c6c2c18a83153a1ee209fc4530b9a29d43098329077e2d1a08bc2b70b3a1a1436787190f7216c42d785830b020bb426185f9022d044e2ca80150b26044c3ae874d09c21af2089c59b0b3a165422985930b9a101c30c86b10d76241c554840d062a044c09f843d09c212840c1876c827f173430c86bb0b3616742c98113087a10fc25084ab0692060c3d88761027e15144d94113856e18a409988d302261b3436a88250c1a2c143dc46198b361674367871911a61ee42d785830b02132c09a86188d7b087c16e8a090d7921363eb862a8dcf138428e87f50b4a17f665483b110021b9c2b6451d90162a8c5a04375833e06da08ac739022a2a22168c2d103fe0bca08ac73900421d0415b86670d6217342038aa9120e0c5408a853503021c8c599873b040e22840b0850d099a192a08ac4530d6210342e689071552005437287b50bfa1c8c426836f0692045428e837502f20a04595484d89e60dc4492873f16661cea2fec5cd06960bfc28b4375880e1aec22986e5199e1d84255884d12320c641ba41158b9a1aec2038439095210fc08a86b1081a1b94103827502fe17f44ea851e97472aa43914b5793521dec0d38875142a04cc25584c8945328a43dc4b4787fe130c45387b896832c8401547b58b020ffc2da87d30f711bd62ca84010f6a14ec37a4afb91162822509c5b50b2a1d2a010c01500421d543a9875915261d6c29b84530eba328c5638ba30091008600a847b0e82284c3c9840708a60adc549894d0f421ee4471871900421792549caa514d900863d08ce30e361c7437d86ef0da2234c0104a6d8fea2c84015880b95f6089c06b8a9280431aec3cf85cd183e202c32580210952082c5364a138e821d242bd8a130e321772587c025096a2c3c63b4a138e861ac436d840708a6014c2068a129643009425a80d5113233840058b0f876609da57dc5a703622d042768ab1876615b2552c4b315460ec42d287bd09260cac27d829d0ad129b62e6843913ce1ec2405c7a1129a2424405854e942715ec29b8be093ab0b445ab48b5840e29b2443c32b09f521ce10f8b4704e121be33380568d7b18444ae800a8ceb009406a848d09260f1c49e832b093e0a9c08086bd0cea0edc00481b68ceb0ecc0d9800a8c7f20744128b0f120d0d0609b8279045a18fc558410d8ae2165430486ef03b6275408641a194ea1cfa00ac749034217042dd8015099e21bc3b9874f0eea003c250867506821d7a437c1a1001e12843a1874110cf))) (q (ReplayFast.packedGroup 6 0x321a3f5c70317ee02e42488b930e1213bc2768af10f4f002c37ac05b085919a613a82af164a2a1c5fb871901ca21ba0d2c75f055e0692244c233094209843a58ce307571c743688743111e1cfa119c47515ce01941418bbb08ea0a0c3d3806f0bb5069623a876b0ec21d9429d8401069211640d2823309c2172c384820515ce10a4215874d062a011433442338ec212845468768834b17bc37a876c81b312c425085e915ca0364270870914162aa425884a1096612d42f48ae501b213843848a0b0b96252409d82330ade32dc2b283ab091212d4259802b193a002c0d282c100761faa06ccb170e7a1c8c06c81370eca116c4f58b0c962f2d7c2bd87330f2613fc3b44aa98ee61ddc3af876f15521ca2119c2330e5e1cac586871d0da2223a119c0d9026e1d843b2840108ba08ca3dfc7470af61cf458687190ce21d0c3df872295cb12cc2588ae515fd2c1e2388a0b0672250424a8b0308060e22572c01115ca24be4aa892e95cb11c42a28a0b15ca125420144ff89fe2d6257fc94d0e761cf439180d981b22c32554c45b026e0d24200897715271b2c264493991ee1c6438f86670c1a24e45ad42d385a62d6a547c9c911ee1c6438f86670c1a2bfc5ad4a5d91a21cf2529c6f11939280e51785010ad1272658687b90e9d140651785010ad926fe0c08c1f0e861f0439f468184aa1a0416d49718e661da43ba83410f2525563a5893d8b2a1d222ecc333136617645f94939856e08ba497c92f19ce1d2a497c7490e9630540c08a530df2272248cc58b00dd209e2598826920b1d2c39f86f50e85168e2d18c9e90530d943e8433d900e26cc0b9801d067919b6376830d0fa119ae48287048bfb0ecc5b1423f8ade14244a640cf801e033c25a82e1181222f406a82e1096a00941ba8219091a2974195866a819f003c067821f05ba19b411f800701ae24e415184b300562f54405827f0bf919b6275818916e62cac2ea852c847f033c10f800f047e2aa4259802b0baa2f5211fc0cf001e24f4259802b0b56002c0c5817589d214b2067c00f140612c425980cf0a7e150c4d4839f047e001c11380d7005605d446d880b055617542fe8247008a1d044a689190cda1d2a1cfc00900560d942d58970847f280c258809b001e033c2a180130a7e12cc015880b001613a42e985d5193230d43a58741018b03146268c8d047d031649787190db6199c11f80c50eb108fe2fa873e819f280c25984b10942003c41480cf000e089c06b802b11b616ac16f880b05560e7c0f78a750bfa14c426f834706ca23e411f874091f30a0c37f423f929a035c1138c170132010c02289190cda1e5c3b685d1047d19b633687190d6226fa414c4eb044a00ac3fa85ab1051033e50184b1160e026c259800f005616ac16f800b12a613a41868a751932004c47c80cf12a923e647c8490819f033c4958a8f14ce2a4a583ca030966003c0158b058b56002c1aa89529407003c49c8a03117a2aa256bcb8102712aa6007853f1272292c49c800f154a2aa4015441b89a2106a554c00f00162d2c3d94939801e2a9400280d70dba00ac24983b1074624e2552c2df16f9280e501893c9537239439f4a938bae02b2547c0cf125604e4057495588f2237249ec00f1496002c1af89d116fa00aa1afc5a906be14aa2fec93b127a2552054c4df06b611ac2fe844b0bb602a40084a81804a2a020f6c1ed164d2a362bd8a6e95130fcc1fb852a95031f5c1bac375055107b618389b283d707b40f5852c94eb07bc0f9852c908b22e400540c58f16211406248b981ae22e436e4a5d927a123249dc01b127524e6195849f036e040c49c4a4d8ae21d2a501c225184a003a4eac3f107da21f245ccc6d117127463e88833100a14b24a8c1f50a6524662f287928fcf025c3f348f9927a0a9246fc35905691ece1af87b2917b089461248458eb2081c3b448298a5a061c0aa8ced00551d8e3b187610eda1da42688a5c8fa314bc59d852a8ddb0fc41f6852a8ceb14b41fa852e8ce7253460f85e711be1d1a330caaf04d518161f683888a2f135c2a8439f844e2112149c009136503be02c87d10a11016628681d10a11005610382751515003e00a84b1001e01642358b8f068e0d5c1a983e7048200ac16f880b123e22642c98b3b0016089460d8b9b1696253415580ef0e8e094e3a4873b0b9e2d3c37188250bcd073e2ed80a9072503be0868b2b002217544e54059802a12c40078059039e090428b8aa516c219cc12982190f62172c04986850cf203bc00583f50926054c48f829300d60922129c0150962003c0e7851700b22a940c08c1f073e094c4a6860518ea11bc1038661162e1e32330c2070e822a34330467380b20054258800f0a2e2a9412981cf073e307c4a685350ba62e3c1e78a4d0c0a2adc1ae828312a2124c1498cd68c0b19cc2588b8f08920d1c1ae807119ae0b2430246738b9e23e43c646058ce6181446a875a8ce723543a9460598ea2744103878504ea19ca28bc0150962003c12081cf0dda016401582df1016247c4a68c1f073e094c2c981f30c0a2b0c2e78537093e0f1c45e83470a2e1b8c37286f911d22982120c0270fd20b8459085ac839f0054258800f00b2087c0c188e10b26073c1208675154a0fc41298c75091624f43a582b714b6064c54b46758962060c59d8b071656175c5c74241804e) (q (ReplayFast.packedGroup 6 0xe3c003896880d3003403b80a50066339450284710bb601a425a85ed0bd20c9c0d181ad065a002c50484cd062a14d40d4806f0ade1ee438c86db01e21d1a0d6c42d17e6088c01b826a8347068c19683850016016c05b41a3885210b4384805b09da002a052c4710d8e151419c8bcd16722c1a019c00d014a0a040198315183e12220c9caaf04e102962c5800d00ee11c42ed806f085201a425984b50bda120c01580a5032600ce0068afb00ee11c40198bf28327253423885db0a6a162c03784290fbe1c6437286db13f2075c5db842d183e0934119805b0e8e05dc16087490016068c3a182f704d217342e48205062623241a384130a36180c32940a5843e0e02034c069030623845958159153d01de052800d00ee13845048a05032617a44a4800a832713842e5800d028e072419986fc814b003403b8a05028e06b413985d704fe05dc16080a5096612d42f48703184e2edc24a87090b9213b4578800b085a00ac0228037091e15bc52e8738814b003413f8a0502ee06042eb8273014a051c32a81f9062a2efc517800712ba124c2fe82050172064c0d4ccaf14a21d620c9c1bb0a920adc2f087190e261b6c333860f045e1cf43a4884b16620b340c98143148606a432d856f0c9e2d4c0b441f98caa00340a382c1085a2fcc4fb8a09092615742ac85630be207541718202835b01dc052800d140a051c2a385db08a206b425084b30bda17a41b58ce503f228bc2118aef0922002c557822315c507e616081770da6002c1118ae304d201c401b842f176e068c2b789c90e321aec3a487430b9a308422041ad801a01dc0a380a50a8e176c50281ad19ca25e400e8019080a20241b489350016088c5048ae3173e022c2ae802b03ef0b8c2f841ad977e108c58540a5814a00320a3c2dd0a3904fe50480d9928626ca052c47505021af2019c00d042e09fc2e5888b006605640c781f715422b8c4ad85f0806709fc10b881714aa09a2006c00d006612c42338bcb04820d1c09f80a5095e2de416c8353165e00ac4a6800b0e8e0b7c0d68225123e0a842c982ab04a5029600680330962090409f8467079e08cc59780a518362b4400585cb0666081423480450e720adc5b38a8a814b2f2c40780a108d2011405280d90a6a10da09fc80b114204fa06cc94d01b21dac3ad8015856e005206cc0d9028e0adc3dc820704ea20fa0a3c7590ea21d7447486f7121103663b0874d0eda100415b80d881430c1c5df4033801a00cc05084710a8a0ce44a08b0709662b4406b849307861812050c00d00661b9c03bc74915c22412019c033001a0bf4238828708f6253405082330e8e1d2460a873b0e9616bc39c8077056e081c0fc40a196c2162c23880a117e601bc46e407796a61b6437b86090e361b5c3e186e9102a14dc2ca8ce30c0e228c3e5854f0b6e15f43ff875505d20d2c1a68077028d02864a682190b961d244a78c150e761d1c00884710a6e0284278830f0616255c1c7842907f6175424a8a1315be1be40b081538db61c5a050c5370022054c39187430e9604dc22d807511d2190437186f70142228c5098045068e0fec4ac8ac480670034019826105fb228417e880b027f04fc01584ed096616943284327827203e45d842fd804e2c3a130c23308ea253413082b7064e1e8c3c1876b0f3e14f413a820705f90c9e4a6890485fb181c0fcc89d150d04fe405813f001600ac06b882682db100436684ca81b3165448a4033982a00344a7803301b21cec0b687350f2a1d6c28e813700ea081c164868082db06040b687230e861d1c39f8739026e01d4267857b040e1a043e082c9124d05b62598a6c81b300cc38582608067003410c85cb0066202c450895d027e00ac25981f880671d244a6874b0b2a26fa006c41901b201a417e809d08ea08cc2ed8739001a203c67a80a508d20c5419c80330b761222006c73d05fa036403484750bb608cc39c8419013a30540198327030209cc23d870b0a9213842e5816d062a1d2415b88f70e7e100400682cb0e860d2422c83730d321a7c41286650cf618345198668801b10043b2845900191c2e3a58ce30e361bec39f89090e9119a611781d904610bf606c806905fa119c4078cf5173e12bc33486f189c22502334c4670cd1076615b82db12da212c09a81430062076233ec9c90e1e2d7a334c3c30bb6004414289cb12420c542e584cd09131d243a383ad8a6e294217ec2fd09120c9e23880d900d2282c19c8b07128212542168027075a13845688c3f064e17c2208c655003a16b42088b63197a2fca32ac963176e2f42244c47101b201a40088aff118e0f0c245849508060eb455142fd8f7e0bf406c8069129e1d2439c892f050a13842ed85cb0912169c2d2802b0caa12344b1842300b1195627080c901a6299440f8228891313842f882c90e1623dc2b785890cfa258c05c8c850ee6316c3af42fd92be24bc27082fd15460dac52942fd89c21ad44af83ad06d61bc400541a5800e0024114895c81b312c425984b50bd20364119809d182a10640d2873900661514583403396ce23dc39e873b05961d243a384cf0af61eec5fb86550e3200cc36d864b0cd20bf447341a5846611d424481a509c2172c384842b00b6018c1148a65196d069625081a50ee61dbc5af8a6e834b11d438181a50fd615bc0158b43196e25fc276800b176e) (ReplayFast.packedGroup 6 0x11439d85af03721ce202fcb9f076e186400d8b5c80bb00342588bcb06c20d8c45e82fd108900ce006803300ba139c2d082fd014212cc25a805f0056315c14689a30a02159a050c5a109ce30241298b1906ca2ad447581f51509017e02e82fd001a1f742d084e7096612d4384839f085e32c401d8bc080bb00cc006805d00be137c29f85cb0142029419980d504a6315c414852f004a2c8a06ac4b3096a20a2052c0590a1a2edc11a8151085e00ec11440a1801a01be26f85cb0a7e22f464c8069844e036202fc05f00ba00cc00685d500d202845df84e9164e172a034c05d00be01bc517800d096612d462b8069048101be02f8a2f00ba00342ea806f154a2efc274835f04ed01be02e805f0baa003445e8a2f096612d462b806915f22f5c3e84069892a2bc42c5806f0fa1017e0348033001a0294214842d0b162edc02f823300b60b0406a8c2502b605440ea8203005200941cf405f814a10b4034805d006600340ba825300be2fcc4fb80070c31017e11b805f0b9630945eb417580d212840bb4069801a22f402e803300d22a94052842d129a07e4119805b031a175409f859302ea002a0fcc0a5085a0174019800d050a3264078c05f149502962eb805c80d3017401985d7085210b40228069046612144a684b50966128402e8273001a17542f68381005617241028a75054a0aac2f387190e3a199c3688231014901a62148485176e10b41428237057a236c3f0405d801a017403484df0a7e284419985cb08463034020800b02ae19d462b852e80d3017401980f10846303405c806903d7253439d8bf70e7901a602e8a2f001a03c421188bd19161ef462b800d117a28bc2118af90fc216ac00585d312a50176006805d00d2137c29f80590a122edc217858f079232c20a3c7df0e361c7438f86fb0da218340a384010b6a132c29e81370e65051e3b0872b16b21dba034c1eb00d201740a3842d129a01143ef871b0e3e1bec306800d10ba00cc129894f14ba2d6c38381f904c20a3e01285f102461864249800909d20c3454241f9873e00ac5b1800b0b562df4274830d12a1051e0f5806900ba00cc2288147085e122c6328045072a17c42c9894d129e25c40fc876d0f2e1de41a0873683f323a43fe86410dde314c53c414780ba00340f581f9004a00cc1298069084a174c0a3416b90ba1f7c38d86fb0dde332c5304147929a21743ef871b0df6051c0b585c9164614b4130c5930351051e38d86fb0b1625341018147035a0024275859306ca14aa0fcc00d006607e4129c5a9106107e601585ab16fa07d42e9853113a213a41b241eb894201740bbc3ab0fbd0356114800b09d2172a02ec00d117a017426f853f193226ca02ec06901aa07e400688bd00ba32643838bd680bb00cc4b584b5096605dc11380d70056010c46d82df00ba067c1634177801a22f40bb84b509421f8400585d309d219b453a81eb04a627fc21742538b1625345db81d505560eac2f341f9885217b41c0822704322fca06ac06903f20034129800d117a00cc4bc826101a901a6019847500d21c8425a801314ce2ba206ac58b003205dc06a8bd7051d035655285f10b5203540154261800e089c06b8c7701321b74212804281ab03543f341f980d200340fc825399321c1c52541f9885a01144a680330e76253c0dc87250ea21d7409b846302da23a43ac41b9840e2baa034c03308ea08cc4a6801300d2325c2f88593027f06b437b88250f72328a034c32715d100ce00681f30066139c2d08a0911c2002c1d981cd176e2bbc5fc4033801a07cc019828104fe01a426f8a090bb2002a034c033001a01a4517813f037212cc62b81f9092a09062eb8c2683f32bc43f085ab13f506e60508bbf09d2172c12d85d50a5d04fe517800d03e623842748af1092a317a034c27f050201a42eb800d03e605dc214842d17e612544fb8223006e04fc25984b500560b8c648413f800e186401481b90406162c63d406984fe0a0416e821f0bae10a45f98381113100ce00681f30066137c29f88cd027d00ce006803300d228bc0788423181a122c4fe87bd155e174c62b87d10bda2672078c9190bb501a6006803300d203c40fc84b3096a174c2f685e90056062c4f18bce83f300340f98bc90b16080c0a388d90e0e2b340054147858207244bc40f1801a176c216814701e212cc25a895b0d662fca019c00d08ea284401941f3844230920e4c1b918c101de03b8b62835b21740d4ca1b0b69051e00685db0e4210b40788bf3042e2b3466e40f18446282401b852304d901a616e88e1043e13ac1358bd5155e0dd2019c00d08ea08cc2ed858b00de10a4216805b006601a425083ab188502963aa888f0ea101a65e480690be20b945b1802b00ef0d144ea800a80d32f242d4852517de00aa019c00d05ba238410f83810a4217c2006c00d006612c44ec8467101e023c048806916f21b8440d8b4d005630ac502891f163607cc4a6841117e6296c18a82ab0e8e179c38c86db0b6230a2034c03309622f2c233800d19ea0b74470830f19ad00ce006807708e20294019814719ca01a413982810baa2f34078831503462a8c1d882c90966124c05c81ad0eb61d6429b81a8835b0adc2f087130e3e183c306884b05de04dc39441a394be0f2a078c00d00d22f342ea828100ee02940198ce5140a05dc2388bf303f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ea4559826d05020c6c39987930fe21d62136c00d001e09b42938a08863726a45168a9a861f30c43ba88e50edd0bf64d4894d0f0e1e3c3c5877b19a613442cb853d0e361c744128a510df61b440b68321026a2d5a177c00d001e01040168b350be107ee0fd88ba80ef009c03b42e9810e11b216cc127024608d433c42bd97d62f8c33c891116ee2fb2146c7790eea106c3b7428b8eda1ff43b4427782aa0632130cbf5181105de1a68176848308042ba85b6830f16dc2da8a7f142905de2548a0e81ab04dc39540c592ea1d8a020c02d001a003c0678b7d0b5607c402080c509ce0954623856d0a7e174c44383c90b221124246801916b903160168041001a003c3db80250b56033c5be81f5030e0b8c164802900be186433c8449017230fc1a385d308de175c4e885c909be13ac38287df0e321c4c38f869b0c1e1834120884b16b501060168025001a003c2d580cf16fa07d40c38029008209545388ab4808300a4006800f0b5600b45be81f5004a033c0c380d5129a0b8c164805f0c3202e461f80410a86274429884cd0b9213ac1a38177018906fe2e88b6a82ef05dc3ef8c8517ee1c7c393874d0c1a27c4139870482ef23e46428bf70e9903163b88c310ee61d7c48982bd16d21f7c47b871911f21aec43887288083009461f80290b562df40fa80d505c60e7c0bb800b0026175402081bf0e0a0164062874a84831dc43ba88bf0edd076625589c4838b0f0c1c64187800e13a4299830d16c5035626f8bc2807714fc26f87d0805b1f84258803b04c203544c7802c81ab003400784e70b4e202c25a84b30962062c4fd852d0a7e150c2ea836514122f541d98b010482331427d8cda805b12c43a1800d094212c425984b503ae00ec40585a7001e139c13080d5080e003400781d710561c6438e86b10d761b4448388d3111e130c26283150e7e0fec1fe82b5026e150c1a38187141e10ec01685d10c5103563b98913038a0d1c50786b90d76207441286cf135e03520e2c9a30fa21dd45af85350a861dbc191840b111d0356511890711a6130c0ea897b01aa28c20c3c5ab03b22c1206aca2311a6008c15c861680b317fc3b8403b89620034007803b00b2217406784a101aa099447c8c17038a1d0206ac74b0e821cf429a84a1131e16ac146405981aa00ee006800f0b5612cc258853f09be268c02c852d0316061c4d98c5706f60ddc2e58b05066e284401f804100760a1460680af01fa127a06ac74b04c20034067800f09620a2c13b80d5135109de006800f0962033c130828b04ca128413b88f9038b1cf40e2874284ef099439e87430e8e1cec268820d04ee1cfa145c98f05150af62298772851716ac250828b0a861cf4146c28d03160b8c29685310b920d1c4a6827100e21d0c15e82d3880e10ea15ec6b9104a2c32146c8f70e761d0c2038383059616bc2e888890b8e0d1c33b88510a610a2e39f894d0e7a0a2c2fa87f90eb10a2e3048c5284ef101c2b885f506461b7c51b860b11090986006874081ab23e460b4059801a003c2d580cf096a12cc258853f09be09844d180d518ae19b428480590b960c6c4718cda84cb09fc10b8bd484c3137c2a087d106aa301a12dc0710875095601280291812139c4e84235846a124a0c2c2e3030a088413842418036006438685910766330a11bc03b001508d61f6830d0c31089e2d681230be107ee2b9871b0dde153a0fcc4df0b9504c6098897a83b3292c43141d5877a130a0ddc27102f220e20dcc013015901de258802906c6094c5f2807681df137c37688ef0a120c6c07741778be2094c0bb84e913a105de2f882e704a607d41b2853081b3253441286eb18a2240c3fe8c36814b20943ef409389d21ecc015405d8666306c677403389d20d7a006c00d0066017425888d680bb00cc238800d0a862fa4380827308f60174049854909ce16843ee852b0a5a0d541ac825b02ae002c01d86b5007e10b4215837b176e1c240dd8c09059220cc08e80af162e2a3c33e87130e3e24e4307860d16b60adc49f81d90e51024e02e800d00661c042a180d9012616a41298bb904be17c2049c0d9006600342388be90a86253402e870104e6029419684270c32017c05c809301a600ac19385ab17922df416488330a620dec05787df0e261c7c307860d0e7a0abc4de828a812711c42a1870117d22534052842708562edc196861900be23bc2c5827301262d8c2758c2502b607cc0a881570232086c29782c106f6075405781fb18861c7c3068b5b05a60adc17a8137112e1ca206cc033001a11c45f48543129a017438084b3096a17a4052832d01b2002c2758c2502ae14b206cc4710a861c045f4894d014a109c2158485064e128406c884705021cf43a187230e7204dc22d8a2681b3150c380827301b21724021807112d623e462187190ce21cec47b817504aa17443a1417585961cf206cc5cb0fa21ad401f837b157e0a12052c27308e210a42168495008a100c1c98ad9179a02ac547405d806611c40068543117a0bf402e8aa5014a16a45dc80d783060632052c8b90127324c21484950016100c1aa838880bb0bf400688bd006611c42a184b3096a17b40158b05044e035c1c08c0d085100ce00680330962119c4078bcb06c60d8402e805f09ce16843ee8c09159e00fc005890f04ca274465b8327012617542b78013016e) (q (ReplayFast.packedGroup 6 0xece2e084090efe115c3cc43b191a6130c06183d90d4d02d63bd87890f0e02d44d48a7d0d9621a21d5c7250ea20e9e200830e87471d4422a8754873f24ac0f540c58d761ac405a89a9018a33321c4c83d15310e0e10b827f15c60094093818f16350a3e225828f088d072626f81f90d6a072212bc02b031a33aa0e4c1c904ad0dde27385a106ee2ad212fc1a7098508b65f68533045a20ca12bc21b18e108b609588f483171ddc3b5822d0e69022e29a803d07062174565883510ae088c172808b04d620b4140800d0e8a1d0c391845b0946029438e86d1040502963438c4d0bc100f61c483830a6a13a412b84df031613ac27385c9001a21745dc8359007a097c38086ff002217b40e2894d07f20fec3a187410e8a17744538b6c807b14d42f8838d08a211dc2eb847104d601c4682803d06ea02943208aaa871b176c5e683ea87130e0c29a84e904ae137c2e4802b16f60b94045852704d621742eb8bcd07950e0e014802517921fdc066427d84fa26c21c0c14d0319062e04785c903162ab413882e30c7623f20c5c527031623f21bbc9cf0ad90dce51f85dc86d300341b485670aca2e3400e8b8486d300342c38589170a2e342b643658b9a12b21afc2ab0d7e1c742f0434d8802340a09dc3e50c95037e06f813b02090c8e191872a8697116c45b43458e6e1e743b6845b081e22da1a0c3d308510cae214842b07a61e92077c0ef08950c86233835b0a86235c18dc3eb07950c4e2c68242862314144dd430f826e118c26542fd840e1aaa177c42d07a223b216cc52b1802292a15ec7510e5600343bf82b5962a20f4460428f888a04a43e84037831200da0e4c217043621945f681c8851b0a0c10b88a51362047456b428b974a25f2144cb970a5d09b64e0810309da0f4418487d5003d0986199842f1382143a000c0010062120452383df0741010635a895f1932002c199804113b508ce23a80930466300c57383d1093909664d1836113e6137c29f8965029a0cf2129c019093909464ae8c9c846b041c399419b83360a22101c7db098900de38280370cd502d610180b50f0d080e05a891a83ef224c39741eb833e2d2415141c98252111a0cbc4671492203a0b5c027025221245e5413f885a2fcc01b8007101e30f4225410780ea174422d8aa6820311d437a40fd829a2692077c37f00250366022870481a704a406640cf8b920c4a066c00d097503265538788818b107c05ac409080e1e42050c7190d62302a049c067050611d45d980b680ef17a42f5812c80b3111c22584b7097200fc005802b0b4e251a021c5a50b420d9a020c4e114ca143c0b8816f14ae2e4201dcb0d0e321d2c3a3873f0db617d2019c5a703ed00b6157874e801f137c603400d801a00b4020800f0076168402189a30066098402c4033801a003c1ac803280b3010c006800f0a7e00ec2d084e70a5a010459187dc808700b4006800f007616842738c09019e010402c8a6916ca010c246844900ee174c2964043801a033c020802d001e00ec60485a100b229a427380430a8614b424680778656221c4e7856680b3139c13083b1126e31e42d14043801a00b4007803b019e028201dc00d001e010c29f84df0082024c02c8a09159616a401d4059801a003c01680430126010402c803b80ee137c29f8857100600ea049c043005a024c019c00d001e137c29f80330cea01644038a0919e1024e020802b00ef003400780430a7e03bc26f802d0916124c19588e30192216400f4059801a033c129800e80870034007802d0086016416c8077057a0034007802d0086016403b894d0f6e164c3b18027019e024c14680c50596083405c8619046a124c3428679088e0e54038808708a2174c06c852f0cde05e412c82510b7a09e439588e50e65017e38c86431555016606685eb016a010c00680cf001e00b45a583e700b2009c069805f0cb21862069c35505690166016800d07ce2d2c06680b50086009c067800f00b2186405c81ea80b3164c2a1894d06aa13a41898389072a11dc06c85cb00b21a0c10280d319a61c6c377828b16b21cdc3fe873281a71dcc3af8775133206fa05ac0cd0bd602d4006802d1696164c02180cf001e010407e80d309260e5408040d38b16048406980c9105a244452582c100160c4c51581c9003d03f62c9800d129a003c2948b1b027d02d6006894d019a164c3b185eb1352010c0838027019e003c289802d016a024c18780c5017208d4249848d072a03643378619074e0c4410682cb093e14bc07e8179025a01c412c85d113021e4c3be853d0091051e165827504a103164a68bf70189024e3c581a701261dea05ac00d005a03342c989a9129a010c06785d30baa004c080839509262e7c08c80b5028d04064a6816a819b010c01680778be20b94013800d051e003a021c00d019e003c020804300ee00aa021c00d001e0104016804300562d2c1f388de8087253400680cf00861e2c0d3877b05fa024e29e8d02808700340078041005a2d2c04983e71352033c17782e70bd60b24136887d019a0cac5d4802b0dfa0fe400583a3090e127c0808ab3008602040cb840715361d1a066c58b001a033c246848b187e00ac00583a3019a007c1a182c10393080c0e4426d801a033c4d4830f001e01040168b4b01260bbc1738365046a0fb437e8c3f16c6122c5cf80050656) (ReplayFast.packedGroup 6 0x2d401485a7076a15b42e581af03e2016411485f106f6020c25080af025e1314063859319aa15bc00689c90e3e183422f873f065e1c7436888f715d601142c384e100520ed42b685cb035e07c402c82290be20dec04184a1015e04bc26385b305e9031e47b8cd5044215bc575804501c2152448a873d0b6e0ffc1fe81c10bf2187c32f80b503ae290c4b68b71021e1eba05ac8ff016a17c41738a69023a041205ac5a505d200aa050c09100d2003401f80610ade13842a288f70e820284063843301be117c39f409180d2003401f80610ade138404880b50b9608142198545018e037c39f845f0e81037e2a285350e9202742ee87190e361c7435886710df61b4439d85af0e7e173c200887710ea130c265859b05d61ce43a28741094e10340f240c78b9608143a08b3f0e7102d6048803f001a02862a287430e8a1d2425181a10169024627085cb00c201a402f800d007e15bc27082250fae26cc1838315065e037c03689a9014202444c1837d181502863ad878d01421ee2048c9a9016a302c35686b10d6e1c643dc83a280db23fc223405f80d200fc03084e108a201b4048846f0b96174c06f84ad0fae017c43281de80bf13842e580df11fe29942b782250fae1fa417080c713660c1c2ab844f054a01c4155805f0bcd037e006858709c200a42d38947067a26cc5c1830915290246048806d807e11ac51d84770a8a114403480610ade13843a1806d183626cc18a874106fa220a036c37d096232fa034c06109c201a42a28c2b13660cbc63e406980d2003401f849900c2299427080df08de175c47082b1058201b206fc069012300fc006856f0e861d1451d84510946177438c86bb088101a6006803f0ade01a4089809105022ccc3a18af300261d1425185dd0e321aec0628aa7008a01c40594091807e01a400680610ade00443a180910e721ee438c871d0d621b443a0886d0e6229f4395409180d230ac048854500c2162427089b3034600a42d2896f036a17c42b6836907860e42048c54500d2018427082dd183626cc0d1838d17b101a6006803f0932018453284e111c2172c50282c10446002c03489b30a8a1754080806d80da037c01282e501222632034c503060e176c12e844a807f01a401f806109c2172c502822300160ccc2e989b280d300fc53284e10b9628143908223128500fe01f80438a8a0f9201fc00d14ca161c27080690b96119c3908197066600fc005805902b62e14021856c80d31d0c532800d00c208e423a8063182a004c2b7837701f602dc03885d500d2101c38c89c8880f1aec39f8459154e1d121bbca65001a08e423a8063176108e62b782390e850c4657680968473265c2128a6f043b1dfc39587610437116c20340fb80c611d40574075982a0784667843d10d201d439540c98ce21aec3a1886903150186315821b043a002c10c8217001a29942b7806100ce0ccc216847508e2119c3a1842506ee1c64586873c80c318ac0068a650ade1384259828306da004c25a83110e86085c4d4801300c2126406480fb025e1774412816d0e7d03ee0828c0f0159032610b837d182a018415580fb0472177c056850d0e3201c418a86bb18160322188c28314ca018418880fb0ba60b5a25ac28314ca01842378437016e03ec18844b38c56086410b84ac8963253c20d44af85962f72256c94f0e76106e39e82cb079f2f7439143bd8efa1cac45b876086ef305433886bb0e7e1d0c0c5845906920f3a147c4610e45046e27381cd06ed0406044828100260ac41468c348137019414184750026024c45683bd02360404119809b1522087419d8a63109e091a080c3bd050611d4456811b0202300c04d422f945e2bbc5608564845b150c4e6828f0106292a110c843045d04ae2a1841b10690436140846f136a1eac1b1822d025608842e4810c845b126c256422188de1eac1b189b5025604344028221044608b2256cbed088a24420dec68b0d22195c01185f3002e06f42538417140112ae0328a7689531854393827b0e990a3e1478834890f086c24342a786c2254a0fac2a711b606da0c8c1f503210e261c488c0893f214c435841d06470c8c39944958e4609ec39c4493940e1c8a016c3ab005a22a2248caf70e6d123e3a088210e45104e209875889172c5439985f50e551226245878e88ab1cd43c684550f061224246c6af074d122e39b879d162a1d72244c73510d61d6a243c217043a2fb414444838f3e17343c944818eb617343aa446d8412198a22ac79b08121e32226c4250e85110639f874310d21d22213c4d10e951096207874487ef1d142048740837306e423c413b91ee04ec3a4428f88d6150c1ad87b707ee0a3a20dc46b0a860d6c2f485db089a2fac5b980870509104e3a885f50ea5104641286c30bc211fc15580b90549102e26d86c50292146a191c3230e590a26144852a87d704dc13c83ea87db086c1f64407894622da098c4c50262130a202c00d1309055e0ab8c2486230c4453243f98636111a0bac1750e75020636889b8809b020402643ed843208746398b9087d728941d343e787e604a401543e588e21bc2034c4e1114201a431542938cea14bc4d28c5705250f6e29b859b07b616d21efc46b08910f4e10c82a68793159c2b683c907690f3e21c843f09461d9a1e5c3d108590ef623a828300ca02ca1dbc9ab15a5))) (q (ReplayFast.packedGroup 6 0x1772087c459094629f436786cd0d762094361843d08722304343847f00e20d1c05c8531134614ac4a981590eb2172408b8c9a817b00343a2805f0116003410e80bd0946036645d8344817b003438e86d114fa20943988137021d022e007800d0899017e1a18955001e017c51d800d13521cfc045878f0f3a1e5c4728a7d03ae1e82045c7430e8a22ec4538a7c80bf1cfc1a180510e46118c200800d001e04dc3a587430e8a128c1bd84c880a30a04092402d8a1a05344d9400f92aa0d0c2c982a7001e00b4171873d086e27cc669871d0da2044c3c283a70e6d00b61a18955001e208c01684370bb611ac006894d06fa014402f8451099a022c3c787a108ae1e12045c5c901161cb43c5877b0a7a2b6c36683a681170df427585c90766036202fc94d149e104c2444051929a0df40d0402d801e0d0c2ed89550686164c2378a0d001e208c153805f001a172c4a682050dfa1f5c527837d095200b42448aeb017a122c028405f92aa0d0c2c982a7180d003e02f89550686164c007808b09be096429641a1817a0ecc24f40bd90a61cb40d381371451022e05e800d001e25343a589550686164c008828501160ddc0cec35b08d60c6c3db400f92aa0d0c2c9819d054e003a0cec0bd0e96255408e834880bf02f413989550686164c153819d0b92137c27581a10a620d6c1118045007231a4633880f0bda07cc0f5873d129a234402f8c428447119c47682230859068627584df08ce149c65c88ed085a0f440088321067d06761a180bd12aa164c153852b0a5a067440784b90b962af45678284833b25541a18593054e329439e852d141a02f413181758e461cfc39d82af05960faa089c7230ae62c3438e86d1074e1cfa05ec74b0ae600341418955045a04342cb827303421cf466a81750e8a1cfc39d87390802338c51e8c8504360a2c38d87130a9a067408480c1017a28543078113062e0f020d0c00d050625543a2873911821c6435886db0342164c1a182a704f614c44d1852b02b2097c47f82d90f6e2f2c39b848b0e59097e3eb871d0da21c4c3448433154a0b7c0f784a1055202e45e28a47089611444f2846b04bd09ee2c983430fd20a9c39c88c10e3a1b44006836306b600ac55287f70942110c222827b09be13ac2ed894d050a004c42e873f06d20ddc448878e84f70d0c2c982a71949068604e81a105b609ec563813705ea0dee57a86cc85eb0eac262846b06b61284223427b85b609ec45d42db8eba230413dc27b05b506861a1846108c60bd441181a104e61d7446082db8e3a1c7c368860d05b50bd61a185930ef60e341bd41a18686208c2ca809d03420a1216dc593056e04dc16d82f5059216cc2f884a1098d06861a1859305ba06843a443a3843207e21c8c0710172326a1c6c0a910690e2600883208343087c1538467184a318c06381a10895075e0eb86cc86f72e243c6436988ea0c9c02d80ae868700343a589550a7e25341a1853506d20dde3a2873f0e8e1ce42ee84d108ae294438e8741062a1b441d38a7d0e461d0c08684690e76011400a436992aa14fc1a1834980261cfc3a384d108ae1a1c3a0871d01261b441d3872281270a0c23a8093095505b60b684fd08590d0e3a585431279068e0d18342867b14fc4cf42eb93ee07aa174c26102e220bc216824506662b3a130c24704c2092a0bbc3390a8a11c41c9838f07d205da173c34908ba25da171c7d703f109862e48261159d05b6272816c85ab071c5948cb88583234439c42b1973a337c19f842c84fb03cc04a426781fe0a9212ec59d119d062e0c587428473103c11c424f8af62c3211cc5d10fc508a639c848f0e89089e4d6829280a31cc40288788844b103c1b9854b16d1088e1e88af084372bf42f041f38fee23fa0f8c87d18c6099c274853283cb103c496843882430d8437e4095812a04840024095978a048404a41df85021bfa06cc0d9083d0766028838883af137c31f41b588be227a0d7c4df04b2230a09cc40f0435021613f870108ea019400980b3012622b404281388347085c0f985cb09d2319a0d0cabd04e1066e23a81c6820311bc08041778672191c20188410a2200745c3416d89c6319a0adc1970859051e25189ef0d0d049623a85da823b11ac008854306b60fe208dc4dd0aa1044e10685fb0bee189c16a819a821f11640b64101821a0402082c5cf049d0166006805880eb10cc03a40fb899e0f6a070c53b0f81037e092822681bb168408d40db88a605da068c209028d032e2e881d8818f025c54040b58a6e15fa050c5a11119002e065800a812f0344005405b80b6002a01cc0390015001e00380dc812b001c06d4091800e025a002c00501b5023e00280948107020c25c84b710660242041c083011e024624d880c811f0b9441940838052009c0418d0b0122023c005835d031e2dcc4d140918106009c685821717be2b8a041c21704fa022417188ff08de1122019c029004a033401940698efa17343c1405f953a2d6a01fc061001a15bc270803f00d2017c04888f70142176c139873919aa2724110871902c219c43a480b501061cf41fb873b0b9e240428a88c8816b23cc403408380d2024402f80a100c2176c142873919aa15bc006803f139209cc3a0837d09c223dc11081610a1a0c5448387430e3a1b44389860f0e361bec5758045058212645328587065e) (q (ReplayFast.packedGroup 6 0x3a443383b080a7014c0598caf19ca307a059c00d0e8a02241f584090bc21c4c3108053131e10242f087130d1211fc01a847d0e3a1b4438c86b10e3622ac20f841d05b20754071810905f6070c50a862d0c8a1a8401185f302220e842cc82cd0291014e006874501120fac20485e10e261a2423f847d0e3a1b4438c86bb0d6208ac44880b51166188439e820505ba02cc02940b585ea114c5078b6d13ba2644181405388121784389868908fe11f438c86e50db609ac134807102f2014c22f845305ea1e543c9885b107216140a98301017609ea029c4090bc222ac38c87130e3a1b6c35886bb0dca1a24368841d081a014c553847d08fe0b640ea82fb05ea1e543c9885b021202d40bd40b38502098a044c0b301120764006841904c609fc4238b090a6a03ba131c0a50e321ac45d18738816702240ec800d083211ac2eb885d01662c24077c16107fa339433940b3801a1d1420c827714d600343a2840908320df424f408988320404140843708de022448580ef016507660a581d8844b138401f865d0805076620c81d904e6089424a81d88453107401f84e116210766114828f03b108a620c827f044b342c4b3839283b31064112821f05ba0e7c0ec82dd043e00343a28c1b11c21b8427184a111fe318c64d8271017207bc523835f14b5076610f800d0e8a106422a862b18ea0764248872a844b003439e84190451070e20487190e261c7435886890da2107c23f8895144600c402a41118062039406140ed801a0892000c409103a2094361831f083a178445d831901da186c30b85fb0d420002027c24d0596253c1e74047809e011c09b82790812177441581c3077e1cf41318617041e19140888395043215bc2e584cd0cc6173c3a483a30142253213bc7250ea21d4c3ac848d11f504f607c813c8157287423b8339071e02ac2164241843213940b787f5080625cc2f8422f8b9e14dc37186f71076249407d8988837b173c29b84cf0d8a18744eb8663146e1b8c37b86ef03b60be435f892501f6064612081bc8257003427385a10a5a14ac1ac8355079207bc13b40a9815204aa0afc00d0fd2086456b822f001213bc0d9861110020f242b38191074a24c4620815e845f0d242768c9883d30b74308419780be164c0068467032e094c27d81e907a20f1c09f842d0aca25842768c6683d3017c2c9800d03d22bc4117416b82d6088c27684ef00b505ae21c822f02d61f3221cc00d03d22b5400e83c709f6159466285a511fe00ac043880e884b1ce44f686f70351104e01285f0839b138c64c40d789c214fc2d08c0904aa268c4618933170a15940e6856d16aa035c5c6440781ea0252201c4e1007e142a13ec27d17150ff615582af17161cf413ec2dd106e09f441643f796fe31a21f8cba116190fae3a183e9801a265a1f2c54310ad0f8e200878287b72e141b383f50ac90d761ae891c879b1a1c3c941bd8b2a153c28b857d0b6e06f452c43c183562aca0cbcad511da065c1178aef198d07a62338ad50e4212720a5cb330026047c08040cd95262e52014c0cf0fad00960148025019905260a4814b03d104162e288150d6e041207ec4df01fa142a1dac7610e5613fc3be43938dfa318c571438f86720e3c1c983e9160625020b5c16b032d0ece00687448343068402d84e30fb1068623a828303410eae25b8b7884a70074129419385ba064c41b423398ce10aa0e4c23308ce07221d3c029004a20a21cbc45b0e4508d63cc82350ed1043e0878176871b04e4006879887171cd43cd81390ed50dee27086250a1d0dde094886482cb25342ee40bb8d2e1a5405a8165002e02ec2fb4105820a10fa189c3130acd039e3618825117617742f0847f08fa160c2c080e706020f7431e43698eaa103c3ab42f585ea1e52173c723040e1d1c26786c50d720b9c39f435b8dca1aec17385390e650d462b683ef07910d3e04a844a8693045c58e80b085ff2b3c239806505fd0d0e17d868d0d460ca42bb83a0866f14341838806865f10e435c86bb104a1b3c44786870f010c9e59b8768864323fc602411f88ea26dc452811f064d0c6e1968428862f137c29f850a85ff0cb421641bf899e15ec0df42f5899e1e4a174cb1f03190b8e17f847d141e0eec4c883dd06521a4c1a842db865a071c21642d987fa129426141d788ca300c510842d0e420044633801f06a6075a158c2fb06510a2e253851884f70d3c1ee83e308f909b6215842d04da0cfa131c6010c3619242fd82fb0221097e5e78ab904d5044e00484ef0225096626980c11336274c1cb87ae844b151401f84e10a16142433f8337065e044a051c90708a60c5426180a3141d0876312850914720cdc1978029029e044a0a9c1530d0d075e1e6838a82a7054c38c41a7866621320d0c06505d105662338bcb089604a4158414d80b610aa089c5670ad60fc41da410f8a8a0ce441180ab08d1026e47c809a80bf003c3a1805f12aa1d2c2b9800d0e8a128c087873b03be1c8c22d8137174d043e25185730ba204e439188f90e72081c11240bd88e22fa2045c77d0f0e23943c9405f801e1d0c05e808b12aa003c02f800d0a26043c3c287610efe15cc2e884a3044a044c10389a901361d42089c4a30ba2177411283730e32084410786bb131610e2087c59312aa003402f8343011602f43a28a7d021e1b342e888250bde) (ReplayFast.packedGroup 6 0x22ac26284df05561b3411388af10bd027e2378320807716ac2d4802b0026106401d846f0f62021c057892b00ed00ee2d585a9002600940068745081210641f589a90062137c113828311360a241a38c57066e08fc2e585dd047a1c6405687430d76096a018c41913520fac012800d0e8a10244a6885d013e022c01d803080a700940068745081217ac0298543045a04ac1f5808915ba14c429681650e860d1c1aa85c909d61c6438984530d621aec344841f05a611fc0228390816f174431f86b9141d027e20c89a9064e022c2e8832e80a7014c2f685eb004a01e402f809f0a5a137c041409f804a02260ab8bfc810721744a6834d0e7d01e627382550a5a2ff45918c2480a717ac00687450a7e175401a84e7009a1c64358873f11f61d1a026c5e10bba325405282ab0ade0864189403d94d606a201ac53f00be05943e985350a7e01ea018c00d0e8a10242ee83730e321c6c389871d06021ac437d86890da2107c20e81a908fe288c01883bb00be15241d84025807a17b401a8053021a10640ef89a9007a17a41f58281001a1d142048013004a087c595825f04d606241f983ef1432268c4a984e91686174c2ee87190e3a1ac4368841f098a011409780b6804b014c01a81df007a04341f58281001a1d1403c8025192a336410b804d1059009600984191352009420487190e261c7435886890da2107c23e84c5008a0e5409780b701ba0f9c0dc40798e7a00d4029810d083226a41f58513001a1d14204805f19a61c64389871d0d621aec34486d1083e107423f889100621df43c28573132a16ec171403d806a014c08683eb050200f42d4881b04be085c10f81df19aa01a605d873e807b17c40c1803500a62f24034871b0e3a1bec368807909ce137c01e81df00be01ee4a681a880f3014c01a810d07d6224417283e50e7d014e01a805303e600d4029807380f201cc2f840798b5216ac5f5802b17c62ab4090844e806f099447f8037103616a4039403784fe085c4168b1b010600da039c81b06c607c42274069801a334c06b8c9480a700d400680530bc21774155856f00d2099443c827d029e334c2d08bfe80d300d402985dd0ade17841558cd90d0e296c626867f062d014e38e86d10832305c1f58202806b09340068745081202241f5803508a201a403c805300e61c6438d87130e3a1ac435d86890da2107c23f84c503ee0b640188109013e271c31487350e6615ec0ed407380a600d42eb808900f2003464a85e100f60aac13e4053806a175c03c8089083201cc10b8d0b00a61784155824515c60e0c1fb405389e600d40448079083211e41b7806908a20fac006874508121c64389871d0d621a24368841f083a11f423f84c503ee014c01883bb05f6027c051837109b61cd2039c4f3006a175c2e9808900f2106423c836f00d211441f5800d0e8a102403d871900e61ac4114407b8bc23364155821f05ba198441b40738812106438c87130d621aec344841f083a2d44244847d08fe00c41dd82fb0652135c07283710d16192c322820b04261c943aa8073018501e601a847700f201ec00683fd056e1d4203dc089006a11dc03c877d0f060274034845107d609340068745081210642f088ab0e321c6c38986b10d760314344841d138e036c4f3847d07760bec085807b0c5218e4346834303b60ca203cc08907d601e405dc5790bc101e601a847701120fac00687450812106415588910d9e1b3406286c3008a11fc5c580b9106e3352034c035011216ec03c8483017611dc22b8068817702ec01a845101120fac45581370e6a173439740bb811202cc15b848080f316ec01a845101120fac00687450812106427980a3055602ec23c809d00f2224436786cd018a1b0c022847f171602e4240883718d502ee006874501120fac01a84510b7613cc051840906de01e41fe8a730901028e20485e111561c64389871d0d621a24368841f083a11f423f82d903aa224401882fb02120ca41b8868b0c8a1a840118111074216640cc87fa806b02241f580a30bc200d438e86d11122038c44a80798176173403c878281c7022405185e10e321b6c01a85bf0b76120c2bd81490902038c074822081c7052404480a3006a120c2f084810e321b6c35880e30af61f1407741498112028c2f08035090615ec38c86db0b7609fc423853509ee0584637804501df17943a140e989ee09cc29a85da81c715ec4838b530f29028e04483eb001a1d1415580a30166335462688370172291c34487130d0d02ce00683fc81470aac1f5800d0e8a102405186cd00a61ab4344847f017220dc157873c81470aac0068745104a1b0c2ee847d08fe15bc1ca80b9106e3354669884710f2141c1bd405385560fac44882b7112a02ec229887f008a2e2c3a88b330e4900d604483eb001a1d1420484190bc21c64389871d0d621aec34486d108fe224402980b30c4200d407180a304fe1b1c4d480c51156011444a812f05ae1caa071c4f307d600343a28b15041602ec22989070c2607541b840b380a613cc044800d0e8a178438e86d107d6224438c86bb0d6202cc0518b15016a02ee3978b330ef902d62298a0f06062db2051c7550ea2151405140b3801a1d1404483eb08121784389868908fa0c1438e86d1112211fc38c86b1083209fc42386c7134e26a4062877d09ae22ac20e81d50062)))) (q (q (ReplayFast.packedGroup 6 0xe2c44780bb05061b3c1558245008a0312000c0350062060420c89a9004a30541f5800d0e8a102402580bb11220ae436786cd0dca0314073840b0001012e39f803580420fac0188025001a1d142048419009e00d41b68545182e012c20e8315002201ac35c86bb104a1b3c029406b8832305c60a840903c201f436680e706ca1d0a01ac05f004a00c460a83eb004200343a2840902ca1c6438e86b10d761b4401a847705061d0c2298049954e107c2628071008a04bc058403582ca1c7436887190d76102420c8c1703c200d40fb828b0a6e01241a2404f809e008410c8025006230541f5800d0e8a102420c854912c201ac03c8c1700fe020420f841d008a0c541228ab304922b6400e81ab03a215a41e18b85086a0712040c025001a1ab435886b70e321a1c01a406b918a0082027c0210432013c315804f0b4e169401582e10832003401089610a9208640128031182a0fac3a2807900fe188c150806b078101fe20c8c17050e102415582bf0bc20ee438c87130e3a1ac435d86890da2107c20e847d08fe07dc51189e705f60ec2035c13d00d604b40488c6880f3003401089610a92086401880250e8a0a0c3828045022e0bdc03c84530eca1e543c982f5009901e61438025006230541f5800d0e8a102420f86ad103a1ac435b86890d9a1c64075847d08fe0f3451a89dd0761013e0108219004a00c460a83eb001a1d142048419093216b4027847706da0a0c2c58165183e25342ed8ad70e322da41b98ae90d620e543a18385070e114c1eb82bf0fd9013e00687450812106460b80210096107c022841d062a164c0128031182a0fac00885eb0fe6013c03c8c1b121a104435c86cd00fb106460b84c303ee0fec4408a0e80f3012c20c8c1707d600c4012800d0e8a05944a687190e361c7435d86fb0da200d414582d9144607dc2d88186809f012c20c8c17004a00c460a83eb004200343a284090a6a15142ea8c1f129a170c36686f705160b64511818703ed012e20c8c1707d6207435886cd0e32131445d8c1c807700ec38c882a80773054338874b03161d0c26b821480431ce4027807f004200343a280790076027404082750866230410384090e3219c432584d909b6081c15b8015009617dc03e806880f3013c03f80790062009400687450812020e076873b040e1a744604081804a1cea03ec639094a129c3d7807d03c501e6027807900fe1d1c012800d0e8a1024267857b19d22da203fc0310e92009459e4079804210cc0188025001a1d143a6875b195e1d64026c5cf08121a1c0da857b0a6e054c38c871b104a2da452881450dca1bec0ed8211063a0c9400185f701f608bc35487af0b2a129c1d08372804300c4012800d0e8a10241f58c15009a01e4229807f0e9a1d6c65787590d0e15ec0df85370e321c6c38983730d7600840ed810507ba032c313407f88a6102446087190e261c7435886bb0d121b4420f8907081a2a9c23e847f111e1314309807f0216192c4598993022101fe2298a0f081a264405a4079982a1d943aa83cd05ea22d2026c04d0e85013e0188748809b1ce40128031182a0fac279800d0e8a114c20481e511820adc073871901461ae436686b1016900ee391800d056a1d1201ac2350f2500c60268031083200ec60b83eb004a00343a28409006a150c39d83bd011606d41c68732806b0134018803b07d6009401a81650e3a1b4444a8722806b16842738035011214b2026c03b004a003429f84df009a168406b85ed0069013629f804d0062106401d8c1707d6009400687450812013c18a841d103a1ac4366871900a703640fb404f89be106460b850d047e05bc2ee82890e3a0d1c36881f7112a02dc393404d89e600c420c803b182e0fac00687450e72230415b87190e3a1d0c35886bb0da2028c2dd80b4807700c4008803b009a017c041853f009d01360128031002200ec0298513001a1d142d080790baa14fc2a4894f0832214c204885d064e013438c871b0e3a1c7c35886fb0da2183420e803d05b20a2c2cf82d1026e0c8a03cc5a1004a00c4008803b00a601fc153852b157601e4604404f80fe00c4008803b00a6003402785a101ae110c295404f804a00c4008803b01021d8415e804f07461cf2040c4010e9622ec38e86d1061e1c8a03fc0250062004401d80530bb60a1424387dd004a00c4008803b0bb60a1402f8083074605d439e405389ce137c02f80828077150c0ce4031883200c447c854301520fac018854308ee0094095800d0e8a102401d85c909d613a426f874302ca114c38c87130e3a1ac434486d110fe241c23f8b6d008a0c5405c83fb039e326a01dc03107d6150c012812b11f2014c0068745081200d42d485ab005602041448355018e01fc66a8cd90e861c4c2298689115611fc097803a8103009402980310a8600d42d485ab00560fac47c800d0e8a102445e85cb19aa336459187430e321c4c29784530d761a241a388ab087611fc0978071007702e403b4035882614b459185ca8063014c018853f0baa00d42d084e71812013425080810e3900c60298025001a00c42d084e7181214ac2968a8900760a9c47f8a7506a100ee20982e88063017c0298419007600c43d881af010500c60128419082600c426f89a311860e0419b403b80a6009420c85a90b5600ac01d812f0232027c1f589a90062) (q (ReplayFast.packedGroup 6 0x11c41f580698e861ce420782fd00e901260118611009201642e48ab10fad01664ae8c5d0551012601186110092016402dc95d00720aa202cc0590092008c2e482190fae15b4184842908ea071c4fb826680b3008c561805b0939012602c804900b70f541e385688093008c02c8ac300910166215842f08e2069c501404980923294577849d085d0126270849d0091008e011829d11420a6c4ae80390c56048c3e68049001631743fa849d074a2eb42b44049885610bc2388a0280472284011895d053213b4024856d05c21f32024c023075e1fd2011cca509ce21343eb8023001a0b2400282e105be00ac2f6873b00920114634805b002a203c3aa840506d20d2c3924049899a1cec64d80710092305404c84750f4e0c5446a875b075a1d62024c3ab044500ce018809908ea0f2c02a403188ce0bba011c21912ba228464c88c50586326c09380230f9a00c40d58291156500c61e98569175a0afa011c56307a60afc1e383c5085d0016006800500460b7410f82530062040c0248b1b105a025415481ef031e1f741ba403185ba087c52d883701ee025413881ef031e1f740db400580460b741298031117a00cc024883701be03dc002404982060b1a019c2dd043e2c6c024882c8063248c27781b31021008e16e821f00b200c40f4892319c206cc3e680f5182220b413780228063005c10f805912ba0b742e580550fba18ac67282eb006223b4217847100662bc40c7893b0325016616e8017043e01642e5806900d6318c1858ad480d701ac5e28aaf0616029a035c2a9033e0dd4486841280d3005c10f82dd105a09ac14085d70061016616e821f117a01641388185125221cc07a80df0009016616e8017043e01245958b1b05020bac02c88ed011d01662d68129030501260aa80491251015623a814c80a70f1c4a2404f8852066c217404d88ca285a023c31b008d012e18d82328093101c1544047885210ac19a8cb48077169c47f403582e62782018c2eb085610b41e8849d01ee1f92012c33b06660ce4006803f09c2172c1ed8058804706cc491893b022500863d4884c802f00043a0400f884e1d1a000c001006a003c00b84a1086600840188025001a1d1420c8023007e138446282250b962b3c01d85d3088d00ee55b830706f500d63a5805f001e00c42b980350f0606041a640359a1a003e010800108d6005c2508921001a1d1425384a50062009400785e10e321b9401a836d0a8a00441fc83470c56017c3a587490ae610240fd839d09ae1cec2e78b690a3e08440bf4035801a1d14000843300620094011c0350e8d003e0108017094200042358921001a1d1425384a50062009420482ab055e0aec15c873d173600ec02386870b621c6438d871f0d621bec306802308c212f4520800f0e45008e2bd841f130e011430b8a15048a008c2dc85b704e612fc0f382f2808f00c40108001002e1284157873d08d624841558b9b0e8e00ee235836d039a151400883f906ae00ac120808d07bd005e00b84610042009400687450812225436786cd0daa1b4435888250d86183420f841d008e1cea00bc723000210cc0188025001a1d1400b80358e7600d43a4400f850611bc2c9815f001d005e3a3802100020a0c237801704320db408a81cd0026006c53b811702de090c1558068806b133c0264017804208ac00687450e7a00d422f8461002e15ec2c185811056102438c87130d621a2423e847f14020304300861b0c661a3c02a82b10841005e01a84610e4600343a2873d08121774389868908fe02fc0608a010e361bec38c86b106e600d4230845f0002008411587b10a6a00ec0258017009228542dc404b80760eec1ff84211a0616e402a81dd0c62189a01dc3d907c2340a00bc02100021ec429a8283001a1d142ee871b0dde1c64358822b0062102400b842100aa18b4319862f004618040fe82b3122e00ec12e8782809300d4260800d0e8a10241b983d907fe1cf42ee87130d1211fc05f80c114021184024861712f61a8453d8a5105f60e842cc8994809300343a285dd0e321b6c38f860d0d620004010822b0062009420482b3009218b402a842105f6012c4098a1510c20bc2025c1c102c6245c2fd800f0d4a15241d0404994f6294427b82fb02c617ca01dca1d0e8d00d639e8001004208ac0068745081200d444884c305b20ffc01d87190e361c4c35886ef0d12107423e847f14020bec06080bf002e15ec025800f0a920e8402486a880971024389868908fe030423e87190d62107417d8a0100961f1c30b84d50d4226541d0404b88121c4c344847d0e321ac420e82fb0566012435483a107322a5a024c6350385005e17d832906e21a2c34886a10046005c1d08599032a160c08d403b90561cf201ac4090d9e1b3435888250d8610742ee8cd3192a11f418a856f072a0dea000c3eb00021cf420c8049182e00d40fb88a7105500d620c8049182e012c0068745004a00c401083eb00021cf460a822b006a00ec2a2803f09c208742014049809600343a28025006200841f58001182a10241418477143a32543a187190e3a114c35886bb0da20122025c025006200841f580010e7a3054115874300961e0c15780ba8097219c10a4035809600d439a81470f3d012e3b481470e4d00d610681bf0e8d000601a802104320fac0188025001a106400087950f06) (ReplayFast.packedGroup 6 0x5c23388230a8e05b4465400f849a003c0048742801f1cfc02f80050e7a1d2c0c084010ae60fc2005c5cf0fdd002600284670012138401f80250b961c84216850f02a201040d282368013151c411816b00420a145fd82c2800b005c005801d149a003c00e85b10016017c00c84190016003c00e88f1000a002460a873b07d61d0c3a580e10766103c343871506e606f438d87130dee0e6c1ce8a51041e1bbc0ed868903210076007874900121d0c0068745002e1d1c00483eb000a1cec09c83b70039007e2388545071d0076004800f0e7e1c8c2a280aa8033003c3a4400980121d1c005800f0012307c00b85b1129a1c5437b800d08ce017c002873b0bba1c6436d84f5062a2b542168253008a005400e83ab0fea1ce400682190b96075c0ae8018803b16c403d40198552037c564400980021d04233801900120ccc4ed8721003e009c216801d00d2068200fc46700320ccc216872109c632640e340199836008c3eb8467001600d4634842b003e006408181f4803f00d46348031003e13e401a8c6908ce10b458e87d7000a0de41428822806b008c3eb8467001e203c2258c9b07e6319c65983670a8a00344ef8253093a01a401a402388ce003c60d8039178a01340ad400f801e15bc01184df002e017419e403b89be03f414983a70319008e007800b1299003e007806f002d003e00687450076008c00580050e761d0c2ee85d1081e1c6439c8207001e192a01dc0170016017c2ee871b0df606b4014c22d0711008e00280170136004410c800d0e8a00ec011800b000a1cec1f580290ae60d143cb403b801600343a28005002e026c39d80bd023a2534014c7150d721c8c0838742804707242e580f10043119c018842d067e0c1c0ac401b8986131420080d48017005c00d88a10042002c04b87cc80170084011895d09da0a7c005856b061200a456189f4805300844ae829f09da002c2b583090752003410c849d009d002e011802112ba0a7c0058ac307aa009e006849c8017257410c8021001610bc21480f30335002e2b7895d065a0ccc18380270856011410c80210172002c002873b07d600343a285dd0e261a2423f801506d1009e4ae800b0036164c002847507d61cec2e98b270e86177439f874906b61c62010c01b004600ec4ae82190042155c15281d31382009c19883330b21009e217842901fe066a010c023003600ec4ae8021008e00a42168027085d00a61988055003d009e238800d0016257400d8423093a0ea401483f5004d011e4508023003600ec006802112ba08642768593000a1cec02281c708ea011c2e880490356158400f833100521f641a385a1002a1d64458875a809313b4152856b10220c2421440478016257410c8755000a005439d40218046006c01d84ed00160014010806301f20c4401540278b420daa010c023003600ec01083090ac22b0c21740218046006c01d895d0432002c002873b001a1d14010847108ea02842d28c1506d60fac4d08739008e1d0a010c023003600ec006872100420c541968026805701dc3e6402792ba08643a2800b0036164c05080a50e32217436d80a50e361c7437d86d1004e29042bd8b5307c5009e3c98a7d0f01002e00d80231142009c0158049001600ea024c4670e4213b41848307198a01b2015c0271142006c0118049003e00c402c802b00771f5c2af8ca48057009c024801f0062006c4ae84ed06620ea410c835d198a071c01580870076203a02cc03912ba13b41d48cf28093009c4508467004606ac024842911da016c02ac5c90fae0c2465340498046009c0d5801d0092067c3eb87c9093901260118467004e01240d5801d11420a5402c849c809306ac15082a50b921f5c65387c9061a0d3a013c4670036008c2a980690aae15543e785cb193232941528027003e29940248055005210b41a9836102d627da02ac467060e111c24282528093119c21483070076111a013c01915860caa00dc023000a184402481ab0362009c2e487d70036119c02a856f00d2007c390832d06660c1c225844702520c542ee82570e921c643a38497099e313a034c3d5068101562b287ad07521c8400f401b8092009c3eb82190b92008c308800d0356006c2b287ad0fb20ea4186801f0e4211c423a83eb0e8a001439d85d312a61d0c39c8c15008f103c173838a8037009c3eb8047060e012402a82190b92008c30881ab000a01ac217842908e211d41b581c7003601a42c8406b804e1f5c02383070092015410c85c90046184400681ab000a00cc238836b09f601a62e981ec80ab008c02383f30be1011e024855b004e1f5c2e489a10e22033a019c429128a0f541e38564804f008c3088049035625742e5862b00d20a8c0138033046610a4023893b15e100ce011861112ba01a4019806b193500ce23380230c2200144ae802700aa026409485f0804f008c03482a30c22257402481ab0206007c0138033193600c406985f08067008c034895d00d5009e0118611009206ac03482a30206007c4ae8005004e00cc035c2c303d500ce0198c9a80d3012400280230c22172c27384cd0c562574006874503561cec0058039052e007c5598031182a01ac1e883eb085a1144238847500d101ae01186110b96139c002895d007201240d5800b003e00c460a862b052e2acc266800d0e8a1cec02a842b08a2))) (q (ReplayFast.packedGroup 5 0x192c26c84db0bf617dc12e87b51626186a005c0030e71002600187390e860fa40088007000a1cf40068745004a103c00f87490e461d1c2e6813708b6133c4f4846c800f000c002873d001a1d1400381df017a0fac38787430e26103c3448a0100061ce4001800519aa1cf4387871f0c1a1d1c38e86d1092a082411087230926059c22d82cd0261001e002873d001a1d1400180070a7e1c3c3a1871d0da229f439f400780a2001c3a184590015001e00180050e7a0fac00d86cd13da1ce2001c013004e1d240068745004e00040018741000e000c013800900321d0a004c00308660022005c45b0e55001e0068745000a1cf439d800f08660fa41db83b48007000c01c827f0d92005a001c003004e1d22001c00d0e8a00040138007183e001423d80030e8211c44238535129a02cc2f187190db61d1c27b84f502c20c5443c894b1289000e002873d0e7608340138007183e0dbc4a787470e461d2c165805f0b6215c4005817d047206f420a8417000608bc34886d90dd613d452c87fc800f005c0198027000e004c008802b003e00143df402b800e010c0158033800e010c0138ce48057004c003847100562b3c490835306ee2062015c00708e22584025895d058600ac0068252805700145d48ab280130fac1db873e800f004c01380050e7a00343a2800704fe00241da874307d629f4207845901921b3a003c027000e00cc233802a8067176c2a3800d000a018427085070c4a014c214402b8026009c22885d300560184270816f02e214241f6825080570fac002802a800f00140098027000e114423385d307d6100c015cc950e3a1b4400d4007801a004c0138005006a04f4033803710f2090c00485c9159e0c44003802b15de00ca01bc067001a00144a5823b058a257437981cb0226319a01ac261006e092a009c017012600d40094037929609b201ac06508ea0a0c0928093000a0bfc1c28a63048e2eac2184027804e1d0c01a803d0a7e004c01f828d034600da01fc0350026000401c80930e8100f601e87b104fe208c01b403d8f6200e64a7873b000a106a01ac8f9023a23e40008027000a1cf43c3872f0e0209cc13f84af0e75009e00b800d0072009c2e880350e7500e6042809a804f0e5c01a802713861cea013c027006b085c0fc81a2804f1d1455386c10cee001439e873b129e21ea012c7490e8600343a2873f0946103c22c84010fb60332011c273092a052c080854702490076009801d023e00860108738803b0404429801c8043001439e8467027e06044f686f7004200940cb803c8043001439e805f15c2109200ec01902021ce40068745000a123c39e401984fe) (q (ReplayFast.packedGroup 4 0x962007c0050e7a27b4341400b8e9200260018007000a1cf4000800d0e8a005c20c873b0a26173c39c874307d6103c27f83b70012020c39f4007802e000439d800b000e10cc289800e8017002c00884f30866004e002873d00021cec13a82ad0596000c47b89ed095e086c3378683002a088451e81331506050c0a0816901a2193431b8a1e8023002c0018005000223dc39d873d055a09d43a38013046201140084013800a1cf43338719049d004623380070002000c0028223006210b4479833e8013000439d85cf000616bc002873d059623dc66a85e10e72235410d80150e3200bc09a87470cce04ec20a8056800f000c000873b002e00a42d7800508d623dc01c873919aa2a2c08780450e921d1c21685b1099e2f4a000c001000e00240f9807280131d240048513002616ec001874100321254003846b0006006400881770006001439e87470a6e15ec5288315085a011416040098e82000c2898009000a335400384670bc21c6437280130756206c00c8747099e14dc52883150e4210b416d82d5148a1bf41a381ba8033001c028811f06fe2152009c0070006008c00e4009800e000c0a5801102ee0082003c017000e0024028800d0e8a1d241f58743000a1cf441587130d121c6c37d87190a6a103c2e68a0108fe02fc060800b0412) (ReplayFast.packedGroup 2 0x17000e0004001800d0e8a0024005800509e602f429f84df052600b4199803b0ade1c54366873f14fa004c3aa400580061ce40018007000a1cf4000800d0e7616bc165874511ee0ab400782cf05da1d0c1f58747040207fc2e8840f0af623245fb837309aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1820341 : (runProg 6 (evenMask 217) (s1820341,get4 s1820341 0) p1820341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h20 h46 h58 h60 h61 h63 h64 h84 h105 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have u127 := (R (R (R Z4047 u20 20) u63 63) u84 84)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u32 := (R (R (R Z4035 u20 20) u84 84) u96 96)
  have u48 := (R (R (R Z4040 u20 20) u84 84) u112 112)
  have u56 := (R (R (R Z4044 u20 20) u84 84) u120 120)
  have u62 := (R (R (R Z4046 u20 20) u84 84) u126 126)
  have good : Claims4 f s1820341 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u56 (R u32 Z1178 32) 56),(R u56 (R u48 Z2028 48) 56),Z3327⟩,⟨Z503,(R u124 Z1411 124),(R (R Z2301 u46 46) u61 61),Z3614⟩,⟨(R u70 Z677 70),(R u1 Z1653 1),Z2573,Z3835⟩,⟨(R (R Z919 u3 3) u20 20),Z1837,(R u62 (R u56 Z2767 56) 62),Z4106⟩⟩,⟨⟨(R u7 Z297 7),(R u121 Z1257 121),(R (R Z2142 u46 46) u58 58),Z3380⟩,⟨Z550,(R Z1476 u125 125),Z2382,Z3661⟩,⟨(R u71 Z723 71),Z1705,Z2621,Z3881⟩,⟨(R Z1027 u5 5),(R Z1875 u5 5),(R u127 Z2843 127),Z4148⟩⟩,⟨⟨(R u65 Z411 65),Z1312,Z2195,Z3433⟩,⟨Z599,(R (R Z1529 u96 96) u126 126),(R u48 Z2453 48),Z3724⟩,⟨(R u1 Z795 1),(R Z1743 u66 66),Z2676,(R (R Z4037 u20 20) u84 84)⟩,⟨(R u6 Z1069 6),(R Z1926 u46 46),(R u57 Z2926 57),(R u6 Z1069 6)⟩⟩,⟨⟨Z459,Z1354,(R u48 Z2236 48),Z3525⟩,⟨Z633,(R u127 Z1576 127),(R u121 Z2519 121),Z3784⟩,⟨Z845,Z1786,Z2742,Z4065⟩,⟨(R u7 Z1124 7),(R u7 Z1974 7),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1223 57),(R u57 Z2070 57),Z3335⟩,⟨Z510,(R Z1450 u61 61),Z2317,Z3620⟩,⟨(R u7 Z688 7),(R u65 Z1673 65),(R Z2588 u122 122),Z3841⟩,⟨Z939,Z1846,Z2786,Z4114⟩⟩,⟨⟨(R u71 Z313 71),Z1263,(R (R Z2164 u105 105) u122 122),Z3386⟩,⟨Z561,(R Z1480 u125 125),(R u48 Z2387 48),Z3670⟩,⟨(R u71 Z730 71),(R Z1716 u2 2),Z2639,Z4018⟩,⟨Z1037,Z1884,(R u127 Z2849 127),Z1037⟩⟩,⟨⟨Z428,(R Z1320 u122 122),(R (R Z2219 u105 105) u123 123),Z3446⟩,⟨Z610,Z1534,(R (R u48 Z2460 48) u64 64),Z3756⟩,⟨(R u1 Z806 1),Z1754,Z2700,(R (R Z4042 u20 20) u84 84)⟩,⟨(R u70 Z1089 70),(R u70 Z1941 70),(R u121 Z2943 121),(R u70 Z1089 70)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1370 u123 123),Z2253,Z3568⟩,⟨(R u6 Z644 6),(R u32 Z1589 32),(R u121 Z2528 121),Z3801⟩,⟨(R (R Z868 u2 2) u20 20),(R Z1796 u67 67),(R Z2750 u125 125),Z4070⟩,⟨Z1132,(R u71 Z1991 71),(R u128 (R u127 Z3245 127) 128),Z1132⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R u57 Z1232 57),(R u57 Z2078 57),Z3351⟩,⟨Z519,Z1456,(R (R Z2327 u105 105) u125 125),Z3641⟩,⟨(R u7 Z701 7),(R u65 Z1685 65),(R Z2593 u122 122),Z3868⟩,⟨(R (R Z949 u67 67) u84 84),Z1850,(R (R Z2805 u120 120) u126 126),Z4123⟩⟩,⟨⟨(R u1 Z373 1),(R Z1292 u58 58),(R Z2169 u122 122),Z3415⟩,⟨Z576,(R u62 Z1488 62),(R u127 Z2420 127),Z3710⟩,⟨(R u48 Z746 48),Z1724,(R Z2645 u123 123),Z4023⟩,⟨Z1045,Z1892,(R u56 Z2863 56),Z1045⟩⟩,⟨⟨Z437,Z1343,Z2223,Z3498⟩,⟨Z618,(R u32 Z1539 32),(R u57 Z2493 57),Z3762⟩,⟨(R u65 Z826 65),(R Z1769 u3 3),(R Z2722 u61 61),Z4051⟩,⟨(R u70 Z1102 70),(R u70 Z1949 70),(R u57 Z3015 57),(R u70 Z1102 70)⟩⟩,⟨⟨Z474,(R Z1374 u123 123),(R u124 Z2263 124),Z3575⟩,⟨(R u70 Z661 70),(R (R u32 Z1611 32) u64 64),Z2537,Z3823⟩,⟨Z889,Z1800,(R u56 Z2754 56),Z4079⟩,⟨(R u71 Z1150 71),(R u71 Z2000 71),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z1249 121),Z2117,Z3373⟩,⟨(R Z525 u67 67),Z1465,(R (R Z2376 u112 112) u126 126),Z3653⟩,⟨(R u71 Z714 71),Z1695,Z2616,Z3876⟩,⟨Z1015,Z1860,(R u56 Z2810 56),Z4133⟩⟩,⟨⟨(R u65 Z399 65),Z1300,Z2191,Z3424⟩,⟨Z580,(R u62 (R u32 Z1496 32) 62),(R u127 Z2427 127),Z3718⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1733,Z2650,(R (R Z4032 u20 20) u84 84)⟩,⟨(R Z1056 u69 69),Z1905,(R (R u56 Z2885 56) u64 64),(R Z1056 u69 69)⟩⟩,⟨⟨Z450,Z1348,(R u48 Z2228 48),Z3519⟩,⟨(R Z627 u69 69),Z1571,(R u57 Z2502 57),Z3776⟩,⟨(R u65 Z834 65),Z1778,Z2732,Z4056⟩,⟨(R u7 Z1113 7),(R u7 Z1962 7),(R u124 Z3098 124),(R u7 Z1113 7)⟩⟩,⟨⟨Z493,(R u32 Z1381 32),(R Z2271 u112 112),Z3589⟩,⟨(R u70 Z670 70),(R u1 Z1644 1),(R Z2567 u58 58),Z3828⟩,⟨Z898,Z1828,Z2759,Z4085⟩,⟨(R u71 Z1156 71),Z2005,Z3320,(R u71 Z1156 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3328⟩,⟨Z504,(R u124 Z1417 124),Z2304,Z3615⟩,⟨(R u70 Z679 70),(R u1 Z1656 1),Z2579,Z3837⟩,⟨(R (R Z921 u3 3) u20 20),Z1839,(R u62 (R u56 Z2768 56) 62),Z4107⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z1258 121),Z2154,Z3382⟩,⟨Z552,(R Z1477 u125 125),(R u48 Z2383 48),Z3663⟩,⟨(R u71 Z726 71),Z1707,Z2624,(R (R Z4015 u20 20) u84 84)⟩,⟨Z1032,Z1880,Z2844,Z4153⟩⟩,⟨⟨(R Z417 u105 105),(R Z1317 u122 122),Z2201,Z3434⟩,⟨(R Z601 u5 5),(R (R Z1530 u96 96) u126 126),(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3733⟩,⟨(R u1 Z798 1),(R Z1744 u66 66),(R u124 Z2681 124),(R (R Z4038 u20 20) u84 84)⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),(R u57 Z2927 57),(R u6 Z1073 6)⟩⟩,⟨⟨Z460,Z1356,(R u48 Z2241 48),Z3540⟩,⟨(R u6 Z635 6),(R u127 Z1578 127),(R u121 Z2522 121),Z3786⟩,⟨Z852,Z1789,Z2745,Z4066⟩,⟨(R u7 Z1127 7),(R u7 Z1976 7),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z1225 57),(R u57 Z2072 57),Z3337⟩,⟨Z512,(R Z1451 u61 61),(R (R Z2323 u105 105) u125 125),Z3632⟩,⟨(R u7 Z691 7),(R u65 Z1676 65),(R Z2589 u122 122),Z3854⟩,⟨Z942,Z1847,(R (R Z2800 u120 120) u126 126),Z4116⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1269,(R (R Z2166 u105 105) u122 122),Z3390⟩,⟨Z567,Z1481,(R u48 Z2389 48),Z3675⟩,⟨(R u71 Z732 71),Z1720,(R Z2641 u123 123),Z4020⟩,⟨Z1039,Z1886,(R u127 Z2850 127),Z1039⟩⟩,⟨⟨Z431,(R Z1321 u122 122),(R (R Z2220 u105 105) u123 123),Z3456⟩,⟨Z612,(R u32 Z1535 32),(R (R u48 (R Z2461 u46 46) 48) u64 64),Z3758⟩,⟨(R u1 Z809 1),Z1760,Z2712,(R (R Z4043 u20 20) u84 84)⟩,⟨(R u70 Z1091 70),(R u70 Z1944 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u70 Z1091 70)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1371 u123 123),(R u124 Z2257 124),Z3569⟩,⟨(R u6 Z647 6),(R u32 Z1595 32),(R u121 Z2529 121),Z3803⟩,⟨Z876,(R Z1797 u67 67),(R Z2751 u125 125),Z4071⟩,⟨(R u71 Z1142 71),(R u71 Z1993 71),(R u128 (R u127 Z3246 127) 128),(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u57 Z1234 57),(R u57 Z2080 57),Z3352⟩,⟨(R Z521 u67 67),Z1457,(R (R Z2328 u105 105) u125 125),Z3642⟩,⟨(R u7 Z703 7),(R Z1687 u105 105),Z2594,Z3873⟩,⟨Z1004,Z1851,Z2806,Z4125⟩⟩,⟨⟨(R u1 Z379 1),(R Z1294 u58 58),Z2170,Z3417⟩,⟨Z577,(R u62 Z1490 62),(R u127 Z2422 127),Z3712⟩,⟨(R u48 (R u32 Z749 32) 48),Z1727,(R Z2646 u123 123),Z4025⟩,⟨Z1048,Z1895,(R u56 Z2869 56),Z1048⟩⟩,⟨⟨Z440,Z1344,(R u48 Z2224 48),Z3500⟩,⟨Z619,(R u32 Z1540 32),(R u57 Z2496 57),Z3763⟩,⟨(R u65 Z828 65),Z1774,Z2727,Z4052⟩,⟨(R u70 Z1103 70),(R u70 Z1950 70),(R u128 (R u124 Z3095 124) 128),(R u70 Z1103 70)⟩⟩,⟨⟨Z481,Z1375,Z2264,Z3577⟩,⟨(R u70 Z664 70),(R (R u32 Z1612 32) u64 64),Z2541,Z3825⟩,⟨(R (R Z892 u66 66) u84 84),Z1820,(R u62 (R u56 Z2755 56) 62),Z4080⟩,⟨(R u71 Z1152 71),(R u71 Z2002 71),Z3317,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z1251 121),Z2126,Z3375⟩,⟨(R Z526 u67 67),Z1466,(R (R Z2378 u112 112) u126 126),Z3654⟩,⟨(R u71 Z717 71),Z1698,Z2618,Z3877⟩,⟨Z1019,Z1866,(R u56 Z2812 56),Z4134⟩⟩,⟨⟨(R u65 Z402 65),Z1301,Z2192,Z3425⟩,⟨Z587,(R u62 (R u32 Z1497 32) 62),(R Z2430 u112 112),Z3719⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1736,(R u56 Z2653 56),(R (R Z4033 u20 20) u84 84)⟩,⟨Z1057,(R u6 Z1912 6),(R u57 Z2920 57),Z1057⟩⟩,⟨⟨Z451,Z1350,(R u48 Z2230 48),Z3521⟩,⟨(R Z628 u69 69),Z1572,(R u57 Z2503 57),Z3778⟩,⟨(R u65 Z835 65),Z1780,Z2736,Z4057⟩,⟨(R u7 Z1116 7),(R u7 Z1965 7),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u7 Z1116 7)⟩⟩,⟨⟨(R Z495 u3 3),(R u32 Z1387 32),Z2276,Z3591⟩,⟨(R u70 Z673 70),(R u1 Z1647 1),Z2568,Z3829⟩,⟨Z911,Z1829,(R u62 (R u56 Z2764 56) 62),Z4102⟩,⟨Z1163,Z2011,Z3321,Z1163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1216,(R (R (R Z2063 u72 72) u112 112) u120 120),Z3331⟩,⟨Z506,(R (R Z1422 u84 84) u96 96),Z2306,Z3616⟩,⟨Z682,(R u1 Z1659 1),Z2580,Z3839⟩,⟨Z935,Z1841,(R u62 Z2770 62),Z4108⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1260 121),Z2156,Z3384⟩,⟨Z556,(R Z1478 u125 125),(R u48 Z2384 48),Z3665⟩,⟨(R u71 Z727 71),Z1710,Z2627,Z4016⟩,⟨Z1034,Z1881,(R u127 Z2846 127),Z1034⟩⟩,⟨⟨Z421,(R Z1318 u122 122),Z2214,Z3441⟩,⟨(R Z602 u5 5),(R (R Z1531 u96 96) u126 126),(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3735⟩,⟨(R u1 Z800 1),(R Z1745 u66 66),(R u124 Z2687 124),(R (R Z4039 u20 20) u84 84)⟩,⟨(R u6 Z1074 6),(R u70 Z1938 70),(R u57 Z2928 57),(R u6 Z1074 6)⟩⟩,⟨⟨Z463,Z1360,Z2251,Z3564⟩,⟨(R u6 Z638 6),(R u127 Z1579 127),(R u121 Z2523 121),Z3787⟩,⟨Z854,(R Z1794 u67 67),(R Z2747 u125 125),Z4067⟩,⟨(R u7 Z1129 7),(R u7 Z1978 7),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R u57 Z1229 57),(R u57 Z2074 57),Z3339⟩,⟨Z513,(R Z1453 u61 61),(R (R Z2325 u105 105) u125 125),Z3633⟩,⟨(R u7 Z697 7),(R u65 Z1679 65),(R Z2591 u122 122),Z3861⟩,⟨(R (R Z945 u67 67) u84 84),Z1848,(R (R Z2801 u120 120) u126 126),Z4117⟩⟩,⟨⟨Z368,Z1277,(R (R Z2167 u105 105) u122 122),Z3412⟩,⟨Z574,(R u32 Z1482 32),Z2395,Z3707⟩,⟨Z735,Z1721,(R Z2642 u123 123),Z4021⟩,⟨Z1041,Z1889,(R Z2855 u120 120),Z1041⟩⟩,⟨⟨Z433,Z1322,(R Z2221 u123 123),Z3488⟩,⟨Z613,(R u32 Z1536 32),Z2488,Z3759⟩,⟨(R u65 Z821 65),Z1763,Z2716,Z4048⟩,⟨(R u70 Z1093 70),(R u70 Z1946 70),(R u57 Z3013 57),(R u70 Z1093 70)⟩⟩,⟨⟨(R Z471 u66 66),(R Z1372 u123 123),Z2258,Z3572⟩,⟨(R u6 Z650 6),(R (R u32 Z1609 32) u64 64),(R u121 Z2531 121),Z3805⟩,⟨Z878,(R Z1798 u67 67),(R Z2752 u125 125),Z4072⟩,⟨(R u71 Z1146 71),(R u71 Z1997 71),(R u128 (R u127 Z3247 127) 128),(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z1235 57),(R u57 Z2081 57),Z3353⟩,⟨(R Z522 u67 67),Z1460,Z2360,Z3644⟩,⟨(R u7 Z704 7),Z1693,Z2598,Z3874⟩,⟨Z1008,Z1852,(R u56 Z2807 56),Z4126⟩⟩,⟨⟨(R u1 Z385 1),Z1297,Z2172,Z3420⟩,⟨Z578,(R u62 Z1491 62),(R u127 Z2424 127),Z3713⟩,⟨(R u48 (R u32 Z755 32) 48),Z1730,Z2647,Z4026⟩,⟨(R Z1051 u69 69),(R Z1900 u69 69),(R (R u56 Z2880 56) u64 64),(R Z1051 u69 69)⟩⟩,⟨⟨(R Z442 u2 2),Z1345,Z2225,Z3505⟩,⟨Z622,Z1545,(R u57 Z2497 57),Z3764⟩,⟨(R u65 Z830 65),Z1775,Z2729,Z4053⟩,⟨Z1105,(R u70 Z1951 70),(R u128 (R u124 Z3096 124) 128),Z1105⟩⟩,⟨⟨Z484,(R u32 Z1376 32),(R u124 Z2265 124),Z3578⟩,⟨(R u70 Z667 70),(R (R u32 Z1613 32) u64 64),(R Z2562 u58 58),Z3826⟩,⟨(R (R Z894 u66 66) u84 84),Z1824,(R u56 Z2757 56),Z4083⟩,⟨(R u71 Z1153 71),(R u71 Z2003 71),Z3318,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z1252 121),(R (R Z2138 u46 46) u58 58),Z3376⟩,⟨Z527,Z1468,(R (R Z2379 u112 112) u126 126),Z3656⟩,⟨(R u71 Z720 71),Z1701,Z2619,Z3878⟩,⟨Z1022,Z1869,(R u56 Z2813 56),Z4135⟩⟩,⟨⟨(R u65 Z405 65),Z1303,Z2193,Z3427⟩,⟨Z590,Z1512,(R u48 Z2440 48),Z3721⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1741 u66 66),(R u56 Z2659 56),(R (R Z4034 u20 20) u84 84)⟩,⟨(R u6 Z1060 6),(R u6 Z1918 6),(R u57 Z2921 57),(R u6 Z1060 6)⟩⟩,⟨⟨Z454,Z1351,Z2232,Z3522⟩,⟨(R Z631 u69 69),(R u127 Z1573 127),(R u57 Z2506 57),Z3780⟩,⟨(R u65 Z837 65),Z1783,Z2738,Z4058⟩,⟨(R u7 Z1120 7),(R u7 Z1971 7),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R u7 Z1120 7)⟩⟩,⟨⟨(R Z496 u3 3),Z1404,(R (R Z2297 u46 46) u61 61),Z3596⟩,⟨(R u70 Z674 70),(R u1 Z1649 1),Z2570,Z3830⟩,⟨Z913,Z1833,(R u56 Z2765 56),Z4103⟩,⟨(R u56 Z1167 56),(R u56 (R u48 Z2019 48) 56),Z3323,(R u56 Z1167 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z1220 57),(R u57 Z2067 57),Z3333⟩,⟨Z507,Z1428,Z2311,Z3619⟩,⟨Z686,(R u65 Z1670 65),Z2583,Z3840⟩,⟨Z937,Z1844,Z2785,Z4113⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z1261 121),Z2161,Z3385⟩,⟨Z557,(R Z1479 u125 125),(R u48 Z2386 48),Z3666⟩,⟨(R u71 Z729 71),(R Z1715 u2 2),Z2636,Z4017⟩,⟨Z1035,Z1883,(R u127 Z2847 127),Z1035⟩⟩,⟨⟨Z425,(R Z1319 u122 122),(R (R Z2217 u105 105) u123 123),Z3445⟩,⟨Z609,(R (R Z1533 u96 96) u126 126),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3739⟩,⟨(R u1 Z804 1),Z1746,(R (R Z2696 u84 84) u120 120),(R (R Z4041 u20 20) u84 84)⟩,⟨(R u6 Z1077 6),(R u70 Z1940 70),(R (R (R u57 Z2929 57) u58 58) u61 61),(R u6 Z1077 6)⟩⟩,⟨⟨Z466,Z1365,(R u124 Z2252 124),Z3566⟩,⟨(R u6 Z641 6),(R Z1581 u96 96),(R u121 Z2525 121),Z3789⟩,⟨Z863,(R Z1795 u67 67),(R Z2748 u125 125),Z4068⟩,⟨(R u7 Z1130 7),(R u71 Z1988 71),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R u57 Z1231 57),(R u57 Z2076 57),Z3341⟩,⟨Z516,Z1455,(R Z2326 u125 125),Z3635⟩,⟨(R u7 Z700 7),(R u65 Z1682 65),(R Z2592 u122 122),Z3866⟩,⟨(R (R Z947 u67 67) u84 84),Z1849,(R (R Z2803 u120 120) u126 126),Z4118⟩⟩,⟨⟨(R u1 Z370 1),(R Z1291 u58 58),(R (R Z2168 u105 105) u122 122),Z3413⟩,⟨Z575,(R u62 (R u32 Z1485 32) 62),Z2419,Z3708⟩,⟨Z739,Z1722,(R Z2644 u123 123),Z4022⟩,⟨Z1043,Z1890,(R u56 Z2862 56),Z1043⟩⟩,⟨⟨Z434,Z1336,(R (R Z2222 u105 105) u123 123),Z3491⟩,⟨Z616,(R u32 Z1537 32),(R u57 Z2490 57),Z3760⟩,⟨(R u65 Z824 65),(R Z1768 u3 3),(R Z2721 u61 61),Z4049⟩,⟨(R u70 Z1100 70),(R u70 Z1947 70),(R u57 Z3014 57),(R u70 Z1100 70)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1373 u123 123),(R u124 Z2259 124),Z3574⟩,⟨(R Z656 u46 46),(R (R u32 Z1610 32) u64 64),(R u121 Z2532 121),Z3806⟩,⟨Z880,Z1799,Z2753,Z4078⟩,⟨(R u71 Z1148 71),(R u71 Z1999 71),(R u127 Z3257 127),(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u121 Z1246 121),(R u57 Z2083 57),Z3372⟩,⟨(R Z524 u67 67),Z1462,Z2362,Z3651⟩,⟨(R u7 Z706 7),Z1694,Z2615,Z3875⟩,⟨Z1013,Z1854,(R u56 Z2809 56),Z4127⟩⟩,⟨⟨(R u65 Z396 65),Z1298,Z2181,Z3422⟩,⟨Z579,(R u62 (R u32 Z1494 32) 62),(R u127 Z2425 127),Z3716⟩,⟨(R u48 (R u32 Z758 32) 48),Z1731,(R u56 Z2648 56),Z4027⟩,⟨(R Z1053 u69 69),(R Z1901 u69 69),(R (R u56 Z2881 56) u64 64),(R Z1053 u69 69)⟩⟩,⟨⟨(R Z443 u2 2),Z1346,Z2227,Z3517⟩,⟨Z625,Z1546,(R u57 Z2499 57),Z3775⟩,⟨(R u65 Z832 65),Z1777,Z2730,Z4054⟩,⟨Z1110,Z1952,(R u128 (R u124 Z3097 124) 128),Z1110⟩⟩,⟨⟨Z490,Z1378,(R u124 Z2269 124),Z3579⟩,⟨(R u70 Z668 70),Z1640,(R Z2563 u58 58),Z3827⟩,⟨(R (R Z895 u66 66) u84 84),Z1827,(R u62 Z2758 62),Z4084⟩,⟨(R u71 Z1155 71),(R u71 Z2004 71),Z3319,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z1255 121),(R (R Z2140 u46 46) u58 58),Z3378⟩,⟨Z528,Z1471,(R (R Z2381 u112 112) u126 126),Z3660⟩,⟨(R u71 Z721 71),Z1704,Z2620,Z3879⟩,⟨(R Z1025 u5 5),(R Z1874 u5 5),(R Z2832 u63 63),Z4147⟩⟩,⟨⟨(R u65 Z408 65),Z1307,Z2194,Z3432⟩,⟨Z596,Z1513,(R u48 Z2444 48),Z3722⟩,⟨Z792,(R Z1742 u66 66),(R u124 Z2675 124),(R (R Z4036 u20 20) u84 84)⟩,⟨(R u6 Z1063 6),(R u6 Z1924 6),(R u57 Z2922 57),(R u6 Z1063 6)⟩⟩,⟨⟨Z457,Z1353,(R u48 Z2234 48),Z3524⟩,⟨(R Z632 u69 69),(R u127 Z1575 127),(R u121 Z2516 121),Z3782⟩,⟨Z840,Z1784,Z2739,Z4063⟩,⟨(R u7 Z1122 7),(R u7 Z1973 7),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u7 Z1122 7)⟩⟩,⟨⟨Z501,(R u124 Z1405 124),(R (R Z2299 u46 46) u61 61),Z3613⟩,⟨(R u70 Z676 70),(R u1 Z1650 1),Z2571,Z3833⟩,⟨Z916,Z1835,(R u56 Z2766 56),Z4104⟩,⟨(R u56 (R u32 Z1172 32) 56),(R u56 (R u48 Z2025 48) 56),Z3325,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1820341 ok1820341)
