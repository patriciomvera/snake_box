import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1521558 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 846777897163456660) (lf 107598678058756990325784612) (lf 3457393)) (node (lf 117108525670547) (lf 851282596235411612) (lf 1062978719843958954) (lf 15436144742)) (node (lf 55528088969251) (lf 129207314768067) (lf 9445818464107209818288) (lf 116560447045686)) (node (lf 3020251173) (lf 122610379350171) (lf 3449251) (lf 138553766936676))) (node (node (lf 1220741) (lf 31339772813337) (lf 1892455) (lf 3441021)) (node (lf 50031738707987) (lf 860289795624386718) (lf 139104127639781) (lf 15033171985)) (node (lf 8412490009117514285188) (lf 16040730831) (lf 8389566517) (lf 128655343566906)) (node (lf 16040468655) (lf 121510733455565) (lf 3457321) (lf 16040468655))) (node (node (lf 1679533) (lf 11584834534455804051498) (lf 62129454243913) (lf 14228168788)) (node (lf 14832378013) (lf 15235375299) (lf 62129856929839) (lf 16643981336)) (node (lf 8486285992611741450374) (lf 6107619411) (lf 14020088509751603462204) (lf 119860995244116)) (node (lf 1080961229026328720) (lf 140202833862863) (lf 3359035) (lf 1080961229026328720))) (node (node (lf 1712273) (lf 855786745484361882) (lf 1117024664621465828) (lf 1105944)) (node (lf 6509830173) (lf 56629748359235) (lf 8855513644349823500462) (lf 17047027752)) (node (lf 1400875) (lf 5839167513) (lf 141304359002337) (lf 16912449622)) (node (lf 12550824083) (lf 7181492323) (lf 3391845) (lf 12550824083)))) (node (node (node (lf 1204359) (lf 11437233557518980268054) (lf 128108474425541) (lf 3424627)) (node (lf 954848892909928580) (lf 1135011022027194524) (lf 68727060930667) (lf 16644104312)) (node (lf 55528894341157) (lf 13758980293) (lf 958515) (lf 125356540198966)) (node (lf 15906218155) (lf 999920078253801626) (lf 3178765) (lf 138553901154406))) (node (node (lf 188423) (lf 31339772715033) (lf 13208364209916567142438) (lf 1105925)) (node (lf 120409073901723) (lf 1144019320927797406) (lf 139104127639725) (lf 12080021528)) (node (lf 56628540153895) (lf 16040714439) (lf 1693419988130267192) (lf 14227767368)) (node (lf 12819226791) (lf 139103053766813) (lf 3309867) (lf 12819226791))) (node (node (lf 1302663) (lf 105016045559963) (lf 62129454227497) (lf 15033475168)) (node (lf 8117414157133615939732) (lf 55531042021443) (lf 140203907735783) (lf 100066832859176)) (node (lf 89464347826477860678582308) (lf 6107586579) (lf 140754468831420) (lf 128657088397396)) (node (lf 3959857203) (lf 1144037465621381278) (lf 3522875) (lf 3959857203))) (node (node (lf 82814444134824463330082835) (lf 68723570860085) (lf 1925227) (lf 12214919222)) (node (lf 123156108116112) (lf 56630687948871) (lf 13577312605488510992432) (lf 116560312827956)) (node (lf 129204361732267) (lf 8120885321) (lf 141304224751841) (lf 138553095848026)) (node (lf 93091568025198314593337380) (lf 15369789635) (lf 3359079) (lf 93091568025198314593337380)))) (node (node (node (lf 1597587) (lf 855785096552530086) (lf 130307766132933) (lf 3408249)) (node (lf 47832447049751) (lf 4228341791) (lf 68727060930637) (lf 11274616849)) (node (lf 99517145063587) (lf 14832771277) (lf 1666395640378834994) (lf 138550679928886)) (node (lf 12684992677) (lf 68725987057755) (lf 3244303) (lf 138554169589866))) (node (node (lf 1237127) (lf 31339638497305) (lf 1071984270166999206) (lf 11274616837)) (node (lf 1946378261) (lf 1441185969377509408) (lf 139104127590573) (lf 14227767320)) (node (lf 88859811120685952352403462) (lf 62128917192781) (lf 17181909176) (lf 15301640264)) (node (lf 1450033) (lf 139103322218701) (lf 3473717) (lf 1450033))) (node (node (lf 1695903) (lf 105015911276715) (lf 128108608659625) (lf 15704563818)) (node (lf 12819112095) (lf 117111747289283) (lf 131407411994831) (lf 11274993704)) (node (lf 101716168335525) (lf 14765695172) (lf 141304358756543) (lf 17047388244)) (node (lf 12282405043) (lf 9445746397716005126304) (lf 3440961) (lf 12282405043))) (node (node (lf 10403111059) (lf 68723570810925) (lf 131407546245323) (lf 14227767303)) (node (lf 15235063971) (lf 126457663250566) (lf 141303419363561) (lf 126455917625396)) (node (lf 102816082649251) (lf 6510256153) (lf 3162371) (lf 131956428636256)) (node (lf 101716973740197) (lf 15504007331) (lf 3539303) (lf 101716973740197)))) (node (node (node (lf 172037) (lf 855784546461073558) (lf 1062977070778040484) (lf 3219847)) (node (lf 18143619768341) (lf 140200551866543) (lf 132507057873125) (lf 1187912)) (node (lf 125905692598437) (lf 15906611405) (lf 8121131109) (lf 12482953274)) (node (lf 3288719399) (lf 123709890978005) (lf 3309861) (lf 17047617648))) (node (node (lf 79174032212100) (lf 136901614297257) (lf 1908841) (lf 12483338298)) (node (lf 12684861595) (lf 13356277955) (lf 9298240007368015970476) (lf 15301640216)) (node (lf 127005338443943) (lf 1080987069898670224) (lf 1711436585663037532) (lf 16643981384)) (node (lf 7583703081) (lf 8265136760400524181660) (lf 3408183) (lf 7583703081))) (node (node (lf 401425) (lf 855787295844221098) (lf 136905372803301) (lf 16912523388)) (node (lf 14966579355) (lf 1026932878448541828) (lf 140203773452495) (lf 126455112319016)) (node (lf 8560081976655523119240) (lf 120960574849172) (lf 140754602934462) (lf 15435874390)) (node (lf 12550856883) (lf 6913040483) (lf 3342675) (lf 12550856883))) (node (node (lf 29138736029715) (lf 139100906021037) (lf 129207851638955) (lf 15033171975)) (node (lf 12013887651) (lf 120410282221763) (lf 141303419314385) (lf 138550545711156)) (node (lf 837765199746654370) (lf 6510157849) (lf 3227907) (lf 126459138850916)) (node (lf 846777897163571364) (lf 1876069) (lf 3457387) (lf 846777897163571364))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 107598678076771388835266596) (lf 3482023)) (node (lf 117110136283283) (lf 1135011022429913260) (lf 1071985919098699946) (lf 15704580202)) (node (lf 55528894275619) (lf 981897982156300482) (lf 9445818464106941382832) (lf 12214517814)) (node (lf 11879686315) (lf 122610245001371) (lf 3482023) (lf 17047519332))) (node (node (lf 1351813) (lf 3825655849) (lf 13208364209916567371846) (lf 3473789)) (node (lf 120407194837147) (lf 1144019321196298414) (lf 130307900350669) (lf 15033573472)) (node (lf 8412526037914533249156) (lf 13893198023) (lf 7852564565) (lf 131953878499386)) (node (lf 11745452199) (lf 139103053766869) (lf 3522857) (lf 11745452199))) (node (node (lf 918828892453732484) (lf 11584834534455804051482) (lf 62129454243881) (lf 704517)) (node (lf 12684861589) (lf 1017924579749298371) (lf 62129856897103) (lf 16912449560)) (node (lf 8486322024707362447494) (lf 5839151171) (lf 14020088509751603462204) (lf 123159530176596)) (node (lf 1080961229026295952) (lf 140202833862815) (lf 3391803) (lf 1080961229026295952))) (node (node (lf 1812111379) (lf 1548349) (lf 1080992019110461608) (lf 11274616839)) (node (lf 6509830169) (lf 56630151028807) (lf 9372026984762097385646) (lf 100067638165556)) (node (lf 10994520702001000833058) (lf 6510272585) (lf 141304358969585) (lf 2080854)) (node (lf 6863008549520194945170) (lf 6913024035) (lf 3424613) (lf 6863008549520194945170)))) (node (node (node (lf 1335431) (lf 11437260579666835849238) (lf 128108474425509) (lf 3473779)) (node (lf 47830433718291) (lf 1564735) (lf 68726792478821) (lf 16912539772)) (node (lf 88253503491431971867082756) (lf 14832738507) (lf 811091) (lf 126456051843126)) (node (lf 11879686309) (lf 120960977551514) (lf 3195149) (lf 17047535718))) (node (node (lf 319495) (lf 3825639465) (lf 128108608643239) (lf 1089543)) (node (lf 120409073868947) (lf 4228358193) (lf 139104396091597) (lf 12214255640)) (node (lf 56628540137507) (lf 16040845519) (lf 141303956185273) (lf 704584)) (node (lf 16040452263) (lf 123709890928845) (lf 3375413) (lf 16040452263))) (node (node (lf 1433735) (lf 103916399648939) (lf 57731139051561) (lf 15301910628)) (node (lf 1302559) (lf 55530505183301) (lf 140203907735759) (lf 102265856147496)) (node (lf 89464347826474012186542088) (lf 102157552558725185994768402) (lf 140754468700348) (lf 131955623329876)) (node (lf 3557187619) (lf 1153045214564942032) (lf 3350935) (lf 3557187619))) (node (node (lf 10134659219) (lf 68723570860077) (lf 13355938164705535475786) (lf 12483354682)) (node (lf 2885984291) (lf 127007486173379) (lf 13577312605488242360368) (lf 12080300084)) (node (lf 102815948431523) (lf 5839069209) (lf 141304224686305) (lf 125359358771296)) (node (lf 93091568025198314593337364) (lf 15369789603) (lf 3408231) (lf 93091568025198314593337364)))) (node (node (node (lf 1597603) (lf 855785096552530070) (lf 128108474179749) (lf 3449251)) (node (lf 86871553228934) (lf 4228309023) (lf 68727060930605) (lf 12080783412)) (node (lf 125905692565667) (lf 15906513101) (lf 1859763) (lf 17047142454)) (node (lf 15906218149) (lf 68725718605909) (lf 3490067) (lf 17047568490))) (node (node (lf 1368199) (lf 3825541145) (lf 1044962122311188646) (lf 11275378728)) (node (lf 2214830101) (lf 1441184869865881632) (lf 9298240007368016167116) (lf 704536)) (node (lf 96218610196643) (lf 62128917192777) (lf 16712007864) (lf 15435874376)) (node (lf 3288719401) (lf 139103322218653) (lf 3506485) (lf 3288719401))) (node (node (lf 1695919) (lf 105015911276699) (lf 136905372803303) (lf 16107044869)) (node (lf 14966595743) (lf 125908377182403) (lf 131407411994799) (lf 119858042454056)) (node (lf 128104447402149) (lf 14765695124) (lf 140203773386943) (lf 14630469718)) (node (lf 12550840499) (lf 1153045214564843680) (lf 3473729) (lf 12550840499))) (node (node (lf 12013756563) (lf 103916399665325) (lf 130307900334283) (lf 14228185172)) (node (lf 11476983971) (lf 40136939708425) (lf 132507192074449) (lf 128654940913716)) (node (lf 129204361715875) (lf 8120868937) (lf 3187075) (lf 136354475212896)) (node (lf 101716973740181) (lf 15772442819) (lf 3359083) (lf 101716973740181)))) (node (node (node (lf 303109) (lf 1515577) (lf 1044961022799544484) (lf 3375485)) (node (lf 1269787) (lf 140200551866527) (lf 139104396091627) (lf 14227767313)) (node (lf 125906229469349) (lf 8707854109071898132676) (lf 8121131093) (lf 123157785346106)) (node (lf 11879702699) (lf 123709890977997) (lf 3211559) (lf 138555109113976))) (node (node (lf 9887797121271134814212) (lf 136901614280873) (lf 62129454243941) (lf 589829)) (node (lf 14832345243) (lf 13624713411) (lf 9298240007367613317292) (lf 15435874328)) (node (lf 127005338427555) (lf 1080987069898653840) (lf 1711436585663037500) (lf 16912449608)) (node (lf 97318524526761) (lf 9298167940976408625308) (lf 3424567) (lf 97318524526761))) (node (node (lf 663569) (lf 855787295844221082) (lf 132506789388457) (lf 2080901)) (node (lf 14966579351) (lf 1026937276495052932) (lf 140203773452463) (lf 128654135607336)) (node (lf 8560118005452542083208) (lf 6510272597) (lf 1153061708313116862) (lf 15704342614)) (node (lf 12282388643) (lf 7181475939) (lf 3318163) (lf 12282388643))) (node (node (lf 46731190509587) (lf 139100906021021) (lf 1071986469458690250) (lf 15033491552)) (node (lf 15235113123) (lf 129207314784459) (lf 141303419314353) (lf 17047126068)) (node (lf 1053937981860438178) (lf 8120770585) (lf 3293443) (lf 128658162139236)) (node (lf 846777897163571348) (lf 107598678076773038304280644) (lf 3375473) (lf 846777897163571348))))) (node (node (node (node (lf 1335429) (lf 11437260579666835947558) (lf 107598678076773038304034852) (lf 3359091)) (node (lf 117110136348821) (lf 1135011022429913244) (lf 1941613) (lf 16107044871)) (node (lf 55528357437477) (lf 1053955576194228418) (lf 9445818463007429755056) (lf 119858981978166)) (node (lf 11611234469) (lf 122060556427466) (lf 3547567) (lf 128658296356966))) (node (node (lf 1613957) (lf 3825655833) (lf 13208364209916567371814) (lf 3539325)) (node (lf 120409073885339) (lf 1144019321196298398) (lf 130307900350637) (lf 16107044881)) (node (lf 8412526040113556504708) (lf 14966972619) (lf 7852564533) (lf 138550948364346)) (node (lf 12819226795) (lf 121510733455517) (lf 3162411) (lf 12819226795))) (node (node (lf 9961593105864873607174) (lf 11584825526706189451290) (lf 57731273269289) (lf 1089622)) (node (lf 14832345237) (lf 1613893) (lf 62129856897071) (lf 2080792)) (node (lf 8486322024707295297670) (lf 5839151123) (lf 141304224653533) (lf 125358553464916)) (node (lf 1466419) (lf 140202699612367) (lf 3440955) (lf 1466419))) (node (node (lf 1812127763) (lf 4094124085) (lf 1117020816129425576) (lf 11275395112)) (node (lf 88521290514576) (lf 56630687899719) (lf 1974385) (lf 102266661453876)) (node (lf 10994736874783114616866) (lf 8120967255) (lf 141304358969569) (lf 126458467762266)) (node (lf 1482805) (lf 15504023779) (lf 3457381) (lf 1482805)))) (node (node (node (lf 1597575) (lf 105015777091763) (lf 130307497681093) (lf 3539315)) (node (lf 47832447000599) (lf 4228341815) (lf 59930565189677) (lf 2080903)) (node (lf 88255274378863047984037892) (lf 15906480331) (lf 811059) (lf 128655075131446)) (node (lf 12685025453) (lf 122060489179290) (lf 3293453) (lf 131957099724906))) (node (node (lf 581639) (lf 3825639449) (lf 131407277777063) (lf 1089553)) (node (lf 837756402579759250) (lf 1441185969646010416) (lf 139104396091565) (lf 12482723864)) (node (lf 56628540203047) (lf 8781650092566125297862) (lf 17181909224) (lf 14630469704)) (node (lf 16040583343) (lf 139103322218709) (lf 3391797) (lf 16040583343))) (node (node (lf 1695879) (lf 103916399648923) (lf 62129453998121) (lf 15435874309)) (node (lf 2080595991) (lf 55531042054213) (lf 140203907735727) (lf 11274879016)) (node (lf 89464347826477860678582280) (lf 1744981) (lf 139104060407996) (lf 136353669906516)) (node (lf 3557187603) (lf 1013431976714698912) (lf 3375425) (lf 3557187603))) (node (node (lf 10403094675) (lf 8389107765) (lf 13355938164705535475754) (lf 589831)) (node (lf 11476967587) (lf 113263053914246) (lf 13577312604388730732592) (lf 123157382692916)) (node (lf 129204227498147) (lf 8120885273) (lf 141303956250849) (lf 126458870415456)) (node (lf 93091568007182266614972436) (lf 15772475619) (lf 3424615) (lf 93091568007182266614972436)))) (node (node (node (lf 873787397950718084) (lf 828762948696850582) (lf 130307497435301) (lf 3473785)) (node (lf 100065692762246) (lf 105015911309487) (lf 68726792429645) (lf 12215001142)) (node (lf 125906229436579) (lf 14832738501) (lf 1851570) (lf 12482838586)) (node (lf 15906349229) (lf 68725987057749) (lf 3522835) (lf 136355548954736))) (node (node (lf 1630343) (lf 8120639513) (lf 1071984270166769830) (lf 12080685108)) (node (lf 10805813403) (lf 1597507) (lf 9298240007368016167084) (lf 14630469656)) (node (lf 127004935774371) (lf 1008921229322190992) (lf 2072701) (lf 15704342600)) (node (lf 7583703087) (lf 139103053717709) (lf 3522869) (lf 7583703087))) (node (node (lf 927837191354318982) (lf 105015911211163) (lf 132506789404841) (lf 16107217008)) (node (lf 10671579287) (lf 125908377247941) (lf 140203773485263) (lf 123156577386536)) (node (lf 128105521160357) (lf 14295793812) (lf 140754603065566) (lf 15033172054)) (node (lf 12148170915) (lf 1153045214430625952) (lf 3522881) (lf 12148170915))) (node (node (lf 801725406134829203) (lf 103916399665309) (lf 131407411962059) (lf 704519)) (node (lf 12013854883) (lf 1663051) (lf 132507192074417) (lf 131953475846196)) (node (lf 129205167055019) (lf 5704851481) (lf 3195139) (lf 138553498501216)) (node (lf 99517816152213) (lf 15772442787) (lf 3391851) (lf 99517816152213)))) (node (node (node (lf 565253) (lf 3825655861) (lf 1062975421309026468) (lf 3391869)) (node (lf 32437539397651) (lf 140200551833775) (lf 132507057873101) (lf 704529)) (node (lf 125906229502117) (lf 7449731143) (lf 8389566565) (lf 125356808634426)) (node (lf 11879702695) (lf 139103322218715) (lf 3375401) (lf 17047683192))) (node (node (lf 1417373) (lf 101717040857256) (lf 57731273498697) (lf 1089608)) (node (lf 10805813397) (lf 15235326147) (lf 1957999) (lf 15704342552)) (node (lf 127005875364007) (lf 5839167571) (lf 1711436585662906428) (lf 2080840)) (node (lf 132503030849705) (lf 123710025195727) (lf 3473719) (lf 132503030849705))) (node (node (lf 1319057) (lf 855787295844155546) (lf 136904835899561) (lf 1105937)) (node (lf 14966841503) (lf 8412670172895966150788) (lf 9372026984762366017742) (lf 131952670539816)) (node (lf 8560118009301034123400) (lf 5839167561) (lf 140203706269886) (lf 16107044950)) (node (lf 12282388627) (lf 6778806339) (lf 3514795) (lf 12282388627))) (node (node (lf 29139004497941) (lf 139100905971885) (lf 1071986469458690218) (lf 15301927012)) (node (lf 8338730055520019054755) (lf 120410416439491) (lf 9445818464107210014928) (lf 102266795671606)) (node (lf 1053944579064422562) (lf 1794139) (lf 3326211) (lf 131956697071716)) (node (lf 828761849185206420) (lf 107598678076773038304280612) (lf 3408241) (lf 828761849185206420))))) (node (node (node (node (lf 1597573) (lf 11437260579666835947542) (lf 130307766132963) (lf 3391859)) (node (lf 810733704834072708) (lf 1135011022429847708) (lf 62129722712165) (lf 16107233392)) (node (lf 55528894308389) (lf 14027432139) (lf 958563) (lf 123157516910646)) (node (lf 12684992683) (lf 122060556427418) (lf 3383707) (lf 131956831289446))) (node (node (lf 1105927) (lf 8120639543) (lf 13208337187768711561254) (lf 3383707)) (node (lf 120407194820755) (lf 1144019321196232862) (lf 139104127639757) (lf 11274616856)) (node (lf 1368103) (lf 16040714443) (lf 7852433461) (lf 17047175226)) (node (lf 16040452267) (lf 139103053766861) (lf 3244331) (lf 16040452267))) (node (node (lf 1302673) (lf 105016045559987) (lf 62129454227529) (lf 15033171973)) (node (lf 14832607389) (lf 55530236715075) (lf 140203907735787) (lf 98967321215016)) (node (lf 1384489) (lf 6107586627) (lf 140754468831452) (lf 126458065109076)) (node (lf 3691421747) (lf 140202699612319) (lf 3473723) (lf 3691421747))) (node (node (lf 5570256915) (lf 8389107771) (lf 1117024664621465768) (lf 12080701492)) (node (lf 123156108132496) (lf 56630687883331) (lf 13577312605488510992464) (lf 12080185396)) (node (lf 102816082665643) (lf 6510272537) (lf 141304224751857) (lf 131956025983066)) (node (lf 93089501971846011145191444) (lf 15772459235) (lf 3539301) (lf 93089501971846011145191444)))) (node (node (node (lf 1335443) (lf 101717107957927) (lf 125909316706469) (lf 3252619)) (node (lf 47832446984211) (lf 4228341807) (lf 68727060930661) (lf 1187864)) (node (lf 95119098552483) (lf 14027432133) (lf 679987) (lf 131953610063926)) (node (lf 15906250925) (lf 1810525) (lf 3211535) (lf 136355146301546))) (node (node (lf 1122439) (lf 8120639541) (lf 1071984270166999238) (lf 1089560)) (node (lf 981871590655615122) (lf 1441185969646010400) (lf 139104127590605) (lf 589848)) (node (lf 88858040197222780681601030) (lf 62128917192783) (lf 140754200363192) (lf 15033172040)) (node (lf 8781505959783715651750) (lf 123709890928797) (lf 3424565) (lf 8781505959783715651750))) (node (node (lf 1433759) (lf 103916399583387) (lf 136904835916005) (lf 15436128358)) (node (lf 10805829787) (lf 55531042086981) (lf 140203773485287) (lf 116559507521576)) (node (lf 89464347826477860678565896) (lf 121510330671253) (lf 141304358887647) (lf 138552693194836)) (node (lf 3959873587) (lf 1153045214564941984) (lf 3408193) (lf 3959873587))) (node (node (lf 12013707411) (lf 8389107757) (lf 13355929156955920744490) (lf 1105992)) (node (lf 12013838499) (lf 126457193447558) (lf 132507192107241) (lf 125356405981236)) (node (lf 129205167038635) (lf 8120967253) (lf 1157564758855909600) (lf 128657893703776)) (node (lf 93091568025198314593222676) (lf 15504007363) (lf 3457383) (lf 93091568025198314593222676)))) (node (node (node (lf 1089541) (lf 855785096552431766) (lf 1062977070778040516) (lf 3187075)) (node (lf 100066162565254) (lf 140200551866551) (lf 68726792429613) (lf 589841)) (node (lf 99517413531813) (lf 15906480325) (lf 8389599349) (lf 116560715481146)) (node (lf 8707709976289488486564) (lf 68725987057741) (lf 3227941) (lf 138554572243056))) (node (node (lf 40134926082057) (lf 136901614297269) (lf 1071983720075411622) (lf 12214902838)) (node (lf 10537361557) (lf 5570601027) (lf 8855504637150434525356) (lf 15033171992)) (node (lf 100617059377319) (lf 1080978823360118928) (lf 68727329366077) (lf 16107044936)) (node (lf 7583703085) (lf 139103053717661) (lf 3359031) (lf 7583703085))) (node (node (lf 270353) (lf 102816351084699) (lf 136904835915945) (lf 16644087928)) (node (lf 12819095707) (lf 954875284410613892) (lf 140203773485231) (lf 125355600674856)) (node (lf 6789194545579406164104) (lf 120960574849172) (lf 140754603065534) (lf 15301640278)) (node (lf 12148170899) (lf 1859683) (lf 3547567) (lf 12148170899))) (node (node (lf 1220629) (lf 139100906021045) (lf 131407411765419) (lf 1106006)) (node (lf 15235080355) (lf 120410416455883) (lf 132507057856721) (lf 136351522422836)) (node (lf 129205167022243) (lf 8120967241) (lf 3219847) (lf 17047486560)) (node (lf 103916265447573) (lf 8634112179769926238370) (lf 3441003) (lf 103916265447573)))) (node (node (node (lf 1122437) (lf 31339772813353) (lf 1062977070777794724) (lf 3416479)) (node (lf 50031738724379) (lf 140200551833759) (lf 132507057873069) (lf 1187926)) (node (lf 6641602578041397330052) (lf 14966989007) (lf 8389566549) (lf 126456320278586)) (node (lf 12819243183) (lf 123709890977949) (lf 3424553) (lf 17047715964))) (node (node (lf 1679517) (lf 1531963) (lf 57731273498665) (lf 14227767301)) (node (lf 12684894365) (lf 13624729795) (lf 62129856929895) (lf 16107044888)) (node (lf 6715398561535624495238) (lf 6107603027) (lf 1711436585126035516) (lf 14227783764)) (node (lf 797232803100295312) (lf 140202833862875) (lf 3522871) (lf 797232803100295312))) (node (node (lf 1450129) (lf 846779546229620890) (lf 136905372803241) (lf 196615)) (node (lf 8191210140627843104918) (lf 1026937276964839556) (lf 9372026984762366017710) (lf 138549740404776)) (node (lf 8560118009301034107016) (lf 8120885333) (lf 141304359002361) (lf 16643981398)) (node (lf 12550824099) (lf 6778806307) (lf 3375461) (lf 12550824099))) (node (node (lf 46732801155093) (lf 139100905971869) (lf 1071986469458493610) (lf 15435874311)) (node (lf 1351717) (lf 129207314800843) (lf 9445818464107210014896) (lf 12214403126)) (node (lf 1417261) (lf 122610379350219) (lf 3416479) (lf 136354743648356)) (node (lf 846776247694688404) (lf 107598382910851810972958756) (lf 3441009) (lf 846776247694688404))))))
set_option maxRecDepth 524288 in
private def p1521558 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17641a540698b2a01a22bec59300d100062be80008af715ec00045798af200023eec3f50fb920562478868901b149443d408f87b22032014c029011d1f1e01587c68fc701cc41d47af8882217234fc51d0f5d186628e86188677148434f4339887e20e219bc5210fc5042e00d810a821b006c086412f805604ba098c02b026104d61f8813480c301844464025804a205a19ac02510290ca6030833885db00d417642ef806a0bba178c03505e10b6e01282da8387018419d41bf80c20cd2043c061066d0086010808681130084044405f80be06fa072c05f0385017602e80e481cf017407340e980ba03a201cc02f00710b7e01a8328812700c404940978062025a04ac0310129050e0198142827f00cc09f42d7804a0b5a0e0c05f038105160198144828300cc0a042d9804a0b62092c02505bd008e01181248243008c09041238046048a08fc023023d21e61848878850b009414248c781c608b415748c5818e0eec461c0410511230617f847a89a30bfc1f684d108f522fe39483630e7d22f617f832c8c07117429945f98c0617e22d7c6130b5d17d630f85f4893b127424f80428b1b06240bd403b8076176c2c648bb891214ea45cc36b0d61228645084e68aeb15d40004805900a096245bc0f501e6096230ec61f0c3a14ea45ac18504b122ce25e855c87c704ac1f1842491630c3425c48af82ee0962456c4890e9122ae22e852e908f139c2f4c8470bd122a639f86b106d61ca2453c73f06d21ca2452c3410e81228e27488a18a76227e3f685fc896b098412c80b90f7512ce259804109692276224882e91370e8c2a582a5870e0e140ca80b90fa2010a151c2a5009e0a8a1dbc3b7076a010a44cc3b10766010a44bc03f00820a0244ac5630a59224e19984bf08821224273489183fa07e40618088911f099c390488d86260cd2445c223039e0a34102488988be20aa303c6070a2121c6094887108451ff601987fc910f1334442c2990aad220e14f8558910307240e386fc8faf0b343eb83fb0bca182a43dc10710f620e243fc68900a921f61ec83db0f0921ee0f781e890f30aec182480d884620341fd48778042030c2564875804200941ab4873852e0862438c7c9040921be0e387c290db122c29c44ed837213b2435c43b07f521a628e84470a721e9c1fe45e38c26178a433c479071921960e38859043a18842dd82068b7f175c2df486380e602b2430c3e510bf074428a485d87b2123c2b9485b83c614522e9c6010ba51846308852890b309b4290853c90af102c28a46018c06180242ac1d70a29214e243859187b60ff2022c5910089214624485388b0318842c085af109f07ac426c07706a91a7e134853c8d331a7c347836b0d31212e3f0861a909318942da81e8908f189c2fd484589c611ea421c1d304b5210625f83e1084520fe0e381e8907b020c0ff483b9062145241cc525020e1f7a41bc44f09c520d624283fa906704a4212457f82521444212857f0c0d16ee30985ba8bdb184c2f64831801e00441fb482f837213a2416c3bf07a120ae11d852e90530e742a545d5860a0e322c2c5850ba91e9e3d385e2904f0ccc276482585960fea2b8c3430ae1208e14682068c33122c29d45758c3215d2410c0e30565162e2c58044903f0b9419984e7095317ec31384a8903b099415745898b1200ea2b9c2cd07f515c62b98570903701fc0f542dd83de0ff2142c2bb06120b72141c285007a0a0a40cc54b0a920edc2564817862a0b5a40ac31505b9204e40988150d9a11243984815889a111c36b48138efa1cdc22586dc90232044399844b0db1204621e843f0d991efe1d487be901f131c3ea480d8fc2177a405c2e5084520261f38514900f020c0558074900b144c23e4803815609822d1c5850b45167e309859e895b12ac25644058f4e16ba1ffc3ff0a0e1012400c1d9052e096a3ffc4d90aa91ff60d480548ff7116429647f988a614b23fbc2370a6116b630f85ac8bc3187c2f044ad895a010a2dbc5b70c4e17323fac1d1046e084a2d0c2670a79160e2c185a08fe714442d586270c091fc617f838c8fdf12c402146118c221fb630f861c8fd71ec42d5457f8afe17aa2e0c399070d16d62c285b483df17942d841e783ce14240f745878b0e17023f4c4a10a911f9e0e8823704291f962b6852c8fc7072413481e88fc3189c2f447df87b20ff23ebc33f0a211f4618587d086530ca43eb47dd82ee120a09ac13508ae10ca3edc3db091611aa3ecc61b0be7189c2f947d7835a01523eac5630aa91eb629087ac8fa712fc3b647d1861a151a3e7c24d070d1f360b3825c8f970fac28a408f8122023c3e347c98b7a17be30185ee8f8f04ac09687ab8f5600023e2c0ab070d17962c185e48f87023410347c187da14523d9c00102121eca3dfc3a700851ef613d84a68f7711f42418195061a010a2c7c42305ca1cba2c5c58f0aef00ec2bb858a8f7312fc21245718ae200023dbc3f3060212023dac0010f6700ec2b886170b111ec631385b6895317a421144a78952129c02147af891e1eb6136853a8f5701142ba86190b1d1ea62c780448f4f160431047a5857a0aec23d47a385a60d521bbc7a30eaa0ddc39547a386ca0da439747a18eae0d943b5436f8f420dbc39f83650e850dbe1b7835f0ea91e863a6875f06b61dca023c02100da02dc05680470085) (ReplayFast.packedGroup 6 0x6b4154481d82ea0a641304091838e08741498091040d191610e828d103918f622b8532800f14c4296845d0479001624785428007001c00280030c0a19141b5863c92b704a44ad497d8a42247c29d497b827e10da1bdc37b0c0925e61b686288fd71fac0f549778b7e08224bac3670c0925ce3e488d28aff12fc1f0857e92e315842aa496f849605e24b6c3bf0ab125ae0ba847c8c9706e4325496985ca21024b3c48f002925962ca861a8f570c941c5459182121642251c4a50946010a173c2e705d21eaa4b1c27d04fe010a4b0c5bf0a21257e3e883a30a96151c13c827b062e010a4aec7630d8a0dac39e495b8bd610924acc25b030e09824abc1c704da18b24aac2670c651636421825f034a16324a9c51d04da08ac083894a92a30f5c49f83fa929f22744a6c5e10bf9252e2f185af07fa14340f4431f875a151c2a58195063e010c18980d387960f54069805c863f02fc061831e8faf148c3eb44eb89d60fea351c6a30016002430947b382061eca24bc29f012509c628e8271092e14ea4a4c2370421079e2f484e8839b01e40e681ea839709b411685af0bc614740f381e900fa01e428681cb07fa100424a8497128f0b1c3da47b987c21ee2434c51310d11ce6005800d00611b0639c86af0d820da435947398e721d7e1bd836b0ebd1ce639c894586da1caa4a1c74f12831b0c1ba873a927f0b141a841ed83da07bc483493d8e720dd4360437386e60d7c395493b81d606040b249398b92189218fc569075a0d641ea83cf063e0c3c0434937867a1b3a49ac2b905b124ce1cc835290a71124083885289d717942c9405b80b6016427547ef895e1fba498c48707f5124e229853284d709ac249853a925f08cc07182b0925b04a4469492b857624a618482d8924f24341ab49258eee0de436249238d6e1cbc1b5875492430b5c20e4405880a0cea40dc2311035247e20281ea923b113c29948e584ca2392488c9110709246e0ee851492330994463491783b624561fa8514922724341a9491181b20e2a487c13d086d243605b806d0041242e0b0847c860f0c1c0df490984ce038c15746938d260024006800b0c0d241e1ec843f0801241600585ca9207002c307490186c61bfa47fc2310d5523f6169835091f717bc2c948f98a96152425887be87bb0f7c1ee857491ef0cf43b148f583b6077430648f3801a002401948f187ce129420e48ef81860d4a476c10707fd0a962a582a50a8d226e253854890eb0c9443c47d18746152c2a3819510ea226c47580c300861f441c5806d0fa523ae1d18352823f106c20b8193023d18d60dc86348033006400d81ec91c7113c22c88e306661e1a46cc77511b21d82474c7770ec60d8c39e48d58dda235437548e7889e14b2472c1b904560ab2471c44f0e6523861f2844f085d237e16982c291bb1dac3ab83670d71236e229852e91b30d8c39d48d78dda23561b186e6917f15e42d381648c6706e4319474391aa22fc3a148d591aa1d541b886b291ab0d841ad86b68c9f099432748d3839e0812468c16908fd233e1468267055912d60bb84b4919b1c84146824291971d6c3ae8759097e11b2464c70d09161c22446c13b086d127624e847a90f7014c1928869890618dc0bc485d8d7e1aec44986ae90770c7c19448398d7e13b435347af8f5e205e3c9848b0f05203625f846a8fa7036405647af8f261a343c1477390fa122c1fd468d87b60fea339c6730f1a122c3be4047800e0f9c32c80468d170fd4344c1d50a291a1e026804907911a0e1f985148cd3036c049437786ee19a2340c3ef085d19f63e9876e8cf7075428a80f103f119de11186c9044a1a9a111c23304461aaa339c489091e1dea023c3e705a60c041ab847b0c6e0e2c25180468cdf0d5406283508cb31a641d086588cd7184c1b286288cbb0aec168865c8caf003c0eb86568cd31dcc3af83670d81199e134848f0cb6101429d4665807e02b2330c035006610da32ec47b0c6e12ea32dc107066d19661bf83a50c6e010a32bc0830cab07f40fd81910241194618082fb06fe0b641a8464f839208ac08381e88c970a3411182ac8c931bfc0ed81dd0c1119061f382d30c730c04161463788f60624241463581c608cc1594633839e0a341118129040a18be2db82ac8c5b10fc406462b8a3e1eba00ac655002918a632286648c4f1904330461f8c6e197230bc6590c51184e32486268c1f195c30f460d8cb6185a305c6510c25182631e860e8c0f18d430646058c5e182a2eec64f0c11176e32586068b9718cc30240558c721772017c62d0bb5007e00f802e804f18ac0134017802e172a01cc01f0071003600680548017002c02a40098012015200ac6870029199633b80148cc319cc00a465d8cd20052314c68b0029189e33d80148c3f1a2400a46178d1a0052309c6830029183e33780148c1b199c00a460b8cc20052304c6810029181e33e80148c0b199400a45dd8cd600522edc65d0029012e02580148093012400a4035806a0052019c033002900be0178014804f009c00a45cb8c520052026c04d002900c601880148003172c000457b8bb615ea2bcc60f0af1165e30785968b4b185c2d245d98c2617622ebc61f0c0d170e30f85c28b2b189c2ca40698bae01a22e4c5d70b9115f62ee857c8a23183428845d98c1214422cac6050a21164e30585108697)) (q (ReplayFast.packedGroup 6 0x26d613d8279008515ae2b589b4946705ac12c49bb8a3a148437742bf84aa0afa34cc6991375270634c89c0936b1a644da48258d3220924dec6991379000e34c800292c71a644b147ef8d321fba251c6990945226e34c889a863f1a6418f42a58d320a9247cc69911f11f4634c87d0896b1a6425a400b8d32002a004c6990011003634c800c91331a6444c48778d3221da40cc699103112b634c84ac8f7f1a643df40398d3200e216fc69905bd010e34c80428f771a643dd44a78d32129a3dec6990f79265e12f825901ae265a518c69911e60024006800b006a10d2517c699074a0e8402149d587b62752516c191004526fe34c89630a92064c0ff49038d320034481487f8d320f141e3887e920b155c4cc821884131f843d8809d0a1a08222cfc1b9029a167c2e889f486230f3c1e98311010d210642087c9040d20b634c89be8def06540c982008d03260c4f045a38d320034482439387260e54369882d0da910fe44f84e6855702ec0384149843e04a421f83d90a4a041c20085df0bce1ec42d185b5040a052415581e8827f144c2198681035604fa1d5c69907560ebc02145778d320024006896a82f3120423d81a702f1127634c800b0012003402a430388f60c0c23f43238d32131c24e847f0aae0c0e1fa82bf834a05e204ec129088a109a03dc323057e0c0a034c5770aea01ec04e80688b33136c2ae407181aa01c205ec0bd00b90db637b86a906da1baa2bdc29f053a1a4a137c26f036e0ab2085c10b0af616622d2c5a50b1128ae26585549453021c1e54a278916023a512c2cd05ca10f40474a238dca073c3714a2186160c12411c21d104525964b28538943f1c7408386ca92bf1b94133895e943b0e341c280bb0159286e01e83ba94331c8c247871c80e301c40564a178dc61aa43728a15844a0a344844a13887a10ec39b47398d32002439c486b87b221aa4d5c6f513561bc2508c17104b1283e47d884094130a745044a0d853609943924a0b89aa1552504c4d70aad281e0d684e08fd71fac3e14a058d32002c00680090c2d280e3b08a018d860dac39d49ff833e05724e7c5650aa926660d588f38d3223ca437c48f12ad15fe221857e8ee711a43b94853844221ba2c8c43b13311236246859089bf149442944dd89ba014c26f49b7891e26da4e1c51d139d040600d810085cf00b4173494b8a4a252a32ec2bd0cb91dce28e87728ccf1494333498f8456263a082c5210209001628e8004933314744cc45918a4a164240dc527103521ee195887a90db147443649a1888225a22b9c3db0ae522361f8888c8c9f1494327497987ea270a4b7c4cf12f1237e1f488de881b10344d040f981f225ba4fec6990016002400685dc932301c44c849fb8d320024006800b0cc11ff634c87fc91e7002c479483f84da087441f49d983be14520a7c0370466053a448c1d11122276400789c493f309a44be49f780fe08840f549f584ce192a4f9c52104d214ea4f8c0f5027d25de4bb85f093df09dc2a649ed88be22524f5c23b0a6104c62cd813093d30f6421249e783a225224f2c51d09160f6c30c83fd04c603fc0fc449b8936151a32ec2d30cb9278e271847c8b1706d42c549e184ce14ea4efc08903fd2776180838493b706e415949d983fa01ac44849d78156097a4eac48b07f9274e13681ea939f123c4e783fa8ae7148c223857293a302ac1c549cf8bca188c29c49cd857a0b624e5c23b08c5268615e89a08897175c2dc87c285bb112c08382dd0c9d272613b81d304b124a63d28928938f161415649c5842a261c10949c382ee12024ddc1fd03f2030c4dd49c183a607e44dfc27304ea010a4dec1d507d607f40fc84190836030c18b89bb832a010a4dcc1df03c2187a4dbc51d114515ce2438572936b20941d98899095a09e42a448258a96151c13d84ac892b147424a88248d2b1a540058009001a187a4d9c3e907d6187a4d8c01d00360ffa3d5c7ab070d1a3e347800b001a002430249af838e087410249ad818600824d5c4bf0de526a63ae88e50e31269e2ac866904310ede34c83b6934b24b410282070252023435d495f8d8e1bc437186f50c661b92496c759125a1c622c5c1b70b15000e001895e92c7000c4b1473980061ce23f7c0030fdd128e00184a29137000c44d431f80060c7a152c003054923e600188f891e7000c47944b5800612d2025c00300951276001849c8cb3000c32c404980060122018c00300610136001804c8067000c0194035800600d2330c0030cc10ede00183b69133000c44c48918006224240cc003103112b600184ac8f7f000c3df40438006010a3ddc0030f75129e00184a68f7b000c3de49a3818e02ec12e4957843e255a4d0c31705b1267e309899d86c618a24bac61312ea18a24b7c18712dd1a1e0018686933702e40564999891e1f7a4cbc0bb015d2656042835292f30fb421b412183f607fc11d812086e30d4c30283710c4d25ae304862906d618123dac5610a8d041613685428203041408087b48c1f25e43074405880a0cda269c3ed09a625aa4c9c4cf0aad264606a8092931f09940e4862c931b1594298498b870a0cac23d498989aa0f142ae44f18aba13c42ac4987835205024c2c521037209b445149838fda173a3fcc5630ff1260613b81fe92f325e430244558ada1fe20c0c1810f6910c622a843092ff) (ReplayFast.packedGroup 6 0xc2415d82d6925b1c0c49686d085471dc43b6876f0e0e29ec36a4295954e0a14204829505460a9c0298879157e15341c580b9123602b255fcaa7052a0a9c113819f034a0a142098abf05a60b54025835315ab020c0408283032e010a55fc295102d25fe39a835d0eb5145e28d85170e9d13f639084890e450e4e3c984890f310a5655382850812089c145839305a629ac04d82950aa20f141df84fd0a2a0714039804b0c2e015430982a104ce217c121857b0b861a3c2e788c687272a9c14284130812089c145897f0aa20f142a983bf0a8e21e43fe8ab1158210dc55f845908ba14541c581c500e6026c3d587d3007e02e405a892114ba078c100821b140622a41c985c98e321c542e3c36b0d590e4e28f8267048617142e385c90b7618043128a750b4226941c94abf92fe0efc1b74aa780a221e45534ab5839209941214a8b90f229ce02982a092ff0a142048227052b14541c3838500e62b42142c285157e089c53580ab15a20e14124854d04a6029412a8ab9058a0a5454582a912fe29cc0cf804b05720b4415e8043032e2ad421b8ad508c6045c0a44ad58872117c1044a8b870a0a2c21c829915160efc0068a050c26182c2ed83db091614741fd85e70b0a14541fb866b10fe114c22b868f002a24bc2d14295852a0a5c56983bd14a52b4e28a82bd0d0d2b4643c82bb00992b3e0e881fc959326ec5644a1f943e1b92566c3790d652b2e172808e95931e0429286f8958f014c1e44ac58e6a2a443b74ac390f20e12560c2b905d92afe1428a6b01ae2af63d5835295671cc43ab836b0d712756339878d0e461df44ea851d0cc92ac618781be954b24ac1c24aa18e6a2a461b1875a92f7115c4bd42f783b21452142c2f7050a0b6c15e838b1507094c28a4a7b82521ee24abc7930f3214a43b1878b0e7a177c3f089a085ef255c06b82f692af255c142838901ba0b6c541800c92af0a1402782f707151eae03687aa8aff073c19e857e92630fec27585e51522188c4f048178ea21cf41ae87628f5f1e043c889310f2d1bee339853a8ccb1e9c4f045298f5e1e7a17bc2db024a0044332422785ee2ae40058a7b0a522acc113452987d6104c558422794f60bdc55c800b053229ac124854d03be0a540cf81ad058a089c5428529029310e40a4845f0df61e7a3cec26d0ddd1bee4dd87830df61e643d787a70d3d05260a487830df61c4c370878b102e255a294ca85002614a43ce8a3d08c51e76280830f05b114a6295867a844f29ec53582490a9a0bdc55c800b052a0a6416284390f3a1e7c11385170a521eba53dc2f714f62ae400581a5035a2a941f5847d15412aee4c286ca91471bf438686c904ce06e425f848911452ae606e80d7070d2a860078aa114d52ade0aa8530956b1e7439e83690ec52aae3398aab0f01275628e89d4954b2a94559c3f515512a960278013001e29ac056803f05b129ee17b8013154a29ec1f584131562002c05480dd071221e417d82d69563077c0d48aaf82e203f2556c2990536002a555c791090e1e5a554c1ad034a11f230ac5170a3e1d32294c5e50c2a14a43ce4a7994f21e04291874e954b004c16b803f06122a94553c0dd01ae0e22552c00f015a0e2a551c29f053a002a3d5c0b701591b1638a871906c61c6a17bc2f70d8a014400787ab154302b405b8352953f17a44494a938de21bac37989a10dcd03d621b80f50a290bde0098a9305ee0b5a54ec6d90e3e23943784a9b87c2109254cc76d0e3e1bc448c86ba952f1d2c19e875c952b1d241f08746952729ec20983eb0d8a0144009800f124200fc0568a8395060e22548c719067a1c5a362c1df0f96004c16c830915162a42104c73d0dc21e4c3cf87830ec61e2c38986c505ca1dcc094808d045208242ef4a91870a2a3e1de88e8880321f44dd84010ee61bcc08386da8a33145c28c4a8d877a0dda28cc5190f010d963b083650ee92a2e1e28384951310e4543ca8711b128f611d8a3c950f1e643c1851d0eee1cf43c9878b0f5e253444941498f021e2436f87110df2071c0a44a8587e21452541c3bd0e852a061b586c294ff217435e4a7d8f0e0b9439b4143828603f243ec87d0ef60f843bc4a7b80260b6a53cc51d0a3e1d1253bc5850bcd29d637f870f0e1a1c2c449870686f701341bd890294e706a41544a71820e08ac0a54a6f8bea17aa529c00b14a529b6187831507a9283e1f08a0e9303074c4c04a6b8f5621e41c544fd874623e42a384a10fde02e4061819b8f560e2c43c835680bf140427e819b0306116c02f4a69899e1572533c51303f92996244898494c700cc10c4a619272090a52fc1db0091297614e829f0019296e1aa866f004129661bc875492e30f044b84431899210c252ac26d055d29465288a5494af067c2804a5581ba0cac0d68a53801200343064a51865603740d6800a949f0c040bc4a4d84ce1224525c1b9114507060068009001618a20c5c15d02b6062c0e04a4980860b541a84a47827a0a741084a45823a1a6420e4a43852e1572520c0f501de056251fc387070a029417d8042846b08e42994227846a089c35544ab903212ac2a48547076a258a32dc4df03de196a497c1b9125d28f608881f8895712ac4b14a3b8c9e14941ec87f294731acc1bc872a946f01741e9417382e6002a27cc4db0aad0f361e684f9079d28d612f80d7015d))) (q (q (ReplayFast.packedGroup 6 0x4f609e82188a531e0c3c9879f0a521e9c436466b8e121c34464868c89f724ac16c831507090c0e1e283c70cd50aa600480ac854f0fdc07d800b01ee13342ab84fb035d09461df8376848f0f2429e886d111d05e650b86ec829305e418a82a7048e1e5415d82bd0f4a2ae40a4841305a61164227845d05ee2a0c12883030551294639b875d10e30dac35f432d9526212c577430385ee0e3c14584391602098c4168279157e280c29e86210bda21c4549425180860e7c3a14149854e1e543d28ab9057a0ae415d80130022091c0bc8315071e0b1421c8a5107320d3c1d18a2f04a2070c5558a830292003457984dd11b20cb41818ad303a626ea579c2f712f614541958b0282932aac17b8439035a06a421b84630292045c564830311b1052656c814884a30a9c1238795057a05e452882f7145e1e9455c82b905762bcc154845f033e145456f825095e70a6457c8afd0faa0c84006479582f20c54123836f054e1e54204841308ba24845178af316092c263688b0786c61b32582cb050a2921c63c5873d0f321c4c3b187930dc20f8417284bf038e21c2582c1e103be1832581c25307192bce14c80e504a21452578c87d0c42188c2f185f907f61dec3be880d0ef12b7e0e98af286df116416c424795e22b7c1698413054e1e9455c82bd057605e418a836f073e010c28a8253048e0e3458083bd00192c060d2819f032d2a0e57e8a8286e71d3c1b9879a95cf0e3405d83ba8f4b0af415d848115521e9412a838d01ba2b9a57fc3fb0bca178431185fd09d21e5c436878c95fb0a641e2800c95072a0c1c64afb82de120257cc299053600341e284cb06592bd622d82d89573037455c4af383be048a571c84b134122f61e284d511792b660e98ad890f70bfc27147a18e1a12243874519897e2612128c251048e065a153c179062a0a9c20484130f422aa428c887b124228361cc88e893971c541b1871891eb23d428a487b8026089c43d80dd001914663d082a708122aa42098179062a0e3c57a822715e61164227845d12420e641d18a2f0a2a071428c8af705160a8414180e5032e05844af8af9139628345714af98e361bf439186cb0d5a087c4d285b7125d272e13389cb0675257e4af86f895ef21fc150451985160a7c42f851903b6077424e8a0504ce181c00a85cb11ca14844c1853c95eb0dfc2a9847a95e71e840bc822706ee0e6401244518812134422887c1099e2b044f8843690ff145434581d70091089e0088301044d1e863d082a710fe0b4c40b4ae9873e010a3d0c2a710fe0b4c3d083bf0e8521fe0bc8ae9073221fc4744af182f22ac4574487f82f22ba415383990f4210242a8837708ba14c428a820d01ba21fc15044fd95e213f429c4a8b80960a823d0c1790f422a2a578c33b15df1bd442886f295b7031406381fe951705e4574839911d205e457483a5054e102455c8adb0a2a218c545838c95272a4c37a4aed8f221cec3b0878913421e5a575c08d10812b6e14e8ada95d300940bc4add81fa012a56dcadb0a321452153c179054e2b7406e837f052a1e543d28ae786560032572c26515c5272e49c82408793168438e4365862a272a153c17914a20e641b28add01ba0f2402982a694af06b452b49cb9256272c16c4adf82f22944558c39906ed272e008822686cb05e452883a307320c541c782c508722b7406e85510aa60f1456087fd15622b7c1b289cb001a0b624e5c531033e0a7428082d90022004c15e8515086e272c0f14ae38e4a1c443c487970c661b7a570caab0a720a1431085cf0bc60fec38e87090efa27d436b487f8a2a21fc42a823c90ff012c0ea823c86cb0f142a9855101ba0d94335c87f001a002c004866a86cb067c280836495bf0f5c21b887c95bb05e43ca87a180220aec113479582f20c5416c451983b607740264365955614643ca87a107f61794311853906c90a1655582848a3314643bf851d0f352b6e55c88790012089e113838c9573014406b887907191e563bf879b13861e52528c179106f0c5409247af839e13aa181c5390c42178c29442858bc21fb429c87ae844f02ec06b80ac82f3089c142817914a21024554830305a62ae456e8837064a0134304892908b2113c2718ada95bb20dc2a98adb88fa094428a4837870e094c404430395b603740bc828514a21024554832515ba089c553830306560034304883712512b76528840902f20a1456d855308fa09444044adb954e0e1256cc82d03fd294656c8179154a0a144958a5106052b660bc8aa5050a154c495830388fe09541c5417982f22ae4142840915520c0c153492980120dea181c30315720a140bc84091552089c169892910f6002430483bf0c520d8c3514929957a0e1a41bc459106d0c0e142817908122aa4113892901ba21ec006830292530a140bc8409044e2774181caa715b20b5a0bccadb050a2ae4552817900220024195830282f3089c1428ab912560e2c056803f007a27340bc430392520c0c16c4adb850a06b44948294860701041814ad9808205e214ac1ad11a20c0a142c285052a10245418a6a83cf06e425f848903cd0c96004832513a12b5e3e28ad1070920f60eb883c90e3087c4384abf957e1d3c29386f8957f148428f86e88aff1bac37a86e50dc61bcc37486c70afe1bc23a6c93d0e990d7e0e0835f0c4d229e1b988a6954f) (ReplayFast.packedGroup 6 0xb540a480db01f2119c1848383154e035437d8467070609840b788ef0085119e1c5824f090103e6204898b05aa131c1e3845108fa232402580f91011036e181846681ab077c06a407581b601d2228c3c703c202ac40e8324821f13ec1bb82d5147e05bc3e281490812104c228810f04b2077c307410f870a0bfc1c380a9147e05bc23e89990f8a1f3c0b4810f1251114616a8377147e05bc204847d08260c0c228819709ea119a228c37705aa1f3c4044377955e0b541bb82d5161a21d4488845103be0524269825902e22a3400544d389a60c0c162843904c61d7c54447938f061e4c3b9879e961b134c27d4aaf89a60c0c2304a898f1e1e6c3b9877e86ef15ac1bb44d385aa10244ec845089a30e141c38309014a010a228c2d515ae21d4153c9d1054e1832181c2d502920c0c26884d308a2077c0bb800b0152098245ac1e10a29114618188b508a2276e16a8933925622ee4e8860c916b13440a482ed1325114618182d508a2077c404445186060b5426983ed05ee114440486fb83c21832181c2d5029229ac05480ab06061834187c3f113b10c0e57c83c515820a9c1f8800b09b62c32153c3bf00960c0a09dc3f1155e04ec005415382a606ba0fbc787026709b445d40fb8f1a276c36d40d582ee0982069c2d50292074c59180d3062a0d3c517882d116a2b62069c0d305aa2c8c0e9835301060354542897481ab2c8c1a9808301a60b545908149125613ec07d868702660b1416a8b2313de2c84069814906a613ec49580fb12f22a2422f8083087203543fa8208837b074c28a40fb92220d4c04181d3078a14544ba89ef03a610e44bc80fb054e09645018aab04c62acc28e89510bca188c37d40d385aa2c8c09981d3029224cc4b6808301a62a1430640d3964604cc4998083010a05244b682d516420b1449582d9061e18344f7843912f2034c2b68a03156614744ab413386ee2c8c1a9808305aa05240998b270c1d04ce1a98b2101062ca44958465007213ec48883bd0c1e074c088800b02e204cc0de825903ee055a594cb2108c12c8e59182da964f074c54247738ee61e9c30c46e1909622ea1c9c79f0f161e64370879307262c9625f8a4a955f2abc0054b2385aa2c860e98b1f88121452569c47b160a138a16ac2d5004a2b4a529c04914a523d658589c485ab0b6c012c40911ea00941d1854d05aa14544b18353018601bc0104b038ad21d0a389c7270f161e6437086330e2512a628385210dce1bd437886ed0de612a4449486390c6236247ac6c108ba113c22c833511ea2c0a58dc88114d621e402887aa91eb0cd420488f49607218c3cf4acd8e1a1e1431986da908b2c144c5884490c71c9c3c587990dc2255438940d581aa024a012c41308120094490433b90c61d2a012caa7004a102419d48638e6e0d743ae433b807e218c28a43358d820cd419d844f12560b6456682da866b1b042af87d10a8e152418a83350f7e0644204892086772c8419d8ad295cb11d428a4ad392560b64566c315142d2a763bc86d90c9e1bc24d4c7a707f5267636b89550e1119560e88237159e1454078865492bf0dac35b49018e6e1dc41b1875c91470d8c3ac46c586c62b32325c6e70dd611de1b586a886771b0459084090a2a117422c8413029225b421c8b230506192c1c78a2f08ee1b1419d86f916362b9219dc33b0f0e1b7458186210b76222c38781db03ba005219dcb1f133a257c19d86210c4a16ec2c288a3164a2a72451c5211202078c039838d078e0f140048b0111452406290816d1147228c4808ad313521b42569c36310a61aba4cec20303b607744ce447786fe157456984d708ee03940cb464b8d822c84204845908ba14540a4896d1646192a480c9010b91171e2e3871892032404592c28d0e15240614688a28c970d4c362806f0c961be430b81db15c9192e0378077038a099c32587870dba005437a822b03b614840f5870f0b561ec4445464b84ce01bc03b81c512021b642ee86f10456076c29081eb0e1616b42e7864a960f002400581e29203099c58f8b2512021b44319870292032c1c3198900964b01bc10181db133b26743244b1f8eda1dc458f81db03ba184a591c85f10aa07542e58055002a187c2ee89550c2d2c860a486c112da1d0a58fc775163b1b544aa870690c70e2c488886292db15944b6488b8252222a58dc1db03ba185a58cc53d04ce2164372494584ce09b4372479595da168629e8539111e12242d087228ebf1e543af8944962f23cc39c8216962b122427440d581b603541c448f791ee1d42494c9290c11017e02f847c95bb0324021437b86f618224c5c2ff131505ce0b9847d13322b742714b13870e0e2c1e288788b1f163c3b64b1190e21cda453c8a70e99185638c8703051a24b228bc6150a2e1e6a1ffc3ff161f13a40dc86d6961b27ec4468660961701ac0184b0588f6069c240416982d22c1402548d189ae2342582c13301f9043e08780fc96071c8c19d86f49603135c0b4847c95fb029c0244a5f83ba297a4c9ca6907da13444c983c70a9e25bc23e81a313f52be62ae8ad307092bce08b81f881b32a9453580d906a52b4e193887895072a945358353078e1eaa511c92b1221285e4408352848b09a412248c987ea05cc23e416d87ea05b42404881870a03641c547a59102288a06cc0d90f551e5635983690d5d)) (q (ReplayFast.packedGroup 6 0x229c093c08f00ea0e3c0a48439074a0d3c51783a307320944111855909e2157429584bd05aa093419a801105760af41c6851508c6026c05681c500a2013c27087b7007205840c38183030a08040ab8ac9024e236414283030f0e1bc438f826d04ae0012181c9e90bd61fb458c42858dde1c741e4825792720912126c08f00ea0c5416a82230292157425e84f107320e8c517834f071e10e40698ac9058a24ac4e6838d0496145417b824d04ae2aac18181b1032e03fc14287610e761e245658780850b2b241968aab10fa0a1429c85fd0c4229d42d7883e86072aac43e8aff0e621d5c3b5877d0ef2202c2f4882685ab01d41cc82d3163e0b540ef836e849f045c0fe40d395b2074c0c280d28447283403a41bb87b2202a092c44f024906be22c812482cf1e5c28e877c821f1b743cb877d0e461bd435f810704621012047c6c100ea0524181896d06120524360830312da1d0c18183c515820f1c0a486c112da093c03a8381062a0e3c1628439011e043c22b899305b22734555800d0a2a136c21b890f024e068c0b381bb11b214740d785a10d1a19ac31286db0f1a1c842c289f483771c7436b87810e621df438486b9044600dc2cf41af8bca188c29c88d882cf2aac0e9825d1592098c0b3817711b9059e2f286230a862362087c24f0606023c03a8a2f069e1b041e383c5029225b41c0837f062a0e3c162843902ce0cd40088013057a003428a846311a206ec087823b022e08041318a03156614741b8410f955621f456481e3050a08e409b85eb0a621e542a786210c4606bc2f185f902c20fec08788ca82cf25642898afb12b2074c56482c508720b64006816704ba098c1b8caab10fa280c55989a90a85023e03a8a2f02921b044b68381163e0b4c16a808f06df07844ba4325873a0c261d18742860723a41818075062a0e64092430386061d0c03a838102920b4c51782d5011e25640f08686860701d41cc8816849f1b0403a831502920dbc1818563049d0c0e03a86c108b20c54506812485b71c54366873311161bfa06dc1a301b50a9e13c87cc84a32ac403a40c392a61882047c1df02d6098203ac07500220aec15e80c3011e0e120b9c0ad0f56266c01e8120818715341c589110a2a09344cd408f80ea0aec15e808f0d8200440a480c302e6094458987d3007e2a0c092425192da0b4c3a14173818601d415d82bd011e205c16980d88187094403a82bb0716029448881730d82052415383c5001a1d0c15e82b905a60b4428a8043049a095c10481bb0186065c2a78ab6854f094403a82bb122205cc15e808f0d822b1c15d8911001a0cac3a182bd0572004c162843905a60bdc4bd8a8684a301d415d8911077a003415e808f02921b044b6838b014a05cc128896d102d05de0bb868d0de5094615e82b9058a10e416982d10086082422b81bb09ba030c13187928413059c2318515049a2b7c0cb81a1033a10da0bbc68d11da1b6a0b9c075057605cc3608459002208240bb424f878a0f1c2ab84cd00190826360807505760af4047817308b203620bbc125007e1f4c1c541738d8205cc2b3854682e701d415d82bd0d820bdc4888173011e114c22f8459058a10e41044173878a03e40064143828605c61ae815386c21aba0a1c72b06ea1aca09dc7310e8a0dd435c40fd851a1c7206dc19d032d034e41682588187059c0a98196811f24444c58b05001901d603a82d50186023c0698385070e2b5c26887cf10f2093c542819100a613ec204845d01b5034e04780c305aa034c43a89d10716093407e8b1f05b626b4475410f8e620d8c3b540fd85aa023c06188750716093405280d3163e230c16c40f98ac6221a06dc2f70285023e061807505aa034c0a4854d011e2b5c26881df1465023e162887513a20e2c48880a501b625b41e2808f03be2844005408f8872182c30386170c2618a4290808f002a03e42ed83db13860e54313802106a503e63058015091210e4227845d0bba14642e5408f8872116422985630bb618242ee855709160b9425e808e81b721d448888bb03be09640b88a8f0015030e03a82d50292036c06187c5070a0e1c51f87cf0152064407c8ae50ab903e6184836f05fe0b5430683f5027605ca061c14905aa05dc06180db00ea09440a482d502ee22ec495814905aa05dc03a8409089e262c07e88088187036c03a82d508b224ac1c5824f08fe131c06140db80ea0b54069814901b603e408787c5070a0e1c51f804b009a02940b78805054e25b4309802106e10a9e271844f1255043e0a482d501b601d4087825192da11444ba410f82920b5406d810f1265092e24082570a29043e07c814905aa036c03a8409089e262c422838304b609740f0817514a503e60a482d501b601d40618563098e155a061c07508b2276a03ac30300ea11840a482d506ee043c0bb80f901862bd418489d10716093c23f84c70c1905de4bc838301a903e6087837705aa052406d80c315ea0c2415340db83be22ba061c30308ca01d6087837706060b540a484090826262c06d845b01f2119c184825108ce0e0c06a898b01fa09840b781750086030c3068075064903f60f0824b0096278a07cc0fd04a22b4c1c186fb04b5036e2098409021e0ddc16a814901b603e407ec1df02ee22dc07e40f984a222ec1c1825b04ba07840ba804906f5036e204810f06ee) (ReplayFast.packedGroup 6 0x17041e680cf06a512be2a1856e874b054c39442c98d82117c22c84390ac6156415d8555097a13342778071095e15bc1c783a1074a0aa414f80d7071a0bd41b982c90e321d84269822e86e71c7c3bc87850f12147424587db0fb22782164c87d09c60b2431082470a3a1c742698372859316ec2f682c889c71c9439d86df0b421c42269c5eb0be217d42df87bd0fb6134a257c7430d82158c2aa84ef00e2167c36085630aaa133425e82bb0ab2116421c8a79095e138c14f8aa314ba27f40e080090c12176c305862705ca0b3451344af89e613342b182a107c703441e942cf859a2b2a164c80b05b501a639487010b421b3a014c1cf07b20cf42c9851109d617bc16782c9084610941f182e9025a00a403487a8854b0e8c15243a7895e0e9c2a3459f8d0e13cc2cf46878d0e156a3e2c7c506a90aae1c282ab07191f360e48527141d17ee0e4852711ca161428845f38be617ea262c1cf04ce27841468a60836b06d426289b68f8f1c8c41786ca8f8b1eac1c647bf864e0c123dec7850e1a222c36d47bb8eb61f0c35e47a78ede038c35e479f8e3e1c8c38a872112d21c623cac01307d2216a3c9c759097e1d723afc05114e50bf6028801105fa02b41c6474d851a1f0a389c6ef07b21bc237dc88f15991a8e25f8a648d1b014402784e08d0f0e642b7466b871a05b457e43c989aa23021b6c36d094a23c40c287b686db0c044ee836d079118e61f0880c89bb15640d684dc8c53099c38e41878f76061c14346118012002c4b385da8a2f2a5c28b870e8c1f2a942a6446b8fda17d429d888f08d612fc4f087228bab1c943a787610e220cf40e785948b470c641c245a185ca134644587c901390c8e14d80c70091017e1f384c709320c8c268805e8b3f0e642e0835707a2033e06787aa8adf0e1c1ab80d70f5515361c387ab06ad119617f84648a870d94552452984ce1fb42e189e1048212144854517839e175a280c00b001a176a093c381024d1146394872b0dce0cf422844f58e8e1cfc0dd872885530aa400685d489c70aec27144f1853a155a271c55509e2133426ec29f1409134e36b888b0e110eee14c83bb0095134626883c5037d0c8e01f8041064513462638554896b02ac4338250861300f418444ad8aae0aec55143238646010a24dc29b155a0034004862686470bec19142bf8aa20afc1c641998bde180426289e9033213a2246c3a30a96151c13b8963062e0c34240c88106ad0ea625383a90f7a152a233c0ab00990646180804a831b06440c6815688cb18dc1ca446187fe28ba183c501060e11fa1dec4f7077a12b222dc1a504b511460e48594885b01c418d419b8746206424d8547095a21dc05c819a882700343514411906222d2204c3a306a109c624687a704e10ffe139811703a607e21e4c01307e6293a1dec0bf07a10eee1fa81df0969031e0f080c6872b28bc51f439380ae0164158437b8012168a016c3f30c7100ae016802b084d009621c82c5106a00921bbc5e10fda279205ac0b500b90dce36b88330e1108262fa87ed10da08243ed437186e201045224371945e0d42066c08306ad01960e78ab51046033403287c686df16ec2f682db101608ba1b6c38d0176128a1a5c267149507f60e8841d03fa0fa41f588f4800300041a5435f85aa28bc493433590aa1772196c8550c3d0c26042824c860709a40e4824085af104401242d5945e0e1a15dc3c514550a161b5868e84af09e43df425183c2275a126ca2f06ad092e08c8a2e84130e3c17a8384818f02ac3e2895904b60e345178167018e0c2c1dd41af83b226e20b3c39b15d105261cc8350824f256451741258082286a069c84304be06940bd408f83220a2203ac3e907d600c2038c075062a0094093844f05b2004c008808f024a0e641d18a2f074a115c4e6892b08a60e3c0a482c508720e3428a809b038a034c03880ad009e082453485590aba2aac0be852b097a10b410b80e5035e141c0b388d913861b5c398871d0ed61c24199822393ea174c27641af9556088c3c886df0f2e1e040dc81ae84472aac2d08ae10c42188c30d85e30c02161c335822301fe065c13188cd07b62c3c3be422387fe2752104c025024e01d418a8a0d0249034e012812700ea0c54092844f139a24ac047838d05b2004c1d18a2f069e24d422b8453071e0524162843904960bdc10480d312f6060c56484d90a5106be1ed8afe83070034054838c824f01d455888a6804b049c012883700e9009603a8025073a049c3a140258306088c01282bb024e023c03a8315029206bc4b68ae681b7036c0a041af80ea0c5404781270826088c01282bb030606bc22e8013002210241c680bb00e202b40218051009e2b4c0a0817d01ca065c13182830fce1c4a117c6d10eb21d6c38181291535088e093808f00ea0c540a48223030625b42ac8aa70abe2b9a111c24d08261024093808f00ea0c54111845d12422a9c008838d0176010c57d8201045e0e743a1422f88722afc1c78943065a09b41c94223849a01d411187bf073a09e42b788f88447049c0478075062a05241118043014a031c4d1825b03be07841c68ad106020bfc0ba80491206002c1af4223824e01d418a803d049a145c204838f08722a9c16b8afb0022088c3a6837306da0944117861084a314f41368aee849b11640c14223882608060448ad88307)))) (q (q (q (ReplayFast.packedGroup 6 0x15b436686d1004a1b6a09dc1c9087204ec19e81090e6a0f842fd413b94ca1d6a084c439067a0d841728a0f0d79036e45685f481631b943638a4d0de500b62b2855512da0a7c16f81ad09aa00b40e08aa300121a3c1b0862680cf18bc4d7405b8aaa135426e402b80020b5c40b814911d100961f0800591f6202a000c0b101b6236405880db11ba0a54058813b069a007c564843906fa0f6424780250f4a001438c86430cea1bac38182690a7618842f185d9098a16441fd82b700ce040c00040058f4a123c06d843900561bf438a86e50e360ccc10e8005097a0aa2002c26d0aba12bc1c783650b020012015c7a5091e0f6406d843913c21884311861b0bc616ec2f685d90c0206642c389b100560d0c1a281090376108c212805b0dfe1b9c1748065851a0192084c6210bc6164424784391362186c2c384bd097e157414588d70606040c08488be804b0a5424783d9016204ec06d80cf08c6007c564843905221c64395875513c20ccc31086230bc61804012889309ce1d6c25e855d053a0a7c1aa81c10f561fc2148c203091e036c21c812f0e2a1c6c19982910553211c0dd4291897a12fc2ae8721053a0a7c24e854305fe1f12097c48f07b2051c4f086210c46186c2f185ed0332161c4d885910056235c0e48103021217641a183450af215d42d3859b025e109c21287b905ca0c740b28697008a0a4418142958162036c0678900827702c447480db87320524511860e8163250c067813b003e1e9406d86c1159210e4058877d0e8a1cc43ab82e5067a283c3bd874302d325b42b2875f0aaa135c150810b81a20c42058c13b01b61b0400f8ac9019e10e40b4848f01621c6438b8715059a1d0c14a8aca81630f640858267091e1e9431f869b0ce21ba438087290d3e087426286211262252c4fc806301620b1c16587b282d32b243ae874b02d20d6c14ac4bd139d04ee06d86c1003e033c21c874312da15942aa8ac912860a7c14e813b0efa1d1438e87310dde1d5c17281c9067a283c3bd84d514ba2a8c127c0090bb504ee25e813b02d2123c0858719144a1c520b4c3d90e461d7454b87370dea06ec0e488fa827713d43a5410b891e0f644f086210c36178c315845081b7007c56480cf12861c9c19d8665027500a606d82950431007e014801f05ae0d440b4801f05ae0dc401486c1019e28bc08e88f1021614ac203410b805228bc00f82d70d82047447883a102220c2422e8371019e10e40858083030e0fa417e841d05e2121446f82f5031a093c28b8790849f0f8431c84bf06de17da0c6c7230eba1e3436e873714fa1c3c1f084d082d31b04014801f05ae052422e8371019e218a088c3eb0d11042e08e8a670dee107200fc0290d82033c2e0823b02d20d44067802906e2170408886c1047605a400f8aab049e0c244c6814703ca10e41c783a1145e05fc01c816d030e0ad417e82f1031a144c0e282c305ea0aa408587970f222bb4537863885531df439887090eae1ae43bd80fd05ca02341128840821721f428e853912ca11ac310861b15e217ac2fe85e30b0e00743cf802b14ea1f7c133828d098a090403380eb021506360b6851515e60b040c6838d028a013c05641878092013402582a882db075433d851501ee063200fc6c10d1608ec4c680cf08720c24127840b0092185c026804b0bb6005401986090c26007c2a686110a3a0ccc1c78a2f087e063425e8af30aba144c57b41118b8200a40678439022212cc038814909dd0446360823b019e04440b4c92b09f601c41c282d109760d3c37b41118d8208ec06783090816093c30683f503aa044451e8351074228bc34c816902da21ec0c3424f819a075c041824f145d102e01682fd05e1101e343855887ef267438e437180521b0411b81d107ee0b5c22e837103fb102c20381fc87ef07443608029019e17c428a8751096620c4038830905560fdc07b87e7092e2522155c1d10a2a0bf41608a5d05561fd23a8c1d10d161a0c27d835501062c2c01987e68be317c42598071029210e4277c8d910fa237456287990e7a1d8c25f84ee8be3074411b868b079a1a0c27d860d019a020c5178117159d00a640b86c1019e17c4014874312da1594343c5550ebe281a014c5f1102e1b0401482d707ce1d0c4b685650aaa135c26a82f1005a2bda2f8c6c10052117411b81d110ae224228bc6fb0e410b3e1b586bc836f1c8c3c6874b07c2147c28b40cb87ce217a014c9430e86033c06580290275032e360856513d6118a014c029019e10e453c87510e7a0b344ab402982761d0c53c86c1019e10e4343896d0aca155425e84d709aa1ea415080cb14a2123c27a80290e320b3c38a4029891e17c431d866d0d2e1cac37f802904ce06dc4db45f1891e17c227ac48f0e2e13d442589e08f530a7c4cc87390fcd1a1e53c80cf0e4e0cec332c48f0ea217c439e4655859a1eba21fc43f0a7117d61a586ce8a2f1b74387851712b5140600485008be3199431545c1819e118a1adc35b0ee10b26399874706ba1d62067c2c90d82203c39e85c1019e24922e0c6c10592203c40b45bf86d61a9a2d0c35d117115b649b86d0879b08dc34581d10caa14544e283f316150b261e686c10ada0b222cfc76d09ef228c39943cd879a0b2616488e889df202c269c2090bd50f361e6839907960d4427b8070879b0b2440b40cf8732) (ReplayFast.packedGroup 6 0xa141be415382a61caa144c30512b20a221cec7030dfe0dac3554063838e018a03ac45b03b20bdc1f4807514c5064e20d8193082d0c4e0e3821d09750a2601f828884af15a41ce882904ae26d418983ca89ff2aac24d877c89eb1c6c383888b0da9116e1f589d884bf116c12f44ef83be245208dc45d0476046a274c7e70ffa1fd2226c8f303150e2e160838a858f0b1c3c386d9089a1cca099c7710eea1dbc09986ec82f705ec12e44e3847222aa26ec38d14420e1a05fc0bf0de9130e08c841882bb06840ae43a98752095a018c0310066085225dc91f0a7912d607c856305760e9c0e044af8ac62222254c7910e221b7c25f83bc81f71e9c07d449b8ef21b5c3c0877b08862c92235c707077a1b52228c99104c1111605584b5071a0bec4164323878e0c8a1e4c3eb07d226cc00a860b0c2e172c1e485dc887b00fc01e84b8879312fc24483c888530b9404e43c988860c742f4882e841716dc10542bf87ce05d4213829b03820f141e482ff09aa155425282be884f05d44c480d5038110960ba898901aa27f20d7c8f3001a1ce434a81af10e50afe3ee82bf0905108e4ac817a883b09b431a42e7890a12243b783e702ea0f24173841288171afc07c856305761a3c1d3c3c705361562159c4e90ba60aca1cbc55f11f20e9c4da433189220cc41cb84e7113e0412203c0f90ac60aec0488365078e15621a2c94f06710d0e25f83331342110442342578a8e095c2a442e785360352127c22701aa14040bac17503c202ac40e40d581520354110422785322ab414d800d049d088602783c706460676180818282eb135c0ba822707e60c0424140918532126a022c5ed0b76071c04885d906860d1417385790846130c022415b8476117401c811b823608840af815b033a0512202c5ed045d0cd611d860281fb158c444833507b2143428383d710fa1e0438486d701fa131c44585290b7110061e283c707ea12721fcc0cb07990fd614e83ba87a3138c3b043bd887622742f4883280c3140c03084fe86cb002400683648777158c266855687131bfc31986cc86fb0024006800b0c110dc63478a090d790db611686aa86cb002c313435b8ace1fea1a6c1db0a290cd622c889480c7149c4fb401b8036018a18fc569063d01fe0e3807e837710f40dd431d888629ea03dc4cf0aca15541df83ed0782155c06e87fd086e27ec0d2848315520c3403d4063839e018a161c3e90585036606c835086171edc335410988420422033c21d00cd07de29081f686070fe4200407f8a4e01fa0dac43b0369066621d819881a7074c06940f587e203d2174c041137d0b7629282dc85bf074c2c642d18a462892164c00d0c210a061a78b1a827f004c09f4245839227e2113c4d7077506560e4824480b3089c4ee405780ae0164159402d8e7e1ac409d8700803f0e7400f88290a8e065401682808587105c45882c2858f0b1c22284410db90b1e39b84430d990ade1a28570844304544de407f80fe08843f542b5902e0ad43a140b587a202d41c442b580020aa62b2852c852b087411286a885231d7c2ae426987d2105a111c0ef0831087e2b18559000214bc3ea84cb101e035c55c8387071a0c2c18283e90a2a07c420d41fd870e0e34185830500b61e520dbc909030316dc09d406393c2186c2c38267051a13141208063030104ee0e782250e99044e000852c819f2c743b840b7800214ca034c7170e8a1cfc1ec8068804b111436b4001800200941d18353070e0d4405b8071094e2c6a05fc6ef090e1bca05cc7e300b502c611e853080b700443df838c804b1b0400080250e8615a41ce88290a8e1fbc016c0b9070d00ae39485270dcd00963608001004a1d0c2b4839d1052151c1de8195112e0a0425b80b9017e0e241e882ff010d009600086c10e86007e2b4839d1052151c4b1830d0b45000636080010e3e1e2400f802505ae117436c802b00b61bc2015c0250d82000400f82d702921db44718789019e1e1c22e86d90e3e10e40158785091200b4111870a805b117411b81fd10bd00ae088836d07ce0cd2012c001003e167c1cc8aa50291007e164800180020b5c012814911b2007c01586c100020b5c0128149019e117421c802d0212294428b80b1091212fc55d41098dea1bb43738a93153e1bca016c0010056007c16b802507ce14541a88355145e01bc478811303c500ae00082d7004a052446c86c100020b5c0128149019e117400f8439005600b405887230d961a8c39040b188720524016852104d202c402d86cd0da21b6c37089a080b709a40e4852100b502c613481c90a421b7402dc22b06a20d541c78077123e2c62016c6f50dce1bac4d582e5095202c2015c3e706da14540ed81dd14be172c02a86070a9a08ac1c78a2f080a03fc4784025819e1b04000802b08ba0b5c00f84390e8625b42b2828b0aaa12f401680250e4a1cec36f87610df21c44172821f025225cc2144025819e1b04000802b003e0b5c22e8743005a1e944b685650aaa12f41458abf087204ec0db80250afe016c0848169845e1f24496410980b610e40b4836102121aba0b4c7290d621c043a482e515d504ee0b486c080b7087c47f402d8aca2afc01687250f2e1d3c39d87610df2016c0e48108805b15942aa84bd12da0a2c55f8439067600b4058813b0d962994390413b8872036c0e4813b004b)) (q (ReplayFast.packedGroup 6 0x3660118061033605a422c852f047a06dc2ac83c713fa127407e80d8836f0a842a9821e82d3008c03084bd033603c443e8025022e03641e3855900020a2c55c80d70a5e15bc1c6821b071e0e8417a8169037e0dcc11a836f0ba2093424285050362091c29b82ac81b327f4347837d03821a5424e837b039e05ea030c7d50aae0f1c150402381e2008c44383f5099a0eec0cf806108be116433b80d9033621f408b838f074206dc0df848514ad06de12686210c4a16ec2c2861504ba1aec0db876c84bb0b6c1b184f4849b091c29f851d0c5108d631086250bda0dbc2c2858f0d7606de38f8a150e15045e1e8878881e7103403840f1873205241df8ac28047013c01185570ffa067c14e8299051603c428a80f30fa2280c08b85c9036e05ca078c28b05320a740cf80f30fa20f5c50185c901e20acc0c6867d0df612fc27b40f38fa203cc28a806f011d03ce1eb88311406172407982b3036f063433e86fb097e1e4c35d870b0cee06da079c03908ba22ac08d81590436042413380ff0a420cdc2d885ad0b5e18042e786210266231c53f408f8a5a23ac1aa833904e9008e0478515009e12f40d689990342069c1cd83fd0ab219a4178802303b20d343fa821700960a0c10d8239058e03cc0ab8aab09662b241a2812313c2042413381970c42091427f8a2f0bc601dc18182c506ad055e1698a5a804714540e283fd0ab2280c11a811703a6077c084804b02ae12cc559802300e2296a011c3fd155621f429080390a5e056410d80ff004628b401e825d00420e041ab82c50806179c2da81f584da07a20abc45d05a6064c161411787fa280c01c8261155612cc559851d013208ec415815700e2045c0fa824c84c3117408d8a4103c508d60b981d303be08d402588df05a60e0c1bf8357135a09720b9c2c714061724159818d0a0e1bec24483e106961b62047c04f097a06b44cc81a1034e0e6c1fe83eb0966156428989a7080e00e419480f1024e09641308383011e20ac216882c811f06840d6808f135a01c41ab40f194060fac559851d00722aac289804f013208ec0ab80f1022e012c0b98a2f071502662e48a030f4a04244f080990c460e3c3008a75043a1314122809b00ee0e7a203c32906350ff61d1848d0a96000c4d6835686370b1c28983d70566280c1e4812704b2098425982351566098c416838306360b143b98ac4873714e43e8839b0a2a215448d81c500de01cc1cf838f0133172450182670212148458c86210c4618942dd86010b0a29d4322821d06260a3443287bb0132217435b439f96260d5a1cdc83107361174296410982121bc21cdc8310a260f5c3e882b3120a01ac19cc52d05ae0d5217ec81f130a1b32159c5c9140606341338677019d06360c68786819f0b1c37d8489019e1aec36c876d0372038c15940cf8df60b1c067836f0bfe224c1c442eb878a1ffa15ac68f056a104a151c2eb0a76228431083330bda0a8a175c4890f421d6c36d817b0d790b4629084ba856b0d9c0e04275896601c212dc36b06f908d65018a51058e21f45598aab046a1b5436c86db0d9a0d0c3684235846a042412d8339129a29d211ac2350e65096e41981090bd6178419c42358f0a1db4378833309be2534273417b85ca04a4114808d12ee0272092c2ed0171007e2b4801e81e71c8c36587210e4a299437240df88ae08d2054c301143902561c6838501760bf2048c07f102e02441e3829b01520e9c534896d0abe031c09281df04b6098406f80f304ea279c04a412581520a6c1e3804f02a6074c1c380df024a05ea048c81700fe0244229856301f20aec2648a3084af004c00582ed09b62232113c29909f1080614c8598812302443a141a389b20bac2174091902e01fc03d8565077e25b42aa87ff04ae0a6425e8aad0122281400680090c16005424481a308ae113c1bd822706fa22744a6857283470aa440b41678346069c21b41538846098209ac7570e12214c35c40e9859a054a06fc8c5070d025604a80e901bd00d60198035086502e62198999085d02d622b82ed026a0bb40198432814b0a6c14c8aad035e0034280800913fa28141bd801507b2123c1de407f8e8625741df82b504ae15942aa84bd12da0a6c14c854300fe101c15d880f096a0df4556800d0a0200244fe8a050c16122c168407f8e8625741df82b504ae150c53c85650aaa12f44b6829b052e01fc28684d5064e0c8443e8aab016a02941c7839b073e059c19d80b9040203fc08b80250ada178c2f683fd085115b62ff8621105e214436d450d85360a641be8aad01220034280800913fa28140e08015091e0b4203fc3bf0aaa0a6c03f8327064214321b6c29506d9150e4ae8743077e0ad44b6829b053215942aa8285064e094e1c680ab04a6150c28a407f85360a641458693012206bc50281c100fe1a3a033c29b05320a2c3498aad035e003400489fd140a0dec033801488db0f84236406784da06e4094806680ff09b403f43458f121e043cb86f9068a1b7a1f5c3e907d6012a0fbc6f103ee1e122a1c3e907d6013229cc1e11005009640880250e6110a63ab87310ef21c2421486d6804b00943bc450d816a0e7c51b40a58ec21d3c3c4878105a21cea047c04f00a6069c4cc826104b20564052808e82e31c0c0b887008a0711643f2428983b20bdc03a83e901560a244e842858382) (ReplayFast.packedGroup 6 0xbc022855d0046158c2b2805707ce262426b8b070a29015e01c8001021209b41b6805700a60c9c1c28a1d071e28bc007885902320514311862502b218042c281b1104229fa02bc001133213840fe81a10f5605641258352808b1d7c02280d705aa046402b83e7094a106202bc0d7157213741f48192808b1d7c15087fd033e056408c82d5145e2af2017c023008e000411e8532804f0f9c05180a70946088c0f14023802e15942b180610072046c0888023004e0f9c42a802f13120bc4320832d0b96255402a402f87ce2154088875f05e21904017402780c2008c33b851707c212fc2e48267019d006600b85650ac6018401c80470abe009c06480190aba12f40738ac9008a1a3402b84fb00ce1c6438f87150e3a110402f40678f4a099c4f086250b0a05e41b6884d12f9015e008801303c61a0a022c0170ac6011c01c80e70aba0004022821b00ae157c564855d0aca019c4f080d9093a0e3c26b8af90a99019e4cc803900ce029403b80ff06aa056427d81a10019039e2ae800104760114027868d03161a2c0a240458aba0004022805793120c9c1c687e314390116226899902b90066013806100020a2c08987a51592039c06b8387071e036431086230c4a16bc2dd858502f22a64136836d118e07a400c813500ae1aac359865f02060f6421d81990089039e3d2875f05160a843fe80e7033e086c0ac80ff014a278438c86fd0d5a1b9404680e301e1044e000823b01ce013c06b818b05aa05b40a240e78ebe0a843fe89fe81331c3c3d083430e19011e00b85650abe236400b85651246272c00b85650ac6157c1e283c70a9e026409783e70cb214540e2804701ce099c0898485119211f423d816105f60e0c09d828d0482161c2e68a150c0a01bc1a9413b878e0f1434a832d0c3e2c04141806f15b9044e01c81730226285411285d10b9e16ec3f6813b13e6185408d86ea825f2364097802780c22864247876b0d721d5c0138708825f04bc0c0418d9296040c02241818eaa1c1c38d876b0d6e04ec133851d0c3a16e2097c9cb025e05ce359815b86c61aba097c113142a17442e785bb0fda04ec4f0851d0ead044e37f836b0e050326030867700460b1c1fb851d091e17244f08267163a188431183890b761804199861509da20e409d86c88133005c2af8a03002e15942b180610abe03243d285c9021214841b680990f42122414686bd0eb61e9c04680f0819303240ad85c9140606340b986fb097e008a064caab1406248c55985c90a3a278431186250c02161453a8a1514fd018635f870f0ee21d74391802783022852011c6bb0db21d6438f870b030227d200bc023002e009c06487d100c2080c50484e3047214bc4c6843900020f141e38a0513fa0024479800d0e72070424e800b0a0200543f3851d025d032601184ef02ea0e9c064855509aa15da064c3c5077e0ad2030c061022502963d286210c4a16bc2c281f502f1018601183c5078e01842ab84d7050901861df8027078e039c3e88061050600e40118553054202940d2819f07ce145432c847d09060984251838300de0322052c0230aa60f1c15081a500c20efc3e88ac90a62194410d847f090a023c1a88355071e01dc46c80d900cf1e9431086250b5e16144e9817880c327ac013405f87b2207a013c023004e080c504805f074e0a5c4c481ae80bf008c0138a09002e1f4402f8559131205a202fc3f914120a7c02f8555000213542978009041a2b9450e405f853e0a2c1e283bf0aa61274502800908260dec006869315461a3c48c80150466072429085cf0cce14a41f38500804f008c01383a7075205d402f896d1312104c213836306f9017e02f8023004e0ea400b80610aaa13540334061878a019a02fc023004e13bc0ba83a9074e005c0e985150d0620241eb805f0aae262421284bd035e2814004837b049e0b241de801480bf05d41d380610aaa0efc02f4061897a1354052405f85160f140d7868f038227f4004841306f619dc071808d002a06e4094820b0561009e05887d1002e008c34580270ab2155c4c483c709ae28144fe800906f6003424e869512aa0052013c75f00461a2c178802707ce190442a802f90fe2a2a013c01708c614b200bc9ed0046203c1df83c70576005c07c84b5004b0df41b18412802f008c26385570516203c1df83c70576066c234805f004a018414e83cd095a100452e8371140a0df4004841306f614042bd822d1212005c013802f020e072c2e840618046203c1df805f098e155c15d8061034a067c183849f145e023c1a840d993c20414372408f9256103424140238046014c1e282bb0ab2155425e8327070a0e341c78a2f0732036414b8253049209540df8207121a023a103c23b07fd06fe15284b301ca065c07f81bf040e1e220dfcaab10fa06dc3cb84a90f0106de163887d036e06fa103c87d0f0e1ccc40a8778836f03f440581b70bd61dac104876e837f08bc3ab84d30eb506de40f887081fb1cdc37f8731077a1b3206cc023078a044a011c02301b213840b4855481b3008c06c80fd0ab205a61e3828481fb0a7c14240d989ca008c06c83a7096a096c20540f1840e16dc52a40d98336008c078806101b212bc22f87a50a5e086c07e8559078e1a3c2098a0503821a5424e828d0f8616dc48440fd8542154c06b838d09ba004400982c110b5))) (q (q (ReplayFast.packedGroup 6 0xa7409e40398022137402d80530faa05f407284b315a9008e11b829703b210241a88a5b024e031a00cc001006200e400c83e5089e218448d80350a5e0b4c08f809901550066000801900460a04249853311d609d2011c0010032008a014c29d09f1008e000853306aa00a401183c5078e19a42748a5a8063076c5424029800214cc33783550046296c0e882ab150a00c2011c1dd123601ac215821480330a5c17b81d907e2084c523899102a5005e58486d48003005c2af856511b2006410180170aca011448b800101960f9c28a891b02ae267c32440018032011448b80170abe01d42b185650002086c11c8237058e048c1418023078a0f1c2a78651142e0e3c51783a10cb2144c1f989cd00aa0d54004807700d600a424288d5048a041438e80c30d95008e00b855f003208dc56489170472048c2b182c7043601d4011808d058a13ec49580110d0619744ee838d0152071425e838f0136043c049871313861bba049c17f08d209b429e86210c36178c2d7858703d2287c54e8ab5032a0a3c0b080eb12760c2c2d384850b2e2614435810c811b008c00b855f003201d4141856306aa296c486891b071a11d423984790aba065c14e80e48003011400c80170abe01d42b180010a65015600a85cb0bb6181430380550466199a000c4630132000203ac203052e05d427789890149011600c80170abe011403a808d0126074411b885f07d200c40418acf03f604742078309050d024e00c8045002e01d42b18565021209b4290808d019a086c11c82c701260a041698353071e13f431186250c02161407d80a307ae0f8448d85dc819b09b43018533058e0b5c049822d016f08ac35340ab86be04640af818f083d028e4808489058e02ac3b687330666028a055c519097e1b5417e86d0812714841a88355071e01dc27e82d10c4207242f6879e811b076c3e540758032005c2af829703b201d405580c710020f14093828914d6033203ac29700e9011600b85650ac600642af80450212023411c8099016e290c14b81d908221a340498212816f005c00c85650abe158c0228109011a08e405b8099878a0f1c2a88b17026e085c10881dd0cd10236555808d0f5a0b1c310862312a6180436e86d50d9a1b6444986da808b00640e882370a2a20c402280f700660b0404c8137057a0c2405382ab08c20e12053c3c5078e003204cc1410356261c4e286690ab9011611b81d10fce125c1084019802e157c2b2801911b1009e38786f504da0c4a012c2b909f5006600c802708b6005c2af8565013205d415f8045009a009204cc0170aca02642cf40a38f0e0b1c27686d88133005c2b18565004e026408480190abe240405182e709122a82051c521014e1d54051872a814f1484053852101aa028c39a40d58686033e1b386ae8193247c08240998032116c00b85630abe074c28a803907d2046c19183c9012e201a046cac90f3a13fa033c5e10fda25441c7886c809b0f1426a82ff08ca0e341f98466808b014411040278032005c2b1855f0aca00e4013804502ea13bc0a2804d0132023437886bb0eda1d64385842506da019a046cac9011a191c33c86a10eaa1c1c397876b0dda1a7c14a844107b2123c1368621036a0632046c17501920a5436286af0e561b9c071808d038e03c4145898901aa0df2064c6ab06f21bfa052c221035d02660ba86bf0e1e1dc43ae86f501c6089404681c701e20a2c4c480d50012003400a404d83a6081c11d8515145e062c0798350808b005c2b2859f002e157c2b18aab0aca01140268ac9052a042413681c7013202943aa80a78e5e1dbc5718132814b071c13680a30c7619b434b86af0e561cd439880e3011a12fc21d80f112fa0cc44db88a1052601f4197858a814709b42208333152212fc450409990fa1a9434286530d7e1d7439b877d0f1a284c13887730c3225f4165862100fa252c2ec858902060ada026c0170aca158c013801903a608ec528804d0eaa1cbc3b5876f134211041bb85ea809b013435783670e55013611d81d30abe158c555804d06862a42026c4410eb6224c2fe83770ead011638386ff01321c0a013c019002e158c2af85650cee0b1c528804d004e017c02286bb0eda1d64378842500cf038c04681c7051603c2022c0170ac60b1c2af8565008a0e5402081c300ce1dac376886f0da9019e02280670d4e1b4436b86cd0d8e038c04683d9091e071c078881f051622ca033c4ef0372019c28a81c5014a028c373886f0e610296354886f0d71028e0948037029a16743d8820506ce0a2c213406782ea0fcc19182ef117a0a1202fc7070dfe1b8c38486c90666123c4a985ff09d901160ba83c502d1009e00b855f009a2b242b18a51058e1594084887d1556009c136849b0a2a071402286d9018607da022c26d058e19dc022862d097e0a8c366404d8032005c2af81d30a2a009c0ba84ef0d060c8c14283c5088a0132013c0170ac600642af85650822009c02bc6bb0eb2011e1b58732804f2aac1eb8a51008a12fc0db802708d62aca022c6bd0eb600be1b58734804f2aac1eb8a510aa220ec56284bf063603f40b088930be611b200cc0170abe159400c88d880470b5451789128033005c2b289230072011c00080170ac60064011802f008a157402b868d07ce1454013838d05aa11c42614057808e005c00080390032) (ReplayFast.packedGroup 6 0xb34357403d806a007413b8083107a04741db8352803b007401acb0300a5007600e89ef006a1fbc0428981082a0d6201ac035003a014c4f78567007a12dc18b8350807b26542534035803a27bc0e98041007a062425880550812273428a401d80a6159c2af856903a609dc2a2805f132e00741db816f030a05ac0fc803512d614ac20f851507de1e0c3c58ac50eee1e643b1873d090e0d0a00ec01d01da06144b5804300b60fa428a404392d6022402181fb02420c54295826880a709dc2a58053064a016202fc3a3102d014e13b85490a960c6402981d3001e016c44d804305be01b4174405b807a0314090405984ee15242a5831900a6074c4cb8189076e010c00e80c501da048202ac1d304ee28d44e4405383a609dc2a4854b0fd21fbc25880bb15b60454069404f874a1caa026c1c9068202840458079039a15f42d9404b839228ea024c3ad06a5011634088ce806b0c540ff8adb069e0ee2019c0c100b900c63aa876107221d4a012c7570a461cfa011c8f700020036011800d0e7d008e00688a4803f041c224848f1295005e2a4854704f22262006c33f067a1d4a005c32106560f4a004c5690a92151c1d8896280031b0401183bf0aca000403f82eb0072024403d800b006a0022005c00b00460aa4360400b80461b040008091077e159403f800b001a155425e807b003e00c421c8457089e29e45558017004a1e3454b870f0efa1cdc1ed8654804b000401186c100fe01ec04883bf003e00c42b28555097a002c006843908ae113c53c8017155627841a586210db61b5c36685e30ae5005e019874a801b1b04000807f0122008c1df80310aca155425e871700f61c8439184890a5a1c8c21c8457089e1f1c4a680248017008c36083bf0aca000403f809100f6007c01888e70e9e1e5c3c88a79002e1e042ea85df0ae61cea004c023077e0034005800880770a5c2ac403989b6155201ac3c7110500ce06d874e803b2b6c4ef40098012137450e8009003a0c12013c7ff0ab20a7c1b240258e2a15cc38e402380021d0a010c1c5038e0864385401d807e0be402480ac803317b418e40178f220f6c3c0400180021b0200ac26b130609ba009c78f0efe122c3cd40038c9e07bc26f40018002006400183ed099e004c00b83c5078e00544fd8ac102ce2384047847c802f133c1f68a6900aa0164176896f085e03d40d4897a802b000c00980010f82133c1f683c5078e196412b89fb06ae22040378190802700043e084cf07da13bc0ba81e1009a1984053819c80070064000801500060f9422785150026005c169801d00aa1374560812500e610cc02780b513e100761e283c70249005e0c9841b145e07c4077835700de078a009c00107ca1454227830f072e06f40f0803505a6064c20d8417023e28bc0a88357086210f4010400380021fe40118017002a00640008003003a009427d801100260fbc28a813f0476078a00ec017004624ac00083c5078e2b0400e8a16804700043fc80171256005400080030046080427d83ef0346060a011c015002e000c000830f12560f141e38ac1003a274401140038a5601c400184b2804714b405c854f07de00cc21a401d87420e8c4e684b300e202e200bc0010ff20d441d083550cde007400a80190002005c02a802314b6243400884dc804707cc0418515150a0fbc0c3401786a20e3c204801d0292005400c8001078a0f1c00b8457047614b452d854f0022002417681390869005e01c8aab1026005a00ec001003a158c15d845309920e9c025401d829201141a88a2f02fe0d5403b838f08122aac00a821b00320004029823b14b62b2448681e1018e0e3428a828b05ea2364013805b00be00ec01184470039008e38380230dd900ee38480230ddd0076199843f09820f5c11f886d00ce270c40a86230b9e007416585f9072611bc0b080eb02c609442d4826300760384157405f8e1a008c379405b8dfe008c3734053861e08f40de808307de25d2022c01500320d441c08a2f06aa00040a4804508ae08ec2968a5b0aa207840934045847a07cc139825f0089012e4428a30802b000448e80150002014c29885330abe09d200ac00100a6005402583e5089e064c20b852f145e157c1ab84b9061a2202025c00100a6012a02ac4d90521014e2b188da8097000431e8015131a0064409840906a22aac1c78017007301843cb401791b209340c086230c4a18042c280170372209c37f89f50e290056000891d00720052022c3c7078a0ad201cc53106a2154409381e103a6296a018c4c90fa900564c68001092618f42048351071e0e8401881bd1382195c1eb83ef07e203fc00a86090c2e20542ed403186aa01dc1a8838f10261024555801914b62b24063828b0062009c3cb4031959200c43ba86df0f221e0436186f9125e29dc26f403180be19dc46a8023838e09b40644019800200c400c83ed099e1f0448d82f70cc20c04434863714120fd4517855f0cba120200cc0010062006411b802307ca113c48d81570069008e00c8001004624ac01c8045078a2b0402583a1142d012e16c89cd014e136c48740459256009427d83ef012a297428a8559041e14ac219403992560004018820305ee0fbc4e684fb07420f141e389d1009606ba011c2370472008c0008031024610241a8835514b60e8448681dd00d600e41e283c70012)) (q (ReplayFast.packedGroup 6 0xd04225401584ce147414683d90842073c09489a5010e16e42de80830bc2170c2c187530e561a7433a86b3092a090c1a38349006e027c0384003800600543ac8003008e00563258ab307b21594298821b055210e400e801f006a172400085250076117c00a800d007a020403f87530eba1acc395869d0cea1d841a38265091e1a7c310897d0072178c03e8103092a006a00ac5c914a20e741ec85250aca14c410d828d002a1cac22586ae802b14941ec85650a62086c00a82e305ca0b8434e86430bb2175c03b85c50b72019200ac28d04ca14941ec85650a62086c1548439007e1acc34e86430bae283c03180150b7200b401e8760807f0a3429285d9089618842d0869f007a1b0a01dc5650a6208f400ec5650039007e2b280350f4a010c00f40358aae155414c8060803f143c0018ab30aca010401d85c903921bc437986f90a62122c11c86a900e60dac01f401d8aaa13c403040038aca01ec01a85c9000614240e487a501be010c22a80590d8e2aac02d400380f62acc2b2805d003a1154026804300061bcc3c8801f0f19010e4b8804309e20a12001c05d0aca14c410d84551566007403d8ac915560f6c01a85c900b6000c16e873680b700d42e485650dea1be402d81b9128a27842ad86250516271a026c56500ba14c410d84551566007401a85c900f61b8c386870f0cb61c4401e8170803b01ec2b282a90a62115421c84570436007436e86cd0da200d42e486c704ca1a9c292848707b6000436986630d2218c403d804d00d600f436f89e10c4225f413885e3129601f40bb84950206251a02ecab30aca01d4154853108ae1b1c10d807b0552115c36d83db00021b4c2b285250da20d04046828b09f20172046c44b0d4d01d60a382030aca02c202dc0750df100be1ed802e8077159414b803b0aae0f0c03083c1034e023200ac21d002a016c2eb85d90b2a04b409585cf0b8a18842d5864504821eb40f580b302ca12442d2402780c200aa011c023004a1d24013873f0d621c04367874507b6073c114844a812300943a387290e822a5437481c90009023e1f0808a811b0764228890481170b3c39a40858aca0212043c12900ed01e62b280f900f1021627c807980c2156203ac56511ce26ec15484570d8e01ec05f8531043600d42e4806109f21bd414e80450dc500d62b28035044e0182038c1010295018e0e387f300c5004e03a80710ce6115429a801280e301e41b180708027004c1b4807080f31dac245876e80eb1d6c245875680e31cd4245873080bb01842ad4041808201b201cc1e5007101562218518802300440574007800e117401882a912b900c64918a3906ce056a003c95d000e015402e84a1093201c43ae80310ea901c604580cf0e5d001e2b2806d000e0106504829f0081001e02a8565000d015625284a30942126440481d103a6075403a833500e20ebc02a4071809e1684038875c80eb20240ea81d712d6128c3a180850f4501c60388702808b06e402240718ec21d6438c89550da101be2b2806d05360a64020406d8aca15642ab84d700c1011e02386ba80bf077c02f4069879e0f541e0808680bb00044ae40398f5a09b41b68848806b15643ff803905360a12019c5690069007e115869f04da007c310400b80160c84019402b821600aa02cc059016e1aa202cc22d04661b1a015c31100560172025c6b50d5e1f5c35c403d863e003e007856b00b21d0a007c0690b8e01a4038800f00f21d4a007c06900de003c101803d00da114c22f843906b601d4025864d0ef219fc36c86bb153a1bc401b8107046216c42da852504ca07242c18511009a29c40a783df07ba06cc098404b86b601b422f8453007a01a4037807506d61ae4353804b0d51022e1b1895e80df159c3fb800e80d3003c01e806d08a6117c1ad85670fee01ca007c06d08a6015c0378567095601bc007814300da117c1ad806881131b342df86d080ef0a3402d403d80e200342b380770fee159c038806d08a6117c1ad8531043601fc28787570e561b443ac86b30dd600f452c407780b201c4036845308be10e41ad856701061d5c39587030da21d6438c888b00ee12ac37540838a1e142c1a0872d0da61ad4382817b0ec9020638183410e0901fe1a0872d00f30dac35a40778a4a16f42f785830b7217841ec8129013a041c53882f3120d01d63ab87190dd61b44025875880e71cc437387150d9a012c399407180da114c2b3819b00fd01be036845f047a159c29840598ace016440c406d8ace14b2035c6a70d9e0d8436840438aae03742aa403f8dd6263c368402b862200fc0608a288053010c35840259152146c49e88a90a4600a4398802911520d740124029805622a4014851f128100a63a18569001200a413f87ee805722a429386a911520dd4015406780d609f413f87ef00cd01ae2b0802880cf22643da40298a92152c2588898804f00a4013806187820f0c142405f83c225aa02dc1cf12c2234a02cc9b50ace0ed4412405580aa0d4c47e808112d501561d58a4880a70f6c1ec86bd00f61aea024c3750e7d00c63b080310d661bac368885913061072019c033079500161a0800480830a141e08a0a807b041c29283ad00920d4403b82c503d900d600b87ef076609ec2a5401d8db608e4386400f84ee074c00e800f002200f401a80830242010416c83548087) (q (ReplayFast.packedGroup 5 0x1bc0368041000e0f9c3af8aa9004d00062b2800311ce015c00182a908ba022400182a908ba10e42b288e70a0600043ad875d0f2606e4002800d0dd62c543fb84050bfd0016359872b0ec200f402440018012000c15484390aca239c28180010116001439686af0e6e0d0425f800b0e7600cc033803d0b921b9c01280910392099428885b51035002e25f81b9001a1b9c58a87f70bfe006437f40058116000c15484390a0600142e480331406003c528400585ca00240458003055210e42b2850300021344005801b000a11dc0338a02800b022c17284d100021594001850311ce0aa421c800b000a12fc0f287cd012200f454040058006140c00087670f2e1c3c033800503921bd2005c2e50016003c37a87f70e1d003e0f389a080170724290800b0ece0036244805480170d045078b10800b0aa421c8565007a010c01284bd000900262b2800311ce015c1f0808f0eb5000e2b28003001600242b285310476086c15487f700062acc0008463099a132c2798061050a0f4c0688079073a003c02b400980061594004800b8992136c26c8027010900260018565055200242ac81ad0016132c27983e30509002e2b280030056014400540098aca14c41548003078601842a984d7099a06ac2318239012e0044006864b0aca14c41548463047221f421c8003097a2acc00b88a90026172400e800900290076166802906c21caa00bc5650a620aa4231823910fa10e400184bd156600f4555893f002b14941fd84eb0bbe1f8400b400d800200341a98351017a29b403440118006018426683c30aca14c415484630472025c0aa84d710fa069c0d081ab0aa6086c21c84bd15660e3c0088aab09662b2450180150756065c13185410c42178c2d785ed07f62a4c162884f002f071c01086ff03761c0a00ac87d11520cec07489c28023000c26b81a7099a2acc0008535007a0ecc44c801b0026172413c82a704b2004402f40139152009443e823f0f4a29442c985e5009e15cc4bf4009890a005c55540038aca000c3fb839d1566159401a80030fee0aa4298823b0002086c007805700f61724146801300121cac3598761007a0dd401140098006004c00d8565006a172414687f715660aa4298823b0002086c007805700f6073c21c8a01001200f4242802500460054029804a80370004006803d0ec20d043b440138aca00d400187f715660aa4298823b0002086c007805708aa01ec2e4851d0026007400d83410ece0114369401d8da201143ae401b8a3a073c00a80530d4e1afc2eb85cf13e9005614681cf005e112a007c5c9039e10e421083d908c6003c14681170a3a005436986a70da2) (ReplayFast.packedGroup 0 0x1b04018895d0006159447385030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1521558 : (runProg 6 (evenMask 217) (s1521558,get4 s1521558 0) p1521558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h32 h44 h59 h61 h63 h64 h76 h100 h105 h107 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1521558 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1321 u122 122),Z2565,Z3829⟩,⟨Z454,(R Z1528 u96 96),(R Z2751 u125 125),Z3968⟩,⟨Z849,Z1895,Z2909,Z4066⟩,⟨(R u6 Z1063 6),Z2306,Z3333,Z4151⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1378,Z2594,Z3876⟩,⟨Z599,(R Z1581 u96 96),Z2784,Z3999⟩,⟨Z894,(R u71 Z1994 71),(R u57 Z2953 57),Z4085⟩,⟨(R u71 Z1146 71),Z2360,Z3512,(R u71 Z1146 71)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1450 u61 61),Z2653,Z3918⟩,⟨(R u70 Z674 70),(R u65 Z1685 65),Z2810,(R Z4029 u76 76)⟩,⟨Z947,(R u57 Z2076 57),(R Z3183 u61 61),Z4114⟩,⟨(R Z1213 u96 96),Z2416,Z3589,(R Z1213 u96 96)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1480 u125 125),(R Z2694 u100 100),(R Z3944 u76 76)⟩,⟨(R u32 Z755 32),Z1749,Z2855,(R Z4047 u63 63)⟩,⟨Z1004,(R u44 Z2227 44),Z3293,(R Z4130 u107 107)⟩,⟨(R u121 Z1261 121),(R u57 Z2499 57),Z3776,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1346 u59 59),Z2570,Z3837⟩,⟨(R Z469 u76 76),(R Z1533 u96 96),Z2755,Z3974⟩,⟨Z863,(R u70 Z1938 70),(R u57 Z2918 57),Z4070⟩,⟨(R u70 Z1093 70),(R Z2326 u125 125),Z3372,Z4156⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1383,(R Z2619 u59 59),Z3896⟩,⟨Z622,(R Z1585 u96 96),Z2788,(R Z4016 u76 76)⟩,⟨Z907,(R u71 Z2003 71),(R (R Z3074 u59 59) u64 64),(R Z4102 u100 100)⟩,⟨(R u71 Z1153 71),Z2365,Z3524,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z308 71),Z1457,Z2660,Z3924⟩,⟨Z682,Z1701,Z2837,Z4033⟩,⟨Z973,(R u57 Z2083 57),(R (R Z3206 u122 122) u125 125),Z4118⟩,⟨(R u57 Z1223 57),(R Z2433 u107 107),Z3596,(R u57 Z1223 57)⟩⟩,⟨⟨Z391,Z1488,Z2700,Z3950⟩,⟨(R (R Z791 u76 76) u96 96),Z1763,(R Z2881 u64 64),Z4052⟩,⟨Z1034,(R u44 Z2231 44),Z3302,Z4138⟩,⟨Z1291,(R u121 Z2522 121),Z3784,Z1291⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1370 u123 123),Z2579,Z3859⟩,⟨Z493,(R u32 Z1537 32),Z2767,Z3981⟩,⟨Z873,(R u70 Z1946 70),(R (R (R u57 Z2929 57) u59 59) u61 61),Z4075⟩,⟨(R u70 Z1100 70),Z2332,Z3385,Z4160⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1389,(R Z2642 u123 123),Z3905⟩,⟨(R u6 Z638 6),(R (R u32 Z1612 32) u64 64),Z2797,(R Z4021 u76 76)⟩,⟨Z924,Z2025,(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4106 u100 100)⟩,⟨Z1163,Z2369,Z3568,Z1163⟩⟩,⟨⟨(R u71 Z312 71),Z1465,Z2677,Z3930⟩,⟨(R u71 Z720 71),Z1724,Z2844,(R Z4038 u107 107)⟩,⟨Z979,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3247,(R Z4122 u63 63)⟩,⟨(R u121 Z1246 121),Z2485,Z3616,(R u121 Z1246 121)⟩⟩,⟨⟨(R u65 Z405 65),Z1499,Z2729,Z3957⟩,⟨(R u65 Z828 65),(R (R Z1797 u100 100) u107 107),Z2890,Z4057⟩,⟨Z1041,(R u44 Z2236 44),Z3317,Z4143⟩,⟨Z1297,(R u121 Z2529 121),Z3792,Z1297⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1374 u123 123),(R Z2589 u122 122),Z3868⟩,⟨Z528,Z1575,Z2780,(R Z3992 u100 100)⟩,⟨Z884,(R u70 Z1951 70),(R u57 Z2948 57),(R Z4080 u107 107)⟩,⟨(R u7 Z1116 7),Z2356,Z3495,(R Z4164 u63 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1410,Z2647,Z3912⟩,⟨(R u70 Z667 70),(R u65 Z1670 65),Z2803,(R Z4025 u76 76)⟩,⟨Z931,(R Z2062 u100 100),(R (R Z3179 u61 61) u64 64),(R Z4110 u100 100)⟩,⟨(R u32 Z1181 32),Z2377,Z3574,(R u32 Z1181 32)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1476 u125 125),Z2684,Z3936⟩,⟨(R u71 Z727 71),(R Z1742 u100 100),Z2849,Z4042⟩,⟨Z1000,(R (R Z2169 u108 108) u122 122),(R (R Z3260 u123 123) u125 125),(R Z4126 u107 107)⟩,⟨(R u121 Z1255 121),(R u57 Z2490 57),Z3706,(R u121 Z1255 121)⟩⟩,⟨⟨Z424,Z1516,Z2745,Z3963⟩,⟨(R u65 Z835 65),Z1883,Z2902,Z4061⟩,⟨(R Z1051 u69 69),(R u44 Z2241 44),Z3321,Z4147⟩,⟨(R Z1317 u122 122),Z2541,Z3806,(R Z1317 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1322,Z2566,Z3830⟩,⟨Z457,(R Z1529 u96 96),(R Z2752 u125 125),Z3970⟩,⟨Z854,(R Z1900 u69 69),Z2910,(R Z4067 u107 107)⟩,⟨(R u70 Z1086 70),Z2317,Z3335,(R Z4152 u63 63)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1380 32),(R Z2615 u59 59),Z3877⟩,⟨Z610,(R Z1582 u96 96),Z2785,Z4000⟩,⟨Z895,(R u71 Z1997 71),(R u57 Z2954 57),Z4086⟩,⟨(R u71 Z1148 71),Z2361,Z3515,(R u71 Z1148 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1451 u61 61),Z2654,(R Z3919 u107 107)⟩,⟨(R u70 Z676 70),(R Z1687 u105 105),Z2812,(R Z4030 u76 76)⟩,⟨Z949,(R u57 Z2078 57),(R Z3184 u64 64),Z4115⟩,⟨(R Z1214 u96 96),Z2418,Z3591,(R Z1214 u96 96)⟩⟩,⟨⟨(R u1 Z373 1),Z1481,(R Z2696 u100 100),Z3945⟩,⟨(R u32 Z758 32),Z1752,Z2857,Z4048⟩,⟨(R Z1025 u5 5),(R u44 Z2228 44),Z3295,(R (R Z4131 u63 63) u107 107)⟩,⟨Z1263,(R u57 Z2503 57),Z3778,Z1263⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1347 u59 59),Z2571,Z3839⟩,⟨Z478,Z1534,Z2758,Z3976⟩,⟨Z866,(R u70 Z1940 70),(R u57 Z2926 57),Z4071⟩,⟨(R u70 Z1095 70),(R (R Z2327 u105 105) u125 125),Z3373,(R Z4157 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1386 32),Z2624,Z3897⟩,⟨Z625,(R u32 Z1589 32),Z2793,(R Z4017 u76 76)⟩,⟨Z913,(R u71 Z2004 71),Z3096,(R (R Z4103 u100 100) u107 107)⟩,⟨(R u71 Z1155 71),Z2366,Z3563,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1459,Z2663,Z3926⟩,⟨Z686,Z1705,Z2840,Z4034⟩,⟨Z975,Z2086,(R (R Z3207 u122 122) u125 125),Z4119⟩,⟨(R u57 Z1225 57),(R Z2482 u108 108),Z3613,(R u57 Z1225 57)⟩⟩,⟨⟨(R u65 Z396 65),Z1490,(R Z2721 u61 61),Z3952⟩,⟨(R u1 Z798 1),Z1784,(R Z2884 u64 64),(R Z4053 u107 107)⟩,⟨Z1035,(R u44 Z2232 44),Z3304,Z4140⟩,⟨Z1292,(R u121 Z2523 121),Z3786,Z1292⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1371 u123 123),Z2583,Z3861⟩,⟨(R (R Z522 u76 76) u107 107),(R u32 Z1540 32),Z2768,Z3984⟩,⟨Z878,(R u70 Z1947 70),(R u121 Z2943 121),(R Z4076 u63 63)⟩,⟨(R u70 Z1102 70),Z2335,Z3408,(R Z4161 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 Z1392 32),(R Z2644 u123 123),Z3906⟩,⟨(R u6 Z644 6),(R (R u32 Z1613 32) u64 64),Z2800,(R (R Z4022 u76 76) u107 107)⟩,⟨Z925,Z2028,(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z4107 u100 100)⟩,⟨(R u32 Z1168 32),Z2371,Z3569,(R u32 Z1168 32)⟩⟩,⟨⟨(R u71 Z313 71),Z1466,Z2678,Z3931⟩,⟨(R u71 Z721 71),Z1727,Z2845,Z4039⟩,⟨Z981,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3257,(R Z4123 u107 107)⟩,⟨(R u121 Z1249 121),(R Z2486 u108 108),Z3617,(R u121 Z1249 121)⟩⟩,⟨⟨(R u65 Z411 65),Z1512,Z2732,Z3958⟩,⟨(R u65 Z830 65),Z1803,Z2891,Z4058⟩,⟨Z1043,(R u44 Z2237 44),Z3318,Z4144⟩,⟨Z1298,(R u121 Z2531 121),Z3801,Z1298⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1375,(R Z2591 u122 122),Z3873⟩,⟨Z580,Z1576,Z2781,Z3993⟩,⟨Z886,Z1952,(R u57 Z2949 57),Z4082⟩,⟨(R u71 Z1139 71),Z2357,Z3500,Z4165⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1416,Z2648,(R Z3915 u100 100)⟩,⟨(R u70 Z668 70),(R u65 Z1673 65),Z2805,(R Z4026 u76 76)⟩,⟨Z937,(R Z2063 u100 100),(R (R Z3180 u61 61) u64 64),(R Z4111 u100 100)⟩,⟨Z1190,Z2381,Z3575,Z1190⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1477 u125 125),Z2686,(R Z3938 u63 63)⟩,⟨(R u71 Z730 71),(R Z1743 u100 100),Z2850,Z4043⟩,⟨Z1001,(R u44 Z2224 44),(R Z3261 u125 125),(R Z4127 u107 107)⟩,⟨(R u121 Z1257 121),(R u57 Z2493 57),Z3756,(R u121 Z1257 121)⟩⟩,⟨⟨Z428,Z1517,(R Z2747 u125 125),Z3964⟩,⟨(R u65 Z837 65),Z1886,Z2903,(R Z4062 u63 63)⟩,⟨(R Z1053 u69 69),(R u44 Z2243 44),Z3325,Z4148⟩,⟨(R Z1318 u122 122),Z2562,Z3826,(R Z1318 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1344 u59 59),Z2567,Z3833⟩,⟨Z466,(R Z1530 u96 96),Z2753,Z3971⟩,⟨Z858,(R Z1901 u69 69),Z2911,Z4068⟩,⟨(R u70 Z1089 70),(R (R Z2323 u105 105) u125 125),Z3339,Z4153⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1381 32),(R Z2616 u59 59),Z3879⟩,⟨Z616,(R Z1583 u96 96),Z2786,Z4007⟩,⟨Z896,(R u71 Z1999 71),(R u57 Z2955 57),Z4088⟩,⟨(R u71 Z1150 71),Z2362,Z3517,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1453 u61 61),Z2657,(R Z3920 u107 107)⟩,⟨(R u70 Z677 70),Z1693,Z2813,(R (R Z4031 u63 63) u76 76)⟩,⟨Z950,(R u57 Z2080 57),Z3198,Z4116⟩,⟨Z1216,Z2422,Z3593,Z1216⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1482 32),(R Z2697 u100 100),Z3946⟩,⟨(R (R Z786 u76 76) u96 96),Z1754,Z2859,Z4049⟩,⟨(R Z1027 u5 5),(R u44 Z2229 44),Z3296,Z4134⟩,⟨Z1269,(R u121 Z2516 121),Z3780,Z1269⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1349,Z2573,Z3841⟩,⟨Z484,(R u32 Z1535 32),Z2760,(R Z3978 u63 63)⟩,⟨Z868,(R u70 Z1941 70),(R u57 Z2927 57),Z4072⟩,⟨(R u70 Z1097 70),(R (R Z2328 u105 105) u125 125),Z3378,Z4158⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1387 32),Z2627,Z3901⟩,⟨(R Z627 u69 69),(R (R u32 Z1609 32) u64 64),Z2794,(R Z4018 u76 76)⟩,⟨Z916,Z2005,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4104 u100 100)⟩,⟨(R u71 Z1156 71),Z2367,Z3564,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1460,Z2666,Z3927⟩,⟨(R u7 Z697 7),Z1707,Z2841,(R Z4036 u100 100)⟩,⟨Z976,Z2117,(R (R Z3209 u122 122) u125 125),Z4120⟩,⟨(R u57 Z1226 57),(R Z2483 u108 108),Z3614,(R u57 Z1226 57)⟩⟩,⟨⟨(R u65 Z399 65),(R u32 Z1494 32),(R Z2722 u61 61),(R Z3955 u100 100)⟩,⟨(R u65 Z824 65),(R (R Z1794 u100 100) u107 107),(R Z2885 u64 64),Z4055⟩,⟨Z1037,(R u44 Z2233 44),Z3307,Z4141⟩,⟨Z1293,(R u121 Z2525 121),Z3787,Z1293⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1372 u123 123),Z2586,Z3862⟩,⟨(R (R Z524 u76 76) u107 107),Z1571,Z2770,Z3986⟩,⟨Z880,(R u70 Z1949 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z4078 u100 100)⟩,⟨(R u70 Z1103 70),Z2341,Z3410,Z4162⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1394 32),(R Z2645 u123 123),Z3908⟩,⟨(R u70 Z661 70),Z1640,Z2801,(R Z4023 u76 76)⟩,⟨Z928,(R Z2059 u100 100),Z3158,(R Z4108 u100 100)⟩,⟨(R u32 Z1172 32),Z2372,Z3570,(R u32 Z1172 32)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1468,Z2680,Z3932⟩,⟨(R u71 Z723 71),Z1736,Z2846,Z4040⟩,⟨Z992,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3258 u123 123) u125 125),(R Z4124 u107 107)⟩,⟨(R u121 Z1251 121),(R Z2487 u108 108),Z3619,(R u121 Z1251 121)⟩⟩,⟨⟨(R Z417 u105 105),Z1513,Z2738,(R Z3959 u107 107)⟩,⟨(R u65 Z832 65),Z1852,Z2892,Z4059⟩,⟨Z1045,(R u44 Z2238 44),Z3319,Z4145⟩,⟨Z1303,(R u121 Z2532 121),Z3803,Z1303⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 Z1376 32),(R Z2592 u122 122),Z3874⟩,⟨Z586,Z1578,Z2782,(R Z3995 u107 107)⟩,⟨Z889,(R u7 Z1977 7),(R u57 Z2951 57),Z4083⟩,⟨(R u71 Z1142 71),Z2358,Z3508,(R Z4166 u63 63)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1422 u76 76) u96 96),Z2650,(R Z3916 u100 100)⟩,⟨(R u70 Z670 70),(R u65 Z1676 65),Z2806,(R Z4027 u76 76)⟩,⟨Z942,(R u57 Z2067 57),(R (R Z3181 u61 61) u64 64),(R (R Z4112 u63 63) u100 100)⟩,⟨Z1196,Z2410,Z3577,Z1196⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1478 u125 125),Z2688,Z3941⟩,⟨(R u71 Z732 71),Z1744,Z2853,Z4044⟩,⟨Z1002,(R u44 Z2225 44),(R (R Z3263 u123 123) u125 125),(R Z4128 u107 107)⟩,⟨(R u121 Z1258 121),(R u57 Z2496 57),Z3763,(R u121 Z1258 121)⟩⟩,⟨⟨Z433,Z1525,(R Z2748 u125 125),Z3966⟩,⟨Z840,Z1889,Z2906,Z4063⟩,⟨(R Z1056 u69 69),Z2276,Z3327,Z4149⟩,⟨(R Z1319 u122 122),Z2563,Z3827,(R Z1319 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1345 u59 59),Z2568,Z3835⟩,⟨(R Z468 u76 76),(R Z1531 u96 96),Z2754,Z3972⟩,⟨Z860,(R u70 Z1935 70),(R u57 Z2916 57),Z4069⟩,⟨(R u70 Z1091 70),(R (R Z2325 u105 105) u125 125),Z3341,Z4154⟩⟩,⟨⟨Z88,(R u32 Z1382 32),(R Z2618 u59 59),Z3881⟩,⟨Z619,(R Z1584 u96 96),Z2787,(R Z4015 u76 76)⟩,⟨Z898,(R u71 Z2000 71),(R u57 Z2956 57),(R Z4089 u63 63)⟩,⟨(R u71 Z1152 71),Z2363,Z3521,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z301 71),Z1455,Z2659,Z3923⟩,⟨(R u70 Z679 70),Z1696,Z2834,Z4032⟩,⟨Z951,(R u57 Z2081 57),(R (R Z3205 u122 122) u125 125),Z4117⟩,⟨(R u57 Z1220 57),Z2424,Z3594,(R u57 Z1220 57)⟩⟩,⟨⟨(R u1 Z386 1),(R u32 Z1485 32),(R Z2698 u100 100),Z3948⟩,⟨(R (R Z790 u76 76) u96 96),Z1760,(R Z2880 u64 64),(R Z4051 u100 100)⟩,⟨Z1032,(R u44 Z2230 44),Z3301,Z4136⟩,⟨Z1290,(R u121 Z2519 121),Z3783,Z1290⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1350,Z2577,Z3854⟩,⟨Z490,(R u32 Z1536 32),Z2764,(R Z3980 u76 76)⟩,⟨Z872,(R u70 Z1944 70),(R u57 Z2928 57),Z4073⟩,⟨(R u70 Z1099 70),Z2329,Z3384,Z4159⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1388 32),(R Z2641 u123 123),(R Z3904 u76 76)⟩,⟨(R Z628 u69 69),(R (R u32 Z1610 32) u64 64),Z2796,(R (R Z4020 u76 76) u100 100)⟩,⟨Z919,Z2019,(R (R Z3100 u122 122) u123 123),(R Z4105 u100 100)⟩,⟨Z1158,Z2368,Z3566,Z1158⟩⟩,⟨⟨(R u71 Z311 71),Z1462,Z2675,Z3928⟩,⟨(R u71 Z714 71),Z1710,Z2843,Z4037⟩,⟨Z977,Z2161,Z3245,Z4121⟩,⟨(R u57 Z1229 57),(R Z2484 u108 108),Z3615,(R u57 Z1229 57)⟩⟩,⟨⟨(R u65 Z402 65),(R u32 Z1496 32),(R Z2725 u61 61),(R Z3956 u100 100)⟩,⟨(R u65 Z826 65),(R (R Z1796 u100 100) u107 107),Z2886,Z4056⟩,⟨Z1039,(R u44 Z2235 44),(R Z3315 u96 96),Z4142⟩,⟨Z1295,(R u121 Z2528 121),Z3789,Z1295⟩⟩⟩,⟨⟨⟨Z35,(R Z1373 u123 123),(R Z2588 u122 122),Z3866⟩,⟨(R (R Z525 u76 76) u107 107),Z1573,Z2771,(R Z3991 u100 100)⟩,⟨Z882,(R u70 Z1950 70),(R u57 Z2947 57),Z4079⟩,⟨Z1105,Z2343,Z3491,Z4163⟩⟩,⟨⟨Z161,Z1405,(R Z2646 u123 123),Z3910⟩,⟨(R u70 Z664 70),(R u1 Z1649 1),Z2802,(R Z4024 u76 76)⟩,⟨Z929,(R Z2060 u100 100),Z3176,(R Z4109 u100 100)⟩,⟨(R u32 Z1178 32),Z2374,Z3572,(R u32 Z1178 32)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1471,Z2682,Z3934⟩,⟨(R u71 Z726 71),(R Z1741 u100 100),Z2847,Z4041⟩,⟨Z998,(R (R Z2168 u105 105) u122 122),(R (R Z3259 u123 123) u125 125),(R Z4125 u107 107)⟩,⟨(R u121 Z1252 121),Z2488,Z3620,(R u121 Z1252 121)⟩⟩,⟨⟨Z421,Z1514,Z2742,(R Z3960 u107 107)⟩,⟨(R u65 Z834 65),Z1880,Z2897,Z4060⟩,⟨Z1048,(R u44 Z2240 44),Z3320,(R Z4146 u63 63)⟩,⟨Z1307,Z2537,Z3805,Z1307⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1377,(R Z2593 u122 122),Z3875⟩,⟨Z590,Z1579,Z2783,(R Z3996 u107 107)⟩,⟨Z892,(R u71 Z1993 71),(R u57 Z2952 57),Z4084⟩,⟨(R u71 Z1144 71),Z2359,Z3510,(R Z4167 u63 63)⟩⟩,⟨⟨(R u70 Z278 70),Z1428,Z2651,Z3917⟩,⟨(R u70 Z673 70),(R u65 Z1679 65),Z2807,(R Z4028 u76 76)⟩,⟨Z945,(R u57 Z2070 57),(R (R Z3182 u61 61) u64 64),(R Z4113 u107 107)⟩,⟨(R Z1210 u96 96),Z2411,Z3579,(R Z1210 u96 96)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1479 u125 125),Z2691,(R Z3943 u76 76)⟩,⟨Z735,(R Z1745 u100 100),Z2854,Z4046⟩,⟨Z1003,(R u44 Z2226 44),Z3291,(R Z4129 u107 107)⟩,⟨(R u121 Z1260 121),(R u57 Z2497 57),Z3775,(R u121 Z1260 121)⟩⟩,⟨⟨Z437,Z1526,(R Z2750 u125 125),Z3967⟩,⟨Z845,Z1892,Z2907,(R Z4065 u100 100)⟩,⟨Z1057,Z2304,Z3331,Z4150⟩,⟨(R Z1320 u122 122),Z2564,Z3828,(R Z1320 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1521558 ok1521558)
