import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (lf 1387141674337476628) (lf 15906513101) (lf 130307430383788)) (node (node (lf 1220629) (lf 11275477032) (lf 1220629) (lf 1220629)) (lf 136902151184553) (lf 972894631594852500) (lf 2056315)) (node (node (lf 2214830101) (lf 126456051843126) (lf 2214830101) (lf 2214830101)) (lf 35738356260913) (lf 123709890928845) (lf 3178761)) (node (node (lf 1035923583082487942) (lf 136354877866086) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 56630687948871) (lf 9445746397715736690848) (lf 3547567))) (node (node (node (lf 13490266249) (lf 3416479) (lf 13490266249) (lf 13490266249)) (lf 1396149973103861782) (lf 14966989007) (lf 16040960177)) (node (node (lf 47832447049751) (lf 14630920282) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311925) (lf 16711885013) (lf 14020088513050138345532)) (node (node (lf 8117414157133615939732) (lf 116561118134336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197744801) (lf 69825498701855) (lf 3195157)) (node (lf 101716168319113) (lf 44535120453641) (lf 130307497435301) (lf 3342673))) (node (node (node (lf 253969) (lf 12080685108) (lf 253969) (lf 253969)) (lf 9076626847213796245654) (lf 123709085573321) (lf 2023651)) (node (node (lf 10805747849) (lf 105564391079976) (lf 10805747849) (lf 10805747849)) (lf 864795044384964764) (lf 121510733373595) (lf 141304358887615)) (node (node (lf 14966579355) (lf 13422788680) (lf 14966579355) (lf 14966579355)) (lf 13624729795) (lf 140202699612319) (lf 3457321)) (node (lf 16040468655) (lf 7969930299079227113608) (lf 135805726941351) (lf 3277149))) (node (node (node (lf 270353) (lf 11275395112) (lf 270353) (lf 270353)) (lf 101717107974313) (lf 14698569875) (lf 1144050661371723958)) (node (node (lf 87421711769747) (lf 12080300084) (lf 87421711769747) (lf 87421711769747)) (lf 140200686117023) (lf 68725718605901) (lf 17249067233)) (node (node (lf 15100813469) (lf 17046683734) (lf 15100813469) (lf 15100813469)) (lf 125907571876035) (lf 123710025179345) (lf 3506487)) (node (lf 12953460905) (lf 5436448843) (lf 66527500738601) (lf 3408231)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 103916265447589) (lf 8707854109071898132676) (lf 8523735119)) (node (node (lf 10537312403) (lf 12215001142) (lf 10537312403) (lf 10537312403)) (lf 105016045559987) (lf 47834326425623) (lf 1040507)) (node (node (lf 6241361941) (lf 12886425664) (lf 6241361941) (lf 6241361941)) (lf 35738221944865) (lf 1008927827197264028) (lf 3195149)) (node (node (lf 1333096279248805896) (lf 139654620758136) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 127007083520195) (lf 15504007363) (lf 3260741))) (node (node (node (lf 630813) (lf 3539325) (lf 630813) (lf 630813)) (lf 105015777091763) (lf 16040714443) (lf 17248919729)) (node (node (lf 12282159251) (lf 15302008932) (lf 12282159251) (lf 12282159251)) (lf 1423205656265465884) (lf 16711885001) (lf 69826438225983)) (node (node (lf 4228128799) (lf 125357211287616) (lf 4228128799) (lf 4228128799)) (lf 141300197728417) (lf 69825364451407) (lf 3227927)) (node (lf 828755251310133384) (lf 12101424440460528091144) (lf 1062975421309026468) (lf 3473749))) (node (node (node (lf 1302673) (lf 13422862408) (lf 1302673) (lf 1302673)) (lf 35737953558581) (lf 14027432137) (lf 2056403)) (node (node (lf 14563844233) (lf 119858042454056) (lf 14563844233) (lf 14563844233)) (lf 69823350956063) (lf 8191345281055680184474) (lf 140204310388959)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15235375299) (lf 1144037465621381278) (lf 3211569)) (node (lf 1071961176731410598) (lf 972891882211803272) (lf 1108016365720846502) (lf 3375457))) (node (node (node (lf 1319057) (lf 12886007872) (lf 1319057) (lf 1319057)) (lf 12953526455) (lf 46734814781461) (lf 25233924152)) (node (node (lf 120407060603027) (lf 126455917625396) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866543) (lf 53332555767837) (lf 17249018049)) (node (node (lf 99517413531813) (lf 136354072559706) (lf 99517413531813) (lf 99517413531813)) (lf 117111747322053) (lf 123710025113761) (lf 3277117)) (node (lf 12148170899) (lf 5436448837) (lf 13282128667113555558440) (lf 3539303)))) (node (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (lf 846777897163571364) (lf 6376005711) (lf 16040911023)) (node (node (lf 117108525670547) (lf 12886089792) (lf 117108525670547) (lf 117108525670547)) (lf 855787295844221082) (lf 1540278906820018198) (lf 17114816699)) (node (node (lf 12684861595) (lf 14631256154) (lf 12684861595) (lf 12684861595)) (lf 11806208974138999439392) (lf 53332690034775) (lf 3326221)) (node (lf 10920940896786848227336) (lf 1035937878814244998) (lf 1603340847951945796) (lf 3424585))) (node (node (node (lf 1679505) (lf 3441023) (lf 1679505) (lf 1679505)) (lf 105015642841255) (lf 8781650092566125297862) (lf 140753462198448)) (node (node (lf 10805764245) (lf 16644186232) (lf 10805764245) (lf 10805764245)) (lf 103916399665325) (lf 51133398278219) (lf 14093884496544365527102)) (node (node (lf 6375596055) (lf 139650862661696) (lf 6375596055) (lf 6375596055)) (lf 9445602264933595545760) (lf 105784551419033653416149022) (lf 3195163)) (node (lf 12685025453) (lf 114912455614661) (lf 1612349146718330950) (lf 3408215))) (node (node (node (lf 1433735) (lf 15033475168) (lf 1433735) (lf 1433735)) (lf 66524816023607) (lf 1728595) (lf 1728691)) (node (node (lf 828750302433935496) (lf 136350717116456) (lf 828750302433935496) (lf 828750302433935496)) (lf 106115691405495) (lf 9224371956382669815962) (lf 9445881521099734106302)) (node (node (lf 10625612834976808796176) (lf 14228095060) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 55530505183301) (lf 1585320401457348688) (lf 3424565)) (node (lf 106114751783085) (lf 1486237360290627659) (lf 9076870067985174806694) (lf 3514795))) (node (node (node (lf 10403094675) (lf 14630838362) (lf 10403094675) (lf 10403094675)) (lf 16711622839) (lf 1531270608053633044) (lf 136905775325369)) (node (node (lf 120409073901723) (lf 12483739702) (lf 120409073901723) (lf 120409073901723)) (lf 7084410014100092207262) (lf 68725718556701) (lf 3219847)) (node (node (lf 810742502202318980) (lf 126458870415456) (lf 810742502202318980) (lf 810742502202318980)) (lf 7822338331541218279556) (lf 123709890896033) (lf 3244351)) (node (lf 837769598330101906) (lf 7315497029) (lf 1630370142700273738) (lf 3309929)))) (node (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 846777897163456660) (lf 7449731143) (lf 140203773452463)) (node (node (lf 14295670933) (lf 14228267092) (lf 14295670933) (lf 14295670933)) (lf 1126003273486450842) (lf 136904298930389) (lf 1711436586065690716)) (node (node (lf 14832378013) (lf 16644522104) (lf 14832378013) (lf 14832378013)) (lf 106115691389105) (lf 53332690001999) (lf 3260687)) (node (lf 92919941079177) (lf 44535120453701) (lf 195720318328900) (lf 3195211))) (node (node (node (lf 1417373) (lf 1106053) (lf 1417373) (lf 1417373)) (lf 135801968320663) (lf 12396576851988690042896) (lf 140753327751344)) (node (node (lf 12416458903) (lf 17046839422) (lf 12416458903) (lf 12416458903)) (lf 864795044787683500) (lf 104576584825608357357895706) (lf 141304358985919)) (node (node (lf 12819112095) (lf 123158724870216) (lf 12819112095) (lf 12819112095)) (lf 13356277955) (lf 123710025195679) (lf 3277089)) (node (lf 15906349229) (lf 114912455614601) (lf 196819964190790) (lf 3359067))) (node (node (node (lf 1695919) (lf 1089660) (lf 1695919) (lf 1695919)) (lf 66524279119913) (lf 14698586323) (lf 16712130743)) (node (node (lf 972878685320429704) (lf 12483723316) (lf 972878685320429704) (lf 972878685320429704)) (lf 106115691372719) (lf 68725987057755) (lf 9408965512754617893054)) (node (node (lf 12953329823) (lf 15301640278) (lf 12953329823) (lf 12953329823)) (lf 1459221259950293061) (lf 1585320401323032608) (lf 3359031)) (node (lf 12953460911) (lf 120410416439491) (lf 66527500755017) (lf 3457381))) (node (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (lf 12416622761) (lf 119311307415701) (lf 1153058410315055288)) (node (node (lf 981886983952629915) (lf 12214517814) (lf 981886983952629915) (lf 981886983952629915)) (lf 9371810785588483047582) (lf 123709890977997) (lf 3482023)) (node (node (lf 127005338443943) (lf 126459138850916) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 9445746397716005191888) (lf 3375425)) (node (lf 169328817668149) (lf 14832738507) (lf 8389501005) (lf 3285391))))) (node (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (lf 101716973740197) (lf 14832738501) (lf 1957999)) (node (node (lf 46732801187861) (lf 12080021521) (lf 46732801187861) (lf 46732801187861)) (lf 16711688377) (lf 990909030104334484) (lf 8523849851)) (node (node (lf 4093911069) (lf 136351656640566) (lf 4093911069) (lf 4093911069)) (lf 35738356260897) (lf 123709890928797) (lf 3211529)) (node (node (lf 1035927981128999046) (lf 15436054630) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1468220762757857351) (lf 9445746396616225063072) (lf 3178821))) (node (node (node (lf 7379454313395251101828) (lf 3441021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 170428060852246) (lf 16040730831) (lf 17248936145)) (node (node (lf 152835740385303) (lf 15033171985) (lf 152835740385303) (lf 152835740385303)) (lf 68723839311901) (lf 136904298930377) (lf 1711436585126035516)) (node (node (lf 1302559) (lf 12885606464) (lf 1302559) (lf 1302559)) (lf 141300197728441) (lf 52232909938767) (lf 3227925)) (node (lf 6789194545579406164104) (lf 57729796874309) (lf 129757741859012) (lf 3375445))) (node (node (node (lf 647185) (lf 12214902838) (lf 647185) (lf 647185)) (lf 9076653869361651826838) (lf 14027448521) (lf 2023635)) (node (node (lf 12416458901) (lf 109962437656616) (lf 12416458901) (lf 12416458901)) (lf 1564735) (lf 122610245066907) (lf 141304358756543)) (node (node (lf 12819095703) (lf 139651399532616) (lf 12819095703) (lf 12819095703)) (lf 14161600707) (lf 1144037465621479630) (lf 3506473)) (node (lf 12819226791) (lf 936859236700815496) (lf 131407143297191) (lf 3342685))) (node (node (node (lf 401425) (lf 12080701492) (lf 401425) (lf 401425)) (lf 12416639157) (lf 1744981) (lf 2039929)) (node (node (lf 102815008792731) (lf 119858847760436) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309487) (lf 68725718605853) (lf 17249067201)) (node (node (lf 123708011454621) (lf 123159932829786) (lf 123708011454621) (lf 123708011454621)) (lf 117111747289283) (lf 141302345490649) (lf 3522871)) (node (lf 7084346957107568115856) (lf 5167996997) (lf 57731139051561) (lf 3424615)))) (node (node (node (node (lf 106662426886276) (lf 3375481) (lf 106662426886276) (lf 106662426886276)) (lf 101716973625493) (lf 1695823) (lf 69826438291535)) (node (node (lf 12147925139) (lf 1523729) (lf 12147925139) (lf 12147925139)) (lf 138001528627387) (lf 52232641372183) (lf 8523833435)) (node (node (lf 6241624093) (lf 13423296584) (lf 6241624093) (lf 6241624093)) (lf 11806208975238779568176) (lf 995415378645057692) (lf 3244301)) (node (node (lf 1333122668064800809) (lf 17046683772) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 127007486189767) (lf 126459139875010) (lf 3342661))) (node (node (node (lf 147339658625040) (lf 3359103) (lf 147339658625040) (lf 147339658625040)) (lf 105015777091751) (lf 14966972615) (lf 15906513073)) (node (node (lf 12282224791) (lf 15435874321) (lf 12282224791) (lf 12282224791)) (lf 106115557187765) (lf 1117015867454554312) (lf 1720444884832075870)) (node (node (lf 6375612447) (lf 126456722931776) (lf 6375612447) (lf 6375612447)) (lf 141300197695665) (lf 69825364451359) (lf 3277079)) (node (lf 828759099802173576) (lf 12101532526851584983048) (lf 129757741613220) (lf 3490133))) (node (node (node (lf 1433745) (lf 14228168788) (lf 1433745) (lf 1433745)) (lf 31339772813353) (lf 15101206733) (lf 2056371)) (node (node (lf 14564139157) (lf 123156577386536) (lf 14564139157) (lf 14564139157)) (lf 69823216672799) (lf 9224371956933029675162) (lf 140204310388927)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (lf 8338874188302428700867) (lf 1144036915530023070) (lf 3309873)) (node (lf 1450033) (lf 1663051) (lf 1071983720075411622) (lf 3408225))) (node (node (node (lf 1450129) (lf 13422878792) (lf 1450129) (lf 1450129)) (lf 136902151184567) (lf 51132995510293) (lf 206716307046456)) (node (node (lf 120409073885339) (lf 136351522422836) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866527) (lf 68725987057741) (lf 141303956119745)) (node (node (lf 125905692598437) (lf 14630748250) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 123709890961617) (lf 3309885)) (node (lf 12550856883) (lf 6241787981) (lf 13282196222757233557544) (lf 3178857)))) (node (node (node (node (lf 1613957) (lf 3473785) (lf 1613957) (lf 1613957)) (lf 846777897163571348) (lf 7449747535) (lf 17114718415)) (node (node (lf 117110136283283) (lf 13422362641) (lf 117110136283283) (lf 117110136283283)) (lf 1126004373065261234) (lf 1540282755446259734) (lf 16846119099)) (node (node (lf 14832345243) (lf 15033909344) (lf 14832345243) (lf 14832345243)) (lf 106115691421873) (lf 53332690034767) (lf 3162383)) (node (lf 10920940896786848227336) (lf 1035941177416278150) (lf 195720318353509) (lf 3457353))) (node (node (node (lf 1286277) (lf 3473791) (lf 1286277) (lf 1286277)) (lf 105015642841239) (lf 1712209) (lf 130857723101360)) (node (node (lf 10134659209) (lf 1015825) (lf 10134659209) (lf 10134659209)) (lf 103916399665309) (lf 52232909905995) (lf 1720444884026638398)) (node (node (lf 6375858207) (lf 116561655005256) (lf 6375858207) (lf 6375858207)) (lf 9445602264933595480224) (lf 105785658228184424664121374) (lf 3244315)) (node (lf 15906250925) (lf 119310502125765) (lf 196819964199015) (lf 3424599))) (node (node (node (lf 1695879) (lf 15301910628) (lf 1695879) (lf 1695879)) (lf 66524279136297) (lf 5839167571) (lf 1126035161941164210)) (node (node (lf 972865490509791368) (lf 11275305000) (lf 972865490509791368) (lf 972865490509791368)) (lf 106115691405487) (lf 1810525) (lf 9445881521099733975230)) (node (node (lf 10805829789) (lf 139652204838996) (lf 10805829789) (lf 10805829789)) (lf 55531042054213) (lf 1585320401457348640) (lf 3473717)) (node (lf 11879702701) (lf 113813212455107) (lf 66527500755045) (lf 3375461))) (node (node (node (lf 14161191059) (lf 15033491552) (lf 14161191059) (lf 14161191059)) (lf 106115288703145) (lf 12544200348022960848916) (lf 141303956054201)) (node (node (lf 120409073868947) (lf 105565330604086) (lf 120409073868947) (lf 120409073868947)) (lf 9371810785588751548590) (lf 105180088500219139439820828) (lf 3350935)) (node (node (lf 1026915284316102788) (lf 136354475212896) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8412634141899923931268) (lf 141302345474209) (lf 3277119)) (node (lf 1482805) (lf 7315628109) (lf 1941613) (lf 3359083)))) (node (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 1499191) (lf 7449862223) (lf 1144045712428351662)) (node (node (lf 117110136348821) (lf 704529) (lf 117110136348821) (lf 117110136348821)) (lf 1126004372998078618) (lf 15101272277) (lf 1711436586065690684)) (node (node (lf 12684861589) (lf 1523836) (lf 12684861589) (lf 12684861589)) (lf 141300197744825) (lf 69825498701911) (lf 3293455)) (node (lf 101716705222823) (lf 57729259987013) (lf 130307497681093) (lf 3178833))) (node (node (node (lf 1679517) (lf 1089553) (lf 1679517) (lf 1679517)) (lf 7010591510958326464662) (lf 12396644407632502292496) (lf 1007699)) (node (node (lf 14563942551) (lf 98967321215016) (lf 14563942551) (lf 14563942551)) (lf 864795044787683484) (lf 122610379350219) (lf 141304358953183)) (node (node (lf 14966595743) (lf 125357748158536) (lf 14966595743) (lf 14966595743)) (lf 13624713411) (lf 140202833862863) (lf 3293473)) (node (lf 1062952877965025444) (lf 119311039013061) (lf 131407143526599) (lf 3391835))) (node (node (node (lf 927837191354318982) (lf 17046741118) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524816023593) (lf 14295916739) (lf 17114783975)) (node (node (lf 972878685320413320) (lf 105565196386356) (lf 972878685320413320) (lf 972878685320413320)) (lf 106115691372703) (lf 53332555816989) (lf 17249067257)) (node (node (lf 15100813471) (lf 15435874390) (lf 15100813471) (lf 15100813471)) (lf 1459221260487196741) (lf 123710025212121) (lf 3408183)) (node (lf 106114751766697) (lf 113263389532354) (lf 66527500754985) (lf 3506533))) (node (node (node (lf 12013756563) (lf 1106044) (lf 12013756563) (lf 12013756563)) (lf 136901614280873) (lf 121510330671253) (lf 136905708208312)) (node (node (lf 1286173) (lf 119858981978166) (lf 1286173) (lf 1286173)) (lf 9371806279240076607646) (lf 123709890977949) (lf 3514795)) (node (node (lf 127005875314855) (lf 136354743648356) (lf 127005875314855) (lf 127005875314855)) (lf 47834058006599) (lf 8302034753247350751392) (lf 3408193)) (node (lf 1387141674337476628) (lf 15906480331) (lf 68726792429645) (lf 3482023))))) (node (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (lf 103915996995749) (lf 15906480325) (lf 8523735143)) (node (node (lf 151736094523413) (lf 12080783412) (lf 151736094523413) (lf 151736094523413)) (lf 16711622825) (lf 990910679573102740) (lf 1024123)) (node (node (lf 6241394717) (lf 12214829110) (lf 6241394717) (lf 6241394717)) (lf 35738356228129) (lf 1008927827197329612) (lf 3227913)) (node (node (lf 1035927981531652230) (lf 139653412798566) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1468229558850879559) (lf 15504023779) (lf 3195205))) (node (node (node (lf 237585) (lf 3473789) (lf 237585) (lf 237585)) (lf 1396149973103861782) (lf 13893198023) (lf 16040730801)) (node (node (lf 152837887868951) (lf 15033573472) (lf 152837887868951) (lf 152837887868951)) (lf 68723570810909) (lf 15101272265) (lf 2089087)) (node (node (lf 2214846491) (lf 119859653066816) (lf 2214846491) (lf 2214846491)) (lf 106115557105825) (lf 69825364451415) (lf 3277077)) (node (lf 828759099802173604) (lf 44535120437257) (lf 129757741858980) (lf 3391829))) (node (node (node (lf 647199) (lf 1523845) (lf 647199) (lf 647199)) (lf 9076653868811560468630) (lf 15101206735) (lf 2023603)) (node (node (lf 14563942549) (lf 116559507521576) (lf 14563942549) (lf 14563942549)) (lf 35738356211743) (lf 122610245001371) (lf 140204578824383)) (node (node (lf 14966579351) (lf 14227783764) (lf 14966579351) (lf 14966579351)) (lf 15235342531) (lf 1008928926708908190) (lf 3522857)) (node (lf 16040452263) (lf 972888033719779464) (lf 135805189808295) (lf 3318163))) (node (node (node (lf 663569) (lf 12214919222) (lf 663569) (lf 663569)) (lf 136901614297269) (lf 51132995625029) (lf 25233924200)) (node (node (lf 120407194837147) (lf 123157382692916) (lf 120407194837147) (lf 120407194837147)) (lf 105015911309471) (lf 53332555767885) (lf 141304358772929)) (node (node (lf 15101075617) (lf 125358956118106) (lf 15101075617) (lf 15101075617)) (lf 125907840311491) (lf 123710025179297) (lf 3211577)) (node (lf 12282405043) (lf 6241755211) (lf 66527500509225) (lf 3457383)))) (node (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (lf 103915996881045) (lf 5436465227) (lf 17114718439)) (node (node (lf 14295408787) (lf 1523857) (lf 14295408787) (lf 14295408787)) (lf 103916399648923) (lf 1540282755446358086) (lf 1007707)) (node (node (lf 10805813403) (lf 14228602964) (lf 10805813403) (lf 10805813403)) (lf 11806208975238779568160) (lf 1008927826794610844) (lf 3260685)) (node (lf 1333122667527872520) (lf 127007486173379) (lf 1876069) (lf 3227975))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (lf 105015777091735) (lf 16040714439) (lf 17248690353)) (node (node (lf 100615985488019) (lf 15436226662) (lf 100615985488019) (lf 100615985488019)) (lf 106115557187757) (lf 1794139) (lf 1720444884832075838)) (node (node (lf 4228112411) (lf 136352327729216) (lf 4228112411) (lf 4228112411)) (lf 7121298999747529801888) (lf 69825364418639) (lf 3293463)) (node (lf 828759099802157192) (lf 12101532530700077023240) (lf 1892455) (lf 3539285))) (node (node (node (lf 1695889) (lf 1089622) (lf 1695889) (lf 1695889)) (lf 66524279136309) (lf 15101206729) (lf 1859795)) (node (node (lf 12416458889) (lf 125355600674856) (lf 12416458889) (lf 12416458889)) (lf 1432179870104207390) (lf 9224371956933029609626) (lf 140203773386943)) (node (node (lf 53330676293663) (lf 126458065109076) (lf 53330676293663) (lf 53330676293663)) (lf 1613893) (lf 1843297) (lf 3375413)) (node (lf 167129056083984) (lf 6107537483) (lf 1108012517094375590) (lf 3440993))) (node (node (node (lf 1712273) (lf 14228185172) (lf 1712273) (lf 1712273)) (lf 12416639145) (lf 1531274456545771588) (lf 206716307046456)) (node (node (lf 102815008776339) (lf 12080611380) (lf 102815008776339) (lf 102815008776339)) (lf 140200551833775) (lf 68725987057693) (lf 17248821441)) (node (node (lf 125906229469349) (lf 139652607492186) (lf 125906229469349) (lf 125906229469349)) (lf 125908377215173) (lf 141302345474265) (lf 3162431)) (node (lf 12282388627) (lf 7315529805) (lf 7449976907) (lf 3211625)))) (node (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (lf 828761849185206420) (lf 7449731147) (lf 17114718383)) (node (node (lf 12147990677) (lf 13422960712) (lf 12147990677) (lf 12147990677)) (lf 9224227824150620029082) (lf 12617996332616565440534) (lf 139654822838458)) (node (node (lf 10805813397) (lf 15302344804) (lf 10805813397) (lf 10805813397)) (lf 106115691421857) (lf 69825498701915) (lf 3211535)) (node (lf 97318121824421) (lf 1035941177349128326) (lf 1603340847951945796) (lf 3490121))) (node (node (node (lf 1417349) (lf 3506559) (lf 1417349) (lf 1417349)) (lf 100617327796375) (lf 53331750412361) (lf 1153052362329948336)) (node (node (lf 12416376981) (lf 1187964) (lf 12416376981) (lf 12416376981)) (lf 106115557138605) (lf 104576584825608357357961290) (lf 14093884496544365527102)) (node (node (lf 10805829787) (lf 13422477384) (lf 10805829787) (lf 10805829787)) (lf 9445602264933327044768) (lf 123710025195727) (lf 3277083)) (node (lf 12684992677) (lf 110514274869385) (lf 196819561537606) (lf 3473751))) (node (node (node (lf 1433759) (lf 15436128358) (lf 1433759) (lf 1433759)) (lf 35737953542185) (lf 6107603027) (lf 17114800375)) (node (node (lf 972878685320429716) (lf 139649252048936) (lf 972878685320429716) (lf 972878685320429716)) (lf 106115691405471) (lf 53332555817045) (lf 9445881521099197104318)) (node (node (lf 106113677910173) (lf 14630469718) (lf 106113677910173) (lf 106113677910173)) (lf 55531042086981) (lf 12986944728738600452128) (lf 3506485)) (node (lf 106114751783081) (lf 120410416455883) (lf 57731273498697) (lf 3391845))) (node (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (lf 12953526453) (lf 1531274456545656852) (lf 140754200477912)) (node (node (lf 837756402579759250) (lf 109963377180726) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371810785588751548574) (lf 105181121531399715726917660) (lf 3416479)) (node (node (lf 1026919682631049348) (lf 15033401440) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8412670170696942895236) (lf 123709622460577) (lf 3309887)) (node (lf 33538930286613) (lf 14027432139) (lf 8389501029) (lf 3391851)))) (node (node (node (node (lf 145138219352073) (lf 3375485) (lf 145138219352073) (lf 145138219352073)) (lf 34638441930775) (lf 14027448523) (lf 17248936173)) (node (node (lf 7822230220957683957892) (lf 1187926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1548349) (lf 136903762026697) (lf 1711436586065559612)) (node (node (lf 14832345237) (lf 17047175294) (lf 14832345237) (lf 14832345237)) (lf 106115691323553) (lf 53332690001951) (lf 3326223)) (node (lf 101716168335497) (lf 40136939708425) (lf 130307497681061) (lf 3211601))) (node (node (node (lf 1679533) (lf 1187973) (lf 1679533) (lf 1679533)) (lf 9076653869361651925158) (lf 114912858317001) (lf 24831279186)) (node (node (lf 14563860617) (lf 100066832859176) (lf 14563860617) (lf 14563860617)) (lf 864795044787617948) (lf 138003676373211) (lf 141304358953151)) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (lf 14161584323) (lf 140202833862815) (lf 3408169)) (node (lf 11879702695) (lf 114912455598217) (lf 131407143526567) (lf 3440987))) (node (node (node (lf 1187857) (lf 1105937) (lf 1187857) (lf 1187857)) (lf 11511308769138242404392) (lf 14295916691) (lf 17114783927)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 140200686117047) (lf 51133398294605) (lf 141304358969569)) (node (node (lf 123708011454623) (lf 16643981398) (lf 123708011454623) (lf 123708011454623)) (lf 112713432342723) (lf 123710025212113) (lf 3424567)) (node (lf 11879686313) (lf 119860593524939) (lf 57731273269289) (lf 3539301))) (node (node (node (lf 14161240211) (lf 17046757502) (lf 14161240211) (lf 14161240211)) (lf 16711622837) (lf 990910679573217476) (lf 1153058410315055288)) (node (node (lf 1946378261) (lf 123157516910646) (lf 1946378261) (lf 1946378261)) (lf 1581121) (lf 121510733455565) (lf 3547567)) (node (node (lf 127005875364007) (lf 15301836900) (lf 127005875364007) (lf 127005875364007)) (lf 56630151028807) (lf 9445746397716005191840) (lf 3440961)) (node (lf 169328549208084) (lf 14027432133) (lf 15906676941) (lf 3359091))))) (node (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (lf 103915996995733) (lf 15906611405) (lf 7449927759)) (node (node (lf 151738242007061) (lf 12214255633) (lf 151738242007061) (lf 151738242007061)) (lf 9150449853405433594024) (lf 52232641470487) (lf 8389615707)) (node (node (lf 4093878293) (lf 139650191573046) (lf 4093878293) (lf 4093878293)) (lf 35738222010401) (lf 1008927827197329564) (lf 3178765)) (node (node (lf 1384489) (lf 16644014200) (lf 1384489) (lf 1384489)) (lf 113812943986883) (lf 15369789635) (lf 3227973))) (node (node (node (lf 630801) (lf 3506557) (lf 630801) (lf 630801)) (lf 170428463505430) (lf 14966972619) (lf 17248919761)) (node (node (lf 10671546515) (lf 15301640209) (lf 10671546515) (lf 10671546515)) (lf 1423172670715232284) (lf 16711950553) (lf 69827243663455)) (node (node (lf 2214846487) (lf 123158187999296) (lf 2214846487) (lf 2214846487)) (lf 141300197728433) (lf 52232909938719) (lf 3211543)) (node (lf 792726454291169416) (lf 12101532530700077023300) (lf 125909249589412) (lf 3424597))) (node (node (node (lf 148439304486928) (lf 12885991488) (lf 148439304486928) (lf 148439304486928)) (lf 1515577) (lf 123709085556937) (lf 2056419)) (node (node (lf 12416360585) (lf 11274993704) (lf 12416360585) (lf 12416360585)) (lf 69823350956087) (lf 9224371956933029675210) (lf 140204578693311)) (node (node (lf 14966841503) (lf 119860995244116) (lf 14966841503) (lf 14966841503)) (lf 14161633475) (lf 1144037465621479582) (lf 3178801)) (node (lf 16040583343) (lf 972891882211819656) (lf 1108016365720846534) (lf 3342687))) (node (node (node (lf 1187977) (lf 1523847) (lf 1187977) (lf 1187977)) (lf 106115288719529) (lf 51132995624981) (lf 206716307046456)) (node (node (lf 102814874558611) (lf 125356405981236) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866551) (lf 68725987057749) (lf 17249018081)) (node (node (lf 8265006124671624773776) (lf 126458467762266) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125908377182403) (lf 141302345490641) (lf 3178813)) (node (lf 12550840499) (lf 7315497035) (lf 13282196222757368004680) (lf 3506535)))) (node (node (node (node (lf 1220741) (lf 3424633) (lf 1220741) (lf 1220741)) (lf 6936804533563976614036) (lf 5436465223) (lf 16040911055)) (node (node (lf 99516339626131) (lf 12885426193) (lf 99516339626131) (lf 99516339626131)) (lf 105015911276699) (lf 1540282755446358038) (lf 17114816731)) (node (node (lf 10537361557) (lf 1523798) (lf 10537361557) (lf 10537361557)) (lf 11806208975238511067168) (lf 1826911) (lf 3293453)) (node (lf 1333122668064743432) (lf 927851487757353094) (lf 59930430971973) (lf 3375433))) (node (node (node (lf 1417361) (lf 3408255) (lf 1417361) (lf 1417361)) (lf 101717107859607) (lf 16040845519) (lf 140753462198480)) (node (node (lf 819742003734659206) (lf 16643981329) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115557187741) (lf 52233044189259) (lf 1720444884831944766)) (node (node (lf 4228112407) (lf 12885917760) (lf 4228112407) (lf 4228112407)) (lf 9445602264933595545776) (lf 69825364418591) (lf 3162395)) (node (lf 11879686309) (lf 12101532530700077006856) (lf 61029942616135) (lf 3359063))) (node (node (node (lf 1302663) (lf 14630821978) (lf 1302663) (lf 1302663)) (lf 35737953558569) (lf 8265082710607389065360) (lf 1859763)) (node (node (lf 14564139169) (lf 126455112319016) (lf 14564139169) (lf 14564139169)) (lf 1432213955031851038) (lf 9224362949183415074970) (lf 9445881521099734106334)) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (lf 46734412161093) (lf 53332690051153) (lf 3391797)) (node (lf 167130062790672) (lf 6107553867) (lf 1108016365720617126) (lf 3490145))) (node (node (node (lf 10134659219) (lf 1106006) (lf 10134659219) (lf 10134659219)) (lf 136901614297257) (lf 1531274456545771540) (lf 141303956299961)) (node (node (lf 120407194820755) (lf 139650057355316) (lf 120407194820755) (lf 120407194820755)) (lf 140200551833759) (lf 68725718556749) (lf 1157564758855778496)) (node (node (lf 125906229502117) (lf 125359358771296) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 141302345474257) (lf 3211583)) (node (lf 12550824083) (lf 6241755205) (lf 909421) (lf 3228009)))) (node (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (lf 846776247694688404) (lf 6375989319) (lf 140203773452495)) (node (node (lf 14295474325) (lf 14227767313) (lf 14295474325) (lf 14295474325)) (lf 1126004373065261210) (lf 123709622493385) (lf 68726792364093)) (node (node (lf 12684894365) (lf 15436562534) (lf 12684894365) (lf 12684894365)) (lf 141300197744829) (lf 53332690034719) (lf 3244303)) (node (lf 101716168335525) (lf 1646665) (lf 195720049893444) (lf 3539273))) (node (node (node (lf 1679493) (lf 3539327) (lf 1679493) (lf 1679493)) (lf 105015642742935) (lf 53331750395977) (lf 140753461969072)) (node (node (lf 14563860629) (lf 17046683665) (lf 14563860629) (lf 14563860629)) (lf 106115557138589) (lf 104576584825608357357961242) (lf 141304358985951)) (node (node (lf 10805829783) (lf 119860189937736) (lf 10805829783) (lf 10805829783)) (lf 9445602263833815416992) (lf 140202833862875) (lf 3178785)) (node (lf 15906218149) (lf 119311039013063) (lf 1612349146718330950) (lf 3490135))) (node (node (node (lf 1695903) (lf 16644087928) (lf 1695903) (lf 1695903)) (lf 66524816023605) (lf 6107619411) (lf 16712130791)) (node (node (lf 972878684649324680) (lf 100067638165556) (lf 972878684649324680) (lf 972878684649324680)) (lf 140200686117051) (lf 53332555817037) (lf 9445881518900173848766)) (node (node (lf 123705863954589) (lf 15033172054) (lf 123705863954589) (lf 123705863954589)) (lf 1459212463857270853) (lf 1585320401457250336) (lf 3522869)) (node (lf 11879702697) (lf 120410282221763) (lf 57731273498665) (lf 3424613))) (node (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (lf 136902151184565) (lf 121510599237829) (lf 140754200477880)) (node (node (lf 981871590655615122) (lf 116560447045686) (lf 981871590655615122) (lf 981871590655615122)) (lf 9371810785588751483038) (lf 123709890978005) (lf 3449251)) (node (node (lf 100617059377319) (lf 139653010145376) (lf 100617059377319) (lf 100617059377319)) (lf 8412670172895966150788) (lf 141302345441441) (lf 3350935)) (node (lf 1387141674337476628) (lf 13758980293) (lf 7315693645) (lf 3457387)))) (node (node (node (node (lf 145140366835721) (lf 3391869) (lf 145140366835721) (lf 145140366835721)) (lf 170428463513655) (lf 14027448519) (lf 16040960209)) (node (node (lf 1237015) (lf 14630469649) (lf 1237015) (lf 1237015)) (lf 35738221977629) (lf 14564368585) (lf 14020088513050138345532)) (node (node (lf 14832607389) (lf 109964048269376) (lf 14832607389) (lf 14832607389)) (lf 141300197744817) (lf 69825498701903) (lf 3178773)) (node (lf 101716705222821) (lf 57729796874311) (lf 125909316706469) (lf 3260753))) (node (node (node (lf 918828892453732484) (lf 11275378728) (lf 918828892453732484) (lf 918828892453732484)) (lf 9076653869361651925142) (lf 14027448525) (lf 2056439)) (node (node (lf 14564139159) (lf 12483625000) (lf 14564139159) (lf 14564139159)) (lf 851282596235411612) (lf 122610379350171) (lf 141304358887647)) (node (node (lf 12819095707) (lf 136352864600136) (lf 12819095707) (lf 12819095707)) (lf 15235326147) (lf 140202699612367) (lf 3424553)) (node (lf 12819243183) (lf 972891882211819716) (lf 127008828350631) (lf 3490139))) (node (node (node (lf 139273) (lf 1187975) (lf 139273) (lf 139273)) (lf 106115288719541) (lf 14698569923) (lf 16577781943)) (node (node (lf 155033153011739) (lf 116560312827956) (lf 155033153011739) (lf 155033153011739)) (lf 140200686117039) (lf 68725718605909) (lf 141304358969537)) (node (node (lf 12953329821) (lf 1015894) (lf 12953329821) (lf 12953329821)) (lf 117111478853827) (lf 141302345490653) (lf 3473719)) (node (lf 12953460909) (lf 1679437) (lf 66527500738633) (lf 3359079))) (node (node (node (lf 7748434236364146507923) (lf 11274616849) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953526441) (lf 990910679573217428) (lf 140754200232120)) (node (node (lf 4093878299) (lf 125356540198966) (lf 4093878299) (lf 4093878299)) (lf 35738356260921) (lf 121510733455517) (lf 3383707)) (node (node (lf 819750800968704134) (lf 139653278580836) (lf 819750800968704134) (lf 819750800968704134)) (lf 56630687899719) (lf 9445746397716005126304) (lf 3522881)) (node (lf 169328817643540) (lf 14832771277) (lf 15906676909) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd342414baf8bea1a6a5d6c1e900152eae2fb83550b212d6e036806b16b52ea65d188ac974f079c4464ba5829e272e4e58046974701b40358031005e18345d0c6010c6526ee41689ba973f1a2430282c70d592e760a682c5061d2e6e13d81ac9733174c5cbc66b172b202c37f87df172718142d94b918a3622725c7c6030b652e364e4866a8e0f1c1c0154b8b80da01ac31c4b898a1e15fa5c3c06b00d2091c126832d05a222225c2c61b0c652e0e12b8b5316892e0637a8b7f901a19a25bec2d705252dee4118b798dee1d440fd49a5934a203a5bbc2d706652dd6123866896e7177c1a9859096e30a840fd49a9805614b429789a90e112dbe161829296db29242c84b6b8cd62da640687d58dea1f542c94b6785860a741994b6586fe12325b1c5f50b252d863328b5f90162d7637f87fd0c792d5e5ab881496b717cc31c4b5980d62c9a5abca4b08dd2d561238b5390462d4637b880f0cd12d3e34c8b4d903e1bd45a5c80d0cc92d2616e8334968f0b5c4464b4585421a725a1c9c10cd52d064d287d6967f0f0c44a4b3d86a616443ec846c85770cec1fb837685730aec01c82b8967711642654abd88962af259cc267166f05ec0d54b3588020ff42d14b3384ce08f2598c4070c012cbe2018370965b100c1bb4b2b8c2218da594c60d11592c9e017803100da180431c4b259286178c4bf4b238022004c42485dd0bc621544298b218b0a169a58fcb1d127a178c4674b1d8baa175c46147f38852107431b44b38d42207437f87f30ffa17c4259863c9637184c2218636963312942c04b178716171a58ac60d0b8d28163088a04962707841974b1184ae19a2587c9ed0cc92c363458aee961718e40e0862e961320c4583ca8d0cc92c163fd8792960717cc2d14b018a22154a57fca4310192bf637d881495f71eac2cc86fb0fb52be613e867895ef09f433b49d18dfe274257ac69915e728e440e4af18a362bbe16386ae95db146c5568aeb94421232574c8110f652b9e4ea848c95cb20b43d74ae3836a0852570ca130fa52b7e02382cd0ee71c643fc877295bb05b42d24adb86fe16c254cc41115312b661398a7c95af09cc52d4ad583ce0aac1084ad384e607841964ad18f8e1bce02386f30e391e3e3ef882d0f1d2b3e22b8511096d2b363d6875703ed2b2e3d288210f952b2630586aa958f099433d4ac581e60a6a561c5fd007d1d1637e87448e7f204439f4ab994721f4a100c20115721a72560ca4914212afe1b685a2957b17f431c4abb8cba0b7452e4ab993461d4255bc9a30f4d2ad61bf85b495670b4453d4ab182f61722557c1eb05ce2a1a556c51b0d5d2aae54a873c9553185c3674aa78d562a9651c87c89547070c02d4aa18dee1f324e9c9d310552a7e1328678953b2a5c3bd4a9b8a3e155c54cc4130d551d9e3b382a8952f20843a74a9590421f52549c6050b712a46280836908f92a3e3ac882d0ef12a3637b880e8e5f20643974a8b901e20443be4a898d5e106c3564a878d220a52542c81b0e612a0e1e9834a950328ec3574a7f891a10643554a7d83c20cd253dc1eb047d29e64f285b494ef111431a4a7586de00fa539c65903ca099411f47418df21d02538c63d0e9a20b43fe4a6f850219da536c60d0da129ae34e8a69901a299e410881e94cb1bd440f869c94c71a4416b89b494c31bd43f04a5f8a2a1aba52ec1e504be08fa516ca2d0e81296e0f0833694b3116427b84ca8eaf1bf43ab4a57850229560f081aa94a728ec3344a51901a293e410874f03f929360f282610481292e37d87aa949311c43ecc7d90ff61ea2523c1fd148b1eac3e88754948720843d24a4184f619ea51fc9db0ea528f6139816d034928ee4058a39905a20aa51bc5b1146b284c4054a3389b21a72518c37d0b6128be3c98a2d8ff6204a515c1ed001528a61358676944f0db41e44a25902619aa3cac6fb0f29288e1c0848d083616c2510c7b3102220c250fc277143b1ba433b478d90121e32291c4570a460e042464a1b8c1a18da4f5c9eb0e9d28663738674942f092c0fe85b5142b1d34509c82d0fbd28461a98596941f0ad401f4a0d8d1a115431e4a0b8b4e169420285ff007d28262d385a5080a0dc24fcc42d13f1281e30c842d00b52816307805a93f727ec1a08425071e016c1ed8449037e0fec3194a038cae194a500c5f50be127fe2fa89b10be220744fec82d0fe527ee21489f9838e016a4fbc6550db61b3a4fac68512e927ce1a6846c93e30d341a549ef8c261b3a4f6c7d513d7208440649e9843e16cc4f3c75f13cb1fec3f249e3810211ba4f0c08103f9277e07984ca93bb204c2c889db8df21f624ecc35308d9275e247846f13ab1ebc4e9c6ff0f4527463d7848c939f118422f800a939b07bc00549cb8e2a1bc601586f10e11272640686f50e9e07e24e3c21f138b202c4e1c82d0eb1270640589bf8dfe1f7c2d949bd86f212324ddc7df0b6126e6079800a936f1bcc3d049b583ce0aac14a49b38c9e19144ce49b185421a6a4d7c353127126b61c389ab87b20d2a4d4c6f1134f1c5402349a58d32268e37b882293431ff4416880a933f09b406c499d82f617324cdc099090126660b685a6932326444c7499384ae23ca4c8c991132605b44cbc8f3132b096c45e49939322094c128816d118126461238211131f2634479825711ad2636126825111b5) (ReplayFast.packedGroup 6 0xa846374c8d88a62272645c09f044132261b385a28dff00bc01686ff03ce322237fc02f005a1bfc644c6e30581273e42f883d139d1bfe36d86ff11120aac44888b5053a22c412884d318dd1f7e5a9869c8dff22d414e86910d6e134c32e86d90c061b6c458860d0d0a1a7440e881f0dfe1bd43ef880d16ea22b403580670096217c11e85b30302174c0d6816d1151321e0f582e7190b1a441494c83849231de4148c7098e701a4033827d0942315a631c09f0925304631d848e976f1bdc3a881f88eb31bfc3ac822296ab1b7c035806905ba09ac19a4b27813e123a37dc25118322224054809918211ade63184d3009a0124593855f0d861b6c37186b70a8a22c444884bf0df622241288669101a1bd440f8b55111a079c14d4b55916a22444428aaf8d0a2d1237dc50f18c62c9c36d88b10dc6134c2af8049009a151425f86fb0d7e1b0c35d8b55005e00b41318aae96ab22d4448889d005e00b45aa880b101a1bfc37a87af103e2edc557c2c1155e22325dbc1e5013208fc109809f053a123c31d869c96ab01b40358031005e19a4588863304b622144408bb702da1802593cc630df6134c5aa8889164e22c432e8c76964f22d4036806b18e6183445686850c722c9c2f98699103e1bd44068c79112a31f62ec866498f301b4033836d093e0f225aac4d30df6318c5aa889118f231f44584c81901a1bd440f8c7f8d0a1a6263ec8b50d0a0944036806b0c7217cc63dcb530d3131e632a8c77894219d263acae50f9131ce036806b0c6d2d565a388b500d601a419a8333053a31c45aa8283116131c6342869c98df19a4406868514c931b60f5829a98d716d4634cc650fc1319e3d88c658dea1ffc31e4c638df60134024854909ee152a629c68300da01ac6294c61986216da62fc69d105320a43ab81f898bb079c14a4c5b80da019c2f083c906da22a262cc29d0659315e04c80da98ab2bcc34e4c538c7218dc2f98c518c06313e34c8c4d95e61aaa609c06d00ce177c6094c4b8aa61a74624ca670f95311e161821e988b07ac1494c29810230a2621c73f0f9931060498216987f079c1494c3d9382199261dc3030aa530e604c828698530d34240475f9852194a37cc7e50df21d7c10f4a618c7a16cc53087fe937f26fc3d14c37843e30d6418875d90221d72619c5b3186320c4617c8110fc5306e0fc8a3f14212e0641a8a4b08d9275e5ae87a28ffb2e0423747a58cd6202c37f87fd14191bee28784d3009a012460d8c2f117215242a5855b097e1bec4eb87a5116a22c44488683183219a4405880d0dfe1bd4415881f15de1abc5a2869d11120b0c442829d111a079414a4c2f806200b428685370a1530b61288668985707ac4464c298012162a5d1c5851745309e3d888210ffd3096229837f06a612344ea846c984701b4033804d10be00c441e839506ee0f0a610c85f107a16240054c1f8102034a60ec1e50b0a194a60dc031005a12f42854c1980d2019c604c24701b11e9644c889d13ae22c437d850f09a6114c036806900ce0364069827f048e02044408bdd0f461e9437f86f50f5e2034246866b06f217946044aa19542203a4ebc0670df601a44eb80d8982f0aac17d4ae795ce2f7260ac8a9069a165a4ebc6fb113a134c4eb827d1109303e3d78a478dfe1f242a949d79132091c034806701a602045238bdc8df7027c44c889d08a6143c269806900ce1bec458848f13ae1ebc04086ff10162dd406d46fb9132134c2878c0f00d2019c016883d0df602a4138809d01b51bee04f8899113a114c03480670092217c44480af00de036c12382230ec21bec3db848e981f01a40338c0f182a22c413e80da982b027c44e845300da01a4033848f0f5e1bfc3d1880b08da0d3406d824704f219ac44085e518270f2444a4c1180d2019c024885f015e098c06d4c0f813e227404089d6953f196454f49d788a6275a606cae51015302e2f2866a97032e043d24c09878e225257ec7b715fa19aa603c6ff013e1ebc2474c0597ca164c3e986ff0fbe30042c6806d00d61b6c5d18637115a180c2d8837f09522252600c8b90d12300445284a30932225444c845318072fac5084c019172163428d8be50b261f4c37f882b17ff1a24036806b006200bc3558bfd8c022f825fdc29d03f12fe629b857e97ef114c2364bf58a2215425f9c06b00ce09bc59b4bf18c061aaa5f7cab90b252fb62c98beb96ba1f4a5f4c65517cf1b6c33b4be58bea22d2524c081149222d25f1c6ab17c3180c3194a498d0a17d452488990942127c458889515f7177c5eb4a4995f622c45f088a5094a227444a845314912f86273869910461bdc3d38bc597ba227257dcbc50952229444e889509ce0d4c57d8bdc97bf09ec33b4bdd88a611ba5edc58d16b12f6656d88ac9753174c5d44bd7961e164a4d0c63d1342199a59fc06d00ce178c59f4bc5978a22725eac3db09a12f4e0fb8b810e9d2f4626986a18d0a1a825e7c06b00ce17840d6888094932dcc1a98a48906f162c329477f906e0c3437ec6fd0efd2f361ed84ce97970dfc5e4c6050b612f1e28d86aa978b128c24c88951132114c1a98a490b312f0e34886d09347268c3eb4bc180d6019c13781ac977f174c3324bbd84be0cda5ddc4d309052ee61a88590976f01a4033804910be026410a80d103d207940574bb58d0a2eba5d9c4d31763)) (q (ReplayFast.packedGroup 6 0xf0a608cac30c711ebe405882d0f5e203c408883118221aaa6b1c38706c20f126b0c0e70529357e4a688991096174c2ed85d91296231449981e1065a0abc1568ac31abb00fc6adc36b0b453566123824d11be355e155832c958717fc561475f80fa1d7a6aac257049a248416888f69aa71a1434d4cbf808e32fc3a342f582f608f2179c8110fc616ca121c2f500aa0bca11dc2430c8a08ea558c65f156135462ec837f0cca30342494d4f90461f34276869d0206154a6a6c2cb1a9714bc3574d49871e107c21686329a8f0b944fc49c9939219a26a2c14705ed350e2e98d4194f2199a69fc2db015608fa69ec68f0d26247269dc96d0d222442504ca091a73004c2d34d378802113a69ac3990aa134ce1a989368df3177437c85b0954700645514d318c2a34be17486d09a5b075c30a86369a57003c00984809a5311544ec4d2786a61f62692c2ef0da528fe51f85929a1321e402d4cc38caa25721a3c4cb099a0d1c1ed487790ee21540054cbf90321c4a51fca3f03f12b861bf85d515c1314e19d83da95c316c45708590984f18f4613848c90bf003c00984828f4f22b43d388b90cb61bec34786b70c1a32fc36747a7916a2e1445888a9113a1bec269868310be229427b889908a6314c2ef88950bea1a6441188110f4e11b41a684a51825217e45a8683170a22c445688a9113a00b401884d30a9a146c286885f18a7330c332485f916a1a0c45886a500d601a4033804910be177c2f08895110217d462986990dde208c59c8811101e19a4123849f1a1134661bc8d189a472efc53cca791025348602380a30e321fe43954d1f887234763cd8d1b90321c4c02347d988da1f642cb4d19813e124268bc2e70489342606c80db00de02ba5c2cd0909422e1445c8bff8caa1b6c33a4b8589a61bec44e8bff1a1213dc45288ad116a01b4035804b009a1a945c286830be6181457a8bc69a2b208440f8d138d0a33025e3c683178d34462f98d0f8d061a62648c06d00ce0de41bf8c909a1b195445c4d0b90221f8c2da4d098d6e01b4034802d0062143437384a70b012eb641e885f1759341e24e8a269a0b20443d34d038d0632da5ffcd030cae227437d802d0062134c45a86850cea1b9c374850d112211645ff882f1042207c5a28c7311092ffe37388a50db622e428d86e91122195c5788bff11121614446869303d6194a681c02d0062340c2b684a10a191f5e40887d69a0701b403586370c1a22e468184a71149340e44e88b509a6146c62947ab88da1eac3e8875503f134061a083da99ff1b7c33c4cfd8d26223267dc6e9193533e62eb85968f2320443c84cf78d2633d60f58cf385a20a4a678c2c319dd322e1618c8a99df1814356478190461d7411047638f021d8a676c6890d59068e0b681a299d701240168ce980f603d2673c83d10be002a515c83d10be28aa672c683169d338e0f2865299c309fc1964cb7904232da66fc00900ea2f5237dc02d00621bec2854731808e1c5440d873101bd33764f287b499b701b4033885f009a0f1c1e4835f0729336634689a099af28ec3554cd583e2194a669c68b0a2a199c668c80f102220c4667c6050d55333632a86749937195c33a47b38c0a22b237dcc9b005a00c428486b700da01a42c087b30dda1b9c44888b104ae1bea3d9c6b700da326c034802d006214242c086e70f6622c265ec6e111711ece66686b700da326c034802d006214242c088a1116a1a1c3d988a900ce134c2ef8895078e1b841bc88b9113a149422b85f50d3232f44114ccd8d6e01b464d8069005a00c42848581114222d434387b31152134c3738cc51161332e4118cc990221f5c2c94cc794d219b2662c66719872034410881f198317d434c4cb58bb232d23d9c6b700da326c034802d006214242c087b3117232fe147888c8f671adc0368c9b00d200b401885090b021ecc65dc6e711611ece64d88a1113a115c2928cbb106220443d9880f091e19a404f8c18997700b40188c9b0a16228445a8687113a115c2928a27112a1abc3558603197e20443d9880f197532fe45a88a10d0e227422b852509a61ef441184b50bda1a6265ec8110f66123265dc665091a123c33485d906f2087445688891973161432f85c6996f207c34c4cb5912a289e0368067144d32ce3328cb195fe11b237dc6fb110932be63a848c995b16144cc4cab959a11ba654caeb0d55329e32c82650ced283625288948e2f1c5c02347ff90421ffc5064bd98c0618345ec4ca586fe1242651c5d90daf0dfc51b86648dab1b5431f86d6994303f406f4c9f8736199264ec09f01a1326e64d802d0062126c2854c9b805a00c42844c99873e154264bc37f137312343da87fb0fcb1f942d847cf8c0618d237fc2c306591bde55285528deb176445646bd8fa21f3a147c031005a0a3c3708508851f1b8445a86ff05ce222416b88910d7a1a4435b84d310be00c4016883d0a1a11644dc8653139a079c147888509a20a84124833b0d0a1a7440f88230dea1bdc406875103f6020424084a1192b19a445849b98dfe0b9c44482d711221b0434886b713ee22c41288669116a193c34884d310be20f440686f5103e1a1434c869d0bea0a74454858713720a62649c00901e62f52648c3c111291bfe36d86fe991f20a435146ff8dfe22c437188b511221a44269829303d6079c4448885131a) (ReplayFast.packedGroup 6 0xc8c49985df12961b8c376895312a225245238d598cd2203c40888311bb1291e123824d1b690c8e3f288f70dd2253c3718953148e0c8c19489511ab21a0c6b4475190221d426b4cd69129d361e44c884b129a174c224894b158618ca523c6e312a61fac52386ed12a225243418d870c8e18fc34985c7128e0de428a89450d56376e22b8aea8bd3203c40888310d56147c2f44d87909621b46bccd87052532be2928946948f1b8c4a987e511ee1ba44a787eb112e1bb44a889490d06291c123827311be19a4406880f1042204440f88311b9a1aac6e2851f195d291e3418949129a0cb40a58ddb0d2635e44a3882b0a2a13645234ddb8aea25342e9894b065a22644258ddd0c6611246ed4ddd9132212c561810d052d1fd641087f49bb70cb43198ddb02d6057c01f4ddb835a0ef42d54dd9978e25123f5c1e10fd5374e08683308fd71fac30188991096374c15782ad080200fa6ebc65b1785375632a8bc29ba71fac5894d878c9e19146c347eb8fca23dc0f086e9129e1fac6e8c29d05560ca446f8d59139135a65a98d688fd71b8c4a989510d061ba44a787e511ee1bb44a488970fd6091c139866911be203440788211022207c6d9c8311b8a2a6e3418dcd0c1232ba3f5c5750dd2253c3f585df12961bb44a486e312a6254434187e511ee078444b832d1aba052c46f824d0cd2203440788211022207c3e688311b9a371454d8caf808e1c5440d87090f0a37223f5c7e511ee1b8c4a986ed12922544374894f03c2180c2ba87eb0c8e18fc34989470a2a13643028609129a17a42e3832d06f2052c4a2855308ae32ba3f5c9330dda25244a886e9129e1b8c4a981e10c0615d43f288f710da226442586050c1225342f4871302f20a4c32786451b651c4e01081aa8bd31a0c0c38897048e09cc46f8669101a203c4108811103e20c46e280470e2a1c4c40d88190e121fac6e485f50bd136ce2e3838b071236ca6e7c36b0b5536166c2880c9b8f050414a4dc188ae2512589c27f065d15d613f85748e3b10cc2ab45758aea253c3f288f70e3a2c4c6e088df049a199c40688210e9e2fea6e0c71d05562c4a38ec27f0e391e4e023871510361c243c2c5f900551c763f288f70aea253c37189530dda25244a886830cca203c40888311b8a1f344068821103e078444b871d0d56147c023871510361c246e088df1b9a37246e3869d00560a741f6832d0296156238ec7e511ee15d44a786e312a61bb44a489510e3a24cc332880d10421d3c40f81e11b82237c126878502962fec19647858d0619944068821103e3734301880f102220c46e287cd10261fec3c98187112e2a6c02387150e26206c40c87090f0a1c046e485f31b9e18cc219855909d600741ad83ae9b9f17ec0154dcd89da372e152869c9b931a6c34c82a51b8f13ac0154dc58596370e29086ae9b8335744a585f503ce0aac34189490d3213644a38693052536fe08481fa9b67016c4e68db29b7b131c4a34db39b660a52387c02b0f8a1c3a6ddc5251b73115c2464db7823a15ea6d9c0ed00151f8e26c89468aeb1c7444c884b05021ba44a88db312a607841978335053a0abc156803f03c210043018945050224cc53786570cfe253456d86830fc21f8c4108811103e20c434d8bc70be625242ba8638880318c420086369b6b357446f4db38dd20a0432a86769b6304ec19a4daf94ce1ec238ec27f0e3936b60b183329b571a0c34d4da98c8a369e31f82929b3f25346cbc60512a51e1e40487868e3b1f9447b8d9f1aba237c38e8da70c8a18fc6d0894f049a19ac40688210e9e365a6d3c71d0fca23dc6cf8d5d11be19dc4a7824d0cd62034410874f03c2368a6d2c08103f5368e5fd832e9afb1e7440d87849acf00846b38d7c9b4312a433f4d9f83c2367a6b3c4a502ca036c6b383308cfb12a433e4d9f8e3a0cbc15582ad0042212c0ba81ac9b3b0de42494d9b80e2043c04e4d99804203426cbc1f91b2b0a741494d9386f20f1a6c8c6471b1f193c149471d83c21c726c6c68709b21a62385c70b005526de26985528e3b1f9447b871d053a0aac19488df0dd2253c6ac8b8c8e3b1f9447b8945072e225c196814b0dd2253c332880f10221f3441886e312a61bb44a889490d06146c54d8d4d0aae154c02384eb0e3a26dc21c4d8b80420f226c4c1e70521361e4e683890b8d3616410881f0d35359e0378d669b071ebc3324773808e1dcc1674d798d26251c28a8cce8eb31d644054d5f86c2168a6aec16d15a91f9644c884b04ce1f94320865f0cb225344a78d790ba617646af894b12660784010815f035a2b0c0b58d5c9b03052c2ab4d7f81e205226bec02102ca129406c4d7b86fe35de6bb85b49af31f9432f894d0cb2253c32e8953172a19926bbca350cc935d6374894e9ae71a4c14d47e584ce1f9450e894e9acf0aac157809c8fcb25146b389530d22099c0f5823d02f62534559809f1ae624cc2ec837f1aa2199428788130db21fec30187e49ae7359c4a9826703d608f40bb8ab310da226437181e1066a2c6c09b805a9ae304f414d4d6f88ae251a6b3c26703d608f40bd894d0c0a359a6b6c6ed1ad7113431b4d699132212c196829d055e0ab44a8869b007e17cc22486329acf099c0f5823d02f625340bb8ab310da22644258c3d0ba617644a589330152008469f800b00b60e1c1b08d658886))) (q (q (ReplayFast.packedGroup 6 0x168a4fdc01b13f534ee00d8d488ebf01ec3af4cdf88c2337a649c461192527fe34289fe9a6f127466d4cf18036351a38ac65f0e290bd632f82f499df09a469f4c1d8cbe3072629c5d70b25281e00d8a06839f018c0e741cd80c607320a8c06102a110ee032843a8873019421c4c358d0626c2597c6830d5928063428a0095ab09dc56a4b2d84e63572541c06d1a6d291e0098b2e940b004c596439580360e521c7c01b071d0e4600d83908727006c1c9437580260dd2011c0150045113e036844e813b003c04e41e380d6078a4fcc01b13f105fe00c817e815f005c057437180260dc20b3c06902cd060e00c8182830b00640c24181803206021bbc01306ed0dce009837282eb00440ba4173802205ca0b8c01102e120ae0078d9a903f0fdc629480f9a7a34ea15dc01305751c560f582f48e13047c286831b807a0b020aac27f12a2078418d863f0c86055416b895310da226416982d500b60b0c384894d140a251440786310c6e1fcc3f585f3088a1c544a4480f86361c244a6894502aa0b5c4a98683103e253c32286430c820b4447b886d11320b4c16a805b0586212c18b86ed12922ab44188811101e19a43328d55148e237c4a58ad50426022c4158169012a002c499803f07120d74541470982aa0b5c4a98683103e253c16888f705861c2461a4ca98042036261ac68319e1207e18d863f0c86055416b895310da226416982d500b60b0c140894503c21ba43f987e50cfe17cc3f589510e2a129c4a447158d062ab44178821103e1a6426984d91b790c6e0aa82d712a621b444c82d305aa016c161831b0e2a078450286370886111420f89331292171c2c28a6f1296253c34485df0cca203c4088831155a25125fdc1650afd1fee1618cec8e2b055416b895305861fec1238281129e19a4407881110621c5467647fb92a225340aa82d111ee0b5c4a982c30d061fec4a787150d5a1c264188811101e1c244a58a470cd12bee0af83368ff70c6c33b47eb885e108431b47e58c62108c31c471582aa253416b8d9686371c5418d894a8e2b055416b895312a21a0c37689490dd2253c16888f70586291c4a28a5315590c6e0aa82d712a6254434186ed12921c5444c886d05aa281418d86e9129e0c8418b82d300b60b0c3f285c7128a0e2c55689331062177c58347e590da212c323864f0b12002c2fa87e515f624ca3f2c29900e201d46cc4785843e30d4676474f961233b238ac15505a223dc16b895305862534374894f0e2a252c52389510d06253c5298cee8aeb15d4407471582aa1ba44a682d712a60b0c4a886830e13253c67788311022203c5df45e980420f1a2bac811106233b20aac1e102a90c8e19c85cc82ab17a449987fb129a0c8c3f585750fca23dc0aa865b0cae17044a9894f128a177c4a58a47147a237c3448669101a203c41088110e9e20c4355851b12921bb413f8da282ab17a449987fb129a0c8c2ba87e511ee21b444c87090e2a253c2ef894b0c1e28142c28a470f0a09cc46f8669101a20843a78bfb1132212c199815502ba2b0c31c8b35089d1e1619185e912661fec4a685750e2a253c30689530fca23dc2ef894b148e22644368a050e121fac19a815d19511c5653787098bd224cc3fd894d06461fac2ba87e511ee21b444b88991056252c374894f148e183450286ed12a6048c4a889490d0619a4406880f1042204440f88310d56147c28a8047128e1c5434980f1103626d438488df1b9237343c24c11954a155a415c5df1ae91fee2ba8899109617642ea894f1296078414086e90cee0cbc32082af055a00fc5618b350c711fde0a0829a8cfb1fec3fb45e984fe17a4415867d1af2254c60882ab11be1f9447b894f049a25443f58d59109617a46b34d79905618341914d619b0a19a2608c27f182132a66ac89508bd317a419386e90fca23dc6e8894e8bd320ac2d683970fd615d43f288f70dd2253c37186ed12a625444a486831822091c2f4866898232264436882b064628140f0815906592ebe28d8944939b008406d482b86461fac2ba8899109625344e68ca9053a0abc1568951007e20ac4a785d303c21124608894a905721b444c82811af225140f08449066a18e42fe83fb080e252c3428baf10462074408882d100220ac31e845108ae251c263850f085e04ec355805b0c2a254a654c9cd03c22c4a4e6c7e511ee25342ba86e9129e174c4a58a47139a0a7415589c911bd27364a685750dd2253c2e9894b06461874436889910962734323864b0b4616941b0836b02d6002c01f80e7052127362ba86e9129e25342e9894b0646187443688991096363c2d185a5139a0dac0b5803e86471fac2ba87e511ee22644258323195224cc6b0894d1bae254c6b4894f0bbe252c0f08631148e2b0c4a882af0666058c6ac4d698cae29ba6b0c5751132212c2ec85d5129e252c0f0863105022b0c157832e99530c8c3f585751132212c6b086810c8e18fc3498691128e254c6bc894f1ad20abc156803f1b0e171c4a2837908ae14946544d8783c2361a6b4c1e11ad135e631f8a6e9ad30c8c5894d6183c23584156889910960abc01f8323080135664a48d59129d19f614086570cf935860f083230aea21b4425832f0502253c6bc8333129a174c3188ddd12950c8e0f08322939b168c1b089cd1ac2002a191c7eb0aea1f9447b86e9129e) (ReplayFast.packedGroup 6 0x3c161f183569e070d4c22a8f0197d6164277fc8a5000a206277ec26504793bee37884170266269a77cc17b04de06a277bc6e9145129d623f8481023e29d2507cdb5141d3bd601083c49de717843334ef1800e005a777c16501b53bb62948ac89dd7003c00984849dd30d3423e4ee786de168a772c06500be0ebc4494ee38a521aaa770c1cf03253b7e29289589dbb112c2c14edb866615c431c4ed988aa12da76bc80d0ccd3b560ef86349da7073c0c549eb93d607ea768c81d0f7212d2767c9d708e13b360b2857c9d97114c4624ad188b213dc23f453195a214c2764c341084a0e3a763cc2f15b53b161a783a69d873b0c034806d0d6e160a761c06900da1602760cd1b0e02007a75fc02b0f413af612c825512593aee32b867a9d730d6c3c3870a9d6f1f346a78e250e0d3ad61a68bf69d67312434c4eb186760fdc1b94eaf98921552756cc490ab13aae1bf83a69d5311542364ea7829e04242a94ea588a626f21bec60b06fa31845644ea386da1202750c6570cb2240274fc0d701b204540b34e9d88ae319274dc09f1c853a66229848c9d2f12a433d4e958cae2172749c49d1cc93a2e74584c69d231c8c0434e8f81062f72746c46103da194a702c6091c093a2e0a084ce9d13054438887388ba305f42e84e058bc23812743c3f30de13a1621a837b07593a0e1fa844e9d0322140028007100939fe39c812702a11f8e27387e29cfb161455f4e7b9bf6391c2a987379a36040439b4e798232036a73bcaf30d5d39d621a837b07511f060998519134d13ce279870d0f8139ce6fe80869c4b13ac7124e718146124a733c6f11cce269a737c1df0c7139b630289809cd710d42ab4e698a362572703c26b1c0d399e28f8e47153213ac6f785569ccb0db423e4e6386ce11f2730cda508fd397e09485529cbb107c3174a7f8a5a29fa72dc41909192bae2968aeb1591391e28f8e469cb3146c7214df58cb237d272bc1310441395600f818e9ca712a433a4e5188a62582727cacd17b939364ed85929c9707b44044e4980be018c0c94df3844237cc0524e4795321542603cc0701a139162548c9a9c87114c2474e4188a61c6a71fc13b066538f60038005003138ee2c285a49c73109c40f4e37836a05c2272c4e909ca1bc271ac4690b2d38ce1a98d0508d938c62f18a109c5f269c1f886f09c5b22ac4e54e2b8bca24ea714ca95152e165c61481fc9c4f10cc2a84cd799ae199a26bc4d71c4b10dc2a84e2382960cca710c2590cd1387e2d385a3036e05c270ecb35089d386e2298df09c332b2c23649d193a2202a70bc8150d7a154270ac4351395384e141867e9453196451447338e461cca708c60518ca20bc3554e0f885a0e3a706c5850cae171a705c5850b45382620f844e9c0f196433c4e058b26269c2fb86f09c07193c11f4dff8cb237fa700c659094237fe13886789bef12846fb4dfd8e461c2a6fdc06500c2155a6fcc96f12b214444b248a19142001c00287c49bef0a0c33c4df584e219da6f9c7290e2d37c6632882e9bdf054438687389bdb13946f5c35508d937a6471851111c11cde39b81509bcf379c12d82571175379e460825911b537966f2825304b2235a6f2c8bb049a22f26f1c68b1221377e6ef8de112c614944ab4de18a2a146c4aa4ddf92ee2584288896c9bbb25cc26c89689bb3108421583c69ba30eec3194dc9902220b44018821185a36f65348bb49b6b026c15b82129b4717d447f4d9b828203da6c7c97709b225b26c3c97f0bc223526c2c42b072935d66ba8d798bea25fa6bac59112fd359e2fa85909abb242457788f09ab316444014d39802234e26aac5b51309151e008800f0429150e2a380570a853526029804f0a91351e341891c87830da41e04c93828a02ba547c5890b8d008e0338022947f00040f8487d8902047423e487b83d2117432948798d0e244243ac09901a921ce3e284d9103121960f4886490e30044007821890df006c00c85d090db3194435c5b509131224111486984e2235a433c27111fd21960498863842a084c0da817290c309540fc485d893a19ea42cca8f0615213e2eb8a3e907b1a4c649400b909a002a41cc84b10b920b6423882c9043210c410481b90b2206a40cc8511031204642b88109013216c40448079092201a402c8411009200e42988028ff320fc3fc47ef908a1fba3e2c84f0f89016e41e805a8eef20ec3bb4015801a0052011c00d0045007e02f801e803b017c00e405b9072016a003c00700b50016002805a801721bc005485d90da002a416c86900152086432800a903721ec005481990e6002a408c8790015202643e800a900f21ac005480590c6002a401c87500151fe6430800a8fdf219c00547c590e2002a3bbc85d00150146028800a809f013c005401b8036002a00cc0190015005600a800a80a7014c0054017802e002a015c7770055011e3e280468e771f1439d472d8f8a1cb2388c7f90e211c363fc870c8f3f1fe43cf47898ff21e223e8c8090fdd1ca640487288e472024391470590121c123ccc81b0f311c8640d87208edb20643b6471b90221c6a3ddc8210f751ee641687b88f7f1f443df47b78fa21eda31ec8070c792006402863c8e37200431e4719900618f2023c71b008d1c4638c804680571c44015470d8e1a00aa259c6850965306e2f18c1a967b175459e4d3f8b12)) (q (ReplayFast.packedGroup 6 0x193c00980110c1a21dc69c85a910a6174c5a14f5d8f8a35663468e9c9a73000c000860d10ee0a24408864f0be634e44298a3f8ba62daa3d5c64f0026004474d855b04ea156c12387ab10b6000c0008289102235643fc85e10cd6204c4f2864b0c8a28fc36886030c1a16cc43b4d5984fe156a3d5c55b00060004328864f0026004434487ab10be212c40d8f5d0b52356413f883e9ab3214c0018001051220441238669101a17844298a67152a000c00085f50d3235642328c649ebb193c00980111d3600d401b858d0c013d6e2f08f5a8f571a243d54f4f8c9e004c0018001002216a42f9869910353d2e0018001051219a440847ab800600043d5881a9e5b115c00547ab89a6000c00082891022156c123864f002600443d54d2b8252272a3d5cf4b0cd1156e001800105122044328864f0026003c0088f2d100a1eac41c848309a6156c42d8d2b105a3d1c40d86830cca3d2e4068a670d3217cc2d485f510a534ae001800105122044009800f0ca2120c26982570cd22034533881b180f1a0c5a2455b9e5a192c3228f5d1e963d3c7968f5d147e211c009800f0ca2000400187ab1072120c69582891022201432586450066003430986cf0a1e156c29f8f19109a1f1422b8b11180e202a7aec00f0c96191400686d10da61854309805b027605140684a3f85ae0b7451f4f5b84b22daa7acc9e517251eae0018001051220443d58f2d100a3d5c00080031e5a20143d58f591016270c4098741101a2a5c7a38f450ff207e414e8f5b0396062a7adc00300020cbc16187ef03d6087c4214f45801a00447a24f478006000414488110c9e00340088d3910a617847a34f598006000414488110cd2000c000828910223d5e006801104b23d1a3d5c00300023cb440288470f563d56150881a9ea717845b54f51828e050414b4f4f80b634c41768a3e9e9b050c0684f4b85d60bbc51f47ab8002000c7968805108e1eac42d82891022095c0058f4b108e000c00082891022192c3228033001e0034334880b102e270c57286fd1e9a034404f8e430a1e1b4c16182330442210a7a6c64b0c8a052c18682c30da6159478c4f4b8006000414488110c961914007800d01b6035c09b809f109a02bc334823310161b4c572850f1c851eae00180010512204412b87ab000600041448811001e003416386691016205c4e186fd04420c347a4c09f029603427a3c83f1e8b07840d64f439c862132795c6151e553d062e38f3f8b9a18440bf4f3d850a19e279dcccb13613cde1508c1a85130a2432284a71e6e19d279ccbb70ef93cde37382889e6b14945864f33894619d2798c0db01ae04dc0b34f2f904207944204f2b8c26016a794c42909a1398616b8844979b0b5c36f86d285130a2401980370ca214342508d2a90e339845b247ab9e4a2082144cf250ca2217c42580010006206c42884e7109a114c32780130022210c1448847179a21c4402824905421eac74dc5a710a51eae3228675095221241a987aa90e300d401981e704fa0af44384bcd90a20004001881b0512211c426865110be212c2738453179a208c38d80010006206c1448033001e003434387c51e523cac068867301a52f3600180010fde079c4028b450d061b6c42d42898dd20a247968840851b2d7440e428990a2194442f884b0002000c40d8f31053a210c42681f303e20a341448e9b10b60a0c5e64e9b89ce1a0c28d869d10462ba474d8f2e979b19443258645001e0034001803700021b4c3688c93085e03440ac8bcd0a893cc63258645001e003400180011e6620140f88f3110b60b5c36986d1192610bc14180d1065e05640e0805a9e6709dc4384f31909a210c00081f303e20a0c79780af026e0b541984f2f8a361a0c27384530c8a20ec007800d050619e406884a9029621242a987cd0f961f246828ae914ce28e4236848d1b9a37141a7837b13953cb60f388449e57192c3288c93015e04f42654f298c9619440b381351e32132a793ce1b15e13c960f588449e47052c2a94f21992e21da78fc427099d3c7642081e70fdd3c6e0688f198276059a78bc27d1e2b02641094f0d807600e43004e6199ba16d23c7c78f075931ae3468bd186fe2b362ee8c6a909f1f842da463d8ec618f2337c641109e25fc33785f30b4a262c32c890703e618fc3228247050624c415081f90e9a270c10f82c3123a0a6c14981b51e191d4e4988671854207e2337c98b0ea60d3432b898512c219bc3388643048e2b344a1837f050624c414288d50bba16d43f087e714862f443ca87b712a6114c5fb83a7091a134c27384330a1e15e44bb4bd18542299c54b8bd11cc12b36566828312612b364b08753109e25fc1b6895313160d3432c89070cae26143378671048e0a84566808303f2114c45b874d0eaa270c5728a4b0446028423684d309de139c3788977134e11341c085790a1e1232566c24712c2114c5668470909f1d4c1a686590cae25841238285109d3c4e22683c69e230ce41ca4f0f889a160a760c4570e35213e4c28907116e23542eb8cf90fa61f7450989c30e8a3554111818f06fe0e040508ec08ea707cc32b89850cde1904123898b050a0a0c46a8931054207e43a9874113ca387c4bf884f0bae17cc0c585b30396180c3184f0d82220b02785c7e10b653c2631f864505353c1e3268ee90b211e0616387811869) (ReplayFast.packedGroup 6 0x27c7c980d28eb30ba4149428985120aa4423884304922134425800300022044334880d08a63d9c632435b81e20a6a144c8430552211c426863d10a2000c0008811049219a440589c31f32127c42482890eb2118c33488170dfa205435e8813160a203454b883b197e1c0c3e089a7003a10d46cd8e851cea15447de85df07de1c943c4835a997f118c41d87211f7a366c65f8fba9f7b053c181808703f53eee3908463000600047dd80871eaa07ea7ddc29f1f730734188475983e60aa40c382870002000c3f7869105120b0c31e8229006a00cc007800d0eb2027c0688fb782ce3ea609a8fa88eb30004001884310220aa442382490eb219a27dac29d05290a260018001051220427c9c14b02ce04e409a8f928513210c154884704920a227d9c63d006d3ec6114829a9f270aa44238843049208a400180011f260c327d7cdf115dd3eb62738c069f5737145448df29f530b0414a4fa7882e16c27d2c6f10e4d320e2738c829f4709244144d2b8c2e34aa7d0c77b1f3f299c5a24f93853a0a543f74ccd838e0be231ec0010006002c7c984a70c7a333442d4773845200cc001800105861b4c3f785370ee53e3e2538ccd8dba333231ec00300023e3c425845310860aa44238249058e206c10f86830c793e761508249176e20c273bc68309be149473b8c069f370a841854f9984920b140508220951719a4545830c9f2f14b41bd848c9f2b0b041494f938006000440882a9108e210c1248669101a2a5c00180010ce2206a543c8430552211c12482290006000404f80af027a08840a182c70fde2a1c42d4f9185860a4c3f74f8f8006000424d881b1dd613dc3e2868708ae0aa442382a1108629c61248a7103f13e3609b80ae9f1729a46164e9b849219c26cdc5191cd51dce6cd829a85530004001881b0002000c15488570ee620e474d84a1006f00cc009800f006e120477584590a113a6e24c8e9a9cf7190433a47738552215c3b9885b0d06210c17e8f8910a2139c42684530a36386c6e28b5d0f461f2473d846e9f13129c74d4f87850612a47c2c6e90cfd21ce5bd869a85532114114800f00220aa442082ab042d0aa6421877310b6000c0008f790ff20aa443988529edf182468d4873802600447b7824d172e1dae00980110bb63dba154c8730bc20934333880d152a2a5c0fe81f91ea6041c17e883b05521dac3878f8387e2165a7c0c2cb044204c43574cc58bf616541f7869890e717844398683049a3312439c24d0bc2199c4068a9703f21a5c7a947ab90a2000400187ab10e53dfe4268f7d88a631927bdc669181a12427bcc27f1e8938d671a8c649eeb004c00885aa9ee311642414f6581ba0a523b4c2a90e1a1da27a3c38b07853cb66328eef8eb6087a74dc2831cc3003c0068eee8f57000c00084e710be116441c47739cc21b8c00080031036210c7968f711ef220447b282290026003c7a786d10c86196c74d8877109a324c335880d1016299c5728f4710a2217c3f787ab0ee618ec229869d10720a7424184bf05291dce0008003109a196c43b8e9b1eca19ac405850f0d4a1dcc7ba4f478a1e000c00085370f8a115c5b28f47100d3de636f8dd510891dce57282fd1076123c24680a107021dca7bbc5cf10a93dd674d8f73938e199a7b8cf2d0dc6398436a4f6d96ca21da72fc51d1cbd3d76050848e9e5b3cb44208229001e004410b82ab10890a9e3868769054d3cb6001800110863cac7968f4f1eba204402a800d00223db43068877030a176c41f81e1034d3dbe59088549d37000c00086410cb63a6c43b4f6d9eba000c0008811049a19ac4068f699ed2319274dc0130022174c74d4f5d85c2195436f86d3028a04ec007800d05060342796c00300023cb479582e11eba210c3018f6d0dc61b4a7b6c4510c76004c00780030002004432086550cb6204443b884d1eca114c41c848309a6206c334880d1026299c4f286990be616a44298f6b8ba616ca7aec003000215047ae4f69800600047b3c68510353d961148247049a3d862a388409ebb1f1422b884c9e9f1a444224f4b85560a4a796c68f1e5a1f127a1c09f1e853d1e007800d02ca12940694f2f87d20fac5fb4f258216041c5ee49b7829626da78ec17903aa072269cc5370da534ae30c805a938b05dc16c823a84530004001822910350a264e38668845334e440589c3045234ac42886ed108e0a244e28f6510b534e61148d2b10a21bb44238f4b0513000c00082891022095c1288f2e9a572714114800300020a24408854d0dde34ac7a58665048e3d1a695c845138a216c69c8a8d101628e440a86bd0d06203453386991e9e214c2fd8d2b0a42391c00180011076079c4028dcd139534ae3418e470d561abc341883b0d52353c6958552938b3c744068a6713893c7600180010512204411486e3108e3c9442182511e95271611486e110a20004001881b1a721a144e24d398ca2217e001800109a6139c42f8838938b08a437188470002000c40d8b451e391eae00080031eb9156e22b868718c908a62ad8d390c8a192c3d5885b0da208a442182c3048e087c4e28f608f57156c12387ab108e3d8440589c31ecb3c944218f63858e087a7b0c55b048e3d2a69cc55b048e3d2c3d588470006000469c885b0c06202c51c87ef03d6210c7afc2c719d934e6301855b048e000c00082891022)))) (q (q (q (ReplayFast.packedGroup 6 0x212c5148003000200cc4088669101a299c144865d10b60044114800f041e20147bb88469ed7204c4f28f6a9f6714942474f99888a18ba73ac29d000600040198811006a214c514881b1cea216c3418f7f8bea358273ac0010006206c0198811006a214c14482e7107e20345338e748e031c0400e4f49806a28444294f2b82963662019c03310a21b9c01988511787129c33f40338002000c1448659001e00342a68f4910b600cc7aa80d101561fbc36d8f2b17853d2600080031e92206a7b4ca95142100ce019800f001a3cc27a4c00100063dfc40280371096211c2738c071046209c57486bd0016003c006851b1cb23d242a94037806e3da27c9c60513712f0e1738bc29f230b244e54f898d163de629286ae9ed3000c0008f69102120fe514803510a60a24114866d177e178442a82f5107d3dd65338bb49ed300d4429800100063dfc402884716222034533881b1ecf0a845da4f5788ae14442474f55851208a401980bb02ce04e411f4eeb909a34ae1bf8d429453000c0008247145220e469588111efe20147758257108d3bae1238003000228a441c8d2b10223dfc7ab88049a57091c01bc289001e003470084a101b63bac2b98036945328a44118ae9151a3d9c42b8f551eea34aa7aacf551f1128a67c8885b1ef21ec47b4885705123dd45148f898002000c1238f7f100a0a24019800f001a211c12a883f1f323eca7bac0010006091c7bf880505121964114823f013e213472c88511f12211c12a883f1eea3e4c43b4fb3801a00440d44f919ed23e4442b4f799ed2215c7bc8d2b9f22216a42fcd2b10bd3ec636f86769f53139c5fb4f99846e034406b8139094e059a7bcc0010006091c7b488571efe20147bc87f904aa20b454a803510a63e1c71888489ef33da442b82471e8a3de44234f9388a6004c006800300023964248885106f20dfc40384a307893e4612382890cb22f9a7bfc2290a8d3de614486590452000c00085470cee201437388511eef3eb440d4f75851200340088ef89ed33d9c7b4880c9ecf091c01a8853051200340088bbf10aa3d9c01a88531edb17843324f699efe18ec7b44f67907e05ec0d44e61894a3982095c12902561aba7b0c42907b53d5651482889d0b1a144d84b2396a626c2514c2d110891dae0e18180806b28a442d80010006206c3b588571d0a20141448229006a00cc00980111dee16ac42382c10be6169c5908c350c8e21dc40e860514723e446764a2985121dac42b8659006a004c00886db145219dc2d38b2104de191c7b682ed05de078c02d8f2b0fd627da42fc1c50301210634d877394ce1dea3b5c76b10aa00440098b208ed73d84423800300021dcc3fc8b230ed608a4009800f0022217c2d485f310361a14333880d14ce1a6c4d8829d042e210242fc2890452003c008885f1082098c10a485f800600043b987f916461dac336880d14ce3d8442385ad05123d5442d8f6710bd3d5640989e5000600043b987f90ed62e4a42fc64d000600047b68f5510bd3db63238641051208a436886d31e5618540a281810489217e00180010dc2214440d885f18e13d9e17388449ec3000c00087730ff22c8c3b58667102627942d980130022169c30182890c82191c302885b0f571b8c3d54b238452091c12c8f608ee7000c00087731ef220b2421cc9d09211eae16e86d08ee7000400187ab100a095c3b947ab851208a4007801104c208523b9c003000208a400780110ee60a7410b8f5510091dce3b985f31ee91dce00180011e42206a154c40f08750a26421800300020a244088b230cd2202c4e182a9043d10462ac841108710aa61148773053a000400188430552211c3f782c710b61a445b747738002000c40d87730c82000c000828910220aa459180130022372434285a90be635823b9c00300020a2440882a9108e210c3f7881b185a203453382c710b61a44342869d0f561b843b94f218d0a3582144c28910823a16114800f00222a1a73ac29d1769366e2298cbf901a311e3428c6496470a244208229048e151a543c27d04291fde26f86870d391f0622a84df08dd1e263738c9a8c7b02844e54289909a18f4428828910b60aa44238843058e092410f875d10621d863448af08513213431e81f30552003c006800300021fbc34882890caa1e243e087610f6e2a1c42587f708a60ba4175805b015e034c06884a9050a19cc424817f1e561b3c287842b16ca3dda543c28909423eca3fbca87055207cc31e800100061fbc1448789001e003459180d30fee0342591ca870002000c3f78691027a3ec23fbc6550d2219cc3fb86d2950f1f043b087b7055207cc31e800100061fbc14487890caa1a44426800f001a02bc06980d1094212a4339884b1092375436984531a56143c7b647c1855207cc31e800100061fbc1448789001e00343e080d101a612a414287f91646212425086731086211c4268249188e212c22986550d22000c0008dd50da6180c28787f71a563c823fbc69104521fda3e0c1f305521f023c4c691045200d4019816702723ea2144c00100061fbc34888430c7a0aa4423824903e608a401a8033001e003440886691016205c4e186fd05121e241618a871f6e034a543c00100060aa4423881110860924334880b138607cc3e0c03500660b045434789908618f41548847049200cc007800d0442) (ReplayFast.packedGroup 6 0x17cc37d8ae50a36122c45284f71132302460fc34d0b451ebe60f84708d4f289c44a8d93115a01ac034806700923fc43538c591132114c513889500ba203440587af1486299c51c8ae51fd21244269846d116a0d3c341869d165e3c9477d46a798b2226451388951b2622b403480670092180c35386650cd2177c2f28247115222042c28ab11fdf036c06c806f015d1a9e22988ad101a202c5218a6715ca123c7f486a709a61e9c2368585116a2c0e1a68b030d313166036806b18b2134c37d84f7114a22d428d86831fe620343d78a670c061a64717c5f30c65316651388951b2622b47f48c59091e124c22883791fe6202c3d789c30c063fd471784891112197c2e385851fdd173e32085ce9c5f01a40338049048e38bc0048a8f01b2197c0574ff58bbe179445488810b0a2ac423e888906ce38bc1114ff3944e22546c988ad00d601a403380491fe3199433485e5048e38bc44081ab001205ec05780d898b3289c44a8d93115a01b403580690f622ba43db8a671062205433285df0bca22a444085850d121aac3578603058618cc55885f3111222d461686690d3622441238c589fdf364c33287a7101a2a5460a847c9fdb09640fe4feb8cbe194a513cd93144e1e9c7f4806d00ce00c41e383c906f20ce41bb8e2f0cd220344058a9715ca124c04f806900ce012c024804d01a6020404c81fd1d013fa603680690a1e146c2bd88a49c5f01a4033824701b2036c0378ce6944f01b40348067144e0f1c1e4889906f20d342298c090f621edc521881508e219a4040824701b53026229806d00d2019c24684910a1e146c04f88a50af6134c2368a43101a30243344d9380da019c7f38e2f1fd2202c5728fed112a3fac44c84531b2612327f6c37f0c0a26ea7f5c5ad19b53fa67f386649c5f38bc7f3c5ad00da019c02685d91fb62252717c51b114a0124025804d0a4a2284034850f00da15ec27b889908a622d434184d30a5a14bc02e8665196620345218a6708de343c34e81071c5d3f965df880d152a174c2cb4fe38872155a648c89908a61234648834d08da139c45a4fe188ba116c6734fdf813211fa7eec5f51a1d3f6e1e38f1107913f661a68c909aaf01ac0348d569faf097c1094fd583ce07944784fd383c218c27e8c65904de19da3b5c2410ed608fa7e5c2150422046c7e54fcf83ce08447e6c2b1056600fa7e5c1b9007d0e1628d86ab091a10641c24fc983de20827e3c2af01d604827e2c7bf10693f0e230845f10413f06203811f007d3efe0f38f149f7b131c2648693026a043407a47318f761a2c25a8ed90d5e105409680fd0e613eee22a89a09f6f120c2d082169f671f5c2cb4f77889a125c2bc4f5582f217225dcc5fb17711db6166876d0e0d10d671285510aa610d408189ca9e9f0b843694d698dbe35a27a4c889000a001c4104f458b0e20827a1c1e10c713c7e544812b134d3bc622686ed0b053bae32f85c70712006a755ca67155d39d622c8f1f16752b2e0418e3d15962f72730c249043d38f60a784e90aa5283e0358067034d00060008a0e9c6b00047784a75800229d26a4c0011c7901460008050809f000402740178002005a029c00100a5006600080188037000400d486f800221ba561c0011585282e0008a0a807f000401f4bf980da01a45fc4b6996d22efa662c40506e52e3634585250d5528a624f80d290bf00046a4485b822203d242bc66910ab115c5af48538c96084a428c5e1134121261268b8c834709cc0d1484783ce0bea422c52f05921aca41fc51b0aa10a2615086a2806b099c1688714801b099c11d400395fe11c2000c03510a60a24001800114520034138826d10221fe44238f52907738d452745478c3e15fa1cec37f0453115c288848c841f0de4019401188aa3192007c52d1591003600180010512003c32f8877006a214c32c8811177e204c4068a67152a08a42a388050cba216c0068a291e8a1fe467c803510a627943a085d305fa000c00085b303160e7430181cb100e35b4428883b1035003e00682890452003c42d82dd047e08f400886e31e9e1b44369814510bd00467a2800c801f00347a2800300021fe40078813108a2124006828905a220fc7c38856801f2154424800d05fa28a400180011f0e204433487ef101a003c533880510763984428400f8452003c00882ab041d20ee01a88530bc21d044ed8683107633146e6818b0e1e1d2c0e748558006000440d484d952a165a425c4571f6521260068849143a215a424c849145200d442985df0cda203454a8593006a214c0018001108f17d440d439d8bbe350c1ce818e80b710cc01bc1cb0c6500ce21983c2801b21140018001001a002a009cf691019003600080030066204401a8853006e212c5148669101a2a5400688490bbe3d22006c0371096000c0008033102228a4334880b15ca114c73a8847051208a400683790922213404f8855047e09040be838b05ca016a006c84b0512004c007800d07860f1422684431eaa2144068809f01563d0c72c8f5700b6143c42d880f0c2a0b8c36c484d945200d46a18852908f00040018033102200d44298037109628a41448013001a197c334884d10ee204c2e98b05108e21447558eeb100e12941e44eeb806a214c5148003000200cc40882890cbe3bac43b4eab806a214c219844d10920d4c7554847806e)) (q (ReplayFast.packedGroup 6 0x1f1c2994d1584ce0bd220dc41b1cb529fe5728a3914fd33ae23080f30d26132a668c8310d553306418882f1a0a299c581846c996b2adc3e04c21868a132c32981e719d530562ef8b6a98270cf43294b6984a23d8a1a2c3451169004e2ef80130cc92c3e2e98b688f4f2cfc332459d8d121aaa1a2c3450b0e339c2ce86b70df600c40268c12868b16743d388ad068a22c42698b0f11511e9e2d685850f4d304e41e888c961f2efc583cd15101916ee07982988b3b16ec1a288b10c9a00c42ce889908fa2c1c4549003161e174c4568fe920192c3e1a288b1161e19342dd859d113211f460a8b078c9a11f41a288b10b0a22b465a8665113a204c4f28cd08b3b308404085bb0b3a0d14458864d0c8e012c024804d00622c1c2c28587115a0f6c26388a11fce33043e04b078b3a01a403685bb0af622942738463184202041a288b1006222a48058c13160e11bc660ca4316952c1e1a288b10b3a01a403685bb0af62294273803108c6402c4548c13160e208c31d8cc098431674034806d0b7615ec452864d08fe2264273806701b6034c123809f1fea3084456889d068a22c4334880d1486114c7bd8fd917ed3fd62ce806900da16ec2bd88a5068a22c432380a9113a3fd460686688b7716741a288b10c9a191c0258049009a00c42dd85850b0e0f6c67384c71142227480c8899011a120c0d18cd1146a19a280cc4570b0e339c34283451162161480c9011034701ac03480670096091c06880a9111206141298251049a220444881a31109406604089d70f81405e440901382da06b2808ccbf0cd133461a288b10b0a22b41b688950bb20dfc2d8860320252e8e5e388b896b30a944e445bb8b7622a41a288b10f6717d45eb45bb91520d14458806d00d6019c01780310bbe174c2f08895115a22045d18fe916b218cc2de85bb0356069c1e18175201609cc24b86ee8b3b0124026859d20221ecc7f48b8b0ac615223d9c3451162167445c86830f6622a428788ad19a22efa80aca39199d4026327864104ce08fa3d9c345116222e4287806d00d6012c02685850f6622b430d86ab10622a3433285d9112a402431947b38b0a1eca809c06d00d600c4801859b0c6540461a288b10b3a22e4807c6a7113940361a288b100da01ac03385d30c660f1c2dd88ac98b312d42f686aa8b3b00bc018859d1fd222b462c88950c02402603680670b0e166c6c283c29fd300bc01885850c01316662c806d00d618dc301834511621764332881313ca2b6c44e4c598b3a17cc1a288b10d862e8c45685d90cca2034533868518b21a6a75fc02f0062180273dccc70d31318632786471b29316614e8d911119314675f8438980b1bc42068bf98f3a10e259fc84d10191676036806b0c661afc31c4345868a22a42c2859d112a01b40338587009a0e541e1859b167d2f963558b47906230bc5c9459d868a22a42c288ad17ca2e14036806b00d2012c024804d116a1a1459f85f30b3a229424c86e70afe226431b889d0a1e114c30d8b6517f21ec44508a6709be1a622cec89d068a22a42c28b3f0b3a22d44568be500da01ac033837f168e18dc33986db035a22e44408605178e17746304b47868a22a42c288ad06fe2cfc2f988b50d0a012c024804d0c06186c30e8b471122301474089b11046308e61785b8980b190457b4b3f80da01ac025804d0c6618e436d861a868b0d145f28c051139283e2298c96868b16345f28031068a127444a90030baa283c45643458b1a01b403380312016283c45685d5068a2252507c58d17ca19040358067174216f42dd8b3f1102283c33981aa974301b4035802f00622e821a2cc23068a0f0a5f2c64d170a2f9444c847d067e31623b9c77306192f9673d8b8520121b6c37388b5117222942738fe9116a1a0c454806d00d600bc018860117ca3144319500b867e0dda7f4cfe9113940262c288ad1cf601b4035804b009a1b6c37388b51172186c31988a50c0a17cc2738d0f103a28e4803cbc71139401607984ce9683139c1a98b3d0b2218ec5a05003867e0dca800c67111212dde035806916ed3ffe19f8cc4941f00bc5ef8175141d3ff61a984df0fb13fee19a82d7057d2d1e0358069168e0a0c19a4ff986fe309a7fbc4571be23e227facc19048e01a4033804b0092013422984e70ffa0204069809f015e123c7ab807900ea143c26588a09fe3034c23f8079015d3df6180821e94a329443344c1980d2019c0248fee981301ac033817b04da06aa5f1c05d13951ebe7be880c8d4f1a9c04f8a27112a364c456806d00d600c460c8669101a202c54a8a390f5e19342c2858911521e9c1b986891fd211f435588990c0638bc5b947af944e22546c988ad0d4e027c60c8669101628e44068a43009a2f8c45487a71fd21ebc44c86890d56180c604838f08b60ce423e4c099fd2027c03480670096172c2e3865f11122bbc448817f04fe03623d7c09f00d2019c22983530f5d2f8e51388951b2622b4353809f183219a44058a3915ca2034533805d116a1a0c5f18fe90d5e1aac0978603181217cc6b08d0f02163fc444c845309de3e5c4e54ff19fe23fce22d8e629fe301341c785c70c86316623f808d19cd3026036806b0c652f8e45a86830d4e027c60c8669101628e44068a6700da01ac26986990be62f8c45a86830d4e027c60c86691016203453384d30d32) (ReplayFast.packedGroup 6 0x300426c88a108b2299c39b88b10e9e2244352858d068a01b4035806900ce00bc0188601176a0a747ee85e10ba62204456827303562b4c31985c1108e194a7eec8b50bea1cdc5eb88b09803299c68988b4960f22d426188a509ce2c1c4178a671fb92c1e39b88b10986229445a84e70e9e22440358069111a0aac600832d048e2c1c3344c018986229434182c3155a2272423c04b0092079442347378e6e22643a78891180234de32b8cfb8dd237da60bc06b00d2012c0248335182e0cda600ccfb112a1a9445685d5113a300467d88950b1a1d3c4488737113234dc44e837f0986229428d86a5009a01242a48b85009600c4814837308b60cec6fb863f098e22843458457184d40a623e86431bed34de3a786e9112133ee39b88991a6e1cdc44c849d0e9e33ec44847378e9e130c452805d116a1a0c2fa84e71a1e208c40e88271a0a28e435e889d0a362ab45ee85531c8e397c39b502788a62d72811cc550d592e862738d0e8e9f1d3c301858d174139ae2508eba9783146c22984e7091a36bc68747c78a3e39aa3a7c7c70e9e2f0445885e10ba6220460488ac97831f1c3a7865917822fcc44085e3112a402e1388e969fc319641328e9697831f1c32c874f0b1a00bc45685d70baa220444a8bc102ea12a4520474f898622943a788b10cca202c51c900b11391d3e26188a50e9e22343e381eb058619647f08899204620c4574889d1cb2027c812c271047d408e44e84c3114a402e28d859c9fc31f1c0f586592046130c4528345113a146c355882f14ce3f848058652a0470d140258049009a1a04345865318671164450474f898622943a788ad113a146c61986b2a043139c5a2500ba01622d277ec1e51df91d3e3e3902111022fcc3a788b0a0431f1c2c6802f030e33b4418882f151a299c6158ff5116222d434185f513621a6c442829d04ca05cc108501f9cb22272805c4c3114a012c024804d0d26228426c8d129feb096c7794f5f849e175c2d98ebf8fd21d8c7b14a49939e194a3e3c8b50bea3afc45a86831492220444482c700961a9402482fd05f2130c452804d19223d7c45088851fea1ab44178a670f8e1a6a7fac06d00d62f8275fc58d1d7d3d7e1278bfd854220a461a4a498b1a01b4035802f00622ff45244c9189b22c345798d0e972305d40d64b0d8a2a2c32524c889149222c41288a531ebd292644482c719da2224163883119222e447fa8885113a31cc52488989723130c5c888a494932ba4034806708a63fd42478885013e290413d8a4901a13fd63ae8e6099232ba468284c3114a195c44e88ad0a363fd42ea88951a6e12a46484ff58cae0bcc4564f5f9ebe22227f3cae910622bc265ec80d152a359a65dc1050619158e04081fb01322212261c5631976130c44e85630d4e32f2261c4c309362262761c4570a4a2d92646c0f31675289e08484f28ac7130c44c849b1d85130e64684c31122402c25384a51162225465b880d14863fd47f388b92016129c458889d116a1a0c2618891094a225465b880b14fe289c02e856309e2272a7fac8b50986224480584a71162129444a8fe7117232dc4058ae5147222743418ff520371abc807c12f091d355e1688d56996f01ac033804b0092013433286690bb2177c2f28247115a22a44408b39035a22240b6824d1d01158e7f388b92016129c45884a5112a22742618891116a01ac034806700960124026803117ba11b40408563201e149445086ed2036199465b8668a0371a0c036806b00d220344058a671472343c34e85f3053a18d4199860305862cba807c46d0ac6402c44e8bdd01023f9c45c84a71162129444a84c3112222d4036806b00d2019c0258049009a00c4376900f17f6199433486fb196f17642f28247115a220419a80d116720bec41e80ae8ac73f9c45c900b094e22c42528895113a130c44888b50d0601b4035850f0ac6403c332839b0c7212342f98cb70f61403e341806b00d220344058a6714721a745b386aea017130c4488fe711723b0c375900e944f22d47f388b90d0613bc80586991046341444e84c311223f9c45c88b508a6407444a84a5144e3b0c37588b0a01717e445a46f588a632ca261c8b51fce22e4341901b094a227444a8453098620345338be31486407437a4be385462836278869c8deb130c44e84531fce22e445a8683101629fc5068be28987406c2528895098622c480586f50cc94076277834f08d9406e7f388b90986403e80788b0a0330d3423944c39fce22e445a8463068a01b40348049009a2e14253857b0a1e406413e8c1920360b0c1638889111a07942a586930ca6130c14d4c198cb23062506cfe711720b2445a8683203622c47fa86af10622ba45468a0ca03701a42538067116a118c7f388b9170a01b42bd850f203209f406c809f0d061abc4188ae91c86227280cc683009601240268e81201a09c44448f9d15dd40360348067005a036c06c806f0139364e138867a941b402c456889d1fce22e42298d9316ca2832805c669185a096c4448c0911013fd67f388b90a5e22727f3c6e11fcd0896128822494f70b9c53d4fe9988e213a7f3c89d1d86129c45884a5112a114c45a806d00d618dc301860d115a0dfc2ec85b1188e1f827ecc80d1ef717d43ea4e5b8cba0b743694a1b80da01ac50d4c3f813e29ca3e3c29d111a1a4c61f45338de6))) (q (q (ReplayFast.packedGroup 6 0x3414574900d0952114c5ee88ad112a02041bf884294a31d3c12380311132130c45284e714a2343c45c86df1ff5294641386bd104634143a78247009a012c0248e810062226426188a509ce2d54444824b110240342548a51112a227445c8bf70a3634d45e04b5590462ba412384c3114a19645aa88b9111a22745598b77813e39623a7c247009a012c0248e810062226426188a509ce01b403480671162095c448874f104634145748a8d196e225444e845317ba2fdc040834d01a234641e1474f84ae224426188a50062226427386a3111a0a745c3454f8a9e22c43a7804d0096012474080311132130c45284e71a0a2dda3a7c54f1162013402580491d0200c444c84c3114a139c3a78b7790460a244488d0f11721b7c81a474f911a153c45882350062226426188a509ce0d14574889d08a62f745fb8081069a1d3c5bb89cf0ca6195445c86830e352dde44e87371152130c452834500d2019c0258049009a22847ab809f01a20a1470f474f8062226426188a509ce227422986810d2222e41468d0e8a9f00c444c84c3114a139c14742358062226426188a509ce012c024804d046a22c45d38e81111a07ac444824d051f32043344235851e2e9c026804b00923a04018889909862294273854f11220a2441187510469153e016809d00d601a4033802f050603442a7823303d60afc1964235806208d4026804b00923a044408c2b1112092c2a782832001153e016809d00d2019c024854e846b00c4016806b00d2019c0f8809d0d0a2ddc4488281035608d43a74b77809a012c02481f11d020a844d888230ea20a14035806900ce06ac0fc8249111208d611a80d094a307c436f82811ff51d3e01681f1013a01a40338049050a153e05780d080bb0d9c2414031806222c460c805c851f07bc44641f18e6e22a403580671735068e28f8ac8806307c4018805d0e6e22a4673845d011a068c2a7827f051e22422a7c737115207c46738031011a068c22e804d009601245288e81115a01a403380db01a2127c0548669112a2224406880b0bb20a3c54b89c30e9d0a3e026804b00922944740828f10462a34588428f809a012c0248a511d02130c4528031115a1cdc454828f13620a24241863b069a0db444a8669113a1764409880b06fe2c1457283a70a9e2d92528c1f100ba1cdc454816d175a1bee04c86b784f208520f8c73711520d9c22d81f108fa227401888ad093e22542ec837f0cca204c4f280310b6a22b20f8c03103e2127c66d428f89a6343c14486a311722244446829d051e2dda0f8c4d3006222b444a85d919021992018c05d0e6e22a41a280310cb6316c004836708b632b46468a510d6e1bec3478653181207c4306828f0d9d2946458804d0096012439b88a9195a3a042418081181229444444c5b8062196c62d8345009a0e3c58a4ff1854220a2018c03111192e6e0b68b9a806322e402e8737115201ac0348067009601240268031191a22c46048889015e3fc40d680d102da02047408a51849a29427f8c68300960124026824704fe09e47f88d60991b12841428eba806322e42618c5b00ba012c024804d113a152464680311142115c81e88b1183312841428c18a07b130c452889d0a36225434186991046209c5748a8d0d7a199464c848c80630134018883c991b130c452804b0092013426984d911421a4c6464c5b8e6e31e445445638cb61a44329405d910201742b188b10bca225424f8c5aa0771284818c2711d7533963019030969f0b1c730405d8ac622c402e88ad11022d3c44482530cce202c4e1881313ca203462385b5091222725a7d03b0d0a2d3c672503b8986229432e889d117219944058a390c0a2f1a672c3450d0a30ac3298665098622940258049009a2034533869909b2223434988a080bb158c458873711520d1402e8685169e339451581e506ce387a5a7cc33169d339632f88b1068a194c44684c3114a012c024804d0d221a4c45c88a109b233927f8c89105423a0202ec05d11721834025805d1172196c1a2903080bb158c45888811112094c333880d14ce343c26188a509da13ac45888811112094c333880b14721a0c6e2805d1fe218244e54ff18986401c452456391022e140258049009a31cc2508e8117fe22e45ed8891186a0a8412a88230ea2306413885631fe1306660c867a97b71ba47094ba98caa1b7c6fb47378e6e22e45d486db17b540e64ed88251a2540de1428676a06b0a0c7fd4ff180d2019c0248ff0a067127c23f4ba9916a17d44588ba917ad40c60bf85c8975322c439b88b90b1a2ea26abcd57111940be04c8216a05b3dec76b4ffb80d601a4017802d1ff60cda815cc0d1ead40a613c849f01322732619c4c3114a012c024804d09ce136461988989fbb174c3d94d5785562dda645c2d70da12f3e34786ce94371b6c50d4b0785ba2cca423c65b0c1a172239bc7371fb91d3e448806b00d2019c42481fd053a02041968c8b01a11cde423873711621d3c448858d005e1784440827f02ea2f3a423c73711621d3c448806900ce2c1c44c8847101a32dc3348895048e026424f80da908f1d3c44888471803222412f8d571119211e024804b009a22d426188a5180213644508a670e6e22c43a788910d4a01a410d88470d260bec7ee8bb50bc20a745698880908f2c1c44c80490096013445a84c3114a) (ReplayFast.packedGroup 6 0x2f6601c850c978b01d407a4bad805a001471a47e38fc6252426f8962974f1e441d34ba587f20f6a15dc2bb09a2131c0898ba3880614325cdc17704792e2e2298f2c970f0bac48d4b85805a001c002881a96830f141e383fd06ed2a8e7d18b449457050c4fc49c5869a0f1245cc021035922d60e288b1805a3522436c5d710d91db6150876c8b9f17545a045cb805a043c01f45078b9e172a282c5050076141a456c6831ccd1db6152876c91531a2470848a58bb2325a3c0c2490f0122760308e88913317f477348958c0a33b2448c6111ea922263458eec910b1a44698488184ce2712337c6550cdd166e2cd8ffe90df0d341df4755878a107c1e44737805a001400388768d4f00b400280071059130e58b8345805a0014003886e83e30514122406b91a205ec4c04067811a01fa026c02d1545012e273866d101a290c5338880809325444c58e5912bd00b645a806b009a012c02480671d021cdc45484c3114a0d1401682a10be61a9c2d18899069a139c0f88889111a1d543a88a4b1046220634e863b08d907c6026804b0092019c740806b03e21d3c45841f183e22254036c659201501ae5158891116a00b42f984c3114a01b4035889d0c7218cc371860311722f1c3418e1a8d4f07c444a873711520d1455f4067915a1a9c45880671102221412d8890910b1a9c45888ad110a019e45682470e6e22a4035806720252216440825318011a9e26188a5170a227445a88850f462b943538737115207c444a8d0711322274229806d00ce12341bc8b8a939f195c74b48ad8e6e22a40f88895098622941a288ad1122273c6838277113222d444e888508a61e8c51c8ae5170e12345cd83790cae171c33b86030dbe2e8a5cdc737115207c444a89cf116a0d1401685f30b4601b4033804d1e222e2e25483c6970f273c44e8b8509862294353c51b1a1a1a9a5bbc25f05ba08f24e7c8b1139e2272594c5db172522b645688311a0a227444288b4915b227445688b1139f273c45a4a2b945622624e7c669101a290c442c02d0be607c444a873711520d142d1888506da2262456c9cf111207c444a889d04fa3a5c26188a50caa195c45c88ad0a360b1c30286b2939f273c515c737115207c463c8894939f22d444c89cf11622274334880d148622124e7c1f11fc22252442c7371152130c4528345005a139c2f98843983e2fda353c4c3114a146c35388b88e67139c2298cc083e322d401689cf1122130c45281f110621d44421869709ce22643998889111a2ddc442488d849207e2399c73711521ccc45a84c3114a210c273889906ce0124025804d09b222846198b2911620d1432c8a2b19fa194a421c1f1111a20ba0f8c8b5165222c40f88b8b0db622e4035806d108618ca5bbcb2918e622c25adc17f0b99223659488b103e22e2c36d88b9116a273c4488a67180e221444681e70d061a7414e8a430e660d34639827d1132084c04084749653227433184c3139e07c4036806b16521bbc31c4b2983e201b40358b290cca204c4f28bd90c652ca60f8806d00d61764594863296ab05345d24a87954a20fa4e7c1f1139e1ba45c54a518a2a13642a849cf939e22d2524ca4317ed273e01689cf0dc62d6a4e7c9cf1161210e26188431149273e26188a5117232dc4058a39005a17cc036806b0c66210e30190068e9f095c15089c88e671cdc454834503e2168a353c4c3114a012c024804d0a1e1444450868f139e30822a7c65d03d60b9c11e42358926288455641f18be600b445a406989ce00c65a98d0e805b00b42a7803111721b8c6ab40318986229403488b10062226444e84e700da019c6878bc10d4e208c1bc84ab1a0a3ad41e14069805a153c13b8ef70dd2287c32a8c16805f33045e3402d83e21d3c4118a8d192a1d3c41386bd103a1ee451c882315d2341426188a51122153c0f9823500622264273834500960124017802d009a2924034888904ca2274229846f0102084c15e88430ca6273c45086870a2238f42a98ed9029a021439980de9087130c452828b0d2229cc5bb88b880d322742a780310986229444c84e7046a22443a788231a0a2ba440e8a391492210c229846f0102286c45c806904fa084a034c4c3114a0d14034806700960124017802d009a0af410486910ca6273c4508c9d1ead292626188a50caa196445c8889113a286e3418af0908722441a2802f005a210c15e8a1b0ca62a1c22889e31131286e44c84c3114a012c024804d05161a4434988b911422c344448a73013e407a421c899042e02045e2474f83e2130c45288910a9e08d4018889909ce0d140258049009a343c34c8d8d0d46223445c863b0d0222843a788b10caa29223a7c29d09862294273873711520d1433487fd1026202c04087411386085c0b68881139e194c2b1865d115a22242ed8f7d031507c626188a51122153c11a80311132139c39b88a9068a012c024804d048e07c434c8d8d0d461a04450829d042205b444089cf04b6093c32988b10cb222220f8c24711221cdc454806b00ce07c4458825b202d07c64118ae91a0a091c44884c3114a01a4033804b005e00b40f88881049e22744448bdd0cb202040688213013e0af472c88b905ce08f450d81808a9f00c444c84c3114a139c0348067009601240268e810a9e091c3a78a5111220954124828911022224411889d17e6)) (q (ReplayFast.packedGroup 6 0x45d613d82108ecf25f4459898311a624143b388eca2e7262c4af851b12e945a68b48958a2e325c428d895aa2df25844bb8fa912a545b64ae851b12e545ae58486aea2d3146c4b7516789ce25ba554c65b155145961fe8370a2c7225439b43eb87d613ca8b0c0eb22bf046c14c515d9f9a40f26b8c1431ae1456e09e8075015d2c5631f8647162945661bf8453074e1e544005157807600f415f51558dda3e8a8a9c1ef0535277e23089dea2a305b413982189dbb1bb476e514f87fa100c2c1514d85b20cd28a5c4591cea207c2675149890602045e9514797ee11b422a895487eb0d741e183f50695451601f90c121892c662268b18a287194c0f4801aa283193c10a513f8b0a171a89ec169043144ee2c285c8a273208c8365137838605fa89ac589104144ce2f0902ca2631614261512f8b0a414a896c14118d944ae26f8b44a2530b9c176912785de4152892c2a110c32d14411875110c1448e09291218e0e1cbc06f511f854220a45a2511d8f7217b425a511b8e963ee288cc2ed05de001a88bc483016e11f288ac389136544461369110a227177c336509d8c2e4272888c2ef221f02ac11d510d85420c32885c26d2213008c069499d8b0a2672883c267218544161688294a20705ec13391019456345287fd0cb123943f60df8634a1f7051c21781c721f300140038808a1ef0b4448e50f585b601340f2825f05b22eb412050f38c1e18445d650f18c6e18bc0d981e2a1df1d040c850ed8c1a1b8c36a50eb83ca098417a50e9800e001400550e783ca098486150e58c2622d2154c3ab05520eba871c1e504c22e6a870c03f06de11f286fc93b176a250286ec589002d436e5338d8ca1b317240be84c2a1af107c1c750d583c634ea869c49b20c211fa868c17d05da08f25e7c0230956035a2bbc02301b103e606b80d1021a059c07c8577179d433e17386910db12a9e0eb86328aab2a9c2aa50cd88a6309a762cf2f1d89432e1348ab2a193181445250c7910a1b443098baca18b025410950c382f6197c12046f78a361a0c27390c30d3a1bdc334880b102a28e435e8c3b15591bde28d82ff060e1bdc55650c389ce1a0c28d8823103a209c5468a390d7a19a455683050aa5430615b82b5007d3c7e15086830efa208c418830d186a2d1478f81051d0d42fe24e90bd84de19ea85dc49d17fd386626a83531c322fd25f2c60517c9383e2e48e0f0b9942e630c86d0a16f117422d800aa16b0abc156803ea16709b42a74c39842230e410b50b1918e096c49150af86fe149449b4c978a4a325a856c24f1ec528ce2568879146542ae0469032a153429c46685db12f1429e2e985e1119d3f064be85e111a500b60168fc09f9700b47e54fcf805a3f3a71ac02d1c6929d60168a74800b00b40024007805a001a561c02d158533c60168cf0940f00b450349fb805a27ea505c02d141527e601689f8807f00b401f50a588a6428e5af8668a143176c7b9509f8c1e42761c58506a13725ac7c4898aa13300b44588005000e425e00d8506a12b183432d88470b8e0e2c02650938ba61642848c02d09fe13f401f508f88b6117400b508d8132045c08c8f150ca211fa845c263000302640005089836a05d2843c587102142160db8216a10700b400388109a1300b429f85411a114206287851119861b4a83fc6d1116a091283ec02d02da2b742d384051f9541ee320864320a541e65298f889f9b00b47e64001805a3c5410a800120ef06d483ac11f057941ce0dc81b7043141c633288150d7a202c51c880d14ce146c27386831b9a154c723812b113941be2a88ea718a141b62738d12a0d716243fc45478c3a151a834c02d000e1fe2515c02d0cbe09042e68a2b0b91419e0898bc49b8f051c6e347678496175c2cb87d30fba284c4e187450eae16cc2da821f0446062c0fc81fd083204bc18081071a361d9a832c6450c9e173454781c502fd418e0048377007a05d2830c02d0a02140c01f505f89fa133a82ec2c70d65416e82c846108be206c3418808a0b3415c4c5868712d9415e341868b12d541560168005000e1fba829c02d06da39942d185a710fa101c0db803e99ff195467f50518bba16d2827c2811f09413632b85c8a09707bc40250498c321b625e2c13d1789411e2be86270af541167c488e09a03132c1fc8d00a087137c68750418bbe2d8a81fc6890d5d40f60758298a06b1a24556501f8ba623a280bc1bf0c65404e344871aa01b0fc4083870b0f0e0d62805c6831be22252803c6ed1fa5400622b8fff901a3fee3468c649f4705942c049c7938e30b27bec0f300a53d5634280109e5b14ec4f74eed83a618d2773c2e105be3a02335caff0cd53ad640a866a9d1334145fb4e838be610cc3174e6789ce146c61284530d0620c441788351a0a2ba453386bd17ee2f74246869d107e0d54083838118a1384614289cc9aaf10747414d49814e013a698c0ef009d313e3418c4e9a331a0c6878af315dd34362738d0f1a0f208c67ec7d70b31339e0be85c899bb180c6264cdb98ca20bc35a4c4d8d0a31346894cb79a2632764118c958fae2d8a640c4e7181131e6215804c98e718147af4c5b869a359a619ccdd0b652b861a98ae09857128c1df4c2189ce114c60fc6851811306634285f51811305e46f845311c1302614686989803092412a88bc97e71344263811301e9) (q (ReplayFast.packedGroup 6 0x18d280ac68920293afe75f8b928b7707bc2dd531995ea1ab24efc1e713bd4c5e22f84cb098e03ac1eb803ea62b134c1e584c6935b26b4029531384ea4512841c005210532962298ca4a623194414d4fc983d63f228fec4f923f94c3e16992d8a61b0264241530b8c0a3b1e7638bc6a613079c22c89dea40705bc8f149df81e6480c4ef4ac583de2b12983cd1b0e8e073a982c1b521214c0e1ec8052a6030f640034bd9807a2f62901c4d107f2480a71bce3705254bfe0da82c09023208443b881121421fe297ec587002d4bee51d8894a5f309dc43152f788be001c07884d0a5eb1a245ae52f38c2a1b52978c92d054223aa977ccef24f94bb62b88332a423111490852eb9046344a974c5f523094b9e85a82969ddb185477652e594ce484a971c4a11fbd3bf632c8efca5c314d429c8006a5bf079c32952dd91fa139c47b52db83ce3d2a96cc1d906654b5e29f92b7000d4b565c9895aa5a724ec4a58959236225e2916c1e104ce0cb242dc85b24594b469488bb4a59f17d448a52cd929e114c4ae52cb84a623da964c3f30d3542e632d90b88ba3197c2e852c7a4f61aaa55bcab71f514b1648182c712594b0e4948aef11fd4b060bb81c8a57f114c5b24997932e4af6128825311814aee210842f0c693b1e7638830a573195436952b78caa1b6c442518fa332463a95ac605119d4ace22988a8a4371854371921aa56303ac01f52af8cd229e61bf8a78a55b1a2466b52ab802e0064123824d04762082954c6ed17f54a9e49582c712012d1e47f8929058e2d1a952c1e70556460a951c2c7254317d4494529f86de478a94cc1e72531268e6b389a317694a764ad88c7124631cc47c529b81e214e4264517b8a6e45ea94ccfcd05254a5e0be823ca52b16cc4ad529388b248bc8a5881f00ae4652948c9a30b21494669c894ca49349444af4d39a492260a36ec6550d1e1b7469c528f9a8e1a72946c91d11b2301c484528b91b22d144845289960a289292ed25d11b14a1e0558baca50b0dfc941d2590ccd4a0602c8180946f181451b40b5847a02d4122527f89363f7a93ec8b1175a08ea93dc605122d49e648489b111b149de48d9275a49e244a8b6d16d131139467288952a4e715a41995201923648044895271812e434a937c9130a36243a936c8ef04ae24c2935c1e504c20842934c1b1057d499e6ae891ca4cb096c45f5263924224bc4938fa91245498634784cb099e14fc40f525f92e22b6c49c525d854224226e9c1111ba5496e1bf925990262794828525786fe414292ac94d128a2d9449952539bf6228a928c95709ce2512927c4e71219493640f92390a7e1b52925c003021232ca4f5c9eb0ccd4926273897083f723fc473824d03f5491e51480d704fe059a922c1ed009d38d671a8177248709b411e524180ea005a91fc6d92472131a91ec169042101be0378016a477114c78052398852207a91bc909058e23c291acf5f1e9148ce12292318152005a917c4c7242a133a916d195042d48ae4af898316ca2502914c04f01e9489e00b823ea42b05048ca4bf194722fc271ac0051c6a22c41225139a42a44e27c6c26310c5219606d88651f1a035a8d4c48718c940e64bf898b207246a2912cb631229488e47f8da30b21060e0c181c8a4433ac41b98403098d487e406921d94ce484c48d521b83b218d28f5c53f0a8247aa90cc00501e9485e27b8a04a42b1f5c6b352139a262452908c5350861483e0f5920d8cb2194a905c1eb0531482647f824d11cd3fae0f58feaa3cf051c8f3520790061e9c40851e383ce478a902c1431759480e7e68298a4032f1c48750a184a642828ffc65d19c547f627d803ea3f72544229895ea3f3254c44a894ca3db015c8f651c784c2471a8fbd0c122a147d60e386cea31b07948c651f38cd62fda7d1c6e51f4547c613191c6a37f07948df51efa182084a87ec1c721f947b602c82faa3d72e146848993800e00144c951e983da014a8f3c057027e207c26847d988a61f628f2c113027e03d28f1cfcd042d47861288666a3bf04fc0278461099547766188894a3b71a4c4ef91c9098d109e0028427200b1a4c2309004a3b34304620c1e91881475e5c98982a3ab0fdc19d8370a3a73b5401f51d1811e01fa8e7c0d3045a036a8e6c8951255472e02c82f0a393207c19d8052a38f079410a51c188b2470426451c58c0a23a28e1c907049a23ba8e0d19508fd46fe12f88629c0f1ba47035189a31220c28dec339071d46ee3028982a37309e41094cbd802e1daa4c9c803197a19924c6c98d12060924496498d931a264a8dbc92104a223da8dac53f098e46ce22f846100a546c61bf90cca32b01c48ca51af8d0a246a8d6c45f08c201428d5c05500b215228d4cd751315469e01d803d0579469649482a111cd2ae655c8b62a347058c01f4b4792f22d1c44a51998d0a46628d0c8c71fea248a8cfc8d51fea24c28cecde50ccd466e6a391998d12262a8cbc6ed0c6913360a3813f0993132432484cca32b043c07a519392c226148c8cab51285463e4c58be51305000e0018664a31b430412f8210a317243c229890ca2cf459c4a551898fae30bc6b39184a30f1f5c6178597230b25644bc8bcb1275460e13a8f14a30328e4344889522e21aba8bfc9ed1ae945f63028978a2f71b842bc51799bce19b28bbc80b147240fa838c6f720e1) (ReplayFast.packedGroup 6 0x195434786dd13ee27bc30a912705e204fc90b8cd4a8ab246c48b945d28aa244c487891d0a36509c51093c8a8c31b6c6fa545da8ba517e32a86db15ed517693b918b28b7242446c9459a35e515e1468b44a8ab0e5ca018d47121a244c93b891d00da5026487851b1212462c4458d5d106220d46828ae90d7a50245fb848d107e0fa41c0906ea8a709f474b5451a3961b62a27c2851d2d500e2548bfea42f118422f804e99ab132c26883f907b63d8466a4bc39786246a741c6e709463a0c33f46eb8dd6129c7094f3786f210cc1df4bc397860a0ca018bc3121a091c48a8909094e09f41428e8311b222fc79b890a9d071b9c2268b190af203341e483c70672485a5e1d4030dce2f0a634c45318d23a0aa01c91b235e4edca01881ca89b28044a5544b8e363c7a5bccb791e3d268e2ea89a2a2b306d401f4e8388a61c644ed83530baa2b6c8ac85910c063a0aa24c2850cf5278e4f18212a88f0a34945544586a6275a639c96f12ee232c4938c7311f9508ea118914a8875104a21850ca883101ca205443823e046419b544187fe18e2a1fc5dd119950f68b9922a942b28544464f61801211847b084d0997b117c65e543b8682006a4ebc9d708d930fe1618c3e90b32164730543983860612a1bc04f00a601445ea543588b213dc24c847c8f1f1e3c2d8543398d22b6aa18c06f10c550be1a98942a85b06bc0d88216a7b300149ec4865813209f42508864a85738a43f05429894e37fa560c353042602045604aed86fe2bb2a11c90f121a242c489927728453b2e76588c6a44f079487a9226a84f181490054258bea4a461a9929120d9508e28d8c24a843208c6d5541f884a419aa0ec60512c1506e56d87e113ca2a5441986ad23f20d4c6ba5419a38a23baa0bc605128550568be897ea82706bc0da83328cd719ac5ee4f4f8d1e3d3c36a541188964302a07c24b11d5419e263906709a1503616f82e121053906720895ca81733a48f4803b07b5471e0b691c699ab161c66a5409921a462c2375407a14a248a8e5c05723954d5e1f79356a80b1b9472d4f4f89ee4fb266fc6e51e9d01d603a8cdf09a20fe42655403a3162d72a00c80d14ce4eda9ffc139028603628f7c27323dd4ff60ed832ca7f7185416f86d4a7f3277c02953f78bfe2b0c075932ca7eb04d40869218a7e705bc848930ca7e30f5401f53ef87f2134255ac90b156a243a845c1e521154fb659d8f71027e46529f5cb3b232a3dc29f4cf3b11d532062298c80a7cf1a3c32e82ef05da27bc84153e585c2415283fc1eb20fd1eae32e87aaa7c72e3c36a53e191fe25f4981c25126054f7e455937d11254f762298c46a7b725144ab906d12bd41fe173865d218e41fa9ecc00710054f5e32e8884a7974f2c49d53d580120f6a867c65d219d4f4e28e93d18a32272a9e7c941156a257a9e6cd130d0a24a45a288e6a79725e44a592bf12b14f2648b890f1216462c5b253c78c06185439b8005000e43a456d8806a78b015c02c861305e21b525ead219000e2f527b4c90b1ed224329e1ca95122a242c48685f516e54f0617686d0a77f180c50053bda7761992912d22510194eee40693b994ce246c9dbd27724254ed60b1857ea76709fc19a53ad9216202c572880d14ce245c46c8909121e4eb44d853b188b21a3c265919509054ebe4c192bf12a14eb631d8b64a757154448953a98c8a084a9d3c2e10a821b529d2c2eb2747001c00288388eff1dfc44a53a182aa24329cfc49f08f940ce22c90328f8724ac12b88e889eb00ac3e184f4a73b0934110539b822a045c10953998d264b6a9cbc4d31a254e5624f8fdea727108420444c5898a0a6a71fc1471c7d4d9e9b38294a68f1a241259346a7233dec3f0538f81022f7276bc83b1dad4e3622988f69dff001c77f538ba16a0b4c1995347a68e20ee54a883aa713333c49e5387a02a202a667c689199d4e168028838a70724d428d8938a70301940308558a6ff04147dc537d80ca017c44d837f0759446e023810522354dee0f082730dda4304197537989d617ec6875377856205a40f3821085531c0c3ce801d05514dd602983da95af1bb456b537384fe059419b53718dda057456b536f9072139c40c515d83ce457401f536d86b6420a9b5c68310463e4478f53698c160e042d8536785a60b54841536585ca0b8c841536380c2018c1875069800a41a29b0c5530aa204ac68d879b08720d541f68590a6bf155c9aec79b08714d6e341851f0a42269c378935989da0a8c34e535787e6164265dc8170dfa203453382a319761a729aaca67152a17ec84983ef1a1d28361528a0c9f232f8c7c85353934e1bc49a8c4f11e4a1a729a7cf7b268d4d36376934b82ca2c629a4c4f71eed4d1e3f08b92a44b2a5491253158fea299c689931514014d16474892b1ece25e29a1d0f5047d4d06225803ea67f015c29c8346a67b127c4cd533b812a08624cdc45913354ce646e824d11e94cde46f824d11ed10ee027882d00a2097c93e43ab8de61e841d583ad07d210ea99ac45909ee49fa999c8bf04a623c2882d0b522094cc61568292a65f079c14c510583d64412962d2c513114cb68488b3aa6574c8c4a0532987b64012993cdaf16894c961a58050a64724cc2738938a6071a1485251b5a60646d2990c4bf053527be29f89eea63f25041bf895ea63b184c31a531b887e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23a447088df11ca239c47688ef1cce47145e349b9983226e496bd4cf131526e660c86a30d0626e496b889b24923eae4ad8957124625645a28823103a1f5c3ae8a391f5623e432c82711d2e24d49b0c3530baa165a7d5c683058e09247d552d793723064351868308a64b5c494896f22d2459c5a28823104e341457486bd1f524f2c2468551069a12a479b52d788a61a0c3318bc325ae24ac9289456a5af114c96b88a3124e0a8466a88fd0cb24d824ecc65908a62d144118d0504e23a5c4ec8938a6c307ac34186930c0a17d45da8823103a1f5c51c8c530d5a232c161829b01e238d266ac68319a94b5e28d94c8a0df146c612845315d6309c38d8b5d0b5e1f343e993609c9f139c229868328ad26e660c86a3128a1f664a694d312951a8e4c2895312c225dc498897f09ce1a8c483865904e23a5c4a183530baa1f62351c95312ee0a842738e51116e25841248e4f291e2edc3e68823291a1a8c4dc85fb27a126e60408c25128615442a983ed029641bc7088413081e23542eb89b89833198c5e186930caa4adc36d89ef1832143c2a092d7170a001439b93a321d2200c9b78c25280652ba60cc6db256e4ae41758c1917095326a6482a129a2333aa69c9491242365c1508bc729a32bcc5da54c9a992249aa67c95f130625448b992b2a99b17d46404ccb99961a6aa64c88f2991532e4a989771ca2262c27391991af23022a0dc945129a24844a588f71b2e24cc16385d5283553267339488a98f1a4c07884cb0e120a62a60c945129224844a888f712a6286c5798c0698331b6c95b92b905d600149d1800721d2200c9b78453183152fe251867ea977129c7f754b1a8e62362a2ec7b115d213bc1be8a6710623e4435754238dce128ca2e4bc397862462581c4e71486299c5818fa8a81b1b8c347942313de3424a0694b0a8471a3c37186d313de5032a04c16d28dd2f0ea5f9409122e23645e1890f2316244c48d9277123a351ca11890d143e19046609488a84724747c39422a96f1f848284bc3a96e2f0aa04c917178652fc46c9409121e2434489918b123652ec8d5891d1a8e3514539809f18ce3962a5dc68f0a7e1504a609054a81323c4487890d122624248c58bc3123649dca5d891d1a8e0b1c5769408a9771954347853f0a821b6c82a94b30c2a06fca5d54c585da438aa61c5f30c61530632a82ed296552fea2c8918a95b288495f419f89461b9c33f844d0c7216940d7819f02e1516648b94ad28b214dc29a85390a1e243c8c590550dd624744869495297e46c448554bf9212246ca4a8b0b0be60a3461a54bda97a19d2787c4a31e1d52f6337867e96171b9c2268b0a9b631ba414081e10fd615240a38db0a977394ca5cc63715072a0c3185459a95a5164287891b231652dc6a38f8718ce4f22a5bc68f0a7e150482a94b58caa0b7ca59c6db2963185436854af800a001c40354599236462c484927728b152b65e18918a957076c0b59492a95306d42d554a786d600fa2f4c4a5089a17a29f3c68f0cba4f9c36954a5810613a423754a382b20cd2398c4550e6152862ec8adaa48f0084923549f84aa3d4a7fbc68b1fed4c860a3912c97cb1a245f25245a48a4c82a4ec5d515b54c5e3499316a9371a4c562540b895251aa837cdfb20dd10d66fd84349f231a0c7c853f388b24fca923c49f248d38662298e1890b3092442c4aeb87022baa913c25f244d4c1e03193069d7f095475f50c78d22431a565c4e915954c860f5940aa0ff1a4483f44bd897a4c8296dc2d325b526b68d989aca5ef1a4c97b443b80a610ea94cc03d25314a4e23d9292a3bf051c8ef4a5f8d16297a885d10b01a92fd626a8bf499bf14f466f52978cbe4a5a8aec69322b927be34789eea36b1a3c8da4427884e33aa855c45d215552663499160a1a3197486854978ba6199a583c65d160d019e22e8066a0bf116482f50498cb64122615c44d18554fee37193fa8b771a4c2dd498d83e6263285fc42b071d267632f899c87c7196485f43d187c60f4244cc58511315256352919aa1f71b3487d504b83ce412a016c1b90059524e13f88b8a92301840318310a91f020c2748e4ea91b1474a45c14d0aa5522628d8cce81f30f0c1bc84250922027c06880f902ce046426454878cba1b6411f86150c264a1aa03d4071259521600c80170481510e48b8913121e462ca215483816e1daaa40c6390fca113aa3fc5dd11a551f60b681ad035207540c2547b916a06aaa3cc3fb0b4551de6f88bc6a8eb05b4935486f86f221ba9f2c4030b453ec632a8fb097872f0c37593e49c2312a470853e5922e2f0c9f28913121e462c48e94438a3622a26e9d443098e132c8ea87f30b46387456186371ba6071c30d53e58dd2195434792b927f627bc9f24bc39786246aa2ac4a728d52f0ea2a8bc328e71b9ca34547182da09eca37c1ad0352075c0c25469894e517613e867ea89719642538d9299ab0b1c124944a978751545e186e719aa5174a348fd1121e245c6a3918b123a242c45f927b28db1774a195469a8ba51a2a35c2850cfd51a6a3186410c8618fca33882b22b61b9c253867f050a008c069816102b62b0c07a85a30012475452384c6a8cf18fc3218641099613448fe91d528cb17fc2d154638dce129c33a545d8dce128c22686750b0215e4320816123fa485e5058ac3224f06bc31c4cd58dce) (ReplayFast.packedGroup 6 0x26144808983270b49448b8906f8bea346268bd05d08a61adc81089271a2e25da82ec453017e3f4436d919920ba30fe4b8898518ca1ec44178e59187e2ab282ec0bf0d6e09ec7e886db0cb23f3c82e906f12ee18145708e97127141be35b8fd10db6408682e91991902408282ecfcf0bea4086229898b22e622a27e7d19908a625bc4bf897d282a51da743c6ab0d063a1a7d2c2e5015a29ca573c45315cd3b164c1892f12fa262c4698f5f12093a1e49794ed12091ade05f945f0d6d373e6bf915d1ab717f46ad4d7f807229160b78a0a8d6f02fc3d68663178646643ab85fd0d6e25344a4892112a623dc5788831185e29142d1864128a64b5c4994a4587ee0d9420193848d6f198c5e180bf0eae17f48cc84530d6e261463287e1148a168c2d5864102da514c65ec8d524ae250a522c3f706ca100c80288088d6f114c3318bc3017e1d5c2fe827d0f5a46640f38a450c8219eca2986b7197a25c44938d1791fa25d4163900a997b114c28d8cbd1afe345c4954d7f8a363c9c4608c83123d345e6f88af0997b240445e88f519071814619c5dd141d1ade0b6947101921ada522c4530b460fdc1b28403200a208440d8819105a4dbc6608af08f5b198c3d68bc2942b11241e148459f9e17f46e747ad84ca1eb42c3864d0cb2079c422816d274a1daa422c7570bfa47c42d5808b0806217c8ed47ad8cb209940f386930d46483c7468cbc8eaf09f417946a384f641f2179c1e71f9a3f3c109816f012a00fa05fc66317861a4c05f82f30caa4adc36d89ef299243a2179c0bf11c2248c4ad86a30cc62f0c4b0941d12be4924603881d14721a0c34986ad05860b1ca4d88f90cb207ac138823f25fa483c22f800a817f198c5e1906f05e623a43ab865517fe4adc36d867713de02fc06787370a820bac6bf475792e224ac22989851306494434185b7968a207453f87ac85e7198c5e1869305e6180c2db860512ee195495b86db13ee27bc2a08efe8b6f198c5e182f30b6e1d5c30289308b6f198c5e182f30c0641bc2db884529a628541508c82942b195434989f70a7e150495b89d99162001c5d68f491f92345a422c6550c061a4c95b86db13ee27bc2a08b848b6f41bc17985b7108a23bc1508c83116e139c2298a451046209c57486bd08365234a73837f1a421242422c60b238a1eb6341851b09ce301c411881d104e2ba451c86bd1cb22bbca468dfb1a4116de17991bb13150bce3318bc305e620c42db8927125e2f1c49887578caa1a4c95b86db13de276435385410da516de1798831104641bc2db88e50cc62f0c349875712ee1954a704757914627d4422800f134e25d46038c3517c63a1a2dbc66317861eb4a69866317861eb43ab82f310461f348378c331f4a3b1412485b70542285456d45b786fe19542db87e70fd22ffc95b86db0f6e1d8c4f78677257e087c5c280bf019e143c1618d7e9f4b3e942ee946111793e961bf84532042139ca468adb0fc21f9c52187950f6e529480e937d09223e940515021a8c22412619c7ad05e630cc8374ec5a9d2537a619c82329d253724dfc29d190d1eb617988310f5a1d5c83782f31062208c4df8a45178e51fc6194a45a9d2262a4dfd06f05e620c441189bf29d253b24dfc83129ce2f1ca7147578eae198c5e194d30eae0bcc41887ada91223ba3abc2f31062208c3e6906f137e1d5ca6d87ac93ab0a842d1834d1f52291444647ad88a640845b289d50f5a139c7d483a30aa11eb62ce898a8eaf0bcc41194eb20de1a8c17988311d8a092482e87ad0eae19c4a764ec5a912539a4dfd06f137e0dfc76289bb0f453b1622994a506fe2b6c3f387950f6e4df476293d3257d40868b99199204130ce28d8a0e937f26fc351906f05e6208c41894eb20ba30cca6a54e3920a01b44a054d5a9d6539c28d884508a616cc3f3879529c6396424683811a414176a6a851b20b953564a1898b1f520d34a6a54ed931645cc82e54eb8caa513c4a0932b155d53a615084e718e1539e4a1806d120d53963ae8f62a9c74f7c0368886a74b02a497e42f385e641bc22991990e350bce179906f29b64e94a6f54e1a56e1b6c4f794c91dfd537e46985dd29bb500c4a054d38caa1a4ca6954db8caa1b6c81b54d981e231b2a6bcb4f12095356a2784a92816008432083c90c4e168aa69d2b70db627bc74094c98a82523e17586d2a74b114c342871aa0df198c5e186a3129a237c490894912a2393c4a9906f1062365c5e3506f9c9e365c4a48e4f12a625445e3906f118a3e7447b8fab0bba01b4499506f92a2393c4a98bc7105e299c60384eb0d0637342c6906f030e30bc44b86630de21fb42f5c5eb25af0dfc549506f9c9e254c7d5c51b17c9393e3498655256e1b6c4f789b92746150495c4c53829a155a60cc2e905d64f624ecc2e905d61a9a4dcc2e927491a8e60c948f18321a8c96b47d9930622a44c546a398321a8c34187d9113649247d589448fb33064351868313721f6422989d9125225bc8b49167168a208c6828ae91f524f2c246834d088612a41bc83be93b3114c34180570cc62f0c72789711146249c1508cd511fa2764a6486050bea2ed44ff8ae110460f2c49c87d718a6232c28784d3099220ac07581671c21393e229868309ce393ca2b892a8fb330643ec86a29c9f1a0c2738e4f111e399c8378bc6937330644dc948f9106)) (q (ReplayFast.packedGroup 6 0x24c44bf890711de23541508ad5183551767af891ea5c3143c29a853925c200145c290690d4e4f6487494af27461cdc87c86830bae1ddc612945d257d3afe05f86e728d23afaa74c61b21e13afea6e8023017e4cfc34986e7094e50a433a86431d7e0be402b80f102b6050c26580d309f213ec41e809ca0471a0c8114ebf8c8a1a4c75f923583c606c41494ebf8c8a3afc30194e929d648d487c54eb8d2611143f28579005a0a4a91ad0690d4e4f6491a8736a9d3015c30d4ebfa1e2111478480f120d21a9c9ec873721f23d2474085d71d7d538e49188e112b227fc4af53118d264c4426554e189120a4aa6fc48905312e9e47c890511ee23cc480888711ea23fc46b8f1f06fe0d4c2ea8ba68cdf19bc47754db837e18da99fd4dd017e4cfc29c85350a1e536c34986e7094e51a433a86410c86320ca6f8ccd037e18dc318855d158603ac26791d51c3d537e32286410d263c240758a0b25fe0a4aa33c1dd0fc94cfe05f933f29b6537401186930dce129ca3486750c82190c322946701d6456c4158ac31416034c2d192ff23aa0a4c2638ccd05f206fc2b88636a9bb02fca2ac6e728a94cfe05f86e700ae015407894670cea4cfc30d84fb0ad62b0c31754dba89602fa641d3a321f243a4a578737190641a20e8c1d1271552ee14181652975535e2698c08a9ab51942d183fb007d4e369c688f8a6331a0c98c54d382560c32a3cc16f042d4cfe07886932536132c99f91d50c9a51e2636c2e518d953362538578a9930b5c36954c39012201c3fc88770bba2f92a5ac8a713952876a49908905250a061408a1ca94b1a4c02b805501e2013c97b83f925cd499e51c9266a4fb0bdc93e547f83ae51de0bb81aaa87b20c46178a92a7a74ee4417536193064d844be51dd89ce47729c4c8ed29ae24ba532c29d14c94e1631c862f0382078a7afc93b127a505c4618f5f11e91d9e4a8897d12820d4c3b353478d3a36ac2fa9166a5b7075c0d551dda0da477449452d382ea51ba8eecd0f180e45d62fa88e69f9f208c5a24fab999e4a9c3574f23920a2d1446b4ba589a22e942654e4f858e36c26e9c3c5067e2d025cdc1eb05c62e6a6d8d1dd17912df649588db268e230256ac249049e22ea552c249044129be2ab8aa5199d1eb60b585a48b9f0b8c17288b1048112260dc82c0817f198c5e184890f5a12244ab80bf12be256c5378959128a17d42e78db094df122405f866317861a4c5378ad5055605bc50f8641265e457407985fd00160d942d14a6f8912255c05f895b05fa238477b8a6f118e2df42ee8db19f0e24d25bec95b11f2231c125941d12c24a545f287e90a42147c3a28ac1a60e062a244c0bf0cc62f0c3498dd303ce0aac5be8dd3017e09dc3318bc303ce0aac10980810dd212244a68971130a260c928917117ba274c52182c30f963c8c19844899ba602fc3318bc303ce0aac349848902aa25244a888c512a61a0c14982c31f0e2ab4499883106fe30bc8284489817e12246d884531ba602fc13b86631786079c155821301021a4c244829305863e1c72784e717ba1e8c51c8fab1582274c4a14faba82a2f1c4bf4e4f92fa2504560c5d51581374e05f86e90912198c5e186931ba6195416b8e4f296a27bc3698ec50e6e2e1428793d91dfe139c6128f87295d374e24491991ba625344b88979299a260a6e9c0bf0912198c5e192d31ba605544a4894b118a254c2eb8faa9ba7374c6d8c96f12ee25d430285f515c236c26e9c4531ba6139c7e791751af22cf47c38942a2eb114c3029174a5a73bdc05f51758d0651da7e7c97f0d06146c7c392d29ba7114c374897d22e63e1c4a0943d06a617543d88767141e2a540f0860329861642244c0bf0cc62f0c349848915aa0aac13b816f143e1ba47d8864125b64cbc8ae80f30bfa2cd42d1862f06ca014c30d49d38d06139c28d86af13a62f72244c0bf091232f61418fb0891302fc77b8a6f197a25344a488df118a254c47b94890496146c41888a90eba30bc2448a92997b114c65e897112ee25d44658c470fc22e4c2ee8db19f0e24e265ec45323323bdc7e78cbd115623a44c289011c362f1c6a6828d153532f67e791990dd23e1c8ba84e708a62c0c66087b10fc236c428d8cbc9b632d949c4894294df02fc374866317861a4c0f0828114de36c432086431f0e374a8bac64120430a0c33b4fcf88a6466440087b71f0e50f268bc6031fa530fe1418e968d6f1344075850c817f198c5e186b7017e1eb632a92b70db627bc76290e8817f1adc491895712b6251405f8961283a1a244af87ad12b241b42fa881d0b9e28e449a86ad058e3f8447c47ad8d6e257c92489610d12256c4918663178602fc0f387ad11f20b1c44a8831105e1d74533869d053a308485688c6984305b48ba46b78cc62f0c35b8d17184225344a4894b12a2231472785d712a62ae4a444c218d6e198c5e18c3f0caa4adc36d89ef1d8a2e149ec8eff0bea3082762c693299130fe68b86b7187e3b147e7892b12f226149c289009f9f40846394ec5931646ec7624c3f817e46642298d170d6e30fc7e7902112ee25d4465934f8bae4d3a9d2c82f199d345e35b80bf20ba345c4a688971292252c4a98d9712a2146c5e385f5189a20c441784eb09da1f5c61787f5293a513438587871e0b3c142cc505d8caa1b6c5ef4d17a0ba1adc68b892b12f2) (ReplayFast.packedGroup 6 0x203453388d7043e0c0c5da4ad59206261c475868515aa4bc443954e3a12213f425f81d3089e538c14b552b8a8214fc32d858528ca169ca91941727e605c45bd8a072a5305e489d4dc9970a3a041508dc8aa4f0e241df5525a0ce0f6c5d2803b1789548e29f854129e954860bc8506aa3f07bc25e4d2f9a5e426292bc1e724ad54768de85ccaa371a3c36c813f174a13441a08a8ea8a3185ca2855198b120e3aa8bc60d13ed54161509504aa2b541c7f7551385da42e29bacbf326024dd2a88c1eb0979543e17686d896f714fc2a0800685130a84144824916f554362509448aa1702049cbc4d308fd3c1e54a8a67272e3c1aa84c005000e0052a83c167022a046423f542ba8564142a82cb7b0511213e7bd884ea9ff1164a7f5503811a1202a80c4a104fa19eaa7fd22f08fd3cf62508f3ca9fb09ec9bb54fb89422ffaa7cc5f321f9498622c92611ee153de16f90b8a9eb0e3ca0b54f39412387c0b8803d06e153c60bd826f14560bd25e6d33f0682505a36ec1830cae1a4c21394f10a820bac5e686dd068f03c4175854100ae1a4c14d81e7068e0a5aa78c4270306195c36d92b713de53be3069098a9db0ba4a4d532984fa273a905c61900a20e245474cdda736059a4ffc2e92091202630b838d0b8d109e349818319ba27fc2c4842701e2051c8a9442790123bdc9948809030627fc2c48cdd0d2615248d5885f0856108421780f3084e141c5ec817b03c6482ca71c02d0c654ca6a2588098306195c404906f8dd24082404d4ed030627fc3278cdd0a1e1a4c40480f329c51c2618d8709265120262c28589226a20644048839100620b440d84e720dd53b60c194eb8cae518aa71d1ab298d53763ae8aa4a98f0be414d49ff830653044ff5153a2a6013aa60c6e9289b195c8104c558d063154355543b87ae4b9a501c92f058e24124ffc1830d26195ca6d8a0319ba531c29c80f1287653344ff83411d161c247a849ff8d26060c66e94c700aa03c40a393210cae536c501943b0a724664a2e850f0b8e1734a60860302fe133c1e58e3929ba532c7438831105e1d7453387f51e46538ca26934723ba469449389ff11c9538e4768b4f125d531e32b945d2962531ca4d94cca98f195ca2e80070a9218447be86e70ac218daa2ec42b085e171aa1dc14722a54fbe00294cc9efb07040de85c88ac315842b3867499bb060c32b94630d26060c7be864d19ba03cc675883d09a20f549f7483d8d2603cc41e8ceaa0cb170c31943478e120d1c18dc03b06353df60c186930cae536c832860f267e171c268838d1ef94196a1d81830cae52c416a82e501e2466416186931406531c8f384d1099607bc1e584d3009e0d042e390650b9a180ca2e94dd29961ab470d94e2a9bb195c59085a3032e187433b53ef8a1a047c2dd483da7de20f2791c8f3120a4b7479154c78d26060c50194c6a9b7117c23094cca963505c02689f90b9150eea4d81830cae3374a1d860f2962171aa52c9451292248457888f69fcf45cc4ba895f125e24147f3848c99bb16242c28809103220e400c800b0036206c40184e70a363374283543ba9b61ba4a4d81830cae533422f943b294a505c003838903b21844a5c54dba936060c3498657299a117ca1d94c106824bdc268861101d6172428681bd080e0ffc31954cd8032006c2e6543b8d26131c26580f12876505aa60c1830d26195c2e685c7003222d422f80f114061c2414b49ab871a26aa501c1e7140552c61c6801aa8bb530446f545987124192a1fc26f0e2950a634490cca837252c4ac897f22d23a62a0bc5cd116a171a99fc429084a171a992c5c9085a17320c1c0bf1f1e060a970d0b506613a0ea0b893c833f10941df4183817e198c0c1819f28b2508c46c419f83063e1c05f818309461b9c22686750cb23a0ca11819e9d074c9429c81390b01067e05f818309461b9c33a86450c8219fc226819f1d0614d49708fda833f1b9c349819f0bfe2b0c8fe80eb1e1e045c14a5325999a536c17c52e1819a3c3c25f8f08a4af0ac414c518787ae102275fc58700a126b64d68c018b0e014a4d6c9ad06c2014a0c1c0bf0cc6060ca2c94b0974f111429a863703be0c748fe857e87272c7c1c9893a968f256449d897924ae23323b3cdad1585060e0c186eb017d060e0c19473017d0e4ea1f89788307537405f933f0dce060c301919928521d9ca75945d28360e4c58f94ed11fd0e4e5a38ba710621ab494e92a725462b820c1cebf29ba4cfc0c1839305860b8c0df876729d602fc3b3850f00461a4c37386370c6215a42b085f30cea191460085bb053a457e34186af15e636aa1c9c1831d7e537401180bf0dce0e4c2b4844b0aba158402c86930cea50a43228c0100124ca2600cc9301a620ac8af809c87273afc02c8393017e4cfc37386930c6e18bc0e98f0d0c0212241fd8405052616ec327865126492e9e3eb8c2f142246125bed3150fc1060e75f94dd004602fc99f86e728961d9ca75868325c210cc0c182c3037e18c42f98ba728ba2df4a0d4ba791e6235c6008ba696fb53b458f8353230e2df441888230d0626c4a0c86ac830702fc970844b28960154a4d80af030613ec2b8856b013a034a0c1d31101d600fc0e98182a5c31b9c31b81d323fa533275fd4dd267e02fc9708ebea9db256449488a711ce114c66a52a3a546368aa75c9531286))) (q (q (ReplayFast.packedGroup 6 0x77c40394b90c722dec39b90e9000a52bc3018ac3100617641bf89bb10162efa21bc07b0a6e14fc06484fd089e424427f84d30a1e1ddc30a81d3109e52e431986c3005a2b0c0db81c9086e199433490a9048e05dc70a809904311dde29b85410a7e143c5bd873721d20014a578eff170a1a9c2ec837f0eee1a14332880b102a2a344dd86bd1d6e181ca468d1a909f14dc29f868f0c2a0ba4a7140c9819253ec48c80c90a6e150429f884f100e4152427c0c90d1e213c43b914b06ce0dbc2a0853f20aa14dc29f844f168e29ec5614b478c2a18cc0e9803f14f703a4028487788b23dc49178097011a53542c387ee909f0324287807b08b2213c1a68877122a17d448b89ed977e27b4849487793063f944be484fa61a246c48a85f5275a2efc33285df12791afe2fa81fa819301eca7d80c90d7e1504a7d853f0192420c4278e3906ce4014028484f9ee2025c0468ac31033421c2d146bf930e1afc4bd48078c2a1b8c0ec94b88d7f24fc4c085d512ba0dfc42743a5925a26044bd85d515aa261c34293e8819301ec29b85410a7e0e9435d86c929721afc06481d903c21cdc5c293d907263f645df46bf8d921aec32286410a6e14fc70e862f158603ac8b09260819314fc29b807b29f60e9435d86c929721504064834d168e075c39b94af0bb247aa064c3a50cba01ec29b85410a7e11649868f7108fa032c04b80c925a654ca1d2c5410a7e01ec34783a50dc60b5c44286d10e6e43a4a57860319450e9629b85410a7e143c03d868f14f638e48a59005074a0d9c3bb80511032002c4038877105a206c4ec86850bb20dfc6a88c2d0142202c54689bb1d6e181c68d43a580f6116434786bf03ce0e943294b478726199440989e5101a2d1c7bd947a8d7f03ac03d94fb0a6e150429f868f268a086c17381eb20fe38d44ec86bf0726481c22794e1007d481e1a68363240d4d161a6807b0a6e150429f898f0cd220344098a9514ce27949e3947b2a76113c01f837316f6074c31985f3268a424c4948e8511cd54ee1a683631006201c2ef8d6694f701ec22c930d14f63dc423e8081012e032c0468ac30b4616ac327858725fe206c4038877105a2014a428991932217644f554e183a653829e3c615278e4f642e98736a2c31a3c8b054e1a97218cc36194e0a8f7260c4af8941222f0dfc2ec85b494f714dc22c930d00f6150429f8f7108fa445c04b80cb019254cc53d92d3a5a6113c01f953b21520774a3d9540aa774b4c227898f0cd2204c4f2880d278e54ecaa0c1dd035a06dc31952d3931e19a440989e5101a00f496983932a773dec5a355339306257c4a0897d125e23b41bf82571a8528be13c907c875f28bc1d75269866249a419a4a358b6a28d458843a5867e162a118c97d11da3d6c46940b581de2e9203dc0b50cb6116434783a500f61614329865b0d1e183436786d92a76172437182312a7901ee306953309fa134ca7d83a5016a196c22c868f0d9e1b64371953b00f654fcaa0953d05da4dd2a9ec65b0db25144a9e858929615506004908b2a7954fe48c921d1bce2dfaa9ec65b0db20bc4a2881c3071e141a03dc459074a54ec05a868f2a7201eaa9dc65b00ae546aa9cc65b0db254e4176817b21321094283407b874a1a3c32d86d9016a116483384d123ca04fc03d953904da430aa9cc65b05e25144a8f553790462a343328e159c2a19a2a99c3a5016a196c22c868f098e3ac49f692f78c1a1b6270ad3390bbe4822662c1db065a065c0dd43a5a5ee1834a7d85370a8214fc28780b50d1e4264a8f952f074a134c84881d31c2a10dca5c86c3039205f4662893f12f6178c4684cc5aa6219a4466825311fd0e9634785410a7e183484c952f29f614dca8f865b0a1e02d4a99838f0a0e06f40be83a506e633141fe8632aa67008c22c80090b122f3454785c9245e133c19c817d01ea456c9868287021a034270ad52f086e1994457893f12ba25cc4bd8987125a484c41188270fae1af45dc85530aa252340a78e14886f203440a8a670d7a242c909925312ea257c49785530aa252340a784371c2954be37194f6aa571a5c5da8914aa47242448a88bf293e2362a8fc65b0c3205e42e49519aa32141a97bc65b0b0a54ac1b39522a443299c48d89b11211417e482884911d926ae2c489ab000d400e174951f00a102d632d84590d1e02d46978eb1244214fc2a091bd0c1a505c84c8a8f20060144079905e9a5f16141b38d2f0ca5488634789ff24423ac440492f6816b196c34780b513fe54bc30686d905d6426440495332a6b33ac8da5533a1321164848805301e6134420e84250a0e05fc0ee8633037216ea404c65b0b122022a97c68f13fe196c10d90cf05ce07ac30b835b13b134be0f794cc99c3056467040b58cb653ec347850f0a7e150429b952b0c1a34bc84c86e30d86538c7b883a503d605f405a552d889e18ca1d2c459261a3dc4040808d00a216247be8891074a17cc319843315aa263c334880d152e07eca9685f5125d2b564bd85f5130d0e961d2892d1252236c7ad88c0874b2b544c78669101a204c4058a9514ce2a5c3a089c303f654b4a98952f0b2227ac46e88d711760e9410f8bb5060206420fdc97d234a07eaa96d52d2a63177c2f088c2aa5b46744068a972a5a54be0fe88ecaa5b205435e89eb11ca54b42ab49eb854227aaa96c80b1386) (ReplayFast.packedGroup 6 0x1ec91784bb29f613fc78c84bd12323d3c26986152212213c1769228a21342a490f91789fcb09b4010947e909f134c4274d43a48e0a1c06a484f931e127c24080811fca213c01083c506f2350a7f2c97d234a49a26a1cd43122d3d3e65b8f4e897b48bc84881d3097612fc269861500f653ec22c868f05d2442425e900319260a5c3278fe506960a7401683790c660edc1dc848101b202041239269247e23ac4c38ad5248949a6473897d0d0a080291fcd43130617d491f484f909e42a44069178a0bf42a48bc880d152e07ec7bd905ea4c3392443f52458d0a21ca91fcf21130548be5f0807aa453075c960522180423f6a842c02d21093a36347865d1d19481e24f9502a3d726344c788eaa3b300840bf51b597aa2e9407794369a0310946804ca984fe32a28bdc03b07ae48a28b0c49f00f50d6e34782eb06b544261739510a12716142b1508b83ce12f27f2ccb71d993dc64068a670d3208c27b5c3ef07d215427b0c55112e93d3e0288ecd87120d2a6a0c35f00a132de2c4805097c311649cf4aa58cba543a52cc4d3261927664ab949d12dd20b64ec865d1e910c66131823e8193126c766407b905a1a3c22c80c900f613dc2638a590dc20c64222881f1e9e18549fa849b0af920b6064807b0d1e2964078845909ee131c3708319089611141ed9301100f0ba4979431989ee126c8bd407ba9f60c64064807b123210dea7d940d0c8a1b8c9fd868f05ae1b54309936c80f753ec18c8919063253ec03d8987130224fc064868f086e134c84887771206201c416897b1afe4c24843482d8baa32da403c92d130e1a1447592f1154510de18c94fb0192116434784cb19d603c44c8930d086e46d4841477785ce201a2cdc2c31cc10c66416831909fa2a948608777235e01ec064909109fe134c22c868f27f61b8c0ef94810be62b0c0db91d917c2180c3098bd505c20cbc1238669101a204c53389e50d32166a5f0c6e30d1e18dca5c93a7083a2fca552c82d00f603243bb831909fa42443478aa516fa208c546908b17c131060ee816903592f8633482470cca00043278d7f168e24ac616890096fb46bc27e909109fe134c22c92130d3a35fc0b78587053a3104a1b4aa58eee246a42dc43317c120b618c8777235e01ec06484fd212213fc269868f100a1b8c0ef8e5b105a52042f98ac32a6e1a62416c6e31cb6260c4af8941120a23b41bf85d9049a3502402d1af12364a2c4118a8d0cca19a43e185d9123e095c46e477781920c64848877705ae1a3c37186d30c8a4cc23bbc31909fa424427f868f0eee11dc23d88052532495c8f182eb05ce456c0b481672211201618c877709fa424426980c900f61164347882d05860b9c4c787f30cd24fdc1b3880d1016299c4e1885b100a16ee079883d1ec2134420e8633036216ea42dc92f120a23b440d8aa503de03cc04f8066905b01ec064868f158a201c4c787f30cd20d9c4068a67103620164028aaf10591dde18c84fd212213fc26980c900f61a3c3bb82c305d20bac173885b1f9a2df49fb93f30b552df65be8669048e3efa5bec80d102a299c35e8b7d1a2624a43428c711a261a64151895912de4f642fc948d1c6b102ca5a4dc99a2625e25bec98312be2504497890512fa0dfc1288d4290b701eca7d80c90d1e1fcc9fb94650b56161c97f816b0b7620423bbc07b01921a3c562880725321dda403c68f043619740f590cf0536185430980f113b11dde4c786690eee1904a3287f38fe6263c334880d14ce4f323f9c98f1306257c4a08d2b12f91dde36c86030eee51942c3881b105a1d3c4024777902627944068a67279a166e4c1895f12822d1c56d43198eee116434780c90996131c403859b0dc6396c8ad885b2526207c92687f30632078418e8ab58046034242dc4590d1e0324265930d0d7e04fc9d846bf8dc6116434784cb0daa184c9fa93eb1ee211f407280cb24d1166e403877708b21a3c06484cb098e1afc9498eb12472207c1fb8057083a166c42d923f239647fc2cf91f090b719043228d7f145e00fc0f180e90c66168442d459b900e1a3c35f84590192131c40f841d07ee0cec91c91af00f6132c55a923f0586472c9228653236a166c0748633007e072c0ee8de70cd2203440b8a670dfa246c94588d924421a5c1858908956b19744c786691026279448b890b0bb22ad235fc8070d1e03249f686be90ef54ac90946bf88b24c34347807b100e21dc8d780c91ee2020448d891516fa263c334880d14ce2a5c35f927896fb197436c8603122e3dac5df484f952e246c35f9522900f01ec3bb84590d1e032426584c701d603c44c888070dc60b5c36a86d3109e1904a6a499188b2476a403c68f08b203242638777099603c498080eb19d601ec986880715863dc423e94d50b56020406586410c9e4bf460092ff0032090439b94af0d4e3a044c88b84900f1164986868f01921ddc26580f100f6213c4034b478ba6176449d4a7b9b921a9a427c68f0c06184c9e393d916fa2e12403c68f08b2032426580f119d601ec867898f0cd220348da8737295e4f645c285d91ef51dde06493fb0d1e116406484c700b2207c02a84cb261a4fac21bc61500b21a3c17480eb0db21914149848905820c6c0e9952c819314fc06494fb0a8210dc841884f123110de03d85370a7e032427e844f212213fc2a084370dc6)) (q (ReplayFast.packedGroup 6 0xed40f291ff210a50b421b860d0b1510de32e807b08b21a3c55286d90c66479c2218bd4876b0004033807509fe424403d81fb06be11ec1ad94fb06da11dc22c868f076a183491c86150c26134483393f510ea40a4123891b16fa208c5468919086342a433343b58002019c03a84ff212201ec0fd835f08f60d6c34783b50886472c36c8645210a50b431943b58002019c03a84ff212201ec0fd835f08f60d6c22c868f174a34c422c835f2a4a2e9423d84fd212213fc0b38ce917aa28a484281d3077a18ca1adc07b0d1e079c92b835b01e6059c00a8017145107ee03d933d00cd067e0d7863280eb019c03d84592729019e000807b08b21a3c03a836d06be0da403393fb0dc602e409a84c709a213fc84881df1636486405a804e826b1b8c91c881f08862c6c31781df0c0102e637193fb00f60da41b6834d08b21a3c85a843705ae43b436a924d0c26131c268909101e2077c9ec8b8513262c4c853406780f601d41b4835f0002116434780b900ce48e430a8613098e13fc8da406780ea067c23b84ff09a61a3c05c929300f60da41af836d000253ec22c81350db2479c0b381fb05da473c5ea83b5077a00848f484312116130484e9375046e019a0fdc459239654943af413580ea11dc27f84d30d1e02e4949807b06be0db400094fb08b2196c32e908b004204d402b84430ebe507c1e3413588b22e94a92875f026a28a20cfc07b00ea1a3c05c9293206502e603d807506be0db400094fb08b21a3c05c92390c2a184c268883d01e21ddc53d40b980f601d41b494fb0002433c05c84ff212211ec0fd875f219e1164347915b015e07bca6f85ba817300044c88075800253ec03d84590d1e01d405c819f0dc6396c408860d0c261afc26984ff212213f40ef8bd505c21b4c320946508b246bc24f815909020cd41998081048e09fc14e9269097a23ac4c38ad510e512f68d784bd0bea246a35fc4590d1e132c35f813f27d52046371807b08b21a3c9d393b109fe424427e81df16362f5225dc4430c6502d605a8bd4878305ec84e419fa45e13f484884ff0172000403d84590d1e067ca3292070b0e50da0cfc07b093e48bc27e84ff09a602e403a800129f61164347819f0cba0f045ea82ef0db21b4c30686232442422a1e0c44307920efc010838b2115067e03d849f245e53ec26980b908b2120404084bb131e350207ac13f019f340426840b980ea000403d868f033e03d437182d701721b5436986130c8a2f8484881df055a0d6c199832f000e542400d80cf0789067ea7d807b08b21a3c9fb8be11cfa16ac55f909109fa05ac0da864f0b0e1ddc2dd82930586204205cc07b08b21a3c8b080b881eb000403d84590d1e127c05c80f501e20bac0fd84d11e121b4c6808623077d02e641e80f30172134207ac0010d1e01eca7d8075093e03d43bb84ff09a6067a0fdc68f01e20bac78486d8833f127c0b3819f08860f241df802106f20e2c0fd8287010202bc06a41fb8976263c334880d14ce2a5c0fd90a91a2623b44c188d3142e24120cfc00714f503d622c84c7099633ac078930101720f6c00d950908920f0205cc443033d01d6a7d800100f61164347805900aa18549fd922f09fe02e455280f5001201d45d291950ebf059c24f8d4281eb02e491784fd09fe015402c800108b21a3c5f983db06925354a7d807b0c2a016491784fd00aa0004347845901722fcc1ed84ff01ea34043af84d327f6422c24f8ef48ebf196c54740b9a45e4244269800127f61854a7d807b08b21a3c4ff82e9219e1b64320864528ca1d6414e849f0902020405c84bb91d6261c56a892d131a541205cc98f0cd2417c4068021152e0f140fd8379247d000625d80b9012607a4a7d807b20a60db41b4853f0a82001430a850f08b24e542699091109e074c84280010c66091c62440b9a0a614fc2a084bb000a185422c868f0ebe424425f847b03a63a3437182df0c621b44016864506660cbc05c807e9d1b1d7c27f8f19097614fc2a080050012400c8d7909103a6414c23d847709a601ec1b686150a1e53ec22c868f233a162c746917900ee194c35d863708660ef47f7824712323d84334519daa7e074c0bc81a70a0e06dc1d88632834f05e401081a69a83487c334475fa0a638e403d83690a7e150425d80050c2a1a3c8a58d4101d200fc0e9875f0dc618dc1dd94fea2f30da401f81d306da28a492383bd0c6617cc8bc475f8a7e150425d800500f6414c1b4868f229603a401f81d31a8253ec1b68e390c2a53fc1dd8dd10c6e17cc36186bb03921d7c0bc9179aa462462884cde70cd13d86406881514ce1af49458f60a117442448c5053897601ec22c9206a00b05f40e44d41801201ec34780f3200a07bc174829507b611241fd921b063512ee2a0853f00f653ec25d834d06da0d7c6a08d0911622e144c993d90036174c7a7cf4f0e6d350603d8d4109753dc60b785aa9e9f183428344bb89764cf403d4c4988663d3c3348973130e154462492129e9f203440a8a670d7a484c7b0484f85d2422a25dc5410a7e01eca7d84bb069a0db44278d09170a264c9ec85d329de1cda427c07b1a8212ea25ed0a91ee2467225dc5410a7e01ec25d8b7b0036542424f83c4897701ec22c84bb1d7e127c82944bb8c2a1164917909103a612ec37182df0c6200b41978333019e030c24044bb88b2) (q (ReplayFast.packedGroup 6 0xd6c384824709d219a2384c32f066a42d486081b9022e0afa274c45305fa2034405881515ca1af47218e99188e260c4ba8905070215442ab80a109d222721adc949129a254447b8685039219a45df824704a64cdc4a5907d11890726406881514ce1af434d8557053a388a061c0770d1e54ba03bc53f00021a3c30a807703061954a5986db038606fc64d850729720edc59540778392243c03b800103922f0c061835b121a1c243348665048e1d3c5df85db0eee1fce49488c103ae05b445c47778cd2094445f8fe511e11d7e8d78c648e9f24ac128825b12023f944674709a35e1eba1bac12711390d6e000807703922f0c061837506b616ee4068a67235e246c48984e7251512f632e93c08393030c1cb80770002143c0e488af12e625744968981129e261c27384530d0a16ec47584bd12f641b441188271a0a2ba435e8ded1d321544a4683811a3d16ee273833f968a390441141c98002030c03b81c912b6248c924895f0d0a2e0c47084bd1fba25620e4c00105d2030c03b85410a1e1a3c0e481e729da12f42dd86690cca091c85481d7067e02bc0108c41035a4574149803b041a3c6a2ddc2e903ce162c406880b102a2a545338ae50d7a3a6472192530b7618f41c086bf94ce290c3428437125225bc8b38be31f5252347b594b48c7b34e46e445bb813e24bc4c1897512fa38f42e98bab0b76241432e83188b770e0431e458b929a25447ee894a897b53b475f8dce886f174c7bd41c9818607241add1090cd23f944c741c98002143c1ba80c3072e2034405881514862b9435e8e991c86494c2c581c909ce3ea42a885531ed6103c21c81271a39072603b80010a1e0dd44068a4310162b9474c88150d7a494c2c58e4306f22a54061839711da24bc4c18acb070216ec4be81c9120a02841ad41c98a7e12f434782e9235a07ac21b805106c207222ddc5d3175600ac37887a1134e10e4629458b88a6311c4ba43759242237c3a789508187030c48780010a1e01dc0618bc3121a114c1ba84bf8cca10d648b85d912150e964b885d912710dd64058ae512162d9448b40c380ee143c1ba80c312e625744968981127e261c27392bf0d0a1ec45748a670f9a1a74a4684348187000403b850f0186256c4ab8923126a49244af85d90d0a1994406881514ce1af434e8553029a10d2061c3750186079c174800100ee14fc287868f08a60e94a4d829305363afc0288fcd097e38742fe8365230d0e961d28665098b2d1c49e84c18bbe25e21d2c80d1016299c572807b245641b49e54375800201dc4a78945129a24cc101c5d91af5030e03b80010a1e030c5e1890d235e20141ba932b236234e2061c0770a1e0004061820312e625744c0893f130e4bc495f84e71b5e31c2101c00104060dd64708923074a095c5bf420384064424334833f131d080e29f8203097a00042878077018620344058ae506ea01ea25ec4371d7d0e96470892324923aac4af43758a1e114c91586851605080e03b8203074a24fa101c00100ee143c0618203067e42a4884880d1016299c57293cb1ef64f6c9d78940867f05dc85942038fe6263c99592491a7219a460692be8187253c4a28921129a24cc46f85d906fe28d203bc0010a8214fc287868f0cb601dc2c2941706f2030c1ba920b086e0cfa061c0770c2a196c2c285c902fa14fc2a09417235a224434791bd0186194c59082030979030e29f854100ee196c2c29417237a224470f40778cb6000428780770186482ca768915121a246430a84c112364edc4118a8d0cca178445f44c18cb654841bc94c5121e3a643d887b714ce20549db8669069724bc12889048187000429f951f01860d2c4bd88cd127625f42f294010cc90d2e48684c1127e23442f1834a898354c49de40c380ee030c0be82630a9d0d2e4b9893f130e2b5494841a7929e252c4a886851efd030e29f951f0002143c0d380c312f62564494896f119a23fc49d897d08a617948f084e71966202c40a8ae50d7a34d474c40c38a7e547c00080c312ba468453493da81871a3c00080770a7e547c174865b034e1504061834b12e624fc4c38353156e41b21a5d5310695030e8de80c3282d0d2e22981e7235a143c332880d1016299c5728e431d32027c1bc834b01e601fc62e8081053a000c1a990de869746b465b8051039313141a541a7929e252c4a895310f6501de32d853f000201dc9058437034e243448c890f1bce46bc85241a783ae05e40d3861502ea07240db86c30c610cfe48c918b1212243c46c833f091910de00480010d1e03cc0f78709053101de00085410a7e1a3c8d6951f00ee000421b890c897b008c00084ab0a8214fc3478fef02ce043408a803b02322f3c26793d5192510de48c89150026242a03bc65b05d201dc0f5817d1fd616249194077850e008c2558fef02ce043408a8117179e01dc14a43b58002243203bc07719250dd62c29417235a0e248a1435b934e13943788f2f0aa10cfe6068b1083f703cc0f7807e826b46f470f40c3867e0dd203dc971129224e495f8956800301ec00085370dc24d2205cc1df0c6101d60e5831080cf0ccc061832e800301ec22c868f0002019c03a93fb0dc607ec1b6835f06d202e48608135098e134427f909103be2c6c05a93f523ca0cca03ac067000201ec22c868f00ea13fc84884fd03f60db41af847b06b6) (ReplayFast.packedGroup 6 0x26b2272c2510cd2202c572845312ea21ac28c88b30066269c272879b858609444e344e58c261a3c56286d918021bcc2d1834d09ca32ca31ec63d142e1e6c48288fd132623fa50bc927125e24a44c9d06d14d22efa3cdd30304a219a44058ae50c7a114c45989750a3221ac4d38d1b0f3625f42e988b3132526e607593f0909f10dc000834717091e9e0008033129a254449088f7185a203453387a7109e176c46289b915960004342868f17061a6446f85f315ba19344ef8c00909f000449089510d0a213c4a647938d0a1a64a4687929373000421b834727451e9e000858a85e3094485242bb886e00cc347865b0576514430686d905e2196c4ea951a8577000415d894512ae49244af88f9124630b4342880d1706299c470906d17c2256215dc65b0d1e00cc30686d905d60b0c000843713721e9c84c8809057644ec5f0898f0cd2203440589c3142e1a1453382c3043e3c8a50bcbd5125d0aee21b860d0cb61a3c01986d905d6426415d84370c1a196c34780330db20bac84c8a17124e24a483685e10bbe208c460891f004234141c5844307860d347d44a178d0a10dc306865b0d1e00cc36c82eb213220240008a1725ba2e0c46b8fc327f1285e34284370cb61a3c01986d905d642642058453058609446168cbb101a202c5338ae5179e139c836886b142d2f3e0198bcf12dd0aee3478033000225f47e085df128246cc010838b08860aec1e147a7937219944068a431016270c533865b0d1e00cc30686d905861e9c493892f111e23cc273868518e22f7434c81070bf20a9c4c6821e8f4f0004332880b1386203453389b90cb61a3c019860d0db20bac16184370f4e161489d909910122f543428be1183239847914c19960623925f0c5850cb61a3c5f04bd58b0a241473088ed209628bc0bf47a78cca203440a86bd14ce196c34780330c1a1b64175843717aa1e9c273868517c641b4a468699183217e471a47a792fa1e9c5c2834d06a6250484f838b088647641e14bd5952a25d45b1896e9373196c34780330c1a1b641618001124223dc4dc8c2d101a202c53389c317aa196c000868f0b0a398446f8be1a9b64b7a5eac00112a2252c5e7cacb1a252df632984d101e630025bdc16d04f2084228cc3810a312b2e2699534956f27d4852453f916214fa53dc1e514f5281e32d899d02f62a948888a06954b05ec89d4a7b81560c6228cc5191d31293612888f093ab1934a6d49af927e0d4c4bd451d929226bc4b74437800210dc0c1861900661a3c4fb44378a3a10dc4ae483d929a248447b894b0ba6478235fc5df284910de21b851d121d10de28e803300021a3c174883d0c2a4fec55286d91246190432188f92492257c6168685101a2e0c533843711c21a644ac8d7f0be6168c52686be907b00cc34789ff12b6147601980010d1e20f428e89731786253c4c382e90c2a4fec55286d9125a240c3208643146a1bcc35f89d50b462f644758a4d8806457251ac9870d0a2b54640451d800200cc347851d121a28d448d47f38b1a199433485d90bb6091c4c787f3185a201447a802128111fce33482470fe6247a51ad3fb0c2a2a9447893031211264612889288d6f4654265451d907a000402c80330d1e0ba44c886150db21904321851d0d7e1bcc2d1881f08061ada379cac301d63c2235fc0592622131c075881f29a9147634780330c2a2a949fd851d0c7a174c9f089288c7b18f44958f8b12011476332880d14ce00cc9fd851d124e24bc83689288a3b114c332880b15ca2034533863d1026279451188150d7a00cc9fd80010de61a1435f8be3132a139c836851d142f1a642fc94b4932b3dec4b746f388a619944058ae510262794511868f0066185455288b312ea241443586f3134e346c3d0899389ca19944068a9512fa2eac45988150d7a114c6598353087215640a787068c7b18f44c149918d1e00cc1748ac5107a00044a689510d0a162c75f861527f62a9436c8921109e17642ed8933118a356c78480eb1173282c0b5803e909f23dc616880b1386204c4f2880d109e3192435c51d1eb9213e47b825110d520f6000805500661a3c32d904913fe186416f82ed038606fc89d93bb12321a3c33482472a7a1c4c4cb480584a2265229fc1e504c608f203bc45f06822fca019c0010a7e150403b803309d31b7482a43758b0a505a019c5410a7e01dc5bd80051dfe43a4000850f1a120dd45c2936f09d21cdc00093a3000a006c00a88b100661a9c40293d91b36199433485db049a41a474081e11479204633286690bb609348348b2d1d01201622985d3177e30946598815295e0d3435e8e27078500ce39b800500360054616880d101620545218ae50d7a3ea495f8551069a00cca5747779d022934834437580ee0dd23a7c68508a609445c18c2d0ffa203440a8a8d14861af46a78fa90aa202141f48dfc89d320b482a43758a8214fca77435b89ce202c40a8a8d15ca1af46a78e991c8615442a9840f06e907265468c2c8187049c690407780021a3c03b80c303061b7ca7b40c380ee0b7c29f80010d1e030c0e48bc30c2a1b8c0ec940d0802191485a933125624d9a0e4c07705be143c1ad89570c2a1b8c0ec895f080218c431b86850be61c242198247039219a21adc0c3000201dc16f850f0d1e185437181d90f56100431886d10c6e17cc32086450866))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc2a083b50c261b541618001129e27bc6618453130e4f9c48182d7125a166c468824f188e3bba2cdc7930a8227bc3098033088a190c35b81dd0c6d15061da87f321061e4c4038918876b00cc29b8793076a15043098ba70da915062cd80330a6e1e4c1da93c50cba27ba1dac7930fe600cc4088541105a0ed4874895b12460b840ae93a70c06213c4dc88c70bb62d0a4dcd0e905c207843a7484f91f20cfc1298ad9118d0ed62cd87f30f2620441da481989f647f4272c16b14150ed634780330a82206432184e5235e24241da82e102ba42941238a7d2665139601985370d1e001c272482d902220b22a0c0330a6e1a3ca0285410d4d20b634780330fe6196c2cd88199212337c82a4811909e166c3c987f31022150482a4811921e0004486930311e11ade01985370d1e20622cdc793138226e43f987930d6e201c39b882d0d4e271c40688110b35271e3c987f3100e213c00093a327ba43a24dcc7f3109e1e4c40389b9138300cc29b868f088a27bc309862f0c6e190c0d991fd0afe131c265810d27e126e6342800121d24e8c178882c935b17e438549938cba0b9c36946b7806614dc347865b0d6d213e48d87f30f2600cc29b868f100e2e1422289ef0c2618dc3178643036620668fe84c71372132a403c2eb01e23c2476247f38d1e00cc29b87931032201c3f989189033197417686d28fe7000401985370f262064403868f0c32243448b93fb0c2a1b540df8637089a243c6cd87f3168e199240cc8071235186632d86190d9d201e3c980330a6e201a3cdc58522851e4e37080328ebf19042d2474f82b24eca2a0c65d0d1e150469245198c2a12f202dc00729e900ce000805b00661a3c28c81830caa1ade30686ce8a7f0d041c745198db6016a272c005174a2fcc002917b07b512463db8490886f03c45d243478bfe18ca02dc34712320d1c02d843700660b5ca0686e30daa184c28c9082868f016c019868f068e1b8c72d434789ca243c1a384e500b610dc1da845312361adc6cd86690cca245c2ec874f0a7e4cca3a7c2471bca4ce40f086f3830a1c4a35bd1af122e2d7c2cdc6e30cd2199412390a903c2174c5a38b1b27b20b84a51453f83c2061451e44e580b610dc019868f05ae139437186d30daa184c28c90e889cb0004019805b068e139434782d70a7e1b8c36986d50c82190c30986b70b361bcc2d1459b85ae1b8c34786d30c8a3d2c2cd46b780021a3c40f84d1098e03ac5d1459b88a632fc33486651c2a37940f08a1c8a7f0b5c21b80330d1e1b8c36986d50c262e1428cc0f11e11139616b894d11ee055446286e304a6176c36a866907ab180c4e0434780b600cc34780f8867f23e412688e08577093485240f98cb6183437186ce80b7000415d805b129e00cc21b897312ba24b407c87b1130214645e187cb130e1a1427388af067e23ac51a8347104634145fb834d07aa35fc2d185fd22b90f56347864d13be421a1a3c68509ce2f8c3c942bb80b6246415d800100b625744b9894f17c228d215dc05b1232016c4b988eb125a257432d8033086e03e43ad868f0c1a433c36c859b120503e64c386850002253c273868f1486299c5fb8b450d3a1a641a688eb053a17cc56a891903ce139484191b313be206202dc2bb121e1d3c15d879b068e016c21b845307aa19a433282470a7e213c48b8bbf03ca015c019865d0d1e03e48d991ff18021adc054876a8d6f000434786b702da2f6483a926a81f3015c229803300024edc8548b4722ce1d7c3098823088600843d88d0501f1213e484866904ae236207ccbdd17ee02041a680f88a7f19a412391af0cba213c0f2898f14f614fa4c7c65d05de44640029484909f19a4a2384e7124e095c47247a785de29ea2ddc971177e25ba1eac3470e9e0aec02d8001101a16ec3d392770002299c9db81e5148646bc32e843700661a3c5ee8bf70d3a1a64489861301020d3414e85f316061b648e383d504261934600822d17b201fc0f180e90c6610fc28647a78002299c9db91af086e00cc3478913160619342c38ba50fde03bc82a43d58d1e1e9c3268c010996131c07483d515863dc401f47a78d1e46cc8ff46b783ca098483e91c70c9a1ada3cdc2bb121e0d1c15d805b00021d3c93b84370c1a197434780330db20bbc84c91af0f362a948d98c1d251629a4884479b886e183432e868f00661b641779099101247a400093b7104634145468bdd0cd20204123879b10c644223cdc80923d2197434786d905de2ac41e090c30c9a54e4833474f8576246a31ed23121cd0d1e1da82bb80b6086c00084370066433c30983471059016e000805b121e243448d890911e21d3c489405b800210dc15d889b128a255c924895f11f2248c61682510d0a203440a88171706299c35e86fd11c231c45f1869903ce0a742f985f90e0e1394874840b0c26346c0a68b9d00b61562272c68f01e20bac14a42bb8576000401987a70c7a139448288f311fa4b743428b8311ae079c3cd8b03101a19a451788048f371a3c32689df1e89139600082bb0f4e18f421b80330d1e1394497879b048e263c95e940903ce28bc1a3950905e6190432683d516f91e6e342940689cb18f412884e5156e1d3e1288669102a1af4273938108a6202c572886b101a299c3428be30d3217e49e8874e89cb260c42784e50bb225043cd868f158a) (ReplayFast.packedGroup 6 0x532c05a91af1bbe1abc41888350e361af4053835d12a10e56161863f23be532c8d78ddf0d5e20c441a8d050d7a0d744a880b112e90d763f193aa8033008400b81e104fe2954a4981d502b200fc0ba835d00320e241b083c3072a1d3c19b8143023603421cac6271c150d7613f808913dd075601d803d089205d41b58ac320ca0f0a00bc27f0042005c59c80c518320fd401f81e114aa0614458815901a2022c2e28389003106162248c010c1e2e72062c27f018a02040c281e903c21c4c0ea82128653174c48b431592a2257c4b584d51601061613f8021030a295211cc35d0472001a0c2c01704fe03140408d9902b22ce42e0802100320d740c2804d04730e1c5f9418580320e5425484a5002e09fc06280811b32056411c8185032a0754429831502962ce42e0802115b2127c52e8881038a46ac2e284490c660d0c1a085f3080e3ef450e91991bbe2d0c3f186991046209c54686bd0aa616ea18ac395094a005c55d888100b207140e185450db107560628081030a065411c801704fe366459c85c1062a0ca452e8ab71101061600b827f1b3208641929492818b0e5424f84a50952005c13f802103aa0de41db80c515b207840c28abb0dc634b44404185830a25744ad843d12b106160c2894f130e25cc8b684e715cd06160c2894b129a10f62e98d22830b114c0c2843d0b76114c21e868f0f62290c237925109ce174c4be468fa8363a645df851b130910f6406880b14862b94237941b0ba649420c2c665101a204c52189e508de16d492840c5872a075413f8021011603143478bcf041a006c1c3800714aa065451a818483ab07540458b390b89075659c8ac503aa016400b827f004217046cc81e1087a08e444083c314ba0c845654b39802e09fc04a815f1b312b1600b802104fe0564068805503c2524c440820d146b0b6c670488184fe1bca0eac27f0042171404580050b8207540d588b508922e8a347c017004209fc06881d5142e0834a4945c584fe0084620803f04fe00840f084490e260f0c1ae8018872b09fc01083950b8a220451a88810b8a005c6548159004209fc06b80990d1e30640038b40946b3f6c1e283fd188200fa440c0171952008413f80d701160e542e2815900360e2400388811fb651bc0b48a15889200fa2e2c017004209fc06b808b04fe00840f0844303560f1c1c380188a8b1514000854887eb05a40ed9492872b09fc04a815f139902ee6068e428163029c562846e814f11542298954802f02ec13f801702b2273405380ab0042050ca37820d15a5005e05380bb04fe008405885c5072a2eb41c380170152061452a439581761714053827f004207540d58177072902c605380bb04fe00840458095016201bc1fa83c5070e2eb405781d528ed0fd6037835d218200fc0ed8a34814f02ec13f80211832029c5d6838b0b8a0f1c1e28099011601bc21183611ba62ac405740a784fe008405d80a70286056402789cd071202541e383c507fa43049fe803e817700841fa8b3900ae02ec8608bd514292ce6010827f07ea306405b8239093e2eb41c58c4921822ce410c81950b9a193c8f74b3998322eb41c58ba7167202bc00483771ac931261fa802117aa300260cc17903aa06aa50ac0a7009e0e2450a40bb816e0fd411c827f004202ec10c8a17175a029c0a1804f21ba0cb41c481950b9930061c58bf3887a0f0a5eac0b707ea09fc1ae8405002e27bc5ea4be18c1e171a5eac1e121e637425d3cba723ed2f3e0f09492974f0dac6564ba387862e76202863296fb34148a34b43930625f44c3895112be25d44b58bbf09aa083e288820e95b3471ca3e43f5817609fc01081e1146a430405b8ad9002e0d74010844907ea0f0a56cc0b704fe0084054844907ea0f0c20281e10c6606ac0e28184958b1f8c26a896a946b285c0d5832d046e061250bc05900aa07540d5804d0659171613f8021139a0f1c1e2815f07fa1706860913d007d0fd611c827f004207840d583f5072a33bc0548177175a0e1c00b4395830a016402a839487eb07a40f2818500aa02ba11cc27f0042295413f8645042a4ea48f786410c8600840ca8ac5139a08e40bc85c10b8a0fd450b89ef116210f41e184051ba108e6010827f01a208e451a805503092b1613f8645042a06549d491ef004205940ac83150652502c5628ad900b205dc0e286610002151436a4ad9916210f456583c3085a1002565c4050c712b1613f864523de08540ca93a9065217042004ab7838a10021cac395147b00240574a3584fe008470880d1139a08e42528661030a000402c854527f528764a7895d146a25ca50bc27f0042005c00c8d99064a06aa4f7c0a702b236624efc64b0c8e0bd40bd8a2a841f2034405881514862b9435e8bf7045215441a6820e938f108c21785809383127483d49b9957e12741b6864d10f926be04d827d0942423406d484f83c606fc14943bb8b461f9431c83bb1c3920b622a896c9023109c48e48079aba2bcc94647f385420b1c5db8f1e8aeb0b1c2ba91e08f27394443589608eef04a410f46b79ed63ae2347c58504f241f4322941683930724418453792a650bc4bf43b5935e253a019c2510d12294c57740018d1e0ed401985370002545c0c1459b8882362a2a0cbad11621dda1dac0330a6e0ed42a087930c264f9c36a859b174e472a2cdc7930066)) (q (ReplayFast.packedGroup 6 0x2f7c69e8bdd19d634144478bce99d7195c5ee8ae713a61e8c1bc82c3147229cc6754d6f9146249c4bb89f51292348c28e8bf712261e8c68286dd14721ee453f882312c61abc25a8d0f07ce3e426b2d09f17592f3e3de8823096a2f3c25b4ceb9d0e286c30191350b8d2ad655a82651cd633aa6aacd8f1315350e4ab895f09b225526a0c38d151d002e005895699d751cc6754ab58cae2ad45209473094233ae50e86dd24ed2c9696e89048017134c4af84d912aa4c5c675800a956b2c9455a4d1f94722c3242fc4592392217c02791db23812df62c48b7c964b12845924c5398a620ba5eac915123a17d48af4b7d86723d02592d4730826000450e46a397e61a62209d47300b6195c50f8d1f0dba377c50e90590826255c493897711fa25249948aef0a3a3a2441844139a3e1b7402d905928e6287432b8a1f196e377c5ea841312b225144b088f926522bbc49a8e331061104e32b8a1f00b6347c36e94731bbe2f5482c8a1d164a2df444388f711fe241447d93290d4623d45568bc706a6386416484131f52346c6828eb6964b016c46a9329164a14dc81c4b7d95e21a8e41a86bd105e299c4188ae91a0a51cc50e805b196e09f49948023091e154c04f814b01a202043518b7d12a234f6689894a97ab07cc497892911e624c44908923124a4ca448f83531f521e8c6828a3917a9349657788f89a47255c22989489a3f51cc02d8657143e24744878913292a324c9e98aac9a3b146c5568a211d3134262928e9899bb39440008cb6999b178c7fe4cc585320a4c09f8ccc80ef0e3c86b805900ed1a8e5ef86a2998705fc2834cb7996e029c4a24c5394ce314a649d2371239314e48a8bb5123531266d1890497e735e44c54bdf92ca17d44b54b7d8f8211c45b6c94106a625f2351c955196e25944a388c9126e0d4c2f18b6c81df23ec163892480ef183c878405b8b0a195c077800900ee09940f294f10d46383489d8eeb06720e340be80230b46016c2668ac28d472df4077861d192501de07786a3067201dc55ac27d1d751a8e2c28657227e2f7c351407796fa1b9c32b80ef18922fcc33986db0012161450f8cad0b461a8c0119199158617f430e80950eae44ec0bf8055235602bc55a80d10c96052c03b8a1d1bbe314c2a992670f9132de0538d6e98930d841c48cad0d452fce07785851afe22641b3845b007e128443e4b7d8cae2bda5adc92f09be24824dcc17f264903be32b80ef15ed21ee7be8b2a8d47161479f913e81df161432b94cd03d21a8c6bf8a1f0dce03bc329807300f221ec561803f0b460dac1fe89b917e6183c308838f16b526e60f4826504262ad47d282bc90f7161432b94cd01de21ec01d89b9227e18742d1945306e126e637385850cae533407781e90ca601e403986a3143e26e455ac27d2652337455a49b986f21b9c2c28657299a03bc43d81e90ca6118450e86db1bbe416c03e807900e61144351805700aa0e3c4dc817f158e09947d28a730766084c1618e0b053a17cc48e86af106220bc5748a67091a1a7c4af49b98dce195c50e85050db6377c2c285c90c3a38ec2d1834d0766312475d820902424cbc0a5890d0aa62df43e640ef8dce1b6c2c28657299a07a43518649198a015c02a80ef01c232dc04f8143015a05fc2e485cd0c0618741c785a31372330c1d9890d0d2a312469e920110622ba472c890e81df331402a80570c921b6c2c28657299a07a43518d7f158600fc2d1836b07ee0e3c2e6817f1f4a03bc34a4cc58b0a195ca6681e90d4635fc50f8ce9198a2b0c01f85a306d646f469d8d0180b2078a674c657227e183c1ba4cc58b0a195ca66827d011e00ec36d858503d235fc32b8a1f04263f34088907528a616141c790bf267e132434a4cc385660a4265bc1e901c24742649c5850b4618443078add1afe195c19c836106ca001c2e68023007e05fc13284cd8156054c04a80d081df079405680ef14e601fc266808f080600fa5efcbdf0c3a2b72629c5850672168c2fe87571225312632b86750dce27d456388fd0cf62ffc4bb8277124e0b1c52088cb0c061ab4600c8310eba42b25f9c5c90c663df40bf4b0782ee2c1a5eac8230f7a236c34186ab09b2115c25b84b501ba2f5414e85ed0d3d2f5610d8d5d03ce1abc1618290979f1a0c687869d07ce2e9e07f82a697472bbc16394dd10612e763498b3a96f324c44778b7113152d0e91b86ac963f48f401f488d92fe262c3eb888d20822622446c98b0ea23a6c4468acb094225fc1cb8c2f126239ac8278985163e35541bf89609673128422e9502911b1d4414182711262241c44682a113152b2e4bf83970a6e2b2c4c485df1f652b2e6828953072e14dc565897716721154408896c967311b456cc4e713152b2e1cb895312fe1f5ca2a88d5164a2842562c16f007d2ade1b6849d1b4a121251ac6e90ce928763f1896b12ea13544a849f985422de24f7c6570ced27161bc89c48d1f02dc431462388ae30222e2c3b3071d10f699f83da87eb05142a243b79a42390a1cad4ab294d0d762c28ab1133a0b6c4fc41d5901a20bc3598989238619a205ac36107850066010827f1832005c0f08a55292622c40ac81d5003200e40db81b502d6331419b93ff02860b5417086ed093e0344040809d00e6418c05a85c3076e550205ac0090a1a051c16183c30866188c1ca85c70c8e) (ReplayFast.packedGroup 6 0x8ea514d1630f8a202c51c8007000a006c45885070c0633b24f3c6891b89266e723885f913a154a41cc815177d1fe60f08d6c8f8b09ac2a0908289d3115c29290c8802b001c00280151162078413f81aa84d7001c002801b002a13a4a578e8d14ae1fe424e90bb078a09ac3e284592a0e217c0038005002a2eb423d8a2884d7001c00287f909d252bc00a801b093a3a3477f8a570d4e42ec87c83c7086609ac7a48b0d106a1af4528881a8ff343a427494af0952001c00288390036005427494af1d1a3bfc52b86a704d63d245a083c719d210cc0c18bff114243e426a8a8716191d8ea2786570c5913a652b826b000e001400a84e909421d8c3fc950d28aa0a1475c476389d21284002800721d2006c4f393d919d21cdc1bf826b1e92295c3538c6921f20b1c82887ef0fce1fa43db87631d8639843e28e8113360dbc3ab49e78b1a31a487c84e914ae1a9c1358f49000e001400a84a121d2279c3738b851dfe286c66682850cf63ae63219514999b001400384e914ae1a9c1358f49002a21947ce8e8093cf001400384e9094243a42c68a570d4e09ac7a4801519361cdc2ea837f13ce190ca35906910ca093ca158e8093cf13a425090e919361cdc1bf826b1e92295c3538c6921f20b1c79e8af920d23a0482889e71cc131a60038005103600044508687000a001c27486550db631a479e87f898d353bc39b90e906fe00044508457159913a6003800510723ae4401835314ae1a9c1358f4909d21b9c36d8b851dfe43e49b78b811d7e1f125c0c45517022c32274c007000a3ae44018ccd09d22284762873721d220e4634868710353b1632b9036999b001c0028ccd0f8a000475fc4270fdd333600380051036001c002883908aa3ae44018ccd20d13ae6003800510720e5c52b826b0036005467487370306228422a8eb91d0251c45c286871d7e51a483485dd072e35e43018a609d7f001c00286e70db63bfc87c851529853ae60038005003633a40c188a110723ae426f881a9d73001c002881b000e001441c801b19d2060c45084550d0e295ca2b86a694af32f452b4e899d863d643da4c8396061ec252bc8b1000e001400a8a5721f2001c002801b20aa37b421388a10d163e1c87485251d124f646748c829d1352bc003800510721154135801506a652ec77f84d513ad28d624e8a3484d72eb400380050cb23a241358ab30fdd3aae2888ff89d1b128c7894e898cb209c45f38007000a1964a4281eb24f927e6163824913f139464e0885c9c6b025c0b080d2936f2a5467c4541800e001400a88b10cd2199412389b70d4e150412d82570e6e1fe474085d3035205b49ec49b78cca091c0038005002a22c471a87370bb626da71ac247000e001400a88b1136e001c0028e2104a63a04410865f244d150600380050cd230b412d82571042197c2a04b4f8c06141a52ad0e91016270c51c8689101a09341118c65090e1aaa4dbca550ff11bce533906c83f7086c4ba89b710622ba43799173245618ec0fd49b79306262c5cf892e844309ec05b41fb92be262c497890515e220c43ae875109420b1c228845712d626dc4c186571cd65404123828511da088404f891b13c212045be81fb103526de228895f131624bc4828af1106a1af44188c2f0942146c16386f312820dfc828823511a6027c1428b4f08fe26dc06a4b4f8eba02645a788ec8de71284379895e8c5b1284010944928160a14321862c8de738d4728462daa2a015c02a8fdb0c5a1bca728c905125e262c9c4875d106246645784e35813209f471a84810c863a5a71ace3506be206a71ac27d013207a48558b391e2e0854201811f22b102ee05d8668852f0ff4201857e85230a5c325829095b32b644a94e3383ca41f2713cb6d1d5225aa6bcd4b91af243c2541c87b1efa184454147318d161cc43554e23816e09942094e198cae161479f8e0c9c2b1914321809b1f6d2b1e32c8ac69c27020404c846f12a5384632c90bc94d729ac3334dfd88b60d9c241802d0b5137b637484a11c25374e44f8001116d373e3438dce9ba3146c2888dcf920e000447d4dc98d2253226d7c4030a113696664942095a312645684d9984fa02da6bcc44f007a078a6b7c691053134f65f9800117bd33ae01c8508816f2fa4a3980b719d6244c69e851b123934f64878ceb816e39ac5f494730dba377a351c98b0a2a25aa05bce6b016e251405b947312ae2fa405b86a312c11ac636e896c8d47016c55a80b712be1a8c5218d050f96208c2a88d0f07da484c32b8a1f00b651cc55a8e6b016e257c3418d051046290c3e592530f461ee451c86dd17be115425a83cf1a2617b44948f910d611a8e02d8ab51cd602dc4ac890f0dba451c1a9932912691a3e22a891b0dba25aa05bc05b1cd62fa455a9473265202dc4ba8951131625f48fd894116da2fdc3d187a9148628e457287b913b61f2c74c855112360e7c36e905912d61aac25a85ed0b2102de994805b1cd62fa455a80b712a614dc48e8bf70dba341482c88230d4502de32b8a1f00b651cc55a8be91d7639ac9948d6f0d0602dc411881d104e34145748a390d7a391c556925305862f3ca5281e514e60bd43474bcf9cbe154c5ee8101076e0b1c44e40b780b62ad490986570d062ad402d8e6b0d3a0a7450f947317d23aec9948d6f1a1e07cc0f386dd042632dc040808b016e))) (q (q (ReplayFast.packedGroup 6 0x31a6203802d1f9115de45d824d1bce379412386ed02ca44d42bb8c69093641840ef8337066a00b416d8005088a4aec2c04c6982ca15dc46984d3226a231464f8005088a31a404f88c71dd600f401c81df0a160cdc19a8001053a00b416188d51a123b52775c8d323fa23247758331053a047c3fb82bf10462ba44258e4311aa143c30990ce9dd70b0c16e8eeb11a931a60b28c69229a0cc2634c8d302ca44d464f8005088a15dc269829d005a31a416182dd062623548cb8d098c06408a634c11f053a234c0b2887f066a06c48fe82bf1192432c22a86870fee197440e88c711aa28e4684852518d23e2264fc57702ca21fc09182db01560cc419a88d3053a047c0d882bf23fa432c464865d118e342446a457782ca44d445d8c9f000a0b6c0558331066a08ec0d88577094a008c068811b057e432c32f81808aef059477885769a13149422b86830fee208c40e8ae914fe0eda64fc8d302ca21fc22291190b0615fc461849b0a1e14d429d88c71d96231446488d520b2137c64f87bd104620c425b84b50d3a343c7c483e7025a1db264fcd0515d22a342368c9f1a11453616888bea26b07648a6511982ca12942c1511184f24cea6f4c8e11bd2146c887c00111dd43ce0f588d89cf3025473c4fc59f8a12d2874c365007d1fbe05492fd0fde013a870c1af02e1437e0d781e2a1bb078c31950b383d2013a047c08f009d42ae59a9384a1375394418509787624592845c17f026941ee29d907a9c33161470f8e451c3253cc1c691bca10f10bc2a250838586375283dc53d000907be0f7804e9eb310ac0a28004815b02b4027449189222002725cf591c9609b4836c17b05ea41b48615075a1ce43ac836ca2b20cf02a486e4f5982f616247ac826103ca28ac8754f5982f6197c2c485c91e7e25fc7ac906705ca2472833c93111de197c0bd85890b9a0e244a19067287e2472833c9890bbe419a834c26d221d3d660bd81e104ce0b6c7ac908919c1419e12b902d131534be6978e1e826b4c9409a85cc9da33b4434c4a2980ae28a2832c88d1045418e22b895e83f707ec482505f8d9e1b4444281470009416e04b811f08fd4156250827d0132035a829cded12a5412e02b805905ed389e26a896c936726cc8614ba788aa415c3e687cb1a0a299c3dd8e271a5240743fb84b7114e2e9a824c2c30e2940e614c8293027e0be2801c831199d3ff617582e90009313e28a8c4e9fbb13fc0c14fc9852a4cc4089803e9cc712647bf847f1cc60246048804e9f8720ac14d4fbd996a410a7dbc65903ca09943b580550286060477e4fa78b0a2c842d284051f953e9637693b48ab70b8416f855a9e5b1b8432486431e593e4e1c4835f077d3dfe83090e08127024c0274f718b4a168c0b7836f007d117604d850308fd116e22e845b009d3d86a2e94169ebb1a644c54f4b8a2a2522656c97f12de14544b2446185aa001222fc46108be013a58fc58520f9014e0298b1f080a101c7a58cac9eb307840d24f4b812611742414cad80a6013c22d80991e95014632f90f521d5013e0278050963f09cc6da90c1163d014e139864f0c8a07a4a668cad06ce10147868052995b19446568407261932b66568f0d04e6014e04c85c080a3014c02880049e9f4164406880b14ce28e434c909b12bd3d2e139821323de00b420284829e9342d416a83329e8b05942528ca89837092c60d4f3f8c22183c0024f2f8a4a25aa791c909122a3fd445f4f1b930e31544c44f198dca53da784c4971cc93bfe7fd882e9deb24ac2ed88c098b3202c51c880d0f763162777c45518113bae7c48a2110953afe84893949ce707f40fc81071ce53ae6498800112490f0617682ef07820012740c279004205b45179409164219140f48361299933a62ef8664999b07ac4844c97832e2c82634c4df058604b419884b7053a1efc41387f694fb09fc53e4c1388aa325a5a7c5251f252b2643f88af2816224a514c05905f1208613282128fdf304c2d1473783ce20bc3dd83448a83115c4914345896e006e06e8298800f383c1a185cc800b22c400a90f9000e001400d855b1e9d00561359083170a15044058a390d0600144588007175a156c39b80150fde180c84b401584d6420c5c28541101a2a542ad8737002a41a41a2882114aa4f64564865f14523d22564c55b0e6e161400393ee94ab17845b14a2984d62954841480389de10ee2fc8d0e868b09ac8418b850a82202c51c8683068a156c39b86ad0c0642621a2c6a720aa3a04155800720960b0c6d38b850d0609ac8418541101628e41a286030d56143c16190550c06001474080070876156c39b801500363d0413590830a8220342ad8737000e0014323864d0b0a28a498a8802868b3a0400382c30d4e4154155904b0ab61cdc56483450c8e0a4a564c0071d020b0c35390550556412c6d3476983fa07e4083876890430014003855b0e6e006c4588b4e8fdf1ab43f782c3058e20847e4865f04892a1e564860b1f4d156e1359083002a41a42ed8665102627942ad90f9002a41a41358b292105295e332881b9eaa20322adc00111422e1413590830a8220342ad90e8802b43a40038005103609ac8418541101a005487c80010ab62282514c007000a3a04825829b01ee0acc14947c584ae3c7a00ac7c5101628e451480150d4e001c0028bad11620b0c163882104da) (ReplayFast.packedGroup 6 0x4eae16e8267065d4e9e50582b7222127762ef89dd19d14e8e334880d14ce13bc65883f11a1d4e7e5f188030e0e3e447b786aca69324442879348a7274d544e553899396352e1648d4aa6eb04ac0a8536f8a4204ac2a94d1586ba34529b6d07b0da54d9e2c4806ea68f192432383611d994d1605680e100fd4cf624d847f26773fcc046533184da277a995c45b0ca50f8603283e0900f351c403462d9f0e18b27f3c6a51fcd31663448c588163118c0584f5f8d4a3d7a8edc689268d3a1e3528e86846b146c11a4763a8aa1d8a054c45f0151104e1108412a2a742cca184e6388b6398a88ac0ed22a53afe22f91da83d311640f44e2388b23afa0f6c2211c45039e88a809c809f039c02740e181c2013a076c0ed009d0226044804e811b0234027408b8116013a079c0f3009d01f603e804e80e701cc027409d83da013a03cc079009d0026004809c81ef002407b532589be243298bc4d5291548ce1399232a623116c7845309812e140c1b68484933f00844cf530592d625d4288895e9407280c4c55303a3be235a980c081013e035a731c5031cc54bfe56c897681d303a402752fd811e084a4e8c45313a219a2979c45314fd4b4e23d9479212132c62298cb10cd14b061b09526a5630594252857a88cb18ec34c84650b214aae2038331065e04640d9803ea52312d438d87bca51b1904327876aa4fb16143f7876a9357115c5b040a9815602a44d541038206042c2a9527980a62b726bbc5d91aed49a67aa87b0a0ab1494a568f88967313645a2486586fe115c7fd94b683d3025c27f847e826f115c5a740af813209f42508023135e315c82a8137167202bc43281e906de3c548ac82149673415413e84a118ae04dc59c80aea3e302648f84c4f89b2313a714c24b0bae38a2933c5d70e7a1d6c3f0882f03163e04543930699ff0a0c67f525188aa0a343fb4aa385422a8a538c2a108ae29c2926c24f223d491e1278bb69cbf1a2c7d7476d8a36139c7d487a31486341451c87cb10461abc712869d1cbe1db2922c249176d217e28d87a31486341451c8a7f0f96353c6a6885e9c3337d432b8c9b206e128457b8e18a243128433c43e18d0e1e8c3dc84b5096e0f84890523f89b2447a5dbcf1f05422eda91bd09b161948ce15b832ca45f051ca5845cb88b2424423e847f22960da42e5522981323cc20fdc5ad000250540c181fb093a3a0c2ea860513163dec3f0919283f70a1433d81fb0b5a4196903818283f700042d68183241619640fd91c128321d8c7418605209a41944835227a43225c290fc0f509321b9ca3552198c0a25da905c4a1209d481e13d84592a02128404c8fdf0c8a46e49828214a3ef255c9c8925ea3df11f423f914b06be01c6038804ea17f162432384c71d1642fc8f4cf3f0a0d47962fa916882eb06ac0d481dd02e9477e46d82c711dd476647e8dd19ba223e2826c93111de2fcc4d84d458d321a745f98c4d234910de3498436884f323407a42f788860f1a07ac183050a273c8e88285030600042138d45209a476407a8ab105ee193c17a504d80b205e4a8c904ca3b3515400091d1084e470400094cb1926244c9dc882f155a243a6a2d1d10306000421391c10c0651543088f3f01ea532c9e98b4281eb0a14000817b235a277c05590691366351407a51d183063be632b8280966f09bc77c8b37035e05d28e7c4a30f11472e2e4819b0c6d47261378eba9023000440849ab9356013a60dc8e512de24e460d88fca38346740009198a36b1a2449851b38d1223ba30cd2b9155218648d8c2eb00094676342919c8fe709543f94cb58fc632d45a251ad8ca21934a7851a190f24a2a8cec68d12d5461e071829a9c4f389c4a9517b8a2a333a8bcc34d1c3d29b632d8a6c90e30dfc43851659192149446a5163a82a16ca7a5cf4b128d45864b28455129545364648455118941ae5f2895a9f93258422b896c9d57243c22b8eaa970313545c04eeb80ae015430d4bcb91862f2c463407f80fe013a755c90f122e244c4888eab12153b7e1708332905b20b44a94d099dbe259267bc1c5037a18c2645c6910caa1b7c6454c9f82ca1bb419b4577855622fa2a4c1d905be0cd2061c8bf018623242bb88cb1176093412b8de71bca091c43f81eb05a2231c288845711a613641fd87b10f9620bc7ab8553013e33dc11f865d11a90fee3438a670f761a7425b829d01ba0a42061cde71bca22fc168949b1bca379c45f82d103d61a4c1498c9f0aee232c00088d51bca379c45d88bf118e146c349824d053a0abc85a88d30186116468485491b56208c40e8827151a28e435e8665178e155c3018433064e0fec56184c71d1642a42a2865f20d610ac2e343278c660c9c31745498a920f5c02745498be611643498001098e3a2c2a4842108120dbc765c5f51199342645d824d0aee232c00088d51bca379c45f82d1118e0a7446980c30d0642d41ef82ad193e095c43f8cf7105e299c6d58dcd0be61c3439c815102464aac1eb931706c64e4c2a44cf78d06146c5e38aad02560b343ba872d0e76011c0a884191a9e2ba473840c38d06231c28d887f118a3b2c273869d104620740618826993f15dc465800111aa379c45d88bf118e146c126887f09a6234c3418c9f053a42d434e84fd1046207441388c51d96030e5748a7f0d7a390c0618552993f379c45f8cf71bc9)) (q (ReplayFast.packedGroup 6 0x57476f51a1a2aa486c83d4f23917e24541aa8919123646bc4848f23293e203446c8a6701321a64269845b08fd2d562a8855307da2d52891ca2b047942f62ec8b9294d319945348a0ca15b09347c0503b8c1628c2818c1e11fa618cc3768d56a01b147c3048cd69f670b1c3e24fb194763e2274ece9d121d3ade29582c90d5d0c0618093069d57174c5b04e5182ca1bb453e4bcf85421fda4e7c81b0cd1125609786ae86fb09c44e7435586aa0df46cc88d886fb2f3c1be8909235e246c24a8aa286fb0df41aa86571b2623c25e7cbdb06fb12a48d7891b06aa0df448684951116242c2538913121e462c75589150b0a530470c8e510db6208c40e8827198224746828ae90d7a2ab453f851b179d3aae8d7837d121a1254a224e51a35e246c24a83551b324a2a1bec35520760d5432b8cfb06aa323445f8e5111b223c41258495123646bc1be4e5186aa39446469329015d39461aa8dff84ca02da6f1c45b09012ad62c48092892b0d5424a890d156a329e24c8788956b125448684a1194e23c4489891b09b22444000891d092a243422c8355156a23642698657111619d423f86e9010227e44844c9b8942326a653c495121a1284818835497cf11f41a685989787128423e4af9893a326a24ac463092a153493b432394120c8c2d349bd894e2be224ac913094e1e241aa437da4ba317a1aac35506fa060c488890d2762246c8d7806d28063e1c48e8d5d07cf3d544174355892a0d54a25891286ab0df40c18911121a246c26f91af092a0d5448489bd194e1b6c48e851507ce1e8c5218d0514721f2c41186af17ce154a4dec90b06fa24340c189111236137c8d78355122e4a2c4118ae9137912561aa837d121a060c4888455092a244c26a8bc328b6246a5f3c3030fed2f0e5e1945f12392f0e1aa8909092a244c1be890d11e2060c4888515161a2f9c4184495921e245ca2a88bf12160df40c1886512210d5637583551786244a1f1c09f09290df61f1865906fa201e24c8a1886fb128448d837d117e245c403890b0bba244c5ff891d1216245c93d8ec7121d201e03683e3a9f60f8c46c8355100e09f4728480786fa0f8c05788d887c7246c6f6891d11e2222c1f1437d850a0df41aa89171ca2242c6f1890f0db61ba437391af123a324c4898aed08ae201c4884de3894219fa1f1c909192649121bece1107c60df424c8913121e247428d891712160dfc685d43d199d320e71991c718b7161c0494c0f89b221821bec6db1fa10d561be800112220d5485d91af1f1e3aaa430c511181e0e721bec37d122651541be89130dce0d5424c886111e2246c45f8c5b1f0e320c33f89091f3a09f446c4c5b922e24542eb8355121e246c48e890b06fe41443f087e7152a1edc761891118b650d2641c37d12261b9c1aa8861121e46bc48e8f87192635747c4934886fb21841aa837d1216320c45f8d0b06aa2474430837d1216320c45f849d121e146c47891af122e24544188af11aba28d47c28643048e09dc46c8e2924cd342e478891d0eba3e1c856890899071534316437d921e245c48a85d506fe342c48e8917123624542ea890f235e146c1be886111e2222c3e688311a9e38946e289ca90c30d5432c8cfb121e46bc48d8917123a0d5448a888b1212218424c849d1226242c28d85d506fe0df46858c298a3620c475b8d4b1a35218632c8c83121e247448b83551bfe1b9c489851b0cb224542eb8c291222115c430826510ba21c44854c29922e0d5448e890f1bfe1b9c48991af123611645638909122a175c44588d924ba3cec12a85fb1bc61d447d98c2903ed378e41188311b9a003c9c44c83a17a22fa430c91b1226136448491af11b249744304be79a0a0f9a1aac355123a245c0c1890d122224544878c8312162f9c03688f097cf245c486818312220d5448e85251f6224246f184551f5d0d568068355095233fa1aac65517ce245413e89091236060c488890d09be46bc1aa91a0a01b24540c18911121a246c26f890b08aa245c2fa8b3c9f63244422a8915123a378c7c3890b180717546014c838a4a309426f891a97870a0c48b854d0cc61ba47c3891b235e2f6c7d88677121612844878bc31bbe19044868c83257d0496092891a980b128433d49bd873a243a403c2850002060c83284a108b2482ca2a88d912362474484888b122619ec32c88f1121e27e428d8081272e201a435c16504d20cd23cfcae5147221ac31d8dc48e5f05ec32f80e70489049622a84d508de1a1c34e810708da1a641f8888b0e0e1cbc25b80df024a154c7aa87ca87cf118c22a888b123636641f3890b203a4f2434384d508aa1ec457487bb0f9a353c25b91230aa50f9e2a6845512360e5c48984d90d0e222c3cf87a3148634143dc87cb1046353c25a85510d320f9c602479f9236115448984d908da0e5c343879f137a207441387b90d7a12d42a88f6b081a35f61ac8d7d087126f648d84551226136423687c1072e1a1c445869d201a1a623cfc91b122613642318687275a24246898355921a137c22a8823103a209c6828ae90f721af43e0846d069a0d4c1aa890b276212dc25a80fd137a244c98b855101be103421c879f0e6926f661589bd121d4ec69d889130946243c5ff852512394ec6288890ea75b24346cc81831222137c22a93ad1046341423683531f0e242a9d6c4df1a25) (q (ReplayFast.packedGroup 6 0x45844bc8679094e12a46fc8b8510e21ea261bcad51a82060c8b08979186e2fcc36d8d9b094e12a46fc8b850f520e4c4384d9b8caa19e261bc97915aa35040c191610d0a45f461b8f870726298261bc9791892000c9518c37112935062508d411b071b9c33f4d41980a2e147358655282a2fcc32c8979094226ac5e388310eba30bc6a0904f0ec64b5c3d44d419892000c7c28f6312512fee36e8354977b146c6fc800117e52d3e2f986b70dd62b54226844b0dda3f4c318802303be00fc5a789b70a06126c71a814501912d3e5c2844d0f52000c76585e51b36199a39cc275218202547a683308d6f1bb479f8f99075112ee17090ec87533cfc00281d90c610e7ea08863882a33cfc3194129872e2d1c4bc85e5119a17e445389ab0d064794183801d09da1abc355870705863dbc6a689150e2a312200ec9ab060e139c4db84d917be116426981bd0006091c1cb8831151a19946748b4712f2007412b825122ea31240f2930d0cbe277c0bd86531d6242fa00ec9ab10622a34674830709da479441a86bd24a626b438284e70d6e0e5c3328b4712f21e443ae83f3037a000c0c385f31252078400e815102463cfc31984330aae0ea4094812706f2141c0bd822718910546386873902a21f1c0244307837a47944d58683097620c4417883515d22a3453386bd0cca1a749298e250aa2154c1cf83070206124c3868e7e8bdf078431944bb8d0647942f786aa837b47944d586830cd2202c40a8a8d14721af49298d4f1c4a12ec72381bc935717d44b744bba3ca19a41f988150d7a494c341880b14721aac2768609037b1a0c334880b14721abc40a86bd15ca204c3a080490256352c165812f0aae31242498d5107420e7c2fa892912f2245437880350e923b8476540498bea52d2001c2472772012476581bd169e2b541298c4903ca26ac32f8cef1e7e000c52e9297000a0c5e6a09230800717cc9dc81bd135601247658b4f15aa094c62481e50cbe33bc79f90f5062e12ec98b87a90bca0b745f991990586091c5c28665101628e47c486af17be143c001816523c912ee86083132635000e0f28f15177a000c0ef844523fa2fea18bd3b900923b2c5a78ad504a6312416e8bf3037a26ac32f90f5058607946778f3f048e17cc376831706420c7c78a84bb000726dc5c284531d96008c3d484ab0bca036c04089d30a3a000a4d5c049169e2b548548b851b0600048ce89ab17bd360e0248b85169e2b5485481bd03e64ee417e919917e6199440688131486279480d89b71b061a5c79286f50bea0fc445382a69b07299c34e91db09a6360a80dc049169e2b5412393b9037a3b2c1298c4903ca47c478a82b502e5381e2298b609b0705942fa918519ff12947784c0d8a5e406a5c2c5f512b12d3e0de80492772091c8e08f87016e1ea45a780af136e060c5ef84df0dd602dc0c18635996e275c40083530f6e18d25a7c0b71c0e19640f2948325f106f60248ecb2772091c8ba825915aa1ba44f7804927723b2c8ba825915aa1ba4123824b1892196489089b71f0e1ea41c9818317be32dc26f85f512b225e41bf81bd169e129c67f8bf2936f17d44a547a98bea24ea0dec1bd0f461ea457289db142218d66fc93ca837b11b41a989591bf221c44bc40678dd227ba024d3b9048e25f4469804911da092c12c8c4915aa47047c386590dd2250489085e312a228444ed91fb0e31012646993b9048e0124624825315aa3e1c05780b7072626dc4a8404992fa4ee412393bd15aa3f0403386e30dda46645f9897500920b0c332880b14722ab44af404992ea3f040f2895f0cca202c51c8ae52912260c32f823f013e4f040244067848e4ee44be93bd15aa3f040f285f3181a48445f9928112be0b64033809f01562e1494b9135237605946c1406785b24d0c32f823b00ce01540c0406785b208ec0f288b5170a06f443180670c6a112486042d985b20b6c002534383ca4d0a940d211181a091c9dc897d277a2b547e08bf3048e25f49de8ad52502257c02b8f3f085e260c9a5897516125222940c4432501360e8b98d82a50317cc3175211848e4ee40f285f30cba0b7455d8cef047a4e249409210a78f290c0585211916a2e1436a8549243615a41fa4c0da7724f246069389131530369dc824712fa4ef49e4895f03ca197c6778f3f279a4a5c52e8005013e48c41c693c712822b544be8453242225d46748c0d1cb1484634493b9048e4ec41e9921117be319c42553cd85a2246a9e4c247277225f49de8ad51f82079446989b7278f25449e0c09910c526de4c1897d16da4f3c4db87e0a77b3e1c32c86e9016e2504700898303064ef29dcc247277225f4469892f04b6093c12a8ad5189223b432c80b71d2e260c0118941072626bc4a88183277a1b6c3738bf312ea46ec6f08a0f12bd4ef64a889bd12be4c149ddca1d18494ee61238ecb0bea24a4342825b049e095456a8c4922ea196405b8e9712f2008c1c9893b135e060c8b093b5137a25646fc8ff8a76b25e436d86e717e650549d9c96f1d8e25624d7c099094238044d786e71e614ec637690c106620cbc0b193ad83be00fa9cbd07b0da94e266eb891aa6931b8c306865b0c5e108420f80f90c8e171a98bc4430c5d375e371860d05ae375a983c65b0c1a1b8c67bd13b19ee05fa933d241027a03da701c6411c052d263728b489dbf) (ReplayFast.packedGroup 6 0x9bc83640cb970a16fc051865f0be600048ce8bdf0ac20b0c16e82ef05da0b9c95080050816174456a839f024e314c0658379085619a4367880b0dc22b9411489aa824f4a8422b8ecb0006302c5a0880d1016205c2938a6715ca1bf42479213024e1a5c186439f8ac20b7495085f30b7e0bb417780050ba22b545c2840b05ce0b0c0008bdf08ae4674323839f15622034405800314ce2b945a092130a4e1a5c24781271515174661b86db1cba2c522b0c5bf01460e5c32f85f30e4e174461b86db162a18bc3188647085615847be8ab11a8117460008bdf233a2e142df80a30cbe2b542e887ab14da4a8437089ab09b22e0c8ba81e504c643ac11f8ecb0006027c8158c0a8ba3028c5c28ad50e4e143c0008bdf08ae16fc323869115623b2c00185e50cce20344058a6715ca12341bc85d120f626ac26c92128e4f00045ef85bf0cbe1b6436a90cf0dc21b6c4d58ad509b21c9c1cf4b41901a299c950921319762d02684c1bf0009314e0bd850696830fcc02445bf8b7e2e12393d2e5101916fe39385bf1bfe18345f986851e7e180c4d591e5178e0d5441781eb05ca299c77b8d4509b22f7c43bc0f11ae51c9e2df8f3f01461b9c393826f13dd1c9e1cb80230156129c138815b01b1019e2fa80668b7f18345f98f3f0c062b542fa8d0886574a8456a80cb0c1e01645f9865f0cd2202c51c8ae506562ac42e38379071a16fc04e87270d2618f66dd8bde86574a8456a80cb0cd2205c37e880b15ca28e40e580590c8e193c2c4832b0e4e16fa195c5890c9e1934323860f02f6141c215832b013e490442580cf17bd0cae0bd865f21ce09148ba82c31f35032e307800304ae2ac48ba85890c79028e32f85f30f5239fc0018b851e86028c02b80590c1e4c5c58b838b08862a3c31980cb15aa0cac35b86e114a62fcc3278647259e1c9e0f181b1246a0a6416180f31f122f7a195cad5000626ac334880d1016299c51c832b17e600043718bdf03c613640d88c8724250cae3528683155a1bbc161832b1c05032e1be87a881471ea47a1865f014616241c4941701960d540f582e52049032e1c4865f151e18345f986030b12505c5c28e7f00062b5439089ab089a129406583bf1f260d3440f89b71962134c26f929b17bd1c865298bc6819739fc00185bf0cd1028e3d480a30195173e3348a3b171916fe4068a6710ed032e04e8e7f0196022c7c640cb9e86032c04e8e7f00063b2c32f91750b7e08fc122826904e205f456a80050b9e1134252815b078e031c390880d1de62452390d25d14ce4874269857b0a7205045ef807f0fee116c4db45cfa54246bc4d58b11101a2e0c53384d9276e2f7c046845b1a6201fa2dfd1af170a0b0c16c872124ba26ac11582ef17e6314c556422b9e7e013428340cb813a197c06585cf047d032e04e865f045609140be800501da4454324807f0196031c0468b40845708ac17291e8814702743d48f431cfe197c2f98379014611342df826304d21c84122817d0b86001431981e303624b3c07682908e431c8456a84a5089a39fc2f98da105ca1c9a6d0cf3f202e0012393d1af254245d415080031d96056c0a3857b09a629ac2f089148b7f02741bc80a30e422b54252844d1e8639fc0018ecb0cbe08fc12082d90b7e0134917815b05ca1a142bd80d509a6022c48a925d0bc229aa390c6e704e23682051cf43170a39fc0018ecb0cbe0df44d5821b15aa19a4406880b151a2a5c51c8ae504522f7c0008bf30d0a479455689d11a9e124c161812f014608fc39382630e4245d47f6c0871fd9406e22b84d9264e12327a1cf43071248c27a6ca050af12e9636e869308b22e927a1c0ab0cbe3cfc54792309dc30c7c3194e7f8be609b41dcc17b213e039c17a90c30286001479f81bf28fe54841dc86329a1339fc6848669000605ec055906921ce0b6c8ba825725413426341880b14721ab435582c31a12536448a4e7f8d060e7c4058a390d5634243498914873f19a412389df000504a62f288cd189217cc3348c2d048e4824950812903c24dc4376839e89832d1c2604e2f83c238ba712c6e3263903d690580f49bf318c43f2861a9b3717d44bc4d419dee35e261bc6db2a261834a8b8a6d0c5e0bbc21094ee953f016420f8cc280cf3bdc141806690cf3d0c854467990ce2e12033c6351a8202dc4db91750cf2129c8b38b8510ce019c494486788a61a14a2b4679816e45d433f86db0dd232b45f946358cc618d433c8c4910ce413ca2a828528d624a44d58d410db626dc0c18bf317be0f9c58646798c6a19641388d41136e060c5ef84df0cf2366c61b91a514822a7c74b8393276a1ea26cdc679282a2fcc1388d4103062f7c4db863512f2413c7c383930f52304c5c2467984e218d436d946b0cf130de5f994151a123152433cad50d0a30dc141827d10ce24a48ba8cad17e6000485d8bdf136e45845ae881d225532b64948c49114e4a8c922486795aa32b454b8d9b0506219c13e89291d3645d26cdccad15aa35040c18bdf22c23fea656cad51b3620bc3f08ad50c6a25e46a081831bf25154a3586db17e632b46674df992f22b541c98c37172619e45f94d9b8fc21d6c4bc8283050a219c13e8929072616cc8ba8603282a0d5473086db210518d634284a7094212a48b389b7030618d43d446798db619e46d083928cf31b6c32c8d410306))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c40ef81d9007e00140a28e348d9b1a145f985f3003a1bb40b284230a1e078453e92bb26e60b0c16c81470d5e3124002883121fa2a342258667218219e61269174837b0594376801d0be61c9c0de8423a152219c53e8fd30846071c366861a837b1c9c28781650dda17cc3b8919d17be19e422684a523422fcc0de881d10161fdc333829d048e296c00141bd88aa137c2fc8a390f721aac3578ed9096a180c09684150ff2012400181bc8ee3143c37685f3000214e429a8bf30d0a00140ec86650c622fc440547278dda4d2c33c800117e61ea400e84c10cca204c4f292e88cf31ea400e84c1233a2f7c22a8b608c7b418406445d18c2a18c22b0c4451c49028e2fa8634803b007456a856101464a843748c9b17f5158600e8ad517be028c95086e90ac218345f986032382326c4db8b85014e31944178b8c8147028c62485610c1a2fcc30191c1058e1ab42e88f9d22e9174600e8d9915a916fe079807e8ac3007456a85d10b7e1b9c4d5856117e6028c37492a11892195c602827d22ea3e7450d8b848ba3007456a85bf0dce26ac37492a1014631242b08bf3136e07b45fd91dd17be347c40e45bf803a2b542df8c9b17f6287400e8ad5193626dc32b8af722ea27bc1418679254116fe2f986310396007456a947322ea028c624856117e61bac95092a3054221622b0c01d15aa17cc36d862f06aa0c1e36d86570d221864210905e803b0c1c4d5801d17e6183432d92cf09731b84348888520f61b3a00ec01d2542028c62482510d064a8c25c8cbb185912e600e92a1014631240e484b8839b073418744b9803a028c95192a10d062a242fc80491a962e12183c01d2542028c62482510bf230b44058a39060e2fcc34292a31b8a1582183c01d254200048ce80a3189230b44068a6717be136434e82a30bf20c1c289851700910c1e9678001233a00749508bdf09b22e0c8ba81e701463124616880d14ce1a74151829d0d22205435e87bb0aa2154c0a685f90532012406e840d097104a69508c2d101628e440687bb14ce286c5f98001233a2f7c26c851108ae2e0c909869d096e45d434881e705d6049e14e8f64803b17444d583070c1a2fcc3428603003a015c0518c49024e19a4094800300321ea2093c1230bf22034405812714ce28e45ef86ab165e4b3c28f82c30b7e01246e6917482530c1c3068bf3003a028c674866502522e122e8c3070c1a2fcc342801d014631242f986ed02ba174431e81e10c72112c3348247049a0cdc86091748c7b0074183860d17e61a142e880030cd117460ae86ed0c06048c2fc85f3101a202c5218a6714721aac967850f097615fc31c84d303be1a7483091fd136e2f7c3e08529020e012225dc15d0dda18942258f48860f17cc18389ab0dda2d3c31743a98a7a12ea183c01d0be60c1c5f980010dc612ec5ef8fd30c5e143c26c80030866385c3344307860e2f7c352854d003a028c96782d50b7e1742183c54d003a015c0518c4909b2049c334800300321ea41838b84824f145426c8683101620545468a390d7a353c7238126803b028c2f98f3f0d6e26ac00e8bdf09b20ea45f9863d000a2e1418387a90886427c717817e8c7b3cfc2f986b713560ea45f992cf003a2f7c28a84d905fa028c62481d90c6610cc52887cd151a19a41238003049a05e48ba8713254a1ea45d389b687531b8c9a483a8803b4b3c00085f30d6e3cfc0518c490c7a0b4c002840b170a00743d484431dc24c5a31ec0010be61adc05193990ba345d45c28c49049a2fcc4d591e50e4219a4406880b102a299c3cf86bd1bf62a6a00ecbf30d0a26ac183801d09da049a2dfc69301e226d20dec4e314d603fc2f684b8824f17e46e280488197115c4d040a38be6028c1cb85bf170a032c5f98127061a000c31e8ad5037a174409186b68c7b3bdc09345d18be6028c1cb85bf024e0c340018ecb05fa2e140658bf30d0a086c2fc85e5181606f4409880b0e8228e4572863d22ea498439380490ba2143c56f86ae8e4f0dec2968a891ce20b3439487708c7b049c0f285f301460e5c2df830d01962fcc0018b85037a197c67786b68ba31bb42f282a514d229ac4db84d301910c3655881e118a6162469d4127970a032c5f9868501464a840938ecb00060c3456a872722ea06f4605880b0c7a28e46a585e50bf2174402482a314d518f6572837b144e18f22e8cc0b101628e46a5880d14ce06f41f985d117be289c0248be313a9289e97989d5a66a26da393cc0b101628e46a588130e82203453381bd0a9a17945a28e4907e6174439392f3144e27aa393cc0b101a299c5a283f316b201222e8c3f308ae138c53f80488ac332ec5448048873f10ac21284c6861b0d5418685bf0cbe028c1cb8b85073e1624547834306f237fc8ba92a101962fcc3428feb0d262f7c292901b289626aa1cfc65f071e171c283864702fa0d54002832b85ca4452186cdff22ea4a84065868517e62e142df865f0be60c342e38a8f0c8e193c1aa832b17be0e7c4d586e71f310e7e22b84d9051a301a195cdff22ea032c5f98685170a1b740798ca71cea0a6c4d584d30586301c5798aac861b37fc8ba812725422e140658bf30d0a028c1cb865f06f20e34215842500ee1b9c4d591e520360d545ef89d50d2603cc268412781962e142df80a3072e17cc5588c530c9e162469d838f0656) (ReplayFast.packedGroup 6 0x2ba41bc822917091b0e03392a1006e2fcc0008bdf233a1b0a35dc12900ce4a8401b8bf300022f7c3b989ab09b246745c19175018a1ea435d86c39892108c61646bb84f2008432e8fe503ca29ec002823f041f110c9188387078d04a603392a1006e2fcc0008bdf0ee626ac26c919d170645d413c80c50f5200842f98129093e1dfc4db8b850a8a143c843820f088618bc61692cf0d761b0c62481e7047e3d5404f87b11c851dfe03392a1006e2fcc0008bdf0ee626ac26c919d170645d406287a9004209e424f89b7170a083c6168c49259e07941738691290d04a603392a1006e2fcc0008bdf09b246745c19175170a04a4624865d0f4d1dce06287a9094a00dc5f980c50f521b842268d2d20f617cc3178613000a056c2c046cd84f248a2188cb4d0d3900de06287a914fa26ac2268773102e1bf44058a3910262794341806725421b3400e85f30efe000c8548311150e26d4164812b165e0c3c3018036862300743bf90a9000603143d48a7d135611343b988170dfa204c4f2880d14ce1a0c03392a10d9a17cc1518be30d3a26dc26984e3020a125c5ef8459259e1a4c18881cb0c66180c66b85b10a1e0de42639239077d1dfe53e89ab144e1dfa53ec6cd00ce4a843418773101628e44068a670bf2068c5329359009129961648dc28eff1b343b9880b1472204c4f285f914ca174c4538895199e1dfc77d8a928eff03143d48067254217e43668a650ba6229c3418773101628e44068a67199e4d6c4d582a317c61a744db84e3092e2f7c22c877e94cb061c36686830ee6202c51c881313ca2a1c532806725421a0c3b9880b1472205c37e85f926c632ec37880490e9204ac0e64a6594ca061c53e91750ee6202c51c80672542204c4f286830d9a2a1c06287a90bf24a8c16489d5009226ac15184ed14d529f63b9880b1472019c950881313ca1a0c3668a87102e1bf44068a67151a17e41508b4529221f14164911b009129963b9880b1472019c95086cd04da2e7c6244a5b800610c2513c0c50f52019c950824704a2095c62489d522e91dce03392a10ee626dc06287a9003a19943348c2d2152091c12b8c4922ea27544d586f717092756010844d094a17a41e4833910ab022c91880d68ee7019c95080c50f52007433290a90cd2091c12b9175093e1dca3bfc0c50f521134033802107920d7c1b48855234a2754136808d0efd27560338cad22e91dfe06287a90bd2008422686a500ce4a84366801d139a052c0b0877f007e4a8caa08fe5085a186a42ac09904f231048694773a052008404c908d1882035c7989061211e49fa260c2c929a503161cb801d018a2b5426086cd1af62e12338c2631e2903160628b848c6b1dcc34e40c5872e019c366801d06fe0314624885517be00045f992a30ce220c461790511d96487c0fd949d0c6919c603392a100022fcc00e818308b2470450d86af1356143c338943509ee126475884c70c7e19d242ac6cd06fe470422b8855159a3b2a42ac85528aa26aa4dec06725463de242ac0c518921b341bf91c100ce4a8442a822920361ed4574917513ca20c48288aef1d9641745f940c58d9a0dfc8e080c5135626f45ef845718ce08a24dec0c513562154366837f0002275242ac51b0a2234f2062c0c522ea196437389bc818b031442a89ab10cf1b9c7e848558d9a21542ea837f0a9a219c5de89d59a162fca42ac5f510a9219e1aa86cd06fe470433180672542000436d869105ce2f7c840901a90ab03147e886cd003a1b6c3738bf3282a3b1c4d546718db61b9c8f28bf2818b00741cb839300061b341bf85b50fc22a5c03386712541019e062806715a910a60628ad508521bac4d5442988522fcc28d8b848853143c0628ad50dd21954081cdc906a9031606286cd168e040c5f986850cca00045ef842390aa2e12081c1030cc906f604680d6818b03145c24103972a1b32062c8670d0a2fcc1cb81bd13561b342fc91e5018a1994409880b102a2a344f28a390d7a353c9b48dfb009204ac6288556818b06f44338bf323ca26ac1cb86cd003a17e485485d303c2229ca0a8ccf0e4220d412386bd018a108c14e8697020620fc2a986f102961e74196843908160b62211c01d037a42a436685d310ce2fcc4d594150e42479466780c5105e299c0f086850be61a748ed84d309b22f7c22c84230c663bac8438fe50c3610a426384c90d26465481944238d9a174c0de89ab10ce2fcc8f28ccf003a42a4a0a8721018a20d435e8433088611242ab814b05b2108c91640c5818a4822433c1bd13561b3400e85f300021b8c8ce8bdf09b22e1428888550cca19a48548867048e078421984430aa2156c3e58a65065d1dc637681e10ee126d62fc804890b341847bb4771889a18e2393c4e31b951b3600e8d9a8cf3134c5354423a16a4b3a0dec6ed003a05940de89b70936108c9a5863d019245543d4803d03be134c27b844509824674366872714fa4dcc16c829d2182312433c8a6a8e4f00743d484c10be6000c53586311bf20a740e383328d9b06f44db86ed0846032427b919d269600743d484c10936455422284d30c7a077c0b293fb000a0b8476f8a7d053a000c53544238dda17cc211907b03b21742211c5f3003a1bb40b284230a1e06f44db849b17e61a14366800319ae180c39385831daa4182393c49b0dda112c22684450046)) (q (ReplayFast.packedGroup 6 0xfc20384031e6739742d14f31823a091c79882110c9e282a798c02d1cba1692788c24700023c3c7e6802d218241dc8a085a49e1f091c109821903ca05b4771c90704a623523afc403048e00040f9825924da470c46a8ee312a60db4848836708f611dc27b816b03b602742ff94810ebe48c411f832122153b8e1a684d300023b8c8fe816b2956076c4b081a512861bd40bd85d913093b8e2318403000214340f0811f1dc3046487b832c9d7f32c44b04cf399e603ac87480f299e7117c000897711de262c2fc91990d2612b46e98eb909a64244201850d023e03ec5c18cf303d607bc48391c3067619a4268880b102a143c4e186bd0aa61ddc6f74eb988be1a4c75f8e39099d3a5600091990a9a33cc477898b15b212b46e98a4314ce1a6434e85f317e617e474a82a705fa1b7400086ef0d263ae42c38ecb81e60a6275ccadd1afe4e1459a915c9d2b00044a98f2512c133ce000898b0dba262456c8693170624c46798e8d101933ce0f9866919e6470a746ccdd18c921d624f88749cff3a2c2a284c69ceb262c3428f5c9cd70a845354e5d8b0e022a717c65f252e4a1c11f4b3b8d2613dc07885391675389e04684809c2f06d408d803e9c2702749064dcba0b21b748cd4d8f888e0dac1e44caf995e25126aacbf7069a154479b8e988d632fec6ef466f9316355435883970cde539a6aac8d512fe363c4778d55130a175c6e58931131625fc8e08bf31e7537f6048847e9b971ac46e5849d1b1e23bc37494bc9b9735543c488d51b1e23bc358898b12ee060c7138d47224a3e1c4984d5591aa363c47787891aaa24c412a898b0542372c97f8d4718bd372e6c788ef1aaa24c44c586b11d2a470482688230ea23a6c13889069b1f1ac49948d8e9b670794a2c90b29b1f363c0f3891c9b1f35546d989070d621e245718fc91bbe25b413e84a9126225dc4c5867b0c86363c82c83551b9631941f0c95312c21ec43e587931c862fd471e8553013e0f840a58e1301a9372e04c8f1509020da47e64ae384fa060c711809915c63c526d9cfe10d6135567c386b192861ac44838db3015e23bc4c58d550b1a22344118ded1ece24c26aac7890d62241c6d980af11de2354125891d131612844bf8ded12620a848e08dcb1bfa370c3498d5518bd37f64a1864d0b0a161c4c2808d0bba11fc8c984d31f3e1f826e5c5f3158626c40f488231f921c6a6e1c98b0b460d9c62f84d31aaa03cc8a54db39b8624c44a1878912ee364c0f6898b25fe23bc6d98d471f9d370e4a187891b3725dc374944d1b251ac677b86b09a8f366c6a346b18d8624c44a989430f1225dc4c592ff1b2637fc47782a11b66208c94787f70d6136ce4a187891a0a2b2c8b7858522f1364e4c5895312c226140c1896d161749a41ce4a75813229d23c4c4a70dce51cca5e88ee8eaf05747a4467f8a4a31520e1c293198a40e40e185c8819b0a4c17282e30009031e373844d0eae031c01e84052709031e3ab80c709461b9c33f844d0f123c3c2bc80cd02b605846ec8e8d000a0ce45858ac306ed1e2606384a30dce11347c787890306142c0b08d92985700f420393848eaf30ac373844d094619fc1e480cd0b0210ac0638f8f0f12060c2a5805529d1031e25186e70cfe113479986430eae120406383c88eaf1b9c65384a30cfe11347c787571d1a031c0668ad11b2716046c98da180b201542a54d93a1e2271c30d47579e22016421690f08cdf12a45ff87570dce2864a11866f297d1d5e7c384a917fe24c46c988ef28a619046ad875706a9364e5ff8d929b371b7482c4d93854209244bb91c11b262b6462f4d939546134c6aa84591d2535ee0bf89ff8d22016402a854513fd292674c8a490f61351624e8d4188b644ba69ec2711809347e2c28adc995b091c88f4c6786f236ea628c45717d9312649284d9125d30de34892de97fb025c2424bbd925622ac48092a7248d2ea62ed8cd890eb09d443a4ba79d6e346c7b78ee2973f0a641aa4a75968205bc53a848104260d9c8594b41842a2d0410c4b858a22146c75c4b59800224c25a7c37f123d20860f288209683193c6fe90b2962b0d9c2d44acd9eaa237a547d07b291e0012545c5a70b56191c2c38ac3055e013c14c4a7d85860a4252dc61520f520de03e8836944f071c90244bd8d9e12f483d49b782ba00124dac69106a90dd6845805900aa53d41ba83391c3d26ae6739396931f208c6d9486989b2188a3d3c979282a24ec9d9897e8eff0e7447c47738c2646c495c4763a382028c36188ff0ee642ec7c3890711e61dfc3b1824704fa2ff443447639f0e39ac48087630bae22f23bfcf8711e642ec48387a70dce23f43bf8e9711f23dec75087a9905e52223bfc27d0efd1e9e250946b0cfe326c45e827d1202175c3bfcf3b10d11dce36188ff2382028c47a877305060a1413e88f3117a21a42f18f3a8ee71b0c47a88ff1cd624042ea877f0db61b9c3b9477f8d8623fc47a8e6b120217543bf88f309424704051946b015e3cec46b477f97521bac3b9c90711fa4c2c47c46c3894219646c946bb9276247c79d88dc8147007406280a315a9108e349914a825331943e540c5803a031452d803717e600045ef919d0845031635d812900ce4a8401b8bf300022f7c3b989ab09b246745c1917504f203143d480210d863f940f282e7131e484c2218823078e) (ReplayFast.packedGroup 6 0x406a565c28501323c547ef92071547120482d8dae93bf12842548d9b154624c44ef88231316372c97f8b4493bf250c3378acb13be262a551c8ef128625dc0f68d9293bf12a46a392ff13be241c6cd8aa31261366e6cd894293bf12a41378fd10cb2250c4bb8d930b0a26744ef8aa5235a384c68ac61d067234fa679cac30bfe49c263bc34d0909306624b8ef097c3126c96643f98bba0fe25ecc45b21a5291e06880d5094a008a522c165193e26de22287e50c6e1fac0168546911b0784435c6ed10d520aea9493969033152483d47efa7f6184c4db85468f1f1114a5845b58dc2185483d85b50b491d7e36886cf05be41ea25ec65d097917be1d486b68b6b190432386d28ad709a432e82dd27f6396c36a864b0c264bba286d45d245d13966088bc68833146c44d43f986fe18143c7439590262c14772432189c629aa180c1d90dda059464f8335005a43f2059c9531eaa262a054c03d0072142a025c811000219bc0258427016602a427b80010c5a19ba102c35f01e502ce000804b12fe02a4337898b120e134c4a1920711de223497540a9800219bc02586591c9634f40c1404b809602a4000891d0cb234f436e40a9816608148fe816b0bfe16ac1a6800109ee254c4c480a909a63afa102c0b3000226244c5804b0152134c4bb839506424244102816b0b0a16ac4c2919906da250c2ec8a6b053a0c02190c0010cd2203448e8a670002262c0f583210d3a0a7474a432180021a144c540b38002262c34280010152262c4c480b312ee19a44068a670096134c34e829d064224740f58e94864300044c584d30152262446a83950cd22034533869d053a0fe4180c91d072a424427e80011316012c05484d30d2607ac18088ef08320c84882858701e50fe62ed85e5128639f44c24395800226244c580a909a62d4c1ca40b389f62b0c00088d5123a00048fe8989009602a40f583f9016626142ed84e511de05bc158841d84c608421fcc04b000213dc4a984f923fa262405484d305a20fe4477841d02de478c4c280810bb619ac4b043f9800246644c4898b0152134c1fc84190bb62612272c98b09a6466420c86ed03be0b441568eda88332624735893087f300044c4898b0096134c8cc80b305a22e0c49840b38cbe16140f5869300020a6c07880b321f23cfc67340b38cbe1614079838d17c1012e000898b01660004025864107f219bca86818287f3000405489890cd2203453384d30002012c8cc869d053a161c32786471d962472180c16f25a616aa025c0010166261448380a909a613944c483f911de35fc8fe909112ee254c334880d1026202c533874113ca270c1ca8add0b4623541a685db0316012c2d985b52142088c20c812f06010fe600080b309ca0fe44c444e5800219bc102818287f30fe400084e512a62474349832089cb0fe427280a909a6118c5ec80010cd220345338395123a07cc8cc869919e6168a272c00123fa13e437681df0bfe18c431c87e50ae2247425d938b00090fe600080a909a624c41508c768167000405484d3016624c41fc898b09ca23bc150919918bd0fe6000866f0b0a081440840b3800202cc1fc84e58002262420e85850152134c4c58d7f212219a44068a4314ce0e542d1834d22dd0e560008394883b16148fe84fb14890fe677c866e816702cc2c283f923fa13dc27d86ed02ca51940ef85ff1416504c31c86b7028611342b58023148e002406943f98002262c33789890b0a02a426984ad123a203c1908bd90cd2203453381711c760e562f991990d310c868489465055a0d9c07981ef053102ce2c280b3040b424427f84e4816747440008585131626244a980a912c2466440c89770cd22c0c40640a9800208144778f0f0152241c8e18249131224c4829846323a102a61028321023a117c00088ef1e1e091c1ca83f9083a16144ce89df085a02a493689891c26543400440a982f6267416c8d15001a039c05991bd183202a220ec39507f20814190811d08be091c00087ef030620ac3af898921f649b416c85ef1e510e56190811d000208144778f0f0c8219644c487ef24da143400485a3072a291a1fcc321023a000410288ef1e1e091c55287ef03061d7c4c4926d05b2081400088ef1e1e2a943f78183131249b41238321023a1d7c22f85ef083a0fe23f7c001040a23bc7878321023a424423d816b158616aa3afc0092462027411f45ef8c8e0c8408e8001040a23bc5618ef70fdd1076000820511de3c3c190811d08422b0c2f743f98642015c1689195000208144778f0f023a13441fc841d007e076c1a34321800208144778f0f048e0c843af898915863f742c2865713de0a0430e893115620924483475f86420004102926d238614343208587246243fa286c001040a23bc78791c324da101c01682470ebe47f4848850c8ebf000410288ef0ebe5192286c50d03c23b82190c001040a23bc78783210b4a05ac8488bfb0fdf26243af85a28643000412386410b0a0c844c4867b0942060a190c5870c9e1934323864100020814477824724da470c3f7807f047e090407483210ebe16aa190c001040a23bc787824702d606540cc803f01a20c84a204f0f8cde235412c8988840b091c0008f311e6e05b433788d51312094c7878f11120e00b410284030b461904323927c9e6f450410c802d0b493cc608e8f3102de))) (q (q (ReplayFast.packedGroup 6 0x15fc2038e248ab34a9444544298c1e01421fcc6830dda0784406880b14ce28e435686ab05864ec4197829d1b562af421443c5848e08644418257111e00bc43f8e51072b0b444454219805e21fc1fc864d08b60e5410c84a50042022c19e834307890866017887f043238cc45343f9805e21fc0f28169072a0fe410c88a71cba38ca1fcc02f13aa21fa1cac02f10fe010c0208027004a471ca5a89d504310bfe1bc8f128433225c44981918bbe19941a9839482d3026437d816921a5062628d8a6e821f176c333404984be043c2b5402f809222bc0208043004a009c0178e2d0bb634da087d07b02ca44d205bc65d03ca2dda024c049116501be150949080930124447804100860094013802f1c5a3e1c44985dd27be01040218025004e00bc7168049111e01bc4418f87112617743cb8745016e3bdc44340b780c6017c125819080df01244478f87112601040218025004e00bc716805f00ca287c32a88b707f2226a024c04100860094013802f1c5a061c17e8049110602dc123824f110e196474b8893004617744d788970306227c03787f710461e449be406f849e221c0208043004a009c0178e2d030e0a7417f888b00de0b9c45b9055113502de0248883005e061c05b949126c60a74161888b03ce01bc44382c7116e19547c786db0d221b4c3688dc7210d01be0f388211dfa29cc0c08fb700de016406682910d26043c07b40b780c6017c3be873f03110126150825529221dec533877d0ea21cfc17e804100860094013802f1c5a061c342884100922d1405b88930bba392205bc4d3018e2adc0c18a1c805f0864441802f111e02dc45982a11e725242017c2191106010c013802500825304457802f296a2aac459402f84325304457802f0c9e061c3a185e51126387c1b085588e87530445780b713bd15660f7888a843300bc0f3888a816f00bc2ac8883043222bc12380b68ab300bc10c8743115d086612c825311060794443402f805e22ca0cfc66509aa11545ab402f804e01040218025005e52d40cf88af0bc2018c02f87dd16c5067e8e080270082010c012802f296a067c10c85e31126473c45188b30092156445991c10dd2366444788411105156657c8dbd112d0866724873d152a15620cfc0270082010c012802f296a067c39e8a95043215665b188b28433091c32b85e31d2e224a0cfc247004e01040218025005e52d451680b7110500be01788af29d600bc4578a25033e08642ac4a2580b6220c3a1c24704aa27bc374888e8ab3018c02f818884331d0c35e8ac6833f22cc031805f00c201943528f8f17d2374c451824709b2310c2ac402f805e224c2f2819f0c7e277c10c8585048e0964129825b1106221c447816f19de4c4c79f8b350bfa171c19385a304260ce4045419f805e224c2f282190b0a277c12c825304b6220c443888f02de197c671931308be116c45985fd113e226c44b85a309be0d3437a402f80c6017c0cf802f115e370c32f888704a62892550caa10aad370e6a0819f030e00bc2c285cd0b8e180c308860d116e05fc344889b0c1e370c4574e13a82605c26e1c8971b86149444f845f0ca61a4c4454dc380c6017c35588310e7e2ba454681891c863884123825b013e220c9a1888e805f47048e78d451c1a228c4598897005e226a621cc43031134de33288130e8234da6c9c45b1d2534de031805f0319067e44d8389043216140c38d37115e47048e7805b114622cc6a28897005e387c2d09097033e05c2017c4e708a61614301860d005e22da6a0c49f1a812a8655086689a6f161410c8d5b0712018c02f8d37110605bc01f808f1b26289651286689b27091c12d8213056e223a69bc06300be09647108a2590261d040c442198432220c69b88af11662aac51288a6955709642f08a5515563922512cd37115e0864441825911661a142c28a0b1c762c842f98a250bca224c1b688970cd22034533888b0d361a6414e84df113e1a4c81e4a259a6e22bc10c888304b2289469b88af0432220c12c806300be43ba69bc8b30432220c6e188a32382364c420888f1b7a34dc44b4dc39b26470442086eb111d36f62738eb3270136be4458d9b8dba227a420c2a104aa2104a484d938086010401380250be638ec0244219843236644574219804e01040218025043252d42f088b31fb23db210cc2190b0a025450542198432223c12d8669102e1bf4a48829d042d086613a82190556222a6c5cdbd0cc92b1e45188b70832494a4efc9df0ccd2a4612c8ef2945b018c02f8189031a095412c85e3111e22bc7c3889293bf28b472447dd8fba1d140c649a386be12021d6c05f00ca4a241d648738d5a1aac0998873134e227c5c6889a90e714b42948954905b07947eb44118822154a408c275193d1e2624b86431521012e3c4804a8cdf168c2d2836f02d6398c01f43e19bbe3552025c04b13be19bc408882d12da4bfc1428953209e24c44c5897710e623bc56389071bbe3d541f048738096277c33792ff1b96413c498898b168a209c35e88231a0a277c337804b102225b41428953131625dc4b0916f17ea0d342198d8b12863aec6c9404b8cde277c8278931131646646468285130a258433d86410c86191431f8659120e18b44a1837f159623bc15082491b36012c23e847f069a4a4c04089a310e625fc2f98dc29b3725844bb896d1bbe) (ReplayFast.packedGroup 6 0x204446588c711a6000c64047c1a29a1f043d18a43101a19947a0865b1b0e415c5ae47c1919223143e088d2911723342e9800317ad221e2bb82750422084c0b7808b2626161c6ad4577802e15da442c16519fd220e00b92a5117d21fe71f858090c342cc97e40e18122038409048478cbe33bc79f90d8904316146d98d5b1afe4c4a3e7cb0914bd06963728048811f169c2d5864f0b0e2b0c0478216818305b413981e1035a06943cb915124d650e40608ad28f2f09cc0b682b714161df62c3808b22811de61b3809c872b02648148169004209e40ad90b303ca28f406b435d8b0e389a0c4c65b10f62cac32381bf14d904a622f80e900fd01be0f2817b21d609848738a2b26ce084a032cde911c90186a5c841f0c6d017e797895e808747ec7f340418b4e0ce4504402f89de37aa013c9cb004b017c457802f10fe0094a2a88a2804b226c02f88af00de04a40c1889f031222dc29288971166137c0208043004a009c716802f10fe01840328bf510c21f344498d0515d212a40108fa9138a3a620c4c129112e22cc02f88af00de060c44f84df005e01040218025004e38b444d80611f1e228c43086db159104a6459889b0082010c012802700de38b402f88af005e21fc0308189025222dc32a8f8f289e228c60788928253017c45784a1005e21fc142835d209e1b9c602888f0c86191432c8acb110e04a4441435d80be22bc250802f28d621fa0c4c05f115e1284017887f209e01bc02f88af005e21fc44f9065110611646e984a1111e04a47088886825322cc150868300c2092416381292a1618d2094c8b305420924a488a9d16e101be017887f00be22bc0378221110501be017887f00be22bc094888704de27bc373805f115e00bc43f8129110e226c03788b30d06228c0c482c3287e222a094c02f10fe017c4578c8d00be22bc44b8daf1136114c1ae888f116601bc341805f115e019437588a302522fd21aec06f113622cc02f88af005e21fc03082c7049244343bc8a3911163e246468d9a83130184032879718222ab2037c8b30312223c45b805f115e3e3c4518dd30d0e13645f4805f115e00bc43f824704f6220c7d0806e831322dc02f88af005e35a443f405f8f9e009c0208043004a0d74a5a88210ba622ac2ef8893031200bc43f88b300be223c0f086ed0ab21fe43b888b70c063cfc2f9815d0efa19a202fc0270082010c012835d296a20842e988ab00be22dc420888a80bf06241ca805e9083196c25c4821916606240138041008600941ae902d29691fbe04d91e28fbb116c679477d901a202c5338a391b562d9c597477b8c06151c2878a530d550d760c486690f9e00bc43f835d111e07843768abd111642d49b9435d902e1bf40c4936300be222c161835d097222da39fc4450fd615e2389c5df1fb10c3e222800480c7140476e405f80be221c0c4806300c20b1c18740078c9a001a2acc44d1a5a41ec3fc877103c2184c002815d1dbe00b42bf44b98d221b8425c88850c262a3a20cc1e104fe1c4a1e2c6c918d21fba1d7c09f27390e565a8877c86bb0d7445b8dd300020e5444d43ad89be2fda1cac45703124674851435d80be221c163888f031219a44068a971b520a7415581f911050866321849b21a6025c7bf405f8312017c4418219111e19a440b86fd00de22ca10cc89b0432228c3cb818900c20194550421991360864017887f072a224c1d688ab06ba22321d6c1890bb20dfc1d6439582ca099c2528f4500422734a5580ab1b1e00fc08d811d142e00142208dd92561086610c81eb111508661d788b70432228c1ca802f10fe099c45986ed031200bc43f868303c20cbc14e80371ac10ebe10c88a3005e21fc372865d160e41ec6e4888a843322cc0c4806100ca1cfc3348419116d017e017887f008601040138025075e223c00b8893043252d402f8559112d0866017887f04c2086445183af111e05b4596926b23e246bc14e88971166139c3bd43af805e21fc1308219114606241d781e500c2019440a88170d7a1bf42ab9491053a19c444b889b17ea0f123e7c8a3075e205435e889b1bf61e5e28883c58a36374a1d7c1890cd1017e0c4805f00ca0d4c2ef83af0ccd06461308c8282d3116c0b441898322223c12b888304a2221c017887f031222dc1e288ab0f2305ec8739067108d0f1644d81891ba6064444782571106094444383c51146091c017887f00c2019428885570f9a2a345df88a70e5b38cc72e91c68313064444782571106094444383c51146010c020802700c20094032889b0a36155c3e48a390e5a0624716472d805e21fc87582c3207d06261e288a300c201940c4889a8833205435e84190aad064645981911106093444383c511461cfc45b8419078a228c0c88883049a221c39f88b700c201942ab8683049a221c17e802f10fe010c0208027004a1f343e48ae9151a28e444586af0d5600d41668e2d11361dd439686650b5e39c23bdc06100ca3ab434e473f805e21fc0f0806100ca1a94371856b2756374c287829d09b21a1c757869c8323222c017887f002e224c0218041004e009459692a5296a064444b43c5848e00bc43f83c5110e09341288883111e05940f086ed1ca22044161829d21820aac22588b30e7e22dc3a1857f0a1e051c8af94f905f51d0e26984070f9e408a39fc44b0dda1524170907b000a)) (q (ReplayFast.packedGroup 6 0x19643228643130645cc4be91bb0d5620bc57188ed1c5218b4469427784ee3e123cac47d06be024a07ac0f50f2a17fc3f340719fe601c23f3c0f50c82168c3ca80f50c8216940da863f0c8a2e7c32b818301ea0d9c07983548f2b03d432b8183212218fc3ca914b06de0d9c074803e8f4f207c73f47958cae060c8488643178519be618949c81eb195c32a866f01ea25d44b8893912de489c2ea91f68cdf195c32a863f0c86256c4ac895f126a50742ea866f0a1e4c543f092948cdf195c4ad8959126a175432a906b009503d632a804b0cae146c07a898312fa25042ea8be481eb1954025851b0cae47040c186590c86028c337839301ea3eac418882f0fae299c25090650d3236ac2698be7234919be32a86570f4e0d5405186550096146c8e0863f0c8a19bc35782c31992208c6ca8daa8cdf028c5f741158cb224144d487630cb2045447e88f91352270447a8ea106fe195402586052912308c41841159352190c08a8cf3138904564d48641022a2afc3b141158cb21b9c4d488f91d421954025864111ea0dfc4e285a30cde0d3445e85dd0c0a2b6c3f3879506aa04543178433074d045632085a50dce126432a86570c8a190c77589cb20c23dfc23f9499022a22ca4e5c6550cb2195c31f8645036a06bc662829305a637e24e2c763135126f65618f70935f51547c380c693533a8432c86550096195c0c188fb196e1a0c47c8df10a4a333a4d1c37f15cd266e2ee8ada8df3234c48289830df2250245bc42f0a9522ce4e3854b0af922be37388af1f1e22dc4e3854b116522de3208571023230ac90b803e91671b9c32085810c3e169445980a902e122ce7c7863f0c8a41840da8cc506a91be698f86f8915f3e3c77548ab89ee060a451c02511c2231c491895f0fe623e244bc02511ba2504461891f0fe623d2443c02511ce23fc49488cd0fe625f243cc8e9119e2ef44c14875a4ea1a6240cd5311c56233200ec01d18f51e4e5b1897d12a22db42cb457786fe4af494145498282421a203d13705210ef63718548824b431401f40b38116161c0b940798aee01e40598001103219a44068a4314ce1eec18a89111226243c2888124862b0aac0f382d7190903f643c869c8167127c04c83bd110e430203cc0b300f2127c71182b5077901e6012840700f215dc17e839701fa19a4405881514721af48cc831524923534852894912a2146c39084ed09d618247b7889d26bd0c568cc8669102a1af44058a8d05fa0c5401286691016270c51c880d14ce290c7c0879312ae225c4ba4793804a19a44058a3913863e0440a86bd1c8e1c5c39490a5014a088a18aca39128a25244a8879f0a361a0c44940fd872e00944b0895312ee0bf497f898b0cd232c4342880d101620545218a6715ca1af47ae93510f260fc43788def0f3a1042059c40700f215dc43a80fd12da02cc5bf40fd85fa32dc6ef9059143a19a4406880b102a2a343dd8a390d7a1abc16588a312d6257c4a889751db229fc3fe831501fa2272451c89312923d544b148939a9e266a092c911121a049448948758aee005c24f8099254a0ef414e90c120b20da424084850c9a42dc2698d5b10ea224c4c58d8714d5224e488891b137a3582445c49f0779221e1b48de290eb20c44178a8d14ce199c9478fc0880f1bb42034447804a21d2203c2751116228c22388ab1126221c88c8407094a05948a78581064e0efc4e38f590a9603547758389011522ae13a88871146111c0b284a50b02446420382ab06620b5400288a7885e18ba451c4a521820ef4445816504ea113477888930152079c989489b996e2d72445c88b2699225e97993a326a5222e13a85350a720014443c4a502ca11341808ef090eb3c94153407990ea1294482889f113615dc03c8a6b053a0ef4333880d271a31921dec88b230501e643a84a502ca241413a84d3110e23ec26f88f70132222c03c8c57090a0ef4958488790ea241444d8001266a241c47b84f109de009444f88f91352225a43ac90511fa21d426984d9164a4e5422c88fa90eb241444f8577113629ac14e8875110d227e3418dce9137005c45e85db0bc2227a443c275120a15dc8c18b2511fa23dc334880d1eaa23ec000890700d217cc52188aa8ffb115426a87fc90eb079c478435b8d060d6a2bbc57704a621d444d8275110e460c45388fb1146203412988fd0002241c5338a4311ee24145928ba10be622ae109808108ea0d347998da2914f226c8c1857704a623dc451880d1eaa2412451c57704a6005c4514887802e221a451c6651eda176c44fc8ff1042240243ac6ed10e9225e01288f711f24e34332880b14722b949798c0d076d21d62bb8253113612944828819120e1a0c13a81652696143c03c88f7089a3bc443a83370662077c16191fd0d5e0f9c47d487589a60a740168c550c060c9a03cc1650132460c43a82b5028a28f403c90d2910f0aac999481984ea1b940b288192695081e0b290b30c96191413a88970ebe03544e38207110d226e00b81e7266515de00b857703ce22fa44bc64b0c8a337c51e4893894a05943768ef122aa0c04198907b23da223e0a3854a911742cc32880991345221e32586450dca337c19b8d090661220e85387c1818a2f5a2bbc57704ea084c0458081002e221c2bb8883118a09d41088173035e222c467858907121f0400088d50d12) (q (ReplayFast.packedGroup 6 0x1c6000804b00e246641a48faa958f12845144349884e339474342898d2603c4514800114362cec211843700ae11645ce84d1019e134c40f8349241e2a8c25080012332272c40e8a390146012c22c848101022b2c8ec88b3158e2bc414488e49597000402580711f56109c7a04aa3809645cc4768a03125e241481f8249094220c4240875113c128a6078869318da000459d8423143628a48f5919901e2048c551850f22e62e742698ac996a6272a551ca2923322adc0518aa2956f23b4501892f13161abc51d8b10954728a48f5919914a62a8c4778b2312612a8e8f591991d0e40fc98186691ac220341508a67018e249a514c9890a12261c56a92c525e2457a50dc2d5086e03c422c8693143650ec7454a1b8d260b5407884fd25cd17de2fb8768942342a473d49cb81461a620cec0d501a60674143443783de03c402b8459086e051c6b948af930e2ed44bd442381e2116434988af21224cb474581470846120c88a83d7007e046c7a848af81e2116434988af06ce07bc8f3829a915f1a4c07888af0536193ca3248af88b2051c02b94650b0e10da32bc6e305ba1b5232ac5f901e914264b9895d22da144400089688727261c6ee820111d50d166f288d1281e240a08ac2e124ba2e1a00dc01b072625d445780710caa012c32b9059022a24bc5788ab71061006e4578657072601c408a865500960d144b1892708ae006c28489a911c9006e32a80710726377c82c8657009604541a2892715de20bc3dd8a67115e258c22b863f0c8a2874489869d003612da32cc6bd1aa90d160388657068a249445783930caa41646ef81151396012a1a2c8af0caa045402582c7143620bc53383451fee1424250865500e2416408a804b0c86238c5a2950b13891426250839300e2196432286431fbe3c5c04c8acb023e120405783690a110d1608a8655009622bc50d882f14ce20c4682839300e2416450e869d168a0a741a288e3128e09f49c793a8868b0e4c32a807120b220bc5338a1d0d3a0a741aa8cb70f76377c31f8645068926f606f827b0e691e563ca847e915f257c32a807120b2195c49183931a86377c025811515de20bc5338b4511c2191432188af09423c5c04c8aa325c522be4af865500e2416432b89230726350c6ef804b022a2bbc4178a670f76255431f8645196e1a7425b835500370a7400d46578cae22bc4af807112aa37b47aa89448caf19540258071115e0e4c32b895b1bbe4e92457c393137a22bc32a80710cae28447c389409423260c22b90591bbe3fe2504cc470f611d6e714875a937b26f432a804b0726195c4b888af05fa01c482c8ddf022a272e26c89ca91271f3444949cb88ae3fdc632871b05961f2c4178892937b19540258071072622bc22b8ddf115122be32a80710726377c025865712ce37b465b88a890f3259c5b289368933238422b88e287271bac4d79455094e0e4c13e8d8288bb093c10f439380e2117465b81150caa012c32c865720b212641c988af10f226f444389cb123e26a446e49cb996e31945ae882f0fa61abc5088cae937b0b1c49188c117a2247a457c98312be280c4b5894120aa254224cc02308ba190424c8a09141616941aa8161094e117403886550cb218fc32288af01a604747e190471452223a457c6590c7e19146b88a3c893322bc8708498915f17fc0b846f9a3761be224cc6e70c6205c44e5835488bb01c432c86570c86190424c86e715921174375945519e608642d185a506ce06bc0468631115e11fa22ecac90932190c320845d13792b2637394690caa01c424c81150096196432b94550dd626bc44388a3112e21e456488e323be3fda564c37f00e2045432a804b15922304464916508ae397a564c6431c5252da563c95f138a238255bcec112d500960128dee955700947d943eb804a0faa550c02516a92a760128ba6931f00944c74a9b804a30a2547c02515bd29ce012939294df00949234a2d804a4912512c025176d1db6012876c93f300949cf49df804a39ca398c0250e611f1601287c4876f00941db49c5804a27e23f9c0250fe51da601287688a67009429949ad804a26b24e0c0251a4126a60128cd489eb009427a49a7804a4daa298c0250a6122b60128f908fcf00949ad43ab804a0eaa3d3c0251e3d1c5e0128f6e8e23009473342a7804a0a9a387c0251df513ce01284f28e1b0094456470b804a37ca383c0251c091bc601289a68d3f009438b462d804a346a2e5c0250e21011e012804684f700943864277804a1c3a015c02500550816012870a83f7009437840f5804a1c1a063c025153501c632b81830c7e03d4a1a88ab229647041a6849915a2195402586590c861bac038921f018e3ac41c984c70a1e3eac8c4918e81eb195c0c180f5093a081413b80f50c8a195c102818313821f9c051849d0c7e172c8e081150caa012c32c862d09a61e9c13d94fd247a0a7434f881d14723eac5a181fb22e11e9e0518af51f5645c48b488b318e6286c94e462d8cae060c24e863f0c8647ba102c657030603d44e087e70146127431f91c10caa012c32c86430c5a3e1c79182051352134c3d3847c9353028c34c88a3103a28e47d591710a3631ca102c6570306127432a86590c7e19142218a29053626a410283be93530e1c07948b3924e2e1449147e781ea470432b8183093a270408a86550096) (ReplayFast.packedGroup 6 0x86c05f85ad0df107a600d906e817f006c25180bf00da3e1c3da8975120a372c4a8898b12be3c9c49740bf9a8a01b43da898b003624142548c3f1d2e24bc12389af12ea48dc4b580bf03d22b0c62144a3894628625a8d1c70ed51ed6a0187b4936b3e3c3488c2916a11ed64da87b499cb0e3403b47b58db6006c81b8cbd1f1e257c000822108ae4c144fb898324561ed44f2894111a617749e749f79f1e1834a8b8bf513ed33561a689d68fe71a44175829a8dbf161c19d85a28d6317f49f2410399aa1ac43f9801b0a1e1b7c0814cd59bda1fca662c01b0b0a34ba3f9cc8b0fe61b6c6ef4c838222499a3f9c35500361b7469e800100961b748ec8cc522e236646088065009622cc3f98c82998b000402588b323b20b1c36e84590d26143c3028895105e4c548b48ba723b222cc7ce80649917143c6458ddf06aa2d4600d8b50991733148ec8c8b190622cc00d800100960b1c66a80650cea36648b88895106230bc0c18b93093a17749c14cd5998a4764459800100960b1c7ce8bfb112a326c8b84cc59c02143c5fd8ddf06aa264e348899299170d54645801b1e7a1b72645c01b0a1e377c5a88354990b25c463c895a9907232c4638c798a361444025800104412d4634886d30d9e0bac3098b508c331a4430c4c778da61b3c309855a80c3078403085c68e9f0b843a749d9927227644b84c6d84ce039c0bd910098d3134c0408c7698870db455f835d8c9a0d725cec28d13612e3e326847e8d9b008413c8e790d992c0e54a8a5495ef09dc3a5499f8e521a7a17bc38b05ed1d567ec8ef2837b02ac4cf41ab804209b43aa835f246206f20d4c1a9035e06aa531c26d1399284e306818921e1226e1108969119217843b9c7571136202a3abc2210cca25a22dbca7b11f5152636f8f8f0036298c6e485491915088611085b712ca25ac3ab88e30ee624948e08bdf1e751dce2db896512d6104c1108b630fa6284c1aa8dd719162e3c4b34757a8be104a388c01b15ed08862db8221082623244b285e3280624da375d197088a112c3ab800488271bac20988e28dd716dc5ef896b0e22258c02589650ee62d8c4ed88250dd630d449246eb8e221bac4b14a419726259a3b9c221119216dc4b285e30bae24dc8e789668e230df44a3801b19f6012c4b5837d128e104c47186c3124a088446488fb01de29ba209c04b12d636643b9437d92aa15342318cb712d6351c50e804b06fa23ec2db89650442232420988e30fe6249442f8f871a663ea2209c9550a9a377c231804b12d6351c1be88fb0b6e259400d841312ce1c445778a1f12491dce11088c90b6e25949a7896686fb086c2a689551bbe0df449b85b712ca0d4c231854d009625ac50e8d47184a1db44b381ed11c519666828ae90cb10df64aa804b0b6e25941be896712d61c44a44422198220884a2a8a1c84430884608894687c30a8c0fd42218b6e2594110940b126e0d4c4b591471a0a4baa110c96b28aa258c37486db124a012c3b989670442238c6038823104e341457486bd148224dc25483e0948325ac37489250db6012c3b989670442238c60388231a0a16dc4b28353228d1dce36d94550b6e2594607893712aa377c61243e187c225522dbc7730b6e1ba449245b78ee616dc36d804a8b6f0bf43b986a520b225ac2db86e712c62c0c520805b11c62c1c1a68a2d11f601b43618937128e1db44aa4a41973a25ac00d8ba71a7a29044714b9d8ee60bf4352905912d616dc373896316062554556882f14ce20c45748ddf0036287465b8b4510f2514c4714b0380360b0c077891104e21b0c0f58947047e255404f8e590f622c0c2c28b9c95373e5c3164a4185fa23ec0778a2c8b6f006c2db88e314823044607893712d61a9482c805b094e255465b896712c6377c5b28aeb15d22a6a2dbcc11128e25ac3529059003651242538955196e258c50e85b69823006ca864c0f8036513a3b9c01b182224943b9804b181e0b1c4b58a2d15ee238a607cdf511f51dce60786a500360d5440792b70ee61b3a607c01b181e16142868a6d0d4a203a607c9670a1e2ffc00d8c0f126e310c81b88c8988725542ee8871094232da614c2e71baa10bc896907e9823006c810487383f621ca607c01b1ca52fd602c80550a892f9e0ad8d4901a52f4670490f09787143c2648dde8f0718b43c14bbd8f1a1a7a5dbc14718f127de36d89f71af210848784ba7894209f453a4b9fa4be255a5cec58724624a325c3c0590c2643725c2c03d19d52dde0f2867096cf09e489e4a7588b629d25abc45b18392d5602c805529e926e602c89b896a3006c2a2800523ea4ae259dc09904f2127c0109395211e035a595c09904f205b45a04b25a70a5204680844e844f027c1134a1b86de286a403c01b100d08be04e822f00fd2c2601c8347035e282a583c5851c3d2be6391820495eb25d4256895f260a48ac114860d15cf0de489f4ae3958a463256fc12f151d2b4e016848295a3025c0904acb88b6120a563c49f09092a960798eb89453197c552484582da09844224a1b8bfa16aa21bc10b09e5108e08582a68513458c4bc40718d2603c403881e70536051c92b932c80e3286c21b8423167603c402a84590d26000451482890a1e051c09d814526420a6c3278ac700e220bc53383491d7211f21a4d19909a6272c551835f08f6034c06a82850045))))) (q (q (q (ReplayFast.packedGroup 6 0x333c00889212176012c341849d125620c4417875d185e299c43689291b26310c2698d108d471a8c32c804b123e24ac491837f0206342a351c9230cb2247c49589270002088422b8a0907391a3e5108dba8cb3201c32c4677971a231a32ccf8f00960044490944b0c33109c47b453f9d6e222431644a392663b0c4a24415a67e14fa209c5890116218a1f3c15b015603621bec455026b137c09a401180220dd600d9462851b177443841838b0a006c1ba405b805e009a008c0110db61c440c1801100020884343805b09ce006c14688f911c21b6c81b8cbd118e4934491428d86fa0f9c146805b00220004110868709ce006c36d8cbd0cee32b449543e786fa016c008800104422c2c02d801100020884343845509ce500c65e9457123d0df614680110002088402d88e91616500c46e428d8022500c146801100361b6c306837d1d8a32f436a864728ba2fd46bc437d8db629b2146c0110db60a321acc7b11d310a36008828d0c320d52146cec51c8a004436389ef050627da0f4c78306b1060ea30801080db1b6c4da401183d23bdc2318dcb0096016c1468183044201b40f9851509ce0f9c3578eb700221f2c2a98e4706061a7c3fb872308aa208c4138d050d7a11bc71e808480db016c273804b051a060c110851508aa118c6e5806d06fa301c150881d18aa28e43dc8eb7096a12dc20a85cb0e6a328465a437d8a2a0f9c8e286aa80db016c2738183044211542318dcb026a07a402d84e70096060c110851506aa07ac22a84631b961614a78806d0c063304355406d8b0a07a4231801b227e387c19c806d29e50a3602d8463051a016c025851508aa07a410d84631b96139c1aa837d03d61e8c40e869d053a104c46d826513c5104e02d84e7009620742318dcb0f921e8c28a845503d2006c6e682711d2e247c80e8f550aa620bc095802486fb28e43dc86af0d5612d425b812d082a2a3a0f4c46300b60a340f4883108c6372c42641e980b6012c28a84631b960df40f48faa86fb016c1be841308aa139c25185f313e6382a251c4631b96363442688228827012c28a845508c6372c27387a31a0a1ee441184b5096e343c34e80dd053a17b43598a7d06a90df602d8183044211542318dcb09ce04d2146cbfb06f904d614689ca80b704d44bb940300b504d6352813512e2486402d810300363e1c0368e97124e23f4743827d1f3a239209ac05b026a25dc36d8e44826b104c493818308c6348c08189570d4a07b409a88e488273e1c02d418388c62fea02dc1e900b501ee00d8a1e80b724e400d818300021b6c110845512ae016c03d903712e231ac465405b88c6016c472818300021f8c36d8927054224e44b7841312e237d47628c1b119501ee03d81838306012a213c2c71459060e02d88e5124e118c4ab81031a462fec09ac2a108c608843f18e771eaa315416482c70f62106c213407b8db6386202dc13500b6118c0c1822124d201ea09ac93908c625bc09a818312e21f8c209c9570206309209ad45f08c607b203dc10300f5017e02f84a3239e1a3c09a87b522e504d602f84a90d461ed44c58975125e04d46e5895112be246c36e8413143a1cc432c8b8d181a2bbc1dbc41b076d1a8e7c3805e8947017c00d84a3026a060c3da89750d46254420984550fb1213622a871a8e631ec45748a4310621cc423746599062196441a44a79d6e1bc2213c9c11095017e4af8941026a2544213827100be25f442688d30bc6008c3da89a3082611545b6898b1a4e1e4c50e87d30fb6129c5728a4b10964c04238484d884e246c0f5805f04de213445591c9218602f459b484d80be04d44a887b516da25044be898b1546260c8dd85d5109a3c2a551cdff084d2a664a88a1d1a51109e3da813523f6017c4be8941084e234c2f18dcb1531109e5518941026a254402f897d0f6a129c4af9173084e260c0c193ba884f2a8c253813500be25445b6813523f61ed409a8dcb12a2017c2138a1d13ad2a8e3da898b120a017c09a895116da22ac55188d328d6109c209904f0dce24bc5c0897495471ed402f81351282372c4be85e30d1e2a664be8beb0f251a3e09a868f12a1268e09a8bfa915704d44a887b50306104c22a805f1282372c5ae87d326c11d6e8dd85b28df31c5c07a45bf953218b49ae413598221b0c4af89050036301413e88ed00be128412387b519f6280c469897d13163fdc4b58459026a260c3ad821e826b006c602827d09421ed44c589050cea33ec373891b125e280c4768ff712d611648b991c115462e8c5be809f03de02342df40bf826a387c1b38b5502fd017e02f94eb0df1017e48d87b50df222ac4c5805f017d22ae0c1943511560d9c55240bf93061ed44c590030df2257c05f894115d2201c9d746f992be02fc3da898b00361be44828df51a7a25444d1858503da2864583834d12361b74a798413143a0ce45fb8e0d0f46180c51c8b8c93471ed46e591fb12a2257c05f894112ea07a48b9892f1316260c0c193af15da2bac2098a1d0f622ba416489a30f761f3437884b7150a3a9c06f4a198b0a53c4558899d1a2a027237cc7b503d245cc497898b058e286437c88d3182247ec6e58fae94331ed44ba895f017e25044c58ba723f6372c02d8aed13051be60c3821b017e006c37c89830b0a0dd24d7cb5521151be60f4892f049e061c3da898b058e) (ReplayFast.packedGroup 6 0x42bc92c4b818c5e05fc2fe913b0c8a4c4a39cc1e1169a008c0ec81df0dda11142258005007e057439c4b758bf607ea5a6c22112d2086c03c4b3b843608844b48b2103c22cde46485e500f224da590c6ed08024304408475f8cb61b9478c8cdf0ebe185c0024ad78182232252cc22112d20aa43348a8d12c628744f940fd844225a415488210cd220345338cb714b22b5c14e82ab01f92b5e1108969055220844a38669101a290c52c846f010220b252cc821143a268c488482184be079417e82a9044225a46da8b21254a460c4108ae3235e0a7422d836f14b229aa379d13312c90ad604c81690ca2434c15a8b668553223437982a9128e2c2c49282471117059424d806318ae430456b888b00452c2e110896904b6094446488fb13ef07940b443f98c060fe2154c9110de62234123822112d227dc154896502da2cb44928251161623ea154c88d0de627dc1108969055223ec128892502ca0aac56b42a9911a1bcc4fb818708c61534123822112d2255465b89d5126e0d4c2ef86650dea492c40984ef160a07ec15449f7844225a4464825b04a624944d188fa8de727dc4b286f3044225a446485e10f812c864928aff813246fa4fbc22112d21bcc464825b124a258c446824715fe0a7486082ab10422c844a389f701320dbc4068a6708b62eec07e4b2189ce2cda410c8c9044220844b44aff911a08844b486f31192094c47d81e512c6091c10986710102251c0588aff14591bce110888d048e25a4379896502da2c8447d8251124a1df40b693a6966f2d3407e4b21911a1bcc4b2816d048e2c2e0f28aed8efa28ba379c88d048e08844b4858d0de6177c2e9893712ce2bb447d81e5077243ac873865f02f63c340a18237213e4d9c0288005042641cc5cd82bc95db08844b48251002e2492379c22112d2258c57689470cca1bcc4064b078f421042576c221111a25a457688fb04a2249457dd2a512212bb6446822112d22bb449b819112ca1c4e3898ce895db2234551c0170d9b127c3668b3a911b091c110896911c6095c12c824d11922a8c446868511f6249457681bd893e06f43c1c49f0f0506f60ac81bc95db23ec4928aed12c608844b4893711f624942ec8665101628e4488895515f625b46ef8aad03462b7c6a84afb83d60b4432e86e3156633bc8634aa3844225a412688fb04b2232412b8925111a2a8c576c967006a2442446c22112d2093447d82591192095c492888d05a22442569c1e1193d2a8e65b8955044225a412688fb04b2232412b892512c628748ce871b104620c434e9489053a25b40f086e32755292e0b6877d1c663a02516c22112d223242db825b04b224944718665104317942ed89371042259a4fbc22112d229d424f86650bca24da364c22112d21b24464825b0cd11b2611089690cd208844b4825704a2238c47d816d0ece471a2dbc2210cd225a20e0c22112d218e431781c1085e00140a389f70d9218344b386650bb623240f08925162230b42db88e293ef18e431781c1085e001409d81470a1e180c4b6861b18aa161414e89f7124a0a844718add141335fc9c249f7844225a45ba83308e574d5c21b4107820e0a9a2e5c6912642421a20bc4171525029631685cb01ea1cac9d180a48f37204c4f28b288767174c4b24393930a00044b3434792ca00044bf42eb8cd2202c3418a7f2746009a039c60d00e504564a8894f17062482039c5850cb644ec2e3952922620e240a1813905c2045403982eb289e00844fb42eb8b0a3a0208ac65b0b0a171c1c48d41022a26640b690b30f36425c7d386b92395045632d952922620b8409c81430b0a171c1c4913b1a82513c010811506d6425c1d9819d27fe02240cd8347007d045632d913b0b0a171ca949131028604e41708d4105d646bca2791eb00420de450480811642065c06c84a5022a23ac47088df00ca274208ac2eb000204545e983929413325c06849f781a206740cb83b31641227e79f913090a73cfc89d477595a6214a11bc23714551d8e0468be68e77205435e87311c8e2a3a166c2cd151e1dd43e3873b26e91b9e5468731112519ee2f98ac31a1e3634478809702be134c7e388fa8ceb42e483d42858cb618342c280608507196c89d427d8506128400d827d0cf50a0e47b8011120909f600d84a10cea241450486e70ec6134c13e89f711fd09f614188f304fa235c150889f0d3a207451c8001120e116414283550d2633140818faa8ec7128422c847f120a4cec3b14a1f8d16447a504c905002223dc25088fb113e006c5ed8c050cea23cc123827d0dce235c91f88fc93ef241400888f70b1a1d8a4f9c6830f9a208c6a785510d321a741f682a693df127c62147ff8ffe253a4f1c60d0cb633da4dac80d14ce354a3f5c7eb0009268e0b2826305560b44376833091573a44102486d814626c242ec011129a006c8908f3d0ec609f4467924d11d1188637081d90c424e5a3ecc2d7122d0c4e16f82e1000a0c4c0168e248f6b077c7a4478383563f940024767812a397450544dd879a137425a473584fe2bea398c8150d7a202c51c936e8e23097c225844505b24ec2363c1e126e518a6196862906611a8e37681e10ece3f4a32ccff1180d09c61388922887713ac21d427180222484351801b10ba09c432c801112421a8c85d892b0096249c63c801b10ba091c4798c0f1182)) (q (ReplayFast.packedGroup 6 0x202c5338a3915de352c48888fb03d6197c3ca8947092e3e4c0f8842b1eb20014122823f0282023422d822e83e3197c4b2822112d207c42e380371e0d1e56154822112d225540538be305d51dee154822112d225543648d411016251c51c89d115de0de465c88fa876725ac00e8925040625b4287938707651d5e22d879487670aa411089690cce1b241d9472992d60aa4110896912aa24dc334881313ca1d5c101896d0a1e0074492822112d225ac34282a912aa19a44058a3915de23ec32f877b11c620345338c350d56352c57280150c121a7c3948e7106f244fc01b477b840625b4287801d124a08844b4896b0d0a0aa44aa89370cd2202c51c8aef11f624440f5881313ca203454a81c1002a1d64875865f119217941318e2f085644fc5904759926e08844b48757a22e259a101c01d124a08844b4875711f60944334820311c60074492875711f6203454b8e9b12d5080e4b5877b128e08844b4907b0d4a2554488880f1082259c3ac8203126d1d660f384b90f123f343ac477b844200743428969124a1d5c178c8fb05e225523abc6e10a7a14ec83f89108c3f2c2c47145678c62159c319456983d60334174cc83053507060e0856905d224422b4c1c100b2223a1eac80b14720be63448aee8383051c16180150a1e0074492822112d241ec450896d05f210ac0e0896503e20f54464825b22ee3bca1eac96d002a143c3ab8c53101640544b341f1844225a42f085d31192314c4b341c1803a249482b8a810d91005621781c1038e051c00a90fa83831dec0e088c9003a2494110896904b6180c28790570d56335c41885e1151a1b244b241c19222070447d850f0c060074492822112d203bc0e486b283831a940f581c11dd622da0e0c17b0cbe07c479f404984d207ac717401d809208844b486ed003a17cc30f896b07aa134c2b4857f1f4a07045618bd712c915a6024850f0ad21dee52d896c8ad3012400e896b07aa134c34282a90c0608844b4877b0382335a1eac685055200742f9822118f625a20e0c01d009208844b4816302ba2b0c79f8b3a803b1bb41ea8937269608844b4896b00920f5449b8771119200742ed89670c1a25b42f089650ad2134c342844d0dda180c28786ab14760702315ce6f20c115a61ea8885126d0fe641d880c87ab1bb4024822112d200742f285d91192259c0f08f3f0c7212ec488401d803a25aa054c1e11579007637680490c0608844b4801d11c60aa434280a912ce183435b896d02ba335c333850f101a202c5338a39122212ec2bf84d31cf631c42fc82a510e502a6154822112d2199c1ea8049809202a41fc86a3119225ac11089690c5622344b385db0ad2118244dc44d0c5d15a6315888d12ce012405483f90d462324376822112d2204c4f28911165225b436a9397243615a4987488d809202a437686b70c5e18c422581df007e2444071c0e3052118ae02480a907f21a8c464896b0d0a0aa4376822112d22b0c07d8163066618844b6862b166e251c0538955145a21e69d1880b0e7328e457292f303f63034378462b844225a44b580490dda02a41fc8ac302c60ccc310896d0c5607642f986a30d0a0aa400e86671cf6202c48884d3147215fc2878ccf12ce44642ff8d910e720a4c31f85c728ba05c48de8a8a8e7319140f5908a87f325ac4b283f9044225a42ef85e1126e1fe446440a98152112c85a891088c30aa4110866712d102a614e80a90be611844b28ac3055e2442230c6ed08c223240f0863688c325ac342822112d2178466540a98dda18ba052c2a90b6d012600e8049111a25aa024c4610dda012482c896d0b6e25ac161801d11c6202c51c89110d5e2a24168850f11f605942bf80a50b02126c0544461888a244418ec2d308c103f64188a8d0b6d029611089690d5e143c2bf90610cd2251c406880b14ce270c506939d1f02029200ec6ed12d61a14154822112d203f44b68739119200744b385db0cce20344098a6713ca01249f1907b0c2a076443c404985ae244200ec7390dda03f44b6804912d61a14154822112d2183432d83a90f1e226c0ec907b272e0c742bf817f09a644ec00e489b81fa25b41d4878f0c1a226a3c7c6ed088a112c00290c127f60b7c0ec92728e7303f44b686ed03c21ce44b3860d0cb60ea43af84010c8e18dc3c7937a8e731bb407e896d0ab224dc4b5822112d216b42ec80c107f308844b482a90cce203454a8b2081fb1bb44b582a9044225a439c88fb0e22227c33380fd03c20fe431b40fd92d61ce407e88fa96432d8c4b2489f8e22097c376822112d22c8446485e50bb6178449b896712ca161432f8d5b10f6227c16d93b0964308844b481e1164210a44b380c107651ce64b582a9044225a45298738967725942e98966966f08844b485e50bb6178449b89671a82259239cc21b0dda25ac34287390c061ab4161891105562e0459b8b3a97030784139832e966f088459b8968969b013c1484b3b8e72180c48882ab044225a44b586850d5a0b0c37682a90cce204c4f28b3b02ba09d419843f984e60fe259dcf3f14811ce64b58685055208844b48b3b0cce2034533873910f321e4408489b8dda18da43cc29d21821a6c22585f3232d1ce6110896912d60aa459d866710162b9410d86ed0d0a077c0f081d911922d3449b873912aa09d4445889b196e25945c0896710f2) (ReplayFast.packedGroup 6 0x238c00a845b12d60aa41d588c91de617844068a9514ce02641f6829d1222079c062821712ce05cc67c8b8517610fb6110896912d60aa41d588c91de62034533858d17be1a6a1d5c96b044225a41d589670ba611844068a6707da344a21cc09923710fb607c88e308b625ac1d5896709a60fb41a6930c87db08844b485d3167e11821d5c22112d203e41d58ce90bbe203454a8a67122203164b6845b12d603e4471858d03ce158c4e580c5156a2eca1d5c8e3002a2a8c49b43579ed60d5a07cc0f912d504262c38b1481f301144928221021225a2037c22112d200540228925143a2e0a022c06f12ce0fb4022896d101e03e2022c01512c608844b58969055201bc4b38669101a299c1d588e30d0a373421d802b0f4209dc3a581fb1222205435e880b15ca28e4409874105fa073c2ca80450a42371409586af11f6155c0978035087223242f281930742124c4aa45958916147c378448b901a202c5338a39018e1aaa1f6c01500de259c2a18dd712210ece012855684474bec334406f92d6244400a896300de25b41118521014a202c51c905903460eac471880d14ce3734378843b03f5088e03780a5101628e4667896c80df088400a82a912d20eac47182fd12c62554334880d1016205453389c30d7a122c1d9863b1b9a088c03784d30d32154c2a8877707da0092111c487044501be1d98451044225a4154866912aa01bc4a385950bb229e22cac22112d20aa4334880d152a24dc24f8e6512ca174c5b1448b8d221b8c00a88fb0f56172c4c943b3844225a4154901080df46741108969055201bc33443ab89160eac1108969002a25540f982fd12c625ac8ce82a90cd2202c51c83b3014e25b46ef8aad14b20b0c875882087670ecc245453396c625aa245c96b08c220343428c6515f632da1f5c4eb0bf239ea1d9c22112d201e449b85e50bbe23244b2879722a205b43b343ab844225a44b385d30bb62b5c4b243958e2e1aaa18cc1410fe50316110896912ca03142c840a79222375c1108969124a029c471896b02130a8415489c8814f244417381eb044225a432d80a712d60aa4334880b15ca25542878109128e390c04f83188213244417390eb119208844b4896b05521bcc32d858508b630da053c911006f1834867401d826214ca00ac96b0d0a0aa400e822112d200544928669101a202c5338a3912aa00dc4b68d4b0f2900de01b88fb0cba12e4488406f901a029c632403792d61a144aa822112d200744928251214a005600a801d124a08844b4894700de24dc084803712da0e54471896b0542244437088411326259c47d85d910910e9e395869a872b0074492839512ca1b244a38109006e25b41ca896500de24dc48888410972259c320895506fe4964464816d14361fbc50543959222251c084822112d201bc49b803712da21044b38d2b12a907067e6836f0b5208345654109803a2494110896904ae187a01bc689006d03f62c2845b1fd500de07e8947006e259400e8925044225a40e088fb021223240c888e3122225ac03789370a9a09b44aa86c91a96204c5468b050f4e0b0c38a89670bb2003c117c37f044b18b438083aa821300dc4b281c111f6251c08488e30407126c1318a74821308844b4806f126e179400e89250a9a199c4068a6712d6301c61a83f309e608844b485e5021227aa01bc22112d201bc49b858d0bbe25ac3418036838325ac00e8925058e08844b4825100de24dc4a38685040624442db880d1026202c5468cbb14ce2c1451c89c30f8a2bbc47181e70382089468785f3072a177c2ec822f12ca38ec4b34395803a24941108969128e094410186850b6e0b1c4098a8d0f8a238c4f2803717b2026c01f88991481089600e8925053a251c03789370a9a08844b4843707d60f7c1f7803f0136085c4aa822f074e122c112422f844225a42ef8b3712ca05b446441c1844225a400e8925058e09442a683b30381080e1178203122108be1178685044225a400e8925058e094403789370a9a0e544b286c90767203465d8a67259213ca1cac5df0cce203465d8a6709e617ec34d42038d0a08844b4801d124a086c03789370406251a117c685044225a400e8925043601bc49b894712220704101c29d0542238c10189650bbe00da101c1e7007200f4561816f1872478c62d8adc838308844b482510fbd01be0378967128e125c22681c112ca0db41e48203166e0084464420386da113424b83bf06f200544b582a9044225a4333881313ca16c45e4860312da1b846b5889b036621620e0c96b044225a403789670ba608844b482a9205901be4a3801d124a08844b48d4112ca07044b582a90d0a080c5ef8b53176a26c414e806f11c500de154822112d2153401b86668407251c4b58685055200741108d4112ca15344b488c903e22cdc779896d006f203454a8a67044225a44b280371396080c5da41c1928e0054226896b045e07044b686e10c1a18bc42c81b30c6d08be00e894712d635044b281f1014608844b488c9003a249447d825112d63bcc4b6880d14ce03bc54a8947166e15347a78dab040710dc1f7859483e311343708a128383007449288fb0442125c4b481c1151a2aac1ca88e28383088400e8969185a249200ac22112d225ac1548669003a24942878015040625b44b586850e520ecc4b3877b089a36844aa81c1101a))) (q (q (ReplayFast.packedGroup 6 0x1b7403788651f0e24ca03dcded009701b4025806704e2017a038c05f00da012c033801b050209c2036c05f0022006c03686e900f637dc46f406d80be0044025801b11b65404490404b842e01c42c6805f014601b403386dd017e012c6cf8caf189a0dd450e40bf80be1b7465b91c11f1e287460440afa1b61ec2036c0710b1a0bf403391c100da198c05f805f0146040c608929d118e03bc2eb8f3b217602bc47041039822017c403810300e2163405180bf00ce0bf4036827d030607b40258c731ebe3464648849d09a6005422c847d06be2a920f6c05f0b1a028c8e0806d21762c7405786ba8307017c03880bf0baa0dfc0c18001002a115c7f44183817e0dfc03885d500da09f4727804a817f201c033807100be17d4036827d003632144b880bf00960b1c8af82a12a0223a205fc05f00ce01c42c691c10002005436d84d910b901c6331807101de53ec03382fd0cc601c407780bf000232dc7c7801b0db6017c6458011128a2ffc81b84a9118a0a3449940bf842e2532038c05f00da09f416382fd017e20c43ae8ae903da01c4730806d04fa0b1c00d818280e30bf4036827d058e02fc4188ae900e207b45d380a283db0044036827d00ce1b7465b8caf1352237c92a801b28a501c617e806d04fa0b1c03880be83071174a8688ba817f0044352806700da47048fc8fab100e040a038c01100da09f416380710dba251c7fb894480e320bc5338dab1a1e0a748e089b1106230bc03881e71e2d01c6269806711d2239c4708d9325ae2372033c3071b3201c42f980bf00ce006c0368d411c160d9c2c289ae817f01c4051805e80e301c40338d410b0a3664183806d003602fa038c0670496005400d8c0500da019c1838d99030609ac64d807108b209f40f6804b00be006c3399507061216245be8a3d179a040c766847d09a60d244438d19112e208c46085e319290c26036830704d6019c038801b03da0c2400280f323562e92184c69300b226e4327858901e6531a135c06700e23cfc183806d003628d4374826b0c6e2a7ca5c426b80ce01c422c8693060e01b40ec81df02fe09ac848839f23d107b66eb81ec849747046cc805f04961a6440e8a3903060c1c033806d04fa006c2508cfb17fe012c184892710d2228a184c2c7161a239453788ca8497017c0c18d99060e019c036827d0036136447288cb0496128467d8bff124e012c1638a24860f32340334183994e019e10b805f00ce060c0f6c69100361834a8b86db256e417c18390f117d218dc215819b0a0d060e03389210dba00548e0806d04fa012c1ba8949143a2c344178a6703da2d1446f40679f0e019c2a481ec80cf24cc03686dd196e055446291c10306252c2f18bed00ce017a154c92109aa249a132d2670222321a036c6c300d908866c6869b11ca0a84493406d80da1b74110944b00be00440258caf196e231400a801b143a252418482a911be09946cc894d22f620c45748e9724a90c260088ef712410aa612a865884df1a3c7c4422184de07ac836805f0022055443389490dba2874110894b12420054343826f03d6006c036894d00963d2c15493790d3a0a8c0fd830910622ba474b8cb724a90c2644484a68553208c40e8ae914721abc161823f013e212c4a242218cc63f4411086db01dd088602f801110ce1b747a586a51fa207ac02f801102aa248411086dd143a315450c8d9e8443004414e82a11842237a10bc01100bd064e2c9918481f30d5448c40ef80962622053c1dd0375005600a896a814b07ec5fc40158d0a0052022c551091a103c5504015814a238c4b58045124a08844b480a7002a258c058c257170619a427684eb101628e40fd8a650b2902960538045014a23ec077822112d201144928251014e00544b18c2d101628e44e18a6515e22a2438540a59222079c1108969008a249413180a51192096c05882f312d603e422d867101322cdc1b7829d0cf2120a07cc22112d225ac0228925014a232412d80a7002a258c4a38a1d0cd21cc4406880b102a299c51c86bd1c8e27e2058c0a511920114492822112d225947fa880d152a178429940a584c624440f381f3014e08844b4801512c602940b6896512d60aa4334880d1026202c53389e5147202c45518de10d5e0b0c17a875912a902c64b580150161029613180f910462a34052896a81f324440f386fb01f20842058ca1d01621a7207cc015053a25ac50e869c814f25ac4b68193014a203453380151222029c50e89bf0d39029e488819312da0b9c40780f911c6029c4b2896b014a2034533845b23fe0eac62d848309a6318434e419381f2238c48881e7032603e4471809901f2238c053896512d6064c22d896d1222424c4b380a5101a299c4aa8217053a3f3434e836f1775085e22d88fb008a08844b4821702da232459b8308832725ac154822112d203e400a8045124a251c50e8669101a290c5338be30d320fb465b846d07e2064a1f6c96b044225a4154801512c619a49e3880c8757316c2cf929e861315dc49b82f1893e3a8a062c5850c823974918826316a1029e062894712da08844b48045124a0c242e98967014e0bc2184c0c50ee5064e57c8084816300544a387e3055208844b4801512c601144928669101a299c34c82a30bf608143918a43010a02c20b9ce310822007c1848192818b08844b4858d01f2) (ReplayFast.packedGroup 6 0x126412b8001125605ec123861f1e7e036483440018932095c491849904ae249c038891f0bb219944058ae5102627941ce8adb000200543058b58800302fc24c8257124e01c448f85d90cca202c5728a390ad2086c6a8839d16ca005431d800124da12544e040bf8932095c45940b589920052038cde70ad2126412b8247025205dc05a807080f71edc41c892880e301c424c8de70ad2110c12b89230042091c02b8e9f093e248422988b300f6203440580bf14862b943408e9912120de40f583c3069a11c404080d102ce043408b829880f7008474f849f124222cc4918bbf0cca24a4081807a817f091c02b8e9f093e1ebc49040718252379c2b481771162379c2b4849904ae22cc4918927048e01c440680d9024d01c65df8929017e01c2093c5bd238215a41238a670f7624240f58877047e0054624863f08ae1a7409384b68253126412b8de70ad2091c7f282ff047604a406c80048253091c2b48de70932095c17f823b004206a4459892300ae110c74f849f02ea040c332892108a620344058a4315ca12341bc83c3069a0d841b58bf708e2027401f82a9010204a400a4175848e379c010817485ff3f9405ac5ad013e02ac5d6844305fe1edc40a80b5177e24a205ac02124620e1c05a42ff9166248c72182ff093e248224ccde70ad2091c46d86630cc2126446e802104d6039e07390c328fe359224cc8e10cc6239446d8de70ad2091c03286610ce223a424c880b19d2239c79f8a288933379c2b4824714722b9424c848f013e196224ccde70ad2091c31d8499000249b446c90490d5d19c663e8d511016027c51c8ae504762d94161863b09322ab488746638ad2379c0bd826a8cc315a405582470476095c2b482e511b1196687990c289a3134400a40cf84de033c00a44258bb231f41bf880b15ca26ec738860b133d0bfe0109221078e015c1bc8c631d3d0b9e598857884d70bfc21280150b7a1f0c2b482e704d62382173c8db0b7a1f0c2b4865905ce49b2135c2e911ca4704a0c803704d649743d883110b5e08a217fc4250ad20bfc32c941885ff23843e18de70ad2005424c82ff11de196601b88d882333f94370811885ff2e342928831114a2ba446e8021094a0bfc6dd442591b616f43e18de7048e0004936941911c20b9c2128ca311b9109601085e9089a12947ed83c90a6a1094216834d2a8247f4264857b021a00fc1b580a313da239a173c8e111ca522437b883111be30bc54694a105ce172c46e461f956217d6327906c8b9727bc1b6849f08b621f456145bd91da0dd412b892e8b6f18cc31781d9073d16a68e0890525ba1a62008c0111cd9160600887fe822b004408a419d802206722b4c01123d50d1600883448a1300442844563802222ba2a4c01117c114ce0088f1a83ab00440ea43b580220ed20d3c011034d12ae0088ad4895300449b244a18022390224ec0112589122600892f088c300444c6406b802201aa22ec0111d7910560088e6888270044255441180222342207c01112e50fc6008892c850f004414343ed8022240a1cfc0110ddd0dd6008898686ab004449f4353802225721a4c011129d0c6600888ea86130044330430780222602178c01112f5053622984e70d3a312c411881d029a2ba451c8a7f091e2bbc4e042e991da136447242e78cd22efc12b88e6851b0a8c0a78c4a8503235c59c88fc84fb33a447a4271882a171a135ca670002005492e8a33122509966c68912849730b447f8bbf1201085e2ef83531965083e01084a51fb507b60088001002a257422b85092382261c6ee84b481ef004401b891880fb028c110403783360b9c0f586910cba000401b8055042e09140be8293053620dc08880f6806f07ac00082e7006e1a440f64037841e19740cd80371e1a07ac173823f048a1a440c08dd70526098c24440378cba07ac17382450d2200dc32981810b1216f488a90cf213210843488dd7246a18ca01bc65d03d60b9c122818103d60b9c3488001053601f4149811101ee0c6401b420f8cba07ac173826d047d07b6174829283370b9c0f586910536197410790cf033612e45fa419b8cba07ac1738217041e433c0f68691000a10ac2108293022244fc561819a842f0b9c0f58691042d083e0f682e703d61a44107821785360004132420f85ce07ac32e90e5048907b617386910002015c2b4869103da4c8486741ed8c1a07ac32e82e7047e091402a826d0301066e11f82450302066c31941838c1a314a0a9c61500090466010826d00021134252907b07ce16042bc83c90232100c3c1850a8207004449685db11823f9401082c3094a127c353890905ce24c422189271166248c490810306f216bc1e186b3069a20c46829262820724c48da8d1c817f02fc06cc2e5121102fe25288b31246127c490826d00da24ac03dce0300f6333411f407b924e197449891b5199e1ccc4974071804201b47f2807100f63a7c06c8e0300ae054c7ed8449117101ee05586a71ac648c2038cfe500424ffc353820f1d3d01b60bd865f01ce161489140678ba6176447382f111b9017e33480ee802300441aa404b8002005200dc64f0825004600d804b00be004437480671bee2512033c04b0dd2017c00880710036019c6fb88c480cf012c374805f0022019c00d806d1bee2532037c831131e2f1a036c06d00be004402591c100f6)) (q (ReplayFast.packedGroup 6 0x4840518d5b158908f632e81e52656079432e823d048a027c123826b12be0dd44a880bb0a1e4bda135c2830145093e4af837513a225420cec19d0cb6034c47284b911b1090e32d86750da5043622b8fff0cd1034e06983190a9a00040868b7e833b0c64474819d11ce174c069804b0d1a09ac46e824f11da090c05186671cf6203426984df05d22a5446f84b91ace125c3218ee884d70c64474819d11ce174c12792af11c1093e069826b0631090e18c88e90ba623b4135925d198e2ed20cec19d11b109063038a30814f05ac05341a1892a2b0c4f7419d91d2034c46d8319009623b4135819b033a235c2f985f90342237c12088e505d230b4406880b102a299c4e186bd18e20a8c0fd821f058a0c0c37885130aa5090618c84b90c82238455f88dd0477176495741a18632012c34690a511c10676025868d11d2034c18c88ed04d606742ec88dd18f623b426984df05d24c4446f419d863223b4025868d1cf6134c26f82e911be12e432188e11e124abc46e41978cca137c4d240d3832e0c6433480d304761b8c0d08247068a07840108b1b29262e4477381b5065d034e0cb819d0632090432086470b0a23a434780d30cd1090611d819703420c641208669068a090c0f086151101090e37181a1048e0d140f08fd3163610047738708848308ec3718197033a0c6432d860d074a3b9c33480d30da908ee37181970342067418c88dd19d231f433488e711d20a141a241a1833a0c640cb866901a615aa0cec19d0dca068483d93d711b106860ce86e5132623620cec6e5063206840ea819d047622ec2ac88dd0bbe176447388e90cb61834415423b863206840ea819d0dca17942ed88dd11d211340c4907b21d90756728834483430b7c83d8ee70dca0c640b281a111ba11142bf83130d8e0d1445d85e50339068622084a51f4506760cb86670631065e406810d8096356447040d3863200045fa82470dc6034c1a281e10e9e1faa069c6e317ea0b7432e80d30a8a0fd409d823b047e0cd432581e114da0602069c65d05ba1b8c18c804b0c2601ec36884210856238432390010cca19a431b81e10b8e030c2ed88e880f7184c32b4043900a0fb41278410801304e40a1805726620024654802100e6090c06986930c8e356c1ee88b9268e0222004d3310c8e192c5178139027e051c0a180570c7e002416a82e104fe4ffc06a807b1586010c2a1811d04e202d203dc63f0c8e38ec2d181992a39010e0f08ac30c3a09fc19b811b01a900260a1813900f604fc0a3805705860024021819703324ffa021c63f0c8e1a0471d85a70082282c2f9881f227e0474301860d0a8e02d45e181d514ce088455b837480130204161863f0c8e0a0c70785cd0b92090c1a0800906f246f43018d3f0d2604742f98547178607545338a970442010c086407b8c7e191c06a80d3033a0684191404d809a214a00dc585003501b60f2865f048208f484f822d028616142c49367000a454c10982e3234e098403683b920e61802038c923000215a46f380711256152c1238695123e00842f484a5089a0f247ed842d070e3614aa0834d023224c4394807b035624845ad8a4880f7129401083c903561cac490803f1d320dac03d4729889a129401083c90a4a1cac01f872906d6174c494472b82c213ec2bd47298a9628dc3324695800201c44958de71aee152e1bc85e9169e248a146c4ed05190d6e28d835a821b04345bc42378c921dd2103c6e5040d08ce3468236845b08b411944cd84c61332062c587018912b6256854a8a8712b434a450b895a142a282c4ad0a090f7625683dc899f12b42a14015899e0052263c4c70029132e26580148e0334c400a40f381e60052074c0e900290f661ec801489fb13f400a44ff89fe0052072c0e5002903ae075801481e303c400a43d787ae005229cc539002914d629a801489f713ec00a44f989f2005227bc4f70029117e22f801488b3116400a46938d26005237dd1c11b991bce1ff87428ddf16343c946858d061db2037c68500dd1ba60d48b9e84431a1c11040b18d0a02c2253c68b094d1b763448a9c8db7197c4d546c98d06263a1c8c6871da101de03b83908d8701645414043a382010a35dd1af258d1ace2568a988a7f1a2c29f43eb8d0a0faa08ad1c1022906ae24f81aa840f079410346a78dda29122e2c3390b89137641e8348846308c41ba43e987d235f211bc45509b908ce11982368d1f1b8c63b4679813a4d12339c4a5077d19c61ff8c2a8cc71a2c75b466184c627522cdc4a50b35196633283748783467c07740c5a1660312039c3c100e5012616c80488c7709d4445460b8b0a49e22b5c6e30ad509261248b70800f190c00345598dc61562066c1eb019917063728ede8a9f097c9a144c98c1e4c5a24cc02d2555125624f93088787197c67343a58c1e2c5a19fc2611c6509ce13985c085ff126c71a41d1807a0742154c27914950a0e306828283530e942074177867e0d4a0bad33906a9059e90482f082534cdc1a44127a66603e208bd1c301dd043693680ee82073f041ba40e79b0e03ba067c339212d030e0618410817f008425283e7017d01c612385691bce01c4936892302f6039c0559069028e04fc86182c30ca2192c4d98379019d039e12385691bce036679f861e80e305ec03840bf82f6008407340718a9e2422000c5691bce) (q (ReplayFast.packedGroup 6 0x1ec4071835506a6115454d40e3808603fc0c580f90692028c1ae80ef0afa17cc080842f0dda113431c81df0d6e14ac16a90b501c600fa217c45501de104437683070ba23fec85a87e1261e2e4c2ee83551136186c217934c81f70d740778043020203fc2be818b069203e42f980fb0b3e170401f81650ba3112c18386ed0822115434686390c5e07647758005085e10b414b867306aa177453045c1807a077c0b286ed271637e22cfc0fb01fe010c37680f90be61adc0ae859f0f6a00fa2cfc04301fe028c2f9857d01f214ae35b82d502ba01542c286ed1c16356c0bf8365052e07bc0a08e0f0c7e0a6a080c0ff0dda17cc30180110d6e18c4317812303be112c38b803f01f61952021c57d06ba03bc0c5834909be028c22a868d0be60fc424e80430b3e00442f68e0b069a14ac32a8be30546208c31a8d05020211ca295c68d0e2e1b742958fc48b3f127407784550b3d15f62be83528b4f1bb40f0815d157a3d222cfceff19d915f6051835d01de062c1a484550d1a03e41f680ff0a4a15f42cf8319165a127466d459f8a4a11544d48cdb07e20b0c728457d83160d2426f84550d1a17b4948435d81f203fc0c580a30be612e432083530692137c22a868d16ba1e8c421420b81ca02d20c5c0ff0be612ac1ae818b0b0a14146bf809317b1062e1ae85f301fe12ac0c5820b01f20c1c1f883550756104402185dd0afa12e4321927f0132086428092028afb0c1c1f680ef093a00444f4435d83160dd48e083f106320d74077804b07da29c41a9435d884e0fb20c5c57d0be612ac0c5835d0b4515f624d80fe831703fc24d818a879f0c7407c418b89560dbc07f86ed041617cc1e7818b01de11b42b085c10ba20012236c6ed03be0764830803f20f6058c2be418b88da0d54352818b06de0d9c2d2864d0b3e077c8308dfd007d167e37686311bf2071c19981bb234511ee37686c683171a941b786ed0b3e062c0f08fd3117237e40e38dac83171a94183836f06ce1bb420885dd17261fa43a2818b0c6237e40e381650665062e0e581df031600fc1238861068911b61b783670b0a1adc236850308f622e40118be688db1adc0ae80550dda15f42c18e3f0c4a078486b8cc2879f12ac1b782e1a16a03e2105c4ab034203fa0f6cd5b1afe451207fc50905c203bc02582c505c203bc1ba85f90416012c207837509b20c1c346835316ba200440e87c90f6e1efc638839d03da12dc07f83cf014a1542105c20b05e2161417080ef0cb617cc2d38e3b050618342d1913f0c2e107c2364617961218cc0ca81708b4f082c17882e101de17cc0f9813b050b347c2c2865b050618342d1913702fe44fc1428f7d0c6611b61d88e1c85c30b841a4840f07ea11b4273837488db082c17885a70b0a17cc2d1834d05c20d2423692f50f4518560f78693060518466ca8c7083af207451c8bc706a5033e2c2861102f2075c2838633019e168a2e6c6930c7237e431881c705220a4c075864f166a22e22e4c4a90535169e18382e10a970d241a9850925650b8607c837505c2082c178840f0be6089c2a5431f8b0a2d3445c42278a0a07bc44c90b51a8216141a985a707da0b4c596845b11720c64027809100de0a4403f875d0586089a169cd41113214142d390b50b920b541698f3f02fe47a486b8d3b063e18ba2e4c50503de16142d18e3b1a8217248de850503de16147a0863f1c6e0a540278f708b930164307817f1b4e17222d3d0b50b0a0b4432f829101da013c79f94f5007e44fc20f8b088a970dd4170820b081e0c1c0088353254a52244178a67106230bc17885f306321bec4d687d10a9617ac5c9454ba91220c4617899b13de0d52282c587191110562c287ac85c30dd4105840f0be617e42a5869709da0814391846305e2103c28283190b4e0c1c20a88310ea20b822d3c9ef0d4a0e7c1f884630b0a226471d85a329020d9c0d78b25032a021c70789c50cbe0fb22a5c5f907e2082c1788463081e17cc282831909122abc411881d0ea228e42a58411082a0c1c2c28899117203ec45581fe882b1054667454b8d12117462f450593de0d54352839f081e2cac2828411060e00442ee8ec706a514166a08d1f1c7622642824547915a22521d5c16d15ba0eac2d5451394422d92282c16f1649125628a89f288c30f2c26343f588a60d4a1eec03f01e6495a1dcc09f1cb20d4a1a1c4c7242a00521a0c0f300290cde18380110cde5222191c1eb081e0d4ca4483071fd60c4e2c4830381e60a6a176cbf509950b8604381fe858b115c1a9426b8632091c230845d0c3e1042105c58d095504ee09d86910c8e17cc32e819d04d60b1410582858c2e0a1489f42c582761a44162820a85bf1b849cb42c5833a17cc09d864704d643ac32e860d227e0f0c2d18d7f000a0ce48de80ad07622aec86e42858856107c876828484d744a409d82ef0d8a1ae417682dd0d2217cc32e819d0416347c8988ce5227d04ee09d8a6d0cba44a430b8aa9085644fc127413b833a04ec360826b22520b742f9865d049e44fc20f82859a3e35fc5c3426b8b0a093e0518037123508f62c481e504c648c4861801a827700dc09d8585041504ee0ce80370be61974025823d02fa183437086d9027638ec105c0a3123504ee28781e50b8e51741bc8f59000a08fc0a0813b048e082c104865308b60d0c282824f071e) (ReplayFast.packedGroup 6 0x117c077831b89be186a160c05705720b040f584a9230d082670581b50562015c40f8209268e0d9419c8101007e2674306811102e23f342a18539016908260da8e0b0562192414a85850412356c70b8679007d082602b864b0cbe0dc405691a7063612a4104823e8563161432f8f3f156244fc1e184c3237a0e3486a42958b0a197c0d088990a0a116c71d81b51c2e00fc7078b550cf205ec0f180051e7e1114319408f81fe0a54222800d008617cc255808f00b2183c2c28a290c662c240f1408f8a7a003425580ef052a010c07f830700220d842b685730562023c2f684f6811f003414a853d060e03bc1ba85f90d12102c1f883490a8e213400683f1052a102c29e80ef06ea17e418383490a8e3414269801101f212ac07f854d09f21704047837501de0fc418c84890a66408c16485310c5a3a3c32a42b1860e14f4077801106ea17e400684ab01fe0a54222840b09a60fc4021854d03420d2407c854703d6341430b84f90b821a4c0478319091214cc81182c305923f0c5318693081601642f992350a6218b431984530caa10b40419019077d023e269816f0562023c8f18353069a020422984728c2f0d2430e80ee883b098c179436186ea17e407784450816134c1f885f30c2e0d2407c81eb0a8e2ba461783530c4a0d5444d87e5085a0d8420e867f270a211424443618b821a4c0d8867305320d84079462593363b0c20894670b81151e41188310a8d187622a90128c2f13dc0d085ed86aa0d4c289c457171a1494289453d81fe0a5422285f30dc2184c317429581fe17cc14a855f0aba17b427b90610956185c29e8eed20f5185e8938e3a8bdb0a5402180ff0c2e197c2f6907b0c1a12ac0be913a8bdb03fc02182950a1e17b41a984d301de186e3468349001a0fc4021857d06e917b626985ec8c2f03fc14a855d0abe143c26980430c2e17b602585c10bda03ba30bc5f30a1614f62568eeb0c5d142e07b8042852b03fc14a80ef0dc214f4021441d807a00e42854295852a12ac1ba91c106a60d24269800d07e2010c10d80ff0afa13e42e08617180e31c418c829d1faa05bc20e4617808600341f891c106ea15f42f6852d0a5e208c68280f90d2618b406686551f9a3a3c18c45ed8d4a03e40f584a90d260a6c078800503a6033414e85330c064014008457d88a6149407c84a908060a8c32a86dd07f620ba201c5250cfe100c63845718a4a0a84603867f0807447440e43c78ade18c2192c0cd01f10a56269800d008603fc2f984f720c212ac0d0829506a60d541ba868d07e20c9407785250d5620c44178ae914ce3b0c6038307063205bc71d43258dc214f214ac60302020044077912900f5040632f8e0b237a44fa03dc6e10da9003619280ff00f60d24006906103be010c2f9810105290c9607f807b0692003483081df0dda17cc3f2400d80f60d2400680ff0dda032203dc00d01fe1bb4021807b064a100c2bf844505b20f1a201c16501fd0a5637686390fca15c414a432580f603fc37680430be60c942be86b705b205741e3c26906610c968e0807b001a03fc02185f3064a0d54183835308060f1a2e8c2d101f1170627c84fb007d100e376844b088a15c416c922d066610440ef86250bba00fc32b84fb1d1203ba1e3c30706a6114c37686390c5e0784301946d08210c96006934d01fd047e1e3842d1fb501ee00680ff0be6040422283250be603fc0068101008601ec0778353023e15f41838011088a1bb43f2862f03c2077c2168411007e13e420185250ce630cc1aa457d81fe111437685f30c1e18ba080c101069215f407c459f82ba3cfa2bec00d01fe1bb4156863c8203010c00680ff0dda040429ec99301f10c96376857f064a18e2080c0ef06a6003402180ff01f242d4255837501520404208844b0dda01240b28b19060e15fc1aa85dd182613e2006c00d09550a5616c8332801b010c2f980ff0dda14ac16c800d052a00140ec886a8a5711144534295860e1bb429e85391dd603bc1a98fd3113610441aa81238bba3a22006c6ed0b0a1adc32f850d02ba051452e800d1c261692006c17b001902a637680a8808703fc2f980f90086048c14a82ab0a560fde27c84fb07ed14ae15586ed02ca09d4217831d06610a5609180ff01f2010c2f9829509f213ec85a83f7807e077c37687e50c720c7497642958086048c07f80f909560fdc16186ed02ca10bc29580050a720a542bf844b216914ae0b286ed03b22af49c5442f888a14d42bf42958d2603c429c82950ca2132a1fbc5f301fe03e4091804306ea0fdc1f6804b01de04043c243f78dda0d140f087e5063a3942091c3ed0246010c02580ef06ea0c640c5c42707e1048e02180f901fe062c27c84fb1f9a048c01f418b83160d241fa842f0be603e402183750956012c24e80ef1f9a0fdc705900b060d0fde1fb836501e61a4c22f8014885f17cc07f80f9008612ac0f3869302460a6407580f3007e0f5c225836508110d7607581bba1d203ca091c5f301f2010c02584ab03ce1a4c07d816f0375010e021837481f7074c81c40e3a61e0012021c18b0692115407f85f301460d74077857d0822010c37680e302c6057435b83071ff61f845c98a930bba0de41aa844d0c7219cc0ef94a681c7062c1a484550d1a319407f80fb0086062c07c834906ba03bc2be86550be6040421786b70246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a4568832d05f6436c075416b955a0b0c46c90b50659054e8e0824706320dd40af815102a60b0c170832c82a7153428483530d5e457c417829d03ea299c4e980f91a1e0d2407584d315a105464348352826f091c0ce86e3049a1c2416b80f8819f15a41a28247038a078406789070dc61d3c07f85fd064a1c2207fc6e303c23f4c3f28152819f0d140e2856903c204dc0b5854d02a2033c301863302ee24042c280ff1c3905de30280ce81ff05441a281c50ad2078406786030c66107c210843f00ae05ac2a681371aae10cc0ba890511ae091c2c28507227e05dc321863f1c1638ec45c834d0332057c3428fef11ee11dc23c84c701a2294404f80fe819f054409b817507da05ac4828345038a15a40f08247019e0cec1618b2f106220d454686bd18fa23c4480831d05aa3cfc319903102ee10cc210841f107e294489f84d30d26190c26340cf82a204dc0ba83ed02d6153448283450ad207840a58159019e2cbc4188835151a1af463e89011e7e18cc8ec871c819f0fb42b481590296054409b817502d6153448291c10d4a071446b82fd068a0dc406782cd1201033e0028f3f019e16dc44c844e86e305440b5854d120a0d142b481e106e22404307863302ee476421984e486e304dc0ba83ed02d624148e088d70ad20bf4166cc7d101a202c40a8a6714721af437d86ab02660b3219dc54d120a47040f0832d23b20a742a683ed0d56315441892dd151a31f44788901113242d20a8c1770ad207140b5833b103a28e4561815f23820d140f08247155a054437f433b8be61534482867b0b5105462b48151038905ae1a281c50ad2078412388fd193e02a40b5432585ae23c212cc80b1472145426c86e6838b059c1f6813702ea33a44068905152a04dc0ba904107d905ae85a88f0826f0d140108569048e078420c81ad026e05ac56185a102be071431487352872189c7a38018838b0d1409b82470ad205ac0a8c151158505aea55813d0832078431984430892006401f943902be0cb40a8c2af11e104de2b48345027a091c01081e102ce04dc5c8413d883207840e288810c1e006209bc0212a82110c00c890107da24140518b0e8223078402c844302a22202084c3450ad207549a685e9176e1062080c0eb002903fe63a8f56813b115c3458b8d181a0e1420d8bbc808707cc12c80c2801f17cc07f8043020212ac00781090692027407b80ee813b0d4c18381a106aa143c667883115d2141407c809d1d8614d434980f30b91042628580ef06a6114c080800f0a1e023e4548306801f04042f980ff00860034047813d09560dd42fc91c1060e0fc408886e101de00440b5841101f207ac084800f0691042607c835303420d541bf85dd021204da0c8c99b06a9003e8e0837501de0d4c2fc8307001e0e042508546801f0c1c8e083750bf20d4c0778a9313ca30bc419800f0a8d05ae07783750be605ac0d0834901f20d4c4228489067a1a4c26386df058105ae07c835306ea05ac24481910a0a1b7c1a4833d0d26131a0c8c35506a6144c160416b95ba0644a3a858706920a7419e82c0822304042f980ff0086023c09e84ab01f204441a9830703d600dc077801106760d541bf816b0a4a2e344188ae9257e0c941a4416b8d26131c0b5849b08fa15e4222881e82d71a4c26580eb098e0d541bf91d5026e17742d5841102d600fc1eb82c0826f36c409b82c306c31a4c149411186a60c1c07c803701de0044088837f06aa0cee22684a50af1044607c829d06a60dd41928349067a1a4c26384cb02220b041eb833b295200fa19ec4df0cfd0c961a98505058214946ed8b8c85831a4c07984ca821303e42d889e5185e20cc0078b8d0a8e1a4c26384cb0692044407983d722b2042214ac65d0da612f4309912884132b742268a08838f0d4c5c68c31133504f607f8043001a04041ba8649027a03bc008868908a20fc422d845f0692137c1a9857101f219fc2928b8d06320a7439b4157837e071c2b3413d8c92190c3708f2d0a3244a49b64101801a03fc2f991c109560dd42c282c1020200f46bf816b091204f4228845b08be382c1a48353067a137c201837103e203ba09ec00d09560b04080816b0b0a06bc2f980ff00860c6c104808f02ae015c2c28e0b06720e3c22681f1027a18ca0abc5f301fe010c00684ab0582161418d820900ae0c942f980ff0086003425582c10b0a0c6c32f913f0c1a0fc41ba815701de47041df80f882af161432f8505013a02b43298157011a01fa0abc70101da150a080c2c10be603fc021800d0956161418d8209011e040444c803f02ae0d82080c5f3095603fc021800d0582040430680ef08160d242f980ff00860034255858505820c6c02b8375052a117a205c5f301fe010c00684ab0b0a0b0418d805707e20dd410481010c1a382c40f80ef2382023c09e899d02e230741df85430a7202d407290e90e010efe1a480570d26137c2be8352827b015c40f865f0b860ce404e8653077e0b9409e8290877f150c29c80b501ca2f1409f824486c3141407041018b0a0c6c02a80571562078c319844d02010c6e79f8ab10786001422290df0c650b0625585f31c7504f609e8244852b0c6c1a94209895617cc71d84ab008600342f981b504120ac470542098be603fc021800d0956023c1048353036a0a541a4837500ae0b040f98c1d0276) (ReplayFast.packedGroup 6 0xdd401280f90ad20d1400480cf0d0e059c08b835308ae078417e82470e3605ac72886a7063905ae41883530a4a1a1c20784d91b8a224a0b3c1e102a31b8c3a780fe82230b546704109938e1baa033c0f305310096067824d11b2019c012829d068a15a40f08109063a338479f8f1d000904261a280670ad20784067824d02a201944728025053a0024123860f0c6610cc21f8111065a052c0af8557007e1f345468665082a0422088c009068a15a40f080670c1e18cc20f843f0866044481880cf049a054403288e111ca23640ce88ef11da47041618aad22d620d408486bd0b0a44fc41f8a511172190c31f84d30201054e28784c682a3091c2b48345004a0a7456941118ad20d140048067017b006402b811080cf033c12688e9004a0a7400483450ad2091c0f080670bb2174c0ba8167004204f4a558881142e18cc0af8a1480cf033c126819d11d2506461e4025804a059c067824d00ce362c4764025804a00242828345011a116c03380bd0c06033c126819d11de15a412381e10c6218cc376843311ca47044768665101a202c40a8a6714721af434e84d309060dbc47080651b0205aa033c0bd0c0600941a280cf049a067447780090ad2091c084850508b6023403388e91a8210542c290d30b461694472836f007e0784319903102be387470491c10842171c28388e10c7e06640b580db01a220c423b809f15d2212c2634109819e093400483450ad2059c2ef85d303c218cc0ba88e90886006205ec025019e093400483450ad2091c05e815302a2059c2ef810902e9054624d81650a0a116c04688ed02a211fa0a9c0bd004a0d14067824d033a23bc00491c111da054c0bb8a670d3a134c1748459035a1aac4188a8d03aa1414046848300ce0dbc4748415007e03a400ac4cb1c7200520eac0cf049a0d142b481670bbe2efc0ba88e90042127c17b8018835b033c126806482ef033c126819d11de20bc03286aa82a7033c12688e5238206744778153105e1aac46c85150d25054e067824d11da4704533869d05d21a4c46c40bd817a15a4332880b1472033c126819d11de470435682c303a902f6067824d11da033c1268665101628e40ce88ef11ca205435e880d14ce15a417e86830d361a746e283f3017905460ce88ef20c2076c26990612046236416182ad065904a609e8fd2804b033c12688ed0252033c126802511ca0d140ce88ef0ad20784004868309ce1a7440e882714721af403280e58d56216c2a840258252033c1268345033a23bc004856903aa1bb40b282c3238223b401287f70d3a134c2178152804b207451c8d17165d00260128345019e09342b488ed0012059c12381e100b21c4c0ba40258012059c2f98375004a039420781510096341c6c641518ad2039408b840f004a0dd400483192382059c2f980cf05fa16643e987db13b61f5c51c86bd104a1b249bc86fb0d5a0b2c386411d881e0d4c67e806e81cb00942b4834506ea4704123800903c21bb40b28e51193e05dc01680e5025204742a48151057e0c744eb84df085d05460048f0c823b078464f802d0dda05dc0b28edd0c0103960b2849b00c61802012c247068a00242b481e100b20d341da80250dda059464f849b02ee018c0168bfd007d00961ba91c10be6103c01281510095009608b82470ad20d1400480cf0632078402c840f06aa059c1a8837523820d4c28480250f9a1f2c3e48ae914ce28e43cf86fb155a07ec10e86f106f6124a012c50906a6045c1238569068a0024067831903c20164207835502ce0dd42f980250296155c1d18cc900dd00962b4800902ce0d148e08319048e078402c835506ea103c06781170a12039408e835306a217cc17e86290586457c11a82a5014203d401287c70c5904761a985f3048e0e6c1cc8557029618a41618bef155903962848353022e091c2b483450012033c0f08059081e0d540b3835106ea17cc17e829d1b56457c411881d104e08741658ae914721af42498d35017b13b4386405980422e440db81ac801302f41a280cf059a09340ce88ef00b217cc2b482472366471456188ed01ca04a417d833b02be00640ce88ef05860c74004804d0456190c31f89fb06f20e3c470826f147a035408e8342801300240a1813f028e0354040811d1f7a117c26542fb848e15a41a280cf00b20b34126819d017a46cc47791c501ca00640a9856903aa104a0a9c31d11b10396561815f11da00642fe81e1033a23bc2f987dd08b6025c47288e102d620bc53390db0d3613fc14e84830c522b448de80e5045502f617d8129019e0b341268059068a15a41238ac3017a054c47240bd833a23bc4768ac3012e07842f98c4f08b613fc241847f0b42207c1b381ad017a03a403f864b00290bee17d82cd019e0934123856905860cee46c83259586057c157862885f70d1406782cd049a06748d98569048e067447785f303c223b45979319105e139c53388e50d360a7464f42cd80b215a41a28ac3048e0f3c0af81e1065a0abc07c41c58c460d4a0bbc1db03724dca0a9c039012e2f6209bc021088212944e68dd91b6d01662f980cf068a15a412381e1158617f409b805902a61a9c2074153868a15a40f080cf048e093435388e480b3045c8e083450ad207840678153049a23b42b4815f022e016402b824711c205ac4178a671a1e1a6c5d084d3053a)) (q (ReplayFast.packedGroup 6 0x640b5807507f242a422684a508320084334811f101a1fe4264ca670cdd0fe64ac91c11c0d01d600c807500250e1e54a80a30b25004e8e084c50cca20346328453002624d21bbc553101901d60b58419094a113400c83f9099242a42e980210bd248841e4811f1bb20e1c1bb87f9140a19a4202892b0af6205c31982a102961bf403a441984ae010c9a685e908322edc72843f982d60fe412385bd00862b4c442802d0ee10fe68e080191306174c1fc816a8b732a1c53944c9a3823b5a0b5c8e711de006422888e9238223b44708c170cca2bac406880b1486299c51c8ae526a230345394019803205ac220c84101f10e2e8e08453219a21bc4eb416ba3820064007834906a6114c077831905e20dd41c583b518ca20bc220841109920fb44d489d707e2137c37681651ca205ac36344c984da05ec06c861f20d2180c3fd4441a3820d5400782f10bc618721c5d1c1089a0d4c22980ef06ea0e2c1f689a90e320fc44ed934d0b32143c1a685b9184d0e2e1a980f907160fc48e08453173a0dd21c5c6ed110a09a402482d10932132200cc0191082243400c88411236210448a91c1033a012c26f8b8308aa0b9c220865b0716154c4069113123e1d7c1d481e104fe394432386a72961154e8e08c6485cf1b8430684a5089a062431b862f20f606cc17340198032237c22081a688f7470443c8668803319e400c84418d02095a00cd1c10aa6028c33c801912fe256422993a30cd2358440582a50e7100662a980a30cf200641c586832382028c6b0829d054211ec2204683a38209b40bd865101b2358483482e524b90e2e40c902c8033470405186830bd20e2c00c8d61054202fc2204683a382028c3348d61101a0a8454a8a671396134c4428a551181154e33c895f23f6154c2de8681801219440214553a38225f434086830aa62502341d1c10576241405fc26d017d1a068e0897d10a2234a33cc8ef0d02238460b86788d03239c33286691eda177c12388bb11ba02fc0044679a38223b4406880b152a299c51c8ae525e619e44e58c0d11ba134c44289f911b519fe2ef89328cf7470476741a792a2028c4a58f5b118a069c150890d02aa248233cc8e711da028c5b94617855e185a33ac669101a47ec632466fa38224a4436897c8ca31bb40f082670c360362325c98b12fe44cc46a436183d60b441b0463583be204218ec31d000a05741984629a15226822e1c68b0b85189e54b85f686d30024077897f06d2250a312c4c51341188e28d89d10cd20de44058bf10b8d18761788349076a48ea30dc15d05b60cd230bc31d0665154e5af91128aa309d40af809501b500a672385510aa616fc014889c8a3327d428c4613922a24345b9890a87f30fe4a4b45ed88aa37022e4c80b1472130a28bc5170eee154a2e1c455214516e61bc86728b6f197429d907b2252438a2d8c1e504c22c7a2d5c68d159d16a649088f704a219a4406868d1d1916962e9892a8afb1a2c19645719292248458688f68adb176c462456991b623946f48aef11ad15264938923291224aa29ec60315cd14666918c64842b42cc04582148a27333c4b841c9a586072447f450b821636fa27ac92704b6067c465823d1561139624e8cec89b711545f6413182620892087c25b021d130e5c6890e897b25642e9895a89532564a0a8b8c88fb174c6d84479848e41b46f34477853e07e2239c60311363a0a228d01f11cd11263448faa888703c429c84ca888324848da892311e60aec46d443f84a2241a219c25111ea177c47f441f965222fa20dc6dd01e9105693289088657197c1e185c709860e24195440b81ea1b7427a44038a1e3a921ebc53900090f3e8d78d4a877f14bc05080ba876703ac99742c188be0b021cec90b121e0e7448b43a3a44e1ba21ccc04b071f19a41c2c80d235e3a720a7c14f09b62c021c1cd2512450e064b785df12710da6346836886f7249c57788fc86e303ac00a809709050da62ef80ca86a316147f5425784ae01c21a2d30320890d0e529826e8677294c196cb8d0d5614544ab42fb8ba625fa170c91d059b49bc35d42cb8aa209f6288851512c109be52f8f8912ad09365298a5e83b702640ed4235892e1d5a113c93104b623520edc369158d07560f28099048e218a0d6ca4d1211067e28488b304a247620ccc25104fa23fa0bbc3f1125233a448f417580225274183406382ca126c031416797e626c44c541338266403a08ecaa10a2e1bc208bc69f0f1a16cc2dc85dd070504461ba819f12e90176109845b00ba42ca067c4df1ddd00969cd8ac2801300940ba8509081e059c0258117068a15a40f08009048e033c01080bd027a220431984330892470400886ab106a03e435e90b50aae052c50b40cf819e180c01281750a12059c0258117068a15a40f0800d0d1204741838f3f0d5620bc53383750d3603e414e8110823b059c02581170d120094067860306aa05d4284817706a5033e012835502ea14240b3804b022e0d4c00480cf068a15a4344811d060e00440bbc37f1846334208ec689001a103c1a981e106320bf43198375086632041a4811d05e2089c07c411d86a61a24207806f0a120d5457487d7023a0d440bb84930736164a0bbc21d01422ab48af8835054a1af41d94175804a15a4123834515a605940b38e5102d70b8437684f922ae10bc18e4167804a) (ReplayFast.packedGroup 6 0x3f642ef91c10e4e004c06c80a30d32134c27083b911ea07ec07a90ad0de214a41ca4105819a0414334880b12be2b9451c84570a4a2e347c486030586246c501865f03d605ec629824506f20f8a082c669019a0e444068a950b260334018832f12be115c292866918b20fcc082429f88ae149462c4105902e1bf44058a39125e061c20d829f020a3ee436e8746865f0cbc1c8c5df00b22502197c5f3065e25d428a82fd0cce203440a8a970d7a01644a084d70ed10cbe0f086ed200e18e479f84bb123503360188013019a25fc12e832f12fa24a461a881d1472256422b852507f213841e6839087f324a44be841b09c6287a197c97d065e20641fc83f512dd0fe64be888509a6418468781df103a35b451c8603171a2562197d1c112fa199c73d880b09c2138c07a895905132b9451c8457051204cc7c4425d814625f2066c0cd01ce262c3aa88d4819b47040188013019a097481685e110320fe41978b2311810fe646583f596a63632197c88509a6418468781df103a35b451c86030ced097611880cd814603340188103125e199c4068a951f06199c4058a39101a2a5c23b841a819b00c412e80cc85d30bf42fb425d8146040a066c0a30cce203417e862680b71bb4442844d0c5500c619780cd11ae23bc473801305d200c4981805b0bbe237412e8a53068f47042b4425d89ee113424b8f930cd2470446d880b14722bbc46c850f0581016e7b988d68063239c476825d0bbe016c01891c111ba0bf4476801309a60ee447284eb09da0a9c6b04345858636b2174c0cd11ae23bc17488db21360d1447742e9865e23bc47388ed0026016c1a385df11ba00c426982e9077330642cf87f8868f470417e88ed0cce39ec40684e109c6299c153869a865f22ec02d8f5311cd033647788e711da09742f085df117623740bd909f065e19a44068a67176a236414e869301990cbe47084570a4a19a483c880b05862b94593872e851328e438b8b8c84bb199c4068a9511ce016c2c94201a3822d720ffd1c10981069e264880c81ef2034a4b4075a38216e200cc45308f5004e8e0801306ea0d2400c8489034e4944025401980ea002400980f703fe004c00c8075081e0d2417e800904360bc4077837509ce003c0088c4d2632148428f8a8e83ff470403a80090cbe006400980ef048e0dd41a4840f09ce272c07c882315662ba41dc41a7802600641ba814d89120d241f8811fa38203bc20783750a1205341a940d984ce036203ac0130692006403a40bd9bae03e203ac0750631016608f80590179047e133820080eb47041ba840f09ce0bc400789cb10461f5c3a885992382139c0fe84691811004e00c801311be24340d382890001004e00c811f00ea091c0008009002625f4473804301b225e42628a5703fe0d1a009c01900ea00040048247023e0974021801301b305ec06c82db20d1097647688e50d7e2372030c65b0c1a1b8c03081e10c8e52e431b84210d9d05468e0902712bd047e00c81a70002047c46f93a10085047e0d3800900320004123811f11ce010c0f0820112f201640ff815112fd07fe8e0895912de25f48b490711c361aac2d790cc823f00640d38001001207fc02181e1023e1b8c9d590892925047e8e08019034e091c000800903fe010c100825d023e26142e98cdd16c1047e8e081a7003207fc00080090086091c100811f09ce0cbc2e98bbf14d2203440587311472068c539432fa382139c0f0895b22e201642298c650f9620bc072411f92e2348c08f425da382086c17e898b1306174c5df880b22e647ec4af8a3915ca4bcc8b58c0d151d08062fa8c6c83ff067447688e511de139c0ff84510cca203402d8d0283ff0674477800921e6239447684e700020bf4004806511c227cc1ad8ae91eda396445d809f220d069e03a81a711bd01d68e0801900ea19a44068a67039e31944e58467149d073e8e08674831b01a44654075833a23b447288ef014601a202dd17511d900be02c8770803f1bb416887710ff207841338b330932186c39f88b4803301d417880190692007c1aa830707ea4704601401f80ea0bc400c8349003e470400783750096137c22a844d060e00bc2eb84a50822008466a83c8805f470426d804a803f006403a830706920bc4077805b07ea002412383490632007c8e08b5d0e9a20741ba85d7082200bc33d858f186a07fc1f8829d0dda07842e8832e805f470404084a5004217a406b837906a6027c248401fa3820dd41a48b5d0f4600bc3a6881d0fa6319439e800904360e5c18c801f08de134c442848903fd007e1ba808303f6165c38187490eca11ac00f8c0704ba073c0c6405b80ea006402d82f080b3078413f805880b70d2418c91c106ea0804077830706a612842298aeb106231945ae87b10f46303402d4201a3820a94278808304010df615284f1010632aa03ac01900ea162a144c155008504d68e0852f22d604bc6a8411fa3823aaa03ad1c100ea012c08f837d12f9047e00c8075023e4704025819d026a137c5c18455098a028c1448b3d123e05941fc82470012010c0f08b4887f3470402584550c490a268e08f03127904d6262804b08aa260c2a987e1279d047e8e080750096115409a80191306174c8e08075023e3eec025411f833a16f42ac804280eb006403a811f098a199440989e5051105ae8e08b60823f))) (q (q (ReplayFast.packedGroup 6 0x2f8a210d1c114fd106e8e08cc0825747040954419a38226821fcd1c11db10fd68e08f0087df470457543e3a3822a221e6d1c11c8d0f2e8e087188773470438d4395a38235721b4d1c11a990cbe8e08c2685bf470425b4153a38212d207bd1c10d69032e8e085f08063470407b88e712fa028c0188929234a20a44d84031a38203dc4be8153014600c4025897912b2115c38d882302ce032c8548559168d032e8e0804b019625620b3c97d1b1a25ba0a9d1c1006203dc4bc88e712fa004c4bf82df02ce5054051866f104a207448a867d147217c42548ccf0796116427b869302a5059e07b897d12fe00c40b39415095220bc8e080a314ce1fd44e585f1096231920b3c2df0dda03dc4bf803112f2004c27b8167168e3ddc2878321a70e19a20b3d1c109ee1bb44bf866710262794a0a918502ce335a16fc0f712de25f44bf803112b245f439041338a2a0cba07bd1c1006203dc16f804b0642260c099897086430b7c02585d30cce20347bd836885bf0b7c1908394874f47042fd84eb1cf501968e085d3150e4d54472806511c2353c03a802b025604d43d08fe2872b0b7c07b80310026118c474898512e219a44068a67152e0d5e9bc89de820b0ddca4b40f7820a00c40ce839506ae03dc05183570ba61f521cac105006206741ab94970723012c1b4d06306ed0d5e8e0898301460d5c591892a86af0d5c40683690ab213143364369a382260c051804b215231444ad4357a382260c0258a9514aa233c2ac895b098a032a082c2df064204120e6d1c10ba6199c4058a39102627944069355102e1bf4023812b059232ec57b81cc808f47042e98a8700ea011c151874b26fe29aa190c5d32059041608282df16fe00c4474892b05423dd2187c6ed0d8e018c85a410585be028c51f810503c20b7c018801308c626144ad8669101a0c3c8e080a30a9a299c3fa8f7b139636ac26284371ada0f949df430f88ae154c406882f0cce2e3426286031ad90b7e01889830ba606ce4c18b971315069e8e08667101628e429f80f505460c820b3c50f1eed0416082803121523f642184105806242a4218881313ca260c3ad898a80fb183432d875f07520784323863711220c3a02dc497089a221402d9061037206cc31b8f3f02ba21fa018d1c10062012c03e897d020a25bc099c4d91591041603e8031033a2dfc48a8a670d221d7c337407d820a04cc03e8030826700c4082902d0bbe04cc42080a316a64704485869b0ab24972099c105006204cc03ecb532382012c051807d1b1a375c4894133806204cc40c860d0dc211340f881890ebe0ea416f8647212904ce8168105a38200c4025885712bd033630686e31fa50166420891a806b243c01a88f8806303344c5897f00621c4c4a14031a38203344c58031020a028c6b082a100b224c2082c64b019b00c408280cd1252069c58840cd820a033401881670026118c0518c1502650d0649388fd058e1e9a099d1c10cd2203453388150d7a2a5405189cb1ac230d4099892285eb244c174c0b11211097622c84f7048a3cfc12e426f85d2004a0b3c167020a00c448d826f05e90cb6161865f02f607ac92142f5a38225d4497895f22e62c4455b880b03d628e455682c304da0bd2137c031019a04140b3891b0026116427b82451e7e0ba44a085df0cce20344058a39138609ba174c497046109be8e0892f12be0ba412ec6931562314c2c48ec906810916349844282cf4704082816712fa469412e8d60846311347c984f70d2611641ab824482cf004c06684630462028c60a8166846308c40188105019a09bc081917312ea24bc46991c10cce202c51c86ab14ca205435e880d152e2a5480687070a162a82137c54d0062004c231826f01460da4196881886d347043338e7b101a2a5453383a6865b13dc22c844d092e3e4c122832d0d260d5e0798014865b470492e869b10462a3454888be84df00c400984f704dd0ba64828a0315de46a49ce426f8206199c4068a95152e004c2cb834d093627842424245892e11347c9808d090904160188105048a09bc4b780d911fe25f44ac8669151a01ba137d1c112fa028c37681e11ac20a749b94245820a0334018826f23820364334880d1016299c51c80a30d360a94122937903f601641748c1511e90ba66e28594848b4704334880d14ce028c34d8d0f152a004c231824484df04140188669101a2a5c17480591282177c3ea4245886e0fbc2cc4105802603340188463020a25f44668245014647044b7897d0cd2358440682a514ce2a5c68784eb04f61c947f64245a38223344be84f70dda221449d8c0b101a245453380a30d360a740b280c9085e4c3c1eb4105819a004c2318669101a2a5408280a32082059e8e08669101a299c34d8d0f102a1af454a8b6b0bc2231c099c59902160fbc21b82050a361e1c1ab41058cd2203454b803105d208c2066c0cd021a2562066d1c1019a00c4082898b01460914099893102ce208c38d845712c109164c583f512ed04ce4b091c11316028c725801306d2115ca6b83b8820b19a40828031101a202c1228a6723821c9c5728a39014626c434c892309c2115c5c68f8902661be2122c105006203341228fd90bbe47040f0880b14720cb413786a9065e016449c432fa382205435e880b147220345338d8d09b217cc0724245901a299c40589c31472) (ReplayFast.packedGroup 6 0xac2ec814b160d0c863878a9284bb203453384e7101628e440a86bd079a189412e88950607019c54741918322244a156c35b11c10a66486891b06b6243a0c8c02f11b249dc48d86690c4a20342458a670a3e18b4118402f805e0dd418c80ef081e0c1c181802f003e0c6415680f908220c1c20780ef06ea0d4c00680112912313c4188299185e0642181c3f106a607f600781fd29110ab60c38307081e03bc1ba858d06a61424a448831105e30bc53386fb087607ec3f685eb17c908c637d843b01e9019e406880b14ce28e437d8230805f007c0178067055a26144c5897711de24c446a82a1021e176c260881309a613644f2845912c246441b69148855b019c017818f8cd2204c40589e5059a28e42a481f7031e02c4474418fa91202c44704067805e007c334881313ca019c4c2896111aa24742ed900105324642033c669101628e40fb802f0cd2204c4f282ad059a19a4405918100ce19a4405881313ca0c0c40a86bd10162b9451c88130e8245c449e895b119e122c2f2812b825604bc2ab84930742063a181ca391652522446342ad805e19a440989e5055a0b364b88b2911950ab600f802f05fa19a4137825905330db43498e1f0c9e161c54580f302e20ab414c426f901628e4166425d8df62404118c43b0c9603d20fcc80b1472136430f8a5e80df176c3cd8666805f01bc334880d152e00bc0fc8753131507e6334880b147207dc0968669101628e440989e5101a299c546802f003e0b340fc8341016215220fcca3903d646042a483a30586301c74284d90be61a4c282830283ef260c8b98cce817b204c4f291d6805f00bc037c8ef11da2394033c8e1238a1c82017c02f1316260c8b98320805f007c017806f025a19a405e836f06ce019c0fb40bd805e04b400f80bd03ef26144a1823b12c102f613f8669101601bc0f080bd2302116416183250a0a019c04684fd0905062e07581f680cf07bc85a81e103161a4c033418b902627940c541f78d2613fc00a418b82660e8a096c5cb003d02f63348133244e0cea037c669151a244c48e88f100de243a017c01f005e00c60f582d104ce0c94282845b24620234804807f0b46013c1b788b8805f244c48e927b0e42243a00fc031025a007c220803106ea02f4244801f09560c6409686e105e2004c183802f0822062c2ea8355089a125c696907b0af2134c647418b8062007c255804b06560bc205ec031003e062c05e8306831700c400f84ab025a0bc4009802f03161042017c04b0bae0caa00fc01f03f200c4077812d06320bc41ba8013005e0fc424480f904de097420885e306aa125c118800f1d0a208c3eb87510b3207dc6348a1e84df0dd407783f107da12743d3800f07721e048af848706a509760188375005e122407c812d04ba003c1a98525065a457a017c12d00620bc4009802f03170c3c07c402f8dda104402d85e306a9007e01880ef06320dd400f83ed005e062a0fecaf31d0900be01881f9060e04b417885d506aa175c0178410803f04b4009803103f20bc418385d506aa175c208831906ea03e400f83f1091207f200fc1eb092e1bb43b881e104ce0b4400f87890e110976009826f04b90c8e2f9915e83f300c41ba82f106320c8c0fc83f085ff41840b28063216a00fc17f915b15a10d5e168816500c609a49704323806203bc1a9803105e2003c191812d0026118c018854d05e20dd47bd882f0e7a003c17e80f90d260d5c2088b631b4a1f4c4ed829d13fa2094689843707ca032c3048cf507da0da45604357825a0c3c009432b86a60c8e22b8e4d079504b6018812d058b012c207837509b2003c60f82c5009504b6018812d06ea0c4e24483f1063207f600788291d0907e6007850a825b00c4077840f06320bc41ba801308c604b4418882f0ea2299c1ab412d8062004c1ba840f01de14241a983190ac613ac231903f0b3a180c3048323104620743a887b9025a0fb41b4862d0e3e07f40fc82a5010d04b616180f906a60bf41788375043603645478411025a178c1aa831309b216aa189c1eb0d260c4c195432381de14242ce801306ea103c1a980f90632003c81f82c31b1a031c22c869306d20c8c1f644eb86a61424077840f05e20dd423183070baa003c0089489189a20c441784eb09da1f5c3fa8a0100561e2c782456380621424077840f05e20dd407c8c9d05e20dd455c837505e24de418c800f0df603d46c686930ac60a7481f864b058631141f6464b93ce031c2ce851f0c5918a68e086288c474704311461da3821872014d1c1005107268e081c8819f47040674637a382409a1c1d1c1070503968e080e484b3470412c437ba3820dea0e2d1c103890cee8e0833a8c5747043934197a382065a313d1c122d50a368e0828c85034704140448ba382122a2dfd1c10b7d18968e087308c3f470439d45fba38228422fbd1c1156d17d68e089ca8be3470473d45d1a38221d22dcd1c126a1167e8e08a688b2f470485641a3a382068a2cad1c11819163e8e08a648b1747044344311a3820c422b4d1c11a9515568e092f28a17470479d44dba382217a26bd1c113f113268e08a868983470453544b7a3822d0a15dd1c1057512d68e08b82896347044eb44a9a38250ca250d1c1094112668e092c2892347045064477a3824a2a235d1c10aa911a68e08b8a88cf47048524443a382)) (q (ReplayFast.packedGroup 6 0x17644614115805e19a207ec02b01bf007c063c4f708b24cf201ac1e101521bb485a85cd1586058c2178616805f204c4f289171216243c93d94a0805700bc1ba802b029a00bc0158349006a0dd400680ce805700bc20780ef006a14541ba84d90632007c01585851132350406383f109120e7c2998603084e04541f640c7881e0dd400680678b160d4a01ac02f06ea00d4033814c8107047c1a44067805e0dd42078035069200a627380ef05fa00341a985091742114c5e08823103a209c6828ae914721af47d485951a6a00a201ac02f01de0c641ba801f0056116401a83f101f21a4c1a8849d144900d600f802f005600d409580f8806b116400f88990b0a22e427f811701f100be017806711ca25d4493803501062524058c4df0969020e01a806712ea23940178927054225dc015801f1a8224e404188cb0bca302c260880d1016138c5338a390dba19541104083803e00ac01a802f00ce25dc4ba88e5067619a43018a8d14520d0201ac06712ea23940178927054225dc01a89490cd212d4405881709e228e437e81ff12ae348c175403580ce25dc017802b003e25d447280350cd21a4c54680fd0681019e0178067018e07bc28a80b111da24bc4a886690ffa1354406880b102a189404187bb14721af41fc83cd01be2a1425340c780ce00bc063898b11de24c426c84b4818f007c0158d411132019c017839f0b0a1454063892f0cd2202c51c8b0d0b3a241430181158cbe28a41e18bd1227d031e03380b189b219a4406825914ce436c603829f11c1019e017806703de00ac033802f003e16140eb80670cd200bc06380b109ce052a058c4b5022a0d6c491406780ce00bc00f802b0b0a350422c818b016223bc46a891d1262203c4a185e51fd60a844248906831711642c2891b0d263fac8b985f68163007c0158459005e1614334880d1016299c51c818b0d263fac1a380b10462192c479418b85d22362033c02f0316019c0f7c1f91315019e0c5802f003e00ac2c2806703af25444af91730c46197c2fb406780ce031e46f88db0dee2382033c669101a075c00f80670d2619a44058ae51472203453385850cbe2ac40f5899d018e3cfc6788c7101e23ed20ebca67249e11da0c5c02f003e00ac2c2889908b222e40eb898b11de24c41508f210be6382c0c5891c83af007c01588990b0a22e427f8459005e075c497891b0d2603ac07e84cb0cd2241428783d483af007c01588990b0a22e427f8459005e045c01ac2f511b100be0178977006a25d44728669101a202c533862b02660a244ab41a38b2e1c5c31685290b3904ce32a80f509c231fa01ac02f12ee25d447280350265063e2ca82ea826719a4406894914ce12444ab8d2308f500d6017802b003e00d40958912806b116400f88990b0a22e427f8117122500be017898b006a04cc2e18950826700bc4c580350a2a007c0158585113219a44058a3915ca297c2ce82c30c06246c85a895f04520de46d485c6806b00bc01a81ce825f0cac4064035805e00ac00f80350256246a01ac459003e22642c288b909fe045c48d402f85fa00bc01a8669101a09647aa8952806b00ac01a802f0cd22034048866905fa04bc15688de825f19a400f812f00cf04cc31280671ba2122a099c06725b904be334880b15ca28e44068a670d26197c0f582d10c22031e92487210a3640d430180c7227e04bc6ce4035805e0bf448e82990cd100be017801f005619a44068a67006a04ac6c685f305a504ae22c869305a604cc5614035803e00ac0178669102a1af44058ae51472204c3a08d41123a22fc46c890b0bca49bc487848b0256189a017c02b005e19a44068035012333742a940358cd20bf4048815506b600d403388e0812319a417e8298805f078400f802b0b0a226445c845b01b219a4406880b14ce270c01788ef120e247485a818f1b1a17cc28281ef01220c7c02782c3075e01fa0c7c80f026713fc1b8402f8cd204cc27f802f022f1a4c1b8402f8cd2236403388f0805700bc015818f06ea03bc207834909ce0c0c1a4840f06ea1044183800d00222e84411881d185e28e40d19489199e148408b418f805e075c0c7898b12ee07e656c88ef096a24c20c7c1d70056063a0ebc02b005e0bf40eb898512a6262c4bb88ef11aa19a42ed859f10261d041f581fb0e923b4a0ebc02b03ae25c446585db0cce204c4f282cc83af00ac334881313ca075c4c18b2911a5075e017802b03ae19a440989e5065a07e4474825d965222ea0fcc2fd04ba203453384e718e20a7417e821b03f20d82196c6690643204c4f288bf1652245a0ebc94d00df01bc462402b805e00ac1ba80ef081e0d2427381d706071224008850918a9075e1a4840f06ea003400881d7174100ae017802b0323262c334880d19ba311a015c02f005606444b888e5129225d44938669096a204c4058a8d09de13c44f28a390f8a0c842894191805e00ac334880d03220c0c195d1fb0aa50c0e33488150d7a202c51c880d14ce139c31283cd0606135c46d4303901a299c273880b1472205435e83cd0c4a3eb418191cc8323237c4a8814b81622482015c02f0cd2203428c802f0cd2202c51c819102aa0bf401581f706b60974470402b805e06440aa8669101a205435e880b1472204c4f28a6705fa0b440fb84e706b631c4470895b053a0a945c9843b245a) (q (ReplayFast.packedGroup 6 0x208c3018ae918ce44fa0abc01f221220344058a3915ca055c4af8b8d0a7a36ea0abcacd1472299c1228e850c561b7432a41419e7e055a091c585156226741368cf10e29046e00f802b011201ba06fc0b9006a246c0f480f881131944376816504d244d4044805705b602ac30d8331148e077c08d8049057d022632f8f3f000a44fc222838d0c5e48c45618089148d001e1438d410046001a05cc0df0172007c0378d410056048c0118287000f001c44c85851e7e126c7f781611586282c01f81af1612116c1e3933c8247007c03788990b0a00ac22d88b90a064cf206fc0b9003e01bc015808d9a82116c2c2849b19e6141471d9231063602340ad910a817301bc00f8035005602e437688990b0a126c071854301be001c22d86c720b622e2003c49b00aa3504011817f000e33cc282876281bf194406f40b98056007c03780b90069037e2c2865f08b6194c3bc8e1e81733cfc37680df0c86086467980b881bf3cfc2c285c701be10ac25640df8936059437691550c7a037c222804d2825037e2c28e3b03a6411a037c03500de0dd418c80ef01be0fc42448109860e0dd400780111d0a209440e867d1472032c66784af0965037e037830701de037c01a802b003e0d4c09180f702120d5207bc44d0dda22149a680f705aa0504775862f005a0a4207bd34d110a0d4c07785250dda12b4008852b158600b40898581105e29f407b4123806a01bc06f802b003e06841aa80ef060e0d4c084c12b02461042071c1a1061e042401181f880df00d403781b10462073c47788e911ba038c470423182f2262a0e7c1cf130a24c44b089430542115c2ec8c7d0982202c27084e315ca148c5b28527004d073e0e782a10462256c33484b51e42202c27182890ca908c60e782310cd1073e495892301c6247a0d8c06f006a00ac00f858d072e06842f681cf11de23b447488db11be238426f93a320f232c416481b0839f06840e7898b016324c40588952839f06840e781a1048a0974058894c84bb068412280b10342251430285ce826f1134252814d0bd20084136842d1b1e550401f8161026d09164e78920846320344058a67147218ac742853f0ca908ae1dc8830841f0ee4411418b8c322482037c0df006a00ac00f806f130a25840c585a711aa176c10792851285083e4c5844d0342254c26f91f30cce0d344058673269a2b94201418b92c226140c589430bb2199c095925b11a9062e4c581a112a6137c2268961269a04ac256842b11aa19cc2ed834d23e501be06f80350056007c0c588ed11d22384071806f11b907e60ae86ed06ae018c3da82fe831700d40fc817901be00ac00f812b0cd22034409880b14ce2794315818b12b60a2409941098dda126c1ab830f02ca018c01190b505fe4c3c2ff81df021200120ffc9cf02a907e601580df006a07e400f81a112a211544c1812b1752234a0fcc02b003e037c01a81a100de07be4e7894c80df06841cb86ed00de137c0f78669101a204c4058a6713ca28e482185f308e62e3459488c683df1bb4054877103c21fe485a85f31586180c1a2931880df055403740df81f2247401580351236037c0f4c9cf1219037e00f81a101bd074e2818a0a83630fbc0f441799306257c4a080e38bb22bf476140df922e243c274890a806b00ac00f803501c6037c07c41578cbe436206fc01f006a00ac07180de81fb05e496d40e38d26161406380e30a7203c407e845f048a134427d81ee81fb056c078853900ae1a4c22684a5258215ec27c83db08be1342071c0c71e7e03f40d8800508be038c27d85c11586074c318856f0c65038e79f8585000a038c34981f902ae03ac08082711d921914115829a82af1614561856702ae3df40e986451f2906c62c284450a6a117c0fc8b090b8103ee0d880fa83f31a4c2c284cb098e03ac0f7d1d529a903f679f86930b0a113425292c101fa190c6ad8b090b8200fc39581010a6a0f6a07ec585074a03f2071c6ed0b0a05940a580e303de13e43da85c083df03c429c8245255202d432184bb04e1038e3768f3f01c62b0c317863108964eb2071c6ed09f60abc21780e282571bb405490b50d8d03f6026861481bf247446c802b12362dfc06f8a67121a12448c5847b121d00d607e812b06ea0c641a4803507e2003c74281158942208a01ac0fd02560d2418380ef022a00ac00f8011006a10441a984530323052c1aa85dd0951063e53387f518fe032c2698460825703f40c880fd0256237c47688e1182e19a4406880b1486299c51c8ae50b72063a0ebc8e9006a0972095c0fd005604ac0eb8983125625344ad93a30cd220344058a8d14ce155445687c483af073c0eb81ef0cd22034409880b151a299c4f28a391d0a2abc1f98ccf082e151a0f7c4671245075e2a689210cd20a844068a67152e3a1455783f31b7e13ca0e8d0bd123d0536226820e825703f40958983129a256c2298669101a202c5338a3915ca12440c7412b803e00ac08a8035029a04ac334418b9652045e08b8bca829b00ac08a814b8dda4d340b288850a6a14e42e081d1000900d60548035216a13ec56183f6822b247407c811501fa00ac0a5891b11b224248c58917121e24349d1866907de2a344d3414b9236007c46c86ed121e243433482bb101623c451c927b06422cbc05481e10ee2099c161870882572e5408fc5db022f) (ReplayFast.packedGroup 6 0x68446e808d001901be01786ed00b22384477801300de0236287852509ee0322037c05911ce23a4003802f0062030c2ed88ef11da2384004821b001a237444284d32832313202cc02f000e010c12b80318dda078400380091ca21b1c0b289b705b100be0178353081e0c1c077831906ea00c40fe83f0806301640178353081e0c1c0778375000e002403783550062030c2ee80111d8d00c6183837f081e0dd40078bc1069200c407c406f80b200bc18380ef000e002412380f905a20c944f7854a80b300bc1a9840f060e03bc178805900cb0cdc1aa405985e20d4c20780ef06ea016424494d1291101661788013081e03bc0038009037a030c2eb80030faa1ea2017c02f11d223844728de911de001c004821b00ca016446e406591de019447388e5000e000417e85cb072e23846f488ed000e091c60b88df07de0d6c273866513e6176c6828ae911763ea45ee848f091a0fa4040809f0b5e3cac235406591da2efc40688131016205454689e514721af403240598bb20032017c059000e010c0008009011a029c0178985128633742ec816a805f010c10d802f03d60b440aa80a900de45cc4af8983128247ec86440a992ae06a44b88939244e1b5a037c06f12b624f48b890710d0a0e6ca14406f81522034417806f0cc902a627380a8814f001c00480010086016404680a71316254c97f8cdd0772080441187a318e207d423740a7800e0024000805900860234a678007008600247f2800100b2008404681e1048e510c0f582d102aa0c940588f550f9620bc05392270af902c63498293053642d4078823901e502a65338f5518e21a4c6ca40a784fa1364072408d8062172c48e802f805e12fa037c5d9291224d202cc007008600040048013037a1314332880d00b225fc5f987d480b31314332881313ca203410d8041070e4612020d17312be260c0068940806b243c937890b001b04d42124007800e0dd401a8312800f003401a804100de0164006884124ba012c00380a8810f196c121850d0d9d01ce30686e103e211340398189272d007e32d860d227e16143708a070db607c403b88092251001e00688410572007c0468087000d01be006806f072219a2037c00d0096029c03740a996fe299c3fb890c814f010400f81a1001a00d40ce80a9014e12e43208643043200f401c88b9016212d4269933c816324ac49188f3123e230408f8576814f010400f800d006a0674025925d0342029a043c45b010d02a6020801f0342003401a819d009600dc92e80a78cd23c84406880b14ce2b9431589171216243c32a837f0a4636e4293862c810f33cc99e80a720c1010601a800d033a007c33483910cd22034533804b070a0884315819b0bf201044e7827b0e4a2a5c04385530492150203dc4d91291010614088f2806b003401a8353058a1104183804b01be0d5443280b1082100d601a800d0dc6007c03d807d0bde17fc0b8875f0c92183432d913f075216146798041212a03fa03dc035001a01ec054804b01c61f644a688cf01fe04cc49e40ff82ca1b8c22684a5110a468401686210665038e02585ed01be047c66c40df82ca1b8c22684a5110a4d348d0802d0a7641ec2ad92d8815301ec01a800d0096007c2ac80a901bd02c60f08e5104fe1a9c2ad87d880f700d400f800d01c6245c24d845b19e64684031846d0ac20594371855b0666416c01f94130b6a01ec2ae933c815302a416b86910972169c85a864501fe0f14351403581620034371804b006a17b4091895112ea04a49c489828253257c288890517520cbc23488d3263e0b0c0f0827f025204f4200870882470034025812b001a012c0ce803501620bf4352812d03de17b40918ba91195048e09189cf0ad904b6006804b03fe0e3a01ac00d0096007c01a895f12ea115c288812d1306196c6a0806115ea250446987b70bca3ad2096c00d0096257c22b801f065e172c98f4035801a012c01a812b9bae0e3a08dc8cb0bca24e201ac01f001a012c0ce80b105fa1a940968035023604ac467893d12b64004605412b823e048c4ab92af1271048e33388150d7a202c4e1880d14ce13641f5862b200207ec47c876f0a2e0b3c10f411b85ae1b8c0f0827f0e9e0c9407f40df921a10d43d240b98ad609a40b283bd20f502c6006803701f2003401b8398806b19a44058ae5073a244a015c80d21b6244a006c035017202c4006802b131603bc477893112a6241c7c58bce8057003405880b9006a00ac1ba831907e20d241a9849d1ced00ae00680b1017200d401580a192be280c83c402b939e062c46f400d801a00d405c85ed12a603bc4b080df003e00ac09588d50142143c9a681331285028646a898b01de137c2a987b1101a36e4605837912861134339834d096101be2f683770cd1003606f80b1006a02e42f6806f0b5a00ac00f858d0256046c1ba831906920d4c1f6800d08221494091837d0aa61ec442580a109be0ee425887bd069e26f416f412386a614942a9873d06ea137c1dc87bd104608cc35082a504ee08143f887050bce395208dc11b12be25444698123128204ce2f287a48247149422684a5110a134c1c5411b8cd2273c406880b11be23dc5338a39138618ac0d181328163037c08d806f0cbe02e400f80350246055c4c580ef016223ba0abc01f02ae0dd418c83f109120d241a98bcf067a))))) (q (q (q (ReplayFast.packedGroup 6 0x20b430585850a8601f42f985f109a6120c70a836722863d0203ec001113206ac28290b3262501760008899218206ac01f809b09fe09d402e40618dc601f403041e98dc6183487693970aca4b62066c00100a603320c5c0010cbe338a02dc0730316016a0eec91f0bbe24a20ebc5df22fe444a0a1c0010dda09d4408816503b2077c2178331000a050c29c80d1255202549a041d38a6e35d20e8d1670bbe4c8a0e7c00108520c320c5c90b0bbe24520b8c9530a6e0eb44b0407b89be01ea0a5d3250be100be334880d14ce290c48e890d121e462c017409383162032039c03b02e2052c049807305cd06f6334880d14ce06e69928c7e835700042c28d7e8127052c04981aa836f000422684a5055209e40108c410792101430041b18002113425280210bd20bdc1c481b101162f9a049c00102e2113401d8d41092e3e4c85980931e1a000405f81b7037240ba05fc00120c2076c01f4093807605c40a580bf012635040518c93034711346a081810c66180c04484d3034506060008099089a125c7c990b3285a41840444093800200ec0b8844d092e3e4c859814b017e294c0c08603011241840ee8633012642120d8cf3f154e00120d7c5c10a72082a05fc14b007605c405f81ab923a19a4406880b14ce28e4484890d121e0f3c0d4c55509ad068e2f8931901cd055e000817b04c201b205fc0011a82079405f8156831722fc581891482e3000401d81710096062c0d1819d0be60a1405141a382e2012c01d8d41014606220cec0d30cd1066e2f980a3019a4c1a0c5c059007605c4025813b03132d4c132417580020794306865b0f56097c55d86570c8e43440a28f591ec105c60a5817102e9060625b891c82eb19a44058a39123a49bc1ca41718002052c1cf803b0cbe05c4334880d1016290c5338a390ba217cc9db85850b62382c6bf834d270a45bc1d892010c0644fa0b8c03b02d700046a081e51546055e04c8f8c815b02b42a7414b800200ec03c813d8002079411e8846826f000424d809904ea059410380db02d2008a09ac65d024504ce000827501322d040b7845b03ca19740628db52626194c7b8836f046d04b657f8000807700ec48d412b8f4a2542094c00104f21b8422684a50bd2008469683c90672310483d88591e990436359894081ef1b840868129012d00ee01d80f70002245c09582a9086904ae2ed88be82530004370833f0b6e191c14a403b8076012c1c286668247000413181e523e22ddc04c90770ed6116c08fc48306ce48c208ad07d0001043600084a5089a079406282630412356c6bf80251f96049483b858282130004058807881ff15ac5fa818081ef038c02d40f1832e2432072ca571219038e194891481bf17b410040d3901a299c00940c7a15210c42fd880d09b2265201dc91d122e00ec0638c930445031e48b8b97086a2e5c2ed80c7117e198400040c988b213dc93f40c7923a245c334880b1472509a038c98b19a625d201dc071123900e6000803b00724c4a061c00104be03142a88ac315c6168c1b28854817325144a48d9f0e4102c6000825f03ca03140f64097823e24f42f288ce80c70164031407180e2025c00089170bb6030445f409780e2000404b8666814f000404bc81313ca245c060841e811b08ec4a04089846a0002038c915122e2e6448e406f85f62612035c4d30be9018e26c849480b74894333405983e60002024c1d11255010e1c692308063143c0c7402f8b7211ea016c10d12bd004e6c68c7f09be2522004c595151d001e190891c8003001c004802f0b5a0004009831904d6117479f841100d641a417280f88027001c0008009005e095c87984788003001c004802f00021944376824701120594009913500b6126c031802301b60f9c04b8f3f000a00fc22281df1daa160c0168c9e800300bc2d68007001200c400085bd07e21224135831904aa183479f841100d6003c0779069058614248af40318062001c01780090cbe03e402490cb0c1e0c5a018c02f000e002406c804311ca034c003802f0012036402188e511da0bf432f88d911de07ac02490cb0c1e48c42c4838d108e44fc46e88190026239c674845b101a096454a83d9014627c42c8402f800e0024017819d006e00c412b80f8806300c4017800701720022018c007001200bc01b8031000203e2018c007001200bc01b80f9005e001c00482dd0dc600dc0ce8247008607849d591570e120784371856b0e9e4aec2a2402f80b203bc18c8375005e00c41f8848900de01c41a4800f022a30d2038c109018d01be02c8319000e00c422e841106a60c1c0778375005e002400982f1011a0d542ea939102e900c602c8353000e091c004802f00de00c40388023014e0d24229830701860d542ee80ef002212a2053c6ed02ca44d424d806307ce036c0028097088a271c56191d280e3016407c802f00de068402c80f7029501be01786ed00b2001c004801306ae03e202cc05911de2384474802f0a9a001c004821b00de01c46f3825b016204dc46e837f0bb2029c63e40b1800e01bc038825b1bce016447788e111d200bc2a680090436004c228808d11ba19941bf80a7826a0034409852d160a0892046c1ab029901be02c88ef11da2384474802f000e00c406185db00de023446f866514ae204c4f281d711b1023600380310186176c37680090436) (ReplayFast.packedGroup 6 0x356000845b013202ac139844f02be47b491940ab80020ffc1fe930c80db0004012807880a3234c1298904809b25fc5f98043928614dc4ee4035821a25f2012c001000e00bc123865f03ca0144068823d004a00d40d5806d0046010c717804d045a056c2668a47158600fc04583651c15010e00081e50cbe183c825913f008608fa036c001047a113425281412582056c055808b01a900d60178051048e001c068802501c603a4113806d103200d2036c001047a079432f8247089a12941d281411c5e056c0558147058603542bd808b09a60e242e3860300064c62012c001000e00bc028824701a208f411381e5073e03640d58fa700da008c03e8ac3004a168404a80db082608dc5ab406d800207941238fa7035603a411e90b10cbe05ac6ad806d074a050408a812502fa38bc055813904b60a7410681e305860354459832307750366000802f00a2091c00380d101d242c411381e52782045412d8927125224841ad8f6c81a300040f2817b20e9024e11e8a2a80a300040f280070cbe01443768711012616140d58039007e2b0c358862f2552183c0f68f3e80a3001c02880930162030a049c91b000e036409e881901261992031cf5500c62522028c00103ca001c01782471b6a014444c8ae280a3001c0008aff000205ec028909f0002014c0e74007800e03440d6802e82c72a340cc8176826310fc49840d1800e0344098414b919e096c4954131882a00ba08fc25b1189038e00081e50132080c43140d18002038c0c380d1000e00bc12386610246131408f41238e5a000208fc9170cca202c572881313ca2c142a6811f12c2250c66e895306fe32945b28a230261047e332880d101628e44098b0512123da44a58959127615542a683cf045d038e06889f700010346003802f01c60344074c92f04b6234a068c02f000e038c11390b101a203a408a825b0bb624aa08ac8c111961bdc46240e984de1992068c001005e0794123809916ee47c40da9077057a4e6c07485cb0246008c321811f01a103a600081d5005d038e00081e5005e091c07480e3018a0452074c665101628e41704077898a00d69e18b4a800f246c000800701d201dc31d8035012e24740a1c66510162b9452b84a3129900d6074800700ee2474000863b021242a40178003006903a60008077000e1bb4017824701d23b8c03c81650046025c0838c9f066a0a7486082c30de6112c5c48626820f00040ec81df010e17040a19411255103a6003802f048e038600087110dda059489a80870afe13e42e090c10c69021e29a83d680ef000403b8086816b189c52b85251289029e332880d10262a544f28192810f00040608007005e091c7288ad305860a7486084f908964aa42878bd480ef030400380a3002e18ec26285ed006a26144bf894312a6137c59e40358cca203453390431219001e003803500e7049c01740358002001c060891d0002245c03c84c5005e49bc48780351216189c10e8d5080b7028c60f4007923a016c00380b1012e029c332400780b642a4003866480b7244c48e80010182000417e8017098a19944068a67053200045bb829d0146354a02bc8cb04a623f2017c02f1235015600081ab0b0a226422c80568077115428a84d518b219a2017c03b005e012c02d805d037a000401d805b005e0174306865b227e06ac02a858500e6226401f809b016a1b8483080870c9211fc24185c506ce14ec03b85b1278902d601781890095017602c80010be604ec68f82850dc2278a017c05d005d01f61cf90ab16490176000805d00b600ec0d58899007e026c03e8b5317b2099203ec0010076016c44c81ab007e026c03980550be6347c22d90d3073e2c9202ec00108b200ec02d858500e606ac44c8057807e026c27f848306ce000485980e900fe005431f843d016a51740a294f480ab016c039803b03d6041c02e814b00fa046c07080550be619a44068a67208624cc2f288c480ab00ec039805b00ba052c03e81eb020e046c07086ed0b0a168c35b805700aa057405691bd02fe141c33486030b91046e46a85e512850386000819b15860adc0d585c103d6008c0a1407d80ba19a44068a670ba20174334880d14860bf42fc927718de01644868447121d0176000803b00e6016c0d5858511320174860803f0136116c0a5854300fa41840b1848306ce42cc07086531c2a1ada03ec03b00e6016c0f5805d020e19a44068a6700fa17cc6c6811a820f00ec02d80730296041a0cdc5850b4647540d7414b800207ac2c2865b0dc60a0c0ba81e8820f066c083814b0076016c0838667033616142f985a3069a4c942f68cb312a60a7c4a240ad8002097c05682db0661041e333880d14ce016c039803b033607ac01181070be2354c269829d028649da083c19b007601cc02d82fd0b0a17cc2d1834d23aa06bc08341ed828a153a056c0010cbe16142d190c1166a0d94193860f015a3cfa061c1eb0046104c06141078cce2034533891d121a49dc4018106835f16142d181ab0dda1adc29c815d035e0a5c01f410780b2199c4068a430982041c23a41eb8002347c0b6879722222b0a0f4c17f00aa1b0c3c7887a8337000402d803b113243040d5803f0136116c416860b0b0a01cc0f5865b03361b8c14185f102fe44dc26986c303d211fa0f5c0010076016c02e8899218206ac01f809b08b6)) (q (ReplayFast.packedGroup 6 0x169449440338002000c3668921129223dc5d78032806b000400f80030d9a00ac332880d1016299c4e180a30bea2e8496e8b69124d00ae00080030d9a24844a488f723c2202c51c87611289007e00080030d9a0e5c0c381570012007c25e802f00560bec1c9402b805617d2017d1670ba634e2015c823103a2a3451c85bb0dee152200fc0030cca20340488665101a202c51c881313ca299c54685490bea13bc69c924926d2151a004c92112a6252c4a480b1128a2534332851b039a203440588150c4e4d5451c86bd060a0b242df85568007000400383150002007c4c58007254a2544001827505e6079c155821301160d940408b7b0bfa04247058097001204444d1805102f1007e000800304ea001c17981e70556084c045836501022dec95282fd0bfa042470580970012007c0b286ed1346112c987831d07a610240a184d312c2254c771866a803f19944068a8d00c500260008003000e0aac0f38b7b04ea0bcc109808b06ca17f4705803d042202cc349845f0ca60c2400082ab06c1000e0008007254a0bf400f802b062a000c4c588d30206014412989a323f6257c8b986590c4e202c51c8ae508420022001c001000e00ac18a801f254a0aac00180231032015c4d1881101c6295c083400380020164003802b003e4a9417e8079027a268c8548665101a2a5453380030bea00d406c402b8002001c9528017005625f44a085df005e33a2015c001000e0aac00b92a504ea2b4c0158057070207440aa80a318fe208c40e882715d21af402180bb22d224ec64c941a8177177c31b893480af1994061880c803f000400392a5003e015c4be810301762504889802f805e203205dc001000e4a944a8831513160bf403c821b027a268c8fd895f22e6260c1f780bb15be189a02bc001000e007c18a92a504ea0aac02b80231032199c406880b148628e406181650dda204419882c3020e05c452b80d39f122512061ca67152a0bf405b406394ae018c4a940b780b2074c2fa91db22ce4c8c0858bb9054d015e0008007003e4a9417e8079027a268c85480590cce203454a8a67014617d47908035a2ce4d5c211401f8002001c95282750556005c569802b003e19a44be8941101a177c017ca950ddd00ae00081e105560b5c3718b12803f001c0aa8669101a299c00f81d10be9007e334880d14ce2a540e980a30bea01a48b3851d0b21001e02c8001005e00ac05b80d3000e00d44cb90b1023e03a432e804b00ae030c04b813b003e18340dc913f10460de4574822909ea3a62061c007005e00ac05b80d3009603940744057800200bc01580b701a6047c01a8997018a079407480070096091c6ad8d7f024a0a7402b87f710462ba406180f701b5030e000865d03ca030a06dc001005e00ac05b8247000e265c858865d03ca012c0a5876b0bb6027c7ab88ca80af000405b802f048e00d40158997018a356c0f28d7f024a0a740698007009603a402b811e81a70004017802b016e265c01a8007026a172c8f88b7716ae008c0b790770c920af498684cd0b420ac205bc001006a2cac017824702da1df401580070096048c56e834b141626642f99111069a0a7405b84df0d42208c6828ea8816f00ac8db802e806b00bc015803501d2001c0258003016e034c40c80f081a70004017802b006a02dc08f80070006265c32e81e501d2012c12381972152006c061c141074a0bbc71740b7800200bc01a802b021900d60178035005602dc06a834b000e012c0728001006a02dc017802b0696028c06180d50132116c24d90d308fe12045b384d3069a0a7435088230fae488c2c88990818700bc015834b000e012c1328163104502de000802f005600d41a58007009604a40518aa304ca037c40e407790462a3406784dc806b000401a81e502d202dc00380d300ed02de0038119006b02dc003804b0186034c2628665101a290c9e1803481a71e4400040c38002001c05b802b08b647c45bb829d234e41dc98683730672060c262824f01b22f5c4be40b792360004003804b154617b403d824f183d02c64a685d31295015e26f8310805700bc0158127000200ac00381a500ae034c05b80b1018603fa069c0570056001c0178133024d015e48d800100ae00ac003804b005e034c03c80e31032295a069c00700ae05d4003804b005642a40724057800200ac003812d00f204dc000802b000e04b403c8819005e012c02b84d90cca01864068a670be900ae00080170056001c03080c100ef01dc48d40cd81a61992015c0011656001c066891b0002001c0518017098a036c025802b0cc9048614e80d8823f047c490410d83aa265a071d2cb1189036e15a800081b326d433240d588660772012c1b70361001e0178025000e06b2039c00102ca4ec401f8a27012a291a029c6ed00a6112c2fe862e80a700040d593b1262644dc322913a800f001c0128072800f001c017824700a601b600086ed03c2394456990c108961004a208f3f028e4aa2021c04312fd014e003806d00a607ac48d80a301aa17d40e887b322cd035641187d70c25014e0008025000e07ac036891b03c2014c06a86330c063cfc22d80d9123a000405180e306c64c3426984fd01b617d2071c001013242cc6a4918300fe0a743808d5301b72bcc26140d98002028c0ac8099218209cc67082c3027e048426993191239) (ReplayFast.packedGroup 6 0xd4073895312fe299c54a80a308ca154a01ac0070016000c4cb8669101a202c51c8a67152a028c790803b006a014451c89970bc2230445e804d118d00ee0518a390006265c053803b00a324a447f8959009b0efc0d4403b9386000c4cb804d007628e447c85550ad2135a026c03b11e50116003800b0012000c01790a9008a1f044bf4045a15219944068a670bea42a4332880d152a202c51c881313ca2a3405180a709de220c494804512f1011e4ad80458992151a021c0a30be100d646285e1129500be01a8000803f002400f8819005e010c05180cc808700bc004801f1032000c332880d14ce00f44cb85f509b225dc020c00309b2249c47e82c7068500be004801f1032014400080070d26002400f881900061164332880d10162a545338a39007a01ac986834d1d62028c263850f1aea164c24c401f8012000c0038397003e25fc07388d5078224c41138977101a204c40a83a7152a299c3dd87410d7a00bc00584d912c209f41658457029e054c20680a4805f25dc1d392ff12a639d4260844316ea1c0c3ce8172803f00240178003003e265c1cb80410b5a0d0c334880b14722b942be86a9013a0dea020c003132e10c4406880b102a299c51c8ae50d7a0d0c2be86a906f60e0c6c684d904b2115c022401f8002001c01e801f006b197c11e8034803f000c8548a57003d00f60008263000e079c9e0402f80060024003800b005e265c0518f210cd220344058a9514ce270c63f916725ba00ec2f0818d118900ee02c8c7f02164d5c7b182a6805f00040038263005e42a400d865f006b0504019c2e514f500be003800b00a1009608a88c6803f1994406880b1472204c4f28a671242252c08f8949129a163c1d3803500e9002e00086930132116424f9395090213fc27e835f07b900260018007003e0024497897d1316002c01289410bbe19944058a3913862b94331802f0696280c4829079018500be00081e702d2254422a804d12be149491540258016002405b897c80170004004898b12fa000c497801f04f2001c4ba800b1282177c3e782c314060b1c38a8040801700244ba898b12fa007c001802f0696280c12640098002007c00381e7001205a4005802512fe250c4a985df14ad0096000800703ce05a4001802500ae02ec06a89ce804b0094332880b1472295c000800703ce05a4001802b924223dc16380d2804b000400381e702d201340a1400b8002001c0f3800902d2007c01084a5089a0f241a680250016254c26f86f512c10096000844d094a00841e4834d004a198400381e702d2000c05884df1d52290c406803c8017000400381e702d2009433081870006199440688131016205c4f28a390dfa3d54490894b11ee25343318251008d0026000801f04f2001c0f38009001625fc4bb894309b2177c1888a57053a3c544a9400b8056002400f8003001600cc06a8381017600ec03440338012007c01580910017000413c8003000e079c78a9377099e0a7400580d507021364637400b800e1994188880b09b2002c51c852506f500ae0048003073e007c003804d00ae00ac52b804312a500ae0008057000e013422d8b77053a3f3406c80ab0cca0c442f9881309b218bc4f2860313b10026000801f00061b34004802b12a604c440d805e8057000c1cb802b006601bc2e980930a2a028c86d87b1105e027604e83828127249c4ab88fd1eaa149441782f880df24a44b78515039100ae52b802a8013000400f80030d9a0e5c0c38007043601340048a571eaa12f43d8882f00de17b42be85250b2a0eda00fc0010006001c0f3801f125e25f44c580930a9a05a44a880b712822db42ef8665101a202c54a8a39175647ec10b924b081502de000898b0006198401285e91406260c1bc847c8127262c001892f12ea024c4a08ce9101628e44e1858f016e0d2c5018905206a030e1f1870a816f024c4a085df1316001c10d804d0081024e00080030d9a2544017834b0cd20544405402f8002000c3668007009a260c0978bbe803f0004001800703ce007c0b4802f012602dc29b897f0262075c4a140b78002001c05181e702d2000c05b81dd01aa19a4790880d10160a8c5338a3915ca17d405d84ef01ea030c2ef849912b214bc2298a9a818728e447a893506d2155431640bb8cfe252a05bc001000e028c0f3816900061994406880b152a299c51c8ae50167029c5b18929127625642b484531f2e135a053c5931295024e0008007003e09e40108025094a11342f48c4107920ce42e080799b0a0b02017c001000e079c00f81690cc2015c332880d152a013401781d2809b000413c871521ce08f4116402f8146029a00fc003003e00bc03c804d012203540e8806180c219a2048c665101a202c54a8a67138602dc2fa8b6925b901e600082790006001c0f38f15053a028c031c0d901aa3c82017c01f000e00bc0288057800209e400381e7098a1c540bd809280a319944068a670bea3dec8b34043898a1994406880b1472204c4f28a671242252c4998949129a4de481d858f14e600d63f3828c805f0004349809908b62ddc7e684fd090600541b180f2803f000400186cd003e00bc97f813100c2017a017c001003e09e401080030d9a001c34981e7006a00cc051802f01fa40e414e91db1e4220740cf8a390c6e0e0a017c02f0bea208c546803d8496))) (q (q (ReplayFast.packedGroup 6 0xf40018023001a046c46a82271286199c012801d14ae254c4b0925b008e261200ec025001a0024003801d130a06ac00a401d80020094001800703ce002401e8023001a046c113866710162b9440989e5128601144a9854d12c24afc6528241003900960008003000e079c004803d0046003408d82270cce20345338977004a16140d5807d0be6363400c40258002008c00689430006001c0f38009007a046c113866711aa261492d8960801b0004011800703ce002401e8003001a025c0d580250066011c4cb8669101a202c51c804d002b1a4c00c85c108be382c1ae8014804b0004004800703ce00f4011800d012e16140d5800300fa17cc2fe801905e610741238041051d0036000800703ce002401e8003001a00940218033132e199c4058a39008e295c0154047800216146bf809917b100ce000858503ce098c20e865f1f4e17f4019831a8087000400480250b0a35fc0068023000e079c01e800300fa17cc2fe82f3083a091c02085f0804b0004006800703ce002401e8003004a265c33388131016279451c84490a4a4b52012c001004a003401180090406050a012c001001a008c00381e7001200f40018043132e199c012880a8087000400380c5083a17f40a18b77053a07042698310801b0004011800703ce002401e80030d2600342c28d7f0032382c03e80450b82117c8ea8015020206ea00cc0010d262b0c15983b2801b0004011800703ce002401e800d008a000c332880d10162b9451c881313ca299c2a68049008633b48fc92b50886096c00c895b008e114c2ca401980325072021c665101a204c4f28a6710160b24023811704b6010a023ca3912b606a44a6404385921994406881313ca299c0218443003224d4a0e92ad048214c2021c933128a365c56d400d80061994405800d004b28e42a4844923020b1c8ec400d8002008c00381e7001200f4001821b083a0f7c2fe800d0086009412d8665101628e440989e5151a02e405486f7008d010e000841d018a2ddc27e81c0801b000c49188b3123e0034495403d800209e40b68aec804700040048003000e0aa42e5803d094a1134011804f008623544988953130a115465f810e808700040038009007a1294226804f0046007c2e582a900860142027c001003e0aa40f3858503564b046ad8fcd007e02540278407213e015c02f8a27265e192403f405f800216146ad8fcd227618fc997405780023f346c440438006265c77a805700be19a4406880b14ce28e4021405f9dea0b1c95385db1179015e46285db12990146000802300120aa40018007003e265c2e58667101a202c51c804d9eaa00aa021c66307c6135a011c001000e00242e582a9000601440118cdd130a23544988377021d008e0008007001200f400f80510d26113425282a90006265c2e581e7008619a4406880b009a299c51c8ef50886015c676903f0c06143c39580231586161c31980f301f6078c0df829a80a3161401140438002001c004803d0d26113425282a90006007c4cb85cb03ce199c406880b102e299c51c86fd009a0144221805719da010c81f4057858e006447c40518002002415485cb000e007c01e84a5089a000c4cb8667009a20345218a67124616e447983bf08a60baa026c001102e1bf44058a39000e1a4c00189970012079c49088f7058e0be467680438a1e180c3958ac30c66072c07d830b053a213a01ec00100120aa40018007003e265c2e58035007a273c4a9403d8002001c0018009006a0aa400f89970b9619a4406880b14723d542b8403580021a4c1cf801f0552079c011864d0b0e3974079807f265e35247e694c70ce20bb2011c0010d26356c6bf8fcd076600fa00fc001018a356c20e4009803e008c001897d001203a4469812f1de5008e0008003003e25f400480e911a63bcc4058ae51472262c04c8035004600f424d80450086000413180d7013e212c4af403d803e000c4be800901d2234c779880b1472262c4ba803d140640d44af40358006007c4be800901d2234c779880b1472262c003800b006a00ec021ca031f12257a01ac0070016000c00f897d001203a44698ef3101628e44c5897514be280c01781f6803f002400180351032010c4cb8667101a2a5400f81d3003e002401a80431032000c4cb8667101a299c2fa88190006265c333880b138628e44068a67152a028c6a9810b014e13bc026892911fe1264163857501ea395c38b404d9032000c4cb902c803f00040018009006a206402189970cce2034533801f00d6116c93f404581920002021c009006a2064001803d0cca203454a81d30cca20344058ae51472299c54a80a3016500d60048003006a01144cb804d00a2039c4a984df00850146001899700c2265c26f8b5b118a252c47b89451de60b1c7d8404d8012000c022801f009a000404c8009000601144cb801f089a129400381e703023e4c0289061210a18cc31c80a31e7e15cc2af81a301da3524161814880a3000404c84a503ce076c93f8b8f1f9a190c32481c2809b265c218880d14ce01ac0444045806a007c0048007005e42a401d804514ae254a022d0a90006011452b8665062202d4490894b129a2034409880b05920a8c4f28a3900e9011685484df16b6138408f81a7129900ee00091f116ee06d415980be806b00240018007001601144cb8669101a) (ReplayFast.packedGroup 6 0xfc417880ef000610440058045008200441f6835318023cd2008c001006e126c01a803b00ee0d5414e80510bc61404242800f069a4b42005c037000203bc02683f1081e002c26c851500220fb42558d188023000401b840f00161364020800308220bc4002802f06aa17d42f18c9c8017000401b8041009a103c001841101de0fc4178800508b2002c34980a306aa0d4c2f1801107da2fbc3b04011810a062a001c001006e116c001804500c2003c26981c4800700dc000801d009a03bc00280410006013c24e829d0a1212ac8af4005800200141a98011006e0004025834909be115c007820f18fe00da008c001000a004400680f8802300dc0008005001e012c003c067081d00160008037000a001c1a48009801e033a003c03700020104002800901de0c1c0098411001e0044627840f0342071c1aa4005800200dc00480ef060e0d4c02080050692114c00383f10022008c010835507de00b420885dd1336283c3f0852f1486299c80e8443004d00b6016803c8047000401b80ef093a402a010c001006e00240208693000a001c1f8800f01de00440108023007e0b0c1718ced010e20bc22f818e807f0144349804901d601a401f4023889a17f427c836b004601e43394021800203bc2078083053a015a003c001000a010400480ef060e01fc208805f001e000401283530692114c34980570322103a002c001006e01043498353001203bc18384590026104402f800f000a0d544cd87e113ca20cc003400586da0084002405f800200440774057800200dc016834909ce2dbc98c400980020d4c07780090a4a115c047400980020d4c18382f101de018c1a4801100ca10442eb805f00ae14bc296800880bf01c402f8be480131bc400080370692114c1f7800f0f3201c42fa8823104a341433e800917ed01c601b84ef09e207ea032c001060e0104031800f06a60bc41a480ef00222b841aa8065029a17a42cd85350672281416040658002152a031c00101de01041a9800105e201140058065081d017e297852d0de1015e000803701de0044626404d80c6010600080f8806f00041ba40318ad21c5a011c5871abd001622c80048043010403d8ac300e1004e010808b14362b0c020805e800b0014241400987a2032a003c031199d001627e84ff00be008c01f400380ee021402b845b05163faa000c003000e00b40048691006e001401e89970026013437084b9108219044c1895f00020232026c013000e00b4002803d001200dc026809113050136004804b0026257c22b89750a22000c003802d000a00f44698037132e176c43889410b9604aa009c007005a001401e80090d22000c00986e1097221043208001012e024a000c4a5089a00046ad8ac300a205842c181130099024e00486a5000e004c0068cdd006e000c0168005007a265c20c4013800e002401b8003005a001401e899700961a94334880d00263d542d44013800e00b4002803d001200dc00980919af60a0a009c0050006001c0048037005a00f44cb86690096004c800895a802700142e58007005a00f404b8003001200dc4cb866910162b9402580910026232c4ab85771271004e004804b000e00dc001802d000a00f44cb86690b96025c40a86bd1026279440687bb14ce1a4426c8d8d07d631c414e804d01ba16ac49183e10025024647a877f11f90006104800081170eac0004089883a0002042c23d0001006e00d800080b301644f9407f8182000203dcc5b000101de5bb800080eb022c00040719ee20002037cd1f0001005e00b800080d74ea40004069a5320002031d2a50001018693f800080bf478c0004057a1d60002028cfcd0001013e7df8000809b4cbc000404998ba0002021c25f0001010604d8000806b0264000403383ca0002016c1e7000100ae02c8084804b0aac000402382de0002010c16d0001007e1308000803b09e4000401984ea0002009c5b30c0e0472002c007001200dc3528003000a21040068cdd002625f41a581051305004e00486a5000e00140068cdd108200dc0018013132e18a2009c009000e00140068841009604a4262866514ae20347bd894a801b000425c86430dc21a440f3809924fe434c8429299285a3ff43658a76800b001c00480370096000c002834b005900160008003000e002401b804b0d4a079c051800d13fe007403d8cdd002600640ce881d048e265c0cf87b900420b7c06e8d6f0fe63f340028239213a06140ca8214803b00240518003000e00dc025801d132e19a44068a671b1a059c89988ca803b0004001800703ce1b3421c829d00c500660ce80d50199003600480a30006001c01b804b001a00644cb80c680330004001800703ce1b3421c84c5024100360518077002500260008003000e079c004803d001a03a44c58019003e007401980a0803f000400c8009000e00742c28d7f00290076000800d1316001c0f38009007a234c001892f1306176c05e810e80330004006898b000e079c004803d000603a446989750032145400e89830b0a06ac00f894100fa179433685fd1016107451c8a03207d007e000800d0012001c0f3803d000603a400c898b003e028200ec5db00e10066000800703ce002401e8003006a006400e8585035601f200ec001000e079c004803d0006003407488d3006a25042f281b2801b000400381e70012)) (q (ReplayFast.packedGroup 4 0xd2400480010096002c001835300220ed40038001006e0d2400d84ef09e200041a48453040a03d43918013106234140158470800f00041a98003069200441aa83b508a60bc400780070822178c1fa40118002000c1a9800b0022005c00dc001006e0d24229805a802f000401b800306920d4c229804b09de13c411580f5002700041f880ef00621392008c001000a00bc07c400d903a28e441386bd006e00041a4840f09ce03bc1a98509010630ec81a400b806e00041a9800b05e2000c002801900da104400683550bc6028c30e400d803211349a688850602021a005c0370002002c00183b5081e012c07782f10692028c686400b8016000401b800500060d2420784e700960fb417e80ef0032005c00d83530a12114c02c84db15d22f74246808106f20104012806b1e81002e02180e1006e0004001800b076a0d54207803305e20d240028085220610442f19138801704f400240038006001402380050006002c025865b0c1a017489f8379000200dc20783530a1202bc6dc400b800200dc026840f07e2000c00281ab1a821614077800d07da002c586882f21b617cc037807c801b000c00288990b0a00cc32f845b0ca6002c0448542801700140018d4100a9001e002801f01a1000e00080370006012c0078041001a001a001c001009a) (q (ReplayFast.packedGroup 3 0x241f88007000a1614001834901de0d4c229800d09be149407c841b05f240fc5c683ed0586180c32f913f07f60de41ac400d8016001c00281ab002a0102005c0370002001c0018349000a103c273800f18fe208c574800b0cb6183489f837906a6142474c400b806e000400483f10006003c1a4840f09ce003463f4009801600243768005000e07ac0d5858500320594029860f1e7e01cc2fe86b10896382c2bf8365028a01d4523400b80121bb40028007006600e456186b702ba02b2004c001000a001c00183490012012c32d860d08aa44fc1a9850906f20cba004c001006e000c1a48029081d001e01b80010006) (ReplayFast.packedGroup 0 0x1000a002c2208001006e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h53 h58 h59 h64 h76 h107 h116 h120 h122 h126
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1295 u18 18) u58 58),(R u70 Z1947 70),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨Z421,Z3982,Z421,Z421⟩,Z1419,(R Z2167 u122 122),Z3105⟩,⟨⟨(R u6 Z644 6),Z4071,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1589,Z2366,Z3351⟩,⟨⟨(R Z947 u81 81),Z4155,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1763,Z2486,Z3620⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3875,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z1993 71),(R u120 Z2889 120)⟩,⟨⟨Z493,Z3998,Z493,Z493⟩,Z1494,(R u76 Z2265 76),(R Z3183 u58 58)⟩,⟨⟨Z682,Z4091,Z682,Z682⟩,Z1623,Z2392,Z3413⟩,⟨Z991,Z1806,Z2586,Z3696⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3908,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1372,Z2042,(R u121 Z2936 121)⟩,⟨⟨(R u76 Z564 76),Z4035,(R u76 Z564 76),(R u76 Z564 76)⟩,(R Z1533 u126 126),Z2311,Z3246⟩,⟨⟨(R u71 Z727 71),(R Z4111 u126 126),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u65 Z1679 65),Z2424,Z3512⟩,⟨(R u71 Z1146 71),Z1847,Z2638,Z3746⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3946,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1403,(R u121 Z2109 121),(R Z3050 u107 107)⟩,⟨⟨Z607,(R Z4053 u107 107),Z607,Z607⟩,Z1570,Z2337,(R u120 Z3298 120)⟩,⟨⟨(R u76 Z778 76),(R Z4131 u107 107),(R u76 Z778 76),(R u76 Z778 76)⟩,Z1722,Z2466,Z3578⟩,⟨(R u120 Z1207 120),(R u6 Z1909 6),Z2662,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1306,Z1952,(R u53 Z2820 53)⟩,⟨⟨(R u76 Z448 76),Z3986,(R u76 Z448 76),(R u76 Z448 76)⟩,Z1455,Z2185,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u6 Z651 6),(R Z4077 u29 29),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1601,(R Z2379 u126 126),Z3373⟩,⟨⟨(R (R Z972 u18 18) u19 19),Z4166,(R (R Z972 u18 18) u19 19),(R (R Z972 u18 18) u19 19)⟩,Z1775,(R u121 Z2528 121),Z3637⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3879,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1349,(R u71 Z2000 71),(R u120 Z2900 120)⟩,⟨⟨(R u76 Z503 76),Z4002,(R u76 Z503 76),(R u76 Z503 76)⟩,(R (R Z1505 u22 22) u29 29),(R u76 Z2269 76),Z3231⟩,⟨⟨(R u7 Z694 7),Z4095,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1629,Z2396,Z3425⟩,⟨(R Z1001 u116 116),(R Z1821 u44 44),(R Z2592 u122 122),Z3712⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3916,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1376,(R u120 Z2049 120),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z568 76),Z4039,(R u76 Z568 76),(R u76 Z568 76)⟩,Z1544,Z2324,Z3254⟩,⟨⟨Z735,Z4115,Z735,Z735⟩,(R u65 Z1685 65),(R Z2433 u107 107),Z3546⟩,⟨(R Z1158 u85 85),(R Z1851 u116 116),(R Z2642 u116 116),Z3758⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3954,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u76 Z1407 76),Z2126,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z613,Z4057,Z613,Z613⟩,Z1575,Z2342,(R u120 Z3308 120)⟩,⟨⟨Z882,Z4137,Z882,Z882⟩,Z1730,Z2470,Z3602⟩,⟨(R u121 Z1252 121),(R u6 Z1918 6),(R Z2670 u56 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3861,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1317 u122 122),(R u7 Z1967 7),(R u120 Z2839 120)⟩,⟨⟨Z454,Z3990,Z454,Z454⟩,(R Z1475 u85 85),(R (R Z2194 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨(R u70 Z667 70),(R Z4081 u29 29),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1613 u64 64),Z2383,Z3380⟩,⟨(R Z976 u19 19),(R Z1796 u107 107),(R (R Z2562 u49 49) u58 58),Z3654⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3883,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1359,Z2005,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u76 Z554 76),Z4010,(R u76 Z554 76),(R u76 Z554 76)⟩,Z1512,Z2281,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z704 7),Z4101,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1636,Z2404,Z3443⟩,⟨(R u70 Z1097 70),Z1826,(R (R Z2615 u49 49) u59 59),Z3718⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3924,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1382,Z2064,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z574 76),Z4045,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1561,Z2328,Z3259⟩,⟨⟨(R Z760 u12 12),(R Z4121 u126 126),(R Z760 u12 12),(R Z760 u12 12)⟩,Z1705,(R (R Z2456 u44 44) u64 64),Z3566⟩,⟨Z1191,(R (R Z1874 u5 5) u33 33),Z2646,Z3763⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3962,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u76 Z1411 76),(R (R Z2141 u44 44) u58 58),Z3088⟩,⟨⟨Z622,(R Z4063 u29 29),Z622,Z622⟩,Z1581,Z2348,Z3320⟩,⟨⟨(R Z892 u81 81),Z4141,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1741,Z2476,Z3609⟩,⟨(R Z1263 u81 81),(R u6 Z1924 6),(R u53 (R Z2721 u49 49) 53),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1321 u122 122),(R u7 Z1977 7),Z2850⟩,⟨⟨(R u76 Z463 76),Z3994,(R u76 Z463 76),(R u76 Z463 76)⟩,(R Z1479 u85 85),Z2261,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u70 Z674 70),(R Z4087 u29 29),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1618,Z2387,Z3386⟩,⟨Z980,Z1800,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3663⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3898,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1368,(R Z2034 u56 56),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u76 Z559 76),Z4014,(R u76 Z559 76),(R u76 Z559 76)⟩,(R Z1529 u126 126),Z2300,Z3241⟩,⟨⟨(R u71 Z720 71),Z4105,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1670 65),Z2412,Z3472⟩,⟨(R u70 Z1103 70),Z1832,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3733⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3936 u126 126),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1390,(R u121 Z2096 121),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z578 76),(R Z4049 u29 29),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1565,Z2332,Z3263⟩,⟨⟨(R u76 Z771 76),(R Z4125 u107 107),(R u76 Z771 76),(R u76 Z771 76)⟩,(R (R Z1716 u2 2) u33 33),(R (R Z2461 u44 44) u64 64),Z3572⟩,⟨(R u120 Z1198 120),Z1889,Z2655,Z3780⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3974,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u76 Z1415 76),Z2158,(R Z3101 u122 122)⟩,⟨⟨(R Z630 u69 69),(R Z4067 u107 107),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1585,Z2357,Z3335⟩,⟨⟨Z931,Z4147,Z931,Z931⟩,Z1746,Z2482,Z3614⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u70 Z1940 70),(R u53 Z2761 53),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1297,(R u70 Z1949 70),Z2806⟩,⟨⟨Z440,Z3983,Z440,Z440⟩,(R u76 Z1420 76),(R Z2168 u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u6 Z647 6),Z4074,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1590,Z2368,Z3352⟩,⟨⟨(R Z948 u81 81),(R Z4156 u126 126),(R Z948 u81 81),(R Z948 u81 81)⟩,(R (R Z1768 u3 3) u33 33),Z2487,Z3632⟩⟩,⟨⟨⟨Z190,Z3876,Z190,Z190⟩,(R (R (R Z1346 u19 19) u25 25) u59 59),(R u71 Z1994 71),(R u120 Z2893 120)⟩,⟨⟨(R (R (R Z495 u3 3) u9 9) u12 12),Z3999,(R (R (R Z495 u3 3) u9 9) u12 12),(R (R (R Z495 u3 3) u9 9) u12 12)⟩,Z1497,Z2266,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z686,(R Z4092 u107 107),Z686,Z686⟩,Z1626,Z2393,Z3415⟩,⟨Z998,Z1811,(R (R Z2588 u116 116) u122 122),Z3707⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3910,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1373,(R u120 Z2043 120),(R u121 Z2937 121)⟩,⟨⟨(R u76 Z565 76),Z4036,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1534,Z2315,Z3247⟩,⟨⟨(R u71 Z729 71),Z4112,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1681 65),(R Z2429 u107 107),Z3514⟩,⟨(R u71 Z1153 71),(R Z1848 u116 116),Z2639,Z3749⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3948,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u76 Z1404 76),Z2117,Z3052⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,Z1571,Z2339,(R u120 Z3299 120)⟩,⟨⟨Z781,Z4132,Z781,Z781⟩,Z1724,Z2467,Z3579⟩,⟨Z1210,(R u6 Z1912 6),Z2663,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3858,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1309,Z1958,Z2823⟩,⟨⟨(R u76 Z450 76),(R Z3987 u29 29),(R u76 Z450 76),(R u76 Z450 76)⟩,Z1458,Z2188,(R u57 Z3117 57)⟩,⟨⟨(R u6 Z653 6),(R Z4078 u29 29),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1609 u64 64),(R Z2380 u126 126),Z3375⟩,⟨⟨(R (R Z973 u18 18) u19 19),(R Z4167 u126 126),(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,Z1778,(R (R Z2537 u81 81) u117 117),Z3641⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3880,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1353,(R u71 Z2002 71),(R u120 Z2901 120)⟩,⟨⟨(R u76 Z506 76),Z4003,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1508,(R Z2270 u107 107),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4096,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1631,Z2398,Z3427⟩,⟨(R Z1002 u116 116),(R Z1823 u44 44),(R (R Z2593 u116 116) u122 122),Z3713⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3918,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1377,(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z569 76),Z4040,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1553,Z2325,Z3255⟩,⟨⟨Z739,Z4116,Z739,Z739⟩,Z1687,(R Z2434 u107 107),Z3550⟩,⟨Z1163,Z1852,(R Z2643 u116 116),Z3759⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3956,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1408,Z2135,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,Z1576,Z2343,Z3309⟩,⟨⟨Z884,(R Z4138 u126 126),Z884,Z884⟩,Z1731,Z2472,Z3603⟩,⟨(R u121 Z1255 121),(R u6 Z1920 6),(R Z2673 u56 56),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3862,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1318 u122 122),(R u7 Z1968 7),(R u120 Z2840 120)⟩,⟨⟨Z457,Z3991,Z457,Z457⟩,(R Z1476 u85 85),(R (R Z2195 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R u70 Z668 70),(R Z4082 u29 29),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1615,Z2384,Z3382⟩,⟨(R Z977 u18 18),(R Z1797 u107 107),(R (R (R Z2563 u18 18) u49 49) u58 58),Z3656⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3884,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1360,Z2011,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u76 Z555 76),(R Z4011 u126 126),(R u76 Z555 76),(R u76 Z555 76)⟩,Z1513,Z2287,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4102,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1637,Z2406,Z3445⟩,⟨(R u70 Z1099 70),Z1827,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3719⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3926,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1384,(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 Z575 76),(R Z4046 u126 126),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1562,Z2329,Z3260⟩,⟨⟨(R u76 Z766 76),Z4122,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1707,(R (R Z2458 u44 44) u64 64),Z3568⟩,⟨(R u120 Z1193 120),Z1879,Z2649,Z3775⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3964,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1412,(R Z2142 u58 58),Z3097⟩,⟨⟨Z625,Z4064,Z625,Z625⟩,Z1582,Z2351,Z3328⟩,⟨⟨(R Z894 u81 81),Z4144,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1742,Z2477,Z3610⟩,⟨Z1269,(R u6 Z1925 6),Z2753,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1322,(R u7 Z1978 7),(R Z2858 u117 117)⟩,⟨⟨Z466,(R Z3995 u107 107),Z466,Z466⟩,(R Z1480 u85 85),(R u76 Z2262 76),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u70 Z676 70),(R (R Z4088 u29 29) u126 126),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1620,Z2388,Z3388⟩,⟨Z982,Z1802,Z2573,Z3689⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3901,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1369,(R Z2035 u56 56),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z560 76),Z4032,(R u76 Z560 76),(R u76 Z560 76)⟩,(R Z1530 u126 126),Z2304,Z3243⟩,⟨⟨(R u71 Z721 71),Z4106,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1673 65),Z2416,Z3473⟩,⟨(R Z1105 u85 85),Z1836,Z2632,Z3735⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3938,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1393,(R u121 Z2098 121),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z579 76),Z4050,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1566,Z2333,(R u120 Z3295 120)⟩,⟨⟨(R u76 Z772 76),(R Z4126 u107 107),(R u76 Z772 76),(R u76 Z772 76)⟩,(R (R Z1718 u2 2) u33 33),Z2462,Z3574⟩,⟨Z1200,(R (R Z1901 u69 69) u117 117),Z2656,Z3782⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z3976 u126 126),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1416,Z2161,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z633,Z4068,Z633,Z633⟩,Z1586,Z2359,Z3337⟩,⟨⟨Z933,Z4150,Z933,Z933⟩,Z1751,Z2483,Z3615⟩,⟨(R (R Z1292 u25 25) u58 58),(R u70 Z1941 70),Z2770,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1300,(R u70 Z1950 70),(R u53 Z2817 53)⟩,⟨⟨(R (R (R Z442 u2 2) u9 9) u12 12),Z3984,(R (R (R Z442 u2 2) u9 9) u12 12),(R (R (R Z442 u2 2) u9 9) u12 12)⟩,(R u76 Z1421 76),(R Z2169 u122 122),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u6 Z648 6),(R Z4075 u126 126),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1593,(R Z2376 u126 126),Z3353⟩,⟨⟨(R Z950 u81 81),Z4157,(R Z950 u81 81),(R Z950 u81 81)⟩,(R (R Z1769 u3 3) u33 33),(R u121 Z2516 121),Z3633⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3877,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1347 u19 19) u59 59),(R u71 Z1997 71),(R u120 Z2895 120)⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u12 12),Z4000,(R (R (R Z496 u3 3) u9 9) u12 12),(R (R (R Z496 u3 3) u9 9) u12 12)⟩,Z1500,(R u76 Z2267 76),Z3211⟩,⟨⟨(R u7 Z688 7),Z4093,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1627,Z2394,Z3417⟩,⟨(R Z999 u116 116),Z1812,(R (R Z2589 u116 116) u122 122),Z3708⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3912 u29 29),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1374,(R u120 Z2045 120),(R u121 Z2938 121)⟩,⟨⟨(R u76 Z566 76),Z4037,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1540,Z2317,Z3252⟩,⟨⟨(R u71 Z730 71),(R Z4113 u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1682 65),(R Z2430 u107 107),Z3515⟩,⟨(R u71 Z1155 71),(R Z1849 u116 116),Z2640,Z3756⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3950,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1405,Z2122,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z610,Z4055,Z610,Z610⟩,Z1572,Z2340,Z3300⟩,⟨⟨(R u76 Z784 76),Z4133,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1725,Z2468,Z3582⟩,⟨(R u121 Z1246 121),(R u6 Z1914 6),Z2667,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1312,(R u7 Z1962 7),(R u120 Z2837 120)⟩,⟨⟨(R u76 Z451 76),(R Z3988 u29 29),(R u76 Z451 76),(R u76 Z451 76)⟩,Z1460,(R (R Z2191 u44 44) u59 59),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u70 Z661 70),(R Z4079 u29 29),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1610 u64 64),(R Z2381 u126 126),Z3376⟩,⟨(R (R Z974 u18 18) u19 19),Z1784,Z2541,Z3645⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3881,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1354,(R u71 Z2003 71),(R u120 Z2905 120)⟩,⟨⟨Z512,Z4004,Z512,Z512⟩,Z1509,Z2276,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4099,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1634,Z2399,Z3428⟩,⟨(R Z1003 u116 116),(R Z1824 u44 44),Z2594,Z3715⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3920 u107 107),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1379,(R u120 Z2054 120),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z570 76),Z4041,(R u76 Z570 76),(R u76 Z570 76)⟩,(R (R Z1555 u23 23) u29 29),Z2326,Z3257⟩,⟨⟨Z749,Z4117,Z749,Z749⟩,Z1693,Z2435,Z3563⟩,⟨(R (R (R Z1186 u22 22) u23 23) u56 56),(R u53 Z1860 53),(R Z2644 u116 116),Z3760⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3958,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u76 Z1409 76),(R (R Z2138 u44 44) u58 58),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z618,(R Z4061 u126 126),Z618,Z618⟩,Z1578,Z2345,(R u120 Z3310 120)⟩,⟨⟨Z886,Z4139,Z886,Z886⟩,Z1733,Z2473,Z3606⟩,⟨(R u121 Z1258 121),(R u6 Z1921 6),(R u53 Z2703 53),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1319 u122 122),(R u7 Z1974 7),(R u120 Z2841 120)⟩,⟨⟨(R u76 Z459 76),Z3992,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1477,(R Z2196 u59 59),(R (R Z3155 u117 117) u126 126)⟩,⟨⟨(R u70 Z670 70),(R Z4083 u29 29),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1616,Z2385,Z3384⟩,⟨Z978,(R Z1798 u107 107),(R (R Z2564 u18 18) u49 49),Z3658⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3885,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1362,Z2016,(R u120 Z2909 120)⟩,⟨⟨(R u76 Z556 76),(R Z4012 u126 126),(R u76 Z556 76),(R u76 Z556 76)⟩,Z1518,Z2297,(R Z3237 u59 59)⟩,⟨⟨(R u71 Z714 71),(R Z4103 u107 107),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1638,Z2410,Z3446⟩,⟨(R u70 Z1100 70),Z1829,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3721⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3928,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1386,(R u57 Z2070 57),(R u121 Z3026 121)⟩,⟨⟨(R u76 Z576 76),Z4047,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1563,Z2330,Z3261⟩,⟨⟨Z768,(R Z4123 u107 107),Z768,Z768⟩,Z1710,(R Z2459 u64 64),Z3569⟩,⟨Z1194,Z1880,Z2650,Z3776⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3966,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u76 Z1413 76),(R (R Z2143 u44 44) u58 58),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R Z627 u69 69),Z4065,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1583,Z2353,Z3331⟩,⟨⟨(R Z896 u81 81),(R Z4145 u126 126),(R Z896 u81 81),(R Z896 u81 81)⟩,Z1743,Z2479,Z3611⟩,⟨Z1281,(R u70 Z1935 70),(R u53 Z2758 53),Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z3873,(R (R (R Z162 u2 2) u3 3) u12 12),(R (R (R Z162 u2 2) u3 3) u12 12)⟩,Z1328,(R u71 Z1988 71),(R u120 Z2887 120)⟩,⟨⟨Z472,(R Z3996 u107 107),Z472,Z472⟩,Z1481,Z2263,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z677 70),(R Z4089 u29 29),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1621,Z2389,Z3390⟩,⟨Z985,Z1803,Z2574,Z3690⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3902,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1370,Z2038,(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z562 76),Z4033,(R u76 Z562 76),(R u76 Z562 76)⟩,(R Z1531 u126 126),Z2305,Z3244⟩,⟨⟨(R u71 Z723 71),Z4107,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1675 65),Z2418,Z3509⟩,⟨(R u71 Z1142 71),Z1838,Z2633,Z3737⟩⟩,⟨⟨⟨Z315,Z3941,Z315,Z315⟩,(R Z1400 u12 12),(R u121 Z2100 121),(R u121 Z3038 121)⟩,⟨⟨Z580,Z4051,Z580,Z580⟩,Z1567,Z2334,Z3296⟩,⟨⟨Z775,(R Z4129 u107 107),Z775,Z775⟩,Z1720,Z2463,Z3575⟩,⟨(R u120 Z1202 120),(R (R Z1902 u69 69) u117 117),Z2657,Z3783⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3978,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u76 Z1417 76),(R Z2164 u122 122),(R Z3103 u116 116)⟩,⟨⟨(R u6 Z638 6),Z4069,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1587,Z2360,Z3339⟩,⟨⟨Z942,(R Z4151 u126 126),Z942,Z942⟩,Z1752,Z2484,Z3616⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u70 Z1944 70),(R u120 Z2791 120),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1301,(R u70 Z1951 70),(R u53 Z2818 53)⟩,⟨⟨(R (R (R Z443 u2 2) u9 9) u12 12),Z3985,(R (R (R Z443 u2 2) u9 9) u12 12),(R (R (R Z443 u2 2) u9 9) u12 12)⟩,Z1423,Z2183,(R u57 Z3111 57)⟩,⟨⟨(R u6 Z650 6),Z4076,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1599,(R Z2378 u126 126),Z3372⟩,⟨⟨Z951,(R Z4165 u126 126),Z951,Z951⟩,Z1773,(R u121 Z2522 121),Z3635⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3878,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R (R Z1348 u19 19) u25 25) u59 59),(R u71 Z1999 71),(R u120 Z2899 120)⟩,⟨⟨(R u76 Z501 76),Z4001,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1502 u22 22) u29 29),(R u76 Z2268 76),Z3225⟩,⟨⟨(R u7 Z691 7),Z4094,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1628,Z2395,Z3424⟩,⟨(R Z1000 u116 116),(R Z1820 u44 44),(R (R Z2591 u116 116) u122 122),Z3710⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3914,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1375,Z2048,(R u121 Z2939 121)⟩,⟨⟨(R u76 Z567 76),(R Z4038 u107 107),(R u76 Z567 76),(R u76 Z567 76)⟩,Z1541,Z2323,Z3253⟩,⟨⟨(R u71 Z732 71),Z4114,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1684 65),(R Z2431 u107 107),Z3545⟩,⟨(R u71 Z1156 71),(R Z1850 u116 116),(R Z2641 u116 116),Z3757⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3952 u29 29),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1406,Z2124,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,Z1573,Z2341,(R u120 Z3307 120)⟩,⟨⟨Z789,Z4134,Z789,Z789⟩,Z1727,Z2469,Z3598⟩,⟨(R u121 Z1249 121),(R u6 Z1915 6),(R Z2668 u56 56),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3860,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1316,(R u7 Z1965 7),(R u120 Z2838 120)⟩,⟨⟨Z453,Z3989,Z453,Z453⟩,Z1466,(R (R Z2193 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨(R u70 Z664 70),(R (R Z4080 u29 29) u107 107),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1612 u64 64),Z2382,Z3378⟩,⟨(R (R Z975 u18 18) u19 19),(R Z1794 u107 107),Z2553,Z3652⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3882,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1356,(R u71 Z2004 71),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R Z526 u107 107),Z4009,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1510,Z2278,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z4100 u126 126),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1635,Z2401,Z3441⟩,⟨(R u70 Z1095 70),(R Z1825 u44 44),Z2600,Z3716⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3922,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1380,Z2059,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z572 76),Z4042,(R u76 Z572 76),(R u76 Z572 76)⟩,(R (R Z1558 u23 23) u29 29),Z2327,Z3258⟩,⟨⟨Z755,Z4120,Z755,Z755⟩,Z1704,Z2437,Z3564⟩,⟨(R (R (R Z1187 u22 22) u23 23) u56 56),(R u53 Z1866 53),(R Z2645 u116 116),Z3762⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3960 u107 107),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1410,(R (R Z2140 u44 44) u58 58),Z3085⟩,⟨⟨Z619,Z4062,Z619,Z619⟩,Z1579,Z2346,(R Z3313 u126 126)⟩,⟨⟨Z889,Z4140,Z889,Z889⟩,Z1736,Z2475,Z3608⟩,⟨(R u121 Z1261 121),(R u6 Z1923 6),(R u53 (R u21 Z2704 21) 53),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1320 u122 122),(R u7 Z1976 7),Z2849⟩,⟨⟨(R u76 Z460 76),Z3993,(R u76 Z460 76),(R u76 Z460 76)⟩,(R Z1478 u85 85),Z2260,Z3178⟩,⟨⟨(R u70 Z673 70),(R Z4084 u29 29),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1617,Z2386,Z3385⟩,⟨Z979,Z1799,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3660⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3886,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1365,Z2022,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u76 Z557 76),Z4013,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1519,Z2299,Z3240⟩,⟨⟨(R u71 Z717 71),Z4104,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1639,Z2411,Z3469⟩,⟨(R u70 Z1102 70),Z1830,(R (R Z2619 u19 19) u59 59),Z3722⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3934,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1388,(R u57 Z2076 57),(R u121 Z3027 121)⟩,⟨⟨(R u76 Z577 76),Z4048,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1564,Z2331,Z3262⟩,⟨⟨Z769,(R Z4124 u107 107),Z769,Z769⟩,(R (R Z1715 u2 2) u33 33),(R (R Z2460 u44 44) u64 64),Z3570⟩,⟨(R u120 Z1196 120),Z1883,Z2651,Z3778⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3968,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1414,Z2154,(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R Z628 u69 69),Z4066,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1584,Z2356,Z3333⟩,⟨⟨Z929,Z4146,Z929,Z929⟩,Z1744,Z2480,Z3613⟩,⟨(R (R Z1290 u18 18) u25 25),(R u70 Z1938 70),(R u53 Z2759 53),Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),Z3874,(R (R (R Z163 u2 2) u3 3) u12 12),(R (R (R Z163 u2 2) u3 3) u12 12)⟩,(R (R (R Z1344 u19 19) u25 25) u59 59),(R u71 Z1991 71),(R u120 Z2888 120)⟩,⟨⟨Z474,Z3997,Z474,Z474⟩,Z1493,(R u76 Z2264 76),(R Z3182 u64 64)⟩,⟨⟨(R u70 Z679 70),Z4090,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1622,Z2390,Z3412⟩,⟨Z988,Z1805,Z2577,Z3692⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3906,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1371,(R u120 Z2040 120),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z563 76),(R Z4034 u29 29),(R u76 Z563 76),(R u76 Z563 76)⟩,(R Z1532 u126 126),Z2306,Z3245⟩,⟨⟨(R u71 Z726 71),Z4110,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1676 65),Z2422,Z3510⟩,⟨(R u71 Z1144 71),(R Z1846 u116 116),Z2636,Z3739⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3942,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1402,(R u121 Z2107 121),(R u121 Z3040 121)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4052,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1569,Z2335,Z3297⟩,⟨⟨(R u76 Z777 76),(R (R Z4130 u107 107) u126 126),(R u76 Z777 76),(R u76 Z777 76)⟩,Z1721,Z2464,Z3577⟩,⟨(R u120 Z1204 120),Z1905,Z2661,Z3784⟩⟩,⟨⟨⟨Z417,Z3981,Z417,Z417⟩,(R u76 Z1418 76),(R Z2166 u122 122),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u6 Z641 6),Z4070,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1588,Z2362,Z3341⟩,⟨⟨(R Z945 u81 81),Z4152,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1754,Z2485,Z3619⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),(R u70 Z1946 70),(R u120 Z2792 120),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
