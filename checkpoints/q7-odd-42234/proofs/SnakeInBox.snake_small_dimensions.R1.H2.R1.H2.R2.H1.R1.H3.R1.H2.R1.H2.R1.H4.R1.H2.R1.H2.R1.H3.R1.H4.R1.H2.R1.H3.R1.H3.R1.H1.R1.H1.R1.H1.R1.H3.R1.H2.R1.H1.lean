import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2447112 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 2031736) (lf 1335443) (lf 1335443)) (lf 106114751766697) (lf 188022797303830) (lf 8255266875)) (node (lf 7969822186296669536392) (lf 136902151184565) (lf 15772459235) (lf 3260681)) (node (lf 1297071879269629980) (lf 7084401006900703232156) (lf 13355992209000642732074) (lf 3424599)) (node (lf 1342130966160048171) (lf 15638143173) (lf 16175194319) (lf 1245208))) (node (node (node (lf 10134659219) (lf 139654620758136) (lf 10134659219) (lf 10134659219)) (lf 12550824099) (lf 1558312547588464666) (lf 140754468700348)) (node (lf 981871590655615122) (lf 94905178124558541550665770) (lf 128108474179749) (lf 3162395)) (node (lf 29140078370853) (lf 8523341871) (lf 62129722712165) (lf 3506533)) (node (lf 7315234859) (lf 6241787981) (lf 13577312604388730732592) (lf 138549740404776))) (node (node (lf 99516071190675) (lf 846777897163571364) (lf 68725718605909) (lf 140204310388927)) (node (lf 10805813397) (lf 846779546229620890) (lf 135255501324454) (lf 3260721)) (node (lf 810742502202319010) (lf 11806208975238779568160) (lf 132507057873101) (lf 3424627)) (node (lf 8707709976289488486564) (lf 14966972619) (lf 2023635) (lf 1523770))) (node (node (lf 204823) (lf 8120705081) (lf 1135028616763703452) (lf 141304224686273)) (node (lf 6375858207) (lf 106115557187765) (lf 2040041) (lf 3277117)) (node (lf 89464347826474012186542088) (lf 141300197728417) (lf 8855504637150434525356) (lf 3441021)) (node (lf 16040452263) (lf 186923151458389) (lf 141303956185305) (lf 1736788)))) (node (node (node (node (lf 11275534473) (lf 131956697071716) (lf 11275534473) (lf 11275534473)) (lf 864788446912544936) (lf 8120901657) (lf 1711436586065690716)) (node (lf 1270046982769180699) (lf 106115288604825) (lf 15772442787) (lf 3260685)) (node (lf 88521290514584) (lf 9298023808193998979228) (lf 131407546245291) (lf 3391835)) (node (lf 129204227498147) (lf 118761216049288) (lf 17114718443) (lf 136349643374616))) (node (node (lf 10403111059) (lf 33538930286643) (lf 121510733439131) (lf 69826438225983)) (node (lf 1946378261) (lf 105016045559979) (lf 1044961022799544484) (lf 3211553)) (node (lf 1315079681447624741) (lf 140200686117051) (lf 59930565189677) (lf 3441003)) (node (lf 4094009381) (lf 14832738507) (lf 141303419363537) (lf 116560312827956))) (node (node (lf 117110136283283) (lf 846777897163456660) (lf 68725718556701) (lf 1153061708850118846)) (node (lf 14832345237) (lf 68723839311931) (lf 66528037642341) (lf 3473717)) (node (lf 1368103) (lf 106115691421873) (lf 130307900350637) (lf 3375481)) (node (lf 7449468971) (lf 1712209) (lf 1728691) (lf 136351925076026))) (node (node (lf 10604445847) (lf 35737953542185) (lf 8523604059) (lf 1157564759124345024)) (node (lf 14966595743) (lf 103916399665325) (lf 16175145189) (lf 3440961)) (node (lf 92919941079177) (lf 9445602264933595545760) (lf 1957999) (lf 3383707)) (node (lf 35737416622121) (lf 121510330785941) (lf 1153058410315186360) (lf 136353669906516)))) (node (node (node (node (lf 1679517) (lf 131957099724906) (lf 1679517) (lf 1679517)) (lf 1080969475564863656) (lf 136903762026649) (lf 14020088513050138345532)) (node (lf 102814874558611) (lf 864792845361676440) (lf 1603340847951945764) (lf 3244303)) (node (lf 11208532131) (lf 4362592303) (lf 131407411765419) (lf 3162463)) (node (lf 129205167055019) (lf 1044953874766004360) (lf 140203773485231) (lf 102265856147496))) (node (node (lf 14161240211) (lf 11363464596172608782356) (lf 122610245001371) (lf 1720444884026638398)) (node (lf 6241394717) (lf 103916399583387) (lf 15638225063) (lf 3227943)) (node (lf 125905424130211) (lf 140200551866527) (lf 62129722662989) (lf 3342703)) (node (lf 12684992683) (lf 15906513101) (lf 9445818464107210014896) (lf 128654940913716))) (node (node (lf 117110136348821) (lf 1396149973103722518) (lf 139103053766869) (lf 141304359002361)) (node (lf 2214846491) (lf 68723570860077) (lf 1621357445551783976) (lf 3408183)) (node (lf 11342766243) (lf 141300197744825) (lf 132507057823949) (lf 3473785)) (node (lf 11879702699) (lf 16174948559) (lf 2089207) (lf 119859653066816))) (node (node (lf 119307280507029) (lf 66524279119913) (lf 1576329145188302878) (lf 3219847)) (node (lf 12819095703) (lf 139100906021021) (lf 15638241449) (lf 3342673)) (node (lf 101716705222821) (lf 14295867589) (lf 69826438324271) (lf 3506559)) (node (lf 62126769446953) (lf 121510330671253) (lf 8523849851) (lf 125358956118106)))) (node (node (node (node (lf 1433759) (lf 136355548954736) (lf 1433759) (lf 1433759)) (lf 483379) (lf 52233044189211) (lf 141304224522429)) (node (lf 120407194820755) (lf 1116998273120665752) (lf 130307497681061) (lf 3178773)) (node (lf 11476983971) (lf 69823350956063) (lf 1071986469458493610) (lf 3375461)) (node (lf 1053944579064430763) (lf 129207314800843) (lf 1974385) (lf 125355600674856))) (node (node (lf 46732801187861) (lf 103916265447589) (lf 999920078253801626) (lf 141304358953151)) (node (lf 10805813403) (lf 102816351084699) (lf 16577847463) (lf 3457321)) (node (lf 99517413531813) (lf 1144019871287591070) (lf 68726792429645) (lf 3457393)) (node (lf 15906250925) (lf 8707854109071898132676) (lf 9445818463007429755056) (lf 139650057355316))) (node (node (lf 954862087519273109) (lf 3825639449) (lf 139103053717709) (lf 141304358969537)) (node (lf 4228112411) (lf 68723839311917) (lf 15638241449) (lf 3359035)) (node (lf 1384489) (lf 106115557171377) (lf 139104127590605) (lf 3219847)) (node (lf 11745452199) (lf 14295916691) (lf 206716306915384) (lf 131954281152576))) (node (node (lf 119309428007061) (lf 66524816023577) (lf 122610177917086) (lf 3482023)) (node (lf 1318945) (lf 139101174472877) (lf 16712016041) (lf 3473749)) (node (lf 8560118009301034123400) (lf 125358554316997) (lf 140203907735787) (lf 102264782405656)) (node (lf 132503030849709) (lf 972894631594852500) (lf 8523833451) (lf 139652607492186))))) (node (node (node (node (node (lf 1327250) (lf 2064508) (lf 1327250) (lf 1327250)) (lf 132503030833321) (lf 1777753) (lf 8255135803)) (node (lf 7969822190145161576584) (lf 101716973658265) (lf 15369789603) (lf 3178765)) (node (lf 88521357631641) (lf 9298023808194401697964) (lf 1630363545496281130) (lf 3490135)) (node (lf 102816082665643) (lf 14564237449) (lf 16175194287) (lf 125354526933016))) (node (node (node (lf 10403094675) (lf 139654889193596) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 122610379350219) (lf 1153060608667254972)) (node (lf 981886983818403986) (lf 94905178124558541550665754) (lf 130307497435301) (lf 3195163)) (node (lf 55528357437477) (lf 8523341855) (lf 68727060930667) (lf 3342697)) (node (lf 3288703013) (lf 7315628109) (lf 141303419363565) (lf 139649252048936))) (node (node (lf 117108257235091) (lf 846777897163571348) (lf 68725718605901) (lf 140204310257855)) (node (lf 12684894365) (lf 855786745484361882) (lf 135255904026790) (lf 3375413)) (node (lf 1026915284316102818) (lf 11806208975238511067168) (lf 132507057873069) (lf 3506547)) (node (lf 3288719399) (lf 16040714443) (lf 2023603) (lf 125356808634426))) (node (node (lf 253975) (lf 3825541145) (lf 1135028616763637916) (lf 141303956250817)) (node (lf 10805829787) (lf 106115557187757) (lf 16712016041) (lf 3350935)) (node (lf 89464347826477860678565896) (lf 141300197630113) (lf 9298240007368015970476) (lf 3473789)) (node (lf 16040583343) (lf 1531274456747122708) (lf 141303956185273) (lf 125358553464916)))) (node (node (node (node (lf 368669) (lf 136354743648356) (lf 368669) (lf 368669)) (lf 1080961229026328744) (lf 66526426865689) (lf 1711436586065690684)) (node (lf 1270064574955225115) (lf 136902151184553) (lf 1876069) (lf 3326221)) (node (lf 105563922088092) (lf 1564735) (lf 130307900334251) (lf 3178845)) (node (lf 129205167038635) (lf 127557309071496) (lf 16040943823) (lf 138548666662936))) (node (node (lf 12013723795) (lf 31339638579237) (lf 121510733373595) (lf 1720444884832075870)) (node (lf 6241361947) (lf 105016045559963) (lf 1062975421309026468) (lf 3178789)) (node (lf 1315106069726691365) (lf 140200686117039) (lf 68726792478797) (lf 3457387)) (node (lf 7315365933) (lf 15906480331) (lf 132507191877809) (lf 119858847760436))) (node (node (lf 99516339658901) (lf 1396149973103820838) (lf 12839352759550854397980) (lf 1153061708849987774)) (node (lf 14832607389) (lf 33539064504365) (lf 62129454227497) (lf 3506485)) (node (lf 3154452519) (lf 106115691421857) (lf 139104127639757) (lf 3408249)) (node (lf 4228243495) (lf 22549241932) (lf 135255098540210) (lf 138550948364346))) (node (node (lf 10604437650) (lf 35737953542169) (lf 6376087583) (lf 1157564758855909568)) (node (lf 10671579287) (lf 103916399665309) (lf 132506789388457) (lf 3522881)) (node (lf 128104447402149) (lf 9445602264933595480224) (lf 69826572574827) (lf 3408255)) (node (lf 62125695688745) (lf 121510599237829) (lf 1153058410315055288) (lf 138552693194836)))) (node (node (node (node (lf 1679533) (lf 136355146301546) (lf 1679533) (lf 1679533)) (lf 1466419) (lf 16711884953) (lf 1711436585126035516)) (node (lf 120407060603027) (lf 1116998273120764072) (lf 195720049893412) (lf 3260687)) (node (lf 11476967587) (lf 4362592287) (lf 129207851638955) (lf 3318163)) (node (lf 129205167022243) (lf 120410416455883) (lf 17114718415) (lf 105564391079976))) (node (node (lf 7748434236364146507923) (lf 11363446580124630417428) (lf 120410684874907) (lf 14093884496544365527102)) (node (lf 4093878293) (lf 105015911276715) (lf 16577847529) (lf 3309863)) (node (lf 99517413499043) (lf 864796144299262110) (lf 62129722662957) (lf 3375473)) (node (lf 15906218155) (lf 14832738501) (lf 8892402629997261095088) (lf 131953475846196))) (node (node (lf 810733705035423890) (lf 1515577) (lf 121510733455517) (lf 141304359002353)) (node (lf 4228128799) (lf 68723570860061) (lf 16175145189) (lf 3424567)) (node (lf 11745435815) (lf 106115691323553) (lf 132507057823917) (lf 3506553)) (node (lf 11879702695) (lf 16174948557) (lf 2039929) (lf 1572928))) (node (node (lf 101715631349911) (lf 66524279119897) (lf 140202699612367) (lf 3350935)) (node (lf 14966579351) (lf 106115557138605) (lf 16712081641) (lf 3375445)) (node (lf 8560118009301034123428) (lf 15369609413) (lf 1648379043718709294) (lf 3539327)) (node (lf 11216124826914795126824) (lf 990910679573217476) (lf 8389615723) (lf 128657491050586)))) (node (node (node (node (lf 1695903) (lf 138554572243056) (lf 1695903) (lf 1695903)) (lf 12550840499) (lf 1558312547588472923) (lf 139104127525053)) (node (lf 120409073901723) (lf 1531963) (lf 125909316706469) (lf 3227925)) (node (lf 12013854883) (lf 8523341883) (lf 1062978719843958954) (lf 3391845)) (node (lf 1053944578930204834) (lf 119860593524939) (lf 62129856946225) (lf 128654135607336))) (node (node (lf 1243022086335823893) (lf 103916265447573) (lf 990912328639266970) (lf 141304358887647)) (node (lf 10537361557) (lf 855787295844221098) (lf 135255904026850) (lf 3162411)) (node (lf 125905692598437) (lf 1144019321196232862) (lf 68726792429613) (lf 3482023)) (node (lf 12684992677) (lf 14027448523) (lf 1007667) (lf 105565599039546))) (node (node (lf 1237015) (lf 8120639541) (lf 139103053717661) (lf 141304358904001)) (node (lf 6375596059) (lf 68723839311901) (lf 16712081641) (lf 3391803)) (node (lf 26940786663461) (lf 141300197728441) (lf 139104127590573) (lf 3375485)) (node (lf 12819226795) (lf 14698569875) (lf 1693419987324829752) (lf 136352327729216))) (node (node (lf 6789122479188201341064) (lf 66524279021593) (lf 139652943790238) (lf 3514795)) (node (lf 35736342749209) (lf 139101174472861) (lf 1925227) (lf 3490133)) (node (lf 8560118009301034107016) (lf 14564335813) (lf 132507192090831) (lf 105563317338136)) (node (lf 106114751783081) (lf 990909030104334484) (lf 8523833435) (lf 1867876))))) (node (node (node (node (node (lf 17716936713) (lf 2080894) (lf 17716936713) (lf 17716936713)) (lf 132504104607917) (lf 8120901717) (lf 2072701)) (node (lf 7969822190145161560200) (lf 136901614280873) (lf 1925347) (lf 3195149)) (node (lf 106113677910169) (lf 9298023808194401697948) (lf 1630370142566047786) (lf 3539287)) (node (lf 129204361732267) (lf 15637979273) (lf 140203907735759) (lf 128653061865496))) (node (node (lf 12013707411) (lf 837768498751226002) (lf 122610379350171) (lf 139104060407996)) (node (lf 1286173) (lf 94905178115550791936065562) (lf 1062977070778040516) (lf 3277083)) (node (lf 55528894308389) (lf 106115691405487) (lf 68726792478821) (lf 3359083)) (node (lf 4094042157) (lf 14027432139) (lf 132507192107217) (lf 102266661453876))) (node (node (lf 99516339626131) (lf 828761849185206420) (lf 68725718605853) (lf 140203773386943)) (node (lf 14832378013) (lf 1548349) (lf 135255903977638) (lf 3391797)) (node (lf 1026919682631049378) (lf 11806208974138999439392) (lf 139104127639781) (lf 3539315)) (node (lf 7449485359) (lf 16040845519) (lf 1859795) (lf 128655343566906))) (node (node (lf 87421443301523) (lf 8120639529) (lf 1135028616360984732) (lf 1157564759124410608)) (node (lf 10805829783) (lf 106115557187741) (lf 1908905) (lf 3375425)) (node (lf 97318121824421) (lf 7121298999747529801888) (lf 9298226494919463764140) (lf 3539325)) (node (lf 8781505959783715651750) (lf 186922882998292) (lf 141303956054201) (lf 128657088397396)))) (node (node (node (node (lf 147339658756124) (lf 138553766936676) (lf 147339658756124) (lf 147339658756124)) (lf 1080969475564880044) (lf 16711885013) (lf 1711436586065559612)) (node (lf 102815008792731) (lf 136902151184537) (lf 195720318353509) (lf 3162383)) (node (lf 105563922088088) (lf 4362592315) (lf 130307900137643) (lf 3277149)) (node (lf 102816082649251) (lf 127557845942408) (lf 16040943791) (lf 139648178307096))) (node (node (lf 14161207443) (lf 33538661834773) (lf 122610245066955) (lf 1720444884832075838)) (node (lf 2214830101) (lf 103916399648939) (lf 1062977070777794724) (lf 3227941)) (node (lf 95119098552483) (lf 140200686117023) (lf 68726792478765) (lf 3285391)) (node (lf 11879686315) (lf 14027432133) (lf 141303419347177) (lf 1474612))) (node (node (lf 117108525703317) (lf 1396149973103820822) (lf 12839492372788972978204) (lf 1153061708313116862)) (node (lf 8117414157133615939732) (lf 33539064504349) (lf 66527500738601) (lf 3522869)) (node (lf 161631296618535) (lf 141300197744829) (lf 139104127639725) (lf 3424633)) (node (lf 7449468967) (lf 14027448525) (lf 17114800375) (lf 139650460008506))) (node (node (lf 1253401) (lf 66524816023605) (lf 69825364451359) (lf 1157563659344281792)) (node (lf 12819095707) (lf 139100906021045) (lf 16712016101) (lf 3547567)) (node (lf 101716705222823) (lf 9445602264933327044768) (lf 62129856929839) (lf 3441023)) (node (lf 62126769446959) (lf 121510599237781) (lf 1121531562716496056) (lf 139652204838996)))) (node (node (node (node (lf 13691617436) (lf 138554169589866) (lf 13691617436) (lf 13691617436)) (lf 434227) (lf 136354006204568) (lf 141304224653533)) (node (lf 120409073885339) (lf 1116998273120764056) (lf 195720318328868) (lf 3293455)) (node (lf 12013838499) (lf 8523358271) (lf 1071986469458690250) (lf 3342687)) (node (lf 837765199746654370) (lf 129206509478091) (lf 17114718383) (lf 116559507521576))) (node (node (lf 1220629) (lf 11363464596172608667668) (lf 999920078253867210) (lf 141304358953199)) (node (lf 6241361941) (lf 105015911276699) (lf 16040927399) (lf 3375401)) (node (lf 125905692565667) (lf 1144019871287689390) (lf 68727060930637) (lf 3408241)) (node (lf 11879686309) (lf 15906480325) (lf 9445818464107209818288) (lf 136351522422836))) (node (node (lf 954848893111279762) (lf 4362543157) (lf 139103053766861) (lf 141304359002305)) (node (lf 6375612447) (lf 35738221977645) (lf 16712016101) (lf 3506487)) (node (lf 11745419427) (lf 141300197744817) (lf 139104396091597) (lf 3539321)) (node (lf 12819243183) (lf 131955422773452) (lf 206716307046488) (lf 125357211287616))) (node (node (lf 119307817394327) (lf 35737953443865) (lf 140202699612319) (lf 3416479)) (node (lf 14966841503) (lf 106115557138589) (lf 136905372803241) (lf 3391829)) (node (lf 8560081976655523119240) (lf 15369674949) (lf 1648386740300103726) (lf 92369177608216)) (node (lf 11216124835161333678124) (lf 8117540287063797563540) (lf 8389615707) (lf 136354072559706)))) (node (node (node (node (lf 1695919) (lf 139654083887216) (lf 1695919) (lf 1695919)) (lf 12148170915) (lf 12765696389844770185242) (lf 140754468831452)) (node (lf 120409073868947) (lf 34638710399019) (lf 130307766132933) (lf 3277077)) (node (lf 8338730055520019054755) (lf 69823216705583) (lf 1071985919098699946) (lf 3424613)) (node (lf 1053944579064422562) (lf 128656686547147) (lf 13577312605488510992464) (lf 131952670539816))) (node (node (lf 1243039678521868309) (lf 101716973625493) (lf 999919527894007962) (lf 141304358887615)) (node (lf 12684861595) (lf 855787295844221082) (lf 1108016365787955366) (lf 3195179)) (node (lf 125906229469349) (lf 1581121) (lf 132507057873125) (lf 3359091)) (node (lf 15906218149) (lf 14966989007) (lf 24831279154) (lf 116560715481146))) (node (node (lf 2080579607) (lf 4362543145) (lf 1135028616763703500) (lf 141304224751857)) (node (lf 4228112407) (lf 68723570810925) (lf 1974505) (lf 3440955)) (node (lf 57727649128485) (lf 106115557105825) (lf 9298240007368016167116) (lf 3391869)) (node (lf 16040452267) (lf 119860996235410) (lf 141303956299993) (lf 138551351017536))) (node (node (lf 7969714099905612644488) (lf 106115288703145) (lf 139652943691934) (lf 3547567)) (node (lf 35736342732825) (lf 139100905971885) (lf 61030211084331) (lf 3359063)) (node (lf 1400875) (lf 15638077637) (lf 132507192090799) (lf 116558433779736)) (node (lf 132503030849705) (lf 990910679573102740) (lf 8523833403) (lf 1917034))))) (node (node (node (node (node (lf 11342651529) (lf 128658162139236) (lf 11342651529) (lf 11342651529)) (lf 132504104607913) (lf 5973385241) (lf 68726792364093)) (node (lf 1269787) (lf 136901614280857) (lf 1859747) (lf 3244301)) (node (lf 106113677893785) (lf 9298023808194401632412) (lf 1630370142700265514) (lf 3359067)) (node (lf 102815948431523) (lf 127557846040772) (lf 140203907735727) (lf 131951596797976))) (node (node (lf 14161191059) (lf 1482805) (lf 121510733439179) (lf 2089087)) (node (lf 2214830107) (lf 105016045559987) (lf 1062977070778040484) (lf 3178785)) (node (lf 55528894341157) (lf 106115691405471) (lf 59930565189709) (lf 3391851)) (node (lf 7315267629) (lf 13758980293) (lf 132507192107185) (lf 105565196386356))) (node (node (lf 117108525670547) (lf 846776247694688404) (lf 68725718556749) (lf 1153061708850118878)) (node (lf 12684861589) (lf 35738222026805) (lf 1908841) (lf 3424565)) (node (lf 1026919682631073957) (lf 106115691421881) (lf 130307900350669) (lf 3252619)) (node (lf 4228243499) (lf 1071978771065200842) (lf 1859763) (lf 131953878499386))) (node (node (lf 10201784466) (lf 8120639513) (lf 1826911) (lf 1157564759124410560)) (node (lf 12819112095) (lf 139101174472891) (lf 136905372803301) (lf 3408193)) (node (lf 101716168335525) (lf 9445602264933595545776) (lf 9298240007367613317292) (lf 3359103)) (node (lf 1450033) (lf 119311307530389) (lf 1153058410315186392) (lf 131955623329876)))) (node (node (node (node (lf 1417373) (lf 139653278580836) (lf 1417373) (lf 1417373)) (lf 1080969475564880040) (lf 14564368537) (lf 14020088513050138345532)) (node (lf 120407194837147) (lf 136901614182553) (lf 1603340847951945764) (lf 3211535)) (node (lf 105563922071704) (lf 69823350956091) (lf 131407411962059) (lf 3342685)) (node (lf 129204361715875) (lf 127557846040712) (lf 140203773485263) (lf 98967321215016))) (node (node (lf 12013756563) (lf 11363464596172608782372) (lf 122610245066907) (lf 1720444884831944766)) (node (lf 4093911069) (lf 103916399648923) (lf 16040927459) (lf 3162407)) (node (lf 99517145063587) (lf 140200551866543) (lf 68727060930661) (lf 3309935)) (node (lf 11611234469) (lf 14832771277) (lf 9445818464107210014928) (lf 125356405981236))) (node (node (lf 117110136316053) (lf 1396146674166186006) (lf 121510733455565) (lf 1148553160883421374)) (node (lf 1302559) (lf 68723570860085) (lf 66528037642281) (lf 3359031)) (node (lf 96218610196643) (lf 106115691389105) (lf 139104396091621) (lf 3449251)) (node (lf 7449600047) (lf 132505178595533) (lf 2040055) (lf 116561118134336))) (node (node (lf 84628054252200188107210772) (lf 31339638497305) (lf 8523603999) (lf 3187075)) (node (lf 14966579355) (lf 139100906021037) (lf 136904835899561) (lf 3178833)) (node (lf 101716168335497) (lf 9445602263833815416992) (lf 69826572574767) (lf 3473791)) (node (lf 35737416605737) (lf 119311307415701) (lf 1153058409375531192) (lf 1785946)))) (node (node (node (node (lf 18119770142) (lf 139653681234026) (lf 18119770142) (lf 18119770142)) (lf 3959857203) (lf 1794139) (lf 141304224653501)) (node (lf 102815008776339) (lf 1116994424494424216) (lf 128108474425541) (lf 3326223)) (node (lf 15235063971) (lf 69823350956079) (lf 1071986469458690218) (lf 3514795)) (node (lf 1053937981860438178) (lf 129207314784459) (lf 9372026984762365821102) (lf 1376296))) (node (node (lf 46732801155093) (lf 103915996995733) (lf 999920078253867162) (lf 141304358953183)) (node (lf 6241624093) (lf 105015911211163) (lf 16577798311) (lf 3408169)) (node (lf 125906229436579) (lf 1144019871287689374) (lf 68727060930605) (lf 3441009)) (node (lf 12685025453) (lf 15906611405) (lf 9445818464106941382832) (lf 138550545711156))) (node (node (lf 954862087519248530) (lf 3825639465) (lf 139103053766813) (lf 141304358969585)) (node (lf 2080595991) (lf 68723839311925) (lf 1908965) (lf 3522871)) (node (lf 95668787273890) (lf 141300197744801) (lf 139104396091565) (lf 3187075)) (node (lf 16040468655) (lf 14698586323) (lf 206716307046456) (lf 128655746220096))) (node (node (lf 119309428007063) (lf 66524816023593) (lf 139652943790286) (lf 3449251)) (node (lf 8191210140627843104918) (lf 139101174472885) (lf 16175145129) (lf 3424597)) (node (lf 8560118005452542083208) (lf 125908377247941) (lf 16175194347) (lf 98966247473176)) (node (lf 97318524526761) (lf 990910679573217428) (lf 8389615675) (lf 138553095848026)))) (node (node (node (node (lf 13825851550) (lf 138555109113976) (lf 13825851550) (lf 13825851550)) (lf 12148170899) (lf 1558312547454246938) (lf 140754468831420)) (node (lf 837756402579759250) (lf 33539064487979) (lf 130307766132901) (lf 3490073)) (node (lf 1351717) (lf 69823216705567) (lf 1941613) (lf 3457381)) (node (lf 4094009387) (lf 1679437) (lf 13577312605488510992432) (lf 136350717116456))) (node (node (lf 86321931657363) (lf 103915996881045) (lf 1810525) (lf 141304358756543)) (node (lf 14832345243) (lf 855787295844155546) (lf 130857454813350) (lf 3178801)) (node (lf 125906229502117) (lf 11806208975238779568176) (lf 139104396091627) (lf 3391859)) (node (lf 15906349229) (lf 16040730831) (lf 2023651) (lf 119859250413626))) (node (node (lf 2080579607) (lf 4362543129) (lf 995415378645057692) (lf 141304224751809)) (node (lf 6375596055) (lf 95507501207548606221221916) (lf 16175145129) (lf 3522875)) (node (lf 89464347826477860678582308) (lf 141300197728433) (lf 9298240007368016167084) (lf 3416479)) (node (lf 12819226791) (lf 1744981) (lf 141303956299961) (lf 139650862661696))) (node (node (lf 7969822190145161576596) (lf 106115288703129) (lf 1876195) (lf 3383707)) (node (lf 1297054836638056472) (lf 139100905971869) (lf 1630370142700273771) (lf 3408215)) (node (lf 1342104577880981547) (lf 14027366537) (lf 17114734831) (lf 119856968712216)) (node (lf 132504104607919) (lf 6376071191) (lf 8255266907) (lf 1966192))))))
set_option maxRecDepth 524288 in
private def p2447112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fc1d488b1002a02fc45788b70662007c1e088b50c8d22de43582b90a1a228c401818b0752005405f88af116210fc1ef85110c9222d632888b3904a0f82451c2b910d606440c9818b0be217d440287ef07320e5c43a8003003e0054451809d04460cc406582bc916321ac15c85110a1a06440c583a9002a0bc422b80bf0fde17ec40288af107a226c32383310c8520f637a86750e9620f43288800915f170c30f86390579229e15e80f5086d228e4358191032617c42fa88050fde22840018895813a10da434c86b05721444286819110d2200c31182a910fa192440248698be217d440287ef1142191a321c3c1003d0ae64358193112a0ae42e085c50b9221d43f785fb0bea201440186430a2a151443482bd06521f4c00183d90a3e1fec45188a710022094130885f0bb51c7e33c871e914f138425d48a580c2093244bc8970df9228e26384ba90d321ac0c982b9006300c4001464390d6064c15c887511450ae643581910316190c15c88050be217ec40187ef0136027404a801f10d2214400a851508aa0f1421a4891876e145215cc86b0c860ae444e4643914a21ac44a8643087a1fbc2fd88050bea200c44888a70c2a22b62e8864691571d2c454c6750dea0f82453c8a5090a1452452c643087a228e3f785fb0b122012448c891057a170c31285090c9d224615986210c72189428585ca8c87225443581910326062c44887ef0bf617d440288031146229432188a70c7e1882453c86b0326225443f82bc914b142431d861e9147171c285861f0c7e0af2321c5150c2a226c15986430b95226e15e85c30c91224621d88a1100a17c4401889108ae005244ac86b0322064c1588895100a226c40185f50fde21d421e88a188ea227e239801e91372254402886b055a223c44d889d8ba212142e5489b8b8a22662c48514912f19fc379489590d60ac40c9818b0be217ec40187ef05e20054448c455111b10ec43ac3db000521ae43588750b8a171c160888d112220142f885fb10061fbc17882ef0876224e22a80149123223443588750b8e0b0416185c506620cbc43c801f0a32223c40185f50fde11cc21e488d90d621d42e382c1058621f44028331065e007c1ca8399111921d6435888910ea201444988790a3a145c435888f100617d43f78399003e0cbc448489390ea201443583311123221c161488f85e22142446c7ef0bea200c445c2f105de005243ac86b0be217ec40187ef10ea21f4444c2c1110f088443fc223000521f62f8880305e221f243ac51b10a20bc422b82c10b9210ea435c87f017a21ac04d809d10d2220c43c88050be221f4401885110e9220e28b851d037e21be1d5801490d721fc05e87ef10d617d4437487f90fe027411180910fde0aec2fa888310062144442c4850a2d21fe434887f0136025400182210576220c28b851d10a20e64401801f0be2221243fc887100221a42dd87ef0bf617d440288030006088415d830b11060ca428b87d30a3e14fc2a282610ffe1fec264883b0e921d2c33f86750d9e1c6c125887f091d221e42a8869057603b444185170a3a0eac0018887012a0e6400a801f037a077c08e48878fde02842fd85f5017e201440186510c4122161978804910703b40f1801f0b1e0f0c40288750be217ec40187ef11030254428486b8fde17d440185fb100a21d416282ab017a0b9c17782ed0fa600543d683a9072a21ac04b80030912162428b487f8292047c08e486b8fde17d440185fb100a16ec00f80a10b2200c428b84810c3a1fec32986510ffe2004136883b0e961d3433a86770d8a1ba41178231024a049c435879690fb17c42fd88030fde0bbc43dc397002921d628d85190912000c04e80970fde17ec43c880490d71fbc2fa88030bfe1ff442885fb100a21ac43a851910f3164443bc58f003d21d601a839f07520e541d3801f0b2207940f383fb067e0d143f08313015a00dc00680ff0d0a1d64354486b90d60e540a9801e90e71a3c438c00d0ce21a12435c4850a35216e15880bd01360274435885b100a17e42f887fd10df2144401486b8006121c08e886b0ffa145c28d83c310db078400f486b858a16ec2f9880305ce0bb43e987ad04da20ec3a586750d8a08bc09281510f2d216e04e809b056202f42458599037e00541db83ab086a11cc00f885b0abe164428e88698912000a42dc4c905ce0bb43e987ad04da175c3a586750992147c42d48678ed21b3a432c51f023e06f400a85590ff62186264848e90af17e44028095013a026c28f8857003e11cc21a83c30726000c00a8221030e156c2ab82bb0ff61ffc19487d310c22004431c5cd0ca2191a430c4c904c220ec42fc74b10bb19d442dc71b0919215e2fc8805065e027442b8859831a000a42bc2bb10ab0884001485387560e72428c54d0a960052427c39908e610d2426c21b05c20af2425c31b0c592126297884785ae182a422c68f002d210e30488418cee1d8241fc151098120f632987ff0ca2195441b87d2907713242eb4837906e1714130883107b2000c2eb84c9099e1fec3cb8131098e0dd42544839825e091241bc2610bae131c26488330ff61764412882d06ea18542524835809e0fe2419c4c908fe1fea418c8250bb120be413882904ca098409e8792905b100c412882b86ea0fca414c2530482209e12d82610f4d209640084050fc1) (ReplayFast.packedGroup 6 0x171c28b493d813a10f249dc09d058524e62a88014926f0bdc310493591c61c62499c375094924c62aa85b892431554490492f90821b1a496c6e706891ade49186b69257164c323492983be007a493c6e7124b1d7c36249238ebe1c6a490c55700291ad643386b48d3f1c5c34f491f89e6179a48ec6cf0ed21b9248dc6770e991a863ab86a092331d343a786e8922f13e4474491581ea0ce2347c01701161a3c351c7590d45244e17682bc922308fc255490f86ee005235cc2c90c1919e633c86b8921b15fc2d8490b8ab60052484c28b0bd1241e2bf8648920b116430e49038c1a24063a588ff8ebe1d7247ec2810bd123ee43386c291f30ca442648f7840e0dba47ac2c7054123ce33e86cc91e30be400a48ef91ca1762476c74b0ebe1b14119467b8cf61bea365c7170d9523ae3af86f491d30a142f648e78e3e1b22472c74911c71da43b348e185421b6633f86d891bf195430e48dd8a8a187a46dc40d0bcd2366380874f0ed9235e14086630bd1235623f84d7098120f641e86c491a7195417b861e91a3085c167822e919f0ecc00a48cd8196118c1d483b70a35232e1798014918f0ea446348c98952129c1da8553002922fe0c9851c91731484280489b82a2138c26048658b02007a42bc5cf0b9520de29284fe8e4b13fc31ac75b0a071da439242b98b9a195c32342af8326000a067c0cf0ffa17fc2f987ef10060ae444d88b910ae033c3fe85ff0fde22e404a85f3100617e440282af0a060ae444d86210ca61ffc32888010caa1f4c31a85bb0b82171443a86250c9e0c2c15b88370e921d2c130867f0cea1b3c38d824b10ca052408e48b9819e1ff415785030572226c31a85ff0fde10dc16085c10b8a21d408c84c491370abc28182b9019e1ff42fc88050be6200c2ff87ef05e20bbc00a889b086e10e42e08393116e193a44dc0cf0ffa0abc28185f9100a0aac42dc5d10c9d18d615782b9019e1ff42ff87ef118a22e2157c63510b60abc44d485b819e1ff42ff87ef0bf22014450832f0a06216c45ec5d10c91216e06787fd0be6200c44d82ed0f5a0b142ff87ef0c6a10bc04e85f9100a16ec32a86510ca618dc3e988010ffe172c41b874b0cea1b14136822f023e216c46087fa9137033c3fe85ff0fde18d421782b90be6200c42bc8570c4918d606787fd0bf220142ff87ef11420cbc31a85c910a721d40c682c28c6b033c3fe85f3100617e440285ff0fde0ae428188a1065e18d432987ff0ca219543e98801106e1d2c33a86c50e9219fc37e84670b7610ec4298625058a0bc417682ef0f5a005413683a7046200d41fd88250802016c44382c300662162429c0cf0ffa17e440285ff0fde11cc42946359136192430e82f105de170400a83ab0875140e06787fd0bf2201428185ff0fde165445045038572033c3fe85f9100a17cc40185ff0fde140c31e88b7078610e415586208a07033c3fe85f9100a164c15c80cf0ffa17e440285f3100617fc3f788bd117e0bc400a88c50a06170431a8435118f0eac30e48c58b920abc21b4503819e1ff42fc88050be6200c32586550fa6194440088bf05da1eb413686170ca61ffc45e82f1002a15a415c85ff0fde231421b82c30872171443a83d702fa0e9c089883109561d243fd867f0a421c9428148c5819e1ff42fc88050bfe1fbc04d88c38b2a007a460c483000522fe06787fd0bfe1fbc45c82bb057a077445d48bd819e1ff42f988030bfe1fbc17788b905760af40c188bb8136007a45cc2b9019e1ff42f988030bfe1fbc2e4862510ae10da45bc331116b0cbc00f42b9910e033c3fe85f3100617fc3f7845508ae005417782b905760af40c38685813a000a15cc2b9019e1ff42f988030bfe1fbc22a8457002a0bbc2fc8805065e228434282c1085222c604e88af8ba2000c451c4870b9521f624185ca90d71614329864690d31c6c41ec75f0e9520ce3c080370f591a160c382b70cdf21d421e42b9819e1ff42f988030bfe1fbc22a8457002a0bbc22887e1087e17e440285bb084e108c21582c1057a06cc0c1818706160ca419888af0fa6007c1e186470b96000c3288653107a20043ff883304c2175c3a4867f0d9e093402d8033104a0ab601a83e2819f19bc40285d10cde201443581910d0a007c19888a310060ab43f082b9019e1fec28885130a1a16ec32786491142195432886530fa620043ff88370e9619d436288690c4a0b14176839b0f5a0e9c12a822f023e12aa434c66f100a21ac0c88685003e0cc415c8511055a228c40186490ca2209441e87e10d5310fc1f046859146200c15687e10cde201443582b90a1a062c1ca801505e2189430f843f116222d2156c8a310060ae4435818b055a0ea422d8014855b228c401866f100a21ac15c85130a1a06440c9818b0c4a187415682b105520b9c1788003002a0f641ca83a70b96007c1fd86370042010c338c10f01ed19be4518803057221ac0c88193031617ec43e87ef07320e5c43a8003003e005404e822308ae229a067c5d110d6064415c818b1146200c45b82f1002a0e5400f80cf07520e7c17687ad05ce1f4c16285bb10d2194432988010ffe095441b874b0e9a19d433b86c50dd208c41178039006e049c00686830d0a19bc338868d0d5203fc1a08311002d22de451880310d60ae4286862507be228c401886b0572144428681910316)) (q (ReplayFast.packedGroup 6 0x122445f46cf84ce1b3a418c831100126de1ed89b693e30f6c4f8496d8cc225b2416c5d3105929ce1478a72920f1744483490989de2422489c21b122525d62438974909717f4425489b890e226a56cc5f1108d2b5e2f8862c906f17cc41b4a69835e29a253ac65f14e92b56140894094ab09f452a4ad3874e0e72568c4ef0bd91b3e20480610bb21d243b486cf159f09440a484c2959b10244e24acb8252123a564c0cb08ca2b1e0098308958b001c0414a19800e2862561c39908692b06234862e8e671ccc3164abf8a7e187a55ec10706dd2aee1e283bd0b6d2ae62d883bf0b712ade1cc84850b16145255ac007071d1cee1cc83c68e571cec3954ab38a462a6654c85d8956305a41c54aaf92361762556c00701092aae1b9896e9553143421d4aa7910e29365268002954b08bc363c74f0d8d2a8e09d84a68e4f1d7c3934aa18b9e255254fc28b153b173c5374a9b8b9a19223a6c74f0e9a20c254cc75d0e952a5e2e784ba952b11fc25d4a9381de0af2548c5410a860052547c18b05752a361ca8514951706cc0cb4a89839e07341254a878a3e12aa542c5f31507148c3054a818b620ec42db4a7f81d20db253ec5f10c1524fe49f82ba94f7064415d4a79879a0e2a358c7470d62053253bc85f0ba929d6173861e94e713e4538c4130bdd29be27c85e894db14843f24a6b8d4e1a363ab868d002d29a608981448e27001c03d46958e261a5400b4a678236046415d4a658ad212ea531c0610ef929862ea8a5f8e961c6e3af871b092529762c584ba94b723644e2475d8ebe1d743054a59835e0aea52bc1930575295609e894094a7038c05c810894a304c40014a4f89de17a2526c0910579292e2cf860b11fe1cd249cc3730949157e16182bb017a220a2a9c553127115762ae80130abd292626589d0948f086418d82a2948b0044007856094870f5c2288621120a290621a81bf017a28fe4638014866f11fc2604335866e006419a4a3d864628ee237862e94731e5c3ff88050f8207c4187833e946f07740cb4a35907a08ba519c45b08b20052518c01100260c02517c5cd0cae179a516c2450482031c02a4a2b8f8a0b243eb4a298432289e186824a944b13d44e1473f8e7e16f2511c587065e1922510c4e70959275e1ce8438934f269c4eb89c4943f031c4904a1d8c9e191c194866c9437085c1174a1981060214010806a8c231d843084a17842a22924c2c5f3130928562f88608942707c42d04a118cb20cca37bc74f0ded283e2c486468e3b1d3c38e4a0d8cb217aa505c315042a260412a87610da60932504c04904851b5e37686d6936f00a44db4a0786160daa502c5f90c59280e017809e915b194c2bf88ac9403239431549ff8b9e247a4ddc9bb0c1127f60a884bc8e731cec39c49fb843e172a37dc47f027a136425446cb8df61b2c11849f9861e18b24fbc00107b91a4634880169087210c2ea49f589a612924f9c5f30a4618224f8c09d136d27be290848e93db14bc24649eb80c201ba4f4c51f094d279e2fb82cf0c191ae62fb86b8937726ec3ad49e5907614bc42147678eca23cc11747338ece1da439949e384360af24f0c9530c19277e4a9862a93bb085411749db8092091a4ecc293009e0a624e6c5f913991dc628f848c8e2f00dc11947038eda1b4e3a786d28dab1dc433d83e080f31c0c38b86d480ef01e403b803293af1bfc3af873e93ab09842ec48ab915617624e9c94d0e911bd623389c48ceb0f8c33a86f48dfb101c4e2467f8de6018433f86fd0801273e4e7823093a307c42cf49cf929a1b0a4e6c56b0c55272e1ed809e93931d9c33f89c78de60f924e2c0610801270e14285e89383258424749bf90d2123a4dec5d10b9526ee33f8707083526e613385d8936f0e7421e49b58ca6187a4d9c6530c3926c611a86c58d8a19d633a89908dd70d0433ec67d0dd526be10a89a09083210438e49ad80c20c3412645278a4e12324d5c4db0cba17a24d4c5f30a4a182a4d3c601043216f24d2c2c50481268e29084c9091921ce439801693430184127499f842a09324cec2c70681266e1368217058e08ba4ccc5210919265e2ed89958e921cf633f873d0b791a0e341800c9327096c2ec49918e961762421c8430e99263e01b83e2931b09cc2ec498b8a4a12324c4c03707c9261e2ec874b0cea1bd41f249858a4a18224c1c3e10dea19d43a585d493030b5c306497f806e08c2397c5f30a46182433bc7610cee1bdc1f04573802e15cc34a87130e5d0c161d3837886070c140078302920b0f5c21b45558cc225f44788555120925f6310861f12f7116c49049798be218343ad867f0ece212a478c2fb11e125de1d883ad094925d62c1897382aa12f24b8c3b306f125ae4b385590ab625aa4b7c47f095125b64b385570aaa25ae449801512d30bec31049678c3a187c17c889388ae224a4b2c58507a216da4b1c2f7048521962c188649287137425e46cd8d9a250c2eb496190d217524afc76d123617524aec1490989256e18689598292092a4abc1bb0029255624284ba92a7238c3ad49518af20ae24a7c3150c5d1c063a78700929b1da437e494b827a13ac253494585fe0bf44a249498902172a4a3c13d09d6120429e84a691ef09f447b49458aaa00524a1c67d0ea91c463ab87109283086c17082408d2f09f410383648ce7005c3398696927f) (ReplayFast.packedGroup 6 0x68400648e1842e2382420c8410c150a961ba84ac8343068415246a582421a24352808a89fb201410b815d05362bf418d84fd08de2d6227ec4fd0f2e105c5de8257042e0b3c4f48bb70c5927a610b82cf0ade15c40e487ff0ffa0a8424284db0dba1b7c363876514362b2c305811f13d21fea5dec797082e095c5dc4bb78eda1dac36388ff0db60b3409089e70546111c5db8bbb8d421a0a5dcc217059e005c34686a51772279c305844708921a0c470c121034223843614bb9842e1d843ad86c70db22edc15144fd8f2e085c167880104e21b343fd8bb90e961d2447f86db11c6182c150862d0a3e13f40be856908fe145c3fe4bb987be20c25dbc2cd01152ed64f38bb38d161d825cbcb970eb52d165a2883082bb05743d64b8388a2187431083d7170629025c4c5cf09892d8e310861f0ab6224a5a6c47f094d05765a6829b042e201440187970bfa05743f083d708a2290c3108a4110020b14233827116c62e2c3b6415d900a1e5c10b841717661f4c163826902ba1bac3ab82310ff600dc3c0899b8b9e2e42375c269058e0c3c2fe82170d86249436c88e30dce0a8c150862d0c5e0d0406d81c9014e1a3a0aec797100a2ecc3e98269058e0c3c4008bb513361bac3b68773123619f40ae46eb8f2e20145d987d3100217f41878269058e1b343fd83df053618b4317882510621bac3aa854f0cfa28e2375c2c70bb22e243aa80d50dd52ed61ef88f30eaa20c25d9c5fd042e25ac3fd812512da259c3ff851f09962e925d8c7ff0ad61ff25d7c481094d2eb608c8194975713542e785e89723104c5c84ba9861a1f7a5d3c6cb07c52e9639e8719091d2e8e2648b7897431c2437f4b9f8ad6204a5cec087086d2e6e0e281cd02bd2e2620b85d90e96249416686db042e187c16282a317120a825ccc73d0e312e5e10b873c972b20242b5880697271f5c2b587d8972313b42f34b8f88262d6a5c6c1250996123a5b5c4890312145a35dc6bb03010b3610b82cd007208c2074c0e906d50a9604582a48b43079c2d04b6396c6114431082c5053618bc1878b8d16d61b344b58b6112da201c4e688088d9b049426686cd14352dae5b5896d139a20625c6c4510c4218740df851f07ae1f6c1808a41017a031c21d83f707f60f042018ad30bb2151429f874b0faa2cbc491812509212d8e2288621058a18741eb821705361e7c5208b630eda2e2c5a08b8385f623c446383b508762e0c1fd4b6388a20f5c52084670c5e0c3c3c98b6112da2d8c3cd4b8b8d8e246c11885d9006a100c1fb4b8983921a3a520c6210c3a290421b4b5f96a6115422b8b5e970f214430f4b8587822b4a521c4510c4218740df83d714862e040638015118e10ec5c1c023160d2e061eb8451081a0fda5bfc57709752df62b5884a8243085c0904b7b822612aa0aec15d0bad280650085d682bb057419f42cb895212940de814082430b2c090822e96f326542ea4b778196117a46cc8d90c552dd626a85cf11b52dce0f88269067d2dc618d824c96df15a454bc47f09aa2a5a5b6c31f063a21ca596c27116592dae5b0881296d3136c2f44b6788062d6e2e78b5a96cb27143c64b63939a1e725b0cb5308b611645afc85111e2187a5aec2150e112d2e1388b4a96b713842f34b59968e18ba5abc217168d2d562e6864a96932d240444b4d96aa2d343d64b558bfa180c3fc4b538c3a188417d885096a313842f44b4f968e2c025a6cb39100a2d0c3b58b00969726542ec4b498d4621125a3c68b0ed92d163a58b43842e1c225a0cb4104ee09b43c74b418f2609c43d34b3f84ca096c3c74757858e1d5a59ec5fd0bf61efa59dc5fd16052ce640284690fdd2cde10c824a96072c045814b35830a1462599c3bd071d2cc618682c9067d2cbe3c984cb0fb1157e0c9855e965b175c595c7fb165313343cb4b2786f60e042d94b2580a20bd41214b2384ce09943ba4b21901e13343d14b1f81d2042258ec553002a2c6e1bb84aa963307740f0811c962f05542624b1583262a4428b4b13803a0f0428e874303292c4626e84ba961f17dc2f987c4961b03cc0344b0b8bea17cc3f94b05960a2c2640b8525101d2c1e077809e960b12344074b03929e1eea577caef102214944044b01863618ba57fc48908f708742e5447788f6006c23b4afd8bee17c43e64afb95da200257cc0f300d52bde26584cf10152bd610e85cb022e0902579c243049208740a14af184ba097c3ba4aef8a4614bc4034aed88121e02573cae315ce1f02575c3f901920fca574c21f07b2172a48ec44f12392b9e3058ae5859e1eb2571c5f50bee1efa570c20b03722b7e0d685169137000410f889a95bb0b3c2fb852f159624bc305474182261d0256dc4cf0bad2b2e09288d0923b108c22987430029226e0248769848a090c0dd81428ebf10343acc4e10bd91d5e10b8269024a08ba3a7c30d04ba0cfa3a3c40d0e8b13b42f647438a2a06cc28e4741835e050239fc91d067d1cb610a8aca8dc7173c44d400d8dc6003200bc72d002d1a2639686888d831cb436046818e5a1a02356c7470d591a6e3a3869a8d7b1d6435e46bb8eae1aea357c7570d5d1a2e3a7868a8e131d7c39f47078ebe1c2236dc75f0db51bb63b487068dbf1bb436f45bd8e8a16f2349c7430b791a2e3a085bc802f1a4c00b400d8d160032343c68700191a26344800c917f))) (q (q (ReplayFast.packedGroup 6 0x2a242cf4c3983f6079261bc2cf153130d61908a890c5930ce0c8851693f317f44fc4c318bfe1c22617c5f113012e960928ba4985b119421a4c2b899a0494614c9bf0bad309e5d9860c984b05dc0bd81d3041917ae14785ea8e9f07c43a749cf880e00dc4e789c49783049426581f117821ba419f40e5810a0204072810a984714fc28a4c218b2a192260fc01d0665307619486590c95306e27c85ec98330f0421d4c1781da0cca60ac5490a8e0052609c2871823013c1214c0f858a091a606c2fd05fe0052467c61f0c3a0bf417f88ce92af187c30e84a70196255a604c2ef05e23022605c6d70b7930265198015180f0ed430e4c0594861144310861d05de0bc41da80148d97101c01b86cb07c9300e05f82c098030af40d882c297ff278c16081db15152ff609e84a697f7132c2b5848d17f32924491873493df2e644f74bf785b603f41a246f18c16182416d82d907421bc25fac0cf0c061f025f9cb9909192fc6063801497df17dc5f6c0cf0f812dfe2428b7e974f0b3c2208ba697d709fc4a04be9890e000a5f3c3f707f2032c4874be5964a232a5f1c00707192f8621f83e297bf13342eb46cd84e21b325eec57709792f6e1bb89f497b308141b5471b8e361d2c2eb4bcd8ad218ac5e4cbc90ed526362058037131a2ee641e8230972f10142004b8d89921e625b6c4050bb12d6e20285d496af049c2474b4d8a5e1d8438e8b8c9697110c2228b6c8dbf1b7c3b2497f9236175a135c26b12fd29ae0df83009473132c4f7c12513dd286e4e2878493d31bbc1e5490b934624d44e648f3806a0f9218ec5fd063a07d62b7862c82c71564485416182c605840e181f48de30f2c00686f08d931b2438f84928eb310143f3474589ae12ea06dc0db0f591a962e78bcc85a30b44166c5370c1509be2e787588247048c24741a189ae2d6a090c2170c021cf206dc0a91009035e1e0839c816b0f5c22883f68153085c06b85fd03421e5c0908803059e1d1433187d3061e09a405487e1016a18bc31689e904de1a943b0875b0eca1b1c36c867d059a0a8c1a080db0dd729ac07f46a58bfa09a416789e70c16110428f86eb0eae23443fd811f09ce2d3205ac269059e085c3b6876b0ee61b1c47f86db0cfa0b344f382a30682110422380d10d4902a6134830f0bfa0f7c05a8bd1015102d61ef8269061e17f4317876b11fe02d420b8a1a8e8b035c0d08121100617f43ff831b16ae18b45cb856b0ffa12142b482cf0bfa182c28f852f0ff6145c26a8b4a84df0b3c10b826f17aa1b0c47986d90eca0a8c4f380db08822ee2054c0a90dcb105c59c41c98d8e08c20c0c4130e8904863cb85fd042e0a6c32f865d0fa61ffc18782c704d228e437486e70dca1b1c36d88e302420a8c150862f0c5a036c0e488450ad606025ebc8ff0da124be49789e697ab09bc4bf4bd3925e08c25e8c3d716712f3626d85ec978b173c2f64bc18e3a123a3acc4130eb11d7e2e7875e96e70c3c1638b72968b0c3c317482d86ea0e32350c40d105510665e284348343200441685fd0f2e09c420c81a116891066350841883430f7c13885fd082e0f5c054831f03412ef625587410a352d2e3a084a6905b20b42fe8b56965b0c6c452482d977a200c4008bcd1672200c3cb85fd042e2d2c22883d704e2100c4168bc116592f3e24485ca979b20043cb82710bfa085c06b862f061e1f4c33087ff099e2f2e4ca85d697931c1c2104a9589a62a525e3c0ef00652f16077843a978702ec01180529783119c10b829b0e96249459c83d708a20fcc1fb8905086a00d405d8023013e0e9c118801b058a0e745dfc8510c492ef640087970fc217f410b840516952ede2a28624976b19ec1f24b018bfa2c025c5c3a310e1060635e818096e305f428b40d781ae1eb25acc31b0432098c452415d84322dc206bc80501ae057418d8a1b842e0a6c57e88e196722d6220cc7ef042e0b3c14d8afd10021b343fd88e11716279c50d86c30db210625c5c75b11c62ce43174a1b859e085c11880351436047c14d8ae713ce147c21f8b8b0bb2175c20184c707ee17142534b8b8e961d2436d841991c60a8c20c862e91c3085c3f0844117691a863f782cf0536200436687fb0d42238447987650eaa2b9c2eb851f098e2d6e23f893291c30b3c40086cd0ff61fbc3508a1b023e23843b0891b0bae131c565c37512dd238609087ef063a0c7c14d8ae713ce0e8c22288728d431f8422089e70ec2246c41844fd818a0212225c9530c5d035e22587a304ae13f2045c0d7011513f627e844b02ba1fb43d183d70d4220843f686dd881a2d6a350c7ed042e0b3c366880f15960b3c366880f0fda279c21f86a1059e1fb4366880f042e08c401a868f86ea0fea225c4fd082e0a6c0ae8afd0f2e1f841eb831b04ae02a610b82cf1716200405a87610eb61b1c36c88e304620a8c316862f015227a406d868e816b085c16789e70c160e8c470844b015602d415182310d8e1b725c5c7e1042e0b3c0d08b8b0eb61b6447182a301b618ba5c5c217059e279c305843f074623845c5844b0dba02ac151444b88961a2438641a18fc2085c16786cd0ff60684565c7610d8e246c11885d9006a100c387c37507f106863f082cf0d9a1fec10b89e70c1610fc5c586dd034202d411886a191e61d542ec8403105506861d18217059e112c385870f0d42) (ReplayFast.packedGroup 6 0x36863018d9f997a1fbc6cec45508ae30345c34cbd997a1872575c375105612942548aeb076e366e0de80149837173c60d4a0d8b9a28325e3c5c70b8a03cc5e34d998b9e138c25e4d9782622c626cac5950c9d356e0758d5a9b27148c3d84d9189a612f26c7c4411429363626b84bc9b1724a42624d89812a0b02679c4f719e5361e07a80ed086d1abe4718ac08d571abc3554c3b995a1ec235dc95d166d0e8e34186870d1a1ab43968c3a81571d5433e874910ce1d2c36d88ff0bee0b2410c86b919ee0b4459b82a305420e8c05585230d06070c35d4d85800e10521c4c0070711360e196832b003d360607880329aff0a3c5564d7d8ed6212a6bdc0650005277e4ef8a149af327e44a98cf69aef05440bb4d758e121dac3194d738be6277c4c24c39822230e40a34d7183760aea6b7c8ff19ed35b610c8d669ad708643d24d6987520e726b3cbb30c1135963e181250f21358e07883329ac310f421a80bf013d357e00784649abb1f1c29787c29ab700a404f4d598fc211043f74d5787760e941ea4d55860a10f421a80bf076611926a9c5910c911b8637088a49aa30e341c783ad06f1353e003817a99e7001c0bc4bfb8a422fea054c22701512d5e12f8cf2939f08544e74a1784b2285a261c52916ad12fe05d801488c3130c25f445d88ba00442304bc184d22f026a6c62701b5352e2978a4a986f17dc61b40a98c4e02a25d3c217174d35261388c2a939f09644e74b3b85362cea5a2c5fd16892f6e2a88bda85a317dc1684b13878a2c4a699c5f71a652c5e2438b16948f17f45234cd5891233525d6c1d9175932460898c90990316246404d4785ce18826a2c6010e11350e18d8b369a8300d41214d3f89ae12a2516c001026e28b24eec2d704aa277269ec2210b9534ee08884c09a7300040294d3793ee172a5e9c5f7059e2f4a69ac2c90e9d34ce167860a9a630c546544d2f835206940af4d2d8236055a5e2c4d5178934ae08981429a530bb43124d27881e0fda692c1930a2d348e02782469a430a0c207804f1559347e19486489a37000468d4d1d8caa24da68dc11114593466491848e8e631d84369824e8aeb1cc42ba49438ba215fc4a14d17834a07ca68ac5251352123c689c2c5023e0902688c111028514ce29986829a1f06a424747338ad61ccc5244d0d8a7e1872685c0b10681342610a82309a0f111422188709a0b18bc06e84009a070b6c224860c9a0309841284cff8672046416147158ade0c8456b46738ce61c542384cfd85b214dc54c489587b6225267dc137048d210e29784c9108533e622083e099ef17dc164860a99eb0b6419f4a77899229da679c315114933c64fb887c8b37166c2464cef899214844e0459b8a3e166c31282c5067d33b604e82c099d714942474ce985ae08c2672c52f19ca123202cc413081a0162673c09d0875339638f87630c11338e37f89c499c32d1c5604cdf94ce055a015c02d0056172a261c5bf0985337602783f699b7081c2d84caf89b232ba66cc2ed04360aea63dc5d118f5335e29084fe99ab064c28d4ccd848a09040638ccc99a7086c1208cd185d20bac00a4ccf843a120c1228241094e12a406383b5199b06fc00a47318ce61cc2665c4c90ba90b4e304860d0a6a0b4c3414cc98b860af416180cb03620052663c285050e00224c7c407131d33161db80cb0029330e10d8c1099830bbc30f40d98842106c06c80ab169132fe310861d05e2248265ec85105fe188265dc3fb0946091a65cc153097932de2e78b68996b19542ca832b0c9132ce32c8a9e838b18b406981c5108932c610e8002995f137c2b34cad98ee20ea655c04900a2028260cc3d718322412654c21504aa092a653c0c700a5329612280271459328e2428ca18b1212ea64fc0cb017e0afa64ec5fb08d218aa64dc40f00a5326627284c0992f103c03e4c95874e0e6a649c261155d32460d78194991f06bc1234c8d84321c22645c2f7018a1882644c5570c3d04260628108990f02fc0504a3584b6085451a85d690bf217c2eb4c858eda320e38e848c990312142e884c498ff090c1238285028531f623783190c6124be16b861291a324bc4684c33890a16346194c7b8b12192263cc6530c9131de3a58923134531d623489cc98e7136c5bf405f80be11ac2004c7188d21002637c5890c9d2b062fd8ac098db197c2f440d5878a1452069c0d301aa18ba635c91b16d931a60f882d71495319e19f860b18cb23fc37341cb8bee182a0e1c1cb03860cfa631c03b07c92b3e3698ace98c30bb41234c5f888217d43064c5d8cba27fa62dc44107c50b5616a822f0347068c19f4c5989be12f262bc6e711fe260262ac1e30671314e0c8832f0585112e2f8844108d2112c617491985ae0cfa358c5d912320d02348c6b10d21267612a830d133931462b58a04989f2ecc4c0467f880e263c234867e8bdf198c27985ee97a72f4c3054c4d82ae12f2625c15709892ed609284cd04b61c6a5aecb5d0e95037e191824d01be18ba166c2dd05991a4e5da869298931144623c3d707f5311638486d111491b8647d8230868f09141a382468c231a2c30842df8d121b8416f49ef899627ba5d3c037174d310e17382ba98830b8415d498d8616119c327427384e62632057c343015e0cfa61fc3a107c102b661e8341016202b41f14c3d816e02cc1f14c3b83da)) (q (ReplayFast.packedGroup 6 0x4945304b9f850a341a57cc28504811be6243885686a713841a9467b8be217cc40b435389ae19ec1eb8c19056e0aac1a98393012a00541cc8625044213946f786f91036207c40a880d0f6e1e842908d488df32bbc31c8801167e395a31cc79d101220646a487b286a719ec60c82ab0c4a025415b83d70c72007466a843508ce0e041c28371002a39741858467098e2bbc6d58aef08ce0c2c26384e50df22bec1a9811f100a17c4317876d0e3a39821a9c0010382083c1a7835315f2020a37ccb9f023e1be458284910be2202c727c95f0c5d2e7e0e081e70df22c142f8862f0eda1dbc48d87390baa2e7c2cf4def890e04cc72f4dab903a20246d58c850c5d1be638c871f11c61d442ea881318a2208233dc63906f20c140098cd50df217142e0867b085e0f146f74e438c4a1874173866a9bdf006c11084e5098a04641608e4305c21e5c3ff87ad04ae395a33dc639060a0de400986f90b8a335411084c71bde10e472782b70556139425a811d023e051c412867b1cc7206c40f8721902a33bc406467b904a398c390867b0fc11c865778e608cf71c8433d8e649cc312443fd46f999aa10d421d82b705561be272dc241048e0a0c02a46f9904a119c110830b098e1394730811f028e34a47318e5b104a398c72c86f91ccb0f9401a824304a6395a731c80914c22062730c4870442397e08e84b7896e172a72ec81b1cb7208c40f88151216203272cc7e30fda1f943f3890b0fd11be637986f911c61c7c58285f10c5d395e3fd87fd195a200272ac7e11ca7101c3c04def9ca60e4c6f74e5388720aac312463989ae11cc31c892a9ca31b443a585d5142e1e22724ce490f6924ae2e8892a8c7311cc31e86391c9f10d41eb8379075a0f1a31cc63904420c141eb88a29c9b206c3ee8815101a392e1368cac9c931ecc3d887af104e32b2723c2f10029391610d85170a822a446c4ccd11b11390e0ef833881d703ac014806a9c8313a44994e3f827a09f41244e3d840e137c0bc4c8985fa3222630c21b18c138ee1eb8c1915a610ea362c919048d08c61fd83f3006a100c36282309c7311441eb8b630c3a15140b180bd018e306421d8ad307f538de00a81c3038935de0978d769c6b13ac6e44e338b8e0912718c47f0976131426c81569c5f04e41244e2d88fe136425e4e2b83be055a714c305071538163298e049c4f0104019474588fe1d12712c47f09ae2baa5fcca390a422fe2711c797099e1ffa710c2cf1a661b7e36f82a298f3161c63c4e1f89ca38726fbcdf7054138762c9846098b315fc62c4e1b90da130270cc52f0c11385e2db85af0372082270ac6ad0d0d384e2bf865b0c99292e0f88a4a9c23032402a4e0f836a082a5c5c1370489230e2c988c295b307f42d94919843e32c2465c1d3041521ee1db865f10f60dac1b380c5051a00540d98a53057d21ee1db81b9002a02fc64f82bd03a20884105853f032d1aae145836706d20804062801485ab15c434641c58096090a0e1c2f51195056e0ad8436834f0f5c482815b886a025443d412b85ae070c19f822f05aa056c0a686ab025502c616b85f10dd21d843b6891906822b644c081a7038a02c45c54e0d8b8a14743a18bac924f0cfc493822e9c170bbc5474e0984ce09843bd4e078c0217fc3df4e0592fa25147004e03881a13cc5174e018c3e187422c8c0c9bff0bdc2e182410c3e24dc0de83b70ac137f62e784e118d937ee09884a89bf3197c5b04d07825e09025a5c621128a1872280c13709550c7e3b6876b0e4e1a2c14f8500863b1d2c3a488ff11c60c74683831f05a2180c5a5868d05a5341e3a488e3063a1d2c47f82d10c0618bc236868d108a341c169418f831e007a6fbc17d023937ce2e4813305fa091a58dcdf305fa0bfc58d4df38b92091c6f983e902c618926fac2c101da02826f9c5c900a2091a6f8c2e505c600526f7c88b0c4937b6310861d05e2058a58dc5c5002a058c58d4deb85de28ca6f4c653197d276612089d9048d379e2e085c50b2613120d1c1a903453796050801501da0bbc0c382ba9b470adc6d14de384a6091459f4de18086349a6efc80d099a1e820d5c1ab05bd321e16082bb01da321a4cac99516d9377626e858108c1376e3fb8ac110453766229844f0029375e2e483d9048a3756097800297cb013c5f24dd3981a187c6e8c1bd048d373e23a801e9b9b28cc2b14dcb8b8a0ed41db83fa9b9304f45fe84a9076a33326e3c81d062a1f626e2c5bf0b822baa5f2cc11048a2f940dd80cb060d370e0df81bd049137066328cf69b7f012c13f8af29b7b13841c58387082600226ddc9d501570c340554db990a2145a6dbc2f105de0aac00a8893072e10e26dac0bf1ab52a4e07a8a929b6707840ab4db180020de400981449b5f113c21d4631862a18c26d6cdad104617d43fc4dad8be217ec3fb4dab903617c440e4da1819e36826d4c4c91851368665e8da11b3a2cf43e685d1197a36746d4885108b636ac6d08cbd1b3a2cf43e68dad003a00642c884790c8d36b66d08cbd1b3a2cf43e68dad0c92191c07a801f090a2c4a6d6cda1197a367459e85890f99065628d851503ba06526d5c9f715fd36a66d0861f05da32f46ce8b3d0f9a31ec6d0861f05da32f46ce8b3d0f9a0bf460683a90b12369628a8da50a31369e2df86410a29226624288989b4b12246d1c1db0329) (ReplayFast.packedGroup 6 0x114421f84c7095e2adc00f420f89ba0df41558ee11bb20f5c28783b310ee125c2508e89031630cc28b820f09660a9c4a44e899d120ce4766c0f51d993a2600e80191d1211f4771c9f1000521de155850f1dc237641be843f08a213741eb84c7095e062c242851709661cee44385ca895f19ec38f437d86fa1364770837d0942125c2878329065e0aac6ec83d71dc6134c1bec2ab1dc2143c19484530662042c1978dd908a20fc41d9843f098e0e141be84af09ba21dc772873b003d21de0d781bb043604e412182c1053203ac64b44af865e2b0c43b84dd095d1cee239858f0e7512be2df84af1142287243bc33106520cbc26384dd1dca062c43b85169dcb3924739871f1dca204c2f9881e9dcb3a1c72685d70be61d2c42e88069dc7083c15389bc9587086c5614ee185560ace26b8970854f0acc15381c09dbf240c2ea4edd8b962bfc76dc21f000525ae32f896a9d9f036c3e64ec793ce1ecc4f987b09d8b032406582468ec7006c3b14e5193e61f126b1c0610ef12cd60e18e3e913f078c323450f89ae143a320c409080a1df21a3c21f068d143e76382ab0a1e108c59a80f50c822adc23e464181ea227a287cec705560e041c2897107e2143c2708dd907ae131c6b180f101ce03b403e8afb1ca2000c019821f09ca3afc06d86410f8539465b584e509662bfc6d3c0db0f81358e762833a8c833594530450f85563b1c4b883f106fa0e141c084dd0a1e0cb419588770e76007a287c4c709c2376422883d7087e0c2c3368da703c619041998d6301ce03b403e843d0a1e39445748aff0005394640187c115f617dc76c860d1d9e23fc72887b49db30b3c16487a69b4f2dac32385bf0b86369c73d842b1ac63b5e01980029dab1f0c35c87d49da3070c1214ec785563b1c228843f1da13b4e08f84929da33a8426384dd0e3d1d8e00e833a8e3f3a1c3fd848d0e3e1d8c30488029d9f17543a588ff0c1a200a766c01b01da2b4c21e4ec792e20aaa757c21917e5369605f80ed013d0aae26b82aa9587334412342ab9b4a3a645618eaf1d8e3b0415580029d5f0aac7588ac29d4709842eb4da59d5e2b0e7518da5092e39ec1558ac301ea2c4c00f4ecb81ea007a561cea31b4a125c73d82ab1d92000c1ed8ac3003d3b26076800307b610da6d2cec705563a8c6d28e9906760aac7518da51d320f5c4278929190139b61eb8e6d086d3b1e7518ec5890a39ea761c2670f0536961828e71166a007c43a8435078a0de40098da4966b078c59a8da49d47135c7514ec1803e0f04673c3db19cd04ae0958ca89d271f24409881f10323a4c3da49db843e276a710c2171c413afe3e4882101521ed275ec1c3048d3aee3e5882301521eda759c217058e0a8a751cea31d660aac3428e3a9d730e0405a4d659aca1e9261dc25b0f712bbe5778c370f6630ec3d74e6d9cca39b275bc7c50f861f2465687c69d6b0a0c1214eb39d4638ec0768e6507ae39b2625c4e30b9e312a758c89500053a8e7518eaf860a0aac756c8750d0a10ea739c82704aa1f6a72ec67b1ce62c14317876d1236175c72e4ea385563a8c1828e7106760c1400f84731d4b21d421a4ea3860a0aac00e801910ea10d47518ea508f92666755862f0eda1c7448d8b5b1016204c4cc88189d572084753886916b53aa675485fd0bf21f12754c7cd0c02205a753c80f102e20744d188209d4b18fc30e4ea389ba3a8a732c0231cc93a8e2708e9e9d432c3c3e5860110293a7e2638e9d904a20042ea874b12463a445778e9b891a1fea748c80d102a266440d4e8b95de182a737c019003a11f2582cb0510452fee3e587b70fba1d5c3d0435396b61faa183c01100260c1a155c35317f63a6400f8e6f1d123a2c1554e898906128474442ab9cde2fec1eb82210df20aaa49ac7d505ae1eba155ce6f06a62fec74c801f065e38ec1558625064a19ec1eb8ad3086a119c04a822103b60c2c26384871d12047c1b884dd09ca00547418def1d2218bc49a876d1236397a49ac80b1042204c317893519d539be1a98bfb1d3239bc00f4e9981ea03b44824e9783e21f5274ac25b19593a4e2918d329d0f2bbc743880c9d23207c747c80d102a242c40d4e8d8c161f0c16787ae9cdf39bc745c4891cf539be00c8bfb07ae00047378e3a97f7135c5fd4e898442077c740c18d023939e6198801e97f739e41a9830b06f20c140098cd51d0203d400f8929064a0cbc5fd4e87902a148440d4e859c12175a741c8211cef203c40b87df103a09846564bfb831a119c11084c709ba138424384e51cb204740a3811f1a5219ec73b862f0eda246c5ad881910161e7c4098bfb0fb539de4078e7710413a0621c84350136170400f8e5783c62c5a33dc67b1cad39e626b8e789cff036c72f87c89cfb2bf42fe87ca84e71f243de82730ef139ee0f181db0a2d39e61a98379060a39c40088001003e027c0f1843b0b822c5a72bce57104539de233849314c21c64471862f1ceb10143f64e738e321c7c47187510c5e175c4104e7181ea03b421c4e658176027a1a9ce6507ae0d4c00d8001183239be04f80bb1cdb0e041fb4e6b901a206c4d188149cd31744262811b0b95399e47886249ccb135c1a9801d00360c1400083790022027c19d8e6188e610e272fcb3f0bad3976409880b1316207a72bc5f10bf22052608c27f18210d4e26e83529b57)))) (q (q (q (ReplayFast.packedGroup 6 0x170c2598ead0a2e0e9c1828431031600541fb80c705793bee0018ef98446172a77bc87f1291128626e84a0896f204c40387b11d1a1e6a250c4b1010a083c2508e3b013a12dc0014855878a131225bc487044238ec04a8371002a061c15d81bb096e3bda250c4d70962021425084c706f20c1400984e519ce106421a814710aa3be225fc221097d3be67218e9c897f121c25f8155003d21562e884731df2171c42a4ef98006121c25f84b51cfd3bde0c3811c9bcf15ac500485590aa26f2258c4e109ae021426e8de70962390a746c1251469379e26b83d709ba0c141ed80851d1a33540014dcf842a27ba647c80d0f4235243db44b189420f5c1bc801309ca051c18283db010a083c64780030b9217042e284b11b9e299c6f384be9b9f17242e085c51b9e0b0c08e842f096a193a730c2d71505053e2e485c5029d29660c982c289430214107821b094239841d983f11bb2334452c8ac29cc30e047304e9f84360b846084e8186ee2b0a730c08509420f5c10783f700a2012410d837119a2005477a82ba89430acc250414f803e053c25f44a189c21282258c09b08ea12c2250c4d7010a083c2508ce71a5213740018cd51d3d373e158818d096239846e744bf9d02007a250c21b074e0c1466884a10576278c561809d097e3bd60c380029dab3b547194ee981b62ea45dc87c30f221e943dd856b17f13b9e1eb8eeb07ed3b961eb8eeb1c762b4c00d8e64810b13840424ed5822e1da275cc24704820a1c02a4eaf8b9210ec20c8a029d572bf43064e978c1a3b643d289810f75084676c82110f49396630686091456148c3e386b90fb13856291859e90ef2c0443b87c49b2723945814bb98f8e02a43d94ba98f8a02a43d84b199b261eca4c4cba90f9921de4e687c68c830c5431640d587320352258c64f15de10e21c2c7e10f5a26243c042738c821fa42038788847317446f7421185ae1eea0ccc5c9163221d2042c4d70109027e083807c810b137425885b504220f5c1ed861d0c4a0de4162801107020e1404f866b05ee0d6c1b084e500ae02146b580db04e61e9204fcbb9013d04a670a8128831f0c343ec409f896216d410883db07ae0de404f80030b9217042e284dd10ee00640098199070a0e043128305041e131c23a88df0872193c4128a3101c612d408e811f047208fc3ff80851cb21754704874b1d6e08640c74e919d2e1e6272cc7c91016204c485c6010a423aba0c7ca610e121804403409f84220f5c1bc801300220c141ed85c5096216d404f85150a36063c0ca409f896208441eb83050b6a0f6c1bc8011013e10e423384dd098e3a444858e589d2312c410883d7060a16d41ed83790022027c21c861d0b8211cc31d8e7f803e39b658b8002842312c42da84dd0422006c20c8ad3072e1894478861d0cd612c42da82110832006c5698bb9841e323a4cccbb90bad008601080028423084425885b5041e2adc7488e6d191e11f2485cea91d56266418d87c90f861f1448587c693db0a643b4496193461ff2108c211096216d426e887789ca1874312866b05ee369a108c4b10b6a3b5426e820f08e62b4c21d8eeb1d7217441bc801f0022004c2728cb50b2a280c1088b1710ed12c626e84b112c217141eb83050a2a15a41eb84c70b12209440288011cfa17543a587491246238c73f862d0ffe27b4770418f813e063c1e284389d7714540ee851a9cff212c3e1496189ca25826aecc9701020a2408546138c2618342fb8d5c9a671f1c4f387b29a3314bc6994961896213741078e911cfe0fc46ec8961191f3aec6374961890a131c68c89610006087c57484b30a2e06c46474c6f8ba231ba73fc4b109ba0e047488371041e131c73f8ebb1a3212141fb8edd009201442598ee69d77121455b8c7b08ea18ec640851703b2007a74dc86915b539fe258843709ba0e047488371098e0fdc7748023000612cc2c48aff1a3339fc75d80db0e9635743e18d651a313a462428ab712e20de418280130a3610640c78194896313742588e8d87ae3a7a744ce871d4217543a5892311fe39ac2468e8c9cbb16540a984c49bdf193c5778434896313942584de382720902583cd330f592c160a884c49143175438fc74b12463a6a258c4dd070212c44508b05087e131c750871e92c308746f7813312c12c167448e3b1dca0fda577c3c315a525860d882469143131c4b88379060a0044009843508763bac20c8467160e280c0008143114239746f18b049143208473a8960896313741c08ea1041e131c25888a1087e1c7a450ce891c760fdc23a8e6489631744263897106f20c140088013086a10ec77584191142280c41288010b2a2c5c2e585d50c92066c0a184b10e9619b46f181e512463adc1af8e91048e2bba779c3150f753bc610f80329ddf12240c4851a9dcf3b9c00a4eed968e2c0a775c4351dca10ea774c437097e008c773cb6b000535ae10a8d6a9dcb03bc7324e5d8f92202c409881f0a4a32145804b059cba175c770874b12462c12770c31b0f952c1618d8ee10f852586410896116093b864c587c49dab10d474483048b6b11444b841ff83fe16d2744c4351cda24f600d8ad290ef066c0f284b10b95143e18687d4892f3b54306898514550df61408242855724f4001420f89c2083a153c18b0a35083e2728ee106ea0df4287820f05563b84193832509ba) (ReplayFast.packedGroup 6 0x120c6cb4daf87ae36ba6cac5d11b29322e1ab8c8a962b122458a4f1b85363c6a7e9c33d1fa53e5632d8f949f47120c7d14f5788a23d5a739c2271ce506662e28198971708745c54cb58ba232d25edc47f17b539f63138e7c998b06fc6624d4f8512353a5d7c545175d3f865d98e969e6712042a28f33094d3f7e60589ac9fbb0eac2b04fdb87561292667c137199d3f6648c8dc89faf0ecc2524fd58b9a19642f446e1806e09643704d7f882635fa7e9cfc504be1dda7e8cebb1922146a7e7c28f0bd13f3614381809f972eec327410d819a039c0864fc9851e06027e3c0ed1ad126b610c825f13593f1612a82590ef507260e480b09f87086438486d116ad3f0601180bb00a93efe14785ec855b084c15682429f7b0edc1d785b89f770bd40648f7a9f731ebc3c78a490f4d3ede1ed8f8b08793ed65b18fa718193ec60de8dc31f6209027d9c65d1912224c5a54945928a18827d8c02500a91cfe39f8ca89f5f049413488d095bb095c56e4fad876e159a23dc48308f53c5679a821f00923c546ec4a0d85022832516c21d14593eae0da81b7048d1c0e38182509f5304440014d15924623fc68a4a4187ae11445204fa78ab2115430e4fa584ae1ed26dac4351b6a10f2213c893084e153477746df843217dc1648cf7061a1b7a7d1c55b026a12aa7d0c8930c2a04fc2554f9f8c0213fa7c5c3c3073924466238e7b02c624443124f3984c21f5a60fca450c492eee00d8c1e81172eec0454ec79e723d5a5afc65516bd1d0e2e28893084e1d0a4dbc029136e10f41d484369ca312047c54d339d8e39446994f9d87321d0a041c0e701e2020a7cdc27d025e0922768c27d1da122461cb88909f330cb400f4aed8f96086439e4a19880628645764e218bee38827cbc011076e272a7cac587065619327c9c5f30c113e461988f8f80063d161ed8f4481c7038c00f4f8d875210f26b4c4371ad210f2482c905188e03b47324f8b8a2e32442554f7d84461282646c601191915e632985790a7e3df43234b71859217dc47f86db19ee0a8428f8b709f13085411844a1884a12827c3c7d519ee1f0a7c2c7c10ff61ff42928cf70fa53e0e1978f818abe000a0e5ced903953dfe1eb84371cca0fea7becf7d112626ca7bec00f0af216fc6dc81b1136939ee0078e7a9ef7170c1214f79865a11d43264f7788ea3b2235cc7d30d721f026d1c63f1b4610f27bac04d1a4d3db67b680029ee711441eb86210c3a0bb460683b507563bac6234f7190a2115c7b7c88f0c413db60c58cec9ed7103c1f94d2787ae349a7b4c72719ad2aa604a8aa91b113d9e3128eb51ecb012c4284f63861633626cecd9d19793d860c9811c9ebf103c66e4e378a8238da7aec6210b5a18927adc221058103a607a80e883b7076c15e49cb886a272c21c4d0d83060aea50fc45112fa343430e8921143e02f471d8c469eb3000402a4f5787ae0fca759c0871d653d563d28b450f4d3d262a18f489ea70ba409c821b0481279e3e089e70f593d4612d87ac9e9f35ac39e4f4d825a06240e04e37872e33526c0c2231c6e360400f4f4b9b120e5c28d4d898436362400a4f4985d2080c0c58f47827207022afc4890442157a7a2c2231c6d3d0e1928327003d069e6ec81a69e7f086c6688f3e9c8f3cfc7058e469e8330343124f3f857a0aec04a8f3c97db17f45f64f3d83160052685c7550cfa1d2c47f82db1a1618320adc89302b533d61cb83b883df07bc67a4d2b835e34aa79dc449187a183279ccc47081e2f0a79bc12519d52a0e3938836863f1dac18f8a829e6b01246234f339e6604fc4498bb69e6706ec2a28481026e30341cb81949e53094c7948b229e63212c3e3472b8e561dba797c449088e1a0a525c2c914953cb620788349e57100c412883515f53ca60258248906b0f5c41a49fb87b627ea73dc3d700a239ea07ec0fd10e53c9e17181b305753c9639384fe9e4730641ce4f039e062082790cdd912093c7e1ce8ce69d833b0444a4f1d85de224a676c22319d93c46694813f11253c3e66882bc9cf737641fd4e37813a225460082bd087a376406583a908c935c61eb8dd907f6326c1f94a8391fe2a0a6afc27f1c6d327e64f846494f739ec53d48bb9ae20502250cc011bb10ace0098d5e841f278c16081db032d02161078f11056631bc2e8864f15de164c6ca84a109ae02144b883d7095f22ec21e42b3894212bc22882b2895f0214250820f1e3a37647878f1d07ae3c4425084d71bb210fc21e809d09ba2fa426382a7095d3c7626b897109413c6e18d898897b32f6400a4f198b9210a46004f1799a2086c75c4c2f902e1ec461787d693bb1b1c4ee4f158272091277fcac3043606bc77f4f0f88563c3a365c7ad0d961e02789cdf1057d3ba67748ece92cf197c4b34f118942083c04283b31e22135c1bc4f11884a3764787cf0f10fe3002787c221030e0b0a786c3c50b2d3c2e10d85ca9e131f9c4e78786984317446104f0793421df2287c50f0f853c163d481250f2939762e88e5c9dff334415d4dc78c5e3bfc4e68dc69e070c543ed4f0184c209943c94eff929e1f5a55bc5cd0cae288a52cc9cf0f09128627084a094af088452b42b18562146a258c22114b107fe2c3865b03fd1286042820f09422adc61984b10442064c77ec01f1d5b026c16144b18942135c04284850962083c1c08eb11df6)) (q (ReplayFast.packedGroup 6 0x51e0a38feb1e8a136c2e78be90562365e2c084ba8563136c2e782b1044225d400f809b193f0b0c533c119098119c6033867085633fac7c74147828e365c7a28be90b9e0ac470d8c9f0006299c27084c094cf25c453381511be20ebc6de4c9f803a0acc2e784d509823b8c81184a7094a04441d98197193d3b8e2c58a969c37386c2708ea58b9e391a722c21b10ad386e0a38e1b1b2f186c66fc65f153d0ac60a385cf112a053c42c8cdf056219ec0018d9709c213043718fa914ce2b5416288051d0e1ff46e787fb203a1d84345871d042a12343d984cb0f1d373e406881b0f42373c3db4d97912a173c26a84c11f52299c25483731be1337e2e78ea5028e053c44a8d96829f197c6a34147828e171c2438003013a3d1444a8c011125051e0a3814f0b9e138425d83bf1c8a337c7a280030dc625c46de4cdf9c8a051c2e7801d09c213044498cdf1e321b8c77d4e45828e173c27084bb0b16053c44a80030dc620143fe87d30ff60c5472287fe9d5b14843ff473f83e21cfa158c8950b163e020a3c1471e8a2fa40a385cf09c2391c7a2902b05613a962708e47898212ec0f085969c373d146cbc5cf20561384158ce1b1cfd051e0a782b1028e21642dac4550b6a0f546de4859890e3ac20a3c5cf207e051a0ccc56b0fc9056e5d88804828f0ac40a785cf112a056c270873b0b92000c5c4859710b2066415d82ef19b2051a5c4c4bd02aa046477e4a518b9e2e2473f81191d590ac615888c5890e121475884551dc50ac62e7903f112a1b8c001415b82b61724723854b072e1894158843882b7172c0ad88c50a9a1892436c4c110da12ea0a7c4d508fe173c75286691e8a17a40a784c11722000c25d86e30222162c78b8290829f13542e78ea50cd217a47a2847f1722053c1488d971e7e29441b9901e9b2f135423f8f1719eb04dc0014a519e7e0dcc2a3897719e9053e75286690b9e3d1426a847f14de053c1598ac91b2e408c52884a69b2f3d1452b8002829f135423f85cf029e3d14815801f1b2e000a752c4d508fe173c788801d09823dc43a283bf1d4a337c6de889506e6000c4458a669d4b11fc55181511d493dc61e184ba99bf11544458cde9e23135423f85cf208641047888f70a083135423f85cf1ff240fe4498f190e753fe67ed809502c6129481f86249ee33dc42a28baf208218643a08ff90a35410e23f8aa32082053e7ed809b003e053c69e8eb0a08315145db84a5207f0dcc4454fdb8872275c1d38fdaa07b1cdc3b089d113e61e6a81dc1d1057540e60d98ceca06f1db481ac7010df9053e00c801d10ea04c40a74d978442365c2af5033800624ee111893aa06317c4317895314f9216644a8858a05f12040c58c150a3521be816886f094940b625481bd094940ae04d8f450962000a814c3290c95409e40e852f101d4096008800f0acd408e1db85628e2f096438b50218516198c27a85e8a03f0edc252461b8cbe186c6a34d3d890634f20edc1db0581075e2dc85af03ae082280eca7d20371ff429287fa83fb07f40bc4bcf84422f3a80cc1d903be0aea80bc38f071a0eb41ea426b8f821f843e987810f5a0b1c13550158fa61ffc40187fd1cc21eb2809c8150f6e1f7440d8bf90f41404612a825d0f1d267e12a899e9547115c449816315450c260df83089ee33dc478e46ab8d56186a807c215168d22361cc888ca01b0a340c0500b827a2be2804c5cd0cae28927b6c7fb0ffe1ff4722c7330f2d38de10d848903263db4722857b003e026c1608e3719a1401e31585f110053db62be81911c892aa61768f6d112634a42a58aa8a00b154449c50038022400a78bc4a709520ed478b9003801e158a800c00f027e23227ffccd1002a02541074ffd843633446698243027e012c00a4d898a8e3622788c4810a8a3c447fdc4ab010a129a7fcc42b057d368e28e88751b453fde60081969feb11d4198864a9fe708543454f8396c63e9c4454f1d8c3a3c7430f4c539f06088c04e8c529fe311d47c84fef88263efe27c8fbe9fdb08545d94fad85663eb27f5c65d197e115422b888b1242187a7f4c62f0c560c2c2b4855e9acf08546b34fe78032026c21b843d07522b2423282c101923604157839c9fcb17dc2fe8822969f17f410c8b4e9fc7194c6448893128b25144d94a6f850a29ba7e7c9c500f226b25d0cba1138929fe331828b040e2aec23e80f514fd3f0e2a28baf1922145a6a9c32b1aa517be14684130bdd263e4c7878c9f43195c2c38648949f0a3c5274ec78cba13d47e74e5987620f526f2c2010276353a498c3d312610c7e291831e85a70b441694dc78bfa3f0a6aec0071ab930ae1348c2a8e67148439940a38002028a534ca69028933862fd8ce08dc3085437049119f42244230dc61b14e936fe17a8dbe863f180418f42d38bee0b4a554caa9002936ee3138dc69b0302746c04d5d881e3572399c5f90e651cfe12a873e949717dc52543859caa0e12587cb0f1cb1125e5878496814737940514c3984c236ea534ca69187139a62288ec69cc317cc730420f8436083a43dc4871cd1186e30d887a9ba7004c6e94dbf801e36fa5ffc21b17fd3e867d08fb49e533ca459f4eff80263bfa772c3f11dc93b2607a8ec897a7085c5e94f7588a63dd27c1c5911f052e7e10e8b9e98b3174462c4de187b237826c6c47f1b1937361db8dcc9b2f) (ReplayFast.packedGroup 6 0x26665f48f70925f026c6b448e79026202c292881e90ff0b5c4cc40698b9a138465180691b6e173443f8fcb10fe0f5c2e684e11ad2239c04c801f0b2a3654494846091cf0f5c2708003090e410c37c487f87ae10342e684e10bce194470180691b6e11cc23a863b10fe000c24386f9023612f243fc40d07ae13843af8e251d0e21fc77283f7084a24ba3abc75711ce28e2497c40d07ee10fc7128e8709c21d7c129886d0b8e00cc02d8b0d189a3efc497881b0fba1f2c186902a925f34cc3b0871d0da62b546b5824d061a143c6b2849490ff094c20683d707e60fe421f844f006a0f541c88cc7125e200a034c5cd081a13843af83d71e2221fc8288c9f20a6006c2c98e1d0976055c2e38eb100063efc0b7809d00d20e341f88032a0a70f5c2148002a0a321fc1eb8f110b9a103427085e70c7e000c111809d0942413e71d83f2a09b40448154d5b9b6a0e746b480111ab521fe1eb889d0b9a2f3c43f504b804a0892824c333208f077c230504584362b0c17481af0581410e08d84c09f8f3f1c3274fcb8b263f2a5b4c5cd0cae2da25e9c25917a5338e3dd87dd0ef6338c0e5504182a6118281fc57f05713e461eb8223013a3e44034889507da00ca819c3310ce3026c338502b8fba1e8440687cb0f6e07c409282c7042e249a80fc3990555405608580c1018a0fda672c4cb19c9404e02183f899c723fc671475d8f822fbc3c089ad05921d743684ff78f821e0480a8feb97ae26b2674c40d122d24be49787bb17a61e9a497c92f1ad61d843638ce90f5924be0e5892f0f4917ae20885ea9fcf0a147a94645866619147e34c05980a3d5a78fcdd9188d3c5e1eb84511ee618846028ca707f53b0620684f90bcd36de32c8db71d2311cc4954db78cb233b465c801e99db0cac6104cb98cb211d41968b548b1b163465c4c1d8f7a1bf43bc4b918b9e07745c8801b08ea0cc404d8ff5183a31bc3288f451fe2088415e8f1705d631343384b9189c207745c884730b9e2e24001801f0b2a0cbc49d81d908c13136143826e9713121c110801f116e16545c44b9183ba327c5c884e118992e460ee8c9f00020f6c04e8895003e10f42c983990726218c5c84c9f865e3652626c003003e173c24381dd0b2612ea158ce91067d07760a382b1090e12140ee809b01ea386a0eec1dd0562121c0a385cf189a408423e8e6f02ae3772626c2b1090a121c2e3814717d202746264ac9958e2b2478f41dd89c207741588485090e171c0a385cf08fa39bc00183c5013a3b042308d3b02ae0a2c54f8c6d069a0acc67641dd89c20772626ce6f110129fe4638ce683bb0ac424284870b8e051c0ee801d00060274440c3391a7507760ee8929110211820eec1dd003e2946230800303b224ea0eecf0d03ba40ca158c1471b6e294426d82b114fe03d404d80190b9e327c2bb84b11899327e5288db7028e026c07a84db0b9e386c1108c9e9f1f273c3c04e1b8032000c1118d3a94a3051c6db809b01ea29442588875028e36dc07a809b14a212c42e78efa93c317c44f0862a94a336dc1588e1b003629427c6cd2b058136de2708db69caf055c42a4db78b9e33fc0a342b1828e173c15884db0b2e386c1108975003e026c07a8c9e9b2f0c543ee4cff90da165e1e284ba8563051c2e78cff0562386c11086f9085e365c00c80f50962165a6cbc5cf003e063472b82c29a773fdc1614cff828e173c00e8855078a12ec2718cff1a5a172a67fc01d0036172443a842f19fd33b60cb8cec942f285c3c14b958f72285c3c64b2fa02620320ccc1990fcd2b563ea8b2f0919263e4c787ec94cf062c2a1851694a308840008019064e165e2cb8a5093e32e5440744279a76129a0a3c4271fd6051c2e28487090a2fa404e8895085210f4159801d07262b52214c09d13e222520a3c42709b6173c6cb8db70b9e109c26d84291fd6051c185886d0136299c11084db0b9e12ec26085690222046416082c505d62324402867b0c5a1dac47f901d1005299e2148147084e3fac11085cf09b621b4193809b1b6e3c5c53382c09e2f2b244eb8ac780222b1a6dbc4271b03136c2e78b7e95171f4c65487ac8853109c26d85cf10ea365c2138feb028e173c26d886d064e21fc6db4427884e007421485c5090e1214001809d112a10f41d48a8b17230acc56ac465032e032c6764a8b884e10a42e284870006027421e88950752121400e801b028e222c6768a8b14ea0ce2214c427028e0c2c6c084291722138477e867b0b9e13040888ad5097615a478b8f81851a09ba78bc8050c5a1db437b83849dfb0e6477e4f1184421be2395c56b0e553bf62c588be8853360411085cf0b962e440a7842904421154449888b030f061c1604d81884e00742e78d810786312c7b84d8190ea0aaa5c8c147084e216600e801b0671109e21385c5090a2fa442c809d13e33e344f8442789c2051c6c084270b9e391c2e7886d01360c9c110819305822e447388cc50a352e463348d57072e33445c883051df31b8c6de4b918b9e17a45c88ee38dc60a426dbce451fcd36060a38f4309c2109c2e7886d0136000c1ed8e45086e10f456483a908ca000c0648223118b076c6c04427918a1384213488183c6165a213c5cf028e386c11086f9084e391a395c5f909fe1cac5024427844236dc21381930c4a22041604e1b8b9e000c158c3db1df1))) (q (q (ReplayFast.packedGroup 6 0x8dc70486250a3e17643a587270f823e7c3fe41c180d207043da881304621ebc1aa41c1830601a43d78a2b0ba20704460843f06ea157404282311d420f5c31c83570b26007c6b4809920a50d5e03481c106ea230421f87af04623a840c18639145617441eb90570c9e191c199835106ae286445748c187ae060c21a81c115a601a43d783750aba021411889991bc22bec45747af83820f5c0c18451086a2b4c1188a410ba23f2a0e0c1830382230449741c180d207043da8813158a114411883559d261d6c09087c88383060c1eb87af087a355c0348ac508a228ac2e882311d4215742278dd9087e21ec0ce80031f6e0e74323864f0cda18e41aa834d1c3e139455881c097073a1c47f87270c123efa3d7c069158a11440c18a2b0ba208c47508e870aba376421f83d71706000404c801f004606742c9892b07f2193c336840306aa0d343d781c10e96047c47f8f8697072b142e8823108a23a8421f806907ae2fa42e582250236326431cc6390ff52b160c1892e8f5f17542ec825b0f5d29a61448ac4925f0f5c7b590728463060c118892f04620dc40c183d708a210d4758887b873a0f0c43d49af865e3432118c1830462086c03483d70ba2327c4de8487135e28747f88a178b26007a4d7c4511e6a000a4d0c40f00023e424c9c331013630024b9c8151036203474a87b6925f01a41eb85d1193e28745778593095d24462648806846308c40c1845100d20f5c2e88a1d11bf164c49788de8c6b17cc27f86351d15237e64f801e84630f5c0c18437012a10d444a82311d622bbc43d4637844623420c1c18306ea18dc460cdd90c7711fc26b902c8c6f060c1ba83d7188e18dc46088df0c763baa46fc18307ae18dc10d88d188fe26f2460c3751e6a2304488463783060dd462383d71056103c5e1843b0c6e18ee2e884d720b918de0c18e390c7618dc3a2450f9e8229142b08a03142d12862ca8388830701a40c1880087131394820418388ea11cc00f859503050a5610d84a083ef11447b9861d0c4239a40df8560830711d4239801f03ee060c2288425089e10fc1eb82951d420e2410f804900662c345f282530506143c3a58e230bad143e743892311fe1824735438991be07de0c184510aba11cc22783d51bb210fc23a80690a1e000400f8f7d07120214750897315f61fec3d6863903ee054c003817902ea094c144811f1d6e234472649739d423a1c82089a0871325cc201838915f525ce7508e871d12410c3d786090ec2246c4c9450f88ea11cc00f818308a21574239844f07aa01a414a850f010a000c2e88be912e5143e21f8ea11d0e26bc57d89a10ba2143a4d7c40f07133a843fd83890c733a1c59f863913ca323a4d0cb3f0bb21d2c47f8609191d0a56212844f00d20cbc77d8cc90c91060e23a8473003e060c23a847300d20f5c14a8f5f135e087c79a804906e238ec1fb80930702005450b8e8715f611840a4892902a63084591866d0bb23adc75e874b0e92047c4918867092a1e0c10c89a0942f3d046068dd0935f0a5446fc3d70ba216ee5f48cb10b95143e27281530006121c25e43f5902a1f2c09087b6852b060c03483d707ea378457d85bb06e23b9471d83f701260e041c18015115e01a45c190591c120a54724874b0e923adc49188670a1e237c28f86250c3a0b140db81bb036218fc36681e502f605244d7877491bf1234264846102a618e2287c50f142d16ee0348de115f611cc1eb8c471dd60e741d585bb115f3a8474490430f5e096c45789908f5f1ecc26487ae915f23fc74582cf04b63ada0e5c8ff039516ee5c184bf946218921fac3d710f6000a0c6c0090715060e23a8473003e11d4239832f031a086c1fa8cd120d60aec0c18ffe87eb0f5c10d83711e6a22ba1adc043081e0fd2118c3d707e6326c623418d831a0cbc23a847300d222f43368231073a37c483a42318cda0f5c009837114d212fc0018223013a24ec0ed81d903a20b141ad90770f5a2cfc7438c8f07e608c420185bb153106360c683d711be34a431282c511160bbc17883711ae20fcc6248de1080600d470490590e96249468487aca0ef13940b9418d865e157483b8cd912260634342507788ea11cc734839d111641d6673906b000539a61eb8371075639a421d507387ae10dc5e18c46a0e319545b0506f840604e40bd4135890604d4253506d82c6005431281bb094d290632a8a40a0d7088400f818d116e0aea834c2831b91419e30e86211ee629ae5228a6aa0cb06fc7ee4b838caa2e0a604cc090c41418e04c8d68a0c316242e8864718de12140348dd908a23e745158f990cd9417e2c48485190224a40ec8c7b0b5a145a82ec47f1ee22b4c252900310dd416e36f87daa0b338242ec50498ba2412432750578ba2415600d8fc6a0a72fa4828c83f0005410e40d84c9101940e6100836502ce0702815c80b0f3e1f6c5fc87b4893b12740424f878c121c86390881a945717442ca8d950c8e0cac33648379d0e3a8447f87271f7e3a2c51588371f0d3efe40d881519ae2032615c65b19d92fee49288ff092e2fec40641cb83961eec3e1879118561e9250fc653143d28a651487d2960f2c1c3e04f7d865e3df40014efb9bb2113c228842503063c4c3364db7886a22544cc4d338006027421e83bb08c2055c10185b3037e40e24ccc5d113312b5623f8d3d1df5) (ReplayFast.packedGroup 6 0xf5c21b809b116a216a03fc093010a137450f83d703060dd41b8807f1f2a196c0e584351bb208144b2801f1d9a384a0e5c65b15de2b4c1e889650b5e08142b2418d810a0ca4709407f810a15fc0c6818306ea072c21f82950306072c229818d1dca024c03483d70ba2193c76683d71776356c03f423987a20e3a0e5c09307ae060c21a8ad3031a2eec11c418d8306024c04283d7031a2bbc2c38585095d06360c18371010a024c26e818d1bb20e0442d832f010a0f5c2e884bb003e121c699418d8126060c04284dd07ae10d444a899915a5060e049808509ba072c0c68183052715fc042865b1ef23dfc6ec820512ca007a0c1c1cb0126021426e83d70306114c6ec82930aa604d425681b500060a7c2c283d10b650a7e831801e85270a4c0c1843f031a0a560428a1f1d4201a46b58afb053e3f8440f4293810a15fc0e58093010a13741eb9057081e0a54042418d8396024c042818d0cb60ca4326864b0b0a170c4978dd91326007a0c6c1cb0126021426e83470306114c149818d0b0a40cc00f418d810a1374049818305260d1c22781cb143e0e040c64293810a287c1eb89a1052506366ec845309ba007c1e8818d07a2080c2d9830903660f1c2158f5b00050d1e0e58093010a13742078347089e0d6c04d83310702332432585a9070d0a4e149842886b7021426e81cb06b50e0604d83311992193a1adc40f05290d1e1eb843701360a5600f829387a20e1a0e5c069010a287c04983d7003a00647ca8183087e114c6ec81cb052626dc6b480871cca01fc57d863b053e0faa03fc10b081e01fa149c1cb0306113c00c801d01260f5c1ce8d6083ff103c5f141cb8126327a0c1c92f0127021426e847308ea0a4c00f8587068e2e140e5821f0092024c6ec818303f20d5432d85b0830701a4042829308e611d400f83470b0e2e140e58093052a10fc1ba8a1f03fe16ea049c3711c76339c7738093002a07e40c18b2683ff0a4c0e58049043e01a40428a1f068e0dd41b8847308ea007c1eb840f1ebe405421f8425052a34840198be500b6094c3d781490ff607fc40987c9103e261410c873083ff200c24b8761123607fa0e5c347010a11cc23a8293003e161c26e83d70396114c6ec842507e207e41ad865b065616c43248cc50b860dac1b3803300e62c7a1adc1cb010a287c149800108e611d400f8f7d068e10fc1ba858700d21374820835b0f3e1ed43e4880b103e3ebc3ed435b96821fec5fd874b03ff2f7c3cb41e5800e05d20e5c347170a0dc4042847308ea0a4c00f858709ba38ec0ff8093002a07e40e5865b0b6e0dec77341cb810a11cc23a8293003e0d1c1b88e3b012600540fc808703fe01a450f8375170a161c2338de11dce2bec1bd8381164e16dc28f81b30c7e07940a98ce303961ed43e4881f061a38820e5d059191e072c3a54347852602141ad84e9068e087c79a80491bb20d5441b434780d20f5c149835b068e2bec04284e908e611d400f85870002287c427843f08a637647be855303f23a8425685b10276200432d887b114b2d042ec487b8e9623fc74b8802909f0214274858700020f5c0ff8c47008e3bac2a9839d095a004c1e98ad902810d6e14983d706b6087c79a80491e5a1094586803286b702142398475003e30ac042847308ea0a4c00f835b00023df421f8a1f00d20f5c1a385ba86b702142398475003e30ac239829308ea007c0ff806907ae0a4c1ad8afb010a287c14e41ff810a287c04e8ce704460cbc15e839d07a60eac0ff8ac68b772bec2dd429388ea11cc149801e906f04fc25647af8afe137423046398aa639022ddc29f0f92207c3ed87891fd6125a14fd0590e9623fc24b8802852b0cbc14a429d8ff6200475090591c121d2c3a488ff0e4e219c3fe88030f8214944d48cf70a0a1dec14f829d11490fae3e4881f11ce416a149c3eb010901fe6ae829300fd0fae5f4894302aa000a0c1c1bf037a276a042c183010a0f5c2e8906118de12142c4884f1d32362a118c4cd0f39060e0428231030611cc23a801f0b220f5c2e88485113a247401283f7070212ea118c231010a0f5c2e8906118de16244278e991cfd08c6042847508e617442c48e7e83070214118906103050d566628dd0868f103c809423188e611d40c1801f010a1644242891c83ef39cc41387b4838313c46fd419d84b6099c3bb4183810a162424285d107ae311c44e80250006046c26241699c7207da042c069100207041188183033a01a41ba837106aa28ac2e8855d010a3b941eb836308a60fac2dd8d5715de2b4c43d864f1f963874001838f068e05a40ab45bb8ba20f5c21e85bb07ae10f42e88d61003e280c0008fcb1c3a3b440ab43638ba210d46f78aef15a63b3419986471332070c1a88357843e090a1aacee507ae114421b8435127a143a0cec1c1033a0f5c2e8847f08f60d365748002833b01a41aa855d04623a840e08f2d03060f5c2e88a2b1e560d5c21f8dd9089e0d342b48593003e18e4179832d0c961ebc215887b17063edc0ce874b00ce176407b8b2306c63d1a3d7c43d0b7702642dd463980d20d540c1823103820d342b48f2b1e5a416441b874a869b01a42e883d70c8e193c3368351069a2bd40018f1511350d5e2e881c107ae3cd42dd4355838208c40c183d708a231240348f2b120a3cd45208f2d0ba22fa432785cb0ad2)) (q (ReplayFast.packedGroup 6 0x1d2c640829d86fe1ff2019c47308ea00cc00f40ab89aa0d1a03fc261132900ce2398475006601fc2e6848509c221b2049c48509c6163203fc801006612142e88069104a11d4239807f053a175203fc0930066121403f85d100d22d7c412859118a611d423984670e961d2447f894d172e016c58b8c8110ea076428b851d0a3e10c473f8803160e271410f8e270f01024e019807f185617440348b5f104a1f9c3f580ab0baa1d24433806918a61ef424285d10b2211d42398219162e320472e8875029207643ca85170a3a099428f84311e0e093c61b8e7f00b61ea40208ef080ff01fc01985d108ea11cc82f8b7e80ff00cc03f866d012501fe4008033090a1744034882500fe17642ea84c70b1a3c0214ec4c710d901fe019807f006631ec019874910ce12142c88c53190239740a481d91b72145c00785450c2e344479483ea8157121426384cf0b1a1e52019c0330156196467640ab900201a441280331856174423a8473015621b423f87ff0ffa1fec14e82048157131c26b87ff0ffa08143fd40338066161c05585cd1f42136c82343538d1a0b6434140ab806611d423985d10156134c1a340ab8ba201a4412803306aa3f8c26e8975000610a41a9880b0faa20347c280ab0ec209dc5574353904a20042c383891d420d4c7c2876112362ca42ea43539bbe0d4c57687488853161c197809d1276278c0e88cd107a616cc66283ab19cd0fb63a5874911fe3e1457643558ba200cc239806909ba25d4001842f092e10a42c38d6b09420d543ea83ed100d0d561aa87db0fae2d04300899486ab0fb440987b106aa1e6a250cd6b08521f243d287c31aca1e445a084cd1a92265451a851f1d420b144da44978b0e0e22217c069065e02741118c791592076a214c7e90f9e1ef43f187a90f2a0d5616386cc831b1d744014033806606343ff87fd00d200cc5c8842906aa00cc0348b910852119c62687c1085e269c3bd442f9f9e1e02214c59509c21f042508d6b06c60fb6300830d202216f436b895908c10e060a4846086c735ac3dd87a70f261f5430089ee86b701a43f04355989a39520c6c595152d04860348825040900ce2ca803310320634405812109960d6a0c6c5d108ea11cc1aa4121806604840c687c910262064485880a806700cc14ec5d108ea11cc1b1829d06aa202214ec595099a0a721b1c5d108ea11cc26784c906aa02ae2ca83890f3100ce090818d0b2a1744034882508ea119c2ea87490eaa219c4a6867d06c61f9440887d70f8a2e5c02d8b1710ea3ce40558219061a286c40a824b029213142e38be908fe010401984250a1e004c1c4879b0286303c3a7436380d22094090818d0baa1d2c1b18c8d0f8d0d8e090818d00d220942ea874b06c632343dd4363824206341b18069104a17442ca8b1710ea11d4239838108fe172c10f8e7e87d728a43e043818baa1d2c4918595070218041c482050f3209dc1f1c21913290e064d187c286ff32343e0436380d220942e8847508e608141aa87e2831b16542e8832f043619240c6866d1162244a102cc770ba904862e88595040a048440988190f6a1f243ed8601042e0b1c1b1880b1b1a05240a9879f061a1cfa1b1c59513de0d6e1c4879e824308142e8806908ea11cc090835589ae0d1e23f886c8243048414ac7ff052713243fd4121904a17543a4829310221ecc09087c6852720942ea85950525081614a820510010a56197818d0ba211d423984d7171218dc0014205865e16542e8847508e608142638294840b01a42ca8825040a1ecc4048dab053b0e243ce420580d22094102429597122942102c06908ce0814197818d0ba216542ea8749129a1d2c475840107ca016c01a8e6d013a088c01942938e96248c1c481f8840b1f943e787a91c961f8a0fcc7fd0ff61eb451c879683971884535861c831b17242178852810b0f8c3f04069810a01a40c1c4dd0ba22dfa085c5d112a9038e00c801d0ba21214436409398f601fe0ef8c8080d3021450f83d709ba024c03f80691f2a196c085837506e206340e181cb086a10f46ec820512ca0a7c0718da506d5042e049808500d2196c7ca807f09ba3cb40858dd9040a0a4c179821b0652264c084836a8217024c04280690cb601fc7968e7b09ba0f5c21a843714a6042c482818303862f620c1c3d3075616e41c582070011042e79680850cb60ca417086970c9a0dac00485ab071501a603f81831bb2113c14a83f1053a01a40428a1f06ea10fc2dd80850afe024c03f81831bb2113c14a83f1053a021426e810b07a22eec32785c306aa3eac2d9410b812601fc0c18dd9089e0a541f8829d010a13741eb905707ae356c6b483f11bb2114c0858a03003e325c1aa81f906fe16ca14ecac3208a04cc342429583063764229807f010a137414a8553106d0a560348085143e0a5403f8f2d030610fc2dd429580fe3cb40c1844f1bb201a404284dd143e086c6688993135e007c2c2821b19a226bc00f83d1052a2b0c1aa81b50b650a5657d843f07da0e4400482030b66147c14a905910010a563a588ff10063e4c3fe418380fe024c04284dd03060a5477283d7086a2b4c00e837106c50a561eb8093086a060c569808509ba36da0c1c0850afe01fc1eb83f3080639ec04984351ebe01a404284dd143e060c482864f0b7e21bc14e418381260f5c04284dd1b6e) (q (ReplayFast.packedGroup 6 0x17341f182ab09aa417423f8033086a10f41599023011e3f5c00a43638b9a01a45c88e910cb23f2a155c07f07da32e41f185cd00d22e4401982ab0c8e15fc74387d3171e0632155c2ab0ad20f8c03f86571d0e0fb465c85cd00d22e443e98363189a06321b1c7ff0f823a1c3e98ff71fde2cbc21487fb0f5a1e5c76c8bc0860f26b43c542ab80fe01a4270865707da32e400d83e317223a842e680330c9e0fd4155830b01da17142e483db097a05247d487ff096e10fc3fe87c113ae00441838eb906c615947c28bd70af112de3e98e87096e143c6268e55100619dc587450f97f61b442878579a0222cda2b2cdcf1029143e65487a4896f3a843f58d6d0f7912867628eb887eb173482a43ed87da038c019892b003d0fb61f6807f00d22e440718a1087db01fc2e680e30066285c32743e380fe00cc328886316aa24ac2c483ed01da0f8c26a847f16c63e9c7ed8cc512ad0f8e1f6807f0066218c2c4865112562d5445683f507b6000c37185b507c50fd6019807f0ca22d541f68cb900d2218c2c4892b1722038c32243ed80fe00cc328892b01c6007a1f1c61d0c424194738435b8ffa1f4c3c082190c023f7a169c7eb0fce210c3f1408b82a2316203fc80100fe022c1ad83990b1e17442428f9d0a3a2eb426242d185a23cbc169435b86b601fc07180330ba231bc2c4801f0c8e0cb43368b7f090a162426f85ad0a2e32041bfc11902ad0d6e03f8589011601fc071848506b615147e1849d1ca10d6e034882507c601fc019808b06b60c2c5af80e30666305c1f68397090a17440198b5f0af20dfc3ec87d50f7613242ea874910ce1aec4138e091e02303476e85c90e863d9a1bfc26116da1d2443384850ba20fd410c837e87eb09845b6874910ce12142e88c81029232a412582510f4a084c0308c0d0ef23b741ed87431f5218947b2824687c701fc5af808b00d220941f143ed9ce21d0c21e43e3890a174403487bd04321f3c13085d90e92219c1bfc95d144d0d6e03f803318dd022e019807f01c617446378589090a0cc4323801f07323bf47ce8da280ff2004019808b07da1ffc034882500fe00cc04583ed06b60fd41bf84a11d42174401980690f8208645d187fb08fe0f8c12982650f2e136437d8dc917fa41742e49003076a30b2250cea100660fb43e087fd0f5a1ffc167825b15650dfe1ad803301160fb42e8807f01c628742c984a105c2086c1bf44a1819e11d63d6820584b608121fac069104a01fc019808b07da0d6c1fa84751d421f2c10c84b708fe174425085931b060f8c12982650f42136437d8dc917fa172480183b508ca37ba25bd04316f111d601983ed0ba2038c50e82e10436164c1bfc37f003d0fd63db825b0bb21d241fa87b704b617643a588eb00660fb42e880e3065228747a28593003e026c5f489730d5210dc7ed843913ae172424e83ab1a762dec16143ed8ba215fc32d86468117022c400437f81360cc415e408b88ea01a403f882501c600cc20b85d106fe3f2c3ff857f0c9e0c2c1998c17011612dc287874b07da23fc269847f1fb610fc35c450f8ba217642ea84c71f8e171443a84bd02a23c0225bc7cb0fba098410c8b6d0e920fb4433895b08610dfe2e8837f0afe01a403f8825096e1d14071857f0ba200cc3278331003e143c3fe87d313aa1d2c47f84c70ba200cc3fd8985099a10fc3cb889520a5143e26385d1006615fc327830b00d2377c36782f10f1621d400383d11aaa0e2a25bc069104a01fc1bf87fd0ba215fc3a285d50e96248c401898b0ff512be2bf84a18ba21d1224bc13710e911d603f859900d220941bf88030f8230e43e9437f80fe19b401985d10c8e038c7fa8a16853b06bc0cb4205842a265203fc0330ba201fc32a864b1256360a090c4c9040901fe400803301c604842e88fcb00fe007c14e882706fe3c0214ec069104a04842ec829d0e950dfe23f84d915462ff47ed808f02c501fe0908033115a01a41bf87e710321f1c3ec88110c02086403f437f900204843fe8069104a0dfc3ea87bb043213243008b7886ff098403488250bb232b41bf87c28557174427290570b8a07964fe8874824317440f281211f0618f43a2412183ca0cc40718a17006622b43ff88010ff600cc45682ab094204843fe42ab8ba200cc03484e509760bc42e2842f055511ce0ab846085e3121c41f420d960a000a0f2c5d10066193c2c984730b8a079426b8ff91e32224a0f2c47307b617242e880330c9e15a44568069104a038c50b809b1c36264c48982c3057a08340898119058a0bc4338849703ca11d4118c4a1103208c440444a195ee2e343cf4497904a131c272847588ea2064404879d1d1a1eca23ac4b7205617543a5892303f111ce2e8803311be193a071c0e30b2a00cc6ca81df09c21182045cea10fd61ef43f287cf0592275410c82610e961d246858a990db6219c295852d0546022c126443188fe3642217c3051aae0d546c2838688531f0418687d2868f09843ea40e380d20d1c4128019006617446ca8a2b193e165419581df1b1a038c1f684291001038e00c801d20be038a214c5d5098e41221f6cea107d90dfe646874a86ab355c714434780d2209401985d11b2a327c2ca88ad196a077c6c683470faa1eec3ed87d9099208642ea874b190235143eb4347806636540ef8c9f00d2209440082610bb2) (ReplayFast.packedGroup 6 0xd74121442f8512001c2728d7700050c162728304884b0cec0b2840f084a01c60208070884b0bdc1448963075b3e6c76d436d8082000a1a4c02905121c4c124835d1a9d0cee01482890096041c389416582ca00a45348105000e0a24040804f09ca10946a8416582ca001c272838f079a0054182c1390402353a038c07100050bd623c803308f907ee1db845e82cb0a24025810b820e2ab2079c9d3172d01d640087ff10062fbc3fd8d59108501c6097821d05ee396a014c0290512001c2728d7700420bd2014c289000e13946bb8d7b000e0a24272802d01e601c40b48075081e104c00f80290386042c12481650982171c768410b83861394016801f05a601ac10f896306f20dbc1c583d10cc900a62728007005229e2016c15303f605e2014c07105a603cc40284e50512001c6bb8075081e104c1da83b30006087c032802d0052258c121830509ca100c16282e11cfa042c0bc815306760db43328865164d042e103843b02150b4e1698b3481e7139420780710826100c144803301e609246a782c505ee0b840e1820706920d7c63d8ea102160b4e1b986fa821712e4169880d1036332c40f40f38826139414480071aee103c201811f027a0eb416282f705c2070c07981fb02ca10ba079c03309ca05e40a9810b065a03cc7098c6f1d42398c169cd590ff61ffc4218800821700cc00f88c3079a042c1c58ea1076a16cc40087211ab211dc33b82d2875b13940388289000e35dc03a83ad085e05941b2832d0af110be70e842e8af30d5c03544b98e9623fc40184779ab2184a1d6c01d003207ec0bc892906c90bd61448007155a0e3c1c68107075a070c717801482d30a247bd800702d205e41ae807b1a420d7c53981fb040e170c122812f05c20b144b185bf1b9217042e8880505ea10be6bd801e85eb0d5423085690b160f146da8e9d10022ce48218d5913c105a614485c3048a04bc7bd82e11da2258c003816502d235fc55685d102a612e400180650676007c1b683cd0cca0e2c1da8b2682d30a242e18ed1048a05940828f7b06c215e417a8d5d12c616fc6e48a7305e60b845d682c50ba2054c25c8805003e220c540842f079a3a1c1e3846708ee05a4818831b0f8115e6003807502a6007c1e6838e8acb15a4230406580ca0414389456385022c922a1c4ed081a3712287c2f70cbe187a27cc4f9050a3f6225bc5cf1355122e10d824319a601446cd43ed92fa168c312430d85ae07c462b833e832b120460a84ab027e04dc0ca83a9002905a60b488130066208440c856b101617e423389cd1ed21daa0b4c467006605a47478822852720443f387b30bf208120b4c1690ffe0a4c0198467104a17543a587491246238c75389cd0ff905a63ff829302d2119c155845107ae0c34133825b07da257c43b89cd0f0a3a7c3d843ed88062bec66e87ac861b114401985d70e961d2449188e310ee27347218771100d0aae019880482d305a423f846700660aac411881f0cf61f746dd82610eda246c5b687eb07ae175c2ec84c708062baa155c16908ce00cc18683ed00660aac233866b1f6a209c40288770e9a1db2212c47f09b20a0c6e485c310d90fd61308363880a1f3a186c169006619ac7c142ab806619ac71c416988ce00cc0b482ab103a206440887e70fb217e41b1894e8557119c019830d05550d8e1308c6b0ed90c362338033061a0d8c3fd84c907db20845a787c886c700cc754846706c6202c40789f10faa098450043638066119c3fe836308ce0ccc0198e7687c7165c723436386662082186c0330cd6119c78e83630c420bb418683e31222204a1f1c7fb099220843da89cd0bf2403a1b1c425112633140d9888882d3119c01981691d520f8c1b1881a87c700cc33583e286c7208c1b1881e87c711448334363902a1f7482182611bcd0c36741830d06c62734199876d10161f5448d8ea286c7204c3eb8ea311ca18c2199c521190a2732186ce8313e22e4c2b5831510263ce4751874b0eaa248c33e859a82d30f5c019866b02d2206440d87d904c211447b98c090c421ecc1628f8882d3119c01981690557208c40f88150fba273482188e51d4505a6019866b02d107ae12f8788831f150c56f85b0825704fc25340e38ba2283a068c4d917f9029e06880a70dd502ae09d88c8811f07ac346407f8de2284a034c1371ff500ce03f808f0b122a5c034807f1722038c019808f18de17342c486470cb20f8c81f8333182e0c2c24284e1097a05240558e71086e3ddc1cb85c907b6054408c81110a2e159c00781bf1d722e446b584850ffe04ac82687c116e21b442bc412b8fba1eec3ea879315ba1e9a055c2b31f5a2eb428b408f80d201fc155847f09aa2e441f18033207e0d8c0558cb9011e10fc3fe8fdb010e1f4c3ff87c11006148c36f408f80d201fc1f18033207e0aac26a83630156023c23f887519722e44095851f094e047c09b87d31d42200c74b8b1913ba1d82095c03300fe0aac1b180ab19721f4c034807f07c600cc81f82ab09aa0d8c055808f0b92173443a83ed1972122c5c88ea107ea200c30487610eca1b1c369867d0f8204ac7e68e550ffe1cbc3fe412b9ad60c340c787b3202204aa186c30d202234d4095878e87eb1fac3de87e70f2a0b2469a8c650c1d0fb623f815102620704253811d076a06cc2b140ab8b9a02aa047c06900fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291415782c08d9f086c17681bd1a56050c66c82c1085e1b5c08b80ed0022291419c851d003a0e6a1eec6cf0dd634a42ad854505da086c0d98b910dea1bc47e0820f145a177c1ee887c8d9f33d463041b38dd634a437a82ed0366058c2ac8051091631842f284a307f906ce0d986eb1a521bd432e821b05da1c1420686cf002a1584028819318fd1b3e37a86f1076a0ec47ab86cf00121b7c2f183908e0b1bd43758d290cba194432f821b05da336416080ed0e0a090c2458cab07560f5c21a8e6f06711c1610d82c101da331c2f185e50672007472c838e83671bac69486f50cba194432f86f104360bb4009800f03663f9c2458cd905821b5c00485e30bca026c19c801d202d1bae37a865104360bb43898c870dd63bd451946eb8dd6128237ac2ed0c421c1437a80330e2711440ee470585da187c31083b70d76086c0008703170e00545ff80231ba51c0e00780c918fd1bd6176861f0c420edc35d821b190e06cc5198015094203240898c7e8de3086c1768287048601041208cc31722012c36b86eb8226000a36bc21b05da1b5a36fc21b05da0904121889b1a56014436bcdf519b11b3e10d82ed050a2e7c6f1824309160124028854b17fe028400c80ed032e3362366c65f0fa51aee10d82ed0c3e188446e81630ab602fc7628137041d1ae653687e28d53133479b46a58bf61c22350c54509022ef219bc4d9066d19de2ff8ba28ce311a406c466d99261db2326cc7108d22362322c40d02c903f618a8255042a03f231fc5430e8d18f65ae85d88c6f198455f463180f6184e14284b68c1f12142bb8a6681e703cc5b645bda01e253a1b2ce0f06c916ee6e08b308b6b173c23f8a970b5b36cc26045ab8b8617040288cba8b530bdc2a786610c3d168e1d982471d8a0fc422f459b8fda1e343ef87cd080e3f3a2cac5c31e1d14c648185d689733314255434b899a176c4348cea83df09f47a9418d896e0a1c142818d0696136c2e788d703de1fec4028bef0f0212e4517875b08061652231c00f08c507be25b82850c4e01ec20681ee8a4b1b4c23c44b789b6173c46b818d0d4a12dc3af85250806200c3f086770d711496292875f16d22e4459c4525989a12dc3af84db0b9e2da446b88030fa620143c08bef0fc240dc4a744798fa61e044d687c0831b14c414284b7031a200a150c3db20a106362e784db0a6223a40c6841106960a1425b814517221f0410c90091fca235c6c08bb31f09063626d85cf11ae0d2c2989009050a12dc2e788e908061f4c402878110062fbc23c86f50f0201844028c710fde0c544018bef0ff610fc2d186d10da61b6c3b6862d129e15a42cd818d0f82147c303852504320a843fe817d1109166e10d859a8b4701844028c710fde26b45ab89c50f82084c2cdc89517222f442bc447980c2097c18a87050e021b5c3b6825108f218b22cac94d138a119c81f45318a6207ba2c8c5a9071d07be26d834b03dd14c620685308af31be400145658eda1b4c0ae45339a221302298c07b087e00cc32b8945028912e635c8609130a147c3fe84850aee30cc25e837f0a2d01ee1a584db0b9e235c03d8b91167212e40a28dad0fa620143f081ef129e100c36a44b98436197465f82ed0c3e248476280bf1f1911e60a4856480f7136c2e788d7189a395403d8fb308cb2ce423284778fa63f3c3e04465884a1e343bc877f0432338203dc4db0b9e235c62687d30f2e200c3e0835b15e215dc03d442f85820aec0768c54884b262478d8ef2879b2cdc6b18250878f000410e83dd0df10dce584882286c311a4319435d94c609421abc62d0c5611a418a87d08697173c54a857f100a2fb426d847f06961e5c46b87d3098205242c18569062a09740ab8ccf050e1e0403087030c590d2e51285a317f907be2e785e718ba17b414087d311d2331c143834a80f72fbc3c08061100a1f4c18a85cf0fc22b3c37487610eda07bc4a78a3d16722e443e086b90592111c03d434b8ff6200c5bf8d51071e0e343fe83710b52149425d8461031a171c243815719a240621a4c88b0677221c15e430590963bcc31642d38f5a1f4c18a899e846b17e42fd87f2830f08840c341e99bc600520e4c5310a6505a61ba840d0d420ff42e280350952047c11a41658cc6247a0a2cd59100503f616b81c881073dc41ce407b867e0d040f480fc80cb30ec2ec4057802a058c49c403f800e0a240168029040e38f46a78151003e04140a2803f001e06f40d781bb027640e41b7808301e20c9c1968661081e01ec02b80271b6211946b580f506160e2c2d4806516fe201414f8ea111c1019618585bf0a2e3b244028ea1167218bc3b588ff100635644f3403f800e00a410382891c7a353c0a88145002a3ea4144803f00c9051600983d3028a0dcc1c540298512001c014833b09ca00b46bb8305002a05941038169003e04141b6807a82d30f4c53c8581076a16ca0b2c165081e104c212833b060a00540148007051213940168403085e087c0208065003e0b4c389816906920f3453c8355023e0ed41ae817906ae0b14170834b06c22eb423b8519078e3a8440084670c921c844028e8b12a621da23bc35705c20b1400384e5051200b4217804100ca007c1a4811f05a605942098425080615a42c9858b100a19ec40087fd0e423a2c3fd875b19de238c7984357851210bc020835686bb) (ReplayFast.packedGroup 6 0x22c203bc0590aae28cc449865d0b9e179c201822500ee3b1c22e902103c20dee59c87ab0e86166a0f0c5cf0cba078415cc2b90afe0d6632480f50c8d0ae600f82f50b0e0ae20f0cabb10d501de2e782250cba17a42f380591242031405f85571466224c29f8cc5087e01dc148836b080607845888461090e38aa0f0c30b0ad215fc4328b39064e35ac14f8d750e9d01de2f385e903c20d642e2848700ee000a1acc5cb13ee143a0f0c5c7098212ec0f08d2c844b01642ab8a3311260dec66289211232089214fce070f8a180c3f942259d8a1c0c08b8d36836f0a1412140598b9e016432e861d0c3e032c2f485e706b2094c00a8c0d11e2222c0db85b1157215a4209840d120a2dfc2c184c1053e08942e58ee310e9089608d8224853f05240198ea907b60a7c2128467100a18cc3b686d30799016632e861d0c3e032c2df85c50bce0d6400a8c0d036e16c455c840d00b224145bf88650b062fa45e3829e86b319742f480cb00263ef422c83af06b2075c22e8a2506010dee32e84e70a9e0dec36685bf0bd2187430f80cb036e0d6400a83b3075e28840b881d68d9b153c273865d0dbd16e6366861c86f7153c273865d0b720dec4bb89568f571ee43bb87a70f561e942348fce86f7153c273865d0b7216fc2f3861d0c3e3ef4065801506f606ec510491d8b9a196468f491384360bb463082c1004602ec36b48df9f32192a2d6c4e92009143e2d684ba8123024400141fb8c4207ec30f432f85fe0cba0aec65f05ee2d4c2878b870a9a237a03cc06104c6271403c815c82f711fc142813d01a205ec0dc891289fb012c27e4913827a30920e2c4ed1f9a16fc2e1812b11b20bfc0e2491193ee11ea487c0f505e913be27789c292170a046fe49058c3a2ddc30f48cf88fe27d22d1c5a30c49065635d8545197a237446780cb0329011602280028257156c095490382ce0cda47ec9f71a79239e7e08242878b0f1417a41c5850e0712012c2490482009465848e186d20dbc0ea820a91bf03241408fbb14de2bca350c8c707661a8246cc4ed00ad230e26a886e9183126c1fd43c3992a0f0c28b457d979e3bda2bdc57b0afa007a3a7c74f0f7122d610d82c0916308646058b36915f25fc3b0489b8a2e0f0c28d48978a2e14741d5839a90d3191c3248a231d95164e03687d3062a0184316864d0eda1fbc36983d7172211e20afc1f10996057a22ecb9108ba0bc4328886900aa164c3d6426f851e09ba43ec2c1057603b419c467f890a29922c9c7ef0fa6201410a831519c10bc63f08b9108ba015421f85cf09c62a74147867f10f60bc445e8b550b260bd40778e1b044227dc37c432f948a187a178c331065e007c2c982f11c3e24ac1de8e3102de25c41c5487b89c621b62e78ca28cff2e4440287ef0f5a19fc3c041e38b9a191c32581e30662285a434cb9119be1172355cdf10cbe1aaa42dc04700051c5e10a871690a7064c7ad484f96021f02421c3d9000617140e0c375038120fe204878684e7135c13984030f9238923f4c4a7094a04fc48747c987b2000c09b8aca88171e1c20587e6875b395c00f420d89b21fa208ec5c9194901061d68041090a09f408e8dd5041a170c120411d875a010413e8509023a170c3e4411d80821214410811d0b923b7208ec00302a2047241bc32705750eb613e83ac82d712ec0b584c480e309f417b80710f33246412140718f3205cc0258070904301046ea479985ee09f43cc8821043e258c1208045037a00541db893690430bdc4108f9b000520863cc81731c2224da3ccc4e50f311f4613387868f330bdc13e8799075b0eb412147998f3221440228cb10fa120463ff87f599963b0c2ec47d18f32214402282f704fa1f223ccc7990cc20bdc0b9827d0fa224643f4c47f1b911f465228fb10ac11e660b9879907620ed420a83868f33173c271879c82e709f448c81e9076a0edc3cc817305ee1f266ea82408f3b197c47e455d8ad620620b9c91903d20ed41db87990df609f40018151025e121c08e81730aba1424272846082e7137c10381728f3301241ec83fa8f1f09040248dd483d309f459281c303d11e2641087890fea1f242348a5b16011e166d6874b0e9223fc47186091bb51dfe2bb84850a8216cc3b8c3a50a291d7622088a88e9f263c44b8b648e9b12145ee47438c4e2ce459e82151dd91cfe3fd84cb0f2d1cc64778b008d532e64354472f8222055a357c6af0e911c866ec8f5e8e0b0a0c2789069199e3b6a37ac62b039e18ba378c4ef1fa91bae24085450dbf187425286cd8766255a1eec51b0a2e0f0c1cd42af977619241e2864a836728cc1f48df280ab06cc15780550dea086c17683d90092276c121813f0bca28cc1fb42af85da086c37886f50ca21b3c59c880507ba090c7e089e306160aba1eec2ed04361bd402a81b3201600042f185b483671bd432886cf00aa197432f86f105da1b341ee830b03662012367c05500021bd432881dd07ae1c4c44a8ce71e6a2aa45c243dd80aa000410d82ed1226008c77f8c7e83672ce40d982af9caa1fbc3c08a5b158106ce000821b0092276c1218c7f050a004c0de81af208a10bc04b8339003a0e6c28c8f6c80ab1bd432e86f104360bb43758d2903660f743678243055e0152367c6f507ba06cc5c886eb1a521974328865f0de2086c17682850d9e091c75c82af9f82)) (q (ReplayFast.packedGroup 6 0x7a024c0c91466114402481af0dad166e1738d470c3e161e1db836906ce03140dc80148af313344cb45619a3a0edc30f44bf809e347413f8e011b8628ca250c47f09b201c45fe415d82ba37fa1d5c25d042a0eaa24bc62108b62e1a1ffc5fb0b790f8e1ff862e87ab0f5c2be43ab824a02c21c9c215174902c605882d715490dce02780e486ab0124001431f95a60eec55a409981ae103404c42a1908212420eec5c714122fa20eac86508c1026604c856901ae138c2e785e718360a2c112802f0066160c401866910ca00cc1eb81dd08ce03bc15081d5087e413a150c75b11c6401c40241d58c12183461783731ae624d204cc0d718360a2c01784e30b9e179c019838903aa026425d41d588c205bc1c783d10cd1026600f8be9090e171c0178c1b0516200c11283d70b06026415080f503aa34ec6b58ee507e610fc7f042b988220a3c60d41dd8542414a0e5c31f1095035e2e780d7204200bc0e5803303ba160c4018f850ec235ac34540d7839600cc0ee802f0b06035c40142a187b6006c8314249908e0b5c7e9876681af035c57287c0839700cc402803303ba1f0401786130ffe0c6c743872b0ff906de0ad884a81af201474388030c161d6c04ec8e30107056c029c84b0f8100be029809d112606dc06b82fd005e04e41428af90492087c708402f89c200bc04e845500a6016444980d705fa072c48c83790df236f41ea83bf003a11ca017c09d08aa224c02c85cf0066135423f855b026a21d42e583e310ea020c001802f0879035e029803303ba0aac6b582a10066016402981dd0ffe160c21280d6854306dc04e845511260164029803303ba160c4b589670cbe23c40dc8a9f02120a043ff8d6b0726036c5d487c30f2227bc3d2410986de0d9c0738108839717241ed84a10266000a04ec09d036f016402985cf006607742c18f81189a3fbc2128d6b1d9e2ee406bcb47037d027602c80530066077404e82a10396246421280d7100a0ae41d5808700460d5416281b6875700cc02981dd0542016404e8425100a0f6c15c81bf0eda1c0421b846706b630721aac1bf0ed61b6c52387c0837f31443fe40d780a6016404e81bf01ae072c019891907b600040ee83ab0bc217943b48eeb00120d521d5c00900a613846a842b9892e1f62112c5cf122d072e150809d07b6072c21a846700b2014c01981dd0b0635ac2cd8b471b75072e150803300a6077406b81cb1f160164029803303ba3ba42718461029208920e5c3ab097d035e04e83db0b9e11fc2e5802f087610dc06b8b850022230a0dfc2a10b9e06fc26a847f1f6a3e9c2f4808305720a420dfc61d0c4206fc150805900a6173c01981dd0396158453783b5076236f224bc81d0f8e371c3c342a192ce197c31088f1076a0ec454f8dbc813b138404e42378d961f8204ec05900a6173c5f4809d0066077411b89670cbe188447882a11c8d0e4e40b87b9103a203c4f787a28543006c2cb8f96846f014c5f4809d0b9e00cc0ee82a109aa08dc0b18eaf20da189425385cb092e28c211bc053054213545f4809d0b9e00cc0ee8003046e165c26084390292046c7d480bb017a091c11242378066016415084d50b9e08da15cc4d50b9e1b8c43a841919fe10d2150c05900a62fa404e803303ba0e4c1508a450c4a02f421c8e6f00063c3415c8ee8854300cc02981dd00b20e4c5f4809d1dd2014c271803303ba3abc2e782a10b950e4e02c8393002229147a0439380060274270805900a600cc0ee85cf090e3a9400d859713950afe1428838813b016401985cf09c202741c982378006121c723409d97d2020a029c45107ae014c04e8c491dd608dc31283ab1eae104415f8bc31e450afe04e8f5700a6290c228823707ae17942ee8f3515ea000a11bc09d1eae104422883d700a63124521865f057e3cd411b8578857f11441eb8eeb178628c47914223818e06ec11f8300813b014c7728b808087010c00140538b0e1b3c22883d700b200cc2df84110bba02746249073178639bc60c847d1b0e088c0298ca70bfe003c15f8d3d032d088e2288001044517fe0298ca7183d027622883d7013916fe22883d707e6027671d809d1e22000a2d3c7d70bf21f7a2c1c58300663aa45c883d70cf63c44389800304470f5c019809d0446225460c8e6f08fa361c69d458780661c4c5c88c050c4210444458a7f1e2d160e067829e89cf23f42da434f96160d3c40a44778ca2351c53a8329076e1aaa1e6c2c103b6065a1d9cded1466156c6604381846a205c2ff87f886f72d34424434f8bfe1fda15cc1511b3109ae3fd8ead0ff908963d68215044a09ac47d83ea844b3f4c7e287a683c331ec07180f500f70abc17a405989b6016203bc4770f01016603d865d00ee2d2c2e785e900b2248431082fb0bce104c148407b8b9e01ea0eacbc717d1035e21d80d7086d01ee02c89210cba01dc31082fb197e01ec29f8ea91d8e179c5a58d6b081a3d3c361826a83a70f64829407b8cba01dc65f80591242188417d82af057101de02c85570cba28cc03b85a700f61734324864706b217a41a781d505ea082422e82ae80f701dc02c85571466224c32e807b08ba081c2e785e7044a3b1c201837a80f7016429f8557112628cc03b85a70cba32dc03d8b6703c208240e9846083c3094c59c834f051a186c14f88051ad62e843bc831b0702) (ReplayFast.packedGroup 6 0x272464e42f189da04ac23283c30ffa0bc43d643c389022ebc2a28741094a0f0c28d4465825607165c88da6825713b402a812b1e6600ba095c47f09da04ac46c82ff038a24641208247008a3b1431085df12210716276812b026e236417f81c5123201141be80551caa1192200c87510ad0ef6027876886f303b40004353869a064c441885283af004c1db81d685e3266c32f880501ea160c3e98215062a2d1c502416f8a862dd40b7900d0cd109be541873482df2dd431f86690516019a07ac16f01ea1ffc270815b0b9e00cc2b48cb30fa63fbc3c087fd04be018413787ad19d2356472a89f306f21d82137c583108d05be07a84e10ad205bc0ad87d30f2e00cc48e8659105a1fbc3e086dd04de2e3c3d6872b0fc22e9c3c0416f8f2e03d43ff85cf09c215a42c181f102b600cc0b78c4d0f5a1ff412a837b0a4616ec3fd87c11b1a0ef415788fd02ad05be07a86050ad2138417883bd1d0e0cf406f815b00661ffc0f885830ffa1fbc3c087fb0e7e15b40b78443088a320c1a943bd8b9e21246c643538dd21d8436583530c1505be3ff81f101ea160c0b7829b00661ff43f787810ada27cc3ad87650dda19f43658bf70ef10de6380840085e30cf406f815b006603d43ff84e10ad2160c6ac816f055e211c3d683c708e50abe00e801905ea327a0b7c1f1067a1f0458787650cfa2cc207ac56909c2173c4018b6f02b6218c2f3847b0ca2103407a85e905ea00742cb8e1d077a121c0ab8cb302de0abc1c582f1180e0de2424c40d1c4a0dd4050811112dd211e7f68838880310044c68ace8fe71eb43f987808a930a342a448418b8e121c1aa8ed48bcf19442f348399cc21ff2416c2811fa9209e140875e8a43121c1aa43938f2e1ff43fd87ad0a420e4a3f9c259042a31123e6ca33198a06e408441b7836e20123e2c5770a2d1f0e0228ed68c871f0c0ed84370c8610ea3e1c09b114d1eae2fc856b19ad1e96236868c8ef32d2420f47698ece04fc5f387988ecf246412245a3910e234217eca3305fa168a2d5c48306a9168e519813f0d8a28cc1f8876687670ecc10d85ab1466114430a813f0b46091c3b3cfa306a916ae10d86331a52058c2ac80510b562b0c46085ca8e9f2e443e04611859e18423a1c52f19ed1cae12b82630eed16162c28e7916a90dce14183728e4310444ff47138cae173c0f183bd10d11c0e22089828df3239464e46e3945e036a06bc0330c622e4406b8da68dbf11bc68246d78cc632da2bcc21904ca15e232dc65b0afe0ca445e41018e961c1c33840d381a60402236c46d063218ba367c4d50d9b103441646cb862603ec1a146c395fe0d52355c28b0ebd050608881408cdf13b44994549882217b214fc549053d19762fe87c08c6b1144733866b0c3918ce58d813701410f9620283e48c37111c2ee4613863228ea2ffc56f062e18b22e6c83b120221222c9ca1500f200cc3e641ab987a06aa2a4c0331d51127e60a87e8893b0d541fd447d80860fda23dc65115350f6605085ca8493089c124430d89f618d20aec05902b90b46134830c857f0864596426f96ce2092061c21d057d025e1eb87208007025c0014027804e000a050c3d90005008e011800280030004050406b800201aa05cc0c30172214a125cd971045039e07380cc843f19642e68d530c8e192c2c78f98828f0234258406789da10341ba8009071900ae015806681bf2bc43bd82630f2501e6571860880cb208c3e587a100f21e2a020c041008e12042e784d513f601941408ccf0005019603280470082173c24089fb0066151429e80cf0cd2266c5b38805000611ec54b85690b261e02020c49f008e037c020880081bf20941ba8f2a80830aac03287c101be094c133826504c2011c019854500ca033c24080410baa131c6678003043e37243cb40418a3e1d2c47f860b058a1f4c3c080410f2d037e28f80330a8a14f403280cf0bb21d2c47f8609087e1d2443388e315320b140238c150902086418d884b01be092c5448149028e39ec2d5849d0981051e3ff87e10d1a0b42023c06500661f0406d8549028e151c2a28caf008e04c456540478a92051c6ec83d7182a000c023868e828f1514032851f028e1f043d688030f021f8401b8bd2828f051c2a2853d00ca09bc019847d0b1b2e3c7c0866888fb00cc75f426f828e09bc40042c38b1a16fa0a3c7ad0a8a200c03287c10ba6209428f825b186d035666780450485033e7f28afd0f95019603282c31721019640082c3093e00cc06a814708ce305428f85ff08fa40c40678e750ec2246c032447d9ea2025416288530066147c30d80f50c26223423e4613806610fc30945ff982a025418585ff0c370b1419d4613904a17643a588ff142a20122ffc0d5093e147c0678761123617fc3d640cf819e182a2ffc2c304b620c2161c147182a02542a482c2893f151440142c387ae376421d8c190a1a221c48782c287b710fc2ee414781aa305404a80330a92151c2a2851f1e42051c1ed8853058a37c44018825100a17c4400882715310f6e60a8095110e151475885ff0006331406483db1189035660a80950a92151c668861310a6143433785490c26142460a80950a8e3344429821b03b62a4c00f80d5111a2954762872f093e1182309c4811b123d2a06ac481006603542a388591e7d17fe43a901e8bbb101445545bf94ba))) (q (q (ReplayFast.packedGroup 6 0x248c47f848f0b26201c71b87f084cb045c089856d023106b66ee8577112d051666a83a90231040628e83c1112d019601982f70caa019204bc4e5090a0b0a047c01d0ec60d9203ac265005209fc03a8033011e025c17b86550b3607ec30f810706dd025e1328075011e174c41285d900661d2c0a285d3104a22a43f0408f806609fc207804f1d3e2464122872b12c6070c1b883f907fa171466283a91fa20d3c027827f081e24644b1872b03860dc41fc80a117160ff421f82a5010a1d2c47f8709043206b2042cbdf0ff501d603a8085012e0bcc395408580ea099413f85d3104a201404285d90e961d244758101011e1ff433d88e30fc2200c51e85d3104a01b4113844906360c8434682a28637174c412806d044e18b416a82a38d32318a047c67b0ba620942ec874b11fe1f844ca8219035a023a11ad01b0c1106b616282e10c1a1f2a080c5d3104a17643a588ff02020b140e182e1072e39f40d687e10c1a265410c87ca835b39f42ec874b0db610fc3e0821906361cc41518467010e10e2080c7e1020200d43cc41018ba620944c3408f8bb21d2c47582ad132a39f433a821b1a8102161328075005225b43a7874b11d60214047843f0fc2174c459408f85ee2efc5db8dbe810b1ff4014826500ea25b43a7874911c61d4439c82f7100a021421f86250a3e040419187ff0ad61e5c711808f0b3a1bbc1d083ca820331443ff408584ca01d440285f9005225b43a7874b11d609fc042803512c6084c38440858ba62094042407584ca174c59c8075020220940d682350ff20e042038990870300a42cd42358ba6209459c83810cc208d22cdc6610b5236fc0fd4235846a09fc2ec87310e92238c317830b0b361f0211acda104690e062e988250bb21d2c40187e10eba1fba0d6c5d3104a0b1417082f7028a17643a5874911fe238c75588051dc2376a080c265005209fc207804f1d3e24643958963058a070c6d6837107f20ff42e2843f0b5a1da44278823164214c203ac26500521b54179872b002609fc2e9882502020e047fe81ad036a244c03a46d59672099401486d502020e04170821b04160c9481d46d584ca00a413f840f009e3a7c48c872b0ef2258c6af82c5100a0dc41fc83fd0b8a028421f83b707523aec3b94381967209fc2e9874f104a1d2c3a488eb11fe238c36a82f70202086c5f58963006a012c4028381087e02121c0cbbf0c4a0e040b1862f1a563d8a080c74f167220143a488e30ba6209459e87310c5e1bd408087be8dab174c6d68665100a1cc4317830b06ce0b1417086d48ef30994014827f081e013c74f89190e5609144b18d5f058a3244402837107f20ff42e280a1087e23343b9cb8b10ee1da63b6876b123623fc2eb8eab1bbd06ae20281aa8e9f2db42eb8795099e1f9a395c91918210996132872a82bb11042f8815c86df0dbc0dc88e08e5700a43cb42a5805209fc207804f1d3e30444b18791058a070c3d085f704320dc41fe843f184d035648c80d482770a9409d8a3282ab120c0aa46d58f7a1f2c62f87be8d970cc415e8a5700051b160c98002820b04146bd8a688cdf0d5c5c883048c9b14bc3fd463f8b8a13022f3c2fd07f60ddc60686c48bbf210c71245bf908620aa012c13d004916ee04880148b2f13342ed458d8a7a11922b6c3a90a35023e047859e8acb24640f4454384fa2502020c4810082135c49944e78b9e2b5224bc3bb192911ee3f3852f0fc511ce1458ad084b309642b28b0088cb12143e2442d89be336a20cc5f71685101e3f6875d10450f1e4578608878719a436e40ab9bb2114c05543339866007a197c4d91bc90c1e20c82f508690ac60dd8deb092d06ee7b7861c82ab010c1fc411989120f7206fc1bb17e1033e240866e805713840158b39028a0bc44028803019e2ec43fd8d730ff9033e2e78485078e143a015c05305e220145c885cf09c2313448c87ff066a033c2b48bb1090a100425e8857005604640aa8e0d0a2e16fc1cb8433085a159c07b800f021d033e402830701be033c5c887c1084a0c143b5877311fe19f43e9874305920ac2183c0cf0fd61f743c5824b0c5a0184203876d0c9a1b4c3fb89ad0e9d057629789ba80a713840294065865e07ea029c5cf050217b4209830705e20574402891900a61db436989550ad2019459c8b910f821e5c5ac878080cb121414085ed080601942008d1b098101960a28805066600d41be82c505c227840324333828a1db437b808480a712140ae80cf14ca014c19940cf9b5a2e440674053900a2ce45c88052860f20145d882f102ba24641838b910f82200c6be82810ff61ff43ff873f1a290cce3158804860f20141788e871762160c59c814513be1e84406881b102a132c199415d85021e7432f815c85e308f418381c5047a0bc4183c4ed0502333c2da42f18b9e13b406d83c2847b08f4178812b052219a45d5423d85e204ac40280df047a2ec42328b910f821094425876d0ed61dcc36988ff0cfa11cc3e9830705922a1419f81f10f3511ce3c389ad0fb111960958805047a160c0a28803167236ec3b588ff0ffe27cc3fe423d89da04ac17888050b9e2464034823d0787139c3e0423d9caa08f43f04069890201040348400847b051459c86d516750116240823d008a305425342f18b1a04ae40284ed025611941e18bb105e239543f787e11066) (ReplayFast.packedGroup 6 0x1adc247405b88b228cc22881890231010e2e98afb104a016c02185d315f620940268035005a045c3d68215090e01ac31c87fa80d709c409288ed17bd016e01685d3022e1eb4412840307fa0dd45da87fa805b020420185d3104a1e5c0168afb00b601f41b88015009a02d403585bf0ff61ff403981170f5a1f4c136813b07ee022c05040818806174c4128afb0f2e00b4035807d06e2016c00a85bf0ff61ff40268073022e1eb43e9826d027613dc04087ef17ea039205ac5c507ed027e5fa870880fb174c412879715f604140ff40738512042a035c5d3104a01ac401805b08061e5c01685bf0ff6045c57d84e5090a01cc1b88015009a3dd41fb87ef0b8202845fa809702a2040c3a684bd155a1ffc2b4858904a605da039c48509ca001c1fe83f3072201340508015177e21440a883a519aa18747e8830106be05d2035c05b0806174c4128797005a16fc3fd8afb000e045c3d6806b07fa00d4026801500fa0544272839107920f4c1d883a50ffe335429784c90f8201cc20c81790e6a168203ec04307f901ce12982890fa6085443f406b80b6100c2e988250f2e00b42df87fb022e1eb457d8371002a013409680b5000e01ac03e809f01f202e43e987c108321b9c4ce406b97de181403580f9020e01cc05c87d3042209b42e687ff0f8233cc20c81e7125901ae55680eb00d60a2406680f1028e0c0a05ac04d016904b62e98afb104a016c1b88015009a100c3cb802d02a202d605083f680b71e5c02d880317de100c2e98825005a16fc3fd8afb022e1eb405a87fd2036041409687ff09922fcc656822b04520a82096cbef000e08e401f87d305ae3fb44d4410589ca1e5a05ac4e5016a174c57d8007104a100c08281ff092e0e3a082c4030ba6209457d8007025a02840828202825b100c2e98afb000e2094016812d0406010c0da4203801e3bbc5489016836b100c2e98825005a0fda0bbc80516721324500412d88fa041624481890ad902d62e9882515f600b402d8033100a200c08b87ad09ca0f5c003840307ee00d4021812d02a205d410080fd0fa502061eb8081073a0c1a040c007071a2ccc18f843480b7100c2e98825005a2bec003805b07ae13947ab80b50086020418f8307166610d2040c033001e004c4288b6b0c3a164431a405b8ba6016c3e98403104a00b42df87fb15f6041404087fc820b003c0098bbf10a206c408c80a108f9020608b87ad04da1fbc5fa80810eda041409dccad0ffd04160098557136618944028b3911162d143e040818026246c345883b1ad61ffc44585570c49016e2e9802d15f6080417c8625037a13946a7402d8ba6209457d802d0512016c04084510fde2fd409d87fb022e1eb410a87d304a61cf43a48ea31076131c3ff82030aae06d4072c5bd100902063e9843f022e1eb4401846317de00cc4c088050eb60c5450588e307c5016e2e981170f5a2bec016821505121f4c21f88251bb228cc3f7880317ea313a016c5d315f6001c412840306e600b400a8371075e13941c8402d81ca100c2e9882515f6045c3d683eb0ffe080400384e50bbe00b46a78177071a1fec0d7812d037a05241f8821504b60414040801f00b6093c1c786d107760efc491851912c10fae07285d315f6001c20184f7047200fa072c5d315f6001c201882506e603941f884e507190dce02680c51559045e2e98afb104a100c08b8797000e0a0c01483730a55045e0ac85d3104a2bec0278403123201d478081171ebe349c1fe85c501420dd41b887fb099a0fac4018c0d0c4a091c28f811f137e02121f5c7fb099a1fbc5fa81591e0202143a5892307d6047c69584910a3e0f7480d43eb8e92219c3a586db048e2b0c16283eb08521f040a482191bed045e2e98afb00ea2094027840312321c6c41a83f90b8a06cc0508803022e1fec09b84b9048d045e3f78bf5087e056478084cd13ca14c43ff82c5022e091a38dc43f0ba62bec03a81591e022094027891906ea0dc43fd84cd0ece200c6068247023e1c6a3b3c7fb099a2fbc04285310e960b144918ed3048d13f6003828306e713f41b941b58ca624320bbc177036a05e23b1c651120a231c44c41fb8c3e29140fd472b8a5e07c46334719890a1cea281ca390e32140c3d545bd967216f2378c5690c8d07d619081f48b0b1d0445d42f58f822adc2c28646803b086c6204019803a006417a42ff81920bfc121442788fe109a377cd3907f51b5614586f08d33119c21c8b38877b104414383bc827713c422d816302751a3e05083fa836706cc05044638026118a321c481093d17ce10e88a28b370d541fb4593890a15b21dec04f077a2e2c050456d8b1614722aecd7b1dad0b4e3c0806105a5150e2e782f5003e227c5aa452d87fa0fe45198fa3014114ae02782831bae3d7a280c04f050604f43b341d38b82074a18dc3770635101e2e2850101410f2e34689e88447088c25543a19eaa1ee21c0c40f07f90dbe2b48885054b03d4152436589060db21a7c8430d1d0c6e2a884ac858704bc2a142a58aba204a151c52d0a561a0a13fcb3f1f4a1e7a131c3d70c8505be0b782f084a301841318250835b0b8441b4117887e04bc7808137022e044408982a304fe06b480d42a3928606b45908dad203628543b0875b1236238c7808b39010a18bc18a879284ff04dc08f85d7078e1d2c2fb85f30bea)) (q (ReplayFast.packedGroup 6 0x2e443e080530f5a10643b587ff090a173c2e986050ff6021468c84e30eb61b6442580690ad202e425e406988ce008c10f8b3909c620145c887c108321dac16784850b9e212c066856903c9014e3ff84670046087c59c8b910f8220142f8891900d21fec2978053058a070c30583970eb61b640538439010e291a053c4670046087c59c891900d2201402981c3058a12145c887c1087e22442b4897880fb189c59c85cf07ae12142e5891900fa1f042e787ad08321dac04284e30cfe212a042cd4d0f8101f63138b390b9e2e441eb871880cf1ffc3138b3900461ff404c879700ce1f045c883d700fa140c3d6407d8502210472240678ffe1ff407a81ca80a7008c02984e100cd014e01980230132014a033c2810b9e121448c824110ae1004088863e80471f4c03e808516721fbc32b85f500461e5c3ff80a70e6e1d8403387fb0e7e14bc03f406780ce02143f780e308d6111422180a70ec21ba43e980230f2e01f459c86570ffe07c42fa87ad05ae09a4166833f0d060c443464067810a038c6ac8023077a019a071c0850fde17d403e8b390cae1ffc053876101c627cc07587fc81c738643fd40a7810a2ce405380e301d7162454b40e58d7a2112071c0230f2e01f40428b390cae1ffc3fd87ef0bea33940118797010a1fbc2fa807d1672195c3ff87d30ff60dec3d686d30b9e119c6ac8443088a03942b4864f0616038c12e872a81c702143f7846b00461e5c3e982c505920b643e0868304361a3460981cd01c5039604287ef08d611142218d5900461e5c2fa807d1672195c3ff87d306f61eb4265852f03e2352c52582c505b21f04341821b0d1a304c0a5831101c709443c040a780fa021459c86570ffe008c3cb87ef0bea1f4c07a87fd0a46029c3fd80e31491029e3fe807d010a2ce432b80f50d8e008c3cb87ef0bea1f4c29180a7087e356407287ad05ae09a463484c702d1039601183bd0012039426386cc81cb008c3cb87d3010a1fbc3fe852300fa2ce432b80f50bea2744071cf250e69029e3fe80230f2e1f4c4f981f10eca19f43ad86ed0dee02143f785f50b9e038c0368c4d03021eb412982d705a20d1418880a7083d038e01184d500121b343f08e5507c1008e072807d010a2ce443d87fd0cae03d43e9860501d604bc09c813d1d0e038c3e0830d04360b1463f8023079903ae072828500fa021459c887b0ffa195c07a87d30c0a03ac74380e30f820c3410d89a481d7138c2e788e902f60e0c4b740e580fa021459c887b0ffa195c07a87ef0bea1f4c3ff87ad0a461c9441c408580fa1f4c2e78605006619a440280850f82039427a818d0f5a1064368876b1a62212c0a485690e9a38b404c40e5810a1f04019807d0c0a19a4051c18d01b5021603e8605006619a45c8808507ae063405184e70131028e3d688050fa6173c3cb8ad5062a0eac3fd408588ce183c0d3407d8b9e119c270807d010a1ff44a88b3901ca028c3e040e5810a1ff403e85770fa601f423380850ffa254440284e10b9e03ac3cb8a250f5a095407240eb80fa119c04287fd12a21f4c40284e10b9e0974072c29b090a1d340c78149175a350c23286d10a3e35ba042c46700fa021481f8b38810b01f4042818d0f590216042807d09c2173c11380e50bd21c8414840e580660712042c7d3010a00cc40280e50f820c3c03e85cf144a13ec07580d7149e033c5028569152903ae04280330fa6201407287c1061e01f42e78a2509f617ac0678a050ad22a5404c40e5810a173c7608b90819f1db436982d2810b01f42e7846716720bd403e85cf144a138414d85e9051e1eb423c84190da101f606784fb01ea01f43e080850fa617dc3928cf681c70b2418640cf8ffa119c06780e31009033e03e80850fa61f046bc856909c22a82066c6271672119c5ce8a4681733eb41598bad06dd01f627085cf00fa028e46d8b9080fb119c03e408589c2173c233851f0ffe148c29787fd0ff612042f484a7094a021424085cf014600cc06789030479028e2338b390c8e3f442c78c94810b021459c864b0c8e0cc42c78542810b173c1ea8b908103173c378407d83c62ce2038c2610fb101361aa896280930bdc8388b611bf2155410d804d00e2390c519818b1c16244c1a8804912c501c610d8b610a8a21442a58b2500a207a41a88c611a563362026c451177e02544438262808706744d8403d85ee01c4312402d861e085c67040058806174c4128afb007a1fec1ba80050a5a01340b181a0800b174c412803d0ff600143ff802d02b2388c08b87ad04e22bec2018803042a0dd402180350bae1d2c4928bef0466047c03e882b0b8a34fa03ec43f07d20f1c0aa8a868087175c3a588ff17de0ff41fc843f0b8a0f5c05083c713e6147c3fe8265095500f6002802d02b2045c3d68271007a04947118492807b3a6c3ff4005805a174c08b87ad15f610144128403008600f44bd880300fa2fbc002855315221fec35487fc800b2fbc662851f087e013405f80050c221f02002c159110e020400287fa81030dd427483f90b8a12a43a082c080fb045c10a87ac807b174c08b87ad005a09c457d8825080600f43fd84cd024a297c042407388b228cc228888b0146061a01ec3751c8217140aa40058b3201b426681250d9204942668271046608bc05982dd05ae00f434e86c10d021a24002853902c2) (q (ReplayFast.packedGroup 6 0x207c02187b68217182c3ad88e30c560a940ce8a9881bf135c23f815515d610341ba80790df618ec49980ab1b9a0d3c0a5885b00ae031c43785a3100a103c5e186990cf6100c185862f0eda246c06f8800818f031c185807906ea1bec0a584d708fe24cc31d80ab1b9a0d3c825829f02aa2bac2078bc30a3e172c2e8885b002a21bc02b8daf0d321f040858ae70281031e03c83750df6052c26b847f126618ec0558dcd069e412c063411586d205c41b540c7853e135c23f815515d6103c1ba80790df624cc31d80ab1b9a0d3c5e1814b081a100c28f85cb0ba2031c00a886f00ae36bc34c8114818f01e426b847f12660dd431d80ab1b9a0d3c0a5885a815701e40a583750df6135c23f815515d6103c20684030c7624cc28f854f0aa6023c06385c30ba219ec08b80ab167202ec15e81158f8204540a040bb817e02ec1a7411583361e240ce815c8157135c23f893300f2154c0a580ab022905063db878b1046018412c411789ae11fc499854f018e174433d855300f2052c1ba86fb02aa2bac207840d0806147c185810f022b216c1a7410f887e114c59c8785022e1824085c7610eb61b4c471862f1729037e0ce85d8818f01e426b837512de11fc4998a95066e1694558408f818e33141a7407989ae11fc0aa8aeb081e0dd44b78933011e2f6c2a98079026e044c08881151286369c06f83fb198a300a06fcbc301be0b02060c46716723764497407989ae11fc499808f0a7a154c5ed854f02aa2bac207840d0806147c1ba82cb1232014473d83fb087e331405f82430532042c5ff8789021e1d8403c8802811f135c23f815506ea18ec4b789330282058c51983fb10b604544de84d708fe0554575840d126605040b183750c7628cc1fd805104fe15142ac840f080625bc08f808f0f5a19ac6f68d6b02bd023e028829710b604543a080c101be2f0c51982c1011e3b3c13f839d060e1a643c488ef10ed050626b847f02aa2bac2078009081a0dd431d896f1266050448c813702ca227424f866500a20fec66280c50486058471588cb06d60a620b2c4d706ea25bc09b81550c7611fc4998dcd0939050626b847f02aa2bac207800906ea18ec4b7893302820b2c0b08dcd20061bba0b0c4d708fe0dd449984610b1639641c5415d82ba20020afc0351d7e08cc002883d114905562e0815482bb00142ec8a990e960b1447f82bb15cd055642183750c76135c4b787c9028223520a5c4830381051e050859a825b081c3bf8564820f041c4be4117903e26e43c5410f9236176482c81e91645042e2e8857f086238ac0ab80191c25041e6f58de880f715fc1ac807b115904161b28e328207057c35a8ca881fb0a2455e40898632022206bc19314ae2b1c08c409988d2238c376808981321074351808880fb049438b402b9f82214a012c3df0b9e181406b8103004a1eb4015880505e23f243c0883301fa1f4c03e84030046271c4a686fc8057040c276886d0ffa035c3ff852300661fbc1ef8d5917de008c4dd4025820613b406b87ff07be173c7e680250066356443681070a461ff2012c1030b9e13b406b83df0c0a00ac277813d050a00943348aab0385040e27080d70ffe1fec29783df020635640828413020f1e040118bef0dfa1bfc47f8608820b040c3f780d70ffe1fec011810502ba2012082c7fb07be040c6ac802301ae1ffc2978bef10da03d4082873f0726283462687d30f0240d481e410597de08946b387ac8207035c019880507be2e443ff87fb0a5e008c427876d0ed61c0447f86fd160e038e626878081af13cc08287ef01c6100c7298c4d0bde1eb43e98a2f01ae2012071cbef01c6201432b85cf0afe2e3c3d78b110c92121c18581df0fe629bc0ab40e382061f4c08283df0c4e18c407187ac820704143f7802309e6173c2f788d71066316c379894d020504161ef802300662e4440286310f821eb420c86ff0ed62cec2f78e55020717bc07cc9c50f01038e3f780d7862a112a066c0c1021d02e610a8c308007000c15e40a78b9e15a44aa80f4813311b437a88448127173c3224081890a173c1eb873a80fb173c0b2847302dd01a60ec837e80cf3c043a74053843a33ea011c06700fa014c01180690f5a0bc423f84f880d3019c0118b3917221f04023807d100a1ffc3fe84190ed62df2011c05300fa1ffc03380470ffa008c2e784670066196481486d51ab21f843e0879713e61d8436380810f5a0b3c10b8bd500d20a343c040818046196402982811755014e02387fd00fa1ffc29180f500ce160c02988050066356439289f280fb019c023802300fa189c59c8b91031a1f0406b86630b9e242406d407d88ce40fc40240678046019c14086d700ce008c03e8b39100a014c48c80810502135466785630fd20d54140837d048a33142518c4681030a042e385ab06fa38cc179849b1e3d014e023805280fb019c011840d1419019e2338067167240fc0118067167219643d685cf08ce40a43e082cf008e1ff42c187ff0102148c3928a8480d3008c32c8baa80cf011c01185cf00ce0a2c3a3809880cf00cc40283d7008e008c2e780db0f82139c3fd864500cd014e03387fa808f008c233821f100a01f42e78c7308ce008c10f8b3917221f0424288050b9e174c02987ad08321dac034804709aa129c178809319220dbc42540698046119c10f88051672) (ReplayFast.packedGroup 6 0x23404086e7189a1e5c01287e10822006c3e08d350ffe136c371408d8f02200c01282b90fc102063c080250fc210443e9801b0f82173c47f84190f5a0a1c1de85ed0ff613cc3a187fe80ab1034178404382260a72017c0e502fd006e2e7808d005e147c00d84d508fe109c287401b805e147c021808d0036406c401805914ea03d40c3402f805e0104040402f805e016440184db0086023404085cf0ff61eb43cb8215024a095c02a84110a9228bc3e98805062a02c202ac02f00b2200c3fd80430f5a02343cb8125042a006c04085830492024c3e9402f8102015401786510db900be00d8055005e1fbc07a8583100a2ce4315876b0e0e106c00d8055005e2ce42c180f5100a18ac3b787390eda010c046843f029e1ffc7f98fb880ab020436e88030046010c00d80f50b06015432c88050c561db47f987ac80ab010c00d80f5011a061a021c081104e020402a8043100606341e1404380aa010c00d80f51006023404087fd0ffe1f4c3cb852300821fec1378a48811b02042e78ce901021aac05e808d0f5902f604084e303a6139a046c08d1006006c2c1901b1fda0682046c0810572023432888050036016407a802f0b06033c1ab408d8dba02063f0802510060154040865103c6119c046845d14e618841628f8f0f59023604087e1004a200c328847700aa2e3c2e7829116a102063f08025100601645c8801b0102023432f82e7025607ea046c0810fc20094401805500b2006c2c1808d0f4e1f5c3ec8793042a27bc09587d4811b1f84012880300b2201400d80f50b060c54316876d0fc20094401805900aa1ffc38e8081003604ac0fc4081900a1f84012880319be1f4c3f080251006337c00d805901ea01542c185cf062a18b43b686d31fde0b4a021c4db0afe195c55b87131c2e2da42db816d08c1006e00d80431006011e01287e08087020400d8b910ec6006c5c887ef100a17ec0468215010229d4021848518661a943b5866f0ad2011a046c0550f59020604081bb0086223c428808d017e221c0ed82c10a12011a040c8870cbe194444780810a1210ba040c043111e2144046865f0ca2020442c8a4c811b171c0cd40818c2a214444780430b9e02040c8801f011a221c39d82bd004e039a023c5cf008d020600d8b91112d011e62584ba8087006c5c885cf13ee2f3a00dc08101d615a40e083d70fde02842588087003637e40e4880517a217ec5e48356803702040e080a109620f5c04380ef0fde03ac401801b01ae087c40280470bea2f3200dc803008e07041eb87ef0bea020405084b1010e03bc07585690b9e006c32588051792401a00dc0810382028452b8193003a12c405e80eb00362a442c48668803702040e080a114ae0ba41eb81450b9217142e7811700360f9c2f285e1018614cc122401b8102070405084b107ae335452b80bd0002006c64a85c5028a03ac2e783fd047608fc2f684b50085035e2588a57017a035a075c0810abe0712040c5cf01020ad4075848507b103ae2e78bcf01d60ca41eb8df91b5a201404087ef010e2ce421087070ed63fa2075c081056e173c5e783d709120de400883dd01da070c44b810110b225440e480ea810302040e2819302ba046466a83a7074a3be20aec1c510a6064c244815d1e860b942c5888282bb0714429888f0a3e0b140c9848902ba02041858309039622dc2c7810112a203ae07590248397200c0239031100905160c98cc50289072632882b0838b02840e0c5cf0e3105762e7821b02ba0b841be8853004e1b0a0aec0810fde015440185f50b9e0c2c0ae85c50142214c1628cd105d60d4c2b481c3066220141b0876b11fe070466a83a7074a103427083868383200c28f8a7c82bb173c10d8bcf1e1605743618ed701e207040e181c503160aa463f41c5916a14646e58cd0838721e462a41c18a2622d466883a9074e0fea06bc30901ad06d62448042834f334424541a18c161eb416b87d2833b2a3400a419b8a16024416041878ffe1f4c3fd87ad0ffa2fe43cb41818b5605da0bdca7b10f901ae0928d4900d608bc05981c882f32e6c2ba417787f6179c1bb84a31e8105d629e84811c8105c62448d2482df00142ec416b8b56126c7404169809e3ad2045c4870115041e329810682cb0ac430a893f031628ca0b0c20709be2aea0afc655196a174449588de82bb086c4a4414385c2086c123824304fa050a0aac9191139052e17b8636828308645d1407388b601ca077ca57096203bc05e800080df194c483405d81f60174037413787b62eda08bccd106ee12ac09b823f0d1d045680d885c821f03fc358410b8322062c362801f072a16ea06fc3b10ee1031e103827d06cd00a601480c5881e13f429540bb827a041438240ab83921232047c063049a038407940798c3621ca021c2211ec1010626b847f12660dd428f896f02aa2bac201840d081e01e437d814b008615140208c1510b60d3c047830b015617442c4816a815736b4087408f89ae11fc499807900863054047853d0a8e15141ba86fb02aa2bac207840d080625bc28f80ab0cca01046d680bb0296216c1a780c5021e04542128cc90af902ae02185d10b121d12021c07902960dd437d84d708fe0554575840f081a100c4b7811f0c7624cc28f80ab1b9a0d3c01a8bc3018e216c44385a310de015c33d8699100a037c15e82c50216))))) (q (q (q (ReplayFast.packedGroup 6 0x2464123824301ca059c23040878bf62b04234830b083a021c4f142a5854a088a153c0e700aa41643a4886708f20a9c3a4886700a204e423c42a59242189209cc2a51a51016e519854d00b60d52080c919048e04cc080407385fa116451980730271040608082468273086c561810182720402153c07306a90a863e0815b13f1009618a8c508023009400880d6847f013c150422381ae18820cdc247048604bc072418185fa18cc0bb8181033601440b18f410c4a0ddc11140118a9e0bf43198f4102ee06043128011002608fc58e42a58c42248406b42a186e20e0214fc7d919de1f5214ec055053309843e9402980b200a4110c2211e02036a115c71d12361a2c247822b0bad04ee3fe813b0ff50a5e0f0862503962efc2a5809504ca0f047a18348852307640ff4211962a22fc0088210851f24643c7428d8b92341c050428b83ae146a023c04710990a26170826918663d0c00f809b13c50a1e04a8b1503f10a16330803e85030a0444d827e8503171c0fc82c084ff062c1538f4303ca3c4a0dac1d91e8504c60988151036909d6619848502e214540ec81d71e86007c6f8800284d312142c5826884e309c428a42738a2a299c138c1d7002900fe01f842c81fb081c490866105f603f2137cf5100a909b604a81fa80af0bec02b426983b2145201fc581007d099604a820284c73d0c15e425f83f207ea12ec2bd0b9207ea12dc4d303a90966190868c82d713ac0b542578486091c09e80e484ab0abc0cb425198a21db42fc868a849f37b430f81df1115071e0be801c805f071c017423d873e08f4283424d81b218ba0b5c13d129605ac256423b83ce08ea124c243048209167e08042847b05f444582ba8477077c00a4043916a076c02142398c3e18740ef88f0803300640fd402d805a1f0211bc43f0c320ab2119c4410c0e1f9454287e68463145c117c069190108a603485170a3a152c1e08210844b0b64438422184c20974071404782e2011a0bbc63302ed053e32a814e843f003c817421d882e117a000c4170001085e20b89f68423105c1cd420388761fba0ffc4350fdd07ee21b87ee83f31a143f741f788461fba0f8c44f0fdd07ae22987ee83cf115c3f741e588561fba04ac0950fdd026e04d87ee83c710cc3f741e188a21fba0efc4550fdd07661cc87ee83af0e5c3f741d390ea1fba0e5c3d70fdd072630280330c190716302803313c9070e2fd8670838317e43d2412d89ee04b20dfc6150f9906ee300857882ef0bf40bb405d84be01720d6c3af03ad06862fd846c83370bb41d9403f89ca00fa0c6c0132089061e26e823882ff086c0d6415d88fe21020a7c2f70ac1051666285868257195425f40bb850602ea038c071017901ce11080728237102c05e411983062012068c47f01a1045e1b180da8227388c02a410b887a1fba00dc01b03ed042600d82308203006c4f640f5803609ca077c01b1e0503b600d89d881d7006c72140e780362bea072c01b0531038e00d879e81b7006c3ed40d7803619aa067c01b0829030e00d8812817b006c40c40b180361992053c01b0ccd028e00d88248127006c418408d80361ed2040c01b1015016600d8e0903d61f6a02ac01b1001000e4438002808f145c0858514806700cc3f785f5100500ce01988030be22012012c2fd0c41008e084862280370094023809309c2015432c805900aa20b4011801b011a200a02cc055051a29c200dc0a300aa20b400d87c10432196401980810b9e3954011880300b231b4145886d03f60b1478480a70efa269c3f240a794b2273c3c189ef0ee9028e02a882d0f590096023809309da0092046c05508ce057a012c0550daa00cc2e7847f0b6a130408d8cf08047395400d87c1004a008c3be87a9011a2712023c0a31006024c02340a380aa006c3e08cdf1216036a049c05500361b743af865905160a046d3408d88321bfa040c01b0f82180c2fe82ab0fdd01de01987ee80ab173c02a808d0ffe006c3e087d300ee1e5c040806d08f21b4c3748d35100619440f0835a80ab0154049808d0ffe006c3e087d300ee1e5c040806d08f21b4c3748d3510061db421488051602212c0df8b391b3a178c053409380ee006c3e080db00361f043e987ad058e01dc040806d011a1ffc3cb82750012024c367801b1ad608da049c0330fde006c3e086030f5a0b1c6b581f10ff604943ab837b124e1ff4401830b0ca231ea046c059100600943f0802301621db4701801b0f822cec402405580ee006c3e0808d00aa1ffc02c80a31005015602a87fb011a201400d87c10fa60c3c2fe808100ee1e5c03685cf0e661ff404989f90c5e15a459c848501621ba45b987ad09c21d7c25e89191a361002058c01b010201b4292409380360204036809280ab023403b801b0f8201543ff84b701b501565e2808d00ee166402a408d8ebe173c3f08025100619445a8407781021f4c00d87c10b9e023403b865114de10a43d682c70dc23b043f04077811a138c040806d0036200c01180b1145e100c03b40b19006008c046887b0ffa0204036801b0ffe148c23c80770da2100c47f8225160d0236040806d00361f04402808d1006008c59d80938a4a1db2046c059100a006c3e087d309c6020403684790da61db405389f88103173c3c08fef011a02043288b8f0f010236071801b1b4d02063c087d31006) (ReplayFast.packedGroup 6 0x15dc24282691846145c0eb8919181a3d040f381f703ca03841398189035e061419a8247003e0db401080cd01ed002e02a801101461ff44028169001601cc2a785f90fa609842ec874b08ea23ac1f08709087e086469487c0801701540058804806f14a4091400b80161f4a00bcf0514c1002e005801117da0404130876d1236024a005c4690ffa2fb400887e10016005c00d8d6b1329005e0058425000a1fec5f680170c5a02ac3b6401788de00145f680110fc21f4c2b882d50d2a1acc14e8093002e1d2c3aa88eb0cfa02b200bc70b00221f8403985990c0a024c3aa867d015230342ee839f0899002e2378011000a2fb43f087d300e61814005803900361eb404989950e961d243aa821311d61c9c471867d002e11bc16a86290d4e00da01ccb4b191208ea005c7fb0016029200bc62d06160c5c11e80170e1a0f9401c844d0bb902965f687d3014a02d43a440a5800a0292005c46f002200145f687e10fa615c416a86290d2a1a9c359800b00361eb404989950e961d54475867d006f0f940568037045a043a005c00500161ba4055c91b014b0a742ec400b85da1afc00880050fc21f4c03985990c0a02a400580a5027202ac26681f3053a02ba055c5d516f21d2c47580ad04a608da054c6bf0d4e00143f087d30152133414e8093020e1d2407f8867029a018468040a98e1617545bc874b124623ac2938683089a14a415680e3091d01ce03980548133151430e88dd0196120428b8515036228fa039c07301ae201404c8545032a2374375861d0f5a136405487c10d42222a04cc8050fa602ac3a488e301322fb405ac8e30c8102ae3ff87fb09923a8c3e940998ffe20143fd8bed00221f4c08084c91d461d244a6826117da1f8400286df015501ce02a80730fa6001433682a1100902263a488e30e961c9c3fe8bed005101ce14d80d7100a00140b481810bf601cc6f686bb087e006c2ec86750e961d2438388e3193a02d456087d30c5200e4044407382d2060440285fb000a0a6c06b8177087e01cc0cd801b0bb21eb447786750e922b043e98039063202620cdc2ed0c3d01ce0bb8a45076e01ca0c0c0d7030206666f6824f03ce058a0c0c0d702ee079c0ef888b0c3e01ce0bb843f02d20014008851f00e600540de888b0436091c666803504a619d20bbc01102ee34a4135807282ef004428f8a4500e60bb409c416980221f82047c18b02f5018e6b5826f0e961d2436d88e310ce0c14031808f0f9d018e6b5826f02d2018c61a857282d31ef447a87a882ab134c23f85b9119d04ee10c8c30824f094c1378dc9044104962348730822f1f9c37c8b6c820f0d0c68b8340815715bc3148b5b0eaa19f43a588eb12461014056868d015503663578b6c80e70a6c06c80728207130c01440d9900a0a4c06c85a70fae1f5408b87a7053e1324093822b0e521db401440d9852603643f18405003617643a488e3013d03662648103020e03643f2410382060662083c40516b61d2c3a8874911d61ce4471859d0b3e31f461f81ed0795040e2028a7681c7094c0d1406384c211bc03180f281c3214413840db812a214a001c1930005023e0478a890ae503662fc86b90fc61ea400d85d71b521d2c3a481270e4e238c01440c382c6185c04a825c80532734628856b01c200a2060cf591f822ffa05ec1d304bd027e3ea8807101e0094404401180820042040c4810b12145c2e88ca109b208ba016c0050555004602a8011010200b46b5801b00ee00142ec808d813e1d2a03dc5d10ca601ea040c011005a041c04685c10142030406180db010202f43d6858904de157c1858331012e32040718149024a040a061c0c1011a02842e085c5005a004400d80050bb21d2443380110b12157c18584c502922a2a060c055002200b408380050f5a01dc3fd87ff0ffa085433b408d80aa00b4008801b020e04ec2e88718805b201404680110182072c01681cb0bf62f4400d80051b261762060c0550022006c04680050bb21d2c3a488e3018217ec0618ac1193a03645a187ba81b3073c31485fb0e0e2d1406c40c1811a1974008801b000a17643a5808d0e92238c36d81e11606119c3d687d30f8207ec1878eb2811b2014008829b01822f440aa80db011a0ffc0e54155839617ec00d80050bb21d2c3a4870711c61bd412640c1900a0154060801100360014017c02f0bb10306008801b000a17643a488e3018204465f6810081830784008846703f6025415282ef11160dc40604101929e1f4a077c1d70406039e143809b0af500b606d8805005a0232061c469074102d63dc87b118ea1eca039c08d042a02f440280ef04a2030a02dd0591d0a1fec264883e805f1d24471874b0e0e2b0414d8c9d039e070a014c02f117100460088c0d08b208fc00882ed00aa00a407382b08023044448c801100b606cc44e405b80b6013c0bb891902d200447028109048e047c02a80290c4a147c61487fa80b701cc17e8a330202044402d8073816a04445df805100e60552088c055005200447028181027501ce2e4819b0141004602a802900e624640b48d23002234ac05a81e102220014402814791de2b02088c30b19b2109205ac0731232348c027840f04463d7c05a81470b8204441f68f5d097901ce15482a701ce01540148073056317643a4886708f10aae4778c9c85530a9c11183ed1eba)) (q (ReplayFast.packedGroup 6 0xbdc029800f005a195465a815f0ba2082c07483ac804300b401080108093171c24c8ec4807b00b400880170016234c68e8a33037a06e40d982f70caa32d40af85d10be603a41d685c70a42091a016c00b0022005c0a78d1d00ee09f4016821d0016004400b8d1d0caa234c13e814506560cb400f832905ee3eec17f80c90b8e38fc7cd8a45162621e4323402d8016234c68e812b037d005e13780050bb2004403b87ad002e021c00586550b120262010c5d10016057c65a865500ee162424283590452215400f40178ffe09bc00887ad00ee00143fd8bf5099208544cb4011900a008401e87ff0092005c137802d00221ff43cb808515b61d244718c51009a11fc18580eb0476135c44381350b0a129a024c01704de012401680210022002c3fe832f0476024c3a488e300e603ac026c199139a3144233830b00f5005e008802d009a008400b8da6809b1514005804d0476077c04140178902002c19784f1002d00b63ff826f005a1eb43cb8adb0e960854352402d84de00b4137801109020124010800b0fc20cbc2788057026d00b60ad802c802f08ec00b40218ffe00440108b23009239542ec874911c601ac044807d00160bdc3fe8073139a314435d821b08ce0c2c15e807b1f8203ac77f823a81130044005806b05ee2edc21f80491caa00843f081131305021e3a580b90ff9020e240827f03b2087a03ec15b19390086008802100d70124035407b8c2a030a035c00504de17643a588eb070901260208010802f015c5db40118016004403a80171ad6001403d40178ffe1fec008800b00ea005c137829b10761d2c49187270e92238c26487fd17da040c3d64017802e1fea01ec0750015005e0058011002e01d413740178016004403a883b17da1eb410a808d009208143f040118ffe1fec0088b2310761d2400b88670f020afc3e040178ffe005c3fd40298bf231442b5830b038e22e200bc011164620ec3a488e30e961c9c49180170536042401e87fd17da00dc014403d90761d2c39387ab0f35005e00b803d00d611a4041406b802200f40848e550baa1d2c492807c807b005c2348048802f00f403580170107002c173821b1b3e01340f381df002a062c70588b506a2239a00bc03d1caa004408485d50e92253400b86fd0f061ddc6d58774802f005c3f1407d8ff61f843c087ad00fa1e5a035c011021200f472a85d50e92238c2fd8fe90c5e0c2c04180a500d61f9a041c00b043621347058fc1028501ae0848b231caa17543a488e30bf61bd4317874b124a02943f187a90f2a0c8c10a868d00d501260f0804c807b002c02480110212397c3a4894d005f2b343c04011805e00f40088e55102202743a4402f8ffe00bc01e8083002239543fa874911c611a4043402f807a004472a802f0f0e1f1c1338730805f0044041803d005e39543fa874911c6021e3e0884b0ad20242017ce55005e021c3fa87d0810f1d24471884e805f3954017403d8016020c13e80111caa1f8410d809712c600d47e0884d0616021c2fd8469001618bc3b686f717c200f2041c0111caa09bc2ec874911c602ac04180ab0022395413785d905361d2c49187fb0ffe1ff43d684c909860222055c0111caa02ac6b5807b97da01ea055c0110fc2029404340a9852207ec04d801e814b39542fd87ad10660854349409780160bdc10d8941048a258a048c00b04fa0bdc242803d03ce24646f180e0810f021c026c00b05ce01345df80db03a5021e00582e703ce077c4288015031608047a68280809b002c1738625177e09940ec850d110e3d0c6214011800a01340f080110cba021c6b5807b8ffe2e8c3fd404d80f60132043c03d001501ee005803d08b21592026c01104de00be2ec874911c601ea008c00b002209f4161821b00990046005826f010e00bc0f081cb01d6221c3ff85d90e92238c00887fc805f09bc017408780160b9c04381e103960a5c1368bbe810f09bc2ec874911c6327456085690616002c173855f02ca2a9c5df407b993a2b04314884e80e706dc3e040218942002a00dc4690fce045c06c80f3039e03742b94011939a3144233830b03fe3c9c7ee400b80aa0044051800b00ee2fd4010801b0c7a1eb2018c21b01ca0922010c0550042004405140218016008401885450902162406882308063002c01087d304c21ff403b816900e6176433a874b006a00c409d87c0806311fc176821b137a31840298031008501ce010843f0fa609842ec874b0ffa01ec03987c080f711fc005807700220bb410d8d29137a156c0b182170122083a039c00b027601da010c7fb00e6002c010818300ee1ffc5fa81410f8101ce176800b0042086c365801100ee174444e82af012e320410b815680c7047c430402180160084329803900f6002a01ccb4b05da086c0cd89211d8a02fc02140218ff61ff409087fe8017008400880390016015440282990146049201cc055100a09bc23480a30bf617643a488e30201002e02a87c1100a086c176800b04a6088402c88291042090a005c073001614fc694843f05da008400880a30bb223bc3a58707010d008602a801101460084005811900e50086008802100361764039800b0a7e13ec2cc8577090a145c0be8039084a2fb40314039801601cc29f8577090a14540eb80e7186605c4139888711160af448a81e701790086039800b0a7e) (ReplayFast.packedGroup 6 0x1484032401d803a0192029c05300c9065e08b81aa81ab0354032417f82fe0192022c04500c906561a9806482bb0574032418f91f201920c6c64300c9062e0ee806482e705cc03240d181a2019207ac0f500c906260f48064830b07bc03241818b2a01920bbc1a700c904a608b812882df41a40324169822e0b7a0b2cd1500c9058e7a4806482ab3bfc032414795860192076c0ed00c904fe6e18064827b3344032413399a60192097cbff00c9048652a8064823f1bec032410b92820192082c69700c9014602880648207213403240f784820192078c24700c9035e12180648077045c01d40c585d6019205dc2e100c9028e09f8064812704f40324091825e0192042c27d00c9012e0118135000e060c03b901b000a012c14e813a8097019400280070306406c09a80170436012478080b1058a348c08f87fb0f2e0d2c3fe404980ca04d4062401982061d8448d81630bad001e0328049000e005c10d804b026a021400c8091024a024a00cc017000e04d400c404f862a1f3a025c065050604f408281208093019400b8135000e006405d8f01024a00142ec874b0eba1f8200cc065013202ec10d80190a7a120407880e70092074c1b6855d0af50066032809909d202ec10d804b0b8a120c1b281f9031a3b5c1078d7b19a222040d680188097019427485ad2002334400a80950096014c1074007800e008a026c315028d001e4028007009a04d47808005028e17643a488e3193a18a4088404d826a02640038017009e3c0402680a30bb21d2c49187fb16521232056c01701e2035a027c065009e072c7af81eb03e20054561813303f20632003c007004500fe01f80f6800f001c402813502d200143e9875d08d21dac0564007800e008a07fc5d912020382078c06501ce059206bc0650baa1d24471801701ce086c0e980d7116a076c4f1830b122a0ce456b810b01e215a40aa4007900a019427b8283000e41bc09a80c50132005c10d80a301de406c07f8d77032e21f4162829d016103be032801701ce0594032801701ce086c0e980ef116a076c4f189150672042c078851102ab144c286815504e505a60328135018a1f820b2c19310a612246688541051503be0328017058a33441e9801701ce15040eb80ef0b5e042c21f856908ce278206bc0650baa1d2c47f8017058a334406b901d087e03ba0b1c3f50271058620287e2827304e42ea415f80ca01d468989c080e301c4264834682af1e5413d877c80eb17544808086802f01d414e801680eb019400b807502a505563e18064812f16041e785b2810b025c13b8084809313a4024415384ce1e020a7c06504fa0832055c5710155051603284d90a0204f432180f500a2051206fc1a101bd051648c8144820f041c40e40a5861602945b24147800a051a019c03310390536326883e8297001409d411d80ca074c097811c8037006c40e4145981e02c20a0c06508fe400209dc5d9027324040814017800a17643a580170f8104de3f387590eb904d603a80648257175c48080c2824b01941ba804f081e1c3c1fe80a1080e331402940178432005a091c64d0ffd048671a80648023028c00887e0822f089c032410f85c62a3a083c06b0f0d004606d801082070224080c4410fc1037e037887281b314dc2cf81a5010d032e0f8837703ae037c1dc406584de0192049c0930196036207fc15303f903f62bb804881ef0a8c3418443011103ce073810b03b2221c13140eb94ce0672032c06500a903a616a82590155003e00781f481c7003c727400b80164092070c00f0469037600783c681b7003c79d407f801e01fa06bc00f1dbd034e0078612819b003c2ff40cb8016092a064c00f0a61031e00590028187003c74540bf801e340a05cc00f19f902d60078bca8163003c54c40af801e28f2056c00f129d02ae007862c814f003c28240a5801e18ba04ec00b0161026600580a6812f002c3ee409380161faa048c00b1045023600585668113003c3044087801e182a042c00b0f4101f60e580e700fa020e0da820280fb01ec0738df1067501ee0f880ee80f300cc3a44073801e14ec687860a80df003c29a8443078d01ae2348acc80cb003c3d68b5d02dd015e1348332809b147c80d84850aee1374024c517031e16c40e882088043147c010901a8067003c4a688e308d2327436f8032807f06840e082d5062e2b5a01ec00f09fd00e600781c50a5e20ec3a588ff0c1602dc3a488e3063a110c01c82df0d0617fc0d0868c807320ec3a589230992343a019c6f50ae500b600780d28047002c40140218aee09d200bc00f0e11004600785d90e92253447186df00f1003e019800b80aa00440058555001d004602a800b001e00442d4800b0022008c0078017029600843cb87fb0ffa06ec3e0402380ea395200bc00b0296198401c401180aa005c01180170022001413780210ff61e5c5fa87ad16ba165a011c00b0cc2153c0aa40218042002c330802302be01bc0b0890e8047201400580210aaa1f8401685fb004500b600880208047008401187ad042a0154002800b0d2620cc07e82848047002c33082f704fa23dc0638c8b1242002c103866109ee24c401f88f1004500460058661002100860078054803f16dc1c483d1003d004611c8557124208ec4b4400f802e00440058d1d11a6053c03b803d043a008403280490192))) (q (q (ReplayFast.packedGroup 6 0x35c6958043137a014415d8001014100ce3fd8017005200ac005901b000e007402c80dd00ee3a143a588ff124601c200ec017005200ac005901b000e0ca400e817d00662c8c2eb874b0e4e00de05387fc806702ec44380850362062c4de400b8ba201dc242803b0b12069c005855f032a00061988000805700a403b8007002e221c0c1865b20363a1402c874b01ba248c47f87fb0ffa0594072815900e100a600380331caa17543a588ff005600dc06182c500be005c01880170056001c0198e550baa1d24471874b0e4e00dc19e80390fda1f8c3f280290fcd00e60038037006639542ea874b0ea21ce401588ff01c2030c05b80170536111c0b481a500ae016a015c05f006e001c0198e5500561c0c0ab87ed0fc600e43f3402b80be001c0198e550baa1d244a6874b11fe00dc00b8887011e0394039807501120b1403f81d30056035a03fc43f000e395403f8017000e07ec05481ff1f8230cc0eb813f0119023e00b8007006639542ea8749129a1d2c47f802f00db02ec0e9819310a6295c0f185931e85017e00380331caa17543a5803700da017c3a488e3022a027a036c05f000e00dc0198e550baa01643a4894d11c601b4080810700fa1c0c03a80ad05b200643f6406d802e01b401980071caa17543a588ff0e9225340398089087e02f403fc46701f101ce01b812280db1214443809102a23d8202fc037000e00cc72a85d50e96248c3a4894d0ea21ce447f801705360cf43f080850e06047401780c301c202dc2238169034a01cc02dc80713e2385440440578baa015c3a5402f802e001c03f81af0a3e022421f80a908ce00ba02bc92311fe01ca019c033000e015c591901b10be1fea02bc033006e001c00b806d00b61d24471809f000e016c08a874a806700dc0038017110e0a6c27d8057013a00cc591808f0bae03743d1880f0f1a20743a587510e921114221840911fe1ce433c894d00ea017c0598169067a03940af40b3835205e406c408f806e001c59185d70e922534083808f000e2c8c01c409d80ae005c27d8037000e0564019806d00b601643a587510e92037449188ff0e72238c433894d088a110c043810700fa0b6400c880f0f1a102402f83a28033033400c4033806e001c813814d0baa1d244a680330a5e023e035878280af005c2428037000e072c02b808f1646175c06e874b087e23fc04382c5016a02740598804816b005c003888701ca03b4695842f02f614740eb8176816700142428017000e221c03f81af0152002c2338a93078a2c7c0718ae1140d023e00b808f006e015c059408f82e606ba02bc4850096072c443851f00ae06bc619809b016a07c40f5813d011e005205ac0a9040624540eb818080fb001c3ef806b0ef500de03e8037203602ce003871f1d0902b622282db019101f6003807d1caa00dc05a8119000e3954056407d806e01940038e8500f71d244a680b280cb005c032807a806f00dc03e80071caa406c450407d800e01f40048037002e037c06780e701d7040c0c38f4280fb001c01b8e550baa1d244a688e30fc21c0c052403780fa019c80d833d002e0a6c00285d500ea1d2c49188ff01c202dc01b8067000e002400b80bb110e03ac7a1832509ba37740c383d10e5e0e2c1f780f081d7005c0338103003a01a404bc09b09ba075201bc4430f2e1fec3fe803702d1019e00b80bb000e221c26f8189040e05cc04b8f4300ce0af203ec0170176001c44384850aee01fc533812d164603ac28f8a9101ba014421f80f1028601f43978ddd042103ae533804702e23d0c0a1805101d50406003847b0e06046c297816081e7005c00388870176063c1948fc1021e295c0a140df800e395405ac7030fc101ee44381cb00f6039c09e88891a5603b2001c0bb02fe0c9c00140b3800e1b9401740a5802e001c72a80850176047407380f30206119c052407f864a064400e4071888a110c0398129091d01b605d8085033606b40c2814280cf294c08240658396005c003888702c601ec073813d0312005415e805103d60432003c0070045018e03f879480933a8c3a588ff010e0b6449182610e5a02d201dc5d1090a16240b881a68033175c3a488e301bd001e09a8017110e0124031806508fe001400380190276131c09340078092018c0028065020204d4003851f01a23c04033874b11fe04dc0e485350a6e00ec3f0406580c6012409a8007000a019400c80710275018e00b888700da11fc00387ff00c6131c267816f0f2d018e0598049002e221c03680070ffe001409a8077100a175403a874b0e920b1447588ff11c620bc38a80628167012403680070ffe04d403b88050a3e14dc0688f0100ce1d2c3a488eb11fe238c38a801080db0194003813500ee201402487fb0ffe13240028ccb00ea1d2c3a488eb11fe238c38a829d00c71f4c16c80108093049409a80491e02001c00b88870212175c3a58923000a01943fd80750ffe0b1403181a280cb001c09140578a3e015c135404b910e072c2e5403b80da19d405986870d3600ea003c04b095e001a01cc117007100a60148064806300c403240c1818201920d8c28d00c9010e021806482d705ac03241af85120192023c04700c906b614780648357095c03241a7869a01920d1cd2300c906864a38064825b04b40324143828601920cec20d00c9066e16180648333) (ReplayFast.packedGroup 5 0x19c032901b087e019c00380590396005c04c800501620b140078017002602440fc4013802e026c4328001098e221c07b809702da007a007c88703b60cec48a81fa8007001c72a88f28003008c0078001002e221c468800701ea01dc00c8003003601642ed874b11fe085c0128013058a06ac0188fc1025e0342012c00f095e000200dc0030032003c0008017110e001c05d818f06520aec7e0805302aa0952001c019001e000400b888711a201dc0038217000602042a38027027a06aa001c0190005004e0e48233010d000e00780770002120400b8329000e395409c851f008e000c43c400f8046003c1298001000e005c443819d1645003e00c8001001e001c07a85d70e922534381801180761fb2007c00f00221f7c2eb874b11fe00643f680bf0002004c40b80070f1a1d4c34f80f50eaa19f43a4894d10ce1c9c0148b6500c219cc23883110e22340415181cd0079004600780010026175c3a488e30022001c2eb800101ea1d24471874b11fe1f4c3fe800b02221f8423780bf0055004600887d30ffe00943fe4011800e005c44384d3003a2f6c0a080e5027a005402880d6801f201400c801b0026175c3a488e30ea21ce43a588ff11d61ffc007815b01b2004200dc00109a6050400c8017110e053c05d833d0026001c2eb87530d3e03d43a488e30ea219e43a588ff11d61ff43c087970fc202bc30d80db01d20a8c34186a7010e00b469789eb029200d4230825b00a628dc0bf401980820002009c805000213ec00380f50bae00cc00980490032006c2c684d3034200e200cc5d70e9623fc4758017053601bc00c87cf18be065c6c740198bae1d2447180ad0031012600085d70066004c00380f50e922534471807d015a05d4083801981720062009c00701ea0124009874911c61d2c47f88eb0ffe1f4c06680b90021004e00b847f000e221c025805701ca004c02d80c500a206aa02dc47f182a063400a84b30195015e0a2851f01a1012623f84d3034214f404c80fc8077001c035877c806700cc03d85d68067005c000806d035e147c2a38c1501ba00cc04a843f010500e62bb806908c100ce09e888706760aec04a8f3c80571a3442282a301ba02c422382248053001c00b888701f60c4c02e8341058a00d40d540138026028c099401d812613ac0b5831b0aa601440a3400b862e02aa000c023000e00a403b80011caa002c80d8138801700ac00380011caa00a403b80f30e06175408087cf0fc61f9c3a5875111fe1ce403180071caa01d416d877d04f201dc03782d90d0e1ab40ac80488003005c014802b001601dc0038887003a016409582c50066056407280ed02ba)) (q (ReplayFast.packedGroup 4 0x24c068811f076a051c443819d0002131c0988044800700042638007002e221c002847f0282024c068801d034223242a880c5028e3f04001808b0799000e00b80050242034400380f520b21d2c3a4886711c623ac0498551028e068400e81590006002a002c007002e003403b865b0306406c02c814b002e003432d80070306016480d85d10116221c05085cb000a066405882c501ae03c40b387ae801b003c009800d0032406c0038e5500b2416407f80b10e961d2422087d3088a0b6447f88e30fda00fc3f24019801a004c007811909f616640038e550031003600d901b0026001c0078e550b320564000805920b203fc058874b0e9202dc49188e310ce002c223801f05b2003439184d10252125200fc00700b203fc22390590e961c9c80d80b1016e005c14d87d702d2067c053400b800e01643e787ed0fca013c00580d30d220d7200dc0130002131c08c809901dd004e00780071caa004c003815300f61762009c017010a003c010801301121d843ad870111c6029400b80bb000e221c08580d71f82010a009c007010a047400b80210fc20cf472a829b088e11240a985d901621d2c0b48727033e00dc3a4894d0e9623fc017400f8026003a00cc07920b1004e033800700b21f4c0268804801f019c003806500b2003c00280fe801f) (q (ReplayFast.packedGroup 2 0xc00380e501a90026004800b000e000c591800501ea17643a5874911d6253467c8010801300042638005028211fc2d680150016001c0018009002e025406780ea80170104002c00316560002001c007002e000c005809301a2047c02083b5027a00140a3400b80060a540004005800a031c0604005802e) (ReplayFast.packedGroup 1 0xaa008c002800302260002002c017000a196c00440058002131c002814108fe16b400a8017027a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447112 : (runProg 6 (evenMask 217) (s2447112,get4 s2447112 0) p2447112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h33 h35 h43 h48 h58 h64 h91 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u100 := (R (R (R Z4105 u36 36) u48 48) u112 112)
  have good : Claims4 f s2447112 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4144 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1200,(R (R u43 (R Z2193 u41 41) 43) u59 59),(R u57 Z3123 57)⟩,⟨Z577,Z1414,(R u121 Z2519 121),Z3355⟩,⟨(R (R Z763 u8 8) u48 48),Z1528,(R Z2722 u49 49),Z3719⟩,⟨(R (R Z1027 u5 5) u17 17),(R u100 Z1839 100),(R u115 Z2838 115),(R (R Z4024 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4166,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1260 121),(R (R Z2302 u37 37) u41 41),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z628 u69 69),Z1450,Z2583,Z3441⟩,⟨Z856,(R u27 Z1552 27),Z2754,Z3782⟩,⟨(R u6 Z1067 6),(R u6 Z1920 6),(R Z2885 u64 64),Z4046⟩⟩,⟨⟨Z450,(R Z1317 u122 122),Z2335,Z3255⟩,⟨(R u70 Z670 70),(R Z1479 u125 125),(R u115 (R Z2644 u99 99) 115),Z3548⟩,⟨(R Z892 u66 66),(R Z1610 u64 64),Z2782,Z3837⟩,⟨Z1105,(R u71 Z1999 71),(R u121 Z2937 121),(R (R Z4082 u48 48) u112 112)⟩⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R u27 Z1382 27),(R Z2378 u112 112),Z3305⟩,⟨(R u7 Z706 7),Z1508,(R u115 (R u100 Z2681 100) 115),Z3602⟩,⟨Z975,Z1629,Z2802,Z3876⟩,⟨(R u71 Z1155 71),(R (R (R Z2138 u34 34) u41 41) u58 58),Z3095,(R (R Z4115 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4149,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1210 u72 72),(R u43 Z2233 43),(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R Z601 u5 5) u9 9),Z1418,(R u121 Z2532 121),Z3376⟩,⟨(R (R Z787 u72 72) u112 112),Z1533,Z2730,Z3735⟩,⟨Z1037,(R u100 (R Z1847 u99 99) 100),(R u115 Z2843 115),Z4029⟩⟩,⟨⟨(R u65 Z405 65),Z1270,Z2309,Z3231⟩,⟨(R u6 Z638 6),Z1456,(R Z2591 u122 122),Z3470⟩,⟨(R (R Z866 u2 2) u17 17),Z1564,Z2760,Z3805⟩,⟨(R u6 Z1074 6),(R u70 Z1940 70),Z2893,Z4052⟩⟩,⟨⟨Z457,(R Z1321 u122 122),Z2348,(R Z3259 u125 125)⟩,⟨(R u70 Z677 70),Z1485,Z2658,Z3568⟩,⟨Z898,Z1615,Z2786,Z3858⟩,⟨(R u7 Z1126 7),Z2011,(R u121 Z2944 121),Z4087⟩⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z1386,(R u43 Z2394 43),(R Z3314 u112 112)⟩,⟨(R u71 Z721 71),Z1512,(R u100 Z2685 100),Z3616⟩,⟨Z980,Z1636,Z2806,Z3881⟩,⟨Z1168,Z2150,(R Z3100 u122 122),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4158,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1215 u72 72),Z2265,(R Z3183 u58 58)⟩,⟨Z612,(R Z1422 u91 91),(R (R Z2564 u34 34) u49 49),Z3385⟩,⟨(R u65 Z821 65),(R u27 Z1539 27),Z2742,Z3750⟩,⟨Z1045,(R u100 Z1851 100),Z2847,Z4034⟩⟩,⟨⟨(R u65 Z412 65),(R Z1292 u58 58),Z2317,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u6 Z648 6),Z1462,(R u115 Z2624 115),Z3501⟩,⟨Z875,Z1576,Z2765,Z3825⟩,⟨(R u70 Z1091 70),(R u70 Z1947 70),Z2907,Z4058⟩⟩,⟨⟨Z466,(R (R u27 Z1347 27) u59 59),Z2361,Z3291⟩,⟨(R u7 Z688 7),Z1490,(R (R Z2670 u36 36) u51 51),Z3574⟩,⟨(R u115 Z928 115),Z1620,Z2791,Z3862⟩,⟨(R u71 Z1139 71),(R u100 Z2043 100),(R u121 (R u115 Z3036 115) 121),Z4093⟩⟩,⟨⟨Z557,Z1390,(R (R Z2406 u39 39) u48 48),Z3320⟩,⟨(R u71 Z729 71),Z1517,(R u100 Z2689 100),Z3696⟩,⟨Z988,(R u100 Z1730 100),Z2821,Z3885⟩,⟨Z1181,Z2161,(R u57 Z3106 57),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4162,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 (R u27 Z1229 27) 57),Z2280,Z3200⟩,⟨Z619,(R Z1426 u91 91),Z2574,Z3412⟩,⟨(R u65 Z830 65),Z1544,(R Z2750 u125 125),Z3775⟩,⟨(R Z1054 u69 69),Z1892,Z2859,Z4041⟩⟩,⟨⟨Z440,Z1306,(R Z2326 u125 125),Z3244⟩,⟨(R u70 Z661 70),Z1471,(R u115 Z2638 115),Z3512⟩,⟨Z882,(R Z1585 u91 91),Z2770,Z3829⟩,⟨(R u70 Z1099 70),Z1952,Z2911,Z4062⟩⟩,⟨⟨(R Z473 u66 66),(R u27 Z1378 27),Z2372,Z3297⟩,⟨(R u7 Z700 7),Z1496,(R u115 Z2677 115),Z3589⟩,⟨Z951,Z1624,Z2796,Z3868⟩,⟨(R u71 Z1148 71),(R u121 Z2100 121),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4098⟩⟩,⟨⟨Z569,Z1394,(R (R Z2430 u107 107) u112 112),Z3335⟩,⟨Z739,Z1522,(R u100 Z2693 100),Z3712⟩,⟨Z1002,(R (R Z1744 u66 66) u97 97),Z2834,Z4018⟩,⟨Z1193,(R Z2167 u122 122),(R u57 Z3116 57),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z4145 u48 48) u112 112),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1202,Z2223,(R u57 Z3124 57)⟩,⟨Z578,Z1415,(R u121 Z2523 121),Z3372⟩,⟨Z766,Z1529,(R (R Z2723 u37 37) u49 49),Z3722⟩,⟨Z1032,(R u100 Z1840 100),(R u115 Z2839 115),Z4025⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4167,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1261 121),Z2304,(R Z3208 u125 125)⟩,⟨(R Z631 u69 69),Z1451,Z2586,Z3443⟩,⟨Z858,(R u27 Z1553 27),Z2755,Z3800⟩,⟨(R u6 Z1069 6),(R u6 Z1925 6),Z2887,Z4047⟩⟩,⟨⟨Z451,(R Z1318 u122 122),Z2337,Z3256⟩,⟨(R u70 Z673 70),(R Z1480 u125 125),(R u115 (R Z2645 u99 99) 115),Z3563⟩,⟨(R Z894 u66 66),(R Z1612 u64 64),Z2783,Z3840⟩,⟨(R u7 Z1116 7),(R u71 Z2000 71),(R u121 Z2938 121),Z4083⟩⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R u27 Z1383 27),(R Z2379 u112 112),Z3308⟩,⟨(R u71 Z714 71),Z1509,(R u115 Z2682 115),Z3613⟩,⟨Z977,Z1633,Z2803,Z3877⟩,⟨(R u71 Z1156 71),(R (R Z2140 u41 41) u58 58),Z3096,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4150,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1212 u72 72),Z2239,(R (R Z3180 u58 58) u64 64)⟩,⟨(R (R Z602 u5 5) u9 9),Z1419,Z2541,Z3380⟩,⟨(R (R Z789 u72 72) u112 112),Z1534,Z2733,Z3742⟩,⟨Z1039,(R u100 (R Z1848 u99 99) 100),(R u115 Z2844 115),Z4030⟩⟩,⟨⟨(R u65 Z408 65),Z1271,Z2311,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u6 Z642 6),Z1457,(R Z2592 u122 122),Z3488⟩,⟨(R (R Z868 u2 2) u17 17),Z1569,Z2761,Z3806⟩,⟨(R u6 Z1077 6),(R u70 Z1941 70),Z2895,Z4054⟩⟩,⟨⟨Z459,(R (R u27 Z1344 27) u59 59),(R Z2351 u48 48),(R Z3260 u125 125)⟩,⟨(R u70 Z679 70),Z1486,Z2660,Z3569⟩,⟨(R u27 Z903 27),Z1616,Z2787,Z3859⟩,⟨(R u7 Z1127 7),(R (R (R (R Z2033 u8 8) u36 36) u39 39) u48 48),(R (R (R u121 Z2945 121) u122 122) u125 125),Z4088⟩⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z1387,(R u43 Z2395 43),(R Z3315 u112 112)⟩,⟨(R u71 Z723 71),Z1513,Z2686,Z3619⟩,⟨Z981,Z1637,Z2808,Z3882⟩,⟨Z1170,Z2154,(R Z3101 u122 122),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4159,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1216,(R u100 Z2269 100),(R (R Z3184 u58 58) u64 64)⟩,⟨Z613,(R Z1423 u91 91),(R (R (R Z2565 u34 34) u49 49) u58 58),Z3386⟩,⟨(R u65 Z824 65),(R u27 Z1540 27),Z2745,Z3756⟩,⟨Z1048,Z1880,(R u115 Z2849 115),Z4035⟩⟩,⟨⟨Z417,(R Z1293 u58 58),Z2320,(R Z3237 u59 59)⟩,⟨(R u6 Z650 6),Z1465,(R u115 Z2625 115),Z3505⟩,⟨Z876,(R Z1581 u91 91),Z2766,Z3826⟩,⟨(R u70 Z1093 70),(R u70 Z1949 70),Z2908,Z4059⟩⟩,⟨⟨(R Z468 u66 66),Z1375,Z2362,Z3292⟩,⟨(R u7 Z694 7),Z1491,(R u115 Z2674 115),Z3575⟩,⟨(R u115 Z931 115),Z1621,Z2792,Z3863⟩,⟨(R u71 Z1142 71),(R u100 Z2049 100),Z3052,(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨Z559,Z1391,Z2422,Z3328⟩,⟨(R u71 Z730 71),Z1518,(R u100 Z2690 100),Z3707⟩,⟨Z999,(R u100 Z1731 100),(R (R Z2829 u39 39) u51 51),Z3886⟩,⟨(R Z1186 u8 8),(R Z2164 u122 122),(R u57 Z3110 57),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z4163,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1249 121),(R (R Z2297 u37 37) u41 41),Z3204⟩,⟨Z622,Z1428,Z2577,Z3415⟩,⟨(R u65 Z832 65),(R u27 Z1547 27),(R Z2751 u125 125),Z3776⟩,⟨(R Z1055 u69 69),(R (R Z1900 u69 69) u97 97),Z2863,Z4043⟩⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z1307,(R Z2327 u125 125),Z3245⟩,⟨(R u70 Z664 70),(R Z1476 u125 125),(R u115 (R Z2641 u99 99) 115),Z3517⟩,⟨Z884,(R Z1586 u91 91),Z2771,Z3830⟩,⟨(R u70 Z1100 70),(R u71 Z1988 71),(R u57 Z2925 57),Z4077⟩⟩,⟨⟨Z474,(R u27 Z1379 27),Z2374,Z3299⟩,⟨(R u7 Z701 7),Z1497,(R u115 Z2678 115),Z3591⟩,⟨Z952,Z1626,Z2797,Z3873⟩,⟨(R u71 Z1150 71),(R u121 Z2109 121),(R (R Z3076 u58 58) u59 59),Z4099⟩⟩,⟨⟨Z574,Z1395,(R (R Z2431 u107 107) u112 112),Z3337⟩,⟨Z745,Z1523,Z2700,Z3713⟩,⟨Z1003,(R u100 Z1836 100),Z2835,Z4019⟩,⟨Z1194,(R Z2168 u122 122),(R u57 Z3117 57),(R (R Z4140 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R Z4146 u48 48) u112 112),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1204,(R u43 Z2226 43),Z3158⟩,⟨Z579,Z1416,(R u121 (R u115 Z2525 115) 121),Z3373⟩,⟨Z771,Z1530,(R (R Z2725 u37 37) u49 49),Z3724⟩,⟨Z1034,(R u100 Z1841 100),Z2840,Z4027⟩⟩,⟨⟨(R u65 Z402 65),(R Z1263 u91 91),Z2306,(R (R Z3209 u122 122) u125 125)⟩,⟨Z633,Z1453,(R Z2588 u122 122),Z3446⟩,⟨Z860,Z1562,Z2758,Z3801⟩,⟨(R u6 Z1071 6),(R u70 Z1935 70),Z2888,Z4049⟩⟩,⟨⟨Z453,(R Z1319 u122 122),Z2339,Z3257⟩,⟨(R u70 Z674 70),Z1481,(R u115 (R Z2646 u99 99) 115),Z3564⟩,⟨(R Z896 u66 66),(R Z1613 u64 64),Z2784,Z3841⟩,⟨(R u7 Z1120 7),(R u71 Z2004 71),(R u121 Z2942 121),Z4085⟩⟩,⟨⟨Z501,(R u27 Z1384 27),(R Z2381 u112 112),(R Z3311 u112 112)⟩,⟨(R u71 Z717 71),Z1510,(R u115 (R u100 Z2683 100) 115),Z3614⟩,⟨Z978,Z1634,Z2804,Z3879⟩,⟨Z1158,(R (R (R Z2141 u34 34) u41 41) u58 58),Z3097,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4151,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1213 u72 72),(R u100 Z2263 100),(R (R Z3181 u58 58) u64 64)⟩,⟨Z609,Z1420,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3382⟩,⟨(R (R Z790 u72 72) u112 112),(R u27 Z1535 27),Z2736,Z3746⟩,⟨Z1041,(R u100 (R Z1849 u99 99) 100),(R u115 Z2845 115),Z4031⟩⟩,⟨⟨(R u65 Z409 65),Z1275,Z2313,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u6 Z644 6),Z1459,(R Z2593 u122 122),Z3491⟩,⟨Z872,Z1570,Z2762,Z3823⟩,⟨(R u70 Z1086 70),(R u70 Z1944 70),Z2896,(R (R Z4055 u48 48) u112 112)⟩⟩,⟨⟨Z460,(R (R u27 Z1345 27) u59 59),(R Z2353 u48 48),(R Z3261 u125 125)⟩,⟨Z682,Z1487,Z2662,Z3570⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),Z1617,Z2788,Z3860⟩,⟨(R u7 Z1129 7),(R u100 Z2038 100),(R u121 Z3026 121),Z4089⟩⟩,⟨⟨Z527,Z1388,Z2398,(R Z3316 u112 112)⟩,⟨(R u71 Z726 71),Z1514,(R u100 Z2687 100),Z3620⟩,⟨Z982,Z1638,Z2810,Z3883⟩,⟨Z1172,Z2156,(R Z3102 u122 122),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4160,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2272 u107 107) u112 112),Z3198⟩,⟨Z616,(R Z1424 u91 91),(R (R (R Z2566 u34 34) u49 49) u58 58),Z3388⟩,⟨(R u65 Z826 65),(R u27 Z1541 27),(R Z2747 u125 125),Z3757⟩,⟨(R Z1051 u69 69),Z1881,(R u115 Z2850 115),Z4037⟩⟩,⟨⟨Z421,(R Z1295 u58 58),(R Z2323 u125 125),Z3242⟩,⟨(R u6 Z651 6),Z1466,(R u115 Z2627 115),Z3508⟩,⟨Z878,(R Z1582 u91 91),Z2767,Z3827⟩,⟨(R u70 Z1095 70),(R u70 Z1950 70),Z2909,Z4060⟩⟩,⟨⟨(R Z469 u66 66),(R u27 Z1376 27),Z2363,Z3294⟩,⟨(R u7 Z695 7),Z1492,(R u115 Z2675 115),Z3578⟩,⟨(R u115 Z937 115),Z1622,Z2793,Z3864⟩,⟨(R u71 Z1144 71),(R (R Z2061 u72 72) u112 112),(R (R (R Z3073 u58 58) u59 59) u64 64),Z4095⟩⟩,⟨⟨Z560,Z1392,Z2424,Z3331⟩,⟨(R u71 Z732 71),Z1519,Z2691,Z3708⟩,⟨Z1000,(R u100 Z1733 100),(R (R Z2832 u39 39) u51 51),Z4015⟩,⟨(R Z1187 u8 8),Z2165,(R u57 Z3111 57),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u71 Z313 71),Z4164,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1251 121),(R Z2299 u41 41),(R (R Z3205 u122 122) u125 125)⟩,⟨Z625,Z1430,Z2579,Z3417⟩,⟨Z840,Z1549,(R Z2752 u125 125),Z3778⟩,⟨(R Z1056 u69 69),(R (R Z1901 u69 69) u97 97),(R Z2880 u64 64),Z4044⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z1309,(R Z2328 u125 125),Z3246⟩,⟨(R u70 Z667 70),(R Z1477 u125 125),(R u115 Z2642 115),Z3519⟩,⟨Z886,Z1587,Z2780,Z3833⟩,⟨(R u70 Z1102 70),(R u71 Z1993 71),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),Z4079⟩⟩,⟨⟨(R u27 Z480 27),(R u27 Z1380 27),(R Z2376 u112 112),Z3301⟩,⟨(R u7 Z703 7),Z1499,(R u115 (R u100 Z2679 100) 115),Z3593⟩,⟨Z964,Z1627,Z2800,Z3874⟩,⟨(R u71 Z1152 71),(R (R Z2112 u97 97) u107 107),Z3084,Z4100⟩⟩,⟨⟨Z575,Z1412,(R (R Z2433 u107 107) u112 112),Z3339⟩,⟨Z751,Z1525,Z2704,Z3716⟩,⟨Z1004,(R u100 Z1837 100),Z2836,Z4021⟩,⟨Z1196,(R Z2169 u122 122),(R u57 Z3118 57),(R (R Z4142 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u100 Z187 100),Z4148,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1207,(R u43 Z2227 43),Z3178⟩,⟨Z580,Z1417,(R u121 (R u115 Z2529 115) 121),Z3375⟩,⟨Z777,Z1531,(R (R Z2726 u37 37) u49 49),Z3733⟩,⟨Z1035,(R u100 (R Z1846 u99 99) 100),Z2841,Z4028⟩⟩,⟨⟨(R u65 Z403 65),Z1269,Z2307,Z3211⟩,⟨(R u6 Z635 6),Z1455,(R Z2589 u122 122),Z3469⟩,⟨Z863,Z1563,Z2759,Z3803⟩,⟨(R u6 Z1073 6),(R u70 Z1938 70),Z2889,Z4050⟩⟩,⟨⟨Z454,(R Z1320 u122 122),Z2346,(R Z3258 u125 125)⟩,⟨(R u70 Z676 70),Z1482,Z2647,Z3566⟩,⟨(R Z897 u66 66),Z1614,Z2785,Z3854⟩,⟨(R u7 Z1124 7),(R Z2005 u99 99),(R u121 Z2943 121),Z4086⟩⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),(R u27 Z1385 27),Z2382,(R Z3313 u112 112)⟩,⟨(R u71 Z720 71),Z1511,Z2684,Z3615⟩,⟨Z979,Z1635,Z2805,Z3880⟩,⟨Z1163,Z2147,(R Z3099 u122 122),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4152,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1214 u72 72),(R u100 Z2264 100),(R Z3182 u64 64)⟩,⟨Z610,Z1421,(R (R Z2563 u49 49) u58 58),Z3384⟩,⟨(R (R Z791 u72 72) u112 112),Z1538,Z2738,Z3749⟩,⟨Z1043,(R u100 (R Z1850 u99 99) 100),Z2846,Z4032⟩⟩,⟨⟨(R u65 Z411 65),(R Z1291 u58 58),Z2315,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u6 Z647 6),Z1460,(R u115 Z2621 115),Z3498⟩,⟨Z873,Z1575,Z2764,Z3824⟩,⟨(R u70 Z1089 70),(R u70 Z1946 70),Z2906,Z4056⟩⟩,⟨⟨Z463,(R (R u27 Z1346 27) u59 59),Z2360,(R Z3263 u125 125)⟩,⟨Z686,Z1488,Z2665,Z3572⟩,⟨Z925,Z1618,Z2790,Z3861⟩,⟨(R u7 Z1130 7),Z2040,(R u121 (R u115 Z3027 115) 121),Z4091⟩⟩,⟨⟨Z550,Z1389,(R u43 Z2401 43),Z3318⟩,⟨(R u71 Z727 71),Z1516,Z2688,Z3689⟩,⟨Z985,Z1639,Z2815,Z3884⟩,⟨Z1174,Z2158,(R Z3104 u122 122),(R (R Z4132 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),Z4161,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39)⟩,(R u57 Z1223 57),Z2276,Z3199⟩,⟨Z618,(R Z1425 u91 91),Z2570,Z3390⟩,⟨(R u65 Z828 65),Z1543,(R Z2748 u125 125),Z3763⟩,⟨(R Z1053 u69 69),Z1886,Z2856,(R (R Z4040 u48 48) u112 112)⟩⟩,⟨⟨Z437,Z1301,(R Z2325 u125 125),Z3243⟩,⟨(R u6 Z653 6),Z1468,(R u115 Z2629 115),Z3509⟩,⟨Z880,(R Z1583 u91 91),Z2768,Z3828⟩,⟨(R u70 Z1097 70),(R u70 Z1951 70),Z2910,Z4061⟩⟩,⟨⟨(R Z472 u66 66),(R u27 Z1377 27),Z2365,Z3295⟩,⟨(R u7 Z697 7),Z1494,(R u115 (R u100 Z2676 100) 115),Z3579⟩,⟨(R (R Z945 u67 67) u91 91),Z1623,Z2794,Z3866⟩,⟨(R u71 Z1146 71),(R u121 Z2096 121),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4097⟩⟩,⟨⟨Z563,Z1393,(R (R Z2429 u107 107) u112 112),Z3333⟩,⟨Z735,Z1520,(R u100 Z2692 100),Z3710⟩,⟨Z1001,Z1736,(R u115 Z2833 115),Z4016⟩,⟨Z1190,(R Z2166 u122 122),(R u57 Z3112 57),Z4138⟩⟩⟩,⟨⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4165,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1252 121),(R (R Z2301 u37 37) u41 41),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z627 u69 69),Z1433,Z2580,Z3437⟩,⟨Z845,Z1550,Z2753,Z3780⟩,⟨(R u6 Z1065 6),Z1905,(R Z2881 u64 64),Z4045⟩⟩,⟨⟨Z448,Z1312,Z2329,Z3247⟩,⟨(R u70 Z668 70),(R Z1478 u125 125),(R u115 (R Z2643 u99 99) 115),Z3545⟩,⟨Z889,(R Z1609 u64 64),Z2781,Z3835⟩,⟨(R u70 Z1103 70),(R u71 Z1994 71),(R u121 Z2936 121),Z4081⟩⟩,⟨⟨(R u43 Z481 43),(R u27 Z1381 27),(R Z2377 u112 112),Z3303⟩,⟨(R u7 Z704 7),Z1502,(R u115 Z2680 115),Z3596⟩,⟨Z973,Z1628,Z2801,Z3875⟩,⟨(R u71 Z1153 71),Z2117,Z3085,Z4101⟩⟩,⟨⟨Z576,Z1413,(R u121 (R u115 Z2516 115) 121),Z3341⟩,⟨(R (R Z761 u8 8) u48 48),Z1526,(R (R Z2721 u37 37) u49 49),Z3718⟩,⟨(R (R Z1025 u5 5) u17 17),(R u100 Z1838 100),(R u115 Z2837 115),Z4023⟩,⟨Z1198,(R u43 Z2177 43),(R u57 Z3122 57),(R (R Z4143 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447112 ok2447112)
