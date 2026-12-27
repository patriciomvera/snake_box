import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2477944 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 1044949476249731208) (lf 68726792478821)) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 990909030104334484) (lf 13577312605488510992464)) (node (node (lf 102815008792731) (lf 15704342545) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 16980353181) (lf 2072701)) (node (node (lf 11208532131) (lf 17046683712) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 1062975421309026468) (lf 3260685))) (node (node (node (lf 110512261243017) (lf 3490139) (lf 110512261243017) (lf 110512261243017)) (lf 129204361715875) (lf 14832738507) (lf 132507057873069)) (node (node (lf 117108525670547) (lf 10201636888) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 16711885001) (lf 141303419117745)) (node (node (lf 2214830101) (lf 119856968712216) (lf 2214830101) (lf 2214830101)) (lf 66524816023593) (lf 140202699612319) (lf 1153060608667254972)) (node (node (lf 95119098552483) (lf 125358956118106) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022027194524) (lf 66527500738601) (lf 3195163))) (node (node (node (lf 1679493) (lf 3359083) (lf 1679493) (lf 1679493)) (lf 7315234853) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 83573018345606) (lf 10201653272) (lf 83573018345606) (lf 83573018345606)) (lf 837768498751226002) (lf 122610245066955) (lf 17114800375)) (node (node (lf 8117414157133615939732) (lf 136350717116456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665770) (lf 17248755921) (lf 140204310388959)) (node (node (lf 3154452519) (lf 138554572243056) (lf 3154452519) (lf 3154452519)) (lf 105015844126878) (lf 132506789388457) (lf 3424553))) (node (node (node (lf 1695903) (lf 3359091) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 186923151458389) (lf 16175194287)) (node (node (lf 119307280490633) (lf 11274616849) (lf 119307280490633) (lf 119307280490633)) (lf 103915996881045) (lf 68725718556701) (lf 136904835801273)) (node (node (lf 10671579287) (lf 116560715481146) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 59930430971941) (lf 17249050865)) (node (lf 89464347790445215167578120) (lf 125907840344261) (lf 130307900334251) (lf 3408183)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 120410416455883) (lf 68726792478765)) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 188022797303830) (lf 13577312605488242360368)) (node (node (lf 120409073885339) (lf 16643981329) (lf 120409073885339) (lf 120409073885339)) (lf 4362543129) (lf 1826911) (lf 1711436586065690684)) (node (node (lf 11476983971) (lf 15705112682) (lf 11476983971) (lf 11476983971)) (lf 95509714816837451367415836) (lf 16577847529) (lf 3211535))) (node (node (node (lf 237585) (lf 3162463) (lf 237585) (lf 237585)) (lf 1053937981860438178) (lf 15906513101) (lf 139104127639757)) (node (node (lf 117110136316053) (lf 1089600) (lf 117110136316053) (lf 117110136316053)) (lf 1080961229026328720) (lf 1117012018828214424) (lf 9445818464107209818288)) (node (node (lf 6241361941) (lf 136349643374616) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 14967054545) (lf 69827243663455)) (node (node (lf 125905692565667) (lf 138553095848026) (lf 125905692565667) (lf 125905692565667)) (lf 4362592303) (lf 16175145189) (lf 3211553))) (node (node (node (lf 918828892453732484) (lf 3309933) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992683) (lf 132505178595529) (lf 69826572574827)) (node (node (lf 18143619768341) (lf 1105984) (lf 18143619768341) (lf 18143619768341)) (lf 29140480991253) (lf 999920078253867210) (lf 66527500640313)) (node (node (lf 4228128799) (lf 12080119860) (lf 4228128799) (lf 4228128799)) (lf 94905178124557991190806554) (lf 999920078052524192) (lf 1153061708850118846)) (node (node (lf 11745435815) (lf 139654889193596) (lf 11745435815) (lf 11745435815)) (lf 139650795946142) (lf 136905372803273) (lf 3309867))) (node (node (node (lf 139273) (lf 3506547) (lf 139273) (lf 139273)) (lf 7449468971) (lf 186923151433748) (lf 16040943823)) (node (node (lf 6789122479188201341064) (lf 12482723857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 14832853197) (lf 1121531562716496056)) (node (node (lf 14966579351) (lf 131953878499386) (lf 14966579351) (lf 14966579351)) (lf 35738222026797) (lf 195720049893412) (lf 3350935)) (node (lf 97318121824421) (lf 1026932878649892996) (lf 131407411765419) (lf 3359035)))) (node (node (node (node (lf 1351813) (lf 3539285) (lf 1351813) (lf 1351813)) (lf 58827831894059) (lf 119860593524939) (lf 68727060930637)) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (lf 35737416605737) (lf 8120901657) (lf 141303419363561)) (node (node (lf 120409073868947) (lf 17046683665) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 8523603999) (lf 1711436585126035516)) (node (node (lf 8338730055520019054755) (lf 17047289982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 1108016365787955366) (lf 3326223))) (node (node (node (lf 630813) (lf 3375461) (lf 630813) (lf 630813)) (lf 3288703019) (lf 8707854109071898132676) (lf 132507057823917)) (node (node (lf 7822230220957683957892) (lf 15301910628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 434227) (lf 12765696389844770185242) (lf 24831279154)) (node (node (lf 12684861595) (lf 102265856147496) (lf 12684861595) (lf 12684861595)) (lf 136351858458792) (lf 14966988961) (lf 1720444884832075838)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 16712081641) (lf 3195173))) (node (node (node (lf 148437157003280) (lf 3309935) (lf 148437157003280) (lf 148437157003280)) (lf 15906250925) (lf 16174948553) (lf 1648379043718709294)) (node (node (lf 84626873552489231146975240) (lf 15301927012) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464594523139899412) (lf 999919527894007962) (lf 1693419987324829752)) (node (node (lf 6375596059) (lf 125356405981236) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 1153042465383121056) (lf 141304359002361)) (node (lf 26940786663461) (lf 35738221944865) (lf 9150666052578913616040) (lf 3309873))) (node (node (node (lf 1187977) (lf 3408249) (lf 1187977) (lf 1187977)) (lf 91277957943850287122169894) (lf 117112149942421) (lf 17114718415)) (node (node (lf 7969822190145161576584) (lf 1638417) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228276247) (lf 139103053766869) (lf 8389615707)) (node (node (lf 35736342749209) (lf 1638464) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504349) (lf 125909316706469) (lf 3514795)) (node (lf 97318121824393) (lf 119311039013061) (lf 1071986469458493610) (lf 3277117)))) (node (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 6241787981) (lf 110016382146554406048989228)) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (lf 91880723694654925561987088) (lf 14564368537) (lf 141303419347153)) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 14967070879) (lf 139104127525053)) (node (node (lf 55528894308389) (lf 131955623329876) (lf 55528894308389) (lf 55528894308389)) (lf 851282596235411612) (lf 135255903977638) (lf 3424537))) (node (node (node (lf 1417361) (lf 3506533) (lf 1417361) (lf 1417361)) (lf 3288703013) (lf 14966972619) (lf 139104127590573)) (node (node (lf 2080579607) (lf 16912523388) (lf 2080579607) (lf 2080579607)) (lf 12148170915) (lf 122610379350171) (lf 1859795)) (node (node (lf 14832378013) (lf 119858042454056) (lf 14832378013) (lf 14832378013)) (lf 34638710399019) (lf 14832836769) (lf 141304358953151)) (node (node (lf 8412526037914533249156) (lf 136355146301546) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341871) (lf 16712016041) (lf 3211559))) (node (node (node (lf 1302663) (lf 3441009) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 14698569875) (lf 132507192090831)) (node (node (lf 84628054252200188107194376) (lf 16912539772) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103915996995733) (lf 51133398294557) (lf 136905775456441)) (node (node (lf 10805829787) (lf 138550545711156) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 1925347) (lf 17249067257)) (node (lf 57727112241161) (lf 11806208975238779502624) (lf 13355992209000642732074) (lf 3473717))) (node (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 990910679573217476) (lf 62129856946281)) (node (node (lf 50031738740763) (lf 14630469649) (lf 50031738740763) (lf 50031738740763)) (lf 1396149973103722518) (lf 14832804045) (lf 8523833403)) (node (node (lf 10805829789) (lf 15704342592) (lf 10805829789) (lf 10805829789)) (lf 35738221977645) (lf 130307497435301) (lf 3227913)) (node (lf 128104984289445) (lf 128106595131529) (lf 62129722712165) (lf 3440961))))) (node (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (lf 8560118009301034123428) (lf 1044953874296242312) (lf 59930565189709)) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 990910679573102740) (lf 13577312605488510992432)) (node (node (lf 120407194837147) (lf 15704662122) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 139103053717709) (lf 68727731888189)) (node (node (lf 11476967587) (lf 14228717652) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 1062977070777794724) (lf 3293453))) (node (node (node (lf 6198790635083801870468) (lf 3195229) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167055019) (lf 15906480331) (lf 139104127639781)) (node (node (lf 117110136283283) (lf 11275378728) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 14564270233) (lf 9445818464107210014928)) (node (node (lf 4093911069) (lf 125354526933016) (lf 4093911069) (lf 4093911069)) (lf 66524816023577) (lf 1144036915530023070) (lf 139104060407996)) (node (node (lf 99517145063587) (lf 128657491050586) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 66528037642281) (lf 3244315))) (node (node (node (lf 1417373) (lf 3391851) (lf 1417373) (lf 1417373)) (lf 7315365933) (lf 184723389906960) (lf 9298226494919463764140)) (node (node (lf 86871620378758) (lf 11275395112) (lf 86871620378758) (lf 86871620378758)) (lf 1482805) (lf 122610245066907) (lf 2040055)) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665754) (lf 17248755873) (lf 140204310257855)) (node (node (lf 161631296618535) (lf 139654083887216) (lf 161631296618535) (lf 161631296618535)) (lf 139650796044462) (lf 136904835899593) (lf 3457321))) (node (node (node (lf 1695919) (lf 3391859) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 1531274456747122708) (lf 140203907735759)) (node (node (lf 119309428007061) (lf 11275477032) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571364) (lf 12839352759550854397980) (lf 1153058410315186392)) (node (node (lf 12819095707) (lf 119859250413626) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 195720318353509) (lf 17249018097)) (node (lf 89464347826474012186542088) (lf 125908377215173) (lf 130307900137643) (lf 3424567)))) (node (node (node (node (lf 89070240841860) (lf 3424597) (lf 89070240841860) (lf 89070240841860)) (lf 8560118009301034107016) (lf 129206509478091) (lf 68727060930661)) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622121) (lf 1777753) (lf 13577312604388730732592)) (node (node (lf 102815008776339) (lf 16644186232) (lf 102815008776339) (lf 102815008776339)) (lf 8120705081) (lf 8523604059) (lf 1711436586065559612)) (node (node (lf 12013854883) (lf 16107765872) (lf 12013854883) (lf 12013854883)) (lf 103916399665325) (lf 16040927399) (lf 3244303))) (node (node (node (lf 368657) (lf 3318163) (lf 368657) (lf 368657)) (lf 1053944579064430763) (lf 14832738501) (lf 139104127639725)) (node (node (lf 117110136348821) (lf 1638533) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026295952) (lf 1794139) (lf 9445818464106941382832)) (node (node (lf 6241624093) (lf 138548666662936) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 17248805081) (lf 69827243532351)) (node (node (lf 125906229436579) (lf 139652607492186) (lf 125906229436579) (lf 125906229436579)) (lf 4362592287) (lf 16712016101) (lf 3277089))) (node (node (node (lf 253969) (lf 3342701) (lf 253969) (lf 253969)) (lf 15906218155) (lf 16174948559) (lf 62129856929839)) (node (node (lf 18143619768329) (lf 1638535) (lf 18143619768329) (lf 18143619768329)) (lf 31339638464533) (lf 999920078253867162) (lf 206716307046488)) (node (node (lf 6375612447) (lf 13423247412) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 1153043565163249824) (lf 1153061708849987774)) (node (lf 11745419427) (lf 1144019321196232862) (lf 136905372803241) (lf 3522863))) (node (node (node (lf 270353) (lf 3539315) (lf 270353) (lf 270353)) (lf 4228243495) (lf 119311307530389) (lf 16040943791)) (node (node (lf 7969714099905612644488) (lf 12483436602) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 16980353243) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 136351925076026) (lf 14966841503) (lf 14966841503)) (lf 35738222026781) (lf 195720318328868) (lf 3416479)) (node (lf 101716168335525) (lf 1026937276696404100) (lf 129207851638955) (lf 3391803)))) (node (node (node (node (lf 1613957) (lf 3359063) (lf 1613957) (lf 1613957)) (lf 1342104577880981547) (lf 128656686547147) (lf 68727060930605)) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (lf 62125695672361) (lf 66526426865689) (lf 141303419363537)) (node (node (lf 837756402579759250) (lf 17046839422) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 1576329145188302878) (lf 141304224653533)) (node (node (lf 1351717) (lf 119860995244116) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 130857454813350) (lf 3195157))) (node (node (node (lf 630829) (lf 3391845) (lf 630829) (lf 630829)) (lf 3020251173) (lf 14027448523) (lf 139104396091597)) (node (node (lf 7822230220957885309060) (lf 15704563818) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959857203) (lf 1558312547454246938) (lf 2023651)) (node (node (lf 14832345243) (lf 11274813480) (lf 14832345243) (lf 14832345243)) (lf 136351858458776) (lf 17248805025) (lf 1720444884831944766)) (node (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 8523341883) (lf 16175145161) (lf 3227941))) (node (node (node (lf 1302673) (lf 3342703) (lf 1302673) (lf 1302673)) (lf 12684992677) (lf 8855378520966094717072) (lf 1648386740300103726)) (node (node (lf 84628054252200188107210772) (lf 15704580202) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11363464596172608667668) (lf 1810525) (lf 1693419987324829752)) (node (node (lf 4228112407) (lf 128654940913716) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 1876195) (lf 141304359002353)) (node (lf 57727112241189) (lf 96716463925156082222497824) (lf 1925227) (lf 3375413))) (node (node (node (lf 1319057) (lf 3424633) (lf 1319057) (lf 1319057)) (lf 11879702699) (lf 121510599237781) (lf 17114718383)) (node (node (lf 7969822190145161560200) (lf 1638545) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396149973103820838) (lf 121510733455517) (lf 8389615675)) (node (node (lf 35736342732825) (lf 14227767360) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860085) (lf 130307766132933) (lf 3547567)) (node (lf 101716168335497) (lf 128107132035269) (lf 1062978719843958954) (lf 3350935)))) (node (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 7315628109) (lf 132507057873125)) (node (node (lf 99516071190675) (lf 1106053) (lf 99516071190675) (lf 99516071190675)) (lf 91882494582086001678942224) (lf 136903762026697) (lf 141303419347121)) (node (node (lf 2214830107) (lf 10201071640) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 17114587343) (lf 140754468831452)) (node (node (lf 55528894341157) (lf 136353669906516) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022429913260) (lf 1908841) (lf 3490073))) (node (node (node (lf 1679505) (lf 3539301) (lf 1679505) (lf 1679505)) (lf 4094042157) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 204823) (lf 17046741118) (lf 204823) (lf 204823)) (lf 12148170899) (lf 121510733439179) (lf 1859763)) (node (node (lf 12684861589) (lf 125355600674856) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 17248788689) (lf 141304358887647)) (node (node (lf 8412526040113556504708) (lf 138554169589866) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341855) (lf 15638012073) (lf 3227943))) (node (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 119860996235410) (lf 132507192090799)) (node (node (lf 88520954912905) (lf 17046757502) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447589) (lf 68725718605901) (lf 141303956185305)) (node (node (lf 10805829783) (lf 139650057355316) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 1859747) (lf 17249067249)) (node (lf 57727649128485) (lf 11806208975238511067168) (lf 1630370142566047786) (lf 3506485))) (node (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 8117540287063797563540) (lf 62129856946225)) (node (node (lf 1270046982769180699) (lf 14630920282) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1396149972701069334) (lf 16980353237) (lf 8255266907)) (node (node (lf 10805829785) (lf 16107044928) (lf 10805829785) (lf 10805829785)) (lf 35738221977629) (lf 1062977070778040516) (lf 3178765)) (node (lf 101716168319113) (lf 128107668971721) (lf 68727060930667) (lf 3473729))))) (node (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 1044953874766045320) (lf 59930565189677)) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 6376071191) (lf 111225344864161882050265136)) (node (node (lf 102814874558611) (lf 16107044881) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 139103053717661) (lf 68726792364093)) (node (node (lf 12013838499) (lf 14631370842) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 16040927459) (lf 3326221))) (node (node (node (lf 7379382255801213173892) (lf 3277149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167022243) (lf 14027432133) (lf 130307900350669)) (node (node (lf 99516339658901) (lf 12080685108) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 16711884953) (lf 9445818464107210014896)) (node (node (lf 6241394717) (lf 128653061865496) (lf 6241394717) (lf 6241394717)) (lf 66524279021593) (lf 14967087321) (lf 1153060608667254972)) (node (node (lf 125905424130211) (lf 131956025983066) (lf 125905424130211) (lf 125905424130211)) (lf 4362592315) (lf 1621357445551783976) (lf 3277083))) (node (node (node (lf 1679517) (lf 3441003) (lf 1679517) (lf 1679517)) (lf 11879686315) (lf 14027448525) (lf 9298240007367613317292)) (node (node (lf 86871553228934) (lf 12080701492) (lf 86871553228934) (lf 86871553228934)) (lf 31339638579237) (lf 122610245001371) (lf 2089207)) (node (node (lf 2214846491) (lf 139649252048936) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550600218) (lf 17248690337) (lf 140203773386943)) (node (node (lf 96218610196643) (lf 138555109113976) (lf 96218610196643) (lf 96218610196643)) (lf 139650796044446) (lf 136904835899561) (lf 3162411))) (node (node (node (lf 927837191354318982) (lf 3424627) (lf 927837191354318982) (lf 927837191354318982)) (lf 3154468903) (lf 1531274456747122708) (lf 140203907735727)) (node (node (lf 101715631349897) (lf 12080021521) (lf 101715631349897) (lf 101715631349897)) (lf 846777897163571348) (lf 12839492372788972978204) (lf 1153058410315186360)) (node (node (lf 14966579355) (lf 125356808634426) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 1603340847951945764) (lf 1157564759124410608)) (node (lf 89464347826477860678582280) (lf 125908377247941) (lf 131407411962059) (lf 3506487)))) (node (node (node (node (lf 1122437) (lf 3473749) (lf 1122437) (lf 1122437)) (lf 1400875) (lf 129207314784459) (lf 62129722662989)) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 8120901717) (lf 141303419363565)) (node (node (lf 120407194820755) (lf 16912449553) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 6376087583) (lf 14020088513050138345532)) (node (node (lf 12013887651) (lf 16644636792) (lf 12013887651) (lf 12013887651)) (lf 103916399665309) (lf 16577798311) (lf 3260687))) (node (node (node (lf 630801) (lf 3342687) (lf 630801) (lf 630801)) (lf 1053944578930204834) (lf 15906480325) (lf 139104396091621)) (node (node (lf 6641530511650192507012) (lf 14228168788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1080961228892078224) (lf 52233044189211) (lf 9445818463007429755056)) (node (node (lf 10805813403) (lf 139648178307096) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 14967054497) (lf 69826438225983)) (node (node (lf 99517413531813) (lf 128658162139236) (lf 99517413531813) (lf 99517413531813)) (lf 8523358271) (lf 15638241481) (lf 3293473))) (node (node (node (lf 385041) (lf 3162479) (lf 385041) (lf 385041)) (lf 11879686309) (lf 14027432137) (lf 69826572574767)) (node (node (lf 48930482233367) (lf 14228185172) (lf 48930482233367) (lf 48930482233367)) (lf 11363464596172608782372) (lf 999920078253801626) (lf 206716307046456)) (node (node (lf 2080595991) (lf 116560312827956) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 1153043565163184288) (lf 1153061708313116862)) (node (lf 783718705347707014) (lf 35738356260913) (lf 132506789159081) (lf 3178801))) (node (node (node (lf 401425) (lf 3252619) (lf 401425) (lf 401425)) (lf 7449468967) (lf 121510330785989) (lf 140203773485263)) (node (node (lf 7969822190145161576596) (lf 524305) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825623063) (lf 14832853149) (lf 8523849851)) (node (node (lf 8191210140627843104918) (lf 138550948364346) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 128108474425541) (lf 3449251)) (node (lf 128104447402149) (lf 1026937276964839556) (lf 1071986469458690250) (lf 3440955)))) (node (node (node (node (lf 1122439) (lf 3408215) (lf 1122439) (lf 1122439)) (lf 1342130966160048171) (lf 128657491869899) (lf 68726792429645)) (node (node (lf 1243022086335823893) (lf 3473791) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 62126769446957) (lf 14564368585) (lf 141303419363505)) (node (node (lf 981871590655615122) (lf 92369177608216) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542169) (lf 14967070927) (lf 141304224653501)) (node (node (lf 29140078370853) (lf 125358553464916) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 135255501324454) (lf 3227925))) (node (node (node (lf 1207006484530167824) (lf 3424613) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 4094009387) (lf 14966989007) (lf 139104396091565)) (node (node (lf 1237015) (lf 16107217008) (lf 1237015) (lf 1237015)) (lf 483379) (lf 1558312547588464666) (lf 2023635)) (node (node (lf 10805813397) (lf 13423149096) (lf 10805813397) (lf 10805813397)) (lf 136351858360472) (lf 14832836817) (lf 1720444884026638398)) (node (node (lf 6641602578041397330052) (lf 139653278580836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705583) (lf 16175145129) (lf 3309861))) (node (node (node (lf 1433745) (lf 3375473) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 14698586323) (lf 16175194347)) (node (node (lf 84628054252196339615170568) (lf 16107233392) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101716973740197) (lf 51133398294605) (lf 141303956300009)) (node (node (lf 6375596055) (lf 131953475846196) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 15772459235) (lf 17249067261)) (node (lf 26940786663433) (lf 11806208975238779568176) (lf 61030211084331) (lf 3391797))) (node (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (lf 11879702695) (lf 119311307415701) (lf 9372026984762365821102)) (node (node (lf 1269787) (lf 14227767313) (lf 1269787) (lf 1269787)) (lf 1396149973103820822) (lf 139103053766861) (lf 8523833451)) (node (node (lf 10625473221738958618640) (lf 14630469696) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860077) (lf 130307766132901) (lf 3383707)) (node (lf 128105521160359) (lf 128107668906181) (lf 1071985919098699946) (lf 3375425)))) (node (node (node (node (lf 145137145610249) (lf 3391835) (lf 145137145610249) (lf 145137145610249)) (lf 129205167038635) (lf 14027432139) (lf 139104396091627)) (node (node (lf 117108257235091) (lf 1089553) (lf 117108257235091) (lf 117108257235091)) (lf 91882494649641645491191824) (lf 119311307448473) (lf 132507057660081)) (node (node (lf 1946378261) (lf 13423018008) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 17114587295) (lf 140754468831420)) (node (node (lf 1315079681447624741) (lf 138552693194836) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1135011022429913244) (lf 66528037642341) (lf 3522841))) (node (node (node (lf 1286277) (lf 3211625) (lf 1286277) (lf 1286277)) (lf 7315267629) (lf 16040845519) (lf 9298240007368016167084)) (node (node (lf 253975) (lf 1105937) (lf 253975) (lf 253975)) (lf 12550824099) (lf 121510733439131) (lf 1728691)) (node (node (lf 14832345237) (lf 128654135607336) (lf 14832345237) (lf 14832345237)) (lf 34638576115755) (lf 14832771233) (lf 141304358887615)) (node (node (lf 8412526040113757855876) (lf 139653681234026) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866543) (lf 136905372803301) (lf 3309863))) (node (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (lf 3288719403) (lf 1744981) (lf 17114734831)) (node (node (lf 101715631349909) (lf 10200743953) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447573) (lf 68725718605853) (lf 141303956185273)) (node (node (lf 12819112095) (lf 12482773050) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 15772442787) (lf 141304224751857)) (node (lf 89462576903014139050622984) (lf 11806208974138999439392) (lf 131407546245323) (lf 3522869))) (node (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 990910679573217428) (lf 62129856913457)) (node (node (lf 1270064574955225115) (lf 15301640209) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1515577) (lf 14832803997) (lf 8255266875)) (node (node (lf 10805813401) (lf 16643981376) (lf 10805813401) (lf 10805813401)) (lf 68723839311925) (lf 1062977070778040484) (lf 3195149)) (node (lf 128105521160357) (lf 1044953874766045380) (lf 62129722712141) (lf 3522881))))) (node (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 68726792478797)) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715651750) (lf 778263) (lf 13577312605488510795824)) (node (node (lf 120407060603027) (lf 16107315312) (lf 120407060603027) (lf 120407060603027)) (lf 4362543145) (lf 9298154428528259072156) (lf 1711436586065690716)) (node (node (lf 15235063971) (lf 15302459492) (lf 15235063971) (lf 15235063971)) (lf 95507501207548606221221916) (lf 15638225063) (lf 3162383))) (node (node (node (lf 7379454313395251101828) (lf 3342685) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 837765199746654370) (lf 14832771277) (lf 130307900350637)) (node (node (lf 117108525703317) (lf 12483338298) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 136903761928345) (lf 8892402629997261095088)) (node (node (lf 4093878293) (lf 131951596797976) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 17248805085) (lf 2089087)) (node (node (lf 99517413499043) (lf 136354072559706) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 1621361843598295080) (lf 3178785))) (node (node (node (lf 1679533) (lf 3457387) (lf 1679533) (lf 1679533)) (lf 11611234469) (lf 14027448521) (lf 1957999)) (node (node (lf 1253401) (lf 12483354682) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 120410684874907) (lf 2039929)) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (lf 94905178115550791936065562) (lf 1153043565163249872) (lf 1153061708850118878)) (node (node (lf 11342766243) (lf 139654620758136) (lf 11342766243) (lf 11342766243)) (lf 1144019321196232862) (lf 128108474212521) (lf 3195179))) (node (node (node (lf 1187857) (lf 3473779) (lf 1187857) (lf 1187857)) (lf 4228243499) (lf 186922882998292) (lf 17114718443)) (node (node (lf 119309428072601) (lf 12080783412) (lf 119309428072601) (lf 119309428072601)) (lf 828761849185206420) (lf 14832853205) (lf 1153058410315055288)) (node (node (lf 12819095703) (lf 128655343566906) (lf 12819095703) (lf 12819095703)) (lf 35738222026805) (lf 1603340847951945764) (lf 3219847)) (node (lf 89464347826477860678565896) (lf 954875284611965060) (lf 131407411962027) (lf 3522871)))) (node (node (node (node (lf 1220741) (lf 3490133) (lf 1220741) (lf 1220741)) (lf 58827831877675) (lf 129207314800843) (lf 62129722662957)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446959) (lf 5973385241) (lf 132507192107217)) (node (node (lf 120409073901723) (lf 16912621692) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 69825364451359) (lf 14020088513050138345532)) (node (node (lf 15235113123) (lf 16913072252) (lf 15235113123) (lf 15235113123)) (lf 139100906021045) (lf 135255904026850) (lf 3293455))) (node (node (node (lf 368669) (lf 3514795) (lf 368669) (lf 368669)) (lf 1417261) (lf 15906611405) (lf 132507057823949)) (node (node (lf 7822122132367603810436) (lf 14630821978) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 1558312547588472923) (lf 1007667)) (node (node (lf 10537361557) (lf 98967321215016) (lf 10537361557) (lf 10537361557)) (lf 101716906541208) (lf 17248805073) (lf 1720444884832075870)) (node (node (lf 125905692598437) (lf 131956697071716) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 15638241449) (lf 3178789))) (node (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (lf 12685025453) (lf 16174948557) (lf 69826438324271)) (node (node (lf 48930482233365) (lf 14630838362) (lf 48930482233365) (lf 48930482233365)) (lf 11363464596172608782356) (lf 990912328639266970) (lf 206716306915384)) (node (node (lf 4228112411) (lf 119858847760436) (lf 4228112411) (lf 4228112411)) (lf 103916399648939) (lf 1153043564894748832) (lf 1148553160883421374)) (node (lf 1384489) (lf 35738356260897) (lf 136904835670185) (lf 3211569))) (node (node (node (lf 663569) (lf 3375481) (lf 663569) (lf 663569)) (lf 7449600047) (lf 121510330785941) (lf 140203773485231)) (node (node (lf 7969822186296669536392) (lf 1187904) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228276263) (lf 121510733455565) (lf 8389615723)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 130307497681093) (lf 3482023)) (node (lf 101716705222823) (lf 8412670172896167501956) (lf 1071986469458690218) (lf 3522875)))) (node (node (node (node (lf 1237127) (lf 3424599) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 1679437) (lf 68726792429613)) (node (node (lf 1243039678521868309) (lf 3506559) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 62126769446953) (lf 16711885013) (lf 141303419347177)) (node (node (lf 981886983818403986) (lf 98966247473176) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023605) (lf 17114587355) (lf 141304224522429)) (node (node (lf 55528357437477) (lf 128657088397396) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 135255904026790) (lf 3408153))) (node (node (node (lf 1286289) (lf 3457381) (lf 1286289) (lf 1286289)) (lf 7315234859) (lf 16040730831) (lf 139104127590605)) (node (node (lf 2080579607) (lf 16644087928) (lf 2080579607) (lf 2080579607)) (lf 12550840499) (lf 122610379350219) (lf 2023603)) (node (node (lf 12684894365) (lf 116559507521576) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 17248788697) (lf 14093884496544365527102)) (node (node (lf 8412490009117514285188) (lf 131957099724906) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705567) (lf 16712016073) (lf 3162407))) (node (node (node (lf 1695889) (lf 3408241) (lf 1695889) (lf 1695889)) (lf 15906349229) (lf 14295916691) (lf 140203907735787)) (node (node (lf 84628054252200188107210760) (lf 16644104312) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101716973740181) (lf 68725718605909) (lf 136905775456473)) (node (node (lf 6375858207) (lf 136351522422836) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 15369789603) (lf 141304358969585)) (node (lf 57727649128487) (lf 11806208975238779568160) (lf 1630370142700273771) (lf 3424565))) (node (node (node (lf 1712273) (lf 3473785) (lf 1712273) (lf 1712273)) (lf 12819243183) (lf 121510330671253) (lf 1974385)) (node (node (lf 50031738724379) (lf 14228267092) (lf 50031738724379) (lf 50031738724379)) (lf 1396146674166186006) (lf 139103053766813) (lf 8523833435)) (node (node (lf 10625612834976808796176) (lf 15301640256) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723570860061) (lf 128108474179749) (lf 3211529)) (node (lf 101716705222821) (lf 119310502109321) (lf 1941613) (lf 3408193)))) (node (node (node (node (lf 145138219352073) (lf 3440987) (lf 145138219352073) (lf 145138219352073)) (lf 102816082649251) (lf 13758980293) (lf 132507057873101)) (node (node (lf 99516339626131) (lf 1187973) (lf 99516339626131) (lf 99516339626131)) (lf 91882494649641645356941328) (lf 136903762026649) (lf 141303419314353)) (node (node (lf 6241361947) (lf 116558433779736) (lf 6241361947) (lf 6241361947)) (lf 35737953443865) (lf 140202699612367) (lf 140754468700348)) (node (node (lf 1315106069726691365) (lf 139652204838996) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 1135011022429847708) (lf 62129454227497) (lf 3162395))) (node (node (node (lf 1417349) (lf 3342697) (lf 1417349) (lf 1417349)) (lf 4094009381) (lf 1071978771065200842) (lf 8855504637150434525356)) (node (node (lf 87421443301523) (lf 1187975) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 121510733373595) (lf 135255098540210)) (node (node (lf 14832607389) (lf 131952670539816) (lf 14832607389) (lf 14832607389)) (lf 94902964506261946789871642) (lf 17248788641) (lf 141304358756543)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 132506789388489) (lf 3408169))) (node (node (node (lf 1433759) (lf 3539313) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 51133264076821) (lf 16175194319)) (node (node (lf 119307817394325) (lf 10201735192) (lf 119307817394325) (lf 119307817394325)) (lf 101716973625493) (lf 68725718556749) (lf 141303956054201)) (node (node (lf 14966595743) (lf 13423296570) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 1876069) (lf 17249050873)) (node (lf 89464347826477860678582308) (lf 117111747322053) (lf 131407546245291) (lf 3359031))) (node (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (lf 16040452267) (lf 972894631594852500) (lf 62129722695729)) (node (node (lf 87421711769747) (lf 15302008932) (lf 87421711769747) (lf 87421711769747)) (lf 4362543157) (lf 16980353229) (lf 8255135803)) (node (node (lf 725166411895472272) (lf 16912449600) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723839311917) (lf 1044961022799544484) (lf 3244301)) (node (lf 128104447385737) (lf 972891882211803272) (lf 62129722712109) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2477944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b4239846b00f62d925c8cb870abe01dc038803b113e23cc24d83ed08012e3e25388f2971b2d845a04b8b81762e2615a82f4970f16dc4794b6189162d843b5887103262e1603a80711706238c365859b04160bf43674b838b421b2a5c0c49d11e52d8659c8b6096ff02ec5bac3a505e92d8640488f709161184481883316c2238c5ba890b0b422d1448784d316e2158c48385f716fb1d8438d4b7b8c06158a5bacb6111c60664473888310c620240c98b7496ef119c04682e6965f01dc03a85f70bf22cba5bacb7511ee126c4794b759206122c2338b75011a0ba41b28b7711d60e3c4878b798dde18043844b678b622d9a5bbc6fd056a1ac25bac2af056e1ac437e88ea96c3064c03a807116c2242c2dc820b06520cb447388df1012122c479849b168623da5b0c8330326240c03a807100aa00e45b08205037e071c114820b1206157c4198b6116e2241c5b389130dea0bf4245807700ea0154029803b00721b3c43787750fbe223447783c9075a0bcc39882af056a191c47586a70d56190c38a835a96e702ec46f4b718bf22dbe2ce856296c3166c2da8b6093fb27f40284b6780ee01d401d80390cba2d9c32186a696db0ac417a4b6b86ce0f5a5b4c31705660d9c1664b6780ee01d43a98a6296cb104c2674b638b76163a5b0c90716bf17e42b14b5d8cba1aa25adc6d116b321bc430c77510c21ac23bdc77b00692d5e03b80750b3616745974b559686237a5a9c5b311e52d4618b8b4d16512d3e43886ce969b2a643674b4b8bf627764ee8872969302442324b47863a1b3a420c6cf10de1dd44208a46968b18042b14b438122119a5a0cb2112152a1e5438562967f1b3c59ec8710ed620242334b3b91ee2ce624a88f2966f237c59ac4a311e52cce300870696631184404876b10e21b2a595cb2b10f12cbe3568906965b16744834b2b8ee21192594c37d0e152c9e04882ce964b1bbc2fd8b238e0e1db6443876d10161182590c4a111e52c7e02886510f1e20ac4284b1d94fa15921cec41f07d90e6e1ce804307352c6e22a84ca96331c7c38e850515792c5e21484250af52c5633081cb0b212c4e21780490a02190a588c42b07cd2c3e21583ec961b262c49a859f130d2c2e33086aa961322c4583c5530afd282e27b8a0a95b71ae423f47dd8fba2b6c3664b0594561b2a29ec53d09052c0e15186aa9603224c55a86ca95ff06fc2cc4afd89f60f8c2414afb84c60f6a57cca8110e12bde129804895eb0cac3734af38ab2163a578c70715df29e44404aed8cae2902575c4510caa1a8a574c3ad0e65205e43a881695cf06c41034ae5911e204a571c6b315c306c42e0857c888b11142184adf8aaa1afa56ec1b10b82155430d857c95b71dcc43d482990fa20a23c8c82d0ed301443b4879095b304442684ad782220d8a56ac62f00911f0643a87c095a729e44184ad193b61c2a567c3e30af52af63198abc93b7276c3eb4acd93b6202a565cabf0f7d2b263388746958f0a040324ac58b621b8a561c7f7158322143ea4abf910a20ca55ec63500911e6e417879a957713e455cc3df08f12ade3ef888f0fe92ad63b6887295671f343cfc87d0f3d2ac643988750ff12abe2e78a7e955b05ac1e4478980a203f43c487a190fe1e82555ca7b0e652aa63ba888d0e652a9e1c7835c954b0f940244aa386da1c2a3e1c76f0f852a8635887d3111e218254fc63900912a7632e874895371c2c54cc871152f22144414a9594f21f4a549c9f50fa529d653a87c29523191c2c84a8d88aa2a32547c36706812a3627384ca95171dcc3ee4a8994f61b3a3b8c771101d2a1e233883710ba2032542c80f150720bc3ed4a81910a202253fc3290dd129f651087d894f721bc53cc88f111929de439887510b129d642e887694e721b43dd4a7186821fa63ba87e894df0f8c2034a6d90ee1b42535c6230e3929a624d86e294cf205c43a889294cb154c2d6859494c719743554a2994521f52530c7630dc5297e159837305992976215804894b71b043ac84a50dcd28ce2108a3294b30ac444688930eea1db43e987f50fc60b3c1eb80c905e9295e12e821294ab15fc2be842d0c620122529c57f0afa10b41f34a51844a17d2527c5f90bb129360e385b90b29292e32a85f494931b0c35f4a478c02175a522c8811487223c4204a418d821d5c3a34a3f8ab6002a51ec4230496012251dc1890b3128e63628748946f087c1b14a358846133a519c4230e3528c635e8351099528be2ad86be945b198c3a98746945720cc514c88510e1289e2698460944b0d740b584ca944704442654a218ede20da50fc0bb05e928762cd858e94371b143a34a1990e2285e3b5880908c128562ac85ec8bc3178435f4a138d8a28462ac86be941f199c2f64a0d88b2002a505c4f5009128261c989e8940f0af415f800a940b17bc2fa825708460122501c5590bdd2806140819093ff06fc0c9819093fb1e243bec0350ecf1d9c3be49fb8aba002a4fcc2f313ef21bc4fac88f0fbd27ce2ce856493e31b043a8874693df275c4f6c87113d71dac419856293d318ac314804893cf103c28f84c893cb0ecc39849e38c1627861be870893bf1e2402849dd8e0e276e3b6888693b3071c2ca49d78b3a1b324eac1a305cd274e054847e93a306c42bf49cf85fa0b8c4e6c305061625224e5c00f00f604bc08980530091) (q (ReplayFast.packedGroup 6 0x2d2e004845a93f7134c59c88f713f6122c5de4b378b7e1ab2597c9030bf22d842b2478b8f160142531c9dd0d9528362d4857a93f70c4459b47d58c5a1f523b5c07700ea166c53145e190e21496442881d095d12ee29288ef0e7a134c02b803b006e243c25d88fb0a0e1bc43ac875b1216241c1858bf111fe1784438876b1106202438389030bee15545fc44bb921e1494477873d0e721d643ad84e71216241c47b830b097627ec441876b10e2275c5fb49fb8d761ae425c84d3117e227c404890313f6155408888ff09a2182c2f5871106ca0d82404c6ef0bf61c1a25dc90f09a622fc44f880909762834528848d12061b3c3778b4a940f04445974809917e227c50386be8a4b1b1429247178bf21592292c717097201540298039006e1d3c5fa835b06ba202408a8bb70012149435f4809897a044440486be97eb22fc44f8a068e2f22fc44f8a070e2e0d9447787590eb61b1448584b900ae00ec01b874f17f6141c5fa803b006e141c47b890f120e134c45f889f141a12f41b1848d044a2c944814bfb921e242c48384d309ce23ec378870b11061dac438830b0bc12fde2a988fe97eb1afc404811109a20d8c2f484128bcf02ec06945258bce08a225cc5250972242c03b8071170e23cc24d840497e7064c2b24bef8bee15f225cc4b911dd2ea606482ce8e831bcc1b9870a8bc301dc03886cf13ae1b3424588ff0b362fba25ccbf30a2e1d04441876b10e22fd448784b9120e149426988fb0de20c2c5f886cd11fe166c2f088f28e832fd448784b9120e2fcc29284d300ae00ec55188eb17521c1c594870b0bee182c2fd88e706ca23fc48182b70aaa2fdc3a08bf9882217b23a0c2b70e821d1435f8bb717d12fde22a84b70d7e1d042f64ba997e62fd448786f117ed12e629384b895471bcc55145e180ee01c41f1840709161274367832311bd12e6269852517e62fd4477890f00ee01d45d4890b0cba1aac3548bfb0bee21c43b5888317f21c1c1b2837d06da1bbc37888e711d6240c47d82b708aa12e41ae83610e8617825d4c65d00ee01d45d486aa97f7166c366830f11e617344714bf980ee01d438587110dde17dc48186570d512fde28b88fa973b2e744404bf589f614925f9c52500ae014c273852297e3275c30589dc97df29bc4794bed8e1606645f5c88b15160b32446c88d111e21525f4c2b706b92f9e03b80710b36168420383e311fd2f9605480f297c72bbc3854be195de1cba5efc47707fd2f7615882cc97b70cd41734bd9866202a419a4bd7833215a241bc6f5106d2f561d68ae905e62f4e44987e390ea1f8a44bc89717a31dc42304bcf89260244595cb2b0da12e6e37b8b9a979b02342344bcb89260c8c3674bc7903220bc3f24a3f86161b3a404c8bf113e28fa292c52510112ef650c86ce901323dc5e3890b091a2ef428484d310122f2646f83110d9e2ec65d8886e9013123403b807300e203c407582fd011a1194404876b10e21b442cd8bb4978f149c5e0807700e200ec44f8bc307da2f161ff88f29787170c4794bc18d861b8a5dfc29703c92ef605a88f70a12134c5df8bbd12152efe03b80710076227c47984050b860fb41ff4bbd891a1dd42444bbb95ca21ba5a7c465169e2022409c2e511cd1dd64098775100e11825dcc48f10192ede0298037011204525dac40511e52ece4038bb181761dd4409848897032e041674baf896e10425d6c2970d052eae32386a6975317244794b8f891611825c0cae50fa520de324872e8edf1dbc41b856a96cf11640894b65900e119a59ecad30ac9203605d848888d711ac46f8b8f121611ac46f8b81011a038c2af848b00ea01c445f8039113e20342cd85a116ca238c10481810376026c005480d91ee1c9659e86ca88d72e34245872508d620345a0484186521b92406c90f007600e42af8643120611cc377807700ea166c2ce89070d4e191c188884088e72c142b2446b8e4a11ac5c6855f091620345b3890b08e61d4c4778907064616743698ba594561592239c55f018e11ac406803b007200dc44f871d0e3e18fc23980b3015e01fc15d8ba5174f1b1435f4ba58d6619745c9c5250e8d2d9e01d80390ea21c745b3863e901b2e343928b9308d6203447d8ba389d61c7a406c07700e6015c02984ab101a11cc291854c901b12ac046855f091601dc039807100ae014c01d889f11ee0fb447985230a9a134c232880d0ede20dc2b28ba18b3610025cfc7751036142c2574b9d8eea2e6e40d84ae972711ac2af8b92973321bc5cac775111a2ba25c9c03b007214dc3b08b918c7e1c8a5aec3110d9d1c9648186010bf2243c48387610e492cbe20984d08e4b11ac2fb89030c02243c2fc8907018e2cbc39284730b6616c425447d58ea61c72235c0c71206122c03b80751722242c5ca85f70c0217e4487890708d61f5417082dd071e2d9447588ef172621bc3ba888d1732244c3a98b5c973301dc03a83a70e62191c3b086a8970b1d4c38d47d59722242c1b280c7011a2e342af848b007200dc44f88e7015a0c7400482d303761f543b5887117092e565c8890b06ca02345c6848b172a239c18e82d3172f1f545a7c76b169d2e5617082dd16ca1594419876b10e22e4e47783230da12d9603a80710b36168410588e28ffb0f5c3b9c7730ff911ae4818057007600dc44f86fd0df623ac47d838f0166) (ReplayFast.packedGroup 6 0x20ac3d64051909e01423c0c84f0f011ece43687b28f2b21b43ca477990da1de2411c87f10451f1e43f87c68f6321fc3d8479390fe1e4a3e2c87d0f891ede43e87b68f1b21d43c6481d910a218a40dc88510391fae44287ea8fff223c40d42718ffe09c23f7c7ff0fdd1e763ff879c904320bc4104819905e2062358c86b0d611f2e43486b08f1b2194358478590ce1ac2138c7cb04e101463c68050806b1e1401a477f8efe00d23c0c781006929462ae8a508fbf0c443ef4d038dfa12ba52cc30314b12f3e18e8bce940f11645034c9d865a3272680c6c5153932161968c84954f0adc553476b8ea61daa58ac55b16290a76036829c94971564525429b80da0a6a14fc06d053d05de035817682eb01ac0ba49e58df2279214cc06d0531110e0378442949b156c5264cff8dda278267ec6ed0e61291e3778a469927091c6494cf180ea33c2588c01316212c3e0098b0e87d7004c1f54027802a009a229c07708a502b600780ac815f003c05740b1801e02c2153c075054d0aae03a82aa855b01d4156417f80e605fa011c0150045009600a802494af08c452b40c3802e030a060c0170181073600c81cc818b005c06243e780260f9a059c00f01650aa603a82a8837b00440de43ed80260fb21f4c01307d10fbe00983ee837700440dd41b7802206da0dcc011037106d600881b4992f003c64b4cfb883e104a1cec013073933e62e286e88fbf124405d86cf10de223c3ef8cf785f206fc2cb4cf589222032679c19d0ac933c612282a899df1554312857c99db011c1d04ceb804203c2674c40f0991339e285873299cb22343984ce3881e156433485ec99c302640a0485d80421012423c85d108d332666486ce99bf14242a44cdd956a1b3a66dc4230999336601080f299af06fc2ca4cd58bbe15f2669ca79106d334616687d790ea1f5a665c5531995333e2858992908722144214ccd8d761adc2c84ccb8c4a17b420f857a9993220c4384cc78d86163a662c5530b1d330e0b2835c9983187c3108048997f08741ad4cbd849608a265dc3850e1532e6137826d05e532de09482ce8f0700d44158782996b1bbc659c5fb0e1132c635284290d5532be54b8814995b0d946374cab8dda1c22654c4d309911d9e14c80350ece1f3a653c26104be0bca652c22306b5328e04682ce9943313c38f47bb90da1eec0e14c9f93da1b2a64ec5cf1937129c3754c998bf2265a64bc07b025e02c264ac7a70f0f21f43c380509927060c0dd478f90561e3c0284c9188821012647c18b03120d6a646c22906b5322e323858e991315642ca4c87911a1a0a642c021094e03c2641c0bb123d32063658c7f90e220ce44288330ad131f6334858e91072214441870898f7091c1ad4c79889a152263bc22506b531d61b28193059931ce2fd899698e317143724c6f8d061c2454b885698db0f842bd4c6b86c60d6c0988a0498d317dc3454ad58c4617ba31ec63115a918ee31d80470c79319e3778a4e98cb167c5d64c63856a0ecc1a14c61808a010c31f4c5f88aa13c438f8b1b18bb132412b8131146601221e2c5530b290f0e1e2805f0785316e1dd8c598a221cca62bc6af18ab1b3c629ca290599314628285030091313e27f85010091313602280470731312e17382e3027602ba624c96706da25e2529ca53188f004c2bf4c45856a310e1d282f290c7218c3584c41834a15f2563c019158d30fe3328c3d877a1d2261dc2a30cca1aaa61cc00f002611fa61bc5bd0b0530d612783989867104c2664c31934e126c4c24c2f801e04ec55e4c2d801e004c24044bb897621cc5c3890b09a6139c47b8c2b891a2cc2614c65d16471d6c3a344bb9646244c3628c2711fe2e1c48584b900ee01d402a80530b361674483865d0d561d3c25d83c09647309c4878b87121623fc43984d30dda139c47b848d1662166c2ce8907181e2c8a426c87d1099309e2758872984b0acc1664c238562287a599c6ef166530863768706983f0a5c3454c1d85be15fa602c49b1809306e2508404901721d44054bb58cce1d1a5c3cb8716422ed241ac87510691e6643a879898330f5c55b82f4982f0a5c1ed4c1585622ca417f8c13910e1f8c17a47e78ffe1f9a608c6f50e613036043811297ff191c2f74bb785ea1abc39849fb87460f6a439c4b900ee01cc01b803b09a623ec4fd887311ee141c5db8bf91226242c5ff88ee90e713ec4394a1b8ea6197450d4bb580ee2ed25fec07700e210125faca7b0e5d2f7e6008732958b1b0c562487397ea27ec47d84b900ee01cc269854f10e63034485487397ea23fc4fd84b900ee01cc2a78bfd1822241c2ce890f09a623ec378860b0e0e221c43a887305fa01c4365849111e6237c5ef80f298231d8c477830b12152ff65fe859b00ee27ec5dac0711769303e03b80750bee1804353865512052ff625c807713f601cc2a788fb121e1bc45fa88ff09a6303448586cd17e2241c3ad8bfd1225303648786f111fe1d8c3ac89071226182c2858c0b973a1c1a604c1c70b21301e2d58590980b170c5374bfb8b362fea601c5251121300653d86cc97ff123451f8bfd8a1621bc5cdc88f17352fee4798a6f80ee01c4537485b90ba216a5fcc75f0a9d2fd64fd807700e22ed42d688f2976f1d542a74b61882217ca541c553036216bc2bf480f901e2a0c1674b41874e1cc24fdc9fb1681))) (q (q (ReplayFast.packedGroup 6 0x4bc03d8113083e0b3c030805306ca104c4f487229c970acc7264d7f856612346bf4dc785660d0c1a081511b8d389e7138e4b08321df2728c6230e45393e3b884669c9b0dc465b4d238df2348a725c72d1c4e1a04724c41b0ef9391e3e382149c8b188c2c04e43841a17ba70fc31b1c3d39060e089de846f0dd438482370681362e3268d8a9b270ad46c94e3f81fa0d1271ec8e7000a001c4344e3b8aa62b3a71cc3e3160d38de57787329c6b053407e4e3382ae277a718c14f1c41209615983730e821c2420d8a7109c6047c0948343059e1f5c3f644e389c61e044124e2f800e218a716c00710f938ae3f5834294e30acc5384e29848227f2713c3b5076e277a712c3e311e1388e1f184789c430dbc3c087a501f9387e5cb8db69c3b1e7c3bd4e1b85660dcc02887870f4a386c3a0870909be13843bd8a7186de08dc53887d29c370acc44388810fae1fa470d834285a3024c1684e1b9bba03f270cc78d110d0d1e10a83469c2f1b0c2cc4e1592a619244aa4e138e3e1c7431c8a0a9c23154c2be478986260d9c1d386f905661f4c56087e914f21fdc1a183410e621ccc1eb815104d2046c3c44e0f8f4203f2706c86f1c171be44304e098b6e263a703c5550af938160c482269bd3129c6f44e03874a2602700c861106215926ffc0fd068537f62ce8da49bf701a403681e69bf303d42654df784c609b40ef4df586ca1c7a6f9c861106137c615988609bdf22c4311862d1166192445a4ded935e19244d64deb92f219244bd4de98b861b8a6f3c4a71af937960cc859f0ac9378e10d85ee9bc31f1410a4ddf817a0bd26eec2b306e2376e04982ce9bb3001400c4dd78c1a159a6eac7a10f8e085407e83469ba708543e389de9b9b154c30d8dcc9ba3155431385809b9f154c6e6c5a90af91f760cc85a10fba30926e5cabf1b9306642b34dc784d21e2262ec71f0e3631742654dc193d21c7262fc4f10e3e1c6c12b8455185a317c6e086230c6e0124098813b099e12046e2c43919f5370e6dc83429b8313c438f871b04ae11546168c5f1b8204ec0248a33099e01ec6964dc188aa13c423e8481093636fe21683e89b7b19542c74dbb8c9227926dcc7ef113136de18d836f85660dba6dac1830b0136ce1d3832117bd2fd65fa86cc9b632da40ed83d49b5f0c6c3674dad8afe15ec12a81b49b5718b43514da9928236644df4da7852e0f521b7c36f032a0b326d2cb590d95368e3248988903f207c6814da1839a367e0c08a529b3b299c3974d9b8ee622626ccc29706260f526cbcd7d12e136562d58bc09b270ecc17a4d918aa616ac6634d8f87c626426c6c5530af5362e14686889b130edc1da89fc9afb1b0c6be4d87901a24b26c2c2b50f19360e20d877a9b030ac440e4c7f98fe1b3a47dc8fb000a001c4174d7f863635b26bec5b70dc52f465e887ca9af70acc6b287329af30acc6b24d778d821d2a6b3cd6701f535d637c86ff135535ce6b28d229ae31e3440f4d6f9ac222446914d6d96b21b3a6b5c6c50e9535a65508c249acf1e844ef4d658f1a224a6b1c8711ac30acc40e4d5f861e0c144974d5d9ab6349a465c3671195356e37c86f712c5356637c8d269aaf0ad41794d279a46349a6aac2170be1354e1d2836d07a93546499859f12f5353e1128c6a9a9b2a645bc4d4b86220c3c48a4d4982ca04526a3c9b50b4225126a2c3e50b01350e13f8283032135060e585989a7f089466085ee9a7b33042f64d3b80c610e42fa88c3044d34e62d9858e9a6f1bcc37789669a6b05a40614d339a462462698c6f10dde268a695cd2b1a5f26f430089b49a5b05940894d2b8ac626d2694c46b11fd349e574895c9a4b158c4324d119a2226dc30089ae988f00446234d2387661cca690c011001e0b9a68fc55d1a3b0ae435f4d1b8de61bb44b74d1987be0ffa68bc169018934562cf85a31361009e03880269a270c1c18489149a2317ec30589ac8583000400182c09a1f02ec4904d0d88fe04f423c4d0b8576115c35f44b7897213bc25b4d098de21bcc4b14d07848a17ba46ac00905762352682c60b12a133c61b986f30c16235c4ed8708992701140894b2f8022003c1754a4d8032166246dc5ed11861912460c183118123662d186cc91af066452f44b7896e13cc461804891ab028c469c2e705ca094c0db48d188aa103425b83e908f1233e24d88cd8b6e1ba2465c2b30626066416648c9874a0c1c1ea48c7893623162e186e8918717b412585f49183091c0da48bf956e0f5245cc2b119e522be2ce8b2e801722d4005488f915a223a442c8a9110921fe45c887e90fb22dc43e4875917621d2436c8b310d921ae455886a90d3229443448679142219a432c8b110c9218e4518862909f229c427482f915e20ba44fc6c31499019644f80649057227c41547f3913a1fca00ac00d002922f60088c92913709cc6784027801a009a011c00d004500960068024803b01a400e401f80d2007a032c89b00c9001e0038064800b0014032400b91aa002a447c8cd00152216464800a90ff2364005487d91ae002a43ac8db001521b6469800a90d7232c0054869918a002a433c8c100152196468800a90c7230c005484f918e002a417c8cf001520ae45f800a8fe722f4005405b80b6002a02cc0590015006600c800a802b0054005405d80ba002a00bc017001500d63f980348f5b) (ReplayFast.packedGroup 6 0x1fbc4ef889907693886545834712120dcc15989a71c42221c44087d71c3e0b3c4cd808d1d85388654583471c3724241b986f90e821c24412861109c2387c3e98dc38a220dcc37c82b31c3638846e183b49c3f0dcc37c82b30fd229e41a183b502a2386a6bfca8b068e35fa6d7c60b0d0135fe1d3897c868f0dcc37c82b30636168c46c887110ee21bc54b8ac10fd6216c53c87410e123abc1da8e4b0bee18442fd8347068239f439843479c960acc1b986f90e5a36dc3bd8e310f8a12b41a34a8b86e61be415989bf120a0c6c3ee8a8b091636bc70f887110de2a5c56087eb14f21d043848e4b08361e0c42486191afe36261a085d50e6135fe4388a970e821be41b9870908362b0418d8e4b1b112a2e4df831b06e61f744d78d7f151621ec6d78ebd131535fe37c8e651afe2662732c31b05660dcc167808d1d863992768c3191d9f24a4251898c9d9b12544c64dd58df21d0475784e109be36226bdc4db09ba36226b7c7ef11152c9e37c8d6e8f132ad436644b989721e244a18d7b164e365e2508934964f14243af83371d9a142c49c4afd862a2c9a21ac75f09f6120c23e85510a961ad421a84250dc60fcc229478989721be41598d970f1224344e0897f074e0d9c1898afc8f13142419b875f0f123b3c2508dd509d61c6c38f8c4d04ae0e640988137099a153421984529d9f1e243af8509066e3b346ea4ebb874e3aea6eac6f905661444285897511f20e9c1b383131d761fe43fb87f50fae1fac53c82cf06de0d0c1da8731023a277c3248dd48f130acc482897b06ce3b3c2528497124e2664741850b0f113b3e3af8509066e3994766c4eb0a961c6c38f81371d97095c1cc4ec388aa139c23e4ebf8b3e1c5a732c50b1349365e25c8d9713823afc4bf4d979cca3afc6cb84a112e1365e7328ebf0ebe365a75fc3131d85399637c897b074e0d9c1898733112622643eb87e30ee630941ea81d11aad1c5e0cc87169ba712846be44b98df212e44a188e1128224fc4998d5f074e3afc39983b50e62191c324893d1ba624ec73289349ba70d9c15989d710e22b043f58b6906820d0c0cd81511ba53afe1b382b31126224444c87d7156a1fac3b98b69059e275c367834106860f5c119811d028a033c3d6c19f02ea1eb43da4eb59002110a713c59d091a3692706cb7115a620da6ebc08d08cd2bf675f8eba89732bf425c898a9b6f01bc0368688876b1be41da8db18c9a1cc254fc637153d36a66fd819911f912e6706898c853b12e414e4d63801e004c45684fb090512e603980770972154257ece4d15fa27044bf8eb5074e2ac475d4afd9c9a36c457e8d631c4e36a26d8ce4d1b6226fc761897c9b63393437c8db11d86168c46c88ed10e221bc55f8ac114f236dc399872f106e191c4bc8e651bae25da6d8ce4d0df225ec1d38db30e66224c44c87d71b610a7603980770a9d078e27d871e803b00740f381e304be0a721b8c443006a2012168c2b306e20b42706c2b30636383446c4ec98122123c2334ec7891a266271dc4fb07c638ec24186370c72029c0244ec589aa1182761c6f9074e3aec6cd87329d8310342294da995162b0443d87f71b51393618d831312f9358e57e8e270df2358c398889311322ad43b98da991b236a26b1cafd0df2191c3248d6311b225f44dc88cb1cca26c2713c3a712fa0c6c2d186cd10e22b046db86cd10ee216c4388ac1074e23b428482b3066e142c7138e4d12e93afe3fc87f70fea1f5c3f58e8994f20dbc1a18e8906813aee1b38da69c9b25cc24a8e4c95fb1be415989bf120a25ec18d83a706ce2bf44938ebb0d9a21c4437887b15821fac53c8773059e0d0c1a0873107ae04840a8826919293aee25189bf063625ec1b387dd135e0e9c75d8daf1d7b142c24689a51d6e266257ec9bf063625ec1b387dd135e0acc75e86cd10e22b041678e83011a266424a8afc9d7b26fc75d84911b5d3aee4df831b10e221ec5608db18ee636c2713cac11bba12347138a169d73125475bc4e708aa388a6d4c97d06ce36a26d8c9bf1b6225ea75ac9c513820c6c46c4dd783321f741b88dd71b113ace2d6858e9d6306fc6ab4eaf86ea3ab630987089d570bd405d89169d53098c13681e4919b1b0c4664e658ab2188c2d68e650bdd3a9e23c8ea5883e0fa2751c77d1d43065c2b24de38d66378a74fce5509013a762d68e3a9d3720d46e44adb8936170c1f18adb0afd38ce3be8e328ef31de43bf4e998b5615f274bc2b30dfa218274ac45509e211f2749c45509e2388a64acc9502e93a462f785ab1cc93a3e3eb82ce9d1b110c3434e8b894e2312718c7830f920dcc1598e309d131cc40a882691c8f277c3248e469d0f107c2674e85952e1f82741c319164d276e4ed82ce9c6338c41a34e8187c611fa73fc2930c261a0a73ec20d0c8e193410a87c90f06280c4804e7b8d861ba273cc8350ac935ee49983a70df235ea466c4a7119939de1d38970919f1b0c4674e75874e36661b38d989ce7191c32485911ce315644bc4e6f874e1cca736c365059d39ae24d8e229caf395c2644e698c3615ea733c795012d3996460857c9cc716a42a9862d0af9398637c8d789b630d9c6d84e5f8766287a72ec55d0d7d396e5ac86cc998b16a46624e599caa133a72bc165099d3956097807b0159394e3f587f69c9b11542788c2d08f211f458d84c9011a)) (q (ReplayFast.packedGroup 6 0x2274367887110de21ec54087eb14f227d43b98c6306821cc417a83d707aa0544134811b0462277c3be84610f42135471a4f2b8d7a004c00784fb09013ca600180011e0621f445382af001e003400888a90616356444988990fc62ad43b98d5705ea0f5c1ea81bf016a05bc14480e90402219c43180cd03ae1b4a793c6b71e4e19743a34f279e4a003c00680010a12345c79388a101de14b40744f2780060004781887d055e02ec18882f50fca206467a4f25856e229c35b83a307662a7445d4f238b1e3c762ca866103993c56103820b04ea0aa2782c32d0dcd3c0e00180011e0a21a478e88ad1e46219c78182af1dba00040018f1510fe3c14434837d11093c8e00180010d6e003c0068041094a3c9437185b100163c8c0b780eb1a2e03142a780610b6e114a791c6b7094a3c943718f230006000478288691e2a21fc454837d065a218c78182af052e0f743fc87d7059a06642d588b09e4b000c0008f0510d23c5443f8f2311520df419688631e061aec3ac87630dba22ec0058c47075a22c43058f169e471294790c001001e00340798f1b81de05ec0624f059e2a3c6c78288a09e3f0a5c4644f1d8d7a125c61c4f1b855e02ec78182b7114e22a41d282f50fce000c0008f1510fe1bcc3584f039e2a00fc01e82fd1e36229415b8f029e370bf435b8f1b1142129437488a9062616e44514f1b8002000c18a88849e33142c45d4b81891e02445c0880c9e2f06642cf82971cf21fe41ea4f158ebe000c0008dd310d53c4e37b8bd49e23000c000859b0b5616c42dc88b100161c5c4314f0f8b6e21aa786c6730e913c2e03183c09e13182c0054f078b9e1ba2782c03f007a0adc1958f03873e2cba780c76d0e213bfe2fb860b1dfb16044584efb8872133a77cc16307813bde45282b7109d3bd605d82f50fca20644064ef3894222aa778c17f0a5a05743a54eef864a1b3a776c6270c4a0122775c0a905c93ba602280430c853b9e1b282e89dcb0e541cb804894bb1c7438d8395072e297257bc71d0e3615f409f8af6879f201c40889f50f3a0bd41e780d29dc30e441c98ee09dc71f9c3584ee198a20124216871a9dbf317c278871f0e360e441c9842d00913b762478091101e119a76dc45108093b6622885509daf0d7412483629dab1a0453b86cc9da705642a44ed184ca084a767cbe906c209f465e4ecd836215f275ec2970b461a22609c3ad0562304c67f4e838b3e182c14b8891112a2a5c42d8e830d153aee2cf86491d6f158c6f9cc65157e215a38bcdf30e2d3a8e2218ea310053a461c0817307b93a2617a8e2107561e1a741c60b1cfb1c24383838106fe10641b848d188aa3b0c2738e5509962344267443589f61c6c38f8257086a01242148e658a8e15440af817e886b04dc09d84349c9b37cc2b14dbd8ab236f2725c3830c2e1c22723c6710e9d38c62ad886c9c430bd413582f6954b11f423f813f1549387e26984649c3716843664017800e005a3eec31b0fb9379632a85909b8716cc3514d97801e004c2414d7f8ec62b126bcc3e51419297e28589a091af142c4d4484990661d0643886cc89731d8438f44ad89f6139c4d442d189720d1c470893f07660b4425687411092365c4a0474186e61be4159887110de2ad454b8a790e823abc39984df09c21df46f2484989162d1c42444ad8916238437c89370932125c48a8941168e35e443888d70e650b4647083730df20acc52f84ad128235e439983b50e62191c324893d1afe221c44087d70fd20d041a1815105a135fe2ac83730df21c242fb860b1d2224ea256ca5f11c20dcc37c82b31b8612b444388810fae1fa453c834106860ed439881510c920b464ef87a10f8e0854168850b01f912b647083730df20acc3a08eaf095a137c27087810efa1e942888d7e9bcb1be43f6889306860ed40a889de9bab124c0488b47145328a41674dc394be23841b986f905661ccc4498891102e2a5c3f587411d5e0d0c26b84df09c21e043d28e3519e3123424442158466085252fc93706e61be41598d790e66142452f88810fd20d0c07a850b151a24e252fc8e106e61be438484ad0c1624e452f893a97df167449d4b27891a1b3a52fceb71269212648a84a31269209624686ca868f12e41a38b2710920ecc180882491af0dcc37c82b3152e1fac3a087091d5e12b41a18611023e138a412ca5f06e61be415988d7104a33c43e98bee99e31d0426b8e1e97df20943a084e109be135c6e14825904a297e67883730df223f42d588ed1d761fe43fb85530fae2a5c52f870914e3064c5f7482586e61be4159882511af221c44087d70fd23a22424cb27076624146ea8849062625ea424c6f9056638641b986f905661d0438484df09c229c43c1877d1092379430c88d70fa61fa453c834106861cc46ffc15104d2277a6f2c6f905661e346c4c6f90fda224c6c44dd586021be41598e19120a209637c850b10492a2e305868a86df182c44388351bc90d1e25c8b2715160d1c1b7850b1da20d1c6ea89091c36220470f8dfe9c370d1c70d8dd586e60acc6ea88870fae3b344cd8e831d9d37564848dd51bff3b344cd436f9c9a0dba6bfc9df076a22443f58dfe86df35fc545834712120dcc37c82b31c42143c256888711021f5c3f48a7906de0d041da8e470e6112b628783730df20acc3a08eaf095a136c26e83430efa) (ReplayFast.packedGroup 6 0x43c26685e906c51c5e2cf8716953b0d946644a2d863a3752100c003000208044424237891a1192100c2af199a2cbc43789f504020bd443d877310e22a0461c88ad046e28b454e83d71e5e3ce254ec00300023bda091c3db02460f5211bc2af0006000411b800b153a3334597887710b621bc4fa8eff04020bcc0df8871157e00340088efd0d160a2414b88a3040a3c0c2d788b09e073bf454e85629dfb000c000823700161aec00980110bee183477e4a2d855e000c000823700162a746668b2f10ee216c43789f51dfe3c0c10082f5017a28b444e89fc9e7b1d543a34f03851e32e43444eff999a2cbc43789f5055e080417982371e063bfc4554f03855e000c0008f0310fa3334597886f13ea080417a80bd187222b4516887b0ee621c4540889d091a3ce44fe8f3b8832118279ccf3507ae049409084649e6b04ac09384649def0dac1bd8ef69dff06fc01f800d0022096c0e082a9114616ec1024a2d8402000c0008ccd165e21ec3b9823700160a5477f83d48403080451686b707463cd445d8f378eaa1d2a79ac00300022ebe1d688848403000c0008885175e080445d8ccd165e21bc4fa82af075a0bd4299852b1e692ebe00180010a1208dc0058ccd165e21bc53c8201117620dc4368871157e28b454e8baf0bee188c796c56311612ebe00180010a1208dc0058ccd165e21bc53c8201117620dc4368a2d0d761c6c5d788a90bda0eb4623c6470e6908066668a2d0006000411b800b0d7600fc0098011040217dc2c088b10bf221b46238f2d0e362ebc2f685f30cde0d3e1a78226975f01045d74c47945a1aec020871d0e461cec2f68baf88722eba100c00300022a7411b800b055e2274597887710de21ec42d89f50ee6311c1d182f5115208046ff83db07aa051c09187870f4e0b0605d8174840322a4006801100060004597886f13ea0abc1d182f3037e0a2411b800b052e228c10082f502d602ec450832705820ef428d8064988f3cb435b8749087a14746234f2d8eaa28b277fc00300020da41bc8ef69bff0a3c65c8682945b000c0008f0310fa21fc6ff884f056e21a41828b2f10e22a5c55f8a2d153a1adc35e86bb0026004477f86ed0de21bbc45d882f10da145c454837d0e22134c2b184cb099222c41aa85810bba1d3a77fc001000621fc6ff884f056e21a4781887d060a2cbc4388a97145a27844424e29894622aa705c5170e9537fe6668dff110e2ad45974dff8de628b400180010e120db44424ccd800600046668884988f19cc0324c3980060004781887d0d7a004c0078c390902139c24584d309f620bc43f8a2d0d9e1bc44ee4a9d8006000411b800b1e0621f435d859b0b3a2a72516c003000208dc00586bb090f004c0088efe846f000c0008487046e1d8443f4237890e1af4009800f0006000411b888f187214dc24042379c16311c43d877310de27d453c88710fd62b0454b88a9199a28b445d86ed00060004157889d046e213c15b886906fa2e4c67f83ad05ea0bcc16683d7024a137c398814704da38a211bc6ed113a0e9c1b68b41154608dc1a1834107ae049426f877d1bfd382e623886f14f222a451688bb0dda2ba2623c8a9199a000c0008f0310fa1b3c366859b188e11444554ccd80060004781830b10f930661dc8cb90e6128b63ad84868a5b088c2f74487983221bc29684870d6e28b445d874905fa0e8c15789f505e606fc35d8598945b306443782af199a28b415b8e0b114d28b62968f03145a0cc2666c52d1152306443789f51e5a121c6664f35816a000c000800f001a3cce0758f318176219a797c16f016a003c006848b019a03ac4504f2d85fa0abc0df8f2b875a0bca60cc52d05fa2cbe00180011e0621f435e8013001e306459744878a5a0bf400180011e0621f424386cd165e166c623845110d5121e454865d1176191c29682fd090e21ba5a0c6f91681121e4fa8a79055e0eb417a84870e693c9637d881c988f004c006848b080e22aa60cc48b08fe12344564b2f8006000478186cf10f92a7662388b08a5b000c0008b2f10d214b44478a9d1176221400180011e0621f4009800f0d7a12042698c3909160c5c3678871152e2e4c795887e97271bb45944a9d965e1adc54e8c191e4a004c00786bd0002000c296888f090230e435b866317252a7635b8a9c9c0306647004a2d8b9a22aa296c00300023c0c43e8b2f10d222a418b852d06ca0df41b3887f109e1c7430e88b3145a22ec59386f5055e2d62794c5a103322e965d286cc945b1c7430e86b7007e000c61f8229145a01941df874b1e4f05941af4f2580ca30fc1604a2d8a3628b260cc3bf058114b60018001165e21a44548f0310fa0c5c157852d1baa219a296c00300022cbc43488a9183222ec7928f0310fa0c5c79088a900060004781887d0d6e0abc007800d0d9e21bc43d89f515ca1dcc29680e9016a33c4284874b07460bd2296c6b702de0f5c1d1852d0e953c9600180011e06123443e4c1980060004781887d062e0abc6ea88a100060004781887d055e003c00683ad1832122c367886f10f627d43b982f507ae02d40b780e89833003c0068c18965f000c0008f0310fa0abc01f803d001e003415b8b2f114e0d947928f27117622a41cf8f2906163cac4568f2d0916124c4508c1981e603bc0b780b518313cb600180011e0621f418586f9055e)))) (q (q (q (ReplayFast.packedGroup 6 0x19441786fb0dfe21b44278efd84460ef41b14bf9894a1d6436080410e8e1d2c1428ac50ce235f4032845302f62fe26edc4371baa22ec3ac86c1058600fc01e8003000221fc1d08efd1bb61bcc37786f1109e21b441785170e8e1d2c336866f077e019277ec8a9040200f4001800107460e94427874b06ba145c6a44ddb91520df421b8dd511761d6400083cf1142129415882ff001e003477b83d702de03ac05a8d17182a134c2a54dd5800600041e788a1086e129415882c3007e00f46ed887f074237543768ee29bab0f3c45088a90dda0eb41be82b105fe003c0068dd501d605bc1eb8ef78f1a1fe271bc37d075a0ac417f889311321f5c3f18773059a0bcc6f7c1d11ac5377e37684d70a1638dc5c94ddb800600041e788a1086e129423d82b10ebe376c417845b0dee2846100800300021b0c3718f11142221b26edc4370ebe22a41d6800300020f3c45084a51e420cb443182ff09d63d7438d85f71b2a2b144588f170015358e1be83d4886f0f3c4508e29086d30e615882ff0756377a1bdc37b1bb52dae14481bf001a00442cd81d7040a228a455c6cf15620f5a21bc47b115a000c000887d091a0f3c45082b111520bfc161889d001e00340088f21066210dc35a845b115622ec1d686cf10e221bc43d8abf150227d43b982f505e63ce405a80bd037e03ac0b783d707b60d941be83790512329c43f820509d62e8c3b0859b0e46002c2fb89df0efa3cec76a85631bdd22ae16188a9040200fc01e80030002145c5b583a3074a1d2c3a7884f0eaa0e841ae835b021e22aa5b5c47b115a12341e788a111520bfc161803f007a003c006800300022dac3aa86cf10fe0e84437887b06fa27d43b983d71baa05bc0754b6b88f622b424683cf11420ac445482ff001e003400180010d9e21bc43d89f50ee60bd405a80eb02de0f5c1b2837d174621fa21bc2c3079e228479083310006000443e81cf08f622b424683cf11420ac445482ff113a003c00680010d9e21c4437887b157e2a0453c89f50ee6358c21b80eb016a031471082f7028622ce3dd878a886f22a4001800102de14c421b884e8a630bfc1d28b6a886f0f3c450817b02de22a417f8201007e00f4001800111660d941eb83a3075a22ec3aa8437022a0d8c298874d115709fc032866d045114c6009800d0a620ffc45544378eaa13ac28b871b0992151c3a68437187122ce1e788a102f605bc23d88ad056222a417f8201007a0034001800100223bdc17983db037e0a24102859b1dfa22ec781835d06b604545d184eb0ec214cc26487230016178c4598f198c923042781c201007a010400083c900c609f41b08115174613ac29984c90e46104c2fb8e511e593bf63aa8a270e3d3bde4548201007a00041d183ad06ba22ec08a87551745358e45482ff08f622b424686cf10f61dcc43789f5079e2284161803f007a003c0068003000221fc1d0837d1baa03ac0b783d7075a22ec3628d629bab0ac445482ff0402000c00080b5018a058417a8167074a0d744274d63879e228445482ff040200fc01e8003000205bc0bd83d707460e941d6884f11760d741ad81150a2e1d3c3a5827f0a7e08a4674806488f70f3c45080030002117424c8f3f10fe365c273882f0de2365c26988a9056211ea51cc5b90dd111ee70c8b28879f11ec2698001000622a417f82b1079e21f46ea887f1472358a6eac001000622a417f83cf10fa11ec26982b11baa0d9438f87610eaa002c45d8b09075a1b3477acefd10dd37561588003000237546b1c88f1dee365a23dc00300020f3c43e88a905fe11ec456809109262d3a51cc37d1ba911ee00180010026003c51c882f08aa139c77b847a9473000c00083cf10fa12444548ef5075a22ec0008003074a213c1d183cf10fa031c1618a391ac621fc3788b50947312ac00082c3040200fc01e851b0a3a3524032835d06c60e8413f875514713bd60018001079e21f415888a905fe3c0c2488ef49e07142478c80030002031c16188a91ac621fc37880bb1829358e22e803f007a13ec6b18755185a1c7c35a8ccd07323bc43a5854d077a0efc21b80648fb73524032827f06c50f3e15888a905fe000c00080bb1ebe1d7c7818091091e0f3c5c0880f059e142426987db10d61e6c25080d302de152a1e7cf5f1e06123c04880bb056222a417f8f5d079e387a7afcef311520004001887f06fa00fc01e82c3074202ec15882ff0402004c0078f5f09a6203c447847f1d861ad441786f1182a0e8c1d283ad109e22ec1ae87591a921d2a407c091091e203c5a44f5f91520df405d82b105fe004c0078483115a02442478b81059e14243e987db13ea1e6c17a80d3075a05bc45d87590a953d76001800106ca0df443f8f5b8ebe1c7a7acc60b0e212ece2478b490a162eca7abc9db0e113d563248c669ea707342c84f51839a16627a7c6470b313d36458801300222c1c2d688aa9e97004c008859b160d3d266c0887087770eec17a81550e653ab630a8dc887070e0c7564e4f9c9e1f2a7a3c4f11e8b11542404f4395023d06048849308cd1fc63c087f09e7f0004001888f0932358a797c81d0fc2287a781c0030002223c24b8d629dff137c3834a9395260b3a77ec9f5143d207e3c6881e9def12544554ccd8d6a1d1a1c3c7810fe20e1a584c59b002600442ce8b08987301042ee8412965f) (ReplayFast.packedGroup 6 0x3756000882b0c56313a6cbc2e505d20ca40db4ca1800218ac41589e90ebe00041cb8ca09b0714441d887349a93000443a888500b2016c415864910da27a41e483ad154e2284690c109105d33de3aa871a99cf0df43884c2d8ab219542c94bf982de15325edc5c909421b8a5b5c5590cd614b2597c6670e912c2637f850b1b652b164388a9d957e2dc245dc50b106d1a3e347854c916b16c46de48ad8172143424441d581ae07541ed48a98a161222453c4970eb21b9a452c6670e9d228e1d889fc91431bdc67347db8992121e21e85ec879f19b428f874e84d705240a587328403221c032cab5164d010614b837d18dd00fe1ea803d8e12004e54b87f680231bcc384400f8dde1c2a006c26b04be0f52001c5551c8900067a6800300022b1443e803f116a004c01e848b1a420f3c45288a9001a0044367886f10f627d43b9804107aa0a24435800f0b9a121c10581bf064e3d7a007c8a91a42004c0018001158a21f401e848b0d9e21ec3b9804107ae21ac1ea8065047a21c45408863001e0a2c45682010fb6128c450489d8f2a025423347db807a122c454889d02e21e1c6c184608403000c0008ac510fa00f42458d210d9e21ec3b988711502004c79c88a880cb0004001886b1a4222a40098ac510fa00f424586cf10f61dcc02083d5051221c455f803f116a01940df8b6b090e218c0e88564801f2b1401e83cf114a08040078011093a2f6a243c00d00221734102406580060004562887d007a122c69086cf10de27d400983cf114a0bcc6ab86af109e33247b0887e80830f3c4528201001e0044773403f80060004562887d115200f4245803f10fe28fc43789f51a42004c43584a310ce02ec17a86af079e2294100800f00220ba45fc8a9c807f000c0008ac510fa22a4009803d091634841e788a50402003c0088f6116120b9c17488a70da60d9415a886f10f627d43b982f507aa0a5c45183271e61004e1e788a50402003c0088ee711520eb445d86c5002622d445483ad11761d6c3ed4013807a004c71488a08027000400183cf114a22a41d2884f1ec221fc562887d007a122c6908bf919921bc441786ef10da28fc4388a97090e134c100800f00220ba433b83ad11760e8c01f8041018e3524009864500ca1d3c35986b51e5a17ba032c2010cda19bc597806480272b14100800f00220f3c45282e7066a00f400985550afe171c6168adf08aa12a2616cac5007a1ad461684a897f3000c0008f3e890f000c00087111eb220242434ac59de600f245bc7e319ed22c63ab8ac4807b000400183cf114a2fe415a884f1ec221fc3578201001e004417382e906ca22c4005803d1e7e1c2201ec8a9007a22ec1d68d21079e2294443888b156a1dcc79083d5116e0a5c19488a291630f3c4528201001e004417483650002000c5fc82b5109e3d8443f86af1a4222c43858887156a3c846cb48b1879e2294100800f00220ba41b288b11b2f35fc45b48b18002000c1e788a517f20ad44278f6110fe134c6cb88ad09be1384454803d11760eb43578d21113a3c84438886f10f62a5c53c87730e121cc439983d707aa098c0a5823d13f900f60008003079e22945fc82b5109e3d8443f8d21007a3c0c2698d97115a135c6ea882f0a2e3d941b28f6310fa3c8443d877311620e8c79988b51ecf1d6c6804f3397f2000400183cf114a0ad44278f6110fe3c0c2698d97115a375426b882f1eca0d94690803d0a2e3d8c43e8f2110f61dcc79988b09ec71b043ac8af50e96152c1df817e9163000400183cf114a0ad44278f6110fe1abc38485f70a2e34844548013008200447b183d7116205bc2c085490d721554264843308253d961e788a50402003c00882e89ec7000400183cf114a0ad44278f6110fe1abc69088a90e120f5c305816f116a1d6c2a54f618402003c0088f4b871e0ba2781cbf90d5e0f3c4528201001e00447a58dd59a42221c4458ab50ee63c8445b8f031ba93d7e4338f5d81760be27a5cee70e153cb61a984ca97f322a45fc83ad117600040018f2d0eaa1d6c43f800b1e67000c0008f331e7f17ec3058487890e21b42aa88b09e67000c0008f0310fa34847908871152e3ccc1e788a50402003c00882e906ca22a41d688bb07461c246a486ef0e9e199c4364f3391520eb436288ba9e5b2fe445483ad11761b143ed4f0391520eb445d86c10eb21f6a5fccbf91a430f3c452820105fa34825fcc3cf114a22a4100800f000600040088f030fc61f9c3fc887b1e422fe445b4f218402003c00883cf114a0b9c00180010d9e1b3479688a3064e12444334f038006000417a8f030ff22ad4790887d079e2294100800f0006000400882e70176228419388630d9a3cb62d08f4b11613c8617a83cf114a0804007800300020044173832b1e613c4626b86f10e153c0e17a80b5079e22944548201001e0034001800100220ba41b283d702de3cca6edc4d708c937561e788a5115208040078003000200445fcc2e705d20ca41b2886307aa0a5c6bf88b486f30de4166823984720f52508c5b50b2111ee3fb8a97165110de14283c8879f0f3c45084371baa22ec6ed8bf905620f3c4508437000212946ea88bb1bb63c0c3ac847b0a2e116c50847db9152080401e800300020e8c1d2874b0e92213c28d851d0a2e1f6a781cbf91a93080401e80030002146c28e85171a92)) (q (ReplayFast.packedGroup 6 0xdf447740859aca2282041c08501061afa364c07300e2014c7d9407980ee01cc02980570e4e2f5c246849111ee237c479829d14de23fc25d8fa90a92166c2ce86c917ce148c48388e30ec223bc48786ed181e3ed468b80791d853ed6039807100aa014c02b80f101d60c9c0468e3d05620df47ab4a6f8b5a29ba146c3b90c9a1cd2138c3b90c9a0a340e0827097af2f5c4794fb381e603c403c80c499bf17dc35345978d66165a5ebcfb30976337c5fe859b1f5621bc57284891f662ff42cd8fab10e22a0455f80b50b76238c2cd88ff00e601c405d88df01d6023402a805300ae119c47b80a917ae38f266fc07700e6337a7d9c07700e216b42024fb1807200ec3918b1b13960e3c72a4fa98e4e015c029807300ee15242918fab091a124447b88df11e611547d488e71f5f02a423e4fa98e4e015c029807300ee15242918871157e01d40388fa9121e3a5404e882b0ad2064c0cc88e30b763eb60e382049f5701cc03880530d9a1b2c17e848d092223dc46f80f301e202740624fa990de29e44388a9711de01dc03986ed1726134c2a4850915d1212e2d7884a9f4f0e3c15b835a965f1b145974fa58bf2175a395c72b0a253e8e44c877307a9394e1d282b51192394c1a04fa1844a17ca7ccc2e705c604ec7cc4f9f856e0b8c7cec38b071a01227cdc2b90aae0b9c171857d0afe04ec2168f9984ae01227cbc76910a53e562ce86ca940315742ee825514022eba7c9c2611b613e462dc8a7e9f1f1c1c385861106ee1dea7c6c6b706ba0d8c09f824900913e2e194832b00452d262478b489f130a5c46c8a770d053e1e217813f0091359e7c28501189629541c8871c829f12d4257814f023e359a7c2c71f0e360e4c52a4f8393d20e5c38f4f8188a212542a34f7f839216427bec73104d6098c4ef4c4392fe310c4b64f7b8576156435b82b91499212e2da86448c3300d442586189ef32b144eb4f778c8e2bfa7bac0a30156045277dc4551df62c6a7b9c8df000e00144334f6f85620bfc1794f6d827602b27b2c6ff10392cb6173807f16311dae3b58b2c9ddb0a544fe4ee586ca0f72770c55914bb199c2c740018002297276fc0011dbd38ee0008ee09c27000477240178002005a54fc001153d37660008eec9b8300046e04d4f800238ea57bc00115ed2a960008aa4886b000421a4c5d8002317269fc0011c2534f60008dd89983000469f4c6b8002353a02dc00100b531460008d3c896f000425b40598002016202ec00100b900660008018949b00045264c4f8002314231ec0010c79312e0008c4e975f00046354b478002330258cc00118952c4e0008b18957b00045894a5580022af2505c001141528f60008a3c9413000452a404980020122502c001140927a600089e88db70004504434f80021adc35d80190b2a2ebc7b784fb069e1af45a3849b093e1b6c6df8f650e3d2d1e0008baf1ede13ec1a786bd10562d1c38f886b07ea1204617813b13d23db27b2c48102763d927b8c3e909012d1e43e8f6f10ca0d3c34b8b4700152ebe0008f6f10ca13ec1a786bd105611e421683e91ee22af44f48f6d0e3e1d7c5d7887c9ee30d3c35e84fb08f210b47b783e908fa21942fb8015014e04ec433871f1ee210142cd8f73144221dc7ba875f10f93dd624886ca9ee7166c2b14f719ede21941a7869900161d7c5a3887c9edf13ec43586bd1ec712547114b47968e21aa79fc6f70a161cba5a3c677069e3d8c5a38baf975e1d5443a4b4780021af479f84fb069e17dc4158ca113d221a47b7847d014e219c24889ed168d3dbe1a78f3f0bee122c64f4f638002157c33b84fb069e1af400c805b002a20ac38f836504ae3db465089e9141221a40dd88851ed204ec4278f6309021f741fa820510c53db612b86bd0c7e31841ef8479090212747b2c2d901592a5624d8d7c869f13ec38d875f0002016c391834f152a22147af800b0d7a1aec02e887d1ec6122c7b284811e7e1b2c4388abf1ed617cc4368b7110ca0f8c4354f6b883e10421a7c249069d3da612782a89e7f000435b86bb00323cfa7b2c13b05b212640564f6380021adc35e86bb003211f416c8f6510d22b0418b88711e7e1b3254ac0010e361c8c44286b70d7601647b1850919ee1d7c295887510fa3b0c71483ad1eca2a5439a4f6586ca0abc04682d910d20c5c1674f638d7a132c5188f618262044a66ec30b19b93d7e27d8b7c9e9b091c1134e29800238a279fc59b0b293cce000801900b60174798c6750b313cb65ac89d69e430ad440e4f038c6a1c72722c1330229314e18282b118a61b325d7c00b0bee39145d74ef393da1b325d7c86d0dea19245d787309c8b16746eac8931a9320d42b14ca1800220ac3158d49189e32826a4c001105618ac6278001105627a41cb8d218eaa1c7a650c001194221f443a8623105627a430e800b110a219402c805b061635241d683c913ae21bc53c89e50e62213c37b8d21154d35266ea8875075a35226eac0010c8e00646acc5590d8a16626a4c0010c462194650887d0c3a002c18589d710de29e43238dd5105627a41cb86290c56006443a85590b32164c35a88a11a9220bc435884f1ab216ec28481b70996272c1744dd58002328443e882b13d20e5c30e800b0c46219435d86b7056e213c6ea871f0eaa21d437c83b3110a0c2c4eb886f14f21cc4714c6471499) (ReplayFast.packedGroup 6 0xde01b8b3500a920b61c0807989c21c2a02ac05512262e1c03c890a905738dc5744055806e00e4487807700e601542698fb7166a152240ac30b05f11e5e1478eec83ab184c14a868280ab075402a8759121623bc395c461150221c451f41d580aa1d64246890a80ab00dc59a829c806f237c247803700aa2d744854037806e21c40ea850900ee01cc2a684d31502237c247846083ab21bc5728bb911bd015601b8b2080a70f240c48362806f237c2478039121e117402a8053006e015c45784e109ae137c47d872b105a242c3ac8763122623bc48383c916aa239c0ea836506da23ac15b835d06b6044405782e9030620aa0eac3ad061202ec03a806703aa2a5c38485f70c16184c47f877d17863b34471829707aa1fe43f1881705f202e472041d5875a0c2405d87970fc21fdc40a82f907aa2034006829503a92d56184809106fa0ac45498bfa905b237c188872b0072243c45784df09ae138446f848f00ce1b3c437887910f629e44fa8ae50f361dcc05d880d16aa23bc1bf8035105a075402783a90a260be41368cfc83ab019c3c187bd0efa38cc4ef82f902e207540e14ba18c9a0ee467e4b558d9e21bc572880d0072243c66488ef0d9e21ec3b9886f14f2019c5aa823d006a1df44168ba10a2605c41d588aa9743019c1d68f7d07ad2d5603383d507520eb41d58a638ed220b42894a2386fe184c6644a1981220b4a05cc0b90a2212224e5c45914451e460d582e88e5700e448788af09ae237c24786ed12261d64477890b06462f2c43789f515ca1abc03380bb101a388450f81570f221caa457c8af11be123c47989cb0b361b2c2db890a9397237c247807700e22d7460d890a915f237c2478a188f5b182c2ce8a628e5b135c23047298de60db4384446b86fe0f5201cc073184e01dc5db875f12161d543b0846b0a1215242458913120e0154029803900ae00ec28588fb0e5223fc2ce86cb10e22afc457872d11ee126458d849508aa13241f487ad0902178c72a89cb07923e9a396cbb700e6309c03b875f12161d543b0846b0a12152459a8bb711de1d7c485805700aa014c3b0875508d6244c28588fb0e5234a45d08073184e01dc2848549091623fc483859d0d9621bc53c872d168223ac1c78e3d10e22a045aa4d29976e1d7c4858073184e01dc3aa876108d614242a489071226014c02a80570a1623ec39488ff0bee122c5fec59d193d2fee1d68a1e97931be41d38aaa976f2c84613807700e6153414e8b35121614242458bc89743309c391472d8e5a01cc61380770a1215244778b3500e6309c03b854911fe122c2ce86cb10e22afc43d877311be0c8c59dc76b0ac51eb60398c2700ee152401d849508aa3ec47b8472980e6309c03b846b0a121524477891300ea1eb447b84991636237c07a8b3b10e221bc3f58a7913ea2e843118e5106ca2edc32387290e5a17bc1068353068a23aa5dbc8df0646244c1d680bb176d2e8622a84c900ae00ec20947ad88d623bc48989070f5a2e844814bf786b608342ec4ba18c920c2c1d68ba1178b29ec60847ad80e6309c03b85090a92122c477891300ea015402980570c4639441b2830b075a2e84438886f10f62a045608a790ee60f541eb8295052e052c47187ad0b5e3b345e28f411c791eb61d6830b06ca157c02a805300ae2d0439888eb0d5e0e3c71e8f4118ae0dec3d64bc58a22019c396864d07ae3ce464a4ba98f4e05d2235c8ef12260eb42354ba18d9e1b345d0848b11be2fec5e588f6971b168c5d6446b922611ac47f8907171a237c5d0cb3500f12e36477832300aa014c02b8079092214dc59d887110de21ec5608a7915ca1dcc41b873312061abc37c8e51091223ac1b2838f07ae2ea471e4b3b97962cea5b9ca7913ea1ccc3578a1e88d723bc483859d00f2122c365886f14f227d418583ad15d21abc17a8b3516e501d647980750076154c2358fa880eb15642a988ff171a122c01d846b07da2e1c485807700e223cc03a8ba108e501d62ac890300ea243c2a98c2711fe17dc2fc8b7d120d2d5e2ce85f908e52a7611e83d48ed717dc33d872306ca0f52235c55912062f142a988ff170e242c03a890f16ae01e4489876b007611ac1f48fab0b6621c454e8906978b2d5c01d855308d62ff41f44b578076154c23584bb892a0fa2235c075121e154c61386b9090223fc23c855908d501d603a855309751b26088836080eb01dc03980750d921522537c835102718042b246c98aa6156436488ff09162e1c48586bb120634a45c686010aca288443b88890da62de417e836514de204a364c07700e200ec2cd88f3080212541f64075970e242c38080750916154c47f85590d92240c5c6860108e614ac5ab4075970e242c03a8b5380f2244a03ac70100ea1b2601c803b0ab2154c32140758d922f144838b5300e92f1603b807117ee2f127dbc05500a6015c26b851711f52fde5fb8b871216122c2ce860b193d303e3058c0f0ac51b2601d855311fe0fa436489070b6601d2364cb87121616743058563144221dc36586cd0916124417e86c911bd01d603b80750d4e1cec3564fb580260f5a7d4c3ed00ee01c41ff4d178222133a607ca2111121c1a5f3cdbf09012c86590829c94df00e42ad85530ab2015411484bb0d760d94029803b14de243c38f87230c7e1d4c477836711d62f5e1e4835a94df))) (q (q (ReplayFast.packedGroup 6 0x3e327ccc0371f313e7e01b8f9e9f0700dc7c14d67806e359a7c2c0371f093e6e01b8f9a800300dc0004edf806e3b7a71dc0371c75384e01b8e12953f00dc54f4dd9806e37626e0c0371b81353e01b8d4e95ef00dc57b4aa5806e2a9221ac0370869317601b8c5c9a7f00dc69f4c5f806e317a660c037198131ae01b8c6a98a300dc6284007806e001a002c0370009313e01b8c4e8c7b00dc31e4c4b806e312a5d7c037175d2d1e01b8b46985f00dc6174b13806e2c4a55ec0371579295601b8a54941700dc5054a3d806e28f2504c0371411008e01b8022804b00dc0124049806e0122502c037140927a601b89e88db700dc36d508184860e1a722c36106b6058c722507f96b22c9a83ec5b30cbe164a83dc9a91142272283ccd3d0b2541de01b84f309de012283ac0a9026e04e477586bd08f941ce12981baa0e3156c43e506f806e384c38e906d84aa0ba2716c0371c5941ae35c842d085e1202834c03703623b342bf842d1f31419e4e183ad12f5419635986b51a19047e185811ea0c7152c2a7842708a5047e08f86cca0c322842488a889f3b00dc7ce505f827e0e7a82ec25704aa0baa82dc0130e511e4e3c987a8a0b3156c4315057806e16dc20083fd094e008a82aca3f20a70e9408f5051806e27a42f7468f8d1a1a3a717c0371c5d413e1de835b04fe1d3a661c16b1985413614181cc897711f425d8480a09700dc27c84fd0091412627784cea08f0eb439a5045a086272437889aaa0871bb437b89a8a083270437689c28e3300dc81a87190a0227a281fc59d174940f62f985ed04fe089a81bcb4b1a3d1c6638c871d071e40d481b8d5b12de2cbc01b87190e3a0e3c81a90371ab625bc1ca8e130842199c5075039806e001c002884e941f17b481e85f08e3300dc81a90371aea40e438c8e1308421564507503d8aba40ee13e8226a07300dc81a85011b8140de01b84f509ee384c6e05035806e3e0c38d4d0d806e0f8c711857b0afe34342178255009128e63618a38a06700dc206804909da040c26550318d8616e42c8502f857e0af4434502d8ce61d3a7efc1611fbd1a662a586990a9140ae1d188a0a05304d40bf50278bf6254a812c5a90b21408e26b8c20a04316b42c8501f958e166280ec10906c1406e10e85eea0330bb43c6501794f2228280ac2890245404e1b68f10a0231edc3d7500f86fe0a541ea4de18ef61dfc3c387b3117237fa08fc87b0ee621bc4fa88710fd62a5c379836d056a2a8c3948eaf1aae0d0c1a0841b023e17ec3bd800d1bc112ce25984af02a203ea806cfc305e5402e3318746a01317343565007856a2d6257ccaf90da140160b3808aa00722444f25001817e01627ffc4530a8d3ff63768c2115de2ba27fdc245054d3fe65a08aef0e513fde0e382069feb0ecc7f9c81d11221cda7f8c037081a042408880491402016a7f7c72915de39ba7f6c2b5128d3fae21084129fd338643834fe792ca06644984fe582ce0f027f1c4d1099204cc0894d059a0a25527f0c9690c1625927efc0810225005e01b8005002d3f7609d83a095272a4c50f4fdb806e001c002887e9fb3100c202842507d93f5e2fb85ed1a213f5613b82089fa70a0c69ec0371a790d1e0e783469d7717e475d4bfb86122fea5c0c2b11701308e1818c228b2f00dc09780488b27165c2c94ea380de3a8a78bc3131e2d3f463058c6e85a30b0c1684c1385fe304a7e7c31b1e512e061818b809cdf1be47374fcd891e22b26bcc62f1af13abe3798eae9ddf12447774d3b887a34ea720c6f31c8135062ad8d4098c71be46314fcb8aba3e82453c6c1114d381613d8e048adf15bc6df4f4d83063d32718c5591c613f266a488869f8f00dc003800511093f163388ac70b293f0e0df8d598cce35627e0c037000a001c5264ac7806e2b1a69ec0071a791e763ce88109f7f0ecc6ab4fbd801206ac58c4fbb86fa3ee617f8bdc9f6f0af435f4fb18d8a163a7d5c1810b293ea6460835a815b00240564f978de60dcc7ab4f7181220c0c1674f4186da3c7a776c0a91cf70c9c1734beb86fa2faa720c3730e1138ce1d68f6e9a531664672c18b03992a460df8a90984f02343cd80d8983716ac73d4c058b721b925f1c36d0e52004c78f4bc3860206646e48a7d18492ede0c181b6970f064c1c782e28fe30e3c39143898fe20e225a9c2bd069d244e24e847c921f08942f7490b81520ba2483c8710bee27aa481c009016123fe1d28b8891ef1dcc78f426187ae0f74130829a91e70ac417b40d7816e035a477cf970ca5239e1f4848291c72f8c39848df95820b4a439c23d04860f7214ec23b053501de1b2819305c501d60c081b680e70c8470d40718c1e1dea033c23f0ac9015e324803b99ca319201cc61d0e3500de03b807300ce00e4487803711ee21cc14e88f3092a1524284803b12161d643b18c05122623bc48388ff0dda1b0c57488911d062a5c47189e3155e239a01dc03711ee23cc24a8b53053a23bc46f875b120e01cc4398077006e23dc47984950a92145c39d803900ea01c402b803b07fe0f8c20888ff11b63de44814b39824a0f5a46fc03711ee01cc03882fd06460c5c46f88e709322f9259ac37d16430ac416748eb89ba136c3be429d806e23dc59c829c90e700dc47b84e710e522be39981530911015637688071502202c53c8871110e1cbc36586791841) (ReplayFast.packedGroup 6 0x45628b9c9bb0bf227028b8d0b10d9945be8b389c6a2db1ae4391834d099d45ae399916991262ad44125167936a26f44c089c322cb0c2c7bc513b939226d489d915aa2b3087c28482bd0b3616cc2db855b0b76448c0c881bd03261fc488b91590e66224c55a8825137e26c44a089b91d7625f28acc9b522b2271a8b1c4cd0992043c35a8007227b0a146a05117a22e44f28adc94500e626028a1c2ab228616b48ad51619a361be44b6515f92d625845168918a2bb0a1413e85eea2b70aac1f6839d229a0114004800702260a1426786b51a8144f689e89c8a2b314242b48c81106229e43999157891a267a8aac7291301454e4188a2114f221dc39986cd138d450e1f583e70aae15dc022841f228645360b581630999450e0048007158e044c13e84cf0d7a064277dc12f02250aae03082ab00c60f2c8a1845505560184004851f09923bec204843b022604bc8a6915187ea11f28a7c9b313822dc44dd4bc386e62f0a8a6c45507d2155c8a4c6c50b32062c35f5143a28645242049144a29703bc078813501614526155806300c20f2c8a182ab00c2002489b9147822601148a2c5ad07cd450e155806300c20e7400483ed008a044c1e591378a3e1332155c2ab0b52145489b51419abe1b3289fc9b913622d144e2513d8dda1bd44dd5137855644dc22a84c9081216cc1f4513b945634aa89bc2ab0b5244da89ccd5f0da544de15591298b660faa88ccc8113650aae15e82ab2232115488fc55b1491446615585ab22420aaa88bc6ed0dde26f2155c2bd0556155c2bb91171df611541ab9128a22f145415585ad0aee155c15e83e72232107c26683570b160642155d117223e3bec89b8409098a10cc1f483f50556151a89bd11f08aa44aa89acb010e6544ce2ad81a7225144c64188a2114f221dc36589b91e32271a88fc515222e0fac1f683f5084a447c897c7650a8d44b64dd8b57136544ae28a84c8a2530644893c58d0d7d44964e089c9138a26ec70689b2a24726544cf8997133238344cd51218b6e0faa88fd11d0812426288ec4cd069a1c8a88dc4550d7d445e15e91170aae446c22a8ba6a237445c28f8ac90a3e1cf42d6911987ce107c88c51178a3e445c5645115a22a255a564c6c51591445e28f873d222e132422a83ed2233109421f51178e720af41ce8455145d44564aa895312a2444e4e68f788557102415e80092226132c1ab834d02121c8c3b286d50b86173c35f81870555444e22a83ed0b8642643b2511187260122887c3f1084a0f9a714ce290c9238c2886c41909c5442e106805d00b632f4114886d008e092437a864908261c8c2648fdb0a1217ec397889110861762884c10902760d82628c049081a314280ecf9d2039058614083c88103058404080c4a20f16fc56750d5800e4352882c60b08e53c0e1ca8f029e970adc7a5510388aa3bec67d84cea17342e4174510189e2271c182845506ca363c5cbc48108f202342458b97059d43fe27884551a7e1c6c3118a9f026204ec77d84cf19f612027fbc1a31fed43f62e09068a1f7125487350f98d760b9a86cc553038e436287bc5530b1e16642d781cca1eb154c2d790f3834a294a878c1ad05d543be2a985af0b2143b61908da6a1d70a040e650e98ea618ca759c5531d65439e2a985ad1a1937ce75f85f91be543961b98e411adf35bc1a150e38fa20982870c52b0a4e11e286ec5bb21b9437e28d8f3ca1bb19c42c94a118cba284286dc37d07ad435e86990d6a1b316bc2ca4c27984e21e286bc16b087a0a1486ac00510e9434e21e816b050a001a868c6ab0d46094415350cf8f661dfa866c29718dd432e09b817e9bf32a8c1a184d31bf1432609e80aea18f0824103824d0551431602483e508f1430e24c904b08f943060d582e6a17f216c34550338a3240ca85ec65b1c930a8c353426584ca08cc72450bb84d2070a85cc2bb057221d285bc64f0f0d0aae03180610092045420790b7055618ec12c50b78d3e1a5c12c41d183a2132a808c455163607462648109081a0122006c37d001a0f54166837903a239260e19011033d08f61be86ed0ff2221c4498d6307ae33fc594823d1efa049472450b58d7217d44618e04a1670f54561cac3059932fe1c88cbe9a4313ec69050b186220c2c48d50af8dfa1bec4b14633962618cc856c71d0e36140c709422b849208aa855c1a50afd42a638f871b0c6718cc7094d7b8356160219dc8931122210c3c6833b0bb123ae438886f152e29e41da88eb076e3abc37f8d7b0f0e3e3a475c86f14f20ed44388a971d5e1bfc399850f0f0e277c4758f8e823f0e9408f50a78442001a852c4fb19ed428e35e81a7072a0ba2850c1890456350c2cc4d45a1420e541cb8d44a1431af4174909d08de2a7c391509f86c2058c08a509d8d7a02ac174509b8d7216041f2846d21331c8c84bc3930722012284ac71f0e360e4c54f4ad58d722b526a2c6b900922a7c6a250938d7229442f786db04ae108c32250918722313a4ffc9ff05e5423e3a98f8497b30b8c5ec82e89acf1d846b3508d8d6a1ae4723c6710b312c7e35a851b1c8d2a7658f87308487090c54e4239847e08e2845c7eb18c5422608a804902c60e44843c21906b5421653d8b40a0770d5c81d508385fa0b9c6af4913813a244a500c9b30b42250a01bc03714013e1e01b8f869f1700dc7c54f8d806e)) (q (ReplayFast.packedGroup 6 0xf2c8c183e322d611548088b1b043a0d542f791398b122b7a743ce5107220e4c1a58049083e17ca1e5c6910b5a0f2c0b583c714561a442b6915d23960aac43543cb94561a441e383cb0b5a46ea6aaca7b19f933a67ce82e88d230f1c67484550d221c8c1c88393069a3a1c0244691a27233a48c183c70d2235548e582ab0746166c8b683f50b6e473e43a887f0dda017428484551c5a1ccc4498ab50d961b3424888671f5e38f418b8fc6a2db460c8b5d1cb10d544e667491830d2228ac28f91c8a1af24fc4bd8e3712a920ae376882a8d2333a422a83c71456404458d84c9043a0d34752872307ea0fcc86b8a030b6e151c3488764a1af0aac51583c7139600646ac4d3b86161b32674c3c714560aac1d1839d1a2e0f2c674874521ae34ec8b685f306961c8a69dc5090b360fac43f86ed0b6e45aa674c5ed0be21ae41ab84ce8797132426686b906ae17ca1e3c3cb078e0aac1f19183145615b48ae8ce91a76407e002886a99d34574674886a878f28ac1e5856d22ba0aac2cd901f02d634ec50785c322723f6c1e3871aa27305ac00290390a120e8c379851722d5407e51583cb0ada457415583a30b36283c1fa83f30b8e0f842e185bf239e33a4447886310fa002c80f848d1ca20d9470988852272474655890ec99d311646748004a39f058c02c84590995407e1d1888f10fe213c431887d091a1b2c43d87730a9205bc442836d06420f5a507d1bb203e0f9a1e3c73f078d0f2e6aa82ab1456283c8c183cb055628ac507918308aa279c8e4cac71ab1454622a84c909963a9477d91509aab28ac2ac915c99270c444914a0f873a45346aa8c932332132421e83ed008e283a649c39d1926133c1f686b9203f011c81e4d55850a35545074a2b855628ac80f91c907c6440c088886aa3930aac51591c9203d45ae43e887522d6223a8e6c9cb234e13228e4c5ad2391472e00284391a2d47268dd886b1a2f116468b51c7938e468c36650e5856643928e2d1412371470e8c4887110de2a5c53c873312de27244ad911d1c814706246888ea37f19d47e051b5a36a25b28dec48d1305385670a895aa377107c1f351b992d6271c1688956a03f407c1e151b792da27248dac2d112b146ce2fd89889b6714243659157104a25844b98db3126d46be4b385fb12d144764de85fb1385407e88e8743145615b43a291af0a3e407a8d8c36d12e146be0308cfb229938ae7158870a3570acc1b38342a23b0aac88e8459230e01641e0511d899613240b18f0b19f528ae515911d0556440c08891a7230646ac8d6c05b079146ae22a91a98a2e13228d3c05d19f53f9e7f38946a34b115426451a3860a256a8d0c6011991447688e83c2a33f1924624519d90ee2224365872912f9447628b911ca32f0df478b518b92ce25944b58f7912d1456619382e4a23b28ac88181631df61154264841f22b128ae515871b0ebe462c1ce8a2b223a1c6c39f8509232e0aac2cd919f2246447438d873f0a12453428a919d2325467e5be8a2aa3371bd44c44a2ba32e462c1558a2a9ea316e43618f50a26300140054a2ba242466c1ce914d0746166c515919f1396223c43e886d10ca002c5b8848d226128ae2cd8a2b0a1214540028e2d07d644fc2e6830f1c5d467e284851521aa46760028e2d10da2194706800a9457166c4e5888f10fe21f44368865104a28ac5a2519b873a45342cd919b000a3f6c1f5888f10da21943008d25144221dc41285b71c59465e8c5839d0556461c267811100b5454e4e682ff12f944fe88b915322f21ccc4498ab50d9a44fa36ac6d50d7d462e155918b073a45341e5839d2336324c8cb519b8a3e13248ccc45900b9465e28b84cc9927001464983eca32b464c3998893106a2ad441289b116bf26e45af89bea327271c8c69191945620928c7d18f0df21bd44b3518f92de1bf44de518d936a26f44e18b71138d462e155918a9df701ec77d518b873a461c26485170785462669b896d0dfa26ea8c3c45900b545f64d989bb16be27028bdcd110e1145e669589c887df0fcc21283eea28720944ce5133904a265a7ebc045008e0e7a155c2ab2286460c0039179226645ec7eb51338aae15dc8bb4fd7a2f2450c22a82bd223e3f5a88ac97706fa2542555c1a704b12aa688b8aa915562722554d0b122e2454c4378aa91a553f5e8bc82ab2286460c00383bd22060d34391911708aa33ec264850902120af413e83a30b36156c8bb81931fae0f7c2d985bb009245bc899917d0e662b4c4498ab522813f5e8bc82ab2286460c003855b22ee0ef4881834d0e46115467d84c90a1209dc14283a307d2011c2128fd70d5214ac8c34fd78326445c2cd85d122de068c8be8733222a3f5c4498891106a2a5c2b38cff12ed461e0c9850908aa0e8c2cd85b5037a11f4054898f222e2b4c89d8aab955645c2569c9b1138e26e43998ad3102545e615591432306001c13e8285158e45e42ab857703221adc6a051858bf631ba8c1c16b02c62c6a8c0c29712ed45fe1828f78a2e734448b989b2a2fb27144d989bb1c1a27028bcd17922f715748ae517980be450c22a80092206044c77d804522b345441f451438556450c8ac85570aee45dc003810f02d6133467d840d228945de15e828122eb087c0c85163877a0efc0035159a2860aac1d183ed073a0fac0238fcb22c605ac0038ac7077a) (ReplayFast.packedGroup 6 0x488e3b2921ea4430eb4398521f8a3213340ac854ca43b029c23e521b814e430a5a2c765168a12642a347db881e1f6a8f1cd271222478a243c40f090d2d163b28b1b0a9a04b45a24db99b72279290bc1fd0aee15b42cd8fd7073616b42d78ce307ce115489f9216a3c7346c693896f23ee270a89fc6b705720aec8f1913ea42f115435f85890bde092402480ab05ce48168618334a3ef047c4c0513f80b64602895c40f225542863a7913f0999085e0fe82ab042e148445290a0a32b47544cd848f1251428629080610aee15b467d84c90d6a1af422a84590e9e01642d6858b07ce064402390a0842f0aac10b84550a2e229428b86c50b0d464e1be895ca30338b400390391fb63f1c00587f3023d451e1d28970842f07f415582172386145c22c86b50e9e44fc8a384cca2f31af46a19186842f085c0fe422da376283c8e78006842f15b42d686c523760f9c35f84cf008a30320fec1fd23ee085c22a845907da0fac1f7839d008a0fd490d822ca2bf457c4a350cfa19e0672892c3a512f5448e3928129166141268c0893a845b085c22a83ed008e01141ce84590d7207f48fb822d0bda17cc90b903c845b07f410b8455073a47dc22c83ed008a044c2668509045a166c8249179224541260fe821708aa0e748fb845907da011408984cd0e361ad435c851f0e763b4e7e08d411499085e0fe91f71da6085a514c2ab23850fe651486cc842f07f48fb91250e460fe48a8871b0a563b0c894840d1c2614541b29049042e001400390391c7a38b471787dd10c9449689283f89fbf0e944b943f983fa47dc902851519f6133c8948fdf07f145e68c79193232a0ecc4b5896512ce38344b44fdf9c5614ac38d43f987da0fac022804707ea0fe42dd8c0d02263f7c004871b0e4614cc1cc80eb161f0cd446941fd83fa45e435c845508b22c3c1f683eb07de0e74022804707ea17b42f9903d242e486e28c8d2ca42f044c853843d099945e68f991791da714648ff84cb07ea0fcc76951cf8bda09fc2f9517983fa485c90d8515045a47cc2cd9125209217441fa83df042e0014003903921aa0ecc8e742178ab219ac90585ef042e45e423e521ba3e613248a8839ca43327944b25217a3e6145c8ff84c909960fd41f9839d0a9205648a85213838a0642908d20b00b52d0e4ce8959168624aa904c1a1032147a60868058a09316ec6718559224a3a941f491ff0bda4124022866b02ca47d28e1d1c3114b1b1445251c38ab2338c59785210e76356436285ef04f63f02892c55919c62c3c1f6839d008e17cc72b90a7207907f611681fd08aa2c3c1f683eb07de0e7402283f508b2115435a86b92312166c69685090a2e146428a91bf2246461c6a091930c8e1cbc4498ab5104a4822696c4cd1da6044a582c673039216622c3c74f227e13220fec22d1a5a47cc8f4859b2422161c88192130a12059424583f508ea0fa40228c0d03fa2c125a2c7650a9a05640bf41fda24a166c90481fd0d9621c45a291c283fb3f5c17281fd05d148560e38598a3d3485421591e8a42b484428b8586a42316ec1f54d2d845a17441fa92111a5a47cc909c5872206235423e513f887633ea841c24905d134b62cd8b0f07da0e7402280470992133c8948e570a1234b46068009036e484c9049083227d484e4e391571609484611685d107ea48448f98587220611f42908efaa4232c3c8d4c39d2351483e4b789c713021b2c15a83a510e21fac19f520d875a2572905c55d214e17ba116c22d240316cc50a51798092089c050805aa253132446a84ce942b3a9432a8a149fdb0ac47f6422da25216cc1164e2ba2063a5446ac1651df508b68bc91f7240a1424116918f0b363a941f483eb099e011439180f51a5a0d94626807b1d2a122c2da88d505fa38ac693889311222ad43f586d318c625aa715c9b512de271c4c0915b056a0e9471551798b6608b490091f307d616d4284859b1322482489f91790932352a904c96b136226e44e286011baa348a8bcd13f1a963ebc6af513fa27e1b348fe8871168b2afc1d98b449e3703cc46a8f1a94db271c8bc892d14420c44536520787ea0fcc2a34b45968a2592582c9c7160a45e25a2cb4512cd481626485870739480e4b283a712ed48062d991ff9d4a0fa421584c8a3fb25b41d3897ea3f7259c1d38978845b08b4894c455225147e60cc8958a3ef13c458751f5800a044a8f9c4e7161d161e264915100c233ea116c2ab0b661b1432e8ea507d20fac3a4874f008a011c824869f0a42147c0898c0d0012001411682870b0e1afa8f8c3a512ed47be515870b166631228f6c515087d2b6656c805c96bf09f413b82588d2325e42fd897a87970f2c3488995133626645b889968d230f2c3488c2b16bd47a62dd83e885570aac27391e88ee305ac3b851eb92b2308c4954ce9856e33a28f4c2ab23b3476458751e782ce005a8f2ca9b0d9534a62b686c50b5e284c3338d28a3c71afc68f82bb00b147862768048a3bf25544048952a3bb04f409f82e8a3b702ec48c51d98b5a2c428ebc961133e0b444a64af995f211828eac491091a247a8e9c36d12e545b62c486bea2d70dcc1b68948a023022c02c4a2b92ca2a8c4bb483988560fa23b8c06102c633ec2684691932a2cc44d843cb907228843b888770d9611844cd43c7856a3932155c2ab14560f1c348856d22ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145426683530322162c8f646d78d7a1ad435c8cad06c60644261858b0e9d1a7e1be8cb2838b1af435c81c481cf08941b140df83fa0aac15b80df01ce10ac23b90771f3a31ec67440e781be11540fe82b701ce1a7c36c83f508ea1b8436b8ea505ce1afc68b818710d51b660fe80df08aa039c15b847d014616dc88f886a8d3f0adc2b6857707ca1afc36c8f9e81cf037c22a80e707ea07f423a869f23fe14241f484251d4a395c68b848b0fe20adc155859b23c6145428b8a6d0b6a28544c88b0f0a2e445c28a85090916156c003913b043e064c1ad8365155227144be83ad15a52aa688b8d4b15524464664910b875a2ec64bb860112f129b62cd85d114da21f44338bb10d951a7e2bb82ad87ca33a2073c0df08aa11f405180ab1f5e07f415580e7055a16cc75283e923fe395c212886b0a2a48ec34f8e64855b0aac0fe80df0fe2115423e80e701460ab475285d123fe395c28a886b14db0adc2ad81a303890ab622a847d01ce028c0558faf056e166c1ef8f9d00920d6c10e821910da21f443291cd10ce002c28485170922383453640e7814602ac22a82b707ca3e74024835b17d2087410c810f239a145c43a910b0b52002a06fd1d9055607f48d382b70b361fc468b913707ea443c1f583e70ada15dc02385ab0b5216bc25482ad2456038c1b291a9242e445c3b280df10ea218c005887f110a21b414b86492309037e15b80df0a9a145491d40df81be039c86051a99a2e338c2f685f30cce0d4c266850923e52c6637084a51631038e17480e305c544ee28a852b2471071600381c522e944de89b83eb0b6e44ea850c10f0a42428251dc55b00c2017c08792290cea28ec1b1513ba26e0fac2dd85b307da011c0fe87f10556469c68b82b70b3648ac91291a90b7616cc2cd82ad0eca44ec90385152476218c436886500163aec442523b856e156c00381cb043e0a1c1b1858909861afa8d4c3ed008e2c7c8d4522583fa0aac8d383eb0b7616cc1f684171a2e1fc42cd91c30ab23f2c43a85ed0be621f444788630fe6002c43f848d0dda191c10686cb224621dc437887b10b629e41388c5b244948e600391751a8609d4354513ba276271a915c10f0a32133289bc5ab245532b61a9821f214244dc656522b8aee15b40fe82ab234e1fc415b8dcf0b5a16bc1f38047084a48ac91a52378aee15b48df52358aee373c3b285af0b5a15b40fe8d170b36151c90f85090a2a47cc8df86bf0b1a21ac8bad175000d48ce43a917521a946fe35a8ed322f246fa8f9c5ed239e191c7178fdb1f8e38b48f990d4a4631bb45fa522b8b36485e58f8ba6995b14840034b1f8d8a345c28b8b1f099a22943a7902d021e191c0038e2f1fb63f1c436800b04520a5c37785fb195a0d6a8f9c6ed06422fd28d3c2b7083e0e747ce857706b62fa467481110b2e087410c91a6a203440487c508b88aa44a423e41fd83fa485c22a908b23e6125c76185b71d4a44a290bc1fd21164482907c4552252440c67d918180c23bea5e1c60b17852f8e3058be2a203061c469508b8b5607f2705c2e905c60cac0574c0d8d7a133c72b8c0c9b731b043ac8e0a842f1dcc6cc41fd842e07f42d684e7162136ce68d870a9a5b346c385916b12de251c5c9895c968b45ac8c98946941f30ac4ce48f78e161c1c62485fb12d22a8c4bd422d80b2460210bc1fd0b5e16a410b822d231e2d1439185ad06ca166c47b83e52206384c07a8fed141e44044b589b9137e0ecc1a186491b7123de2d785a906ca166c8dd83e7008a1094696896b1372271c4df894112fa19245a088f7113134b64af8991231e34b491984c89a5b26448c784591a5a21bc53c908b12e134b66d986cb091634b2845c4591cde14242668d2d01ea122c365908b10e108b60fe8217168a15b42d485af045a25044df89c712d61be4391836512fa0a5c907422d83fa16bc2d48217168a16b42b6859b0e460d9411683e51c264404507520f9e3e394c3fa820d14f217bc32389e4a203357c91786cd10f61dcc8809217126144061688949125e0e9c8764a0f92de256c1599100845b338c8dd83e7141e08b42f685f3008a109400485190c8e083469684cd091603d490786cb10de21ec53c877313ca24c44b4921792ba0eb48764b4583fa16a45a251f78922247273bce7712bd478e24c8faea27f04941ee501f800e407a5a2d217227e085c5a281fca38b17ec34151a59a46478c4b34b458b5a15dc2cd85af24560f945a2896b137225044e289c7137e25f43248b411b363d025a2d1f708aa46245a285091a4e224c55a91c50d9645c42458fae968b2d142298433234947de488896f138647dc4e4522ba3760f9c0228425131a26443b291892466151c918848b238a46dc916922f10e248ac2fd8a9712ba27844a352338a1236cc53d8d26a463151c2a684cd0952037c0738c0d05cd40a6814854aa45f25a41688954a45b259c1688952a457357c8b582d11992409e8138954a42f07f42d492169c07380c4b752298d6a395a90bd13f00c233ec10b81fd242e115472b522792de27244c0911d0e51488e2fd8728a42f018467d85ad24460f9a8f1c83712d144fe0fe85a9042e07f42bb856d242e16b42d78ce3244e0f942cd8ce308a6115489f91c5236e46e44378d1b14f22d1428491e2a27f44fc5ec5227a3760f9c1169223884a488a912ce7f13f9) (ReplayFast.packedGroup 6 0xbaa4e9c45513a52ffe3f6889306821cc41068bfea387115427391e2a37f074426686bd0bc60d821a8c351138d46a683b8b1aa34f472c4e551858fc63dba805c51f201545fe1c88a0a8d930afc364516d8fe206cc50551459f3a0d72578caf10e61446615b81112232272a89dc11113963b5c897513981be1602659ca9719654236460908d036938b60028e2ca26f1af41b1452d8cb614b2652d15d194944be27491e0a24f139c23c5121836633a288cc4d108423e74887cbe906c209f411450a184a60e82846c25306bd421e2b18986a02325f41be89569e1f0ecc7014f0d8d7a12f476b4e579f3a0adc7054e0d937a254c5c989789b970afc4354d2999d20adc123856c98ef0db44b740df81be10ac273914507d92e0615e821906c52c7e21e8674960b0adc35f4a31a2e6224c4488835152e158c4d989af135a254434f89769453123c48e4a0f8d8a3c32434d1f112c9219e4a68199126d20ae3628b048adb3e741ad43598e66063c41b906686a30eb44be427195d225da0fec30b061e24ca0c7cae912f1037e06f827103fa0d640c78351239a28c488f435183fa063c13883591b8a133c1a880df223e20aa155c6c10eae30fa0c7c35901be09c40fe82ab031e47342b682bd210d063e6e28e5710560af4647835b043e063c003843d1c2d20ae6e28d171e1d0d660fe80df04e220ac43384cf0d8615642f983590d7d219e2db8ea4905716ac06f458d857a31da073c2bd01cd15b626484cb083e042402441f9875a25e206fc1fd055607e46718b6b0ada480406f82bd044a001c212c10f06c5037e0fc856d0ab209c40fe80df0556166c2c6882b10c610942dd83eb069e1afa415c5590d6e16243918cbf0bda0e4c20f8048884b218c212458d83f228a42b681fd0ab209c406f859b0b1a16ec75291ff1a2e17b4284887d10d221d443f8647060a48c22c6c1f9145215b40fe855904e2037c155859b0ba20fd4415850910ce1adc2c4858d0bde107c1ce84c5043a012423e813b06b9219e2848b1f10c70afc35f482b939621f4434800b10c6219443f831b141e23622b6c1f90ab209c40fe82ab0ada0af489c8c6a8adb09c40fc81fd16d616b42d7802719c6037c2b68e510e360d941c883930662074402485090a5614cc28c83e5239638f47d9888f1702219a2b6c27103f207f45b585591a5216bc2d48ce301be0aac2cd856d0a12163420f84c51b961adc1ae83630492012409d882b02d24042415c509239638f486a8fdb1c5e20ac7e34dcb95be0afc58fc87d001621d443f8d5f1c5248c22c6cd170bda21f443a887f0c8e357c918456d83fa16b44e5886a83f309c42b681fd03f216cc8ff8ea51cae166c06f85b51a2e10941f48047037a2c7a2c3c601130d109643e886910ca218c0cc831b109107e62b6827103fa037c1558dcb2206043c08884250b0e16342dd81f923fd321e41b8649190d28ee21e859883f3071c2ad82bd0a2a001c51d821f03f245b4143458d8ab60af488181090ba20f7c024821906b6094c8938c7a8b0f4734284858c884b1b142c3851f084a156c00386731da5372e2b6827103fa037c1f683eb073a011c2dd8d171cae13240de85090a2e163458fc51515530af451dc55b22ea072c003458d90fa2194005886d1c1a21d22b6c27103fa037c2b685770b5216bc2d68aa922060f9408781110212012458f8a6d0d7e163463d8a3b195b0e443914c7b8432064251dca6d00ba47342848a3a963f04445d382bd10d52aa62d685af004e07f4138856d0b5215dc06f83e72376011468b84cf1cae132405885090a2e29b435f858d15521c6c391852b0a660d941a9833101e60644433888f170221a2554ca6d0a12145451d4a6d8d6e0af47994a3ba22e166c35f858d22ea48cc43e800b10da357c50ac64917e909c622a86d704e11b6622c886a8daf16ac890442590fa21a4432800b22fe21b21f7d1f9128509c622a827107da011c1ce83ef07d611640fe80df0b3616cc2dd81bd084a1c8c1b286d724561b646718fcb16d638bc43e886910ca066462946d9a456116435a86b91e6646fc28a8a148daf11541f6804701be0fac2dd81bd0b660e7422c86b50d7207f415591c30dae21a44328a4d0016218c43688850c8e37ca212c27108aa0fb402380df07d616ec0de85b307ea0e741f7845903fa0aac2cd84250db23f2c43e888f10d2219443f800b10c612343658a0f8c16372c43846d988b21af435a86b91e6628ec36c91be904726cc4a18fcf12b11b6628a912e884b09c422a83ed008e0fac2dd85b3073a07f4155859b0db109c622c842507ea09c443546d98d7a2c7a138c6d90b5e16a40fe8455084a0fd48dd922b07ce105c887848b0aee116435e80df0556166c7e586d7246e145450a835b041a263488b84550d9621c4437887b152e29e447888231376265c4a989b7127a26f48918c5b04e20e0c4fe48238d9623c44378a7908aa12ac5548a6d133a283c4e491230e62316c1dc84e51046277a536c6cb10e2210c536898a95a70ac44304aa98c8e47b2212c4590b5a21ac36c84550b5a0f9c21291bb0aee1af40fe82ab1f961b5c91a4a6d8bf6176250ac43f0d7a1ae42c5843d03220d4c26646d78d7a1ad435c90a10dae323c84691748db311642d6886b03fa1c8c22a85ad07ce10948dd85a90aee116435e86b905563f2c36b922b246e)) (q (ReplayFast.packedGroup 6 0xde15e80369a9f16b46a74f038ec23c0c62590a8a37f199c36087590e8e156428d874902d62b1c70b48a38dda228a19dc6fd067539f60378e7c9f1f1bcc7c743598e4e0d62802c11120093df60368f7c80af1bd402b48bf85fe22fa866c6f3219934de02191be91ef34dc47b50899a6e47ba08bd089022d415618590549f13167c7c44435892e10d2536c6bb14d91a7e377869ea21f0adc8874e2b9c56496257cc48d15f145262ad9148a12708948494ff18bc63fc2837c04720dd00de11280369d9f0adc7674d4f893a353a1a3c2c3068d4ae628c92b89a53011c694520f88ee483a8bac2bd22e944162ce91049f8b1b147e24f9785663e5a938c49924e14a3e337928e94231b14508491388ae244a810c553204140b6362902c998315746604f0f866e3c3a96ac55725a94b1628b92c4a4b313c492c51538586454a8bcc6b922f1430615c90c09af3154c6bc51618e4e4582817c2b7205d3e1e12b8f86a67f01ac03683dc9c0f188c703533da0fe25f299dc5550c4615ec990d3210af94ce61b38fb8a66f15543118a0b0af94cd64b98b7f123d4cce211863e886713ac90f8ba30e36095c62684330731203e407895aa6630b3c997ce970fa54cb6211857a9f3706ac7cd4a93885615ea181c09106062a4a995c007000a12844355329894a4ca2375c4a506561baa986c2ff26194ca619686eaa6230e9c9885327a61e0c2448b5325849a1ab2991c1ab14a54c868dd931fa39e3d342f9531d865a1b92745c32b1d154c6e785874ea6330cb4745531782c63faa98acab716fd4c4e19586e89dbb0ad41b983031db94c461b682b326152dfe15a830916fd4c3e17f830312354c363c6823ca6170c540488e8f9d1e08f2984c2b5103a1f845fd52c9a60a0b941738fd725914c1e1298048a60b01ec09780aea6070cb4374530192a217e44a952ff92a224bc6328948a5fb116496884d0886704c409b8c33099a10cc2a652a79a7e4b74709521f8ebe13ac5d1871b1c26108c214921f254d48ce919923ca5d30a5c8594c7398e64ba245fc8bf1edd4bee00b800522954be60028864a54b4a9449552f7885e1912407c99f101e24b268ec5571a394bd690c89b4a5e7115427392f1892e11e2898c00722614bbe21992ed883a114a7dec2b91f794bae126824f05d14aee0228047081a13a495d8b66a5d31bcc49b90cd12e5490600292409e3702a4195849f1e354b9e27680b0a5cb060400c52e38326204a970ca450e512cae2468b2aa5bf11542788c5ca5bb18dc27a871aa5b702ec18682f6a5b3290c42a52d78fda0d0a6b7c2b50de60db439483a51add4b5631c81a90b014b4e0d98580a5a310ec20952cf943e2492966c30b12f13c2e0308f0aa597394426592c984a64b1e0988048a58b13ac3aa8ccd18b9387670e8e34a58710342f652c1874a3f1a95fc60d0ac54af63d48174a57337642ee84ed25714a165409284a57744bc81984c8a573040c26652b7881e230a95aca0504920e7a959c8fd135e259408f8976a56305740b380f0945728ac957c7070e163f84305836d12f53c2600280071e122192956c23f070d4aae4b4872912f54aa64b682b510c1439637990e4a54f01142178b66a54b26745a48958a5470efc9248058a543056409691f4a53f1024024529d884213427f5c4cb1fd6134294dcb1b1e8a058c77d52998dfa3c82721c36d0de62a5c3f58729068217dc7215297891a267294ac2b506854a4e7f6881ca52325dc3948964a51f0ef4635805a802345ac0085151a2a24a32717c005207238f4717886506e61f72946c45509963bec2404ab381fa2acc14d528b8d6e0b92944c6b7014a4562943c3bf22c600144475285811a08da81dc73f20761342941c14702e94a0627884550e3e1c6c1c78e13085a108c8948f44a4ff1f8c5fd527d93d213dc93dc6db0e3d49e672a9102a4ef08743645275841a293a939c843149d49c60538ec2a4df27a43914bff8df20e9c1b382b317fd33662518327014a05f466c526d8e46456405289e8a4d7417483b482789a611042a444e5806a209c2725269860a2db2933c22503214996274844d0a8d498e617871aa4c312747d74187836e061c0c1924e98f70af463d525f857a0d8292ec27d06b92d9e2648b670999237e46f8870a4b70024057525988aa11e292bc367062e0f5212cc62104b1449e2458455224d49564a9837312cd494e30b8375195549460be8048a37f042489791bf026e153289dc40d1f95401615f913b200a0012927d01d081a17ca926c0491f3a04f4175501d856e4074024425987160a9410e81ad04b1492e04780d298d7157415e8c6aa4930afc89d52478dda221c11e88a3875e228a555c21b1555491615b8f9d2475490e035806d07b549060038864a47f00147175111a47632fc888523d9c261c8a91dc35d06b6042491a52398c2e0dfc65552378836158a91ac21d00912ce643d877310e22a5c1c08b390e1548ce206843088d70a442354079870a01e2918c455092a449a5dbc247176d228e41688a2a44b138479a870aa42f1d84390520782b204b40bf520189ce3e028fcc199102532ce4218a468677224419d8cb2941747e40d98a0b1ca147e612986230aaa06ac709840d207947ce4b08b4112e547c60308519186547b64238894a3c3138426f877aa19b0db486651d98aea18947cc51cb814a) (ReplayFast.packedGroup 6 0x2cc2d5863b22e616e42cd8009222e064c0c082531c2e44bc32393ff226e11040c38709110e2224440883510b629e434089c320ce3eaa849d3ff06b53eae398834d10262622760c0b30d86501405986c3140e3cca682c56306992f7664290670d06412452381f91379061e0c389c8968702cc9fb46d99b46262a1a6cded1369061e4bf83ad27a502ce36180b30012061c003866b1da5061e0598b43281e16dc2d585b922fe1b6411282bd0012043c1b083652126191c2c58ec103220d341c58186968745fc05986d9044a0af436193e3021e0d841b28cc70c8e3eac5a1834d22763e725a1c6c327c605740b383a300123b0425086e905fa2d0c5ee8c85990a256c6828950990b321468289c31302505c4a24d058dda1cc444890d7152e182c6554c8592ee26d449d86ed28252f764e0894312b226cc4bf83ef05624ba25a1c1c7190a06445a1819327961bb4398889311221f5c54b8cab17ba3412760c15d02ce0e8c9f0802724ee129476092e701d549de4c793cb0dda1cc444890d7152e32ac305899512a20c0c4914fab8d864f8c95c88639f5615f236cd39727dd02ce43185b70db202ca802c45900b2461c80f46d586ca4ef2059c8630b6e1b0c9ea939f08a602cc36a93ed14991b564e59277000a3e1c5b540b3a73e010c9fa805f277e0164802815d057e02cc36a84a50a9d218e36193e30d86500c4318058a82f182c78b4a078222281c4e54ced808a33b2a0ac5b10d8636f2a09ce370e6150469bc894aa817103ca05540f857a447aa06c64923d9502e3348a50a81308641b05407a3322b6294ec06300c20f22503d29d140d369e4c08da71289501622c8f32a80711649e45401a4ba40129ffc2850ce947b637a91eca7fb192437a85f923db175c8f68c10a7f7116443153f986c606242ca53f78d864eaa9fac2b714914fce4a48ebb125d22fe14b88bea7e30ac44a853ab8b2a163c1418674a26f1b0c5368f3307d61afc2128675226e4eac8bc8109098e0d6c2189306a7df31ac3358006a7db19ac80f53eb8c92265a212c6c31c2e3b4c0c48424a7bb1b0c9ee53e98c92262a9f3c55b10d54f9615f93c8a7c716547e9858ea7c316e4361889f2791395e2d585530d86395c0d58f32a7bf10ec2c753dd94da1afa9edc3e1212d4f661f39394a65b1334619841f26594f2600c859494b70cac52d5287877e0ef41d18e3d250e4d747ed93c91ee54f5e3b185cb26514f5602384e903a14eb621b93ad07914f4e4e489b3138225fc4a1805713754f4628c81d0a79f13dc4f053cd8a32057491553cb933e26044ad892d27930df418146c98d9249729e3c05f00c6461c0d281c4968726744ac892b1846123c3f08a8116854f1600380051f8e002c34f886ca7872ee448d53c1a6ea4dfa9dfc519272d336e02d8ad7857e2b5a1a6cf9d069a3e1c66d53bd856e2fa41ad810902222edc70553bb8dda1ccc5778caaa7731adc35993b784462eba364c6c9057a016a471c6ed11c506ee12a81baa76b3cac17b80bb123544de9d5913709954ece35a8f8d09954ec6227853523e14ebe181892aa75b09dc35553ab9396087c02d53a99f8e3f6c9a190d51ee62d5471e4dcb8d7e3edc6e553a78aaa08746ec85f2a4fb1d7c93e53a58fa63ee29d1d3950af6108c0244af18dda2bc27b8c2b11ee14e860318412a73f44bc0e8539d86fa256a9cdc26b07ad4e562bf82550af548ae087939524553b060ae8061229a3b042a4539985620bfc9bd5397821e49240738058a72b152420e91f0a7270cb467c517f8ebe13ac5d1917f0726425c2148a330a9a151c91584a502fd4e464e1860b13694e3e02280430c894e3648089fca71723f44fe4fb78aae3eda92ed25d06c14e2635686a304f20a9a9c3c60112a54e1615182089cbb0af472e530985624c229c1c2f51b264832863cd3d218d4e0617f8307125d4c06980895496db0bfc5b641bd84a606f29bfc257074128d612b8a34a6fb094c652527da4fa45fa9bdc9db0e154de61588d64a5ef103c8cc84ce817f026c05f808a946b191497b8a34a6ef18bc6365375808a4dd272bc57d0afe10b472b9375808619029b9c043036628229b8c5c5065241a264dc5c319354076312901ca6df0e3c3f88a9f0c6e18e4084901d154e3b3c10f83c902d60184619516d8aaa188c8b6936d8b02037c2be503b8bea466481d536b9dae08a29b4c3a9051e0f6a9b3c52126cb0efc3a5536385621e329b0cd3f25ba425a9afc28f0d0545fe38d917f0e394a8e1df92a2a51f4a3c15f81111df94a8e08780e725454be61de9163077e4be2951c52125454d761de83bf1f8d4d6e25393038b9e4c0a943c3bd250d13de1588e1889eb1d747c284f509ee425c52a871ca6b30afc6618ed71fba022a9abc7330e5e0e8c3238c6aa6ab1bb415883ad26194d4e1588fe8a6a31d7c953534f894223129a6c6f30df227226b9c6f9056a35ca734c5551cd14d2e4918bc7901a2f1c5bf5349936a188c4de534793022bf4496534592ee2bf44915343800a4d0a638c32d18e14d0e003888ea63b1d742e5931ca683128c0bd854aa617128c228885c8f4b1e9471a530986fa4c2a19dc5fb06753e3e7578f8ea3df1be49844f2986263ca202bc5f900ad3a1e3118e86822f002408b4f8986423e22042c6f7010910d63af843486070ac41814a6d857e29b2715c4f11c55))) (q (q (ReplayFast.packedGroup 6 0x1d5e36086df88aa154c35f85ab281e4f921f4c6c111621d5c979845523fe229c9798edf11623a94360851f0a4250141f491032116011436f91f50ce64fea458cc3d11624bcc22a91ff114e4bcc76f8c3d08aa503c75294051a2e505a76fc6dd01be3b7c31d54178d821b8c39d80190b25501627783e8987b229c36086df0dc22b249b38c3d0ce6407a3abc7570b6219749fdc7470e92148483cc3c10502164a61ecc3d20f14fe615b8ce90716091c1b05317a62e1d3a96ccbad25b23e9298dc67126354fd60e48592a7e7197452053ef80ba41e24edc2b106fa276a9f6c97f128626cc4b68959052e06641b382b321654e661be9398a7d7127c9c949db93b6339a9eec4d308f92b662078ad8a7a7155468653cd8b3e303a960d2c120714f2e78583c1158e3f52935c09d08fd274e24f84551f5e02a4195926b093e0cac4e980df0dd14f0e44187e0a77f126c5575315a62a3d022b7cea50ade17d29dec49f1e094ec617a8ab721b54eb676f9258a753115427892810e3e3b7c7b68480a72f126c2e786e29593147c5644a698b8629a27bfc66b1efd4dae3af86e2a6bb251c4b0895d16aa2462219c75f08654b9e4b08bb912314a1e9e18972a27b19ac2fa50938032016c9e485930ab219d282ccd5712d1402e27a900b077e36e2805c4f50d861b542d887570556402c32e90789a83001c3398d40990b32144a8500586562332647c3bd141d2d0e1de902c95af41241ea46d589ea1d6428b8db915920ef48b1800500162d0c27a8db90a2e1d64564935d077a45fc7ed9163237e001443685fb0d861d1c32393c90aa61b9437192f9094a32cc94388570652319491f44f5816601042ad855909ea043c0b58a3489eb1b0c0598c8f0b6214a43b18515275a13d40028ad704e62c2a27acc8f0d8602cc2d880410a521d8c9d686e3094a1b9428a855309ea156c2848e3110ea016c432888510fe0eb49d4860127760ca436a4cdb8fc62db2647c0b30a2a323c2db85b90b36010435d850919b60444002925d016601042a985590a120d94802911722e64dac0c350058ebe13ac84b8f319466345a66dc5530ab638c482c800b10ea219444282970bf2321a647c0410ab2156c35d80b304fe018c02e811114770f2472b427f84fe2b1c9ff859284ff09fc83c859300b609ec56b427f963e09fc66d4a3580be016415f8e5694632c5400344bd839a28ea020c0b30d8601042d88053097a0af458a8007021e05ac9fc44c3875a25fa25ec6c3008216c4a0193f509ea02cc97386c30b6210969f18053887a163a020c0b30d86014c9fd8041057a447c2618a3100be05ac07384248083010493e86c327f63cca020c05301661b0c02086bd098612f4518805f02d60d8c07381891e6128c63618007043e44f41b144bd8082014c36194030b6e4012020d40f27ea014c05986c3191e166c2dc85ab097a28c4020810f2126016225ecc8f0b6e16ac2dc859b27ea02cc28484bc94632dac33582230bea131451a86c8808300147e38e3d1f8243547ed923f0016191c3768f09008112f688b8187097a45ec88a8a3112aa256c9f989529463061c88b84bd22e627844c08a3106b14dae25e8708a6b309ec13f8e16a68b4f9435f52e7821e4f24849c16902d64d62786c70b0c16445272bd36b06c5323e02980b30d8614649f14bdd894a4e4a503c27904ea1642294c5290a5e1b8a25ec88114f20d644c840e584f609fc2c8405381661b0c0318a3b087a163c2dc805319ca1afa029c06300c21af48cc84c300a502ce05984bd0b6245fc2ac91170aa6156c35c80e5140e38c400c887f10ea219444285930c8e32cc4489220968716dc80f44bd816615642a9917f22e6156c35c86c3097a281c718805b00b2002c43f887510ca221433a8e2920f232cc2cd85b910ae1b5e5d6923e897b02cc2ad80e580c2018c02e83c9249102ce36180b301ca16c43b1865f08964f7c35586a304a244bc2a68547099a129490344099846248a1f5c95b184624b20decf0d225d039697380b31686018c030917f01ca16e42d586d70c760fac0de84091f3a0f249de4445834e165a204c409088906f6059806100c6424c97383eb22fe2d0c07285ab0c761b5c2db85b9057a0f2425e8bdd037a06441a984cd0876385a5eec2bd06b60d7410c8109098e111402444bd97ba323a1f5d12f07923c32072d2e721260af400480b31686018c030917f0d8616549ef81c7030206241e48363191e12f40728e57278215f2072c63b01ca0fac5ee84451f392f76586836522e6445c0c38709110e20d468287091112211c42d8bdca5d30eb44b840e58d86128422386e91fb215240728022a5cf503c8495277a7d6266289bc44720ad424e059919916864f727d5c9c3128a31944da4ec1906a15ac164878c990b26549f893449687502c2078669256e466489784c881671b0c05985b10ec650545a18009057a2c54003810f0dca1b8c25293b127c216540c4836106c60574197854d09d23e725a1c0b3282a16c43619403140e4f2258cc21d0c4217ba212c675084902ce76082bd01662c645a18aa900be043c33a83610312385a5a1c2bd0302060c8498e1696333b045a180b322fe16ac8b985b90b360af4004911706ca3eac554805f0cea10941d181870e12221c41a8c851f3a2c6427493cc990b34146424fab86ca3b045a185b722fe) (ReplayFast.packedGroup 6 0x38c4d98e4716f650c2071c2b70b362c9c43b885b0d8a145c2a98b05187a46640d582e305d2160419a808d0bee038c5958827183d52262dd898ea8bf0c2ca2f548790de1b42a3fc51728fe521636286730e8d520e35a851709d631728b5d16b128d51fe03e87550eb6145c3628b430ce640b48c48281240245cca3f896b138a25f415a94819c321ca2a3fd46b252e1234a3ec8f512c225cc4cc89950b3a047aa35d18928d651e415a947b92ba0c2c8c55479a8f238648bd5479a8f20db44bb8dfd12f551e64b28dfd12d151ae8c4896d056a51aaa3bd0051315379e6f3898aa8e351c44b254758b722102a39cb7f125531ce639899ca7cb47747054fe3800a3fac7f1800527ca104aa38cc651261506631886a69423071c5084203864e080a95bc40f0d661ad495b85f52832002411351e1881e19b43628559256e17d470285989f1f3abc8f08f8ea8df06240e6533983264ce281dc6c50cce48027e0c6c5114a199c2ac83bf0e8e3f04207940b256e40eaa36c30528bd51ae7db8da49b6b132c99684cd18661af461e84231cae36d41b14fdf932a3acc4c14e1d92c23f7c70e5469821e0efc1ae529f82124a7aa33c4d3185551961238228a8c706c419382e2a8c336dc34186811e761e5aa2fc2b120fd509e2ce9426a8bb3de44ca545b8aa61b140028007279216b480f545986ce2da46cc945784ca0d02a1cc2b52871515615a830b1e5944b636285bb225a1ae46049402a8a7168c49a545184721592a27c08d1e9551360e68592a897156c2c754498ab62762a0dcbef137e506c4d74bef9a2a2fbc4a054478ce238b47e3800724820c2c4368f79001551164c59443a88626326fcca970fd60db46fc4e1da31223d44ce8961132e25cc1b68a3f056a0c2c438886f167233243f589f50c0e18241a18e1d05e940962a99024a88716744c35441861625daa1fccfb274550f650481af00910da692187970efa0da41ea543b86d21df2a12c5ab284950e6185907e9a8334f46a0901ea86f16dc4af54358ab216e47bf51398c4644e470354338e522582956cb571d7e4ab28d0c99b132e26544ce86ef234135466a88976a86308fc1c4542f9d7e25daa16c1bf0b2550ae14b8942a5334a644b45429856a41faa13cac50d9550962a993e2a403154c2cc4a7d8e3e29f438d40df85620fe203ec07d01be145c3ad9200a8471b14579542180be018c362855927c5507e85385f4a83b1a6c13985ee8893112420252118392460e01082049a8319742d9859293cf0cc4076411391ca36a447040df8a2e01f4546849501be01ec76140df81be145c546807d1d72350422a84e713ce044c31d91831149044e02f866f2422044aa0dc5a1127d41b67c3906ca83301842078fe2a82f0ccc101411380be4a3c0895405a2a627344ab5211808a010c3229210a157171c85553fb860a0c4448b463b9a7a356206fc07d08aa139c28b8495151a3ae46a084c90c764fec67d80df00c2111c2a48405025a05fc06d8ec2a7f748c403e531b8d8a4c6a9f3c06108254f96022805902254f861df810f1dad291637785d7148a45ea9cac5530b5a4e529acc553174d4d1636285ad02194c5e2dd93f490d316744f7440990d21022976c9550b3a2542970c55b00b54b7e4a98955196a2562951c5bb04054a869518e2ca1073d348414dd183663742656c4f10c5632b294dc1ad04094a4615281ad04154a360128204a3ff155c0d4857ca3eb2a7c024872304a615f28b1c353147a1c8a10fc2bd000e087c8b1835aa0f30c9c8344ecb8e361c7c9408a7d98c23b2a043ce3b0e3d01f622a807d09ce145c54689e7114a058c8e4407d94fa1b1422a8517010e01f483c84e71a82043426450798cba41e2086c55327be33ec2bd9375274501f6043851714fa1b1403e845509ce2a346a084c91d4a4a6c3a5902d0e9e1d6c323867122e6372c94692a110ae21c408691f509164bb42a451f5a24e2c3436589bf12822eb44be5149a1621b3a83cd12d0d8a41e43a7512d8d8a018498b51279852276402c4fb7938216744d94c298ab60162043c4e7185230f436284550aa61afc28b8a7d0992132c043929b251a1d3c7db8058a11727044a18bad12fd3ede0c292d10846160261ec57301bd30a628b8c3d0d8a30a276fcb7912cd30f62738c3c9c8f44b44e04c3d80fa166c28b8a7d08aa13247528d41231245cc61e86471b9621c472389b9137e26c44e2896b12fa4b847d24e47a24e1b2a6e5d17323122a5c4218dcb22f6312452392909b9727044dd8fa5136530f63628c3c9a831d5496f4c3da5361d3a591c9711e3e24d253ec6c514fa197428b8b2294fb1b1422a8a7d0aa6372a53eca7d00fa174428b84e7151a272c08793e710d71b144358d41038e391a458c4c9139622c253ec517168611542738a8d0992272c087901f11631b144584a138aa63edc9a248b1a7be156c02e48a7937226c430089c48eaf168449a456f86fa0fe2290c1c921dd147e5638592896f232c53e8ebe80fb1b0403e849b0b6e0fa63ac86e280fb1b0422a83e90ab2199c25b851f0a4201f47e093591b2215bc2f744b78cce156436088a51ab2163c8a482811ea101f61f484551426199c2ac86c10a3e148425b8d411f82120403e805a87d31b0422a83e90aa616ac35f8757114e4c6c7f593e3010e165402f93e119c9229e28f852127c5)) (q (ReplayFast.packedGroup 6 0x1d544e289b90eb626fc2fd8729110e1bbc6c240e3801e1d544e2947f1c5a1d6c4df89b91866222442388870a2e0efc924810f0dde17ec4be86c520e21d3c32380e31c8e26c4633878d041a0abc1b140e39112216c2cd8bad128202c62dd898c801f003c56480e3021a003c05887012312259c15a807d132e1234480851712f241541d28a3f136e21c4442865d1999289e48c8f71128d1dc6276912f035e2822058c0b100fa51fc36289730a2e003c3a580e30e8e1974086848d0e0246247e3895d28d650a42a982fd139a07f42d78a831f36500c3b848858a2e37e2058d47f01c601f4007810d0162145c36287470cba12343809189061628fc513871190e23c844b440b18a2e1b143a3865d0e961c0403e84ab11ea25849a189991c3a058c0b3815d023e122c8ea85a320c649942a5893700424bf427680f101d60c9c058410d801e3d84a3f810d159221b236bc51721190436a3f80e3001e3d8428b807d0d8a2b243a3874b2686001400386470cba12340058885147e17ec438887710b61c4497c855327c6166c2d786d6801f038c007810d16e121b6002800710d92dc63ad807d132e25e44b389b71202123482a410d81c601f40078b7116ea25cc24686c505fa1d6c4bd807d12e6257438091890a2e273415a81fd28f216bc2a9810d1f36500c6548b2496eb01f44b9895d0e024624a144b71801e2dc4185875b00fa2664593929910e12dc6a3f80e3001e2dc428b931a96e30c2c2fd851700fa289c8ea848d12c24d0c4c1872902f6221c3f18ab511b224dc896873d056a35bc5ba80f5016a05b2513c5fb0e02462466486cf14460e041b6887110ee25844749039152e216c0a181bd0ef617ec3cb87870c96075673e8686837b184477f400f837a01f40078bf70ce21b143ad807d091a26644b9898306163acca2e400f837a1d6c03e80e328fe003c4cb8901136e25e49668a3f10e22a045138a3f10e22a0433885170d8a1d3c1d1887b0ee63ce403091a71c620754435c4df08c1075651f887b0ee6403c43789f516e1003e07181bd03aa01843ad886b09a613a4897853f0a6e003c17e90b11f660c2c0fe802112e1003e37787010d9e2d3c438808d152e2024383800f12f645cc1be912112a921ae0de8ce703fa51fc03091a700ba156c36294490b7621aa673d47f037a01848d3805d0ab6038c0ea86ef0ce2145c362874f07461d6c367887110de2a0454b89f519ce25ec57f8b39017636d4759898a9b6b2414380917322f61c1c4f0837f09be22743bf4ce7a8fe038c0ea86cf10e22a0454b8abf00c2469c02e855b0ce21b1419b8cb510123cd426f8ce71b6a3acc4b84db591da25dc4b892ad0b1e16ec4994ce783aa1b3c4388a971012137c5408cb51e6a21ec3b9886f13ea156c37786710a2e1b143a783a31446490c5b8c77d0f522dc25c0ce7d183d2dc69218aff017a02ec3cb8b6f82ea0f6a57fcaff05f11c4655f8b6e83ab19c4362875b00fa26644b98a3f10e22afc5b88fde837b1d6c03e80e328fe145c5c083bf021e075424591d502f648ac269912f037a4f8426882b7139a1c443778bf7891a265a388c701091a26644c18bf1268a26520eac07d01c61d6ca3f8b81077e043c5fb8517249230a4362874f0c8e36d44bc92cd147e21c443b8abf15022a5c42d81d51c8e16b44c441d592f21d6c4db89010e0245cc4d6859d1f12075476a8f3b0e22134c8978ce727c20adc4a94711821e1c0428b91f109961af4a34836519da1c442b282c309c2433a6dac07d0eb60efc0878bf70a2e492461486c50e9e191c6da8517077e4924614810f0eb625ec6198887156a20942cd859d1c8e25da6dac6ef0eb628fc4388a97108630cc6da84d3225e2ca49f082b712a936d608783bf0a2e36d4692ca47135d30ce0878517196a20241b284d328d21af42654bf7932e26644b986ef0bf60c2c664836506fa2fa44a64b818d8a1d6c03e9343000a001c7e3848d10da002c1858a3f0dde17ec4388cc910860d941be902f1702191c39e8bf6970300140038abf10da17ec69e859321ee166c69240e381c630cca3f8b80a11b44bc264929f09953d8628b83bf021e4d9c9d986b509d2132a5c0c07d133a145c3628ac90e963f6c1df8b8098674374275947f0a2e2b24846800517463d842668a331865437628b94830e9613ac0b1914d146647c2846c5171436520c27592c528fe4d9c9b091a7288d038e071875500fa26745c0c96d231250e44bf40e380fa1d544ce875b12fe51fc28b830b164e21c443b8abf10b6038c323873d0ce249247ed8c29021e2e048a78e478a2e1b143aa875b1b6a04340de84d097031d543ad859b170245cca44908a9703166c28b87551fb6043c9248c290d8a1d6c2d78c3d1b6a422c89781bd0bee2e04582908d0b01038e03e8755133a25fc1858b2710f61dcc43789f510e22a0494b86c50eb62704486947f0a2e1d3c1d183bf1e723f6c07186af05ea0bcc50f80bd037e209c4a190dd131d209e14b81c1192a0f6a071d47f0eaa1b1428b874f077e3f6c1d1807d133a25fc1858b2710e2038c3ef892b103a0ac44ac944b0a2e466402e88b10222026c88c84e927f1038ea3f87550d8a145c3a783bf1fb601f44ce897f06162c9c4388a81252e21ec3b983a31e722afc19b875b138226ec486859b28be2564a448943052e43b41ed836502de) (ReplayFast.packedGroup 6 0x260c1d693c700422db420380b51b8a03ac64b84ce90bb14240079157128a2644367886f15ca21746c3427f8a12003c13f8517942a26e213fc0b10a12003c4e686cd10e221bc43d8a8113ea1dcc13f8997120226f44bc81f9148a254c5b98f6f0c8e123461c81bf1e72209c2c985af127909fe4e686cd10de27d453c887710b621c45608a810a12003c2558837133e24444c0915712b60ac461c837b04fe17f42ff84e5185509fea30800f21aa191c4c885ad0b26072c13f40e388aa43fc278852b21c238ac1f29103187a04248fa40b18a12003c07180b1138626fc4db899912f61bd46218ae88163142400780b101c6142400785150a32325428b944317de2e1c6394517801e14240718c9514da319c284800f0a2e26f457c91328a2f142428b800f22ca260264ac9b1136a26b44bb8995106e310e185806580ca224a5c3c59b0b3a266c4dc89c71c5a17e441b86f50c9207244498891103a205c42182b1177217644ab8929041a0c9c0108fd51f4d29b6284800f14da26c44da834d135a25dc37a8c4294db14240078b8714da26e25c3c0e30a12003c5c38997120226f44bc92cd03f22914899864d091a21c4437887b150229e44fa8ae516e61dcc79c835909121abc05e82f30f16209c3dd4b878a1217e461988370dea19244498bf5106a0bf44e68565056e2e1a639c59d18cf271c6b9896a98870c2c5fa4c33801e459a57cca7b23492b2602993aa94db145c4e34a15938e255c41b89138dea4de2071c509001e038c8c78913142a2702489ce2b0a56244a50ac9c9142a2712489c4f11d95038e22a8509001e139c28a851901c6270c4df89b7138225ec18586f515d2224c55a86cf091612444c58ec308f2249c881891314d9038e284800f01c602c250ac9bb12fe3edc1858a1481c7139c22a80e32502021c38f92591e8e425c24c8a331cb1038e28c851509ce1154284800f21c214ac6e291031d86345c536944301c529b61ef8a6d212e165c391824b04aa0d6c55491ac81c745bc0718a45106e145c44989b112ee2ad469d4a45937225e4442cd3b0daf29ec82345178bf2375441b40e3a2de0d346f58649075a26e49668d3b10e221ec55f8773167502c64e489c5137625fc41b8fb700fb29ec69d400f80fa003c3ac8ac90a2e521480591bf1b723be452280e3148a003c6dc807d2016145c3ac948507823be405886d70d821d1c32383a3237e10cc8c493f322e62be435c84590dca1b8c17e84a1094a449c5868595037e2ed43948885110e1f8c82c4bb592362bfe15a8f2e95f301f4007900b0a2e46fc6dc8759290a3be45648fea948b003c28b93f30b6e262c03e800f237e402c28b843327e61b043ac87470c8e36e4a428ef901621b5c2cd85b90b5645cc2db8971110b433449a485598e6266236bc00f0a2e1d6403e8ac9201646fca1b80e30dad20ae250895e8daf01f4007900b0d82145c3ac874712ca4fcc32391bf12ce25a42fd943712ba32cc42b9471148a21041be916a8163003c6dc85170eb201f4a42900b1df21b043a38647159246fc21993f312fe382405880e39b2a154c99684a109d24f6489740b192da0ad44e0918922e626cc95486b110aa1f9c6328b7f131e250c64e892a801f003c05886d723c102c60078517079e1b1405840bf861224a2058c0e30eaa2be44b5897d138a1d6c4df800f056a0e9433388850fee3d044a087e11056145c4528ef90ab238b45bf8929016216440df81c71ede500c5268957057602fa058c0e3016120ae071875515f225ac4be89c50eb626fc00782b5074a19bc44287f71e8225042ac882a95f3038c007928f254122c63108d070d49038e00780e30a2e0f3a44ec1b30af90f3e3628bb481c7003c28b80e300c2018c33686d7256e0f041e748858de6221435c8e428daf103c336851714a2501a12fcf3b1daa106c57c40e3801e1d6c3aa807d01c6145c45286670ab20e8c12f8969138226644bd82b50616390c17dc871164d097e03e800f0eaa1d6c0718517114a0e8c36b85590ba61c9c255889d12ba25cc45882fd139a42c40fe830f05f6209443789f504be17dc30589770f9f16bc76642fb8ab22294362859b28424f8c4b88fe502ba128c675425f891a0ad437988ed104a4674438885b152e1fac7c78eaf037a1c243cf884d06ee1df43e78aff0d060a6412f825d05f52bfe15a865304d209b417dc3491c6a0bea458c2b50de64cf244ec517114a0e8c2ac86670d8a01f418588b10d5e0ad4158896111d212345938a2310e221bc59c8a81152e27d40de8aff0efe02ec44e48b191620c2c28b88a507462c9c5bac86f13ea4032458c30b0a2e22941d185590cce01f44b0947d1c8640ec3f08eb08daf25fc4ce896d06160ad4593886f13ea3f0c62140e38a2e4a3c7e0400f81c6003c56443ed8b3e319a086c14502363252007c6c501c619c4086944b01c61b1428b86710e9e3c2c007807d28fe466436b88b1008e14dc29d90f707da0ff44c6410d801e1d544e2875b137e26e42cd810d16ea221c41a8c3318cf17ec2b14b75801e25f43ad89bf12820a5c4dc8755138a2dd4619c9b10b5a26325bac59b0dde17ec2b18abf1cfa215c3454b718882307a086c00f0161038e007947f1c5a038c7b0896b056a43748c489c51372145c36287470cba25f44df836d0bf6386438440e3801e038c4b5800f12fa)))) (q (q (q (ReplayFast.packedGroup 6 0xd3c27d8d210e460f244f48cbd06b545ae003800522d521f62458007000a005400b82fd1f8e0c5c1918e3d1ee603bc05491c08d27122c8c444038b36122c0038005002a34f42c9840310fa1b0c371919d0d26101480f519d8d86166c00280070dc6465e3ac909288070014003848b0b36005480f9189091a100c005888f0b3a0f8c9205193947e3f1a8c4c007000a005480f84510b6610128b7c005000e4354691884f1f8e0f2457486ed0dee21fc888882e970b18b45c2516b87c6005424a85ad080545962d68592a29f125427d8e22a29b010c10e9050a28b1acc80dc62720352eee5dd8b2698f313e463c5119a6f22ba282dd05b1aa5413636185531b223f5e82685949fa7267c496898112de3c8e2478bc69e1f1adc8a24e898ef63a241d482b105f207048674a9b95361b3276fc8f9001e2442705cc3d25e5343630591969963125c7614a4d8e661cbc693818f0746191c2ac8c6b1a1629321b5c36b287531de80589aa9853163c51dc55b18524b849f746eb8d7211644ec93c88adb31dc4c042d5837e343203ac2b50109010636185b114a61d8c420804100ea197437282d505b62edc70582ab86c20d6c0b1843680eb163c2c9855b039a01d413a82550d4901062d886c30ec61b8c24b84a1091621043758dbd00823c8c35c86bb1e063b7c80582ab222e15b4323865f0cc232c472b8a3b0746059c02c808b011a3c3c4c28467100e29e489689909e1f267c64189931152299c8964cb1a60a481c17491191f0e1a3c0b285228adb164c0e68275050209ec658856c855716c432e82ab28993b7e36185b10ec6382c32e8a410e92164c28e82810781382e2d886c30ec61b8c250895f0d8616c43b186e3094236f44c886eb0dca0bf4701918f056a1ac43c687e71126458c0df85930a73191c7f540418b621b0c6de87630dca0bf4371849710821bac52980090572156c060858f0b2a197432f8fd3037e0104705914d0a3202cc1e1914f05d20d947eb8dd50a7203d476f8e039c063c3c9064edfa22e458c3f08a970fd64a544b28edf12d914e628c84cd0a7205b28b1cd5723b60be28a7d305015e04d40b6514d8b621b0c3b186e3092e116e00482b908b6447a697cd2f139144b62858736a24f26844d486011345448664182f8a2330ba4674838b2231382e70582e9072a384c88cc44f2711382e16e80af027a1c82020c65d0c8e16c436187630dc6125c2508a531e0617dc2ad82b900123ba4705836504ae0e7c02091171322263c655888114f2440e398872f21ff142c78ec3ad12e9294e2d886c30aa63c740d58dcf198a1a3437184a1092e294a86ec97f09ae25ca866cf0f1aad3c762d885530d864f2415d93711e3a3312386c36d0e19423641a87e30ac615ac0e982f8a0eb252c7cb895ea0e33e5c8c98f569fbb3b5c7ee835ca0ab13ec043503b95d20eb466d8892a01b26044ad8b3513913fae4f2920d0e613f7e833897b16da25527e0c6f50dee268a7b0c2bd28113bfe24f845724d53b2e822878c93b70bfc4ed40718c1a01c2758c71f0c56312a747c49726d539e60cc859f0c1639e272cc7d71ee2267a723c75f1c571c7438d8391189538761be8e8e9bf33e1c8564c058d8630126f7c34d25e937569ef84129b73119c4cf4db580922a7c6364bbb977633c2686c6470b250b1e55f8813152e2de4163881c9a0f154c2d6857a99cf1c6c214855090eb115c43a4ccd8b86126c83240f381560cac24f907501e532a6153827304ee0d6a64ec75f0e3a1c6c64bc4ff1c25203e51c880f09ea380c4c0832912b6267c196892d12de0d9c181480f8652256c361899f05620cb44c082fd13564dac4e4837d09ae203a64ac2b705ca3e7c0558255009131ce361920088f70df414b847b07a9319e1be83ad172608f444587d70fc61dcc1668def1e5530ce18a83ad17f62f5e3f1823c978b062c35b86bb0b292e1e2aa8dd90b0206cc0d5903d084201225a9cd2119ee04ec54f447588ea04bc72a89e924652b9e3b08f808163003c05889c9137627047db864912fe29b61d68bc51a7502c622a80b109e22c6c2648ae71316510c7529259091629b44c44ae789e2003c24a92311d2a33ec20f920f025e01ec0308063212e2d4c8b18bd694db29b44378a7910e2210c61986f50c9230447d283ad12ed29b67ca94410da5273679a82ce8a2f05240a382f485e326dc4cc89550dea51b213fc2f110c1038e10985da8163142400780b10aa609fc4e189bf136e27044bd86f501c62ba41858065133109fe05885530a12003c13f89c9138a445c4bf83590616224c55a8b27133a115436686cf0b36122c686898e84ff02c4284800f04fe319c536859b0aa6038c2d185150a32003c8c785090a2e46944498b87156a205c4b98fc7250e24cc4b88b270392008417e8ae713992e1e4498ab5075a0c2c36791d5091a0c2c44c877311221fac44987e30fae157c9a18961126e260c0e482b51aae0084a2c894d03620c9c1034a6d801e14245368c6695f3048c4134a6d8aa6038c2848517234a224c55a86cd148b1b2c50ac30b10bb12344b94517801e463c4cf8981287225ba13fc0b10aa6038c284800f26c214cc295852f0a4e145428c936f04fe145c2cd8509139a168c42e8a15112620dc4bc886d127a26248238647262d28564e6885d156a1b3c8ea87e3164e25cc9a1894d126e) (ReplayFast.packedGroup 6 0x435400788fb000e001400a8fdb1f8e00ec71683ff232621c454b86330de233241bf863b16721fcc38384db0efe1ecc00b8abf039e06742b54633802a3f6c11690d51a7a18048b5401790e21bc46c04015807638b400380050c7608b486a8fc7039e0ffc3f986330016326c365887710de216c4fa8865002a0c5c15880170e4617dc7b78dff187222ca395c2510551005e11690d5000e001400a8fc7007638b418b83ff0c66002c64d86cb10f61dcc43789f50c760d941ea83d7051e001c00282b11f8e00ec71683170c76073c3f98f6f0a2e22ca00ac3ff007638b400380050c66002c11690d519361b2c43d87730e56223c00a80171c7a21fc1b28e13082e2be47b98327015212640774af99f8e00ec7168007000a18ec3f9832307aa0f5c0b981710f2d21fe0038005045a43543958d21111d219600380050e5613ec4474633800e0014395888f045a43542af80151a7a1d4c3198b1320e62194627824f15f20812432c22d21aa001c002872b111e1d4c3198e3d05623f1c01d8e2d062e003c47d83ff211e213c37f8d6c8e5708b486a8007000a003c47d872b09ae21fc3aa84d3007638b41ff8c8d1c7a40d47818cf70e3e21b4005838f1c261bec4278637056a37f44324c8d807638b41ff8fc706161b3c4388a8108ce08b486a800f11f61cac26c8007000a1fcc26a863b1f8e00ec716830b07fe1b3c4388ac110f61dcc15883790efa1ea443789f524d2135c43f875509a602449418df507ad1cae01d8e2d1f8e0ffc395463b874608b486a800f000e001431d887f1aaa4b0471e8007000a32345538ca1022a04cc3f84d55845a435400788fb1a7a355437d916a8dab1b547154d5585623f1c01d8e2d062e0ffc6b6463ba58200ec71683ff232621c454b822d21aa003c1d1863b191a3d9c9e24c8d800e001471e902f1cae0454021838d191918ee116863b21a908b67e383ad045932fe285814e845b35f44368cbf1fb61bb4758886f14f22ad401d8e2d1f8e1c9c00380050fe634f46aa87330c8e14248498e3d1e12002c71486b50b260f242cd88a1045a20bc863d3d52489424e18b823c9afb3ac44378a791afa3c6478491309afb0eb47e34cbf8e4e0f247e383ad1d6221bc53c8f091afa32fa823c62925853c4e7e38007000a2d046ce884f0a1245349cf4cbf9f8e1c9c00380051a7a164c84986470cea1ad435b8b411b3a213c284850b197e4e7c4174f099d6221bc53c8d3d103216d443685930c8e3042758c03b1c5a3f1c1ff8a3e9c1709141024cdd99ba224a6ced0471f8d355601d8e2d07fe35548c94d7d8b76407a686c4510b9a101264dc03b1c5a34f42cd859d2482154c362859495f3173480f48198b6a30b236ac6db1d61100e40c84888077001c002840300163f1c6be90d50daa38f41d6803b10fe1d7c57c88650d8651d491f805710da328464e4af9800e001401d887f0ebe35f486a8fc70daa38f41d683ff26a223ec28588a11126205c4068f730656326c80f403b800e2be401d904d0b5600ee57c923f1afa43543768fc7075a001c00284030016219478486c31c5200ea57cc6d51c7a100c0038005002a0ca42dc90c68dab35f486a8fc7000e00143f98015002e1b543af8fdb15f20ac42e48c33011a3dcc19684a501dd2be66be90d50daa1d7c7ed86ed1f8e001c0028403001648fc1d68e370d8638a439846d59f8e3c4c91f8313000e0014201800b052e35f486a83ff0fe60eb415886c31c52367436a88fb0dee22842b78cad113202f43b98af88dab001400384031e263f1c91f86c31afa43540058e291b3a3dcc2529093075a1b5470593ad1a1a219236ac6d505a2213a789c6c3058635f486a8007000a100c0058015002e38a46ce8f73065a4ef4252914a9b3b0ac46be90d51f8e0eb41ff8007000a1fcc05d8c2318661f943f1887f1032224c4548c1113ca20bc436927d109d35f699587591afa407a656c8a90a1636720e8c45509e232b40e84403800e001400a8403203d38761588c3288071284201469389f600e21ffc3ff0d2644c21ffc3ff203d17261d682ff056238721ffc67707fe001c00285c91e26462436e9196a3130ffc2458d7c9e271b0c1ff45c987fe233c2e44d0d9a1a3f6a463cccd118d21f63f187f907b517261ff848b000e001400a888f091e407c7b985c9200a4bea2e4c3ff203e16dc1ff8007000a223c2478f73065a0054245901f209a3f622b7c50b1e25100e2e48eda87ff21f435a8007000a1a4c0058e2d0806122c00a8017091a12444478f7308aa23ec29e83ff21aa142c71486f70e5e224c55a86cd05fa0c1407780a91c7914f6053817d01d50ffe2458e2d000e0014349887d091a223c2488f73002a407c68c8403002e01248c483ff234e3f6c2b7853d01d515be04680a91c7a0c14158856f1f8d469e69084fb04ae33da8c4c007000a002c00a80171a7a0f8c238886501de0bf47bc916b9ab221b268cc44d1a3121f6716887d000e0014349800b0916407c2468491111e3dcc8c4916b1c794626003800524c2470c05484d309f623ec23f8fdb0de20f8c5f88864a2d73f1c71684911ee6001c002848d111e407c43e86930016100c2458015002e0ac4366887110f62a5c3b9916b10ca4624075816f233a3f6c86d89e3075a1bc486a800f105d467627d847ca313023405383f90ade0d941b3887f109e)) (q (ReplayFast.packedGroup 6 0x7a400281c91031150e245848d0922267c496904b243907a64c085b500c60f240f4849113224c2c49641e98c422d1c30d85f70d6e1ad418589c90d9e21c454b90470e5244ac4b789ab208a3324383836509ae0d744cf812f097500664c0830b0ec227242da86a10d360a9415180190a7e150c0f4804902f205f409b812d079224b405d8df510de27d46de88ff0d6e0d744b741e9854a260418586550ab2011462889ab03de1ad42f6841f03d211e4367899f080321c40f8c4d7142d07be2da8dbc8033006440c41e98916123423c899e80330a9432a8559003201242da81f10bda107c0f44019854a16d432a8559003201842f6881903e236f435a90331ed607a6200899080330a8c144898106162724002801912de2adc0df907d13210066151800519c641144d583c9008a27244c085b50caa15646358dbd0bda1ad435b8439103200640f781e9020a3e7c6e78f8d1fba256c2a484bb0916267c26b8b5081d316d432a89c7205e0a2415282a313020c2c7bd804901d200141e4844b0d4617dc30e89c920b625bc84f900d10e221ec54b8773218e153428a9045103227840f781e91f3e256a863c98102de05f4865920707ba2fa49ce500d9bea40340be892ca13f272409c904715324032074c0e91031411e269912f208a1c1a806c6cf164e122c4cf904b0aa13dee30f844f0d4503a681782a50b6a19542ac81ef03d207c4074861d189617bc2f686a30e42381420e909681d3271c1448981061606fc823865513922adc4b78a3f10e221bc56089f5213e187c5a3869d02f203a40bc838d1ef64934661854c81d3256c80688f3011a02d405d80e91259427e03086550ab217b4351841d1b7a1ad48198410a08f1954823901f0d45411e2458b470d3a05e42a7855102d2412c09e80e923a92ade6a98ab7219940be2da86550d56407e22889909fc727dc3684fdb894a35fa7e3c6610cbe00127c5c54d0a9611442544f7399721e2a20cc419183d37962ac8de49ee32b1424789229ecf26842cf89389e4726cc2cf89429e2726542ce89989e13460ca0b4a899512348a76dcbd311413ac605580489a1b128c0108d0c9ce306040e64e6b8152391624c919c9c7b405c4374e319142299c4544e2f82f61522716c6f90dfe260400789749c530c9c2e390791f361adc15d93c89bff1cbc1378732999b16c42dc82d0983b38ac54f850107261c7a526c50b11762932534c5c3118e0f8c6668a691f16101c29d8e6b09061ae460e4df589221b3a6cec71b0af635f62158af69aab19ec1ee4d418ebe374c3af8ca106ca1b547b887d313ea257c5bf897099431c7c2808dc0993317cc2f7843b082132362f886a90896104257cccf70be213fc2084ac592ee4d2c4b2488f9e161d2421e874a90ff10b423c47f38ebe1fca417cdbf0905165e23c847d085a165a3f9c38f0e3e20bc3f9800f10db13c427a482f871e1c7438f842f02660adc004882f1b820124767807b20dd20be021813d1b2d1fce1c7871d0e3e10bc09982b71c8a092c627804927ca04f40c18d9687ff0adc1c783fe8c774ac41e443ffa13e3e9a12fc97b106e39c2099c2b7071e1c7438f8a6b153e18e409991dd0356443a0e8c95f123a3c8c4c14015930e17e44c4400b99322652002c00524820054a2d90d4800b001c0028d3d002a43546ac886d03a2002c64d803b1c5a18ec1ff8ac50da1074600a8d4121a900563938015247e00ec71683ff000e00143f981d11fb61bb48c9886f156a29e47e38321075a488411e873304be191c71e85090a1620bc43f886d1c623b4c1e486b5218d21fe01d8e2d07fe07447ed919310de29e43768d3d15f23f1a427c5a123f10dc626f860718410d3e0de877c84bf0014003884f007638b41ff81d11fb6464c43789f514f221c454b86ed002a48fc3f98d3d0e621ccc32385090b26142c288882f04be38f41a78ed30d6a3f8c2e9830f056a32e450f8787153a3dcc7c791c3111d0d3e00386b90ab23f8a12fc005000e213c01d8e2d03a23f6c00a82c305a216a471741d19f8e1c9c00a923f007638b40038005064221fc4378a79075a32342ac81d12482188c12f86471da617bc1e486b7114220bc89c904722223d3212fc1d1248232342ac803b1c5a005491f832110fe21bc53c8007000a48845a086f7109e20bc8b69139036a13ac1c88e5083a332340028007075a00ec7168015247e0c8443f887b0ee621bc53c887710b621c454083ff0fe616840e8888f069e488437b882f1e72328432a800b175a3af412f824306e132862ac80051e261ad4769434f800e00140e8888f203e00ec7168c8d0ab234f41d68015247e0c8443f887b0ee621bc4fa8a7910e22a0439383ff0fe6191c2c98ed3079216cc35b800b11423ce4417904722de4444288884f219a2dfc41341d18abe32342ac80051a7a001c1d6803b1c5a005491f832110fe21bc53c8727069e0744323859311420f24417904709e245bc888850922a10746646803b1c5a005491f832110fe21bc53c8007000a48845a08d9d0dee213c28481d1105d323669e803b1c5a005491f832110fe21bc53c886d0dea2be691086470c92164c89885b3203d21fe01d8e2d07fe1b3a432c4951db518ee00a923f00760c3c716422d8eaa33dc64b871c802b34f411690d5002a4904319c6c5002f16bc1e240159f8e00ec716830b045a) (ReplayFast.packedGroup 6 0x34c458189ba84530d8492e82289fe73f044de86fb13553e161588c678626319a7b9c2b1075a42ca1b7c36f13c532364a489551ffe254209cc139190b05748314139a0c604e40bf4b038df626a2550c66d0cde0012520c55721e51d76993930f129110d60a684348d3b09241278c8c829b16c40a64529962613ec931919c829b1d7436186e3094a1d7436186e5278642a40a6832e885725d41d38962829b1b0c0a64427811601620fbcfc7160600120a6c42714aa1d749e1871f1f0a14a430e918f0dc61b9417e931d21523fb409b836503ee2f6c24b8aa1231e380c5da8fed0bee321451386b10f0a1f9c51083eb0ad6064c3c687ed06820d0c35887e70ff2073c6ab82f5037e053421582890d3a0f4c2a6806b0a123fcc7b98a7321751a3e22b944900b114a63ae93c3084e295438f81370a521a3c52045298d9214a461d4a27944e25825dacbb512b94f0e21386350c3a07dc55e427584ea164a946c74902d61d1a6cec96f0566256a61bcb4b1fad14d685789670dfe268a213c6c3084d10ae9eb928c884f1d7438d871d027e1b8c27f8049049e14d435641f78eba16f431693c31b3a1acc372871b0e3a04fc12780490856109c61b81f72711367631685bd0eba36726becd7d0e354f0e31685bd0eba1ab49e18b1715ed2f1e2858bc6a78718b42de875d0d5a1acc37185350e354b6614182750d490ffe15b838f1e960d8403d812f07fd3ffe37a859f0bf24b6209cd063008a04e47ff53778b7e4dda9dec93d0c0224ea0a3c14709114e7e2858e6ea73b262c4c48e771e31485e27d92169faf3f5c2c751cb864e472a082c10500b14de64018442a6e3191c5025249872e49229b7d03519423e1c64e5367817632b278ac553065206c43e7820b04a206c478a53238aae4c8a04dc09b00b14d8698f93df1ed54d462a981b10f9e2a7c38a91ca9a3b2d2c68e4a0d8aa628329a5c2a70d4d47468e886d2a6934d241ca8397153e427a9a4c75526854d163b08c4b27121c842278e12a13f312c67b4b878572427a099c2bb013e0ba2000c1330c4640d45358001027e2e1a9a1c71d0e3e18e4625533d813e0162996c63911391b2628d86c8a65716dc4c1531b8656129460d52e58aa6335a6c7c6b30d6e4dc21f4c6c107d11b2628e8004831b1b2492e818d057d2b562ad859486330c644c8887589364f4a18cc96f0aaa1ad422a88751aea0c649f581a5125a381c2be89c90bee0dcc98d88870fc62dfc4c0431992de11546ba86b505661554161894515aa27241b992e50bee363c2bf81932636221c3eb82cd05fa0c64374849f12594c6e38489c8a5cb15542bd857d263e230421dcf6b087617ba56ac5550c46381c2bd931f11823dac21d8ad491e71b0c2e989b511e6196c22a887525ca4c6c9a489c8a6371b0c32d845510ea4b944d582fd0de2369a972c2250aaa15ec9548f6b1f95369e4c0837d0bee186c6ec89c313c2222c3b98da70746163409880e691e71b0c17e89b527d624b432d89810aaa1af422a8875044a069405d8e070afa06444e490450bee06fc1be93c311e5196e72e8adf057f0afc02c458b80124b942c5857c8cb3196432d8004a5fb1d7c38d434f8ff2221c807882d069d4bee184860b091e224c44888350fc6205c54b80b9105a06f491c877d13be3a242b552f9924e4bd605d848f1c614b864a7894912b6253428584d71ff94b166878c1312e94b0e15b83609aaf0ad47718d56a5831e2444352ad8e622bbc00852a98d724a862f7843b0be54a7e2f785f50846104294cc7470e9230fc94ac16b000928661be8a18a51f1ae47ce82dd08fa10ac23f5281814e04fc23e527d893e0cac05480ee8b9f173c3af84a1178149ae1b0835b02c60f22932c2b1075a021292fc2bd249b2d2c88f524998c21c72920c3bf077a001291fc6c10e8e1d2c14283bf0ce20012919c497218a11f4915c0a100b1272e4e58058a41b408c904cacd1bb547e62a98b070afa10b47cc50ab844a497a705c45700b21ae41f190aa834306847059208a3e312444934287800a072c853866b050d47862ad81cb1a8616428d6d1f7131938e68ca91ad23c2115c02c81ab131a16b471c51e1a35a465424590e7131946b68d685ad23ed431682590c4a35b465424591ad21ce47da8eac57d0af606cc1f28048a38302ac27e847ca35b115c02c91f7035638e28cbc92d0c9224928c9c9270926266225ec4bd000910962a985ad084906de12a81b69f1b16bc7c64b2d8d7a2cb2806d00d13412ade2ac8ab6a3131c1c4e4516f9a121c228b5cacd08d145460b48fb2a2971adc1715131838e064286ac669219b19ac00241ed8b1e07b42cc50c788b2016284fc2bb00b1411e1888926a05f2ee4491501f9ab61cba806c59d1349324e7ca8c930d9d3e362a990689e6724b44cf831101762eea671c6bb05720aec799405b8c9226fa02cc05900b50176438886f157e29e48d2918c80b7017402d800498a347dc3654ab78bba163a0f4c6b71b7903a620e85ec803316d432a89c701d200640f4861f089e1a9a0f4c5b503d236f250bd0cd0d433a1439441e9a03e1ad44e380e90ec200644c0830b139216d432a86a70bee2d1c31085430d9e21c454b90470e5225bc0f4810102f24f443678871152e27244d5904519922784383836512b6135c0a080ab133d07a60748761138e006432a85b50d4e))) (q (q (ReplayFast.packedGroup 6 0x145400282231d2a13042ee82bf031a2ebc8848365158e345c4e189c712b6468c78d8059011602d40618bbb1dd6267a78dd1750326069462985a31289345e05985190a2a37640848627225e001474a82bf044615542ee8baf158e06341b291090982121c311861b0a12345c4e08959138a25fc8a98eff011601648ba8193034a50ac7b94eff816a030c5dd899d1dd712647614e959a6e461c2674de7857e0d7269bc0e721a6294268bc5f70bc60afc1b1836107460d949dd4ad989a62ef21fdcd1700b102ce6ec810915b242ac09f84cd081e177426586b5001e188c30d8627235202cc3128765026e155469b854b08a60fec2c74ad99bb2042415f89cb15b201647c3813d08b25002243cdd90212189c3128f9d1bce42ac2f18487218e1342243cdd9021218947ce82b724ba330c24380049bcf155480e924e890f155400784870c4a4a749224ad9a3322b62088c11100b12ef62468bbc857f0af415f4c7d98fa00125ffc5a116b52fb686c90f697cb199ca1140f381e6270a5ebc54b0aa2146c229415b93821bc482080f3801e2692062c0a90656127c01380f317ca49f40ad8bd7018a3c6c15d83e51dd64c1c1734bd7a4fa0cac24f8be502b63bfc0624b9b860e2fb2510cbd71edd274e18382b120ad141638f85051b81204637b911881df379c077907489eb12149dd43d997362202077ce0113861bb41ec80ef131613d416189d30fc61b0c9ad906721ae3f7c242873289eb40144aa43d998660f64013917912aa4c6c78d43d9986638044bd89c3200a25548338e9481df288440588071bce38044e180c7094a1d7c4e0904101de26644e9931b113e24fc1ec84f5134a142c26b8b9a87b3202c443897b135e48e441688110ee6201c53c890512d24abc1d3836d1cde137c288877b0efa1e1c3d4828b02ea0f624e9c99912f6221c70089c312aa27841be85f71e22269427a90c912d234442ac8bfe81df379c3af89c1094a03bc8bc895481df30cc510880715ca38044e186c3200a0cac4e980a9004e269407780b5115128867c882c31c02270c361897b144226bc2d59071133243244d284a526d627048338ddea19338044e186c309ea2f7491750718b5625ec1618e0113861b0c24f8c3320ce4dac4e08e95a1ae432445089a4944341c4700899922f227044bd8c33127e270c158906714420d9474a808513493a5624f843309e23a54053926e94430ac418981991f7242cc3ec87d3144227d47b781d70ad145e64bd8c331c02270c16186ed2192269428590d715d1432624f8e0113862414761808d0b9141c66f3846120e241d63af89c0a0e311741618e011386135c4d284a509ea3034917505783323d6a700c7591bcd37a6158819910c24e926cfc2b11c0131c63618d9518e216ac2a98de9093e41346cf859497db0df41588bec9f2351dc4aa4ad195a20b327adc23d06fa33425f5cbeb16513b760b593e28147028c02c4c5f815e125c62f4ed39f8e164a671c949075a256a62fc0af113e30cc65892f309ce49e2619c49f181b0cb451c40af815e275619684a51471210603093aa815f02bc00784f5086642a44208fed13aa25cc47a899d133e247c619894c93ab27544a4895b128e47bc48b49d59c0627544b7892d1dba27224eacfed13aa30344b988f51866247a606cc0d16aa2472606d30f176921064208a3b894235fa4eac9d51255210605785b9001e13d421990a914762104250880e908345cc60689d51082317a4eac96d23de25fa420cfed13aa21040488deb062a41c2606c927181a24aa51dc43322e602bc00784f52152263c4ea8c5f147630344934c5f92e6267c4b09277074e4ab2606c92d232e24647fc891a947702444b8831520e927564a48e1512b63fe44a348419c064ab49ae40af8b721b0c0078041108230345648841015e003c62f84cd21922752057c5b90d86003c51d8045015e275262fc841001e4c144eac0410d86338c4ea48418652227c36185b91082003c27a843308b20aec29585372592132a219c4eb029a317c361800f09ea10cc3af84a51b2a2bd453e4d3fa6463f5a219c75f08652cf659e897a913f1b0c7c844338d861c6c21985ab0aa64a9c96e8a9f0dca375444f832e88671c6c38f8257029a317c361800f09ea29f431f9475085a10a482b814d18be003c21984f508b21c6c38f82572666133c07a8c5d0a120d947e991a511221fac631895e967b270c4b491ef124d10ce62f8b3d0b563034361800f09ea34fc02984329a7f003c0a68b3d0b561b0c968489f8b561b0c44f9403099e04c43af8d3e967b053462f800f09ea2cf43af8a7c981b156c02c4b3d829a2d9c59e49d593aa01625b3c04518c248f259ec05918be02bc7ad800f09ea303488f90a300921b0c2ad90a916ce166c64e875f243e17dc21485090a2a146473280051da6122c7018fd322f2191c5628193167a1cda5b3c14d18be003c27a86c30ab64fdc030805316cd275619489d4a5a301642ad93aa9eb74bf40a686c3084628ec2d5863f04ae3d6a51dd2d114763752931c13b04a60b841cc4c5f9e621d7c62f409d813a016281dc509207543ce4bc86f5130142a6854800f231e445c798c75f10db003c436900b275a1c7c24f90971e624ea2854c5351fe62c0c3a8923f215242ee50786c8980b0cb460250a98a6a3fcc5818751247e418e1de86c89607) (ReplayFast.packedGroup 6 0x4d244a38f4911b119964ae896b0642462a2e6c96b12ba1d542438f0308a2251c8a98fed14361b243328aeb12ca17344988bff1bd212341b28d2112c117362e68c3a95d716fc6d549ef8eaa1ace6e9895e890f15042438535a0ea14d22a0c96d0116003c68444878a8225bc7f3854112de1d54007848713de312c27f8aeb12ca155453586b3049219b45b04aeb93de134c27d896112ba15044b787550e32251c17f869d12d2275c43886af15820dec43d877310de27d455f8aeb179e312c11788e9091a30e463a877b0efa1ea40ba93690f0d27be2a0896f090e33da2a0c4870e02356c27592fd12d627bc3b084750a82251c57c89650aaa282c89c4af99ab613ac24392fd12d627bc3b0847512c22bac7a38c2a8a8325844ae86f7062e15024f7c4871ab613ac38d44878bee188c4b2848712d62bac8d2861d13de25a2243c95d13d2188c4b2861d12d217dc3af8ca10e320d9409d894715f2121c4b78e031ab63c5c658893112c23504602891895f3257457c83c28d67003c684896d0d3a257435985f70c462be60078d0912da25944b48719128e2be47f3d1bf12d52be617f8aeb13dd1ace650800f0e36427c280824915f2414435990de8d3b003c30e86570072312c27f869d19413d1e7a38aeb232248da7a3caeb0abe1c0447486af091a20944388abf224615a42b1824109ca1bdc4b791871fce257c4e6c5bb17c915064b6848d164e21c45408ac10a822afc47486af12c6003c275918f139a25945758c751e8e13940cd8c809e8f123459388710d5e003c8c78ac109d627344b28aeb166131d691b8b3095d7166c2ce896912be1d8430e8aea939b155489c8c751ca115063578093139911d637c89690e4e463c6ad91610d5e115427891a90e461c6c23a85410aaa44e41f292cb24c614ac8ce454189e21c8c1b2871b12ba11544b2859d239a44a47a3840d062e15028e6c4f108aa12ec8ce852b25753d1e046912907f210342a0d23d128d11d627884551e8e496487084990a8211d426551a992ba17dc00389e912ca49c42ce8919064627ba8d2c30b12b9468e1318786a3332e1c17451879b4a1d5438c517f835e312a6a2cd4503560452047c08f169d45e626f8bbca21320b41b8877b114642dc39850d78c1e066c4f94c5987623162864c64d075e1cc2840c31713ae2a644f150779e6a420283ac00f231d41c6364874aa0af1b142da865d1a02223c946851ea0831ef40e150339bb2475280ed19d014e2a7c86291ff01393e4624c809d08f93dce404888114f222ea7b6c1150d7d3d8e357814e904f0c1c4134dc79bba371a510c2ff1441178637a85e09e8b0ac49d8447589e211d2799c115246511ee189847a985304546144e5f856a397a50cc3151431203e007880e8e1b1bcc386427984f2507251ac10b14692d4e86391cc8aeb0ae42ba4ae789f62b9a22bc4fb16a503fe8bf921e80b303fc02c410b8216016204cc09900b10226044805880ff01fc02c411588ae016203dc07b00b1002600481149e3724e477fc4d7126d3bae47b8e9506da258c26b89609d2b43744ba4d339c163d8a286c50d017a33c25f5c9ab133e260426b82b105fe2faa0c6c8f30319345e962894e90eb171470588749a27253c16889629a1704dc09690aa8fcb03bc4934403935226748f5892b0fca02ec247850b0805338615f86be9767135c5d944c389862722060c9051382270c0778955124e419c4bd93091331020e04180c098e705f45eb4c2989fa48ca5e2c50903a12c8e689891b061a24ca337cb2312bd15d60d58190890f1d643608d770e9219bc3644459928624dc8118938826704cc4e142bb9a160162110c2b70aaa08940d5858d22ee49aa099c99925f22692083cf7f18f902860838058813f3e6c99e82e481174d3468d896c800f15540458007081e178c2ee809f000e177420783190c4e44bc0078dd90c4a188c30d855502f2146481986b50b1e16b422987650a99001e0458627225e02cc2aa80a1026617d470280070a2a4adc2cc4007800e48a49004133811619a495c80068143088489e409f800e072c90085930d6e15d40c8408b8c4e44bc6ec8555013e1154938912b00b2041c05084cf151a3d148198c3d27c634d435b808a813f0164313912f08b244ac6ec810709960c6400784cf0bba1424311861b016618942fb8555090e166c42585751852027c4e289c712d63fbc4be409f801e142408384590d9a21c44378a9714f22b9463982bb013e04cc04583651c062f12639d1b723ae346c3848bb906ca31cc0be8ce098e734cc7994c298c36003c05982fd1852357c8dc4c2985764762243c107225e11642658519000a003c28493e30d6e121c04f808b018605f483c81411c060d9461481fd178930a64e293bb138d2f1628c8509001e3bfc68d93bb22ae3322243c593039246e48eb8d5f091a2c9c5dd8871016a2a046eb808a8633189c8978dd90aaa0c6422c8107099644ac28c86c30b564f8a18cc059063202cc6ec855502061b0c2d58bc50d7e131c2438669216a165218cc627225e155418c86b50b5631cc26685dd185131ce28c85150982121e01d90a722790c66313912f099e44ac81985dd000a072c639418d8632256a059c6271bb2042424380b32016115483b9271196248cc0508f6d215502ce0598509090e3764084800f0c4e186c2aa912f0a32)) (q (ReplayFast.packedGroup 6 0x1aec2ad85850a3e1d1ca4286471df23f9442a8427011a119c40389f50dc22e2c49146e1a2e62c34543451f8a3a1d1428f45858d8216145e2874688b71b043ac84972216323c8d4947519ca1b8469f87590d8246a4a3a8497001e2e1c22d8a4900fe234a672cf0b0d82003c9f1805f0b2a3f5c672924c9a7f46a425084970eb21b042d585531a7d46a664791bf22160e8c25291a91fda42a43ae8f2ea3531284252891c962f2c5c2295191931232d44c5518f9b42018c02f93e29b4336842ca4d3fa8ea34fa885c7592215461e49080911325442e50786c91aed40263ac8fb59ba6252a647c759247e323c3644ef7a0162534811894e9a230b444a4488d975a223479f4cbb81520c9c94890c297630ec49cd4a599f6a1c2a3dbd04b1f0116c622890088b0f137465d42c19762296438082c1114e1edc62f93bd1a22161c32e8d2f0b6238dc8c74a598f6e1c0468885870cba34bc32382c1114e27942a08b9b20151ede380912717621c0468885870cba34bc32382c1114e42a41d6873111222a5c2d8918f06fa38dc7888a59277a464461991868b631c0468882c10082229a2c3cd110e020b0445387630e020b044538d110b6217dc8eb42c18e0234445d882c11a5e19743629015243e0e946888701058234bc32e86c5202a487c15a800f16063bdc2fb8d1117621d6c380800f1606449c2c39015243e0c2c900924304861df43d487b70b361b34438886f152e27d4844870511fe0f5c05d9282a02b1d6c61f8ca98d921d1a3dbcd110eb617dc35286a30512112c6a99299243d161e1858b390702137469d870b0b36222c352877320290b065d88701061634442fb86ed22160b0459c8a3f1a76166c2c384510f6e461c24691910ffa191c353828902461fe43fa87e314f22ba44508485224e2db48e1918e8ffb0e0467e88e3113204943fe47b79762442c18586ed05822ce46fa42c1a2162ec418582c11126226455a87731a76166c2c387b71bea013c6888bb10616490c90082430efa1ea48c3817507b60a2c98593bc8f6f34448d481431f8e2ec4885830b058222643b992432402090c3be87a90ef61edc4498ab51a76166c3f185f708a21a9c1448dab07b6354c1ea92830a2e487c1b28815055e06fc0e1907d039e00141508ca8a35348048d442c1a4020b04025804d23510b068858bb1061648cc51f82c110f61dcc121523397621bb49009233221633f45d8870104da28848c7848d092222848c891872386449a160d20117621df43d4910b19fa0c2c51f886f10f627d43b99245009e09b4131881505820f6a922cbb10dda4804919cc592351475e8eb86a2a453135c598521f92ce18044b252018c2a181c4d651db94f63cfa8eccfc70a3d475e68884510b0d47367e386a6a35346944d68617271946963048601271522be28888aea323265c30089948b0f161c4c4518fa70e25428c3c9250c02248a8b0c6c90e9944e62468a3ea2531ad497846938ec21a4a0bbc26b02ed41d64a3854112d63fb418283f8a0730c1415883ba996f0ac41828385196e2a6a7f3c3ad2125350624c8482971f143c1d8873296c30df47884ad18a8246944b54a6188861a2a498c491199120ae3af8dd28d671d646e94541a86e15043ac86b28a832b444b089311232123c8ed8d41105615044b6895d061225a4530896f1c06225c5b0482b8d8620ac9b549319262251c802895e92631b0c498896d13b712949b549319a8225a453087010a8224c44b28fe112ba278c4ed8ec1110d24c6380854105862b444b08a61168a1c2c443880b171e257436193931fce24c26a0c82b1afd2e6e24b8d7e95a325745cd89191a82251c4748ad10b7240e44b6849707d238744b74b9b98662b464988d41128e29847f6830112be257481c896d0a822e6c9cc8b4512ca02345688adb83262b6a81cc95f0ebe2a527f3c48714c223a45cd8f8512ca25bc3ac8d949e8f40140624f17892e0b7c0d985792096120a6fcc57d23aa06cc0d58c289b570eac0b883da94c329844b088e90d661d7c3ac896d12de380c4ae8dab128e172417f808d047a32c43f1896316da22848ed8e37186624c26d5ca6112c2350624b889f12621acc3ac896f12ba380c3af896d1afe25a424386c311d2257c534896500ae3a0c4b38a4d12c6301622a8ec3179f347c05141b5830206d2530c6c311d2121c530804112d2257c2db900509424dac1f48919113e25b45918e0312de25748ed8b6111264bec3f1896525ca458a5b0c95d0d8623a462c90c91fd6277c32388b7069d1e761a789de81ab119c3ce80d495f3129457a4a61a86e257c4ae86c309424dac4b6848709ae258c007896f128e23a47018fed261916f62de8a6095ef14146fc903493df4c7c9b64665893e1ba22e6c75512ba27bc4af85cd0cca1b2457c8441088e113481c8b6126921b142d685530e963fb457b815d0c72312c38f854b26820d9424a915e96c31b244b589690eaa259c4b2859d0bf21b143a3864706163b5257cc66513de257c2e68af928f625aa57cc6c90eaa1b142d685530e960f040ae854d0a0213fc575ca9f15ed19963aa948500be018c4f7896b12ba259c4af85cd12d21d54332893115d625942fc8a0f07461d143a18ac704ee0c2c81f81930b761f7c8c1891895d724c43aa8a0f0e8a1d0c290466593de25ac4ae895f0b9a25a424383210cca) (ReplayFast.packedGroup 6 0x1b0c6bf84970dd211ec70a8cb105ae27cc533ce73151927ce658920f25e511ee0c787e5120a38720c7d0a90c9238044dd818f08f649dc619849f127a30546f5836f177e37b223dc6491c0226ec22e8a67031e27cc60a82c3245a402c6cf84d7127a42a46f581f908f5305636187271afe4c4c70a4bbf831e37ac3248e011376240436187270c8e154c98d8c071c2a06fc0fc8a2094cf063c1968a3913e7063c25386d8831f19244f9818f127a227c2508da28763316453380b8831f19246f58727232e0c7c1d892771c0226ec480864d215207e45df87e3182a1fdc3fa8a9714f220b40de818f1b0a3bd49c64d858a1e02dc4d18d9313e130563248deb0c9a38044dd8727232e0ec493b81f9063e0a5c6d58f411d22403c2a0938d2016184426f8d9f0a163ff25dfc31f052e1fe41a78dab13bd27ce1d892770c921c9c8cb8e011376193470a89f309ae268c805854124aa37ac1598091062a2bf47cb8ac10fee3a4a4f9c3b124ee1c9c8cb8e150122192470089bb22d638321d8c6490e4e465c70089bb12021b0c6bf90a9092e37ac37482fd076227cc70a8e0d11161dcc1d685c9182a032486d49f3876235fc3618649092e1ba470089bb0e4e42a4194893d13e6154c9e6834c93e735fc36186491bd6125c3748329127a0a5c0fc83b105fa1c9c8cb8e011376191c8548591037e27cc8b9834d0e0e167c443888b0f821f8c3b98bbf05f2032c1ed49f3892e29a436c43b19afe1b0c32484970dd20bf46f5845d0e4e465c70089bb0c9a42a41d8832903f224f414b8eb90fee1fd454b8a79031e14244f98ed11b0a3bd61bf861319553b4608c8381195645ec2fb855323a936164808d8509c527ce30884db1956268c4f98c489d73403c1ea8e911b564e3462484db056e268c5468cb11ce7156c05143b189a635fc3618649092e1ba417e8deb0e4e465c70089bb0c9a3854739888b0ee63ae46cf84db076213749c683ad201d0ec61d8817121b53ae6979927919613a4e33d86110c2635547488171271939ce3248e0113760df432390a91b2245ea700c6491056262206ec4970ebe1b9c27d905503c6037421a4d9f934a19244d14d8d931624d44c380151b3e252a6bfc5b713120f1c2db93e91afd36165c7938c9aff16dc4c84d778ebe1b5269fc5ab1b19347e32a85ee99cb4cf42134c8f8abe1b1c00c8d46944b289492e84cb099e10e40024a25821e2892642c6f50c923e925e2c6bd08f12f0e5c78786954b2e2c0d98aa5170e0b925c5cb8705cd2a3680586c322352a1e0738c6b2816043c8664a3f8e4e22842858e0326ae0d6212fca7f1126260451f89750a161bdc79f88a11a4e191c1d182b71afe25ec12f83591ce631ac5d780e5039928fe4c08a3f1afe03fa51fc8931a46150415b900b08aa2924020825e81ff26044bd86c311da142428880ff12fe1bb44f9895d147e221c44983b50f0e3e3c4b984551fd637ac2ac8d1f057528fe28489f312ba03fc4bf86ed1b0927ce15b900b19621154546911f00f511de627839508ed21562ab80a288ef313c0d99199189e11dc96a80a28eb3183c4f9474590aa255c48b8949270224bc3a28a3f150e25643ac886f15ca21dc42d8491017633d445688a90a12256c3628b8b07461d2c452874f0eb6254c3238955052e168c8e24b8b96fe02ec43d877310e2210c37888e505f22ce423581bf038235643c789df12a61f243be8ed10c0e176a543ca3f0e8a21544ab89171292124405d8b7f128e19cc4ad8ce31c6119ce3628755081219c43398a5b8d924d940024a3f90aa255c48b87e710f625242488a3e8e8b21544ab891712924e04497894f0e8a1f9c43d8073179625444a68eb912951d1648b80bb12ae003c4ad87450c8e252467188e517f60be435781bf04da1d64438886f10f62afc53c877318b61e1c2c9859b129616cc2d6895512a20a5c2b1812300e12156197885493e3402c2a0485592961b0c2db84a10dd11d163938ce30e8a1cc44498ab50eb3245c24891488e8b1c9c67189170d5e1bb437b8959129e3bd448b894900e62f2c8a48951129a122c749894a8dc306bc10246b3939226d44ad8bc313850fa64e48981136a2f8c4a243c78eb20f1c6ca86b307d20f1c3ac865d0ce619c488586c9000a018464246c18ce61b222c2c4fb14f9147e14291e687d31acc4b883e914b61b043ac84090a820f1c35986e705fa46fc854891d074a2bfa22dc60b0e5110263a490630e8d0fa6647854107d20acc80443e988120f1c1f485b90eb2374c49a44098eb23ed40e791bf215210241e387590d82116c0a6882b0dce0cbc70087171311116e8df90a908120f1c1f48d7f0b3645cc6cf44098a3e102206ed097090603746734409881226cc4158986881326bc22d895112ee0bfc00789a10eb21bc488a8c8f0a8246fc160917b20b6221c82487e30b724ca4204445b991e116c4d983c70d8225dc28f89af0eb21b9c194893b14b6248c98a85408a3f0f1c6bf445b8eb2296c21a87f3132a116c28f8d7688b7296c21a89950fe6116c14289f10a3f14247b8445b8fe61d641e386c1111e053452d86c9105604e21e3c4a11a7e261c3ac8c8f0a8246fc85486c1235251d469f845b193a17dc02084a1161a0f1a22dcd3f237e46a402084a10eb21b04a3a8b0d2152323c2a0910b0746125c252848b16463c2c5da845b0d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228207fc1d5200a12dc1108b2501fe440c449881715a62fac47a89371d062652569cad3250d2fae4498891112a205c54b885b15ae182c632845895af297c81740ff84422c9459184b7201615047018feb1126224444c8817152e1dcc07f845b06da2b5a592c4b7133a25fc49584c30e6202ec2478893195a1f8c4d48b7f13e12c763058c0a896f4114805808a887f2bbc81141d5831610fc19784b6831710fc41582211646062c0c781d52016150470189e51126224444c87e3102e2a5c3b98aa501fe51cc1b68cb507aa0a5c49e40ff81fe4a1a552c92716fe25ea0eac2210316063c854882b087e07544d4899d1256123c9b341d5887e04cc110818b031e42a455290ff0e62224444a8a9710b6142c49c89a30bf625d414b81d48267419c0994aa58316088421f85c321520d64449881711222a5c9438aa5163a3c6c44a885b004612840c782970bf632443434b1d9346135c4cb4aa5875a04cc4048997177224920c5c5c3170e1b0c2aa8aa50356478463e806103152a962e1904c85bf155416f933d1bb215f22c5c44d07c2101a21fc82b111215542e186c30b16111c02993df0cd210fa2c5c82b1112170c0c5c6c30aaa41342ca8d91284a062c2c592b9249910ee2aa8e070c4623042bd843b0be52a362aa8e070c464c7c2bd8f6b07c2018c7a68c9894e3431c52441a983520122463c8c71a3523ce0548aa4844308844c846b3889e1aca0c6c95b136a16ac0c68c1a8d6713e473243e982c60022180c2bb044a28148554221844225144da83e9058628ec4e1859f094216dc361936b06021acc2a043e99476270c4a289b50b3e12842db86c326d6272423d855912b626041f482970a820adc5828a8d208a30dc15d822505020d941c693711fa108864a28a3b1386260414b847b0ab212842db86c326d6272460d82fd11e6256c53885f70c4a416c2a08f9d056e088414085df01ca3d4a538c5b70afa06ac82648f3894216dc361936b139226041be8c1b05fa251451d89c3052e11ec2ac830105621504701905b14e242ca180ca3b08f6156425085b70d864dac4e4894506022c742af8c1b11e6402c8228beb032615f46d3904c963b26044e189c9128a26d40cc860b0b3e2c747dd4ad38a1625d2140c35b055649ac140859094df018c02f8522918f402c8224889918e11744448a6f08f603bc463845d11120fb48548ad3200a31dc2fd8b25201615047fc8d10964b17ec4ba8c9d25c12b4e361931894df129c4d4900b0d86401498191b6918f11ec07783ed094e170c537897f098626ec4ce8a69118e0f8c6088959065a22644a187731d3a439c50b8b07226e39d45694a6f88f60fb425390a914de29a4463832d164a31de4bc81f912a6504c49e4b25918e0cb425380ef0bf60f8c534847b0b8631dc1688b24993b0eb434f8aef182131de1f18a6908f60fb42e189491ff22c9674e90e7142e2c1c89b8ad38a824f0435e93ff1f5129be07783ed2152265c4b985fb075a3fe4608854111222a5c4f08ef70d863a2a444c47b01de29bc44484d71ee52226802847b14de0fb485489590562130c4444a6f87da26ec26b897903f2238c1be931b12a522266b28c1088f722244ad847b110242a4569488988f6222442389bd13860fb48548a6f1f4a26d2537c99114de2bd624d8a6894df267c3618e8b125a170c53786c3137a26ac4e1848f09424dac4e484d7164929be3618e8b125a11ec44387e3201612dc17e8a6f1c06287a25bc6c3269d11ee3618af508f6267c25b93bf132112de25b89c91302270c63b89bd136a17e41f68fab1966215a57ac4b7139226f465789c2896f26f44e18c77136a11ec4cf84970ebe2bd44ad8c9d01ba10d42a08f05130212dc4a24c9d89f61d7c894808714f92bd63af847b133e125c64e8af5198d327627d875f2252078c64e842d1c25331e23d8435133d31de23d899f092e31dc3af8d9498ef26f44e189c918ee32be4ad869f130131de23d899f092e29a44c84bbf865233e223dc47b177d30560b7855094df0ad42a0447b937a270c2fd870108ba42a460a43eda152063c23d83c7137a301c38085fb14de267c1f68c15982a46221f6c3c7031e42a423d89bd180e26046c2895b07da251463b889e87db191c6bf86c30b1e0f1c0c78c0708f6221c41a89bd0aa60fb41a64a6f831e0f1c8548d7f08f626f460389811b0a256c361849714fe1ba44a28caf056a150466385530ab64a3c6c4834d014642e4443859f032629ba663c6471afe331a657c18f078e42a43238d7f08f626f460389810e0236144ad86c3092e32bc443858f1b131ae42a9855b069a028c9ee8b32995f0f1c36184970dd20cac4968a7f128a1f8c96d81bf0b22156c0518cae9b0b13dc34f4caf99623b2a63bc4a11321305691384d718ed301e1e3818f177f27244158990942f1b0c810849b21ce0f8c08a8181160d27ce2a98ecc8e1b1aec2ad80a32201004e7a080130e1911ee0c783c71385063e0c782d7138220ac36c42d785ae1c9c0c789b701de1b0c323847b0aa6301c0df8deb20ce27cc805813293e71f94184872720ce150482c82b5142e0db43f18d8888f7063c3f280bb05ae49dc247870122e611ec8058d9f115232bc811447b81de1c9c59e42d79bd6063c3938d7f092e419c36186e905fa1f9432380bb05ae367c45088930fc650b417c42d78e4e) (q (ReplayFast.packedGroup 6 0x44c484832100d21684231807310ee1f0c0f281bf1bca36140c5c6c51221044e08986c311da118c0e783c70082241425381e90b3e23f44788af5031507a60898041120a0f1c48886c311da2a440f0c3ad2485044e21d890d00da0134025802d005201bc0158113120a07a49c5860b0b3e1a2c4728113120a00ac016804b009a00a40f4938b0332363c48486c30b3e118c2ac806d00d221643e08cd703c107a60f48113120a368c47284630ab201b403786c30afa24242fb831b0b46141628288d883d307a408989051b4610ec48688e508c61564036806f149615f432386670bee001c822868710ae29d654b89e111d9292e6d184630ab215f455b85f483d3118c5798da308c6156466a41139b46044c6e688fc822707a447281cf0abe292c36189090b420c6c1e98a750225292e2318559039e3794072946e87a70c6c70d41e98caa239421d890d08c61564026804b005a00a40158d95271606640f48a4b06ca0f4c6d381bf1bca1b0c48485a118a50f4e1b2806d00d61efc3e18beb0ff623a45d783a311da0c4c1e941e988c607a2525c02b005a012c026802908c636549c5865511ca10ec4868559185a06fc6d387bf10362fac4748361149603d42f78b47156e042436288f9208a244428584b49b4f0664036806903ba0c4c4764c2d88c630b26d1c8e508c6073c026804b005a00a401581931b464e2c0dc81811b4e30b44824da788762434231855900da01bc305859f1b1e242436185910c8e1a1474d88589b47073c46081930876243447284630ab201b4034806b11da0df41898d95120a363c1ee89090ff21b0c3e08cd703b9365630d8c369b1f0c6c546c5a3151a236221dc43b11d936263668a8d94ea37ea21dcd8911fa15642318623039e363c48483210876282c3f884d308ee2ef447a4a0b9c0e282c99686230af64c7c546841f2376313c91e4a0ba2da282a21dc1cf08c6362447e85590c4615ec70388e50876230425585ef0be63b7c32a841f068e23a427582bf1d0e44426c7cd8f0d861564311857b1c0e1fcc99b93609b1f188c7038559118217bc3358e710d8632226c4c4631b1e242436188ed1b12129e17e831f0dd2237425388f09b13363c4848d551b112a46231855900da01a43fc87fb0f82216c0f28a911b6d36262318d8f12121b0c6c489050b3e157c2ac81cf02261f0442c8c8b1b6d363e1878d89120a167c231806d00d21b3443b885b0f8636dc16a81e49b13118c0e7814d121216846bf8753122223b46c2c32100da01ac366887b0ee60eb41ed4d7f8ab2195430e85ef0d4a22c413982a688c7118c6b0830f1211118e23189091ac316dc4784d558ebe4dba68fc24918952ac63af8ca088c72ac443b87c308c52ac6015802d009601340148cf91c364e2a231c02b005a012c026802919f24e2c231859b039e01b4034811303ca37ec0df81931a3e35544828b8705d20d945584d558ab219542cc4ab191da275c558933e9a3f02342cd806919f2073c089806b1a361b44438887915021e6c06c88dd0152119c47a4d1b8922123468d4463805600b4025804d005233e49c5859b039e01b403786b70d86242418788f10b662414366887110ee21e443d8a8110b61f0c3cd87731b6e1a2c0898dfb0bee182c0c9890d1a3e0ba4391808d09a6118c11b84911a3723d405488dc88c7023468d846311e9347e03583651aaa23b268dc06b011a02a42f388dc99f316b44784c8f9f260a6255dcc8f0b3a270a44ec31d1be9006601d801890eb1464265480f8aaa22723a0cbeb06361d022e7d40b158d172e2e584dd09b61e0a2e5c70b0e0e0e0430a878288f7125435a8aba844301248258ab880771b0c4c884a1007608844c085cf139233e41be899f101e26ac78888871cb24c0c496403b844226444c085cf139233e41be84a10b96270c23d887505620bfc4da860b007627847ab8887011a3b0c765403b8d8608844c885cf1392172c23d8d1b208a139c22a912b073a50d401d4cf9844226442508cf898531d7c3724bc18af615f41f281a5035e30a402445cb892e08843b185cb178134460d281af1e65203e2dc880e99f3227c4ad4cc78c7a18c490d4cb38aaa4db2657c9990c162652656c99509ae2682651c72d133d32460298edc98ef1ba423e82fd194530de2ac8d1e97d71bcc6b04b53a5821c1a59ec5a313851dc61b68a9a8a6f003c273899f0ee2271c29b8ad8963712345a847718aa6003c11085c5225e1dc40d7847b000e4db2577cb6b00092b5e15f83608a6f003c29b8a7192b60bfc4c0453785fa003c53889c7044217146c786e50a6e2efa538c00f14930c2c4c048b7a18e2d4c6e284ce8f3b1b2c282ca770d1513060558a9e88b31164848850488b349ec38d439d89ce043c28c8b1a84bf027423f41cb8aba32620c7ca2b15de349a07fd00501fe04ce099900b167903fe0ea9005004616dc6e98b870d86128411080ff0c8e063c2ac859104be402c53883c31492020c0e590b518fa0e7426384c1080e15140b6425f844203fc326864703aa40142db86c3094212dc5f5825f08b224ac26192f51351097e361825f102e2b4a22ccbeb0f3a224c4488895102e2a5c42d8ad70c16408c22c8f6717011e765918c590f3a142c61b860b04e11e7678e8d0f116e23e43ce4c378a16135c6054beb92e6267447a8937132626547418b25875a) (ReplayFast.packedGroup 6 0x12c06888e10b7607946f2938d0f32244437a87bf0ec223b448683ad0f82129c32387f90fee40842c88ab5152e0b0435d913913c21f7c47a88e5022623723dfc02b005a0134014804b01a223842dd81e51bca4e343cc89110f7e191c47687c183720eb49218d9b18211efe06888e103ca1e6448884510b76379481086ab0d4623b412883ad157a1f7c34288dd091605ec2a8479988a216ec3ad865d187632a23c4c4d31545198e3ad9015187e198c52d44a7837201b403583db1aa60e8c1d688e912221d6c61f907088c7382c711430f90aa12020f2c30f11d21b1448883b3037223b492181e50ff21fd43f18a791b26121473741e58372490c0f287f8861f062c47881b900da01ac3c48905061e129a0f2cab503c90c3e0dc80d111c201b4026804b005a01ac014802b0916123447a830f2716118c4eb47898d8a24440c586b703720344470806b0d0a124424688dd11ea359c089890d11da239486d8f450dda1fd42428b948d0b06e4036806b094f1b3c231c87b0ee610ee1ed88ec8637425c690430f8b8e4192173c1050091062e173818a85df1d5471542e7875a23b2141c6b50932430c05390c483cb06e43674113830a044a0eec6f50e6506e618588ec830b3bb40d18114822702a477681ad218503661be933e81a30134025802d005200ac089938d01a20abc0ee828311ca23b40dc8909215206140a6890d06fa0b9c99f80d90ff2064c6684185822606e448488ed0506239406886bb005600b4026802900964e340e7890507da37cc0f288fd030a16ac6d6857905de24343af8d7c85df044c0dc8909215223b414188e5005600b4026802900964e342fd82e683cb06e44848113120a23b414188e503ba0344231885f0ee64cfc1b382ee83730a0c0ee80d10d6e1aec0e7806d00d201bc0dc89050b46450443b885b0f861a247bb81e483730a0c47288ed03ba00ac016804d0052012c089938d037216a418787991b9e24342fb86ef06fa00f2187c28311ca23b40ee80d1055e064c187890d06fa2b0c99f430f8506073c0688185037216a435d8dad0af21d846be41b985062394068802b005a0134014804b02264e340e7938b06362434419818503710bbe15f88e885072e1c06841dd894e0c3c48482fd05dd03460ee8283121203440c9802b005a012c0268029271616841878d888507044c015802d0096013401481dd271603440c982830d0a167c21d89048d0b00ac016804d0052012c9c6806d00de37ec3df87c1157e2164409890d029a24141f685f90d090a0e6b086c30505129e18688dc83bb07744784283894e23b20eec0d10aa6064c015802d009a00a40258113271a01b4034828326ee28ec48487890d6a1b1448886f5061e43ec47a8b2710ee21bc3e18a7903ba06fc8b286471f8e1cbc39889e51e7e14241d188e911f2043c9d94789839e034414185530b5a165469c86611ce10a0e2d68553039e1e2448486c31b2216541418e708f1324142d68553061e215a282c5ad152a285c3468e9c81a300ac016804d0052012c089938d01a223943c489090ff6243418d850511f90c6e18d81990b42213c5658dfa8a0b00ac016804d0052012c089938d0f12242406888e506361fec4868505120a1bbc2d48dcf160e17dc47883e311ea2c9c53a88708a0b01b403785a30bf614123fdc0d111ca1e24484831b005600b402680290096044c9c687990b3620cc4828cf90ff51e663cc890510670c6c015802d009a00a40258e63271606642d08dfb10661efa3ccc31b005600b402680290096044c9c685a30f321fee026804b005a00a4015938b1b522b2c75f47998aa6215a3c4c789121a1d7c6e988f08f130344472802b005a0134014804b02264e3406c90a905ce23b221dca3b11e10c4e80588f885cf0df4189803d807a4cfa06cc04d009600b401485f7234a154c74c40d18226036448480d105ce0ba417e836511da4cfc3fd885b0f11034606c8909011a10ec46e81130082241423188590f3201a403588ed063e02ec068478988c601044824463805600b4026802900964e3433b83ed00da01bc3438db70bee17e42cd8e1111f910ee06c890906560bbe46688f081b300ac016804b009a00a4546938b0b42044c177890d149610ec9c68b8308c621c443c887b06ca2a043cd877305c60234034806b05fa036447688dd248602a447a8ddb0f112a36177890d1496023421d802b005a0134014804b02264e34034806b0aa62a348fc82fd0d9e215c43c89050f36282406c80a511b92a36036806f0b3616a448285fb0f390bbe5488a4b087600ac016804d0052012c089938d00da01a4546938b0b422e0c43b887b0f861dcc0f288ed24860bbc1d68edf0df63692548c32111d92a362a9808d00d201ac36788790f36036446e80a5153e33e42be4a8b8aa636d2525c43b11da0c84367887b0ee63b9c99f4789875a3b7a231cd4d0d9510ee21d82fd1a360b9a21dcd1b00da10ec2cd85a30b42241447e88f10aa615f49bb85f70c5a33a4476890d20b623a221dc2e906ca23b499f87890ff107a616085628227118c21d890d0ab223b40898909064207a447e8857120a186c478910711ea2ef459384d710f63b7c3b981e090af01b403785a3151a23640c988770afa216c63441e982262424476843b121a01b403780730b4221dc42d81e9151624120f4c06d11da))) (q (q (ReplayFast.packedGroup 6 0x12742414c678d8e24ec5f791d098ab15742f94c3f8c8e280c02dc3ed00b530b62ab809a985318bc2c14c278922248a610cf9d24b92f0e2cd929b0ead2e5609584e283e703b407581f30661016e02d89b897070c1462a48b7822222da595c6090c0e1dea13ec005158e09f42ba487f875a02ec5aa8e31129d172e35a904b10fe0122014c0290b9518660148618963b00a47f34b0b8052443257ac02917852b8e01491a293a700a44e94a2180522882565c0291eb52b0e0148f84953b00a48844a9580523d8a1b5c02906d501c60148070869f00a41a748ef805223ba548c02921252a360148cbe94ef00a474448b3805222ca2e4c0290b9129d60148e1c821b00a40864a638052433a52dc02914c5209e0148826949700a47c7476780521d9a4fec02926a91e5e014879693e300a498844e5805213921c3c029070d277e0149246914700a4451491180522a7211ec0290479243601490b6823f00a408f48eb805223aa484c02920a524160148de0871300a41c4414f8052053a480c0291d0523f60148dc689c700a427148f98052277a3c5c0290f151e1e01487868ed300a43b44051805201423c7c0290f1d1e0601487808f0700a43c14035805200d23bfc0290efd1df6014877c8ef700a43bd48f584aa3e62478c3df086123b6014895127e225dc49d8c6713651d5e3ab898691d33f2c21081ca91cb412c75884ba91c30ad44b548dd8bea10e494f41078b76156408348cd85821c1a38cc7191f8122f64d284d7133121f6014848d20ed217e595899c90b3142c0dc485789ae2ef2419c99f102750a44b747c1964e1b343dfc9370b4626623ccc08d1b711de626b86ed16390c4e0b58522813f2e1c04f427f89321d548d384fb1a4239ac23c92811c760e6212fca05044a4ad20f2cb87022507862ab825e837716cc58582771a0106e65728cf114f209fc399418b890e342437f89a881b3089408540d180be49aa036c9a5029a269a035c0211fb101a601e8891152e2fac4f8804d80963a544f18cac80973c34610403da206402c7f5402d917a06ec2f7401f80521de400f402b93fa00a6014890901a2238401588e50d8616e453f84a111e100ae476802b005a2434014890901a2238403583ad05fe436c01e87f70fea02ec5f58a7911ba23a44508c33062500f617f8f44805b03444708029121216e43618c29005603444708029121201b403582fd06520cb447288dd11da0eb415883db24fe1fe2015c02912120f1c488402991da062c486802b005a012c0268029007a4e2c03488f10b3a2414228859b037201b406c81e112221d6c0f786a311d217dc82d41e1831624340f281bf037207841d686ed0ff21fd43f18ab514f20be4367843b890a2ba20c5c02b005a012c0268029007a4e2c034859d120a359c015802d00960134014803d271601a42ce89050ec2034447088ed03ca06fc0dc88e920ae311448887e30ff2078206cc02b005a012c0268029007a4e2c034859d120a191c32e865512221f049c6406f89260244727406983721b34034887b0ee60362034c1b90d9a21c4034890500de062c48881ef8d8a198a0c5c8e90a6a3c82037c069120a06e4366887b0ee601bc06881ef11c101be362818a80d306e4015802d00960134014803d27161b3443d877310ee216c036806f0f7e1a2c323860b121a01a40c5c91101b307844764069837201b403586c500d20e8c21d40698eaa1d2201ec8f101a223842a9803d0f9e23940f281bf037220cc437887b13ea1dcc4768799188a036448888e905de243201ec03d120a07940dc80d111c201b403785f700d223940e4818b0d9e21dc43d885b0ee61a1c32388ed0f320364488890d0d8a1b2479e418b91e20344470848b091a204a034c8ed03ca06fc0dc806d00d601a447483a510fa3112034c2b701a223840d881b90d8e01a4035818b11ea16bc2a98a8320f210b446e8e3919d2309c5e5418b81a223840c5842d1505062e06888e1036207946748f9f10aa07d4712857e807b06e406888e100da0134025802d005200ac0c588f511da215c2fb861b0c5a18bc31e938d121a1bbc01e905b06fa23a447281b1015633a242bc8ed01a223842e081e5037e06e4036806b10b2244442b83a307b61fe43f18c451ede23a44728ae30cc5216647680d111c217043cc89f311c9215e3ad92d90cba45820c5c1b903162c9a3ccc1e5037e07841d691850ff1062e476887b0ee621bc4fa81e5037e06e4622924303c223a40c58663122107960f288f083c306e40f046858d72165233ac4992039129e23b848107ca384c8cc41e581a223842dd806d009a012c016802900de00ac25389050d0a191c3cc806100be1efc47e81e50aa64e3433a883310ee216c34385f70bf62434427c7551afa341a419c1b901a223843678b270916204e47a87fb9c16439a0f2c0d111c216ec0f28c888f7f06e42ce89d714ee36da3ccc4a7120a1a1406888e10b7607943cc89010ab219ac63e4799894e2414342864703ca06e406888e100de1e6400b88fc8f3316742fc8ed48d0b034447085bb03ca06e4036804d009600b4014806f005640842c8938b0ab216744eb938d10ee17e485f44a781a223842dd81e520fa11443cc8911094e28c47e380052042164415186b911da1a9c1d687df0d0a23742468021230623d465d81ba894f00ac016804d0052) (ReplayFast.packedGroup 6 0x11e435c8115022e31847f98457015221a44da89c312b63d244eb486988ae3fcc24586c710d226bc52f8ded17ea166c5f781c700420684203844d009121a622b80a91fe621a44bd895524ca2692434c9d710e221bc4218a7906b2142c6cf8fa51345115e7f98491184e47c4490892d232e16742858bf4822f124469089e9014e04bc61391f11236248449690ab13ae142c5e489188163078c3b085f7068e02c44f480a7184e21a48f840b1885a11c40f18761068e34843638c6108ae18fc735809d04a20954058920f2316045c2cd92ed22ce0b4433ac0211f59045e36385350d9a21c44378abf14f246348818a3f1b3d02c604e87010d8e3d8415f80b1022d115e61391f11ef21244492434788ae13ec24586c7068e04ec46f914f08f243148d683910cea166c61e86cd10de29e44c28b8b92e226449cf895e91bf2a7c24586b9022a351423880ad0af6166c3bb8d4f12950d1e27d848b068e1c8c2488a9f014e47dc2318914868f13ec24586c7068e237c8a78479235a19d42b9872291bf13ec72884570d72115423885810afe12e424885f7153e166c0538921123624b449291f10c9222321a3c45709f61b1c46f86bd022a351439184b90922060c54f80a7025e245c4968361068e246246fc4fb0916453c23c91ad0aee19d23bbcb8b011a1ae423785810e46064c1b288df0d9900763c1877d0fa21ddc00e41e187c6441c35c81e0965b140c62784f10436072a56dc19910912ac635c847c9487081c126820891a72b8c1ed487386fe21cc66448c78b6619740dd90d087ff25d44d2893904be269c4d0832111b221c443b887b157e216c3b988c707fe0d941c790ed074a258a1ffc25f134e168438f871d1942312c2fb89a304aa092c60f8b7b07fe110c4b1880306d63c7a463c93904be269c19089a511b221dc42d8871152e26842d089a90c16116c5d68c1f12c6191c73e86dda08a36a4204439b8c1621a212fc3c700ad04e617e88ce80db157412f4057990a1b74463892100da04e42a08d1700760cb449c8adb134225d4215831f00ae268c558839a918f19dc09c803b065a3d1c68946dd8cee04e401d832d1a26261433b806d027200ec196893915b6268407f897508562ac402b89a2873726a41b6803e80db0d9409c854100760cb449c8adb13421b1c4ba842b073601b478f80570ff2268c3eb8d551196253a1cdc32d127225d41838139007610ac1b28d1715b626844d4839b007e01044d24139994e26a44ba832d12722b6c4d08d170272253c1b78c848273329c19681390082231a01fc60b052e00fa09cc8d315b60cb452189751342329c4d48d171272125c02089a502723d9c3058297251e3624596413991a6290c24b832b056e1b0c2ac8d89050249ac1ad86dd0b6e018c537813891a72b6c1968a4312ea0adc4d08ca71352345c49c86c311a6125c37386e90ec6166c4d2860b052e15646c48b2d05ca4b0c0688f74965b0d941c6937118dd234e56d832d14860adc3618b2d206e234a596cadb065a290c6d68ca70d860b846d88b2d1b6b15646704db1865a1b0c57c8763118d36b615b82e505c62edc96180d1260a04bc004809a948725d4521894f15b626844d1803b065a24e40208ebb1349290e4d18a43190b36b44d24a4395b6268401d832d12723afc4188a431909329e01d86c700da35dc65389749a2f00ec85490451aee356a653c677065a24e456d89a113460fb47ff4c319aca3c62463c0ff13090cb66dc8ca712ea16e436188c7065a129437448c79a2e269456d89a1135230c41e388c713c6221c40589931d92248268bc041129e4f5c1e3803b135236dc4ba4c319862031c56d89a1078e125c01d8db10ec61d7c4d289a90c16227c68b4db18d864e5c4c24c3192420cb436186c7130a30c47834ca7929e1b0c4c28bbf89422aba56dcadb12e91d9e1dc8db08b8b329c3b340e18d8606c45df85c5004a03845c38e7a95b72b6c1e3803a95b71b0c3938db9208a26a456d89391b6a269478e8a53129e370671b8a210e6206fc32390249b6b37046dc86771b6a26a4361864707da15542d5931b0b22253c0df8f1d144137066da8adb127236e44d48727208a4c6c4a78f1d282536d656d8db50ec61c9c6e081d51309370624b8c1b15b60cbc53489848b8b171478a4adb930a36e44d486c326b624846e0894f062a3c7415885c91596023456d91869b831b0c194934e9b731d7c6da4db794ea24826dacdd3130936b651d89849b57308c4904da98e021b148224c97a06a325c6e04da782f6400407548638aa6218a5e9c30d1cbe2f4c6dd4da395c61dea6cdc635242d363e3f18e5e9b131b0c15b82251ed936161b68e5291e7127c19588f29afb17e44bb4d7b822a12026b0c6c90a9932ce0038cb29aa715548194d4d8bee31548b94a2f857228ba68dc32721e133e6051847c91e702a447990c10229335e1b488f899ab1c4c90e89e899a317dc5f94c2985020894125863e9717120c23f8c4f25aa04520c2c6bd03092b3e054832703622e2a347c6b50d1d285e1f28c288dc309443704217808650641268a08831b439c22a89a9142e191c35e8553159e27044ac855f1bb2199c0c6813b025e3cfc1b0889912fe47f410b896c998b19746624cbf8aa6160265dc0ab10aa4b4c0244cad8d7235ec08a4ca98f0e3ad2644d2630b0131f6053814098d3)) (q (ReplayFast.packedGroup 6 0x634380845d078e00ec060814d094a07ac805825f181a15ba0f5c0690866053425283c7181a10d20a6c3c708ba00ec3ae814d201615642a08fed1c062fac3f0889105e627940f582d0829b0f1c01d814d04bd07ae32381bf206101a6219818d0e0211741e384b7007607ac06082d700d107ae7ed818d08ba0f1c01d86c3029a097c80580af0a821d1419782d1199a1d8c372418d831a097c0f583c700761b0c5ee814c83d7012c22e81ea8867012c4a541eb8aa616ac361918e831b11748058541078e00ec0c68fdb1b22191c24789e4831b11748058b450a82012c0c68701078e12dc01d83ed03d622447f541eb8e022a5c5f592de80971c0422e83c7096e00ec36184a1009623142de81d526b6127c219825f201615040f5803d091f224c44887e317d625245bf891683d7154c361864705ae43bc00381eb26d910ce38084a1078e012c36185bd08ba127c0ea803b26b60536255814d1292245c247887e829b2ecc0a6891a80971b0c219870108ba0f1c250849f0096150401d86c30dce25444aa89490b6e182c22d86e91ff2221c17e864705ae1f8c2ac8591037e3efa373c70108ba0f1c250849f00962d142a086c3086a4c0c3738beb11221fdc1e3803b0dd6248c48d860b074e1d741da8d6f021a436a375c6e705660f1c01d809113e20f1c380845d096e25dc305875d1ead1b9e1e3803b01de249c4f8897a886b1504168803a80971c0422e83c7094228ec24f900b04be135c25b803b0d8610d4373804b110e220440b8a7926060f1c01d825f08ba2b4c380845d078e12dc01d850b15d11b9e1e3803b12aa03bc493897b16922b345c94435878e1c0422e8a3b0942127c805825f09ae1b9c3758955086a25ea375c3c700761174805825f09ae1c0425b804b173e2202373c3c700761c0422e8a3b0942127c805825f01de15be26b870111da142c3bc449f8d862abc07f4435878e00ec5c9888710162d243f289151cf2248a219c76317b50fde98290aa865b294c1fb42ed8c16261a0c6c5532016063207dc11d01f50a561f68be11199078e07e87a111f1074614a88b8831b001c4f791bb1a7d05361d68dde80af061c176818d093e1b9c0a6843512961d7c9b78433078e015c01d818d0a1607420a6c6e7093e061c17681e3078e00ec2a08367056606340a6832d0b564cec1f68b4111261f5c3f1933515fa2472196c6c30b563a3a0f1c49f0dce061c1768541065a0f1c219805703c600ea196c541058606343ae814d078e00ec168875f19420acc16186f9031a00943618ccd286a51247b49073040a06fc5ea856f0a120cb427586eb18b91b9e24f818705da0f1c01d875f029a1fcc6bb886d21520fb402b894b075a1cc44c486e3912219961588f24893f0bb44b8418d878e1d7c0a686c3094a2be40778f050dce0bf4332849f0dc6345c0c6893312920ac40cc871712f232846bb83651ad21502371c75f0d86129457c814d09d610cc7988ba325fa31344f4817d0a96154428a8452831b053407783c70cca1d7c36184a50dce0bf44ed859b1e0a2be468b818d1aee36320c6c3c700ae00ec3af814d0a82380c666892f031a0a5c4a98ca111420d947d146658ebe31c224fc75f0d8612941e3814d13b6166c78280ef15f200ec8248951093e33342a0449f878e00ec3af8d771c8e21b44d685f714be321a176c82b030d06363248c8c830f263c51d8187031a402c1e3898f05da03fc8db42ed830e402c1e389c923fa263c2508541133a1b0c557897f26b625641b393ae831b0f1c4e488d705da061c4ce818d091e24ac4c7900512b225fc1e389c9030e12dc88c42ed878e015c4e4898f1e7e16dc361864715e6301a0c6c18d1366061c4ce83c700ae224c4058ec5096e272446b849f106a27044c786c305da183c23385631d823c8c5df8958893f224440d889310161364232811d09610bb61e380571392224c40b88a911321dcc4bf88d7030e270425b84c3017a1e5c6b9878d10220e2417683d4863f0c7c0ba449b921a1dea0c3cb9b030d0c7e02887aa830f126c4a189c112fe0a5c1e3818d030e38242ac83c70986127c495894312fe0c7c24b89c90d861ba41978665056e14146c488d705022dcc1b287f507a919961e384c312fe127c49586c30a822dfc3f1889320f611546588a2f0145126e24b849f125606341e389c90d8616e444f8959098625fc1588c230fc21f8c5608893114241ec256845518be31dc282849a8b87110c01a8804893f1b0c24f935b131d127e70486c30cca0cac24f86e305fa170c3b189c08b872564158818d078e130c4e4867727da061c282808500ad14162ac86c308aa3382201ca791e7d06364c786c3031a12842de418d878e063436181d5263224ac4ce83c7139225fc26183f712b2100c181900b09370d9c2a0418d8b860f1c24d8505119e0f8c3fd9395160e250c534904b11820cbc241818d111109ee13d946e8f2307f43e042b985721e4251fc62f152527be00389ee91bf199c6c847c78f8e23e21fbc1b10b721b0c53f8f15160e0fdc0704869861625ea22bcd751ab625ba06dc71509f604ec12b804919ce10a42a3815f219604ec02480db1a3102c61a384fb0d8e115c05891ad014e49bc52a8989130e3de44c5445789f61c8a0f1c3a70566021208bc9b5137a3de44e140b1868e348427d848b03c61d840589231178a) (ReplayFast.packedGroup 6 0x269c18b854f10f61dcc1eb82b310e22b04167812107aa1fac1a091ab028a09740f1454f8536097c4d3831713ae299214dc337134a1a7412f89a70a9e26ac19b845708560de45a08367062e39bc08e83d70d9e0a6c3ee8a65964e2684134c985118a264a08ec36705661fe43fb87d70fd60b3c1a091ab04d2054408e81e28537097c4d3854f13560cdc215845706f22d041b3831704d629943fb83d515c6098c3d387cd05361244017817494cb0d9c1598ac10fd60b3c1a091ab019e09a4086437986ce0acc18b8893112222643eb8ab50fd61dcc5b482cf0d9a0d048d583d706f20f540ed812104ba0514559454f934a153c52fc75b0d9228be4c284510375153e4d28337145e1a740b7825f134e0c5c367848b0eb6153c2288984945f14c43fb8beb143626a234ec96310e22fac4d4869d0a12286c5174a538f9a0a6a517c25f134e0c5c4b182b306ce21c456082cf10f61dcc4378a790fd626ac22b842b0a220f541eb91ab0242383c7be469d92c621c45f589a9056621bc53c8e6f13561d8434e8a298a6a207232bc6571a1127c626f8317177927be12f89a70b3a182c12f89a713a327b4412486b84be269c2ce89d110e22a0454b848d13e2182c55f886b10de27d443b885b039e287c91c837f13de26aa50fc30b0b3a1e0c48287b511720bda4f8c4e11e6a3d624f7c6c5001e32d44d1898513cb041c1df851d1149276e0d88b7693a3097c69d89a68e7b0db4379825f134e168c19081491535162e4d0800f13690bde05e82f502ae2eea16bc467224602520ecd17900550356462899f125a02ec4ad80910076271c24982b127f62d944fa8ae507d60bdc16b8d8702ae1e2c53981c301aa07643924507857a499a1cfc8c50b5a154c00786c511da276c32e8fc5077e141c4e881b11d9a34741f08b870d7e01fc1748e1304ae4dd41cf45078aa61b142d689db1f8a0efc47683a30a0e162c0df80168b171d747f685351dc6458a283c9db0d8a16b42a98fc5001e324439e816702ba008446285ad0aa64d04251858b01d604f4575850693b7154c2d68fb091db1b143338eb2918b231487d48d79f8e4092462c6b51c160f8c9ca85ad160e23140da8a64918b0f8c08a81ab160d22d6168892e9153195435348978caa156424a8b190bde0894444c11508f211f41ef922b009121fe08a8cf8840b00841029211038e0014436c09d1b4d20ae32588f88dcf43a43a98fed0dce2c4a40fc75509f63e0a408c6c52049201603193e28ff711f423c809d014e0f942ab91f48ef31bdc2574763938a2d74495475f8ab22c120f0c49d03c11c5e2d48c908e07084401546eb8dfe207a373d091211d1b963168e630b5206cc9a246df9272003c4a246dd8dba136c3be46dd9326137c3be451790f61dcc43789f50756145c1eb46a98e0a1aa44c984e109be184c3be87a90c1626842fb825f134e052449c85af13e6253c629860b134217dc2d789f3129e097c4d3867f05623eec51690b315820eac3fb84028d53264c27084df0c261dfc3d9860b04be269c0a4819e8cdf199c36e46578e024114698875b0cae1b7231dc25f134e3d0c4c9456f97d60c1417d44b790f61dcc4378a7910e22a5c37688a30ef61df43988ae30f522dba0a4c3210b46236414b887710f6216c3b98419096605241ea900f0e0a1df49bc8c1e82930c8414b88d910f61dcc25985a310ee216c20c81491cfe170c75e44b3870244fa0a4c5a30642236443b885b08320a5c43d877310e22a5c25b814909660f7220cc611083112de137832111b221dc42d85a30ed21e1c402877b0c26110c60f44b38e0a1c0c5c044a18642236443b885b0b4621ec3b9829707aa1c143818871152e2e0224fc77d2579123e3c3837f0ef510fe3d4840382ea0f7219dcc2d21f10b5e1588e2083ff1e3c3e841eba12e39448bf8e06831b135425740e188a21d84251855102de05f452a86a90e420a2477240af844a163467681ca80d31b0c36f404b875a288201ec03d031a0f1c01d845d01c2156416b80af04be402c2a0804b135e26b419d8dee8097012c01e80af04be117480585410ab2038403482c11a92221c0c7c72912e102be1e3803b031a00f42ac82d701c20b040f5902280d30f1c01d818d007a156407082c100d2012c22e86c30b362c3453f80af0916097c811818f110226bc4d68a5f19a5063e26b876d2046182c4c54133887e228201ec0e100d204cc20184a50656063c51c870108ba0f1c25b900b0a820634025803b0d8e07fc4bb893b20920c1c7a08d8520b61fd410685f714f230fc01e41ff92e20db422d888b0ee619ba0c7c25f09ae1b0c252806906561ba41e3818d00961c0422e84b70076142c0c781ff11224ba445041ff856e135c22e8a9710363c44258836501ea36b4171925d17d207fc31d4403878e012c380845d096e00ec514840304be135c28592e9112e1cca201c3c701c20634380845d096e00ec80585411c06100c16082d718be3fe45918bb48807012c4b8845d2016150415a83c71c0604cc07084030c8e390c3f087f71e8210cc5918a1f122910ce36185b915e5100e15a83c70e02117425b803b007a3fe4449860b0fc62fec4914133878e063422e80ef026503860c680690096117407085ab264641320f5c403110106360208068829b17bc7fd86a881831e7c25940698d8601a445a843300d2)))) (q (q (q (ReplayFast.packedGroup 6 0x26ac437887b1e3a29e43b98f1907ae268c1b2926f02f204d408386b52339078646289a112ea05144d2814913561d6c32e8c3b22c105264ba88c5134205144d2865704be269c78e814910de2ad453c89f5163a1cc44a7864703ca343ca1688148293052412f89a712ea0c2c3678df5090a24840f2894f19b62c720a4c975118a26840a289a50cae097c38089a706162ba42d8889311222ad454b8df5124207944a782b11596158467f400192ea097c4d3850902920a344d5800104d2195c4c285b303c226842028df500e624849858938880b25d42848149051a26ac000865717310c4e16089ea853709a412f89a7105a07620f0cb9903c100064ba829b000226a4189886f14f205244ba828d1356142473780e19ace258a000c9a912ea097c4d3828d135605240008509091a12444c989851242359c25689631cde22643b9829b01c10c4e12f86cf134d0a3652f814883db07bc4b14149930a25d40f689ab0a3a269414689a9028a26840a486b5084905264ba89a5051a26a40a289a103da097c4d3830b13561b24000879f1212258c4388a970626052424a8e2309a6149c82588090e9245144d1414983da0a344d4825f134e26944ba830b13561b24000879f1212258c4378ae510e22a5c5408509132612345dc8bbb124202d4251843d081214bc2998405127205244f7880908ca26844d1808d0aaa2c144f34405894625d443580211342171c202443d83da1b144d5428d83da26ac36483130eaa283a0facd21214a125406d919c83db10f44d4825f134e25d44d280010a120a6c14686b90d6a1af436b873b13262c9c39a886f129e29e42c7859903da07d4171838f1ab91cee35a86b9242a045239ac29b04be269c593886f13ea16640df8e328daf1af435a86b912ea0c4c14d825f134e0004284893911b221bc53c8e6f106e258c4d18baf04f616621a3d3051e950a364ba829b087a26a44d2825f134e25d4284834710e221bc43d8a8114f227d43b9883713461b5c4c9848d17763c741468ae916e602f479c86af0f163cac539882703851b5e4ba850914f239bc4b18001062631ac36a852b1e3a46745b9809d12410d1e12f89a7164e275c36789931342122c1a3919c887b097c4d389a504d210f459386cd11b2264c4c2900d1272382c87d443d8dda14244378a791e3a1cca151c2a30bee0ffe352852f0d4d0c4e0b5843d00c6148c18989a5087a00043a1873f077a258c1ff89390a4226844c286c184be269c4ba896301fa253c15a830b028a275c4d4887110de27d45bf892119b2325c51443ff92ea269407e894f039e1cf44d4846307fd0c4e21e83130e7e28ba189c43d00c60c4a2d8c25f134e410c5ef443d82d61b241e44001887a2abc00086c11355118e4ba9349183a057e4a780fd12c5000623186470a12000449c815f0b62269412f89a70b4625d4190872717ea115c36a8fc08b6324e40af897504be269c19086470a1216c45fa86551f8116c649c825f134e166c2d08985134211443168e63264a4e220afc97504be269c19086470a12410c3978bf51126168c2d08ab5134a07844d0400192ea097c4d384630c8e142439a8963203e10ac4498899156a1dcc00089a904d21b341b68ff907aa17dc144867f134a16c44c2400192ea1cd44b180fd129e1c9c231815f00023c0c36b415f8c8e142439a901f11262ad43f1896304be269c4ba80fd129e14241858d93151234ec05a848b201a26147e38d0f02be0c9c675473592ea097c4d386470a123c74185873511262ad439d8acd15a626a432a8ab295a7166c284864712ea097c4d3873511321dcc4498ab50fae0c2c367865515a64032566c4630a12191c4ba825f134e3c7439a8893156a1cec2cd88990ee622444218a970fae0c2c4d18fc1159a26a43678ad31342449c8068b790bb23f1c1b2820d1e4d2b4e12f89a70616157c2a9800d129e38e415b9078801b2884158800c959b097c4d38c1d1ace403239dc25f134e34ec4ba46d794de2c7a231c97504be269c185873b08c641143b089ab1f82115c323850912ea1b5c559c9a504be269c36688d90b36403449c81eb130a188c2aa8c6c88c71cec4d586470a121cbc4498891156a210c231876113522acc4d08655148e268a559c1e112e9118e4d2864704be269c39d89ab0a121cbc4498ab50a4e14ac4ba898505362fd446c8b27201a24e42318992955f0a1494a4a93a46a326253fcbeb20052996142840b82d610f400242e78562306206cc223043a0364002840b05cd03a621480e88fbb088c94f479f84be269c13486770f3e23640e489388f3f097c4d389a511b21b3449c900d0d8a43ba37ec25f134e16844c288c513411a7630a877c8c631e043d5454f876a0e6e3c38a4a867f097c24689a684d3097c4d3830b12e908560d8833b1c51078612f89a703c224e41908b2704d1078612f89a705362c9c6fa82151326248431881e08537097c18589a6842b097c4d386cf164e122c4c989852096118a0f0c1e11309078e1d588f8828b097c4d3830b04be0e6c4d340fd874a097c4d3854f10e22b045b4819317d626a418b82b306ce0b3c43d87730fd62afc14d833707ae0f546cc893903c60a3c37e853501fa26842d78e0681fb04841b382b304be269c2ce869d042a0cfc0a280fd0f3e097234ec25f134e16743e2825d80e2158a0f1c36704be) (ReplayFast.packedGroup 6 0xc5c593886f14f2057c9a1875513563c644d18e510c4615542808a928003057c12f89a7005a12344ba80e108ba09a4367887110de21ec54089f50ee63ce48078001129e2db44f8863b21b618c494140018002097c4d3802d01c209a44ba848d0d9e24244b1829b10f61dcc43b87c310e22a5c540815f056e051449c8297094243b4404823706ca268c04682e903263f0c0ef414584be269c01680e104d225d424686cf1212258c15b829b10de27d44388a81028a26840af89db064e343c40a831b837e18ca000c29b04be269c01680e104d225d424686cf1212258c4388a97028a268422e80010b4624e44c2839f0d8a40b4452874f134619c434f8c9b129e347451a429b81c2057c134897504be269c016848d0d9e21ec3b9900f10de29e44388a970e0226ac8228c5921920a6a0afc0e112ea0c6c4d4815f028a26820afc15f01c219dc12f831b0eca26a401689a712ea09a45938871152e0e8c22e8001079a166c2d18939114a1b144d1869f196a253c1b28eeb056e27cc68e835b209e32f21e6c25f134e00b44ba80e104d22c9c4378ae508060c6c4d4887710b611741e6828f04de1a0c3548bbc8807054c0ab8cf0879b0f3418d89a901c2057c33b825f0eca1c9c01689a712ea09a4593887b0ee621bc572845d09be23e43c38a5b0f4e33d427087970dba0dfc20143cd84be00b44d3826917790cfe2cd8a8b13090c6e0af8755067d057e12f89a712ea0c2c4ba831b13520f342028c4b07220e540af4405874600042028d6b135510161e6831b135200b412f89a701c22c9c4388abf091a19dc2159095071e425c4d0900d129e105c89181ec879b0c6c4d4871f063626a4016825f134e0384593887115020e8c246800109a6312c11b833f011a118c38e8ca113421d2c12589a30d6e0d6c8578dfd20de3fb219fcf1d13550c6e016825f134e25d40708b2710e22a5c1d1845d00020c6c1c0837f079a0cfc35484df0dba200c20286470e9a228c4d5440590ee216c74680e0867f00b412f8bbd134d0c6e016825f134e2c9c4388a97177a03840168cb513461c044ba845d0d521c248b7866f20890b86160872883db2cc42b4819b09c903864d2825f134e00b44ba830b01c2253c0f682e113521d846b387192852258a170c975134a03844a781ed075a097c4d3830b005a0c6c367887b0ee621bc4fa8a7910e22a5c22e8657105a33f4170837f18b645e414d84b704da3d72170c3d719560f5438582430dba3df20f6c98513563c0c4d4875b04be269c4ba830b06361b3c43d877310e22a5c000845103da0db455183a507ae134c5fc40e1934a0b844d4897501fa038218dc33f00590b8612f89a7005a12344d2865712ea0ac412f89a7061635b2016c02d13090a368528d21103e0e3c29a41499f3a0f942c081ab05c235ea09ac0450932029c473410190de27d45b682b110f61dcc4388ac106ca425c1eb82cf0a2e105c0648121093d032e17482e5057206c408a9204805b264c46289a1092a25d412f89a7061600b42d985bb134a24e40a289d7135221dc43d813510b61dcc1d18100805b097c4d389750616264c46289a1092a00b41d180cb134a05144eb89a910ee21ec42d8773051a052449c8101820243b44d583651a410a3612f89a712ea23144d0830b13ae21bc53c8145135212b41d18495000233dc4d583c31e32268c3918b6b212e0f240ae8c788293097c4d38975118a268418589a513ae21bc4fa8a79028a26a41d1849502921c9c78c83c313461b542ac86db0c5227a414691c119aa36ac4a7428d8d6a1af46148114829323144d08975028a12b44d48495135634843aa80db0d82021e0438482819700b44c9800108a22b9c4d480cb029226ac3ad865d0d461edc12886aa8197097c000899315ce26a41d189a712ea0c2c46289a11272078470d89ab078621bc15f8a79051a33f42fb82c10c8e225c2ac8b19209500b612f89a712ea0c2c4c988c5134200b449c86fd026a26a40a28e1b134a21c443b886f10f62ad42288657152e1f0c53c89f50ee607844d58f1d163a316c39892391672253c3238b87051a17dc30a86010d4e1e0448882890f5637dc75483db02ea032c53b428d84be269c49c8975061626a470d8ab513562c744a78871152e2afc4c986fd19560d945f98bd883c311443ad88c6826b097c4d38975061623144d0849500022b9c4d289d710ee21ec42d8773020226ac3628f36820325d414b825f134e13ec37e830b00023c7487683db06ca05bc39185490bee2dc2016c25f134e25d418588c51342000409a8451089a26940a289d7135221bc4fa810113563c7401680b5010223fc5b68963154e253a080cd21234e429418d88a51c2631841cc402d84be269c4ba88c513420c2c09a8451134a275c4378a79028a26a478e8f19134600b422c86c0805b097c4d38975026a11444d28f1d118a268418589d710de29e478c89a30ab205144d4887b0ee621e43cd887710b621c43f584ad201a11342238441000212542a281e107aa0a2408088fb050e0724335887f005a3c22080c16d01ea318c4b19097020249ba0f0c55904be269c4ba830b06ca1c8c2fb868b1daa0f4432381e10d6a302408a41e184be269c4ba830b233a335404680b10bce248209ac25f134e25d418588c51342125400081e1135212b457385490a8e26940b7875513ae)) (q (ReplayFast.packedGroup 6 0x2bc5cd83c700760134854849714d203741ac889110860fb40148d25136d00a63f98187009a02bc5cd83c7007642a406e835911222a5c0348f471646125c534870906fe0eb414a84d311321dcc44a885b10860fb419b80e1052e412449e8f5500521f2452b40e18d0e0f6c220816f095903761e3850b007501a60578069092e227a034c0dd015e30cc3ae85b9009a42a41e38497173600ec1f680692206224c3f180e10aa623145e080250d1e4dd486286e1037e4ed4158891719c63d72070c3c7007601340578b9b07da42a403491031122210c54b8001092e03740c38c330582233465584d306ca038435d8ab11caa3f741b083a3041a111c2ec895281c302bc2dc86c301c2276408a40e1878e00ec02680af17360fb485480692206224454b80dd030e0b046558365119a134c24b8c330b721b0c23e8e55108216e43618805057e0f1c1e4835c80d302bc026806918bd037605786c301b902be057803d00ad02be02b83c712e600ec1d6804d2016000436180e1015e01042de894d05820df466793ba815f25cc1d680af009a265c1f68999182217ec64e8895129a216c44f8bad126d02be4b980af129a0f1c4fe803a815f02bc1aa8936815f073c057894d008226642cf8983132a0f1c0ea40af92e6013485480af06de05164c18a3b133102be4b9804d132e402c85486c30d8e265405783c7085502be1d68ac31c6e370478c88bc809b02bc02b803d12e60134057900b0002038460d82fd078e00ec1d680570d8616ac0a2855f007a118c450889311321f5c3b9800d129a1d7c194815881c30f1c01d83ad00ae00f40e5404d878e00ec02b803d015e03844b983ad2016345c6bb86c30ab216e41ab894d144206fc81886471bca1cc44cc8891152e01321abc057007a02bc1aac3c7007625cc1d6900b0002227c0e5c48b094a320c7184159839a1a12070c0af2016015c01e941501c2191c4ca89371332167c30583c700760004446897281c315640ac8225044603820acc057007a02bc2ac86c30bde17d49958ab6828b15641118b6b156e44f2070c6c31ea2163a057c1450842045407384550b1a04c400481590a5e0384361849701ba15240578f9d085210747e540af81ce163409880ae828b1b0c0a28355039615647b641cb828a0d5c3618e5d08aa15741f480451932058c21b929f11ba4a7457685070a6505163618505096e39742ae8225215614bc0a281cb1f960cfc8ae92a9083a434c002815d095914ce46f938e828b12dc85586db028a4dfc6858ced0a0a14bc112855d078e4a74208929f1a6e1954256938f118a114a297c2251f0e23a2283c75108b112de08a84218d8636d20a2c50500021fcc0c386f10d860e8c0a286b9022a362485583651f3a0e34180864721a610dc0ae83bf007644b44488a97084223a47e5841d095b125c2a44421830e17dc65541458d860adc72e8b05028a2f3c2138167084210dc256821d0696365a256d2c30be241ac7ce4437954210da210c5eb25863e74210841f0901129e09f83a0815f4dfc05744a18aba141a24fcf9d1929119679f8891112a2a5c42d8cff25fd03fe07f898288c7402c92f4457856603e43c692d6888f0ac4042443d8a8225aa215c03b138d10966278888880b329493544038c964d7a1e8cdf711dd0f3624084a707ca15e491e433f8aba243a118c3a71efa0f443d0877d046238fa156c8550ae20ab2187c6b908ee0f9418741e78b46079a16bc77f0f2a0b5a14dc0a922b109a62ad8a1084bf1b1487b415f8d8a199c5b585ef044a43da069c5530d8a286c38b80d2828f1a3c5094145856e2b7a07ec60906ea3322070c58d01ce0594098800881a71d4c68040b7843a312a016c171016e034a000c0e104be269c00089a901fa253c0a389a104d2168c49c802d0aa618e43e7402d84d203f44a780011352051420b8e1301c2097c4d385a31272051c4d081b1269226ac0af802d091a312c19f8e512396268c8a48a7b1e3109a607e894f000226a40a389a1269226ac0a284171c26057c12f89a7005a123407086cb10de29e478c89a328ce39420a3c14504be269c016848d01c216743068c9e828b097c4d389750616051c2fb825f134e00b4246897501c219dc0a2900d0d9621ec3b9886f13ea21dc42d887115022afc4d0815f1e7209a42b28239143d09a612f89a7005a12344ba80e10cee051480686cb028e17dc43d877302be21c45408f3910ee216c55f89a1183e077e2b282390b85051e12f89a712ea0c2c12f89a7005a2b644ba825f134e00b424680e10cee051480686cb10f61dcc0af887115023ce44378a79000226a407e894f19ee1fc44d5845712c60ed462c8cd6828b097c4d38975061603f44a7800113524d244d5815f04be269c016848d12ea0384593887110de21ec5408a790ee63c6479c89a30c4615540a2879707aa0d9456c8e50828b31646c184570c8e1fc48a68c4a81fb00044d4815f04be269c016848d12ea038418b80fd164e258c438886f10f62a0457287731e72077c13489a1028a307427f86370eaa1c8c4d5836511560f543cb8511028d09a60ef897504be269c18b802d02be03842468b2710e22a0443d87731e722afc00090d709ca2ef20efc97504be269c18b802d01c22c9c4388abf0cee105c0a289a1201a4afa0a2c25f134e25d407080fd12c600044d49097005a) (ReplayFast.packedGroup 6 0x22c064800f011602bc02b86ed08560d9415f895b01ba2944073806d067e103c1d1813f000e03344da81931576314a06ec00f011602bc02b8ced01ba038401492f71396431c00786ed12b626042158365057e12ac35780ef009204ec21380b502d20014111836307462db43f087e7158221ec16691c703262aec659858a81df087412b8a0281c3431c00780570dda256c04580dd08560d9415f86af094e14dc07f8ed7136a02341d18abb084e1b3405a886f13ea49a206ec00f00ae1bb4524842a80af00a44e2897f0616003c057808b00ae03261c58f9d071a103403680dc80af25fc4ac8365015e003c04582bf0986032402b8a5100da0cfc207813f0bee001c4d980cd03263ee43b787d8819b003c04580e70aba08942509177158e2ab41ce80e10995015e0148057138a003c04582bf218e109c05a8b6d0fc21f8c3f38ac10ff221ec7dc83d507ae1b3c366819303b6033c2cd8943125632cc4c7930b1f6d015e01489c5001e022c15f86af07f20b3c3e98ac113ea1fdc43882f324d20f541eb86cf037e02d40eb816f019a122c4a1892b01da03ac0fd84a100ad032609d8fdd26fe0d2c50140af8052003c04582bf0d5e0324206840f0bca17a42ee836306c245741d1851f14ca0d947ce8005073a0574a0280e10996134c09f84a7214203bc213808d01fe1bb405740ff801e10ac29b895b136a2aec1fc40ef801e022c4818c7b01de00a40df94050d5e27144e4897f12b226747958a2d0fce24ac43d81f309161b3a070c029280a003c35790c701de27144ac899d252e038459340ef8052501435786ed0856267c4c0895b22721234070c86f18ae27d44ff40c9801e022c06484d1099a431c1128c551f0e42aa064c00f01160afc0648d3701bb44bc1fd40c9843a3b5c1b0828504ae17cc35c840b09a10316007808b022212fc007808b021e042415e82250aba31542178f87009248ec12a85cf18f502be014899d138a023411b8a8110e24a5c5a780af01361d8a057c029138a0c144ac4057a18e109a026c6f70969010615a8ee311fd005600a898a807b003c000403b81f20d12014c057007a0f1c01d80290a821b1c0268973015e03144a68041065a26644ca860b1ff2191c219805a818b02bc02b803d009a25cc06289d5123d031602b80290a820f1c01d8beb0fee1f841b683a7062a0f5c18a8d9301921722057c057007a0134014854112e624dc057894d078e00ec5f587f71cea0512057c057007a01341e38701008203fa026cb9b092e013444f804d092e0f1c01d8057005215040578a391866380c7f682fd018a30cc24b86c308aa3b0c2738c5f1caa234443a8106815f01341e3803b00ae00a42a086c327d6380c7f6875d015e031600088a1112622443f18beb1d5502be24b80291d86139c9798d111966483a026c3c7007600a42a080dd05a2252c06280af01ba24d44c580290a82015c1b683c700760e9c2af8f1f0ff21fd43f18a7916fe36ec45085ab0aa6013400083191bf1031606e8970815f03744b880290a820f1c02b803b01de04941b683a701ba0b4405780c501c1049606e898a81df03744b880dd078e00ec0148541060e22d40628b2281bb04e446780dd092e00a42a080570de60f1c01d86c306560494077836d1266246c5e98e5f12f21f8c4498a4d180a0002092c0dd0656231449f80290a82015c4bd836d078e00ec70186f3154a1f843f18a970fd61fe44498729145623241eb8c591142106c092823081df0f1c01480dd1c060cac462854100ae00ec070c0ef01c2245449d8e5f1d0a116a077c91b12ee397c30587e1152e32aa070c6f3007e3d044918d8f0ff103764628057078e00ec0148541168a48bc46782fd086a02be379892f129225441d3803e80d3060ca3240538f8e084a026c9ad11e62492014c6c300d200a42fb804d0b56154c4318fd6809b00a402682c100ad00a602983c7007601340578b9b07da00a485480dd118a504488140dd809a02bc5cd802900d242a406e859b0b6e363206ec05300020f1c01d804d015e2e6c1f68057092e00a403490a90d861ba4197910301de224c2328835129224cca17897880a702bc026845509ce4bcca0788b6805302bc02687f3056e061c24b8053005200045338ec280a717dc16085530b5637e2014c4ab078e00ec03480af1e8e1b0c59187f3173601341f68497030e0b0c854833701ba0d644498891112a22643f18a971036216c3b98029095e134c26d84dd00a605642a985ab183637e42ca8f17037e15fc1f286410e1208bc1c383c700760eb417c80bb0fca245414b80e082b300a40578b9b13160f1c01d8337009a01a416187f3030e02bc5cd83ed215203741ac8891152e225442d881b095e136c26e8159075a00a45868bad281a24f20acc97912ee05645bc4053809a02bc5cd83c7007642a41ac8891152e014c36180af17360f1c02685530b562b22029c3c700761fcc0c3805306ca32aa029c0af092e014c7398ab080a70f1c36180af173629bc556804d163e125c034805302ca12f47ba8009008a239a029c06906be09ec70b4029809a1fcc36180af17360f1c01d90a901ba0d6444a885b11222a5c255806907da125c0c382c3066e29a42db82950e12134c26d84dd06ca21fc2ad8159005229bc64880530b2a001413d8f2682b324cc4bd8d511cfe0e1a014c7f3030e))) (q (q (ReplayFast.packedGroup 6 0x118e3628463015d19be362866e8d2f161404389510d8a1d544a5839f0cdf42ec3a545858b0a17dc04389510cee19bc2d6868512b22f9481346858b5a154c427466f8b0a17dc04389510cde1d549a190a519ee427c5888253197d19be2c285f7010e25442a9867712b2409c32bc6670bde190613d8d588b0b021c4a880e1125e168c6af855312921b144a585ad11b221dc42d8c8b1759021e07089490d8a157c2ce864106aa275c4388877152e216c043892f25fe307c32385850eaa10240398535252516160038e7d12b1021e32b8355039e122c320855f0cee2524070803d091a252c4a6866f12b21d5403984fb01b6021c2c2466f93ae21c454b8abf0b3a1bc42ba870909b613741bf87830f6a33ca32bc6570c83157c33b93010c16190232bcbfd01c119064ac80738cce1b143aa90df00e62cba31dc95909a6135c699894c8c670dfc3be463189ae1492314c48d0c521b2a2c0c57b0b02171c460462989ae2772313ce191e210c1e1858307030d17ae56388d68bd30acc99845e582d61244686891a8ba305f427685488a53126422a85288b9f38b46f845bd879e36922dcc2b515290a7e647829e81b7036c8524541808615022dbc3cb22f9031619f80c486133514184418d8df60632290c52117d9148e02193a6895712ac291400989560022267c4ab169510462558410882b12ac20a4001899e0002264c4c90001132e26580008b6347a4000411182220002050c0a1000113be277800089e713cc00044bf897e0002262c4c50001040e081800082130424000410f821e0002278c4f10001146628c80008a2b145400044ed89da0002275c4eb000113a6274800089cf139c000440f881e0002206c40d000116ae863800088ab1154000459f8e02001c4f1458d8e02001c38545758e02001c5f845718e02001c59443058dee2a32163c6ef058d0b9e18282e681b7036c69045698dea2bd22a2c75b20ad150e3788c0a8a83150c215453d886a2b1207ec6ef01f914de42f81248a67011435945298ec214a2297c4ff19cd147e41181248a0f4acc06c4505a2ce10aa268c6f30ee1088624a8220879b1704a1e430988ee0f32016c3090059133637b8b8e898f0c9c9a844bd808e4fe225bd143024912b68ad842a889316cc224427d8aae09f2254c55514150bfe17f8b34894f1ad434244a58aa61c3224bc65f1a7111fe24a8c7888cb126429e44638ab23dfa223c559227908561938214886f19744084435984e0362219c869027110be313880e88432aec215441d8aae15d2205d19302710066045801887f73c4c07743ed8aa61f3a1f4d2ed01c10f3e42e816a87973edc09243c9a52e04921e3d2cd02b50e76500812486df351c215435f899a00021abc4d10001032e37c8732805300a40654355805250121a8c02928350d2e0148b0e868b00a4470433580523e2a02ec02900b90cce0149444866300a48d6432f805238e2196c02928850cae01491a0865300a45f743198052229a18ac02906a10af60149010852b00a48a9425f80520f2a109c029231907ee014919483e700a48af41d780522f620eac0292371072e0148d14838b00a419a418b80521d920c3c029128105ae014897c82b700a44dc415980520cca0a2c029066104e601489be824b00a44e240ff805212a2077c02913350386014895681bb00a449440d9805226c2066c0290ba103260d19212817f0454051887f107211fa045c75b1a0207bc3ad8f0b00e70f3c0b591c880af00a485880bf12f9003e014898c800f001c581800f222d001e00390450cce001c822818b0116015c15f8efd0d91015e003807300ae062c2ac80c58bde03642f6408b800e022c45290448117001c82286c50052001c82280010de227144bf830b0746022c4d986af0e8e2dd401480010de2271482289d70eb6056a045c00700e615540c585ef0446015c0454073800e062c039855500ae022c03187dc8117097c82240738052001c00086f10bee01cc04540b38d921d3a057c6c91149022e4e28fb7136625fc4f68d3a80e7188430f800700021bc482286c500e6250c4258dbc80e700a400380010de225fc4d985f7138a16844f6807280db1da442940578052001c00086f1138a062c82282250aba294419f85f70846015c8558a051f3a01b49c78269104501b6003818b14a24114635805721560004378833f08463e744ac836512fe0ef41d1861b02b61b145f68d59128606fc45f40578052001c00086f1031641144e28c6b12fe0c2c52882250aba0ef41d188dd067e1abc02b861b02b61b145f68d59128606fc4fc88d880af001c82283e9271e015c39c8697156d015e00383cf2089001e007808b000e043c15f8111044a157402b85f5175e0cfc7f883c880af001c007808b02220afc0878109018a015c0598fcb098e01b202bc007018a003c045810f02220afc084805700da177426490d3150d01b62ae913b0fb60124002937d1a85015e007808b000e043c32c806d022208942638d4d00ad01b6014842b0dda271202bc4550956015c007808b000e043c32c815b0222157415f859d00da1bb494b8473032612846a1940b1a7901b62558057001e022c003810f0cb2056c22a8647022227244cf8981091a3e2488286df0326502c0e2405793661bb42c54007801e022c15f800706c242ac10e90c7225e2892003c0af001e) (ReplayFast.packedGroup 6 0x1f6638f8a33071e1b6a3e7c30b12e11dae02b81e50d5f0c1c0fe816a858b20d455a878d0aca0b1436645919a5e27844e440df892a13ec08a86bd0d6a1ae421589bd0d5e26d44eb8871157e037c39185f70ace37240c98945038e16ec0c885df0b21037e161845506ca037c046848307be425c4b78d9d1ec9037e06f842a8d5f0b0c4de8a710856188c4c8849507c61dda33dc1730f2d107e22a866f1caa0004265841f21c119be22a847d090214ac20f84c885970b2c4d688c513110b2e1658979018226dc4eb860f0c1a21bc43d8a790ee619bc37b84cd0e62432433d8123271919be0608979136e275c43d877310de29e44388ac10abe13ec2fb87230ed60d945a0873112ce1abc17782cf26010b2e2af82c1137617dc7af41e38752078a080c59d0d9621c4540886f22e6183c2fb84610e4a134c1168755010e1c8464082cb059219bc43083a30d8e040429a46e38c7e0124627847d02761c8a359c6fb0f9d18d621e83451fe90d4e35983530fb210f4625863509d6134c3b086a30c8e1b8c0b547d9989618d43b08e2a8f9f174c06085d689e313c422a926f1ca204bc3e4cea509011f1e38d871f04ae13242658a33258d1eb620784c88f3f077439986af259d1dc66608a51008a1042370c0ab07da16bc54183e50092028c0e386e08edf10342f9476989ae3fa23b2c109198204423b1c55b18111d0e38e840d207a000426481650e851d263a4873b099246ec2c181a5050912860d281c709411cde8e78fcb000a16ac28c84c88a47103c2918fcb0e6d1d7e32688f88e3b1564334871c8ebb142426447518e9617b23a6c5ed16321d2e20680488e93115413382848e8f29e462d88f88e87001485384468533193414c4099821242ac04c81408e7f040c265473d8852114a39dca410b551ce633080048e6f0d842d58735881e145426440f181e245442a5471d881e17b238cc1090001122680c84888e2f426423a46f3a29e003a371c50b0dc51b9627586f2850b0444265427784ee0a141ff46e38dea0e9c29287368d6716cc00746859bfe15a227fc53b0d490d8627484ed00910d7609f85a91b9e28fc983435388a2003a18cc44b0a2a1532132c10f0a3206261ae86bd099503060c480e105620d54060803d062a056c21586f504ca0c640928d67186204e218cc0e1056205ac37a878d0479062606082650bee0bbc18c81250c76062427484ed09fe01220c4c3610bee099406082ef024a18ec18c8f9d0312283420f8353022206ac6e74353856e00f41b1800106be1ae42d58aad035645da0c4cf9d06a6283420f800106be1ae42d585190a2a06ac0c491748a1f16a476943618bee099406082ef06320adc01e850f06b603441b0929d04fa0442287c5f704ca030417781250c760c6415b8dcf0306044403444ff8366373a177c4eb0fe10306132871701de056c2fb80c1024a143c359813905de10ac18a8f191126202c34280e10fe2134c62584ff03662f3467446858dc63c62287c2650182359c0924245848a0a8493543b987721e1a257c451166d0306257868508561c5c07784d702b61bec132833702d60c5418380c10a1e2cac4168381110e2964405812108d1143e32786fb121a15a42878c0281830c540b5842b09ae1bec4718c1107022244595881b018112be16086850e2e056c215850b01de135c37d85f707da038415884af0df635c2342c63b03de099221bc509099509961a2843d0a6a1c5c0ad85f702d60e9413286b30c7604e4092871907cf1d5484f86852686011c12983e7197d0996372835501c210f40b583a504ca0c64092855f17d61fdc3818beb0fc20e947b781bf086d1c0e092816b085608f43eb800c84cb17dc3b0826509d61c6a132c71d039e10f40b586e501c20d9c1aa83a5068a14d40ad8e970f1a355c3e987ed1f720d0412082650c061c0a38ec43d02d61b94070836702b61c747318193265e3ee238ec187087a05ac1b385351bd20362372c6e506323c0c359470386860d0407bc0f901ee1c0a372c5f70dca373c21e816b074a0d1429a815b0c7604e409293490e311b9621e816b074a0d1429a815b0bee06cc372863b0272049484f8719986210aa372c1b10356154c2d48b870dca1ad47eb46e582d606c418381ab036610f41d285350e2e03bc0ad85530dca0494304860706da003c9bb804902324cf43be87a9008202d405d9283084e296426b80a08e2f1c5c00742ad8b820ab238bc5f7118a0c647af86b28e1b0d9c21e470b85ca0ba40d881c48dbb1b1466240e5857e001451880e50db91bf678c88930dea1e32379c5ab099119862d7866127e9155e152941884cf155c620405384ce014a378c14f0e651bbe462800e855b06c457082ad0b051bb608884268dd30b94171930500d11b76088836280d34b0c92e80688a4b149444846db8992235400046d79b8a33ec8c084ca8bab03841aa8b2086d7127455c434986820d241b580f911f100ee37a85d500762432292c6fb0a491b1e4bd8d7d12f11b0e8d9898a8d831d6c8b046bba8a6262a359c15b027217e406c46a98eaa19ba115c22b03211a5e00589988cc7135c3828997196a266231dc15b0bf604e22c2c36d0e0a05ac4bd87ad12ed021e362808712aa198c4a582018a8a0782043c677010e25442c28697129625642d780e1007a23141cf863b129a0d54231820123bd)) (q (ReplayFast.packedGroup 6 0x21bc55f8a790a0a0ccc022804309320d5427d881108aa391423c808d1d4a1324284835921e61bd41d689ad0596158a021c4fb00ba1254021876108a239942a881370971010e02e804506aa02b40b58315085604e407082b101ba125427d8bfb0fc21f8c56088931e3222840ad8455233a0234021870d059d02b602e88c5030a174c02e8495008a0d5427d83eb10de27d4056895b136a270c11584210086037c23e40ad808a0fac437821914f2061402e849509f60e5c37b804308fa0454285935680873954021813b072202b42124043a4de42ac0218424843327d453c818500ba125427d804508aa467472a80010996103c2848519000a086411584751a4d086610c83fd857e49720c2c05d092a01140c288c507d621bc53c881112b626d449689c3137a167437d82b1092236921f5d14922e210d42ce91f0830b13ec22a8479233a3954260405d89f601140c286930ec2359c29a833107d605ac21580dd01c2017405d903b07f90fae1988e030a6a01141aa86cf10de29e44fa83eb0e66142445083fd88aa1f1a0c2c00f030a2644022830e8733338c450430f86aa0cc4367886f14f221c440d830f072f380c450430f91420cdc79f826f06090616022835509f6115419886cf10de29e44fa8185061e39442aa8623043208ac23a8d271fd6142432384cb0bde04c41248398861f01141aa83310d9e21bc4fa8a7908aa13ec1878219045611d469385090996132472a87c8861f0614022835506621b3c43789f514f2115427d871f24de0c3c11584751a4e142426584f109910c3e22a871902123a9487084ca830b01141aa83310d9e21bc0c282191c0629e44fa830e872b115409d8131098212020c2c185008a0cc422a802502b20d5427d871f0e46107c54f8639072a395408485970902380c29585730af2132420980630e56082c35d86d310de29e44fa822b10463c64916439588aa132c26090e0861f08ac4118f1901ed086622a84fb212e107c5198e3b1d3e00020c2c045030a25c2029c053149d0616199917110de27d44a5891d132202ec1d6926881ef254c49289bd017607e4934405d885603745e3843c808b01147098503061e03dc3f3805d105e08b202ec0451c26140c37980f70fce02a41878395071e1dac24c8e6b030a0864417887f09061ad45be8ea5019a017462a8e0515a9017608b850b00ba261c4eb898a861324649cf892c85b3270c1d38968851b0f541eb81710cf5060645089c282ff14d44b48aff124d03de0c090e9007a01147098503061e105c1cb838f06ca1bcc3b58755045a0a3457b842902fe1734732833309161b4c438886f0fd627d48a382b506820d0c967820f01ed06060c08045071e380c7098503061e1bcc3b5869305b20c244c089b5045610844fb8d3a8613228428588930a7a1f8c55a89d7104508ae4c0822b12590b667098503071e115420686db04310a6e22a86d708f90606022817f1e060602115cb7f12dd05fe7098503072e0e541ef84950442113422a8e650e2a10c420a843900c205fc23f4181808a384c281830f06660e3c70186f30ed60cc4369886f13ea060422a82190dae1f6493182d91ce614ac26580a322c63bec0df805f0455086622a8503090219bc21690ac83030cc419986d310de29e442040459a4213ec02283fd170e02a4174819305360864184849d0de61dac9308723156221fc35a84550bee18740c08351174a25dc4da89af12763d3c44643fd87fa11dc627879f043220141fec21924de02ac02284950fe6467210ccd21008a0ff4054821887fb01141fe82188fe71af408a87f3213913060008dc50995086627d8495098221fc23e848321460f7c7818b9081a308647b080d100110ff602283fd098335148a743fd898213ec02284950dae02ac379876b0162213c02487231e0610b421483fc909f366c02284fb092a1dac37980b109821b5c08b883911261f8c55a88230a163e5429e46d788aa1b6c36b847889831dac37984fb0fe213040588d67008a125443f80ab109e18fc110842d085211541fec8530da6166c1fe485390de29e44088504909f2e1c0d3821910970344935806315512016627862b165a028a3cfcb870f3d011627d80448f3f0ba40d382e9035a0d2a022c79f1ca21c8c417926f01560114402811509751e7e690879e8e5f39bc6f5872e9083264441cc83912f222ec4bd48398a16228473791fb117625a23cfc6f30ed61c8c78184c116ce20bc3cf8990905f02a440fc499105d1e7e19983310da621bc53c89f5102211543cf8509102213242658ea5147a108c240881f27ce3bea411caa512d1207e15b93a124d51e7e1ac879f0dea07e2408c6f70a160d62407c3ad1e31130626083088fcf02a43ee430f9c260e3c6a2863707ca0c3c64484808fcb210c93a8fa68de705ac3b586f301b21f9457b87e7027213ec3aa842b062a203c73581850d7a11540c3835111420a5c4498899106a1dcc1ea83650e463344485480f8fca2bdc3aa8315085613ec0b580dd001e125443f8805071e0e541cb83450442115476d8bfa900b2e1c93780ab05d21fce17281a303891f9e34987e58de61f9421590e909f64294690875516ce384c21684290fce02a46a047e79cca125400747e582b61bcc06c816b075a3c0c9fe8138830b061473546f39a8a1bca3eec3df18d11f6e4bd8b5712ed) (ReplayFast.packedGroup 6 0x1e5c30785c30d1113ee021898289e313ac2ac84b9229a107a25cc66b0cd20014087835f081a177484c447f8df2121a23bc07108861e5c3454099802a262c19980430132260a23ac51118b239bc24344599e720972214cc1f03390266021809912be1be4a1c4099904a21bc5728a79237a191c214855911424534275841f084a14241c9880d0132248a214c42908730c2c05ec511017a2eea214c82510f61dcc4388a81157e46f4326875f0f0e0c2c79c8c7500e21df411c903e884b27a43a8409982fa026220fc4eb083e103484b8049050a0424855441f94a21b92204c5550c46148c27583470e6e103484b439185ee32e4036c06d0ca1005600a8990868f13ac391408f89b2023a00ac00f002a010c8de897119ba4e7212fc86f14f24e72068c7231896140406841898dea002c4ca894d06aa1b3481f887110de066c4218a7900a500560078015132104d6367866510e1005602191bd002a0d54367886f14f2262c4b8880f1311045e54f87150212062200ac015001d02e605c80dc802b005460e8043026a045c4c84135871e166c35d9323098e06c41f683471d9d017602e82ee822f010c8de86cb002a045c09a886e82af312c70f81b3289d045e02182b7071e0bbc31c8a9f0212443c03490f505720b8c05281c4802b0cdc021800f04be003c1aa81172336003c1aa8117130e252c19991bd0d9621bc53c887110862afc00a83330aca066c4c5898900a720dc78c864902ae014a12fc333008646f41c884d304bd0e5e92d93051d9d0e460218333237a1b2c4378a7906d60e3c4838722850b16ac142436b92ee26b44da880f135d0c263ab8b5a859b0e9c1b382b3059a42cc3e9828914f2311c35342f58aaa199c2f786c514ba16bc32042cf918a25c2165ce050b250a6e060856284ff1b3c792887084a70acc6d2421992d23a5c4db41f5956a45220d2c40d000206863b2810f0cb104ee2da81c70b2504d653c881081b7395456b40b18612246a056c6bb228101760848a9e808b29c408b404389f6010c6908cf70eaa017452a8137008a125476c404589f6010c67b8d2100ba30bc5c280ad008a003a056c4fb103e33da022c04300ba1a4c6b38535008a1b9c1aa83311ad90176021875509f633dc8d38d21007a017424a842503ea036c2418ab10d6a0f8c1ef8e3b111e012431f8411026e152c28e8aa1283d0176007804300e6017204ec6ff090d0176021875509f633dc02e8499013a2a7c31b8c72813b09fc08a86bd09321d5427d8cf7234e00f4022863f14fa3184214852f0a8e05ec28d86c90012490451b405d808a010c27d8755007a0d5419886cf10e221bc4fa805d212a3fb42e691471e4a4b3a02ec0431a420d943aa8045010e13ec67b91a706aa0ccc31f8a7d18c210b42148e650562314c5cb81930d721ad435e811508123bc46a18d60808713ec021849900ba02743b084510aa205f452a8f5e813b04d402280b101c20ac42158315013a021422a409d808a0384215816b00ba010c24c84fb1c8a068404680a7087a49bc110809d0df20d9c124855d0baa414405687d2826b011405880df81c20ac409c842b062a1bf40ad40b180ba010c02283550162256c4e182b1118a26d428284210ba6037c462849909f6068410c40b180ba010c24c804506aa13ec4628135027606947f68e0304321ad422a88a111261f5c3f18ab50d9e1b3405883512706008408380b502f603aa10cc4fb008a39141b5808d014e01249378253013a0d9461a83f90b3619d41a841a5808a0d5415f81a10d721ad422a81150dee142c112935711261f5c55a86cf0d9a166c14082b1212e02c43ee41a188b20dac66a90988277010c02e88c5026a031c022835509f625444a4895507d2338c4eb887110de21ec3f58a790ee60e6422a8e4506d60234053926f13d20d9484b871707ae41d47f690c9021a0d0a09ac05d00861264022835509f604d409d8fed1c060a6c41c88930fae1f8c55a86cf0d9a166c1a882f305ea00840df80b508ca02c43ee847d1562012435e81a1022902c60468e6d016104ee022835502761ae435a8455022a20444498ab50d9a166c4ec835082770174021849909f639141b590970dc61c8c12a824b057e212c04e413592a638544a483e914d9017602e8d671c06010c4c880451ace3fb40428528815b29e429c405d801e264427d80430932017409a80ad1c0601147f68e5106ca157c1aa8475027611544508893112222643eb87e30fd61dcc17989711296262c4af90ed28ae0b3209dc04509f639447f6836509320d5472287fb011a166c1fc894a815b188c728804506aa02b484b8455022a426c1f2833f034a191c35d877712b625242858884826b017402180c7008a0d5422e83330d9a21bc43d89f50ee604ec4ad8981056204d4701896f16da0d9c29883f902424a0c04bc793012d04d624c84fb026a49bc4f4836507f2023423e8483156204547528fa082770ccc02283550d9a21bc53c805d0086126427d813b1c0611d469385091142061622a8ea7099104ee27d813508b249bc4f4909702761bdc2859357022a0274722413b881a19bc7e5809c80bb010c24c84fb00ba2644022835502761fec056859b05363004408413b88aa204444987e312e2252c4c486d91c6629b40df859b094d02b623c87fb07ca15cc84c405d808a0d5419986cd10e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ce2022c0fb006603640b5800b00fa224c44a881710b6011428586d5071e0adc09c816b0086156405b85f70e26319411c818681f700cc00580990dee062444980fb26c6038207dc00b0066191c09c80990ab245346258189112a216c448881b1126205c40588350a16010c07780d902d60e3c05b926f0bee03ec1c782b706a208e693681fb101a037207dc1190a160cdc07d8fcd01ba02945f98f4a81f71bdc326875f0f0e1e8423b84d5096a03ec2344189862a2282019c00b006625dc021897312f61674412886f01321bdc42c4033801608e40198189091a0d5416286ce85e3106c23042e3881a10c203ec0450dee4882019c2390066002c021899500fa0d544eb82c590de29e4109423980660cdc005864d031208e4246835501321b3c37b850b10e221bc40d8a790de1094e41288a110e2206c1824239808626541aa809913ae07d637b850b1731062600582b7071e011436a86f700fa12342858559016e1c4c1d6913511420d44449926d03e901f6005804500860fec03e8b248067002c0218999091a06241aa86cf10de29e401982139e7e0262019c48d0d9e21bc53c8099099a00ca0c4c0431332002c0c480451e7e224c55a81ed88662c9a022c38f09d60bbc022926f0bbe04249614189808626640058647008a10cc83380df9c7a2c9a022c38f056e13ac177926f0c56042420f925d1986145400240338ba6026403683af0301002e0058535008600cc022842b133e270c4da8d9d1c4d0116022816b00b6038421e8e611681011602283fb06aa0bc42ce8977069a25940328b40808b037c4bb8995069a01144b240df81be06248898978831314d40c4899712a6259c8fd848d104a0d541b3913510e221bc2858ac10fd629e447e8b408313037c2fc8f79062e27444a640df8a6a26644aa8969091a094a019c043006610ac4cf89c3136a16744128871157e084a022d085104900ce005803302d6056c09c80d9087a0e9c9fe40338016010c01986c70d2e011406f859d135a480c6218f1881bf010c34b86c70a6a2094438886f10f62a0453c8773219231643c380df135a480c78c40df891a17e403891fb078e3ce2019c00b0086011401983fb0b3a25dc1a6896518862d02019c2c30a6a037c4bc8997135a259c8fd9133091a21c443b886f10f644d4540885b14f21dcc28883b511f20f1c3d8848d1e720da40198f3b08522e9206fc0df132a480c8b48f1881bf192429a80df12e613ec2de895d104a0cf4939887081bf14d41c980d1a2d23faa022c00b086625a402189990a6a50a2005c0430016011406889bd138617e44da40d180161c04021804526020d5434b86c701a2037c0608b2710de29e443b885b10e22b04540848d135a0d3437a85ff0bfa360c864938b11f21e1c79a80930f62200416984431d7a067a06fc0c1164e21c455f886f091a1c042ce85f90c1e183489180df0dee07b206fca79219231649c640d181822c9c4388a8110de29e4560848d136e26bc302860308c2014c79a91230126158416940538dea1dec272850b0d09011619b80df008a0bc406890f312f225dc1e789490fb616740cd82c5108a224c02940d185e203444ca848d06aa1b3c4378a7906d503462ce823901a206244cb42398a3649da068c48d104a21c443b886f1502216c53c86810d06360c79d828f1951002e1c782b704721fc417784d318960344005815b085604e445d850b0a49002e021800b137a267c4e189b5091a16745ab86cb032621c49428f4a8017010c0058deb12f625dc1e783fd1e7d002e171800b07462a9c03d8d2880170d4437b80430912142c89a848d001613c2171c38f056e010c0d68f4b05c60e4c4e7808d064e07ec5a744898dee010c4db8999030212343ba850b112617842448b26847308e4215813901b20c549fe815a8473010c2fb8239133e270c4da851b891a2ff211cc043047237ac879897912f625dc1e784fb0b3a1b2c1d187e510e108e61d6823889f737ac4bc897b12ee0f3c60883fd8b3a2c0211cc5f70006010c11c83fd06a213c4246882510e221dc437887b157e2a0442d8a790ee63c644d6893d0642307c79c8f3b03bd13c693b89951f1224da23bc80108ed0ff6630838f056e010c1fe83eb072e21bc7a58a7900d2068c408811087fb16ec15b832722b200847fb809a8727265c93b83fb14d908e602189b7133226bc37a848d04720d4449f8825226a11cc190887110de21ec2888197157e2a0453c877316f6304479c849a8473010c4cc82c3039e10cc59380bd10e221bc43d8abf14f21dcc608890d0f5e15ac11c819c816f0adc1c787f1016e1012001c003001d02662ac84eb09e2026428c8515229a1094002839302120ff2001c003132112e61858c44890f0c2c15a8cb905ee23ba123c84d0ca5000e001897082af055c3f84003875a000a04cc66b0cd212e400ac5190009000e00a80430132188c2aa80030812224c55a91bd048d10265a087310dee102424342478d961b3c2cd86bb062e3b344a540038c46155432385ef0bda46ec0018247189615ec2cd8183237a1b2c4378a7909f611fc3998509114214162aa84250b56028426544fb9142102204cc987002a262c04c84fb0666010c8de882510e221dc437887b157e2a0442d8a790ee62d0439886f718ea121c2758d830a06046479c89e9062e1fc44a54503a8c2) (ReplayFast.packedGroup 6 0xc3b080830c3a3c0c07b8d670aaa29ac38d8c4d189613ac12492a1026310442f940f78006020c78183550c3a174c33b80430caa15642f7820d0262380c07b8871158205344c08019136a25bc4ad88cb1289053623f814c81ef1d8436786cd237a03dc2cd8d7e829b3fb41aa887110de1fac53c89f51fd605341c88972829b3fb41aa814d08723064036414d92c22a3c4a641318ab2195430e876116d62c646258721212e113c7bd85b50299045e781835481a30bf41aa90690d5d020e0018043010626044cf830b1ace14d440940838086020c04c80d1000602dc7018fed022e021409841838a9a055e90384ca826313ac7f6847f08a21d8433b80430e3e1c6c1b28a55026e15342a885090946349c3a2837903e5045e05b847f01a2000c2d9808306aa114402180f70d9e045c4378a790a16349a08bc76109d61c7c38d8a55026e0c642a6851903ed03de68681fa81d7043c28c84ca81a32644021808306aa46f4367919b016e3fb45ac40b79ace000a04cc97321e651b44a440839e06000a02ecf3b0b85002e4cc91db164d000e005800300ba0d5402b82150d5d0176041842b02720c5402e834508fe30c40ad808500161554311842b08fe010c077816b000613ac1a383650132384c07081d50606171c13380dd1c0e47d42d584a30042498c09b813101d6132c05a903a813311341f082e280bb02dc19b8315008603bc09c842b02d6002c00187010182056c02d86f51e32224c4488899102e206c42187730132038402e850b031a2ee406e8215030e0a5c09183d5071208d42ec409992263c62041c00b0006010c04c80d1010626044cf8b2710e22b042d6896f0952381c99c895a8107034470180990016000c021808311262ad436783cf00ca03da041c0d108fe0f0c701800b0132000c7f58d270c8e142445085550c4617bc2f684eb068e103420782491c2601242828581026e04c49058183099605b470386b501060fcc1fa85d081ef26644b082b50b5a12a4703894d03260d9c5b48c5321661f4c33e8a790811034604c80b78016155431180b7000616b46838e0707c2425c0f582bf1182101204cc00b0006010c04c8973130237ac879897912f62c9c4378a7911763fac78c883709d630741d18509022e08da04cc00b0006010c04c85351066380c29a804301a201947f585350086380c06880d50c9250a44b340d58a6a1c4459340d18a6a265c4cc927712c23c64536889301a2168c3f18937042a4cd204cc0430132267c593886f15ca21c4540848d137a035437d850d01ee51b44ad4135891a04d207bc043133e2c9c43d877310ee216c4388a81091a270c0058c1d00060adc1c781570bee2a7c07b8b8d128a08543cc870a81ef04641c782b70c961e1c3d380f707462a9c09782b9020903de021899f01ee031c2638175182e251207bcdd70e15035600580030086267c60e84eb046e017454f871501aa042411c40998016307402180f710221bdc4498ab50d9e1f040fd84c701322c9c06840f78016000c60e804309d6017411b8a9f0e2a042410486f5132e1234593887110de2a044fa80f7047305f46eb81408413002c02e8043013208240684237868e4f6c6834209875a019439840d1929a0ac41d68d650e61026693b946d1c29017627582b7071e01741778aa724ba18dc556929d08260d7a019c3db053a0f5a005c03308562604185800b006626d404c80d10856010c4e1859d133e1234365887b0ee621bc4fa887710b621c4540896f0856167424689811c063ce415a82f70a061834a3040d18856010c4e1859d133e1234365886f13ea174c4b7842b090e260204cc033130210ac1858043001600cc4c089c3136a03442158043138616744cf848d0d9621bc572887710b621c4540898101321434762850301321564021899f0856046426c89e9046e02dc049895a81a310ac2ce899f091a1b2c43d877310de21c457289f515022afc2158337091a174c38080990a1a3b14477828f075209b41ea81231ede0e2411f87588173226c104820b035a3812019c0b90066034423f816b087a08e45a040d1817200cc23f80d10473224c1a2878c81a3002c2ac864702d610f41d38003114213ac068829501c208e407dc05719b20c1a068c1390c9a05ac23a87870f4e10f41d380d908fe03ec06887f50cfa0f6c09191ef02e9034609c864d02d611d43c3843d1cde010c06880ee81f70d1443040d1887a0e9c23f80d11062201c3fa8459090a0102068c34508fe218205cc03308fe010c05c80fb12e625ec4bb859d01a103ee23f804301f626549018c430e6103ee02180fb042711fc7f540b98066010c05c899512ca25dc23f943883db4a0c1ed40b9806611fc02180b912f625742ce82b50b7902e60198043017203ee4498ab51a760fec2ce81ec8173002c23f85d3008611d405c83fb0b3a1234219896905b21b3c488886f056a27d460c40b988fe010c05c850b1cde37fc1298960817311d4021800b0172193427585590c8e03ec4128871157e084c162811904720d52162c78704b908e64f48425008e48f2109c00b008602e407d84eb104a21ec3b98871157e380c59d40fb88fe010ca2a8960817311d423f85d3133225a416c8825122221bc13689f5097101160fd80b8806700cc07d80450426224c070800b01321bdc9b142138426002a03ec37b150a)) (q (ReplayFast.packedGroup 6 0xe1454d812907f101ae0038da500d6320200ec06f003a082410cc091001d082600e800f003a038406c806f1a1a061c100c0030856049418a89d302d50076037801d0122260c037801d012207548de8007010e00f426b8b51012225c20f9c007103902463ad865d011616cc251845103761aac35186c904a22af42a3401d83e602441aa899f132a01bc06391bd1a1a000c003899d129a19dc49b88670b420f4c4388877156a2afc54b8ac10f86392c7568cb7163a00720f9c091133e25341aa86cf156a000c4ce81b9963a25ca0bfc0070d9e21bc5728a79115e0762048c1c1012104d658e89768263001c57289f514f245e4457877d05ce23e2048c48d012201bc09a887110de0d54001800712b2256c53c8ae5115e27d40f881b90a12252c003895b0caa15642e98677094611442e88ce3168e1d3439889111fda32e2048c48d06aa024204cc4010d9d02460988091000e0b04664837d013104c60378355000604c4686898e8263000c4d9839d07de31fa048c95b091a04d4001800712b2254c4a8887110de2a5c53c8ae5115e252491c8a9c80df000c003817f007a021c04581ef03f601bc09280ef01ba030421e84d701220dcc904870e80df05fc0fd808b010e01bc09881f280df001c01e81ef010e080426b8b511fda246c003806e8403000c003892b12da02441598e4e83e7000c4ce832b06fa25ca0bfc00302fe049407080ef01ba10ac5aa816a82ff000c0bf81f3133e247c4ce8a7512e507ce0e0817e83ab000c4c7417f82fe0d540fd891701761b3c43789f50e8a25246718819037e20520bfc00302fe07044cf891f133a29d404c41c1800e51b20daca9112b9067e001800712ee26cc16089e082ff000c00381fb06aa1b3c4378a7910e22a5c4ac894912a2254c4ad894d122e48e41d88a9c82a73b5c1b040078006001a09fc495080d04de4628990826b0d543674131923e0c744a640d39926411c367409d83863efa021c7ad0996043c002404195ca29e469192e68017142c4cc800b01be2eec137815300d9000e00181f30082034c3a987d5170a18b409f8d67008630d4257800e8087010400180d30faa2e1409f862d0ea602740f980431ace30d425791bc81a708240f9804100061d549a18c4d013a122c02186c50aa61aa41f38a9f1f0e04dc2a58bd70b5a324204ec0410006034c04e410191da003a07cc77d0f06078c47c87b505e607040cf409d808207cc001803d0eaa30749a18c4d01f204040ad810102d6000c3aa8041183a10f49a1836503e600f404e80870272010c07783e7153e046409882b109aa2f42098d32f074a19943f08c3905623ee43c2878d108e1fb43598341105608cc3be40f98c46155407c909f0cda092409841018082154c0018755268604045c2862d06b9040600186a90eaa010460e81f326861b14447803d013a3fb42a9835500860f9c31c8a9f1f0e04dc40e88710da2166c648854b0a9a2c5c1f8839f0b2a06d42bf40738d9e0754438406b85921c92020c00300e601ac0ad810103e60d5402180ef02d6000c043803d0ce610f41b386fb056201042f4848508be1baa080c06b03e60d54001803d008603bc0b580870d5219cc1d1843d06ce10f40ad86fb0562036440e88610f0a115c2f487e1100e1f4c42380931d8a3094359819b197200aa035c06b03e6000c3398fed091a010c00180730ce614d40f98355237a080411c406b800608b403986730a6a17340f98fed0d520e8c1aa804300d615140f0830880d7021c1aa806b12ee25ec2ce85cf290d01ae01e808706aa01ac09a89ac80d7021c03581010a6a3c8410c88710fa61b442b08b6880d73fb428d853502fe2ffc4c5893f094616ec035422d800619cc0f98fed0086265400180730ce614d40f9835504722ffc2a28936841319cc00141f7856e071437441f383ee000c01e87551e0608b49a48209249217dc06c815b03e61bec1a2823706a2393211bc1f7000608240ad8f03269200f437d8755249207cc1a2800f02d610f440e87e116fe03742518003269208247818755249207cc11b86a883ef000c0fb82098eaa08220fbc1f70006010c1e787551e064d24185924903e614d42e682b5091a08e64ca8f2d133108de2dd832700424ac49e541f783ee4d24001420f90f61dcc4378ae510ee216c4388a81157e167428694610f2e1a2c47781df86160ea40ef41f780061d540fb8209992e140481a41f780063c0c3aa924903e6173401e81f712ee26b418582b504fd07de0018f030eaa49240f985cd03ee10cca1383c683ef14d480386ce83e708b43aa803d071e0adc38f8c4b049641b47d392c3077e002403d41eb94f22c920eaca81103a119c1648c80831b0e243c190e2829b181475041178c0a514207cc6230e3629ac09f85550bde17b41248a33009103de18a8c10816f49dc8f94083843a1012026c26324ad00e64ca8961126e168458440038006013430e86550ab200e42f7404d810610ac001815b009a045c3b0862d06a61c841b28d67087a398c781819301c24cbc612404d81060364215815b062a010c077816b000602dc1a2843d0dea207443086b10f961f843e987ef1042013478180e106aa0d9c5b68e331bba232c8d583411c6a08443dd87a2809b0d1421e86f50a1618d40c6864f0692083c681804d09b203e424d40398ec200e468f8ca08107) (ReplayFast.packedGroup 6 0x2a5c5f5870922f625a42fb81b581d601b638e8aee809b000c00e802f09ce25ec4e0827f08aa00440da85d3009a03ac083847b097602342e4404d8006001c4e0896905b22fac1bc8b410fee3164026806c836b000c00389c1002225ec1be917322f6332444388810fc629e41ac84851fbd00c613f802f00620a72067c6cf10e22ad45f581b4806316d400e84550022139c06780eb1f8e0a8c130855900622d1c38c840f0b1e00148ec93b884c30b0413082d3800e25c44f08c1311020b3653c8007087509863678ab504c10a8e00e845509ce03ac7e38d0d092a11440ab8515262e0012067c5b5003a00445a282cd019e19547018fed05a6142428c851527760a8c00242d389ce11542648ea5172d033e00382c10e123324440888b14f21dcc4af89711cee26247cb90e51682436c32780cf02190b362da8d0d092a114470181570a12146428a93bb000a17dc85e82c082af139c22a81570a910a76001827f131e000c686892b09221b3c43789f50006130c8f5427f8006001c0178011003a09fc4d989af12ee0a744f0888711161f5c3b982c5875a003214ec00313660b042fb893b09ce04d401887570e82259213fc01104fe0d4456d893e84ff00bc13f42918bee147a13fc0070022007422e826f03d609e42d0893306fa33241d684f5182509e600386cd16a621c455f8a9719fe392c38489331d5a2e520f5c007003a139c22e85f70582185c30a8031168a3fb409a8757153601bc27141358ab219542f785b308a201ac35382791ff500c632a871d16d60cfc00a8284805f004401789b512ee000c4fe89b2805f000c003802f002200c44e180190562260470c859080630044018800712f6142c88c4031826a004401889fd12e100c600380310d9e04d4017801108a2179413f89e103d6220213fc007026a004401886cd0b3600bc36785e506fa007422e85f70582185c30a856111520a240f588810fea1f4c2c383dd05a61dfc0678e6684c32c744b84233866206560038ae514f2142c79f88af046504d6001802f1382046c367898f00061244686892a823721bc0018a79012f130c45040318022001c7a4402f8006004400e8031136626d449d811b222a000c4d9897719fe221c55a888114f2133444587730ffe1f5c22e850b1dde00bc09a84db0a8500be017819505220b4c1ee809702e904d600189771366142c09a84dd0ef104d6003850b1bfe13349c5411b8006001c4d789b30bee0b042e9811b0b361d5c285845112ee098409a841b173a15c2130c8a912ee24ec1178195054e0b345b58964826b001c28586190b0e13741ec411b800626cc3668ab5026900c6008803106de2b6c4a24031802209fc14e82c50b4224cc1be8cff110e22044458835156a29e43ff8773099a0b8c3d387cd05ce098408d8031113a05d2173c19b0ad50b8e0038933109a0b242858f3f1bfe194208dc0070f9a1dec13084dd0236142c25842c9899a15a448683af19f90b1600386cd10e22a5c4f08fcf12650a76001851f04ff0044137827f0b4227f4499427f800e1b3443789f514f20b9c13f426f80060e74137427f800e185c3668871152e161c30a877d10de27d453c903911f109be1f78848827f16cc228813e8023000c00e845d12b225444ad826f039e004411dc0070476094e2ba860b13ae21c454b8709157e1674129423b800e15d430589d710e22a5c384812b10de29e45d0859d09b608ec3be827f099a23e211dc60b04750046137895b003a255414e8ce312960b142738d0d122e37d4001800712922564438886f152e29e40088ae90e62251c284864702760a12162c00312b200742fb82c10ab219542f6840d0e3a11542da84e708a222a485e82a5000a012428c873e853b2554137895b19c6252c8308d0d122d0a3e00385d684ff001c366886f13ea29e43be83870f720ad47df8c19038509be4a8801d08ba09bc003800312b215d44978e1b10e22a5c305870912b608fc55f85a104a509be001800712a224bc70d886f14f221c454b8abf0b42256c4ac801d08ba2554137894919c648e457487311672142413f8b5300e61c2213fc0070c8e007422a89f514f217dc16086010c2a15643bd884d0ca2096c60c8fed0e9a13cc021426f92a224bc70d886f14f20e644ad42538c1601ca11fc0070aea182c4eb8871152e1c24095886f14f223ac26d823b070e1dec86484cd0f0d08ee4eb8871157e167403342339bfe01b2039c12b0aca48dc11f84e280d711446e1401d8006001c03580d9024a007409c860b01de0384039803d09ae4d4a039c007003a01ac09c842b01de038406c823b112213dc0018007024a01e40398c5b046508ee0038d8084733f242cf4237800e2ec2119c76711f101ce0038e4b037a1df2035c06b132a00744cc8003000e26744a6908112e501ae00e806b12a20d54001800712ee26cc039858b09ae2c6a039cb270006001c4bb89af136621c455a8a97047a0e0c0de88a280d7001c00e8233007a021c1aa807300d6135c2ce897b1d8e2d42039c00700060f2c1e4807280d712340354177800e05da02ec6cf10ee216c4388a8100ba362c0bf42338382256c1aa800312a2256400e89550c160fa42ba84df09c21234116c6cd10de29e45d08871152e32ac43b885b017a05fc3c3823b10022982104c0071ad9024e003838509c2024c9bd406f800e))) (q (q (ReplayFast.packedGroup 6 0x18244ef4531a37a1b3a297cbeb12bd039e07385aa8a57186c2aa93211cd114a6284828484cf331c7c885c104cd1496595877b09b60a7228fc8c503a914766ca88c11b9910e617b8beb12c10a6e4a981f9152225e211cc4f30091080627984ef0091066601780e1024a06640f7843d17d61f8410081e1001d08060f7843d0cba05ac2da942d1889066601780e1024a10ac0b583150562094c11e401d805e038406c812502d6007409c860b047100760178125057a05ac21580e101b2007433b8199087a0c54100823d030e20d42da829b024a1724046804b037e156432a8de516321ad4861819b94ea03720ccc2b317d60e9c3fb88911ac60ca4565823715c6098c0cc819b14a5053e21c814e8a37220415883408a0b0cb43c343b9921a0ee41944007800e37f2281c0070e8d1406003876689f7001c3b444f7800e1cba001c0030e0513d6003858489e3001c31344eb800e18c2272c0070c51135600391348463001c118411d800e04721bcc00706f1131e001938e8987001c439403f800e00fa25bc007290112d600388cc8963001c5a944af800e4892254c0030a6d126e0038c188913001c81c4487800e3cba23fc0071701119e00388ae8763001c1d84459800e479222bc00718b1113e00390c8889b000c2614443800e2a721a7c007069d10ee0038a9a8873001c6ff4429800643720dec007037910960038b50883f000c84543cb80060f2a207c0031b95102600193748803000c95243fd8006417a1fcc00726ad0f2600183c887eb001c51543f380064ad2138c00704e10fc60038b3887df000c25b4079800e01e21acc00706b10fa600185b687cf000c8b943d9800e2fd21e9c003244d0f1e003917a8777000c8fe43a1800e24421cec00307390e660038fe88727001c83f414f800e053a1c8c0071ca50e3e003882c870b001c7e84383800e288a1bdc007181d0dce00383ba84d7001c1354369800e0e0a1aec0071cb50d4e0038cc8869b001c73e4349800e27821a3c0031dd10d0e00389008683001c430433d800e349a196c00718b50cae0038ae88653001c398418b8006062a18ec0070bb50c660038342862f000c4dd4309800e1cca092c00302490c1e001897e860b000c4ac4303800624aa17bc00313390bbe00189c085cf000c4e442e3800e0d02168c00307410b1e00186428547000c322429f800626ca14ec0070e0d0a6600385d88523001c384426f8006250a130c00312d907fe30b869c83d7115427384c8834b13bc0d2419f800e220a071c19510dd019e003861700ce1c22018c0070ef61f14071402f806200bc362819f0ab2199c0f58a1d0d9907ae003800313664454043887110de2a5c5f589f50e1225942fb8b6b015e35641d181bf27e20bca0cfc007006200bc04393f11c32067a018c007005e021c01e80310b3a275c4388a9703fe4204305811b0706161c16389d710de27d443b885b0b3a1c9c7e781ea840b1b144f241ff806200bc13781ff0006199c2ac86c516c6263a0ffc00313ae21c455f8260806300c4017808703fe166c1028291000e4f3c4bd42918d8a3b841604205805e00c404581ef05823fb41028279910e094e003878c840b001c5a2870883ff001c0438f490d9900c6001802f010e2704001808b137607bc4b68e9710de1b3c248898f012224aa017c003000e00440178031139226d42ce860b0aea275c4388abf152e1c241c29237000e000c4e489d710e22a5c1c1886f13ea21dc42d8abf0b3a0b1c840860b1b9207ae15880db81b6171434140db8f06214465c8652806309e40f58031005e19dc008801d0522094c0ff859b065a036c4b28beb053a224414c40db8006007424a855909ce115407581b521aa041c9c7847b0b9612ec46d8257043a094412a80db081e081214ec25303d600445f58e410fee221c3eb82c512ed0a6627384550bee19e40da921883ff001c1298291003a00c42738279039e07ac22a802f00221174366887110ee21bc54b8beb10b629e44fa838312ca03ac03685f716a62784384838516164fc476a81ff0d15094e003803103d600bc00e845d04a50a460f58031005e004400e845d05220a644488a97033d0a6600e845d005e00c40f58291005e19dc1b542918006001c33b91730b3a15d44eb8871157e2a5c039917a83ff193414f83bb03fd09e60f5801d00621154017801108ba139c148800706521b344388a970cee0b4413c896501d601b42fb89e112ed09e6194860b04f10a46001800706521b344388a9707062afc33b801d08ba45cc8bd88cd070a2c2c6828ed483d7001c00181eb039e00bc4d989d710de27d453c801112fe432462c878f0f7a070c719427f8006098633b85b683d7000c00e803109ce00bc4d989d710e22afc33b84550022250c8da8ebf01d626ec148806c8237001c30884db16a500c60178011023600c400389770022142c1388b1d075a22643eb8773001900c62ce80308237000c01789b30236275a04bc003012d01362858cf48063001c3668871152e0e0c2c3887710b62afc840860b0aea136c3c1877d0fa2200c22185651b5e1a2c0cc8298805f00c44c88003000e00bc01889c31392013400c8d0d05460b044968b4512610136001802f006226d44e189c9002225144c081eb1e5100c60188003000e2704008897b06fa0074017845509ce013419986cd10e2) (ReplayFast.packedGroup 6 0x57e3938e0300de0d543668ab50479039e1aa802f00de0df454b8beb033e1a7c4b785f705ea259a053c355005e23140f0409380de0df41aa86cd087621c4437887b09ba2a5c53c877306d208dc22781ae80f301bc1be8355000626647638b2713e210941a9887110de21ec55a84e1158229e43b9823d046e01e203ec03d00fa0d543668871152e01bc049869f06d20df421d8349083617dc2698ab5047a0e8c4ef899700da06d408780e680fb0d543668871152e024c1b4806f06fa10ec1a4841b156a029c4ef807c8127000c037837d06aa10ec3668871152e0d2420d8ac110f61dcc4378a79156a270c4cc8ec7047a08dc270807993be0ebc120406f86aa00bc001897b00de168c4998971118a25cc03c84290ade2c9c4ae8871042e2a5c4c08809040a25e203cc00305620d54017897b12e223144b98093007a26041e78b2710e221bc54b8369026101be001897b06aa00bc2a986cd10e22a5c5f5895d058a01e4214806f053a20244c085f702be25e2126c33f21ed01e61aa80030d9a21c454b897b058a25cc03c886f14f200f41268980858b0d54167802e81cb266476380e485672c743eb87e3156a0b145b686cf059a1fd2120c4c304821e1c50c8ba8854304547c8428389d21554312840d0a461cda13bc51f005d09ce09b802e84d7013449342678efa1d7a126c5010a050916257817e80df0ac4366806f10e221bc54b8a7913ea0da412240d784d6035a122c501091206ba10bc87110de2a5c53c89f500f2140424488f88413070417b41e18006262a0d7c11b0055066e10e836080f30da40de80790ef9066607587350009032e28883b7019503a627783e5081a03a4218400386aa000c36e819882d319743ad81e108a20e7c0dd9160828b25c44af8beb0fc212e2013ca971e2201f2001c003004e0514173842b12b605644c04145804e000c0a2812501c205ac07783151bbd05160138003028a037e17b844d01bd051642b80f9929a27f44b940a7885601844ad407d88722532013c1990006231407c8145004e01f44c84027918a009c05340f9833223146bc85a90aa6000c2af868f079a046427e8267066201f4173842b12b6260400c86cf084a0df415889bd10de136c1a98517170627d430480f880fb0c3c092807d01c1029e0b4817b014d05a66bc85a90aa63f1c24c8fb302fa18f4504804923fe093410b811509fe3e42053c49900be23142d48027014e39c425383c5198e0a0c8ff886c814f12642d485531412029c0b48464814f16a42a98dcf014e1a620acc99f091a039626b8424814f13f4504406185ce25bc4cf8beb05f5000e0cc8061024a03842158003014e01f60cd816a800701840708199024a10f45f587f70856157c1d9800280c306642d4855300fa029c0728519021e018412280eb06ae139c1044061821e1464030819908a223140fd86cf10e22a0454b811d09a613a427683610802163431e83651ec216ac1ab8159026a104a0acc5a9054a06bc4548cfb0b05047608785190b52154c075835f0d6a16ac9bb8dd50c36128409a40e5814e16a47e380e5048a056427384ed06c2047431e852b05420012122c5a90d6a16ac22a8b1506cd056607280251f8e16a42a98245000a09dc0ac82b30a3a0b441398109072a163c35b925c85a3132c2648109287d0ace0e49384848b16a42a9844b0a2a0acc2658d790212085c02440e59f8e16a42a98451021a0de4072410d8d6a125c16840e588a23f1c2d4855301ca4ddc28e82170092042438c810d0995039639c907d0a2a071c14240a78b52154c05380e500be1464087824506ce03ac1ab820989da08221b3c73b06cd09160bd810f0a3201842d48451094617442a482bf0c7a13a41b082451152104c1ab91ff0b55039605385a91f8e039408e852b000a0b4413b84ed06c218f4150c2a10d4a14ec35342d18d6a28c42d542779f8e154c2d48005023a0acc13981090b1e1adc2c991d904f60d8a139c5a90aa618f41ff8277140e0a8413986b705a20d6a295c5a90aa6018c225851506ce0acc1bcc21706c10916127824486cf154c35a8da08567154c26584c9021208268dd93a2823b3f1c2d4873b0e7216a42258515023a155c1b0411d8b521d2426581090c7903967e385a90aa611442518d0d01ca1ad49bb82170a3a0d8402485d10e32043628a841281cb154c24b85a90aa617ac072407d833201f4173895b12de2fac4388df5164e24b4053899e80fb06642af867700fa0c144a38949168a0e9c086845d118a029c19886cf06a621c443d83f1152e1dcc69682430836138a086c3a7060a25348bc848d164e0d4c438886f10f60fc45408a970ee604341218618821b2b9453c830501fa2534257846703b20ecc3278cfc80fb066433b810d060e09841dd836706f239bc5a084570566047492b83d715c61e9c03e8303092208220d4c1f310e101f606380a702ea0bdc1e4807c821b06645a2810d03520cc4367852f10e106a65a28199118a07ec367887115822fac513410d8b52043405391bd0d9e21c45f5852b0a69029e6bc845509ce1264663847d1b9e3e4405381a8821b031c2d48451118a128c086861b0e3a04d44548661054a00141b085191c5d043629a8beb0fee21c444886cf079e2fdc1d3925707ae2d043278289021a191c66f90e48a6b25844ae896722f212345938353156a)) (q (ReplayFast.packedGroup 6 0x4ddc5068dcf009206ac14a805909a6017c076c6cf10e22a0454b84611b66474c4b0405f879e077415a827915450166001817d0136152402f82a70d4e3f1c800805901da0b6c0a0405f80c6017c255429586c216ac13bc0a10981095670182c104aa09d601c908904e712c4440901706dd095616083610352093e367835310e2312454b829d037215b20d4c3cf035215240bd8fc70d4e0a2482d81dd891a25820d4c5190a2a3f1c00282750d4d039e0cf85b3035217dc073824f03f61b3c1a9887110de0d946248a9714f227d414e82270006134c7018a8322c608ac0e581bf03ba2e1c83e85090e1633ec982835e849f000c22884a3042a0c9c0109291080e10b416340e7800606a42fb819f1c0619dc2e98019168e33640fd80e70d9e084c43789f522c609b419683a08353000c0cf83ed03520b0468681fb0d9e0d4c4388c49152e089c84442418852135ca194227833e07ec367886f13ea06e411541a9833e11442d986770ba6006445482a5035207ec367886f14f20cf42848195042f0d8445482a50caa156438e85ef0bda0824702840d1bca012435a873e8353000c2d9845111520a9485e832700423fdc1138c36833f000c4628b87042e09040cf83470352008c0e2813f07be23d416341a9800606a412a8257121506a6001904b0fce01220cfc2170482231416085b31c06067c0b2c00308a216cc5c388c504961a9c3238fc702f6059412784d30351093e001849500c215240d38509049e242a0b2c00302f6125482587e70a920124284816518fa093e1b282912776093644389b5156a12b2125c003015216cc5c392eb2096430c15380610d6a2c520abc00308a216cc24a8b8708aa139c8e0806123c611e411081a7038a055c1ef81d71f32146412791cc8483090409a80030caa15642d984950c3e2d1c8e086b51bca125c20890b48483000c24a845523822d1c09a4217800611442d98b87118a044c0f582c101ce085c323823d209606b415286a7049641b47399131014508f609d8060842f0b04109896f1302084615a84b681cf224c4488ab5152e1b3c07387290bc908267e38e490009064600184510b6612545c3811308aa139c0ab847d2382018428c8e73002208840e38fc703220a9412583fe83d7000c22885b3170e19540f080610146412c975906d115107860018559170e23140e3876303461ad423d8191043623920e5c42909ae267c9cf8960838345544b741b986a604ac367887110de29e44218a9703721ca41ba8973019607643278211053106e653c895d12c2259423a9239088500e621484d70072267a0d4c4b115e20dba0cfc02310c905e624a84511f0239942a881790955057e4cc8ec703e105663668a99078d051e4b484d112f5051600183e3015212747408483022a32b47c382b8826348a44cc4129856a07ca079c0f312b903e687e800281e70ad40d440e789222462072d2070a99038665a854f132d033e0a082b9014102b698284ca814f000c22a84e703d6103447284bb0c422f3c6f180a2810f1b34268801d10e221bc0438a9714f2494c39488a10c2a138a049c95d12c20e3c22b81d8810f0e9c1f8407d89223f8c72f4079856a0d72037cdf513ee397a030c003092a21fa013c4e106ee163200ec36d0d9a1344438886f10f60fc426f8a9714f21dcc9298b41046e368c1ea4011800606b40d1904b10fd003616180038022038414a8011024a0af4006842b007a000c07780e1056213c2001c003118a00440074003802204940b580e1000604e406c851b0b3d003600e855f00221c9c001813902d6038409283150b9208f43eb87e3001a30e43fb87f5152e29e41a4857106d2113c013404b8b56066200ec0110e4e000c09c816b01c2049406c801d0396167c4408a7908ae113c3c58a730386012a013c611025200aa008c355004e021c4ad800312aa25241828011129623144a68b27091a21c44378383152e29e41c7802f889e05fa013c0270412009c1aa8276804f0d54017800300de0df4053807900fa01842cd85a30126009c43886cf0f8246f41cf82b108c62fdc13c8cb4804f00f41be8a97004e1a7c5b08997126e08144c140938382267a030c00300de029c03c807d06fa0d5401786cd087621c454b83490d3e17dc030803d0d8a135c01389970cce2dac126406180de000c1aa86cd10e22a5c1a485f715820df421d84d300f2029c0178553031601844cf8159223a0ac4036871d268e14640bd873726824bbc2a6407d81ca03ca03cc0a700de0d5403c807d01261fdc44883ad19fa19f46b1409380fa029c03c806f06aa2a5c560857106920da43088679015a024c26b80f8815b01f4053807900de2a5c1a4867f06aa0da42b886cf10de21ec55a8773037212cc0984093875a0bfc3fe845f09c501f60538079012601f2053c355005e000c46280a7015a1b14067859b028e1aea067c0ad06aa00bc462806f06fa000c3668871152e0d242fb82f5232102b6067835504e5029e0678355005e23140018991014e039c43880ad06360512067c355005e23140378553019e166c15883ad163a2b2c55a81930d9e15f42fb82d2819f033c0cf806f06fa0d54366843b012621c455a84d308aa2a5c1a4869f0bee06d414d40cf833e1c9c1aa802f118a057c70180cf12be0b4c33c8a7e833f1c9c0378355005e157c00190670565) (ReplayFast.packedGroup 6 0xad400340d58072257a043cb870005017e01c805f0eae1b344388a97010e17dc058c291014f46c44af40878006017c32a85590e3a17bc5db8b8704f6166435a80a1010e132c8ee836107e6086c8a582e901360712043c00d007a380c01c805f0eae1b344388a81010e46f454b887b0ee621bc53c8509067a25bc4c089b5133e3f4c1f887290486185406382d68143000c5c385ed081a17bc050804907e6086c03d82e88143040c90580a0810f000c01c805f0eae1b3443789f514f2195401e845509ce029c8f18509067a08aa02fc0030caa156401c85b50032017c8de86cf10de29e419e85090b1e1ad404385f7168e0d4c276836509964a2409680ff0d31021e32a85b50ab2163c35a871d0bde04ec40c81c91c0a001415288b10b6222a429d84ca80bf000c22a805f168e02ac2798be680bf000c32a85590bde2e1c09d8819014607248418e0480bb0ad41d9849b06e60e8201cc03900be231402e803d11da021c3e08871152e23dc26b8429132e25849118998810f000c02f805d007a23141f682150bee0cbc1a98b870d9e0d9443880f30e162a0454b8729011a376c4b0405d80be231401c80870f8221bc53c805d10e22a5c1e988f7016e138405884f701ce1c1428880e101a9039e02f88c50072021c3e0886f14f221c402e8a9711ee0f4c05b84e1016232ac955815d0e52039c2d18932810f000c02e805f00720fb410a8e030bee0cbc367835310e221bc6248a9714f20f4c78c92aa80bb017c462803900ba021c3e0887110de2a5c53c81cb008203b41e7901303b905a636780ed10de29e40e5405d8006017c2d6842f118a00e470180870f822e1c438886f152e29e44fa81690bee3764955811901621ca449989810b4601720b4c00300be16b42a98d070afa0f840d580490b564cf40508119084e02c405a8b888163017c462803912de25a40ee8168810f000c02f88c500720fb410a85f71bb20cbc08c86cf10e221bc54b8a7913ea4aac11581691742032c1cd933480bf00e402f803d02f6021c1fd84d701722a641fa408782f6021c160805f007a00e425884d7016210a20bdc087058200e40bd83511de6141a0bdc003010e017c36280390b7607941f5849510e22a5c1fa84d310fe1d8c323840e810f017c01e8039010e02e44388a9707ea135c21483fb0163258408f8998810f000c02f86670ab200e44e683510a0e1b344388a970fd60fd42698061170e01ac148836503ae2edc0d385ef0bea108c151406b8bee3f84382860b0bde449410682b505c5017e01c805f058201ac05c8871152e0fd41e983c702ba06e4624406b800600e402f806b170e07941a885070d9a0564438836518922afc971890a80d70fac438886f152e29e44fa83d3078e084c8cf882280bf02c401c80b900be01ac1a885070c16021a02fc0b1007202e44388a9702ba017c15a872912f6001c4bb40b98d9e1b3424683fa80d700e47f085f70162062c438886f152e27d41fa84d3017201ac11540b9800616ec2ac84a300420c9c05c80f10bde05ec86a40b18006380c01c819f016207941a886cd10de29e40c088a112de047c4c040b19c0600e41f5886f14f227d405890610455067e001803908aa2e1c0cf83510a0e1b34438886f152e29e44fa83f509a649840e288230456182c19e82910a120d9426484cb03ae0b94206844500f5067e001803903ca0fac438886f152e29e44fa83f50456134c10986470b760784030405d80721f044388a9702ba12c4148812b10de29e40b4872906ea24cc02e897282d325744b08383005d021e01c808712d105761e7872903b9021e01c89c3135e25ec16c8086821b20e41e9407d832a270a037d1f10c1610d2035c06b00de248a020c99f00822582035c07d0b3a01aa073c37502561b3c4378a7910e2210c07386491e320ce414c40e7932e017449e40cf86a212c2056c04d123101f653c80cb00d6153c03e891e80d701bc493405f80721b3c4388a97150225bc4b489611fc225948bc84af0b3a08b202cc4550ab2011c27787428017002c4e1404191d6266201cc5b308a200e4045865d0eb605a40dd806b0d56024436486c104a21edc1e0815d157a0cd201cc19f01ce01642fb805f03f60714367835310e20d9454b829d0072312411380030b66027c31e4039800601642fb819f00be07ec3678871152e0a74269886f13ea0d4c1b280e7038a380c2d9861b0072458c11581bf0082379428486b5015a4a2a02fc0590bee067c02f80cf0d9e21c44378a9714f2072c14e40cf879e08440ee405f800611440cf80e70b662e1c02c84a3036e17dc02f85530c7a05f405285d109da142428c810d03520d4c1b280ce83530f3c0ee8fef0a81017e02f83cf03ba06a439488870fc6121447f41b78bee380c30d81b7007209cc14e41b780062d1c052817d0c3617dc1e185d109da142428c85150aa21a6c14381b703520936773835283530f3c0ee87291fde093202cc19f00b207ec367886f14f206a40e580ec8353000c0cf805903f61b3c43789f514f2039c0e281350b66017c115855326ee093c7cd833d00920d842d580a1086d01660738135033e380c22885b30946016412782c104ea06a2127c0030aa64dca0d4ce030582017c1e781a903ba134c268905b06de0a245d58af080bf0b0412740598006128c0738135033e11442d982550aa6)))) (q (q (q (ReplayFast.packedGroup 6 0xc2c183403b8a12174201cc321126d0076183832104dd005628a8014800f00740ea801d0076007414f800705de275c438812904c1001e00e8261000e0ad40ea81f310e21b3c24880910605001e00e81d5003a001c46282f700720bbc173826107760c1c0328003118a0bdc2d683b51e322d0418b8647085e332c0248b27017a0464437887b0f1e27d43b987bd1f7e2dfc413809c800f007401c82ef053e275c43789f514f20b9c1308d231b261214003403b918a00ea01cc01d03aa00e400e82e7077601d41304039803a098401c80418322055a01dc26100730bdc15a8392804f193c194401d803a00e4013803d007601042988871152e01ac2fb82f50d850106001803b003a00e4065804100bd016606a80028083000c01d8027003a154c01c85f707da195c35d80788077009c3628cc50039009e01c803b00b214c44388a97004e0104788856d000600e400e803b00b214c44388a97004e010426b829d0bee0fb435d80e7028d009e01c801d00760164298886f14f221c454b818b004e0a7414881c109a60d949ce80030aa6084c19e86470a1201742f6835f0992376409782b90b550176001840d25de46ec2a685471ba2494407f4027807200ec02c853110f61dcc4378a7910e21fac54b805d11ee0f4c06691af0e0a02dc0138691074e0f5411b823107ad01760018039003a00ec02c91bd0bee0fb435d853110de27d453c8871152e2a042e9899100ba084c309864d0126047c122897280d7090414e40598072016401d91bd02d1016601c803b00b2029a02fc03901610166001801d007200ec2d4932300be093c2fb8a0d23760d848de86cf10e221bc3f58a7913ea380c02c896f137a267c4c080fd06da181c15a8b89063201ac54b802680d71e043d240598b561d7419e403b803a00e402c803b00d6057435d86cd10e221bc54b8a790219057600183ed15062b3c204842d004a01245c386e104ae1c2a06ac0a905720a82035c03900d600ec00e80a10d761b344388a972556016406a88eb22a9028600185af159e06c46a9832f01560282096c4cd035d01ae0018039007600742fb83ed0d761b344378a791716016201dc00300b2007401c85a9049e35e402480ab007601ac4408a79171501ae001829106ca2e1c014403b800600746bc85a9049e0124055811900b219dc2fb8dcf03562e1c08a8e03025a1b3c438886f0fd629e44fa8ae5218600a4115819500d60d9479f860900762a5c292412d8006122c8e040598006007401c812d00b2032e4438ab50d9a1b3c35d8acf065d016602c812d08aa007401c88f707a6134c065825f0d9d032e001848b1f5e0cba02cc00308aa007401c8e03132201642fb8dd9015613cc240847d0af2122c050cb87049901660018455003a04b42a9803907da016438e86bb01961b344378b8714f233f419e86470a1217bc13d85930aee075c050824907fa132a096c00308aa00742d4824f00be35e402480ab09e6120423e848b0d9e21c454b827703560ae46e783650bee0a42081cba102fd03ce414851280f301e48d740ed876a1412073c8eb12bd03863be850281b709ac4e140cd8c22181c4db40a38146000a065c00308aa374465d8239090102b60df850e80d702b44b7405f8b52093c32a82cb1b29007600e80390666032a00ec05f00721d5c00e806a80bf0074160803900be029e05391bd06a5032e00e803900d5017e001805f04d200741608039014e0d4c24580be80bf007401c805f066601ae366806b10e1017e00e803900be01ac438853080d70b0454b80b080bf000c00e82c10072017c2cd875712be25c4053868f0e520d4c443848b06621f8c05481130022430c15782a51c060bcc0df820280bf017c00e82c100721b34258887110de137454b8a79052231240c7896f12ba0b241bf852480bf00741608039005e029c1a9402f8006115419884e723c5007602f86c5005e156401c801d019a297200ec039005e0ccc3668871152e1fac02f80cb0cce1c9c00e83f509b6137443789f510ee216c2ac85d3039e0354283806b0e523abc15a80da8197199c1fa8559135e01ac955405f805e00e419986cd10e22a5c02f80e112dd017e01c802f003a0ccc366898b11d6017a017c01d0ba600e433b808b019646f401786ce8197022c01c8991011600e400e80cb0eae1b344378e03202d032e001808b007216d400c868f1c06405c440886f0d9e122c4b8833112be1e247d7405f801a08fc4b2405d938601744b4402f90e221bc54081951945007601c803d00be0ccc366887110de2a5c53c83f509a6032c2fb92ab052204ac07680e7237a00744b7895d12c2259491c802e81cf00f40c584551322039c19e40ed8072017c01e83330d9a21c454b80cb0bee4aac283899101da46f4003895e81db003422e805f00720ccc3668871152e032c2fb8507039e08ec95540e78a1206143d684cb09321cf4072401d80720ccc3668871152e0074070c9811386116c4da401d80720ccc3668871237a2a5c1fa886f14f2007495582910e523abc1da812b02fe25ca00ec039066613d400e89af2406319c4bb401d8c1626644bd82d90039032e02f803d00720ccc3668871152e0fd4269886f13ea29e42e980e1237a257c065899081c3000c38e803d0316115402c845323c608ac19e85090305032e4fa8a79019601742a78995000f) (ReplayFast.packedGroup 6 0x36006823e800703ec001418d801a06320fbc1f700050a6e1cb800280d301a40014299855a000a14accad00050a263708002850f1c2c00140c98192000a140c2bb000509f6485800284ef2b740014275a8c6000a139c00d05ad05260a48002842b0854001426b90fe000a014c029000509867c6800284bf2f0c00142599ce6000a12bc27d0005095668d800284a30d2c001424d8572000a125c00d10f9027e04f80028227044c0014249885e000a122c2df0005090618080028477129400142399aa6000a11bd33d000508c620e8002845b0fb4001422b865e000a113cf0f0005086e24f8002842700345314211a0da000a101c4bd000507d683c800283e7336400141e9801a0e1a0f2d10f00050786694800283bb477400141d7a3c6000a0e5cce9000507060eb800283773fdc00141b99f7a000a0dbd05d000506ce006838883633e7400141af9f3e000a0d6cecf000506ae766800283532a0c00140ab8156000a054c0a9000502960528002834f0b74001419d801a06720d1c2e90005067e175800283030b940014095801a02520b6c38b000505a61c6800282cb06cc001415d834e000a066c1ab000502fe0d6800280d706c400140538346000a00ec3270005005e00381ef0006001c15b8053019a005c00e82e700d6059406f4017817e264400180bf000e0adc02980cd02da166c127816503fa4c8c8de86cf10e221bc53c801703e205a200bc15d06c216ac00b8a0c82db000c05f8007056e014c066806b03fa1b344378a7902ca05a48de922882cb000c2a985a926e60adc0548d791f3a00a2035c003000e014c2a985a926e605746e78a0d03560d842d58017802e01aa0aec0030c3618f41c68109014a0ae4767411f86fe0a4207cc3ad12e50336001832703620cec07c40bf80a6001c22880030b7e08542a9824f26ee3e7402480a50572041405f8655221d02fe001855326ee3e742df824f221e000c30d85550a5a10bc9a540978b7e154c127809701330d8400b4097800616fc9bb93731f3a012408480a50572443a029c0bf012e0a7c04c801d05ce0e7422680df003a09bc70d886f14f20c1c17b887b0ee621c45408abf07923ce4230800709a6005c18b8b7b029a014a04bc0bf03aa02fc14f8099003a09bc70d886f14f20b9c0038097023d02fe0668991000602fc04c80cd0eae07f4366887b0ee621bc53c8871152e001c0ae8165087612c425a83650bee156432a80c520562fa20b2c0c709ae137421484db132a48e426687810ef60eb43d5832902ea234a0aec0030eae07f43668871152e001c0b2815d087505964c3875703fa1b344388abf000e134c00b81e8817f000c04c80cd0eae07f4366886f14f221c454b8abf000e02a424c80bf23c6120c0b281151d4a36fc7e58d2a817f000c15b84d3209612d41c5906d25d62aac05f4165800603b424c80a9000e478c24181151d4a36fc2858fcb03d209c2076c00309ce11548f140cd813203b40b2816d06de03320b6c1fd02da060c258829d03022d320b6c1fd09ae10a449b899503ea386a0b2c003015202640fe8451000e0adc2d9824b033e412c27c906d19d204d435386ad034e0b047e3853f0a4e05940859001074605b20cfc0030152128c15b87e723c62ac47ce8ce90d6a2edc14040ed8006026400380ed03fa1b3c438819f06de02c40d0801709d20d847ce821d2585067e0fe86cf10e22a5c003811f033e0a7425a85f70269067e0fe86cf10e221bc53c8a97157e001c269801705820d4c0d4817b033e063e53c81fd0b4224cc49e9239031d06a61608a7903fa03fc2b1819f92ee26b40cdc37f031f02f4221418588ae110a0aec4b506ca06840ae801780060adc00b40ed800e047c04c915703fa001c08f818101da12c40c1c5f7026a0b020c0c48d02f724dc2d0899481db134c003811f079e0eb422884a30d9a21c4437887b157e29e43b9832b0a1215240b783d70e0a123407f40178342005c076415d83364b0a094c56304e1047e00180a908aa498427984ef009233a40d3811109790266094811f1a1a000c00382b70226260c3e7815d013105a6592897282bb000c00382b7022646f20a3c2c90a490336066899e825f07c428588910655047e08f81299a1a075208fcd0d1322000c00380fd05820adc08989710f9e46f4367835310e221bc1c0837f152e12d44c184df0ef629e44c4832d077104364388abf210d03fe039899481fb000c15b82590342005c1b080ed8b5600040cc840d184102463678a990969005e00181a1002d01ae08884c0802f0894855855d1f3a187c3b74007800e015c00381fd0006005c10a806a802f001c0fe801700d71f3c0034017800e017400b803d1a1a035421985070c1602440358887156a2912073c48d1329033626b8c2a80ef000c04d807708e500e601c8972812725ec190893e802f001c0fe800700ae000c00382fd1c06292402e8091012608547c683ed15061af435b85f72376148400b86470392084c578889109a62a5c03580150991024e04880070126033406ac4330b3a5102066c007142a0174524809308661b2c438886f152e29e41858ad1014e25ca065c937064a247a05bc015099502c655f8d2a814f03b4525409b8d962a641484093800e07f402b8d0d0f9d02460f2800280f31db425a407599ca000a032c3110605017e04d800280bb)) (q (ReplayFast.packedGroup 6 0x1eac79c81c302ea3cac0e883da8073156415f85f7024e0cfc06290010b56017c213402b828a075200dc017000e0afc01c801b0b3600ac02c80930aa607d43c88871152e057c14e85a31dfd024e02c802b003600e400b83fb01aa135c05c8a9905390166015801b0b3600e400b8007057e17dc02c855303ea03442bd857d0f221aec1f08165019a21c40d8805f0092057c0be81050b46050456c893680b300ac00d8039002e001c1a8833307ce32bc06a85d3040a135c05c800b272215d44378a79016100ae00d8017000e0afc0898351028a1aea00dc039000e0afc015801b026213944b98d3b10e221dc54b885b05220d9402c899504ea020623f893680b300e4015801b09ca25cc18584b109ba04c408d8d3b10e22a5c148837f0efe1ecc43b885b157e01547518c1e80ab34ec4388a9705220dfc55f830b11720d7200dc02b0072005c00382bf022607f436684b110e221dc2698a970f86075c148811506ca09f402c8193176e2e9456b835b135e412449d808102c6079c004801b08c900ae01c8017000e17dc04985fb0c22184c01580550aa608b40fe86cd10e221ec54b87730166033c17a899717ee198c04a40cf83fa00e43098611133e0a9c2468095812a3c42059c0a90052011c0b281ca80530afc014904b0291015601c8007002e024c305802b0c2618442fb83e7272225dc3338b6b0d8a029418580b3195e0a841d184d7091a081404a8c668057024c30985f70072005c39380cf00aa142c070822d03fa1e441ec88710056193454b838f0259038601c850b019e015400b8caf091a0eb426a40cf8126182c01c8017000e0afc054811303fa1b344378a7910221564058850b1e7e0fe432381152036430a058c50b04e1015604986110072001c19b8429079e25cc22c850b00aa092a049c5f70072005c00382bf12f604c4054811301261b344378a79164a270c36280a507ce154c6708115052a03341f281ca814b1b142ac8667067e0a0201cc017000e0afc07680f10072166c1a886bb0aa603443c8887110de2a5c53c80b10bee0a7414884d306ca02946ec80cf0b4624cc49b86df033624f2067c01701e200e41a880070b361aec2a980b101da0afc3c88871152e17dc14e84d305220d940528dd9025621bc53c80d1007a270c4bd899920ce3b1c4db837f0652193c0bf40b18af615f41f0816503620d840528048807303c4076803d002e031c0fe879110e221dc437887b152e216c572877302a602c425882910256033c0de803913021b7c1bf82970f021df43d581e307b605d4941814b19e100e6003801701e207f405884b109a603b43c88871152e0a441b280a502a621dc42d80cf037a04ac01c886f14f2040c227837f01c1040e19b893303d208bc73f8049050637aa052c109014a05f40a040cf825625cc49b841906fe138a058c153007203b400b80f10f2221c443d8773152e07f4003803d018e17dc3088613005602c44c086df223a0e3c14b828300da1e040d88143021e1eac6f3817513f502c600b803d01da03c40fe879102a600ac3098871150221bc53c8a97091a12bc081402b8c2618444378a7912e6267c1d6844f08ae0fc4015403981da005c078879110e221ec3b9887710b62a5c55f803d02a6067401c816f019e0a440de858b13021b7c270837f1f12307c058877b03be174c123419d81da005c078879110e221bc53c8a9703fa00f465793910c16184c4bb838f089e12340bf415381da005c078879110e22a0443d8773152e07f401e80c712f626648338ec702a645e4121838f04e505be01c815301e21234412809b10e221bc5408a9714f22b9479a81bd08ce0abc246882510de2b9453c846710e22a5c0de809b15023cd443b885b000e0cdc49981e9052639fc3ce864d195100e60a980f101da00f400b8973007224dc4ca899f0f8212c44388877152e216c148923908322e520a9c0f101da00f400b80c7138625ec4cc893f01263b1c41284b122f2026c438886f10f613841bf8a9714f21dcc0bf87811146115c14582ac81e303b400b8007057e0074130819d0b360ccc06a84a3004202e40dd887110de16ac54b8a7902a60a7426980f10b3a162c294827081e3005c00382bf003a09840ce8333004200f40c584a301da035405c8871152e166c0dd85ab02a60a7426980f102de0fec270829110f61dcc4378a79138625ec8338ec706fe0f6c194826302fd054e15f85f707ce049c0da810f2562054a0cec007057e007413081d903fe067415989d10b150ace2468825013621c44378a81152e29e45728f35037a119c157882510e22afc158c56312ed06760ff81d9000e0afc00e8261039e03b401e8973132a267c07c8d3b10e221bc55f8a9714f248e419484570ebe1ec40ce856683ff076400382bf003a09840768017133227444d741d9800e0afc00e826101da00f400b8caf27220764305861312ee2094246830b075a21bc1f8817f14f2113a0ecc007002e0afc00e8261024e050c01e939101da32bc063897b20ce10cc4d7882507e2185c0ff886f10f607643d48a790ee605d457d8328855f113c2474131802e3b1c09842ad8f562dba153c4d708521c1449b899f01f243b2096c6cd10de29e409642a1802e0bb44c5423f803a0982067c01703fa033a093c5f700da0f9a07dc2bf08aa1afa04ac0c7169e049c3bf87950129) (ReplayFast.packedGroup 6 0x22b41bf8403271500ae003800d003e020c160801700ae12c401e917110e22a5c55f802a81071b1401e8559014a199c14084c718d60904028c3bf0011007e00681ef000d003600b805103f61b2c4388a97001a007c1e38365010607dc0034067857e497405b404383160392006c083003e005c02881fb008648a4065899f132a00344cc40438106005c02881fb0d9621c454b801f000e0afc0e2806701360a741b280430b560fdc0c0404389a6001c15f80430332088c92e84c5088d010e00380170996010c264930516d610340db82a280cf020c00b801f038a352c2ac8007057e17dc0938b6b0e3a043c033843b06ca49ac66190ab043a16ac142818106ae04f43a540678bee134c03387370b5610340d890aa8107005c02881fb0d9621c400f808310de29e4189836a8107005c00f805103f61b2c02b886f15ca29e4041805d01b6039c914809b01720dfc03e899e8107001c037855900a2005c0fd86cb10e22a5c15f85ab0106026c14e836509a60a1466190d50332088c92e84c50be9020e003806f0b56005c00f8057057e17dc0938b6b00ce10ec1b2926b1986087403bc361050901be2ac82bf00a6071c933406789a60662028c051003e005c1f5886f14f20dac00b83eb062621c2028c017000e0afc2e98051010601bc03389b5125a12440e2807680cf007c00b8d4b0d9a21bc57280db00ce005c6a5800c810701442e9801f002e073c03783eb00ae21c443b886f09622afc54b885b14f227d457284dd09b60a4406d80e706fe01f44da892d092222b4482407d889e04b2037c01f002e4e4403786cb10de2b9403e860b00cf01344914051800e156400f8017007201446a586cd10e22a5c1488365000e005c15f81c503822edc15584050bea103410d405188aa001c15f8559002e139c07581990186088c06480a30dd900e62ac80fb08aa0afc2fb812716d6043c00084ef09e606c404180488003010c0008aad081a089a00fc01700a20b0404481fb0d96026c438886f152e29e425a812b003e136c21484d706fe267c4cb82c90ef5007e02882c1002e02240fd86cb10e22afc54b84b5013603fc26f812b000e0cdc00f80671a560b0404d837f0d9621c454b8abf10de29e42b181851359007e0288017011207ec3658871152e12d4160809b157e073c07f84df0256015c049837f003e00e4160809b0d9621c454b84b502562afc26f837f0ef621e43cd886f14f2005c2b18923135a035c1dc40b386fe1dec078899080cf24cc4bb806712f1022604480510582005c0628d4b0d9a21c454b829106ca21bc53c8abf000e0afc69581c1016602c2044c051058203140ab8088818b01441608677002e073c06280e118a20cc4438886f01362afc54b8ae5096a137426d80e706fe1dec078802b136903c653c82c90329039e00b8981009a246a070c017000e0afc228805722e212c443884d3152e08f403082910cbe014c0e3855b06ca033e0bc8415034631ec34680ab044201242388430818b01441608017000e11540c884e718a203ac438886f1f8e2afc53c8d2b02521424265813b0221024e00b917110e22afc02882c10561014633b80170ba601440fd86cb10de024c04c40b989ba0e0421d4099800e01662ac865516320262028c0070caa005c02881c500b2005c00382bf067e028c12840958ab2195458c904b092a0184224877080a3006c2e98677002e00648b8886f03d608ca00dc00700360142049d229032a267a044c017021a3142033c14d03d1017600b8caf2452102c30580e680b3187c10d4051857e11540d281a103622b5c5db81c08073005c0fd89b5042611ca015c4dd09b6019c1098564803703f40034017800e0afc00b801b05de00ac1e585a300b900ae00d80070072005c02c8307012a21bc53c8b2505ce1b1415f935900a221dc42d823f083e191c01584cf03aa0afc11f902104f643ac044836280b300e400d8007057e016402ec23f04dd014601c801b00ba005c1778307018e001c15f83370bee0144137829700b2024c04a887110de21ec5408ae50ee6154c9ac80b905ee0f2417a850d05e20c5c2ff80c503661df421f40c587920bdc26c8f35095204841ee40b98152045414a846d0292093204ac01b007200ac1f7409380360144137805900720174173802b01bd016600d8307002e0bbc14b805d018e00f402c80ed07dd0166437887b14f21dcc04940518072006c10a81d48073006c02e801705de0c1c063829f0d9a21c443b886f10f62afc540881b10b61f0c53c8ae50ee600e4137829700b2107c0498727007a1b1404a80b905ee0f24762850d07d201442e9819707a102e600b801b05de0c1c01c826f00ba1b3443d8773053e21bc438881b10ee216c02c841f018e29e414b8093000e1b1404a90ed06ca0afc13e80b383262e9204ac03d0c8e0e8c1d4874f0a1216e41a04093860e0b9c226844f08ae048c18f83da80b3006c01c826f002e0174366887b0ee60a7c17780070bee0f9c306860f00a20e8c2268b6b015d014600d8307002e0bbc14b8007066e43b409181b28073005c00d805d0d9a21bc53c8871157e0c1c0038039164a0b9c1f4820503a900e60e7801700360174366887b0ee621bc4fa8a7910e22a0455f829f05de0c1c0638007057e00f4173844d089e09fc19486470072115c089878b00a20bdc1e487b314e6))) (q (q (ReplayFast.packedGroup 6 0x176021800b001a011e00382bf26b200f400b84cf05ea189403f81b1050d010e005800d000e0afc9ac86c50aa6005c115811521b201746a586d110e22a5c023804280bb0afc9ac8115019a0294312801f1bb101362c686630521011e1b281b1052213e42fb81488087001c0068017057e0a1c0e080cd00f601a2005c00d002e001c15f800b06060b9c02182f70926154c03286d110de29e402382ef089a0ca478c8647062e406c06f805d050607140d88049037208dc0c04047802e002c021806505ce037c006800b0086005c18182f709260194368886f05ce29e422683290c8e0c1c2d4824f13ea001c05d87df06c2205435a80eb0159010e005802d8a3e0032005c00b05fa003400b8007057e09846a5400b808600b400580170d9a00341158871152e21bc462807112e2264405c86cd10de29e44388a97008e01344db4071918a26442d4824f1af2012408c88c50cee005c1158a7912e20654026c2c90a4a2cac08f4043801a00b400b822b0d9a21bc5729229009a267a016c04313021b344388a9700e2267c1c7800d001626f400b892d10f21e6c115887b0ee621bc57289f5108600b46c380bb14b6144c1d48829102a2cac136828e80e3010c09b800c8087003400580170d9a21e43cd822b10de29e44388a9715022ad4021808900a2115c04d802700e20e0c78c844301f101c600b86cd001a08ac833899907e201c204dca79136e265c0fc8501069e140a044c00d002e1b3443c879b045621ec3b9886f13ea29e44388a97150219dc2d48051011e009c22b8089002e03e46418a6d01270b5440a408f802e24940fc80bb005a33f440a826d0741014600b8a79000e0afc4b98979123612bc05e83b916561e9c148817706ca01442f34089871e01c2021c017118a115404483590a12139c0214089802e001c15f85a9006601f66bc824f038a06c402480ab030100a600b891c8017005c366800d045621c4540800b005204dc6514029801a002c00b892d0d9a21e43cd822b10f61dcc4378ae510e22a5c0038059012626044e1899f1b0e0e0c016838f037a03cc3bd400b801a174c00b822b00ce00a403e800b1b2a16a413b808880fb1b344388a971502001c19b811b008e25cc788824b2045011e366886f14f202e403e4029801a1b340338017045621bc5728a79000e023c07381c50172011c01480db00fb0e0c03e40298aa6001c2d4861b047202ac0144067802e001c0498001038a06e402385ab05060d840d880490212019a000c2bf00d608b425086251bb216ac0d8810903ba196c92e80008127001c2a98017057e03ec04781c5008e024c0b480ab050d024e2a98dd9047201242c480e8811f02842fb822c809b005c026891e8113195413d8592810306c415f80808087132c26492ef008502066f3835b021248d2038c78711f22cac258835309be18ca016c017000e0afc0b883ab005a0f5c1b28051811a0a1a023c04702ca06ba019c06b0b820a6450b863d003f02ac0e5400d802e0034032800d003e0bdc00b830309261b2c4388abf00a200cc1f44055a76e02ba019c00d003e0bdc019805105de005c18184930d9621bc572887b0ee600f414f887115023b14003830700e2174c02a8727066e0204307820e81030c1c177877b03661e1c146825b074602ba038c01706063f3401e40558926023a028c00703de00ce00b800d0606007c17b8307179621c455f805107d2003414f801f05ee005c1818307179621c455f8051062e2dec33b803304de053402a80710ef5015602a800d05ce0c1c00f82f7002e0c0c5e5886f14f2014418b80270f0d01c600b800d003e0bdc181849322450156006801f05ee005c1818307179621bc53c845705cd00ce00682e7060e007c17b801706062f2c4378a7900a20c5c013829f10e22afc5bd887b0ee621e43cd83230926001c19b81cf089a0c2408b80550f0e1f343bd8173006501560b8815524960632013c3af004d0146006801f05ee005c1818307179621bc53c82e700aa0bbc2278071099a1e1c0284071801a005c181829f003e0bdc249830706462f2c438887710b621bc53c805505ce0bbc227887b0ee62a0402e826f052e115c3c3808100e2307c79d8476810305cc79a83dc80bb156400382e7089a01bc19483090c8e1424142836102da087446184bf15ad01562e9800d003e0bdc00b8303060e2f2c43782e70926001c33b819500b10146006801f05ee005c18184930d9621c455f829f2246097200fc00d053e005c1818007003e0bbc183832313ae21c455f805101060fa2028c00d003e0bbc14f801706060c1c19189d710de29e41738051062e113478c4051801a0b9c00f82ef053e005c18183070646275c4388abf000e113483080390ac500ae00b800708aa139c075902908f9007e00381ef002e003418183070646007c003833705ce1b34438886f103629e4285814f20c1007e006801f02ae075200fc00d03220752006c01f002e00ac0fd800d007a48a4365805d12e626544cc887110ee2a5c42d8081002e07ec04d8381123e0c8c01e811b06fe1dfc3d981cf00a900ae003800d003e020c01e8017057e015c0ac83650056073c0e281c1047606045db8069174e02ac1ad8051022900ae006803d000e007c04182c1002e015c25884db02b204ac8b8886f15ca21dc42d802b124626b44d7843512ee) (ReplayFast.packedGroup 6 0x137c27080270ac615ac0e9819703b6005c3bd87a90052224c44c87e30ee607b417c4029800a05ac215805301ed009e0028007062a05ac2158831107629e43b980f708ae11ac327801711f100960028007087a0d1413c82e0804700140038d0d094611440b5803d0856016409a843d168e00ec7f7400d800a1bbc0028023001a03740b5805703de10f41a283a5090d008e0038005001a037406c842b02d6008c02b831501762c94718889311220cc43f188430b660be40df85930c8e1954523815a80470014020800e803f001418a84550856007c0888046803f001c1b28529277500360028219000a001c0b580d9085603b400f8337164a224454b8843247200340ad80c1096a137426d877b00620a3c027890c801b007c07686550019007e00280ed003710ac0b5843d074e0d1404240198362379c084930503c20122006c2bf0152006482584f90422087400681e08033075c08a8c6b253a1dc200bc00709be13843be400d8be24a742084007824a00160038017000a166c006801905de0f2c2d1822b0aa609bc0d5806b0352007c21690b103960bdc0468b3e8033001c0f78017003608ac00682e706060c1c19180050b36113405d80190d9d006e00682e7002e0c0c1838323089a41840068005073a075422682e7060e005c181859b03220bdc5e580bb003321bc53c89f501260ca2006c017001a006411580251a961b3c4388a810e5a00f400b800d1a96006411580230d9e21e43cd886f15ca29e44388a9715022ad4012801b000e009c033846700a2026c0fb844306ca18241484027804600340028b3d0dbd0096011801b001a1efc002402380321b74011800d1322005c6a58025003208ac33b802d0d9e21e43cd887b0ee621bc4fa8a7910e22a5c540801b000e07dc0288365011e0e3c14880270c1205fa012c01b1305008e002859b0032093c2a993770092001c0d8800d002e071404f401b80320034002859b002e001c15f88c500fa1aea00cc00d000a001c1a881ef001a001400b836f00320b0400d81fb02f6352c1a986cf012221c4437812b152e29e4017818f06fe00ac4d6401b801a00143ab8351002e008c00382bf038a04fc1ef81b1035e06040558471014605741104019801a001400c817b002e07ec1a88d4b00590066006800506a21d5c00b8023000e025400d400d802e001c00c800d00d608b40d4801f085a06c401281ca801b003401e8019000a005c199803503f60fec26b80390052024201cc205000d00d600c80050666003436280070b36005c04182c107d621c454b829d09a600cea248060801b003400f800700d608b40d4842d0396005c00c81b1004b0094204829a804b001c035822d035210b40e582bf04c200142cd84a10489007e003806b045a06a421681cb002e23140128288801b00640028017001a0b0400f81fb07f600a41a980910d9e04ac4378a7906d616744e189b712f60dfc015c02702fd00a606a8004803f003400c8005002e007c1f5886f14f22b941b5859d01b5007e0c580050666005c1f5886f14f20dac2ce89c306b2142424a802a801b00640028017001a07ec1fd80d310e22a0400f872d10de2b9453c8871152e005c003806f057e00a4284828509a613a41b0829d0362020410e80bf0bee2d7c935402986564a1a00fc4211369003600c8005002e007c1f5886f14f22b9406d859d0019007e00382bf00de045400c801700720fac08880a310e2109c54b8d35053a134c1424019800a166c00b8007057e00642a9824f00d608b40198277141218bc0b481cb260a007c1348228803f001c00c822d002e08ac8a4887110de27d453c8a8100d618bc0e582770066073c02180288033001c0f7801f006a0064160801703f6015c8a4809106a621c443784d7085213741bf8a9714f2267c0a38996803300d400f80190ba619dc00b81fb009900d604c82c1002e007c0fd8677039e001402b914901220d4c438886f02562afc53c89f50052137c017837f006a20fc2d282130ad5014e22b890c805f005c02b809109be4524438884305820d4c0958007066e25e40f48235063900a600b805712e6267c4cb80f9004e115c4599120803f005c017801f00a625c402e802906460cc40484053803e00bc00b8007057e015c0f5809109160194029904b0022068c12c80a3038e31ea029c06508a2005c00382bf04d608f42ad8053038e197c0674065802e001c0d8816d07be14cc27c80110906222411e81a7038e1a54951401f805e19dc00b84dd09b6007c4b8833100ba0b0402b914906a602cc437405d802e0cc433b85d3003201360719148803f134c00b800703d61144030823d0ab6014c0e3865f082a31ec0bc868d11e2007c024402f802e006c02b802f01220644198402f802e001c00d80570582115422e800509a606440128971005e0d4c1b2812b06fe011c08484e3082e0124152825f038e0442023c2bf24ba379c55684ca8087005c0fd8dd6805b1b3c438800703e20162006c0b11369002e0b38074800b005c00382bf001a002c01e822b0d8a4d640218303005a0bdc18383230da221bc5728047099e2ee42848b4321ee19c492080050216395a023c00d005a011c005402d805a010e005800d000e0afc9ac8017045600f4021805d00ae1b444388a97099e01940268365050e07dc98281ad0459019600586dd0019)) (q (ReplayFast.packedGroup 6 0x2dfc0c3821501b90006002800f0006000400380050012005c008859b06a2006c07784d709f612d41a28887106a202c00e401b80060014000801500220d440b58025057e006c82584f9017e072c12c846f174d006e00c800300220d442cd80328023005c003800d000a0364008801b01dd00460028001000e002406c80111f9212d2008c019000a134c030855b0022061c2dd89d880230014004800d02d6004475b80d8802300040018009000e001400b801101de135c25a8887106a202c00f859b06a20e641a2801d800e00140048017000603bc06c800f09ae15ac2308469032607ec046801d0042067c103820b02da0724154401f801a00140038017002203bc06c801b89ae0dea008c0030032000400a80050c8e05ac00d859b06a20ccc3b18115004a0afc5d38259092a018427c80110395006e002800f000a002406c8fc9001a000c0028001000e005c0058015003205ac325864701b2116c59983c7087a134c26e836506fe0afc03085250ab61e1c0a1821f00c62d8c2cc8e71038100663628014802f00f400ac005001e002c0018007000a0004006800902d610ac02d831501ee224454b8cb506fe2bc400c80ef002e20f41b28ff9087a0afc44c8773112a216c269818b002a154c2af85ad01a2006c2d381cf052e07dc34383db0946110460a401b80060004002800d000e002c004816b0856016c07b8891152e225442d834d0d01006600286ef002b0014005800d0856036418a93fc80170004002815a801300040038003000a18ea000c00500120404002842b02d600042858027000a1bbc004400180020afc004800b0c4a37640d88081021249748558ad7155a16ac2f1835680170014007800100da043c15f80090ab216b468382490afa0f8402480cd010216ac0054001800a0024080800d000e001421e80090002061c215834502d61abc1b682971e820e443fc87f70fea08343f18a970fd629e447f8f2b18c60dcc05a81bf01ea153c11880ef022a021c0518426801300546ac8007001a001400180d9002a05ac000818700360e8c00c86af007e0d941df83bd0cce00f42ac827b039a17bc56b84c70011006e00a8019057e199c2ac80548033001c002800d087a0364000818717c605aa00ac00d000e001400a842b01b200040c3816b0686062200ac005001a001c00c82bf01b200040c3816b00360e8c357803f06ca007c00a926b043a089403b401f8cd6000c15f855916d6088c92e85f50222103401b82a28037000c002800d000e00040c3829706a2036404084e90036191c86a838506ca099200dc08109d20afc2ac8baf18d6088c0254019800a0064077843d08560d140114019800a006c002843d0856006407680dc8033000c0028007001a117406c860b00020d440c380bb061a364c3f08abf152e0a740398caa8003001400089cd001d00060028007003210ac00f85af045a01ac6778dd900520afc00081cb047e0234055822b241a03ba014c005000e003400f816b087a0db42d7842b0032073c2ac82911ff235bc7f788870c9a05443f1878f0f7a027404380d0803f001c002842b003e006401480ef2046220453c8b2502d500a6002842b003e00a40078005000e142c037801900c2134c7fe816a8053001421e8019068a05ac25b8006803f00140078007000a10ac00c8315005201bc00f80ef00562bc419484d311260a1440b85090a322ee486a802d01b900ae0068005003210ac18a802900de007c077816b01b2073c323864d00561f8c40b802d008a037402b878f0176410417c402d800a01bc0b585bb0856008400e802d110229e4195850909460a1427483610102290c9588160805b001c00e802100de16ac2dd8019053a134c0758199020e4ee40e48fd48057001c006888711260e3c91c81bd065a099a00fc0a30222007c1018200805300340038005000605ac2dd80d90032156421e834508b60db47fc88871102191c3f187e917f60b8c06e820d004200740f985f5140a17bc0dd840d00be0954151402384a6003400388871126029a00cc00d000e00142fb860b045a0362006c003000a04e2001c0230dba00140078007000a00340778003085600ac06083150265000e002800f000e001401185a9049e0d84006816b0aa64ddc02480030052037405d802b02b6030401682910e520d9421e8109003204740f2929d04ad00ae011861b04ee04d2014c007000a008c2d4824f0aa64ddc0248451085605ac2518097042a174421e85091fde17dc09a80c08047001c002800d01de008c26b816b005200ac04581ef018210f41b68f0080570014003802902d6008c00680ef025e10aa014c005001a07ec10c8005000e00340fd802301de10ac18a8133001e34340c14027800a001c077832b09d62242011c005001e001401180dd0176015c01e831502d610ac00681fb01de0ec406c85b3005200ac21e805902b600b4013890d23d900b600283150856221c44087e314f20be416a80f68057001c3508e5e8053001400384510b6617dc06081830e3a082445480590a320a9410b4027800e48e41c783710ef5008e002800f000e0014006803d018e0364686818703061abc011815b0052009c002800700f203ba013c0050d5e061c006803d004d00a6002800702b60c540b5842b01b2009c25a8ffd110e12148464027800a001c18a816b01de) (ReplayFast.packedGroup 2 0xa003c0058007001a001400b8015003200042a985ad118a03bc26b8809110e202c00182bf26b2133c7eb8005000e005c46280ef09ae085411584608007005c0058007001200340028001118a03bc26b8809110e1f8c21e816b0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477944 : (runProg 6 (evenMask 217) (s2477944,get4 s2477944 0) p2477944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h33 h35 h43 h58 h64 h91 h96 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477944 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,Z998,(R Z1848 u99 99),Z2758⟩,⟨⟨(R u65 Z405 65),Z3873,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),(R Z2168 u122 122),(R Z2880 u64 64)⟩,⟨⟨Z609,Z4005,Z609,Z609⟩,(R u27 Z1377 27),(R u112 Z2371 112),Z3158⟩,⟨⟨(R u65 Z821 65),(R Z4101 u96 96),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,(R Z2592 u122 122),Z3376⟩⟩,⟨⟨⟨Z187,Z3739,Z187,Z187⟩,Z1043,(R u70 Z1940 70),Z2783⟩,⟨⟨Z454,Z3904,Z454,Z454⟩,Z1193,(R u112 Z2266 112),Z2905⟩,⟨⟨(R u6 Z644 6),Z4023,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1393,Z2424,(R Z3208 u125 125)⟩,⟨⟨Z872,Z4133,Z872,Z872⟩,(R Z1533 u96 96),Z2662,Z3443⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3801,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1076 6),Z2011,Z2803⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3944,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R Z1263 u91 91),Z2313,(R u121 Z3026 121)⟩,⟨⟨Z682,Z4045,Z682,Z682⟩,Z1450,(R u112 Z2478 112),Z3254⟩,⟨⟨(R u27 Z903 27),Z4163,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R Z1581 u91 91) u96 96),Z2686,Z3510⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3833,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),(R (R (R Z2138 u34 34) u41 41) u58 58),(R u115 Z2839 115)⟩,⟨⟨Z568,Z3981,Z568,Z568⟩,Z1312,Z2348,Z3098⟩,⟨⟨(R u71 Z723 71),Z4079,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),Z2554,(R u112 Z3304 112)⟩,⟨Z974,Z1731,Z2733,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,Z1880,Z2762⟩,⟨⟨(R u65 Z412 65),Z3877,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1163,(R (R u43 (R Z2193 u41 41) 43) u59 59),(R Z2884 u64 64)⟩,⟨⟨Z616,Z4009,Z616,Z616⟩,(R u27 Z1381 27),Z2382,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z4108 u36 36),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1506,(R u115 Z2625 115),Z3384⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3750,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1053 u69 69),(R u70 Z1947 70),Z2787⟩,⟨⟨Z463,(R Z3914 u96 96),Z463,Z463⟩,(R Z1213 u96 96),(R Z2273 u107 107),Z2909⟩,⟨⟨(R u6 Z651 6),Z4029,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R u112 Z2466 112),Z3225⟩,⟨⟨Z878,Z4138,Z878,Z878⟩,(R u27 Z1539 27),(R u115 Z2674 115),Z3470⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3816,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1091 70),Z2043,Z2808⟩,⟨⟨Z528,(R Z3954 u96 96),Z528,Z528⟩,Z1277,(R Z2323 u125 125),Z3072⟩,⟨⟨(R u7 Z694 7),(R Z4050 u96 96),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1454,(R u112 Z2483 112),(R Z3259 u125 125)⟩,⟨⟨(R u115 Z931 115),Z4167,(R u115 Z931 115),(R u115 Z931 115)⟩,(R (R Z1585 u91 91) u96 96),Z2690,Z3524⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3840,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1126 7),(R (R (R Z2142 u34 34) u41 41) u58 58),(R u115 Z2844 115)⟩,⟨⟨Z574,Z3987,Z574,Z574⟩,(R Z1320 u122 122),(R u112 Z2357 112),(R Z3102 u122 122)⟩,⟨⟨(R u71 Z730 71),Z4086,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1483,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3328⟩,⟨Z978,(R Z1742 u97 97),Z2742,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3715,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1019,(R (R Z1900 u69 69) u97 97),Z2767⟩,⟨⟨Z437,Z3882,Z437,Z437⟩,Z1174,(R u43 Z2233 43),Z2890⟩,⟨⟨Z625,Z4013,Z625,Z625⟩,(R u27 Z1385 27),(R u43 Z2401 43),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z840,(R Z4112 u36 36),Z840,Z840⟩,Z1516,(R u115 Z2642 115),Z3390⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3775,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1060 6),Z1952,Z2792⟩,⟨⟨Z472,Z3926,Z472,Z472⟩,(R u57 (R u27 Z1220 27) 57),(R Z2299 u41 41),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u70 Z667 70),Z4034,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1423 u91 91) u96 96),(R u112 Z2470 112),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z886,Z4150,Z886,Z886⟩,Z1544,(R u115 Z2678 115),Z3489⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3824,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R u70 Z1099 70),(R u112 Z2054 112),(R (R Z2829 u39 39) u51 51)⟩,⟨⟨Z548,Z3966,Z548,Z548⟩,(R Z1294 u58 58),(R Z2328 u125 125),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u7 Z701 7),Z4056,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R u112 Z2487 112),Z3291⟩,⟨Z952,Z1601,Z2699,Z3550⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3859,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1132,Z2152,(R u115 Z2849 115)⟩,⟨⟨Z578,(R Z3991 u36 36),Z578,Z578⟩,(R u27 Z1334 27),Z2361,(R u57 Z3111 57)⟩,⟨⟨Z745,(R (R Z4090 u36 36) u96 96),Z745,Z745⟩,Z1487,Z2577,Z3337⟩,⟨Z983,Z1836,(R Z2750 u125 125),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1035,(R u6 Z1920 6),Z2776⟩,⟨⟨Z448,Z3886,Z448,Z448⟩,Z1184,(R u112 Z2262 112),Z2899⟩,⟨⟨Z633,Z4018,Z633,Z633⟩,Z1389,(R u112 Z2412 112),Z3204⟩,⟨⟨Z860,Z4119,Z860,Z860⟩,(R Z1528 u96 96),(R u115 (R Z2646 u99 99) 115),Z3434⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3782,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1069 6),(R u71 Z1999 71),Z2797⟩,⟨⟨(R u43 Z481 43),Z3936,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1251 121),Z2306,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z674 70),Z4039,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1430,(R u112 Z2474 112),Z3244⟩,⟨⟨Z895,Z4159,Z895,Z895⟩,(R u27 Z1552 27),(R u115 Z2682 115),Z3500⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3828,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1105,(R u121 Z2109 121),Z2835⟩,⟨⟨Z553,Z3976,Z553,Z553⟩,Z1301,Z2336,Z3087⟩,⟨⟨(R u71 Z714 71),Z4061,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,(R u121 (R u115 Z2525 115) 121),(R u112 Z3296 112)⟩,⟨Z961,(R Z1611 u64 64),(R Z2722 u49 49),Z3568⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3863,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R Z2164 u122 122),Z2860⟩,⟨⟨Z596,Z3997,Z596,Z596⟩,(R (R u27 Z1347 27) u59 59),(R u112 Z2366 112),(R u57 Z3118 57)⟩,⟨⟨(R u112 Z769 112),(R Z4097 u96 96),(R u112 Z769 112),(R u112 Z769 112)⟩,Z1492,Z2586,Z3353⟩,⟨Z990,Z1841,Z2754,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,Z999,(R Z1849 u99 99),Z2759⟩,⟨⟨(R u65 Z408 65),Z3874,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1155 71),(R Z2169 u122 122),(R Z2881 u64 64)⟩,⟨⟨Z610,Z4006,Z610,Z610⟩,(R u27 Z1378 27),Z2372,Z3168⟩,⟨⟨(R u65 Z824 65),(R Z4102 u36 36),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R Z2593 u122 122),Z3378⟩⟩,⟨⟨⟨Z188,Z3743,Z188,Z188⟩,Z1045,(R u70 Z1941 70),Z2784⟩,⟨⟨Z457,Z3906,Z457,Z457⟩,Z1196,(R u112 Z2267 112),Z2906⟩,⟨⟨(R u6 Z647 6),Z4025,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1394,(R Z2434 u107 107),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z873,Z4135,Z873,Z873⟩,Z1534,Z2665,Z3445⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3803,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1077 6),(R (R (R Z2033 u36 36) u39 39) u48 48),Z2804⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3946,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1269,Z2315,(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨Z686,Z4046,Z686,Z686⟩,Z1451,(R u112 Z2480 112),Z3256⟩,⟨⟨(R (R (R Z921 u3 3) u17 17) u51 51),Z4164,(R (R (R Z921 u3 3) u17 17) u51 51),(R (R (R Z921 u3 3) u17 17) u51 51)⟩,(R (R Z1582 u91 91) u96 96),Z2687,Z3512⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3835,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),(R (R Z2139 u34 34) u41 41),Z2840⟩,⟨⟨Z569,Z3982,Z569,Z569⟩,(R Z1317 u122 122),(R Z2351 u48 48),(R Z3099 u122 122)⟩,⟨⟨(R u71 Z726 71),Z4081,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),(R (R (R Z2562 u34 34) u49 49) u58 58),(R u112 Z3307 112)⟩,⟨Z975,Z1733,Z2736,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3710,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1003,Z1881,Z2764⟩,⟨⟨Z417,Z3879,Z417,Z417⟩,Z1168,Z2223,(R Z2885 u64 64)⟩,⟨⟨Z618,Z4010,Z618,Z618⟩,(R u27 Z1382 27),(R u43 Z2394 43),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z832 65),(R Z4109 u36 36),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1512,(R u115 Z2627 115),Z3385⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3756,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1054 u69 69),(R u70 Z1949 70),Z2788⟩,⟨⟨Z466,(R Z3916 u36 36),Z466,Z466⟩,(R Z1214 u96 96),Z2276,Z2910⟩,⟨⟨(R u6 Z653 6),Z4030,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R u112 Z2467 112),Z3227⟩,⟨⟨Z880,Z4139,Z880,Z880⟩,(R u27 Z1540 27),(R u115 Z2675 115),Z3472⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3817,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1093 70),(R u112 Z2045 112),Z2810⟩,⟨⟨Z532,(R Z3956 u36 36),Z532,Z532⟩,Z1283,(R Z2325 u125 125),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),(R Z4051 u36 36),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,(R u112 Z2484 112),(R Z3260 u125 125)⟩,⟨(R u115 Z937 115),(R Z1586 u91 91),Z2691,Z3543⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3841,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1127 7),Z2147,(R u115 Z2845 115)⟩,⟨⟨Z575,Z3988,Z575,Z575⟩,(R Z1321 u122 122),(R u112 Z2358 112),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z732 71),Z4087,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1484,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3331⟩,⟨Z979,(R Z1743 u97 97),Z2745,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3716,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1025 u5 5) u17 17),(R (R Z1901 u69 69) u97 97),Z2768⟩,⟨⟨Z440,Z3883,Z440,Z440⟩,Z1176,Z2239,Z2893⟩,⟨⟨(R Z627 u69 69),Z4014,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,(R (R Z2406 u39 39) u48 48),Z3198⟩,⟨⟨Z845,Z4114,Z845,Z845⟩,Z1517,(R u115 (R Z2643 u99 99) 115),Z3413⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3776,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1063 6),(R u71 Z1988 71),Z2793⟩,⟨⟨Z473,Z3930,Z473,Z473⟩,(R u57 Z1223 57),(R (R Z2301 u37 37) u41 41),(R u121 Z2936 121)⟩,⟨⟨(R u70 Z668 70),(R Z4035 u96 96),(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1424 u91 91) u96 96),(R u112 Z2471 112),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z889,Z4151,Z889,Z889⟩,(R u27 Z1547 27),(R u115 Z2679 115),Z3491⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3825,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1100 70),Z2060,(R (R Z2832 u39 39) u51 51)⟩,⟨⟨Z550,Z3970,Z550,Z550⟩,(R Z1295 u58 58),Z2329,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4058,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R u121 (R u115 Z2516 115) 121),Z3292⟩,⟨Z955,Z1608,Z2700,Z3563⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3860,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1139 71),Z2156,(R u115 Z2850 115)⟩,⟨⟨Z579,(R Z3992 u36 36),Z579,Z579⟩,(R (R u27 Z1344 27) u59 59),Z2362,(R u57 Z3112 57)⟩,⟨⟨Z751,(R Z4091 u96 96),Z751,Z751⟩,Z1488,Z2579,Z3339⟩,⟨Z985,Z1837,(R Z2751 u125 125),Z3613⟩⟩⟩,⟨⟨⟨⟨Z141,Z3733,Z141,Z141⟩,Z1037,(R u6 Z1925 6),Z2780⟩,⟨⟨Z450,Z3898,Z450,Z450⟩,Z1186,Z2263,Z2900⟩,⟨⟨(R u6 Z635 6),(R Z4019 u96 96),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,(R u112 Z2416 112),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z863,Z4120,Z863,Z863⟩,(R Z1529 u96 96),Z2647,Z3437⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3783,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1071 6),(R u71 Z2000 71),Z2800⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3938,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u121 Z1252 121),Z2307,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z676 70),Z4041,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,(R u112 Z2475 112),Z3245⟩,⟨⟨Z896,Z4160,Z896,Z896⟩,(R u27 Z1553 27),(R u115 Z2683 115),Z3501⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3829,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,(R (R Z2112 u97 97) u107 107),Z2836⟩,⟨⟨Z564,Z3978,Z564,Z564⟩,Z1306,Z2337,Z3095⟩,⟨⟨(R u71 Z717 71),Z4062,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),(R u121 (R u115 Z2529 115) 121),(R u112 Z3298 112)⟩,⟨Z964,(R Z1612 u64 64),(R (R Z2725 u37 37) u49 49),Z3569⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3864,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),Z2165,Z2863⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z3998,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,(R (R u27 Z1348 27) u59 59),(R u112 Z2367 112),(R u57 Z3122 57)⟩,⟨⟨(R u112 Z772 112),(R Z4098 u96 96),(R u112 Z772 112),(R u112 Z772 112)⟩,Z1493,(R Z2588 u122 122),Z3372⟩,⟨Z991,Z1842,Z2755,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,(R Z1850 u99 99),Z2760⟩,⟨⟨(R u65 Z409 65),Z3875,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1156 71),(R u43 Z2177 43),Z2882⟩,⟨⟨Z612,Z4007,Z612,Z612⟩,(R u27 Z1379 27),Z2374,Z3178⟩,⟨⟨(R u65 Z826 65),(R Z4104 u36 36),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,(R u115 Z2621 115),Z3380⟩⟩,⟨⟨⟨Z189,Z3746,Z189,Z189⟩,Z1048,(R u70 Z1944 70),Z2785⟩,⟨⟨Z459,Z3908,Z459,Z459⟩,Z1202,(R u112 Z2268 112),Z2907⟩,⟨⟨(R u6 Z648 6),Z4027,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1395,(R u112 Z2462 112),(R Z3210 u122 122)⟩,⟨⟨Z875,Z4136,Z875,Z875⟩,(R u27 Z1535 27),(R (R Z2670 u36 36) u51 51),Z3446⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3805,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1086 70),(R u112 Z2039 112),Z2805⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3948,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1271,Z2317,(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨(R u7 Z688 7),Z4047,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1452,(R u112 Z2481 112),Z3257⟩,⟨⟨Z925,Z4165,Z925,Z925⟩,(R (R Z1583 u91 91) u96 96),Z2688,Z3517⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3837,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1122 7),(R (R Z2140 u41 41) u58 58),Z2841⟩,⟨⟨Z570,Z3983,Z570,Z570⟩,(R Z1318 u122 122),(R Z2353 u48 48),(R Z3100 u122 122)⟩,⟨⟨(R u71 Z727 71),Z4083,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R (R Z2563 u49 49) u58 58),(R Z3312 u96 96)⟩,⟨Z976,Z1736,Z2738,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3712,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1004,Z1886,Z2765⟩,⟨⟨Z421,Z3880,Z421,Z421⟩,Z1170,(R u43 Z2226 43),Z2887⟩,⟨⟨Z619,Z4011,Z619,Z619⟩,(R u27 Z1383 27),(R u43 Z2395 43),(R Z3182 u64 64)⟩,⟨⟨(R u65 Z835 65),(R Z4110 u36 36),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1513,(R u115 Z2629 115),Z3386⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3757,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1055 u69 69),(R u70 Z1950 70),Z2790⟩,⟨⟨Z468,Z3918,Z468,Z468⟩,(R Z1215 u96 96),Z2280,Z2911⟩,⟨⟨(R u70 Z661 70),Z4031,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R u112 Z2468 112),Z3231⟩,⟨⟨Z882,Z4148,Z882,Z882⟩,(R u27 Z1541 27),(R u115 Z2676 115),Z3473⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3818,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1095 70),(R u112 Z2048 112),Z2815⟩,⟨⟨Z534,Z3958,Z534,Z534⟩,(R Z1291 u58 58),(R Z2326 u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4052,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,(R u112 Z2485 112),(R Z3261 u125 125)⟩,⟨(R Z945 u91 91),Z1589,Z2692,Z3545⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3854,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1129 7),Z2148,Z2846⟩,⟨⟨Z576,(R Z3989 u96 96),Z576,Z576⟩,(R u27 Z1325 27),(R u112 Z2359 112),(R u57 Z3106 57)⟩,⟨⟨Z735,Z4088,Z735,Z735⟩,Z1485,Z2570,Z3333⟩,⟨Z981,(R Z1744 u97 97),(R Z2747 u125 125),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3718,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1027 u5 5) u17 17),(R (R Z1904 u69 69) u97 97),Z2770⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3884,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1178,(R u112 Z2260 112),Z2894⟩,⟨⟨(R Z628 u69 69),Z4015,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1387,(R u112 Z2410 112),Z3199⟩,⟨⟨Z856,Z4116,Z856,Z856⟩,Z1525,(R u115 (R Z2644 u99 99) 115),Z3415⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3778,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u6 Z1065 6),(R u71 Z1993 71),Z2794⟩,⟨⟨Z474,Z3932,Z474,Z474⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2302 u37 37) u41 41),(R u121 Z2937 121)⟩,⟨⟨(R u70 Z670 70),(R Z4036 u36 36),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1426 u91 91) u96 96),(R u112 Z2472 112),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z892,Z4152,Z892,Z892⟩,Z1549,(R u115 Z2680 115),Z3495⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3826,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1102 70),(R u121 Z2096 121),(R u115 Z2833 115)⟩,⟨⟨Z551,Z3972,Z551,Z551⟩,Z1297,Z2334,Z3083⟩,⟨⟨(R u7 Z704 7),Z4059,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,(R u121 Z2519 121),(R u112 Z3293 112)⟩,⟨Z957,(R Z1609 u64 64),Z2704,Z3564⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3861,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1142 71),Z2158,Z2856⟩,⟨⟨Z580,Z3993,Z580,Z580⟩,(R (R u27 Z1345 27) u59 59),Z2363,(R u57 Z3116 57)⟩,⟨⟨(R Z761 u48 48),(R Z4093 u96 96),(R Z761 u48 48),(R Z761 u48 48)⟩,Z1490,Z2580,Z3341⟩,⟨Z986,Z1839,(R Z2752 u125 125),Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3735,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,Z1039,(R u70 Z1935 70),Z2781⟩,⟨⟨Z451,Z3901,Z451,Z451⟩,Z1187,Z2264,Z2901⟩,⟨⟨(R u6 Z638 6),(R Z4020 u36 36),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,(R u112 Z2418 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z866 u2 2) u17 17),Z4121,(R (R Z866 u2 2) u17 17),(R (R Z866 u2 2) u17 17)⟩,(R Z1530 u96 96),Z2658,Z3439⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3794,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1073 6),(R u71 Z2004 71),Z2801⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3941,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u121 Z1260 121),Z2309,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z677 70),Z4043,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1439,(R u112 Z2476 112),Z3246⟩,⟨⟨Z897,Z4161,Z897,Z897⟩,Z1575,Z2684,Z3505⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3830,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1113 7),Z2117,(R u115 Z2837 115)⟩,⟨⟨Z565,Z3979,Z565,Z565⟩,Z1307,Z2339,Z3096⟩,⟨⟨(R u71 Z720 71),(R Z4077 u96 96),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),(R u121 Z2532 121),Z3301⟩,⟨Z972,(R Z1613 u64 64),Z2729,Z3570⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3866,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1150 71),(R Z2166 u122 122),Z2866⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4001,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1375,(R u112 Z2368 112),(R u57 Z3123 57)⟩,⟨⟨(R u112 Z778 112),(R Z4099 u96 96),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1494,(R Z2589 u122 122),Z3373⟩,⟨Z992,(R Z1846 u99 99),Z2756,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,Z1851,Z2761⟩,⟨⟨(R u65 Z411 65),Z3876,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1158,(R u43 (R u35 Z2188 35) 43),(R Z2883 u64 64)⟩,⟨⟨Z613,Z4008,Z613,Z613⟩,(R u27 Z1380 27),Z2380,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z828 65),(R Z4106 u36 36),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1502,(R u115 Z2624 115),Z3382⟩⟩,⟨⟨⟨Z190,Z3749,Z190,Z190⟩,(R Z1051 u69 69),(R u70 Z1946 70),Z2786⟩,⟨⟨Z460,Z3912,Z460,Z460⟩,(R Z1210 u96 96),Z2269,Z2908⟩,⟨⟨(R u6 Z650 6),Z4028,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R u112 Z2464 112),Z3211⟩,⟨⟨Z876,Z4137,Z876,Z876⟩,Z1538,(R (R Z2671 u36 36) u51 51),Z3469⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3806,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1089 70),(R u112 Z2042 112),Z2806⟩,⟨⟨Z527,Z3952,Z527,Z527⟩,Z1274,Z2320,Z3052⟩,⟨⟨(R u7 Z691 7),Z4049,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1453,(R u112 Z2482 112),(R Z3258 u125 125)⟩,⟨⟨(R u115 Z928 115),Z4166,(R u115 Z928 115),(R u115 Z928 115)⟩,(R Z1584 u96 96),Z2689,Z3519⟩⟩,⟨⟨⟨Z315,Z3839,Z315,Z315⟩,(R u7 Z1124 7),(R (R (R Z2141 u34 34) u41 41) u58 58),(R u115 Z2843 115)⟩,⟨⟨Z572,Z3984,Z572,Z572⟩,(R Z1319 u122 122),(R u112 Z2356 112),(R Z3101 u122 122)⟩,⟨⟨(R u71 Z729 71),Z4085,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1482,(R (R Z2564 u34 34) u49 49),Z3320⟩,⟨Z977,(R Z1741 u97 97),Z2739,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3713,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1013,Z1892,Z2766⟩,⟨⟨Z434,Z3881,Z434,Z434⟩,Z1172,(R u43 Z2227 43),Z2888⟩,⟨⟨Z622,Z4012,Z622,Z622⟩,(R u27 Z1384 27),Z2398,(R Z3183 u58 58)⟩,⟨⟨(R u65 Z837 65),(R Z4111 u36 36),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1514,(R u115 (R Z2641 u99 99) 115),Z3388⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3763,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1057,(R u70 Z1951 70),Z2791⟩,⟨⟨Z469,Z3922,Z469,Z469⟩,Z1216,(R (R Z2297 u37 37) u41 41),(R u57 Z2925 57)⟩,⟨⟨(R u70 Z664 70),Z4032,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1422 u91 91) u96 96),(R u112 Z2469 112),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z884,Z4149,Z884,Z884⟩,Z1543,(R u115 Z2677 115),Z3488⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3823,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R u112 Z2051 112),Z2821⟩,⟨⟨Z540,Z3962,Z540,Z540⟩,(R Z1292 u58 58),(R Z2327 u125 125),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4054,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1459,(R u112 Z2486 112),(R Z3263 u125 125)⟩,⟨Z951,Z1590,Z2693,Z3546⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3858,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1130 7),Z2150,Z2847⟩,⟨⟨Z577,(R Z3990 u96 96),Z577,Z577⟩,(R u27 Z1333 27),Z2360,(R u57 Z3110 57)⟩,⟨⟨Z739,Z4089,Z739,Z739⟩,Z1486,Z2573,Z3335⟩,⟨Z982,Z1745,(R Z2748 u125 125),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3719,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,Z1905,Z2771⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3885,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1181,(R u112 Z2261 112),Z2896⟩,⟨⟨(R Z631 u69 69),Z4016,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1388,(R u112 Z2411 112),Z3200⟩,⟨⟨Z858,Z4118,Z858,Z858⟩,Z1526,(R u115 (R Z2645 u99 99) 115),Z3433⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3780,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1067 6),(R u71 Z1994 71),Z2796⟩,⟨⟨(R u27 Z480 27),Z3934,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 Z1249 121),Z2304,(R u121 Z2938 121)⟩,⟨⟨(R u70 Z673 70),Z4037,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R u112 Z2473 112),(R Z3237 u59 59)⟩,⟨⟨Z894,Z4158,Z894,Z894⟩,Z1550,(R u115 Z2681 115),Z3498⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3827,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1103 70),(R u121 Z2100 121),Z2834⟩,⟨⟨Z552,Z3974,Z552,Z552⟩,Z1298,Z2335,Z3086⟩,⟨⟨(R u7 Z706 7),Z4060,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R u121 Z2523 121),Z3295⟩,⟨Z958,(R Z1610 u64 64),(R (R Z2721 u37 37) u49 49),Z3566⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3862,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1144 71),Z2161,Z2859⟩,⟨⟨Z590,Z3994,Z590,Z590⟩,(R (R u27 Z1346 27) u59 59),Z2365,(R u57 Z3117 57)⟩,⟨⟨(R Z763 u48 48),(R Z4095 u96 96),(R Z763 u48 48),(R Z763 u48 48)⟩,Z1491,Z2583,Z3352⟩,⟨Z988,Z1840,Z2753,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3737,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,Z1041,(R u70 Z1938 70),Z2782⟩,⟨⟨Z453,Z3902,Z453,Z453⟩,Z1189,Z2265,Z2903⟩,⟨⟨(R u6 Z642 6),Z4021,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1392,Z2422,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4122,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,(R Z1531 u96 96),Z2660,Z3441⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3800,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1074 6),(R Z2005 u99 99),Z2802⟩,⟨⟨Z501,Z3942,Z501,Z501⟩,(R u121 Z1261 121),Z2311,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4044,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1449,(R u112 Z2477 112),Z3247⟩,⟨⟨Z898,Z4162,Z898,Z898⟩,Z1576,Z2685,Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3832,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),Z2130,(R u115 Z2838 115)⟩,⟨⟨Z566,Z3980,Z566,Z566⟩,Z1309,Z2346,Z3097⟩,⟨⟨(R u71 Z721 71),(R Z4078 u36 36),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),Z2541,(R u112 Z3302 112)⟩,⟨Z973,Z1730,Z2730,Z3572⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3868,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1152 71),(R Z2167 u122 122),Z2872⟩,⟨⟨Z607,Z4002,Z607,Z607⟩,(R u27 Z1376 27),(R u112 Z2369 112),(R u57 Z3124 57)⟩,⟨⟨(R Z786 u96 96),(R Z4100 u96 96),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1496,(R Z2591 u122 122),Z3375⟩,⟨Z993,(R Z1847 u99 99),Z2757,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477944 ok2477944)
