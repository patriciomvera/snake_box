import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2463887 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1085498367919587536) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 3375485) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808193998979228) (lf 8120885333)) (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 15906218155) (lf 14228185172) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 139103053717661)) (node (node (lf 47830433718291) (lf 3457325) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466515) (lf 13422362664) (lf 1466515) (lf 1466515)) (lf 50032947060803) (lf 1062975421309026468)) (node (node (lf 12684861595) (lf 3359063) (lf 12684861595) (lf 12684861595)) (node (lf 34638710399003) (lf 16643981398) (lf 34638710399003) (lf 34638710399003)) (lf 16040714439) (lf 132507057873069))) (node (node (node (lf 873787397950718084) (lf 135255098540210) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 1106053) (lf 2751782947) (lf 2751782947)) (lf 12953575599) (lf 51133398278171)) (node (node (lf 663569) (lf 3326221) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 17046757502) (lf 4228243495) (lf 4228243495)) (lf 112713432342723) (lf 140202699612367)) (node (node (lf 101715094462613) (lf 3522869) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916265447589) (lf 125356405981236) (lf 103916265447589) (lf 103916265447589)) (lf 129207314800843) (lf 1925227)) (node (node (lf 6375596055) (lf 3162463) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 138554169589866) (lf 105015911276699) (lf 105015911276699)) (lf 16174948557) (lf 9298240007368015970476))) (node (node (node (lf 1368199) (lf 208915598639164) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 14228168788) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568160) (lf 122610245001371)) (node (node (lf 10403094675) (lf 3162395) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622121) (lf 1187926) (lf 35737416622121) (lf 35737416622121)) (lf 43435608825923) (lf 6778806339)) (node (node (lf 32437673615379) (lf 3375425) (lf 32437673615379) (lf 32437673615379)) (node (lf 855785096216887446) (lf 139650460008506) (lf 855785096216887446) (lf 855785096216887446)) (lf 100344827939109294114947140) (lf 131407411962027)) (node (node (lf 35736342732825) (lf 3539303) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860077) (lf 14698569923) (lf 69826438324271))) (node (node (node (lf 1286289) (lf 1720444884026638398) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 17046741118) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 869299194305118368) (lf 12839492372788570325020)) (node (node (lf 83418980732527781374738436) (lf 3309861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961229026328720) (lf 98966247473176) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 44535120453641) (lf 59930162274341)) (node (node (lf 981871590655615122) (lf 3424585) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279021593) (lf 131954818023496) (lf 66524279021593) (lf 66524279021593)) (lf 7449747535) (lf 68726792478797)) (node (node (lf 6644129827) (lf 3359091) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 121510330785941) (lf 62129856946257)))) (node (node (node (node (lf 548883) (lf 1085498367650955440) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 3473789) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956091) (lf 8120885273)) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 12684992677) (lf 14630838362) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 69825364451415)) (node (node (lf 10268893331) (lf 3211569) (lf 10268893331) (lf 10268893331)) (node (lf 33538930286643) (lf 15301640232) (lf 33538930286643) (lf 33538930286643)) (lf 58829979607107) (lf 196819964149798)) (node (node (lf 14832378013) (lf 3490135) (lf 14832378013) (lf 14832378013)) (node (lf 34638576115739) (lf 128657491050586) (lf 34638576115739) (lf 34638576115739)) (lf 62127843434573) (lf 139104127639757))) (node (node (node (lf 565253) (lf 2039929) (lf 565253) (lf 565253)) (node (lf 11745419427) (lf 10200743941) (lf 11745419427) (lf 11745419427)) (lf 140200686117023) (lf 12765570287955625000986)) (node (node (lf 1712273) (lf 3260687) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 1187880) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 14967087265)) (node (node (lf 101715631349909) (lf 3391803) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163571348) (lf 138550545711156) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053962173398212802) (lf 59930565173323)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221082) (lf 139654083887216) (lf 855787295844221082) (lf 855787295844221082)) (lf 5839167571) (lf 7584211051))) (node (node (node (lf 79791760533807327459983364) (lf 16980476124) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736874783114616866) (lf 14630821978) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421881) (lf 999920078253801626)) (node (node (lf 14161207443) (lf 3522845) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 15302008932) (lf 62125695672361) (lf 62125695672361)) (lf 5839069255) (lf 811043)) (node (node (lf 10404224882845128286226) (lf 3522881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1107989974287171734) (lf 119859653066816) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 15906480331) (lf 1071986469458690218)) (node (node (lf 12953329823) (lf 3457387) (lf 12953329823) (lf 12953329823)) (lf 68723839311925) (lf 6241820755) (lf 132507192090831))) (node (node (node (lf 1417349) (lf 140204310257855) (lf 1417349) (lf 1417349)) (node (lf 4094009387) (lf 10201653272) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 14832853149)) (node (node (lf 117108525670547) (lf 3309863) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 116558433779736) (lf 3959857203) (lf 3959857203)) (lf 128106595147973) (lf 1603340847750348836)) (node (node (lf 1946378261) (lf 3244363) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 14227783764) (lf 16711622837) (lf 16711622837)) (lf 6375989319) (lf 62129722662957)) (node (node (lf 12013838499) (lf 3506547) (lf 12013838499) (lf 12013838499)) (lf 106115557138605) (lf 990909030104334484) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335429) (lf 679987) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 3408255) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 8120770585)) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 15704580202) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 69825364418639)) (node (node (lf 1677910037) (lf 3162419) (lf 1677910037) (lf 1677910037)) (node (lf 33538661834773) (lf 16912449576) (lf 33538661834773) (lf 33538661834773)) (lf 113813212455107) (lf 132506789388489)) (node (node (lf 1302559) (lf 3359067) (lf 1302559) (lf 1302559)) (node (lf 11584825526706189451290) (lf 139652607492186) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 114912858317001) (lf 132507057823917))) (node (node (node (lf 1613957) (lf 136905708339384) (lf 1613957) (lf 1613957)) (node (lf 31339370061863) (lf 12080021509) (lf 31339370061863) (lf 31339370061863)) (lf 140200551866543) (lf 122610379350227)) (node (node (lf 3422724115) (lf 3178773) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 12483436602) (lf 11745452199) (lf 11745452199)) (lf 125908377215173) (lf 122060556337312)) (node (node (lf 828750302635278484) (lf 3522875) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819308711) (lf 116560715481146) (lf 12819308711) (lf 12819308711)) (lf 6241755211) (lf 58830516477995)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 6107619411) (lf 7584211023))) (node (node (node (lf 368657) (lf 139104060407996) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 15704563818) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389089) (lf 51133398294605)) (node (node (lf 1220629) (lf 3211553) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 16107315312) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 98530627489893313900199942) (lf 15369789635)) (node (node (lf 102814874558611) (lf 3457347) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953542169) (lf 136352327729216) (lf 35737953542169) (lf 35737953542169)) (lf 14832738501) (lf 1941613)) (node (node (lf 7084274890716363292816) (lf 3342701) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810909) (lf 51132995624981) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 140204243140798) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 12080701492) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 139103053766861)) (node (node (lf 117110136316053) (lf 3457321) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 128653061865496) (lf 3959840787) (lf 3959840787)) (lf 128107132035209) (lf 130307497681093)) (node (node (lf 4093911069) (lf 3457359) (lf 4093911069) (lf 4093911069)) (node (lf 106115288703129) (lf 131955623329876) (lf 106115288703129) (lf 106115288703129)) (lf 14027448523) (lf 68726792429613)) (node (node (lf 15235080355) (lf 3408249) (lf 15235080355) (lf 15235080355)) (lf 139101174472861) (lf 120960574849172) (lf 132507192107217)))) (node (node (node (node (lf 1597575) (lf 2023603) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 3539327) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12953575611) (lf 1794139)) (node (node (lf 1187857) (lf 3195149) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 16644104312) (lf 7449485359) (lf 7449485359)) (lf 55530505183301) (lf 17114587355)) (node (node (lf 3825410069) (lf 3375413) (lf 3825410069) (lf 3825410069)) (node (lf 11363446580124630417428) (lf 109963242962996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206375243971) (lf 136355549880548)) (node (node (lf 2080595991) (lf 3490139) (lf 2080595991) (lf 2080595991)) (node (lf 103916399648939) (lf 138553766936676) (lf 103916399648939) (lf 103916399648939)) (lf 132505178595529) (lf 139104127590573))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 10920724715757726105608) (lf 12885426181) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9371810785588751483038) (lf 121510733439131)) (node (node (lf 3422773267) (lf 3162391) (lf 3422773267) (lf 3422773267)) (node (lf 16040452263) (lf 13422960712) (lf 16040452263) (lf 16040452263)) (lf 8412670170696942895236) (lf 14765654176)) (node (node (lf 1269787) (lf 3277119) (lf 1269787) (lf 1269787)) (node (lf 16577405095) (lf 128655343566906) (lf 16577405095) (lf 16577405095)) (lf 7315529805) (lf 13355938164155175485482)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 6107586579) (lf 8523735147))) (node (node (node (lf 368669) (lf 210015244632158) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 16644087928) (lf 129204361715875) (lf 129204361715875)) (lf 106115557105825) (lf 68725718605853)) (node (node (lf 29139004497941) (lf 3522851) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 16912621692) (lf 132503030849709) (lf 132503030849709)) (lf 113263053914246) (lf 1053967672365564066)) (node (node (lf 120407194820755) (lf 3342661) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279119897) (lf 13422477384) (lf 66524279119897) (lf 66524279119897)) (lf 1695823) (lf 62129722712109)) (node (node (lf 6644080675) (lf 3441009) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 5704818709) (lf 1080995317913600174))) (node (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 90673421238059478307651620) (lf 12886007872) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5570650179) (lf 14832803997)) (node (node (lf 7822230218758660702340) (lf 3244331) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170915) (lf 139648178307096) (lf 12148170915) (lf 12148170915)) (lf 1044945627757707400) (lf 130307497435301)) (node (node (lf 6241624093) (lf 3342673) (lf 6241624093) (lf 6241624093)) (node (lf 1116998273120764056) (lf 14630469718) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 13893198023) (lf 110016824881924623227781164)) (node (node (lf 1351717) (lf 3506553) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 5839052823) (lf 132507191877809))))) (node (node (node (node (node (lf 548869) (lf 1085498367919587504) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 3391869) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 5839167513)) (node (node (lf 9961593105864873607174) (lf 3293443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686309) (lf 704519) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 9298154428528259072156)) (node (node (lf 47830836387863) (lf 3522861) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824099) (lf 14227767336) (lf 12550824099) (lf 12550824099)) (lf 58829979623499) (lf 1062977070777794724)) (node (node (lf 14832345243) (lf 3408215) (lf 14832345243) (lf 14832345243)) (node (lf 33539064487979) (lf 16912449622) (lf 33539064487979) (lf 33539064487979)) (lf 16040845519) (lf 139104127639781))) (node (node (node (lf 73733) (lf 17114800375) (lf 73733) (lf 73733)) (node (lf 3154452519) (lf 1187845) (lf 3154452519) (lf 3154452519)) (lf 12953575583) (lf 52232909905995)) (node (node (lf 1187977) (lf 3162383) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 10200743953) (lf 7449468967) (lf 7449468967)) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 101715631349911) (lf 3211577) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916265447573) (lf 128654940913716) (lf 103916265447573) (lf 103916265447573)) (lf 129207314768067) (lf 61030211084387)) (node (node (lf 6375858207) (lf 3211615) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 139653681234026) (lf 105015911211163) (lf 105015911211163)) (lf 16174948553) (lf 9298226494919463764140))) (node (node (node (lf 1630343) (lf 1711436585126035516) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 704517) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779502624) (lf 120410684874907)) (node (node (lf 12013707411) (lf 3195163) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688745) (lf 14630469649) (lf 62125695688745) (lf 62125695688745)) (lf 4899528771) (lf 6778806307)) (node (node (lf 50029859659795) (lf 3408193) (lf 50029859659795) (lf 50029859659795)) (node (lf 1107989974287270054) (lf 109964048269376) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 14027432139) (lf 131407411765419)) (node (node (lf 10625473221738958618640) (lf 3359083) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860061) (lf 14698569875) (lf 8523735119))) (node (node (node (lf 1417361) (lf 1720444884026638398) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 1105937) (lf 1417261) (lf 1417261)) (lf 869299194305052832) (lf 14832853205)) (node (node (lf 99516071190675) (lf 3162407) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564880016) (lf 102264782405656) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 5436416069) (lf 1603340847750594628)) (node (node (lf 981886983818403986) (lf 3457353) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11511308769138242289688) (lf 136352864600136) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 5302214727) (lf 68726792478765)) (node (node (lf 87650737709102135901454371) (lf 3391859) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 117112149942421) (lf 62129856946225)))) (node (node (node (node (lf 548899) (lf 1085497268139327664) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 3539325) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956079) (lf 8120868937)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 15906218149) (lf 15301640199) (lf 15906218149) (lf 15906218149)) (lf 14161633475) (lf 52232909938719)) (node (node (lf 10671562903) (lf 3244337) (lf 10671562903) (lf 10671562903)) (node (lf 31339638579237) (lf 15704342568) (lf 31339638579237) (lf 31339638579237)) (lf 12175256455500821782594) (lf 196819158614054)) (node (node (lf 12684861589) (lf 3178841) (lf 12684861589) (lf 12684861589)) (node (lf 11584834534455804051498) (lf 131956025983066) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 62127843434569) (lf 139104127639725))) (node (node (node (lf 1122437) (lf 25233924152) (lf 1122437) (lf 1122437)) (node (lf 95668720124038) (lf 10201636888) (lf 95668720124038) (lf 95668720124038)) (lf 12819325103) (lf 12765570287955624935450)) (node (node (lf 1204243) (lf 3293455) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 12080021521) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 14966988961)) (node (node (lf 101715094446217) (lf 3440955) (lf 101715094446217) (lf 101715094446217)) (node (lf 828761849185206420) (lf 139650057355316) (lf 828761849185206420) (lf 828761849185206420)) (lf 1679437) (lf 59930565173291)) (node (node (lf 12819112095) (lf 3514795) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 138555109113976) (lf 855787295844155546) (lf 855787295844155546)) (lf 6107603027) (lf 69826572574827))) (node (node (node (lf 684626317392527492) (lf 16980476092) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736881380184383522) (lf 15301640197) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 106115691421873) (lf 990912328639266970)) (node (node (lf 12013756563) (lf 3490079) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 15704342545) (lf 62126769446957) (lf 62126769446957)) (lf 5302181955) (lf 7181459523)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1107989973884518550) (lf 125357211287616) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 10805813401) (lf 3178861) (lf 10805813401) (lf 10805813401)) (lf 68723839311917) (lf 5704933445) (lf 132507192090799))) (node (node (node (lf 1679493) (lf 140203773386943) (lf 1679493) (lf 1679493)) (node (lf 7315234859) (lf 327687) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 117110136283283) (lf 3375401) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 10201251864) (lf 3557187619) (lf 3557187619)) (lf 128107132035269) (lf 130307766132963)) (node (node (lf 4093878299) (lf 3293515) (lf 4093878299) (lf 4093878299)) (node (lf 12953526425) (lf 119860995244116) (lf 12953526425) (lf 12953526425)) (lf 7449731143) (lf 68727060930637)) (node (node (lf 15235063971) (lf 3539315) (lf 15235063971) (lf 15235063971)) (lf 106115557138589) (lf 120960574963860) (lf 1657386792661942320)))) (node (node (node (node (lf 1597573) (lf 203416228479026) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 3441023) (lf 125906229436579) (lf 125906229436579)) (lf 11732417495893935505438) (lf 1549304248285167688)) (node (node (lf 1695903) (lf 3178761) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 16107044871) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 69825364418591)) (node (node (lf 18143619751945) (lf 3195187) (lf 18143619751945) (lf 18143619751945)) (node (lf 29140480991253) (lf 17046683688) (lf 29140480991253) (lf 29140480991253)) (lf 120410416455883) (lf 136904835899593)) (node (node (lf 2214846491) (lf 3391835) (lf 2214846491) (lf 2214846491)) (node (lf 11584834533905444192282) (lf 128658162139236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14027448525) (lf 139104396091597))) (node (node (node (lf 1105927) (lf 16712122552) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 12080685108) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 5570207763) (lf 3195157) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 12885426193) (lf 12819226795) (lf 12819226795)) (lf 125908377247941) (lf 14899970208)) (node (node (lf 828746454143238280) (lf 3277117) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819308695) (lf 12482953274) (lf 12819308695) (lf 12819308695)) (lf 7315497035) (lf 13355938164705535475786)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 5839151171) (lf 7584210991))) (node (node (node (lf 630801) (lf 139104060407996) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 16107044869) (lf 129204227498147) (lf 129204227498147)) (lf 106115691323553) (lf 68725718605909)) (node (node (lf 29138736029715) (lf 3277089) (lf 29138736029715) (lf 29138736029715)) (node (lf 91882494649641645491191824) (lf 16643981329) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113812943986883) (lf 15369789603)) (node (node (lf 120407060603027) (lf 3178821) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023605) (lf 138551351017536) (lf 66524816023605) (lf 66524816023605)) (lf 15906480325) (lf 62129722712165)) (node (node (lf 1335331) (lf 3285391) (lf 1335331) (lf 1335331)) (lf 95507501207548606221221916) (lf 46734814781461) (lf 140203773485231))) (node (node (node (lf 918828892453732484) (lf 140203706269886) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 12482723847) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 117110136348821) (lf 3522857) (lf 117110136348821) (lf 117110136348821)) (node (lf 11289668610479358230546) (lf 131951596797976) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1044949476249747652) (lf 130307766132933)) (node (node (lf 6241394717) (lf 3178833) (lf 6241394717) (lf 6241394717)) (node (lf 136902151184565) (lf 136353669906516) (lf 136902151184565) (lf 136902151184565)) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 12013887651) (lf 3424633) (lf 12013887651) (lf 12013887651)) (lf 139100905971885) (lf 6376054867) (lf 132507192107185)))) (node (node (node (node (lf 1335443) (lf 1859795) (lf 1335443) (lf 1335443)) (node (lf 1026919682161262724) (lf 57349) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 106115691405487) (lf 52233044189259)) (node (node (lf 139273) (lf 3244301) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 16912449543) (lf 3154468903) (lf 3154468903)) (lf 55531042054213) (lf 14967070879)) (node (node (lf 84626873552489231146975240) (lf 3391797) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11363464594523139899412) (lf 116560312827956) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314784459) (lf 131957033566408)) (node (node (lf 4228112411) (lf 3539291) (lf 4228112411) (lf 4228112411)) (node (lf 103916399648923) (lf 139653278580836) (lf 103916399648923) (lf 103916399648923)) (lf 16174948559) (lf 9298240007368016167116))) (node (node (node (lf 581639) (lf 68726792364093) (lf 581639) (lf 581639)) (node (lf 10920724719606218145800) (lf 12885991488) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1581121) (lf 121510733373595)) (node (node (lf 5570256915) (lf 3211543) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 14227767313) (lf 16040583343) (lf 16040583343)) (lf 8412670172895966150788) (lf 1859683)) (node (node (lf 32437673631771) (lf 3309887) (lf 32437673631771) (lf 32437673631771)) (node (lf 16577405079) (lf 131953878499386) (lf 16577405079) (lf 16577405079)) (lf 6241755205) (lf 131407546245323)) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 14698586323) (lf 7449960527))) (node (node (node (lf 630813) (lf 210015244632126) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 16912449541) (lf 129205167055019) (lf 129205167055019)) (lf 106115288670369) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 3178789) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 17046683665) (lf 132504104607919) (lf 132504104607919)) (lf 1646665) (lf 1876069)) (node (node (lf 120409073901723) (lf 3162439) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953443865) (lf 119860189937736) (lf 35737953443865) (lf 35737953443865)) (lf 5436465227) (lf 68726792478821)) (node (node (lf 2886000675) (lf 3457393) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 51132995510293) (lf 1144046262788145326))) (node (node (node (lf 647175) (lf 3195139) (lf 647175) (lf 647175)) (node (lf 11879686315) (lf 13422362631) (lf 11879686315) (lf 11879686315)) (lf 97322144410151951708749891) (lf 16980353229)) (node (node (lf 7822230220957683957892) (lf 3260715) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 12080021544) (lf 12148170899) (lf 12148170899)) (lf 1044949476249747592) (lf 1062977070778040516)) (node (node (lf 85837127663781805736280084) (lf 3391829) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 15301640278) (lf 1531963) (lf 1531963)) (lf 14966972619) (lf 132507057873125)) (node (node (lf 29139809902627) (lf 3539321) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 52232641470535) (lf 132507057856721))))) (node (node (node (node (node (lf 286727) (lf 8892402629997261095088) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 3416479) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244527) (lf 8120885321)) (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 12685025453) (lf 1106006) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 1826911)) (node (node (lf 47830836371475) (lf 3457327) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550824083) (lf 704552) (lf 12550824083) (lf 12550824083)) (lf 50033081278531) (lf 7449665575)) (node (node (lf 10805813397) (lf 3424599) (lf 10805813397) (lf 10805813397)) (node (lf 33539064487963) (lf 17046683734) (lf 33539064487963) (lf 33539064487963)) (lf 8781650092566125297862) (lf 130307900350669))) (node (node (node (lf 172037) (lf 2040055) (lf 172037) (lf 172037)) (node (lf 3154436131) (lf 1089553) (lf 3154436131) (lf 3154436131)) (lf 17114341567) (lf 52232909905947)) (node (node (lf 1319057) (lf 3211535) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 10201735192) (lf 7449600047) (lf 7449600047)) (lf 125907571876035) (lf 1144036915530023070)) (node (node (lf 101715094462601) (lf 3277113) (lf 101715094462601) (lf 101715094462601)) (node (lf 103915996881045) (lf 131953475846196) (lf 103915996881045) (lf 103915996881045)) (lf 981897982156300482) (lf 61030211084363)) (node (node (lf 86441664369572614550798358) (lf 3277151) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 102816351084699) (lf 136355548954736) (lf 102816351084699) (lf 102816351084699)) (lf 8855378520966094717072) (lf 9298240007367613317292))) (node (node (node (lf 1122313) (lf 1711436585126035516) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 1089622) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238511067168) (lf 999920078253867210)) (node (node (lf 14161191059) (lf 3244315) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 14630920282) (lf 62126769446959) (lf 62126769446959)) (lf 47834058006599) (lf 876643)) (node (node (lf 50031738740763) (lf 3440961) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974287270038) (lf 116561118134336) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 13758980293) (lf 129207851638955)) (node (node (lf 10805829789) (lf 3391851) (lf 10805829789) (lf 10805829789)) (lf 35738221977645) (lf 981901281160872082) (lf 8523735087))) (node (node (node (lf 1679505) (lf 140204310388959) (lf 1679505) (lf 1679505)) (node (lf 3288703019) (lf 1187975) (lf 3288703019) (lf 3288703019)) (lf 869299194036617376) (lf 14832853197)) (node (node (lf 117108257235091) (lf 3211559) (lf 117108257235091) (lf 117108257235091)) (node (lf 1080969475564863632) (lf 105563317338136) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 5436416009) (lf 1603340847750594596)) (node (node (lf 1286173) (lf 3162443) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 138551887888456) (lf 12953526453) (lf 12953526453)) (lf 6375989323) (lf 68727060930661)) (node (node (lf 11208532131) (lf 3424627) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 121510330671253) (lf 1657386792662171728)))) (node (node (node (node (lf 9518817198302440767492) (lf 811091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 3359103) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956063) (lf 5704851481)) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 15906349229) (lf 15301927012) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 69825364451407)) (node (node (lf 711652314142883974) (lf 3309873) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339638579221) (lf 16107044904) (lf 31339638579221) (lf 31339638579221)) (lf 12175328513094859710530) (lf 196819963920422)) (node (node (lf 14832345237) (lf 3211609) (lf 14832345237) (lf 14832345237)) (node (lf 11584834534455804051482) (lf 136354072559706) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 62127843418185) (lf 139104396091621))) (node (node (node (lf 1220741) (lf 136905775456441) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 327685) (lf 26940786663461) (lf 26940786663461)) (lf 12819325087) (lf 12765561280206010400794)) (node (node (lf 1543675923) (lf 3326223) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 12080783412) (lf 12819243183) (lf 12819243183)) (lf 117111747322053) (lf 14832771233)) (node (node (lf 6789122479188201341064) (lf 3473723) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846776247694688404) (lf 105565599039546) (lf 846776247694688404) (lf 846776247694688404)) (lf 5436448843) (lf 59930564976683)) (node (node (lf 14966595743) (lf 3375461) (lf 14966595743) (lf 14966595743)) (node (lf 846779546229620890) (lf 139654620758136) (lf 846779546229620890) (lf 846779546229620890)) (lf 5704933443) (lf 62129856929871))) (node (node (node (lf 900799099506311300) (lf 16980345020) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082665643) (lf 15301910628) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421857) (lf 999919527894007962)) (node (node (lf 14161240211) (lf 3522847) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 15704662122) (lf 62126769446953) (lf 62126769446953)) (lf 5839052867) (lf 7181459491)) (node (node (lf 102815008792731) (lf 3391811) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 128655746220096) (lf 1515577) (lf 1515577)) (lf 14832771277) (lf 1062978719843958954)) (node (node (lf 12953329821) (lf 3195245) (lf 12953329821) (lf 12953329821)) (lf 68723839311901) (lf 5704933397) (lf 140203907735759))) (node (node (node (lf 1417373) (lf 140204243271902) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 1105960) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 99516339658901) (lf 3408169) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 119856968712216) (lf 3557187603) (lf 3557187603)) (lf 114912455598217) (lf 128108474425541)) (node (node (lf 6241361947) (lf 3342667) (lf 6241361947) (lf 6241361947)) (node (lf 16711688377) (lf 125358553464916) (lf 16711688377) (lf 16711688377)) (lf 7449862223) (lf 68727060930605)) (node (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 117112082825364) (lf 1657386792527724592)))) (node (node (node (node (lf 1204359) (lf 2023651) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 3473791) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719620923932702) (lf 1549304248285069336)) (node (node (lf 1695919) (lf 3211529) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 16107233392) (lf 3288719399) (lf 3288719399)) (lf 55530505150531) (lf 12913148743045081579550)) (node (node (lf 2214797333) (lf 3227955) (lf 2214797333) (lf 2214797333)) (node (lf 11363464596172608782372) (lf 102266661453876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509478091) (lf 136905372803273)) (node (node (lf 4228128799) (lf 3440987) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559979) (lf 131956697071716) (lf 105016045559979) (lf 105016045559979)) (lf 132505178595533) (lf 139104396091565))) (node (node (node (lf 73735) (lf 136905708339384) (lf 73735) (lf 73735)) (node (lf 31339370061861) (lf 12482723845) (lf 31339370061861) (lf 31339370061861)) (lf 17114325167) (lf 122610379350171)) (node (node (lf 1812127763) (lf 3227925) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 12886089792) (lf 16040452267) (lf 16040452267)) (lf 7822338331541218279556) (lf 122060556337312)) (node (node (lf 828750302635278472) (lf 3162431) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16577454265) (lf 119859250413626) (lf 16577454265) (lf 16577454265)) (lf 5436448837) (lf 13355938164705535475754)) (node (node (lf 12819095703) (lf 3539301) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 5839151123) (lf 69826572574799))) (node (node (node (lf 368645) (lf 2089087) (lf 368645) (lf 368645)) (node (lf 129205167038635) (lf 16107217008) (lf 129205167038635) (lf 129205167038635)) (lf 106115557171377) (lf 51133398294557)) (node (node (lf 46731190509587) (lf 3359011) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494649641645356941328) (lf 16644186232) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 109964519030918) (lf 15772442819)) (node (node (lf 120409073885339) (lf 3195205) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638497305) (lf 139650862661696) (lf 31339638497305) (lf 31339638497305)) (lf 15906611405) (lf 68727060930667)) (node (node (lf 2617548835) (lf 3375473) (lf 2617548835) (lf 2617548835)) (lf 95509714830349899919622172) (lf 6241820741) (lf 1144046262788374734))) (node (node (node (lf 253969) (lf 1148553160883421374) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 12483354682) (lf 7315234853) (lf 7315234853)) (lf 5570617411) (lf 14832804045)) (node (node (lf 6641530511650192507012) (lf 3162411) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 136349643374616) (lf 1482931) (lf 1482931)) (lf 936859236700815496) (lf 130307766132901)) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280857) (lf 138552693194836) (lf 136901614280857) (lf 136901614280857)) (lf 14966989007) (lf 110016824881924623630434348)) (node (node (lf 15235113123) (lf 3449251) (lf 15235113123) (lf 15235113123)) (lf 139100905971869) (lf 5839151175) (lf 132507192074449)))) (node (node (node (node (lf 1597587) (lf 1859763) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049348) (lf 1105925) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691405471) (lf 52233044189211)) (node (node (lf 270353) (lf 3260685) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 16912539772) (lf 4228243499) (lf 4228243499)) (lf 55531042086981) (lf 17114587343)) (node (node (lf 88520954929301) (lf 3424565) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608667668) (lf 12080300084) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 136355080077512)) (node (node (lf 6375596059) (lf 3277149) (lf 6375596059) (lf 6375596059)) (node (lf 103916399583387) (lf 131957099724906) (lf 103916399583387) (lf 103916399583387)) (lf 14027432137) (lf 9298240007368016167084))) (node (node (node (lf 1122439) (lf 208915598770268) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218129416) (lf 13422862408) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 35738222010417) (lf 122610245066955)) (node (node (lf 82814444134824463330082835) (lf 3424537) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8781505959783715651750) (lf 14228267092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670172896167501956) (lf 827491)) (node (node (lf 50029859676187) (lf 3326271) (lf 50029859676187) (lf 50029859676187)) (node (lf 16577454231) (lf 136351925076026) (lf 16577454231) (lf 16577454231)) (lf 7315497029) (lf 130307900137643)) (node (node (lf 1318945) (lf 3457383) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 14295916739) (lf 7449960495))) (node (node (node (lf 630829) (lf 210015244501054) (lf 630829) (lf 630829)) (node (lf 129205167022243) (lf 16912523388) (lf 129205167022243) (lf 129205167022243)) (lf 7121298999747529801888) (lf 68725718556701)) (node (node (lf 46732801187861) (lf 3195173) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 17046839422) (lf 132504104607917) (lf 132504104607917)) (lf 44535120453701) (lf 59930162520101)) (node (node (lf 120409073868947) (lf 3211591) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023593) (lf 125357748158536) (lf 66524816023593) (lf 66524816023593)) (lf 5436465223) (lf 59930565189709)) (node (node (lf 3422871587) (lf 3482023) (lf 3422871587) (lf 3422871587)) (lf 139101174472891) (lf 12544200348022960848916) (lf 1144045712696787118))) (node (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 13422878792) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 16980353181)) (node (node (lf 7822230220957885309060) (lf 3309867) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1532083) (lf 12482723880) (lf 1532083) (lf 1532083)) (lf 1044949476249731208) (lf 1062977070778040484)) (node (node (lf 10805813403) (lf 3424597) (lf 10805813403) (lf 10805813403)) (node (lf 34638710399027) (lf 15704342614) (lf 34638710399027) (lf 34638710399027)) (lf 16040714443) (lf 139104396091627)) (node (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401632412) (lf 12617996332616565440534) (lf 132507057660081))))) (node (node (node (node (node (lf 286739) (lf 1085498367919390896) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 3441021) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244511) (lf 5839069209)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 15906250925) (lf 14630469639) (lf 15906250925) (lf 15906250925)) (lf 14161600707) (lf 52232909938767)) (node (node (lf 10256524826167014998022) (lf 3178801) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 14630469672) (lf 1482805) (lf 1482805)) (lf 58829979639883) (lf 196819964149830)) (node (node (lf 12684894365) (lf 3473751) (lf 12684894365) (lf 12684894365)) (node (lf 34638576115755) (lf 125358956118106) (lf 34638576115755) (lf 34638576115755)) (lf 1712209) (lf 130307900350637))) (node (node (node (lf 303109) (lf 2089207) (lf 303109) (lf 303109)) (node (lf 10846892702916925472774) (lf 1187973) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200686117039) (lf 12765570287955625001034)) (node (node (lf 1450129) (lf 3244303) (lf 1450129) (lf 1450129)) (node (lf 91277957943850287122169894) (lf 327697) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 117111747289283) (lf 14967087313)) (node (node (lf 88520954912905) (lf 3359035) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163571364) (lf 136351522422836) (lf 846777897163571364) (lf 846777897163571364)) (lf 1053955576194228418) (lf 61030211084331)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844221098) (lf 138554572243056) (lf 855787295844221098) (lf 855787295844221098)) (lf 1728595) (lf 1957999))) (node (node (node (lf 40134926082057) (lf 139104127525053) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994520702001000833058) (lf 14630469637) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208974138999439392) (lf 999920078253867162)) (node (node (lf 10403111059) (lf 3277083) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 15301640209) (lf 35737416605737) (lf 35737416605737)) (lf 5302198343) (lf 811075)) (node (node (lf 50031738707987) (lf 3473729) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107986675349635222) (lf 12885606464) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 14832738507) (lf 1071986469458690250)) (node (node (lf 10805829785) (lf 3441003) (lf 10805829785) (lf 10805829785)) (lf 35738221977629) (lf 1744981) (lf 140203907735787))) (node (node (node (lf 1286277) (lf 140204310388927) (lf 1286277) (lf 1286277)) (node (lf 3020251173) (lf 10200743943) (lf 3020251173) (lf 3020251173)) (lf 869298094524989600) (lf 16980353243)) (node (node (lf 99516339626131) (lf 3227943) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 109961363914776) (lf 1466419) (lf 1466419)) (lf 12101424440460528091144) (lf 1603336999258325028)) (node (node (lf 2214830107) (lf 3195211) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 139651399532616) (lf 12416622745) (lf 12416622745)) (lf 7449731147) (lf 62129722662989)) (node (node (lf 11476967587) (lf 3473779) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 120960574963908) (lf 1657386792662171696)))) (node (node (node (node (lf 1204357) (lf 811059) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 3383707) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 8120868889)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 15704342535) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8338874188302428700867) (lf 69825364451359)) (node (node (lf 1253401) (lf 3326257) (lf 1253401) (lf 1253401)) (node (lf 33538661834789) (lf 16643981352) (lf 33538661834789) (lf 33538661834789)) (lf 12175328519692063703115) (lf 136905372803301)) (node (node (lf 14832607389) (lf 3293529) (lf 14832607389) (lf 14832607389)) (node (lf 11584834534455803985946) (lf 138553095848026) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 12396576851988690042896) (lf 132507057823949))) (node (node (node (lf 1351813) (lf 16712122600) (lf 1351813) (lf 1351813)) (node (lf 31338833174565) (lf 1089576) (lf 31338833174565) (lf 31338833174565)) (lf 17114325179) (lf 12765570287405265141786)) (node (node (lf 1812111379) (lf 3490067) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 12482723857) (lf 16040468655) (lf 16040468655)) (lf 125907840344261) (lf 14899970256)) (node (node (lf 720660063086346376) (lf 3506491) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846777897163456660) (lf 109963645616186) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 61030076801067)) (node (node (lf 10671579287) (lf 3391845) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 139654889193596) (lf 855786745484361882) (lf 855786745484361882)) (lf 5704933395) (lf 8523751535))) (node (node (node (lf 237585) (lf 139104060407996) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 15704342533) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389105) (lf 1810525)) (node (node (lf 7748434236364146507923) (lf 3178785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 16107044881) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5839118407) (lf 15772459235)) (node (node (lf 120407194837147) (lf 3424579) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953542185) (lf 131954281152576) (lf 35737953542185) (lf 35737953542185)) (lf 15906513101) (lf 1071985919098699946)) (node (node (lf 12953329817) (lf 3309933) (lf 12953329817) (lf 12953329817)) (lf 68723570810925) (lf 51132995625029) (lf 140203907735727))) (node (node (node (lf 1679517) (lf 140204243271870) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 12080021511) (lf 4094042157) (lf 4094042157)) (lf 5570601027) (lf 121510733455517)) (node (node (lf 117108525703317) (lf 3424553) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840803) (lf 125354526933016) (lf 3959840803) (lf 3959840803)) (lf 128106595131529) (lf 128108474425509)) (node (node (lf 2214830101) (lf 3457357) (lf 2214830101) (lf 2214830101)) (node (lf 16711622809) (lf 128657088397396) (lf 16711622809) (lf 16711622809)) (lf 100949364644900102929465414) (lf 68726792429645)) (node (node (lf 12013854883) (lf 3375481) (lf 12013854883) (lf 12013854883)) (lf 139101174472877) (lf 990909030104334484) (lf 132507192107241)))) (node (node (node (node (lf 1335431) (lf 2023635) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 3506559) (lf 810742502000967812) (lf 810742502000967812)) (lf 11732696719070832476190) (lf 1549304248150851608)) (node (node (lf 927837191354318982) (lf 3178765) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 16643981319) (lf 4228259887) (lf 4228259887)) (lf 55531042021443) (lf 14967070927)) (node (node (lf 1677893641) (lf 3277107) (lf 1677893641) (lf 1677893641)) (node (lf 11363464596172608782356) (lf 105565196386356) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410282221763) (lf 1117024664621449416)) (node (node (lf 6375612447) (lf 3473755) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559963) (lf 136354743648356) (lf 105016045559963) (lf 105016045559963)) (lf 14027448521) (lf 139104127590605))) (node (node (node (lf 188423) (lf 16712007864) (lf 188423) (lf 188423)) (node (lf 10920724719606218145828) (lf 12483338298) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17114325151) (lf 121510733439179)) (node (node (lf 3422740499) (lf 3277077) (lf 3422740499) (lf 3422740499)) (node (lf 12819226791) (lf 13422362641) (lf 12819226791) (lf 12819226791)) (lf 8412634141899923931268) (lf 14899871904)) (node (node (lf 828750302635262088) (lf 3211583) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416508055) (lf 125356808634426) (lf 12416508055) (lf 12416508055)) (lf 6241787981) (lf 13355938164705535279146)) (node (node (lf 14966579351) (lf 3359079) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 6107586627) (lf 69826572574767))) (node (node (node (lf 630789) (lf 69826438225983) (lf 630789) (lf 630789)) (node (lf 102816082649251) (lf 16643981317) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171361) (lf 68725718605901)) (node (node (lf 46732801122323) (lf 3457315) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 16912449553) (lf 106114751783085) (lf 106114751783085)) (lf 113263121064070) (lf 15772442787)) (node (node (lf 102815008776339) (lf 3227973) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119913) (lf 116561655005256) (lf 66524279119913) (lf 66524279119913)) (lf 8707854109071898132676) (lf 62129722712141)) (node (node (lf 2885984291) (lf 3408241) (lf 2885984291) (lf 2885984291)) (lf 106115557187765) (lf 6241820693) (lf 1144046262788374702))) (node (node (node (lf 385041) (lf 3162371) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 12885426183) (lf 7315365933) (lf 7315365933)) (lf 6644359235) (lf 16980353237)) (node (node (lf 7822122132367603810436) (lf 3195179) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 138548666662936) (lf 12550840499) (lf 12550840499)) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 6241361941) (lf 3244369) (lf 6241361941) (lf 6241361941)) (node (lf 136902151184537) (lf 139652204838996) (lf 136902151184537) (lf 136902151184537)) (lf 16040730831) (lf 110016824868412175078228012)) (node (node (lf 8338730055520019054755) (lf 3473785) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7084401006900703232156) (lf 6376054855) (lf 132507192074417)))) (node (node (node (node (lf 1597603) (lf 1728691) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1089543) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 51133398278219)) (node (node (lf 401425) (lf 3293453) (lf 401425) (lf 401425)) (node (lf 7449468971) (lf 17046683655) (lf 7449468971) (lf 7449468971)) (lf 97926090784102505085681668) (lf 17114587295)) (node (node (lf 84122774184073) (lf 3473717) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996995733) (lf 119858847760436) (lf 103915996995733) (lf 103915996995733)) (lf 129206509461699) (lf 136355549880520)) (node (node (lf 4228112407) (lf 3342685) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 136355146301546) (lf 105015911276715) (lf 105015911276715)) (lf 132505178579145) (lf 8855504637150434525356))) (node (node (node (lf 1237127) (lf 208915598770236) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 14227767301) (lf 1400875) (lf 1400875)) (lf 11806208975238779568176) (lf 122610245066907)) (node (node (lf 10134659219) (lf 3490073) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 704529) (lf 1450033) (lf 1450033)) (lf 1630279) (lf 7181475939)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 16577257623) (lf 138550948364346) (lf 16577257623) (lf 16577257623)) (lf 7315628109) (lf 131407411962059)) (node (node (lf 35736342749209) (lf 3506535) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 14295916691) (lf 69826438324303))) (node (node (node (lf 9887797121271134814212) (lf 1720444884026638398) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 17046683653) (lf 837765199746654370) (lf 837765199746654370)) (lf 869299194305118384) (lf 12839352759550854397980)) (node (node (lf 83417800140907063963435012) (lf 3227941) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864788446912544912) (lf 10200875032) (lf 864788446912544912) (lf 864788446912544912)) (lf 5436416071) (lf 55531981545509)) (node (node (lf 837756402579759250) (lf 3227975) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524816023577) (lf 128656283091016) (lf 66524816023577) (lf 66524816023577)) (lf 6376005711) (lf 59930565189677)) (node (node (lf 3422904355) (lf 3539313) (lf 3422904355) (lf 3422904355)) (lf 103916399665325) (lf 121510330785989) (lf 1974385))) (node (node (node (lf 647199) (lf 3227907) (lf 647199) (lf 647199)) (node (lf 12684992683) (lf 14227767303) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 1237015) (lf 3326251) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 12885426216) (lf 1466531) (lf 1466531)) (lf 1663051) (lf 1044961022799544484)) (node (node (lf 10537361557) (lf 3473749) (lf 10537361557) (lf 10537361557)) (node (lf 34638710399019) (lf 16107044950) (lf 34638710399019) (lf 34638710399019)) (lf 14966972615) (lf 132507057873101)) (node (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 5839167561) (lf 132506789224625))))))
set_option maxRecDepth 524288 in
private def p2463887 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b926bac5270c99252650c8441111f223c4a44d73941a22446b8c9ad0dc935be3dc87069adb2ee46ad4d6b845a1f9a6b4c84317732ee44d84d6786d20bd41934d658f721c226b1c36508cd358624c86e29abf16cc43c4d5d8d7e1d7424e86e29ab71d6c41f4d59904620826abc6bf17bb1d4c371487b93fe21ea47fcbdd0105221e47f850b110e25b25e4c7e5179227526aac7390e6a14cc2854d538eb62f026a3c0a7014a0d4c6a38ab49aa3036418b4d4f86a60ba41d98314977707e43a88c22912f225c02f49f3977627ca6a6c49b0dc5352e176887897af100c1d3487990f22f5a6a4c75b1079351e21284649a8b0f244204d4381b60c5a6a0c6e31a7f2eec4d84d3d848209143148627027e051c284850317a1217e204885e92cb27f44b243fb88fe151425d43f987f601b41fc433783ca0cdc1954d3b8b76191a635cd3918b61e4c6354d39909a212c3408caa999316846644c5b87e2316a69bc54f0a961bea699cd331a6b19ec3cb88489a6731bc6974d31839a19f43594d2f9092212c33e8c5a9a5b2ffc2924d2b8aaa01cc33e87a29a53154425a4d278aa212ea692c06300ca02a43d1880a9a432f8c3cb87991a41348e5f187950f2634864e180731a3f0fc44264be39092212c1f789c38ce62f8a311c843140222444e189e10e66188c4094d1d884a21c268dc1cf026923c640d85ec911b08e4478888d1a3327dc4154d178d5a17c268ac80b055e2002684c601147d258e4ee89629237342448d4d138cee344625885f09a1f293c3ad8a4a9a1b0a240394d0b988a08f2684c8891a0f27c44154d0586ea20ca681c9ad0f5e224450688629a0320f467fcc51140131863d78c6099fb1f1c6034cfb98ae0c724c2c9f513092606507898099f30b3411e4cf7984e26b267ac083082622a44e9893899e7087c3864cf18b0e1ad2677c6c519db13243834ceb8d9e2082674c6cf0ef61bf265ac55f196926864fe89a099cf0bdc1eb8326935326a4456c083110e22b2672c8251065338e1df838c99c3334442c4cdf903a1d2266ecccd1495336e1b4883499b31a1442e4cd78f1e01ca66ac3ed109923ce44788f299a71f0c42c48ef93ea23ba668cc511359333e6638840999b00a40138c46999712c437d4cc98f1e202a655c7931955318e413842518c5331e5dc891c998b1ebc661c6bd0e0d330635e870a997f1af43d78708990710646414cbd85fa10bc1d448ed904a00a40138023106620bc1b687150e2628b451c8a5314960b3435e823d0dce26bc4764cbb856e025a65cc70f105d32de1b48832996b158442c4cb386e620ca4d9c9b3105532c6502891a995f1a14656cc9910b126be50289ae99571e5403948bf935622fa654c82b0f5e3152653cc3510b532963d7885a9947326442e4ca18e2a20ba64fc4ad0bcd327644589f2918327f44604c9b90b63266506889113de20aa64bc9f313ea251264ac9451927222c4f9882a992321742b6885a914b020c0a588a5118727fc4614c8f85fa0f741d44c8d8eca308a644cc891231314e629885c99171ed442c4c899122321e506885c990b0f8c1d44c8385fa0d12640ca0d112227543f34c7f8f9a31f62cd880698f712cc0394c79904a0bd41b4834498ef0ee44204c75911a23c2639c8131232283c4f04c71894e179a637c79900e531b648c8891141a2162635c67f109131a64f88c67940a280a632c8891371318e17a83650689311662288f098bb16ec62e4c619122283442d4c5f8a46193262ec6630c8d2486447892098b70fbc03949b393e2281448d831892ff26cc4ee897e92f728144bd4c598d7a0c643738c5797d2247a62ac85b18a727bc628ca0f1419313e61389ee989b1fac625c9f313ea2762624c4c70e0d311e35e86e6988b27744fb48e793da239a621c36d1061288e1c589279122249a50eca23143a10b4215809698830ba461fc027004a0c6261ec36d106530ee3888c39896213f261bc783109530d64fa8a1292bf27b44af4c338d8a204a5facbf5123530c62d58a3e985f0bd44128369068d30b61f6884a9857133c36287bb0e0d23ee46389d311f530a617483bf0629309e50789b6984b126c3734c238d7a1b92610c8231065307e07585ea983b0fa40394bff8a8e2ffa60dc293048d306637f86fd0aa61e440394c098b02302260bc25d0e9d305635f87530e69304e0fc832c98231afc3ad8732981f1afc3ad8bc10e6630365008c0b941e270a604c2bb012d301e411886c980b1afc39c4c038a920a040394c0184ae0eba5ffc54910912ff640f839b0c8d2fee369882097f31f344364bf7935e2fd650289f097e727744de4bf1862a2fbe0fc870097db034418c4beb82ba191a5f4c88d13652f9e1d4881910dd1d063a0886e90fb21f406b887b00192f9610b8700979322445e44bcf801a081c5e74be38ce201ca5f0c3e70f112f7e3a4874f051a15240394bdd914a226602f887d11312f6e3d4870897b321e406b8bd790ee00325eac6d50a461d325e9c0dd17a300345e7c05f10ee27f444b4bcb9796228a5e6c965179727f44b94bc9936e1c1a3c4c78b0f1201ca5e3c5210d4219125e2c2f707ae0ea25e1c76517830f2441f4bbf801a020c43d89ff11492ef64528082977720f45dcc88b140d2ede409882b13c2283c4f74bb5890611fc3a34bb381e217b25d8c02d018205fc0af808500e5) (ReplayFast.packedGroup 6 0x1d443804e618eaa20fa714ce290fc9397e6c08e5d99fe222a72dc7af16e139660e684629caf1af45b6487b90f6003266fccdf074d255e4f689569cab0ec41d3495593fe2552729c3dd109539463a98b6e83df07bc0f683a69c9f207436786d304c20e9a726ccff107d392e1d88a03940a280c41f4e4984fa0e9a723c7a710e939162ce86b09c871ee442c4bcb9796020a720c25d074d38fe17b83a69c7b12443734e3b894a1bea71cc75516dd38de1d8845e9c6312fc7184e3596d218245744e33847e3052718c58709e937363b28e2a936f37344db4e2f8b622daa716c5a3101138ae3f38e29907e319c4eb4db5895e1bea66bc3af074e06045ef479d8f22335a3cdc79b00e21e72066c0cd1b69256e4fe895a9c4f01bc036879e9c4b16ec336884d1a760d26322828d03022ffc0394341869220641a04e238d262172653c80f137a216a4ddcca7137538861668409087d362617e8821074e0eb42168d889c3f2fd418a4e1d8d0219fc0394e1b8cf619f40394e1980de01c41fb4e17837210e270ac7550fc9384e1958327031603da708c42302160d12707cb3907722d32706c9e3102532ee0208cba9c171f3c218886e9c1300b401885ec9c0f1c3c3814e05886e21c2701c28507ed37fe1028dff1b65380632386490916149a632c4c91026319438348a393fa228a6ffcc57062937f623f852699ef1c1c67b86e29bf700b40c58caa9bf300b401885ee9bef062c2f54df585d20c524bfc97f0dcd37ce217834a9be31d446f7c2cd0fd9018e35e806292fb27d44be49b193ea26c245ec9f5117926f64de8a149bc71d946f18cc492c327d44b04ded9426216a6f5c745075d37a6065815e9bcf0bd44104de58d7a1d946a64de185fa20826efc7a70e91377635e87af186b204c42c8c3513c9376e6e08c769bb31e9c42d4d97942a1fac4edc9dd13b5364e0308d8d8152029435b4d8b8e22332a6c3c40910b535f62648cc29a4b1d4c6bb45c58036007c2e24c0d8e22202a453c8a7010526f64ee89bd0e0d2ac63c6884a91231e9c403488b8eaa20f2444c01d02ba35d23a0cc0d0e69021e6e08d4480cb128c38b40638eca1b8a030c06100ca365a030cd251bb2019456a88231bb602140318061155a10044448ab1197a0bf4217863502c2362c00d808700c620841d3874104c122266ed8ad91a4a2ad41e48dd900ca2b54411889115a2193c63b82e91406281c444888b12862474419834d06de0c5c5528aa9059a04542234d259bb201946928ad49a8f193c4204d25814e0294212808986da1192032cac11b0e019455a8089014a028c3048aa501e20dc409b4089955a019455a8dd90c9e376c56c808913e222245018c391562107c05380a51b1e118a61cc3bf108102266ec882b069a351a032c065140622244f88089155a21961a9882a81130194501888913e2361c415835f1b1a2a9408480f11b2501966ed8ad911222b446ec8d870c9e0224042806500c231dc558883d1a8a21043a887650eaa2ab41d88ac9159a0bdc3678c3910ca1d1c292801d0b7a058441088691b95219617b886510d620846c58dca987316ec319882110ca1d1a4f9c88914063512448cddb15b237645608d870c9e02a4053806300c2378455a882713e62b5455c870f15922aa435e8c39108228045038891111626dc4d88d7d0f8e21bc403842f0ea20ff46d986e5155a07e46b34c399bb62b641e48cb715592ae6413882e93e72b6405389f30f4e1f1c6ef8acd157234946ee80a9014630e255ccab91bc927ce05480a7100e1d444f98de590560d745544ab993de27c44488889136e280c383883d09922ae26f1c9b71122280441e4de1814e0294212846506da0dac56a860915492ae63ad8ab90e222b226efc7c70d8a2b326eec6051571376e33b8d869bb3361c04480850cc61a926ebc82b0eca27ca6eacdc11081374e6138a009ba3248418a4dcf8f5e21643f28a0d941a373650789d49b970bdc1d44dc981e204da6e3ccff1081371667f88589b8727cc4154dc19926281a6dfc8f3047936f63d486c50e0d305e36b8c169b770bf41d34db9880621ba6dbc4030fce1e9c4374db59b2220826d9c2051845321e4488403190d36c63d388589b5f26ec4458a1310b136b63ed87469b571d443714da981b60c62632cc6513c5369e5098da593ea26ea6d1c205062a315c61249e1902627844488919135a0c642ec86e69b430dac09a4d9f87660e326cac89113c2204a6c8c01b003a1b626c6c0a501460d341af81351549361e55e8ac11b0e2af40518d91014a363409a8aa50c062b026c7c3b1108136366c88ac1157a02a405280a3011229940308a271b1a180c552812f01f600746ca84d909f6363a6cacabd158202a4051808914ca01945138d9f097617fc6ca8ab89b3f1c4c6c74d9d840a0c726cdc205188d36361ba8d8c9b330b3411d4d91957a2b046c38abd1b222b046c680a501460184513810906de03ec09b4d97996e2b526cac4d909e9364e05280a3010a29940868367026d36465608d87196f209465b4d8f8bfe2ae26c6c6031549362e04280611b1303340b04d878c022b526c2c2cd0fcd35f638a8d7d1571360e5688d818f5621626bfc5c302bd35ce35f87531ae535f603280630db61e8c56686bf0152029c40387a719d935ee5fb86e49af3199c4264d738f5635cc42c4d778d7e)) (q (ReplayFast.packedGroup 6 0xd5c4154ee194b22b546978b9e987b209461e4edf904a20cc1b6836f15c922be10183b5058e09044574edd904a0dbc4194edb828e2f4276ccd8116193b5e45a889a95bb298456e8ba316aa34be76386810cfe1e246974ed5958a006400a801712d53b4e48c89fe9da30ba44984ecf86ee20ca766c82310e13b2e48a8c0b1a7a1cd275ecebd029122be3af88ae9d931d7c4f44ec7909221341f887889d8b0bfc1154ec3926228424b4c87f12d13b064f88ebf8d7a24c2644c409191227fa75ec8c317793aee75d835d06a62bea75dcaff06ae2c5a4ffc3b313fd3ae6127874a9d6f15d42bf84fa9d6b097466b4eb381e60fac1944eb183660582757c79d00e63ab625987009d570ad415c81f69d53097473a87489d4f39d43a34ea5812a15ec3a789ed04bd3a8e2bf84d89acb1b146b24e999d323a865d1875b17353a7e5d18ba91d3b1ea43994e9b8366057a74ccba31d2a2e6a74bc6bd0eb61b8a74ac6bf0dc52a465488b9d0eb62e52749c0910fb53836017802d0655323e36b82f910412ec62de86d510412a860db810c953b12b427a4a99894613d20f5c2f9104207ac1934a9586520cbc17c82188147028c0264a918eaa1d945c94a8d94b22b540394a898b761b3c25585230bde1d1c4f6864b0f0a2ec2542cb0f167a2c9c53c8b9694e300c42558a70950317b40c685e694fb09ec3a44a79877e1d945108a75998e20fa538c03f00820d02536c06f02bd29a63a389ed0f4929963a48a638e0227ae0f389ea94bb0dbc5704a21840a30a250fc36f15dd283e195832905120862502c5bb0a46146c31984b70bcd27fe174834f040a0c524fec523091d27d6389883493db1d1c140874e93d709f410b49e98406308a010ca550041279652289e493bb29044ee49d39476274a4e6ca5d139926ae52c89aa934f29844d3499994a226624c9ca3d132526465198990931f28ac4c74989949a26224b8ca2f12e125be51b896e92d729244b549e78832323a04bca27012d259e5138966927f289449f403d805600f2019ca1f00650136015804c809700ac0254049813600d402440979442025a00cc019012d005e00b8096802b005404b4021952a00824f2ca8500412776540802093a729e401049cd953a00824d5ca990041269e550802093332a44010499394fa00824c8ca710041263e534802093132a34010497194da00824b7ca75004125ae544802092cf2994010493f94c60082046c08d0041022e04580208087010c01040418082008201ec03d004100ce0198020811f023c010403f807e008202fc93f00bd003649f800c927b24fc49e490f927e243a041c9a70105220e4d3888292a3269c4c7494f934e25aa44ec9d3113922164e988849103274c44048c993da232243fc9ed10fd237e4f688de916b27b445a48cd93fe23324a6c9ff1399252e4ff896691ef27fc47b48dd93fe2372459c9ff1165232e4fe88ca926b27f449a48f593fa23d2471c9fd11c522e64fe88b8920327d448048d593ea2352498ca051c19235e50288d6925328144c94917940a24a2454ca0f11512456507899084f3252c13c48ab929622aa0d2c94b034905ee4a5817a9227252c49848a19356228205ec9ab017924464d58998920b26ac4c4456f93ba15ba2a0c9dd0a8111ee4ee847a854f277415348af93ba22ba0f1c9dd03c5204e4f58812920727a4409490193ca204a46cc9e7102515be4b8856e8a8325bc2a0447b92a211ea46bc94d08f523564a7847a85e7245c17948cd92260bca465c91105e5232648a82f2854f24141534279920609e2457c90104f1078e46b81e2915723640f148a991aa078a0d2c8cd0349228646581a482f723240bd40bd915e02f2041c8ab01052276454808280bf228402f489b9136017a442c89d00bd0036442800c9107220c00648819102003243fc87f001933de35e8cf6819b032c06648898b86222243bc02710ed0cde17f83369c231ea46774d2986d63842642c2f719090b4e04f82d285a3027c16842d5813e0b520e1c09d0385038601280e0859f027c167420d804e0832104c0270411082e013820a820f00dc08342278072089a268c03b09a1127e014849e8b1f02842c740498046012206fc02501bd349e1b98ce69a3b00c46944c1b904e34722d2c0311a4d136602184d889ab010c26a44d78086135a25cc0310971013601e804c85c302a42d240f5805a03d207cc02d01f103de01680f681f700b407d40a7814e0b8216fc0a705bd0b8e05382e285cb029c17241d1814a0742025c03d009509961328c1a9813010c604410d807e043225ac031096903f601680fc843b00bc10e422b808208aa25dc031097512de01884b6897b00c425e4219805e086210dc02f0435085e01782169bfb15146fe43fb80620fea43bc6bd0d8e1b24006820b10ee27f446d4e9180e21002747c5210c893a36290874c9d17073c35c4c33941a216a4f1ca0513c630ca744c5210e8d3a1e2c1857510113a1640185771015137626e87e49d0714842c249c993ba2722740c315123b27d448e4e7f8d122daa4e2ca05138939f60be84609cf7208c4374e7983660ea273bc5b116d139d63bf878100e539ce3c4884a9ce309541d348a39146020a737c28104c139b61e888409cd703641e883169ccf399c5ab4e6982ee0c5a44fc05f134e227a733c60516d1399640f83a89cc7) (ReplayFast.packedGroup 6 0x7ec069858b10fe130428250399922216c0fd819d053e3f965de87ab1fc940de2a2864aa06b2804819cc511fd91cbe1748a01124e0e2c14f838d140e24748128083113a2ef447e88c70e5e16bc7be814b03f63e42818c6fd0e021c4c25a4cc7998e30e2817c715106940b61aa8d42a03f331c18b4fc798523f1c80f49bd8f86131c4de8cd2a05712c42f64fab800e02bc7d58248a05308d43f54a718b762df45bd88250d9e208418082ff13ca29c45318bd4a04f0b243b687e6a04b0094013831aa047027c3f55021930a17f280fc39103f6092280ec5a91705406e4ae84d0a0330c0417f89d2a02f0d546a88f07113140562048ef387663bca809c40910b9404674d864aa01f311c5cc4fab85d20eec7d5500d8af2149a7f9cff30c89402e3bd86faa01327ac3a650078b860c0441050058b622e02282c899112e2ef443c87b50a0a15ba801cb9f0d7e2e5a800cee317553ffe2f38f9d0922366c5cb4ffd8b1a1d5c3f24ffb85fe3fe636b882097f70bfc5fd4ff78c5214c43174ff58a1a18ba6c1c7bf1b053fce0d9864a9fe322744694fef84520d0a6fcc17f018203d2042c5bb0cda37e42f385eb1a761914068817f0182057c23f8545062e024c04283b10a4e1e244284e6985d239a26c1c2051b0522961748317071a0e2c06b819d11493fb63d788589fd71e0c4284e69877a39a27f4c53f11313f9e5de8fe591ee09227f1c1fb06313f863c187009aa30ba41de8d509fbf0e4411f87489fbb0f0441f826b07153f6e208840f17793f663b889e8955b2ab400a8019002e26427ebc5010c4d3f5676e8aec9fa727c44f7891718a20e3430e885c9fa3245c7e24fcf8ca63f2a7e6ccff10b93f2e6e08c38816b066405a814a9f930a5c11d4fc783363e5279cc2e91e713f1605780b3072224c414e8fa69f87230c0a54fc185d20efc61c883f0a7e288c7df816d02ee0e3418b891d12553efe32f888513393ef60bb8fbb92360c5a7dcc53f0cbe267c02f891b1e0d3ede00b89709f6b005c4d54a2385d2288a76bced701c13ece5dc883e9f631c3c6214faf8d9e1c027d6c7b9173d3eae100831a95132dcc2dd8ad514b22e5c7d086cf151203bc07285e70e9226ac259825300e53ea641289f49f4f1cac1244fa590562b4a7d1c4b10e053e865b98f9f8b7617aa7cec4b10bcd3e6e6fa8f071f3307ec5e84f978956179a7cac2e91e0e0c5c44280af118e052a397c2e9140e280448e8901124e0e341c581e10e5e092402c82010296035c18d4f8f85d20efc7c98c911426284448e8c67122e3d3c7838c39071a196c7c788c1112d3e4e17483bf113a228c4638f93187220fc32d865d112e288e783826b144624627c9c2e9140e280448e89271f1e0e327c8c0dd06353e3e1748f4f062e3e3606b814a9f172fcc46c4f8986ae20ac7c3c35705d20efc4f889ef18ce32c448b8c39107e3cb46fa8f4f062e14fc0fd80d70ba2225c44d887f1b2a230447a86cb02963e1612483909e6b19b4424884d0b763cd41a44f838f5e2c927c0c84d10961e644e14f7f92962ef27bec5ad0b5e21ea7bdc1ed04bd3de62d48b849eef0c6435f8c729eeb1afc6b8cd951ae13dce17f8301134d3dc604d809f04793dbe14c82a3046d3db623889309ed7296456a8d21172d3da61d8884c9ecf3d641244f6589361ba27b1c7af169d23ee0a588fb04913d86389882e9ebf34845bd4f5d8ce6347a7adc409168d3d662d68f578d9624027aac6d71ea7094c3a44f51869a33927a7c2e9077a3d3606e83169e9706b42314f49803200540204f47808e08ea7a0c7350a661ce279fc8c311ee09241c880af02953b9e36787870e013b6635f875d0e69360e35f87c11dcd2b3676c866d109a0ec442485bb1bf20dec79f8f411e8a3d1c69087830f1a360c5664f478b7619b46fc8ac91a5e348c5c98d8117293d161028f43923637d27a0c5bb0cda37e456a8ee11a4636045d24f3f8cda2134424828d0b7637dc1fb4f3d840a1ba276cc66d109a0ec442485bb1bf20ba41bd8aa9161e0d2476c8a131e763aec79ac3f118b62ffc2a9864b1e6a17ba76cc66d0b7637e455483490d0a21742048aff1a5e348c76c8b0a9e77247479cc3171e6f03442f548a5853e22921a4c84d10920d243234f338af637f2797cf2f07193896336884d10920a342dd8df91c4a3ccc0c5807317fe192c79ac0c11d353cce2dd866d0bd53cc6366887b177a103c3e0885a9e5f244c50c4f2d86ae3c1e1748f069e570c642e9c80d0ba61b9a794c5ad0b5e21e2793cf1512623c962dc887e9e471024790c35d19453c7e10286bd1b66334c3738bbd0a7a226278eca3b156a2d34425884d0d021e2278dc77500be274278ccebb10553c5e4f881e313ed3c563658f138b6e24c20f1cbf305d21b1449885b90b6e3c4438487bd114e21fc12281fb03c53c461118221177d3c3e3dc8cac9e1b07e437e4f0b961e3bcc5d24f09859a10fa783c3bb1e0b080418a4efd8f063bf470e88489e0716e42db8145177d3c0616687ea9dff0db45a14efd8f321b3c425828904fe1c043a4874d095615f46964efb92ca225a77cc92b132a34f41c54ef7911e286277ac70f0df93bce166834f087d3bc61bb88369ddf20944174c43904a310a61ac6c50f7230d2776ca1110b13bae3628b929dd31ee45c94ee78dca2ef43ae88989dcb104420788fe9dc7))) (q (q (ReplayFast.packedGroup 6 0x2b266ab8cd11b012b06174837b04f2213e3008b0284f328bc5548f351a5e2c1c8408b0a810b02148308ac920c20ba483140a5a072419a042c085109e41bc174837b04f202945608b8097b32fa446c4ac195aa29643428689171a199c7b58f3516e616a435785871d8e2e7c3d586bf0ea623642b7c9db0fc902961ab882b13de31442b780a515821eac42d8b7b06ae20ac4f889c51e8a0dfc60a4ac186ae20ac4fb8c75014a41c44f88ac1210e0ba46588c3f135e29ec5ae8b57040a422c18c85d317b224c2560c3570cee3da483e40a595820d5c41589ef18a227c46588f2d13ee276c05287ab10b63ff48438b58a047028481150878c162da27fec5c719461eac56082e9187e348455f8a8316b22de47fe868d1dca059469940a58d0a029478580a996be182c5b740a58cee421c05280a90d69421e7858b7c9ae7103c637c7b710b51cc63cb8c6e8adf1cc434286890ade18146b950719ee20814563505d95d240060e7836b08c135ce344837b16b63cd4562c60116ad1cc63028a3c8adf02940548ac50cce1ad213cd08904f22e02262c1850d7109e68448b6304f22e5c1028d7321122d8c77085ff16e509e65698a9715aa296452b82e9210e34845cf8b8d1b021eac2d88a131422285450c8901122e24a478a89db04f21b347fe84c50e623b9444b8879028e15bc1c9473185d20ef409f83910adf1cc431744c58b161314283856e9ebf171c6518d2e9e17421c6c6c6cf0f0600bc018870080c301846c64ca3805a00c452086770be1018605280a900c21ae25ecc6c10d862f62427cb7f16c218145d24085810a41844278ac9974e2d4c8008409192e419a427d0611e1641c2042c2e906f6328c846808517562e0456a8a590d0a1a245c686671e6a3dac5b985a9040a2b5452c8d310d661abc0e7859d15ea316c1aa80db109e0c643c48919173e1afc6ca408586ae20ac4fb89ef18a241741ab882b13e232c479682e9187e27dc63a89af09b6424c0428f4f212e2b24102908b1ee20c6444c80db0ba6225449880490d821b0c11c803917b12b261ab882b13e202141748685149a2b246988f5f170e16ac4988eeb21333b1c73983ef1c35425e1ab882b13e202141748685212e16ac49886bb1b1a426401780310e021e0c3628a50a1331a146988d32a12f29145608d2116f102161ab882b13ee27c44d78685010a08147a283b103c62af45208d311ce634945b741e38cee2132042d09705d232c461f868506f62db45458ac7010a41f4346868f03c5425e3428d31148a2b0469950938d0a1a243009092a12b1eac42d509386ae20ac4f88cb105d20dec849808516d62db43338f699ed23d12042c677010a1abc5248ac50b3a316c4265093a1262af45208d2116d5424e0428d3114922b14699508d974a2e9c8468b7e85a708f411c829505a5423652a8ad106f61a245c58f35210718045b84ca39946420c83a9000a10742247f68a11170242241bd82e921062dcc2d48ad514b224c48469087186a2e7a848c58f00be25e2847c62f0c4e051c09f865117a109e61dd8201059209043ac8278a11b1af45cb4f9185d20ef47c84bd985d23c1c7a7831917b2225a845c49d0ece3cf2844c35720ed421e61b908587e234ca841cad514b23b8479a8b8d210316c461a507f8c1e2db283ecb93149a2b246974ca3974a2e9c1ab8ca314aa2b44201906915e6073c1b5846107de316c70d859d0d7141e61ab8d06a0d318245bf5063a0e241e48318a9715a62d442049068a0c720ac4f889ef18a232942049063168d41ee3088b42a0f341841748ba51526294c5678b4f08120ecc41589f113de32c448b8c511e0e353c18b838d0716324442d81fb033a02bc0b4829f010622745de887b11fa231c1248f15029541c6830907120e62d4483bc82b20eb40cc4f750738812419c77b885ca0e32e947918b4ea0df2eac5c1906d8c0a2d92835c5bb0cc6191435885210a360b82830c357069e2d42785d06120d61ebc42d8a1314323274447882b1e1541ae2048b5106ae2d1c41589f120c732c4204868505d20dec344860120c62d22834cf0b076640e64a289431282247448b8c511e0e37d41c690390715419e1d98f08a0cb27fc5c35063810a2d12830c2e9174a2a4c5678b4f06ae10241d99061105627c44f789fb1962245c628888f062e0e341c58c9110b611040b7819d053e3fc2830cba506ae2d3c1d98f45172a0ba441589f119620c5c81680d11a262dc282ed05d1949417e0ed8248a0bb276c82e8b8315ee0dac0e7885708060d5c3428689171e18045ba866320b61ac45cc85871e8a1fac1d882bf08b941763048b82a0b7198c2dd8f9c9e172d441d98f0a9b2f1edc1618d96a0b30f0c4204fef85fe3fba82bc3c120ab1db441f4d6b997e1d946b58c22a0a709d441f505185a609c41e0883ea09f1d8c41f4d979b2e216a826c2f10719412e36482210e11412623f90478a8a12da7a9c8151ea523c638984b111e21bfa822c66d0bcd410e2028407177d4106365887ea07f03442f74ff19fe2070a81ec8c711fa1b3c5ea874d0a3640c40fc831b01ae17440a5890100fa3e9e0f08fa6a077247418b4fc78cb619748138ee49cd7227c47e83bf05d23f1a282c3bf123224846288a0b10b230e441f87b50cb619743b68ee48983103c20883bf05d20d5480b8e6b18520c5c7ed8fbf1136) (ReplayFast.packedGroup 6 0x28244ed8a0708122d440e7885715a62a5c52b8685077e0ba45c68b810d223f1c70a85a91b2a016c3f2876b0eda3b948148f9080b716a454b8ad31fb62e344be840f0822295c17485870d6219a43328a8d04c642d429a805b0bba3d64366887ca16b103c20888a312e617fc2c7405b91860ba402d85350bba035c79f814b03c20e4270acb730cc638527e3c40916a22b4c54b8a570c9e3f1c70ac6b10b0e38545cb90b38eca1f9270ad0af1c2a2e7a856cad3152e295c1df8c39107e415c3b28755173e42dc8598b96950b09e47c28ad3152e295c1df837b150a42b44908a0b187220fc82b8755216a42de5c6868d214d42d65cf90b38c9e10245a88ad3152e295c34290af212e3f7a857cb731f4234ec82d8df9039e41aa856cf85077e30a40fd90ad140242bc858c689170142be49382e9062e0344783840f08222b4c54b8a57171a41f45b98f4f01ae2e0434885a91fb6365479f86cb10f542b67838ad3152e295c1df8c39107e39a43b58ee5212f1a445c04f85877e0ba41ab882b13e227dc4f78c671962245c4ed8c51187220fc82b83151ae61dac3aa81fb194a39a417483bf204a215c81188971cd623d430e8f849f8b0e2c393885a9f0f27c46338c39077e20fc29f8cb106ae39a4208840f1dca1a347c38fb884f309e45d24a8985d20efc2eb831684f30d5c48d827909832dc423bc60116fd09e61ab82e9077e0c5c068907d212d02d60428279016a11dc1ab8b8088ef3fb45098c9d10562e0205ac08504f20efc17484c106ae0d5452b8a9715a602d442e8a131422319c48b8c39107e415c1c5838d0ea21dac3b28755047e05b444c8897172e2e7c45d88f50d9e11dc7df87490b521d342be890103c2092414887da88ef26142d88145028e240408381e10bfa11dc43c40b589820d5c1aa8af515a62a5c52b83bf06f602d448c89210a0a314450588591b0230e441f90570f4e1ed45cf864f0ea21d948538a89171902d620784c106ae2b4c54b8a57077e0ba47e28b730b523fb45098a11142a2614633891713b630e441f90572156197432d87550f6a221444f88c711fa175c329831b05d207ec11a82490fd60e442ae80b50bf942ae61c90571fbf197432d8ee49f8b13041ab835515a62a5c52b83bf05d20dec2e38fdf171a16c47f68a13142228544808c67122e276c35d8c39107e415c32b86590ea21d948538897110a2e5c3da88f5116e42ac18d80e1000e3f12855c1f9046a1c043f584b10b162d8a853c6570cb23b927efc5c706ae0d5457a907d0b76198c06880ef01ca179c18d81f9040a2e5c82d84ab096626ac54686d31fbe2844633883f0ea21c7c37e4fdf972e21646c087a7173e1e1c54444c1877e0ba47ef83170982429c42e8a1314223274633882b1872175c5b950a7a14e3fb45098a11193a319c4158c390ca62dca854ca01122a189a853c40f1e0e0ba461f83bf1fda284c5088c9d18ce245c4158c39107e2b4c5b9865d0cb61d5473550a58c0229fa851c91314153f7e1df82e906f62464490892718a2282c4fd885d10b2360461c883f20ae20ac3d387b5173e1d443b58a57152e2b4c54286cf1dca05b47ef44c1877e0ba461f831701a241f4260885d1426284464e8c67122e20ac61c838d152e2b4c5c68e690cae051c3108f9b21431b1c48044c185d20efc18b80d1185207ec7838c3f0b8e0dec7f68a131422285464e8c67105630e441f8a9715a62a145c6864f1cd2195c2f88897110a12c447a88b716c63f4426080e0a13320ac622823aa117051c09f80e084f32e945bf908304f20d5c48d427986ae0efc7a28b9505d20c5c068860516c212c4052c5f10c9e3f2a042c085014a2c4413c868506f630f48458b070d122c126a1c1cf0d6531861a88d4284f33d44582827915fe0ecc20482e910ba284448b838d071628644478a13123a29ac18b8df5088203440578267037a2aa458185a910ee2402554c6770be217ac35c86b3102e15d42a5882f09d60b8213cc2e906f62c145178aa91a5e2c2c13c8c3515a316a458140a5810a0ba45688c3d18c22a6c56b8ba716a610241d9834f0149318684c868506f6422c84e8c60a13f1024833509d869e426e1aa8ede98c3426c5a3840920ce31844a0509b85d21a4c348868916922a1c561840907660d3c83389451286250448e891718a237d418b8f07071a35cc42d81fb02d22ef43d58f3ea1331a141bd908b212f2e2c849c68916fd42363638930a117199c3598849109a061c843c28d07ed4206274847d096d365e5de8fdb1b2d41f62dd86630bd541ce48f8be91a4926a64d486949ed70ec46fa4eff9dfe35e45c44eff9a5e21343338a4895a302147b58ad1174e40e45a94ad195a240e477f8edea0c719f44264eff95a240e477f8b4b040a0ba41aa8fed142626c448e8d251bea0c641d880db1e3a2d1281cc34f20e53bfe644882510660d348398edf1dfe3ff63038b469dfb18345a24c898e263bba568c2e906f62d3c20483b3069e322442e8b951426286448e8da5111e37d418b843f045a29545688edd15e6036c5b88d651c4a3bf45ce4f6b987a0212692c2051a492b0678587831b262122042c085161e2c345608aff1d763da62048ca89d8f18145804ac1810a2c445878ac11d8e2c1279ac9730b1d3b1e5178aa916220dec3448b071e6a213a560cac1160934be763867d2131)) (q (ReplayFast.packedGroup 6 0x213a309c31b1f1a0e42282c1cf161a198c35885870a0a38a22b7c56f1411141658687650eaa2c24585905b20d501ee03d84718c022c1213cc60f15bd01ee6e08a6b145a2a9c1df8c39107e415c3b5807b053d08d65868235206a29ac5538a2d0a0a0efc1748c39107e415c855865b0cba1d943da889f10b223845098b050b52175c480831b03b307641054235961a40d45878b0d046a0d641df82e9187220fc82b87510ed61d943aa8b0916161ebc42c8a13160a11c448e827888e3216450a89db142224a450989850812103c2088a6b145a2a9c32c88991176242416790a70b621fac2ae855b0bfa18bc0a3810684f31b3c5818a2d154e2c1c7df905b02ee1c7c786831a846b37045358a2d154e0efc61c883f20ae32b43b587b51dca01ee4158bf51cd1016e042805b046a09e4238909d00f5162e2c5858d942232922c5c3bf05d2319c48b8c39107e415c70a838d0ed614060b68fbe80f7162c2808613077e0ba403d858d0a02184c43e89190c2921f661c865d20ae196c44f88fd077e20fc3aa865305d2249c628887d071635cc00282488c2b14045448c3880f701fc03d80810d1a3e3a280c6130b161402309c2e9187e32c47c28943213d162e3d78c33204514061df82e90a02162c2c6ca071402282c48e892718a2223c6148f0707160e346b9885b213e07ec0ce87ab049223f479780828b173f043448a831c2914063468c9119fe3f02238c23504f211c428088570812103c41483bf05d23e147978f930b16281c5048a01123a276c4938c51205a3d3c61483171e0e07ec06b858d0fca1dac3aa8ee50d1a39aa2c6c40f082232d47ed88a31dca21ec4c5858d1eb218543448f3e8b1710247c98f2f1f0a42ac3488c3d1eb511c628084708a833b7455145018812426a238c2350812103c208827910520efc1748a791f0a3cbc7c9872f0b16281c504891d13b630a418b81fb01a241f44a88a230d1a1a247ed88a313163b7c80b876b01a621ec28085b71202184c238858d0a81288e61e8b4892a33c1c42b8e69053e1dac29b87e48b1710243978f931e5e3e1420783bf05d230e441f90570ea21dac3aa829f0cb239a40b68919124e0e442c586911fb623dc12481e10be63652397cc3d1689162e2048403168e2de41b68a70853f3efc3468ee484f308d43978acf14a62a4c2c58279077e0ba44a88a07140224744938c5118520c5c783838b071a216c64881fb01ae067414f88a7010621fc47e8f6692a30efc1748c39107e196c32e8a23113e22644e789510ee6288448c892718a20e2c1c6885b1922067414f8bbc92a30ba44a8891d1eb20c5c06b8f9a92a324ac5098fc48b1709e45b88acf14a62a4c1df82e90b16281c500891d124e314461483171e0e0e2c1c6885b192207ec06880af033a0a7c453808310fe41f447e8b8b049218947ab458b959e294c8498fc0846b0efc1748a85207208d442e8a13142224746d28c67122e409461c883f20ae0e2c1c6876b0eaa05b47c98885113e226446388fd12ea3cbc2c5865312a23c0c124807d0f6e0a6c3868d9709be163a781c91d03f6078418d85d11201254603f80811f56052a2c5d0391e5e05b47c988971b4a0ba47df87af2096162a11aca85206a103c81c83bf05d230e441f90570ed61d547978f851f2608d432c90a7113e225c3da88fd10b2284c5088da5122e412c12483910b17051c31090a110f108d681c83bf107e3e4c7c28f2f0eaa1dac82b8c391e06103c208858b0cba3f7c2828885113e231c47e87b510b228544ed8a11122e284c6d282e9209609241c8814b01ae0c6c11782350e1a15743f5458ba0723e4c7c28f2f05d23efc0bb816d0f5e21645098a11123a369448b831b20960e447f3823503f60d5441482e90f6a21645088a15122e276c1c887eb0492162c47e89510c2d3c0e207841120720efc1748f2f1f0a3e4c7938a0714022474493891518a230a418b8f0710b236040fd87b5177a23dc124839102d202bc44c8f3f10f6195c7818fd69f2730f45594f27877e20fc3aa876b1872415c81c8f851e5e103c1748f271dca226c44f87b511fa21645098a11123a245c61483171cd607ec7e8887f0b6e42827c2cc3d14713cbe61e8a769e4f39a48198918950b0efc1748a9314a62b3c397885d142628446338917187220fc7ee838b071a2a1413cc34f04f12a160b6853f113e273c44d891d077e0ba45108c29062e1dcc0fd80af0e5621fc7938f591f7d1cbe2048279987a2d3a05ac285014d016e04280b504f23e1402d8a85216209e47c28ad3152e1a141df82e9171a2e0434986911e5e28044938c51071a216c09c872f18ba2dca797cb8d20c20d5457a81cf15a62a5c52b83bf187220fc82b864f0ed61d943aa86b1172e2e7c2c390af0cba22646cb4a8580b609e47c28ad3152e295c1df82e9150a1a343478e15140e280448e892718a230a4783838b1ae6216c0fd8fe49c2b1a3c34683bf05d230e482b861d0cae19641c6889912262ef450c8d72950b09e47c28ad3152e295c1df82e9171a2a145038a01123a21f418b8b7301a241f2542c2791f0a2b4c54b8a57077e30e441f8fc10ed6197443e8919150a2a363498b80950b0efc1748f8f1f2a3cbc6b9487d877e0ba44938c51071a35cc648819d1f25016e13c8f85150a42b4503891d17021a2413c8f8506aa2bd48568a01124e) (ReplayFast.packedGroup 6 0x100c052905d0e5e34c46cb8e15105627c46338cb11872193c2c54e15a0022bd26cbc34d06ae11840e78af48b170ba41df84031a5a162c614831703f203442f5881b0dfa364c0e784630ffe1ae26c9caf50c0a2baa698d00115cd34b601680310be11cbe38885a300c21854015804b0b16073c40586b905ba19e433a8072814b02641aa872f005a00c452c80a514811cbe03d8061021e012c04c872f1242282c61c864f077e20fc3a88a711a591c8e29f889f053e273c42c87230ee534b64fd83551b252b662cd86ae959b18446984a7180c2168c38884fb0d72202c4008a710b02072416d82dd002e085a397c07b00c2043c025835501320efc20182e918524094783831703f207ec06880d30e5e2b6456683551a5a27bc6c9c82b1b072d8c698c607170134b61aa82e918a23654696860717022a0c55f882b0d8e3e1c43d8cd31fb534b65b18bf58c122d622c5c0610f3a19e42c54ad996e618445ab4acd8b4e01841df82e920fa17ac32786790cea30e43ce8073140e280416e8c9d124e3144231828f0d5a08fc40383910f4e20ac42c862517191cbe03084110806168c388861509f62aec53f8a710ea21dec3ce858b0e5e20fc5b78669039a193c5038a0116d61adc480891518a21a14365862710b2159c7984a719016200437e82db0b021b3c3ee472f94fe2aec03084030ea21dec3ce858b107e2dbc33481cd14022dac35b8c510b6e1a1443d88590f7e3f6a04cc07b01321cbc2048c3d16a51cbe56c8acd081229c41d882e919461cbc5fa88251dbe20bc1aa870f169637fc636c751109130ee62384910bcd2fd60308c6a959b10245668ad988120ba461e88251dbe20bc1aa80db0e1e1c545a58b43040a126c62c4acd83c61cba544c68d10b129c633b867b1b26290462d8b4483c31a245bd40998812100c03d82e90132078452c8ad517562d4453883b118b619ec2d087930d5e1ae43428459039e201c57a87a718da40b2538d00115ea036c1aa8ad514b2348c6978b8d173e16ac5588b97040a3dda0f0c40908060dec0f0860f14e22b645a98af7009b073c1b58465050a0ffc0c7818b0d7204dc2d1804c94e30d5c1d8860f1e8a102454480611696293457783ef14e2073c70d8abd8b421ae2544c06105d20d5c307840906f61e344c5867b0cce063c5388b4907ee16ac13f8289105627c44f18931169a1aec773874d0e9215f423f8d2c94e3316c524c02b005a28ac512c1cf06d604da4c5c78d109107861ab8409080607847a2860f13162ac445dcb4b20022bba0f0c40908060784307898a8b17162c3ce41e1917607822c5c1cd0b1522ee1ab82e9040a20ac4f889af19620c642e98ebe83c3018420481e10d0a2ac45a58a4d1a6232ac42541e186ae20ac1c08409080627c4494884d0c9e199c1dd8b870f1a07821ddc5ab0c5107865a48a4915110266204807b0132296456a8bab16e631ac5a8409980f60d5c04c81e116ea0eec7a288bb16d925462d086ae87772dd41ab83bd07760dfc45d8b6d105627c44e28409168a290455e8a3f14fe2aec42b8d231a5e2dac5b7868d1db23b9245dc409168a290455e8a3f14fe2aec1ab84111e1634845b78b6b0d1a3c5c41541e186ae10240f08f4514e220ac1ab82e913e232c445d831683c30d5c204840307620784102882b13e2078c1748cb1063222ee068907d171e1a245c141e18762078c56c8b991176262a04cc40900f60784512809915ae2aec6358ab283c30d5c204840300f607847a2895116ea2af45208b4516da1e348428a8990a6386c16e84630d5a201c542c7a7195925461ab8f450812100c03d837b12a229c45a98a8515ee073c1b58465050a0ffc33c80ef0d721acc83e81310b36042c3524a8586ae3d145cc8ad91177043c45d4a718cee328c030884918d61e345a549518812100c4a881e313172d4c8008af692a3043c1ab8f4503c62b645cc88bb809618543088b6490fb0b7440346158b4630ea0f0c35705d20ec430a887d1926078243ec357123630fa30aca9b03c629fa2c5c4630ffa1ae20f0c357105607845098859132a0e041dd83bd06ae0ba44f88cb10b161f0c7ed8ee511663fdc2dc85b701c23f8c43d458b880610241d881e10c2a284c42c858b0f720ec445d461595d240045a2458b8776103c2048411077a27c44d78a1310b20ec41ab80850b16360c302887c8b1727c44d7858b1e3e181430a48bb88122da42c58b8283c30d5c4158a13132a0dfc1c083bb077a104417489ef03c222ec7ed8ee51fee20342dc85b710f607ec78888a89177284c66941e1876218245b481e116d202144f88cb107620d5c1748319040a184443ec61510a62b343c68b868c2b2e3c5cc905b16c9078606881e08b17018477f8f1c83c3021483e884d171d021633b8663171d01ee042805b161a01ec0f04267846a0e2a0f0c1e104ce2c3c65285c7145a2a9c1df82e91426284448e8c67122e30e441f905707160e34329865b0cba1d443b28755047e2c1c442889f161240f4585450597ea0c5a133c47103c329ac5168aa70b16078211ac1d704ce09220f0ca2d154e0efc174885d1426284448e8c67122e30e441f905707160e340b6876b0eca3efc442889f0c4222dc470890103c2082c614831b0232422a03dc40915fe30f4587823510ae1a142048aff161a0efc03d835915be2c143448b070a0a)))) (q (q (q (ReplayFast.packedGroup 6 0x42b644e89a52157180434a50a18f9e1f3404b509f8d821b0c43c509d840a3162849c9db0fcd422e1e49085859a417e3d78e2aa00313740104a41802600440078a4520022904842905e94eb29d418b508586de3ffa83dc00f0022004c1a88c3d13a541ae10282cd1e3a251421f505f8c06263a82ec7650041414606e903d893a40d624b8bd0a0670b344b850298ea21d943808a4ca04b365450050178af6192a800c81f1c113ffe40c88329aef081c6bb4fe78f0e1e140394fe581e20ca22b9c06f00da1e8a26cc4870ae613627efc4cd099e2efa7ebc3f307ea01ca686c84b10921bf40c78d0c9fa30f941f38e1d00e6154c4244e259c4a19b4426884907ca0f9c2a980729f9f181c57c4fc78c062be27e2c9011f83281c41f4fb98b4613ea7d5c47d09b13e562d186b89f1f281c7c6c9b10dc53e2614083ac9f0f20641d483af04fe10027c2c3a904fe0eba7bbc7e51ecf312c4154f5b834e1ac27abc29b03b6091a7a2cdcb075a0acc7374f3f87920d3c1028f1c9e631afc3d586e31e5f3614793c9af13ad2f6635f8bd91a493c7e41f883d079a0f2c29b90909e3b26c448e8f178dca3c364078314940b16ec83e86631bf2191c502864a955319dc424884d051a2aa4039854f0d5e1ae422b8f0b835a0742554c18703162aa2783c369104a30bc1a180bf085a0432781c42f074d3bfe297849e9cd72f643714de38d860bac4804bcf83fe2f3a6b5c3cf18f71dc441f44e38d860bac49844dd8eca1af43d78d6b09ba1c1c67b8de313723694014853b135e319c4ec8c23107e408c3f2817904e6017c65a897909c6163a26ec7af1ad6216435e876509ba15a463d89d913ae26c463386e3107a11ac735895d0bee1342735c53b12aa175424f4d9386d20d0a698c03b1a6131ee3d78d6b10b215a426e803b10b631ec0d186bd0eca408c3f288a312e6364c3718be9141220f46cbc5370b1d364e2b485350b1d35ae3d786bd0eca284c5088a151362369463389db18461b8c6668cbf1ad620f441f90230fce09cc0ea853b052a05e444c889f121223841678bc1041113763d786bd0eca364c42c8a13142a26c44ed84dd0dc5364e2648abf0f5e1d946c984df0fc9364e01d87af0d7a1d944ec89d713aa26c46338c5118461b8c666883d107e216c139849902f231ec698c89917b531ee3d7876505420a5c65f89b7936e1f9a60ec37119cd2f6e2b48ab583462ef2538c0d305da0c5a45dc3c906a224744d8831d062a0364069880f05d61b94373876f0ee2124c5e8472f8bd617b40c78c7a8b173acc60e429f8d8a2f6a052c6850d5d026600b8019007d013614f807b06f6026441c80a507f201841df84030b160134397458b853e0dec04c8839014a0fe403d8d310b150a7e03d837b013220e405283f900c2100c45d829f009a2bd214fc8bb06f6026441c80a507f2100c14f8a710146182c55a8ae694e30d5c1bd88391b2e0fe214fc35711760264052840314e2028c6e0829e95ab073c09b4ab586d6073c2328137050a2ad214fc35706f620e41fc891b053d2ad60c583fe853f30e41df883f0a7e0d5c17490251e0e0c5c73480d1105627bc628829f144a364a538c07b06f620e41fc8061077e0ba42d18ad5140e2474614831703f203444de8ae906d6073c23286b9050a063c1ff49bd8e221854258802b0be21c0c33c879c91770dec04c8839014a0fe403083bf05d2043c0258a710c1e40b44908a0b117626f2538c07b14e22ad270ac68d19a52ad6030810f00962dcc30a8d8294e30dec04c8839014a0fe4538861117e929c6030810f00960d546e088bb877e01ec61c883f0c9e1d4453840a5814a02641df8409080601ec55a8d3111761c8c70a4d31877e102420787df05d2183c8168a57152e2b4c5cb891912423bfc6288a0b0b4630e441f864f0cb619743b886af1dca1a146694ab5814a10242018ab51a62385670a8b509a6310242018e6b0c1634c45a14e6b86ae0264204840f082239ac7e78a3914ee2acc7c44e6b86ae02646cbcdc115ab01ec03085a3077e30e441f864f0ea21ae40e7804b14e12ad60528099077e102403d82e9021e183c8168ad516a224840258a0b187220fc327875114e226f63068b628e5f2bd4577872386ae3d1214fcab714f63b9414f8cd2814b02641df8409080601ec3ef80a520c228ec55a8ab314ee2d445a28a391e8a2d2c3978ae51b2e2d0c41589f113de319c6588c51187220fc7838e691f72429c3918f871379365e38886150962047c327867918721e745038703123a07e4614411f89623e742f88817103e04ac08f83448e5f10241df8f4516962d1455a810f0096185483d40a581320efc2048403014a162c45d8d971e8a38522c5c07b00c202641df8409081e1f7c0878355009639ac2c5872f1dff0d541df82e9123e24644908c75124e282c4fd8c39107e14fc4158a5715a62d8c5cb8047040a356c3b88239047a4144483890911ea22640b6905f07211cbe1aa8a21172e18445ae458b8b161cbc3278a07187139ae5b98f4516d91cbe1aa891d193a28844158b968b17168c1aa8061077e34b435786b90d0a07340e4858b123e24644908be918a2282c4fd8859107e1e9c3a8880705ba20ac0398fff153a16f4751458b8d0a34b41aa83bf05d2288418b80d120fa17ac40d85a70d4a160c2bd8ea7186a2e4a052c07b0132) (ReplayFast.packedGroup 6 0x4c008800f187a26ac3048a4894ab003c009801113ba34b451e89cd0c9e021a51ec6771a5928de327802b149a1d9452a8a3d146e328e6638c28947b1f1c4b5c82714790446007801300222774696864f005629345228e090b4e16ec4b58689194627343b28d4514aa281c48e89851dba442418e898f022217f2894cd2d005629340098011001e1d6c33b89cca24f1a247915125835e0432891c1af02c144863448d80a2370f14103831ca1f7193c6a250c9828a101c0d250a1876640a61748dfe9d0f0f3432c88409c971a3c42e40d987a2036418e4e0d8d22334a6c6c22b057243ea0cbc197146529463dc885a94830afc40246c189261b043734a3d885e21ba513c40d11fd277e344885c832f290470640978d8e1b2443f40698c8a019e2c1874680631f443508874805f06540cb885c805b074435b402b806200bc0158a5900ce00b452a878d1c0d00b60158a59104a01a4418802f006201a4381875100ce36345288013001e00440158a590f520db44b88a3b059a00b43f34069805629640338013001e00443898a3d00d20dbc4c7860d194501a60158ce514b100b6008800f002600ac52c802d13220d3c034840300ce363452887a913aa277c628888f20ce25bc2178a2680d70adc11540698056296477780671b1a2944009800f002201a43ef802b14b22094520806b0e2625c404b822b06860d2c1b78e4b012606dc0d482e10d6d392e007810c812f28ec0078a3d104a2904048809706860d2c718c36f0219025e008800f002600b44c8834f059a209410f82b919ca0dbc4c78047047623ac6138d6510de2982034c02b187a2962033c011001e004c0158a59005a26444128a4100d200c4035802f139a025c5308067004240a44b887af00b6445c4b789d306da10641a1821f0456025415c82b117ae1c043d08ceb0e9e0ebc321852497af1aec38483a71c9626e2033c09714c2003c0088013139a00ac52c802d132229040348067006200bc7d88e070e1e28ec20087510ef61bfc5e08a510d76282450087b9139231446c3873510b62f5c4b74097805629640348031005e38c452a8fb10e1e1bfc88d8435086e0b7c04b90a11d0e301a718ce3108064322718c013001e00440158a590fbe25c44e69029005a26444128a41006200bc71887010d9e29443d4911713a60db41a1886f057208aa88bc2cd079238aa016ca41005a00bc1b4832a9c63445c4128a4100d201ac00786eb0f422084718834306960dbc55088709c63004c008806b0456025415c82b110ea38c43a7511780d200c4035802f0e061bfc36787a0a193003c0088013139a40a4520806900ce00b40178425085e28ec1fe8a37065a26445e08a0b111e3bcc51750bd887e42e641f8c67128538c631e8524937b0dac0e7845c8057004c008800f12e243244148031005600bc85e8a3b137a0084166882b13ee276c5f990b90ea21c0438186bb0d9e1c7c52887a90fd638c438350b9802600440078971219220ac4fb89db13e2319c85e8a3b137a008416691170fce1ea44cc8d8d2171445e85e8a3b002600440078971137a008416690c9148200b401783b1065a26441e4882b139a27dc6c689db222d447e1768930a2372054520801110de21c485087cf036e435e115834aa17b42f44de8a54944f216c53049bd944e00b40098011001e00bc52286050c02264c4de89dca17b42f488d80130022003c4b890c9223e264441589f717e6276c4f88cb118ce00c401791210e1a1c1c35d880f0d8a1c044cc87511b1a1f9c4e6822d21ae20f2890d121097e00c401580130022003c2c384df09ea264a890c0130022003c4b890c9223e264441589f717e6276c4f88cb1006200bc7bb87eb0ea240a438089cd0d761c24425822d07620f746fa8a36a23f2904016802f06ca0caa864ca41069a0d5c864511d834633d288dc7a70f5e298488cc42510dd445e52891158f521f9a877d0ef131d444e4728226a21f0a84887511183ba075418a510f852a10fa7f0c6cf1fc140a60098011001e40a2886c69d10d9442e1f1832ca0531d543b2902913321b3c52651098026003c0088e09148a205c264882f0e2a264a883c65310813c161e28f04a20b0f1418a910384da10fa880c25b075d43fe46f820aa1fb15a438349f393e6250a87dc2b10e9143e612d8431075d43de32786b2a1eb0f2421f50f384c20eb27ccc2011f313d361e38f4ca1e3217464889a8a1df18244f250ed9d6221c2875c98f0c062792874c7152001439e40a882ea1cb1c5441b4d478762351a871c7bf1145438665a858e97af08fc5eb50df8ede3cf486ec53b1079436e0578148a1af435c18c5055879e4152499c5bb0bdd0f561ea88851265436632d883ca1af004c008800f0c9e175c69689dc914b22947df44498656112419650d588da142a85ec817217a2912869c3771841434640b886c908b1d4442243d3910a24cc1e950cf8d46191285ec031005a004c008800f0c0242f2866c69f10e134665f98d18a1970f741d350c99c1a28ca863c7e509be1c1a862c3d7074d430e15780a682e311140b8843ea183206420f90bf8d3221c2814c031005e40a285ec5ed13b942ee12d8748a15f176c18c4a4180260044007881f148242ba85cc83f139942de1028d7b9af620aa85ac69d17f129060098011001e29044d590b18c022792857ce0913b9)) (q (ReplayFast.packedGroup 6 0x1f5404a87d6a11f16ac847513d87a244f2835c34f20d5016e42a805a832f009c0cb4a33804e28ca7efc03b1fbd01ee183807a9e2300e4788516b8a2245aa783c2fd1e0d42de1ab90b6a2cf1afc8b350a1869e4282782c34f1e093a962c18ea49adf1b146b74a4d814229325edc03b17b5459636b91649dff11b477f4f0385fa3c0a7d3c26b1f4d3dee1588f7a8de31bc48ba4cc783ce331a908c061002e005400c89d2a24b031c8924cbb80c232ea7a4c0171e91483e5038840a41b20941b789f4a4170f74426520983f21244381520786ca10941a1520585ea0ca41a183b12407100c21f52018036084c70951ff860620828fec315063a0bb407051c398de470a8fdc9eb074d47e641382fd085e0d0a8fbc01b01e947d617a8e13231e006c0084a75877e29d28f9c3bf107d47c60f38218a3df0f8c42851ed84ba1d2279fc3c91e7e3f028f5c0c70c8d3c5e4d78cb11e2d47a600d81e51c25479e25185e6a3cb0f2c41f51e38d86075437251e19146477e3e2885b0542473a63dc3c118f547764d786e2a3b7007407a51d99b8e216a8ebccb1063947561388277088d474e206885ca3a3086419351cf8d7a1c226c9c2f51b2547363ad86bf1ab61b941d881f9064d472e0f28218a3930d7441551c78ed2225a619c7ab186636128e2c77d1091470e3db87eaa3831d445f751bf82e611028dec6590cae22628ddc01b02bd46e61e691b78cba21028dac88f088d46ce24885dca3630dbc41a51af8272372a877c2c521dd46b63b682cb0fcd3b161a28ec50681467e313883d09fe467a8d5c1ed075d46a62e08820a34f036c18e51a58eda20fc13787e697d7170c5f551a384260cb28d0c40b0f8a216a0d2c40d034933e6023835b19f1467e3a88746a33b0ee441f519b81ee0cb28ccc55f0ada1f928cbc7ab1b0d465629186449b6f36dc21f5193859a111a8c8c7db0e91463e19580bf1c2546361788930a31709c421f5189837e11028c3c15d075946163ad86e49a831d946a051838ca620f28c0c3b1063945fe5f48a09178545f624184baa2f7057432551798bce45de24184b6a2eb120c70f51738b623b0c4ef4fe385d63f8a179c88105e545c63a88804a2df03c42f54fab89f63eac27e516d91d2089a8b5c78509521d1c2c0848e978b10648b4817f178945a61b283289c7f0f8c71f51678ea61cca823cbb5208d00460088346a2cb09743a6515d86560c9c0c5915ca2c70bdc193916187be0f84039515f85f21b4c19583270dfa1bfc0c5855322bb0a34039515b8862096c3e9887522b320543a4515784b60e9c15d874898df0a5c6375155907a21043b583c3112d454e40c83a9075e063c13f8072a2a30dd4025514f9222285a8a6c2cd1056312c3f3514b8da61c028a4c555031e01ca792c5b71e49451e0be8160a28b450c33e8e1b19560f944254ebd8c5e189c0cd816d1d79450e426884907ce32aa522ca450f1145064d8891d1e1a1b9a89fc5a30d5d35863b78d60a27b0efc1e78413126a225a89dc42910e144e642d8c91005e0a645de51378052009c374513580be27443b951338dba3c32898c82b17ee355a80bc5bb202e34ea897c0c915412a965528017003200544c7512d903e205c1a18347036a043226cc4fd09b213e2895c18b01e944a63d48b22a1df0b2c47f4e258762111a007c00f1c493f460078fd08b17003c2c54fd7801e3f5a04cc00f01311cc600787309fcf003c7f34e73801e39ca686c00f1a191cbe007872e9553003c5544349801e0d227c0c00f1f012f8e0078be29e93003c7a44eaf801e3aba754c00f1d513ad60078eb4811b003c0464ea7801e3a9a045c00f011500fe007803e811f003c0474041801e0102021c00f008538760078e1c8f3b003c3ce4e1b801e386a66bc00f19ad39d60078e749c27003c7094d39801e34e2695c00f1a5532ae0078caa98d7003c6354d21801e3482699c00f1a65316e0078c5a9a47003c69149c3801e270a601c00f180530660078c1897cb003c5f24073801e01ca5efc00f17bd1e26007878897c3003c5f050eb831e060c1d54e1f8aa612da4b3c00f21de19dc696881f12ce179c2a984b721d632ac3c48e1f109944260c286b0a1df003c69689670e6243ae33b881f0bd6062c426507b8c0a264a7b7c68910b1387e146881f193e1e7a704c5450a4934be0c0815e9a5b19dc4244cc784fa097a5e7c7d910e52ad63ca884a94c306142314a598306058252ace1f105529362af8ab494930d341a04a4587ea213251ec219065928ee0078d2e90c31a4c20688609467127424b8bce945f074435a41118d7a065c0888a2b145d044661189e9022128be7888bbd046e09c444c4a2b84463dbc3844197840604460fe8bd08057003c020803f05ce0ba44b788271be5004e0ff82eb063100460358344801f004c008800f005628cc088836906ce43bc4d54111832e00ae015811114b228bc76e8a2a945f044483d8a5882230d5c517402b802600440078111135642c401541118222339251bc5ff13c9044601580130022003c1b790ea805700ac52680130022003c4ee8d2d0c9e28f44e68111107a281c51b8a5919ca0db451d8f3f12e128de00780110026277451e89cd1a5a193c6e18111805629340888205145d044600780110026277451e89cd225226646968a3714c229145248a3b0792044452a89aa9493) (ReplayFast.packedGroup 6 0x1ca8a3c677109a21241f38730994b2dfc72a8b7b259627bc62889f1138a319c2df85bd13ca16ec5bc8b85194a2df46c087ab10b6451c11f81e704a24b4c9678b82a5a7222c3aa861b0e6d4b3e9488ead24270f9c42651e18a0623fa756c81b00e61cc47565147880616ec2df85bd13ca207c40b881b074e0ebc1d8818102c206bc7308b830e624af4259870103ca0d2a652cb850b762dfc96589ef18a216fc2de881f103632944f2825d074e0ebc96a8cd69cab4b2c4f78c5113ee276c4f889c506f616fc2de89e503a616ec5bc8abf1506207c36d92cf1caa2e148a38b7f23c24b4c5be92130f4e216c20183af25ab06040b08e9381263a4a969c6bf0ea636043d587350d1e1a343f38293177a23dc13252139036305c3a48be1051a15243d251e196fe2e1440f83a7194b100c65251479caa2e142dd8b79259e4b2c4f78c5113ee2fcc4f88c670b7e207c40d9145170643b41d88a59075a0e9c0d88403228e217434286b2a1db2afc5418a431ab620fc4208b7d0ea21dc43b786590e92225c3d3885b10b2068c34691e09cab4b3c40f8e55170616ec2df8817085e0e9c1d783e721d9395696792cb13e2319c4d785bf0b7a27942dd881f1caa2dfc3b2883f107a0ec432783ad074e06c40b0817f083e2d1c5e18b1d065a07e437484910be1395640f92d30f9a1f3c9098017107e10cc72a52d3903e205c40d92d316fa1d243bf8c170a4a15ec86852d39ab60ec41d683a7036210c48868016a59f4b2c4f889c50b7e16f44f28817047e095c12e8b7d0d7e4b3c5c292d317061d6c39a87a710de21b4219869d002d4b4e2df85bd13ca09745be8251047e4b2c4f889c51c3a450c5bf8c15259e2e1421787a7102e21ba968c7a916fd4b3e2df85bd13ca09745be92cb13e227143dc85bf0b7a279412e8b7d0d7e08fc60a873516fe1d6c8a28b82a59b1afc6ad875b0e814b2e41592c3a5862c74964c35716094b1e20c8342a5870d342df85bd13ca207c40b92c30686106496052c586ba2c12961c34d03ca339c960cb05257f0d745a3518b84ee462a881c27322054af60b0807303620f9495dc251074d4ae63e487cb00294ade95b86d50dae25c295bc7470e9a0ad43e48fb6a29303942f5406180c245228a8c06122a1454e0309152a2bb01848ae516380c2458a8a2c0612289450e0309142a2bf01848af4a3b80c228ea007c061001d3f460308fd08b1701842c54fd780c23f5a398c0610e613f9e0308fe69ce701847394f5f80c23d7a686c0611a191cbe030872e95530184554434980c20d227c0c0611f012f8e0308be29d5f01847574ea980c23aa275ac0611d693a9e0308ea6802f018400b401580c2005200cc061003138760308e1c8f3b01843ce4e1b80c2386a66bc06119ad39d60308e749bf701846fd4d3980c234e2695c0611a5532ae0308caa98d701846354d2180c23482699c0611a65316e0308c5a9a47018469149c380c2270a601c061180530660308c1898130184604407380c201ca5efc06117bd1e26030878897c301845f04a59875a0e9c0d88a58a56b081c611827706294ace030866f0cd601ca958c0f1030e06247f2881f0bd54abe1748353176d4a6e1b380f1253504ee44d813b114d461635f918494e30d4453852ad8da21b4c4d552ab80c23f5c42592a985160cb27dac06100323ed2953c87b11320bac78252a590de48541a552a380c238743d052a18c022e1294fc815102e4a0a94ec6b30d6e1534170516180c2458294dc0611fca0cac2c592998512063c1fe4a9581da0dc454a52979166234206ac97312ea25dc4518899044a035443f529580c21e243a4529380c20f9c1f2839700e6270c28d86489f6f018400c8fb69cf306e473c529180c219d433c8072a51f0c0400d8c2f06d202fc507528d8e9a1d1c15a825ea517018400b8015003225ba944c7470e961b5c943c2b304bd4a1603086710ce63f5c7394a4580c22914424528380c212c47ce86fb0dfe2a042aa828b00e54a0637d87030da6085a93fc01f0a3e098293ec0610a3601cc334814f0c8d49ee00e810ca46306bc9185279830a074293bc755164549d62018cd8a4e709543a452718c122c72937c5a30d61490e0dc9242a4db0ee4883526b87960b2c21f5269839e1ada933cf5711ea225a86dc62d0c4e067486d526585b2201a931c2dd08cd4986030880310020b742d08e1b18b6214a92fc1b5019d012e030804aa4bb0b84357525b89ba2c9292cc27b05bd495e03086ab039a39d44035255847e1cd2929cd8719fe4672928c49b19ed493e498924d9422218a6e2cdc51a91492e0ef8248a493491459552478d2621740cf85fca48b1ee459152438d2e2ab2920d19d247f33fc809523d893648ee2648cf6a473409441e5237966e081457e52358c9a19140c1815ea4672cec3b28b36a463031c0af522f8eca2c846a28b4aa45b2c9458d8de5163102660308015013148ae35e86e2a25344a459252299f1636f2913c18b080148961d781ed0455488e21a921ea4431f44436521f8fa621ba90ec2bb0fb1486e63989fea433018400b8019002a273290bcb7b168e2dfc58283c90eca0d3c6ff521585723d260308f48a4271d6c3b28b7d0f8e2dfa8bac041007e0d2a89ec3c922790136183804c9e631d4c798407b90aa01ea8b5c6d522d535de3af8d768faf01840bf80728fab))) (q (q (ReplayFast.packedGroup 6 0x3c41b08aea866f0d342df85bd13ca207c40b83369d6332945c283f1170628bc59985bb16f22afc5418a431eea3ac44154f7593e227bc6338c511ae63dd485387b51511429e2089057214e228c8aa4f7593de31446b989f118ce415c42e8c910d1e228c5de91bd22a93ac63ef8ca5170a28bc599834d1d624b8c40f85bf225a32945c283f1170616f44f280f10656084c26e8b7a9d630d346528b85145e2ccc2df85bd13ca207c0f28b0500f60d847588b1c994b16fc2de89e5103e205c7ba8ca5140e3274415834d084a0cde1a18345160a0d5c1b08b1d15d603c419b4ca59eea16fc2de89e5194a2dfc7a1c8171e861f3c3e68017219b10a48664ca59eea10947ba83f1170628bc59985bf0b7a279440f8817194a20fc8f983b1163a318c1b288711fca2a82652c75516fa205c7a188712446160c6524f75968e0fc45c18a2f16660ee47ba8751240a20fa7bac3f117062d1c5178b33077216ec5bc85bf0b7a27940e98abf1506290c2d38f7516fa451c32788411402245495186850d3a1a7c3148627002e05140a385070a120a445df52a38b4e28bc59983f117062d1c2df85bd13ca3dd45be91470cf219d440f881710e221b415d8437002e15dc35b90f703a24a6c58e51479eea2df440b92a316fe4b94438886d05761f348a38016a5cb1a7434f801725c31f3c964c43510dd4a8e5a383b91cc248165038c9d258a20aa8a3c1ab0d653dd640b8f750fa61f4400b869f1c093dd640d90d10e921a7434f825984b2005a7a1c81721a221bc0dc869d084e005a1f8c81f1eea3d0c5a383f107da4b821f8cb1d259228bc59983f116f6169c9518b1c9e87451c5178b33240a2e147a192e380f62c727a1ca2f166648145c28f75228e2dfc7a18f68a5871ebc6c352059eea0fc45bd8a2f16664b0c58e92051e87207c7a15205945e2ccc1f88b7b228e4b0c58e8817105627dc4fd89db111e4b8c1d883f31c3a2dfc4248751240a36da971ca2f1eea2ccc1f88b7b25862c7440f92e1865a17844265205859a2c127baca2f166607e49028b1d1eea2d1c965c3531236353a7bac677145e2ccc9028b1d05d207e41f88b7b0b4e21247af87511eea2df2902c5bf0b7a27941078e1d240a33545a352058b7e16f44f28b05041e38740f2914716fe205c1ae882b13f6223c42682cd06420c949025147a28e1e4c655868125962c7496ecfd710994b2e1f88b7b18d62d1c5178b3325870d4c2d392a2a28f31ac5a383f116f628bc59985bf0b7a27942d388491c3a17848a38b1d06a64a8e1748ec19d8220aa8a3c81f041e0fcc1964f43869a0d7c758c32b01e22baa1f8ca2f166616fc2de89e507e2084c58e8b0506ae07e41088e1d0b4e3ac442883b11e853ac61098b1d05d22c141ab878316fa3ab63628bb687e30fc4756878d0f2e1e643c192a310993ab640d88510bbe1c021f8ca2f1666395458e85a71d5a0fc45a38eb10f06448e5be90f78d8a4aba758cead031e2122756c81b0e621c042ef88489cab39541f983f51d59395640f832d224617843988850994b1a7c00b4a2f8b762de455f8a831486206c96589f113de319c6288e5516f628bc6528b85228e0ec47588403072a216c648885d228a1e9c3478b83107e21043a8853f0cb21d245be87630f8223fa758d2cb13e227bc6288e5516f628bc6528b85228e0ec44fb8bf318ce16fc2de89e5157e290c40f8eb102ca0f9c0c08b83075e20fc420825d0a7e2df43b18899160a1ee46b28d6f14a221641118bda9d634b2c4f889ef18a239545bd8a2f194a451c1d885bb18ce16fc2de89e5103e4b0c1d7914502c23ac45c181a721ee2102961c81b25b9451e5c285bf0b7a27942dd881f1036451c96183a725bb079c1288eaea587100c96e83ad036205828a3cb850b7e16f44f2881f00da4b0c201885d0d0a4a4496e83ad036205f48a392df8856005a96ec25d25b329445be52c38b7e16f44f2881f074e0ea412b825d030605340be8b7d002e391c8a3c59b0d61391e3428e42994b28bc72a8b7b0b7e16f44f285bb103e205c6528e4725c601cc21783a70752095c0a680170f9a1a7443a5123903e03cc1964e47885e0ec472a8b7b145e329496589f717e627c463385bf0b7a27942dd881f102e206c72383e7031e06040c38b83075e20fc0f387510dfa21bc3fa86b89c8f27943ce807325be084413f8b7d03ee0ebc10f8eb10d8a391c3844ca58b7e16f44f285bb103e205c40d806f00e23abc0f281e7085e0d2c89183ae945f39545bd92cb13f6223c4fb8c7513e232c463392c30b7e16f44f285bb103e205c5bf8ca5228e2e0c96c92dd0ea220fc41e83b10c9e4b8c972806f0f0a153c9708257145e0ea40b08eb101261f6443a4a2f8b7e16f44f2881f0b764b8412b8433083e005c5a3869d17822c7419680f1145d4b963d0825d1e054b8e036825125c30e9c1d6843302c14b7640b881f0b7616fc2de89e525864b2c4f88c67196227dc63a89fb111e39545bd8b7f194a451c5c192d910361c0437e84b125b94b7e12e874922ca1f4429252dd90521c7a96dc3db07b201ca96ccb79157e290c0fc81e503ce084c5828b1d25b22d1c20f83a7075e0f6c0b081af06954b6682a8bc1059a0f246a2876b047a10fc223831d0cb222140ca811311a6070a8a3ce55228e2dea96bc81b0e0212cc2ef92d590a24b4e1f392cf87ca) (ReplayFast.packedGroup 6 0x2dda668ccd117594f363aa9240a7972db45bd8b9b2793180466853c7935a2fa462889f710ba20ac5d653c58036057c9e1c6990c914f0600f84b9096a1b4c37b806f0a8a4ef69de93bf837206c432453bd8036005c65d815f0566192c40f81f6a77710dc21a8016a7734e642f553b785fe4e74079820f00e54e660bf815ea6d34e649b480930036405c0af817f1f3d338e1748ce2a76b2c745918e1116314e964138820a7334e642b8857b0d5d43de9d28b6f16622dcc58d90f716894e969d593b5274a180459e8b5107724ec29dacbab167e2e845948ebb05d23ab29d9c327065a0d9c93c53af87624ecc5b78b7116062dd49d78b44a7674eac9d88601160a2e0c5be93af168d4ec65878b51173e2eac9d7c2cd0f524eb63aa8e2aa75711dc5d253a9826604d40c280faa74f1b1438453a597022ccc5be8b4721ee2c729d1cb710b522dfa9d0c6c516dd4e7e3038ae2a7334da434b9398a73b4b949cdc365064d4e66049801f003619249cbc15f00de05f425a939589d61ac29c9c6a10c914e46775938ca71f2e4c5bd8b5d099235ba9c6c6e71d2e2c8c1028b0aa6d31a5c9b4538b973e2e5c74b8baa889f113c403538986e23f929b4d3690b764dec3224cd1973e2e5c5d58a5119a23a5a9c3cbf71d314dc6774885aa6d31a5c9b49387003e1c449b884b4a70f1a5c00f84bb26e3152c357536d975e2eb45898b9b1d4242dc595536986064dc49b685bb26d21b4c9c2c82510414de69bc8b84a7072ea46528b9ca7032d949bfcb830c0e2bda9bec4c916c14de67e78b669dd71af47755371a6d24dc49b6c69726d610bc00f84b526da15148b287d4a6d34da480b93790c824dee2b886aea6f34da42dd93778d2e19129bac85d19a21b8a9b4c697085e0fec00f91650faa4da29b9cb6d16ee2dbc5648b709aaf2dec5bf8d5716f94dc6258871ea6df181458c536d803e12d42a2854b09aa16129b5c4eb0d5d4da632285bb097612e42a584e90b094d9e34d81ab0d614d962a584b4a6c70d341a353618a6e3efa9afc15503160eb29aec663227d40068008988a6b701cc28d8ea6a6b306d40d783aea6af01bc03883fea6ab34648e75353860a0eba8cac5c123294d463aa87a90d8a1c1c39a9063938a26e2699d0631a654d3e11187bd8f7a1c2298ac017262948a63629228a69b10842324ab587e62ad2885c2f722154d2e2dd90171bfa192a9a4c7c90f9602629a3c07325ca4baa9a2c09101261f629a1c5a30d6d4d061788d949db704fc76d533f86ba3c2299ec10906f14cee0ca8ff0a67310dc34f8874a66f1d5488b533582160de2999cd250ea63cba998c04106954cbe1df91f321460e32996c2ff01154cae1b58340a6531f3c4375327877e3982992c435086e0062991c0a3025d4c5e9899316a64310641d4531f85c21ae298ecc5b10a54c6e1568806a63313fc31353178372160c15d9315802a00644d353138b0606e415d8016a623108c65d82f506ca108404c8346a61f237c44d530d8f3a2012985c5232519495692a83a6a6130ee43aa9307859a38aa982c019002a005c4f250938eaa424a981c0730966179a980c2e10d614bfe70980f700da086297ed2910bd54bee109832aa5f331a463b52f7886a0d0a97ac0a302694bce2178874a4fb1a6c93e52f18556029a977c55525de118c0c4807305020eac1d381a7060a199c0b052ef8aaa0a1c039818321d60ea41548303014e1df413052ed8e961d1c0fa825ea1c71f0487152eb81da0ca2974c60116f54b9e329862ca5cb0fac1f48072a547154c0394fe99fd2191a876c5bb1a763fa632281550a3601ca138c3c9128a281c50990f508822f046a28271227205cc7f44f0b8d723c2c35745959a72165487652718e2a2ae2876c84b1092429e33f8fd69fa7349462b8a209d63071c21b810b037532963dc8daf1ac928be363887e92a3213442485958f263f5a2c5c9ff0d7a31ca1f8c2130e010cde2dd8b79145e2ccc1f88b83194a2e142ca858b258a0cdc5a3840324e23f4c8538b1c8b1716544fd888f13de31444fb8bf313e2319c7588b7f194a2e141f88b83145e2ccc41485bf0b7a27942dd8b79157e2a0c521881f10364a8c5a3927103da07942c58b05009a2c741b283271d660ec41f490ed1d5e2dea2c5c5bf0b7a27945218a83157e16ec5bc8a2f16660fc45c18ca5170a16544f88c6713de31444fd888f25462d1c93881e51d622dfc40f885d1fa61a1458e8365064e0cac2c585e112a14a8e1dc840918ee4674220843f0cae19648c58899227149c62ca89ef18a23ac45bf8ca5170a0fc45c185bb16f228bc59988290b7e16f44f2881f102e49c420184210846217400b86850b363f4c58e836524d244b27e9c9f118ce0efc1748fd3187149c64f88c67170a0d0c1b28b05163a0efc1748c39009a3f4a2cac595105548165098a11138a24041c187348b2b4b145a38337084216fc2de89e50846005c201834d1d622dfc6528b85103e16545008c5110ba1a142cd86af0d6e17840e7844d15d60ca41ac92708b2b4b145a38337084216fc2de89e50846005c7588b7f07e22e0c5178b330b2a2c741ac8c3915d6193c8dec59b1d1516569628b47066e10842df85bd13ca108c00b834d1d622dfc1f88b83103e429c8968fe5076211342c588410b2a451e32786b8a14f0d342df85bd13ca207c0f2832b160a)) (q (ReplayFast.packedGroup 6 0x4c442279242a8d35104a33c69700320054a32d30528c318044ee52438d2e490c98a807b25154f5e59e8bad27ae2c3a227cf9f0196510ca2f901108421c44115844f0b82170c9b2c9e520f626aa227d45b084250bc22783010c96057c03794170969113e210869700324d9422753118d2e4c42a2fc0cb084250bc7cf945f28c1518e9e18e66a8c34dac38f545f8e221abc2a5859b003212d2a2ec60515895136a268b76a8b7151423f84b4a8b31ebc59d544597462ea49938b2aa8871094065537b8c8a4dec6fe40cb9092032a2e4cb3d164e0ba41c640cba85e032c21c901127fe0ab41598f9f0dee172425584b3011a17ac07580e907f250b614780728b9350bc0658439012a37f480893ff1f3e1bdc20185c9104a0cd43258139251e508ca14942d1d7650aa9e6d3c316891726a218685285e032c21c82b71f3e1bdc20194450e1e1c4c2e493cd289f2cfc5d7807b16514f369e6944f289a21749718a130bfe17e46d28d6f16bd513ea26885d142628644c2888f25c616a42ff944f16862cbc58c8ef316014b8e9718b328b9330bc1b482f501fe0c9c1d885c928af2dd4a2acb830bfe2d922e4d3cd289a21745098a11130a319c420883f0b92513c3aa945396be51462ff8b7ca89f2dfc9be85fca89b2d9c2ff8b84a79b2dbc5988b4516ee4f345b85445a8861a140658403288a50a4a15885d2897284ca24cc9d1e3151160659011288a3e7aa23c685279e4f0c5988b451e462c0aa22c6ed285e10e49ff8de6a88750bc0658439012a37f480893ff0c8951065d68b9f16c62e04a1fca510992369c6b7543d96721d5459d517f97461d545d440cb9f3e1bb4808917f0b761a6441380caa2ff1a648bf543b96d250e65ab94378c0e2ba2a1acb33286718245715431968e2d0c7088b4ea85f024c6fe93bea85b50a4a15882b13e227bc64e891718a2216c9ba92451b3e28d45398aaf04e22cfa6cfc2e91b3d50ae5b98b3d173e2e0459382e90b523b0e3628ec314a150a69cc8b769883310451a537594a22d328bfcf9f0dee1bb48088437104e032c40f85c10b86010401e803f284e0d1c324928f02be01bc0c0817d20620cb409783788197208432386450196509a7cfd17f0b763e7c808934b02ba509c322839710a24f843428403092210ac2178697262a00649ba54279bfa11fc0475425970a2d9c3028baca8470bd41955237a46e2c52a10c9b11b4a1b8c9c75375a43226244cc86bf0eb64dd2a0fd34b283b4a3c83e541ba51e17aaa0cc0c70219504e3dc8ba0a0d70f248354f9fa2fe4d2c0d8928f1f3d501e1fc828ea2ff21248bf540584360a3a8bfd40722fe4044a099404a82f1a5c00c540f802a0082a02c42f281e0bf441294170b825012a0bc6d91bc2170ca0a4de1904a3782a0ac9cd2002269aa09d01122fe501ca0783fb277e4fbc38a84b9097a170400c80710c8a160c403841905bd503e21783fb277e100c20c8491281e1a1434b801524223ed49c5941186ba3edaa07c3fb17d619142e09403281b2774a05c9ab281318049825407885645fa9e3cba317523a645c28b67135a309c70853c38c02182c5ac538ba78e3a6442e8a13193a20ac9c5517fa02245fc1fd93bf278610e4a038a6d28064ddaa03d3ef07f6192c40b881f0b82170c01f804127fa0d1a9e1c3fb280e29b49e154078d421914a01c5c10b86023a536c019002a29b425d444f81321f742278346889b113435c54019a5e21428bfc84922fd4e665c28601175945fe8089403084245fa947c0c1273145fe1fd93ff0c96191434c809127e213bc34282b70806124438c8eeb27aa21745098a111362319c5ee93fb22fe0ec417a8369185e4a3c194810d023a5002a02c4831041500e15682bb27de201aa00c0c7021a4e6409b53ff8b82170c04653fd88a21ae25eecb9917422f745d353fb952220fa9fccbaf16aa3a8474c8bb923394fde26e8ba4a7eb2dd49f9c60117053a6674c8baea7e312e425e801d14d94fbe275854b09794fb63008b74a7d74ba45b653e98c022dba9dcc06f00e20ff29b4c4e908fa12e2808d3b926d240449f092dea2ff2a448bf885d142628444d88c670dc620fc9f3cb4b07922c828bfcb9b16562ea45aa917f1d314ee69b4901127c24ee400b53e596c62e043038af4a7c718145c153e1837206c469d53df859a2d2a9eac42127a94f660e68072a7972d9c3028b84a7932a449e48b98a7734ee436b93d2a773024480885bb00364ee49a55011a6d2007c80893cb0da61bdc9ec93dd002e056c0dc86491bfa146c12e84b50e921c443ed53dd86060adc9edc25703ed4f662188433002d4f2e8089369003e12ec2a586af03724b7a9e4cba10ea62e9a9e2cb810c062bd29c3cbaf270e4d9a9e0ccd11dd64f2c37389ad17d2314461389f726ce21749de93c90bee35bc5b753bd960a47245a35367962647245aa5011803e006c9b3881b0dda12ec1fd806f202219129b3d369278213ac9e286f7277a37f49e99367002d4f4e15d82b30e914ef69de93d30372005c65d82b305fe07da9ebc05b164d4f4e324814f002e32ec15981f7103e19129e2d369003e124425d83fb277e01bc9de80710036005c0af82bb0c921d1c9e293d3196e08729eacb13175e2e6c5a08ba316aa2ea416687a9077237329e9c84903f2100c7758cd127964f4634286e7135a314442e93cfa542) (ReplayFast.packedGroup 6 0x2944054539d831a063c196444980d6198c2245317a76a2c9287bcba116ca2e0c7088ba68893032c37b86ed00d6154468e903109de13a4275871121ee199c224445188a21ada224c5510892063403982b7063e03ec07e80bf24f3073c6d0431f85ea4e7215bc6b7035649e421c82b705660ab414783f9063e038c8a4c1f7011911263ea85510cd201cca0384210846112440f8637285d1126210931722924dc419a833d089204cc9eb946f28ef2cc45bb807b163551be307860115d550be224858525162ab403d9314a80f1adc0d581d108724ebc15982ad280d43de3338551206219a4a1790f6a8db0ee45a8542f81a2193c2018491084a10d441391490b4e207c2e180fb01ee0d9c19383b1285b21a44208a07141625f444785dd16e22dcc581933f16894f169e28b72a1ef10d441391490b4e207c87b53af86ce508a87bc425275e0cb487b5149a62e4dc4410473f8b060062065c73f00d6452431980cb0372198c2a885a522fa007c7528018a29301ac33191489d1b094c00b86d71d19428e61c90a30715505e1df83b9162d502e59b8c7716951cfe03586630e7d4f869728328a6370aec98d53d5a5ca45a29e8c47f073d4dc617f8301011d11369e4844ca62f40446fe8015073f0e7c3265011812606c46fe864c9a072e5c5d58d4117491cfe035866700d6154425e85a527de0fec248873f262e06e4a0b86850c9e100c7e6871527aa3bac8088ba71a062f727e6c68508063f345cc8ba1175e2eac35f8b11194a4e2c11793d09f9b0ab415d86850c9e100c40393c926e620f47e69398a62f01ac8a4c3fb0b4a00741cf85c10c9943a65b7860116f940469e4840310cf3bac433486996ea2e0c3008baa90cf20f45038a011362314474c86e326e11cfe00e839f0b821a64326444d935e319c41e8bdc873f060c0d8815e80d74044035844d0e7e1bb437b93d321d212ac2dd93e1096212cc1cf88672886023c4c9946b0e1e0b843ed874904aa01cc26285ea90cf0e7c9e98beb21da34ec0478255072e1d2414787f70fb50e7e2dd886710d621a43a4839f1041219e2dd90ed1a7609541d0874910ce33aa1cacfeb07ca0f9c1ca80730a8a1d32874c06b0e7e1bb49e9844d202243a40dc944322921c4c2529326a29343a40dc844d00d61cfc37693d328864524808945b28da160c00c8993285e51aa874c06b0e7e1bb49e986f7089a40448ca8beb1d1e4ff487451498e7e1bb4226806b229221ac434946d0e9218f41cf8ceaa2931134219806b0e7e1bb49e986f7202246545f58e8f21d32774047851b2062502a81bd16106591cfe226946f0b761cfc42883e507ce0e5c81b80728e7f50b4a3793e1089a1cfc8a4944300d64044201931709de128c4c489a7139a279487489a7007e023c34285bb1f6a21745098c9d105618241a6898f22de04d455681cf06a6484298bd3e128861a142dd8403209251b432587a70b064c5c1d180190e9a264c35d8863142636946769304a85b1a6439f5149a8de16ec226806b20220aec20d942d28da412427591490bd603a47855475970a51ce3048af88e7f51bc9f085bb089a01ac808919517d634ec322808d1312023c1cb904910a2486439f89a709ba44fc010473f80d6113469d83a121da09542dd864528e6205439f886ca8e716ec3a4947190ce2082a37c44d00d640441fd93bf22f63a3ca16946d10d6160c00c84b9011e4c9c38a87daa8db1d1c3a5881b0746192aa16c2bb176a0232747c6450c92206c1d1874c889b113474784ab202212c49f0806b0dda4f4c8238ea5002a264ca168439187a51ae00a945ea85b50b4747542f8e1e1f6a747c06b089a1bb49e990111d1e06e475280191d721c4c0dc801500324c9aa0dc01528ce3ed2747c06b089a1bb49e99011232a3ae438993fd264e170c7478014a7fb06c404585c30c8d3ae6a2d8eb909693e7e0be86b0889b1134808806b1f3e4f842dd93fd002a506c80b53fd889a40440358f9f27c250bc21c85bb28d613bc27584a3011e00fc98293fd187a3ed43048d1b131d51ae824864b02be01bc0369177251950be808806b1f3e50b69f093f78d32411e2dd941b0c8d1136808806b1f3e16ec15d82b3055a032c5da90470a36023427591490bd603ac074807304360a3c2268f0a8a0b2d04595882b05d21412944cb97175a4fdc5d54f9f87f64efc0658a6d28061914752858322fa01c49444a6d87f629b400c864b0976206c75cc0712519032e15d8eb9251101ae42490111f3e1bdc065942d285e1bb403584ab0b7612c49a5815d0742264c410882528bf023c4d58605260901ae8088f9f0dee032ca16942f0dda517c387871328b645ec217806aa8d3369c528406b80d60bf420c882510421704a0189d3139a269c4cc802112e200fc3dc8755185e445c55649b7859a1ea43aa89b6a8bf40447cf86f7019650b4a17945f2886505c993545f97d651142e09326a88b2faca138644a85b025415982ad27fe37f48bd864b011a0e5c0aa84a92859510e00a857b22f54dee17e85c109524cbe410833522c545ee2e1917aa0f741ec4f25327935642c685889dc819750bca0f80caa6232cf45cf8bab174a4c9c593524385d24cba227cb41288a2eba065d443019650bc7cf86f72022100c210844f102e2064412937b28d212bc388939d2485113e0658c3d01961084a21942f28be))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe440a86d70e8a3a6410d8073051e1ae478582d9023a04a47624f238f964ae498a8fb725163ed47919210a9831d24a6382592992093ca609218a99301cc12f80e90119531e07980eb00e63d544d389d312e225bc79189aaa98b1914a58864aa98712ec1fd806f00e2191432581b31d3637a4918801b25724a343a588151ef60d2aa60c0151f6e4a2c7da8aad1312505c391537b9eaa022a670d37b19c14e2e947832ca0330bd417f8301203226444e68971131225bc1dc872313553a6603784bb0bd603bc07980e906f252fa670c6992959224603284912916338440b881f0b76170c2d284bb09724fbc1fd8849112138de40f881706960d0c1b3912e912301bca5d86851c6e1a6c34b94bf1122529c4d58fb506d608a4086834a91230d3474c8cad1f2a4e2c44854bf868a0d0c01f8229013138de34d86971c6d52ee3248f5b02bd338667094b7a9322122a58c1b3251d3386a458065296252dc27584910d361a5c71b868529762e5c5cf8bab1d2e1ee467054bb8b1a1a6ca0f84910b1a1a6c34b8e371bfa12eca5d864aa97b073c7ca54bb80e201bc3428e9b24624a3ca38801b043252ec16d88070f4e4854649c85919260d02a5dd3b929733a641a6832f1d75324e509834d19254e2e22d82db01320d1274cd38b105652844f78c511c8538de77593151d322fa45048baf17462eb45cd936d270e356c1b282db1c6d52dea58858d283a12e2a5acaeb0c0a2b9aa0ec6971bfa1a6ca0e864aa9672e6c5d18baf1d322ee46a454b18b1a191499783faa95f2cdc2048b4aa95b412425b85510c8952ae59f840916a552a63dc8d86a94f2cf45a8840919a1528659c84091699527e1028b28a93319b42d2548b8e3a4dee275937aa90f0b6c4035471802a057a9bdc6990b1a1aba997c645208e024c6fe50f3a81621046a48e0ea0232d845bf8fcd8c0e2bca035c7af00d5032e5b08b7f19de2e72035c7b917390196065806b09060194733c5c11bc11cfe34b858480d701ac2a880650e7e1bb437b948a8e7f01ac2c6c5510cc612ea224c2f729310e8e3878715096d019622480650dee032c2e0858d202211fc03585510e7e19a403983a308fe11f424185c1202212942558669003a100c21582fd26f6006441087d5288203ec34b8335067a1614356813128de399a1d1c5c10862107ca50864d07460e5c171828e90cf1d545a7473f80ca1bdc06584490b821634808847d08fe01ac2a8866900e6521c2e0864d07460e5c14787ff293d0e8621582fd21e5019606584490b1a4cbc03283a08b1b120c23f85c10e9a4f4c5da83a30c9a06e439f43a180d6199c06584490b82404403593ef265e120c23e847f0c9e100c24893c91f9a0e847758867089a2e9c2c68bae9a072e5c5cf86bf1a050e862e0864d074210c400c94710b0952965b68b7b0c022e5aa51c6e317d226bc50489d70fce2e9c6a48b9c9f9b3f34a50c4310d420062997c06b0cc64cbaa4ecd451641526e12a874ca65f4cbc333806aa65f01ac065844908fe11f49f7949b0b8200743278491293a193433483a317aa4cbaa4fc28f26361fdc9e0c58500314cbe1d083970832100c66893c1265e07e4a3e549d8196112423f847d27de526c0358483092206e47e693d3176a1f2400c4fcd83721a5c7e68018a93710c421980190d421f342c2444980d6198c224501183724042a4cc303043552463a687490a421e9c42d9314a06f374c7084e838d421f447414f8185ee40da224c06b0196154432785a51a3a1bb437b8711089219a43338073292e3e0440f85c329224584a3e5497a7a60954a4ac7490e9a524e29087da9f03199c3278f812923100c20c932f291f0e7c5d5532f9d7620ac4f889ef18ce3144a418601168e2c746a28b829f030bdc9974ea5836a0262746c3e51f01112621780ca873f2e7c5878ba516a22c9c15bc7550f52445a065c06b0aa2032c37686f708924f4c1cf948b056d0e7e00f839f1d4a06e400c42b79d1a112406586ed27a601ac2a882b70b7618dc68e87470e9a1c443ed940304a6520215bc06b0cc601ac746844901961bb49e986f70aa234742758711290a19a433382b700e54b8e30092e2856f0adca0d548d8c02508e9718b84856f0c7c15b9422a90b18cc3a385830fb5508e6f3833528453a3622480cb0dda1bdc0358551290a0e7c746948b8cc640c2851d41721455216319886b0e8d3a3622480cb0dda01ac2a8839f0cd2198c0398e8d0b8618dc3a68253264d3a367468072a81b2cf461c8b26a6e30054552860313b93a369e98437104e3a34410937106025032a1ec1ab0d6d0e7e2e0839ea03b209c6f3439f803a148c1cf44498196407425284ab287a11243878cb7290952265898b2b205a2be2224c0cb203a1294224806b0e3e06e4a43c6970d4e4c6c00c54818cd201caa1ec699089140760358663203950b6a40943d10794076224806b01961bdc37685510922347481887110d32199c80e941ba8ee4f5c30092e3279d407631886850c9e0bd42018821066a0c7c193942307620344a16941b203a2dd2a0dcd8f1402314442e939929054f46046941a889301ac224801d0b824f42a42d477289a4b8c2ff8b2f00f62c62a41cb6f14a22ddaa40cc3928ff2c944458b22a8fb0cb4193836701ed51ee5b98b8128f317fc5b1542f96622cbc2ff8b32a80f2804628944d276b) (ReplayFast.packedGroup 6 0x54d65a18b472a67181c572553196062d1458d952f8eca4282a96c2cd1b9954a6196832706ea03da85fc81f0c963fcc6f44745904642fa08ec11d0cce1d12a46c88f1de51d1608e8745291a1c44a94551b9aca2e7a91fd23f18ed5236a8d811d0aa2193c3a2948d175a2e943d78bab167a1bdc9eb952b063e2d42a95cc7719fe361aa46d51b023a1d14a4695298cc63472a46c5510c9e1bdc258948caa4f0d5c656548da7ea5234a9292f9063e539a97cd2f92a45549612c8b30aa4720ac1ae9512aa4318045a3551f908253b6a0b94ed1629547670790f6aa370194a8cc6992a2f209c4385449a892281a707c841107a383c3aa8b3b18ee2d3aa8ad2692789544e4278b049def3bdc6c354ff96722cbc4fb87b90d8a2fcc6768b32823b212408e54c9965e181459954b5a0263d8c42c53979d7620ac4f78c51049e09663008b32849f01ec6c38b16823b0964127941f02392696a648bac92731ee43628d6f1aca216401d82a10ad2068c44e89a512721a542098ced1602013458c4c4f868604841a54bf58f72313c6764acda96a2b345fa50cf965e10245a1489182e6111a08ec745023a1c4425a854b28b6433c12c824f0dee1bb4032889126ae4e5c35786850d2e5134a7f9511967a2c3ca20950f809a2c9aa7fd50f05b6201c22f87a729fd543e00b907b802a41ea9cbd44d28b6532475d882b13de31449cb8685195a543642e87b929414e5e32493970b861912448c891251e192434b944d288e0bd41b2950b05b6201c90a8eab29be0d02a85cf4901320d02a23d447299154261b393c491230bd444855078eaa1f9aa82cb670c222be2a81c06b19593de67bc8ba4aa03359459c54ff869a32b2a73cb470c022d12a36c5c3272951ae59d807b16494ece59c807b1645047608e871ea763031c01f5277a4ee2c9208ed0cf04b21d1437b806509d612c4257811d063e506a08ec6af0d721a5ca0d93b3030e3c2c9d7811d06ce038c1a0804104523d227bcd3b1167a51b45d542598e8a096412780931bfa1c44a358f78a9932cf4a6494409ef3024c6fe8f78a9a72cf4a64c40916a109661278258a8d716ec7f94f3b836e3cea95ccb41175e2d548bf919c9ef312d42a594fc9e7706bc324425984b21c7a6f6cf7916ed096627580931bfa53f2127c7450dda096425990cf29ce1c4437b806529fe16ec034946b063e37b43a494cd049e34ec79d887d04fe0b7435584629e7753242f54ded8f4e1f2c95c801725164c5490c8fb7155a26ac1748357077e013479d8deca8d716ec0349501299a17aca698eaf802a51ac4c9424fa9ca3abc1279470aa031e9c3e592b924224a2c98a8fb71f6a361c1ae8c98a9ff1d1412c84b329ce1a6c69d937b034e3ae63fa86b484b31d14a7387110dda516c25a8eb90e8e1d342a587c904b253f634d8f5b0c9101a62908068a9f70b5c14754f98b864c9a8a4c2592291019e2908066a9ef2cac1a98b54a9cf539c38f54f5a4224a2c8099314a9cf539c86787450dee13ac25884af29ea0c7c9eb84af0dee0c7c258948ca9eb1ae4357869b28364ece17a93b2a9e70a141ff54f180721c32a77ce691f7d536ea2d84b51d721d1c3a694d100de006ca6d80930fb55236a469476a9cf539c38f54cba6ee1a6ca658646a9cf433ca738745096212bc972947727ae12bc972948c9ee73dcc17f830112de01ec4c853778a424dda8a4c749242a45243ed54e78e8a1c7c1fc86f70dda0194275936b0d721a6c34b818707fa3c2c13f93af06ce1d2408e921506814fde1c5819b02954e5640f881706963d24a7380409f9b3f345b050cfa7ee1a8c86785bb0b864e5427586b1038e4f128dac2cd236a27ea9e2d3c51c6b51bc71a54e987220e3414e8248a72b12d4a2d806f0a965372980c4c90e19433e9fb86a30c8e433c2a2874529d2069c049939509624c029cad39528b553a6351809300ca21c440b90cf0c8e15146fe87c726f54fde9fb94e8a93300540a9949900e553b61e48b2ca9d71f1c43952a7a54e2ef273ec1811cf953a6032869929d2205c43854e98d3219149b5945aa9cf207c40b8229069529860c58a60a9cb01b40a9808d04bd4f4635093d0a9c737f480c86a110e553869878208a7bf4f7c58454df817e00faa6ec69b2975536e0af82590b061922a6ccb1d29af182457054d596da4d269a48b74a9a7534428d94cd0e92093ca6454d18e8e0ad43a65001802a486400b90012629018e00a8062a99f53340464063a432005c4c480630041532e04887db26f552663e9824f0e914cb6180932ca83b2ee48f953d989ba2d3a9a4c4dd16e14cbea0e932ea03315f46fe4a6d8d2e005a448c32b065a4ee422b86b88e8b1c644488745293247123a2c8910e8a206c2dd85a5097612e41fd80710e8e1d3494687c9203209623a2c58d0e8a29b47f9904919c307247ca4c93877e0e42536cce1112201949ec87a70f964ae43e492152692005c98a89ab14da411c3428c92a7b3224438e84eb0e8a532c2568f9510fa4f62a66c6d704b21d22a65c4bb07f601c43a3874b0dae521c12f47458b1a1d12a63d4c50bd5530e7f9851b26f6530634d8d3aa6f7053c0ac937b00e54cf61a58343267a00fa3a2c71d0e8a406634d936a9e473aec6564e9990562fde5fb8c468e8b224438e8ce120320194a6185eb298a148425684eb208e1a1479194c72982)) (q (ReplayFast.packedGroup 6 0x53e65b7860f15e14e9637686f71c6e52ec9d28711023a28dc416806529f23ccc7f9955986061a5caa255558c1e2be2a7cc30303a60dec322954f09fe37f41318251180215641d3821f07b255549e594f9194a555e5be860516bd555654b8ad3173e2eb45a894410d8a10342058d650f72020c4dc88fd138a091c39c54f99d7620ac4fb8c9d17e64f2ca7c8b2315962a3c5278b7d17422d7c5a684c904e2215c38654f99d7620ac4fb8bf31ac94e9608e8a37274952ee08e8a370dda38dc18186f7105a0194a5d94f910a20f94aa786970d3655129edc69727b5553e32286470a8a54fe0aa8072a9f31bb418186f70e3e12c425794f90d0a3ccc325815500e609441d383b107b2551c0358f23291d53e638f84ef0606208400d864702aa01cc600833f06724ea49e254bb823a28dc71b86ed274b0c0c9d24e37946e047403294450d0a3ccc8bd89ab133238dc524c03f00822922844c821060a42229b4d36900e552de51b811d1fd24da61f28850a11326ac4c88021134e42244b851939b021eac6404c0184a207da51bc11d00ca205c40f85bb0b8628dc1fd8c0122ca45d2600c8492326170c51b85bb180212e438a94150faa4da41fd93ef103e0474032953f0e7e400412b83af0c7e4daa8c9cc0100ca1d1251bc5bb1802170c08e871328b6464c8b28a36a327206c60085bb0dee40c42a5871309aa516c387811d00ca52dc3a287d5103e54fc39f801704ae464c1d747418eaa1d0473054b78b86207c40b91749803047460094bb0b7612ec038882d043a0fec9f794f92a7e52daa4fd49f162152de40f881b296d53e62dd94f8a9771c64600c6f70b8616ec60094bb146f277451b8992a97704742dd945b2a7e12d42a5881f10361c7ca5bc6af0d2e46aa8c9c63f0d5d3c3e4e287349c930f247304c018b76170c993881f023a01949b586970d3618fc60080169a4f2e745a691931615347612e83ae905b047403282f71a3a20b42a885e5256645847248f80905b3474787907d01d603cc03287450b7645bc08e882d23de52dc82484b7295a3fcc038854b0d2e52ec10c8d271e1552ee17b801704ae0e9c1eb8f0aa96f0bdc256871522c201cc95d9414905b0bdc37686f7096620844169162a6cb2d2c3ad8b4c9e1f347408e80650b7617ac9b2871d0b7617ac07580f322de0bdc27584ad2a86458403983a704aa09444d58999288a263c4b889a70d0a0d84787536581d603cc2dd82f70dee12cc8b1916100e60d341d3825504a226ac4cc94450d0a38de34c8f0f134d347608e80651c6e15442d28d1d22c2372c0ae94ba97eb1b145fa4e37823a0194a5b9365097612e49f7936900e238dc38a954eaaa71ea46c2554fa2f647bc17b87452a7e50548b287d50e7e400412b83a707ae0b9617282290579553663393fa9adb35b474b519b97562c445a987b9233552965cb8b0916963ba48cd51ab802e4f6c75582ab100d38de9b284bb00e204748f793ef00ca52dc8bd82f7092254fcaa1954d235638dc40a881b0db219140f88697297e0d2c1b38f3aa3573bac17b81f90432472c0f383a707ae0c84a5291ab0dce26b45f48c5113ee553c322868510b21ee4aa8cb9f169a4724585554f902e0d0a71bc11d00ca52dc9b293ef2a7e45ec17b8e370c8a1a5caa293269c6f45ec17b88171c6e45d29c3d1df11fd46ae9c38bac9c6f0bdc357863f235638daaa6d165264d54fe0ad869b0c914d9608e8065296e1bb437b93650e1e1c4c818854b22f61d14a97953f1bc1552e5098da521ed54fe26a87450faa1cfc8bd82f70d5e1a6ca9f5549a7fe0982aa3cbaf17522c4c5aa8ba322fe54f63d49306a7b74f6c00b5365823a0bdc03294b72a7a45ec37b8711096a152c37686af0d2e1a6c9b29545802e095c11481f6a3370d746564c1d85ee0f5c60e919aaa871a6435755418f8e4d6aa9ec11d00ca52dc8bd94bb0e3d54be8b2808f29971d1ca6887daa98f2eac5ba860b16c952ee37b82f7095e45846e5815528f952de17b854507f6458437b83a71b963e040ae87d704aa0944a13411da70a52dc08e4f3b9e76043285fc5bb298d3dce26e8b3686e701ec590411d823a42fc83e93850b1a16ec1b9871509890dce85f907d270a16342dd8373098b4124a624373823a30f427590bf20fa4e142c684c5270a42fc83e858d29ba54f49c2811d06e642fc25684eb20fa16342dd806529964ddc800882529763dcc7f7881d283f537c008523196262caca978b5486e742fc256811d20fa0194079807324620dcc9728cb308be20641418326a46342fc83e80f30b764e142c6916f09d63c2a85fc11d187a04749c284bb00de0fec9f785a500ca2094a5d90bf068a3cec91886490c961a5c2e194bea70b4e14331941ea9bb16eca62934b1bfa536e049928ea83f0474a9e86ed0e1e4e142dd941f1ee720947b98820a83f4e14259811d0dee507c1b992e5064e2064659541fa70a16ec08e870f0dda54f4a6d8dad0b763fcca0f4dada9a201a46d654db823a1c3c38993850966536c6fe8093283d536e2dd852105c217ac8b780f31e154e1608e87130e1e1bdc376953d00ca40c468e94db270952ee1b78f0aa70b152c389945b1a3a1bb403790bf270a42fc38787d50e26170c26a873f29765374a9fc817297e4e541b7912eaa7b01943a2811caa772c6458e95398c0e2b82a9bc7d3002d) (ReplayFast.packedGroup 6 0x201a10dc2e308fe17043258ff3090601a419c81550d0a007c248869700321c7425084a300e6086ca14824d05b20a3c1d892db2acd0ce60aa85c100ca1bdc25284ab095201cc34b8019049a0b64147916107360f645ee833928490cfe3008b768673028c34284490f4e201c15e86ab06720cfc09a93c488933c8c42c8b9f16c62e0450986c50747369467640698b823fcc03494d100310b8e1718a37023a20b403284491b620e8c5f58645288a2ff452483fb0bd6378489588152ac50e8e424811d1b6228dc2248f330c960e6c0aa917b05c620b40328be70746208c5ee8d5903e235b425d8071187a10026b6c8230bd6313c8954bdd8dda20821d1c11d146e0b8c6d8844907621a1424883a314923bac6b6806b10b2284c50889b118ce4fec5ee454b96fa180c57844b99656329459143a38892019408e882d146e0b8c6d88be71e66192c1cd81551fe645ec3878715074612e4038854b0802087434b91ab102a3b3c8ba4be79e6645ec2488999011e27345f389e51f0e45225f3cbe7211136c622482e3146e047403288511b625114aa78303257536c63a28db0a2eb03d42f55149811a1f6473d4f878e1e1c544c489931cf61d6c26487a719ed36c67998ff31f0e36c4844cf3322f62924a0a4f879e663fcc5f38db1860655825f3c70f0e871b646f0444985c628dc08e80650e8611245f586450c8e3fa4a5b8bfd02b60e741448ecd0a8a0e8c2908be70dae45225f3c5450746148404687db0e921bb4a0a44499092019408e8deb08921d0c171874500ca04746f58be71c6e2f9c032811d1bd628dc41685450af619045fb83fb25b617ac1cc818b1f0e20825f3c065023a37ac1718a37105a1bb4389806927b6516c1cc85450c820ebc67592db04aa3e1c0c5872e8e870b8c51b811d00ca39043a1885117ce2fac7f4808d011e095466f87450fb52f9e03282e30e8a1d0c032811d1c822f9c6d88e37a2f650526d8c64107520c14a0a4be7823a0b8c51b8a498dda37823a1c065023a3904224c2e30e1e047438a904922f626244b88491105a26441028c47135a3144047808d007e010451b94ad0d0a3fcc1d1807100de01946d88815103a0d2a171ce37146e0474032849105c611246f5874317ce517c5fb917b1fe626ac046808f149220ac4f889af1092018a5f3c74300ca047471b82e31bd61a145f38bf722f61a646fb4be79c6e28dc034874300ca04741718deb27491d0e5f38065023a38dc1718deb089228dc41687429bd745943208d1c8e871d0c40a881d17ee45ec8ba4bf7903a19046f5474389224f6c2a283fb27b6190417e83af04aa096c3a1807307b62fdca61944297cf38dc08e80651c822f9a6d8d54126b636c498a4e41860639025f3c4490e3a0b8c71b811d00ca2f9c40e83a7075239e412a825b02ba05544d58073095a519a5f3c4490e3a0b8c71b8a37023a20b403290890f8e1d1c3208be6a1131a1424890890a8a19041d483ab060a09545fb8073291707347ca545fa7b6151434c90c1a7b6190468e80690d0a0e641d7825504b601cc0c58df72182510a1ccc305073246460469190a74b1a6495bc685299619041d483051bef26ac01089a7149241da224c6f70dda0b8c71b8a37023a20b40328df708921c4495b830304ba07bc0fb52b78d321a14844864107520eac182825b0116517c4c95089a2f63fcc3a392b7135626444d387a72a4d112671b8df7146e1bb403486f705c61a1408e882d00ca1c7c2588449299619041d48d1d103242226fbc6ed05c638dc51b811d00ca4e9438893db0a8a516c17e93db0c820ebc12a8df700e54f6e325839d0e994e9637b86ed05c638dc51b882d023a019438f84eb096212bc0348449299619049d28d1d860634729d2c685211220641d7825500e6061c35c50c1836e033a224c6a308924f4418190c088931a8c182815d21f2510a171c2e3105a38dc08e8a371fd20954323815b0c8a148403284910e324e941d38cdf08921fdc14753a597d62ff41ec828917ee1b5c860ceb51d56005a5fbc9ab132226244b88f19040a2fda171c11d1c6e28dc7f482550dda1d2437b86450a4201949d283a7051e1fdc15787db21820b8a9d2ce37023a28dc32285210c8e056c7f482550dda1d2490a86f7105a52dc1318beb17fa0f6460089d31356273478c89f113de319c628936b011a24fc019882d13221bb43a487a70db61c8438f87df0f8e269ca48840b1a8a2f0442c81a30a7e1dcc4e588a31c1a279271bd55b023a451471b536d9e3227c44d78eeb1e46529492286e7040a1ee45854d6d97362e8c6b68bae9c6f522c9d2882d023a28dcab28f331fe6556c71b830300ca4db41d381ef13d607d49ed536d9dd64db4342849107625564ab3d4a52ad62e7c6b68baaaab33ccc32581551fe60c0c1ec821d00e6559c40a9558aacf006c34b8abd08ae52faab2d48b023a38dc18193a51dd628dc4168065092252b432286472a9e13ac27f83fb02b6055412883a707ca0a241ec936d0d620744ab48f192ad6559c10f8c01102a5592ab5cf1913e226bc77594a5271a527c3735569964e2e7c5d58b51172e1ee460755679dd64db44fb8bf31aca1c2c2fb8b7caacb20842f5956383e2313aab0c3a714db095c536555f80d62162a45d3a5291555763e79486aab74e9438c54bb973e2eac6b68b96a74b0474a5d91452749))) (q (q (ReplayFast.packedGroup 6 0x26bc633939129390e66254822a85c701a42a8811d1bee0b8c9c285c108fe12941cc8d6d003a19340c1815f0126069c94e439980d2199c1cc48678f7231521ccc2e3270a129423f85c1003a37dc08e80690aa2193c032864d0272060c0af8073012602440d3839910ce2f3c5ea823f04fe09ec231886928f6539ca9283b918ee209c5008bdd124e0b9c1c8486785c64e1423f811d07321704326801d00d2060c0af81a700ca1bdc439482d908221a21ccc2e3270a129438f82e3270a11fc2e0811d0c9a0074034818302be069c6fb84a500ca0e645da86f78fea1ada274cbad167a54ac5a843998c9a060c0af81a70aa201cc327839905ba11941b593c4873321a44d2952525f2539a171c06507321d14171447d903e18e47c242e385c6199c03442e3873211f43768df7023a01a42a88065225613a427584a5105a1bdc741915b0cd201cca4d863b05c63e1418288668def193c60d8869073e539c78c89f118ce3514a3f43998dee1bb46fb80690aa20e647339030946f458417b952891132dd49e68b82873301a43338df7023a01a42a88065073201cc0aa818f21d60ea440f8303060a1934a1385230a42096c433c08b26b50e6623e86ed023a01a4032912b09d213ac25283990faa219c2c286370c76363a433c06500d21bb423e912b094a0e64416806d1bee1bdc08e85510c9e22244348867146e4d6c0ad82e301154d6e7da932f802e5192433c39f2892219a895c47d0e3d3a36356846290cf210441e947f158a0f24433447d823a019438795171bee047403485510e22516c25a801d0b8219340c1807322563a3423e512b8dee458417b947c958b2c8c6a28b4c88fb37dc376871128b601a42a8811d096a1704326818300e6526c37b864f00ca21a4895847d0f4e2b14043cb811d76021a562cac517e627dc78c947916e5021e5c08b1d010e2d1a562d32f19de2b145b1532fa7d22e7a932d3a70e1a13245af447d80d2154408e85c10c9a060c039815b08fa193c0329265259e006412682bd051e087c1d88841140e369464e8f192a362eb2967c59b0e7d49963ff82d9278144ae2a8807305ba4b6c23181cf278929267c082f704fa29221ccd49b04aa18ec29082e31f0a0e641d54d8f8c9a0b8c7c28305284d35b638787150979340e13f874c97cf4b6c1d5458d9422557a08ec11d00ca1d142c64ac996062dbc5b68b4526662c6a2c6c0690cce2f9c56480690c661a1432784910b1a120ca1594d129663bacaaf844d14212f9e08e87130dda2b2403486330c621a142a8864f0cc61a5c25a94cb289a557c5098a111b4a319c9678c3d2a392b26034811d0e1e154438a8663097912a61588be6823b01a4333811c88931f3c932433985ea51f208ecdf709521a14034864f09221a64224811d26e6340ca59860116fa2dfc5648b7a823b112419c811c889301a42a8866900e61aa4353811d285637dc254864f00ca124416c88070f4e11246c786990d361a1443494b310b2284463390f310820ec46b64d8f80d2154433480730c6a01946acc2fd1f09112608e942b00d21a9c2a8866900e60b6440382b509521a643548df70d0a193c03286f7094a0a3c2248d5910d244ac5008d8e889301a42a8866900e60474a1582d90d4e201c15a86f7051e12943d384a90d321a149ed83df0892509274dcdc5164537de33180688953047424180690c665344a15411d80d2019408e85510c6a454c31886850cc612ec25a8bdd0e220c141818df701164f42171c30304a20eba034c2e30b8211fc0348644843736145884069a6b6086c171847f090601a4997847f0b82007425493ef1d3550867759420895350ac23f85c1003a1294254809505c23a6e3258e9b02fa1ae2997c5c1265d364e4128d92a8571a5c34d8018a80350c45a653f996e22dfc3018af2a7e32df49e68b6ea7b71bdc2548a37a5b628dc039421b85c6086c9ad869b0e2a1c3c23f85c127b64fc432553db88fe42fa9d2d3a5279b17fc3018ae6a74b2d643068aeaa6d32d745b6860d15dd4d6e171821b0b824b3e2418de084370b8c23f85c10436191295dc91d205946ae697938aa2eb52bc74b94aaa29352846b28bf313ee3c64a694717aa464f3210dc2e308fe170400e821b0e2e192c7f99400a25731445fe944c9ab31a5c34d801905b61a146b6846525ca0d34a268d59195a42263dc80a89ab32cf4a15950f161d1c5e34c82e308fe1704325821b003a3a6c0be848300d201946ac90890e2e13ac35c508980ca0b8c10d847f090601a46ac85c10c96007474d817d00da3fcc69794c50d0a007c2488d6d1f0e0864a5c94a69f0f4fe45a04d6d8d2e118c16d80189ab3007423f85c10c963a6c0be806f094a356434b931e9ab312ac252801d08fe17043258e9b02fa3fcc697869700321284a23944c97fb543442c44a185b6118a10dc2e308fe1704325815504362ff46ac84a11ada1c5a6d8cb1b040a2c0a253c851094e4b3a6b6d14504353566171847f0b82192c0aa936904352ff6254936884371a6410d4be785560a3a524d161074d28de12694fa8437086c171847f090601a43428491146e1c5c251937325123bac9e48a491426557c9cc4a4993621b8c9744a3785c6086c19cc4a50e3d086e171847f0b82192c7f9848300d20ce40aa806504360bdc38e84a100e645841d3824d04f600641cdc5750b06) (ReplayFast.packedGroup 6 0x2c3c5d28bab173e0b8c82587550d8a464c39987350fca09942ad852d08e6221a8a9c0650e02084c8a985c10b76170c9ff808b28cd454e04380650e021c7c109821505ee019494e85e722a6057405483252787033c08493c4a2a70bdc03291530152192c9f49160a2a701940aa864122a601ca1ccc2bd00ca1c04109821505ee021ca038ba517562e7c3aa8399102e170c6cd4399975650644d593c3283226ac17b864f073218ec41e848f140e12fc6d282e2a80f1c7c1098215280e50c62e085bb0b8642c2a03d419280d509e95985eea8330bdc0ae839917d5501e94e86470c8a055403993e98a2e150c021803d09e939765d28bab173e4ab49988beb0806193c72e885aa7b74a7432353d18b824f0e323864502aa145c03947418c9e13fc32242bd810e01ac19082bd0d76205440e86d30976057499883af1f0a0ea4342823f04c20ec415893c3174a2eac3a08b9ea78732b41a68342a66305745f58f85253912ee36986d1103a20541cfc4bb26610af6043871f00ca0af438089eb06420e7c10b8303075e0e9c0aa86350c82113496d91538b3a155a15ec0870642019415e815b0e0227ac2c28303075d0c861908419291d0af68a98087073e085c18189eb074e0ebc0c0844d057a01ca2c8c8f717b50af610b81e513d61c7c3ea8591002e0af422c917ca78316ec95985e6a2fb4a74359459180ca16421cfc9eb051245f45d5839f276b10646dd517d864236ea8a9c0650e013abe6338e608b231644289929d0aad0c86201841907f5021e03280870d9e47ec85d8321262a1a6c36791fb21764c548a986cf23f642ec98a815b085a34749ba4321810e1b3c85d91fb00ca45f4757932b02b606e40db8d1d04564ed46e583210e014ed60dc93758e0216164f58585042d3abe8be80870d9e42ec388806526ea0bdc380821304563abc0dc81b71cf20c8619083409d5f1b3c85d91fb00323aba9c2c371268d4dd636790bb23f6298c5ea87490e9a1e9c320937303720bf41d753738d0a005c00a8aad2a4e25c28bec0870d9e42ec8fd806522fa4cac9b9915385ee1c0410a821322a54be60da92f8a6e71b3c8fd90bb26561c040ad89eb17aa4dcc10b842d1a394dce1448211075a4d6e18289aaa65700547da517d810e1b3c388806522fa1c0410a821305ee1b3c85d91fb20f6454e8a985c10b86022a8a9c15b19d63fa4326851b085a454a97cc18d019d45f604386cf217647ec388806522f941ee00b801920f545f636787011bee45f484052d9a53a3fa28bec9eb0e921d343d38c5508064b648be815b103e0eba8bec9eb22fa4b664f58017042e0a246dd50bb8f9642ea94ec665290147ee29087c90e8d45f60ad858524f9456e6fc83ae810f021c3889424a11310649954087810e1a14388806522564222250c41b094144ae6fb9462a1132d8c5cf8b810f7236be6d78cee9bef16ec6fb4e83a8f6420474189eea09f0f3c8275081aa2620ac9e1835716353a0e628908910b1021e0438e678b7601946fbc6630bcd22a69568701042a084c3eb85171355219e0fd82eb044222a228ec51d00310fee75d8f1913de32746288866873319342a391610153372c1d682b304c1021e043806501521abc2d0859b07f638040aa839900e50fee96d881707f654fc3234939927229425eec87d00e502a60438beb0e2201945ee8bf505ee509438880651b361c5c4f78c510152100c9da4d9ba55a208438085c1042626aa054c7110e2e27dc5f980a906860d2c1b3810d03521aca5fac86908060bf4a12947b1e3227dc5f98bf50153087c6b280a897eb0d0c1a5837902461aca5eecbeb102a205c40c87010c8a191c0aa8bdd042a084c039851713a6269c4d589e5132626645fa952297bb27ac22683a7080621a6a208ebb105627bc64e8c51289a219e9ba885b248a29445658a8f149e09c45d0444d85121002043c6650cd201cc032808725b60fec1ccc41905ba4b6c23182fd137a07247c283a72832094413e839906950fee40a88190e02106410a91fa810f1c44a6380650e2219943348073089a0fec04384d505fa1704244882087f7458417b821522c60cb4380834d0da21b4ca6f839907f6100ca20882b13de3144a41860125b22e121fdc2f70695021e226864f010e219c5038a1310822b141d882fd07f611f47c283a70c7609f443486d1091d219e64e88671e3213245b14869874e09441cc933c87f7100c1fd48679b4a327478c82e31759161614483aa89771b44369803e889b193c40a88190e0208544f58289074e100c2268ba117562ebc4338f18889b100ca2094071e322b144f78c5107f729445958d4516a90b8e6b78b9e80d3170400c815b0c990196034866700c904765878b971b362c9a032c06510d21d142268df700d2154417184bb0b8200749f783fb023a19343348bdc889b37dc034855105c621a46b684bb0b824fbc8be83fb21020474327806509221934334815b00e6526c3ea8585003209343ea93c91dd652cc226806b1372275c384821f057a0afca5187e71729363e3e7887290d301a42a88df705c612ec2e0811d0cd20fec326801d27de21a45eec15f034e1ada434cdf705c604749f795151bee01a42a882e322fa0fec25d866900e6526c00e864f00ca1244254916105ee0e9c13e947c895321a42548bcfa97626965a883c9164d12a6a738f1913e2)) (q (ReplayFast.packedGroup 6 0x4f06367877b251a47ec9e08de6a643022c99053c185ea146c039852324fa4c840a980e7019e0cec194860507d62d1a990c9d3011a0d94a8550818b7603cca134bef82a6191a532c2c9114a1dec38887df127242045d58b63164e2cf417483bf161e1b3c39086db009a421448e8da5170213245f78a65164e2cf417483bf15a6295c42d870d142208bc6338917063650347ee883f02ee14fc89a4bef923a2fbc61450859256284c1c5885b1bbf08fc6ef5081859222943bd87111272532484290810d9e2994990537383da3632993c3bf05d20e2a840cdf721014c8662a804d256d44ae1ab836115c13f261118fc894cb1e9c53248a58e222294a12506f838223fa452c711114a41ba454c5bb0cc645ba452c8a505921c4449c912b14ae2a5c5698b9f16c62cf43dc86c528822e0467789b917e6319c4e28a1510b2383434292f9167a2b4c54b8a57108220fc32787510a7e1d8c772865d16e616ec62e85ef0c8a03ac45452f987820f0c1bf8f411dc944ae388893922554b7e5858b010f7233bc58249398de60192452c2c90e2218644528adb14be2eb45a08baf17462c4c59582e9077e0d5c7dd882b13e2319c65889e3187247cc79685d11cd214fc7df48a58c32229456b8bab167e2e845888b290f720d5c49c882a914b544445292b7963244263028b1c927327dc4f78bf318a224e2452c8a510560d5c842cb010c0a2c12452c61913e227dc4f78c671962245c5f98c5129fe30e48f9853f114a2a9c58587b91273361c49c48a5877e0ba40268f2d06ae294442d885d192230fc7348acb151e22921d0cbf3165e2ce43dc8cef16650b2603387510dea0e8416487851fce1e1c0aa910905fa29b494e8c1d07624adc5d28bad17562c3c8428b50a56f3c644f88c67256e20fc5d752b793ee276c4f88c67107e2c445a98ba7059a1ebc3f3510982aa0bdc8b0939d183b0eb439e8c1c9fdb12ec0c3917c983b45ec325881f0b8216ec1d6825d264d12ee7f48649103e1cf41d644b9830e1ad2164c3a100ce1bd4375875105921c7c25c806f0a9215542a784bb173e2c3c60e836519cd30765d68ba516a20b340529192897745ec17b905b183a51f41d895470d5e1a14aaf8a13142232746339523107e2d4a25cc2f70f4245847c0916300da0a041b38087074e03dc19a85bb1bcd0c86035885a85930e8403386f30ea20c8417e841922121e8429585550a9e4f0425c8a57152e2b4c5d28bad17562e7c5878b2716e62e042d486af0d0a3fb48c98ca5186a284c50882c904420bb46d28c6705c6222c266865d17a112e603386f306420e8417e841922121e842aa93c10a9e1d441bd86af0d0a12ec035955f195a28544ed951306ae2c9425c82310fcd44261ec8281074d3a0e36287349cf32714399432187420c840334bf5942628446d28c6721ee25a6a008bc1262d12ee5d784bb16550c861bd896900d60c843d085550a9e523c75d80a519590c861bd896906420a041468dba92d32eb45d78b1329ee25a441543a180ce1bd437986eb0ef61c443c8878f0f3a05541d08a6da5b621a617e9320874305545fa83a105ee45840548e7914da0eb21d0c68502aa0bf474183a91cf20e84201954510d24acc80b4e8380c2062c4998e8328992fd63fd8bf505ee3e049ce910897eb055494e86471a76205c5fa5267a8862faa8c3c6a117f1454e5b284c917053ebe3058b7680cf019c680c667109118f621692de8c67270c42442bd8cce2142043c305230d019e0328087057a1b3c6808faf0c6639744d385c324ce019c31e93d303724c5272ec5c11cb93ebe7d780670c7a43069e981b926553406367830322ca0974680851b0a421d2410880730fb605549e98d1c9f5f3ebc2e085c313553ebe72e9267135518ce15e86cf010e01947d782f70e020854109871f2862397496c80672996146c319916122ae39e4a21905b264d3ebe15e86cf010e3ebc03394cb0c66148c31e93d30372510c00b80210f5e4dca31ec0672996148c320863d0c66146c68e90c1256d3ebe15e86cf010e01947d791530b82170ca9785210c864be412e8d1d0e924f4c3ed52f98b82170ca978521011a1f6c956c9eb0e91454e0328087057a3ebc3678e5d24ce54bc8a9851b0a42097410887491fd201cc3ed93d321d5499e182815d26622fac326949727a6146c290807325f200528a9c0651cba023c04687db0e92095496c4e5d8a46123c3a38581299534068b2825d03ee14843a482b90fb50af604382bd175a1c7c82d93ce92d32e8c5d487a90d8a45fc52f8adb13e227dc63389c513b62fcc4458e611d3e1cd4813870902f214c493344bb97462ea43d486c522fe297c56d839918ce27144458e611c92415474f873502f214c444f88fd121a3d5c14f8bf31b4a27dc4ec882b0fce0d5c14982ce873327c4415835716250af6043861900d60af41cc86bb09761a14aaf8a13142228546d289c513b6340452b8a97174a2eac5cf92ad05c632943aa80ab0e661cd43f2855b0a5a11cc28581db12d1340634286ef05ee01ac656834d06561b4436994df069a205400844bb85ee01ac25d8e5c910f340442d44bb8dde1b4c368881b05ee12ec1a68ce722c601c4a0c808f01160234a0889d2897701ac41589ef18a2216c201933109750e6615e808700d60dec30c83990d0a557c5098a11142a36944e289db22a6) (ReplayFast.packedGroup 6 0x1cda2c8c24f05ea054c49c85910e621e5c37a8799210254248ae459187320cf419094a117fa1c7c127806b02a624e415e8fd70ce2416c2ce855709fe1642700cb311b0e2d122c8c5910e6f548ca7345918d8a068c30c89f113ee27145f987330e7235bc6b2826b053a076c2b4918d0bf624c41c38aaf0b22091a227c5bb2089093e19e839902a61c7c26d8d2100d64ecc78c946b1e4627dc4f789db17e631448118321049e068c8a482a114e62bf459686c50e0e0b3478085690fce14e44518f3487330cf40a9893900ce1d443c186eb0e621e5c37a879900d6055433983e7089e0bdc8408c851e8a0eb420193dd047e340400b86970c9213fc1cc8b9f14a2326c39b4d0181261a6c700439980d60e6450889c50e6e43a21ccc3210732557a227c15300ce1cc41f38155067a1e0c0358751089e2e7c36282fd075a0ea411f84030e6a294464dc9c91429113e03582fd13ce0ea475d840319350e6634284031cca191a19ec15305931e34680415382a60b2419e8bad0e3e0e642278b851cba0d9ca394e5d8d9e2e1417a893926e62fbc10a8213251a146c0399081067d113e5898baf16822ea45d68a9f14be2b6c59582e906ae0efc7dd905b105651dc4f880dd01ae319c658883f18721dac2e8908d1f350e665898baf16822ea45d1917f07321ea42f982f516aa0d942278c671cc2222c1d8864f1cba0ca2227c7a91372113c9d34e5d8d8a2714399873509fe0e0ca6285a713c5113e4eb89f12a0e08c441543999656113c63383989c43197432d8896867719340c18fe682a70b2419d8b3d17560cf45d28b0f00f62c9c8f58a19111e054c1a6836516a20ee47104153a3d62864447833b067a0b2459e807b164e0bd458790e10d9e2e9449c93731cba2fbc10a8213251a26ac28d85c300e6039c0a98329019e0ec41f5810916a22bd4166840906b610fa8f5d0e10d9e0cec19e82c9167a01ec59382f5174a1ebc49c885b1b0e21642018b510d0a0d949b98e5d17de315410a821306860d0494e89ab102e47aa870c33d06762eac1648b3d00f62c9c17a8b0f0e3e2e945cf87550d8a1ebc2f98b5106ca43845088c67138a222c73087330c9e0ec490284ff0652169ca6250e19702136c5d28b9f0eaa1b143d78ad3152e295caaf885b1ae63834349905b115a2dcc4bc85a9114a26e44eb904b05c61f947ef90e105e2196c91c48a598ce271497c8e608be70ee4983433ba782229417a82c9067a24e438f833b10560d3482d95131c6a4fd42f986cf26e62fbc990821504264f4c943928d26a3524c3a453218d9e39745f78c5504260d0450dc109007d17ce82d84c10f5e20ac2f990e9142628543aa8da513b61f9c1188d648be70c84aaf8a1b0822103c30c905b21d21d548e0918d0bee17cc9a883872451463655f8a8313512fbe17a87010656205436886d3283d286e5bf860120b62dc219dc4db231a0cec5c1905b27d90cee36789ef18a227c463382f512720cec3d38bef1cba1c043a48747042a084c663851b00e6286c04694b501ce4f5250dc7a70d0a1ebc50d4bef8ea21bd43c2919d063e3d8a50dc6cf1cba1c043a48747042a084c663851b253a00849ff8bee86771b3c4f78c5105ea24e442d8d8710b2100c20784110d0a4f8450d87511cba1c0410a8213251a146c29080732642054c2e1833aa7c31a1417a8939169e0d949b986cf05ea397462a870106860d0410a8213102e4a748f58020a31b27bc62889f717e627c403583212abe103c20893e114b62b5c5888ba120961b146b78b830bf646347ef53e193de3144aaf8411081e01ac4fb89db09b64f8481193e9143727c4633905713ee276c81189ef18a220fc41e87e523320f0c29b90e112e625d44518a1b11314fa64f88c6720ae104420789ef18a21dac3aa8a8f149e2df470688a31dca416c8aa865d16dd4f8603589f717e627c45678a53161a2e748258d6f16fe17ec7ef82f113c54f061648b3f114a0cf449c871f15fa136c9e0882b06c22b8c5998bb32787180459853c196761ebc5578a35127218644f889f713de319c4e289db17e6314442d88590d0a4f045998e0d27861d4437a87850fca0c7c78f8b2ca7871b3c72e8701042a084c946929d12de146c2e18bef97de01ca9e0c7af155e540459c82230d8a1d546b7888b0e662f6c8e084730a62252c28553738dea1e148ae51fb8d8e1c1a5d9c5bb176547068cc856913b236946b750cf965e182c5984c559b1a4dcc114949494ab32c463391f3238230a2452c2c9067a1c7c82d941a867b0b2449c88a50d9e1dec19e8bad14aa1c0410a8213251a146c0398a65a1024f3a52acbaf16821dec367893916560ba41df8701175a2c4c595835703f2295219ec8a50ef61b3c164893914ca1c0410a8213251a146c291807321020cf44d585c305f6054c07393c2867b24e453288a50ef61b3c38082150592084c946851b00e6420438895252a26084c36782150ef64a3428d852305ea31541a6835d06c2433c2e186cf0ef64a3428d807301ce054c17a8de7019e0cf408493c115cd433e4e99347131d315636782f5042a1dec109928d0a3601cc291882b13de31448678c5510ba1e9c3428749198e53949ff808d0677191c6f380e7031e033c19d8328a19f0bd4367877b251a146c039852323f6100c204932102a6039c2e180cf1bce4f0419d93e1219d)))) (q (q (q (ReplayFast.packedGroup 6 0x88c01c8083114e24ec4af841320ce4114498437d8d0a18641be84a915ad0df60d18569138a319c01c8bdb114e23dc4af906712620df476cc8cd00ba091c76c50678ad217ec23a84d09fc729440d18569135e3334633822104461ee46ae8fe30876419c840cad705ea0d948e65067834615a44e28221044600e45ed80831efa24ec4988413208b0bc41c38f1108e630127f1c403138a00e418386191fc62ef404e809f15662b5c22382f51b0e1d6c1d89255155d3f8e4e28c6700723df449888cd06fb0dec1be8d5b295523364a588f711993abe41589f118ce26bc3dc8b7515763a5c6a4853b1f5d04960338b090f7203d438e93eb024a0d741b08b4b15de0bd49c48bb313974b942a98064824b1d0465640f580ce3bac3ef80f5107204945658a8f149e2e4c5918b0b216e08141ab8751105601944f889af19621b9c757853d16de125c81f8b4d1396098c79689c31672352e1ee885293970d5c3ba89cb139e227c06e8fe31a960c6281fc20506ae20ac4f889af0dce125c85b853d13ee2fcc63a8a2b13f6223c4f78c5119623c8c3e18111081a40fa088c3571146272c3ba8059256a0bb4088503fa3161dd44e589cf1146227c01783c708813c8e1028357105627c44d786e7092e27dc5f98c7514560d5c41589f717e6412c383870913de31444f88cad10b615a40d18bdb1e223df488f4eaf8cda24cc42880d1230139960d38e5d82fa0742092c0f51a461ee407a80671e461a140928a658b7619b41a441259e3227dc5f98d6513de314452882a10f723c8c6b78569007231d44f889c5196226bc75d8eeb0c324fac666812515562bec58b8b1b17b6412c2048d5d11ee252c7be8931119b2334004850b0e661ce43af8f56824b0a840d18569007235dc0928aa71606228c0418d5d112e23a406e8013044d04966bb82a10ad241c402690b7040a299207ac067024a10ec07a8a9b15ae2e645d08b1128262ca41ab882b195a4d544fb89ef04462fcc6288e651add03d6092843b00ce3bac38e84db1cba171c7578acb17262c8c58590b7040a0d5c3a8876f105601944f889f7135e32c463a8bf3271a28845158b391f5e1e9c2dd85a30cc633847ca8807227e17a40e681cf05b6510c07a4faf905627bc62889f717e632b4383885b17b611ac4aa849e9d5f171c77584db0c321ee4757875b1f5e26e45088d6f10b217dc58290b716393ebe4d78c67138a4e348c28ccd1a92356c608853b04e605e477f895312b2259402f807921a93abe3dc8ac715162c245908357105632b44fb89ef17e631446b7934f1ccb29442b481a3009a33d272ed0e90f723bac9f58bcb142221649e286851a43168c9344bcb8eb626bc63389c5271a46146a48d5b1b620ec439a85cf047e24c4173830f07062c5420c83a687f708148c2412580ce3bac30c83fb1e3227c44fb89af138a2fcc0928ad717322e84a558b531622466ca098b291aca35bca4f837b081635dc85b856914cb2f6c373875d11ee252c2358f570a163012092c0671e3227c46588c67135e3aec77581250b7629945c98b4d16462c2c562938d079208143278491207e0c72532c12500ce1c743dc8f230e831a149ae44a9938a319c6a48741182104960338f1913de31444f88cb118ce26bc75d8bcb0f7204946c3941716962bfc3918b16824b019c78c89f118ce3aec4d78cb117960fec0928c67135e0b9c17e89e321e645d42e78b30824b019c78c89f118ce3aec4d78cb1179627dc5f983fb08063bac38e85a314ca12a46b28d6f043e12fc1a1834b06f2049427a4a65902e29925e5ceeb17262d345918b0b16de2b149c683c9040a176c18e4a659e3227dc5f989f1138a319c30c87b91aca35bc79182a10ad21a140d1918d1a1217ec49881dd14ca193c32284ff18222b1c59082ed1fbd299641e88411a921d84563913d164112a6033871d092212a49b6864f0d0a4daa2c8ca11240a3aba19ecd87059a424c50a424f9aca2e720a9c35d06be2b7a06ac7b91671019e0a98d21049e2eb40a9893916aa0354367878300ce1c045a081f907324b2c59542bd9f5e2d9a06ac24f17462eb40a9893901aa0af4398879914c90af6127833d17521ea45aa8b130b222d0438f84db0d8a2eb454f8adb02a60af41d88fd70a56416c39b89f713f6276c5f9888f1e024d3c6de933f0aba163c2038bca8b23093c5d681531272019c39887970dea1e648408f8116ee03b4aaa40d5849e2d5419e8ba916260b345d6835d0e3e136c5d186c50f522a7c52f8adb02a62cac43289f713f6276c5f9888f1e021f9c6de829f0a7215743a8875900ce0af45a083b1255e0ba4833905b08ea3eec203858f01aa2dda1ccc5911cc9093e0a98939067a0e6412786cf0f061c0472e8ba50f5e2c3c51d8b3d174a1e0c5a882bd1b0e10242c88a19291a2c9a72ec93902a6093c3c186cf0e020cf41cc871f14763972732c21513863faa72ec7830d9e0af482d859113d651dc3a487a7272d164614487830d9e084c7eb851b2519093e0a98d21049e0e6459e833d174a01ac5a884091b0e285450c89db111e16445938b51174a054c49c8b0f059a1f9c3f587510b0e0af41d88fd7087e110c3388557069a0d6c0de851717de2bd41098325026204244d545919de62c3a127c153049e164417a836507da0c9c37a8215138621422c8c5911426327419e871f20b6) (ReplayFast.packedGroup 6 0x27bc628901313ee2fcc5d986bd22ea27c44d78ccd0fbe26a45ba8b6916623c8c7ec8e0d195a21743d38403081a2ef417e889902ca39d403982551f0a19043a549a9905610ec35e89f717e645d44f889af199a27bc628872110ba40fc7ec89f88467019c41589fb111e27dc63a80f50e3a168c5158111046626a48a48b45150a424a8a4c5a3145632b489ec7a721265482870d16105ee3d561d483a702aa3eba119c5a3145608cc89e49a9905627bc628901313ee2fcc5d986bd22ea27c44d78ccd0b4628ac4d48b7516623c8c7ec8cad19a621743d38403081a2ef417e889902ca39d40398f551f0a09540ae8bd513b926a621d86bd105627dc5f9917513e226bc66685a314561c843ef90e11fb227e44d450e19056168c51587df207f10ec4fb8bf317661af48ba89f1135e33344f78c510e42334c42e90e113f327e481f8b28a1c3319c7918a26822303d486a81109a8f351c35a4a2b8efe019451550dd9e822262088c1112a2541163b891e493fb1b544fe41118d0a019c07a871d0b4604448e4882b06c222fc0d086650d5d22fe5a28601277906862d1909324d21adc3e487cb03922a92088c0670e3a168c87086bd0d0a03d44f889f713f626bc63a888f1b5604441838a2b117e06849fa4bb384461f148e749f9880652ac17b9161074e39041d4825504321f5c19649a993f6223c4f889af208908be29f86e28343168c51581a1045d22fe2d1823306ba0d845599269154508ce7b881f905ea08cc18f8ab28467027c04e89a9088906864f88f2313de31444fb8bf323be1af48ba86850c322ecc42d8c910f4e1804856802f21264afc3429093034227c44fb8bf313f6223c4fc88bf04662d1a849c5a31fc61e0443e4fe380e607348be4faf84aa01ca119c9af1fb21af48ba8ccd18ce136c8dc84450882226444b83b912ba3f8c7948931119602c4055800909a21c2c11682330dca046c3a88b3315d63ebc94e807303961aca7d7c2551eaa2f544f24a2b8efe146c33285569353027c04e84030812111c55783b1074e39041d4825502ba4a748ca893e845f27c479189ef18a227dc5f991df135e3f6466685a30d7a1a1426d8619045e26a41ae8361168a49a457449a993de314442d87a719222aec4fb8bf322ea168c5b48693177a22640b28e7512aa2d1443e929d212525564fd888f13e2319c1e691bf108108be55d86bd13ee2fcc8ba89f1135e333442b81a3239e412c383856917b626a40418955099a3f7c2fd893b093e24c462382f1045e28ac2094f2398ce26bc3b790dd245528ae55d89f1135e3f6466689fb111e319c698849f079a311c416822d1121044635e89f717e645d44f889af199a31d465887210fbe44f47d78b2916ea527c1ab8f23216e28ac37387c30a7a125c088869317053ebe35e89f717e645d48a48faea2eb00ec01c870aa29327bc62886191766324426d8601163a447e35e89f1135e3d047ec8ccd13ee2fcc633820513961b9c44c88971136125c4ae8fe31e52447c43f4bb38d7a27bc62889f717e6477c42b81a3239e1c1c01c8bb2a27b2aac1ab90709f5f27bc62889f717e6477c4f889af199a31d46588c67193a168c35e868509b62c6c53f8db115760d5c85b8a2121be1b9c3a88b311f5e1e9c42b8271168a201c43e82bf253a45f411b8fe917d6073c22d821f2259438603393eaa1ab199c8e2509380e6146c2ab508d8c022db25d9c5692159272e1e891b6824b1abc3c0929c81eb019c77580f5024a2e4c874908d16165544415834d06c22bc417a8bb313963f92846c9f1135e42066fb8dab892236ac032506784fa47c2513d1b9144d41168c589e89fc7002c11084d10e153d0624e876f0dc53bee333895086fb193c89f41dd8aca4352092c0f500ce3bac38e84db0c321ee4092837d145a2a9c0ee8859195a284c6d28c9d1ade30145888d2315fe0d7c7f18ade980b216450889c518ce284c4d88dc5230a3a5c6ad8c110a7609cc0bc85631df643520eecaa714d630146918aff03ba0d7c56f8f411fc7548c2dd866d22dd3d063dc89ef18a2361c8a28afc83bb1ee4415935513e227dc4f78bf318a235bc52885690816068c04188a711d2257c113906703ba24c2602c685154e28b43dc8b11180a20ac1a68ed9137235bc2fb8b049db33abc40f84a8980b27c44fb89ef135e319c5f98c51230a3a5c6a48d5b1ade477c52882730a7605e4698437d9dd6136c1be835d06c230146918ae5168e18044548b44980b0d347758ed9180a2b5c17a8eaf137235bc2fb8abe9db30d843dc8859194a284c11789b1230a1b9c57b849117664fd2602c35d0f723bac26d86191e8226e45088d6f14a23b644d68be9181630127a0c3610c3226bc6338ccd1e822bdc45493f49e833a5c7ec8d491ab614ec2ea81791f7d30162b485f71fc60a746028f4108e61344285894b12b93f8e2b4803b0346020c453893b12be104c83384d111b211cc1c387389db335946b7822f0bee46145c14eaf935e319c8e6437d8f720c1c30c882b26aa32b44f889f713de26bc5f98c51199a35bc1be8d231d5e2acc6c39145155d3abe52881a30ad22714110822300721ee45ed88a7208a23dc4af8d8720ce3b64498437d905627bc6288a5113ee2fcc6b789f1135e33344fd888f18ce1ee49aa8221044632b41838fe31d5e16ec1be843b210241160d18569138a)) (q (ReplayFast.packedGroup 6 0x37ec4244dab8166038207acdab01ea019c38e8bad170a4f3c3318f95039e51ca6d5c06701ea2e6c35e8bad26ce27c44d78dab1bee50a286acf29268221e2849cbad0c222d9a81fc21f26a930061818c00a06b001c17781d707160e44203814a91af133446b4fed86060eb27a5c1b91e950ace15983a89f6b0ba46ca4f7d89fe19227aac2db0f96495a6bfc6451afe1922795c66d1a7247144248cab1bf6060477dd34b12653b668eb89f09d6b4b6c20d84629bd726bc6588f2b1261334600d80f6983b36441828820980b24042d48b8097b70ecc1a9843e97a72ccc1748b1c97972c548098b1697730bf420c8a8da5b63d52515c5a1145504963fd8124938735ac44b482d905a005a466c01f0daa4c2a416c7cb29991d060e7846689771b5429189ec89731e0473a8155253a12e425d46378a364592171c18d00e5077e182933124be005208ec81b0c6e526a07ac1df023a1e544e1877d01ea019c8a182e283bf03d40338b970e3a18645d581df01ea1d045d58067023a1fbc3a88b970e3a1e0473a877f105a2cf49208b51253a522a416c165161e1a149ae8bab16e61a1459e8ad314ae424c5a890ed233a3ed4500865b18a22264546474181ea2eac0338b970e3a18640ef80f5175604743a88b0f00ce2e5c3c08e750efe1d0489e8b27229236cc4668b508e83019c5cb8b0f0e82055494e8bb9229220b25dcc2f722c230723a0c68502aa4a747f6411d81ea019c08e874117720b8e59e8b0f172e0b8c6918b5085c72e7c3dc8d87142624744ff82e29773451408e4741a1aa0472171cefb164d047607a8067172e1c7430c8bab023a077e17181df0c321d04171cb9f0f722b4c52b8c0510b2369c17141df96e6019c5cb8bab173e1d6c58781df16a22ee459e8bcb164e50746d94bcb8d0a295c54b8ad3173e1d6c3dc86bd0c320d9476c89b914220b8c9a7904b14a22f6c7be81a312962e047ef82f11cd6240424e81dd138e30425dccb510d0a2c3c5cf87b90d7a0dec5dc8bcb06ca3b625dccb9f15a62a5c4dc8a1105c64d3c52885692239077e0338b9717562e7c3ad87b924a62cf479f81de919b2ee45e041df80ce18641bd8b81172e2e7c3dc8bab21da1af45698a9714ae1a4434985a9119a102c5de88f717a6091c82581df13c626e25e9c75b0e6a4b344e383cd13624372466cb9f0f722e5c35e8ad3152e3344528849d142628446d28901138a35949a7904b119a2ef208ece670239235636b83031d69047646a80670e3a03d481f8bd316e62c9c5d58b970d7a2c3c5c085a91bd6284c4d88fd91e8204726f5c85d1bd6013459e411d964e2e5c35e8ad3152e295c5098a111362378c4808c67023a0bb44e590349bd7168c51592db10b221743d38403100e424c6f58f5505b650ac9ad4bd380ce03d45878b97105b2c9c1028bab16a2269483090ed16e62eac35e8ad3152e295c5c085a9105a1af45e98a1319a63f8a5e9c91d2282378c480831d092e0bb45e9511fa2ca390428d92daa1830c14998503f8d0a2c3c5cb85a3145640fc84987c90f964cac0e486b6a07f2dcc5938bab0d7a2b4c54b8a5716a226948308b810d221a4c2d4903f105b196c7a08bb9105940fe87682050d7a3f8c48e8da52282240418e8bb3092e0bb406e92a69fc7281c1388a278816289a747c91d04e123560328df711a9358e3e184cf0e0d235607a8067172e1c7446a85a31ac61a6c34b932b0f96521a6b1c5a314564b947f1909305ba1f243e5932b0392358a46acb730e422eac35e8b0f15a62a5c52b861916a243b481f8e8f167a4904809923f0ede284c508865d1b4a017c44d896d1702235428785630f861c1a46ac6bd0b5224c417882ef10fe125c26688d4a12f10b4215932a9d1f168c515916121c23a3c34d86972656430412d86d70daa021c4d5503fa07e167c515503f97562dcc34290ed0e422b4c54b8a571d1e2cf420483b91f6a197432d8899151a284c5088da51766425c81f4a8d88122b4c54b8c9110b61f145468bbca1db3f645dc9044a07f26bc48b8fd9113e226447e8bbd033a0e3c925838c9f6b2cf41dc87210d7a2b4c54b8a570c322104a958a07140215b43e289b11e822e0434985a9177a36544a582f105de143c43d8fdf092e2352747d16121c20bdc81f8beb232a3a3c4d585210dae097485d83ad02b63ed281fd29d04aa2f5404383ad135618ec8b24111a56643b207ac0f5022240fc3c087fb1cea4acc88f514982aa0f6c434513da56616ec07985eaa23f1ae40c2907ca07f399c0884fb7813a027c222411181ea43540884ccd802a3eda4d4c55d0e0d22fe28d859f0aad08ce7eb88508223019c9f581112a25068632e90588223044403380f50e3a168c5158233069a0d741ab83611352068434d8697117d26a65a28b1b15d24b940e78f9508ce0b7494e48bfaa4218049e28b1d260a073c21092e508c106862d18a2b034227bc6288859117e1e9c8498b44917f168c515913d10b106862d18a2b034222fa119c0f500ce1c742d18a2b0d7a044426d882b13e227dc4f789af17e63144666917504661a6c34b903f135232b4669885d223e1e9c5ba8b451e463f648a481651dca2cc40aa8a6ca29339d45ee511f905627dc5f986bd22ea27bc6288cad19a621743d384030c022d1c98282db24ae118c5c1911f25ca2c7281fcabb13f3180455f49a99056) (ReplayFast.packedGroup 6 0x191c3228159029e146c4d5807304223b9a19dc067024a0714a0d893917564e5c3e887d326560cec5b987a7167a2d441dc86cf174a2b4c54b8a570c9e21045038a09140224746d289db235a2e042d48b0f203a17cc8258b270ed60d3c1748f4f062e365444d80d7145d0cee367833b104e4cb44104f7d85d2204c46c89131392367c74e81391ef928ce06e8a32a88724ac1c65441884e10a49955307904e4ce49838874a85b20544364dcd858a1ecc6e654298f32084438053db9b0a2c5a9c5cb45162e36a457247378e622144380828907ed071603381250e6e07149b3c66711f64d141a488170b8635e44388d2f26ce48721a4c66706914d9e2be8648a67b209c21a8874a357133c6de517d830201ca6f4c73b109123ee33390d1069114ee21f84410526064c47d422f8a7608ba466c6bd16411cde0928067038a1c7c26d8737174e296c54d8ad7167e2c445d087a90d8a306c5a9835d059a20ac4fb89fb13b62fcc4478f010fce36f49a785390eb215742c7897312ea228c44c840702e11cdea0d81250e3e071403393671bd2306c82d88cd0b86170440f8817268a1cdc4f88c671c1e193c8be921d297e51b41b3810ca2fb170c40f857d2806192410991aa919b416c9a282f5203a1cdc36889f118ce383c466864f0afa4e2c9dc85269bd34d9ca0d8125038a24e4033917d18363aec78c8de913e2206c6338a5524ee497a6f4d3451e3227c4633942d24be193c3a886450c8e15f490e9215104e4cf4410870105fe37a40368216a67b207436886d326794d9e9b38066a2fb2cec57e8b39162a306c3d48755222e2cb269dc5810afa123c0474bd58cc634ea0e2c067104e019c9cb87d328361b3c092871f1f3e50a449c932f17aa07147f3873b0cd251020e2c5c10b86022c3e986cf0e02331c108874d0a3601cc0e2917c97ab1b3c410927d0f0e3b9c13e8bd526594cbe00c8015265d4e5e033941b27b624e404893970f0e49f440b9338a7b7019ca0d86cf024a1c7c7cf89392886205c9ed8fe70f0e19a4323817d22f94f6e36787010e8e1d249cb851b0a4609f4a1393daa88721b40334f9f8fa214844f6929d1f3d3a263e88e88a4fb4a7493e8644a883053c324543183961ac2a14d05b0e3d233640d881d0dde1934322928f0c9e21041d8832d28590cee2dd833b0f0e3b9c13e8bd48677148c8ca833b11994e5e3679396a84f5334a4c808ca83f084c0454e9d8d8a3a724f6c52113d950767f393a6a837049438c5407904e306c43882bb264a10dca035295904e21c415d9294a8330ecc7dd54118a4229a2a05cbdf04fe0ff2a03d28b242241748ce53eda81620f442092330eca0ee45a7505d802a005c82e89889ccf1e6c73344eb8cc631749ee81a709d54f7633190469f3f165c0498eb9a7263e7c6bf412580ce1a6409280671d724f729f4c7cf084e21ca9eec82721624f4e43893c1886e4caa858c827086a21c275cc067104e461a092c0670d32049497980669aeb10cc860808a824b019c34c8067024a545a499c1a702fa51c23c8c66318ba24cc35a8717834e4a3a092c067024a24e49e993c10e2e10a421387910b82170c7a190b08f231e4435786450b42166c75c4791a53a19a4332879105ba31fc6ba471792724f4c388871713ee2fcc4138437086a4f729f0c51300e54f768c3886d260a005400b80190f4e26646778992a7ab2ab41df928aa7a71f1c3bd93a6a78304949dec9391bed4e2e40d86ef2716191a94dc2f5253534ee69d893303624a3a9d3c6cf27a64e5e3a48cc70e014e362a985e6a33714848cd46338f8e1df4319886ca6db1094a8c4125824a019c34c936baa2e209c21b8435230e4caa9b3c82710d94c1e21a932a824b019c0928699260e518c9adc5a32a294d063028b5ca663100c439532186ae2882092c067024a4c2e34c92f2a60f019c34c935d0e394be600b801913114bce2179516a57f209c979412580ce049434c8667257d2fe64138bf8a5972d5c5ac8b190b523ed2961cb691afa2d5a6bad471003235d295fd2bf102e0d2295fc86d0fde212275cc51d0a4d049609280670d323ae495f92c30c9e4b2c95ac827230e4ad2965d0f3140e327439b52c38b46550a95fd4631d73019c34c85bb0cc631749ae8645209217bc94781b1034e3ae443952b5904e21b443887cf252b10dc90c45db8bb61b9a942c1cd0d6922fe21888d50119049645f80670d320492911c8272445497ea0b883ea4af16ec323928f0bdd122624484d48c674a1431948bfa4be1c7403280670f8e4a5445f807324ae4a9e34c886ca4af205c34c85a324ae1ad294ad25f25394a1e3a4881d075d4a1603687c7102a4a5413f884aa4bf019c38e87c70d32168c4368807102a29f24fec5c113f9495e0be8646a39f2fcc4ed87b3239e0a543f34a3381ae28ca282cb41076614124a4c94914a149563c4867317c22132043c255010d45b633892d310953bb67688eec88eb0574047429b8f5e1af45938a9714ae2cf420482e91b0e284c5088da51202245c65f8cc508ea17241c580bb03b60a6c441916ca49719c4424523981de41f2902cb1b23e3180458e51eb8f1221428f2c40907660ba484251b7a50a29128cdc9ed022113ae35884eb1bed03d612e81f680cf03d40338718a3032e9c5a992c3167d45260c28187065144f65bf84dd1705447627f8556a1bb))) (q (q (ReplayFast.packedGroup 6 0x417600c905c949301c452454878bca53729fec1b927f951b62e0946ca9070bfcaa2534f8d8a4d3a53ac2e914e922fe3e988be90cf1b2443354818f2a21f2649c2e919253ac634f8eb0978b0bd45e24ea98dae3aa2a14c6d3285123ee34c88fa83bb14bc0ee4acd90522b3297dc2f925f549fe04a927e9c1311fc7044061851a0182a3fc09d013e111a112c7b3044a1c22a3ec7b1177951ee05794e8a8f33bac49854718a921e7a9edd0e727b5519e9968b30a80f0c5c7da8918a7b7366c3c68d0ca7a72d1c2ff8b429abf16d46af4de78d9e379a8afc21322bd4ea61ba8836a747180c5704fc79f8e2dda72ec6b51cba1922804c6cf0ef61bec37e945b2011486e204921aa72f278c508537d8d8a40929b8d4d1198e1d3290dc3b905d2486a9a4c491097e161c2795337838a20ba996cb332613180c57152cb838a3bba280cfdd0a020e3294acb470c062b9290dc35101b640ee81d8270a42f16a4896d0131c273b44508417f85ea170c2e0912d272e384a07bc0c102fe03da8d8c82519b5411e41291b09fe72d0c3068ae49ef30d5457c4f7389d62c727aecb210ea62c8a71cd3db15f535fe1b491f4838b07149e986671af221241468ad107ee30ce0c386b295a335e43338f5d18b62ffc2a794fd1afd24e63a98c328bb72e8c1ccc7531b0a3c9c61143739dca216a0e2c373127237dc2ed81c506e61c4c7b993d31272208c76e8399167e2e9c5ba8b6517062ca47f982e91c710e6660d882310da1e9c3a2840327f2411c90b839915fa2cb499b8b38873333f4174839915a22c045828f7916150e66174921b0b5238e45a18b5f0d8a0e6290dcb47266e2df271cc5a90c0613249148af099fb38e467e5217962a2bec5919309162d411e411886d0e8a10dc60482bb0fa227f498293bb26e13fce43687d125293e2e04c801527513dce1b989391bee176c9e981c51ee60dca7bcc6c518c93dce3899477284613ac7c387131ba701eca2644eb8bfe2c621b9c37309d60dcc2dd86631bee411c8248ff286e70dcc0e2882327a6176c60d8745080621b46e98f73167e2e645888b2916a64a5485087d127913dce3d38f73172a2cdc5848b21169617cc7798a9112863de463394069ee74cb47b987651f162bf4596906b16293e2e90b85a9282e1d9435e925f1c56281c4d88da51202323438482e9045a2bea7b9c6bd16764e8c5868b25169e0ba490d4dd3a8ae10dc21a8dd3172a2db459b8b5d16422dec26482e90b5248a45c987d1264a4eec00a89889ba71e9c6e98f8b0eca4b2c7b94f8b8d7a2cec5bf93a316c22c946be82e91f15374e6e98b70a42f2c741749216a65b2dc4a988b30a5971d9435e925f140e28044d88de52595494689e84dd26922d849be9250a46328044214da39b462d721b9c5db27a64cb4a33944f184a0dcc9188b9aa8cf51ac5d452f9a5f22e6a1b9c4dd06e5517e5d387af175d48b65ca87af17352fbe9168b208ddf01ac3d48ba28dd71bbc3758beea81f005ca0754518d5e511e2b8854305c150de3038af0a85b30bc63c821f080651a414f520185f248029e3c03f185d4be65bb8b6709364f1a7b9cb33247a2cba6e9c76516622d149618dd323393b4e03780710a36199493e8d7e8adf15bc41e4cfd960617cc5a24c258e2e2d023c8c01525f11c5e7b98b3a8bb71c5c0e2879119fa176c38a944c8bb71c5c2ed8b75038a1c3c5cc86bd0e2a2d9459f8b830b5232dc594949f05d230922edc7170bb53a3e3038ade8bb7071438a870f0bb62d745b68da38bfe2dea2edc1c50e2a176c9e9942f0d7a1c546d18b0116864b2c7698b189b473a3ca0b86bd0bfe2c145a38b1d069e0ba46d14e8f947e2aec53f8b0316362d144ff834f08123a3a9e9ccb70389176e0e28715285e1af40e2871527a650b45808b5725962c644d68a0112320ba41df82051872176c18d542d8d7a50b4a0d8b0516d22bac58e82e9077e0d546d14c259b2a26b4612542d86da1c5405181cf026a04dc35981090cd203eaa0dc5ff286d4f4e4128cb2a72f07940204f878bfe2cba568cad116091e463c885bb0cc61abc2f387fb00c91e460e2870f265a1e4438a939728aa3e1c5af8b6716862cbc9e98b5c9f0f4e5c7758f8717362dec925938f295e16a426489b9194e24c27c3d39728a21d6c7c38b47170a2ccc99a92529f0f126c74b89ad184e13246b78f86a72f2dd45a28b3116de2db45bb913b272d4f4e95a93978eb6494a9c8c49b27211c5e2dd866318ba1acc38b85eaa66b2e143dc8b7ca65b30f40e252b596be1ee45b3524b9dd22e6a89dcb6f0f722dda80ed305002e005400c89930bfe27723c8c1c5104621b43f780650f220714411886d0f9e1e9c8c38ecd0e1e1c5495a843727764c949828015132626244cc89dd09921d6c9284f9f85060a242314f798fa250b47cf4d9b8f2e492a3c8cbd50fea1e425eacbd510e50cee3318644838b0714092833b1b36019c60d8f789b37019c092833b26cd28be174922887330ba4779888f10250ceea0d8939038a019c367833b0f063a24380839913d61d243e9882727a50ceea0d86cf127204940e2806717560cec40b881f0b82170c4d58a2f0f4e1f443e9932b22762c3c59e8ba516a217cc21b87510e02366c0f28343266a0d2a517c33b21a2019a19dc33b1836019a19dd41b1272071403393970fa21f4c995833b232a) (ReplayFast.packedGroup 6 0x284c508891d18ce14022d7c6671d6114061e48bc12372351482a853f2915042638b8c4281f71a6434b869b0a020c1c35e86c50b5e184c084807b060e03ec6d1870f2012152a084c307021201ea309c6bd17363224a2645018d321a5c18385010cce35e4424828d1c320fdc0c386130d7a1b1450f931e8c27184c8e28eea943f287c7ca807a943f2e6c3c18ba28a03186434286990a020c1c35e86c5143e374c621cda30e1e4024a294a618bfe2d7a50fc6bd0c321a1434c85010d2e1a6c50f807b170a2e6c9068fc6943f1b1435e86bb060e1c5441b8a61143e310c3a8877b174249045a64c438e2a168c68a880b0dfa005c1418216943f1af45cc8b4b158e2a2c525921b143d298698a8b9b17461c5e3bd8d148b5b0a6c34c86850b5a2ccc61e8b4116620c1c38b86671092213414683f7030e3e1c3a88b411f2a1ae459d85871b9d1c5e7c38b3f18861c5c3898a6098871c54530c83706de4c222d6c29b0d321a5c34285ad187a199c424884d051a0ec41838e1907ee061c530931f0ea2310c03d8dec9887310c1748d95135a246476e82e91dde1c4c9048db315a22bfa621cb4516ee2dc420487af10c62864447901516052986333884d060e212414683f7030e1d4417486130efa29847ca8c43170a2d1c5ac8b7b266a102424d88632842284a621c5a9126228442ff8b4316ce4ad442f4a61968a2db48508b028b5b0a6c34c86970d361a1461e85ac821303ec38a85a300963eaa07dc1cf06ee428c0518137026a042404c80fb05b6108453045af9efa51dc16d85af2876073c1bb934c8b5f1c5462145ad85d218642808ddf157e2e145218a83168e2e0c91f84090766196c32e90131426284448e890118ce245c2d785ad0ba23f741c5831b1136075c43f4ddf8b520ba41838ddf077e36544988a01123228442ff925f29ea1d4490b8d151c262ea45aa876518c22e6c9068af89a2b1c542d18d14a43f0abc40552179686404c5b3520996963184577450185d22d1455d8a3f16ee2dd41d9923f08124904809853f1422319c48b8500998f331c3a450e59b662c32697c427243d033632580cd1a5d428e1bb90e49efb005400c8f7c9c27384ca5a5085802a006400b89929efb005c4ee4e898f522dba6efcb531706485c5d74ad187660ba463089ff15bd26ae14288068c271c3c9ed429ba596071414d861313561af45cb86c5173e1aec18393d7278a073c3598669253a3f9c74494411f3e1bf24d5c6bd172e1b145cf8b8116e60c1c3018af51a424022309c29b259626ac5cb8d33259626ac5cb829b167a0ba45c08b730b522eac1df8d9510262404500891912262b446ef86cf18362eb441f87510c25377e183931095a34b2c5b98b3d05d22e042d488131226365448c8a01120226ac5cb81c515a21b3c3bd9363175a184e5098b3d077e0ba454b8ad314ae0c1c30c883f281a272c70690850cb63b947ed841104ea09ac461861295a34b2c5b98b3d05d22e042d48901142636545008a9715a6295c5cf8ad1175a0efc41f89cb14a238343b187611dc92b46965936a93570a6c9658b3d15a226aa5f1c9c911b12b465688be293570ba45c08b730b522eac1df8d95135a28044d58ba50eca1b8c2ea884293572dcc5c085ff26b62d8a14dd2cb1356199c14d86bd0d8a3df45cb429b9356199c9658b51167a0ba45c08b730b520a6c5cb82c91bbe3df65cf8eb18f0621226efcba5167a1c843d4936712022eb45098d86853726ac33392cb16a22e045b985a91bbe3ac45cf829b175a23ec3e987d126564f140e386b285372e9459e83b3060e016c14d4eb1974a199c59e87210ea64d9c7be84091759377e33385ff227e2d8a4d5d2cb25de1b145cf86bd172e1b2436386bb167a2eac5a88b8116e616a40e293c51bbe2e9475889ab02ca037432e91b91fce281c4be891d0bba48247c84eb185d2415c503891d291926ae5d28bab07660ba454b8ad314ae26ac5d687af24a6361c3b58a13123a522a4d5cb9f172e2eac1d982e9152e295c4d5865b1a8a281c500891d124e428c47c94e902723ac48f285211d1219243348fe6a3cb4c1c3e9932aa147237c9d3887e93572e7c5d583b305d22a5c5698a572916225c48c891d11ea21e44938a0729d202ac41f8c7702721d443278e89232a26ac9838eb12a6d377e96592ef0d8a2e7c35e8b970d921b1c35d8bab167a2d441d982e916e62a5c5698a57038a1dec9b1948f175a479448e8ddf0cb61974a454ddf881254ac6ef90a2a91f1dec9658b3d038a4d8c5d691e5123a0ba4a46cf05161d522e44b889b10f2237c9d3c0d7062e0c6c1a7820aa6c71dec3e3887310021d1c9d385a328b54bbe9658b3d17562d441d982e917022dcc2d48d951402246463b85d7062e0d3c58752e7880e367a95ec7af1dd945563b48207184516463aa8590a29b415c8aa433d8f560cf2851c30721450e563c1839482c7006c0b14e5381324bba69ac35d22991bae37686ea908f211c7294a9587d62a525e2c5ab25cd1bbe3ef86ee956b0f845e24951956a386c4a84d339a6634d462d4bd7903a2f5a78fc0a11e3d018e00c806283bf05740ef5139813e44e2851c2e92145058e95e8162a5df3d249b152a5904e4a92026c855009902a617b80a8a00300648004847908e4bba955c07125552a560368a949e8b0bdc7a2405b860e016a112c6c90449)) (q (ReplayFast.packedGroup 6 0x264c6ba811d25f201ac9e484eb28aa3cec6f081f5080610ac4f2885b06d2284463393fb107a0ec432781eb0c8a147436c41f59bc2264c08e8c1d1aea4be417e84eb28aa2fd4a0a81f503e2329e1d7834b22da3ac25fac06b279212343228a378c9e20f45038da524a24e3a4c9c2fd1aea047427594551a2a0ce440d85c3282a09744c98403257a1484a97874f0ea21e9c5f787a1146d2fbe5c28b67247a2e6a51bc85b142628444d88c6717de2f0430949938b86505440d8d1d1c820554321952f242e1e861b4817f0e36411a19cc2fd1a2a3fe4a0a815d2182193429092bc823b04743d0840306724a7433282fd146e206c2e085c30c72264c1288211075a01848184a378f42100c19c86650c9e35d408e91ff1bc21aec36883a502ba193427f8a3717ea0c845c28b6717522e8c5d7917f1d3e418c7084bf5942628446d28c67280243dc6a29316946f0da480490f88f430ce425ad29d218211f41cf4339823a329c25a8d7517d6100c4c985c109aa207c40d87d50c7a1e840aa8643072e1cfc2c9807304220ce4818875113ca2d54aa38baf07922caa4f2c06b17ea216a3d0cbeb1aea1924a2d85710a261e84036825104220eb48188a37242d1e8603987a10e021ac40f381870759264e2e085a71332264c01089e5134e1bbc85144b5994e04743ea8f3b007f170426a881f17d63fa40aa8643007e464439f859300e612d41288211074e0a348a55191903e52fc9ca916d86de449201fc5c1280600fa7f4c81f17d619247c283af2a92095c0f680171b463ac42b8810d02461ac2653cbeb023a28768ff8de1073e1b4420183a59332264c4f2943f134d0e7e8ff82fd1bc21b441cf411d8d9e0e94334929d1fce0474a4d8255292e47fc290863b0a464a1c860808d0fb50e963678beb232a0e9450e81550c863f9ca974a1d874a46545f586cf1e7635d43248521006524fe01784408067207c7f484030c7a10ac50e916d1326008401989dd13ca27344e9893f134e01043d78aad09920d341b783c904e2329c66692bb131d3fa668e803f807e4e521d2d19517d61b3c9bb86471fd247fc67583a50f0e46429e3c6ff05161bea79dcd751887056c04882fd085a368c1d78f8521820ea4085929d27a23cec0458c4303da34046c9806f080135d63338d791aea4b4c9d4c54f0d5d46a69e491a917294e9e5d487651735496e5958b2924b62c829d1c06f00da1e9247fca4f151e2b2c47f536394962a2c56388fe908f211c90551ff8da647fa159c2b307594d6e4058801055e0b7a99ac75b16453fe61818ff8a61312fc9774c7998f230ba65dc71b106931e665d8c789aff2e845948b53174e4ccc58845db96aa2e6c5d48b1317461bbc99985db165607e46bf5307994a2d32977d4691add4b863a98d849ebb3d7459252bd885610b4800525f8512087262ac25d18aa45943a48eb10a420aec3ed52258516087290bc28d0801407e92a8d74808300fc02083469b5b407c42046378c6e36b28fdc1551fcd36b636787850a3636b4a0194ca8c6f1e1431b51a996962c245cc953d1725086e5a9821b174d45b641290071a2a01049e34db58f1e36d28a8c06f00da1e82896c06d042a306287cc2f722c2458c194821501ee02a2851c4c9194e3b0a805c755059a464a804c3751f8d36b636787850a365344a658dad290a45ac326815d2a5d3f1e17b916122c60ca410a80ed00e53e1e38080650df937ce7a4809905fa37ca797cf8504c13ac641282fd068538e626691fa9c5b1c3c2d74e138d46377e21988709b37366c9694dd39e5e36ca6c8cd91200d35d68b6884880d310cc03448bf917e0c140ae90f880d3056c68e80910d4635d42918068917f1f4c12d88bf0daa148c3a74dcf897e13ca6d1c82505fa48941a54d2390ba216420187a711a9345636a91a89887148c12e808a943f44f45bd44eba9aa2dda066cc3d09d62c5459880cd166617fc59787130c064ea457140cda5961a645988697019a2ccc59f8c251f0e1c542d1883722a23eaa275ccb709d50336333884d1fae2ffc52292cb0d3620941b48edd02fe0332309d3d9169513ae58e84eb163617fc58c920d274513ae58b92cb0d322cac2048b1b0d361a5c5568685164213ac5948667109235e43a88e19051a01cc0c3861310c648f450a8b1913b63e5438bce391649184e5959249238a3e0a275cb17248213743a88b251a2a13aa2d7c6cf201516b638788368a03208c970429b843e364a084c29b01f62dcc59e869b0d2e1a649958bad00ce042428086bd0d8a2e5c5cf807b05b61dec3e588028a031a645d6806705d22e042d48a9715a61a1430c8ed1180a36544dc8a11138e281c4d685011a662e5c6918ba50f5e33146b18863099a3f6c4a585ad14762e7a2d6d1671aba142a280c699175a1a6c34b932b0b521a145d58501257a2e92280c3bf0b523b442ff8b63142226e454b8ad314ae0b6c2d18e2d10161e9c3e5875110c62e7c42187350cb619741208d631dc9042607d829b0d322cf45b98b810b521a1408486bd0d8a1b1c3648b97173e16bc5d68b5108120ecc1748a9715a6295c5d59241247e404c29f865d1426284448e8c67122e3f74a454109975a44b45a840fb85361a1434d86970d3216b440780fb25161af436286c70d9230f459b8b390b5e2cfc5a08b31155e28d45398307165a042459d87af10b2) (q (ReplayFast.packedGroup 6 0x4a9c3e883388c73208c34c9336889f41243a590490de21d3a19dc8230b76113c350886d0afa0cea31ac6f100c9113e2dd86631bee1a646fe8644801f003c2274631a5fe283a2edc09101160c142b945939b8e21622b9cf2f075d11f623e8b708a972ea46c28b1289af09543c0874889ab01bc74844bd8d7e1eac25a44b984a20eb2159cb551e122c4a0efc2b303bd12d63998c9b10b512263068af888fb1eac5b744338f1621421cfc375184100b60168699259610bc3a24339886610c46f940cda5b61182016c829019a30f401640fb8c6e2bda016c02d01f60cc638a8eee81f732dc07d8403005a2094216842b1dba11f424490010d2e0cc41cf85da866310b4215900105fa20942018d150672148425a881b0b86500c198952f04ba48940fb4489805a3b7423e804b01f610ac216882508061c4c4fa8331097212f426a8ba916aa2cac589917f0911135602583211422319c26b883d0c9e499c26a86970b2e13ec35885791cca192226ac01909a9135e26b875527f1135e2a58b6e897b2ebc5d092190b2e4c2427d44b985fa1b3c6758d15200e136425c84bd0ea21e1c94e84d709aa4c5226bc6970a42164a26acaad002e4844666908b004112f636786fd2a5e27ac9a844b98d9e48644e6852104ba07dc37c916489131bbc88b439fa79201ac244839e896b209419c85211036500c60b8c550f4e1d441cf848917522d545cd8b2b1ba62c4a244c85b1422285463389db107e4f9c9ec83c90e2d0e7e5cc8ba716a62ca46e98b1081f71224016882501f6024476e847d096a176c035839f1b2204321cfc4b52792024404a82fd104a51b41a58de1043e0ac41d383b1073e46a225ac091012a0bf4412825b1a2a0ebc0ae91911ff2023223ec667109a0f9c969859d1e150e7e5eb8d7e81f70bf44128edd01f60e7c80086970b2e43040868da306960554732822b03de100435881f108fa378207dcd75203e1a5c34d942b01f6005c3a14489991200b21d2c5970d610e7e34d8c42805b20a40668c3d005900ce0e686b8805b32dc0168033056a0aec15c8488806700b4215803285af0ec40face4d10b900ce16b802d012a135c01981f51dde0e7c0fa8685005a024404a882505fa3b7407d8c1d15420d2c10f83a526f112a640c881504b6335a1cfc25b145612a46b6928702ba0e7a254c77f1cea12f40aa9353073d122641282fd194d0b6689283ae85af00b421582d7005a025426b803303ea430416c93ef073e00cc8a281f5218200b40488095104a0bf476e8889021a51b41a58de1043e0ac411486d9091a0e9c32283b10c9e51342448841140e3694254938f22764b0a254c9b11b4a4e449c7448996b24ad45af8b5d24ca12a44dc42d98d5e4a7412682d9100e01846dd42d7805a0b5c019439f91aa27f404642d78122451441282fd1dba10ac860810d06960ac415583a7075e200c0aa9216805b32dc0199145073e3bbc24487f51dba310c16b857d1cba19a40164489806607d41cf914505fa3b7462182d70b3612d440382df050a01b413d8488896b166c8a28c431dba0bf425c8573096a485c244c1d1075a1ac431d8639259e12246f044b59cde300c00f801709aa4b3a1cfc6970d364072199c2df04f60a141d342d7a60a4f347be41f5806604763878eee81f744bca364033905200cc066c0fb0199021e59b8b411676137459f4033987a00ca01fc2d71d6900ce01f8697006618d4333929d010e0bf495e8f84810f00cc94e803f0cd218d4318808681fb1b3c12a8fe70e99021e41282fd1dba32dc4198ceb1f0a03f419980cf143900ce043803f0d0a0bf4019944d073e13ac9e48a1f28aa557c08e8a1314220da44d88da518ce07d48e6938e873f00cc01f884d10923b74969854922f62a84342944d05fa209434d8697073e192c1cb834b043e0e9665293f080670bf44128087007e1a5c68a901f257a00cc5fb86d71c6d021e412808683eb29845b7411daabe284c5088da518ce25a2043cedd023a00fc34d8697010e07d41cfc5c10b8644bca3684030c7a0e920fac03f0d2e047476e808705fa20843688a1d22f6149c2a1806f1e1504766cd884c810f1b3c019c03f0d361a5c17e8de1200e345431f8032807f35d4043803f09d64f2497c945500d628dc6ba803f09d6021c97c811d1a864f3450f403f904a047420c84b5023a106408e80870faa00fa0f5d0630e6500fe5f582fd06da0e7c01f8eb11906170404581ed26b1021e08e8d7503ea190c27594550c9e199494e92db010e1cfc20e841b20021e8440d86d703d51e8620184eb292e50443a887a7110e2fba39fd29d010e390423e81ea8c8735d40fa84eb28aa04745f59195282a1b5c321841d08364004290952f182e1d443d3857717de1ad40e786370c06287a321cbeb232a50541818a8d2752447a31bcaf309ba2bba0fac11d0c6e07d42c9852124b9164e8ca8beb0d9e54bc8fd864883eb18dc3678669253a3f9c12a9497293618ec5f3411d904a04720f5d4150daa148c8ca8665097a29a44fe8d3b09ad04766ba811d09d6515479d89930faa4f2497c81eb0b82170ca0a81f508061e844f241f58b86164c321863903e9164e17e83af04ae07b46d18e311d6107d62e084d50b86206c03582fd0c9205548c8873f0b0e164c0398251074e0ec414493fb1802281c504821f1b4a276c3f2824e83d7) (ReplayFast.packedGroup 6 0x11d412f886c80d304940d8869900d2071401884c10f8e21b4868881509764a74aa0864702fa1aca25dc78114fa200a1a4c287051a118a0d8c12503620d221cbc2150df90d269118d7483630d240348c1d0d320714018882724461a8ca9288711efa005c0d882e705d22f341a6839686931a64319834918aa21c445f85f5097628ec90844bb8d32199c8db834918aa21c420184bb117e4a2c5568865076627ec447933f199922fe33388fb1bd24efa25dd2552526214a23ac5210fa21a6460b940325b2193425d84748beb0064a074397905627c4633919d0ea21d943009305163a17d45bd41b1917e1a640d88827072e0d4c1af8601260a2c745e38aea872f22fc1dc86990362209c3908619105627c44fd8c671962245c447919d20ae46e4a3f87510eca50240c8860114862dec5ea86cf118223d41cb8b1d1f760c5406b9035029653a245fc6990362209c0188f7d086e22fc1a9835f163607ac57448bf80622aec51f88270c3220ac4f88c67196231dc8ce90570a7e1d443b28fbf16da39a43678397163517d636783979bce17042e1941f0df906c63e9933c80d300c445f8069265d049634c812503624dac5d241b1824a2e7c0d887df072e2eac3aa87a90d32306c9798b51167a467450489db1b0a2c3a1cbc699072e4d9a0b3c19302ce3fc22f9c5871bdd06c60928c430d464caa092cd3b0d32306c6b685f526162ccc0d88b47024a2dfc96887550be62c122fad36d26161a646b68559036200c430c882710da461c3d38d790c9e383c5038a091402282c6d289c9111e18043628a3f157629fc5988b450bea2dc26bcc5770afa024c34c8eb89aeb1a6460d86a3242135b60188c430d464cba69dc03121d1049634c81250b36461c3e688011012205c143929d0d6a1914323817d27c134063b08763113533f611f8e829333006400a80171331331e57f836115c92a362c787e48beb0a7c6de8e390bea2a32653c76b21b1326e78f8dee836330740d8834918861a640188c9b26ce42d49974c9b8cce23ec1cb91430fb10e5e34c834910e2199c47d857d27260e5c6bc41b18d320d24438866703624efc5ff8d0098ab1a6447d8349057621c2621c699216130863028b2e983b00c49fa4c038b1e0b3c48789788693205c34c834897eb505c58a4bef93e227dc7bb8c6717e646ac78f46a3904e1a8c7024bd78f9e29824f6ccfd16e927969ce952884bf148440a881713da1d3c4f2801b04bd2f5682b8e2122992f3e0a58390979b209c21b9325002a01025e3c43703d52a366ca82f105de410c17882ef10f60034472896d1aaa090c1c1933f044d09f613e826083d70bd408581ea94f318045414a6996c6126c5cb43b5876a2262532c45f08ca4b6c972828d030e0ffa530c827259128de5968fb5162d28ae5e6858e931f21344c7884882232da45b88e1116ad00c608880310d324d724e9c27b0e9524ce231812908bd1e465e78baa82bf2aac8388aa680631a6462e8031018241f2018c9330b761a6433186450a36317401885eb034e4a3c21790e0806324cc34c8c5d0222416c53285bb0cc62f1c8ca815f00621e4434c866318ba069e0d386b28f232ab43c8932b2432005c82e86bd216e25c20afc0910fa6057c04686d713a5287603092a893fb330c5cc49e58126148491a415f812222fc0af49d380de01b453487a50a46533a499c1110b76198c34c86451bee37f42cb86ae8bd3165c2bc86b1024e13d20acd345036221d20a7c213229504864e28e82822304842f487c702b2044434c80310b76198c62e8ed3178e46540a7886d17aa4cac40a94ad0ef6509a2f4c699024216ec0ac8ed30cc62f1c1708c5d1eb6048434c85bb0cc62f1c018811123c905660888121006222fc2f480692655044634c8121006216ec3318c5d178e4654322851b02b21f1c092814f10da205408889fd0ef6509c499411189ae04420acc9e502421a64331919518ba16ec50e81c5145649f40ac878713a6022a515c69927ba287634c81210cc616ec5e38c5d117e056c83d49e58b7604843318bc70d32191428d82e118ba3d6c34c85bb0cc628744f28120943b048433185bb178e22fc83d414fa32a1914323851b029e39d49bd49fd8b7627968ca94ad24ad24ce66386fc91530854773463f8d9e4f1a2f4c7d10a42305c31f451d9abe24c2218c8271be507ae1b3834482431a64090851d0b76198c322841f29c6179a090c5bb0d32198c32284ff18ba2994018812116c62e7c5d58b8103d62e942f48431115107ae36287a90eaa07ac70848a98b3637f45ea87cf12661aca090c1210a3b16ec331907d290e179a090c12111522b32218cc5d02b616ec33186450bd216842cd85270a3a10c46c745e98cc6550a090c5bb00621a643318c5d0c8a056c41382fd257e10bc2be9019242a0d0c1a58379024217a24e9c6d304221bf24e6c73100e6214414486fc93270d4c3a1499188c253cc232498f9c4e421a4b7d54d13e125a67e8884c91132e6459490b716211e8675d8fba8e8b2e7c5cb875b17551d0e1e48fba8e7f4b6c1d34717a0e627fa378c2f71f020f7c13e83ac8db300844b88989131e26444b789d306b629e2350c34f15bd18fe2dd863e8c874f9c8d4463f8d421f44290919b0c9a1b5423a463996fe0cee3038b6086731b3c941403190460cec31c88bf1c260ce40188df28673))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x345e1918852999b07fc0038013062a05d476b4c79922a2802639c859054a2172632c5b118c931668668d2f1827005434e922095a3081433b84f90bce03442488c58955b368c398867d242529f653e8f60954b212437d85511a192966413886e947b1f8c22349e5886e00524c4c84d0cfa39ca3c5cded1b2a24643c58b4713122bfa3c5c30707660c543c58ad11b6127765a49065160d26261838b4b168a08142d4896798e64e2a3c5d20916d912363a58bdf100e12342cd85248e873a245b846d990de160c43845e39c3e17c2047c5e70bd6154c3eb408d87c62134047808d0cda00b2047c3e3109621342aa85e305ee006c0478e7300e63d1406092aa811f01b40c68a3c811b0f8c425884d0aaa178c17b8a590502387403989e5031a079c51e408b811e023404580148c6316c45a345f5a0ce0c9a2f1c2f707c6212c4268c370e621e640c1939d042602a22c5c3f3109515a67288b6c8863196c3b0883c87ab0c6418a817504ee0f52097ccd30f8615a43864099901e0bac176887f1e22229c3e28708808707fc7928930804300846d140418c5a14cc41e403d86a609c2015c6531ba900865f0878a80330ba42c540158042005404c40178cee471200ac0410bea005400b801900424c14021803d0c0e00ac84240418082421401093050c0e026676e8aa48083010404c836d00410266318812f24321f7c02085e300423d8400c8017002a505404c8c790032005c00a84310db118c676e8020825f01043ef8021025e005c00c8015008600f404c897103c6177c55492d31fae316c03183f68bc704bc010881714fa208c800800f0cee13e455486a502521aca020c021008230f490840418032005c00a8021025e097c4c480991e9233344128c2f00820d045568967080618c490c425f94fa27d2097c021002e006400a803d013227749828603154a04bc63c8f8a825f005c00a801900422774982860306de2a92015c7151f71008612f881f102e005c00a801918260084995803d01324c14300860913ba2a942dd8ed500c600ac98a86890f5e21645098c9d1ca620aa031c0ef039604ba015d32b002e005400c8c1304be4c1430089dd0c122a9401e804320f625c42dd881f102e02640b0807300c613d42ef92190056345c097402b8032005c00a80d101e22ab4729802b1f761d0c1d893d52422107c1d445df83c619dc146884880c7005c00a8019004200f404c84910962177c2f1898902660d34415913113e226644d780630f1221224b8c59d1539097e9958017002a006401e8099260a1824552927904bd13e633b85ea84bf484499593050c122a9400b8019002a18044ee907b12e2304c021803d1a360d9c6668aad105627c44d78c6704be2624102871909f21244623425f84be3e7487d92189a374cac9828609154a005c00c801512e2304c010803d01323d2409a8341037a100c41589fb111e40cc2224971802e006400a803d01320d344b8921106a60d7c5568aa502664c14078946092e3005c00c801512e20d3400b8019002a00f404c83611a362a92609d32b002e006400a94651e5e4cac033801700320054021803d182641ec74cc5a309e9304e6098aa50c124c12609c4911daa006400b8015007a02646098e990bc641ec0998711069a2624666882b13e226bc623820506ce2ab2609c491002e006400a803d0132193c33b85e5243204bc09981cf069a4c1483d92110b621c444c4882b1baa1af44f883b1079226bc4988aad188e0b9c6094e998922006400b801522de2ab483d8711131233341ab82051d313cbe995907b002e006400a8043007a3ee212fc4b10cee097c2f84f1f8cee3e7278ec8150f0e49ca773c5b30d9624c260fc1b7021a44bc60f4e458cea391214dc40305353b4e02584fc9d6f3eac0498eb70d5e1adc75cc18903a13ad619b85ea9a07141c3dd873288ff01840c786d50e02154423f8d0300e53a862de84ab0bde01843804e9f8aca1432748c5e7109221342a98c5a9c5f3c747e046318eca41aa1dac3b7076902fe50780bf0c6137b66f68031188738bc6218b689cdf3a845d74e5d970e2e3c3ad8b889c6f16849ad4e2f988638ba718cb530ca62d12710cf85244e0ea2709c67712d112e618184b89c0b12449154df38ece471a6f4c02d1721379e3a8922a8f1721343c58e1a9b8f085403944c7840a1d9478e44c38986131c5df4dbb866e179a136cc230fce478c136822d29c1368e425884907ca386a6cdc879078e225a6c8d09f0d961dca6c7c4e305d61dcc36689309aff0f2481d4c87990e28026bcc4ad0be10b0621f8441058241ba604c423181135d65c384dd171535b65d2829f173d352626984f480cf00c40334d3b8c02307262ac1b70d61310e2d585a916f1307650f8b84979b26bc8c281ff1aee319c35f8d491ab608bc18783d11262226c7928fbe978f21242a786b894eb15dc2c186b691e303cc53a84b111e22a0410989a78b7a16fc4d34a7d8e264a7a53ad379014629a60798375256204da4f9c2df05520ab41d349ed8b562e4247dc84b109222fe33d8fd68d47171c016469987920b344f9843e8c672cd48f98b1e88eb2cf453a8b2684bf078c424818b0e6106c601893ce80d329a45b94031806200b4034412593da2dc2034c699024a06c441380690d32049443688710fa64f02034c1250d3201a40d8c0950fa2) (ReplayFast.packedGroup 6 0x192a2e0cd1d2626305a16bc7510a461cf418283af075a100c16b41df9fce05543c385bb2566192c291873d060a0eb49af872e83073f9c0aa81831fda063c61941839fce05542e083050f0e2fac0c1808b00c206342e181de83072faca0185210c9a060c0ae807322d6022a182c303060949ce0e786b0a4cf1a14aaf4ff78c5e3fdc28643dd88320f749058555109549964138343055643322e7c80d107a173c37145558aaa118422f8189050e01ca931c815103a0d1c0f88010a4bb1e5c259867f0aad495e35986b90d3a0b82534ca6900e5495607893aea043408450952518b562dc291ad1f9085e3b3473d869f0d3a4852828d05106392f46314862702d211b45e84bbb977607da913ccb716492f8673983e517c238744244e73909a1a04739522581de17c27d9c57b182d333e66783149d0309c41e48e808dd33ecc374522180de389c11943e783160a2419283f6801f003c01640c785fa10bc979886f0b064d143ec92a5056a3c0c1d783e7018e0582263c34f17860f242638a0698f331e4314521389fe4dc2908c61316a548265918b17164a24e45904d1b94ea15dc68d51fb928640525facb2517ea2beca968b2081f703ec57c4e6381b63514503897d123a1774834860d092207e45b08b6716021ebc8318e63222d47963b683cb20bd1a868f28ae50d422b828f2d1e506aa0d4457f51e5962e0d6c57d51e18fa21f4c00a51a793b623628c7c50723c12aa61018aa91065080e61e9145231e080c568cb331dba4e7a101c20315a2463c65b91a71dba181c5778adf1dbe0064570518f95a23bbc38a8203196e463a8e6c21f194946f65808e8f160945ee8de8b0095430d141a1917b1541471e33d8c5a9d8b005408584231d8946f63068ade9e5718345704ad19e562b4462151b7970e16ac5b651ab960e16ac5814ad1996e3b744128f2b1dde1c541018833069a46ac40885a716f62c145688b1ca35716c45ad860715d946a65958b9b16822d5400c8b12a34f2dec5998b1d168e0064582518f96ba2c645978b0100322d0a86ecb6d16622c0c58d801916893cae795802c9a7334e433b90dd09f13ae675c93cd287543ae04980910fb942d685a8d0d9a1a2f5c4f250e795fa0ba457d4d379692102459a40cf819e022a686d329154b42c4438478b96422cdc174878a93db2c7458290a1168d20c6214846283e7060c87583a903e609822a6cb4105d22caa1ccc9ed16ed07860f08b8684071c3c3c682030732205441888491096063c142845500e615349ad43998f1a1c3c55242038f1a1c3c40582031a6e3432101c70f21cd07f63a98d8513b232748e49333164e07f458f91a709223cc20fed333231e102c2068a6f15561d4c6c289d7138a30548b38507177a23dc1cc820303fa091a8d3cdf70059463e3a98d8513aa3144528494f8aca091c47e894f01061a3c0ee4fef885200526dac7111b69307e17a8425104e0d0c60f90b110e61f3490a822b03920794232831f23ea1fe433a86b4983f209c2128c6305ea0b6c9f4911f1fde117c35581870d52557460f879d1fa2463a8cdcbd7219946461438e1aa30f0b6c2138464a2db2c2c3ad8b0894b32bec1ac8ebb069a296222ec2fd08ba45b413d83a6a2db0bf405382a9074d296656f81cf15f645b48c3846508c20afc8c38285014e430c978919114b22c4a8c8c3b1230e2c3403d8afd05fa0f741a18b1109521ebc9d68b0aa30f109420c8b1300f62bf28b6cadf039e447c8b6951325220b74233846500c2108c00a859b07361ada8aad1551c3545b60e7911f237a0054085916ca2f7006c115516d839e3e5497a515587de498a88fc2db269943364138c1b219a447a8a5c827084a306c866886f0d3a0abc00a4d9b8026446c6cd831ca28719dc429492f872624bc316513787da214a848c55b2121447e34e8014a1f3148c04543f585be201217dc2f905f6022a1f9d0f907e60fd43989100a1f703b487d51019c36212287dc367065143e6425884d0f32386a870c0e7011542c634e90b0a1b317148ff50d19b8e0c9a77ac6cf0ef63bd2860c46108ce0ab405350b18d3e0052497c911125d0c16182808aa15315fc851c1b700293de606880ef1ef20c5a159cb5507921d443bd8fe717522f04505888f0566100c72081811a39421e3fa86b9035a1aba0d5c7c90f9600520d4c1ab03520d2a842d0a9107926a63d889a90fc9125643d8495113141ee17b83aca0e742dc58950718b622e0a837c81b20d71d242be874c8a931d243a785490a4941a61e491a68647206c8b083230bd615442f6506588564402136d1550ed209b245fca45117e2622831cb6116ca13745ae505d9f063dba821c7af1edd40ee80485eb1f2e03a6074808a97d746545f5808a98bf209417a8369002202440da822b1b2517062e08c5e9fdb09747f650358f8a103c42d4f138d8e3c4a819c429084e0052818c817216913a62748baaa03f41a4579501d959a4f92804d2912605401e37e86fb042a400625980729fe303cc7f4c6790bd53f4614582189f8344dc5254fb990320c9a7c5c41d00293df62e185c101153d863d58ba49eb7154c2f74f49a5b610742314f4596ee194c5c84f3b96e6194c5c64f2f977a3c8c44c4ed78a6e37ba76acb2d23922bf275ccaeb16b23a263068b689ca72eac2c98bac9ca309ec0534e1f81e601ca68dceb90d5d)) (q (ReplayFast.packedGroup 6 0x30404541618602022a064c0c9011502ae055808a803b00740b0401b80360582086c01b0219049659887430249320658386531605305e7188b4894cb3f9c837402ba9da00aa4facd1b10d90b863c18b8302822eac17089a78c122bda170c78302822eac1708fe68b83488c866433981de19e468842e197064fd407786790be212c483642b3860a33aa0bfc607170505061598339187a1dec3c187851fce060c159817f01ce1d4436782e10282517c8c08a0d04350506367877b0f0a3f9c073818305660b8461e817f02821d44a1185c10d1224ee58f807b16691706a768e4d0ae32164a5a945885c319e441282fd1bc22ec42df808b0ade170435882e10ae215dc60b45c184ba0bf42e08181029a0e9c35293131f65170668e85c10af618f22b7c18702fa3fb2159c17f0f06039c0c181410f0e3f9c3c2877b0ea20acc5c7945f289e24ec10d89d518a23dbc5c142b382fe1e0c07381410f0a1dec3a882b3164a2c7c7c18afb1636194c8c188871412100c4ed8d850fce2c5c15f836d14c90ace0bf882501ce1dec3a886cf0566483438989a70ade01ec5868af31716320406d83550ca6460c503897d123a27d42ee836d09222d3c37f81f920d115be0738fe702ca1dec3a886cf00f632043d7920d009615bc5e083c9222e281c5008e2b1c522a9c5168a6b160e2b7c4be8c510ca6036c2ee8e1510b614d420690ee9903169c2d58de1166915be3d78713241a3ea41b68ae51692036c32991830ade281c2c3897d236613f24d3c2b3241a05fc412818302821e143bd875116e251dc58187af222e2d141b68a6d224a320a159c17f030605043c38fe70f0a1dec3a882b316e251dc58187af222e2d1449dc36d039a4b6c86042b38ef605fc07387510566269c3299183140e28245008da513b6314451187af12762a067b78b0494473b74579493b8f5e445c81187e70586385403d888710b2068c209893b010600eca7849a797162c1c3d7911714450ace3a8877b02fe183461e8b611602422c5a1417f8f06039c0c181411fce05943bd87510d9e3224159839916ee2e445d7865316562ebc41e8a0b111e28244ed8ba916262b6c54f8c3d16aa05fc1e49117069e0b3434c85610f66398c99d844685672cac3c18baf16263f9c3a88eef0de62a044d38c3d1dba2d543508bc107920acc33c8a070a9a17c448e8f7898672d242d58b449827377c00a45f9904634bc43688710fa23fba2e1c14d1a390ce690687130962012c26c833886e70c5c42180d105af193c2f841839046060c137d223086e304a0efc21303ed060e4118ecd10de1f4c858417f9bde15bc7b18b5482830bd4412836926e620d2084cedd27f103e6201846081cf3f9c07c80e720b648e480e40e781f21dec0ef80e701f200c403387830f0e4a740c18fe702ca1e143a8817f17562a5c5d68a5715a62cf45b98b8102121ebc2d48b2724a62d449728b0f036209bc42c8a11142a285c63389db20ae1f9c1188bf3194e20f444d870d0e12175c71c904b113221fc26785f9101e2ef40a080bc836335cc1618c8082ff03e43c181831fce1e1c3c2929d0c3206c43a882d702fe4fd216bc7af141228044ed8c510fca21649e285870d0a50c20bfd5250ea220f43d7925320ae47cc0bf865b168a2c6c17a9385278905fe0b2817f1a120b5c3008aba85af18047df417f96d22d1c58e946f05ea4e12073c0f900621e0c3bd81830c323f9c0b2875101ce00e40ef817f05ae2e0c5218b85157e2e04599882b0f5e27c44fb89ef195a319c4ed8c512332329c82b837285af1d443bd87831fce0594018818301f2077c0338787253a1e142d4860117562eb452b8ad3167a04243d78b2724a62d440e692e504de21645098a11142a261463389db0bfe329c82b889912ea1f942c784cf0bfa4f1407f80ed06e204c2137c685232a0bd41b2864c81cf03e43bd80e703bf4eac5b840e78f0600c407c81830c323f9c0b2875101ce05fe5b98b3116ea2ddc51f8abb10561ebc4f88f7718ce20f482b936081cf03e4018878303063f9c0b2875101ce28d45578b3d167e2d0441587af13e227dc4f78cad18ce276c5f98c51107e329c3f3870d10b609bc6378d3081cf1d443bd87831fce1864018818301f2019c3c3929d0f0a077c0bf8bad105627c4633883f233a47cc1d88b5501ce2caa0bfc7510ef61e0c30c8031030603e40ef8fe700ce1e1c94e87850f5e494c16b885b1426284464e8c67105620fc8f98b5107622c9c073c2f506ca4e148af832902fe039c87c94c485af03e401887510ef61e0c30c818303be1ebc9298fe700ce1e1c94e878505ae2d442e18a0118a22164342919502122c9c17a836525ca19368af90e10651170e41f91f307622c9c17a90fb27890b5e20784110f5e20ac4fb8cad1eee276c5f9919901421c3401d90ac83bf2ebc54d8ad71756517c41589f713de32b44ed8c512332216c6b98411215903e63c3929d01f2006c2e1903b005903e67f380f9005a03cc83e40f981f216ec01640f99fce00b491c907d1fce06143c3929d26ee1e143bd80f91f3a4c7a0c1c18303be00b20c1c1831fce05540188787253a1a6c34b801504b61934291830526be0b5c5d68b850c021cf683e8b7685af060c34d86971fce05543c3929d002a1934291830504b64d7c3c1868505ae2eac5c1860120fa2dd2326c5c127fe) (ReplayFast.packedGroup 6 0x8a441540c5819203140994d478b021f72698c70b05461c1a49fc40d127d20c641c88310e8a18147a84a9d86ce3f92418c8311ea1154603785a10aa23c2a418c6071dba43e2031c83900c6452a23cc71d1001018e548875110624a2c2d190ad0ea22a4494585a3107208a441589ef18a2018c02588310d0a20a473788590f4e201c400887d05b6019c72e84790b3e4a4435c8ce1039a0054039857f153920c603190f9246e20e4698806321f22a443a885a3045220ac4f88c6710620b748b54831a7d231fc00a81c91a8e20c2698ca91105210ec7758751107239bc8b68229105627c44fb89ef18ce2fcc6289175214e49f42cc85a324e20b7443e880b0f4e019c656885b0e123974698822319ca013c32c905919e949c6548927d0b32018c87c916ba51e183c2cf4d3190521d440d1868f10b639743d380671001343e3b18e4314a234c46b74ce59dd645d4687927119ca45ac9a78b92a51f4a4489f528b8b3249f6031861121f139b632c8e6ca46f18442cc40639522073c945859f00c634849438d4305ba193c91b882915221d4441c82290e3a3754401923907620aec231523790724a2c2cf8a9100c6350c934859b0c9e4a1c16e93e9002a20c41d8923680c72a44414875100c642c42b3c2db24f9018e3a88a91039e1a14945859f105220e47378229195a1e9c03186b910fa4a42031c5a10b46166c38e80a310060b7416d8073002a06dc03144798b56194c938883918a2245442c885d18e60eec313819b0ace33941148478a51718047a85287a522350a93ed55d0f9e168c38e8802a4f331fc00a4f7f9c1642c443647f983921fe42d08f4888f3013c32c8dd502d618ac31484790ace1c942868a8f1efd49c63b78761172548e64018e850fb948de1148dd4a43316c45bd515f8e4a189a87dc2dd252133964998b930ee223fa499c7630eb64d8a114c2291ea20d3487d915f045224cc672874505ea181430085990b3e3f9407891d387d24b9425691b3a52217c28cacf510c02167a8b5c75b0ee22b2c7f74f5196fa1d6c5bd4ce5987a457a499c22922da43f41ab8f510e89167e5b7875b16d916665af875b16b908a61a68b1104522ca41ab8ce484534f241a690fb22be3b743a2875122d61664114810b24320aae0e7911e845346041a08229012208ac0f2925527e908a68c0834105ea485490c82290556283c49988070b3e4b928c0c421084600522ccd3c922d6166487d915f1dba1d1417a8751230221f49c293f50cea3a2a8c0c5831a4145ae87d8edd16ca4f8c3a2515fa1f645ac588915f16a545ae1a6916d22d62d2c1ae8ce599ca1d128b5d16d21f61d6c5a6915f86ba3b743a250fba1f645b487c835b26ca43ec87c916d06c2452e61e8744a1fb4cd459050fb96222bdc1aa8361165232dc3a250f995e21d6c57750efa5ca118422f81cd05ba01ca869d0b110e509f61eb82f7156a0d9420c8c830686433c1d582b103da09f467350cfa19e06bc00d50cfa76206bc00e50b5902e179a418c1c9106142be93490adaaba42c2853ccd30f8643f2845c68f23a541b635e89af18ce24c46469065861e20fa739c3c9220d389e36f90ae9b7f06fc22241b5836a0432647cc8f0115322e6df89b495a31a446454a059c4e2b449068a049c4f389ca334cf983f233e2713ca0514fa2b465688b2e984b1b440454a05940a30f45964a059dba2b8c5028b33184a41b45028edd14e62cdc7138cb7162930969388607165d29ce4118aa8948b39cc8538a44940b30f45998c25168241b41018b2d104a2cfc59b8a35155e29cc65b8edd105e2c5491b8ae30d422bf438a8f3f21da2cbc3b7875b11762ce45038a1304e235147068e2308162ef444c8659140a2cd2612cc25167e41b433b9065102e13e42f3884d1092062c14692a2a0cb40cc8364e918cee205c74850339dba2aa2713cb3b167e131c57e480d83fe2034271439f873e389c61e8b3c9c4f0e7c7138b33084e452ca198f97839e0dac2324e27873e42c47cb8e27167a2ccc3048ae3039e49a435985970cee433a713d0d31046389a7cbd0b120663b344398b3d20ca1f621cfcafd073e2cf45968b3320762cec1ae82cd105627dc4fd89db111e209c7cb93c2873f080c1cf8b371912422c424884d0e621e5c0c392569c4f2aa4a33439f84061b6c8568e272116263c4268fd7073e153c78550ad9092422e33b906d96623b74996426f904e09ba2b6c56d0532228a834d285039a3d2e2c18f4b08c60aec00a4e559caa084c0b0506598d6549281dc827216910c68dc8431112e289c871885a9fdf3c8c9c34e23881a388a7d9c7b71f53102c42d4deba9da3752552c2ed01ae0c62406c80d102237aa137c26f24462a927cbc1e31a5a0ec43a88db69ef31ea47414e638bd60c040724e4d9d3a186c41e4bd182c22082160c02517a109b61ad82c080bb0174136478b8d421e2a452c7ab1149031e01880c69b23000c6c849a98d7a26a23d0c3070f41190e41c86429c53058481d4699869e1a626efc829009905660d981589a370d448344d038d8a340a2edc1570bb534467be944483bf0be40ef4d0985ea43ea3a1c677227d16fe17e9064860316f47cb41618b7a0c02075c2ff02c1022e075808a82a30544045415782ae022a072c0e50115038e071808a82bb057404540c38186022a062c0c501150c062df808a8183))) (q (q (ReplayFast.packedGroup 6 0x4045df44899bd23a3c5c88eef1b361c4c5b38edd0911366e5cd8bf7175230f465b8b2b17461d4c5aa8adb14be2a7c5898db3069e081476e89ad136a2be4605892101b6459c55285090a06366a6f4cba317521d542e3883d0ca637a2747c031001e2eba744c08b06513a1e2d589e2825320cc33b8e1303c604a45544d1582064322376c6ed0bd92fde0358bf703062ea25fbc06b0f52060c5d14bb98dde2ea214dc369053509c62dd8031104a3fec5fb82fd17d6345433692b30cd605745d3825517720eb413883df24b52fde3318bf697d7209417e8d1517d52fde83e85bb104a3fec0188ba9217e148c045946a97d716ec4128de11ff62fac0ae85bf0c96405c00a93fd17ed39ee3d591669b530f3c8298f0c98cb207c2f340a7884a0dac0e78f9708c20a1405390c314c12a2684588a321c62a22138cb4f079209c448e8b0d005a16ec5118351060e3b746fb866320fa03446fc831d2696378410286cf172909c6016803117522d3c5118351060e2b3c5298a931dba20e4138840305fa41f4612cdf91c41304e3028b42945f1824572472f945e085439785ed065212ac17d4a2f865628bc1974bf581c2001ca3d4ab98d0e1a2c4534a91a086369c65f4a738f6a1a346564a2f903a3a8417d49f58da630924dbc4ab0e011e5e038879717c9208e8588c128feb183458d45f9975e2d545cd8ba9098e2c4a19dc6531a81060e76e818285b3196444d41898676288a0c1cc3d0306062455c87132a6a062455c871305b246f2228ce8f16010b660c4882319720b645be8b7f08a20adc65b8b1c88a32bac0c48ab90e262d645c18a731d110b6616c818915721c4c4118cb9006217e42288b5b15ce2d842d887a90fea2d9455683f314e6281458c8f5105d20ecc409892120591fd615b86d9996e2c62228c5f903122ae43898823197211445028aad27021e2c808445185b217e40c48ab90e26208c65c80310db22fd4228953907e64e02228c5f9099200c4411818919722ae438986d9145e208c0c48cb900622e2c5d383f308a20ba459246d989921b64913878b936e384236cc2e90db20adc5c546d98b6248a47e645f983122ae43898a9088a3208c28087a718c90b660c48ab90e260b6221bc7b328f90b663628e8716f906263c58ab905b23b3415d81890f9a1fd4a1e801483132ae40c4871a85b32ae40c4878b21621f3c38d41898f160624411803108a242c43e987cf187a20cc1a6843705b2281465b8b1f163a1b642d8898f0cee43743018a5c886f0b64018843718860c1c4118833069a30f43c5845121621f4c3e78189140a1b6433b898e886f17e461e878b08a242c43e787d3031210dc5a38b7d16fe0b6438b8a04886f17e4183882310660d3461e878b08a242c43e987cf031200c416c8a0505d227b421b898f0cee3b743adc205060e3bac6ca8bd921ba24646d48af08bf31d6c4e389950bf206241838c3d0f16114485887d30f9e1a143d3803115fe2c145168aa714d62c1c5858b0d0b62392460a8b1105b228144c7864f1a791d6e0c48307104620cc1a6878b08a242c43e98eeb0f9e00c43ad8205160a2c1c2d8890105b2439a2fcc82310660d343c5845121621f4c77587cf031200c4503875b040a2c1458385b10bf11d6e48e89b10dca1d449e48da310963dac50245f994021e2c22890b10fa63bac7da82d914090fbe1f7910088a31e2c411875b0bf220cc650887108a2165c90e475b8f163b344118ca10306208c90e93451dba27d236cc75b086f10dc17486d8980f0aec7524bf58062310c5398b830b622e3a5e3c765233910de9e48eeb086e1b6636c8b28886f2f1c2d88437160d2f1e4f68d95135a28043728db3293e2f0c57f49ed969e0064586475b96fa2e0c3ad89ec8f17208c28046d9962e44a45fa4501a21a4ce45308014886f2e3c5c58fd31711062661e8501086a42c46038501086a10dc00a90b114ea15dc35781891dba0742280c8230db239ec4118ecd0a021a7c1b792151ffe0d0a280cecd216214040c18eeb05b232dc42a86430f1629cc5cc42d9904610bc91a92f310de0dbc34f90b10d3a0ad416c4129a5a617c40948bc69ea32d5c5b593a116360ba46324eb78eaa554a743c6c5152104460888b6e85b30bf416c92a4952350dc5af4a0d80f62c5a418cd850b3328347b7429b85ea3abc4dc8a111aca0a6c528406390722a44418859902661d1403190f90e2a411a672cdf90bd9018e41c81330e8a2a444188599021e018c2cfc7150b46012c75b4133826618247a84133a1f2465441c806326ca04cc4fd888f13e2319c114859f1cde20c42cc8a910ea2168c74390fd0792351432786af0d7242c40de87cf19ca111a743c8390b3e39bc54888310b32168c3a88e870c9e45bc357881721621f3c98d886e9d0f20e4031813313e2319c1148dd521e60ec417b8a9c99cb0afc403480582720eea2cfc06326ca20a4775883920b227c44fb89ef18ce2fcc628859f00ce429c72e916d21163a1c672459f9062166454885a320b227ec44789ef18a227dc5f989f100c64d947758751107245b4114859f214e3394206802f10b611143d38a408b3f20e411488310b322a442d1905913f6223c4fb8bf313e2319c03193651dd61d441e691b91082167c327865902e639742dd8447057e20143d38cad0e0e1a1425f8645203213ca82cc8390267) (ReplayFast.packedGroup 6 0x8fc40a8db90715277676d8390808732c41df82e906a6353c8998042933f16c44f1494184ea4c3c0ec485f8af61d2a376cded12610dde1bb851c8ba7206c376451d830612221bbc07b06ee147465883bf05d230f442f8b4b0e1e20dc1a68c29062e07e406885d290bf147461e8cb115fe426c51045d38e1e32e440a88171fd230622d6c07d02950dde0168cb1077e0ba41bb8b6b1dba2bb48168b0686ef0ddc28e830706f616b45a28b6d1f622154a3b45ad98ce0efc88343778a3a0efc17486bd126230cc1bb8b6b235632c44d782050ba60c6a1bbcc67187216ac48b8cb1077e20e4174830706f618841c684031b6232041bb8df506aa2ba228ec2e918ce35145e089170812147436d85ad196227fc671816d0a7e3f744fc885f0c3228b47df485f98ce351448b84090a3a338c21d86db19620ba482989dc8b5b10ec63383bf0b8e441c0168cb113b9147628e87df18ce351448b840919c605b45e0853f05d23f744fc8cb1077e16b461f8317113e273c3b9885f0ba23b0a42fcc67178214743ef82e9122e10247ee8d450a7e27e4671816d196216b461f889f139e1dcc993872b00be267c30ecc671a8a245c2048ce302da2f0429f82e91262188432f45ad8a3a0d341a785ad161114766338d45122e1024671816d178214fc99382e91fba27e465883bf1de20094057889f1136225c47088fd116a230428e885f178618746fa835101c249b42e8814b00fa3e9c498461d83ae1874105485f96e23184511461d9a8a05b4204830706f651ac7248ef3046a250403e87b718a2052c30e885e8a3b319c5e08d450a7e245c2048ce302da0ba47ee89f9077e32c49938ef1004a226c45a889f11c2225c05785c701c20d4461481d700b6082c0ec8765152614745bf4ef1862e0c6c1a78351004e075c511889f17863bc24fcccb1077e0ba404e809f13f22aec7b68ad321222acc82c84090886250462890ad01a20c5c1a78aa6a15b2afc4ef907d158542467b68c3d15a541660c18ada9edb32c4029804f00ee01e402880751eda4d8c9908aa6a0a71af431089309edb20a44fc8abb1962319c1df82e906f63db456185bb23e621043a8864f00ce17ac828c0d1063607e47c387030d9e521a79cccb11e713db67b685b1157d3db617489310d7641444fc8abb14aa12c47b6505186ae2a9a819c599157d3db655b8605157d27e66338c390b8e194c56189f9005a2b4a0ecc6dd03b1211625885ed0be2206c32788450e010b5e16b8d4488df11bc7b64867848a219a80cc6591ba9404616d81cf0e821194030931a9fff436c2ee4fd38c9e370a7e7c36701ed3f36331802c9ed712245898357175934467be8d111e66192a7a8c3bd29d13d2617a939a9e83312c3f646c38d863c261778d949de323841054bf1903a0b9c5f84ecd8cc6056ca604eab81ca17b24ded1811379343e00f86d713d91da63b08d0e8abb0a240c58072821330f464484db091200b490884eb1d5604243d788591426284450a8da518ce24a44ed8ecd14b62a6c56b8b1117322e3c4fe82cd1b0a26ec3f587670ed215742c7897312ea228c44c8655027a0eea766d1b9194e13745638b8714964f7c8db865323ca1fac84886269d573224244802d1d562e545c58689227926ee5d987c5081626ea69fc76f1a7e3d02755cc89091200b4752cc1d03c21a24750c4dd171d3a465b88e5f16dd33fe67f91829d1f194c344923e9cff2e243298b6e9cab39fc5b44de9840a0d3c1e48d451e7e333c503877105da0bac48e9051228116f62de85eb0bce03bc3c484a68e5f03c43974be5a9362f926cdc0e50bd512262448b67170a3b747e74967904a378417e8bb102c209744f6906f12cd2b5638d91b08bf307247a444f18f4e35f2244c489196e2caa191c2f70dae0c8c045832c891332247778715187a17e42448021001e0c1c4128edd1552366a1bbcef106ee073c232846126ae0a14039818f03161ae456a84f1014527b63a4874d0afa14924b3c4d50f151d6e2cf8eef0e2628144b3834d1dba1d6a4b3cb8b172a2c9492889ec8eb7259c3d7875b1bd1259e61989669bd310246c3807b14322bec4478f0892cf2d2c57f8b170d7a081417489668eb70ec44c48de918661d6a6f4c4090766482457d475b96962bfc58b82e90eb5366e1cc91a89a2f3aac3ed4cf989ba2c224c7c65312d31a242c945998b321faa478c07b14091e2e1d3842d085600522cfc715106e0dbc2cf4717812a0244352448997522e8c2448a0713621c5c595878b16ce2c4c6448d2517351e2e5c28489140e36945d18e1117511c5e2448a0913b62e8c5d48bf7104a2c4c38b8b9b0ea623c238bc78b0b8e1224503882516261c5c5b388ef175230f46828b5515f20da467c91f48f172ea45898825091228244ed8ba317ee1e2c5d7875511e332cc5d48d8516a91e2e5bb88f1104a3954398867709f2345c41947178e2646c2244c8250e2e32cc244454b937233b2244c489175e2d545d4878b17462e6c3a9871725720bdc5fb854b13ae0da4757471789122cac5d78ba91b362e8a244cba317521e2c5cd848916ee32dc595896902522aa45028ecf16aa1c5c58949698cee3a4485a8969131d1e2e2448b770f162094819478b97462ea45d7878b1656366e7248c3d16a91e2e2448b7714fa2d9c5d48baf104a32cc5aa8ba316261e2c5c241018206)) (q (ReplayFast.packedGroup 6 0x23f45fa94e90ca60d42003c9f9122e32c463383bf05d247cc4208e6120aa14fc00385c7012e196408a8df506360094442889f116e23f408c8bf4822b025c48b8c67077e0ddc00287df1cc2415442091f30a7e27e432c8027113e23f46c1862111c2221445b81f9000e171c3b28cb105d224c40ec805b1ed62e6c18b80d117ea21148494097800e171c63383bf108247cc29f905513f232c408a8097004e1bb41ab94ee8ddb045404b8c6723e61d941df884120aa398448b86ec8b5b1b3c7c3411586f6319c1bb91f30ea21d941df88410c9e001c2e38cb105d22e345cb806720a23e82003cc6713f20ddc0038a57000a1f7c5b98bd511ea23044e58bad022a0efc42091f3122e32c4174805b0b5a0c6c2e880d706a224c4207838c800f045463380050fbe47cc3b29055077e39844208917012e001c5bb805b0ddb16b40b68c931b06075c87f88f88b5b009c63391f30eca0efc420853f20aa39844fc891705d2221444f8941118e238447e89310416360c05d85ac800f025c0138c6723e61d941df88410a7e415473089f9122e32c417489cb17aa227c46088f511c2360c1a8831706ae082c00385ad83ae4fda1a8cc6713960efc42091f3122e0ba42e880d71262052c0cd8350812f319c1df8005108247cc29f90551cc227e448b8cb105d237d418d8359004a05dc442889f1136231c45b88fd17ea174406b893106a2103c54f8096881f103c2088fa7179d0d469938ce30b5a3e9a08acc67077e0ddc00287df108247cc29f90551cc227e448b8cb105d2186488386591e762ddc51f8a7f110a227c44d88b711fa016c0218df506360d645fa404398ce0efc420865923e614fc4fc891705d230cc697400593f2245c6588c67077e20e41748031000a1bb48f988410a7e0d446098c3f18520c5c7348275110a227c46388e111fa010c60b81151cc2360c0578c610296441c3108a7f126207643638f9a98c301f42038235846a4c9a08acb8b220e2dc2021ccb105d2319c00286ed06a2304c61f83bf108239a44fc91f30a7e30a413a805f13a2226c2e38fbf022a2a4c5a7856700861dca08acc67077e1bb44208cb106a2304c73489f905d230fc8f9853f185209d42e38fbf113e23f44708885116e0c5c06881f9122e39843b28bf51b0618844988611022a076463091b51055360e1df82e9071a324c14e823498c32d2c4228b4298270c1c75d4a5598262d1a1a8c35118ce0efc002883906ee1bb442091f30a7e295c0188b8d0cb227e45d2905516a23cec3b28b97060e0dec98886cf113e23f444288b71c92441c48b8cb105d20c5c52a8bf50962360a1a8c3770dda2d4463383bf000a21040188b8d0cb247cc29f89f914ae2e9482a889f11fa221445b8e49220e245c65882e920c20d445fa831b18c234be4a089308ddb0ba41bb863100621bb431883770b822e7a318c63121992f0e3008b788c6332c41df82e918ce00143188f15062e034461481f900622f0c9fd88411cfe2114aab4bc3812a32c41df82e918ce3c5418b87d31a5e205440b88410bae0014018891718ce0efc17491f310821d443278bc31c12179c52a8d0196e21d945b64631800a319c1df8e610c620d5c58649998aee1ad2318c031000a0efc6338e6117162a4c5298cb11852159e4fc8c67077e47cc42086591d863402002c03113f232c463383bf05d21f7c8f988410ea214fc31885670ec636a478a8c3f18520c5c7348d0100be27444cc80051b1e2a1c8838a7e9b1f0ba47618b6b0ba2035c8208930800b1d8c29f80051b1e3b0c2e88b6a933318c46d48f1513323bc278ac3070ded3bc663383bf1082193c79c4ec38a7e27e448b83bf05d2277461989309b53319c8f987510c62159c01883771b5136e68c390b08c6300c41bb863118fe2e7c6d4c2e90dd931fe3e385008c6331fc3188c67077e21048f9853f0fbe27e465882e906a624c461f8e691b5244cc640c9e3226931fe3188c67077e21048f9853f0ea200c44fc891705d228e453b8b4912621aec63f89dd169a1d2411f8c8126620e2a640c2e9077e245c63391f30ea218c463f89f9108214fc51c8a7700622d2449889dd169a2f0c41c8c170c9e1a7434f94cd1c1205842f349dd8d9a1d8c4ee4c7f8f8e278c5a64631806231fc3188b4898ff319c1df884123e614fc018837713f2245c65882e918fe3cec1a98d4f187e0c5c73482750ba23efc44d8a7f186531fe2e38c6180620ddc6308c67077e21048f9853f13f2245c65882e906a6353c61f8e6904ea3efc44d85b1150630ca630d00517192efe5b68653170d267e35e8b7a93333d0c0b0486d952e295c5df46ed933e2e32280c8270a01159e018837713f2245c6588c67077e0ba4376856700c62e245478a4f172626644218c290cae1964103889b186651e22b3c377122e1f1c436856721a521b62018427264e42c411f915910d91bb61bb8cb1077e0c1c37681f91bea31844ccc307173e1bde1ab8a588ddb1bb42148427002a42c463f859b08a7114c35b46ed8dda4fa4a7588730f9a266437b86fd102a21c237bc1c90ded1bb642a8cb1077e0ba434e90b10f9e557416d85a30d4e1aac232834d062e034464087010be21aec3764c8180620ddc48b83bf05d238245e19557173d318636787c72559267e4cf8b8093bb245c78a872b13b930ce3108f2503ae324a5e1c74b0e8e) (ReplayFast.packedGroup 6 0x2b1a029c04f15a60d7403a807700a2014c04f809d014221944fb89fb0d5a276c44782050fd637bca3f84450f520ecc3bb8417127a2742027c04f15ae003c5618203159e060c56d87af013e0284819404f9072013c567832b03062b6c08484dd14fa2b1a195cabf009e2b3c55b84c9013e026c050818315b61ebc811859913b22b0c4b0802d1bee1244273411b879251fa03cc09f014208143b28c8d1e4e1fb2027cf93009e0d6c2a0404f809e2aac03c947f1f6e0ec41dc8403155e0bdc6b38d9303ca08ac04a82b10f1501e6027894511de22f4555809f013602747b8823b03f2087c41282f506d230bc19580ff01a2046c551902f01e22adc55d85ff157d013e183834f079251fc4a288ef02be013c56583c9069e51fc4a288ef1dea07e47b8404f87920d3ca3f894512c223bc21d807500ee01e402780530136028437b87511266167c55b8f7103f2381c24884e709922afa440c35705ea2aaa39ecf9f042d1bb604f80a10eaa1bb237bc3c9069e42e4a3f46ad8d5a20aa376cf4110551b7604f809b06ae4262365ce7d219d1ab66228f708cbf09fc70d46219056325ca3f461d894617b22f1c6090c022aec0788aa28ba3216c42c81a30ba2178c5de8ac31ede2afa2f1ca871ede2a0a2e8c6910d1a2de22b5cc6f059d159e5d7941313f9033e50d80ce872f1b3c1cb440f800a41e21ccc08b0bd50e4617a916886c7412c1108cc10ad613421a8c1c90d5a0b660d58806846b0dc43a0411984aa0eb2069c0d30cb2195c44f40d3908220f41e6876f113d025e0399291193d01f65bb84892731010e2d187110962202c16e9280800b0efc1748c6719620ddc002809703f2010c5d68b131ed64c8418b8b9b01a201f40698d511e9e2be45bb884501462892069c07d19620efc174800500863dac18b80d106ee2eb458993211736025c0fd8f2d000e2ea454f802703f227e44948c6701a608d444d8f2512620b64421865302322dda16cc9dd226908d630c8f6b062e03441838657108614cc08c8b770732522431386850c1634845b34119908a4f2a069ccb1077e0ba400280431ed60c5c0688377175a2c4c9908b9b000e2ea404b81f918ce2e4406981191086196c39e41198ec20b645d140d3800a010c6588377175a2c4c0038b91077e0ba47b5831701a2025c7968a9f13f2319c06988430e7a009c44f89cf112e07ec79480d7126236447cc40d3812e009c658800506ee010c5d68b131e5a27e444b83bf05d23dac18b81fb153e3efc79480d712621b1c7cc407d86ee00140218bad19620efc1748f6b062e025c58981fb1e5a4c8454f8027000e27e46338b5523e6210429f8177110a44d44ce856700fa197c365948a8087034c6338377008647cc1df88410a7e025c13a8027000e27e448b82e9152e2d44204932719c6075c0b6889f110a225c4e7899d023224c4794861c823309d436e872b0ee502ee3318d4280870ddc00380d3152e046404b802713f2245c63383bf23e6210413a853f017608d499381d70086081489a872b00fb025c0138c6723e60efc420853f04ea27e444b82e90ace24c47948fbe8087319c8f983bf108214fc04b8275004e27e444d8377152e0ba44a0804300fa24c211ac097004e319c8f983bf108214fc13a89f90232034c05d8885124a22dc1bb810f087632c4174804d12820d8c18b89310ba236aa05dc91719620efc41c82e9060e0dec0b2816d1cd20e341a681cf0806264203ec09718ce47cc13a83bf108214fc4fc8027113e23f444d88df110a231c48b82e90416356ca7480bb029601f40cd82348233025c1bb83bf05d2034c08c8af518ce07e41028b97196240b45b98355062e0344422901c85b31dec2d6411986ee2c3c069ccb118ce0efc42080d305b239a408c42d9860e296208cc2e913f2025c0138c67077e21048f9853f128224c42d3827519620c5c2e88fbf05b23bc453f40d3812e319c8f98275077e210429f8027000e27e448b8cb105d24c846ef835719c60c5c73491350232174406942d9812e319c8f98275077e210429f802713f2010c16c426b8b061aba0ecc16125f9045600f85e281a718847df409785d2034c4fc800718ce0efc42091f30a7e32c418d8025012e1b6c0bb81151901046663391f306ee245c1748931009a1cac993411599620ba41df831b18ce21042eb8cb1077e37d418386f719620ba41df831b122e319c8f9826b072202bc7ee884102ee37d40028377175a102408a80e11166248c0268362822b0ddc65883bf1bea0d5458740d399620ba41df831b18ce21040bb864f23e603446fa837713f2245c2e880b301a609ac7ee8391033618840a588c5116a03841ac8fa11719034e05985d10b4e05dc327853f01a2009444288b701c20d642f58b72812f32c417483bf0636319c4208177004a37d404b85d10166034c08c80e081a7319c1df884123e614fc00289f9122e0ba445888b7118222146b5826b1fba2e6c1c884110c42052a04bccb105d20efc18d8c67108205dc8f9853f004a37d41bb89f91262025c1ac80d3152e2e5c84f89c2812f0ba44988c6723e6018c3908cb1077e0c6c42081770a7e0094003800513f2245c04b8a8b173644d41358fdd072202bc36486c71102220c46388b711fa103c88380e0812f319c1df884102ee47cc29f802513f2245c1748d6b09c6221444f88c7116e)))) (q (q (q (ReplayFast.packedGroup 6 0x27f6021803514650f4e02183d293f300d40218fe293bb00d40218a26914b010c01a88a4938700d40218eda937f00d484f4991806a010c8714987808600d47ba413b808600d409d4963806a010c75e4961806a010c765493d806a3c9249ac043229924ce01a9138832f00d40218196924b00d452648bb806a010c45d4923806a010c847490580863f7a477c03500863f6a45ec043006a3b92459c0431f7d220e01a8882801b00d4006487b806a21ea458c043006a3be243fc03510fd21e601a8878915b00d40218bbc914f00d402188a69147010c01a88a2913f00d402188ac913b00d4021889c810700d40218082910b010c442489b8086227a02fc04300bd2266021889a912f010c44c488d8086225a440c0431e2121de01a887690af00d40218d3c90472c2426e8b0c8fdb160c35242f3806a0bca382cb97230a2e7a37fc80726360b7a0dac347036a0d0a376d2911c3e17aa2a8c5e70aa212da36ed3bb068515263a7857b0a911ab617d832881f303e442e464da5d601ca099c3ed218204cc2c5432981c60ca2310c2a91ca118765c5865316e11476033938889cf073c6dc8d208267119c14390c080ef06e4352406785f6207c078861c80770bec326403980ee029a01ac035150500de5ef825d281500d63108a870b62019c01c8035006e00ec0998a970a3a17f44c3896317e63304385870d15161aec36287a7151e050437d849103062a7c3d78a931002161c2d184e714f5109e81090428473109c1a441338c422a1c2d88067006e00ec53c8a7f0c0a182453d8a670d5a26e44df8bf3135e24144fb85fd0d0a1a2454f823915161af4099922b09221b7454d8c6710560d3441f893107620c241738fe514dd1b7633b86b30bce17c409384d882671d440998d2d153504ce3a88a8b0eca04cc54987c70b46200211cc0670db612c411c86ed25051ab60338039007633043858a8b0d7612c411c92828c43188454b860514f6429433185bb0c422a5c01c803b20b62a2c6608bf313ee1824533916f14de3b8c53546219dde019e01c803b00ce2a5c3108a8b0d7a33044dc89af0d5a2a4c38a8a7b0bfe29fc36e9081150d1b760338a97007600e43108a8b198226fc48280370b6217f428ec6890a391ab601d80390c422a2c66089bf120a019c54b80370d5918860338a970e2629ec3878a93007200dc01d818309121ebc38689bf120a17fc53f93bd0c411ab60c18a9f09ba2a6c0078621950e16c434485fc80cf00e401b803b1052019c54385b10d5a18143048a7b14ce18845458cc1137e2fcc48289f70bfa1a1436e85a324d23c6236ec8290e3118863048a670c0229fc3028a7b0d5a29bc38884b10c421b72356c82900ce2a1c2d88039006e00ec302860914f6299c3568a8b198226fc5f9890513ee17f4342871914d6168c93491c914ed1ab63008a7f0c12299c3028a7b0962188435646dd952620a4535871f06ae12c43048a6706721b7438086f790361bb636986d11d551b7601d8fe7151e34646de46ad81e217b42e985f1103e1c0450e92908c4307e43108a6f042603c40b085ec8c4329ac01c803506ae223211cc81710362a2c26c86fb0dfe08e40b08a7f0c0220bc54b423983f22a2c1098a6f14d6012c11c920d152d08e601c8035007618041ab8a7f04720ce4475879d1fce309c5498dbd151d178e3dc92ef08e612d22a0c25d04aa055c0a6851900e5105e049878a85932e2c1018b8c855748bc41e404380862a9a11dc6751579057e3a98f7682a33dfc70587cd1045046e4fa85ee81771ebc626882a813f0ea404ec15100e5026e40b92fd01de4022047c281011d01e67518970809f03ac2518c648087013c569804311020d5c1ae836115562acc5518abf0c0218142f18abb156e474c54e4043808601e4551405185fa4b1a021cabf00a2013c569815f105627bc628804310ba1a1404e809f13f6223c2228ab30d1202ec5614043813e026c0278ad300a2057c0218ad7105627dc63a823b05561c1410f89fb111e27bc4c086ad03f2100c42b811b15662afc1b5860106822aec07f85fd0c0a16c455b8ac30b46198c74542ab813e026c0278ad300a2057c0218ad7105627dc63a823b043e27ec44789ef18a21ab40fc885b195a1a1455f8689158601e4551811b156602ee05d8d2128b9046e201840928fe046c55783b115560bdc1b38fb9068501e6027807882bf01440278ad3159e1ebc7b390228087010c4a88aaa81430bd41f6939a80870c1c05089f718ea057c1839145155e0b24561878d00a2013c5698abf224e18043028ab31576010c55b40a1809e3e92028c051159e40ec56d407995a6182455f407786ca307c60d8075855642c2029c82705ea481a028cadb009e2b4c04f80a100a62b5c0288aab06ae01e436e840f0dda20ac563821f155e2b2c4fb86cf085e0bf44ed88270fd61fb41a587a70ea21d243a392bf04b615ec851405180a62b5c56d830700a22acc3ef804f15a601d41b080a7154501d60278ad30dda17045654051809e2b4c0298ad700ea01dc028809f01360274050835d10561ab44fb89fb13b631d44478def047651fc222876504420ee41068417126a236a029c04f15a602840298ab306ba472431089f70762276c6f8884a80a7014c195ccd507da386c33d884b05160c7a029caab009e2b4c1ab883900a61ab455982051a66) (ReplayFast.packedGroup 6 0x17aa37fc40922e5131e10289b285af0f2418e8f0d01a21b9c24882d687f30a6c5c682c997862daa01bc6d7006d0a6e0c18088835f288462b83fa811302245028489160e31845c38829148e06bc1648b8f187a2d2469b8cb7163e0814174834f151d06be3ef8825053632cc0d7429b811224ec24441af87f22bb40d78089140a12245838c61170e2d2469b835b12722e244c4829a87f306bc0448489160e31845c388251d9e2d2469b893917122624750429b971e0ee464f41b18f6e06c20d7cc3d076202240d78089091234dc5a48a05160e31845c388290592080c76e82cd15da0d6c21f8945128e24744ed89ff163e22fc5c48bf725c106be65b83f881132c1c6308b87108e2e3c14d8cb7163e06bc0448b49098e2e2c79f87510f9610b421581ab002a166c4d586fe8f9702245a48847171e31845c38cb7163e2c1c2638b8b1e7e1d4417e81af09aa0a6c41287f7106e01cc12a8f85091a343c86787cb21ad20de4238b8f01122d2414d8b0718c22e1c65b8b1f098e2e2c79f81af0ede1dc42cf8b5b040a291c0b281811a3a16fc1158eb106de2bb445d8a071a8a183445947f785fa0a141998401030216fa044c1af07622c1c6308b87196e2c7c1028847171e20941ec808917161d94717834d06aa2bb4028841925e23e5a044c1af07b64b6c14d882518fa022422a87f71d520b6c11580508fef1fdc41b40898efe168440381ab0392022263ed2db0efe107420d844b035617e6403859b0b4217e400a49f380e20b7412a8d0f280906be64b8b0718c22e1c65b8b1f040a0a6c4238b8f148e1b2c5a4859f069e0f245ad8f3f0ea206bc201842d085606ac00a859b100e0afc21f89451dba22ec57641af85fa209472083a70752095412d89f304560d2c0d781ab18fa0052365c82506da320c20c86cb10d1325e4238c96990332045b54c9f8eca0b3485e429b993e2c7c5c48847171e0a6c2444c9f908e318472e8b89171e2c1c5c383fb17d2282464f8bc11691327e6308b87108e2e3c58383fb135a309c24488251aca087c1b68050908f0dec2448829059202340108c9f16921064423429b98c20a6c5c34ccd8f6a22b264fc7df160e31845c38b8917ee07f264bcb8f091231846ba4c818c062de22d6c6d30b593196367814112cd0ace06482b298c332245ad8b790c0e3f52626c879158d31163038b78987f0bdc86248e7914e239c1134c338f26214a54dc24304822a6a617d27b011510e61b4821522c20c9a17fc4390fa214c20dac2ff03691d3e833874e983f209417b825d17a129a658b883116390dd61ba872e89df20941ba8835095a13bc53449cf904a2aa221cce9308711dde44d89cf0eed305e3a98b4a825712c412f8f9d0e26136409585f08a5b05842f7413d8f5e1a247b78a13142a285c6d28cc508e6158c4ed87af0fce473c3f282cb0a5a163c4b9897512b6228c44b84d1027a06fc20681031141304e3d788308b5b1b4450d926281cf039c2d64c0385ea2a72397c0f10e5e4bec0b04bf5871608fc3a64bcb848a270a561c4ab060927962f885ed1c3a50a40b0412b8256012a487cdc7063d14c621a89e48a1704fc54d43f190360fc40b0443d9092212c33f8c5a859f2f2c59542698dae1d32001c2950d8a1ebc13482cf1b02000c4e389c51b4a275c86342cf942628546d289db218d0a5636287af238221645098a111b4a271438385631d3909a63d782cf121e360400189c9138a28244eb883d1b2e1f92001c295087a068c45388e7113e25b445687af1d3a3a0c0018a071412369464e89db1aca20ac3f381db0462089a001c83f107a05e413485310c36225c001850a921f284450a8c67138a276c41e8e9d0fca14c42c742cf887a0a543d7897312f22b0c451890f10b232b46529193081a28441188c67138a0b3c41f82691d0510f614a86c50f5e216c44392ef195212d45098a11142a14c42b18da518ce27144ed8d65107e3a0c3f387e504d210f411884df18052b0e362895b1146068c34992ef0bc6134214ac6c50f5e0a5450a909518de0a745619506852b1ebc4ed8bf30fce0a546b24bd58f5e27dc4f789db18a22f3e63787e6979b05746884acf97ee2b3a5decaef0c122dea56dc27315af05e44594ad380c620f2567cf61173d176e8ff82b30bb50ca62dd84ab05664d2a075c0eb0512083c1b38328959710944394ac78ec61d844464ac39e1e275a55fd0452372223255dc87f114d2ae658e85b1163d2ade43c888c9567228c4464aaf8b023eaa555c81725224e3403940d3983a1a247528b8a8087010c069486d808621b24a0c04312812a9e0219134806b00d40218ab8820300d402181008ed3010c3b44aa3806a010c8784a89806a010c5444a9f808600d46f44437806a010c21b4a9b808600d48c7456d808600d42b64a97806a010c67a4a93808600d47f742c1806a010c1604a8f808600d47404431806a010c218494f806a010c4a7405d808601721dac04307692a2e0218df2892b010c01a8494950f010c6664a83808600d47cc44c3806a010c2614a7f806a010c7974099808600d404c403d808600d401e4a7b806a010c81e4a79806a010c6bf426d806a010c1364a77808600d45e643d580860f520b3c0350086059a537c04329c129ae0218bd494cf00d46af4a4d806a010ca454a3380863c6a513c0350086486a50ec03521a9)) (q (ReplayFast.packedGroup 6 0x293c585834f059a0b2c82f876b0d32284450a8a1918ce24a44ed888f09361fac69390f50cb210342058885113223fc46388d30d1a156c0e18a13123a3694825893d0c5e29c40a446999ede2df230ece49056e28046288a80825703140c18489023a01ec5028839060e0ca4632861d025518e60df840d129104ae76e8af3025618e230ec18309120474035807b140a0ca463083c90c9e164c3448b7f160a0adc5be433186ee47ea194c8250cc637dc2dd8329060247fc0ae40c5805a0cc434c8109168a2c0c0c18489060e2094365870f0e261874a3b80a30f5e0adc88b86a305fa2dbc3a8836f19d61b3c86c80c50902122c5f246cba08e1a8e0848ae919122d5c3038b688d33042441c818309d62db40168b6b0662195c32c8489168a0f2451f8307160636c42cf834f137643b45ab8885111a22dc25e8a13123a22ec8fe44bda1163854451433183061224084802d16d62d141e48a3f060e20e46a28a07140226c46d28c512116385425e86db09d60cc45ab8b031b620d3c667860d8d82026225ec10916da060c2448d45140231440168b6b104a32e45b8904316d10b2e16591e4825301c471b4109821220940948d05274904f63a49259100d04d60e3810b026904a608485c7027a3b749b484bd0d460a6c32985ab1dba042434c8a0712fa24748bd820502522b9c68d8c3d1fe504a6094860d153e3b7a34cc29b0ca6042461c8d45220e28141d886cb1fe512f676e81090db1126e4458ac4827b04247b981830eb61c3c351829b0212171c2448825027a281417e84bd1446126c1b78c3d27a639cc5008c510d32410c5ac46999ce628244ed8a071b4a194c2ff8b050d320b343d784030fd60d0c26f8cf2897b043c25e475ba08e12f236ccf2b163112f608493a489372baca0d8ae68213060c41c85c706620422101c82506da1064365834506860f6c8678d1d0b7e08aa094c029004a1772046ce4315e1022609c88688027019441280131dba022455486d91dba32dc3fa8ae0811302240328a0503061224101807a8113060c0328aad004202341bd80890026122425e849b040600845fb882502522ab4046843b15922dc225ec20317ee2d845af8b5d03fa2c0224dc06500262ab4412812901123b749b4818300421224101849b0c1a2bc45798f3115bd02260328013187a02221c3c2f1070e21ec431868f115909966058d950e661cd4177824f8a12140c1208ab681133b745728089168504f603d84888113273c77e40139dba01944128833069a20bc3898183001e022426d8489040632dc61e88ed11e23bac5fb824f161a2bfc57d8b0b16122b7c3a9829500f628140948b032356036c00982eb05da04f473d84bd138e102c2068da511ce359209ec753052a1424281813d10f625744ba84d10b1e2f22127c065187a32dc412882f0e2620cc00781830912080c1328b95169e2c941278a050eb642845e6c7511a59093e1018cb704ca2c9461e8b4f0306288c4788b9d104a20bc3898b9517ee3bac419834d11da003c044848906f6368c094875116e236cc2d580db135a26d46138c0b1b2a2484127904b0e661cd4176911b1eae142443f88f884cb080c4788bf7187a32dc412882f0e26060c2448265169a2e4c59193b31ba61d446d148f1987a32dc4128833001e060c2448021139e1d6a132c82510660d344768c3d196e20bc3898183001e022426d848904061c843d58eeb179a23c417582ed05d228146d1875104ca4f7c3f38295232627644eb868f1b4a271404c870708e61cca132c7ab1a4a26b44d78c0b13ae39ec60a85070a12140c43d887f12ea23e42c782650fd12f363d5872124122c8458b840903f923c60c184890f562094419834d11da30f44178713001e022426d8203179a2d2c47881830912209441787130e423bac3d5800f1b4604a43a891b7234e36125e6c7531a4a2f644d685b10b6e16e46138c0b1986412c6818c7c82ff24845f684f880cb05fc198806480271af44988d951372284448c90a7197e3ecc845801311cd0196032817f030604224dfc15707511d9e8458c731159040608081c282ff2fec5b2406580ca3b7457b8825194205fc5b241a5937e1b9a080c89d11a5019661e8edd26fe2c440c18bcd17322ebc0328b5313762e9c16680890d7a517c76e8af714b61d9c8258b831d4a410c2cc8c131ac638e450c85390202163c4b988a310f2050c0df81a48ecf2ebc4dd8ba7059a517c5f98da5142a276470a908b1b0a1fac45187671e691e6e2c7805f12f101965e688251bee325c3cd8065105d325e0c18baf179a2fec8318df70946198c83e85bb104a323c5f5944e97f73b749bf4bcd9912060c5e68bfb023a513c1ba938097f73224a2b4bcd987a2e0c6448b6503062ebc4128bcd011217fc3038cb916ea2bdc5d3837520863194aa54bcd904a00b46fb8fcd0b7612ac5f58bfb1799320e6288f6e8def1e7437b4c7d90f6406a62bc1e504552eee21788d4816b02d423042f985f2468a4ffc35b038526ce47b88ac93571d544e38a071c99251e0c090ce928b035c06e8ab6908f207c40d8d7d09921e9c6608749043e2eea41bcb9b174644c45d448298d1232b23fbcbbd203e44c4336cb7d0c122bc22f0c9e501a2206c2f0870110a207e41d88ed91055058e33f8e1d0cda4b4c0b184b88def12c437b8d8a898f0d5c26347cb9036) (ReplayFast.packedGroup 6 0x21a2050cb8f01422e3c6998a3b185a33541458d2a83cf0fe41b282f51d661adc14d8b8d11223f941c8832715da012c0f393b7121e01cc0b0808b1fa22e1c1418c4516b6128c2f3864f1bae2e2c19488071d32302487741e78cea0d9417a8eb30d6e0a6c5c6888b03ca079c1098b87105627c47578b89036a151633a8071102e2aac2f3854504d122461b2889103f707ec576489187d24a4497281cf01e237242f884ad01451ade14d8b8d069a162435b8b6b10be2d24583836115da073c07892551b920e4414480a325ca4a442ce8e8a91170584638839890ef073c11d8dc925ca1474051485f85362e341ae8b068f5b35cc4518a6a8f431af48538a928b132c7c14d8b8d0a6f0d5c583429f85362e344fb91c9160d0a4e1178ad683f70a6c5c6860916f1075e14d8b8d105627c46338a470f5e20f47bb853715ad064e71c88770e1207540afc87b2225052e413826f018d02be21d829b171a0dec3d0885f13e227dc6588bf31a9e02bc2038d37080a2e441378b8916f207ec1668dbd053e133c0ea88e6815f0ecc14d8b8d06a6217c4fd888f08820ba44f88cb1062e05bc3d08ef3087e44146a78917148e0e2c6cf81d7032602bc149853b0296231446388df110a227410585890f5a057a3d0cb8b06f60a6c5c683530f422de242fc29b10ca2e32417c0051a0d07ee1bd829b171a0d4c0fd8b8b0f4320bc41541fb86f610ec69b8b91104e0ecc174829b171a0d4c5238b070e4620ac01187a113e227dc4fd8b8f1962276c4478d4f1e0a111c1378db703f605bc5c487511dce1d5c6968a4d16d520be417885f11150b4648382d091170a6c5c68353166a0ba41d989f119620c5c4fd888f13de314448b843b172234dc349843f0882367c0b78933015e3f0a42fc685103120be59a89ef18a2404c81d8b909033209c4388bf90a611fee38887028ff31b2443f47f5853620ac5c646b785362f0c5c6402387720a6c5c68a47059a0d746ea882b004627c44fb89fb0b8e319c4ed888f20ae1adc15288b28fdf182457640f5860603d23f1cdf90aba0eb23f0c74d0e923a4c2be92148eb701ec57d40e982c2179c2f584ad01d201ca1ccc16107311c6e49882f104c91c4e5618bf08e1f1af46608d3111cd010632b80408db30c042f585e701ca03bc25986d31399194617582ed123a450448a82c1063915866338929233d139648088b0888b3a1c5b9415382a6331a020c995140e0102151cc31127906563f18437087e0654223420d99e21f92017c60f16d5008e1ae882b059a27dc4f789fb13b631d4628888f00461adc152820d087e49ac22283b110760f241dc88971b0a37bc46889750f4e15842c782a3005e06fc7a28651104e139458d8b3105ea0d9c95f8f03085e0d0c15890b089cb194c5e1420d86ba0b3441589fb111e27dc4ed82a5041a361441d8447032a1adc63a8023204e225c46881c3021e38d2152c3cd112108361ae882b13ee276c35b82cd18ea008c4fd888f13e2319c152807f032a111c41d83cb079237bc64d889911be13941ae882b13ee31d44f889af059a366411e82210c0a08346f28b688d6f1dac76b40238046009c11e42a5854a0d7441589f713b627c463386d91bde1db444b843685470d7441589f718ea27c463382cd03861b6415186b68db31f842b0883f11460f2c44646cb8386111a35bc3611e8d1a8e32c865720861ebc5098a11142a369463389171252276c71c904b20ae22344e188f512ca21e431782f1186a53a4286883b0ab61f9234cc1cf06ce0f5c20c84608ca32ba43298aec8c8727c40038987163d187649e862e823b0474009456f85b61fcc8694551903244622a4c7f90d6d1316041890c8937168caae90b1251e1adc16e81c924f1123639880ef13c90dde38884b10b463b4a1a7c5030ca2189a194c3650b42166c8c090ee83c3168c7ca8149a902386a095c5a30d7206f40e58cab100e214c15f8e24818b20e40c18489018a0474095921114fa2d0c08e8183091204ac0628839242201ec5028307065231945a68b4f18c2052426d940082932fcc6d28a151356557a095c11d0b3e2d0c7fe8ede823b04ac08e80c503061224183882510720d3c2cf882f10660d340a481e1140a0bf45d88377103605844b3825d1cea1fbc3fd85490cf215bc3584377904a0bf45d881491dba37842a886750cf24a448bb8e7504aa17b46fc83af075a10b414281ab0919078614d840906ee0ba4508901313be07845828a43040a2a3a1a7c12b0306122403d8a05023a0314183882510720d3c40d85bb02c2259c12e93a3242e36221a7c0c50256060c244807b140a20e408e8a1f069e131430e434f8306031408e848900f62814095882505fa2ec47fc8de1069e20e450f849b0c3b418c38d90470c0e18da1a7c4891072287c0ae80d3069d126e17e8307107231742df80d3093617ac07280e91c4210b400a81d1074913166f088251ff20bf45d8818309120f2418388390d0a0d3c2df849b0bd6179c5f580e91c4212b4201842d00e607d400a87ed04aa1d4442f449b8c9e4a446a28c871f090d3e09c815d01820a6c3e585b10c9e31e46a241498cc637dc83e85bb17d61312095c183091204740318bc1140e36944d883070256167c32184dd21c904ae9c78db325bd0476062811d0792060c2448307107201ec502832918c23194035812b0c3a))) (q (q (ReplayFast.packedGroup 6 0x2e2c35b875517121d945c38349055a2bb4017829b171a028458f891b0d9e39040b083fb085212ac4f6830504aa027a214c7010bde07e40688df906320b9c1d443fb82c201bc25985ef23b637e406183a886931adc5c5829b171a291c59a864310550a5e10680330142368c49d420d85362e340508b1f08521d440eb8b8f00662e2c00387a701422c7c21d89f113ee27bc10689af13b631440e687890e622e245c38d251b0242546bb87e72332068c14b84c50ad508363a881d7171e00cc5c580070f4e27dc4f789db18a208340198b8b0cfa386c3c483491712079e201909483af00cc5c580070f4e028458f86b705362e346e1882b13e227dc4f78c6713b6314482a883f07a2075a019c00700661fc41ab8b8f03ce193c35780070d0a0fec5c887cf21610fee00386b70f4e0a6c6568b8c86af1fc43f987931956316c33e906883cf1adc01987510536370c5c6403387f6193c0f38b8f00662d6c2d180a1163e112c4f88c67000a2cd41ab82c925220b741ec883d10161c444f9806286af0a6c5c680a1163e00cc5ad8b0706ae168c00387a71a4242bc3428cad1721112e14d8b8d01422c7c214cee3160d0fee0198b5b0b463a2c00382c909363e5489f81c90fd90b266408aec83cf0a6c5c6803316b6168c0f38e8b15da31ac01741e785362e3433b82c8806700cc14d8b8d170e001c3d386b703ce2e444158cad13ee27bc5f98c5110b6068c35e8d7d23be429c8c641e7800e1f1c0f340338066079e5c486b705362e3441580070f4e27dc5f98cef16f105360d182a1231900ce00387a705362e340508b1f15821f1c0d58b8f1722072435b882b195a27c434280050a922cd2003c0a1163e001c2258b8b08522e3c019814d03ce2e243bd86cf083e27c40028b351c82337c2a0874683cf079c20f428b8b461c4440041e783ce001c2258b8b00662c1c2148b8f01422c7c21d89f113ee27bc0028bf318a22cd411b8b9110e6434caae86ab094108de9a786c5214e294472181a3152d079e14d8b8d08522e3c003844b171600cc0a6879d039a118c2b78b910ffa1d4435b882b1b8627bc3278c511c8e1ad20a6c429171e2e1c11b8b5b029a2e2435f81e6829b028458f8429171e001c2258b8b170e08dc20f89f1000a2cd4019828b19be0fec12d82550b36168400a8073029a21a21fdc29b08f10a2e0508b1f08522e3c11b8b5b083e27c46338d6b135e291c3a8883f107a2c1c10290df1eca2b5a11bc03308962e2c2148b8f0d6e001c0508b1f148e168c583820508a627c44fb89af18ce32c40028c7507f62cd45c48e4121be35ac145845b08c60afc11b85370ea23c5c3728f3d107a203c7138ad68a6f087c7208cdf05fa21a404e8747102a1b549d8834a88b7112c5c585a3000e07340e48e75002a201c43e845b00e608ac28a8ea7102a20741a1428b85b61284145880688a7028458f829b1dc62e32019c429171e112c5c580a1163e00cc2d092db166a00144f8841e80670ec42258b8b08a61d440308537170e00cc3ce4537960e10a45c786b701422c7c1028e2e88a70ec42258b8b08522e3c35b829b171a201c22c91471ba910a6003844b1716114c2c484290a6e1aac3fe8462885316242258b8b029210a4429458988962e2c62d867b0b421e4c40384590d71114e2298c5b0cf616843c986b508b2201a229c4530a6e32ac3fe8e588a6f1684930931d0ffe3a32229c14910a64a14655444b889602842c4444b88a62e242258b8f05362e340508b1f160e20ac4f88d33135e34945c34453889628ec5c7444b800e028458f8a47089614dc5c8841f13e2190c6338cb1166a23542e8905508a5174635b816507a2210441f89cb02ee1d443b28b6b063a2e1c0b0871303f21b3c67587011e3a400229bc44b000e0a6c5c680a1163e434c62c841f095227c43188b3488a7112c00380a1148e107c4f889f713de190c63389db18a22cd446a84530ea21d945c386cf0e8e1d2429b855110820ec42a0c09d07520c145da9374813b096c12a8541002a145493f809c8aa3291c3b5888d1342225c14d8b8d1166154404090ab18e5154645687b50ba114de12d82550322005428a927f013a29b2229cc67107e20f43d781d785362e3435b8a4710b2216c0eb8bcf0a6d075e35b865b03ad112e22584528a6f225c4928f7688a72e243aa800701422e442a8841f13e2319c4e28e610c660ec41d3823f1ef1112e5c487550536000c5c6441f8d6e1fd2003c29b171a028458f8537000e107c5c583f98b364602003c4251722100c14d8b8d000e32a45c5400785362e341fc8b8f000e02844038751105627c463384190c650fe600383f9083e2e2c4038149085300cc655441f884a2e44156c40305590fe62128b9108060ab45c58c6b16d60a6c5c685a30c162d6a156c29b19522e3205dc41b1f15001e14d8b8d01422c7c156844b07f202ec20f8429166a00542cd8b8b08a62e3c0038d0688a7114c42640bb97220fe42c382ad05362e340508b1f0176166c3ff87fd160e0054930841d171e103c59a40bb857e0a6c5c680bb1715114e8c8884a87f3114c15690b117221a14583840301422c7c14d8b8d18a63b8a0f3c29b171a1adc41589f1135e2e1c6b08c67148e2e240318ad31ab60fe48c240a183ce0282448cb5b0c0a2de2445c76f112d0fe66a68ada8517073473a428381ee) (ReplayFast.packedGroup 6 0x1d443bf8f3f22ba2c6a22dc065021212245818b7109d60b3482187af1912284c2cc8b57130a137c2fe4203805a09f41be806502120bf41018b4484fb060c13e4453821232dc0628b1a84fb00b41be806502122da42448e5516de2c0c011882508b6117458d827d08a638c48058b7088bb00b4011837d00ca12240848e5508b62da45b78b0308ba2dc48908a13136236946928bbf1912044222ec37d00ca0424229445b82122da424488251d22328476e943888a73b744128ca12871112e2e28ffa872b0e5437d44359c2a1d9a214c2e9028a2404a21441f804a009c18e437d9072004a1a3ca0516790ade2448bac855b14242818ab6815f3874057429f855a3ad214dc74d0e9215f43c54175840a42dc263831502ea2a2a14bc2f5068e47a400842938dae47b204fc90505da027a143c22703b6002c6aa428186ce0bd47eb8d0921a108b6369881514360d9c00841fb85ee209c1b3842f1a1232f4867834483b31b444db41d785da21fa0c8c7090e1a1b1c268416385422a5a095c68102c503a60c0801a81b31e9c81f40a1881a4632011c29b171a2f0c0114085a2c212cc3808213064a14b2033c3670e5d011603780ef0be216f425b403385f20762011c023025500be94880ae80472dac0428033170e1af402280071a5a019c5c7400785362e345c38b8b000e2d2401780a1171e1adc3b2829f09ba2fa44ed8bf3239e2e444d48023166a4afc3d391e11a6a4d540c891e311cd02866968045808a2e2c3a8829b171a001c5a4826f17221ebc05040af82c2479c07440458ea20a6c5c68b8b000e2d245c487a9014100ce14d8b8d010a2e2c5b580330ea201143cc8787051a0a045c78b8900062e440118f03166901165b58085171600cc3a884b1000e2d249488f9d160e058402280af163e49540fd40af85362e340578865166a27dc4ed95531b0a2e243d387af17762e42022c2cd05362e341ae81f904261bd458f84d910ca0114685403389620a6c5c68007169200cc9488f9d0be22c1c40d816101a20d7438081f904262c7c43285e113e2075c5c740338962001c5a4829b171a2c1c1ae80d9045a1c0440a881d0da61b442e994df00660042116c00716920a6c5c681f9042208540b08b1f1e3e40ac4328b8f01a227c40ebc3c923ad036658384b1000e2d246658fa30c7e206c10a8b891e3e2c7c15b8b8e810b2dac0428b870e2212c42d78b890d8a168c27984bf005e1adc14d8b8d105627dc5f987070f4e075c1458287251d02160178b6b0e862e3c35b829b171a02141be8dd4810b001c14d802f16d61d0c5c78b8d0d7a019c35b882b13e226bc26d8b49148e0ec41dc83cd07960f2459a8b1f0526370c3a8876f111a017c4ac80850dce127c004800b119611ba042c2fd153a2bb414d8b8d005e1d0c5c780070d6e20ac4fd888f13de31444fb8bf313e21af45a48a4703f20c9c1968b07009603cc0428e9925e612fc5c8870b1a62429c1168a7f081a36fa042c4a3095a0c8c06c406785362e3435b882b13e2319c4d786db148e2e2456991851ab608bc56d403381ca022c1bc402f8256019c0038b49052e2e4438b8033005e1a1420f89ef18a2404c7218b3517120bf41998085170e1c443bd8802810b1a14042800716920a5c5c8841f13de31446698b791c4631cc5839013166a00bc0198e431712235445189f11962319c4d7812b0d6e291c7919045157e29fc5b583cd1082193c1cc8b1f040a0b5a1ccc16123ce0e62095c29b11222e32042cb8f000e2d2414d8b8d052e2e440338b79005e1a1430086050c122dac5ad8aed228a021459a90131432223c42f812a852f42c40178a6080cf2de4019829b171a0a5c5c888270c0218143048b6b16b62bb42148b1f00ce10d2214c42917120a5c5c8800716922e2c0578b3502962e3c7248c69083d10d607893af06ce2a7414483430e5e472a214c2971722488c858434984b61b3c66b4023800e2d240118b06855f0d9c64280f722150ab62de80e4852f0a6c5c686b710562e2c3429074841b0bf43c58077928e0eba019c033086a01da0ebc5a30e22202203bc033012a01da019c4030d0a001c5a4829b171a42c45c88f21160d00be3d3800716920a6c5c68a47005e2e448588b790f9e1f4c5c58b8900662e3c35b87550c0a2fbc415403397160a6c5c68007169200cc5c38753014334d45834033800e2d241f98aad163e02bc59a402f960e001c5a4829b171a0d743d38cae800f00cc0508007005e160c38b87da81430a6c5c68b790fde001c01790b1055e21ac7cb402f805e306c5c8409f8b6a24c2017c09f041a0a5c5c781d7005e073c050803317161adc1a482ad083e27c4633884107620fee1b5845c859301c4037929105921ac204fc20d052e2e3c0eb802f039e02840198b8b0eca2e1c3aa8b890d9e0d243b5876d148e193c04f85c711661ac4180816501b201c4164c543201245940b040d99f5e27b204fc297171e075c003803317161e9c3b68b6b0cba107c4f78c5110b621640d18550805f0a6c5c680a1163e00cc5c586b70eaa2e243b28b870d9e0d24156876b0eda291c57682c9013e0ec496d83fb005e171c25988b30e0207e448d80d887f71adc14d8dd517190b265768b870d9e001c05083fb05923904948816104aa526c1d5857d1c1233921fdc29b171a4b6c33a802e813f0a6c5c680a10066)) (q (ReplayFast.packedGroup 6 0x8a28dc51b0045174e7be80228b7716ec011405d80aa01721b1c00b06c5174617a92648003000454341fd8f5607f22e4c68b1a290bfe15d82fe8b3f0dac762420d91120ac20fdc20d06d100c601881fa869f16ac1a74025804a251224ac8270db900a60148494804f009c5414589805229ea2b9c02714dd15be03886f0845b0bec116414ba28a052a1b8c37110ed155601389408aa30bf43c5454980c2155201fc071007d0c0e5de824882570c0c09543978f0e0e5a2a1d4e7067915069fa82b08a6f53dc15b452d94b20db2281c60106d113be41392f689d3192401144df8c022c6a26ccb2905620d4c5a94007800e3eb2222c00708891346003886c8997001c38244c5800e400a250c00709d112260038e528907001c6b64475800e11d2034c00700d111e6003874488df001c84b445d800e301222dc0071349114e003928888a3001c2e4444b800e4c4221cc00727c910ce003940c873b001c9eb437d800e50921bcc00720c10136003804c86eb001c770436f800e0de21b6c007161d0da60038a56867b001c5a84331800e2e7a159c00717490ac60038baa852f001c5b1427d800e2e02138c00716e509b60038b2684bf001c57a4257800e1c7a124c007172d091e0038718843b001c38e42199c0a179a106ca3f0c02290a101c13f111907ce003901c83df38e462641df800e369464e882b1ad905660ac8091012a10bc17e803112d64a9415a820c82b342c49794151800e1e420a0ceeb105627c44e2873516162e4c85b8b228247001c5d58b9f259a2e5a03bc59d09ed00b621782fd104e00b41a5807703de3c0c158822a80ef0bf42178827005a0d2c03b81ed05620e742b940e9800e4f1203bc07705fa10bc1d78827005a0d2c0748159254903a621782fd0062024c04a80e9045501de4138150805b10bc17e8031005a01dc1d3402d85fa00c4217802d02460ad44b541238ae6098403690ce805b10bc17e80310246095c0164123a6b203a2016c82702a2077c17e8031085e05048fc802d06ce0432016d0b118364afc12882fd006210bc0a091f903e6042c091802d002907ce413815121624afc9a2810c81d30e9c07483ae805b00b410181f3003632f20f8c49123b9071618289be813b1d2404e874683130bf42178349216221d20c1c00714ae2cf45cf8147027e0ab208ec3b103f23d2205ac0b508c9001e61e800681cf06f409840d38062008a062c73515361cca061c1f12029004e35e9025178d003e0a2838e800f001c2298012800f32dc0098007018a20946508b1910662c743038a5c800f004c0c18489001e281441280d3038a047403d800728d61d6c19e8b230d9e06242dd907d0cc6039c180882103d2030a0c4ca31030612240078a050026008c55c86891f060862003c11d038a034c0038247043a0622123c37508a108761ba81830912003c50280130772102441282cd19b64ef401186890b62277c50c888f087e0d6c51487af04331a8ca95411d843207140078183091251ac10e811d15f508760078a05002607140c1848906622c7210cc00f140a004c0e283b90306122420480d306ea2c145bf8aeb059a0d6c21f81f18f5e3bda0e2c0071686034c0c18489168e003c5028a0d06ea54ca069c1830912004c30981c501a6003c50280130306087424441c5800e060c244800f15aa51aa069c007104a0d3465d4007802620e40c18489001e29f40f880072422034c67c835b01f60bd492a8a9d01e24a6414484ef0be1034e511835b1619001e53e800f140a004c41c81830912209410c883524221024003885d0d0a07140694007802620e40c1848914fa48440078a05043a2c345ca90ed13761af45298a23077210240f88a13142228646d28c67122e223c6ad93fb233a4fb42208271000e14fc32781bf00860e6413688fd03a61f0c1248707071e132c4e1421d8772102467c8c9f059a10fc9168ef684330da40f8ca7d002620e40c180c524b501964d98246805b160c4cc400f805a0194007866317d5003e032802d05fa003c10c836906da0dbc10e8c2503e23e149598efa83e3019400782fd005a20942dd882104320db41b78369043a3094892834b03e2057424185ec843b08641b4806506de00b4766842b002a08746fc907c843b198c80b421980ca003c01688250432097c41a87151ccd0866016806505fa20942dd8821104a37dc31a88348407063c2004065830601920efd345036e4afa0a0c1ed00ee07ba032c0650025042607a925f0866087207ac6d701e902fe691955e80cb00b461e88390912008c41280c500ca32e405f8f83164a2bec632927714d102fe0168825197230f453e802309120bf41b4837519b61bac05f8bf702824a44714821325f60c9c04287511e0e04248de821f0d124e0c4189306821304245bf414185fa01c421c4109805a0dd41b482fd104a2f440da8b7d03da50b49ac810c817f00b417e88250282307c5e887e103bd019661e80c500ca32dc59040659072019436d8c3d023a32dc92d859f1dba54ea032cc3d196e031458b402d86fa01940848203005a116c58d402d84322094016827d08960bf41b48c5f052e49ec15980be88b7019421d80c484330dbc0c1848906fa01941018825005a09f4225810916d239546218b0300460bf400880ff0216286c36a88210916120422d81ab09ae38b43a38b6d0432) (ReplayFast.packedGroup 6 0x9f4340801518360b6c15b845f0a960d94136468184fa0fb419884790d52072436283ef04e20ae46a1810d068e025434082b70a9609b41b28f490722315c1098c2f06811aa615c86b28d3f18c431a80728afb2abc27d43ed86621b141f782710afa0fb41b8859f88f20dde1bb81f28afb09c42be8347057209f460d82b704da167c33b854a8b3f09b4138857d068e1d4415c827d18360adc2cf931d0a95167e69693568afb0ae496d83d90cea4a1c086454b800e11e415885c3000a152c14b44598f8e097a1f7c5c704fa0ae407481cf26861d6a15cc751057211e41f788531c361aa4353814905ba3d2a15ccd33057111562ff827085730ae438880a308aa108416d8f9703e5115614b875104fa17fc1388455002a166c2c1887d2522115e74581f288ab07cc1b5813485730cc43a883ab23020ae43d387b910060adc16d90d285731d441d5918106620ac436282b9002a0b6c7cb880b0b460ca4353829704da04341a3800513721e421d5c59b0b06200215cc09301221a7c875923904fa0a2c16e82970bfe07cc138809b0b3d09ae2cd857d250a2f72130c26115b20052130c1c90d6a168c3e6410d8ea20bf420c8d4b08f209ac08687f510d20e9c0aa826100e60b7412682510bf200542e985830afa1912130c41905fa04341d387f50b4215dc00a863f0d5d04360ac841905fa4b6c22c810d075e44942d083450696115422b82b904c21ad2135c7511a9611e41d592db04d6116640a8db503e50ae616d82b9100d09ae96d825f04fa09ac16d8809199109ae96d85a102b21bf435a81c908b209aa37ed2db08320bf41308455154109862d0880707361f72086d2db0b420f6420c82fd0aee09840f681b50696115c62a810c8aef0b6c15a880687571d446a584790ffe106417e825f10d20e9c1d582dd05b627ac72785768757106423181cd0392006c4f583ab102a15de2bb86fc90131c443e343ab8832118c0e481cd04d60eac40185778e221f321d5c09505fa485415a834b075600749d8426b8bf200542bb826a8fff10641b283d719ce117c10a821305b6098461f40a981ee334405447f18b361fc23fac15b0c860ea440f86468fe318fc35847ef8c6647ba3f6c2970fb717fc13e47d38b4630323adc5ff052d1cb6301825e890b121480647298d0a191a1c9c5ab0eb6195409f86cd125626541c9872d0c591b362d58f5912021b343958729138624ba3e7c92b14261f3a3e8c63310911f3e1c6838b028a04fc3938243111a218c34688a282370fc408d455d851215748d947cd84fa1f1e30382968f7b0b7416d929100e642c40e686b28f771a2413e47b59b6a44b49a3479984621faa032c29d00c91e4e45187788f2333b413e466393ba2942324c6630c911e2e00384a08f0f05641a347798eb21d5c446475b80be27443bc4745800e1222398c4ff0c8907660ec815c8e5f24548af46498c9201ca38fc3e31c7e321407b906706591c7642588490c92316a38dc35504bd1c662d4827c8e2f218c9278a110b6e245c1c68bcb07151c4e2f585bb0e2a1c4c2f347158c8a52c401147139e6637f4a6d86468e0b24f444c46fb8b6209f2315c7bf0f821c9431581450def04fc559400f8e4e003c4c846f591021c22378c9290de2142431346f1925224c41dd82ef13851bae3a8805d11f64f2236ecb4f182e2d3234dc69b16fd1ade0f986ab80ce518a34dcb7d0eaa2e0a341c33105661d4c124420996fa1d4c5bd41d58ad22dc20abc3310eaa0aca02ec26f02ae1a6c3418b17207609b459088cd164a44a47ae882b26aa35ec4f889f703aa26bc4ed91cf00ba361410488db11c6089a352c605066d1a6e3418ebb04d9055e81d81568d2f1b1488787bc8bb71b143dd8c488b870ddc19c86f689ab194c6ed41899f3a4dba0abc69b0d4a2c5401686cf0d4a2c5434d8b290d2e09b43418b17164a28c40698827085e0bf40c487d123c23aec41589f113ee319c49489db235a055c58d8bb10bb6058472085c309aa10047f385252935055e217872101a616ac32991072372329c1d8888d197a39044b2813902ae18a431684691d3d1a963418b250d362ca4a0b86a504de2c8a352cb2904da5124730469b8d2e1a0c0698aad162a09bc591869b0ea21cc40b28b1d0b621b141368a311e321a8e4f8871b13dd1a6e1368d2d24091a5e34b8b1c8ac3194c2d585608d2f1a5c89487a704da1a6c7f3860116360ce4a6b469b8d9e09b43a484df0d9e12c45314697963244241364683a3361a0c58e4239847242c2341c26d0c12029c57046818f9a2b2a339c5ab204a441a338c2e9280d14e63f385390fd519be0e586350d6119ae2dd8d388cd333146d390428ad716ec309864485ab15ac16a405d80b201722e8c3650ba10006175800086471b5419140c7904e031a1fdc41907f517a62bd85e88b9306fc2e4409d85260272001c755000508b6368822c81fb01b407e46198c321a92325c6190d05006e30c801a803b186400e45c58c321712292c6190a4914a630c85288047192c01146458c8a008a323c647004505760ae80228ccf19ac01146658cde008a331c673004518ee31d80228c831904011415582aa008a0adc15b0045145e28b80228c9319c401146438d36008a31fc697004518d633480228c67199c01146318cca008a309c6630045148629080228a27144c01145238a46))))) (q (q (q (q (ReplayFast.packedGroup 6 0x746780822683531d44007868302ae0ac419882b30eb209f42d480b7020e34cc19e82b70f521b141b486891ede30d45098a1105ce369449485ff052e074442881ef068e0ccc17882ef0caa06a43bc41efa5a647bc257859d0aae14a400f86d10f2d07461b4864f0cf60ccc1dd834702724b4c1d4410786621b141b480d3104e34cc6d188490a020e7c1f98531067a193c3ec826d10e20a441d982e90d0a24042728995080e0eec2858626816f003c0ab82b1016e041a0d3c87f12ed041e3a88da3068d02de19886c5001e02dc15b8acf0fda165c13e85a905661d640ab82b10d060da43a881071a660cf46c38a131422369422e89291da20bbc1368233095e155c71c84ff0a261a24491410786621b1400780b7056e09f42d482b30eae1d640ab82b106d2193c31986890de2163205bc55904fa16a4198800f05661d5c3ac868302ae0ac41b4875101a6209c6998da310921a741cf83f310e20cf4327826d08060ba41d986cd0d8a24ac2148d9f071604fc1218792804f0d6c1aa833d226e09b2007c3ed034e003c1388027056e2f5c858402784fa170c14b86850571003e81d82b70ea2043400783ed10920ac40d386850662001c1b6827d0bfe0a5c38885a3067a0da40e88027097e180c05b4027868e390c50985ff052e0cf45088c67237224742d48c350ec21d8c1b484f309f612bc025810f016e133413d826d08b60de4175802505da009c18e40b79c86284463391b9158e22e450989850b5230d42fe92ef016e103408341d184fa1b141b48d87142628446d28c6719da0a5c2e1827108ba46e417882ef03dd06a671c8878834f1d44086800f034e0fb442482b103520d1c0e88819056d074613e83310d8a0cf442a80071b0e284c5088da5000a09b467682970b461c4414583ef0d6a4d6c875822d00da07420d4c27d06621b140ac82b7000e44fc14b81a90c8a09842f386af0b3637f2261cd9b03e511260ae8646884345bc0f943ef8b461c44896935a850b168c403828505bd0fb623c800f18d9069e00787511092069c23c439384fa06a67b78da719d9069e3a8810d001e0ed4198884905621d843b182b7000e06a40d3859b076a0adc36286af0d0a160c42c828b04fa284c1d18296834f0ed415b881f102e0cc41c981a683530ed40d482b687271a1400a81b9036e47341a541a7876a0adc003800f021a0cc43a8884905621d8c3b081a7035306a414b85a30e22487c14541a98d8a0cf41b4827d19da2fcc6d28a151ede38342dd839304e1069e1da82b7000e0cc436280150fba0a2c14b81a70806216c5098da50f21069e1da82b7000e207c40b833d066206a410f822b1aca07b45f98a151b0e0d1c0d383ae835306a435943b5902e40c4686400f801e18cc33b82711c360cc481d82b70c9e043419e80070f761b14131836906660d3e8a28346866716ac2048863142224a41a786f084c3115414b400fa076043423c82b7001e0cc4003826084f70d9c7e342618d8a0ac43b08763056e166c2ac80950c9e0cf41b4875104c209c425082fd0726369413e8ced052e1c441458e850b0209ec06f935a84f71c44327869f04f60a1419984f3075a100c252815d23b21b4c896845a8727281c509866284c3193c19e86130b8609f47b78a1118ce35140f9806704d9003e3a8800f0d4e098433b929108f2170c14b8393089242c21c9c27d0d0a0adc15cc331000e36ba130c00f0d4e1a14327810d067a098406986330d3e0e4c15b426186621b14138827d0b521a14086833d06d21d4481d82b70c32001c87588010bfe0a5c388847904921d743af9145068e1024378924c801f003c15b88270571080e7848a1c81bf01c4036864a801f098400780df056209f4138864f021a0cf419882030c621a7c1da8d45108231dc13683b105ea0d1c10a846f1f020c9c7e78f84876b043419e83310562080c1c986910d262154503897d0f1616a41b4875105fa11bc7c2815b002a0a4412688a30aa22b1c144916104da03742ee85ff09221fec14b43938562215491f834705fa11bc7c2815b002a09342a883b10e89080e2d483690d1248fc1a3846f072609b410183b1079a2b1c1da8a11125246bc31443b598e62a22101c68912d2080c42043938d120f246a2896904071cbc50040df8db609c413e85a90c9e043419e87df06620da441c903b0c66386c33d8aad056e098c1a386890812037c13683b305d20e4c1f6834f0e56266c489838a81bf0a04074400f84c209c413e85a90c9e043419e833106d211e412484c5207618cc70d875d0ebe0adc34483ed228a0d1c20486f105d20bc41778a1110c61c9c3e087bf0c5626544cd897d1226037c1c7800f0405037e2d483b7076a22642c488ad116a17742e480de87db24044ca86290c4e04e4392924f080610246ac8346857314c443842618c9e0434309867708f2170c14b82b1066209f413081f300ce09b422d8969056e4bcc1a38005137233ba130c7a7000e0adc2988872821b0fbc138810d25220b741308f970cee167a130c3ef04e2043433b84790b860a5c33c8675121e09b419882b10ec24a44131861306d2100c2128419056e0d1c0038005077e0ba44dc87cf0d8a1c5c1b6870720964d3c480868f0b72130a086c2b91a86097c086842104c104361f782710ea234b41f683310d52072436283ef04e20ae46a1810d068e) (ReplayFast.packedGroup 6 0x19dc0f984f90bce03bc824871513be45cc50886bb098a245c3c48bf4817f19dc13f827d05660adc14b8677049207cc27c85e701de12443d7923b09921d44006866910a2129c19992d2808b141c02285bb066e02fc1be84f1a8961c5a05fc045066e141c78c89ef18a20df42dd8689017e0582022c0450cee07cc1fbc2570db109fe33f81f2808b141c0f9827f0b760cdc2a289f113ee27bc4d78bf318a2011438b829f8c0a2d9a022c33702c216ec40d86770de209743898045053e2f7c5b384f1173509fe0f986770a0e13e42f380ef0922412439287150e4e1e248f58e1907ee09fc2de47278e4e284c2c58537106d1c9e4d88c9d0a8a355a392c6771c26179a047c851011e1542282cb2b16aa14dc28247178d1215c20d4cbd3163a06a45a3941916651c4e12e8e410806277c5b38847173506ee21681ba897332a425c46fd9656417458e46f18b76058419b86f10de61a2405f46f382562e8a378cb2b1646448459246dd839632ac4244387870e0d5c8f5849124491a9681c836c8b7b41248bb874c8a8b18145a1886516310a7e33b80450b7a47ac3c492d306660a7c3448d2302c2039427c429f8cee47ac9698337053e09742a28ff88667146c199916501c919fe2f386d909661bcc96a467d8b463c2c35c8187109917869698305056a3e2442843e58be212441ab40af9bf217840c583e523ee02ba2f0d1eb1fda01b405745a580ca305225ccba913be2dfa20bc5bb0e25006e12884b9082e006a2cac8110c59162e2c58b4d168e44845a7458b8b162df45bf91971665162e34489df202652848908b3a8b0303c46bc455993ae100c4e28e331c7d141e5228506865b2ec4647832c8a0f0fcc2ca86771a5a078c9108fd70aa6153c78580f10be113d60038d7c8477073c11d43898832073c7cb8a2504760b743eb8a6c83df52f487d8f9682570c1c0f78b550a6e04aa0f7cb9b0d7e1c8415b81ef1cde41ca0f7c2b7066e182433b884d15f207bc62d412b97361afc15b85a7105627c449883070a9a319c3908161071204ac5898c6d216d0e267378bc1175d0d5e33b82b706ae2e6c41589f1135e0e1c6f38850870f32c418385a707620e1c06885f1095a4b4c2a68ebe870f36745894357860e2e8c51d8537056e1e0c1ab8b67096217821abc6a5056d0cce2dd85ea85772d2c36e86e2856b1e7c0398e1d0bd6062c428428f90220e24314424f8e4200341b48733049e1cd20f0c2710b561c84006836911b2240492789c9132a104439a80c50caa215a0a4c685227d04862048863066628441208120804f007419e87b90d8a18cc33b82710b56386c131864f0e4200341b48027120224ac4e387331d0614248a2834708120ccc122868f0a0d009e70d87951b46386c1a382e90b1609b200ec01d1a660a5c12487b90e4200346358271247a09f200ec67f04be1c84006801d004e32ac1ab81cd03c1009e1b6913710a6352c699802704da0ec41a390290491007633f804b06da168c3dc88550e42003436283690c6619dc70d91c7029219f413882dd0f2a43ac2d58d33049200743ee829105760ad414781f9184626b46288c27181636546b7904b0e663a0c68182e708e60e1c8658346803b092413885ab0f721c8400686c506d215642c084f50922169474a8e6b08d200744d68c51184e302c5d9904b1d060e1c4f383468cff19fc62d81cf0de2214c35c87fd0b3626f2378c1cf06d6455233fc1cf0cf62af20f7c0710cfe073c0f7854f10911b36442899c8d532124426828d0c8a191c5ff917c8d4f14843224507868e0cc4006873504861ccc1b480c50a0e060c1db904d09a11a7636786d723a1119e318869f25ca0b743c0835108cd1a5640e86d70daa3a22341c51b0e991a068a4879c8cdb05543318ea902b9198e29186d50e8d18ee12a949b017618ec5f3462b8a4202ea2cfd4d122ca00542e986430c890b9629080fd22ca0b922c6c0810d29152e96d81c48a631ebc15945298f6e3332285c6850c8913963a384d70a3601ca214c63310a5109e34486531cbd0fb634485b10992109a172c69f0ba60ae6290863f0c89089e1ec83db201107be70d86b883d307bc0f48f15087634cc34d882b13de31441138ba300d63dbc119c6130b763e72113cf15105627bc62889f717e6089c3aa89a683df07a4025843b096219b478a882b13de31444fb8bf313b61b140f78707097e13d42c387e5044f2ea4586807b046d07be3dc8bb883d30c1c25881e91a6607bc2f841e9896234cc0f78f9d103605848fb91510e0227ac037806d042e07a43f1839c83df193c19882b305620adc13e8e5f0d12184a0d4c27d06b22baa083c2e9016f056459f400f85621364656400d801e055c158800d179a09c2006c751001e1a0c0ab82b106620acc3ac827d0b5202dc08382b70f521b143ab83691a660cf40d4846f068e003432786330d120cca006cd33067a003442841a98ea2003c341815705620cc4159875904fa16a405b81071a660cf415b87d50f521b143ab81a90c662144006834725a61fbc1f2875b095e16742ab84ff0a2e07bc11f8a630e72206c36989c90892285493341ef85fa0ebc0ad815d05ca0052006c7a90d8a09f42d483691b0e284c5088a151b4a11744e28ed113b6384417882ef04da0a5c7eb84af0b3a155c6b28e391ac613fc00688830e7225e447482430b1e)) (q (ReplayFast.packedGroup 6 0x47120d3cb6f0d7e2db20b8c15b0c86191a095c9510041039e8a28021804204ac0b881a70352075419e82b705660d1c20487af10b6285450c89db111e0e743c1834d06da0d6c166825f0fd60a042c3806f0cf612bc8f58fe1029e155c1d883250a32110c50d80e683ab04ac01081a702e206a475d86cf0f060d340a9828100de19ec2ce84af029e155c6c6851914360d0417f941c8353075400b818ba582150c1ae884e82e3008409581a9067a0adc159827d034e0d1c0ea87af1b0e285450c89db111e062c3d78721068e10241b486db10720db41668c1302e214e48c5877683171e0c0c541d5856e0cf41a38409056600341988acf212a28544ed8d8506d906a600b93cf002e069c0d49521034e005c0d4847703aa3da459941d5834e005c30081a996e22d147b48b30834f2ab4010418b8c6610a40a28fd7073905162ce84af028905d634685630c4d058e0d18162824f070c8ea4021802e01f409584db002e00840938369067a0acc138824904fa0d1c2d481751b0e284c5088a151b4a276c1b682cd0fd614e435e8e392096358c498858f05e2069a0bac531024f008400b81270a86005c2608175166610249628ca882eb005c0ba8a13193a472442741758c023802050c5390351008601080a082bf241445680b912963fda0a2c51b0aad023e41589f1196226bc451817511ce478c0479110824f1ebc00b84c08143005c03e80a10256005c775806b024e0da419e800d06620acc1388249068e10246c389390bc6284c50a8da508ba473c24182ef05e2057a093c0170a864fac00b90e9002e130426d8753024e0d7423880171605049e3d5882b195a44c47bb89f113de157c29a858f138a31444b98e7b0b1625940ee40a18256005c0a280a1024e08245bf4127828a005c09580a1001a18040ea40a186f6136c77580a106d20cf419882b7056609c4567824904fa09b40fe82950b52062c5098a11142a26c409389db1aba25dc546418b866216a41598acf052a0da47b788611f6622b404188a7129623a409389b90906239c1438de3138d049e4d789311d2a125c08440a1a79e01ac0c58b4716fa2dfc5b48b7b163a0a5475d8865024e32a46568bd50b5602820c5d0830c02062a093c9f113ee27bc4d789c509c6276c6288d77024d062e0c58b6e828b051419e800d06620adc1598acf04920db449c85592aa5051600b93cf002e150c26081ed16fa08240a241ed8c0207b20a2cb7b258a05120f6c56908fa34d458141e782aa01ca0ebc5bf002906d6321801483531e6c3f5418b8ad22db458d86bf1d7620ac6bd89f113ee27bc10381ff138a276c6288126828b1afc17b83e3105635ec4f781f918a20c9c0f382ae825704ac14b827d002e1152095c01728c5049e6c090950f5646640d185a4822b174c224410985d6075a062c369001a0cc43d480c48187051497340af85d224f44e188f91ea22262047c3c71515011628d8023003719b40ad81aa802f141c33b80172076078c0a585df109209bc70c80730f3e062c0c38d131c32495a00bc01b015e011400b878d1a59011633586770e86168c35c81cb038e32ac30c9143012a160c14240178a0e006c00b91450cd6023c33b80c302c2212402281148187006c05784f901de32ac8a183b101a2451428392b71d76030c5e98fba8187006c057866b0b62141c8a28017256e13e40778cab22860ec4068860516be2d7459786bf0ce102be00d81f30cee19f2047c33d056e09b413e8347098a0ba437f404f963a1a2416740458cee21346fd8d2c803719dc2838045009e006c40d881702c2023c25885f1285202bc19c848d0e6e01cc96b859d03ca497462785e90c7902be0228677011e12c42f8801b02c2205c02785070d420dbc6fc91f7036a062c0f68feb075a02bc19e82b7056609b41b680c3068d02be2dd85a7066e02bc2a68ead174502be3449502811f006c0b085bb0b4e141c04782b7056609b413e82490d1202bc1a382e91bb902be124850704da0acc33b80af1522087c08440bf83f238f2057c24905660cf41988acf26660db2047c507003616ec2d38045066e023c2788b2b16aa14dc5cd854d168220ac1d989f1025624c465883570dbe3c32047c01b008a19dc28380af011e2cac29b8b9b105627c4379812b070d023e19b850702c2023c2dd40af80360cdc0b085bb0cee01142838ebb011e2cac379812b015e0f92047cebb105627bc62886891a463aeca81401b808a141c00d839d0a0e011400d86770bce128c27c80d1009e141404780ef01ca025c05f91eb0f121b5c12983e70fc207da05fc0450cee179c27c8f1f0a0e006c06884910a0a105c2c58a131362327405f8eeb10560d4c15d408f89f20344283808f09e206a205fcb2116463d7474a408f89f2141c6fc86770c8e1a14a258570803719dc2f384a3095a13e478f804f25a602fc5f080ef01ca178415a808f0036165c31f86450d621214093824709f502fe2f384a3095a02bc6fc85e0808b141c022833d056e0acc136827d017e16ec344827f0d4a0d1a13fc1610b76207c40b881b04fa0acc14b833d0cee09fc5098da506660db412b87af09920fb47088c130e1a03fc1988751043e0e541a543338b7609f4159829704921324334427f8d123dbc6918ace817f011415b8677017e09fc1fb843884ff0cf41a384090a0e09b41d982e904fa) (ReplayFast.packedGroup 6 0x3c8c00289290d1239b44ef888d1526258c43c8473248d082678a8b1a83ab0f447de8dd4835331fc031805d1e2a370a0d2c1551cea006a05ad2e923e23c540a5882b13e226bc66e80b508e1052e00b8540822f3ed491840c79f6a246451040b5840a3b8c4f889af18ce32c44068d6b1396437c552888d0b12069200ec3db0351006600b8b4b1732018c5e04017802e34cc00c832b002d006600b801d0cee482c05a836d04da09241ba834705d2082415980190df62f6205ac01d041202d200ec0171476007405a824904e209b41b682b30662131469289ad022e0adc6f68fb5018e0d1a08bc0b505660db41988d25135a302c5678c15047e1c641b68d25135a2f647da82e702960d1a00ec01714760072018c35108c50076018903b003a0ada018c1d50062045c00b919b16ed045e307811720762be2018c031022f005c0e7836b22aa52f4a314031806209e45814031a9f245140c7803115d22b845778ae305d20992018d14520fe063c02587df002e10ec75c860f147e2c6c5988db105d200c42dc85b704ce26b44da886711e624841518f2d0632242c08b82d284cf0ba426d86bf0dce1b94248875d1d32127c25f89531ade21e44e08245044222aa018cb3105d21afc0188d95137226b46b786e7097e124474c42658b56081435f89e083c30cc400386c503c1094e362904b055a1cca0eac1d5002d090e74580e8841331ac00b401d802e007419841e38392108c23241d58e3a1e5465586491a3d06a605d8462816b005c69980b5002e029c07480b5002e029c02582471836209c212886f0b0610f40f18c5b0a9e3eac0f9417f8d9e18ec29080fc8297005c20c90ca826703fc10f908881cf1a9c323815b002902d600b8d33016a4f3c05a8b9b1752005c21d867715ba482c58980e7165615347b58bd91a4a08142d3817f136902d600b8d33002e28ec05a801701d2073c1b5813307ba4b8ca3b40b5802e19dc00c814b039e0dac6a186b90aea460430c80910169052e07380170cee482c00c818f203e052c3d593b2831f44ac296414b8fee32b424886891b75039e33b8cd5002d030e6c08e7b0d0a1cc2013c5ab1ced006600b867724163d7c2dd871d1a66078c146947118b61c547ad4017802e009c07380191562262c3c6818f228a06a470182710fa61fb200cc01901a6005c0d482710b560acc19e80e70db6009c02e814b0a0209bc1cf87a7001a0cc417486c503023ed422e8241048a090c48c892b138e030c68180c5115a3d347c888dd06f2082a0d4c01904de06a4013801900ba3aec42a8017073e150c6f682e903aa180489141d59d5a2dba0d4caad01cd06065f187348257003488a833082433c4c3fc893081cf0064013805d01a6005c090836904e209242d5814b20761404137834705661e9c0068331098a0ba413e845d245239ac4ca89c701cd048600c802700ba215400b814b0a8637b409086011666267c95741219cae4abc59840319cae24c2013c3f30062092435e801901a6009c1a3801704e216ac19e836912a223ec45f850105661d4419887a704fa48f414b836d048e0b34090812b125a265c0ea88d903020bc40d441d58d7a48ac67b89ad0bee25820c0c2ef05e2127401a8405030106a635e8059035227a20c0c2f105de125c43c849d006a22344e18243076e0e3a095cbe913b62fcc74a87e9269236f2090c01912a200c413e88fb0ea2092400b82710a021e9c91e8297048e193c2ea92dd19ee16742a98dce81cf30542ea85f710ad02ce64586e480630c1c00c80170a8625441f988bf0a021bac3d380310c022df45bf92c1160a20ac625955280632c0c69a8b70804f0bd400c801707c610bc018871e8043140c5214019802e0084059833d04e2009c0c0824901ce2544136834704fa16a400c836c804f005c0598271056e0cf40108331004e001c09580e7068e048434286af0d66168c36e8eb88257005c138833d02560d3a0d4c265135904862d583310d8a102400683690242493c431865505de0bc450889c5049d04ae1988007004e00344a8826d05d21b14204827d08ba16a449589c7249e367c3998685027213fc27440b3802e4f3c00b85430042254478c8021025602cc07381a912a21c844f889ef1962245c628908b2342385445688f7009e096420482e90766099c6a740b3830225443908017168a2c6c75d8b6d1cae20ac4f889ef13f632c448b8c51111e4514598840905d20ecc6a78ed12026367c88180b283031df40ea40b387160c5c0ff80b30c4a05a429d412b8256005c9e74035892e162443f89c30caa00d41dd412b802e150c01081810f1a1f448a28253025616ac300820917a64e5c5be42538042451400b913b1c02284c64e89511e31060601087df002e3bac0c080e704a628e45a28b4d16962cb42d58951162e3aec51b89ad11d624643058d5d1aee3d3c44b860f112a24240248aff040a0b4a129c0e70302005c09582531dd616ac1048a13120218045e94253a2763aec64c8e0084132ff43448b7d29522cca0f6cb7b24963dba0c0c0e70042254478c80210c6625440f689ef18a22ff434286a90ba62124426801f195606040c384e90fe2149a094c21d02510756424863312a21df48a286cf186e21241048e1903aa386a104d1c50cbe26220fec7a705164ad20f6ce1918650756144906b0e9a11fc29241a98c66))) (q (q (ReplayFast.packedGroup 6 0x641589f1135e33744fd888f13de260462889f717e6014400086bd214e477c3ef819b18ce35ac5828aff1c46351454988a305a20a920cdccb118ce26bc1028c4705ae12441328b46803706ac40088030b3602d2000c82b13e226bc66e89ef130231444fb8bf3000a1af4853800115fa2c1408980b11d8d000641589f113ee31d44f78c51135e337479186bd17e6429c21d87df000a319c39085c7040a36cc3a882a9066e2ccc0cd821d16b21b040008613003500061028d6b1cda223444b89651212143400082d2833726bc1028c4709223c8c6338d6b1252171c26d82211cda1e8444688990d1e256c4ab885d06c63bfc0cd861c855327c44d78205188e124466e89ef130231444fb8bf304cb044c110401b82e2006c0d58647100618fc05a42218c2616ec2f341138d7a16c449882ed04c9013e00b809900b6014492d88cd009e044c58e420d905627bc62884bd111a05061e6901882272c54595882b13ee2fcc4f78c51214e2bec4f889af1fb228c40898b171c462a4c0b283cd12aa39d46ea84030c9e196417e85bb003601147c28072822727bc628936f162a02c44ef840303de535a058c5bb0c2605c489f8f950c7e3d5400a404f802e0dec02d8afb165620ac4f889af1fb227ec44789ef18a23c8c6338a3124b601442e38b1d01622c5ca8f94ed009e10248df88b2816320ac4f7936f18a2535c690927503dd027e2d885b30b6a184c43d913f11de336204cc05b00a2171c04c80631dd620ac85b89f1145a29dc585409980c62cac5918afb248a20ac9aa8cad028227c44f78223044226bc63389c518a248ac4f4883f1822216c1bf894e811f3484a5e81ef252246043c082dd0735016e00b86bd175e527c5888b2914b601442e3882b041a27c44fb89ef13f626bc6588c7517e631444c0888f188e477c853809f01622e9c02d945f198632a465f8cad08d6068c04c808f152d02c600b87211622527c623853d0d7a429c8ef8b290b8e1f7c0588b530226388c5c14113913e27443ba83c5058e475488d80e1022608f2058c01716522c44a4f8c470a7a1c843ef80b1167e296c21d83d50832005c40886bd214e2c4452d8b830552454c5b292470c190aa600b8b8303de269a058c01714b60aa47968a32813f005c4d78c470a7a1af45d790a723be296ca098567174232b442d904b1d921d4c0d18ddf152e027c058918c835f2c1459981af16f9031e2d8860516022d7c59786bf018d02de00b89ef1f6a02da154c3bd0e450a1e3b586571b8508063a484bb10060aa416f416f838a0052070c05904020b1c782831d088e0bb40e1929701c1000641589f1135e319c86f8d6b1cda22144638899125232c420782050d82011c0848001098e0c5449e81699076436a058c017105627bc628908b13f6223c4f88929196226bc52d8287055a0f1c8998d9d062a1b9c058816902de20441758595088218a4236840b0d1a2aea156c0172116296c519888d13223ea45444287802e296c14382a382ee05e418e42878d9a198200ec1cd00390a161b581cf223e1fc409a8014850305e4372822f04e622ca05ac2db0029014600b8051016a092413682b308a60a0400b82b104e2034c32982490d7a1d9441e8a0713623234185845c85030acc00b82b104e2034c32986bd0eca09b46a0883d140e26c464689fd02b211d20e8c8ad0a5232d485941a98b56048205ac01700a202d458d8b6d16ea2dc43b28e57216e2c0a097c9dd112e429c65a812f11ca1b240e84081810231bc05040f9802e34ea059c01727e501460d482710fda02cc0d4826d04560144059834d035209c4136824906da0d5407c84e704bd03e615b834d0d7a08141aa825f1a42073c342827d08ba16a45098d95135a246437385d906360ec407c4051816606a4136805104570de41b64051835209b40598271002e0ba41a3841906120c3418588110b460d3412486bd05620db41aa825f1d1634840e7864f20221524230828525b612442a3805122ca00346b484ca80a308ac0289089102a205c854848f143502ce0d482710fda02cc0d482490d7a09c413682810b9617646ca8919050e0c62140c0b303520924138826d06da1af41028c47213a26b42e68d94816706a4124801704da0bb417584db0d7a09c415883690502125c43c8893054603a4087804901660cf479f836c81670ba41a384191f2e0db415f820501650a8e00b82eb05da0da4138849710f2224c084890b0baa176426d82b10fbe1dc4370858907a20c7448f891d18ea281c6a2836d05a6012408780e8851b52f40744281802e09b413886bd0502204415880e9050a116c1438cfb0dcd0a1e102836c850b52f4327836d0bba08144bf4281802e0ac42eb831306224504907427f85d21e1a13cc65b1a7d03761e8865d01ba36b2133c3cf040e38ba104cd6f1aca294415089048353518c00b80b51636395c1048b6d04ce2ddc5ba8c7f00c603a40d4864f297a2d1479f8b0284cf005c5ba8a3f105627c46338cb11e4635ac133881103aa22345b486090002299a133c82b13de31444fb8bf3214e27c449882ed002e2dd441589f109c600145988a3f14ee2dbc4fb8bf313de31448ef8c671ad626047918cb116d203a413282671a8a370c6ea8b450ea20ec400d886884cf28fc32788b315ae05dca5e8d9d168a388c482870e84cb138c8ef8c671ad6) (ReplayFast.packedGroup 6 0x216c547893f0ada0a64102820705a1022620c81cf04760dac066405b8b463e5467094bd227e073402586190afe39d454c81da809b02543e485f8806310ec00082b704da0924158836900a2171c13e8031001a0cc41338a7713ae284402682b3159e44846c08ad10fce16ec309869318de228c48382d51a4a26b460580c2809b01442e3800104da0da412482b1066229dc508804d000e3dba026c0510b8e0004136836904920ac41988a77142226e4309833109ea390c0a482968063000415b830b0e42000413e826d04920ac402886bd006201341a380230d1216c402d8657107a4214503852f1f19016e000827d00a209241368721006201341a380230b620ac413386bd08760da41b682051b6638bc4d683d118a2309c4c08d951132277c70691df02122a5c26692468047184c011404d8562099c35e836905d200141df91f3137228447178a071402358c8ef81ff13622404493809f0dc616cc2da8297093221fc47c813b29d100c600082490d7a1c8413e826d056201443a887710ede013434485b100b60e7c1b682050062240c667891107620224314403186da081413e85b10d120ac41b482eb05da10640188395021222641e88e6d140e280448e9141122a0b046ce4031a5220b741ec8030873f09f42d882b10ede1dc43a886bd06d2193c41d865911320db4102839502123744409439588d2076c1c4c0a3071207ca0edd13f0b463e5467094bd1d4607340d5804b12e22f7202dc5b10d121af413682b106d20d1c02d82e91dda19648b987c31179013600082b104921dbc3b886bd04da01442e3861300460d1c1748005137228446b191df06da0814510804d1946246442e81db1b2a17ec38541db856209b41a383bf05d20da44598e6902da24644938d95192611442d985b503b61044268405b84da0ac41b4834708660ba46518a07140207fc480892700b5005e4a78e42801f005c00740df802e037a1c7c0170c950e2e00b869a870f005c26c4087802e021a0a8c01702a1048e00b8122805b005c0164037802e00da114c01704510dfe00b929886f3005ca2f40fb802e03ea092c01702490dd600b921086df005c2504363802e12221abc0171c610d4e00b8e20869f005c60e4333802e403a10dc01704350cae00b8478863b005c92d431b802e13aa189c01725350c3e00b844c861b005ca09430b802e114a184c01721ed0c1600b93c885ff005c22542e7802e52aa16bc01727710b4e00b944e859f005c52d42bb802e2e82158c01705610ad600b8b52855f005c59442ad802e2bda155c01716e90aa600b8ba684e7005c5d74239802e2d92110c017170507b600b83fe8387005c20041af802e0ff2089c0170f49041e00b8b988163005c58840af802e2cfa04cce43194a28447ab8f0e80331dc44454001802e00640008b99164220ac4f8800502b22cda00cc01700022e645908019172a20ac4f88c6720aa27ec44789ef18a2292c02885c7173602645a582ab1f662f043b5820d11664f7c1524099802e2e545cd922d173220ac4f78c5110b21a140018b931952100c4f88005166e2dec82185bb0c2615ac07385230a36096c04c4019802e00045908b99003231fc03180af01622d2a057c0010032014400b8c7f16f618145ae83030936073c11d8d2104721e8a00cc01700022c845cc8051173602bc083924b1dd62e4c0318019141228044e48c510e6607b472184ff0b76184c28541079a0e005c390800116f602bc5a58b9917361f7c590882b00b3319c6a28bc10a7e27bc4fd8c51111e383471191a1115a228c4a688cf0ee601648ea8609038502be00080af16f62e6c028882b13de31444ef860516ba100c0f78302818f20ac6568dc313e2186c73c40af80022c8402880170c262e645cd882b13e227dc0028bf3166e008c925938f029232b2011c5bb034a02bc3158022815f01140d292db17ce0ea412a830500e6148c3328022808b199c3bf80448003341c0838001018e014402e80d30b8e26bc66e80af16fe16c41378017135e1af49e486e500ba319c498830f27f5041e000801700ba041c06990711d81041e00b8106818f000463f80c70226018c63f805d01a6341c35e89af18ce308c83289310b622d1c6a98b7c8227031c000801701a641c435e805d016e3c62063c00100ba044c63f806318fe031c0ac81ae818f056430480d30b6231fc063822115c609961b584e684431af417483bf120237fc5038adf1086066e32794bc8227005c000805d293e341c00b8b1118fe2e8421d86bd135e32c46d98d770eba20ac00b8ba114b6034c4f780b710220c541ea83bd10ce1c12058cdc1178102be35e882b13e2319c6b589af0eca375c8368c8d107e08bc0ff81790e0a2b5a04cc3050e7d016e2db80ae809f1dc441f82730dc9012641589ef18a227dc5f989f100920f0c80c404998ce31ec35e90a71e462a4c45e8e4a8003013c04c805b00a220ac4f889af18ce32c40008b13040a012416b8b54809320ac4f889af162608146468ba91b661d440028b4119ba27dc63a843b016201245c240b18b76184c0588171043a006a024c9af040a311c64686bd18ce437c6b585b11cda24c444b889902122254484849305a618240244001802e014402d8099009e20ac4f8800109ba2c344f7898118a227dc5f98c1d0d7a429c4d78cdd022616ec30982051875)) (q (ReplayFast.packedGroup 6 0x5c2e192b68057005c0158101105e052a080c5c3105e058a015d525002e170ca644021803a0084158826d056e0d1c0028a110056037619e840913be09f206dc7db04e100ae00b801d04da00ac14b82b1000a260c15b827d0d1216c426485fd03e603fc0e7809b81463682015c2b1077e0ba415b87110b8609c432980dd027a0cc4006800703c21b1431140218056058c01592b70042193c04d8fcb1681026e01580210c9e37ac3278fcb0876193c00b942f0cf24a444158dd50f3a0b741d8809b03560d4440383f908c500ae00b85c30042193c00e802b04e62cac5a0854d16ee0efc651867303f21b1406d8ba28057005c2e1801d00560b3c15780af0556040415a82e707663254220843f0b560ba44158fbb13e227bc06b8ed11e263144364887b126504062e182ab0b560ba4388813d1d5a0aea015c0210c9e00740158deb002e2c5451887110c9e04f459180e79056370c6ea89f713de0f0c5f98c51206a1da2015cfcb0055036e3888ce88057005c0158711027a20ac21d809a8043008495b807d02c502ce302823880fb20bca6440658c220ab2010c0170b86481403e80170b8600749e780e9021e005c2e187110b46008403280ae8043005c0a4952529da150c4a18021081243d43bd81ab148101f600b85c30519019617485c30e22168c15a82e705560ecc2d58c9517b6110415f81bd0d621a1461a82bb0ef606ac401402b802e170c057802b16610086a928005128628442a190e908122f6c2208d870f82324415f81670f4e45c4921401d802e007403e837b00420ac413682b704e202cc19e827d05fa036c198800d000e1b145e08a071412280422e89c918a20bac7418e231c1a216c032823f0806098c1d383af02aa070a06dc2fd0d9e1dec0d282e5217611bc00a8f851a3a1a7c2e9817081670074010827100fa09f43ad827104fa00fc396403d98ce271441e87330c9e1cc2010c01d279e0074902801d01b600f405980e70a8620ac4f889f713de319c5f98c510042272c5e091a10ed243a2073ca3f168a2da45b780e701cb0f244f889f713de319c6588bf318a22f046a2904f1c4614fc4598177062e0bac1768208807b005c03e80db003a052c36d87210ef60b9408086cf2176069441580e5007904063ef8b4516d20164073d1c9160500f63bd82e5002a190c01e40e58b7e005432181c7021606ea01ec1a513e232746338021252a00f46a284030c9e34742e980e680b301644f840db802e01f406d80e506f610ec41589f713de2fcc62892df046e555a072c01d00fa03a401fcd21039e52f431f86430d3e00fc00a409f9606027c5b740db8d9e1dec0d282e50176048c68e81ab0ba605c4318817f0d3d01f600e807d003a005c072826d04e20d1c06e80db0fd9037615880051422250c1df82e906d20cf406e8a270812361c49f844119221f1408040db85620efc17480cd04fa0cc408685a90d8a11743388a0701b6210c0cd825e81cb0074a31801d002e168c38880e502a202ce05982aa82a34814a7680172a4a00144a18a1101d2150c20490131b0e10fc34287a7057e19bc98640e581ca052a066c7110b461dec09e87d30392190c16e80cc81cb005c072920502930014a9240e58b4628440748d21297a1a1431a869f10b21e743d3887c819b1a7c35a409b93e227dc4f7800517e6314457e82371671007600b85c3003a026c15882b7052e116c07280cd04fa0cc400680070d8a20fc1d18a0681cb0ac419e826d06d2184c2dd834705d2102479b8a788137005c2e193cb003a005c2e180e5105627dc5f980cd0292026c58e8b19248a33bc5914149847208841868cef0575026e06685c30c2616ec0f985c310561b6c3ef8e630da647fc04d82111802087c4fb8bf313e229546b2805916f9039600e80170b861b6c3ef882b256e058c0a4872113e2001459680591665007630980170b8616ec00e8151068e0ac413682b7052e09f400284c9137235bc198877b057203941bb4151802e170c0a88163847218141104151802e170c00e92b70b8620ac4f88005168205440a4401d8b86028c0b186130b7605c400a82db003a0a1420c82fd0f3a05bc2d084b30aee456c2f7416fa5b601cc126855082c7184c2dd859b0c7e4a14322879d0a2609aa0a8c6130b8616ec3bd82b903e603966a183010bd6190c41680e4829327c44fb8005074104f63bd801a827708dc56f4129855600145984123834a34743a4874709ca198c12d852107b605ba04fc82b13ee27bc5f98c51046d00c65288e4302c6359200bc001002e31fc19584c504da09241b6827f01a6081437d8d70802f0004185800104fa01441b482b1049209b415b8031067a116c3ef809f068e005c06685b10d120db41028f3f21da1dbc094864f024504a64208ccf140e1944500412380020924018826d05620cf40288369056e116c3ef809f068e005c1b68f3f0ea2048c0f985a3227e3c2c35c817d035a06142df81ab0f9604f2091c051019a04ec094821d024606ac149820102c245e209dc5a3227e1ae40e381ab0c32201c04a857b13a60b7a091c2fd085a042c0e393230d6606cc1a940cd8b76184c061401780020ac422d833d04da09241b480510b8e0034198800702a2099c7178a77181e048c0ff89431372284434b8016818705c40d282b903ad027e17480050812250c508885d21ea) (ReplayFast.packedGroup 6 0x23c01080810876000436d837b011220ac4f88c671cda0a1c82a89ef130227dc5f989db12520bf420c802d170a297c2d88897111a226449b88f512ca2c4c07e8e392096042443f8ead0496043420a81170d0e22b41618223054d045e2d88a5f0c0a045c26786090e1a17f40998af8822f22b416180a0821b16c403f868b02863fd207ec7a70dde10dc46a86cf0d16335c302856104aa2d9c0178b76811320ac4f88c671cda0a1c82a89ef18a227dc5f98c7513b624a465880030f5e32a48218a7310b2068c5218897111a226c44c8937115a23044b288e117aa08941508089127a1c24105880f0d8e0c5418c850d02d102060698081170a04340004081804220ac0478001002e32a41bd843b022e544c0fd89ef18a21ebc42c81a313ee2fcc4f88c670102272c0ea8b69101e0bb47068e390de902064f78c510f5e21640d189f118ce41544fb8bf313b6020407f889716d21dac7068bd5152d02063d78859034624dc07e841305424c04040411780ea16ec3098f9d03e5043e5c2810d867e034c2dd86131f3a0df207fd055194e272c44b40fd834624dc4d1858d0825023e0008021002e023c518805d16562c544158f831952261c4f889ef195a10446338c51163a1a443d68b1b01df16ec3098188811f008441589f1000a2ccc21d8017011e029ca19408f905627c44fb89ef18ce32c400289db17e6314482a8c4116662d0456887af195232b43498a9718de0a84384870d101e13240ea80a081131ebc6548cad0d1e104c8e1822301023f24270870c80fb05c415c801480f30dec1488349152e376203ac1cf0b76089c1fd402d8b8200b2010c017203e005c01080a71751008600b8b251e2a20ac4f78c5113ee2fcc010837b161a000421d8237173a073c20c83fb16fe13041ed92db0c0a3f9c33a82c916c20c0408f8078807f1a4c208885c80432cec2078b0c803b079c536401ba2561c6c1364017802e006c0698c7f00ba056400e83871d760cf4198800d068e1b1413e85b11f6a28045e0401da336006e00b801d04da006c12f835506d9006e00e826d002e08ac00e827d002e0d3400d8021014609840e7911f047604d409b801501de166c53a879d17b9008600b834d003616b400e827d04da0ac42e194bd04e2193c2d48021068e0efc01f8331001a1b1408b403f8e2252f42e181cf027a033408580df026236d417140218036170c00e810d007d006e0e7801d04fa0adc13682b1002e0d34028824901120d1c00289b91422008414b80a3043a13d409a8137003603bc73a402183de348404784030d0a001c431401d80420074a6c4021802e3aec00e8b1d0042137c2e1936e8043007458e8b2b00a2008434286890c26350a010c01d1642014459582af163a181458c94bd011e193c9248e9a803b3c5400bc017056201d422d801d18fe0034198805d04fe034c362827d0b623f1200bc0170042088430282390b86052a010c07d00ea007402e8c7f01a60564a768543004227c476a82e921d21b148e48673160500866339107004101f600b85c3003a01740ac807c816f034c11082bb0b621b1405b40e184ca518a03ac01d01c203a460d836b00e9038600b801d0b8607cc212823b0f7a3e5a015c2e713be0882010c1291635007600e8017004200ac158826d056e03fc19e845b021e1b3c3bd827d0d1216c407082710ca6263c73987a714021d1c48a931881c30adc13e86890ef6170c07081f3085a024c17e86cf0562116c0e3810b264603bc1a981b3013a0b243d3807306c603f432783010a4903862e186cf0ef642ec07081ab002a4a44149874702c2147c261410f86d20ac4198800d000e1b145e08a09140227246288e831a061ccc8458e4314a20a74284861b114e042431140ff8056008400e801704fa03fc138875b021b03a438885a304da52f469081cf021a10740d9812321d6043c4004123883a1c443bd8d1d0e7a1c0c25784a50a95043669094bd0e22168c13e85b1056e1a2409e86190662003400383ab0afe13cc248810d1422218c201810f86d61522086c2b104e2194c4bd8c67088a17741888842820333fc42c40ff8042005c2e1838881371b144f889ef18ce2714628883d0e66186c721402b803a00ac04d8163256e4f2c52a81f3021e20ac1e489f113de27ec6338cb118a2223c7368d451782107c84591a1097a195c46781271119026e015801d002e170c90285c3279e170c0a585c30a86026c6e08e7281372da4304809a81c31b3c0d584d681bb37546e189f113de0f2c1e6897b125231448d08e1521160834456853d0a66230c7ff409b968a28fc58183c9239237544f889ef13f6195c6588c51111e468484580e1041900ae00b81010056518c0158389004100ae00b85c30296005c010801d0056107400b81c90e220dec04d882b13e2319c883918307621d44231828b05ba43ac72081c5042e1294381409b8b8610ec5b4809f0d121dec542828a80571c4409e85c309b610ec1bd802b105627c44fb89ef18ce2fcc62891830ea207f47b78b7d046e2c12015c43b06f6027a010c01d00560ac413682b7068e001450880dd00560d1c158826d000a260c15b8021003a0724086829704fa1a242d884c90bfa07cc07f809a821b072400b85c304e209f4301825f297a348406f81b703720dac0988461031a07b2080d3cb0b864f3a015c02b240a)))) (q (q (q (ReplayFast.packedGroup 6 0x2932028cfb310c22b444564025801e0adc00b82b30f5e0c2c13e80fd004a01445084025802e21647b7802480a3171c00d833d04da0ac400b8c6719622f046a2875102ae193c36780511cda0a8c2dd82e500fa07e40b8948303b216fa028c2b1002e0acc00d833d04da319c5e0876b1a8a32c416587af08b60da44598897113216c4821898d1426369471c8109062e048453880ad07da185a012c6850c2608cca28856a801f003c9e7801b0a6e005c5d48a5f16aa2cac13983c91baa21944fd888f13e2319c82a8bc10ed600844fb8bf319622e1401281d5054a0a8c17682cd058a064a012c01b16aa2cac00b8ba910ca27dc5f9853714be09cc1e48dd513f6223c4f88c6720aa2f043b580211c7232c400088990212264c18a80d103f2211414f4021947a06540b98896801f003c0a5801b1d76003c415805100b227c4633905513f6223c4f78c5113ee2fcc4ed8cb1193a1ebc654885900ea0f246a28bc12342107c29f8025237203fc4fc8925004101d600d854280b3005c2604051802e006c5188b17164a3e0c58d882b059632a420589f113ee27bc63389db17e6314465391b9025d00868538f010aaa3c32007c017003600841c382a906f200044158ca9001e27dc173868517e60bf411086890b76184c11983090c8a191c36782e1057201f42918155013a455c08a830f1a2d008600d8ebb002e008418e8b2500062c8c3678f8300362c5c4158ca9195a27bc20184090d0a314458a82fd0dfa16ec309856b057201f467586470a4612a412d8155022a1cec68b830f053500862e3801b1d7600841e48051105627c44fb89ef13f6319c6588bf318a2223c82a8d451782107c29f8025879224fc7d987af041a009445982cd0549014600d8ebb00021b6c00b8a5316fe20ac02c87b9195a1a240724021802e006c03d8ebb00021b6c5a78021011208ca012c20d1166075440782eb0e12429c473402194aa006e00b8021056609b415880510036034c2e0815902ae0cc413f83470d8a1ea400283bf137209f42d88e111f6a204c480890303020a5c5008913138e090412288431d3a060c32786530cb2338c13880c5049e12c42f8819f01a202f200dc021004a006c00b8021056e014415982b1039e01d414b827d073a048c1fd83b125b600c40ab8331206e20fa03ac1cf0042005c15982b70f5e0144158836d073a0fec13e807507624b6c138898f0b3a008400b82b3056e1ebc0288025056218c409986b102ae0cc43428e2b04623292028c0250042014400dc01b06d9014601082b104da005c1858159068e0efc15985c106621ea421282490eca3e5c15f8e2a804b00940ac805081df0f647384051804a034c010805104fa16c400b82b304da0ac41a38005077e26e4077815706621b143388fb51c2203445008919052e210c614865303f2211413840ef8b820092028c02100a2092400b802105660094136878705621d9435e80d305d20efc13e85b1120239ac4098a07092224841b94025802e008415b82b304da1ebc077827104fa04a41a380250d12049a012c02101de09c413e80250eb500c631886cf0f0a146c172859e804b0084136801705660adc0778271025209f43d7843b026a0cc4012836d15a2216442d80310d262a5c6d282c313b204aa09ac02104da005c15982b701de09c40948347061604cc00ed2db003a09549da41338c6204ca012c01700420acc1b6826d056e03bc1388129068e09f43d783690562284c508891d1b4a319c8258e3920aa272c65380251132042418b86030762097c0e783fa82671e140a2412984fa0da415882e9000a0efc508803f1ae62b443d68a07123a117418b86c70d92035c26841278562194c15b885906c628441d88929100a21a2077c021056e005c185826d04fa03f403a825f01de07a43e3411f8d0a00f2077c02104be1f1c01080fd002e0c2c15b82b30466410c3448a1118ce008400b830b09621b3c15b82b30f5e1064077864f1f3a17c40b08df91a3901d600b802105660db413e87af04da0da41588075208616c43448a13142236946338929138a41547368123052e047c0ab833113c60bb41294123a086284c6d287af09920fb4099870c823f1b3c19c84b11fce298c3a6906b0e0213fc05d862f027234742c240fd802e0e72077c02105620d8c41e83b10ea2298c9da408f8822392a016ca73050e2aca010c02102b200b4010c021002e0abc04782ad06b220ac16985c1016d029e3048220811f023c0ac808f005b0dec00b802105520abc78a882b13de31444fb8bf3000210ec1bc8273195a216c0d182210d122b44018802c811f005c01080a705a500b607e82ba8043008400b808f00ba0c74595800316461b3c01682fd08322c7430486050c022b8458c8b1b039e12c419c823307f63f9c96d822714c6391453283af03661862016c08f00ba005c18e80211656000c59186cf1f0628c40168b15163a2bec0c7920501de1bf434485b1142628443028da518ce24a458c8e392096415c25883391fce1c0408b86571386484c3174117926a18a40a3887881df017400b80ef0639023e78a802d802e00b402e882b13de314437e802d004201745958ca9002e3e0c65681a31056000c591808f00022c7434880fd8d9e27bc628840306f610ec17e8079152e2f543a882e52996005428d815b14d9020612a869e805b) (ReplayFast.packedGroup 6 0x1d48ce805500ae1dca066c77b0d9e362ca6440cb80ca295202ec01700ba043a062c06703e5017602e8065002e1b6c062882b13e227bc6338c5103f6032c12c807503422d3c5a38ca9194e415c56888bc8197396c70040c58002005c032805d0b7620ac4f78c510ae21a14119861300ce15ac32380ada88e399435a405d815a01749e740b5880e462202ec0ad00ca005c02e80bd28c5017641589ef18a227dc5f98065002e1b6c05a805d17fa02fe2fb8d6e817b0004367877b07dd02d603280170db620ac4fb89ef17e631445fe805d0d8a359452890a702990176a508b39169a293c02e40ad8002005c2dd8233014f184c210407588120172032c07504e601940568379195a1a241104093814e0ab2032c0750296000403a80170b7608cc309823922de019203ac01700ea2d0404980b5279e02f403dc00105ea0d94759807b121d02f65d4882b13e22714633917f17462ee441e883f1d063a7436283830c3e2eda05ac075279e000403a80170b860dc4a82409380ea043c00b4075812602b403a8017016a20ac0fd8987098102d6000836505ea3acc487807100f601ac35b809710520cda03dc001096601c43678785015e0fc404b406f8c6201bc03d4093800202b400b8365016a024c037806d07d618d4684839124021f5c870882b0ba627bc62880b7816e148c38a40b78e52557a049c001002e01d405680b5121e14ac31880b7105627c44fb89ef18ce276c5f981fb017a01ee367807b0a36024c7f394ca8127024c31f91bb09d102f6628806b01960444aaf832120ae068445e86010716466205bc59d026618c405a8c992abe1a1493980e8816b000411986b6815f000412b9006815b005c05694630077000419483650e22022402580af00de0fac01d90ef094a460426984f6815f0004044804b0e220ca43ce890f05161f4c25782db09ee16bc6a340ad802e027600082f506ca0ca4759879d121e12cc33a83f1029e17bc2ab89f5011614443809181064a118422f81c9016901de03b800106ca01bc0e6863521de1fc48c040778002022402580cd0e220ca43ce890f0fa60a2c31884af05b601dc2ab85790fb9022600083650e220bd411687b4810f00041b282f500da0fac8a490c080f701c43678fe70a364a3203ac017166620ac9e18b3313de314403a90432992170c59d407584665322010c7af2349005e00b8021005702bc13982b505ce32a441582a913de31448098d8700561a143d3830d029600042dd86130ad6148c28d86ed0bd61e046478f53011500860108b85067e00845cd8017105627c44d78b4116aa376c32780010d7a2e143048af901e217c405f93ae8043005c0108b4b166e292ca57805d995220ac6ed89f113de27ec02c8c6718a2223c8ce8a510093462c012c53f154d008600b86bd105627c44fb89ef13f626bc6338bf318a2223c66e804f23be0084a928049004a00fc3d081a100b22d12010c001002e20ac4f78c510d7a27dc5f991df13e226bc633804f19ba27ec4478021009216ec012803f0f420f0c6ea864f22de28bc02cc40912a900965a383b9081224fc55140218002005c41589ef18a21af44fb8bf323be27c44d78c67009e33747918b33165a388c10687a10b760f346ea864f22de50ca00bc0170296005c08386bd044209cc057882b13e227bc4948c510042058c2d8868913be3dbc498830d06f20a3c327805a8043000400b82210b76184c8b786090559006e1cc8000802f005c5bd908d002e006c0008b9b16f618145ae868906ca0bd47598cad0f4e3ba49168e75065221f4948805a8037000400b85bb0c2645bc1814017802e2e1419f8001002e20ac4f889af18ce006c5d48765191a047441f401b80022e141b89472802f20ac4f889af19ba008426e801b0982000441589f11e46012400b806306ca0ca423382428037000441589f1135e33740248f2313de314400b806309ba16ec309916f004a407c00080630b76184c15c8365003643bc16d851b002a190c2b540258806460442e86850d4d00860438b33278600041b8943280370004194836503c61d4416c8062802f20ac4f889af0d7a319c02789ef1b8620fc91583c315ae125c44685cf0405003e6eb87650c9e0862002c3070003003c137800f01a6000413e85b100ba005c198827f02b24df417f40018002052c0008025002e003c069805d098221546f683c900363aec43282871baa27c44fb89fb0ca619646338cb112522fcc4478b69147e41545e08e49112e223444c802111a2259471c810912620c54090855514e2043416686ca8003009400d800f00ba3aec00080d302b20014057822110ca0ecc17485b113e202dc4988cb10d9e0b8478681f90e0212c40594005801e05640128059001e01741e4801b1d7600040698865050e37544f889f713f619646338cb1000a280c5f9888f20aa107c5998021113238e40848993062a03440fc884518410166007801b00ba3aec0ac8017105e2cea012c01b001e017475d82b5105627c400281591659003e007826d003608ac007802504e2003c13e82b7002e0acc3d782b10036116c19e826d06d201645038a01123a36946288e391f66218456888a70212117418b86c901ae21fa02cc00f0562006c19e801705660adc165827d0f5e137422d826d06d246e465380ff11320144509891d1b4a38e4084845d0d92)) (q (ReplayFast.packedGroup 6 0x3ac11680fd01660374a31859d095e136c2958071001e0d34a92800321d201bc3c28701029e03fc0138601160a290c0478a1118ce441c1d889bd0d5a18848618090811f1ebc81a8e15011e1eb4453889f140e28244af89791b4a276c0c8858f0f31009e01387af0a5628fc5818b691ede1a245098a111b4a319c4948e392096415c4e181170c5e193c88e40ff8a2a4dc207ec0dd008e1302059c00105ea243c03693848117022c05940eb81ba011c070c34f0c020c6a06ec001001e0d3406e804b05ea3acc070890f0d6e039e33a859d12e20c04072cea30d5d038600780dd0166011c045c08b0c6e0d8441140dd801e0d3406e80a30002073c6e440dd8002015428e8a9507d2005a06bc001039e43bc0398c0701da04c2023c047001e0d340a9802b031503361ae8b028057000417a80f1180649540338a0f05ae0a241bf81e525fa01cc05788170b76072c2d183430d6200ac70b40b195de0d7c5a54089856a0d74058405980b204b2023c089001e011c045c2ad06c202c2023c047011302240f9800f0112012c1a680e9003f0004194801f252219d41f490ef063e0e448c0820f0bca3524045401f800244fc00d801f1d4625c497293b707210226000837128c60004066837101124f3a00ad4bd039e4d0c88f81e30e820054030839a811300041b894bd01be193c04481cf26861a14007834d223e009c06e883d210a54945038a0109fe314448a885d08060a3c23085491202035c77540dd80020dc406f864f069a073c88f82f50ea208a406a854701ae118421181ab0bea1d2a06bc3b10b261e9c97640d580020dc406f82f525ca43bc1c7869d230203b48359067065d0336007834d018a2b34007834d018a03a4065c0010c2616ec00d85e70bd612b49db40c580020ca40e7911f016a1ad4318869f25ca0b7411a40b58c7e06d2059cb1306c22be2053c7111c7500b6845802c81373fc400040418cb2010204ac0010b76029a048c5190e9500ae04a80910c31005e00092910b0201ca007c00f0126003c11080b3001e052c0008017001e00e402a882b24aa300c4f881f905ae26bc19984910ab9003e00780e90056026c05a800f002e20ac4f889fb18ce223c260800101a608b41b39525018a49b42a140c58002209c17a80d3168a0494581919d077233ac99f87510b8a100c6c68342816b003c015801701a6026c41589f118ce4fb4329835716622db45e38b708137003c00b80e9007300e4000400f8002026c062800e8137003c015809b002e034c25880b5105627c463380d5019a032a06ac0010c9e4a444548e0e819b00044f88c6709623e742f885a707e203cc3a88fe71b8646745a6865914721ea436286a28197003c02a9434816b000400784b10056026c59d8b4f1056376c4f8864f18ce3e748ce875107e1003e007802b013620ac4f88c6727da193c0f980af800203c4601916f0be20b5c24084b6801f00ac04d882b13e2319c9f6864f0036074c26d801701a6196432b89af13ee2fcc4ed80af203e02d4065882b13e226bc3048337001e2dea065cae5178e2bba05ac00519ba2cdc59692330d7a26a4646804f193615ca057c0010036007c17d9255180645bc2c080eb06ce419c0f283b10226125483780648137005c04d802b00020d94212805318c6019c043826f0ba2087c487845f00e212cc33a83b100ea077c503883f0ea2046c057409b802e00ac0008365084a09bc2e8845f0762019203ac6750b3a025c89786ae80cb25bc415405d904e017202ac001096203c481585f102c20fc403082f8805700ac049802b002e01240a5404780020dc40a5402b805607cc02a802b8002011c355802a80bb00041b382f524aa300c078821306fe00440b080598bde12ac50d4047808e00ac02bc0010b461c4417a822d06ce0fbc6da912d0d024574326837f0d71011e02381f3008e015601585c301d1011e000801706e20382015c05501d2341c02a801718fe00ac0008c6700c6034c17a8367008e370c8ce835680ab015400b8c7f0056018c0f98001076a168c7f88fd31e15015600b8049800203c41da925518060a2497e404780022cdc7578b3880830f0c421402ba336005e032802b0002019400b805d00822d045aa8ddb0ca62ddc03394748083010402e8065002e1b6c0238049081232a45298074809328d459d8ca9050e0b2c205820c808f2cb451c8b4f130e20aa020c05d00ca005c0208b4116aa011c26a8b76808f00041dc8a5f0fbe1b6c58991c91bb627c44fb89fb0cae19646338c7517e6223c8ce80670b862be45b38047016a012455388970d2e176c4564049858e09d411e404180ba0194020804900aa0164032805d0082012402b8055965a28e45a6835701cd0126020805d0092015402cc82b081227c44f789fb00b2319c628888f233a31dc70a8a51011e40d48c5853f11fd015602e8065146a035459c8ed515fa27dc04d8bf30ec61d849a7820c8093005c2e180ca80831f7c02e8065002e1b6c39080550082015c4158409077227c44fd805918ce223c883919d18ee28fc024405780ba019451a8b311daa194c2d580dc80832cb451c8b4506ae16ac6ea8dc310560f041e189f113de32745538c51008238540479035028e0e140d488a680ab005c3bd86cf0e421f7c02e86db1b1620ac4f889ef18ce314470a80cb2116468444f89d1019a) (ReplayFast.packedGroup 6 0x2e8a026c027011500de047804d00123bac0318027010a054c01b805c810b01340048eeb00c6009c0f98303011a00de01b808528e60cda046c02700960d3400f4085804e00dc415833713de18243448c5101190136026808e80df009c007837b00de027c5bb405b823e390a026c5bb00123bac0318027009a054c01b8302809b16ec00780270c26026c0f9913f012e006c05a82510836060a004c027010a009c074800f009a01140138153105627c44d78929009604440048dc31baa1d441d880a300b64a4412a829b0aa20eb435d881b0daa1b5c0ca81730f9204e406081f90e9617b427f84910c5a1b9c90c40a3804e07ca004c00f009a01140138153105627c44d78cdd0011024684587a080b7168c00d82930356421c2be40098cb2195c3278c67135e171c013800f06f607cc18184db00361af40e9804f1132255c49e8931024e002424f922b0dce1d440fc829301b203d2022c1110b7601140d2813102c60ea48338117066a066a026c091001d008e0078027022207cc011805b25220b743c080ef009a02ea048c109276a419c0bf408f804e03a2044c41b04b6060a042c0fb0c120d3a001cb951736000c5c9405d9dd6009c5cd8b931dd202c406340379b8620ac32789f103e2179a013c08f004e01740078037011220ac4fb89db043605641bc4037811e00dc033814a806f023c02e83050296003c07e808f004e04440788171021a01d40ac82730112048c415803713de1e9c6418220806703c40198071020e0512019c03325220212047c00f016e024404781590145023e048808f004e194c30092c11b85024600780d3019e02dc0c980310122029430080e1970a000c5be40a596ee000c5b74091801e033c0c986310062009c02e80d317520244075806b195a167405240cf801e056402e80e1016f019c05b408f81f2023c00781930a56033c0d3876d02b2028c95080270316028c0d3802700ba20ac53989f113de319c62881fb097227742a140a3834e009c0518b6916ee1a2483b40cf801e023c0c98751022218c407584af0b3a053c2ab86af0ba6145c32080e3019d03e6033808f8ea201740078111060a023c07e91f9085e209c1a2815d23c20a4c6c686d5143502de0078017016d023e0d4805d060a1d44013800f02220d3c9d380f90d12023c0788cad0f4e0a4c07e812283530174069807501c1069e02e84c081f3017407c8d00805b20ac4f78c51005902a63338665028a041c0394001815200020d0c69d0001053e0a78000833f0fc4000419b865a00020cac6950001064e13d800083231adc0004085810a0002019c0330001063e1948000831b1a64000406780ce00020c4c3710001061e4548000830b243c0004183987e00020c0c3910001014e0298000800b0014179417f9e9200020bec397000105de4fa800082e70c8c0004171980600020b7d0e1000105a692a800081c7038c0004167a00e00020b1d07b000105760f5800082b700141e94151862600020a6d373000105265248000828f45bc00041459f02000209ec31f000104de9728000826b48040004131a2c20002097cab5000104b68ae80008253458c0004127800a2322092ceb30001048e50780008243372c000411d86ca0002079c0f3000103c6078800081db03b4000411b85ea000208bc3270001044e197800082230bdc000410f87be0002086c3e1000104261eb8000820f085400040ff8426000207ec3670001017602e80c382b2003a02ec00101861aac02e40eb80ea518a06ecb5716d244ec9d08cec819b00043bd86cf21760e5c1fa40598d3e0162061c00f00ba0206000822d1b6a09ea02ec05d029601740b18017001d01d600086130b7645ba02ec05d010202dc15e8075016f00041b3800f05ee03c492a8c03141e07e483382890762458494885f11d6a1244824855304d2018c37493408103017404a946280bb01740078017279e01d601380750316150c0fd882b1b8637541e689f113ee27bc13b8bf318a2422c3d093ea80eb194c1ab8657147e2c0c5b680a321da26ec106401780024954601828907c2005a02ec00f00ea009c0c58543279e0004007882b13e227dc4f789af18ce2fcc628805d10822b4c1d881a500b2020483d405d99ba003c327805900c63bac874883f214e294402e83cb081a10c202cc0590ba6030a03ac00101e216ec8b785ed0cca199c25180731f02083c0ae856e80bb3f045b681a70501016600081a504ba3fb436b91610efe1a0a01cc9ef18a227dc5f9800f06f62d9c580823716bd009e0008699001f003c01c8153001e00e40c5803900b2017401340598072003c0c58001001e00e417a8027069a03c492a8c03141e083c8e5837f035e13bc24a9149015e42c41d24039807207cc0008027001e00e42128c63069a1744232845f030e4b941f4807501d100e601c8027801e009c02c818a814703345a24091969e0d74586408f81120dd41ae882280b30004007802702a60d34078925518060a241bf81af030e023c02a92fb0146058402c408f8002003c013815324aa300c1bf80af0002003c01381531806495414481af030e0dfc078834d1b9217c427686b8804f009c06e80e880df2c0c1b08ae880db00042e9890f25ca01b431a83910fae02dc8704027804e03740a5402781ba009c9e740478b3a01bc318955f0d0a49ca013c001008e))) (q (q (ReplayFast.packedGroup 6 0x52403940158b461c443c78631095e009c0a784f31d460452007c003005a002c13e8005056e16ec00a801906620034362800f052e33b44dc8bf3142a016a007c7110962003c0104019806e002e001834700160cf400c801f000a09c413e80bd0eb5006600182b7068e002c19e840904fa001400a8d87142628446d28c67122e007c00bc003005a00bc1dc86db0fbe1c84367877b1b160a5c676880f18ee46747ee838d02da009200ac003056e001400386cf0ef6362c04a400b800609f4002811d018a01dc22c4005800600b401782b704921af400a833d00560dec13e80450b621a2400282710ca6013c390836d21da26ec13c80390016284c508898518ce24a48c191b90776189c00c805f115a25b40cc850d099a17f2005c02d005e000c329827d0d1216c471189df086a229c4ee894b140e280422e89150776189c05c850d0016049a002c003005a00bc13e82b7008a1a24015837b002a0cf412486bd000a0cc400680071c8628446339045008623f404c4005805e000c13e82b70d1216c41bd833d04921af4390836d1376006c7b78a131422285c6d28901125233b48258e390e0e358c14b800502be005c0a18105081a097c0df88a08037000c124827d056e1a242d8833d0f4e016400d864f2522043c3c0825502c6337c09c84030c52453c4ef405980b24a44087817080b303c40a385f102c2097400b844e803700b402c90450f4e1f0c3e2801b00ca20f200dc02d005e196432b8065112e006a02cc00304fa1a245008c511a46016200dc003005a097c13e8689115a1d9c20681bf0206285c0fa88a103e60ec409c8fed003501963a8829300b3006c0f94045800600b413e802b06f6005419e82490d7a0adc0228271006e0cc4006800706da43b44dd827900b2013c5698a071b4a02fa02cc02d005e1974031889b11fa016404c4063805a00bc32d865d112d01160168003005e00ac13e837b002a0cf412486bd056e171c03a825f06da011487689bb06b60cc4006800700ca1a147218063142618e44d88281009d019601680030c26001c00683310b761af401e86471372399427a926f052d018e7218099142623f46d28c2b010500e670a87c3142628446d2892902ea1c1a015c003005a00bc00a833d04921af415b834708120db487689bb0056097c13e80390d12277c920923f142628643b786591b4a172444b8d63115900e6001802b06da0054124803904e216ec30981f300c3168c04d8f0a80bb00b47c7919c8057000c016836d068e005419e8249056e03f413e802b04e23a3c01cc02d005e000c13e85a90d7a0adc13c833d13760d1c00f872100720dbc91f8c770f861a4c5038a091402227c22e86c312da0bc448284d10a1e125c23d4039800600b401786bd056e09e413e89bb21da197444b803900b31a4c34888ac807300bc01680030d7a0adc13c90ed0cba22344b2827d0b52007c3909013142628442ea89b11b4a11746238d6305e2065c28788d6803f000c01682b7001a001c92940158006005400f827104fa06343964015800600e415b8347003e09c41b6827d0d1217fc14b805d01d204742d18e8b002a348406f805880bb000c017802d049209c42d586530d7a0adc198800d03c2001c4b082f105de26b45008fd91d2e01042c44059823a046c02c81ab0f921fcc694810b0846035c40a83410a8e3dec3a64059823a046c02c8e750a92018407691810342044c2bd874e80b304740e7911f01aa151c976401f80060624025827d04be047400f87c6809f000c01682b70662001c6e240398072047406280e88073184c0c780cb08ad00be0018368805b000c15840278da2029a010c5bb00b1003e07981770f3a059a004c14f030e00ba001c0c30012000c010802700ba054a001c021004e054c010834d0006009c0078111024a012c0c280e715990086013946f0041008e09881110059008601180270042018ca3980230042018c01c882b13de31440018027001e557c03586851ede16ec02786130466191c0568644809f16ec084812f030205fc0c2886901fe013c060406381c22dfa027c6670a2e1912010c02728ea009c01080e8805b04841d381551f5d0086011804f00c620ac4f78c51234227dc4ed89f118ce000c013901f03e6008411990430282290c0164063905627bc6288003001e04445a38b4f1ec632a48218ad1195a100c0d185bb00f2184c03e4039814a2dc2011c02728de008c41589ef18a227dc5f989f1138a000c013800f022200e40318b77147e2d145b4913b27422dbc06e91a11aca35bc7068e231ede38e4388821f097e168c44f804b160613dc4b68881094a3554055823f0da603fc0fb40638006170c0c8404d80e2041c0944039811e000c367877b1b160642011c82b087600e4011860f009901760078109004e0a0c0c04039800600e44154059815217ba027c00f01120424013817f023a10644348c57224a0d0201cc027009610ec011806f009a184430a8038809b27bc62889f717e6009c007837b15f204ec5784023804e008c074403780b2043c08881a502320162001c0030013009c04940038186003c1bd800900c63bac01b8003009a01946e1882b02f227c44fb89ef135e319c4e289db17e6314466e804f0dc608bc44b815b111a259402e806b2abe0c8404881dd081a102c60881d1173901765898ba92aa6) (ReplayFast.packedGroup 5 0xbc4177824e801b1704000c02d000a001c001800d0662055c0008297056e1ebc13e8e11002a26e41a389c5021233f49da4015800a000c0168007005e055c19882950d8a132470892ef114a26e2006c00500060c2c000829704fa01ec22a400b9fce4a4407985f08003001c01680050006000415b830b00160cc40068271084e09f2006c11d02360154092804b030a01c42ce89710cea025c24380e480170014001802d000e000415b87af061610ec03d827106da194c13e86891ede04042c98a1314221db43b58da51252412c00540018006001400a830b0466047400b800d021204bc0268001030100360018005005a00bc003830b0466047400b8135056e003400a8331052a0db4362827104fa16a426d87af068e16440d8832100da00fc44f88a50a5625e44eb8a8c802f000c002802d000e0c2c00a83310d8a08cc138827d0b520adc3d7818d01660d1c2c88046802b0014001830b000a04cc0438184801b00140168003061608cc3a88157026604dc367811d03020614059813d003a04d49b8852302dd002e003802f0f5e16ac1dd816b02b60e044e183850d8e493a003c00500060aca002c00d01d2000c00682710016001413e800702b2015c3ad400d800a002c02483768017000c002827d000e31fc124800b0006034c138833d066200341b68787005a00bc32985b10d8a0ee44218a07141228044d88da5120222bc48a86c31d2a35749a782f10069002e01680030016097c124800501a609f42d88007067a31fc19886c5001a05641da8347077200544218a071412280450589b11b4a24044e486c30b920bc4681836d115e3a549a78491115a17b401480d1027e07040bd4015800600141da800b04be09f432787c7000e0182005c0490009001e8cd8005800600b415b80050016005400c8271002e09f4344800700061d6c001802d005e1b3c3908689067a194c2d586db0fbe1c442d18db502fa033403987a702ca263c7b781010796284455389290a66189a003c00d000e040200bc003002e0066001800b000a0adc00c8331000e1b142e18393052d00660018015000a1b3c3bd8d8b052e09f4303803304bd0056001802d00160adc1a3801504e2194c00c833d0f7648fa00cc003002a005e138800504fa00ec3ad401580060d1c00282b7002a006419e84091b0e284c5088da518ce245c00f801704f9006604e8004802b000c00282b7000e1b3c3bd8d8b001f019c0f9400b800609f400782710eb6000c01680050e22002c00780370662003415b80070d8a020400a8019080610ac42d84b5110e02d450884ff0c9e00f4274881b0ba6055407f8c18803304c4090815501ee)) (q (ReplayFast.packedGroup 4 0x12c41b682cd002a002c09589d718ce0564009400b99d6061c005819e802b000c002802d0ea2055c0cf8cea8013000c0038001067a0adc3d7800904e200541b682cd1b0a275c4ea8c6718a200b40178007000600043d78ca7067a0b2c82f83cd112e014413e4015800a000c016802f000e002413882b70f5e136c0068001067a1d440ab876d06da0b3413e85a9002a005c32986891ede263c2cc8a11142a0f3449489db0c4e156c0504017800600c4172846f00450056001802d005e001c19e82cd056e0d1c1b783b90812361c32e8063142a286446889db111e028421f844300fe27fa004c00700060adc0068001067a08cc1b68009182609f2004c003000a00b425887510012055a006c00500060004124830b0d7a034c006801503e60564057867502a10056001802d000e092413880690675004e8ce8346801b0014001836d0002004c025824704921af41858787000600b40038765067a2f1c006805c802700140168007005e000c18580d304fa16c41b682490d7a1d94000833d02b20d1c5e383b900ba004c5038a091402373417882ef1362276c48a8c231fb237bc0fc853502d200d4138400d941212444ed85f309f900060038005005a000c00080d304fa16c400683310f521b140ab815900a60d1c10f84831372319c4e289e30082) (q (ReplayFast.packedGroup 3 0x209c6758005000209c4329883d1412276c19e836d0b8a37bc2c380fd029a00440968a1b0df2121c2794013800e00b4001800500020024069800b04e2194c41e8a0913b60cf400686cf06da36143d382cd0236209c6758a0b111e1d1c6c6848b019200441a5834d2405001600180090f0e00140168007000600bc000833d001a055c367836d059a00243b5876d0eaa1d44069800b04e2136c9368a07141228046d289db122a004c3f5827d1c72005482589c2802b00b43298bc507761594515850c8027001c016802f0ca616ac3d387b10f661d1c27f8bc50c4e067437b400b800e00b40018009104e003408d8001067a) (ReplayFast.packedGroup 2 0x300020a5c06d8001001e0032000c00300121e1c0038003005a0024069800b04e2194c0008005107a28244ed833d00220cc475b836c802300b40018001067a0ee400480d30016209c006811b19d6171400980e9000e00b4001800d0f0a002c00480d30236))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463887 : (runProg 6 (evenMask 217) (s2463887,get4 s2463887 0) p2463887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h84 h91 h107 h112 h115 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463887 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2906 u128 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3873,Z856,Z856⟩,Z1533,(R u44 Z2226 44)⟩,⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1093 70),Z3958,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),Z2374⟩,⟨⟨Z478,Z3531,Z478,Z478⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4036 u84 84),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1857,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3716,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1431,(R Z4129 u107 107),Z1431,Z1431⟩,(R u71 Z2003 71),Z2783⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z902 51),Z3898,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u91 Z1565 91),Z2283⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3380,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1127 7),Z3978,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1720,Z2422⟩,⟨⟨Z556,Z3570,Z556,Z556⟩,⟨Z1306,Z4056,Z1306,Z1306⟩,Z1892,Z2700⟩,⟨⟨(R u7 Z704 7),Z3750,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1466,Z4160,Z1466,Z1466⟩,(R u112 Z2051 112),Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1013,Z3918,Z1013,Z1013⟩,(R Z1610 u64 64),Z2317⟩,⟨⟨(R u65 Z399 65),Z3441,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1168,(R Z3996 u107 107),Z1168,Z1168⟩,Z1747,(R u57 Z2496 57)⟩,⟨⟨Z592,Z3614,Z592,Z592⟩,⟨(R u91 Z1369 91),Z4089,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z1926,Z2739⟩,⟨⟨Z751,Z3792,Z751,Z751⟩,Z1490,(R u121 Z2107 121),Z2821⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3236 u59 59) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z3938,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1636 u128 128),(R Z2355 u48 48)⟩,⟨⟨Z443,Z3495,Z443,Z443⟩,⟨(R Z1212 u84 84),Z4016,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1806,Z2560⟩,⟨⟨(R Z628 u69 69),Z3654,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1395,Z4109,Z1395,Z1395⟩,(R u7 Z1968 7),Z2761⟩,⟨⟨(R u1 Z811 1),Z3833,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,Z2150,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2910 u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3877,Z866,Z866⟩,Z1538,(R u44 Z2233 44)⟩,⟨⟨(R u71 Z303 71),Z3331,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1100 70),Z3962,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),Z2394⟩,⟨⟨(R u91 Z503 91),Z3546,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1270,(R Z4041 u84 84),Z1270,Z1270⟩,Z1869,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3722,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1440,Z4135,Z1440,Z1440⟩,Z2014,Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3052,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z935 91),Z3903,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1570,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3386,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1139 71),(R Z3982 u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,(R u112 Z2465 112)⟩,⟨⟨Z565,Z3591,Z565,Z565⟩,⟨(R Z1318 u122 122),Z4061,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1904 u69 69),Z2706⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1477 u125 125),Z4164,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u57 Z2067 57),(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z163,(R (R (R Z3205 u122 122) u125 125) u128 128),Z163,Z163⟩,⟨(R Z1027 u5 5),Z3922,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1614,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3458,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1176,Z4002,Z1176,Z1176⟩,(R u51 Z1754 51),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z601 u5 5),Z3619,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1373 91),Z4093,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u70 Z1941 70),(R Z2748 u125 125)⟩,⟨⟨(R u112 Z775 112),Z3806,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1494,(R u44 Z2118 44),Z2835⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3256,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1065 6),Z3944,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,(R u112 Z2359 112)⟩,⟨⟨Z454,Z3505,Z454,Z454⟩,⟨(R u57 Z1223 57),Z4021,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1828,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z3665,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1405 91),(R Z4113 u107 107),(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u7 Z1976 7),Z2766⟩,⟨⟨(R u65 Z826 65),Z3840,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1518,(R Z2165 u108 108),(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2928 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3882,Z878,Z878⟩,Z1550,(R u44 Z2243 44)⟩,⟨⟨(R u71 Z311 71),Z3341,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,Z3970,Z1110,Z1110⟩,Z1693,Z2399⟩,⟨⟨(R u44 Z531 44),Z3553,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1275,(R Z4046 u84 84),Z1275,Z1275⟩,Z1879,Z2685⟩,⟨⟨Z686,Z3733,Z686,Z686⟩,⟨(R Z1453 u61 61),Z4139,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2038,Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3100 u122 122) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z956,Z3907,Z956,Z956⟩,Z1575,Z2303⟩,⟨⟨(R u1 Z376 1),Z3412,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1148 71),Z3988,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1733,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R Z576 u108 108),Z3596,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u91 Z1353 91),Z4079,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u6 Z1914 6),Z2719⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R u57 Z2076 57),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3209 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z3930,Z1035,Z1035⟩,Z1619,Z2334⟩,⟨⟨Z421,Z3470,Z421,Z421⟩,⟨Z1186,Z4008,Z1186,Z1186⟩,Z1768,(R u121 Z2522 121)⟩,⟨⟨Z612,Z3627,Z612,Z612⟩,⟨Z1387,Z4099,Z1387,Z1387⟩,(R u70 Z1949 70),Z2753⟩,⟨⟨Z786,Z3817,Z786,Z786⟩,Z1500,Z2124,Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3260 u125 125) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),Z3948,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),Z2363⟩,⟨⟨Z463,Z3512,Z463,Z463⟩,⟨(R u57 Z1235 57),Z4027,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1844,Z2573⟩,⟨⟨(R u6 Z647 6),Z3684,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1413,Z4119,Z1413,Z1413⟩,(R u71 Z1988 71),Z2771⟩,⟨⟨(R u65 Z834 65),Z3859,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1523,(R (R Z2169 u108 108) u122 122),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2938 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z894 u84 84),Z3886,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u91 Z1561 91),Z2276⟩,⟨⟨Z315,Z3373,Z315,Z315⟩,⟨(R u7 Z1120 7),Z3974,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1705,(R u112 Z2411 112)⟩,⟨⟨(R u44 Z543 44),Z3563,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1293 u58 58),Z4051,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1884,(R (R Z2695 u84 84) u115 115)⟩,⟨⟨(R u7 Z697 7),Z3739,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1459,Z4151,Z1459,Z1459⟩,Z2043,Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z975 u52 52),Z3913,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1584,Z2309⟩,⟨⟨(R u1 Z385 1),Z3422,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1155 71),Z3992,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1743,(R (R u112 (R Z2487 u108 108) 112) u128 128)⟩,⟨⟨Z580,Z3610,Z580,Z580⟩,⟨(R u91 Z1357 91),Z4085,(R u91 Z1357 91),(R u91 Z1357 91)⟩,(R u6 Z1921 6),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,(R u57 Z2083 57),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z3934,Z1043,Z1043⟩,Z1627,Z2339⟩,⟨⟨Z433,Z3486,Z433,Z433⟩,⟨Z1193,Z4012,Z1193,Z1193⟩,(R (R Z1798 u107 107) u115 115),(R Z2537 u115 115)⟩,⟨⟨Z619,Z3641,Z619,Z619⟩,⟨Z1391,(R Z4103 u107 107),Z1391,Z1391⟩,Z1958,Z2757⟩,⟨⟨(R u1 Z802 1),Z3828,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,(R u44 Z2132 44),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3318,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1079,Z3954,Z1079,Z1079⟩,(R u1 Z1658 1),(R u112 Z2368 112)⟩,⟨⟨Z471,Z3521,Z471,Z471⟩,⟨(R u121 Z1251 121),Z4031,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1849 u108 108),Z2586⟩,⟨⟨(R u6 Z653 6),Z3696,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1427 u84 84),(R Z4123 u107 107),(R Z1427 u84 84),(R Z1427 u84 84)⟩,(R u71 Z1997 71),Z2779⟩,⟨⟨Z845,Z3863,Z845,Z845⟩,Z1529,(R u44 Z2179 44),Z2895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2907 u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3874,Z858,Z858⟩,Z1534,(R u44 Z2227 44)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3325,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1095 70),(R Z3959 u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2380⟩,⟨⟨Z481,Z3534,Z481,Z481⟩,⟨(R u121 Z1260 121),(R Z4037 u84 84),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1860,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3718,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1433,(R Z4130 u107 107),Z1433,Z1433⟩,(R u71 Z2004 71),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z3026 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z905 51),Z3900,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u91 Z1566 91),Z2287⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3382,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1129 7),Z3979,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1721,Z2424⟩,⟨⟨Z559,Z3582,Z559,Z559⟩,⟨Z1307,Z4058,Z1307,Z1307⟩,Z1895,Z2701⟩,⟨⟨(R u7 Z706 7),Z3752,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1468,Z4161,Z1468,Z1468⟩,(R u112 Z2054 112),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1019,(R Z3919 u107 107),Z1019,Z1019⟩,(R Z1611 u64 64),Z2320⟩,⟨⟨(R u65 Z402 65),Z3443,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1170,Z3997,Z1170,Z1170⟩,(R u51 Z1749 51),(R u57 Z2497 57)⟩,⟨⟨Z593,Z3615,Z593,Z593⟩,⟨(R u91 Z1370 91),Z4090,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u70 Z1935 70),Z2742⟩,⟨⟨(R Z761 u48 48),Z3801,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1491,(R u121 Z2109 121),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3237 u59 59) u61 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z3941,Z1057,Z1057⟩,(R Z1637 u128 128),(R u112 Z2356 112)⟩,⟨⟨Z450,Z3498,Z450,Z450⟩,⟨(R Z1214 u84 84),Z4018,(R Z1214 u84 84),(R Z1214 u84 84)⟩,(R u44 Z1810 44),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z631 u69 69),Z3656,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1400 u27 27),Z4110,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u7 Z1971 7),Z2762⟩,⟨⟨Z814,Z3835,Z814,Z814⟩,Z1514,Z2152,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2911 u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3879,Z868,Z868⟩,Z1543,(R u44 Z2237 44)⟩,⟨⟨(R u71 Z308 71),Z3333,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1102 70),Z3965,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1684 65),Z2395⟩,⟨⟨(R u91 Z506 91),Z3547,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1271,(R Z4043 u84 84),Z1271,Z1271⟩,(R Z1874 u5 5),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3725,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1450 u61 61),Z4136,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2017,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z947 u84 84) u115 115),Z3904,(R (R Z947 u84 84) u115 115),(R (R Z947 u84 84) u115 115)⟩,(R u91 Z1571 91),(R Z2300 u61 61)⟩,⟨⟨Z368,Z3388,Z368,Z368⟩,⟨(R u71 Z1142 71),Z3983,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,(R u112 Z2470 112)⟩,⟨⟨Z567,Z3593,Z567,Z567⟩,⟨(R Z1319 u122 122),Z4062,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1905,Z2707⟩,⟨⟨(R u71 Z720 71),Z3763,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1478 u125 125),Z4165,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2070 57),Z2808⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1029 u5 5),Z3925,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1615,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3465,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1178,Z4005,Z1178,Z1178⟩,(R u51 Z1758 51),(R u57 Z2505 57)⟩,⟨⟨(R Z602 u5 5),Z3620,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1374 91),Z4095,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨(R u112 Z778 112),Z3810,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1496,(R u44 Z2119 44),Z2836⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3257,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1067 6),(R Z3945 u84 84),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨Z457,Z3508,Z457,Z457⟩,⟨(R u57 Z1225 57),(R Z4022 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1837,Z2568⟩,⟨⟨(R u6 Z641 6),Z3668,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1407 91),Z4114,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u7 Z1977 7),Z2767⟩,⟨⟨(R u65 Z828 65),Z3841,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1519,(R (R Z2166 u108 108) u122 122),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3883,Z880,Z880⟩,(R Z1555 u27 27),(R (R u44 Z2244 44) u48 48)⟩,⟨⟨(R u71 Z312 71),Z3351,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1113 7),Z3971,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,Z2401⟩,⟨⟨Z538,Z3555,Z538,Z538⟩,⟨Z1277,(R Z4047 u84 84),Z1277,Z1277⟩,Z1880,Z2687⟩,⟨⟨(R u7 Z688 7),Z3735,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1454 u61 61),Z4148,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u112 Z2039 112),Z2793⟩⟩,⟨⟨⟨Z88,(R (R (R Z3101 u108 108) u122 122) u128 128),Z88,Z88⟩,⟨Z957,Z3908,Z957,Z957⟩,Z1576,Z2304⟩,⟨⟨(R u1 Z377 1),Z3413,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1150 71),Z3989,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1736,(R (R u112 (R Z2484 u108 108) 112) u128 128)⟩,⟨⟨(R Z577 u108 108),Z3602,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u91 Z1354 91),(R Z4080 u107 107),(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u6 Z1915 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,(R u57 Z2078 57),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3210 u122 122) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z3931,Z1037,Z1037⟩,Z1621,Z2335⟩,⟨⟨Z424,Z3472,Z424,Z424⟩,⟨Z1187,Z4009,Z1187,Z1187⟩,Z1773,(R u121 Z2523 121)⟩,⟨⟨Z613,Z3632,Z613,Z613⟩,⟨Z1388,Z4100,Z1388,Z1388⟩,(R u70 Z1950 70),Z2754⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,Z1502,Z2126,Z2847⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3261 u125 125) u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z3951,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨Z466,Z3515,Z466,Z466⟩,⟨(R Z1237 u27 27),Z4028,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R Z1846 u108 108),Z2579⟩,⟨⟨(R u6 Z648 6),Z3689,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1414,Z4120,Z1414,Z1414⟩,(R u71 Z1991 71),Z2776⟩,⟨⟨(R u65 Z835 65),Z3860,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1525,(R u44 Z2171 44),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2942 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z895 u84 84),Z3895,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1562,Z2278⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3375,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),Z3975,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1707,(R u112 Z2412 112)⟩,⟨⟨Z548,Z3564,Z548,Z548⟩,⟨(R Z1294 u58 58),Z4052,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1886,(R (R Z2696 u84 84) u115 115)⟩,⟨⟨(R u7 Z700 7),Z3741,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1460,Z4152,Z1460,Z1460⟩,(R u112 Z2045 112),Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3178,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z976 u52 52),Z3914,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1587,Z2311⟩,⟨⟨(R u1 Z386 1),Z3424,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1156 71),Z3993,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1744,Z2488⟩,⟨⟨Z583,Z3611,Z583,Z583⟩,⟨(R u91 Z1358 91),Z4086,(R u91 Z1358 91),(R u91 Z1358 91)⟩,(R u6 Z1923 6),Z2729⟩,⟨⟨Z735,Z3787,Z735,Z735⟩,Z1486,(R u121 Z2096 121),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,Z3935,Z1045,Z1045⟩,Z1630,Z2346⟩,⟨⟨Z437,Z3488,Z437,Z437⟩,⟨Z1198,Z4013,Z1198,Z1198⟩,Z1799,Z2541⟩,⟨⟨Z622,Z3642,Z622,Z622⟩,⟨Z1392,Z4104,Z1392,Z1392⟩,(R u7 Z1962 7),Z2758⟩,⟨⟨(R u1 Z804 1),Z3829,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,Z2135,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3319,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1086 70),Z3955,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1661,(R u112 Z2369 112)⟩,⟨⟨Z472,Z3522,Z472,Z472⟩,⟨(R u121 Z1252 121),(R Z4032 u84 84),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1850 u108 108),(R Z2588 u122 122)⟩,⟨⟨Z656,Z3708,Z656,Z656⟩,⟨Z1428,(R Z4125 u107 107),Z1428,Z1428⟩,(R u71 Z1999 71),Z2780⟩,⟨⟨Z847,Z3864,Z847,Z847⟩,Z1530,Z2181,Z2897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2908,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3875,Z860,Z860⟩,Z1536,(R u44 Z2231 44)⟩,⟨⟨(R u71 Z301 71),Z3327,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1097 70),(R Z3960 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨Z487,Z3540,Z487,Z487⟩,⟨(R u121 Z1261 121),(R (R Z4038 u84 84) u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1863,(R u51 Z2613 51)⟩,⟨⟨(R u70 Z670 70),Z3719,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1434,(R Z4131 u107 107),Z1434,Z1434⟩,Z2005,Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 (R u91 Z3029 91) 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z911 51),Z3901,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u91 Z1567 91),Z2289⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3384,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1130 7),Z3980,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1722,(R Z2434 u107 107)⟩,⟨⟨Z561,Z3585,Z561,Z561⟩,⟨Z1312,Z4059,Z1312,Z1312⟩,(R Z1900 u69 69),Z2703⟩,⟨⟨Z709,Z3754,Z709,Z709⟩,⟨Z1471,Z4162,Z1471,Z1471⟩,Z2060,Z2805⟩⟩,⟨⟨⟨Z141,(R (R Z3184 u58 58) u64 64),Z141,Z141⟩,⟨Z1022,(R Z3920 u107 107),Z1022,Z1022⟩,(R Z1612 u64 64),(R Z2323 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3445,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1172,Z3998,Z1172,Z1172⟩,Z1751,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z596,Z3616,Z596,Z596⟩,⟨(R u91 Z1371 91),Z4091,(R u91 Z1371 91),(R u91 Z1371 91)⟩,(R u70 Z1938 70),Z2745⟩,⟨⟨(R u112 Z769 112),Z3803,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1492,(R Z2112 u107 107),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3254,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1060 6),Z3942,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1638 u128 128),(R u112 Z2357 112)⟩,⟨⟨Z451,Z3500,Z451,Z451⟩,⟨(R Z1215 u84 84),Z4019,(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R u44 Z1817 44),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z633,Z3661,Z633,Z633⟩,⟨(R u91 Z1402 91),Z4111,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u7 Z1973 7),Z2764⟩,⟨⟨(R u65 Z821 65),Z3837,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,Z2161,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z870,Z3880,Z870,Z870⟩,Z1544,(R u44 Z2238 44)⟩,⟨⟨(R u71 Z309 71),Z3335,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1103 70),Z3966,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),Z2396⟩,⟨⟨(R Z522 u107 107),Z3550,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1272,(R Z4044 u84 84),Z1272,Z1272⟩,(R Z1875 u5 5),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3726,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1451 u61 61),Z4137,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2023,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3087,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,(R Z3905 u84 84),Z952,Z952⟩,(R u91 Z1572 91),(R Z2301 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3390,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z3984,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1730,(R u112 Z2476 112)⟩,⟨⟨Z574,Z3594,Z574,Z574⟩,⟨(R Z1320 u122 122),Z4077,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1909 6),Z2710⟩,⟨⟨(R u71 Z721 71),Z3775,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1479 u125 125),Z4166,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u57 Z2072 57),Z2809⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1032,Z3926,Z1032,Z1032⟩,Z1616,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3467,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1181,Z4006,Z1181,Z1181⟩,(R u51 Z1760 51),(R u57 Z2506 57)⟩,⟨⟨Z609,Z3623,Z609,Z609⟩,⟨Z1375,Z4097,Z1375,Z1375⟩,(R u70 Z1946 70),(R Z2751 u125 125)⟩,⟨⟨(R u112 Z781 112),Z3811,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1497,(R u44 Z2121 44),Z2840⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3258 u125 125) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),(R Z3946 u84 84),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨Z459,Z3509,Z459,Z459⟩,⟨(R u57 Z1226 57),Z4023,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1838,Z2570⟩,⟨⟨(R u6 Z642 6),Z3670,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1408 91),Z4116,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u7 Z1978 7),Z2768⟩,⟨⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,(R (R Z2167 u108 108) u122 122),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2936 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3884,Z889,Z889⟩,(R Z1557 u27 27),(R (R u44 Z2248 44) u48 48)⟩,⟨⟨(R u71 Z313 71),Z3352,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),Z3972,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1699,(R Z2404 u48 48)⟩,⟨⟨(R u44 Z540 44),Z3557,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1291 u58 58),Z4049,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1881,Z2690⟩,⟨⟨(R u7 Z694 7),Z3737,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1456,Z4149,Z1456,Z1456⟩,Z2040,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3102 u108 108) u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z962,Z3911,Z962,Z962⟩,(R u91 Z1578 91),Z2306⟩,⟨⟨(R u1 Z379 1),Z3415,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1152 71),Z3990,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1741,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R Z578 u108 108),Z3606,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u91 Z1355 91),Z4081,(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R u6 Z1918 6),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3783,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,(R u57 Z2080 57),Z2814⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3211,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1039,Z3932,Z1039,Z1039⟩,Z1624,Z2336⟩,⟨⟨Z428,Z3477,Z428,Z428⟩,⟨Z1189,Z4010,Z1189,Z1189⟩,(R (R Z1796 u107 107) u115 115),(R u121 Z2531 121)⟩,⟨⟨Z616,Z3633,Z616,Z616⟩,⟨Z1389,Z4101,Z1389,Z1389⟩,(R u70 Z1951 70),Z2755⟩,⟨⟨(R u1 Z795 1),Z3826,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1505,(R u44 Z2128 44),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3263 u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z3952,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1655 1),(R u112 Z2366 112)⟩,⟨⟨Z468,Z3517,Z468,Z468⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4029,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R Z1847 u108 108),Z2580⟩,⟨⟨(R u6 Z650 6),Z3690,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1417,Z4121,Z1417,Z1417⟩,(R u71 Z1993 71),Z2777⟩,⟨⟨(R u65 Z837 65),Z3861,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1526,(R u44 Z2172 44),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2943 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z897 u84 84),Z3896,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1563,Z2280⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3376,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),Z3976,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1710,(R u112 Z2416 112)⟩,⟨⟨Z554,Z3566,Z554,Z554⟩,⟨(R Z1295 u58 58),(R Z4053 u107 107),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,(R (R Z2697 u84 84) u115 115)⟩,⟨⟨(R u7 Z701 7),Z3746,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1462,Z4158,Z1462,Z1462⟩,(R u112 Z2048 112),Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z977 u52 52),Z3916,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1598,Z2313⟩,⟨⟨Z391,Z3434,Z391,Z391⟩,⟨Z1158,Z3994,Z1158,Z1158⟩,Z1745,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z584,Z3612,Z584,Z584⟩,⟨(R u91 Z1367 91),Z4087,(R u91 Z1367 91),(R u91 Z1367 91)⟩,(R u6 Z1924 6),Z2736⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,Z1487,(R u121 Z2098 121),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1048,Z3936,Z1048,Z1048⟩,Z1634,Z2348⟩,⟨⟨Z440,Z3489,Z440,Z440⟩,⟨Z1204,Z4014,Z1204,Z1204⟩,Z1800,Z2548⟩,⟨⟨Z625,Z3644,Z625,Z625⟩,⟨Z1393,Z4106,Z1393,Z1393⟩,(R u7 Z1965 7),Z2759⟩,⟨⟨(R u1 Z806 1),Z3830,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1511,(R Z2142 u58 58),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3320,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z3956,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),(R u112 Z2371 112)⟩,⟨⟨Z473,Z3524,Z473,Z473⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z4034 u84 84),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R Z1851 u108 108),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3710,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1429,(R Z4127 u107 107),Z1429,Z1429⟩,(R u71 Z2000 71),Z2781⟩,⟨⟨Z849,Z3866,Z849,Z849⟩,Z1531,(R Z2196 u59 59),Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2909 u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3876,Z863,Z863⟩,Z1537,(R u44 Z2232 44)⟩,⟨⟨(R u71 Z302 71),Z3328,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1099 70),Z3961,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1681 65),Z2393⟩,⟨⟨(R Z495 u27 27),Z3545,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1269,(R Z4039 u84 84),Z1269,Z1269⟩,Z1866,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3721,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1439,Z4133,Z1439,Z1439⟩,Z2011,Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 (R u91 Z3038 91) 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z919 u27 27),Z3902,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1569,(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3385,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1132,(R Z3981 u84 84),Z1132,Z1132⟩,Z1724,(R u112 Z2463 112)⟩,⟨⟨Z564,Z3589,Z564,Z564⟩,⟨(R Z1317 u122 122),Z4060,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1901 u69 69),Z2704⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1476 u125 125),Z4163,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2064,Z2806⟩⟩,⟨⟨⟨Z161,Z3204,Z161,Z161⟩,⟨(R Z1025 u5 5),Z3921,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1613 u64 64),(R Z2325 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3446,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1174,Z4001,Z1174,Z1174⟩,(R u51 Z1752 51),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z599,Z3617,Z599,Z599⟩,⟨(R u91 Z1372 91),(R Z4092 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u70 Z1940 70),(R Z2747 u125 125)⟩,⟨⟨(R u112 Z772 112),Z3805,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1493,Z2117,Z2834⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3255,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1063 6),Z3943,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1639 u128 128),(R u112 Z2358 112)⟩,⟨⟨Z453,Z3501,Z453,Z453⟩,⟨Z1216,Z4020,Z1216,Z1216⟩,(R Z1822 u52 52),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z635 6),Z3663,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1404 91),Z4112,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u7 Z1974 7),Z2765⟩,⟨⟨(R u65 Z824 65),Z3839,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R (R Z2164 u108 108) u122 122),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2927 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3881,Z876,Z876⟩,Z1549,(R u44 Z2239 44)⟩,⟨⟨(R u71 Z310 71),Z3339,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1105,Z3969,Z1105,Z1105⟩,Z1687,Z2398⟩,⟨⟨Z527,Z3551,Z527,Z527⟩,⟨Z1274,(R Z4045 u84 84),Z1274,Z1274⟩,(R Z1876 u5 5),Z2684⟩,⟨⟨(R u70 Z679 70),Z3730,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1452 u61 61),Z4138,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2033 u48 48),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3099 u108 108) u122 122) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z953,(R Z3906 u84 84),Z953,Z953⟩,(R u91 Z1573 91),(R Z2302 u61 61)⟩,⟨⟨(R u1 Z373 1),Z3408,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1146 71),Z3987,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1731,(R (R u112 (R Z2482 u108 108) 112) u128 128)⟩,⟨⟨(R Z575 u108 108),Z3595,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1321 u122 122),Z4078,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1912 6),Z2713⟩,⟨⟨(R u71 Z723 71),Z3776,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1480 u125 125),Z4167,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u57 Z2074 57),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3208 u125 125) u128 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z3929,Z1034,Z1034⟩,Z1618,Z2329⟩,⟨⟨Z417,Z3469,Z417,Z417⟩,⟨Z1184,Z4007,Z1184,Z1184⟩,(R u51 Z1763 51),(R u121 Z2519 121)⟩,⟨⟨Z610,Z3625,Z610,Z610⟩,⟨Z1386,Z4098,Z1386,Z1386⟩,(R u70 Z1947 70),(R Z2752 u125 125)⟩,⟨⟨(R u112 Z784 112),Z3816,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1499,Z2122,Z2841⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3259 u125 125) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),Z3947,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1649 1),Z2362⟩,⟨⟨Z460,Z3510,Z460,Z460⟩,⟨(R u57 Z1234 57),Z4025,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1841,Z2571⟩,⟨⟨(R u6 Z644 6),Z3675,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1411 91),Z4118,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z1979,Z2770⟩,⟨⟨(R u65 Z832 65),Z3858,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1522,(R Z2168 u122 122),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2937 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z892 u84 84),Z3885,(R Z892 u84 84),(R Z892 u84 84)⟩,(R Z1560 u27 27),(R (R u44 Z2249 44) u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3372,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1118 7),Z3973,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1701,(R u112 Z2410 112)⟩,⟨⟨(R u44 Z542 44),Z3559,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R Z1292 u58 58),Z4050,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1883,(R Z2694 u115 115)⟩,⟨⟨(R u7 Z695 7),Z3738,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1457,Z4150,Z1457,Z1457⟩,(R u112 Z2042 112),Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3104 u108 108) u122 122) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u52 52),Z3912,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u91 Z1579 91),Z2307⟩,⟨⟨(R u1 Z382 1),Z3417,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1153 71),Z3991,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1742,(R (R u112 (R Z2486 u108 108) 112) u128 128)⟩,⟨⟨(R Z579 u108 108),Z3608,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u91 Z1356 91),Z4083,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u6 Z1920 6),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3784,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,(R u57 Z2081 57),Z2815⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3231,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1041,Z3933,Z1041,Z1041⟩,Z1625,Z2337⟩,⟨⟨Z431,Z3483,Z431,Z431⟩,⟨Z1191,Z4011,Z1191,Z1191⟩,(R (R Z1797 u107 107) u115 115),(R u121 Z2532 121)⟩,⟨⟨Z618,Z3635,Z618,Z618⟩,⟨Z1390,Z4102,Z1390,Z1390⟩,Z1952,Z2756⟩,⟨⟨(R u1 Z798 1),Z3827,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1508,(R u44 Z2130 44),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3317,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z3953,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1656 1),(R u112 Z2367 112)⟩,⟨⟨Z469,Z3519,Z469,Z469⟩,⟨(R u121 Z1249 121),Z4030,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1848,Z2583⟩,⟨⟨(R u6 Z651 6),Z3691,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1420,Z4122,Z1420,Z1420⟩,(R u71 Z1994 71),Z2778⟩,⟨⟨Z840,Z3862,Z840,Z840⟩,Z1528,(R u44 Z2175 44),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2944 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3897,Z898,Z898⟩,Z1564,Z2281⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3378,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1126 7),Z3977,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1715,(R u112 Z2418 112)⟩,⟨⟨Z555,Z3568,Z555,Z555⟩,⟨Z1301,Z4054,Z1301,Z1301⟩,Z1890,(R (R Z2698 u84 84) u115 115)⟩,⟨⟨(R u7 Z703 7),Z3749,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1465,Z4159,Z1465,Z1465⟩,Z2049,Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1004,Z3917,Z1004,Z1004⟩,(R Z1609 u64 64),Z2315⟩,⟨⟨(R u65 Z396 65),Z3437,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1163,(R Z3995 u107 107),Z1163,Z1163⟩,Z1746,(R u57 Z2493 57)⟩,⟨⟨Z590,Z3613,Z590,Z590⟩,⟨(R u91 Z1368 91),Z4088,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u6 Z1925 6),Z2738⟩,⟨⟨Z745,Z3791,Z745,Z745⟩,Z1488,(R u121 Z2100 121),Z2820⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3235 u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z3937,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1635 u128 128),(R Z2351 u48 48)⟩,⟨⟨Z442,Z3491,Z442,Z442⟩,⟨(R Z1210 u84 84),(R Z4015 u84 84),(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u44 Z1804 44),Z2551⟩,⟨⟨(R Z627 u69 69),Z3645,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1394,Z4108,Z1394,Z1394⟩,(R u7 Z1967 7),Z2760⟩,⟨⟨(R u1 Z809 1),Z3832,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1512,Z2148,Z2859⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3321,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1091 70),Z3957,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨Z474,Z3525,Z474,Z474⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z4035 u84 84),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1852,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3712,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1430,(R Z4128 u107 107),Z1430,Z1430⟩,(R u71 Z2002 71),Z2782⟩,⟨⟨Z854,Z3868,Z854,Z854⟩,Z1532,(R u44 Z2225 44),Z2904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463887 ok2463887)
