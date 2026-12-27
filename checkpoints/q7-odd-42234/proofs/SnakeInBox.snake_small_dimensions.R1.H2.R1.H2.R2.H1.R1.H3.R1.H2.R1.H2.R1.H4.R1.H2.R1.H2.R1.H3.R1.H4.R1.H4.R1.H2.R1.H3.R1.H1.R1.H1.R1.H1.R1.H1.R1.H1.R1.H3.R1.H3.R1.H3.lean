import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304224686305) (lf 286739) (lf 286739)) (node (lf 1044931881915941000) (lf 15436226662) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 8560262142083443769540) (lf 15504023779)) (node (node (lf 1695919) (lf 3424567) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 139650460008506) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 62128917192783) (lf 136904835899593)) (node (node (lf 1269787) (lf 3178861) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 16913465468) (lf 68723570860077) (lf 68723570860077)) (lf 136904298930391) (lf 139104127639757)) (node (node (lf 1008894837821472912) (lf 16107044869) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 97926681079912863791333380) (lf 53332690001951) (lf 141303419347177))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 129205167022243) (lf 14362542166) (lf 129205167022243) (lf 129205167022243)) (lf 129207314768067) (lf 1603340847750348836)) (node (node (lf 3422740499) (lf 3375433) (lf 3422740499) (lf 3422740499)) (node (lf 12148170915) (lf 126458065109076) (lf 12148170915) (lf 12148170915)) (lf 8265082710607389065360) (lf 61030076801067)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 8265118743802991411352) (lf 62129856929895)) (node (node (lf 12013854883) (lf 1474695) (lf 12013854883) (lf 12013854883)) (lf 1630279) (lf 122610245099679) (lf 203416228479026))) (node (node (node (lf 110512261243017) (lf 3211535) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234469) (lf 15033761888) (lf 11611234469) (lf 11611234469)) (lf 15906480331) (lf 56631493189671)) (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228276263) (lf 15302606948) (lf 4228276263) (lf 4228276263)) (lf 12544200348022960848916) (lf 1071986469458690218)) (node (node (lf 12684894365) (lf 3506559) (lf 12684894365) (lf 12684894365)) (lf 1144019321196232862) (lf 53332555767837) (lf 132507192090855)) (node (node (lf 125906229469349) (lf 15436144742) (lf 125906229469349) (lf 125906229469349)) (lf 127008023060679) (lf 12986944728738600452128) (lf 141304224653533))) (node (node (node (lf 1679517) (lf 3424547) (lf 1679517) (lf 1679517)) (node (lf 7449468967) (lf 15704948842) (lf 7449468967) (lf 7449468967)) (lf 7449731143) (lf 1044962122311188646)) (node (node (lf 118207768879251) (lf 3375461) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916399648939) (lf 131956697071716) (lf 103916399648939) (lf 103916399648939)) (lf 1540278906820018198) (lf 62129722662957)) (node (node (lf 10671579287) (lf 13422362629) (lf 10671579287) (lf 10671579287)) (lf 5570650179) (lf 123709890928845) (lf 9372026984762366017742)) (node (node (lf 783718705347707014) (lf 1474705) (lf 783718705347707014) (lf 783718705347707014)) (lf 1477224663142137864) (lf 141302345375905) (lf 141304358887615)))) (node (node (node (node (lf 1597573) (lf 1157564759124345056) (lf 1597573) (lf 1597573)) (node (lf 58827831861283) (lf 16107315312) (lf 58827831861283) (lf 58827831861283)) (lf 8560262142083443769480) (lf 15772475619)) (node (node (lf 270353) (lf 3440955) (lf 270353) (lf 270353)) (node (lf 132503030833321) (lf 123158724870216) (lf 132503030833321) (lf 132503030833321)) (lf 62128917192777) (lf 136905372803241)) (node (node (lf 87421711769747) (lf 3375473) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665325) (lf 136903762043033) (lf 132507057823917)) (node (node (lf 2885984291) (lf 16912449541) (lf 2885984291) (lf 2885984291)) (lf 117111747289283) (lf 69825364418591) (lf 141303419314353))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 1053944579064422562) (lf 15436284006) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5436448843) (lf 130307497681093)) (node (node (lf 10403094675) (lf 3490121) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 138552693194836) (lf 837768498751226002) (lf 837768498751226002)) (lf 8855446076609772716176) (lf 13355929156955920744490)) (node (node (lf 6241361947) (lf 3375485) (lf 6241361947) (lf 6241361947)) (lf 8523341871) (lf 122610379350219) (lf 62129856897103)) (node (node (lf 8338730055520019054755) (lf 13422878792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 56630151028807) (lf 140202699579551) (lf 140754200363224))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 12685025453) (lf 16107503728) (lf 12685025453) (lf 12685025453)) (lf 14832738501) (lf 1612349146650951718)) (node (node (lf 117110136316053) (lf 3473751) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 2031834) (lf 1531963) (lf 1531963)) (lf 119311307415701) (lf 1941613)) (node (node (lf 14832607389) (lf 1106053) (lf 14832607389) (lf 14832607389)) (lf 4228358177) (lf 68725718556701) (lf 140203907735783)) (node (node (lf 8412526037914533249156) (lf 16107233392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 127008023109831) (lf 123710025212113) (lf 140754468831420))) (node (node (node (lf 385041) (lf 3309861) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 17047126142) (lf 12819243183) (lf 12819243183)) (lf 14966989007) (lf 136904835916005)) (node (node (lf 963853893275631750) (lf 3506533) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276699) (lf 128658296356966) (lf 105015911276699) (lf 105015911276699)) (lf 122610110881943) (lf 68726792429613)) (node (node (lf 14966579351) (lf 14362001413) (lf 14966579351) (lf 14966579351)) (lf 13624729795) (lf 139103322218653) (lf 9372026984762097385646)) (node (node (lf 97318121824421) (lf 13422960712) (lf 97318121824421) (lf 97318121824421)) (lf 110514274869385) (lf 9445746397716005126304) (lf 140754603065534)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 16912621692) (lf 102816082665643) (lf 102816082665643)) (lf 1486230763086635074) (lf 15772442787)) (node (node (lf 1319057) (lf 3522881) (lf 1319057) (lf 1319057)) (node (lf 1080961228892078224) (lf 131954818023496) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 132505178595533) (lf 9150666052579048063144)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021021) (lf 136903762026697) (lf 139104127590573)) (node (node (lf 3422904355) (lf 1187847) (lf 3422904355) (lf 3422904355)) (lf 125907840344261) (lf 140202833862875) (lf 9445818464107210014896))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 4094009387) (lf 16912679036) (lf 4094009387) (lf 4094009387)) (lf 5436448837) (lf 128108474179749)) (node (node (lf 12013756563) (lf 3342667) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 125358687682646) (lf 103915996881045) (lf 103915996881045)) (lf 5839151171) (lf 131407546245291)) (node (node (lf 4093878293) (lf 3473789) (lf 4093878293) (lf 4093878293)) (lf 69823216705567) (lf 122060556427466) (lf 69826438324327)) (node (node (lf 95119098552483) (lf 14362402902) (lf 95119098552483) (lf 95119098552483)) (lf 56630687948871) (lf 9371954918371161129118) (lf 140754200363224))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906349229) (lf 12483723322) (lf 15906349229) (lf 15906349229)) (lf 1695823) (lf 128108608643239)) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11584834534455804051498) (lf 126458870415456) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 120960776315028) (lf 62129722712109)) (node (node (lf 2080595991) (lf 1245189) (lf 2080595991) (lf 2080595991)) (lf 401441) (lf 123709890977997) (lf 140203907735727)) (node (node (lf 56628003266595) (lf 16912539772) (lf 56628003266595) (lf 56628003266595)) (lf 8486466157489772093574) (lf 141302345490641) (lf 69826438225983))) (node (node (node (lf 1302673) (lf 3195179) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 14631256122) (lf 16040452267) (lf 16040452267)) (lf 16040714443) (lf 132506789404873)) (node (node (lf 119307280490633) (lf 3457383) (lf 119307280490633) (lf 119307280490633)) (node (lf 855787295844221082) (lf 139653412798566) (lf 855787295844221082) (lf 855787295844221082)) (lf 122060287959190) (lf 110016824881924623227781164)) (node (node (lf 6509830175) (lf 15033171973) (lf 6509830175) (lf 6509830175)) (lf 1613893) (lf 8265136760400524181660) (lf 1657386792662171696)) (node (node (lf 128104984289445) (lf 14362484822) (lf 128104984289445) (lf 128104984289445)) (lf 119311039013061) (lf 6913040483) (lf 141304359002361)))) (node (node (node (node (lf 1089541) (lf 3260675) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 1474712) (lf 129205167038635) (lf 129205167038635)) (lf 129206375243971) (lf 1603340847750594628)) (node (node (lf 1543675923) (lf 3227973) (lf 1543675923) (lf 1543675923)) (node (lf 417811) (lf 117661971955796) (lf 417811) (lf 417811)) (lf 123709085556937) (lf 9150666052578913616040)) (node (node (lf 120409073868947) (lf 3424627) (lf 120409073868947) (lf 120409073868947)) (lf 1135011022429913260) (lf 123709622395033) (lf 9298240007368015970476)) (node (node (lf 11476967587) (lf 1245319) (lf 11476967587) (lf 11476967587)) (lf 8412634141899923931268) (lf 123710025162911) (lf 9445818463007429755056))) (node (node (node (lf 1368199) (lf 3260685) (lf 1368199) (lf 1368199)) (node (lf 4094009381) (lf 13423149128) (lf 4094009381) (lf 4094009381)) (lf 7315628109) (lf 1044961022799544484)) (node (node (lf 1243008891726479364) (lf 3375445) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 846776247694688404) (lf 16644751446) (lf 846776247694688404) (lf 846776247694688404)) (lf 46734814781461) (lf 131407411962027)) (node (node (lf 10537361557) (lf 3383707) (lf 10537361557) (lf 10537361557)) (lf 140200551866527) (lf 122060489179290) (lf 69826438324271)) (node (node (lf 125905692565667) (lf 15033491552) (lf 125905692565667) (lf 125905692565667)) (lf 118210990497987) (lf 53332690051153) (lf 208915598639164))) (node (node (node (lf 1286277) (lf 3195163) (lf 1286277) (lf 1286277)) (node (lf 4228259887) (lf 1786036) (lf 4228259887) (lf 4228259887)) (lf 7449747535) (lf 131407143297191)) (node (node (lf 5838659603) (lf 3440993) (lf 5838659603) (lf 5838659603)) (node (lf 11584834533905444192282) (lf 138553498501216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 52232641470535) (lf 68726792478797)) (node (node (lf 10805829787) (lf 1474565) (lf 10805829787) (lf 10805829787)) (lf 5033730115) (lf 139103053766869) (lf 140203773485263)) (node (node (lf 96218610196643) (lf 1245329) (lf 96218610196643) (lf 96218610196643)) (lf 1477224663142154308) (lf 123709890961569) (lf 1720444884026638398))) (node (node (node (lf 1433735) (lf 3178801) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 128655343566906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8781650092566125297862) (lf 128108608430249)) (node (node (lf 972865490711134356) (lf 3391851) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1548349) (lf 139653681234026) (lf 1548349) (lf 1548349)) (lf 119311441764553) (lf 132507057873069)) (node (node (lf 123705863954585) (lf 15435874309) (lf 123705863954585) (lf 123705863954585)) (lf 55530505183301) (lf 9298167940976408625308) (lf 141303419363565)) (node (node (lf 1044931881915957412) (lf 15033573472) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 119310502109321) (lf 7181492323) (lf 141304358969569))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303956250849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1400875) (lf 15704342545) (lf 1400875) (lf 1400875)) (lf 7969930299079227113608) (lf 15772459235)) (node (node (lf 927837191354318982) (lf 3522871) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318524526761) (lf 116561655005256) (lf 97318524526761) (lf 97318524526761)) (lf 53331750395977) (lf 136904835899561)) (node (node (lf 32437673631771) (lf 3342701) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 17047683198) (lf 68723570860061) (lf 68723570860061)) (lf 123709622509721) (lf 139104127639725)) (node (node (lf 1008894837687255184) (lf 16107217008) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 112713432342723) (lf 69825498701903) (lf 132507057856721))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 837765199746654370) (lf 1786008) (lf 837765199746654370) (lf 837765199746654370)) (lf 981897982156300482) (lf 130307766132963)) (node (node (lf 5570256915) (lf 3408201) (lf 5570256915) (lf 5570256915)) (node (lf 12148170899) (lf 128657088397396) (lf 12148170899) (lf 12148170899)) (lf 8855378520966094717072) (lf 13355938164705535475786)) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (lf 516155) (lf 9150593986187843240088) (lf 69826572574827)) (node (node (lf 15235080355) (lf 12482723847) (lf 15235080355) (lf 15235080355)) (lf 47833655337027) (lf 140202699612367) (lf 1859763))) (node (node (node (lf 6198790635083801870468) (lf 3244303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684992683) (lf 15302197348) (lf 12684992683) (lf 12684992683)) (lf 14027432133) (lf 1612349146651181126)) (node (node (lf 117110136283283) (lf 3359063) (lf 117110136283283) (lf 117110136283283)) (node (lf 3422871575) (lf 15436824678) (lf 3422871575) (lf 3422871575)) (lf 1531274456545656852) (lf 1071986469458493610)) (node (node (lf 14832378013) (lf 3539327) (lf 14832378013) (lf 14832378013)) (lf 139650795946142) (lf 68725987057741) (lf 140203907735787)) (node (node (lf 125906229502117) (lf 15704342535) (lf 125906229502117) (lf 125906229502117)) (lf 118211393151171) (lf 1585320401457250336) (lf 141304224653501))) (node (node (node (lf 1679533) (lf 3178789) (lf 1679533) (lf 1679533)) (node (lf 7449600047) (lf 16107602032) (lf 7449600047) (lf 7449600047)) (lf 7449862223) (lf 1071984270166769830)) (node (node (lf 118208171548823) (lf 3391845) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399648923) (lf 16644866148) (lf 103916399648923) (lf 103916399648923)) (lf 1540282755446259734) (lf 68727060930637)) (node (node (lf 12819095707) (lf 13422862408) (lf 12819095707) (lf 12819095707)) (lf 13356277955) (lf 139103322218709) (lf 9372026984762366017710)) (node (node (lf 1035920284480454790) (lf 12482723857) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 114912455614661) (lf 9445746397716005191888) (lf 141304358756543)))) (node (node (node (node (lf 1204359) (lf 1157564758855909600) (lf 1204359) (lf 1204359)) (node (lf 10994520702001000833058) (lf 2031633) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262142083443753096) (lf 15504007363)) (node (node (lf 401425) (lf 3522875) (lf 401425) (lf 401425)) (node (lf 797232803100295312) (lf 125357748158536) (lf 797232803100295312) (lf 797232803100295312)) (lf 101553310987325458780586000) (lf 132506789159081)) (node (node (lf 120407194837147) (lf 3408241) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665309) (lf 123709622493385) (lf 139104396091597)) (node (node (lf 3422855203) (lf 16912523388) (lf 3422855203) (lf 3422855203)) (lf 125907840311491) (lf 12913153249393488019486) (lf 132506789224625))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 15704719466) (lf 1417261) (lf 1417261)) (lf 5167996997) (lf 125909316706469)) (node (node (lf 12013707411) (lf 3162443) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995749) (lf 139652204838996) (lf 103915996995749) (lf 103915996995749)) (lf 5839167571) (lf 13355938164155175485482)) (node (node (lf 2214830101) (lf 3391869) (lf 2214830101) (lf 2214830101)) (lf 8523341855) (lf 122610379350171) (lf 62129856897071)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 56630687899719) (lf 9371954918371161194702) (lf 17181909224))) (node (node (node (lf 368657) (lf 3522835) (lf 368657) (lf 368657)) (node (lf 15906250925) (lf 2031784) (lf 15906250925) (lf 15906250925)) (lf 15906480325) (lf 13208364209366475784230)) (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638710399027) (lf 16913219708) (lf 34638710399027) (lf 34638710399027)) (lf 121510330671253) (lf 62129722712165)) (node (node (lf 8117414157133615939732) (lf 1187845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228259873) (lf 12839366271999003951132) (lf 132507192058063)) (node (node (lf 8412526040113556504708) (lf 2031623) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7896134315035445444742) (lf 141302345490653) (lf 140754468700348))) (node (node (node (lf 647185) (lf 3326245) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 109963645616186) (lf 16040468655) (lf 16040468655)) (lf 16040730831) (lf 128108608659657)) (node (node (lf 963857191877664902) (lf 3359079) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (lf 122609976533143) (lf 110016382146554406048989228)) (node (node (lf 14966841503) (lf 14362386518) (lf 14966841503) (lf 14966841503)) (lf 15235342531) (lf 139103053717709) (lf 9372022478413690945710)) (node (node (lf 128104447402149) (lf 14227767313) (lf 128104447402149) (lf 128104447402149)) (lf 119311039013063) (lf 9445746397715736690848) (lf 140754602934462)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 17046683665) (lf 129204361732267) (lf 129204361732267)) (lf 113813212455107) (lf 8634112179769926238370)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 1466419) (lf 16644636744) (lf 1466419) (lf 1466419)) (lf 123709085573321) (lf 8855486620552901755048)) (node (node (lf 102815008776339) (lf 3506545) (lf 102815008776339) (lf 102815008776339)) (lf 139100905971885) (lf 119311307448473) (lf 9298240007368016167116)) (node (node (lf 6644129827) (lf 1105937) (lf 6644129827) (lf 6644129827)) (lf 125908377215173) (lf 123710025195679) (lf 8892402629997261095088))) (node (node (node (lf 581639) (lf 3178765) (lf 581639) (lf 581639)) (node (lf 7315234859) (lf 17046896766) (lf 7315234859) (lf 7315234859)) (lf 6241787981) (lf 130307497435301)) (node (node (lf 801725406134829203) (lf 3178833) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 103366241173668) (lf 126458199326806) (lf 103366241173668) (lf 103366241173668)) (lf 5839151123) (lf 130307900334283)) (node (node (lf 6241361941) (lf 3506557) (lf 6241361941) (lf 6241361941)) (lf 8523341871) (lf 122060556427418) (lf 61030076833871)) (node (node (lf 99517145063587) (lf 1785863) (lf 99517145063587) (lf 99517145063587)) (lf 98530627489893313900199942) (lf 9371954918370892693662) (lf 2072701))) (node (node (node (lf 1286289) (lf 3277077) (lf 1286289) (lf 1286289)) (node (lf 8707709976289488486564) (lf 13423247432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436465227) (lf 131407277777095)) (node (node (lf 7822230220957683957892) (lf 3342687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455804051482) (lf 128657893703776) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 118761551593620) (lf 68726792478821)) (node (node (lf 6375596059) (lf 1245317) (lf 6375596059) (lf 6375596059)) (lf 1441185969645944864) (lf 139103322218715) (lf 140203773485287)) (node (node (lf 6912532515) (lf 17046683655) (lf 6912532515) (lf 6912532515)) (lf 8486466157489704943750) (lf 141302345490593) (lf 210015244632158))) (node (node (node (lf 1433745) (lf 3244331) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (lf 14966972615) (lf 132506789404841)) (node (node (lf 119307817394313) (lf 3506535) (lf 119307817394313) (lf 119307817394313)) (node (lf 855787295844155546) (lf 131957099724906) (lf 855787295844155546) (lf 855787295844155546)) (lf 118761685827734) (lf 132507057873125)) (node (node (lf 6509830173) (lf 15033475168) (lf 6509830173) (lf 6509830173)) (lf 55530236715075) (lf 9298167940976811344028) (lf 1657386792661942320)) (node (node (lf 128104447385737) (lf 1785873) (lf 128104447385737) (lf 128104447385737)) (lf 128107132035269) (lf 7181475939) (lf 141304359002353)))) (node (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (node (lf 102816082649251) (lf 12483493946) (lf 102816082649251) (lf 102816082649251)) (lf 129207314784459) (lf 1603340847750594596)) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 14631469140) (lf 3959840803) (lf 3959840803)) (lf 132505178579145) (lf 1925227)) (node (node (lf 837756402579759250) (lf 3473779) (lf 837756402579759250) (lf 837756402579759250)) (lf 1135011022429913244) (lf 136904298930329) (lf 9298226494919463764140)) (node (node (lf 12013838499) (lf 1376263) (lf 12013838499) (lf 12013838499)) (lf 8412670170696942895236) (lf 140202833862863) (lf 811091))) (node (node (node (lf 1630343) (lf 3293453) (lf 1630343) (lf 1630343)) (node (lf 7315234853) (lf 14228455508) (lf 7315234853) (lf 7315234853)) (lf 14027432139) (lf 1062975421309026468)) (node (node (lf 99516071190675) (lf 3391829) (lf 99516071190675) (lf 99516071190675)) (node (lf 103366241058964) (lf 138552827412566) (lf 103366241058964) (lf 103366241058964)) (lf 1531274456545771588) (lf 131407411765419)) (node (node (lf 12684861595) (lf 3408255) (lf 12684861595) (lf 12684861595)) (lf 105015844126878) (lf 1810525) (lf 69826438291535)) (node (node (lf 125906229436579) (lf 15301640199) (lf 125906229436579) (lf 125906229436579)) (lf 127007083520195) (lf 53332690051105) (lf 1711436585126035516))) (node (node (node (lf 1417349) (lf 3244315) (lf 1417349) (lf 1417349)) (node (lf 3154468903) (lf 15033860192) (lf 3154468903) (lf 3154468903)) (lf 5302214727) (lf 1071984270166999238)) (node (node (lf 5838725143) (lf 3473761) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559987) (lf 139653010145376) (lf 105016045559987) (lf 105016045559987)) (lf 52232641372183) (lf 68726792478765)) (node (node (lf 10805829783) (lf 1474693) (lf 10805829783) (lf 10805829783)) (lf 5570601027) (lf 121510733455517) (lf 140203773485231)) (node (node (lf 127004935774371) (lf 1376273) (lf 127004935774371) (lf 127004935774371)) (lf 12101424440460528091144) (lf 141302345474257) (lf 1720444884026638398))) (node (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (lf 1712209) (lf 136905372803301)) (node (node (lf 972861642219094152) (lf 3441003) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124077) (lf 16644964464) (lf 4094124077) (lf 4094124077)) (lf 136903762043093) (lf 139104127639781)) (node (node (lf 123705863938201) (lf 15436128358) (lf 123705863938201) (lf 123705863938201)) (lf 55531042054213) (lf 1826911) (lf 141303419363561)) (node (node (lf 8560081976655523119240) (lf 15301640209) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128106595131529) (lf 6913024067) (lf 141304358904033))))) (node (node (node (node (node (lf 1204357) (lf 1157564759124410608) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 15704662122) (lf 58827831877675) (lf 58827831877675)) (lf 8560226109437932765320) (lf 15369789635)) (node (node (lf 1187857) (lf 3359035) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 117661166649416) (lf 132503030849709) (lf 132503030849709)) (lf 62127843418185) (lf 128108474212521)) (node (node (lf 32437539397651) (lf 3285391) (lf 32437539397651) (lf 32437539397651)) (node (lf 8389107757) (lf 139654889193596) (lf 8389107757) (lf 8389107757)) (lf 136903762043081) (lf 139104396091621)) (node (node (lf 1335331) (lf 2031621) (lf 1335331) (lf 1335331)) (lf 117111478853827) (lf 69825498701855) (lf 141303419347153))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 1053937981860438178) (lf 15033630816) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1053955576194228418) (lf 128108474425541)) (node (node (lf 82814444134824463330082835) (lf 3424585) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12550824099) (lf 131955623329876) (lf 12550824099) (lf 12550824099)) (lf 8855446076609906966672) (lf 13355938164705535475754)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 8523341883) (lf 9150593986187843141784) (lf 62129856929839)) (node (node (lf 12013887651) (lf 12483354682) (lf 12013887651) (lf 12013887651)) (lf 56629748359235) (lf 140202699612319) (lf 1851570))) (node (node (node (lf 7379382255801213173892) (lf 3260687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218155) (lf 15436415078) (lf 15906218155) (lf 15906218155)) (lf 14832771277) (lf 1612349146651181094)) (node (node (lf 99516339658901) (lf 3408215) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228177943) (lf 15705260138) (lf 4228177943) (lf 4228177943)) (lf 121510599237829) (lf 1062978719843958954)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (lf 1144019321196232862) (lf 68725987057693) (lf 132507192090831)) (node (node (lf 6641602578041397330052) (lf 15704580202) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127007486173379) (lf 1585320401323032608) (lf 141304224522429))) (node (node (node (lf 918828892453732484) (lf 3195173) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879702699) (lf 2031796) (lf 11879702699) (lf 11879702699)) (lf 14027448523) (lf 1071983720075411622)) (node (node (lf 118208171532435) (lf 3424613) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916399583387) (lf 138553766936676) (lf 103916399583387) (lf 103916399583387)) (lf 12617996332616565440534) (lf 68727060930605)) (node (node (lf 14966579355) (lf 14227767301) (lf 14966579355) (lf 14966579355)) (lf 13624713411) (lf 123709890928797) (lf 8855513644349823500462)) (node (node (lf 1035923583082487942) (lf 12483436602) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 119310502125765) (lf 8302034753247350751392) (lf 140203773386943)))) (node (node (node (node (lf 1335431) (lf 1157563659344281824) (lf 1335431) (lf 1335431)) (node (lf 10994736874783114616866) (lf 2031761) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1663051) (lf 15504007331)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 1080961229026328720) (lf 126457259802696) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 101553901283135817486237712) (lf 136904835670185)) (node (node (lf 102814874558611) (lf 3441009) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021045) (lf 136904298930389) (lf 139104396091565)) (node (node (lf 6644080675) (lf 17046683653) (lf 6644080675) (lf 6644080675)) (lf 125908377182403) (lf 123710025195735) (lf 141303419117745))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 3288703019) (lf 16107372656) (lf 3288703019) (lf 3288703019)) (lf 6241755211) (lf 130307766132933)) (node (node (lf 10403111059) (lf 3195211) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995733) (lf 14631485526) (lf 103915996995733) (lf 103915996995733)) (lf 5704933443) (lf 131407546245347)) (node (node (lf 4093911069) (lf 3416479) (lf 4093911069) (lf 4093911069)) (lf 8523341883) (lf 121510733373595) (lf 69826572574799)) (node (node (lf 55528357404707) (lf 14228185172) (lf 55528357404707) (lf 55528357404707)) (lf 47834057990211) (lf 8265145767599913156766) (lf 17181909208))) (node (node (node (lf 630801) (lf 3178773) (lf 630801) (lf 630801)) (node (lf 12684992677) (lf 16912810108) (lf 12684992677) (lf 12684992677)) (lf 15906611405) (lf 131407277777123)) (node (node (lf 6641530511650192507012) (lf 3277149) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638710399019) (lf 17047437438) (lf 34638710399019) (lf 34638710399019)) (lf 120960776315076) (lf 68727060930667)) (node (node (lf 1302559) (lf 1089553) (lf 1302559) (lf 1302559)) (lf 499761) (lf 12839492374438441746460) (lf 132507192058031)) (node (node (lf 8412526040113757855876) (lf 2031751) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8486430125394151096454) (lf 123710025179345) (lf 139104060407996))) (node (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 116560715481146) (lf 11745452199) (lf 11745452199)) (lf 13893198023) (lf 128108608659625)) (node (node (lf 963857191810515078) (lf 3408231) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 102816351084699) (lf 16644882534) (lf 102816351084699) (lf 102816351084699)) (lf 122060287959238) (lf 110016824881924623630434348)) (node (node (lf 8191210140627843104918) (lf 1785861) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15235375299) (lf 139103053717661) (lf 1974385)) (node (node (lf 128104447402121) (lf 14228267092) (lf 128104447402121) (lf 128104447402121)) (lf 128107668906183) (lf 9445746396616225063072) (lf 1153061708313116862)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 17046839422) (lf 102815948431523) (lf 102815948431523)) (lf 120410416455883) (lf 1876069)) (node (node (lf 1712273) (lf 3178821) (lf 1712273) (lf 1712273)) (node (lf 483379) (lf 138551887888456) (lf 483379) (lf 483379)) (lf 132505178595529) (lf 9150634525732254580904)) (node (node (lf 120407194820755) (lf 3359091) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971869) (lf 136903762026649) (lf 9298240007368016167084)) (node (node (lf 87650737709102135901454371) (lf 1187975) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 125908377247941) (lf 123710025162959) (lf 9445818464107209818288))) (node (node (node (lf 1122439) (lf 3195149) (lf 1122439) (lf 1122439)) (node (lf 4094042157) (lf 1474728) (lf 4094042157) (lf 4094042157)) (lf 6241755205) (lf 1062977070778040516)) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (node (lf 103366241173652) (lf 128657222615126) (lf 103366241173652) (lf 103366241173652)) (lf 1744981) (lf 130307900137643)) (node (node (lf 6241624093) (lf 3539325) (lf 6241624093) (lf 6241624093)) (lf 8523341855) (lf 999920078253801626) (lf 61030076833839)) (node (node (lf 125905424130211) (lf 1785991) (lf 125905424130211) (lf 125905424130211)) (lf 98531217785703672605851654) (lf 9371950412022486253726) (lf 208915598770268))) (node (node (node (lf 1417361) (lf 3227927) (lf 1417361) (lf 1417361)) (node (lf 1433647) (lf 14228553812) (lf 1433647) (lf 1433647)) (lf 5436465223) (lf 128108608413863)) (node (node (lf 7822230220957885309060) (lf 3375457) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11584834534455803985946) (lf 131956428636256) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 120960574849172) (lf 59930565189709)) (node (node (lf 4228112407) (lf 1376261) (lf 4228112407) (lf 4228112407)) (lf 1597507) (lf 123709890977949) (lf 131407411994831)) (node (node (lf 6912598055) (lf 17046757502) (lf 6912598055) (lf 6912598055)) (lf 1646665) (lf 123709890961617) (lf 210015244632126))) (node (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (lf 16040714439) (lf 136904835915977)) (node (node (lf 720660063086346376) (lf 3539303) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846779546229620890) (lf 16644915306) (lf 846779546229620890) (lf 846779546229620890)) (lf 122060220711062) (lf 139104396091627)) (node (node (lf 10625756950164884652048) (lf 15301640197) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 55531042021443) (lf 9298167940976811278492) (lf 1657386792527724592)) (node (node (lf 128104984289417) (lf 1786001) (lf 128104984289417) (lf 128104984289417)) (lf 114912455598217) (lf 6778806339) (lf 141304359002337)))) (node (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 129204361715875) (lf 13423018056) (lf 129204361715875) (lf 129204361715875)) (lf 120410416439491) (lf 1603336999258325028)) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (node (lf 3959840787) (lf 123159530176596) (lf 3959840787) (lf 3959840787)) (lf 132506252353741) (lf 61030211084331)) (node (node (lf 981871590655615122) (lf 3506547) (lf 981871590655615122) (lf 981871590655615122)) (lf 1135011022429847708) (lf 136903761928345) (lf 9298240007367613317292)) (node (node (lf 15235063971) (lf 1376391) (lf 15235063971) (lf 15235063971)) (lf 8412670172895966150788) (lf 122610245099727) (lf 811059))) (node (node (node (lf 1122313) (lf 3326221) (lf 1122313) (lf 1122313)) (node (lf 7315365933) (lf 14362673238) (lf 7315365933) (lf 7315365933)) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 117108257235091) (lf 3424597) (lf 117108257235091) (lf 117108257235091)) (node (lf 417815) (lf 139652339056726) (lf 417815) (lf 417815)) (lf 1531274456545771540) (lf 129207851638955)) (node (node (lf 14832345243) (lf 3441023) (lf 14832345243) (lf 14832345243)) (lf 139650796044462) (lf 53332555767885) (lf 69826438291503)) (node (node (lf 99517413531813) (lf 15301927012) (lf 99517413531813) (lf 99517413531813)) (lf 118211393167559) (lf 1585320401457348688) (lf 1711436585126035516))) (node (node (node (lf 1679493) (lf 3277083) (lf 1679493) (lf 1679493)) (node (lf 7449468971) (lf 15302295652) (lf 7449468971) (lf 7449468971)) (lf 7449731147) (lf 1071984270166999206)) (node (node (lf 10256777031044682629126) (lf 3490145) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105016045559979) (lf 126459138850916) (lf 105016045559979) (lf 105016045559979)) (lf 1540282755446358086) (lf 68727060930661)) (node (node (lf 12819112095) (lf 12482723845) (lf 12819112095) (lf 12819112095)) (lf 5033746499) (lf 139103053766861) (lf 140203773452495)) (node (node (lf 127005338443943) (lf 1376401) (lf 127005338443943) (lf 127005338443943)) (lf 1477220814650114056) (lf 141302345474209) (lf 1720444884026638398))) (node (node (node (lf 1433759) (lf 3359031) (lf 1433759) (lf 1433759)) (node (lf 7583703087) (lf 16644522042) (lf 7583703087) (lf 7583703087)) (lf 53331750412361) (lf 132506789388489)) (node (node (lf 972865490711134344) (lf 3457387) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124061) (lf 138554572243056) (lf 4094124061) (lf 4094124061)) (lf 119311441764505) (lf 130307900350669)) (node (node (lf 725166411895472272) (lf 15704342533) (lf 725166411895472272) (lf 725166411895472272)) (lf 55531042086981) (lf 53332690001999) (lf 132507192074449)) (node (node (lf 1044928033423917192) (lf 15302008932) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 128107668971721) (lf 6913024035) (lf 141304224751857))))) (node (node (node (node (node (lf 1335429) (lf 1157564759124410592) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 16107044881) (lf 58827831894059) (lf 58827831894059)) (lf 8560262138234951729288) (lf 15369789603)) (node (node (lf 139273) (lf 3391803) (lf 139273) (lf 139273)) (node (lf 132503030849705) (lf 14631370824) (lf 132503030849705) (lf 132503030849705)) (lf 62128917192781) (lf 136905372803273)) (node (node (lf 1270031589472165906) (lf 3342703) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 8389107741) (lf 119311441666201) (lf 132507057823949)) (node (node (lf 2617548835) (lf 2031749) (lf 2617548835) (lf 2617548835)) (lf 125907571876035) (lf 69825364418639) (lf 141303419314385))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 1053944578930204834) (lf 15302066276) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1679437) (lf 128108474425509)) (node (node (lf 10134659219) (lf 3457353) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 16644735060) (lf 12550824083) (lf 12550824083)) (lf 8855446076609906933904) (lf 13355938164705535279146)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 1040447) (lf 9150593986187708924056) (lf 69826572574823)) (node (node (lf 15235113123) (lf 13422362631) (lf 15235113123) (lf 15235113123)) (lf 47834058006599) (lf 140202699579599) (lf 141303956185305))) (node (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686309) (lf 15704850538) (lf 11879686309) (lf 11879686309)) (lf 15906513101) (lf 1612345298024710182)) (node (node (lf 117108525703317) (lf 3424599) (lf 117108525703317) (lf 117108525703317)) (node (lf 1396149972701069334) (lf 16107913328) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 121510599237781) (lf 1071985919098699946)) (node (node (lf 14832345237) (lf 1089543) (lf 14832345237) (lf 14832345237)) (lf 4228358193) (lf 68725718556749) (lf 132507192090799)) (node (node (lf 8412490009117514285188) (lf 16107044871) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127008023044291) (lf 123710025212121) (lf 140754468831452))) (node (node (node (lf 253969) (lf 3227941) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 16912908412) (lf 11879702695) (lf 11879702695)) (lf 14027448519) (lf 132506789404901)) (node (node (lf 711652314142883974) (lf 3457381) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911276715) (lf 139653278580836) (lf 105015911276715) (lf 105015911276715)) (lf 122610110881991) (lf 68726792429645)) (node (node (lf 12819095703) (lf 14228168788) (lf 12819095703) (lf 12819095703)) (lf 15235326147) (lf 139103322218701) (lf 9372026984762365821102)) (node (node (lf 1035923583015338118) (lf 13422362641) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 128106595147973) (lf 9445746397716005191840) (lf 140754603065566)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 10994736881380318609451) (lf 16912449553) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 58829174300739) (lf 15772442819)) (node (node (lf 1187977) (lf 3408193) (lf 1187977) (lf 1187977)) (node (lf 1080961229026295952) (lf 128656283091016) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 101553901350691461298487312) (lf 9150666052579048063176)) (node (node (lf 120407060603027) (lf 3457393) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021037) (lf 123709622493337) (lf 139104127590605)) (node (node (lf 2886000675) (lf 17046741118) (lf 2886000675) (lf 2886000675)) (lf 117111747322053) (lf 123710025195727) (lf 9445818464107210014928))) (node (node (node (lf 188423) (lf 3178761) (lf 188423) (lf 188423)) (node (lf 3020251173) (lf 2031768) (lf 3020251173) (lf 3020251173)) (lf 7315497035) (lf 130307766132901)) (node (node (lf 12013723795) (lf 3244363) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 123159664394326) (lf 99517816152213) (lf 99517816152213)) (lf 5704933395) (lf 131407546245323)) (node (node (lf 6241394717) (lf 3441021) (lf 6241394717) (lf 6241394717)) (lf 69823216705583) (lf 122610245001371) (lf 69826572574767)) (node (node (lf 1315075282931302404) (lf 14362001415) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 56630687883331) (lf 9371954918371161194654) (lf 16712007896))) (node (node (node (lf 630813) (lf 3195157) (lf 630813) (lf 630813)) (node (lf 15906218149) (lf 17047027838) (lf 15906218149) (lf 15906218149)) (lf 8707854109071898132676) (lf 128108608643271)) (node (node (lf 7822122132367603810436) (lf 3277151) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064487979) (lf 125359358771296) (lf 33539064487979) (lf 33539064487979)) (lf 990910679573102740) (lf 62129722712141)) (node (node (lf 2214846491) (lf 1187973) (lf 2214846491) (lf 2214846491)) (lf 499745) (lf 123709890978005) (lf 140203907735759)) (node (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 8486466154191170060422) (lf 141302345490649) (lf 2089087))) (node (node (node (lf 9961593105864873607174) (lf 3162411) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819226795) (lf 117660227125306) (lf 12819226795) (lf 12819226795)) (lf 14966972619) (lf 136905372803303)) (node (node (lf 119307280507017) (lf 3424615) (lf 119307280507017) (lf 119307280507017)) (node (lf 855787295844221098) (lf 138553901154406) (lf 855787295844221098) (lf 855787295844221098)) (lf 999917878962077846) (lf 110016824868412175078228012)) (node (node (lf 1318945) (lf 1785989) (lf 1318945) (lf 1318945)) (lf 1017924579749298371) (lf 9298167940976811344076) (lf 1657386792662171728)) (node (node (lf 97318121808009) (lf 14362001425) (lf 97318121808009) (lf 97318121808009)) (lf 119310502125705) (lf 1859683) (lf 140203706269886)))) (node (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204227498147) (lf 1376408) (lf 129204227498147) (lf 129204227498147)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 1204243) (lf 3195205) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 139651399532616) (lf 417827) (lf 417827)) (lf 132506252353743) (lf 9150666052579047833768)) (node (node (lf 120409073901723) (lf 3391859) (lf 120409073901723) (lf 120409073901723)) (lf 851282596235411612) (lf 136904298930377) (lf 8855504637150434525356)) (node (node (lf 11208532131) (lf 1245191) (lf 11208532131) (lf 11208532131)) (lf 7822338331541218279556) (lf 140202833862871) (lf 9445818464106941382832))) (node (node (node (lf 1237127) (lf 3244301) (lf 1237127) (lf 1237127)) (node (lf 7315267629) (lf 12483625018) (lf 7315267629) (lf 7315267629)) (lf 7315497029) (lf 1062977070778040484)) (node (node (lf 46731190509587) (lf 3342673) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517749035156) (lf 131955757547606) (lf 99517749035156) (lf 99517749035156)) (lf 51132995625029) (lf 131407411962059)) (node (node (lf 10805813403) (lf 3359103) (lf 10805813403) (lf 10805813403)) (lf 140200551866543) (lf 120960977551514) (lf 69826438324303)) (node (node (lf 99517413499043) (lf 15033171975) (lf 99517413499043) (lf 99517413499043)) (lf 113812943986883) (lf 1843297) (lf 208915598770236))) (node (node (node (lf 1679505) (lf 3162395) (lf 1679505) (lf 1679505)) (node (lf 3288719403) (lf 14362771542) (lf 3288719403) (lf 3288719403)) (lf 6376005711) (lf 131407143526567)) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (node (lf 11584825526706189451290) (lf 16644833376) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1761367) (lf 59930565189677)) (node (node (lf 6375858207) (lf 1376389) (lf 6375858207) (lf 6375858207)) (lf 4765294659) (lf 121510733455565) (lf 131407411994799)) (node (node (lf 10847144907794593103878) (lf 1245201) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 44535120453701) (lf 141302345474265) (lf 210015244501054))) (node (node (node (lf 1302663) (lf 3326251) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (lf 16040845519) (lf 136904835915945)) (node (node (lf 7969714099905612644488) (lf 3359083) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855786745484361882) (lf 138554169589866) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709622509781) (lf 132507057873101)) (node (node (lf 123705863954589) (lf 15301910628) (lf 123705863954589) (lf 123705863954589)) (lf 46734412161093) (lf 9298154428528259072156) (lf 132507192107241)) (node (node (lf 792726454291169416) (lf 15033171985) (lf 792726454291169416) (lf 792726454291169416)) (lf 128107668906181) (lf 6778806307) (lf 141304358969585)))) (node (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 129205167055019) (lf 14228324436) (lf 129205167055019) (lf 129205167055019)) (lf 129207314800843) (lf 13134568224772871192612)) (node (node (lf 1812127763) (lf 3342663) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 125358553464916) (lf 12550840499) (lf 12550840499)) (lf 132506252353737) (lf 59930565173291)) (node (node (lf 981886983818403986) (lf 3539315) (lf 981886983818403986) (lf 981886983818403986)) (lf 1135011022027194524) (lf 9150593986187843240136) (lf 1957999)) (node (node (lf 11476983971) (lf 1474567) (lf 11476983971) (lf 11476983971)) (lf 8412670172896167501956) (lf 140202699612375) (lf 679987))) (node (node (node (lf 1188959098322862084) (lf 3162383) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879686315) (lf 1786024) (lf 11879686315) (lf 11879686315)) (lf 14832738507) (lf 1892455)) (node (node (lf 99516339626131) (lf 3473749) (lf 99516339626131) (lf 99516339626131)) (node (lf 319511) (lf 15034171488) (lf 319511) (lf 319511)) (lf 1531270608053633044) (lf 1071986469458690250)) (node (node (lf 10805813397) (lf 3473791) (lf 10805813397) (lf 10805813397)) (lf 139650796044446) (lf 68725987057749) (lf 110620845065368920025317422)) (node (node (lf 125905692598437) (lf 15435874311) (lf 125905692598437) (lf 125905692598437)) (lf 127007486189767) (lf 1585320401457348640) (lf 1711436585126035516))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 4228243495) (lf 15436513382) (lf 4228243495) (lf 4228243495)) (lf 6375989319) (lf 8781695141208057757862)) (node (node (lf 87421443301523) (lf 3514795) (lf 87421443301523) (lf 87421443301523)) (node (lf 105016045559963) (lf 128658162139236) (lf 105016045559963) (lf 105016045559963)) (lf 1540282755446358038) (lf 62129722662989)) (node (node (lf 14966595743) (lf 12483338298) (lf 14966595743) (lf 14966595743)) (lf 6644359235) (lf 139103053766813) (lf 140203773452463)) (node (node (lf 127005338427555) (lf 1474577) (lf 127005338427555) (lf 127005338427555)) (lf 1477224663142154248) (lf 141302345441441) (lf 141304358887647))) (node (node (node (lf 1695903) (lf 3408183) (lf 1695903) (lf 1695903)) (node (lf 7583703085) (lf 138550948364346) (lf 7583703085) (lf 7583703085)) (lf 62127843434569) (lf 132506789388457)) (node (node (lf 972865490711117960) (lf 3539307) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8389107771) (lf 139654083887216) (lf 8389107771) (lf 8389107771)) (lf 123709622509769) (lf 130307900350637)) (node (node (lf 1008894837821505680) (lf 15704563818) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 97926090784102505085681668) (lf 69825498701911) (lf 132507192074417)) (node (node (lf 1044931881915957384) (lf 15435874321) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 119311039013001) (lf 7181459523) (lf 141304224751841))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xdec4f68a0d198314544ec4cbf8126023c3458200997b079c00a83d29753025404987f3175132ee2cf89f4997320cc0284cb58af632d265bc37b0c3132d629889f499672f3430c48118bd216444fa480f9022203a658c58d13e932be1d584dc962f2c5c45e4cad8f322822655c619162e2392654c37b0c322f2c25d47d9864a1f62455c92511550c6e1b2843d07390c6618d805f0631329e3e587c90ada305a652c7b9194724a441689371645328605780e6993f111c2218634993b1d340ef865c99372dcc2114c7f879231fa64cc449072d325e00a83c70cb619843a681e0992b32545448501150932562828517155d324e224839c99231d343cb4c8f80aa015c04a871b0f313236300863899172af427d8aaa968b157c5a24c89877e196a643c6710cb932161c3863899071e64135878e990324444534c7f8e96196a63ec6c90c6931ee1968c2c98f309340324c77864e1f5260ec6090cb50f6e4c283db183931d64708727105a24dc3ee4c1d92a21eac3d680210036145428e851b0a1225944b0897112d230745fb4c73905a230c26e4bcf8f6a25565e2892887b726145e783db0f4e0afc4aa86830cee303c4ba897912c217c41d58c3b18c6191a5e7c969130a0f6c3d380d712aa1a0c33b8c0f12ea25e45e7896087b725443d7850907b625a260ec8bb117e208c41388a311ce30741f04c718e862dfa637c57f18d930766278c1c98db0c9c3eb4c6b8afe30b4634cbb309b9319e49188c698cb2d4426e48c19272230a26dc489117a23042de43db92a2008400d8c65131a2e743f887f712e226244c087af0a2a14744b2896117ee14fc24488bb1046228c46b83db09b616f2632c951064e1ebc28a851b12ca25c45fb8b491859318e5d288e0989f19bc33d8c4e98c3070433f863698bf17e462ec3ab0c85316e30187a498b3030c08c80b297d7070433f86030de618da22cc45708b1233e26582b89093008400e8bea904301bc41088489037211440d88cf0b15315e62087d298ab23ac49c88a098a71e8c3604c51823214e2627c979187625d2626c3630799312e18687cc9893046417b4c478e0e0192622c6f30f25310e39d87d298832f144704c3f926e20b4470861c987b2f345d04c3b8042007c5df4c39872618d260bc70b182d30de58a88bc986b1c9c619c5f10c8530c62f88646985f17c43938644985b15fc3eb4c2b8b4e30a63ae87e6984f0f0432d4c258fa6308e5e288d4984309cc04148c1904a2362414c8c10f7220a44994b49969224da60fc66f0f51116622c87d2983b12244c04c1b8b1a13c260cc92d11c5305e386806497632ec43ea4c158b2e1faa609c6870f513046398864a90af249442b4c0f8d1a1eba606c16b0685302e3eb84630fa9302614f82f090b3249c42c4c078dba2e7a602c4210a6d300e39687d2980320b449b87d697ff0c341784bfd856218ea5fbc021003a2fda5fdc1c10d0a18da5fcc39500c92fde25584be97eb0bfc3dc4bf38b3a2fc620f853897df16342994bed8e2201925f5c53f09852fa63a487e897cf24b44954be589f61eba5f1c4fb0f592f862bd87d697bf208c4764bcf8be22f3a5eec5a109e92f6e210853897b3153c2994bd7926e1f525eac7050f312f4e41488c097a31ffc3d64bcf8042007c00d861d11c6208c45183dd074213ca5e6c4bf1797239c48888be9793228c5e3c92d11752f1649c893697871e8c1594bc18b3e13d25dfc5f10c3921b6490886c910b20b44424bab87822eaa420c39308152056037881510812ef633487a8977720a44544bb99022215c0834bb78df61f225dac5110f51205640a8859020d2ece4638bb1924624f25d7c3c10cc12eb61d583dc975713e42794ba98e921e5a5d3c8030f512e9649c88ea974711240324ba186f618725cfc5f10c352e763fc8b9b8a361eb25b9c43f16e52e6627d84f0972f095c1054b9586b210ac2088381112b22ac4928894972718e431b844b0e1201925c8c6390c6e112c1cb4b8188ea2e025c7c75f08ea020a5c6c2210d8d2e2e2f986cb0d492e260ed86770cc12e1e3a086c6970b17cc36986a2970724a447bc93911ed2e0613b808296ff1fdc3f34b7d8c1a005a5bdc5f30d552de6220824500c92dbe3028b6e96ef1c845684b75888214da5b9c4410f8d2dc6171853296df181c00b4b6d84220bca5b5c60d0f492da630387a496cf1d3c3f987e696cb036c06c8b6291e324444784b6383a6075458dcb1b00052d8605a84bc96bf02bc3d24b5d867216a43f74b5b85e22d660b5853296af04642994b55904e239a5a9c4df097a2d465a488c2969f113435f4b4d8c121e925a5c4bb169320b445c4b478c7618d434181c4968b15740324b4386222ca25a0c2a5054e005a59fc6c10d8e09442208064967b1fc43f54b3b908220d6028881510692ce63908644901f203c0014b378c1e10843624b358c1e184400b4b33800601444078925106521f649c887c96631fc43f34b2d965a20fa597c7f10fd12cb649288b2965723ac3214b298e061c040324b27883e2c962d1853096470cb43ea4b21878213b258fc37b15110ede1db8b1d883a0dba58dc06f1026249c4204b19908201ba58bc7b5162b20944974b1386ce0d9435f4b1183b61982587c1bb05460abc00b838d09a52c360d982b6961703242694b09838218e2583c025015204e408d807100c9) (ReplayFast.packedGroup 6 0x165c2cf85708aef15dc2e389ed0af632c45048d3317a9356e28489d89a67356c6994d5d8d720bda6adca0d1ab31a244ee4d578a121eb2699c6f5012a024c3cc87fd1419333619387da97ab281450a8bd50fa61c7c3988a01195a283265ec09501261e5c3e08792995b025404987fd0cde1e5a5eac095012624dc49d882d1046238450687fd195a27f433d8bd4995b1a6c04a809300ea01cc2f98cad0d0e19bc4f4876b06f6353c3ca4cad8be61a6c65687a9197a333430f4cb19962171c4fc853b142a15ec6994d558cd21da26a9c095011e352c2044d4f8d921862699ca0d1a9e28046a989e91a9234cc46a4d53812a023c6a8c3c10cea14142044d4f8e4e1f4c49b882d11aa35244f48a0d1a96353628287ae9a971a344ee4d49891216f2658ccb10b8d2f7e5ef89169103248c4404d47927a351649188ee9a6b1bd43b54b538c121afa2bbc5c700ae014c2bc858d0aed171e03a807116a6171c2d94d33905a24dc6364b5380ae014c5a985790b2215da5a9c07100ea171c2d6852916a615ec69a8a0d13da27e469982a113c134ce3f887ab13e212ac29d8d4513fa20446a387531a6628026a3c7a300e601543f486c705ce088a6a2c9f10a7619a4340867b140227a45048d438756350624484dd118620b446a85bc98e70e846394d3f80aa253c0cd81c49a6b2d4c2bd853b1a69245641689150f4134f600880130c2534ee462892d122d34d63d289f1141a1fc469a8b4d0c0227f440887aa9a6b34d469cc7ab1a6f1a0c4ee4d35940227b44f889fd1a6734bc698cd2b13d134be25583ab16a30dec26e8b510975348e04a808f00ea265402b894f07a60e742024b7d932a253c3058b7c8b8f171c5a9c08f16a6024407e89d89a3f0be43dc4c6598ca345a5a9c9ed0af614ec048808f00e226545a980ff01d52d4e06b89f1016a12ac5a94d05881227a267bc07300e20c3419d4ce5812a024c3a186f50f29334650285f319ea2044661861b11c220b448a88eb104e185404a8093011e015c4a787f717521e5c500871f0c860e841d589e90a2210144f6839d09560d9c66887a499871b2c6568a08904f209c4fc8c8f8a362762413ca15140a204467a85f30c2a0254049857f1a462824656861b11c220b449b88270f2e1c7c67d4827812a024c02b80550ffa1f4c38d871f0f25204667a8a050be6204450a882713f215fc6918a090d0e347c4f4861b18c63412413cc8f102228543d38cf5140a17cc30a805700aa145c28689e913da12ac1bd8ba111c2239c416882711d622fc68284bb0e2e14ec3e34c8f9022285450287a719ea17cc04a809114221b4c30d88e111c623944168823104a23ac49b890b125e323c67b8a0913f21c8c3e987b50af614ec2f4481199ea28142f98cc314221b4c30d88e5104a24bc40889e90a22145c67289ec902328142f98cf519862844369861b11ce209c45f87a7012a024466089ed09560dec25d853b0a7e20444fc4d218b2217a2647c687191e27a2661ccf5140a17cc661861b0d96282434389e917423482661c8e1105a330c343866f13d2280468e84ab1a4134b625584ba99871e9c02a861500ae1c5c3e38cc30a76239c41388bf11c220b448a8d19140a17cc30a8055129e12ac25d837b13d21a344f08cd1056e071c0ce87a49a5714744ec4d298e3e190a693c7230fa534962ac85309a4717cc3658c578e46315c30d4d21998227b267bca0919ee285268fca05012a024c03a80730d9232b43d3866f0ed61e5268ec3ab0fee28142f988c311d613743218d1b8af61c7c3f34cad8da632b43fe8a109a3333d450285f3016a276468c89ed141a142428e89f113d212ac1bd8c3c9a3314545064d17895612f2647c05700aa185438d8a050be602540498c8f0f2a19bc38f8c5d140120ce0288411115620ca682c66f1a0a280268ac5530f95344e2f9861a9a2310942984d0f884a14e2686c7f30f91342e3f987c6979b32dc1bd8bcc9123004400986130f4920ae41588909a13109429b4d07926e20b4470861a9a0b0eac681c7310c8534063918cfa99ff24bc41288e50c3533f650a8cfb8afe1f4a3dec4ab0a7e1ef425e4cf5940a17cc0d58cbd104623b45068cf513b91ef661b87bc99a720b448a8cd299f32c5466b4cf78d961c8c3b787d3091215fc4f4850513e133d6049808f03ee08040e786890cee282459c8a00962b2c544724cf389121dba678c4890ee933be1d5864699db1cc43224ceb86f21862674c4b1101d339e40087c6997b32f44ee4ce593f2338e29f87b499c314fc4fc4bd7864e2f5a66fc2a10546005a66ec5f30daa0df430c4cdb8cde33663fe87aa995b025404986c90d9632b266bc6d30f6d33563fe87c699a70a543d04cd185261e82667c7f10f8d32f60d58093011e32f45008a0d0cee0802666c50509f627a41bd89ec999717cc664c6cb0c31204e493881296772cec0374ba9812a024c02b80550e922ea465fc71b0f2532f650285f3197e282436587211979331662a83d8997b238c0d58619141a0dc431f8cbd13d20dec4f684fb0a1a27c44fc8b2b875612243b7890912722caa65ec0950126023c03a8073132a141434681fb197a101265fc1ab198a32fa663c6ab0d4a10bc2084cc58126023c10087a7141932fe04a8093197e1b243cc86891419330e4f6855913e932fe47181ab140a17cc30c8cbf13d2)) (q (ReplayFast.packedGroup 6 0x1b746f74df3986e12ea6f8c923117937b617687a49bd727d4416853b0cd219bc33a89fd141227a46f58a110dba37b44fc854f13da12ac6f7c37b162f2c5c25d4ded8cd227f43378a091bd6284436e805500ae1c7433a89e9102218244fa8073129e265429d84891b3a1c7c6bfc76f1afe242a6f5c67513d219a44fe866f102220b44fa85770a76154c2ac89f913da12ac1bd84bb117624b446b8de70fe237a63a987e69bcf282450a857f1a912046408867713b934165e58618902320443d74b7d905a27d404a808f0a76154c2ac89f913da1ea425587f10ffa285450487230afe1f4c49e8937124624e446388d509ba35241d08d04902327d42bb881116fa18044fe8d190122023c67fc0f513b132c667f87b4902320b44088cb100a6015c3d585d7198215e26f2c92311c937463da8dc192522f5e49c8bd6996320b44088cb11b2e2ea441389fc996320b44fa855913da2044255855313f228140398075141232c43f88a150ece15fc391865b0fa60e846344cb1905a1eac408c669102227f25bec07500ae2df43048dd2905b27c45068d5b141a20b44fa89f10aee01cc038894f132a13b46e087f10fd60cec65887a505d237945a04cb180e620b45068dc10fe227d44f885770fd601c403a89950fce0cec27687a90ca61e8c1b583cd0d0e32c43b286b70a71370650a857713ea27c4506882d09da0e8427885590122023c038805500a6253c4ca8057064e37043fe8a090f5e379c3d285ef0c9e37446e68a011bab375449f4de7815e328407f80d3053e0a8458380171bcb0da429c4dc18f5a2832416c82d141a27c4029805709f614042bc482d93c237044168a0c9047208c19d4de38d7a14e26e0c57713e228342768a11012a024402980570a7615e42f588030ff2282450a832713c237043ea893b125a24ac5b787b517ea281436e89e51b5227f26e0ca090e4e373450083c71b8137860ce86129bbf1b746bc8c349bbb248c4524ddb8e3e31da6ecc6091b39375e09685be9107224c4414d9d8f4a1afc3608421034a36726eac8f10c85374e00980ad1a1d37466e687d49b9f1af417b4dcd8e4e1c8c50086091409372e03880531b9302c408d4dc78e42190a6e2c013078e039c27a4cb78be21b7465b4dc386f6130a6e0c94f132a337c3d24dbf927a31da6dec3210fa936ee05682f09b731fcc3a487e69b6f13743218db591e223226d9c095011e265403a840908160e141e94d3585521e9265ec095012601cc03a8cbd1a6a1e626d8cc351a8e1f5a6d7cd470fa536b607b89d89b57076c32e4da9853e316a6d3c6690cb921063408095011e21026d2c93f0ee6243e488890e9b470dc41c989e91b430eac6cfc48907b136765a0822299ef015402987f10f921fac67b831705b61e925dec07300ea1f0437d8bbd0ec9366e03980750c0618043b24d7b9af613726ccc2a30f49365e382809501261ff433d87989b2b18040e0866d0c71344e3f3871f1a2628046c9c3ab1865344e3a487531412281467a86cb1a25364639383ab1b1b31a43e94843908601ba6c4c6670c6935de2e28d6d91be2372411c9f51aee208a5b7c6cd0f69208e6c68d6d0fc215dc4118b7f1419208e3d1805300ae15e44fc8a110aee265402a894f141220344118b35023214e435e82f5063e20b66c489d8904715dc29d807500ae208c412c0130232343a411c5ef132a253c5be8a0110462dbc4fe4823940a1c843668095011e1ed4494892b125e20b4411882511d6242c472864319821dbc30c83a109120dc46c7c40313d135b62bb805700a635b450687f10fee1fe43f785751b1a1e8c65882f09b1b1e9414f89e09b171b2c30d4d8397061a926c0cb6509c132c608c8cb10f4935f62108b3705da14e26b6c05500a61f146b6829f063d35b66b68d778ff228326bac6dd0c3135b63e2857700ea015c0298575141a1fdc3f787a51962004c08c853905ee1aec2124cb180ea01cc4ca894f16fa2cd43b245778aee28346be8a091aee35b4658857b0a7601d40388d750b961f8c4fc85ad0a5628444f08d8311ae208c4958d809b13024404785151acd360e048808f0b7a12244f489d90a22359a6baca0d0f5614ec2bd8577196227c46bb8a11141a35f45048073132a01544a789e11b060be417f89e5053e35d441188e313ea14ac3d282f50bde069c1128603166a27f406186dd0572361e0d5861a9aeb28346be8a090aee15ec29d88d71aea16f424489e91b0b14443d64d8393ba26444a580850d0619dc34689fd140227a436e83ab0be21efc494882d118623ac26e84e30c8e190c258872916c935f66b68d7d0fee28326c0cbf513ca347c6044d7d8aee35f45064d7f904624ac3da4d7d93ba1a2466087a89af7230446a4d7991d620b449487b49aeb35d44fc4d77996215dc03a80710ab2158c2d64d758a9e27d26b6ccb10aee01d403885b30a9e16d2658c57719622f8c5064cbb974a24a2658ccbb196215ec29d807500e2172c2d8852b1ad935ce3b78d71926e35be49c89089adb35a45084d6b8ed21afa6b4ca1500e601c41a18c6d126e20b449487b905f20bfc4f08c0913c9359e06480fe9acb25543dc4d638e3e35863da8d5f92aa1f4a699c5bf0f7234a65f388d6996315dc03a80710ab2158c2d84bd58e4217e432145c7874234a22cbc0c305710d261a485be8aef015c02985c70aee) (ReplayFast.packedGroup 6 0x7fa6ddc2a71b7537fe2bd84ec9bfb0ee42764dfb8c361dc432281ab1bd537d62cf87ee9bd709ec6f3c1cf03ed377e29d8b6e9bb31a0c3d54dd78dba1eda6e5c6dd1b5935be3b788eb9ade23aa6d9c68d1a9936b63b887b717ce242a6d1c3910c69367617b82ef02762cfa623c06f107e20ba38ac709188d1c4e38980630e29366e14a832d05a5365e030805f0e2d363e2ac87cb1b0314cc298825102762dcc032433f82ce05ac5cc433d867e01f419e4d7b925e23642a28dd70f7135e619a85890fad35d66b98b229ad31e746ea87d497631924477cbb111dd354e2b6856b00c934fe2b3856900c934ee0308063062d34e624487210d9a1dba698c2b7056605140674d1d85fe29e25c8cb91005218e2689c447094132a62f88ca899ff1a243d54917922e1e8267ec3d70b7933de0da8636984300e46104ce58ea2337e19b87e89983009401484d2997b14146094c8f936a020a631c67b0c792f7e1248316977b13ec2684b7d8eee1eaa5a5c9cd01052d0600980151a692cd62f885f315d12c3e09d853693230eac3d08bdf0c8520fe492883e91cf0d9421248dd9592144454348c78c86318c30c48bd804a051460b482d8f4234ec26e4823804a00a426a4811901a1f9a042c4bb17961872029c0851412204450088bd13fa17c4411882d13ea014c2ac89ed0956154c4fc853b118e28542bf87271a5e36dc4f483a11aa5231e3f887ac917b208c042882d13ea014c2ac89ed0956154c4fc88111402135c04a808f132a01d429d88dd13d20eac45e8a151bce15fc6bd48bd9046021402985771662366c5de8cf691770dec1ec8bc90975208e029882313ea14ec416855913da12ac46388ed125a22ec45e89fd09760dec69848c780a6208c3f88577105a231c45f8911117a239c4fe8d131a61231e0428a0913ea014c41187f10aee20445008b410a7620b42ac88c713d924e60d58b9e918f12ac04a808f117a27f42f8864309760e841d5837113d2352c20248bd8fe234e2411c82d1022280402989f50ab227b450a80850aa627e42bf8a090e4e14ec66684ab0122023c49e8923117a231c25e84df016a035c67f408580a620b46cb87fd13fa208c6728cd10109208e4fa80530ab227b46cb89fd0ffa20b42a989f91022280429d8a15197a15fc3438d2f13d1021650289f500a615644f68d9713fa20b42558811140214ec5be868713d20dec5a58d1c80a7014c6608085141227d4029854f13f2204441685770a76208c33d8939142a252e3fb87a892730214504853b0aee27d4416881100a6153c4fc88230cf6280426b893913d20eac508809501260244047807300ea1f3c2bf894b0f261c7c3b58cfb0c0624f431a89230996231c27180d71b59252e36486f3140a1cc4495cbcf19f5208e50884d713fa28042f8893913d20eac411892b0c8524e63438db2925723b4477892d124624ac49e8cfb142a2dfc3a18a05126f1b4c3da48238e3e2dfc50a8a01012a024c41189370f25208e38f8b7f142a1cc4502857f00e601544a789951046367449bc6c90f6a238e49488a7927224dc63748238d0e2dfc4a7899500ae2cd4307839909a602a46b44085902228042bb807300e2021438f87271682208c50a48a5839e191a162c53b17e90216416881100a6323c50889f50a9e27e4500894f132a14ec4c889e909120eac4a589fd010a23b4475892d1272238c495890911422dbc3b788a7140a1b243018b0f0c6902164088a01105a26444f483ab129627f429d8a1100a627d42a789f9191e253c4ca86430bde0214496892b0f6a229416286c9161f1a0c3d2863b161e34fa042c8c501092646416881100a6323c26b8d4b1b65252e50886dd102228042f8853b108335e4321408591ae2644042894b0c92190c3cd85fb0be227f442089e919be3522454c095011e0e841d58d8e914f0dc46d189fd0be235d2452c991010a252c3da86dd13fa21046d189e91152229445383ab11be248c48888f311b2232432186491a921e6c2fd8cdf8afa3602647ccc100a50b162f785f10f6a31f44fe4053942215dc04a809100a6015c4f68579058a323a5a0c71f0e4e1f9c50a42c5905a204450084d7012a023c4ca80750a76175c3fc8803142a282416289e911ba27f42f886dd1bbe1ed41d0892f08062396491837111ca186246ec681081610241c383d2858b20445008a1514121c9c41684ab0a760eac6ef89fd058a24e44948b6f17ea28144f08da913c9230e14f87a4858b230c475893709c2192416287d4902327d446e8deb102218242bb87a51682108429c8dcb1afa31163e087aa968327844a7899519bd237646e8df513f2204430489f5105a15dc4a789950a7628443d28c451682372c6ff8a150afe35a2622c60900aa015c21085391b960bb46be8b870e3923764088deb1bea27e430489f5105a01cc02a894f132a14ec46e8a110ab21bec4f6863509560dc425d88b9127224dc6ec871f0ea633f246ec8111bd631145048df513f218244fa882d0aee01cc038805500a6253c4ca80570a761ecc2bc8dfb13d223746fe8a14988b02540498741188937fe408857700e601c46fec7530fce208e41187ee91bb15fc6a488d711ba24b446f892b12821ed43e986c90e3e36726fdc511108137e628b87ae9bef248c45e84ba9beb15dc6f58df50bae1eba6fac0950122323e64785ea9bdf))) (q (q (ReplayFast.packedGroup 6 0x2872756c16901d53aae7488a1a9d5311a42534ea788e60f4a676c5f919d93a7e74f8ea595f21b4c5734ea38e421a8a750c16502353a7e57c8e9315cd3a7603a80710b65346668c89fc9d372cd474cc6d30c313a5e17f8cd69d2b248448b8e938be61862710ce2115e61b4c5704b078012180c2bb8b069d230cb43eb4e8f8b5611dc2d8807d02d21da432984f29d1b11dc3b48e8b80fa16ca744c027004a0ada743c6110b5f0a843d245ab8b5e01fc2d54e8580f601dc2d94e838ef61e0435f4e818c1e1e9273fc385080539f60b480ec9cf7182c32d4b7796ee2b4a73cc2a10f4a06741594e77856a0aec15081c6808f023c0234e218d9a1b7456f4d13823614da583c603071a108426a86bf131614dc37e8b069373134c0a384cc8aef15dc2ab89b8992f08fc36049d5819203e24e8c365071226f24dac011054626d24e6c6dd14b92726030811a938b009c01282ba938300ec01c8664937b1afc4c5871c930f06644c349b98a52156c4c58064936b030c4d8c2b7056a09340e349ad8842106c2948399099926a628889a58cea1eba4d0c603071a2676210836e933314444c9c6810f5d262e35f82450d8d261e12081c4929f182c64b40179306005a4a6c96b132525164b38944925b262c496492792e6249a492c9871249248e4c78922924325fc490491f92c6247a48ec95b1239246e4a9891a923325ec48c491792ee245a482c9571209237e4af88de91a325bc4684083929e020a465c94f119522b64a688ac806b008c01a402b928e00aa446c019111926560138e209293099468940478046011a021c023008501160118044807f021c016803e81072524041400f801e020a006c00d0105002e0058082802f272400b49939362005a4a2c9ad002d24b64e88016924f26e400b4925939a005a491c9d5002d24864e28016923f26a400b491d9342005a48dc999002d24664e08016922f26f400b4905933a005a46fc9a5002d23464da80169197265400b48ad9326005a03cc079002d01de03b8016807700ec00b40398072005a01ac035002d00ae0158016911b251400b407b80f6005a01bc037002d01464468050800722340014877911a21da435c88d10d501be468806e903b234440e4839920a20e240fc905103d20664828818902f248440b48679242219a42ac92110a921464908850906324844184893924e22b2438c92710e121964938864909f249c427486f924a21ba422c923108906564918194911724b448b4887925a221a052c89301492186449888a9097237c46547a1923e1e82423c91d0f41211648c87a0907b246c3d0419590c20652052c84b014901be423806e907321140374051907a014241bc83700a1207e41c80508007207c001481d903a000a40cc8190005205e40b8002971b18445c64cb18dba32c2463c5f1118d325e0078c9696cb00bc5b24b6380622d8a448c0b1112137160078dc49ca7180c7294c9d8e42317a608c5f918212ffe14f8bfe972b183464e4b8f80762e3a06ec02f01b92e1e3048b868503022c1404175811205d20d7c01f035d075e01881d6876700cc1d943b580660ed21c0c02107012e260108b9486ff00841bf448b811a122a247c60d171100fe00d803e891b023424740b9811a123200ec01d017139be3408d4c9c4309047104d13812639ba64cc0951a25313601d8c4c805300a464c4c938052324a650c0371941129e04a84a687a700ec1e943cb80760f2a1e7c03b079d0f4601d83d0879b00ec1e6439b80520e6a023c035008d12a604a84a88943025425044a5812a1292251c0950945033601280cc81a3009406840cf804a033a069c02501a50a2e049828a851f024c147429181260a420bec09102f906060488180808700d402141838122060a022c03500892e5e1168b96970300ec5c040e7806e039a075c03701d503a601b80e883cb00e40f241e180720782076c03701d90e5e014839681ab009406a428d81260a320e6c027039905fe048817e83c700e40f141e78072079a1cec02907390e660148398873f00a41cf41cb804e072a0e3c027038d072601381c8838b009c0e24e23804a388a473c43d11cd0c6e014831a9ceb1a0c3d74e73836606f41124e718f3a0a5c0d7861a9cdf08fc1464e6d829215e4735c063063d39a620f85309ccf107c35f4e658f2211ac3cc4e6387ae1dba730c41f0c121d5435f4e5f883e11e2488cc230b8523f648888fc9cbb0ccc3ea4e5b808203fa72cc6b50a6d395e0df863691f324b447c4e55872218f2729c6fd0d7e10f431a4e5182ca0bc2727c6f70df20192726cb290f91392e10c82ee907f20fc0374e49848a0892723c4490c75391619a8e438b0a1f5a40dc81b00dd20ee02888d1107539063cd86189c7f1b343db4e3d8f22111c3cb4e3b86e20f6271cc4891ae633ea71bc03d1c6b09ec1004e3397ce2312718c95516dd204e409800298a7314c177489992422262717c72719f538b645a8897924e225a715c68d1c5314743d84e278d1a1eaa712c6cb1545388e054813901a538860cc81ca9c3f010407a4e1d8342067c1774e1b8e3e0e8432d4d719ae21dc270cc0410a3a03f270bc041081538564aa87b69c2714743d74e1184820bba707c7530fdd38360e985fd0c89382e39887d29c131234596cb2d00dd381e11082ee9c0b0ee42794e03853e0bba700c27b039e) (ReplayFast.packedGroup 6 0x2e7c30c8c3b0f6a1edc3ea823906f204d4833883520c141a601987270be21b743b78771090a0f5c30c88e116aa2f1449887d50f6a1edc8339061026a08d441a50678e4e1b7412f8259185e23ac3b8506582c2039a831c60b0c1a2482830c45f02ae2c625fcc4d109a605245fc505f8d0a01042034b398bf22ce282ec62f0c62113a75bc7a31d6d416e006800f006d416627984731899415e23a8c4ca0ab0dc426649f5872a36224b7c55313ea25ba829c3dd134d3e5e04680871f2d25be4b78d3e841b0624117820c9b1b1cb41d38d8ca0a3222449e82d10d3a1f52827c861126941365e98846a09712ac51d504984a20c5a823c3e706c60e62822c54f09a1410e1b4846d079541066a28c67204140fe3e98d270e4e2ba281ecccb207731046935039859a1f5281bcb5510793fbe0468fee865f0cbc81ac72f0fa92fb63878beca0670dec66550318ac61342817c90b0edd40b6019802f09c140ae39187d4a05317e4445502780a222da7e0c6011f81409620d84a2a047142c2a78f94a0430eac80fc6430f36137280ec66f0f5d406e2a283030f7135ee46c8d7b090632e280cc301202f1b943db50159a521ed2809c3010f6d40463708770a01f1334806c365201710f41cc50098a66401e7e184d4a00b19ec4045003841a0b42800c831106d3fb67f683d89c8f180c72386030c7618dc3bd867d16260e5a7ffc20302020b5a2ffc5ff102d3ff61d18ff09ff705cc09985be90bf1564268417590be05d234fc1930d3d3fe628e89929fef10f429b4ff5891228e27f9c6370c761a041cb4c438e760ea46ea8c429fe312c426e4fef81161dca763c08d1d8d3fb646088a09fd714243d74fe9839e30ba7f3c3a11fcb12ac26e4fe38cea309a7f0c89d0765269628e89a49fbf12243b94fdd8d7e1f042984b218a0a2c82233c46709493f6e75085369fb314447ca4fc59f8a14c27ebc6f30c693f5631d8fd3930e1b127e8c09f05a53f3e57a85f315c504be2448d49025e170a7e6c4850d9e1dba7e5c6110f493f260b280b29f8f3f0c29b4fc582ca14da42fc83910bd3f0e09c80a901993bae019802d1dd6269a7e0c66b184d3efe37d87cc9f7b3cd458c4fbb84061b027dcc3010f6e08cc1684fb7813e366a7dac43b09413ece4f0800b001e003448e4fb18a7e2fd27d7c53f15353eb60a180fe813f054404f81069f57152c40f88cc9f5300344824fa7801a24927d2c88705a53e8e4998d6d0b7d120e2a184829f432c543db4f9f813212cc26f4f9d8e622bb27cdc47d0b853e6627d851514411a7e34f820c9f2f0f844f34f95872613327c9c38d09993e4642e81069f1f23c441e4f8d8f5a1a042904f8b8b0e31a462144598b0611627c4c29d101d3e1e2f98a609f0b298c3938a5e9f0729843918a629f031f2c3e4871116893dfe3388c269efb17c45d04f7b8822224c58c4f798bee17d44094f778afe3d3a7bac6010c062b443988ad29ee72b543918ad29ee312b425788129edf180c31b4f6d8c023bdc1e38b909ed7067c1114f578a3a3d5a7b4c4ab15793d9e28383c109e53d9617c810105a5116622c85bc9ec7235c6a44f6185a63d7e08085329ebb0dec3104f5b8a0a3ba24c1c9770df61c144bf872313053d66570872315bd3d5e34087a89eab14747744f53895a17fc4224f518c22085c3604f4f8956137a7a5c5411e953d3625588449e9705cc2df4f49801e002c01c442f8d4a10bc3554f478c061bfc31d4f458c02199c31b4f3f8dbe121c3b74815824a097440a4d818f9636043e34d8f8ab21f2c3e382511046363c79f86fb0e1e019409d81450a6e13547a1c46f11cd3d0679c82d29e7f15643e587c704a2208c6c78f3f028a01945b9853701523a8279fc2510ab2208c26884d50a22112c1cc806506ca2c3a79ec7410cb53cee3918b229e7321844a14f3795a21c9c56a4f358a8214f441a44b98f3612e430e4f338e4e2c8a6fbc37b1bed3cc629d8d489e5f12b4257880e9e5b14f42414f2b8dda3ca602889029e4f1224391876e9e4b13ec3d44f2393fe26fc59d4f218e622c8a78fc47b0b79120e24185bc9e3b18e431a824f03893c6e64f84a09e3323c449f8b2299371bec64d8d530f8d3c5e5798489151d326e38886030f920934121863b0d821b141c6847119353c564558cb89e2719a433d8eff09122baa788cd6d0b793c3e3938f0d984a3522785c4ab1b213c266c88a949e0f11f459d4f058bf23c0e1d58db69e0319ec31b4eff8cd21a045464efd90a2216a77dc5f90e62222c49d87d29df311d41e54ef78c0219a432d4ef5871a0dba779c6010c693bc6198832f1675206640c88529ddf19bc3d54eed852a3b8a775c48907bd3ba633a87a89dcf023404485c29dcb14743d64c8f8be217cc53b875314f1226e4fa8c8e80070e04001889a9dc7222c49d4ee18d921f1a1dac03308b60ed4001889e9dbf24ec7484edd8a7a0df425d4edb902e22ba76cc5f11115213e58c884f00393b5e5668abf1dab15fc5564ed384261b0a768c4d306c613ca767c5a70b52003a766c46908e61022765ceb106d613ca764c2211b393b1e243848116753b1653c832305a53b0e1f883f70f253b060b2811c9d7f077c3324ebd8442393c3604ebb9c9e1afa75cc08108de3ade363898b04453ad6239846f06dd3ace03b807b0b593ac601d803709e53abe5168a291a72)) (q (ReplayFast.packedGroup 6 0x47287ec6090cc94226492800511962ca418a870321121fc43e58b4511a1422600280370dea1c0c03c828d11962ca418a86fb00ee00ec01a807b211243f4062891aa1fb001401b8039006a39dc0ff87a701f6246a844c005062a1f2c84487ab0f5a15b469f8143028e16c407a8e7709ea1a34290432b8b120cac3ed50fb8afe16f287cc7f50f8d197e30487410cbd43de6bc883ea1eb145c77450f38c121d5c4a350f18ea61fa2877c7f30fd143b628b87a8a1d7168427850e9879a13d2873c5d70a6543961608016a1c7319c7bb50e18e621f5286fc1cf03f93b8629d8ee0a1bb05c459d50db8cea101286cc50d0ff21eb286bc32b167543563f987eaa1a714fc69650d189561382867c531219b11dc35f50cb8eb2168c3f750c98fde1dec3f550c78a761ed2744c299095e222a4adc1170a6500164ad80051d1143164018c1ea18724f463750c1866e0bba85fc0ed1cfa059c3f550bd845e2cca85dc743101942e627e84d2a003400401f50b790da075a85ac277068542ce10f833705ed153640f88cd0a9942c60ad80eca15f19dc3d750ab86ea205a7cdc57d1f353b867708618a13f1c8c5c5509783c21972849c1e10cc9422e39b883e9c8711b43324d8d8a8e1ed24e2c25b107d117622e898f86b210424bbc0db09bd25ce2d2853092cf14c4468496389fa039a4afc3311c8510ce21884331a59255e28384f084c3161c6c640198b221faa004c2ff0f6d001e130823b167500160048007000a00644924947843e1b0202dc55909a901665f387b5178e222c30b84ba804b05ac0b282f28047035c0b780f48033256c14f89c50032008c02d80590ffa0c72011c0190012001c0028cff120900664ad89c5053e009402d8059063a00644b9850117a100664ad89c5053e016402d831d2116263c4af8009000e001400b80252126259c14989470032255c01186770d061a3448c897712c617c43938f0d86f612245918d75127a1b846f28d45108a18747068cc19e5e218c0d7497f8cc21d340f0497b81fe03ec071817e804f17d42fb880e8047016c011802712d707f41008267051901762f487a70bc90096012805b00b2427c4ad4025804a002400380050ffe1eb428d891a804b00240038005004a3304496805d0f5a1f144e2891c810703fc07d815b02fd01764b59097131e25cc0028007001233044968083004a14ec3d190ab12ce12ac8578017216225ec85989631a92236463384dd07423c3402e897f12ed42ce0048007000a269448d50b192e600240038005002e259c0418d43123e147448d4d438956350a857c96701061e8c3fe87ab00ba1a1c4bb897f12c542b637a86be9e1b020c3d18009000e00143d5865b0ffa1c7c78680169ec7308c6a44467880e119c205497f8956002400380051a5e0dec4bd84bb0cde2f1c7b1801680bb259c255800900ba009c30a8ff30d0225fc4b150ab804a00140038009198224b4854c55911a1425e00280070012330484b892ca14f19d41e540838012001c002857b0afe263c46887f116621fac13b908b06720ba404184710a71330601280590012001c02e80050f6615e466090a58a2a246a851d0151a91428636e8016804b00140038009004a247402d8059213f0a7c18e89c4a13b0df41ba8b3292a71a0c4824823922a24a2012d097131e25ac4b9882312ce15fc4a98059004a008c0048007000a31b449e8c671e9e035c07a88d1130705fc0ac908d0a6525fe0048007000a25dc4c186690df62464782897ea1371d5475b509988de14da84bc009000e0014845829f1239422e02c8009000e0014845891aa12b058c19d509389f63302845c7f10f5a00940118005173a422c28490919cfa423e07a908d82be05fa845cb310fd609dc19d816702ba03d2844c9c50f96014c5a2508789ee1342842c6ff0dfa0192841c0c905694206030805f0e3536d62708db50c8d41fe62a83dea0fb1a1c205507b875e0ec458d507986260c540324ba38f921f1c1898315174531e63e487c70c6e052463c5077861e0c446a9806508961f1a83acd8f0ab21f2c3e3830f0622112c0325073822214da838c36307a541be4978de50c3141ae1d083ab20d541b61918a80a0d7101c54b506785e2090c17b505582b2179281bc25b031e082a724cc0905ea09bc7244f3d838218da731c5ef113f415430c48979832242a2f6c5e30bda057c0be437f88560dfa2dcd0370c3113660e086ff0dfa0acc15b814500c9122e4fc800d0016249a1a3c6091e790b0636e85f10e4e41ac3ea82c10c8623b46a28be7121a1edc1a3877085831c9c83587d50fa617c436e80331cc6117c245890d121637946a28be7173e186461d8c2f0f6a0d5c2dc889d0766136416045b9886a061c44b881306fe12bc160c2c11089122e393906b0fa6117c73180330faa419c0ab85f10dba3fbc3b7883f104222cc44f906d0c322d5449887b5086616e4245506d88be0d5c21883b30afe122a835c7270be21b7449e893b127e37946a28be7121e2e7c30c8c3b185e1ed43db8fef0472061c21a813520c320ec43481ae9cc71c9c2f886dd20c21f4c49e893f1bca243c7318618a0c30eac1d087270af641847f789ef121a379465b89eb141641a627d84eca0c31c9c36e90610ee241a461d88e116aa2f1449887d5068e1eda830c0330e4e17c436e890d121624246f28be7178a) (q (ReplayFast.packedGroup 6 0x15fc40189f893c3025404987930f2e1b2437a8803195233845084055904e282430a88a900a617bc03a80570c12182c3378a0519ea2ea402a84251986285438f861b11c22f1465a87d280ab0254049805500ae32b465f48278c2a22a4029805713c234ac8b5882713da135468c80c30c22183c4654827904e279450886dd14020b0450a8d2b13d2014c2f7807300e201d48c0916f22c5348e691836b080934ae69588a893cb27843b6861500a601cc038805500ae352c3e387cb0e2e1ab418689e5142a0cec3f449e593c2014c6a587cb061a27946b189f1104e2804049808f1b9a2c8c49e8d45186a30bc1d581cf13ba27a434681fe9a97358c4f88827140218544548095011e015c3d391830fe227e450a8dcd0afe45f449e8c671a8a30d481083a113d214448bf8404904f358c4f889e10eda185445480530f4617bc02a80570c12281438b8d19056a0be44138d4b16aa24c466b8ccf1421358e6ad88a89a97281467a8d8a9a6f14448b584d4915334dc02b8053115227b426683670732303c4ee48a98f5a014c2f78095011e01d402b84b51a6e27f48bf88a914121ff43fb880320fa284450a89f913d214fc8aa8d4b140234bc8b689f10da62814308860f11960f348bd4d4b942227f404a809300aa015c304866f140a1c6c6618d630f2522a669b89fd0f5a17bc4548d4b13d20dec30c8b55126246045008609140a46144fc91731b9a28543f88a11230f14fc5b751858f5a34dc4fe88a91a9627a42f7837b0c3223845e28053012a02442f287f90af645f450a5181a30227e48c1c7ff0ff228441608a14a30317bc8b7917314221c9c3f88a149a97015c25a8d3722fe02540478d4b081545fe1b3839ca2fb37343e9515580e601c403a80570af645544f884ed09e232d41b5889b084a14cc30880ad119522a669b89fd096a1eb4029807300e201d402b86dd0d96284450287f10c1218443078a151402232c1ce8dcd115230d4478893f164627948be857b16ae226a8bec6110c1e232c3d1807300e201d43ed8321113604646e7853691530e8445489f122f713cc07089d8a2f3046429b4d379a6e1eba8bbcd390a7e242c8bacbe716dd45ce244837b0ede45c644b8618a2df14fc8b6c37b195545ae1b38398a2d33064462516786ce259a8b2c2951f1d458e69089f8a2c30d0c177515f9c3a07828aecbc51805456e58c8305106945661b88634a2af073c3304c7d86e231f43da5155812a02442bd857f0bca27e28a9c0fd01fe029c07651518a62226a8a7c0c909a141c62049071081545361e9836b06d21afa8a5c6fd07161afc23a836e9c070c3470151498d961a8a805cb132015451e11086c4a27f0adc1598145227d451614f82b322870c241858064a2830a8430382b7056618dc31c8145089644fe1288064a27b0cdc3ad87eea06b087c17782770d81096612c9034a2771ed43dc86e3060632e280fcba51182407a89cc111029544de2908043080944d6303863aa267168408a8532a26313ec266512f889a0524032512d853e420a69fd1290ad234fc60b912b861e1f22894c7cb0f8e0c4460b512796520c543e55125893e142c2f151238ce633ae0ee865c88fb1b9c675412d890616f42df847d025a2cea890c16901cd447e15186090542270414f8eb708820d941b4865b0cca07846ca86730e394476010801f0c41446e7448297102d1bae02889030dd5446606180cb0239426684c8532a22f2764006800f0016246a88ac4870a7a43ea889c1450199441e3908a60a1530fdc0144ff184fe2cea5d1c3571fe100160028ba2a0eb001483a5077800a41da83cc00520f1416e002905a97db00145f65085800a4212726c0051c99136600284d898f3001463c4bf9800a2fe26c0c0051b013e060028f809e9300147a44c9b800a326a75ec0051d793b260028ec880f3001403c4e85800a3a1275dc0051d7515de002857680ef001403b4037800a00da03dc00500f500e600280389d630014758403b800a00ea4e0c00513813b2e0028eca9aa700146a94715800a1c5269fc0051a7d36760028d9c9c9f00147274d31800a34c2653c005194d305e0028c16968b00145a24b79800a2de25c9c00517252d1e0028b4680cb00140324b3f800a2cfa594c00516512d0e0028b429a43226c04a80911a41429638f86a29d67052409e82f28b6b16d4852892492cf112c1cc45b5800a16d48549107007600d446584cd08960e647598c171652444c3e5896708124426492868d12093ace85484d1018e246a4b3c005220e01ec3c29109094916d600290a9220e01ec37d870f084a3acc2da89669d67001485489251fb2247c885894d220e1bec4908705002e232c5f687110f4600e401d8079006a143449384891d6613541b8862d0cc224646e3c5f9075633146e34eb38f46132406581450f961e9c14681ff1e3916d6002807b220e1bec387842511962fb485480771d62134409c81450a6e1f2c75987f50b69444e12887171b2e0e3c26684d50a260ab406651118a2603da885c0052215441e854910711a1443e21e8422a21b092414651078f8e441c884c7ff1249441e00280770f9a441c3e39109221a1fc4492510d800a01dc03d880b0b66442e27d8eb0a21342a43e387fd1249441e2998b71220b04ec08d4ce78452094a2b1c56319cd440e1208222a20317cc04250ff827a) (ReplayFast.packedGroup 6 0x24bc911cdf11a5948860b380b2a43f1b2423d878e826314fc2bf8d2f095624f449d89411be2319c5f38d6d1a5a345c26e87b50f7243ec1be813107621ba404a521d88ca3ed290dc32d052a0b1a90cc0df00ed485e3da921592aa31b2909c2c114c548462d28fb2a41f08fc145520d8582297a905ce4111ad48262828d58a40f2c8c902c9550011480e0ed81fca403140427651ff86f6231a8fec71f1ef547ee445893b0fb93dee6af893684af14fc49b893111fa2e2c5c2890f125e379436985f300aa33743b7877106ea120412b8f7aa3f3025c40741558b121f5c0aa84e4a3ef0eac8fac731118d47ce52891f1801247be4aa8e909d3317cc74c51ed88420f2a8f5c3ab0da6231a8f4c37b23cf0eac4634ca9895632a28f2c29523b9478e14a8a50a3c310fc21251df8956477641187b4a3b7059c19d51d98a7214c409e811aa3af017c2bc51d594f61b7453a51d3815a046a8b6c0530fd645b43f34d9f86f6367a8e8ca6314aa297c65b8a52a0b7014c005905aa39f17c430c510794c6441c52f4faf9f5e2afa8e6c1ab039e09ec0fc51cb84360bba8e4d1c70a7214c409e84450af1471e232843b0949471618d85390a6204f42248578a3873e3c5ea51c182fe060409f804101f546fe0a2831ea37b169c3ac87e6a37712ac1d5837b09123fb465751b984ee1d928dbc5170d1a10028dac053001a003c005892ca367101c2048443073946c68bb8adea35f1b2435f8e20a35b2a348b18aeaa35709a40ff516d82ce2e028b3c04103fd3db613a8f4980a63d22209c60f08253a6e3348f6c8ec71a6c74d476180a604e403245738ec202043b1456f8ade01842b9511b8f3a446a8a5c5f122d941ee019907a9c8f1bcc72344138826452a7b6cfc11ed927461b389d09e4725e479151498be645224fac70713e90ed61ae83b49d7311dc75c4d038bf2340a891c74d22453afe3068ebea28f18448a350fd8ea643f21bfc35906fd1a7e119869e9deb181477a4f6b84da3daa6acc46d1ab118a63149166a20706648815065815a4192831c60920c546a6029800d0016003c48c4c899912469e029800b001e00344e051a5817a02ca610c05318413d260068f48a34715f426e51a1802206ec698519f86a2170a8cec2a50f49308e61190faa3372f1c696519991ce14c28cbc6d9167546563f887aaa32712243908d6f193946462718bb3185945be00880cc9a571c843b74b118e563ef2506c3690a61277606482b693b30f2c588409383420782048d18103c1023e33487ae80eb17c48b740738a7e01c62558dee80a7014c03a82a100e20abc03989dc80e32764506807505460244047807101ea03fc28480ec80e72834049808f00e634ac100518f8332071a8c6cc47007d462e05a82baa313088436051858a261342720cbc7183239028c1c5130192396a8c0c1a10f4945f636e87b4a2f714fc36e8e40a2c70dec8aac53f00a9454618287b6a0fb17dc0c3861a990f1d2464348a59a8a2292813c01301993fc66a387da9c83390425d4f038956245274ecd650fa9397628a901c9c6715fc255853f09ba38cc3da4dd58be21912029c0530f49373636985f319ae186c6c5c2f903560aca6b1c6e11971356e49e8c671e9d35661b483cc9a971bd43e34d3798ce430a695c6771195348e2888c0e93a30e344e84d218ed21b0268cc3070a921ee21bbc54706ee12ea03ac07300e201d47d94cf584fa3fc2670c6e504fe1dc2668cb630c8d330e33487aa997f1cbc72e4cb583760ae2655c93d127637c45f38c7d0975115e22b84630edd2ea621085309423088c3634a0986a233c2502c2b7014e34c2500c36b079927f61b583d293f31c8436588c693e3046417a49ed8da6186a4f4c6e70f69232e0f381f6916b135405e8524915304ac04ad0270171015e45a80b880a7014c50640558dba32aa029c095011e01d402988a900aa27f430086030c0a281450089e91fb2141428b868113da27c41e989f9095610141b886291196282402b8e9d199e284458bc53f1429015e02a89fd0c06181403a805300ae1094039807122a128563668b169403015c03a805513fa180c302842500a601cc0388a010af64542500ccb5142a32fc5048ba913f2122402a89fd0c0228043018a050e4222a40298cd114221fc43e386c90ede330c4864cd1891234e448689131a8a35b464e85bd13e214fc27d89ec996b32fc504805513fa18045008603140a1c8402b80750c0a10944548053196a1f4c49e8cc39a8a32746614ba980aa27f43008a010c06281465f8a090e42015c03a8605084a22a402985ef00e601c428689ed1752173c8a84cbf80aa27f4301860100a60254049807300e201d433d8cbf13f2200c3cb8d210ed532fe4548cbf1987356c4f84cbf80aa27f430086030cf6281450085ef012a024c1d58cbf0f2e1fdc50a87311baa33ea65fc05513fa1804301867b119632b63bc87aa93c3030c26a48cb812a024c03980750f261e643fb876a80ab22a4029807300e201d402b861500aa34dc68c86110c1e232c0618fb2904f23c449f8cfa80ab01544138a090c2a22a404a808f00ae27b48bf89e113d214143438d2293c3209c5048d5913c12ea60298095012214042f489f10af627962558f0293c301545008827141222a42f780950126358c4f88cd109560eac4f0871f0e861ab46db8a150f32))))) (q (q (q (ReplayFast.packedGroup 6 0x3aea9b7c29f0d821bdc7279241a28649029b6c27306854dae0b080ad01d94da62ad8bbca6cf1b2c2f985b8a6cb0eac25583d91776211a9b1c0ff1cea011a61cc67d18714d8615382f6a6bf23e4476535d8c0213cc278847314014c7e006931ea38717e48e1535b86261c343e45359a132239c29b53578ab23e043e386fb17da04ec0a29355a13214dc47384d4a6a71e543c78265047e19fc14553519a5a2ab2901c1b324054d3e14e8914a69b1e9415082a300754d2e05a80fea6931e8c15b53478c02196c332866d03c14d16300866d268706d45c8534189fa453a99fc4fd2676032426884491aa641e499ec1bd057540060b99000a677032485c533981c213d299bc6010cda197299ac31b08094cc62d49330a667038405953318b4e3d226f9c37b1be54b4630092d0a65f413c16950ef8ea243ba91fc4f9247d4cb626989b901994cae2e785cb09994ca621086bea6430f1c01d531da63a4c82993cf6d0cc14c961e38664a64709a43ca532182d611dc13b931f8016003c491531d88ee05ac13b800ca6371d5c3aa905aa6331d2c3a6905aa62f1e5c3c7824b05154c562109260a6270f1c1e4800b00754c46007800b001a2532987d2ad234e193c27a530d901a1faa7afcbf505a614ec7af530b828e033a984c1ff03fa091c146530780ca0e5426653058c1a182c01b53038a1e49ac2685301808e147c07d45df81f603d409b817f0bbe1f9a926c59324994bfe3a38c25850e1e4a2e0cc250b814bf60d0819b03f54bee15182a112454be6255882ca5ef1b0c35f81a70445422e39c908a9e0b1cc478252f5861a312c15a80c5182d0d261a48c2ca5e7020403f8065023a107c978828f0e26094a978c7890f02094a977cbbd226205142258064a5db14cc298811108360192975c7ab0f5a14743494e4b861e392a974c5110d0e252a973c7c90f8e15ac83c52e585b20b5414d829d06060c0459952e3836a18e26d7c7311b5e33b2970c1b305654b7e3e587c70e171c2c83c4ef98cba3be433052dd927a24ec47c8845059e1a9210ec21d00194b6e2d687eea5b3199432e866b07954b5e3af87e8a5ab1e1c2f352d385ea058c08e52d18cd63222967c7cd259b0c44965c30f00c94b263e587c7258f0c445f652c58fe644a269fc8011a7d4b0e2f98cd70da6360a08fc513099a0e3c2688761225e0e1448e80c70202294408f811b1d42360403f853111ce184459482170f9a1b0417c871f14ca1fc45348b23258324ec95fc8871b354af610a82eea5771fa43f5827108ee002a95cc2eb24b14ade3a2874700154ace95992b58c1e184448252b38d7e1b1413892b18e8a3ea2897c0bd2309014e029912ea27f014c89f514580a6451289bc053226d34fe0298d3ea253014c894514180a64502002c053000941d60299074a0ef014c83b507980a641e25f6c05317d9421602990849c9b014c72644d980a6136263cc05318f12fe60298bf89b03014c6c04f8180a63e026c7c0531b1d326e0298c9a9d7b014c75e4ec980a63b2275dc0531d750036029800c8017014c005400f80a6003a767c0531d9d354e0298d528e2b014c38a4d9d80a63672727c0531c9d22f602988bc994f014c6534c1780a6305a5a2c05316892e3e0298b8e96f3014c5bc4b9380a62e4a021c0530085011602980449703014c5c0406580a6019259fc053167d2ca60298b289687014c5a150ff85ea0bbc0b190fea55f12b42578b62a55b014c7a4800b001e003401d8662a5571bd436152a980a6156c2ab8064a54f0324952c14309a14a460649290a54720dc081884293db17cc4f652a18c1a182c492529f8c0a181c492529d80a641e43e4929b849e0ae27d3c053001e3e9a5a5c0530b4616945a552998da6452a94bc0531aa61c6294ac05303823cf431c844b227d4a4e1938afea287014c8a15291a1060adc947c24d251b052418e4ffb84a2093c15d40958b7a3fec04a528b8a7e24da7d1c1710b023e8a944c60b0c1a2412943c0530cea1014200851d00854a160298b290d814a0e27684f50a0e039a940c05300ca2d1420b85309f53014c0078fa8a4ff070415b527d88e249ee29c8bc10a6249e609e91d2a4ef13c493ac0a701cd49ce19b82ef04e21fba728c16b1ca149c63d186611cf649be13a81e09fdb3fb4270526d89a213542858398a4d7014c2b0856500c949a688d8836a4cf1f6c932cd471ba93fc63938ff1185d498e2ab8536a4c31b1435f82710445404613f9010a4bf014c006800b001e237a92dc6bf24b61b0a92ec0530e863aec36187e924b7184492cc26f0445495e029855d0abe41e4726512780a6449c3e35255828e0ad2929c05307263e5431a86391372113412780649c5f23c449f8e2ea4a315fc6c84fc98f4605a47e4524f88da0da4211524d80a6106c0328555020b042c29940b78cee1972052c835102602dc08280a4975f19e45d7524b854e0a9448e52498ebe1fba8e9c16123a5491e09f817ca48b1b34530524382d648e2466c6670cb9152e2f98cd70da624dc39c861b08fa04d411c881f106a233458c85850a95490608882f4a47f0ef4276523d8e6229828b3c68b22cd48ee05e80e101f148e60b185329033206400e52378082101291ac1d3035d48ce2fc86a2a46306bc917c81d10d1148e0208522a45b1d3c3f3522b850a1e52914c1cf1ba9489e0728076a44b) (ReplayFast.packedGroup 6 0x3c1b3858f08ee51349fe9420a89b19dc84954338af60dc4a19839aa8975094a21944706361a1c1cd83670a6e512617487a4a88f511418d93eb06424e0ca179372a88b0c6c9f58b25001e002c1cd8fa70d1a3ea2a21d42506362da429b811905d2510603c83670f4933262bd8cc8a87f2be457f9413157a2bc454b88e1174a3272664cfcf19915096a12831b27d60d1418d8b25287b14dc4e4c00f001627241ce543b95ca2bdc2f99396a8732b9c5558af9152e2c1457f8adb0be6458aa1bc3ab25f150be2bd858f16061f5c49d8be7154e2b8c57a8b0125162b5aa12c31b0a625094a17833ca86b44143e64cc996061f5c49e8de515c62bd46648afaa85f1f8c3e35425863614c4a12942ea86719d49fec68d27f950c605493e8a85f0c6c29b8531067a01f4a0883f70fc616442cf87ad284d50b643087a0a85718642dc8b5527a650a64988008a84f0dc458bcaa716022ae42558b16a84b09a413b94070f2a508e3f1833ca8434e54a0b87d7127a24ec6f28be7283e38849dd541f95ca2bdc6648afca83b38843db541b89e616caa0ccb150011505e5738aab152e2c145788ea500ea2b6aa0ac2c115f5504e74f8b04a8230e6c1cf80131391501e1f98443073d4f2e03080630639344e1f3836307352da65b49243001a344ca08940727955046303863128014f2e6898b692486003419b935905be1f3447385310af60a94190837127962dac73c940fa72a502c344940f15ca2c1457b8afd0fae1b2c9c3540f9c4229a43eb893d1bca186452e540b949a29a43eb8a43127a37949df5405836e094a9e5cd1326b20b7c3e68b692486003419b832106e24f246898b69248600343069401066e4d6416f87cd11ce14c40d5857b06422c045718b0315ea1f5c62089ec9a272da49e59243001a09bc13b8c21280a181c3188393072a1b040d488e705424d642988d1302761f349f3800d04de181c13b86c128160cf2a06c4e70795502e1348277002a1f8c2c8859f09420f2c3ca8ebf27c32c049f08afaa81320243d653fb9c424fec5725405a80a501e30893f2a80b01f49e5801500224d6408d93e9280701849f6d3e307314f2e5b4801527da4f2c303863127ee5004006811702d614d4473841b04420e5c360866b0cfa1da2a00c2a504e64fe610d81a8a7ef0cdc19c800ca7974fb45b4801506420dc418d839b228e14c40b5800d066e4fdc9e5868d0d0e4fe49ffc57b27fb4e545278a430fae24f46f286191c424fee57b86cb15f94f2e0b5800d066e4f2c9fcc7cd05be14da9e5d14727954fde33a93f18cf2292a9f6d3ed27e21a143408a4aa7eb1f5c3ea93a30e4e4e929f9c27704de1b029f8c015073a0c6c0308d12a7df0a542dc53ed802a0e5c030843d1a27344c9f5c16b02c614d2689c0111a254fa609c811aa7cf1a0c51a53e594be295c52d8a6914c638bc9ee4cef957a2bc46778a96a7c70fdc2684dc78912371a9f0caed15262bd455c8ad727bf3274475c8eb1a714f7652f8a5714c232745295181a30219925b4cb6927b7020403f833aa7b303ec07e813f01a54f5e2fc8644a7ab2a942558ab6a7a729bc2558a6ca7a30fdc9dec3e709d94eee30c87b525e74bcc54f53938b4614d25b4c081054a2da484c82eb2776181c318867f0cce4e4a9ddcb69002a4ef43438399087a4eea9e7cde51a8a4efc9e6cadf15622b7454583ab1a054efe3b18a60a77b4ef484c82df0f9a2da41908371277e4f3c237914716064f3433993c6a79b4ef484c82df279e11bc8a38b69277e163c23484770f9a020400a8371276a018c1cc867127994f3e5b493bd21320b7c9df80150a62105420f83990ce20dc49e6c7cd27970c849e4cb03278f2bd45718aed160243846208762a78b4f0c3ea53b9a72a4ee47cecf9d15e94f0e56f873115b94efe84c811100fe00542d18b25082a11b4232839907ee0fec27693bf27831fec2f153bf80ca05fc26891531f8606dc8a253bda6f20c6c9ddcb2527154ee63ea893d1bca4ede30e8ae2a76b0a2c9d9c8070f294ec63419392a73b2a549ce8afca75f4e5471091f5275a40fc49e8de51a8a186456f8ab115ba327454553ad95b62a5c57c8af11d3e225c69c51f59c422bfc5758af315c22adc9cc91f4a7534e8c9d493ab960a2aec2bf8ad8a753293c9d3d3a505824e069c08ab0a74b2b442bf8ab2a7472bfc55b857f15a94e861478252a73f0eac55a539d960a2aec57b8ad915de38bc64e539b95fe2bac6d78af29d5f3abc515539995d60eac548539795fa2c1455d8af715ca2b643658619188234029cacb3515be17e456e539383ca06a29c8d03f271f4e3c55e4b17962e2bea9c7cadb21a62aaa58bcaf5154e2c5c56b4b6996d24e2a9c6cab90afe2b5a9c5c081271301fc1a15387988218629c2c80b0f8d4e062bf8acea5e714fc567524795fa2c1457b903d15c92da61528b690b464e0492382a50022426417582df022214c43d2841508e206748b587e70d1a4bca9c1c31b0a614e069bf8415259d4dfe29a937d85be1f329bdcb6b0d1d491e92393798c0e4672923d2470b4614c423887e6a48f168c298880d0b4601fc00a841508ca0c6c1cc850b208a179492380c914c90fc61f88443072d4dde03d8fa6890b0a7c7e142358ee21dbc3db87b5090a04d411a8faaa6eb04440a282f4a6e7002c7d350e5a1ca245a9b8c0650836)) (q (ReplayFast.packedGroup 6 0x4e546aa8afd283e31d45774d55a7f635529bfc27304ee0c8433293c8a63b00ac884c31b1926402e0098ff782a214e26aac32116d34e543da892f125237945e294130c324f121a0c01302a214e40b587e30fca167c2d18591001e09a43ca87ad162d096e25593ee846330645f387b5283d054609e8163023500ae5b4937f005608c431293f304b60e349218d550682524c03d81510cf619a43b4900a9aab0d043f286c105ce1e921a0c53305d2316a12dd37f046218949f9802b16d235540b5949304b61a041c3892484b735540b5802b26fe08c431293f31fee2da4a40834108ee003c12d81509aab4dfc118862527e618c40158b6917522d5c29892391aa93fde118862500564dfc7fb87e520171b041738c5a9fef00ac19c937f046218949f9863116d22ea45ab85311aab01ec20d8ff31f4d27368a182b8846300ac11887cd061e0c4416f8ff700c908c64e68d55248600ac805823129264dfc5b49109070a245c03d8923125a4ddc3438675002e0b048d45109a486524c2bd8321201a0d0429b871f08ee4c74175800f0d8a247c0a885ef0c1246a43ee893d1a8a31748859310939b490c015900b0462524c9bf8b690fca2c4c1a09109201908c6805857b1aaa00ac9bf8b69064209dc19b826f27e608c41a087a30232106c80682f507ee0be48a184d1018201941878a650d0e1a345268a4f0fae24ec5f387b7139a2922805c531201a2da49bf802b16ae2ea48844d5580564dfc5b4831b27d645e4298823106821f9423b800f073601ec49288db8d0e19d43b443418d860bac29b423184ee2c4c03c402ba6fe2da41b8900b0c4a4fcca3d838d24860e4c1ca82310682402ca3d838d16d20e4c921937f0c4a4fcc1b8839504623ae4005892d00560d120a8c00b124900aea3d924326fe402c31293f316d20dc41c68393072a08c475c925f0016247c01d802b115a2234610857b06421f8c3f2859f0b2243f4360894d0f4a4ff424591a90406088c1d58293045608fc3ca801709120f6445188a11902221c460901f11b60b6427187290e56120c0978151167508c69f985331cd2040408d88df0242017c09d813724b21f34360892d04620d1212dc67b1aa908c638f8e69123e00dc01c803b005622b44468531083e0c845e087e121fa1d0c4a691a90946005c3d283ab0bd20a4c245848907b2228c4508ddd110e2e9480f890d05b20b4c324857d0b021dbc12d8231107e1b8c65c547ba6fe402c31293f316d251ec0b58eb9001e519c340947c86830d043e3547d82d6002c0078924a8f74dfc805862527e62da45d494670d0a48e44828e699cd2002aa33d48128ce0e5a1a0c7e30681402e921900b067550f62988533201a50c49f1500b96d24dfca1e924304ee5174589900b083601e41fb84d1286214cca3d833ca82b2b8c5818b01282a2bb2a3dc0c304d209bc3f187c728fa07243468a64a87b0c6c9f5945d287a14c475c847722fe018c92d543d863650f2a33c06324c1517613b8ed324b54dfe5b4937f28ba519c1c693590232254c492546796d24dfc318945d28f6519ca4886830d025204a4a8342a92f351c8705495a2f22c947d4549196d24dfc318945d28f65244a338342a8f70204137826911ce45e429b807905be04441c5947aa927002c2379178a9230cdc5a5948f96ae508c298548d817a13422cbc2a30b2d51e69ea84ab28f1522e3dc853f154638fc552548995f22c145558a9715fe2bc48bb8adaa90f13d4276850920c951d65538af528ea2c02782c4ab1e09521615d94310a6d520e3b391a69f073e0c5345481887a0d941cb547fa09a34b2a2ed45d067951f606180c1063251ee1298064a8f31b3455a547795f22a5c57f8abd15e20eac25585f90e4236daa3aca9315ae2bb48bb8afaa8e72c0c57a8a9315722bb4a38d0e1075651be6a38d02a8db2be43668afea8d701e419d546985760aa2a2ed45d26fe1894a3385a311ce2da43d28537016250c4750813b055218c415d546780fe239c9f554658bf2518e77190e0a8c3298c52f8a5314b629848bb8a54a8bb14cc29881632883239c040833aa7db06f4159537fa6fe4fb45b493590232508c16f82e924865174a208342a8bf06f4532545d866e2c947d99083222d508e473836500f54fb69bf924327da4d643e3943110be0fdc80694230a614eb658293ad15fd516e5458adf159e3c9c5705459927a515e6f28d450c324f32a25d44b0a6948f691e8a5ea3ef2b8c57a8b0115262ae457686d323ed51568f38af0a8a7403429853eda7da0cf2a28c0c300f1513e1f39442a89750c42685445a88a1342a23c5cd0b9e1e52a22d43126b1510e1b183caa84b2bdc3988aeea8074ff43ca87a7100d4fb69bf8b6926b2058ca1893ed0b461f943f185910b3e30849fe9425001e002ca01811aa84b058ca18837104d21e54a12801306c60e141b3811b0cca04ec34784d10f4a14541548a31057650ce0d59433144e38849ca861911c22d545d28931283a002468e8a6f14ee327453554339c422bcc53d8ae1283227b2a12c079016250944488677136228d2a12c0b114ca13441fb839927960ad29fec3f3088612829f6d37f26b2058ca188531087a0d949f653838f121a2c0e4831904a54dfea12831b27064dfc3e387e328864fac1a15383a8860c6c9f58d1316d20c841b89445288e512c9c1857b2866) (ReplayFast.packedGroup 6 0x15e408885390af6542c7b1477fa8be18c41a094d7068a50bc1b1836500561124a7b855500ca531429c82eb05be094c3c5877ea9ef517c01584490682535c1b28363068a50bc1c694f7066e540c0078469092e545629c813d0af1517e1a094d7068a00ac29d837128be54542ac937e868b0d9c1b286c527e62c4c175853902d60d12a8ac02b08920e7c1fb945f29ae0d8c1a0853b06e25454a8c8b45061e154ca8b5519a9ca332e6aa8ae315ea332c57d551790161f22a8ac02b28be14eca89c37126ff2b8c57a85f326fd544630c8b55183224c4485877115fa24dc579550b866e168c007545fa9ae0d9c1b283410056542c954950d28bd543ea248538a8bf00aca8585590682535c1b283630a9e4aa41c2942f28be53de40394f70685517e19b9503001e1e2c3c38469185214e434a82eb05be517c129550d84321b12a85c02b089254261cf95078d16292a3bfd2f104a64c8c3bf950588f2003aa81c3370672003c2d1874f08f154063188625068253ae13494eaa9ff19fc3458398a9fb1c8c3668e38a9f72ad42bf8ad2a9f3167482d542f82d650baa74c7a5054e0a9475854d7805611241a094d709964aa4a748a65053e450c4e68241036e0bd408b811900f20d0aa7bc08127fa4c8aa7ac2a5039152763d18611293953c608c8924a9d300aca6b85590996153c8548341089214ec19b833929d218c41c989cd29e219b433f84a9101a53cc1e794f51cbe3ecaa7acaf515262bb457d8ab916022dbc65d8c9ca9e7167ca728b810fcd53c61a0802b2152535c19c94e90726011c2a7855b02fe132ca7354e98056535c2a783410ab60ce40bf83372552156426590a9089214ec1b8904707320fec1f994f129d253d4a79867929de03fc72f9116a9e753cc8ce81c8a9eb093414f82b4a9e32734a7894e929e5397e2d187591cbd53ce2f7937ea9e30ce419b94e929da19e4a7782190d821d647d954efa72a4dfaa76c337051e53ae16d87a4a9d31a2ca73c0ff142d53962cf84ec939b0a7c4e654e3a7e6086436086c5083e1da2a70c16720b5537e187880b1f0153765f394b2a9b7202c00254d9968a0c3c7c054d78056324ca6ac02929a71a1452542db85ce0b6c12954d1802a3fdc75c816b001d533629486bf08ee1da2854c4c521510d061a0833ca70733ec5374341a7060d0431293f3005653447fb94cd0d06532c51a54d18a521f9435f54cf85660aec15180cea99b299401593831fee0d0431293f32997528419d54c9854624927fbc01308423fda9dec02921524ef2a63ca83153a352455254c58b1e172c2e49323001d3d8e5818a9315f62b5c7b187d6a7074e0c19e54c38aaa0192a35c16b0b3a308400782770cc94e0e1a0946b071a00540099383005618c431284490b221f8c3d282a9000a15e40a394c182920aeaa5dca85155e2ad45599177156d51ae19e802b297613141a093830c4a1f8c3d287ad02d629946cc82a128d552ee9c1802b068218c4312844900523fcc342867d29760cf2a5fcaa909562aeaa5ec2a105463ac2a5dc3710fc652ec0028a34a977167ca5cc591162d52de5548d2d157551ee03c9372a70700aca3d9382a96b12ac50a54af954652bc55554b394c62dbc53054b192522f143ea8b02a95f438455054ad828e052415c53dda7ba298aa55caf7152a2aec5778c9d15f952a613b87e6a70700ac1a08625270618c495485590ab650bc19d808104de09a447382530a720c64a53cd99023552966e48538a7070d043188625005600a485483e70d0a19f49c1545d835201e29c1c44927062d14a17833b04de09a4a20c253284f41e451a538388923fcc9c1942f2862510429c5383889213b4a13855500ca50bc19d942f010209bc13488e704a614e418c811b01620ada1a2c477001d0d061a0802b068a14a4a2e816b06750d161a2833ca2132b8c57685f126fd0d160158341201644241c284cb07f60fdc1a29383294a1a34a5387e10f59529e954855b0a9e3d44a538077136a28d2a53c17f067603fc9f9945d00f203ac3d1852d016552962ac854f101a1f9c13b833b02c614e435b94a394ca52866cc949f9d0e01daa4ec0b300ed526e2f88054a70700ac1a0900b07e60fec1fb84490e862c4c1ce84cb0ab24aa434593830676476c0ae949981ee285a9c1c68b0e8609bc13493f30f2a184403c89b5270552465fa8a74a017112480543458056112482383450b3e52421a2c341005652640b5852928ba0d12a4cc02b0892411ca48d49107ee13b2a48c449073e40342ad84c527894c8e13b9322a0174034805839886830d0419e53c589de474c29c434180560d042ac84c50a9e14ec1b893c502d61f8c3f2859f0b46513c61093fd28fa1eb4a485495a7f61ed44978de50c32290aa48c7e50fc62d2c134879526fd51f62f7866527294f1601593c528f7004c1b28ff6a78b50bc015844907324f1419d4231a7f608c2a17c07f02c6239c29c53c580560d042ac855b0a9e020403e827711ce14e408d87e7112219d4338880ca6ff2b8c580805515f50d0601584490636324c8bf801302a20d0429c833d002a004c3f187c9263b41e469a4d5591d22f4c63acaa71a5a2ae21a0c02b08920e7c1fb917f1926501c689831b0a760c841b88341263a05ac63a800f285e163c2ce86870cea50ec9fd8b6898eb15ec29d832126fe1a1c3468675149e))) (q (q (ReplayFast.packedGroup 6 0x53fe29d937ea84f54749ac84d10b4a50c2a0dc69119260c6c298859116964bde3af92b1901a1fa23bfc77f2562378468592f729fe1a2c030843d2a4614dc7e287cd0af6040475082f9256e1b0c1018b0314fa3ce61968e911e720b5297bc77f16a60f9c1fb92b11bc2342c6a587cd0ef6200497b838f284d4bde6f0839d0636018403185310a6e3f1497b8ea1015a0204a0d553d89e6029c75854038c22087436052b1aa7a1dfc95884491926132c9549445073253fc1f994032a8654fcaa38077022a14e40b48a35054602caaa3c611042e1b12aa1c8070f2a08fc12382490d821e8c15c8a34a807201ca018747256e1d140068904a8071e5411f82850d86107ca6252b1aa7a1dfc95894ff0d160184031843d0736548c29b954b1f8a3a8400892b70d86088c2688081050e511ca01553182160454aa38064a5631dfc95895311f8a54fe35b94a1146954c6958877f16a60fcc1fb953d2a620e3caa684d0aa6301f41ce831b00c614c42c993b4a5631dfca988747256e4ac2a98c77f16a619c4a9e83e707ee00aca98838f09a2552c20f95510c221af4a9f94c503c601941428278aa632c041ce831b00c214c429b86bf0af604046e491d30bde184427995431606478c636893d12762114a9893d2aa9b553451a55518d820874aa782132989553e0328223018201e2aa6c0cb018601947a88904aa9714c4a9b853696a7403434a874116a554f63bf953d0892411c1cc83f31cbe1d0c64992a929fe552c2d285291da65312aa5c02b21915526299943d0ec202a4aa3cf5100ed54f6a9e83f70d1600ac3bf87430fd2551c3d18e830d820c6c0d284d101562412aa3c02b0efe43242d2953d0d160fdc3d2861114ca550caa2c4d1229e030c48d5543873a0c6c03193cb0a6e071caa0d431057154fe030839d09a2031c50b553d8efe1d0c80683990d7e14dc4b987a328624f2c15a8a64aa772aec5778caf152954a655a8ad32a0630b23bfc77f1bc254d4a9483f72a720e7418d853700c23a843388890aa734d6442f953782ca50c2a94c77f1bc254d48068399073614dc03087cd1d4234ec4da86731121549e1b88c418af62c0c53e8ae315ea2c043698e9118823a4a3bfd5290efe0dc4a938371201a0e641cd8b0300c2498c75080a9016254dc33993c8aa6f004403181c7146a4f2c15c4e99865a3a62858c0ff136a42c407d541395ce2be45829413162a24da74cca751d3229e2a9ac5312a3a0c6aa99c1e3044e09e2a98c88705fe366aa97c5350bca0564a25552d89ee306aa95c32514e954a63bf83712a46549e3389525a7922c0aa91d00d073211242985521864a29faa81c32514f14f2653e832d27911dfe3bf8d0b1bc31564649477f9bc20fdc1f995030d160fec015877eaa3f002c08d55038b221fec2f194458a9e324a3bfc77f2a3e16942d188e716020dc4a90950328895486649839d0a6e0184a18908d29cd547e5808371238a5474a81c53b068224bc6f2950315c55476298943d00fe239aa81c76315e953b630981a7001a068c3a887e90f1209e2a75c6d30ec62d54a148a7c9bc300ac3bf900d07320e6c030844924c625cc5b4c89102351dfe3388749201a0e641cd87e90fde018403192630f1216942d1811b1b9200440058651844e09e432887a4868352443dc89371a3900ae015844906821dfc6f0836506ce0d14a178b690c620e1c1c6867b0cd21a0ca76950329d60d0aa8dd51b0e4e1c8c574551b95d61cc4579550fa7ba32eca59550b9a8a4f72a81c53b06422d140328111028e155429c89cd291215ec3eb893b17ce5406a598a4c96d30d046f08345285e0d9c1b2877f00562da42a784c50ab25404a769408aa030d043bf8de106ce00ac5b492a9068a50bc1b183652a020d0c34482690f4a535c16d5501866e540ca858b7f08d6003a5b4c3411bc20d14a17836706ca1dfc015844906e20e7c343868d0cea53b4a80853b0642543c5b455178b1e11e25b4d3fb16d1543e18783432a32535c3d2550186422d14032811127fe14e2a76d50b2a1d37863bf834100561124a2f8de12a02189431886690d063fcc95494ed29c554066f0802b08921dfca2f83410a760c84823839d0732153c2ac92a907e61a3433a82192a02538c3d186112a2e14a4296906905ea0be45268a4f1aca4fd2a8bc6c304ee236c23b8c5198a201eaa80c3370672397ca62c00b1f51378601584490efe517c1a08de10c4a18c43418ff3255250bca7694c5068553e683494f909e553163bf802b0892378431286311fe654049544de1805611243bf945f068214ec1b8839d07321564954868d0cea4feca628de1149a10343da94f7a72a24bc4988de511fa186456f8ae11d462b72a7ac29f22860ad2a62d3fb06422da65b48a4c9bc30cdc14794c529ae37843d254d7853e53d2a62c2db0f4a184c10a93f704a6168c16f8538a8bf19ec34383988eff0d04015844929ae0d941b18345285e517c31883870efe2d142a9830f1f02546400794c50952202ca8587e108f15316a6b8341068a50bca2f863100561dfc5a2830f2a3234341a1477fa9ae517c1c683870c620d041a2942f06ca00ac224853b06e21dfca62855500ca53dca8b94b4aa3309bc1348252a96b2a9c57a8afb157252d458055178b1a14e417582df04a609a41a154f7aa1614e416f82e905662992a62c53b0642) (ReplayFast.packedGroup 6 0x2bb457a8a93154e3c1455c55bd8fae540c39895a2a963563c4e494b0ab7711cc1e655b98d9a35d2adbc58d0a6156d63668770ab2f3a44acb8a78ab670be405a82b8ab63566458154b1960629f457a8b0115f60cb4366872329620022ad7d1d30a6556b65e295ab964628daad4c0ad006d49169228a62ab4f2eec48955a594fe29cc29f8a6cab470c9453b558594f229ac53b958514f556869c68b02a8db2a04582946d0011567e3668008ab3b058427a559b99f629caaccca7d065a51ca7b4cf69155555d6aba87d2ab2f349c53d5595821e14caac9d3530d814e0e591938314e556462c985332a6205643bd877d0bd1563e08f8625219e563a97bc4fd20ca13d2867c41f219d087610e92f6ab1f1e94a3d8a64a19b107c866558d8afe29baac5c13b1b9151ee15082a3294251eaac4c0c3056d55ae3d28e8705462412ab2d45d0b265594299545d883e163c29852f78d823db4a2e876896932d2486949c9823e18944e487cd2ad64bdcabd813b2b0f37243d25585993a29ba9cfcae9151e3c5c9cf83d8aaf714cc29b85a311cd55ae08f89c90f9a0be43e390f91a1618940158371164e56142cf87df289e1e9435f86c12aae0a4c21e820320f255ec57d8a7d15262b5c5768ab909120eac19183d92ad60b42ac2c9c90f9a14c421e937aab0701140fb557b8d0a28d2ab5c885114108de3b982370edd2f2624483ab21a62f241ec4cc595262b5c5768ab915f612241d58cc50c9127264e4811f25ee1894a5152f78b4a01fc8cc49738b4a01fc4b98533087a239c3a195309393047c312802b13920e5497b85910a6655ec593956b2b03002c087957faac20192abdc591297155aeab58fa6a5ef4bdcabd802b101a1fac3f4875b169555ee08f89c9072600ac9ac957b0c4a1e94a5c80b10b3e20343f493e10b4619b43af8fa8aaf7047c4e4839326b250c42688625005652e42cf957b0a4955f609b80f4aaf719fc02394310f4a372409b9579a6d603d24e4c9c90b2214c4299948128620fdc1fd83f30bca04dc0be91d301f5519e5508a99195e2a0a4e4c11f0c4a272459394d328cd557677389f6aa6b2abc29f8a98a8cf5204a339377001954962d1947a93934bdc1b889c9162d4bde08f90558cfe292a4e4c59f0a624f44a40477f8c42290a328c295111505968d38ebf1381047e97b8de10efe05947e2900d07ee0fcc3e3811f1016164c82a8532823f4bdc6f081651f8a0c6c80683f710be01fc473841b0f9a41e42d28533023e3f0a0b2d2f71bc219440b289c90f9a1f1ca1e85cf208a552c20d937a96d318445d549c982ca4bdc6f0839d07360c6c03083f707f614c429b954b23a61f1c2e989c882cb4bdc6f0877f02ca1a3c1fb83fb16d21f341c7937ba0f229925d5c0a7006d2da66f0839d0636018429b954b23a605fc4e4c0f7145d059632892f71bc21dfc0158e612a4a059434c943d07ee0f9c5d595570b65194697b8de12a6a19442c788e70a6e552c9bd839d139201845b4537baa72173c3e349c9873a0e6c03080630cf2372408d80110f9a26c418b4651a5ee3784a9a877f0ca21a3c1fb9539073a0c6c0308b690a6d194632892f71bc21dfc9c24651a5ee3784a9a877f0056168c2cf88e70a6e552c32887cd10be1f1c09d83f70fbe3724a8f83990d324dec3d281dd00c634ec113827903e24d22328d44f073a0e6c4e4806100c619e43af8dc905223afc32855598b265472aa7c53f15a14bdeaac944525ee164ca91853307ee0fcc82a52f78efe5564aae92f728294dde35f82710d894bde97b95592af2163c3bf94452a4a059434c83f7071e553c005800d26ed553e304875728061b04109954f09a155e6aac94450a6250f418d5577964629d2aaed4450b22548c298853307ee0fcc18d85e502b250f2aacd2f70efe55640b2955d282955d6ab987271d2229eaab9ce9114ed439600591b523520034872931eaae3324c1ce831b00c2018c29b8fc523a63a8400884f31d1a16ccab4c6c30102088aaaed2f72ab205943bf868f07ee0f9caae83f31cbe00ac1b895690b4a2d2c884875b0a76500c268892501862992ab7c75b1da555b60ec81a8aad71d6ca018078aad31694649839d0636018429b8ea12a3e1d6c36192bb901a4aeaaaec77f25ee55640b2955d2829559e0d881a8aacb01f43b49530aa9314c420f84d1287a5524ab1c07d0ed155863ad82130d81557e08a8076aabb1dfc015930caab723c4a1441658cf239843049525201a0e64a9186bf24c601843ab81652a3d556697b877f2ab1555eaab8e0eaab31a443048a652aa6366449255578c12398487885a50fbe43f4360826d234d55567438a649757182473084ed1756168482d931b0d8219941098f6aaa4b18247308c93073a0c6c03186c51f8a0874930551d8a6a17940ac811aa9df1d7c0ee8664a9731fbcaa88530a8370dc418d94b90a614bde3bf802b06e2506ca7792f706e25494620951caa8716342765525a5ee0dc41cd86792a4953fe25585b8a5ef0dc497b94ef8a7611241cc867929dd4bdea7f951d284e16441fb8b4b25ee1a3aa7fc37119260e6c18d8d1307ee14c4a7294b8a8371dfc1b8869907ee506caa194ff2a6d554e1508b6aaa6f54749ac953709a1554623888e6aa9b090c15c554386e2324c18d8c410a6154fe2c9858f0019506e3bf869907ee00ac1b8941b284e)) (q (ReplayFast.packedGroup 6 0x3f142ce800d0436582617782f92ad72b8c57a8b0119f333e43b153b5a2f20e744928063228e312cab585310b6611dc04093b4aad701fc03e876b276925ceaff802b023e4dec8bc8cc9124a451c592897329da230a923cae30c3a35545538b010a7e2b5a664d2b32bfe047c6258d1300564dec8bc829f06e21a44492914727f655ac2b98b170a623f142bd859d248e439410d81d904f20bbc13d8b0305f2546cb048cc8aad75394a0d52b3abfe047c6259407073600ac9bd917906e2581cab5868b27824accb05cb03064e4f1aab5c11f00564decb0395ff1896344ca039179053e0dc4348956b2936451c9fd85732a2e439410d81d905de09e429882f904f62c0c664857b2a36491cb04cdad2525581e08b85930a6958165758aa115d2535450a56039a8a2ce2b00c93d127635145f394ab19da38fc5754bb1951e2ba455a83ab17614fe69fc800cabff047c14f95e8abfb0c9ca3953c18b224f02afdc74326e157e68a3807b2beb1afc9bb8768abcf01dc7d3556b8b2214c2ab2ce3f125e351459c8aecaa9318c414f8391228627341778c090ec2547610a8924a6f70a7c21e831b228618c41778c09139a04643b08219042a508a08fc11f2bbe4dec6f087cd2a3a34ecad68398aa3b047c9bd95df1bc21f1c3d387cd20f210f4a8e954b10bd54769bd95df1bc2047c3e6831520f210f4854839b0d1a1e94aa595e726914deeaef811f2a3a4dec33b8a350cea40341cc8061089242a433b953d09922dac4d8537baaca047ca8e95df2bb64dec343945f201a018403184492a7a13ec29885371f8a3a842d98011112202043a2956a9d17020474553afaa924e0ca948c6d0e624e929bdd565023e5474aef95db26f640341cc806100c61124afa53a7a75a4e748fa93a7275d57d6a9e84fb0a6214dc7e28e8d1d4216cc0089569112155ae11186c2aa7b552c268549b80f201ec03b90e4a6f7047c3468a352bb6559408f868d2bbe0dc4a9e853b149a4dec9ca9494a6f71a34526837126f657d4527949b26f7293c636893b17ce55ac2f78a4300aa4deaa4dd49b274957de1608a74aa7b0fdca8e84d12a7a57b2afac57b27a15526526893d1bca291c3b18a42aa7b54741c783f709a2032c03280c307ce5594aef95db2a9257d4743953cabeb3a147468f50aacb047ca8e95df288a143482295650cea5772ab2c11f2a3a143482295df288a559434395dcaacb047ca8e850d208a577ca2295652bbb4034aa55565823e1a3451a811f2a3a143482280c32bbe51141c795db2bda5594a2e8e8700f24392a8ed51d023e577c1cd95ad8d1a28d2ab8c93d18d9547608f95df073619d434383f7073a0184689831b1926576ca8e85310a6e55c44488ea0aab356b4494515595ce2c145788aff15562b6c2f89154aa3b047caef839b0cea1a3434383f7073a018c030831b280e324caed802b27965474aee819d038d5476649831b073a018c03093cb052257740e38199032e004436295592a3a15cc2c7827921c957c649e8a45273f37746a28a41273e57c468155f3a7322adaaf8ca39075628f2a3bd47715552ec61938bb0abdf24ec5f394b0abdb552c9ac88e700fe50c2af5c4a300fe11a4a254d6ba6ee433c6b555e98c4a1e92af2c4ab29755776854954b0571576e08f802b2bba576c3348675201a0e641cd8061089242a4aa587a509a21934af255dd823e1fc46c787c70f9211246498b45049a18947f955db8056047caed95df2bba40341cc952300c2112493185a50b46552c750951f09a222443ad95e58f4e1fa2aeec11f0056576caef868d2bca577451a55e58d0e517c3fb90c9201a018493187e90b4a168c3a8951eabbb5794806839900c211249e595dcabcb1a34526868d06e2579429d8a4529372924a4d8a42abcf06744d855e58d1a0fdca9b84d11d0e030c48255df823e189434187a52bbe28d2af1c00b001a0aa2aefcd9905422412aedc02b023e0dc4aed8c93073a0e6c18d8d1307ee1a1c34694e52bc6577caf28a9f15522a84a4d8aa4abcb5794526408589560212af2d5cb125e37c46968ab11566526c55b55e3803228ec52095e18a7e2932aefd3cb00c25776854954b0569576e08f86810c4a00a4a4086311fe60184aecd0a90f492f265358a7f14e629dc5368a7b179229baaebd4d515415756a9a8abaaa9f2bf429f8ad4a9ab553c57750a98a6e3f146e440198ff200624e4ca650aa6536a08fc11f139242a42ac94d4a153047cae390a8aba716942d1875f26e542a608f90552151574656b8a9316062ae4ad08c2d176632ba8f7d1ef17e953265f395caa15342a44e48aed16062bec3938b0114fa14ec9de547b94fa4ef66518bf4a15300ac4e490a9023e4ef4a6483932b9e0f3c26584490c6218941b88ab920aa2bb454983ab15ae12a457d848907b222845d28a65193a2bd472f947b056d573ea728df508ea0f32ae6caef15762bf456c8da11529572e3dc95c985fe2942ae2d4b12955532622486310af22994a5682a129914ef64e483710a9e16449de854f154e2ae45808a7d0a76563e9128bf4a9631ee43da8d1d0d9a4dee5fa8a7a93932724ac7811f29621f34ae2937b16062bd4a40905514fa0be457d85370a6204042bd92c11a4d571e3368a4aa6f70e549bd55c587224deaa58c11f20aa52c2ae1cad11e4229caae0c32514d556fe287914e9e0b) (q (ReplayFast.packedGroup 6 0x4447e2961112e63a545b58f270b460034af491eb272a4fec17c8371257a1a34b0652bd9cd60e628f5c7f719c93c9e08f8235043a3d0c29b82e312e60be474a8b6b0af60dc479395e923974e54b15951b0fa624f449d8de517ce5074a0f4fa1a736293ca8d903f2c022ec2793c21d023e25ccb0882351e8614dc0888e6b28bd3a567a19179123908d610e9611023e25cc01587cd046a523cb1082a5257908d67a191791f8a08d42d1891d054a472c00642359e8614dc0888fc50af60dc47d08235054a387417782150436069c032800d08e611dc2ce858f0cca3a549fd93a7272a0e3c9cb96270f6a4bcc68293bf11c223a45e28bd327213a5603283710d061a041ca94891c23546caf887d2846b3d0c8bc837112422234456892d002e248c39186cd23d6526c74a86751c222d5460c891f096a24c44858f27046947ae8bc89529f433d0c7e283710cf61a1c344866f1f420a94177821b001a16745268a4514ba29a45298a6114ae48f48f54fa18d1245e4482421dac22047c015963f1f422d5c298853325da586c5b8811705ca093410e87ef0d6e1e9210ec43d28be107c08f963b0c22547410e563b887a517c20f807911b61b0431296469f4358fcb08811f005658ec7d08311061e1f1c03287f10f4e1ffc21e91792c2f3ac47424fa18056047cb1d963d2c7e0be4b0883712c86585cb198919002e24b44a989170be21b747d08618ac8700ac08f963b2c8659148bc96372c8f1824a4d5645ac8600ac08f963b2c2211bc6e7900d0cea0b843d256438056047cb1d96110c4a19a486782e118b558fe08f89730056381c3e6963f16ae247246dc76911b619a4806563f8056047c70389732c7e58cc48e564185da1b12b1fd63f0056047c70396112c82590c8bc8537293618246f6cded0d89590e297900d05e219d4153949aac8358fc015811f1c0e58444b986250cd2433c6b5852f05e20bcc153821f00ee3ecab1fc02b023e381cb1ed6110cf6047c343900d22f225cc03d80791f8a3ecab1dd1470a5e33226e7c7a30a5e373a703c2a51c0d58d6b1b852f1992433c17082f70432087c0328145124a58d4a4942e1854e0b84690c0791a4158e6afa852f24960bc2b1bc53705ca1b12664c2a5199158d60b480b2ac67169415381192166524ab18c7430fdd07660ec8278ac5f2914b16c731148d58ae5738af919f22c12b14c4ab1df5589e49789291bca2f1474f9625aa361f4ab11d4f728393c162bd859d1e0a2c0ab10c5310a6610f40888064aacb073c17c9564ac3f546c63b556595ea2becab28b00ac3b045c17b4b538ce219cc5a9561b823e545c9765619854e1e92b0bce610056555c3a983e71bea0f2ab0ac2a71249584e5ab8924ac2325cc5324d719a4e1c8c6b8560f8c1a4672affc47308ee1992aa4c2a52a3b18349fc81df0019545e18787cca9db08540d45387854a24929bdc2a51a2549465478af324a22b4a6c1c6cd1b0638fa731d5cd18aa52aa708c6690cea0e6a0f5c1eb04f1344e03c807b00ee520a682d54f1549332611082f692e7047c015829f12e6332422484cb2552450c70889cc999325cc08f829f00560dc46258cc91a0a344c73183f7099213ec3d3900d0732548c15b87a522f23f14031819d038e247c03c8917125a01ec4a68e850cee1a248d487e9002e0eac38f86dd118d398e08f897319920a7c26880c326f625cc26880c3229e344c08f8d050056545c80683992a46498c73194ed270e3a12a76c59d079a4194279538799920dc408f897318963414689914f00561344a8b95230af640347319147270e1a2414f88c3034e0bbc17c8a43145633e45265387a72a4eb49fd951b0fa64e1c5134e639f8a1344061914f053e168c3d2891b18960a7c8a381a729da0bbc51893fb05f2289c7318b5512625072a8bc0cb1a0a0a7c1c7914300ca0bbc3d282150432184a689c11f12e6332414f850d208a030c689937b8cee2dac4824d1392e6332428690450186032c01580192b7e047c6828c4b06e2344c80683992a463f14adb84430b1e4deca4d88030bd94dee0228c4b053e451c006821b05de0be415885ed10061e943498a3127f6068c0fb91f504f650fca8d8dac9a270a7c1c786872286019495e949a9993047c4b98d1307ee13249bd900d22f2332414f8695161a24929bdc63125670e544e64d1392e6134408f8d1301863322689c97309a2030c492811f12e600ac8a784d10196030c6828d13087a14c41c780450d2a3f14959937b228e2c942ce95fd1605344e14f8d12a5670a7c68292b30d1d4dee0d9800d03b20a1c0fb52b3871e344e8a180652a3a0bba682c631072a45124b9c11f005625cc2248c930052450c3408c09023255224b9c11f053e25cc1fb95e9073525ce08f802b26f645e462583712bfe0e741cd94071a26018c4b986870d1a19d49599517293653946825517a28e545c17c939527f65836521861916aa24c4a0e8a4caa2f0a7c177819905654ed629f8aa29a0b251448c8917002e24b4493894d0be21b7468290d2a56745e4625829f0032581ca4d9147272a15cca8b90e504360bbc17c8a4f0522546c5228279039e191452688ed17ce5072664ccc9124925ceaff839b12e6047c015937b22f219e44828cc9853e2daa4b9d5ff023e312ca03839b00564dec8bc829f06e24acc664868b124a451c4b993b50a62) (ReplayFast.packedGroup 6 0x398c4619460ac870d9cb1fc7a5053e28d2b1ec36706c60dc41c6838507124fec3d28065053e0b8ca0782830cee3c149ca87df0f5a1454513861911c22e949ee5623a8b208741b28537022233542bd8367046a2fa401583712c7e588cb21963d0d1a19dca1c8327284158f62bd836706e258f49ffc67527fd58f61b894390f4a0a7cb1e8c6cac870e1c33486832bd20a7ca308a4cac7f15ec1b28fc5001e11dc2ce96432c8a0d9c1b8963eac8b1a0c77f564386ce0d8c00a8371071a0e14b2153b195ee2a545548ae527622b629dad3b515a54eee33b93a69dff0d9c1b18015289a293c1b89625127a24ec4a08de517ce35b45268eff27f64e549dd4eff94820dc41c3939f15d63bfc55094d51a91590ea2693a6a8b308741b28fc50b1e003c1b3823500562fa400c858d0a6e044466a857b06e2588cb21868d0d0619dc9fd939528ee5164b12564386ca3f142c7800f0032163429b81110af60d9c1b8962b2c7f15ec3d2829f2c7a31b4534563da7f624f46f28a5d2c773a4c53053ff949e29149ff8a43149a0b04949562b802a0e1c334838b0ae651dc0f1806518da546c108893d127e09e46a2890f04f652ac52487712c4f1b34523562386ce0d8c1b8838d070a0e24032940f0cee0a0c2b98f0505f2472aa07c2110d261e9417194d704a6502e13582670cc933565f48cd5043a0d94a078be90d0e1a2433d801528160e7c0308063279642a40e382b31469502e015821d06ca2fa41b382352816503c33786890cf60dc4b1184fb0f4e4ebcaf9c5a30b4a1fa43a8800ea75f4ebcaf9562397d208741b28367046a503c33d95369fb701847ed540f97d233545f4867b0d0e588c10e83651f8a58ac1b38235281619bc2bd8371282e230c193940eac4708745f483651f8a58ac1b382350d120dc4b1384fb2c45589e10e83650a6e04441c4806506ce2fa47e2962b046a1a2433d836306e2589cb11d623149d58ae2d191eb001d589ea7c87a5050a084417194d704a5588e33786890d0e19ec2bd88c32c3729349e79570a8172fa440187c7043a2fa4a0583650b261a1c33d961b2823504429b561b8a1a54f2a1bca8b153e2ac4a1b8adca81708742c9858f001e2fa41b2802b06ce4ddca054f03a72a0a4c5268a43277e28ec51e8f0311c1502e00c866f0d1219ec2bd836706e21e9414f8a4f064e502a5f4c21d06ca2fa429855418be62bdaa1aca7d16022bd4571938d0da647c296ad1052a81310696a85e497d308741b2801317d2310429b8fc52869506e5e288c12b7a2a5c55e8af11ed232ba620c21d06ce0d940158fc5046a31042d1859f0b22003cb0d880d25ae588c34783852835588e1b8838d162d586e10e836506ce08d45f490552c3553aea758af4ac370dc453e8b0115ea2b8c369942916aa3a4aae3c57b207740ec5814c4186e208745f4836506ce08d4ae38c40abe72a0458282ff2c55571e1c3838d2be6571ca3a858d2b6157ce1c6838706ca15ec333867f2be656dcb08cb0314fa2c04553960d95ae580629f91eeabe7566452755bdab7a1f4aaf8caa713ca2ae2a0fc6cb276317cc3919172a0772bd45718afb0d9640ea965c7cd07124b2a5f4cbe91b4b312c53248339e9620ca5f4c21d06ca0d9c11a853702223f141b18da50b46167c2c8800f27622fa4a0d83850d1e433ea77869897d308741b2853702220d9c11a8da50b3e16447e285a3001e4ec41b1801300561d4484690cf0ce219cc332826d26d62fa43d2851f008e0a7c069949897d319cc5f483650a6e04441b3838900ca57c4923d41f25e1433e9d8836706e24e54af99247035658041c18b0115c62bd45768a93154e433c56b560180ca084414295f104a557ce9d8875106ce0e141c4869500ca0a0c78295f185c61e929d8c371071a0e2c03293b1162d55961338252a7630844318828504a60b8caf44da5843a0d941b382350af60dc46d293b127f640ec581551da2860bbaa0fd4d705dd40ee57a8ae315f640ec74953b18c620e2c8a28a64a737003c1418f050422559413c539183c609e28b8c4ab195d433e36980749e0b08440f582529b4b369474ac6731495369610e83650a6e3f141b3823506e2582c0888631070e0e34333838b00ca3c140078211050a094c8a18a6492e71f4c57a8a9315da0b0e55c893d0bf2351462e42359f8a433c9bb800e843b584408f8371043a08d417c82c30a6214cca47962116e2103421e88e705ca2dac187824d28be02044b9952327f61a34b118a4c92e718949d842c3846a0874b08811f12e600ac1b8857b1e8645e429b8fc502220b8c1728e95061e1f1c3f887a70ffa1ffc3d295e9211a17bcb0b8b6b034615cc161859d001a09e413d82910d1a36924fcc9f915f136966d2939115e22a5c56d8ae715fe1224365872122e21dca9c8cda52a361f4c49f890f14c635c43b986cb151612245674da595f22b4c4fccf1715e6546c6d287d285870c3c03289f907361a345228a4f2a36290c51d8a3d09561f4c49e8c671a8a21147a782c31ba927e61b8885f071e444c8a9803d257a27e49c8539795622b8457393cd1c5e2b3a9c8caeb15e22b4454683270912300445083e093f34e4454b8abd15ce2bfc1d589f8a723546c3e9893d1bca35149e68d031d261b2caf952bd95d22be45478ab515a62bcca8d8f279c5e317274ac11f046a08747a1853705c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac1b88eff168a154c2ac93fd1d1600541b38e11073e1a3433a94cd275a0216114828f146a41e412981ab272a290c51d808514794eb62bd906717fe0a4c5228a4f147628f42558efb14c1384610e8eff0ab23b442e486690af61a042a98b4527fa0d9c74594cd28ee1a0c1b88e109dff3b442e4821d0af611249d994271d164eb41ce917f073e1a3433a8e8d299a3bfa9d6d4271d16087422493b3208e3b442e492a927fa00541b393ad29b658f4a2654dba84e087495493fd070a17249d6867727663b442bd853b16262cdc38f821928b3293c9c1893b12822f9c6b69458a90b521456c5459a1ba5164a42ca951a922bf2a2cc7b523de47529d6d427043a4aa49fe838527663b442bd853b06e23a34a2c9395273a4eb495e951b1ef6517e9cb8adca7fb0874295802b27f9516610e852916261b0c10c811ea84f4ecc76885c9043a14a42bd84490a760dc4a22854f06ce588c1cf93770cea504c9ca9625046224ea9d9ced10b920874294857b0892189433486830d024ecc7468e8b0d7e509c77f8396a84f0874295802b071a4aa49fec11f044e419c1538e84a767172434086690c4a3b4410e85290af6112429d802b0a9e15542c78593072e57d400794772c4a24f449d8d4517ce5714341962a9da3172410e8449005619ec343868928be0e7c0238013098a156c265854f27fa4ecc2d08ed101ce423407f53fd8fee57ca9d9c21d0b9219ec2248687073e153c2ac92a90d1219bc295802b06e24ecc9d7857b0a76419c14f961b28254ece10e85c90cf61124343839f24574aa4265868928be2cdc12182412765437656c8f03a3de29ca2e4c5c90b3e3c0a63ac27104da19924b9c5a30b4a4b5c00745c9843a51644b98c750a760dc46658973043a17242a98b4528b2509c1b383630af614ec0158631070e3c0c2d185a5001e40ec3af92d70cca1f141369564a0772b5c5538ab915da2bec6a18a929e0708742e4855328ae25ce10e94590892542463a8f030056087429585c9168a509c4b9964716da0954115855328b215ec29d83870cce26144e58a0b15ae2bd45538b0315da2a4cade85f9188625046b68f2d1e9643742df4b6d861e2db24b9cf03043a17242a9855f168a516463a94270a56112401589729e0708742e48553168a509c2d185a50fe64ff40078751245525cea848013070e19fc333851f211a56c4023830f1812034ca7345c9a8b231d410e857b08920dc42e48579028e05247818b170b3e25cc81d53b3857628d2781c5c91e0616749fe859f284e591c10e844928b215e40a4852b0af600acb08859f05e6099413893b29e07087422494590b9215e40a4814718ea14ac29d802b06e225cc1cf867116022b8c6aa94eb18124efa4b9c631057629922e4c371043a14ec2c694590b9231d4a5a45c9843a11242aa80650b92172ca13962318ea14ec1b882850f2a1c7c4b98f030b2215ec58094130fa624ec5f383409e07516410e844912e60e7c34594272c46172c2e4855500ca0a143ca874d04e231d42c6852b00560dc483382f306123c0a4b9c21d0892155403294272c460a142e585c90f2a0e1c3a6871f18ea16442c6857b12e62c0aa2ccc75284e0d9c1b18371071a0e14a2c868f0d3215ec81d94ef16955166a2c821d0ab21314a13838d18ea0d8ca4294e52a4d521663a821d0ab25164a13838d0a9e4aa4265855b098a0e141b38363002a004c29d8371290a2d2c3a8908d0f4a0aa473e94db05f203e4ab58673142d536e14294db0cca09b412981ab16022bd45718341162a27b2a6dd33d0d2952161c69526a8b30874015852b2552419ca1bc29f14c931d6a138367043a14a41b88b13219a4ddc38f9647001e50dc63a5457a9b62992a1dce830f9131d62d2857b0a762c0c3e9893d1be231d2a1bd427043a14a41b39377219a003c2d28559166e4aa412082430432132c589871f0af614ec15d94339602572c4948bc50fa62c0aa13c21d0056047c2249427073a4e1eaf482a7270d50ae03b9524a84f14ac9549421844e58548334227854a085417b421d843a004c1b2836717d2089c298541194e645dc53653ffa8624eee88282b4a76329fc54a8aef15762b6455483ab0afe0a5497c4cd58a2a453a620c50d18812fa63e685371f8a1e941719104844f335410e836506ce08d45f48015002600ac1b89459044e55ec2d185a50b3e552c7509105001e017c9d893bb070a1a3433a81c7272a4fec5218a3505720a4ca158a4ca77755ec75080610b3e16942d1801906e20e7ca1385150f4e01143f492d71eda09ac3498e63286607da9d8c5a52af6004c8828365002a18c4af494850551089ea2c8cd5043a0d941b3823517d200ac11351cb819e26c2165d3fb27622bf2113d1cb05960d941b8822727761a349ff53bb80fa50429c8d39528ad089e1658365002a004c34186690ae614dc750805f044e0a449c851cb86ca004c1c6838527760e342869536859715ec1b896232c7a590cb23964528763bfc346867728724e54a8d962523ea472c5e492bd284224ec16582cd11f22e2ca1b56478b3a16840075643ac460d94009838d070a4eeaa7cc4fb29f158f623b8766a7770dc429b8fc52a963a84882936900be4eec73b8a34ac47163c2c9800ea8b3516410e83650a6e04447e28cd506ce08d45f4802b06e2588c2d1859f001e58f4b21868d0cee) (ReplayFast.packedGroup 6 0x282c5768aa715262ae456b8cc5075612242558d431fda15f45b24e4784b2577c10e84ef0aa60e1c5d8853b2742391cad0903a9c8f2ec410e84ef04b2577c318801506ca2d14009855f0b9214e408d807d274e391c59b82430f914e9e31886250452112469a931d25e200129d0c21d04b2577c1b284ef0abe172429c91d306c613d29cfc32d20d94e6e02380f489df0964aef836306ca2ec42e4821d0a7613bc93d8371270f2c045538a7d2b1e2ae2277c2592bbe0d942e4821d17620e1c1b1853b09de2c4c38f9293960251ec58144ef8a7256c4224813d0af2474c2778503145d09665d885c9043a1124015825925261a0400c87eb29021fc4a8a52938c4a47dea1b87a498ab2a742448a828b1730542eb94e484b344f431886251762172410e844906e2096434186811fe6011ca4083630a7204f408b80652a1a45142c58553061e05fc7c087a7290e454c5228a21149e29049cf90c28b1704f42bc92010b15234e14f82b28b1714eca878a4c84b344f410e8259168a154ca6f42598b920874224802b04b2019408881491d660bc415282a70a72508c210841f043e579a12cd4d31762087489e86250a760dc4a40950d296a00ac10e85c91762112402f857929020e5c89e86252a1a4ecc08b836318aa16dc29d84d70d2e2c0412c951b160509662b994b3126224a44878bc5160631b43ea929327363fbc3ea815708a211e423d87730ede162c12c86cd11a6270c410513d8cf6415262ac63122892ec62e4821d089214ec0158371098a156c26592a90ab2153c8fb8bb121921fbc38f9387208e41a489e95db00260d941c285390d26474c08d807f00fa05643b280f9166e0114121823f04820aec0fb81cf27422aec54a8aef15ca364c62a95cca743297452f8dd5299223b289ed1f70b9208742249387208e41a45d8802b0fde1c7c86485592552132c29d8371290a4e9c1f983850d1a4ea408c913d27f64e843d28613042a0bbc17c8a4d0f7e24bc6f293bf14854e86a6b82a505c60bb403c93a0a27b045c08c913d1cbe3ea29d4d24b20cd4e9e1b8900d22d614e46f693fb2a1e2aec54a8aef23ce2b929c3d1f70d060e34af4811f24570a9415389049f4306f415b4bb1a3ee172410e84491762411c834854f245615642ad853b06e23e8408f801306ca0d9c1c28539023601fcafa9395273a47d402a945e9f4347dc2e4821d08922ec482390690a9e48ac2ac853b00560dc47d09395274e504c118868d12764ea4b124fa1a5524e1c10c8b36976347dc10e854f2456156495484c50b92112429d802b0c4a18c43418681071a12a408f82e10ae64ecc08c852d022e50cc1e7939d275e11e403c8211054a4fe417781cf05f229145278fa10f72546c9d1892f2c062ec2a19d3ad054a57a29d7c573079e11e498f800d2352122c988951b002e247c49085f91e4d48ae8fb85c9043a112433d904720d21a1c344854f0ab24aa4265853b00560dc491593af290a50cc5275485939a0a7c120951ca867290c51e8a4d279e586c497857f126e2b4a915d1f7043a11249155421a7065082a13c7b912522f14442938305ae2a02986c74f0fda1e1c23c51f7a3ee08742e4802b284e153c2ac930ca84f00ac8fb85c921914e1e2ac92a905c21e8c30890670232526a170d50d043214b420f822720ce0b8417951f7843a13142e4844923ee4e1c82384eca7fb0844a8253ad807600dc27751f7843a15649c3854f2552132c29d8371275a0e149fe91f728254ff61b3836516262cdca86871f0486090415d93fca8430bfc54053fdab4250ca9d6c21d0ab24e1c95485c900560dc408f93ad2766046449282a5042a58229d9c539044e419c1539422a75b4aa410c906f0f461844a789066a70f0e349c3811ea0df4aa4362852d28413b463348675073d384633d8687073d254e12186c48b93172410e85290af611241b88ed112a6167c2ce8e1120de1a04346867522fe57d45278a49272a290c636893d1bca18643658a46a0df38444a9859f0b1a1724768821d0af6112429d839f0d06293c5248c6d128235b451c8d491481384610e8559098a17244a9859f0b1a3b44a0449538b9208742248e1112a62d143f887c9061e576c009801506ce4c7277fca8f15a62ba46a18aa29cc729ac5398a6d1a8629da4a9ce110b4a168c01585c900323b4410e852b0a52112429d837112a615e40a48e6322fe0e7c1ce868d0cea003c9bb8a43272a4fec30c88e916aa2f4c4988eff296252da77fca4327f64e5430c8b5512620bc414f95009cc70874224802b0b92384400c89530af205240a385a50b463b4429483710c4a18c433486830d0257a47f98013002a003c9bb94691cc6011c0a181470a763acc14f82711cfa1fa43d380f7148e287c53195e51429254e70885a3289e00ac2e480191da208742bd853b06e2254c77f86750cee555c9fd8a4320de3a4c523506f91d22d546b689310f6a521277fced11c22254c10e92a90996156c26285c90b4a168c01580190a5614a4224853b06e241bcaed8013002a0d9c1c2800f0f4a1a4cab782a9037a0aec73e908d05f2275477f506fa0ce0a7c3d1950d20de0e14925506fa0ce0a9c73e83710732003c10882f305f2423407c8effa7f64e545188a2720de1efa4a9c21d255200ac2e4852b2bd20e3408f8227054e254a708ced10b92087429584490a76)) (q (ReplayFast.packedGroup 6 0x4442e443b7876e01ea9d7cbe71c7d4ea62f483fd0bcd08c64c3823103894e9ea5f953aa743059c0a380b2a70f4dfc97649478e8e251a9bfc55129854c3673682f2a48f356427a50e9801e416c87451d7883e1d1435f506f8a9e1332762c4cd09aa03242924ded8e7a20fa6aac29f002204645ab80c31392155c0e189cc99cf419c9544bb1883a01ea5a9c41d001d2cf603191d6962708a427a49c98a7210fc8a1880598120bd413782248eff205c439462589da140c07345c9849a0c7a1fdc1c3228908c612682f2845318143038036843b03ec50b411f95da340c57a402b843a1124042811f0cd219d41cc80150026172476885592552156c33b916b201a19bc29d802b06e214e43d28101052608c408d807d07f6383c114828f149a4feca589495125e24a46f288850efe06ac12982f91d8a17cc52143fb810a047c33a8677043a1124768855b0cd240342e4853904620e64009811b00fa01fc8b587a50526040400a904720d2153c2ac866f0a760fec5898b370e3e080ca2c93a32756509ca10893b17ce1ed436e949087f719bc1fbc767289908c6042811f043a112476886690cea45ac3d2900d0b9214e41cc80150a9e156495484cb208e19dc337853b00560dc46f6940f290a535c17182ed27f651341ce82530e3e1d7413d941304621ed457b8ae50be65442118c92f12623794487963b28b5047e04285c9043a112429d802b06e208c470790c9023e15641fb839f27a2332a1fbc2310b9200ac04287eb023e08743e28559168a383c3f795510eba432492486310cd619b4014828f002a0e74673411f805602142e482311c1e432410e853b2a2600ac04285c90462383c3f795510eba194c8649249043a14ec1b883f7023e49ec1c694b487ef11244128539022e3e9a1cec00f022e14e2118c085043a08c42ac8449073a0e7c33889c8873b08741188553010a199ca2b4259952e2b6c7ef8afe846302142e4821d089214ec118904704b2047c00983650a7204f48e9811b02b22f741ce8b1316a61c7c1fb854f070a2c0c9c189411ada2a4c57d8ad72b4235221fbd407073e47141fb88050bd50e76224904706ca14e409e91d30026046c5ee853b073a153ca1a8b02873b0dc41cf86711995096610e85c900560fec954825906ca14b483393b30f460e7212cc3fb010a172410e8231255214ec1b885390232189412c83670c1a2492312ce95010913be6f288d887f708c410e8449010a172429d8371063645fc1cf8671238a15540328259aa1a4dfa118c5c9043a00ac312823125520e3408f82590a5a4ecc1cec21920dd096610e8231010a0e3408f86252552199c2e485392a1a04649bd95e884630214333866b0c4a172410e84490a760dc4a40839700260d8c29c813d0af208c48e9811b17ba4e1a118c0650a72543408b94b509da140c6e240858b9200ac11883fb167a08c41fd85c9176208742248259073e0e749e8868d1c220c6c29c855f168a0054009917f0a760dc4277811b00fe01f4afa808489df17245d8821d089209641cf83fb27a208c4346831b168a45fc29d83712a1a4e543d28293147628f4255947e87f72ec412c831b043a11241ce85c9046214e45a2855f002a004c1cf83fb07ee45fc823853b06e213bca728d55023601f4a84869119962cdc11f824111953556187950d1a1a332a277cbb104b20c6c10e8449073a172411885390abe004c1cf83f722fe411c29d837109de4f1408d807f1aaa57d46654d559762096418d821d08920e742e482310a72004c2af84ef023601f4823839f07ee4f145a2917f0a76355459b8243287535561ce801506e24e541148d5514ca001483c92f103564eda277cbb104b20c6c10e8449073a17241188539168a501c8bf904700560c3ca86811709de1a442b98479001e0a0c78244ef9762096418d821d08920e742e482310a72045c5a2830f073e501c823802b0d161f243bd93fd248d08c65d882590b9200ac277823100324712118c231176208742248259073e13bc3468e11073a004c8bf831b0b9214ec1b891c50a72155408d807f2bea504c526951b2ab20d02118cbb1043a112412c839f09de1a34708839d280e45fc18d90470b9214ec0158371238a14e42aa811700ca54342b98479001e08442b993fb272a504c118951b148a23b44858645039e09e413d95110ee22b82277cbb104b20874224839d00260e7c1fb94070636172429d8371238a14e42aa84ef261a046c0ac85eb0ff64422986c02b043a11245d88259073a17248e2904709de162c2aa8065063614e48bf853b06e2045ca868ccb261a1fec0078e478ea21fb2277c21d08922ec412c839d0b9247142aa831b0a72004c1cf83f7280e45fc29d837109de046c03f81590bd6391c74195f49c8f4f24a0944ef843a11245d8825922fe0c6c2e491c50aaa0194a8683712c1509662e4802b09de391c59e821d1c8e2ec412c95df0b9213bc2af83650a72112470886830026046c03e828f002a01fc5a286310c4a57d41149440a07715fc54c4e4789de0964aef83651762172410e84490056391c00c95149c8f087422485c917620964aef836509de384434180130c4a14ec29c813d023601fcafa8a4f149a52c4a8d9558998b04f429c44ef84b2577c1c3836306ca0d545d885c9043a14ec015837109de154c723927b20aa1fbc38f8afb130a) (ReplayFast.packedGroup 6 0x49c7c85669a55252d4298841b0ec21352082c1052ccf18448eb966700194c5600a860f2629599e3a394028b8f183c210836f0b8e3aeaac8c0630a9e2f645d49591286249b20d8c1b1042e094ab32c1bd0a665174054811500164adc10993490d81598e3078421131559865fa8a76acbf2fd4535565d97ea237ab2dc1410bd1596620d9146acaf106c0a38064a793251429f8926a4430a9c9e4922100155956920841b0d89594e307842123ae251c1ce5651a4aa0192ab3c1110a71490614f924100c948a67a895670e3e48a20f8c02b03e2579624e95e483e359440f89144ac9f0c24144964eaca30a7cb0191432c9e01949bf811105ea09bc91c8342ac9f08640de8252a9b70a7c8a194daac9b2bb457a87311416261478a87d31a8e047ab25c3a1023d4ca676489250c1e4ca2b24c119054e4f245f982f72c8b168410f800a9d9318441528ec8ac870a9c9e456398652435ab09c0b90b7953c68a394f09b7b580c6de8a0b1396261438f873d163220d409080650af23d44b0956358dce566458a8ce2ac574aa49765405842e5012a10c60f084250829f1d2a929d6032c9f1561ba9d60192b0ac6f70836126c1c78557089d4fa62998ba913c21354a9893e8ac23115432148a98a762d1425e85bf0b7a08ac454560ba0f21f32b04d01b1de1580e8a1829f2be70bc417781112bcd57c637b802b2bc945463749150933b183c4ce55e98b06161458c88350a8a0c1c3dc55e784320192af2c6f70836154422755df806600c432355db968a4bb2ae2c5531002352aad8c41b089d27a62a189e8a0df142c8374d4f86e2353c042518f8482463a86bcd1921ad56661be86e70c31563e79a81730b893c563e9893b11f22f9c49e8de51ef627b43b18cd7170a10d411c813508b63c544c74dcd98322f9c6e6556582b2556609b817ca24b153c892545b91f22f9c49b93fd17094ebe27b84cca5bb24ec96e93ae85870b0c5814623aab25592161c62329be4154161945b0c061bec31d8aed15f629f43938a4b0d0a06d40df8a9324c22d1420d8fbf0f8e0194405814502762c8c26a8533127a2a9c2bd858d18ce45c455c556583862d147df5559849a1bec30181bb20f2106c9305557968a1f32a93caf315a63c5c3b7552596462942a2dd0552a360b0c31194df15da2bec53e8a4b15ea0a5419686850bf22c8c5499473127a24ec49f8d45110e23e4487811f0c8a38347e683a507520754532945b0d922fb46ba86a30abe122420695b715ad516e0e08afb1416272c4c2863b253e025c40b88af08221a8c36892a305a60be4a2d551d98aa1dbaa8acb2314f52fbe2c985328587188c1618bed0622157c08890550df6292c3428f8110162fbcafe551391fa24fa311c623160554462a485471971542e301842128b22ea46efc539027a4212166cbe711f20b3471f462395da415457d87270c4629f458094df164624ec5f38a4b0d0a29940e08ddf0c0618ec36480089bbf2a4c53e8aed0e4e2c8c49f890f127623e45f38b0115ea566469c85f90d9a2b5c351840d1bbe56daa84c513161513660e0860309b218eaa82c62f0dfa44faa80c0c5057553ee2fd864288af115c22f890d1a8a340a1f6c4f507da13c2803d4b52552401aa75c0cb2869539e2a795be859b0c0418182cd085e3bc2a6fc62d0109536e72c82f4a9b315ec976462394ca0a7c16186230f49534ea8d87d496c7243c69c43358bf21c845b78d6123ba24bc4988929095a12bc6a2890f178a33b422b87d5066a2d8aa64d50b1279530e3ea94b7864e2c0aa5ad2a90a655256a3d8a94a92710948bc547f86de01e2a3dca830a7e2a22a2fd49316ad3e9e5d88fa6a7434edc17b4bb197622c9282ec5a324593d8e54a83ab15750b0e01593a10586180c31d940f1ec64174a2c82e1168a3efc1888065083645e4afc42e18c060934a7182e11f7d4176301867f0ef6261c3604f63a9b21f1a161cb0320aa4e84a8d905d0bde1e8c5768afb15ea4a7c08c8a4b0d0a2a4c16193850a762d14187906713e20c8410187d51ec624ec2bd88f90a72103435542c38aa62d5c2bd858d0586349a82ed0552a364e84015863b15da2bd42fc8a4b0d0a06d40df8a93168a1f1c9c287cd0622019482e892516ae4cac2bd858d2be14176a1384170ba24172a2dc7cd1f02154c4054c01978a30049d290e129f527c615389f0a81f312c0e18b44a74300ac82a940f0c06517c9d090cd2bea106c2978421124a0a9ca3d945b22860bc2a3dd3f302d64dcaa2fc603054a451c11094570836107c36081b900ca1da408893f319914e86a2c93a11249516e86695f5084214a420d96352c714e86153811927922d5c29c94e327e6106c20f80652742002aa2cc42106de1afc23a95f4a8af451c11081a9083e1b04a20c2750ed1503ea078b02979f2f3c3ea5435a55213524e4c29f023227245ab542187720dbaa07d05514961a14a079421286950ee5d584d2a86b1e8ca8d8afb16022bd494f93c916ae0c8429d8e310fa9503e525868520aa5084a075433a7fa1a8aa10c57b2c4a24f449f8d45121e2bb45498afb16022bd464e8d391572163456b540f94961a1482a802b281e18ec0da942116ae2494a13c5330a62044420b8064a8434aa49bf9474a81f292c01581bf0c754ff629d840d0a614f2608c8b5720ce0bc429c92a926fe052421f8578a76f))) (q (q (ReplayFast.packedGroup 6 0x37946a28ba11d26047c67681870dae0e947c4c1af1982218c7c4888a9e433c8453e4f2b8586292c3458105013a3b7c2998111182e369276fcaa715ea2a4c5718aed1396261429d8b45045652dc1bd90e1277224f46f88d45097633b43e8c187198106c64f5837b1f2d04ae81b8cc6813b0414525868b058602745718a9303621f4453e812b14ca1bd4015960b224e1e1cad8412b8ab204ac55347d18dea00ac78a87d10dea3c5496741b194961a2c54982c315c6027408286f51dbe2a9c0d88a7d025614c420d960b14c904ae1bd8a0b130a1a6c3d9876d0a762d142a9822b15ae3a4449e893b128237c47208d6d09863cb42df812b1e5506c60d895da9e2b2d14294852b0dd920e68bc89448fa3106c22787870f8d1bb618782192a1a1e8c17a409d820a0274ae2938c813b0b0c5718aed020a15ec37a8a4b0d1602745d485330a62106c6ac8d4b0ef654c4b338925015a13d204ec68b152615ec76f8aa706f6282c4e589850a762d142a9822b15ae160c2c281b114fa027419681278be21f5449e893b1bca37c46a288870c3a049c25d409d8af62d1476f8aa70d162a4c2a98ad70b0a160c115855d0a7617c41bd8a0b13961bd434d87b30eda1c7c3e8873d1ea220e4410885d10a6240c78a88891bca37c430c84c309761bb404e804f00393c5653281b114fa41e49ad81bd25e2080c109829505b20b4408082fd17e614e408393730842025c03b41b185121bd4b29830f03613b7e37a802b0ab214cc29887cd17521f1c26a841b0ef61d84a98830f2861152e542857f15110b1611d8f2a82af023404485c4820b0b0c0ab810515c65934580425f92c2279c54787310fa63c54a37410584be29f4525815716022bb41618ae30be204141628e91127a37946a28d4f14ca13544f080cb2a96171c20d80651c9e249410b8611054248a2162ca7d0a7647ba12fd3af14961a2c5808aed05862b8c2f88105058a24f449d8de51a8a2f9c6a7854b234a097c6f6cec514c9097e0828aed05862b8c2f882c5127a35146f28d4f0a96097cb2489251dbe4ca212fca4b0586041458082c512762f9c5768ae30be224f46a28de51a9e152c8d2825f0e8a1d1c9b9816b12b5097e52582c3020a2c04162893b17ce2bb457185f1127a35146f28d4f0a9646946f6892522f2106c12f8a64a34b14ec95487b90df20a2417c81b0858b4ebc082815714961a2c16187d30fae1c7c190932902320a9cb21964920ce3a2c954945f058a05a48d2852509994ca67649329124a1be47278421255241ca9d7ca4b0d162a4c57682c3020a3e4455c83ab02ae2b8c2f88c4314162614999893d18ce35146188ffd16ca138a999d4b70fad4b963cd918b96ca191a86bce9114a13e462a795b7201a117a76fccc90eee045cb334ded8c2208845c682a51d7a1b0420f805f0d9258ac5cf85a1035630849fc454b8842171c088855b0a6d117e2a793ae810f023404389ef07560f7a162c085201a41cc727425fabca4aa4b01924100ca0baca7594db010904160ab82c314962bb45718a6516022a9c12f8a7d1dbe2a9c2f88a7d0d162a4c1bd8c1917ce18643648e91127a319c8b88ab92c1a1634162810484bf2c043458a9304be231449d87d30fae1c7c19096030dee4ca48b896491571097eaf2868b152617c4621837b18322f1c5f38ba12b3218640d5823b04be24f463391711572117c56b853f0f72130c17c918a88bf16349c3425f9416272c4c287d30fae1cf486b41f1893a57c20abc2c314961a2c5718a9303e22bd40ab8aa715da1cc4580854b1276530a0abcaed15ea1cc45718b010da6282c4e5837b00ea47fc9e3876323ce117c0ab88e110362e9412f8cec83e307c45324c3f817a4cca0f8c1f10af6292c34582c3187e4aa45d485312a46106cb0d4c3f949615ec0f88c3f05861be4ac8802b2b4236f699d8a2e987f5794b1541f194ca07c453e8aa71602292c3458a9305862b8c5768a0b139626142bd886915ae36f452582c3130a272c5058aed15c61a2c5498b01154e07c453e886915ae15ec61f8105a62a0412434c37b0be258d429f80750dd23e446f6892f125237946f88d45110a21a27c8c37b0be224f449d8de51be235144438869974221a425d410580564dfc0824c3f83e22c042bd8a4b0d16017c61f95a1167a14cc29891d3248d30fe1158a7d14961a2c54982c315c62a9c1bd8aed0be2282c4e589850af60b1449789291bca37c46a2888508fa2e8443484bb108a152414d906090d333042568187031237543e8846325ca054c09342c5845629f43458a93154e0dec5058985058a2ea4b3280091a322494373883b030a3d44434871f035e30fc59141f183e229926dec7810f061be47c88e4e83e32a9c5808a4b0d162a4c1618ae315da15ecaf281f10d9201d49c38ad683e30a7c525868b15260b0c5718aa706f62c0457685f10af607c456b96350a7e01d43748dbd127a24ec6f28df117ce2e8426187b9035656caaf2c6f92c9d37b62c185852036582465c8ded0fa906c610c89f103622492082d5e500ca0414aca89249b7b15ecb2981f115ae160c2c28dbd083653c6a78853891a70c240de88d2a0271ba4809454b97ce306425a857b0da6516c88e87310e6e27fc4df854b151959ae03d84249f234dfc2f481370a65049e3cf84af1982061c0c48dd50fa21cf416c82d11072) (ReplayFast.packedGroup 6 0xff446288ed14961a2c54983ab18620afc27143fdacf22d2c13782690b461d0c5808aed15c617c460c8be71a9e00245fa86c90a764c8c1fe8fb483d759e457a874315da2b8c2f8878100564fa447687870b4a167c3f18b4b2cce07ac34a96150f1253ac9f185c72ade01e429489e08f131e042d2966700560c640e4969f046a5a820f5cab90f121e043458a93075630c40e7827904264aa498a81ea8f0f59e457a963115ea1e04b3c802b0f0e1d0cb4d8a4b15ea3fdc9548f51124a29940de82a32b1136f66de8a64a7d31e0401587870e8629f45808be717ea14ec11a95b127d25a742d287e31696599c52581eb8f0e1e0401595b10d163b1418c81eaad3b08d401587432d394fa62cf93e914c949a6a2d871f0fd912de1d7926883172f9c60c8cd70da627b43b1911d0315021e4ff808713cd062e21a8239026a3eac25b818aad8f2a64557928b15755aae006800f122d34369628b450e1a0c3c68654e18b3e5384b55445d926e1d8c66b86d313da008421a82f9026a08e41778cb9040622ac352845d0d515ad6b5a8a8a99cf14ac673518b8e66462ab62c01308495b0e5ab96c1967a2722b5fc4d513620adc0db92a8ad7b3b7c94156bba76a2bdab5cc5912d6f154c6c054e1ad0e0fb482e90c90ea25382b5acadd153e45c455853c79a161c2c9e356b394ee29bc53593d3195d5ac65508a991b262a0ab57c013002a0db469a56adaa3e003c68756ab8b3e5a1c82e90c90ea25a9487456a98b223054b4396a529e641743a884ff21d15a9e0048a74ad4b167c0b381632d4614e2669c4ab19a53a5e1a095a525e63a5c9da56a387da491ab4cc3371d9201e2a1ed43d25e10ff61fe84cca5e35a6429941eb80f207ac03280c109a907ae3c492f1042607aab4dcba90a6656c4b4d565d8016003cb2e56a1ac2a01e49788065021e0304267814b0a260602978c21325e15a7e2d285a3255214a4ab794c4ad3b14ccb4dd5312d3350c426a569784325a42b4ad6930b46128292ec06100c64972b49c7430fcd08d630784210469378e08c8de313e15a4636087a305ed5a3e6e790c8a9d7017ca7553e3a7c60192b2ed65d1259597e54a94952cbd5a3607f81f305755a2e2df967cad130024ad256878b3e1f9a92ed25d00c95a1655d95d517ea29bab41c5a524715a0619c93f7001e002c4a2567f81c200da92ec41b24b959f65fa8a72a5731f8c95c8538acf7031c8c25679813a2c0ab3bc5590f961f1c186907908961104161d54b09a902761618ae3013a2992b3acb290abe2d0c3e556738a660fb40569104ace308644f8566f8aba4b343e4566d8d9658946d78d71127a073c13d8de5127207dab32c26d033e079ab25cb65185d58261d78b64ab8f046403d55c38aba1f1aa73c42100f1518e126824903ed4f1620d92cc9bf72ca43e643e78e06252414192850d8a11c43b4409d945e0b0c04e868f0d2201045768afb0e4e17c4b0493c515ea1b2c1f39463061a29f4591893d127e37946a2890f1bf5518e57d8af50d96010457685f10f961f344058d9729ce146455395c3157212acae382b3296e0a4ca3155c795da17c40d581bd0c360194470849908962e94b258402ab8756dc2c684411bfa4fb438b43e7813a0b0c348868f2c124f1457a8aed0ab215745a28553154e0f9c83c81bd271a2ae415984ab05263bea9e2d2571016396c9e24e598222396492054cf837a533aac6cb232b1a570a9e2c553165200ac9e287cc9cb71464062817b1cb54f162a9912720f21f0c24c95b087cf582404e880b24ae0b0c34786910082141cb36855d168a157cb3281bd06e20f9c18d91452b8e4f12b36d2571b021f1c3e585a11b2e0c3483c817f16e6552c07f56658a0e01042ae8b4520f206f415987a305460a84a5e83b70772596e2528402a4af495c8935659837a0192b27c98b2c5530fe08c82a7187d59367fd92a883172f9c3db8d1911160c1441b818b10ce06bab1ac2c115a9586e02992ecac1b08840d45609813a0b0ca0a55fd95fa3ccc53f4dfd9bfa52f2af8ca1b1e6628b2ae2ca1b17ea28c2ad9caa505822aa2ac8cab705822aea7dac7951f6a1b0aa76c73316c94d562ce85a126a9536e289914ea69f32e4797934f101d530e37b9658a8df071c0ce81992ca94f1e3e587810f99085610a81b725e1027604e8b02a7730a94a7653af9c9e599a9aad667263e248c914c21f13e1469615282f49f2f1e0cb2d8c169f2309bc1784f898056113a790ca930a9e2b8c57685f10a623e442068ab90d464d7c62f4da5816a345a653c21105dd22f62ac8ca71a961f1c60b88bd02764d52245cc191a9d047e007848a820b393c3a38ed2813b0b0c525868b020a02749ca8aed15262bd4398811f0ab236942bd8e0b127a351462e8ab90b423c847c4808526b21e044489105194d3e262668f2b89fa28ba790c55922521e0401587cd1896133426a831109fa033476fcd3d2c313696082811f0ab2027457a8aed14961a2c16185330a623604080900d0f021f3417c8da514fa4b047904da58ab214cc26a84cd18963f0c27e95fc823f027457a8aed14961a2c54982c315c6272c4c29395020a2a9c1bd8edf1e5615ec7058daf127a24ec6f28d4517423a4c08f81870d921b5c1d28da51f1229f2795c2c314961a2c04e8a9315c62a9c1bd8af515da272c4c293951e5629f4790893d1276)) (q (ReplayFast.packedGroup 6 0xb444228189041a0d6c051877e9e9b3d3455c570b84fa1cac6e557098e2206e431d5707968a1f040e1863aad471a14b3c85311ab214ccb5194e523a6149c077813b03ee18bc3e6570588e210925fecbfd0f9954ce00a953316a551a65f687cd0c76093418b4d35802a181469a4d0facf237d4b7c8d0f0a6614c4a1896a323a602b49ed8061027608a421287cd0f4a005431794689a1f59e4b7c8df50aba157cb82869727b6343ab82c7e70f8a2d140df96e4ae0715649785701a4fa343ab7fc3ed23a602b4030928307721092b7ecab30e422adab7dca6d27a612f2b72cb450fce37d4b7c87c12dc9374e6cb87cc9a1f0fb468785071ba6039ab7cd6a51be95bde03f8013083a046c29c56f59f7e14ccb79c24d02760192b78c3172ddf04ec29956ed8aa61fd46c056eb883614c2b68d4a10d6e5b42072c3ed2dd6039482d56eba84200dc1f656e794ba17c452f514da4ae59e45a287c10f8a06f40158f512dce01fc8a6899d00ee5ba615182b2adcf06f43f796e5aa320ceab71d25727a250841f68df51d0e476c01b82a3015a1e9429985390d662d143e281bd2a315b862ac8533287a2ea4298810b08362ca4a9856dfa7961092b6ec47508e20dbc03d56db80fe01f43b256d984a20ae2b6bc92f00115b562a78866ad97421435785552d955b3637f96ccada758cc9bf8530ada314e4aa3955ead9f175c60d4e678eb2399ab66d37f249a14c2b65c10b0a6949f623a927cad930ee494156a9815a374c29c843f0a65258eb3c94df25e2155c2ad86852d521e946e485391ab21094b5194e50026258ab54c6051402109493d56a18f4a52840cd8077038a045459e8532ad3f2ea4b4ecb3d1bbd5a6e1208b369bbf10845d48ddf262959a6b349695837e3d1ab47c0852d1d189e3d1862705655a4e68294952baa575c64e96ba83d7180c0f55581a806560403c568f902259e2111c6030102107cb1986c7044606943d24ea38bf23a8ab27c55b255242147a382410d8158ce20f898aa86750cc3da5593ab261faab18c41f137956661d89608ab2709dcb5283ed170249f482d4243967e090c18e558982ba059c07e556f8dba0022a8fc7b50f720bfc8ea50a1801600348508916a2fb2bac56e95d722f919469ea8650969f106c5a74d0f87da53948e983b91a1d541e5f388f90f6e34743518721001229ea669ca7f1552334c55d54f1a862133a82ac44d0a61021682a8084917b1fcc45e54ed8672590c03b53e98e121c5408894b4a7c7180c8eb525d8c061d0c379925d2d2a564a9e3caa129aa59829a7c159026e547a994c15928614aae0e192a91d8949a620a8064a2cb10fc29c50c98e861bcc34a48678a6613540b194308d2b180c9f981eb8d82440c31d4085acf207ac6868084842b2d14386912a810b59e40f582151696432419b859f0b2215ec5808aed15c6299414f869510ce0214225871b2286329a34acad715722a9c29f8d2f0d294326864878119c9432610f8751066e251cb4786c29f772d2c3a88337265258cc1538ce6842b59e410a90c888bb30645f388f908b9219e57a8b0103d62b8c4338a651d8a3c86a848a2e842b59e40f5833706724dcc10a905c998b107c1fe8cc5164d22a60db82b28f13107cb274215acf207ac19b833926e62c045768ae30f021fec56b8215154e1e2457a86d300ea1a5210ad67903d62c04571833706724dcc3c0878915ea219c5ab85330a622ec408882df082a019410a8a6490cf14ec2ab8937125e379453289ed035645123c4c41f2ca653c20f5d67903d61fcca708ab914fa2bb457185f110ce1e248778b4a8f131fcc45e8aa7095645943c44867acf207ac3f994e1157222f455384ab14fa2bb457185f1141626143b6829510ce15ec2c88b4b0fca2b5c6de8af5108a245441688d911c222e41d583b119ba299445493c69b7b09bc95585291a95219eb3c87f31b022d149ad8a648f0f1fccb4943fd9c9e475a0f5cb0114fa2bb457185f12cf207ac2c887fb2d522ae41fe8aa709561e1c3f687890e8623b49348af48f0f0bfc1908295108a22244978f5e8ef714ec29943fdacf207ac3fd859116022b8c2a78bd9224a5a4c2988af5201a1b4c790871f0fda058c97841eb95ae29f458082ff15da2b8c2f8967903d62a9c29f87b912520ff4a70878687fb2c0455385f114fa0bfc56b853f0f7224a43bd83fd1bea1e1e6698ab887fb2c045538a7d05fe2b5c50589cb130a0c8434a822f8be214fc3dc892f1bca566449488851be20dec5d080750976130c374879f095a0b4c168812503124d3a0f5ca7d16020bfc5768ae30be259e40f58cf919ae24bc4948c671a8a221411794e115720ff43c387898fda1c7c62e8695aa0e2a4a1feca4b1a8a37941fe422f83d62c045718a7d05fe335c4978de513da24a44428aed0be259e434a822e8f0f15ec5258ab9141626143458a930756317c1b98c3129da138a117c77b1bea2ae453e8b0105fe272c4c28323052a211416884b1096608bc10492308d2b07ac5808ae314fa0bfc66b892f1bca24a44428d4519f20dc45768dbd14960ff655c8b0113da0dc43458a930756317c1bc8c310e6a1ccc6f6832114fa2c0417f8a0b13962614954822b052a0b4c91a8867254507ae53e967915ea1d0c0f5969307fa1fa22e3c2ff17ce221c00482d10d923eea1fed6790af6538455c8ae315da) (q (ReplayFast.packedGroup 6 0x71c5e19260ad1f5a8c27856699d0e471427a9487133a23fc2998bab08362cf42bc81491ced58b6167867b2b371a24521425b859e1a2452282cf0d12096c5264fbdaa521cc49c1425b9f7a0b3c344825b149d431e62e945b11d9313e5cc969520d1096e1678689148e0b3c343825b0cf61a246278a43272a431c12f86d30e62481cacd425f8a96097aacdca6f18ba23c449f959aa18f41a41d08a470da61cc468188c711da0dc45f390c72261313e12d82cf0cf61a1c6278add15a22ba45508a8d15de1b4c1bd95c1a5162c547494c4f859e096c3448a4d059e19ec7de8687282e4ca49ca86891d2e24bc4948de51a8a2f1462795df2cd258b454795c121c158b6b168a79140634745699503045d59a656f952b21c158b61bd86d30ec62d544988ce314814efe2bf8d2e869b2f1c1a68d2ca6532aa45368aa3153e2aac8ff86d3240d3a661bd93be9883004c073425b9f7a0b3c344867b0d0e5b3c6208a3d1d32096a620c54f17b21434620932909a13a669ca968f149e58b451c952118ba23b44788c191d325b44255837b2cd220f2b68c32d14d90d361a684bead9f140460d96a389da5a566ac88fead1f4e54527962d147223bc62e5669852a29d2ae1cabd0e622ad274fd39518ba23b44788c19127e1f54a57837b1d3d4f0e91e8a68a4f32a3c3988a96a4734f0c57351ff95461cc45554fbd859e1a2433d86870fee1faca70905d0fce1c7c3a8877700563ef4433853b0aae156cb5681630a72103491c91ff147948e653b8add15d22bbc3698b8517072e0c00451ffa72a29346c1892f0681360e6a28d829fff2e145214fbd859e1fdc3f394e10cf61c7c9ca86890d0e28f412d8fbd052a28da12dd39514ee2ba412d8aee9f7b412c79ac83d11e2360e62e8a389a1f0eac36991fe814b0a542f884ab107a1e842dc88f106fa0dd432186451c1a0ec40ea8b65014a2c625b3c5591b01258e3f38d830fd51a3e38795c288bf2d9c9b9435badaa1fb21a6c1330a99096e56e8aa115662a34369837b04b50b3eb3c8085069a0d6c57d8a7d29be2bd43478a4b0d0a2a4c1678d0f08be5a3cb6d927d12c5343e57d8af516021b3457687210bf251d468787e7182a360e93e91b89a1f29f4004893111fa1a8c20695b711fe5b3a167cb010d9a2bb439085f91572317c1d588ed1a8a2f9c47c890d0d461a9469c840d15ae0b3c2a78530859f2c0455384ab1c7e0b3c8e148ff8a6249e429c468f86b62bd41a694df010a2becb3c96ed15ae292c3428a930d1e5b6cb818aa70d6649f43b291b91eda09c413587eb2d462d143e287c1037e094a359c48915da1c842fc8a0b1396261455c8c5f075612ac4798d451b6e2eec6b6890d0b0215f41ef87731f9a08dc800827d1f7a1712347d679010a0d6cb768ad715f60d345258685152612245768af50e42537c50589cb130a343c55c8c5f075623cc6a28bbb1ada24341ef87731f9a08dc800827d1f3617142e1853b0b022c6479a8a651d8a2a9a1adc34d29be180c1ad86fb0c76188c532435b869a537cb3c835b0eb21d6c9b9868f175214cc29881150216106c492806503723d1a347d679069a537c580835b0eb21d6c9b986b30e3e2bb447f8a4b157214ec53e82ff0f7224a4442892f1a8a180c342868f15261bf420d8c5d0a721b143ce8ffe91ff0d3404296792d4a1fac406858b0bae306c0b08a4b0a721a146ac46b3acd2292a1adcb01069a180c53e967906b62ea459385330a62040420d91090d9248e21adc34d29be292cb348b010c0602145a7835b0d1f2a9c55c853b14fa0bfc3dc892f1be2180c3428d17016a29940e096950c764dfc03280530a3e050cb468a2e86b7180cb3c87e72df220349bf86ff2c6655849b9434d810a0d6c57d8a7d15c62bd4365834d2db62bb42f8868f0d6614cc298943d081a11c45538ea311f65bfc430c2951e991aceb3c808506b62bec53e8d8315c62bd4365834d2db61c7c57685f10d1e14ec2ac8b450aba157c553822b2e025b821adc35b069a59e43ad875926e62bb457185f1010a1a3c53e8a6524ae3a1c3488559168a1f0455396d100561084a108b37052a0c8c29c8f4d0406040444482d88d232ea4aaf8532869b021453e8afb0d660c8c5718af50d962bb439086910a6614c4080840d1d4623fc47c886112161dc414a834d05a51a46b3c808515f629f434886b31b062b8c57a86cb15da1c842f8853b0ab22d145328aa704560c4c0de96e52dc30a5455c8ccb1e9a12ac1be88fb121a24548e18ea317161dbc4708455131e08244358b9eace74f6c6fa514d91ee24226c1cae315ea1b2c57687210be22c0400482ff1b9624bc498956b1b0609fc6f2890f11fa0824603876f1d4610c4229898f10d722c443581ae8d6759e48a6853108360d6c2998b27175202143488d810d6648e459487c3021e24945328139054206cc15c5239aa6256049b946b394fa59e4042835b06460a5408096e1154e2bb457185f10d1e1acc3f792390f9a0be4b398f4d11120b4a8a6c35b010a2994b3c868f0d225b8c8a6570f852a477ab86c0092e1724bc997c29510890d6e571808515f62c0436e8a7d06b614cc0809108a3bf14fc8ef5109852a0bfc0048323265d0d6e571808515f62c0436e853b0f6a44244978929110a2c045718aed15f637946038a7d0d3617c417f970b1396261414a832305a6) (ReplayFast.packedGroup 6 0x153c28684cc84470b3c1a68683044629324b1c13d1b910cd63418a4c84470cd4167834d0d02096c11189632ab63cd24b1c2cf2d1e1e9c4b14f35859e1a0c340825b20711a5655193d11505088e19a82cf069a1a04a6f860304465b3c00c87f90fce1d6c3ac83d1133a532a111c34d0c060cd4167868104465a3cb4f87a50a124d34a508ca11781088e19a825b069a088c3ac875b0e3e0b3ca6f868314921a0451d8a37148228e41e8899d0c06122429f8d7f0d9218ec0dd82950d2a24bc6f88ddd18ce35140438a3d075612ac6a18f350afa17ec5fb84e116ca192234ad6a12cb9088e30182cf0d02537c3f782230d2a0f44a82899d05460a849efc079299540e60238a49207228e4b8893d1953a4f7c54c5039951e2a8c55a8d1d2d762b4c25583ab29163c5c49789331be2319c6b68d1709c2171405a80d702de03d45154335859e0d343418a4d20724f44167834d0d061a0412d8a4f2a360cd490083a11492291c5ea88f1127e56aa19aca49282225844f38a8314d62a3ca3d86cd052a0cd2a08d51b1492589ca0886cd2a365b7cb88d17714815b7e62a8d74ac4f29e4b5d93bca0ff41fc3215039859e0d343418a4d27a20b3c1a686830d02096c5278a39146e546c5249627147a291c2fc8c9d11da23c45f388f9127e38fc81c86a4ad4b255467155cda57a2ad43cd9250a7a30b3c1a6868327a22932a85c6032d1e542ca5087a50a124d3465084f4a7a30b3c12d834d0d06293c167868329be07ac52486c90d0647d451b51a1854246820bdc51b018a05ec9b151f58e4e481a0f5c6030c7651640e181bb24c2107c0f58d9900f107ae3b481eaa04335146338a9d153215fc8104f0d94f62adc9ea8a9115aa0cb4635434d82aa0d3455491f5059e1a3454a8ae50be2096c57e8dfd160a1c9c4e7898914fe5b3c56c82951e1947d6526834d82aa37f412d95f7069a2b845738727059e290c3468dfd15ce5b3c97993bc9bfb0b3c12d8dfd0d1a4556b4787a70fd6258c3f396a5237a09dc8744dfd859e096c349850507da13b46fe88ff077a0ee43d291550c225b7c73c5155975626c235ed489058256cc548807515a90d3616797110d1a096c0aa96cf2d1e142451682c122aa2aac148c37b152d039634982cf0a0a13b41dc83bd1bfa0fb49e88e870f4a23fc07281e317561adc35e833d04f20a4412382490571055612d82cf2b9a16dc0aa8989141e2bf45728aa9157647d43fc87e70e3e0d328facae504b62bf450789890b6e0b3c5828727069b0b3454a868d14990b36255837b1b26479c47686e10dbe0d320aad5cd04b60b3c0aa93952e2657dc8fa897513762b844fd8a9f15be2ac457392390956290c3468a8b279a0eac476826123860b346b45713859e556e00c87f9287f1f9c9ed91b8a3eb055412d82cf2e221a34a0c82c12b662a441bd91f4a8332aac54b837b287d0556ae682cf02aa2a7ca0c8b9d144d506655884ab04b62b841678ae70e4e290c3468a8b075655dc49e8c671a8a138415f8648938b1c9c53a89fb137625d4a9582ff240e2c8c9de8d690dca1b8c49e893b0a9235144438cb90c9227141684155ab9a0b3c12d97130d1a055400c87f9173a1f9c38f875b0676053451686dd091a2cb453791e914d52cb636e8b2d12c2269c4f38a85014a0bfc6e5c27f1b952cb636e9418891b1b74536955b2d61055616797130d1a17c4ae685b704b657dcb8c8ab715fe271c5038aa527aa2a449cc837b1f16194414a88c511da24ec2dc93651b260554373848d0e7a2cb2b8cc6dd05822aaca0c8a96a7df0dec9f7571788365c562a88530ae27573412d82cf0d26145cb8880190ff21f9c38f875b067605749d485eb0a7611ec52486dd1afd5c4612d9710abef57dc5405711949e5b8e1608a48ab9b096c16796e315ca2aa4588868d2e212c4656c8abb095617c457e8a0f139e262454a837b075612248dd95cd117615f42c088a3114230645d28ba10c32364c11d8b10ae232934b71c25b059e5b8c346970114da29ac53a837b17915c06b808a8b15c22a7c56792f315620eac2558489292224bc4998df11bba319c6b684bd07be13842e280b5007a035c0b780f5144d5aae00596aaae0317c4b7c8deb09564894b7fc6dd2e195be655b8aaf150a2a64b72c6dd00e95066a0c8cb6a44b2a44682837b244a547a6f5ca9d154a2a0c24486dd0756002449789311bca37746a2890f180e0f7c6188cf1035600f46f556e3946e290c12d8a3b14921b74004892f147a17c4b6ac4ab265d57deafb8a7aad2b5a545458ae1153e2b3c97993811a862ac2b4ac7cf2b2256cc160954f15224e8c6974e3195c22b7c56792f3156238c468053bfa77e1f3cac895b3058226045038ad527465a5212dc2cf0d12096c522431d9a5a30dcb30425b859e096c638831d2d471a24527431d863a0b3c3448a4c863b0b3c343831d189e1a2433d8687008e28d450b90b181921454858431d859e1a2418e88031736285a61ec37b056a0acc05a81ab187958b60cb8038a77f4bcc825d38123dd0c7616786872c5a0c749df86892dc20cb452082ff2daa412cb5156e1a8f6152c8f756d585fe0c9463596a392d227bc4d7822f153131ae1d58c6aa77f29bc5368a6b14e656949df569582623a42b34d04b14790c76167867b04b61a243438a351d0e59a46ac85390a6204f459e8e4f063a))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc8dd43edab62582a1acce2f1b25039616780a302a21a4c0728a4906b20fb428288ff09da0da4236842500c21574ad74301849e3fec18082b281cb0b3c051815101ca29241acca3704b7293c52196690e4e2c8c2f88eec82a31ff49ad8b4525bd04d638587ca81470b3c0518de70146297c051825b059e04d40a88a450d1a50441ac8f3f0f4e2c2c514435984b604d40a882cf01462914346941106b105460518a5f07e60b3c051813529be0d345688f1304b62bbc5788a7715d60544574951b2b7105461f994df026a53ac12d815087e7096c0518135059e0fcc5688c4f14bd0fce2a7850d069a0fcc806802b089657aca974c4f81462bbc12d8aeb15ba1b745788135059e41bc3468fa1151a2ba4a8d848928b640ba09ac0a314be0b3c0518de702690c0605580ce826b0b3c09a80a304b62bac56e8dfd156641bc3468a8d06022e74514430195422bbcaeb8070826b028c52f80a3059e379c16780a314ee096c5758af115de313c574951b0d9a2a844ff89bf12f22b749ca906f0d1a2a34a2d837b121624ec67c80551f9a1dbc09a830108fe3bc43ea506f81462912627c0a3059e313c6f3c6831489313e62780a3059e29143468de72d9e2aca6f3c0a315422b74167825b14ee2bbc522868d151a0dec57586dd052a2bc44ff89bf12f212ac2dc82610bea17dc903910923e200243978153125e210c6f88817013612fa627c0a314ee2bc4196825b059e2b44aeb8c4f29be1a04789950b1566308c9fa4c4f81462b4453b8af1065a096c5778aa115d60b3c56e917d125e24a46f28df1178a4fd4072868d151a0dec8bd48eb94c6296c52993dd11d629820aad1c315ed028e05182cf27ce055212fd5a707bd055616780a32b5a0b3c0aa8c4f01460b3cad6825e87e7153c83783f300ba2f640ac943c84bf028c53380a314ba4afc167815504b61a4c0518a5714a21b7412f8009125e379460381ab1262243c6a28ddd0dba17c452d8a53091233c41d583df04f6191c01e8de6a57f028c12d8a62a2ab040495f425f8a9e0d34a1e900d1f890556051825b059e097c0aa95ad207345541674deb8016245a4e2cdeb14d9097e16790390d1a50fc12f46bd8d7a522468282cb05824bca12fc0a304b60b3c65d825f0b6e2714a3d558586f616e265dc5330a623564a4349c5abee298cb8c8a9f15162b9c55884ab0756364413085891389097e12f8cbb292a3414b4a92f315565b9456d54f7956e2a945708ca915215066a0c8ae6a9970ef41dc842511fd2d8e4c48a0f15fa2b9454a8abb2aee0b3235ed3fb29120b2c3da86bd12622b845458acf16c62b7aa1fc53b0146096c16790390d1a532c2db96cf29ee50fcabbcafd0e4e2c12ab4d5f72e3228b2ab1cae10e4e2b9a465c949119553dea7b95f72b9624a45e293d116465c6457f555b8a3603e4a84c5dd0f59541e29c898b0162046ca82c07f2ac553de4c48a0f15fa2b945548a95059a2aeaa65c2cf0d1a14ec051825b04be5a3c284943f1461522e30888ff09ea280423a9568a8f726245078afd15ca2aa454a8b0515761c9c166543fab964af649792319bca47468e88a5c9deb113438e425f84be32ee5728b111551097eb4a8aff15562b9c54b80711579088e1608a4281470b3c11180a329be48c465d82232552028ca6f82cf03863d1c2ab8681189e16bca75868304b6097c06192bd0c0a5bdc31d83d10d923bd42068a49148e17e4751872111f6360e6c18a3ca463096c051822329be53ac1678681189e0544341834d14923cd42d7923113c2135429892f1081a01dc30287a5055e18ec5279383148e1b2449d88f91d4548c616782230146096ca6f834d2552097c26394088b5f181c2d7425f83864d247fd863a82a3537c84281ea8147088c167825b02a21a3412f9411014632ee26688670f4e1faa051c25b0446054412f82cf0d1a50441ac93fb197653ac6fe853b0aae4aa41158f3f0f4e2c2c02290c7257a0d54b7b83d1287e1e8c149836f081a289c0518afd15ee52ac9af8ea281474e543da91dd2a0e24bc49494f711da379444280212b0a577c5cf82ff0646442416880a3031248c2a1fd0c70f4a4fb41b694630a72079c03e811aa57b01dc03d80792d59431e1508e790f4a068ca314359859e3a1c86c8dfd0d1a096ca758cbb06b201dc496807b00f2005c01c891f124e00d497890a1091214ec9548d7f28c61c7c9f687ef0f46532a12fc2cf02a21a34111825b1f421c4c015834d189e4e549cb92bd273a50fca8d825f218e5642a1fcaff152e2af479a90c69f430b3c346825b1f4250468069523005614c41c4871d09963fea7d0c2cf0d1a313c12d94eb06b232ec743949a9977278415180c31f424aa21acc99d2dee0f420a8c223096a0b3c12d869307aa144481c8dfd19761c4c01594eb069a542426684d3008614ec2ab80c306b20be40a88e7928213cfea1f87ea82a35bdc252840313fa0da43d2853902a23724b6d87ee86b34fec9ca8a4d0f7624bc4988d45121e23f45208a471492290c02a8bd51d461c8479f835908b60dfc44a841099773a1c65d802b071e0e1438e8251049e165c4824cbb9d0e14441a69509099a134c021853b0aae030ca088ff7133a1fbc1d0871f149a290c6198cbb2a3d504601d807b2cb540e612d9038a7a355dc5735039949e290cb718a4c9e6b546c3908af8869b) (ReplayFast.packedGroup 6 0x325456e8a75144e142428e9701148532568e880a30f5e118c9128a9d14e62b4456a85f10dba00244978de5196e301c5448c9503561474255884505264e5c15982b71a624f2c05f85790a65489605187af08c65734284851d2c4e14fc9128aeb156601c454652258a7e17c4b7c84ab244a22ec36e970f14d5589e05187af0a3a14242318aa11532271451d55cd9452573450d55eb8a722cf421f928d24aa15e2ae6c5f1143e118c05195cd1a9a28b48b18a1cab9b0a542318a1f0a7e547c49785f1108a12ac51051d194b6118c0518a550a7e572c4978de523a256e63d7851d143156be2558a5688c7118cad6c7f72761491e28290e902c6059c9238538ab572a7c5c28aa288c7118c40493b0ab332b645678ad12c6a2b6aa67d1630f3637ba93cd5b3153d40e6282906509e1118e2319279207150b61bd8cf8a073118c81c8a7315b62b645688acf0be20bfc54e8aaf095614cc0808295285a366aa45d5d7299d3d864438f60a073118c81c8aef15e2575cad1966112522f1461692791565519e1048cc0a073118c93c9038a72f21a415a82b727965bca9b2c24d00c949e605187af0a0a32ea81cd03914fe2aa45728b0515764eac2f8921f895643767768e90a073118c81c95a52baa413e29981011e813f464b289eb1972215c55595d50afe3a4449d8887127a319c1928fd12097147450f4fd1abaa5254a3383ab0f3e3f44271503988c61db4a858533020240e4825895d13c64e5c537504b85fe2fd48278d9aa07340e45404f418a7e2aac191829518de0bfc7a048df895617c441e8b5506f6364c9b286190e3e487a434c0a90272033a231c53b11be21a456c89b713ee2b3c54e8a7315b64374b3e85f105fe0c949de8463125e24a439e8885052a3d1e169884502a612ac40d48df814614eca6787af0a1228a2434c0a30f5e412c59e928d0a7614144348a6d14fe29d4535929900ea29e43648a51262a3a1c46f82a3056a1e945d59247291521a682585090a0a14ec7a38a5d143e294c5348a6712b2267c4ef886923dd3d1e82585052b323d1c8258509144e412c2848a31167a4a348258505065a566429d82ff17ea4ef449789290e6237c4442884916c20b4c08092791d0e14e46ac842109ea2eac01b82a3056949e693c89c3140608ba5b0c2930f3e2d8415a5599a09656362848a1ea0971db4825943f81461eba825c53b2a16412ca1f552f94ae3fb4533504b8a76412aa85d4f714d94f9e6978a94a763028c3d54f47960a26344e98a131e8e2b9a825d4cf2072412c28e93b0a07340e458253b1946247bc2bf8a20a09753dca67829520962b9c7b48a970be24f9a825d4cf29ee0a54196904b15ca17c49d8504badc2412c2f8837b1bfa0bfc255896913de26bc11754f795522aac7f68a98a87f25744f1943f14dd533e53b8aef15e24e948f7547b8be212acb85543f950229fc9cbca75257f04c4637503995ce3da45fa85f12e153fb62bf91ee9e8f41b454b82cf85fe08ba051c2cf014603946c785590f4e134429984cd027200ac59495ec81cb028c16780e51e8e1fc46c04f47859e3fb433d80e501461fc47c094df168a09347a38f3e9fdb028c07296ed1fda028c16780e516621fc43f58277272e1a3434490391e7e0cec0b192bf0a76297c5318a5514ba295c5298a5b282312ac45dc3ab091222ea9f3c37b1bf94ea652f8a5514ba295c6548a52a73353dc57553979fda28d295fc7f116621f1c3578534a2f729743658a60a0df1eb407a8520a09b004cb8285389fdb028c16780e50fe2054492b8f3e9f4315745a29079049e1f22072c2cf014603947d087ff0aa634543e396ef17d93e8605182cf01ca1a0c3408f972d1e1e9c6f38a349f2f1a0c51a86810cf61a0ca6f81eb149e29146c1d51b2b9a17e46c1893d2b1a31b20f5c6fb03d5189e6f397070f8a189a6f3cf810d1e41e2072c2cf014603946f387ff0aa634543e38f9704a234ec18b87170276050429a85e9083e4ea42514de781ca028c1678fa11bce1a343448cbb2d1e2d143d3850914c6297452f8a6914aa3fb452d4fa181ca0b3c6f3868d0d12297c15fd1e3057e2bac5528ae10be23e827f6c04514a61c9c2f891730d921f24a3181cf185e23c449f9524804737c46ee8c671ada12fc01183e087e71c9c7e68fed14ae0fcc5294fed92e227dc54482cd155d3f3654c8a9d1c5e5ac27d0cab727464e6497c4dfda09a12ea6f3ca3501cb028c1678f131bce03943468dfd1de229dc5508af115ba2b445468ab3274a0cb41bd8489095630b449e89411be237746338d6d097e0f8451480239eee170c05a803d00453bc60a883591de103960728a449bcf0b3c051815114f62bac57080e50be21a346fe8de715213c4e3ff85531a2a1f1c83c844120a93bc60c3939686b33bc492b87ff057f061c5458ae727022a7c7858ab0830f17c40c38abd152e3da45558adb06f60eac2448d9f1fda22845d282bf19dd061e393818714de29ac1ac8a72830f1c9c2f88b23127a37946ee8c671a8a021caef96b10c86191461d81870a962a14acc8f4e830f37941bd8ba10c3208ec0c3829519822112778c15114f62b8454885f11bcd37f6167868d014632ecb47855d0abe2d142849079299d379e0a8829515fe2a9432893d5156e23144c891712a364e8c3ff9256989f2a5c555917315b51c2e2558c6a87e7)) (q (ReplayFast.packedGroup 6 0x5c72b59c0a3100656b687696b1008a285ca85c1c1228208040fe828703cd47e6ad6950a863b0c74b5984632dca294452f8a570c06478c0518a550956298c4ac899f13be29a43938b23240e4ef451a893d0d921b8c372853b0a92211431b8ba9197217ec2fe81b523f224727b0cb23277a24ec29d8f60adcb294418e96b314c629a488396e514c15c2e5788ae915d6546cb7256f395422aac5528aa323fe5b963669206ad670c740aa950b08c555662f495590a69542e05187f90f52145c00c87e704ee3cfc19d86032d9618d431b94812de50c7618e8154a837180c37986350c6e52047e951d19ad2264218ec0a323a10556231831d15de2aa456c8abb09560554582952118d63ccc54a4bc9901238aa0aac31d15de118c5e495ad15fa028c55d8f33152a0eac55484ab14fe0a540aa8fbd1499413e0d582ba9f7b180cb854f339ff228c25e4ca67063b118c0518bc914ee2a84aeb8ab309560c74b308371125e297c14a8845148a17bc5844bc981462f247998fa990121eaa799cf3317923ea423180a32dc2413c5398a6f150215fc7de8bb32d65413e05184631f523ccc5e4904e9fa32a7454c8aab15060bfc192857f1f7a31aca0d893b0f3e24a446a88872a16406c2418fb91fa1413eb70904f20a22abc25582952e355b8630186f30c6a18dca4081c303764982828c53f2dca41445fa96e10de63cf451e56e58c065b928acc0bb0569414629f8bf5125e5b846f886f322b2434a799cbc920a23ea4b8f904f14b614fcae58929178a5c8c55b8f3315795c8e5e28c6f14d141467d48bc908c6028c828571f94e656945378a812b9615fc4978c672d655c6e56d8fbd15a640a449d5051a0a229cc53793d3150229acb80c32718d5414651a904f20a25bbe30186f32bd718d431b9481037e06d49304bc9adde3ea423180a32e3657ac5398a6b276a29ec8bb8a791792180c1b88639038228daaf5d71b2dde3ea423180a32b5a57ac5578a8915aa29042558295075607048e18ad30c065c02af5c0a32e461e8c30195692bd65c7ca18927eae47028cb9197272e1628f2b93c4ab0a7e2fd44978931126637c46ee890f1ada212486983710c7218d40e086c9147229241d5848906ee0f7c3ba85c5010e5c9613f9000ae4714fca5d94b12e3e24bc0e08df10c720dc486957218a421ebab8fca491482291c8bb8a38ae3b17e4411571badde3ea423180a32e3623ac3018a5b14ae14fcae5892f1be2434c1b886350d92572c4998d6d1262243c5318a53091228242e2571b98e22dfc3fb87510e9e1fac19d816309195c4e42285f9148d5bbe7d484632dde2952b88c1bb17215bbe05196ef0c0628ecb85c1c12e033cf45c886ff1bbd5beea4096f9a6ee5bce88186c4addf1a5455293b58fee1eaa7d4c46301460f547d493b52dde29ccad28a81012b29bc2bf93d313c625746369217127a24ec4a08cab1be2319c5f38d6d0c065bec69684dd0f7243ec53c843107620c143668094addf028c70996eeabd757ac29956ef9f52028cb2d93b4adcb14fc5fa96e1852a5b829dace13143d41468f182ff2dc21edcae596850a7e4ed42558adb064617e44229050adc324bc4948bc51f7a3da457c85f91089413e54e8a9929ee14ec827565b944a28845198fed8a7e3fb27d4c4631f52264ab1ac53f148157f69ed87ee9f53118cad6851d1432028c2d791c92b9a180cb4f88df0f4a4d341518e5f006a00e403c93091f5157362d780a32ad257f49cb87a305463724030805f027a1c64ae68530abfb14cc29c8b3d087e15e49468719028e0ad43d182a32b9b508c31a556980fe5b6c3f78163285e14cc29c8b3d087e1c6421286050c69558e3d28f19833618da69acff9143d237e301969f294112362998539087e10948268d3488c7118c24688df165a48041d0850115ca2bbc53f80a3174e2c1457e95771e3230d246fc48d15522aec2558aef15ca17c453f84630146558c58288df1dda57f246fcabb15ca2bbc40190ed152a0a5425585f111bd43b640190ecaac7118c051943f8ff21eaa596c50109e248043fc916c891b12342318501287d1236231848d165a2ac4ab1851b144d558e2558add14ea0bfcae68ae113f625d4231965d0ff22b9cab1952b0faa481c9de893d12761b8c3728549110e207c41d885d10ea42f644082951b362114168809f0d3e075490d4b2d891a573423180a3165a29dc8ea95f714de1fe43f3871f23d229ac28b8a772cb657da596c48d2b9a58d45968979137e27fc5758ab3151a1b74255837b00e200242a48547125e37946f88f5d0c3212fc3ce85f50bee0024494888505fe0c8c88482d1013642f2596d6352b9a118c0518b2d0ff255a4b67c51b0f5d2cb6b1a848d2b9a118c0518b2d2d63146c3d84b2d945a0b0451980190fce1c7c13b8b2d029a0cea7c7c5db1f1e102ab50c5310a660c6c9b58517008238642f0840aacbb028c3d4565b8ff21ea2b1ac4630a2e50fab13c31b08020da423683d2ab671b74516448dab9a118c0518a6d15422a7c55295b30be21b7455582ff0ff21f9c3db871f125e24c42468de51a8a243c28b86190c861dbc1b883a108f61002a22c15b02f93e3e20483632889237e7c788deab9b118c051922590061eaa8e8c803192b1ec428d8a1888c732545728aa908c6028c3d78a3116232bbc284851d1621325623180a30f5e) (ReplayFast.packedGroup 6 0x1224a3b907f1a8a15f42c0890d04b209f48c64187ab9a0c745e1815527621ffc23180a3030e38dca8d8d8314ee25e44df89ff15422b445598aeb2b464e945748b2309560a5449e893b1282319c4438d6d1eee137488a8f4b01b60364299810105a60b6417d8207041220dc79183ad102d360e18e8fbd1ff23ef405181552b9a118c9d887ff063a061c71b8bc320d607046c1506b8a62520431c863d0f461c3c89f4fcda042384c5414fbd8146055423195cd27621ffc18e81871c6e546c7de8bc31de2147429891c72c4d3ef653d8af32a2a17e4328c651127538de55e8af115f22b6c57f87210bf23ef47e6890d149e07047fc8a970756122412c8e3720fd3f366a28c9d1ff22a5a7deca81052a2bc457c85f91ed22af45738a4f0d9616e477891c306e21474020906a830f05549d887ff2b9a478c5348fbd14be295c9d881550ffe0c74ae6846314d24e7c8f18fcd14aa061c5e184ab2a362c8c49d88f9110e14cc298810126d6103416982f90f9a1b245f68ea3026e291c70c92509f9b4f5457993a31df50c765e18fcd06394826278920909e90c7650d8a212b9a05549d887ff1466287c2558295063a28a272ac7c31caa41e27e6cfcd0a6540e61b686129f9b40e465d4fbd94ee29cc53793d31f79352e2208716978705549d887ff08c65734051853b168a1f143e08d4b28ce3fac5e195af1f9a29dc5398a6f27a629e451b857f2c123bea7e6d5af2dde546c9ca8b23127a35147e6971d2daa2acab8ed5af2dde384c77850df9a2e28f27e6caa1153e3f3451d8c2f037a010486f56efaa3629ec5758aa527aa2bcc9d18b231df65a7e49e8df116c156be70988baa8cf352c9d881550f821f145a280a328ce2f0e0e18bc30c6d519e9d88155168a1ffc23195cd01464e54ad7969f2a36519c5368a7514e629ec53c86cb22e61ebc2828a6aa8cf5a7ca8d8a2d2dde2c8c49d88f9127a4e541159466ade330bc61a81cf074213b42828045147206f40fe54679bca25444cb8a2b144e0a543658b8b108a519c30d56efaa362a8c54f86cb0f5e1414b6f569fa72a2b9c5788af915fe3cd436587af0a0a313aad7c53b0ffe28ccad78a1aac130a4c9f655afaa3628b450f8a21164625046b6893d1a8a319c51284ab0afe3ddc87d8ee709ba0f6c24094cb9452289cb048dd4a8372acc1f98ab091772aac45d8afe9a9705545a293b10f8215743ff84632b9a028c6a5941b146a06fc31b863d0c0a3fe41cb541b9fd629a45288187aa3628d49ca91e3164624f449d88450ca2506c02081871f99506ea8d8b23272a24ec32895af15422a7454c8aa3153e15fcb364d4bab9a4ec40aa87c1168a1ffc23180a32996352ca0d81bf1469506e31b863d0c0a00a428284f109da0ef4a0d4d4b946a06fc31b85ef1a95532e0aa855d27621ffcae68463272a352cb4f84f109da532cb47569fab9a118c0aa93b10ffe4e546a58a5d2d3e298a789c5531e2634543e382512de1061e2558ab3030e2ac245dcae7157a2bc456d8f6911762a5a7e6caa1155647fc7e68a9ead3f1414534951b2d3e29b45398a7914d65b863659172ad3f118ca8d8a63164624f449d8d4511f2297c61a83a1290e14e4206914914c1352e8f18a1b14aa4e7c52b84ab111624ec9fa8a3288c70554051969f07ff1ff46a586f50f922d140a885532d9e09241268a350f321ec41ff820087e31ff47c0870508c61f1c3028b45049a092463183f10f315b3e2ae855f168a305c3e482492d671e6473284a0ad3f0554ae680a302a21ff4b59969f14695ace3fe8d80ad3f157c5a28c1705121f243c88e65049a1dac13a81f8ab9b0554051919488c71a3c3828c7882ab028c0aa8463296314043d7541ba83623fa923c7e70fd641743a89246a8375aa447384250452506a9dec4f10c061bcc3d28637015e066c9d648df891235fa231c8df2962055423180a30f561ebc2848e6f008a20249de950b14994ef6051846302aa39bca5888df0f5620243d78509008a4ef4a858a40a77b028c23181550f5e142473780450f5652c446f8809277a5496a858a36a77b028c0aa87af0a124ef45144e359c6a0d4a9dec0a308c605543d785091cde1eaca5888df10125b8450f853f2a4a0114a858a470e624ef2a92c0a302aa1ebc2848a3311bf52c40aa846301461ebc28487ab0fee573430188df2d3e1e94650934d178152c60aa846301461eac3d785091cde52c4b598809182228c452f8a2514d214fcae58929178a28ac3989524ad67299c0aa846301461eac3fb8e6f28c2028c301969f0f4a2e440cd82a9016202bc5f9958d879a2f02a58c155014651e6ac687aea837110431a4ce9896633a28a0c1bb228140863939020a3f3070494a8639070e4bea814c4490c690c76512831d14553ef653c831d8afe3bea0aac0a302aa0c747b0d6cf14613046b77941a863b118c0aa831d23f25acc0518f6114ee29b453793d3150230447de8a3698230c9c53d87270faa24ec5f38d1911f224f46a289a313c62574a588a790a8e1b3471f90290bf21a941828299052e20ec65c8875101e40dc1d78c109ec3028c2318155063a47e4b5994791f7a293c5228295065a3d843938a489ec30bfc7b04fbd9f7a5bce28b8c0ea8f35bccb85971b27aa3da4a3c91f4ae375c2cb72951b1646481c49e86c9052a2114b8985ef1e795b9657c946d052a))) (q (q (ReplayFast.packedGroup 6 0x4a6451c4ce98fee1a1c3d549c5800e15ec52a89c515563a4449e809f02a22a9471d8a9f1f2e33a271dcaab154a15ec30a8e91127a408454183db02be28ea04fcaab000e15ec748893d013e2a9493c902115061a04674cfcd143d027e003809f153e19ec67486030de63cf451d4ce99552287c51d815f1fa239d204fcaa905fe2aac003857b15323a4449d888717ce24f44b28a9d13d645443db94f7203610e441d8cb910ea215c17f888115560c944d58965153a3d0414a90bd013e0b44674818f24352716003857b138a2aa40a887f1154a495c6f38aa3153e38ec3d5868d147538ee54c8a8318aa0eacae649c5800e16942d195eb21de271454f8d359a6a1d6c3018aa515320c8c51d96ed052a1a0c0e08a8318aa171c31c83ab114638ea69acaa51a6a1a524e2ca9914762714b76ca1f14765ba628e8c0ea1df1fdc67f8a3a9b7b36f48774c838aa61ffc37d87c69823320c608550395ce1bec57c469f907621d434f4c11add25bbc33d8c112a062ad4b768a8eaddf54ac5588a8b2ddb1f5c5d99170add32b9c57c867b18215b56087814aad9f174c8a94c838de6320ab65c6890f61008e011893cad6f12ac423888b109624ec8b896b69907200c343849f19055ade7488a96ab170a1cac54f098f362c147848afcad331bec3ad93f30fd159ee1918ff90b8e2a244629170ac9f19ec7ab96278f2e326664c8790abd7002c00795eaac131fdc3a887e882bf1474020868d1d9a16cc0b4815f1c31350e39096e0803745c463388d91192320448783ab237612246a189fb0a7614f43e383df0b861b2400d8cf0abdb002c007800d123d3b865708a9106f645c46978ee1118957ae0068944ab9b1c84365876f203e2422770cc191dc156e630186f327e50fc63fe867b07e21ea2ad7c7fd19fd252e343851d1295568e3d995d523de2af2ac5c6890f2112c625883af105954e649e8b2290bb217404f50bd865a42f296ec6cd25b944ee80c913aa7eb1f3c9fa537b854e4deaa4ec5592a71400604490008ddb1c0c376546b878e51aa977c60f29393cd63b68f34a5bf014c9774c9ba6ae326a773c7532d0e18248788c2b0fce16a4773480190024d6c4b792de8b371d4c3fc87e70b2218242cd87e902d63b9e6108665234e09bc36393f30882493a096cee70259006e00d97248bbf50c42ef5537aa6e133298ed2cd26394d562cf93549cb33964032522182324882475c63f11d5457602f9386a23b161c8ae4f8b87623e2a738d11d1ce1550e2a996ce9f1f175c7c74cc1803e33029bdc7a326f5236e23888da900b0a7c4025539aa72492a872c00f21c9400600d9000a30318348c0530fa0b64c3a97ac29f25e94d8e7fc9362a53b018c94e4e49853e3922850c00f214154562c996caaa0f180cb274cc58b463312a68d7071bcd52160319484a997132caf6546b8c1651aaa33c60f29a14fe615293f8a68b00549a25271802a49c293dc59f24f5506e2ad967a820b017c082540d8eb65a6279ac63f1e694f8e27b95429fef3fdc5d452e185424b82977c25125dd4a5e2269296a47713f491d4ebd8c223af29cfc2c9273d2cb62c68b2ca7af181cb8452518b225bb2925c5590999263e239940c885710ac4c749f58c0227d2887c2e32b1541ae14f924a9edf0d94887405384a2014a0e8c83519722c640e8880e9e1b036c7a74f0b890216f23e8c6fb1edd118e2c081710b7d074639581d10c890fce194873d0fb50ea639a81d527ad0d662bf8e0a830f0a041a941558de64f8a093c8232b95008e8f18844800f028c0aa8023000e3534b47850914360554ae681870146118c01183f31f7a001c74392571a9a5a3c65d8b450f8a1f043e88f0b07520d64284939f024e287a1d4ca41124e06f4b744127997614ecb4785091452289c3938b23128235b449f890f127a35146f2822b014617c461d96f1186a577c7f7837b1a920ea42c281269e17055405184630046001c6a6968f0a1228b21f9c0a302aa008c0038d4d2d1e14241f98a1a8fa3183c5d48421262a1e942af950687e7118c0aa81870146008c0038d4d06b2298c6778a5d19762d141158a5f23c61c9c2f88b23127a37946a28845187630bcaef8a5514a61f445d04359ab9a028c0aa8023000e3534b47850914650afe0cd82a880471ffcb5b4007ab9a05540c384630146001c15f8cef1e160d6453b8aa115a22accad193a5151a2b74786848909564fd41bd893d004625021acc46302aa061cae68007057e028c3d98cef06b20fca786c46302aa061c00382bf1e16028c67783da9e173c3457543f394c6297ca0d83f3153e4e047858a8a99df180c37d86352df618da15fc0a31c26028c0aa8187057e3ef40038463145a286c1edca29063b287c5108727164625046b6893d144a319c2558d450e4e15fc7bb8ee709ba0f6c1d894ca857f028cadc4007ab9a061c231815501462af45558af1131a274c5098adb15fe0afc7de8ae70be20c7445d8a970a8214f41d591bb06f6367c2be85811146228460c8ba51742186467780071b250c760518e1306393ef630186fb0c4618da18ed5cd14650afeae68155030e028c51a8a331c260afc30186fb2bd50afeae68463014628cc70982bf15e1061e051831d1fd6061a791cadd1c6f2a846c1cad115d62ba4b708a8c97872af457889d314262be456d8aff152e1c842fc83ab193a) (ReplayFast.packedGroup 6 0xfb218ecfbd15ea292c51781c12282074402086b31525074610081fd04ce079a0d6c01b14ca2a9c04f8b01051a2b8c57d8ad7157206b42bd80e50b0215ec2558a7d15da272c5058985052a0c8c42387a1107a2f4c41588fd149628bc18e8af503a202d406284bd097e2ca429d85bb06f61f3454982f90562010471a41d1a4ae074415182a1124a2ea45a287c52679074692b82b50f8a074218ec7210d962e2c10280a4835b006c5328aa714fa027c580828d15c62bec56b8aed1396282c4c281ad1571074615a96eb20f106b62558295108e20f4258882d17a6212c6b68b5511e20ec476e8f4f1e96036c06c8b6503a23754370872b173e06b483d428d8fe64d6c5a28135826a342a04fc01b154e29f456b853f17ea218449740998c063f5a04aca771dda55ca00dc0070af6006c3cd8095137e2b44550897913fe2acc53b8a5f013e2bac04c8af129163a4449e893b1282319c4438d6d1eee137488a8f4b06be036412d8add051a291212dc5f7004e205c65c885b05f63eda04cca5f0af6168c2d291a904aa258456889ff137e53545779661125e24cc6f88c671ada345c7a78f4b08c616f404c8481109d027e0a8948b0fee33fc522409580361e6c2f780070af617c42fc809f14de29445368a7514f2025453d825b15021c9c6c887d314d61a047de8a7f2b4a32aa12dca7b000e15ec1ed853b2b4a1fc4893409f803617e42f8879d0f36001c2bd825b09b234d404f831d1f2e3ef457c95bd127a0a34b89431d95622b84573952b159e31ac545831d1485027e0038e8d0af6027c77085f1138a20242fc879d0bde4e7c7148adb15a62b6474885c7127538a60018f090d0238a45184d35800e29547a08a352dce29847cb8cef02be286226cc25b000e15ec2d185a51cc613644b0c7f124ae379c9ca44d9800e16942d185f10af613645578ab715625754b4289331ada28f46a48e751fa22a1226cc9611a6a17e43ce85ef09b22b4c08f8ad90eb659ec51244d98bf21e6c00191b515fa2bdc5188ff92a762a541e888c90756122464083d906e2293426c899d05463bc61508078800717f42fd85f10f360bfc29f87b9125e24cc6f88c671ada434c5fb8d1722e240b47a785bd013210cc0014d35abd634d455449618be22a7c57289fb12ea2b3c4b082552d55398e2fc85ef12b2277c52b8a5514b65b9c5308fb304aa258453387f12d3125862fe879b05fe14fc3dc892f126637c46338d6d1a2e3d3c26e8463013241ea12dc0070af6096c4b081511cc6027a770d5a31575398e2f889c50cf617e42f78e631e7a290433d90511499398e36486f315ee47c457c49c595ca2b9cb008ace92c329547a083f12dcd096e3fb8cff04b61c2e3fb867b0f55096e2f88a428037001c2bd801b15422acc53b84ab04b64374578425b84b62bac5508ad114ee001c2bd8ab30956297c14a829d14522bbc3f892571bce1eb45748add0a3a1b2cac28a8c84b7297c53b8ab315422b44003857b02a20a74577401b803629445378a6d14e6278c4ae93d3000e15ec04a8a7b04b62a0439383270fb624f46338d451eee13741d883af0c8b2d94322425b812a001c2bd8a3714e629ec537825b1bb21fc4ad283db9cc63fe450d425b94f629bc5368a75237629ac607851d143502565378a6d14e6278c4ae93d3000e15ec3b6815114fe569450d825b150231b4193813118d629d433d809484b715ec2d185a50fee497cb04875104d2252cb278a6b1a5e29d2011d0e31279006e4e280230036001c385825b14ae2af455b8a3d051a0f6c0af8ef084b725845208961138a006c255939f04b6293c6358a39188f3fe450b425b92c2001c4e28023003615ec12d865092c3001c4e28023003625843858c47051b001c7458f97038245040f381f9221a0a34159824b0f463cf2623c007138a008c00d89610e1615ec3288ef1063b057c18e8a328ca32bfc3288c6c92c312ac2bd8a6923c63b8c86b470b8046006c003857b10123f34385815f0a3a293c3d88681277e293200dc023000e15ec62387f10036295c5578ab724ae379c55a8ab11a862a147138a3c80371ecc00d897113ee296c56a92571bce2ddc56782cd1482389c544401b9f62495c6f3801b25d6285a00dc7ab0d1a12ac770801b13ce258454782952386222c25883b1167323144768f4f16ca2ce27d8ca63146a28647158dd914a646ec52e4c47800e16942d180230af6311a68fcbc717ce222c68f8b60853b14fc2558bf5125e24cc6f88c67108a35b45fb90d31a2e40b45d1829d05363d2c40c4ce9909a0072623cce915762b6450789cf236a2bf42558255149a3ec4a9d8a951192319c1d58489190223646db83df0b861ca401f8171188d3ec6607851d146133a66748fb1155e57545428ab72d0a34a66948d489f6312ac14a8915105a24a41d5965e99d33ec4b1a8a3d19d23fe4521947b2a3d3ec67d88c0f1fa314745104fb1981e1474674c4ab052a245451289291f61008e003857b19d23f440a88a6914ae435c25580229fa315ec7e6870b1c271a1c709470ba73e3f4455d8ad9160a1c2c54a4fd1ab460a54b5b4fcdacb628c27a0ca6914b6299c29f952e99d333a471dc1512b5e28d2674c7f7000e16942d18cff19d21fdc67f93b50cf6290a674c7f719d22934520853f1c761d0c3f4833b04d209bc7da86c900ea5c3c5424e3b948e)) (q (ReplayFast.packedGroup 6 0xe847bb80d71432010428e8e1920be10248e0839100fe12927e8c3af29f53f367cb8a550656000c51a8df11d3e299c52d90d306e214fc3b6868314323fe452988eb0912180c31a86c91afd3ede36486cd15a6180c4bc8e671886047a7d8ca2d23d61fdc82e8f61222d026633d80989f2f319c52a84ab06563e5c52d8a690afe32bc5298fa39ff228627cbc0030d3f1a7c5314f618b4a3d0619c87ea9ddb065c0f34ee18efe082a76cc5450a8633d274fc7f11f02320e34792cc8d6747ac3fb905d07e657ac2d287ea86571acc64189df133e256452f8a5714aa296c52e96e714c629a42558f850afe36dc74f88d91e960caa74fc3af076225644ef8c671a8a592c7bb4e6391b224343b9827d069616142c18b192b1e33d21a5c93d121a23641a585c29c6b05c42e14e2984fe1b84678434b8fb60d2c3b94deb97ee2f2c61d4c8394ba320c00187f11a1659d436486b314ae295451a8a5f220e47a47138a529b6b09f43b84d35806600bc0188db49a1759bc3e34c838d66000c52f8a5714aa296c52e8a6714c60b045348c8312f221846218fb29907298c29f899f13be2984a5991071f46095a63ec86112f246d4621c3391711304643089ff17125aac4bcc979054e04648594b89822e33244e249ff866e4fdc19c800f1bd5271603e85a529da264e210839c92f31d6c10f940d0c1e258621086c690c3168c865841f0eb22c9429c8b3d1dea0bac36143f3866e5a02195c5f1095636dc1d888d9121a24f488a83f3065620fc8088cb890af2e2475146e5967a3bd2359c0030d6608563fe821522511ace3b686b30dc9213e20f87451d022e3403d47d9854e394483391bf01651b964ef895914be295c52a8a5b14ba299c95f8a688d67000c34fd1eb0fee417490887f723d61fac19c8fb28ca3107cab383fc8c83516c49d45fd95322a8454f91ff15060c9c74f45bba36a002c8d495eb001e003408f9311122e223445692be89cb01f408b85330a7210fc7368b3d0af20bd40a392210962109400a8224896310841108076835b5644558417ba4f22aaa04ac0070b22164c04a8a7714a229b4540817b035a15ec5378a7b0e4e1f4c49e8c6722e229ac340851714365ac42e99153008228da0d6c17b100619ec04e96b1008a54920bdc0070b222a045368a7714de15ec53a817b02a2154c3ff87c714f61f2c364872720f20c9c8f4844b088e36c451b8a6b074246da0bdca7714ea17c454089e312ba29bc4d18a7f2bee027453591711a5e2314633854718862f9c49e91512c721f5a04ec68721d9025600385910b1e15ec04e8095096205ec5788aef23de47c429d86c9035a5c2c30182352bea106c7f981c1148912c63ff8de682f716ec0d680070af605ec2c88e911276221c5f3879d0b1e164c9cf84b109ca27bc4b48abb26222fd400482ff1a323ee412a85470d3e0b42272c57b0b223a4449e8c670bf21e6c2c791710bfa19047b0939f0af63a4449d893d18ce220427246418d021a0c51c44e5910e2f9c3ce879b0bde15ec5fa800905fe171c29d86c905a61da411a95f50c6e040420d81c30376019403c80bf054602cc06b84e50c82486a2feca8f15ee1a04b8d45bb835a001c2bd817b1d2224ec5f384b1243e2aec55b82ff23e238fc3648ab5147a180c26cc6831e7912c650f8a3b063b146c73a41ad900619ecad6417b800e16440d685ef0bf22be45278683013e3cf48fc804502f642120d6c0070b222aac7b48abd0af606b418e43db8a2e264a18ed6e5149e180c14a868323f25ada0d6c8030cf65ac45194095813a001c2c8857b035a2a845598af10956025457785530ffe449c9ca90dc812b2a8456e80070b222bc455984ab0b26163c8d489ff12f226fc2bd91ef23e214ec2a385490d921b7436986e919722bac5749667046a01e404b8027012906b604e80070b2215ec0d6831d02a2154c3ff87c7224e1b249ca83db2a364e7c25887dd135e2ac455b8ab5127a0a546f28d451df635c45cf8e0d04fe3302258c4ab273e3bb43ee43db8ffe51dc527835f9c5628ca18ec0070b22163c2c9857b063a2af455d8ab1262247c4ac886c90da6200c55a87472b1628f218ec0070b2206b42bd84ab063a1e742f88ae515ce27ec4ba82ff23de47c41928e910a8e152449e893b17ce221c7dc8cb910ae21bc85e431d835a12ac00385910af60c7432890dd160a5bfc573431d835a001c2c8857b243e200c51996a32d6106b600385910af62a645558a9f064a06b40a887ff154a36c41d58a3b150638ac50f41ad800e164c2c795eb0b222aac2bd8aa9265249e48f888030e8e1b24ac58a3a813b001c2c8858f0b2615ec4ac89df14be29547d98a6904aa0c9404e879d0be217e42fe96e714c2320c6088a6714c63e1417f91ef23e21f6437285470a9224ec65c888710de400a04ec0070b2229a452b857b243e295200dc53f178e2f9c63e90d28007006c53e800314ca2ae4581809d2b422bb455384ab064a5744748893b01cb2a9c2558aed052a292c5178041013e3b64571409f838245040e84003803629945768ab9013e17bc2f885f915c62bd400186fb0c463ef4a6f863a80072bb42f88ae30bde2b5c53e8aa7160214fc0018bf50af624bc0728df121a60dc45848a4a813f006c5328aa7013e2c0414681ad15ae2bec18e80a329be292c3428a931d52189c3598af50df6) (q (ReplayFast.packedGroup 6 0xb727e6c11901663ab491040df8176037c0594c7d80060b8445d91ad053e054404c876d0b76108463e8fcd00fe3f142558f69073a14ec54e8aa91ca231bc17c8d64a35b1d1c10f936e9f9b108417088bb02a2000c14f8c7d00fe3f141ce853b0af6394417c9143169e112438f899d074213744628c6717ce24f472cc7b91f9931f6007834307fa0184b0145bb924601e403d85ba98231db4740884f124601e42ddc0770b7522ee04c800305c20a7c45d89791d02392c63e8c1110c243b44e2800b1e92047c85095eb235200d403a8e58a1db25e400693f71711396648f89050d1a4c22725c7f124ad22ee04c800305c243b42f7860f0c221c2cacc8809293605ec08c88bb25d62934588853f2692451405a841b1a2e14e445c857b178a31b45194b11a31e071c12689f0917705ecacc8e270f5a1484588853f11765a548d68adc8e170a7c186870b2ce2392c03c8e58a1db026400182e1053e43b411091c328ae000c14f82b306120c2c0298b3f1d1a4bb20bdc17b15412c465888ae4a387000c170809921da46ecacc8221035606cc0db946f24821b2477a8441171a1c7c7468535022e42d470382f9149a1edc49789291bca2f1467d8af1173e2b9a8ddc221053e0c3470192e105ea044459482b329c651ba876c00305c20a7c63191bb21da0aca8e0cb4f00c943b68a18309083643b4a4d811916ea14e486695f4a377000c14f91bb038e463c127824d29c60bba8ddc003053e06f4876949b02322dd4b2a82dd219a16ccafa8e51236f106c8a14b758e3a3bd45ba42dd82320a7c97696430a720b7420d9650a26f02ec07780b2a1db1084871871d1dea112c5d48fc51d6b3ad42d950e3884235aca2c9377299a4712631c29f061a318c1594e5980ee0d0a631c29f18c6071c12794e31c95318e0de870b968a312c3808e58813302643858c629f6f1694a764da38e0e368a631c09900060b847c28da921c643b489b86810d061a54877829f26920acc05a80bb05f2318c51891b71f6e2b528dbc53f1a2e22fc8bac90f1d5d43b617081c121da28ea89bc60700060b848ba91b70c0e1814001829f26920acc8a287af01760c2429089c907223a9c31e8447226d46de08c829f0566376418489c90b4616943f1800b05ee099413681f8a2eb181c3028035007207f487750eda1c6181c00182e1013236a47c281c121da43be3038605120943b60e18003053e04644e488050af6169417c82b10166035c0758f4f1ff223144648be711e252acb4987b8a1c7000c46182e09f1b3bfc5774cab80c232aa631ca4118c61ef477fcafd152a464c57b4cab80be1c6234acaa1154a1a545544c638f7a2bba41cc05f03862e4a1a2d14300ca044440240999dfe0b8404c83450cf6000c7c2914121c6018c41c86050f5e148463183910936070489b8ea7139200ea41cc7070c6a3e346558838a1c70a7c8a19145056a070c434880499571c1c6554eff85c20d1433d8003202245043838eff107218f40e08a3a907310f41c5844910713bfe1a2800305c24044383867b22823bfc7c6863d217b07045274f8d887a0e2c2248f75a2f2248a77fc4ab068a000c17090110e0e19ec8a080991f0a32ac2f78ff91f1a2b445698f751dfd3e362558f8d15de575c859cc6f20bf347c49d4f8d89560c9c6378c6b1276525468f8a94995712ac31a843d071611248bc892d124e4f246558c6e98c74514383839118c50d1604c800305c23e1440483451f1a1eaa1a2c8091eae4e74a44834515421a545524345aa3612ac1a28ad115a63bfe54485f9064e0eac8e843458956546c67d83450a7e24ec5758af30bf2347a1a2ccfb0afe14fc49d91751dfd026600182e11f0a0a7c301905f0cf6055404c86f3128e18dc0dd81c32166580c8a18065068a0d0c7288077017e4882859c39108360e2c2249179128a249c491891f123212acb80505f85c2000c82890112286580c14f9145056a070c434924100ca087c0a380bf068612c429b50518c061bf420d93772bea35aca6684130a720464afc50218d064a52808c29f2286451415a81c3018a01927cbc6fd24813e1614f8de7061a3a7c7338b590f82503c1594b59861a312c5f6870f0e2204449208bff1c92086c5ac83429ccf180c37d940f0d4f18ec015863685c30b8452b469fa3d61fdc82e8f61262117fe30189790bfe0ce498885a31cce107c3ac87e70dfe40422ffc97921962e2498843f1968a0864a8694e3065714b417942e185c2297a0c9c57d0b02210c41088b108561a9c35181930bfd0b8652d800306563e5c170869f00061c7c3908a610c0625e41f885a324210fc64bc87ef0fce0ce47d99633083e4042170ca5506563e5c1708a690a7e12ac2bf923d1f0a180c33d8cab18d90b86001832b1f2e299c38f83f11d3e408457f951b0c061bec17050219d3e0fc438f86150e421c9c79a95030c060b8617086bf0d82520410c8221168d40465c692b90d8d0b8637d86031d3e1a043e88635070e0e4417092cd2aad3e5e7cb8a5a9f47419c1124f9794aa3e5c49e890d11b20cac00189df133e25647d18a5320223a7c34f8a67091214fc3b785c508c6352437181730afa3f5a7d1cfa30655404667d8a689faf12247eb5003aa8644a27ebccf50ee53f3658293ab19993e5e52a832b1f2e3f34534876d146a12ac6338a5b0afe32bc529868109ba) (ReplayFast.packedGroup 6 0x26625b809905c2057c0a881ef00060a7c526818b15ba2bc434a8ae88317062c52044b781320b840af815103de4e54001829f0efe12dc550896513d62a7454f8aab23fe2a8c554857f19f61b4c7bd893d1276150c2a28de51a8a2f9c47c8d930f6e4544ad582f9106e0acc44c81ab06fe187a3bfc7f719fd12de04c82e102be05440f784b715ba2bc45748aef0d2b575c9d285bb8da6485a25bc2e102be05440f784ab01321db49ca8003053e062c4b889b713ee2b3c56d8ad315b20c9c39886d30faa519449d8299052e2f9c47c87b50f6e34648a886a30a76151c17c8837081a45e4970881706aa16ea0c5d395031612dc34a853f0f6a24bc6f28df11a2e02d46c382b68d2b12ac4c48b052756273c57b8c6f284a3e2c77d893d127637c463388f91dba137435183af0822446c45744b7831612ac9ca84b71d4a14fc85944b78956262458293ab141e273c57b8c6f1df61b5c36a893d127625046338d6d09ba3d2c25b418b89564e545678ae715ca48e429f905f19f5057e0c58a3b031607bc04c800305c2057c1af8a45148229249fd829f1486578452684ab0d2a0be415982b5035602d46038bcb09791a565218a4d0d2a1efc05a892f056e379449c4695948212acaf084bd1be224bc3df8a4c89232b3c3de8ae483170b8434a849103164b8234ac2e103de000c0af835f0d2a412c607449189560b840f780990006057c1af93fb272a0a7c0c582b3056a06ac0de8345100a018408b936b10d205fc70c8257092234149cc4491856a02d424884bd117222fc6f88ba516aa24bca558b6f180e2ba2248cc3d2929095e2488ae0831712ac0f7809900060b840af835f27f64e5416482f92286109c454818b04ae25c44db8ad516ee2b4c56c91dd00aa4b0c6d68299052e0dd43bf8b9684af000c17081ef01324e540af835f27f60be48a184271152062c14f82572732303c28e8fb084af12ac12b8aef2c0a0dec5468c0f0a3a28a212bc4ab1a6a095c3468c0f0a3a2f0c3908a2a978728c43df892f126237946a2890f180e37548e6877084af32a477f89e7151e373439088d708c6095a0c5c4ab29aa553cb5d872123d25254607851d1bd634d44ff89f715b21edc6d6818b0a9233e4497827f11da0dd442288371c1a2efe14c881693ff14fc51848a995c21244607851d144d124656e8acf15ca46c4545435f853e0c343f887cb1f420aca0afc1ef01320b841af815f00060b8414f830d25c222a42488a4e915322a45a244918132057c1708003061a4b8452081ef14864e5414f8c4b0d920acc0d581991c060c84683849082bf07bc04c82e102be0d7e9fd959902f60d7c526853f0f6a24a45e28c6f149d252e15882f486bf05ecacc8809272a252c4ff8c6f06be505a4ffc4ab101224ec68f8a311c564e724a5c17b2b3220249fd94d50a7e3bfc459ce2b1461057e0f7809900060b8414f830d02be0acc8c781c71c06093c1908c4b0a7628ec52089b1016a345c45c8bc5149e12462bf88b282bf07bc04c84910c26000c170830d272a0a7c15982b5035606f45a288051896509c43486c90af63a2c0af8e731786380ca8d83210fb6300449e88e118ce186cb5a449180060b8418681ef053e124408c89f1100a22ee12082b28923000c170830d03de026414f8491147620a408b82b30356463c0e38e03049e0c841a18c4b00f214ec2968a41053e26c405a88bb0afe293a45dcd1718ca22e445f83a1178a2d541b7837111662bc45df8ae69167546c3ed4829853e201417a8063231e4512248c003061a0a7c15981bd168a0d144028c4b0896110408b85311d6a3a120f7c09900060b8414f88bb0eda054423081ef12f21acc3fb8c710e863a0482e87e90af616944ff800b236a46a49e48d2f123e252c7d84461853e184411091ad26de1d14006811705ea530c8a141ef85c222ec0a8809900060a7c63e8c1105ba3a2c45d800305c20a7c04c815118fa07bc608876d08c24adc16e857b02320d0c005945f20ce0bc4234853b00a60a2c17c879323a21a1c45989b1016a20a468b446185ba15ec08c829f029a037c728816b1f920be48a18dcf016a109c8bc853b23a2118463283ab14510b7608c8de3236e14e20f7c2e11176054404c8003053e5794608811903de3a2c10f8539083649020f7c00305c20a7c04c88bb02a231f460881190d121ebc307876d05ba4adc1a1800b28be580cb2182f10a76324c0298427092215ec75382f90f2647440f781d1269244dc02280b507aa345c23088b911823c320f7c5ef056207bc059840501ae12ac7a788c51a3e22ce57793e715c90b7600182e1053e026445d81511822046434487af2bca1db403f814d01be0b747e68521056607448a280b507aa126c1fc82f9084e1bdc20d95b10a7214ec2bd8a1f08c339646328d17006611845e38df111ae24bc519955d14521cf441f88b3017243ec3dc8ad898fb0b8445d81510132000c8eb8c7d16220a7c8d691c300fe046406f8fcd017e02d48a282b300c6106c17c937122f21c7c29d8e59147531962558c64a3af000c17088bb235a0a7c0a895e518fa04648e1807f01be0b747e682b3228a02d40a282f90dee106c9b896370e3e14ec72c91d1953a2aac5548d6518dd396668b88b91be22f144978e58a38704641a1800b28be0bc402991d685bb046414f807f01be3f3415889f11ca2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x11e629884790aba12a20ecc20f01a201b40ec88290af6168407384f3074223bc5218a4f2a36589449e8b779a8a30cc52248ef9466546cb12893d1a8a1ebc9ca868d0c863c8a414c4f10bfe419407385390a6601fc8f04367880e0d9c8d942dba92e340a0f6cadd15be23bc68141d981a2083c03681d915422a7c5528aab154647fc3658a3b064e52bc7f5893f0d1a243ca8e41d9841e034403681d903da2ddc51a829f061a0b6c1598829038e14ac1278c4a96ef13b41dc8eb1146a0b6e1868e7883db1a4c3d741d9841e03449ca82c900da3fac3468bc32a36076414f830d1cf20ad43d282b31d623b2c06281ab037a0d5406b8b45068a4a0462584270af61b24b128b77127a24ec49f8de5110223e448795270d4a0c9c0f68ae1173e2baa0f6c7710ede09fc2298411116221dc81b8b9703220b1a0ecc20f01a24e540368feb0d1a2f0ca8d87ad0ae607b43d181d906da0d9c1b584ed0af6591c7549625127e243c16d8be903e90b6e5a2852b0f8a084417a41f58f9a113c96641d98f462f0ca8d85730c2606740d382db0af616742d09625001a24fc4878bcb03b22d1429587c50f82546483341d9a72a14dc711811102fe03fc0fa81d905be1f345f4c6c92a4e297c52d8a6314a6350c52e4bcb8af64e542068b7716eb45ec53142db89da13c44b483cd01c61f14040916083db546c0368feb0d1a1eb49ca87a5054a3ac45ba857b0b42591cb12893b127e23e448782db0d92365c3e08b772a4e034c4c1840d0d4a03fc29b820303ea07b4174827885b727ac2af8b450a56034c0bf8b6d05060b6c0f980fe97874e545788ae715b62bfc54b8d4315f12ddea8d9625127624fc47c890f0d46549a5bac2a51d6213b4278896906d20f0c071905b0aba2d1498e87c10a720a0c1748f0481a32dd406886070c0a1e8c7c2820f00da1424282891b16ee15742af8b4500524b345f68f8113e21e9c120863c96ef04645ab91790b3a13a421280b300c203525bac0d100da39d450b86050c0e3ac40708e6f26b903460688f85146927ae5f487cd1133105c96640d180da1e941538f850d0639d4284850501a241ac42a8cbb0b42060443d8bed062244e243dc6350f9a0e2c96648558abe2d145f68e568bff13b4278836907e3419429c420f80da083c14f8e8718b61e94740870b2936592408c82dd17e6168400590b5043e27c48a1830908362dd4361420f80da083c1f8817b113217fc51d43f1841e01b41f887b32b3214fc43d88550c1e1844a4d8a4f13d6378c7368b5693d704645f9857b0b4224e400582f9245125c612781cc92d313b46ac853090f70fc43d9880900da21ec1f887b3041e566403688550f46183c308949b02322fcc50089690a1225c42d084e9001602cc10f937501a925c60368cbb1cda378a4b4c11917e614fc27684f30af6168482d821f13e20be453489399aca31b242ac3f1041e1ecc42a919d1271259613581fe92735864a4d48558f66566487186c90dca2ea42bd885514d122a6128831e90ab485467144b788960e7a1f8c06d096e29341f886950f464ad408c885517e60bd4b228de287e31a543d283f12455226634a8509090e1e9474086111d62038408c885509e22fccb2289f0896f01b425b85ff14cd21ee282886b8d1a1ea22ffc5ff0d2b59d468545ff80da083c2ff87a30c1e184434a85051d62046442a89f11bc60bc410f85a1068521563e292cd083645e234ac06d041e17fc30780450736184430787a30d2a04645f984a710aa27c46f182f1132a25242d0936d03ed21563e292cd0f8656c234aceb1007201e43d393088bff1e9415284870f4e141402281d1132a072c02f87032a1a0f9c942841f288207fa25bca670a121eb43d7868d090e1e9474086111d62038408c84f317e60f32243c2a5054e3ac41f8c42107e22ca43e0907287e308d478a8d7c841f28d4107835f90123762170c6031ad6026429b420fa0a2180c37d92cd07e21f320f7c32b2a1906561c586348317463c17740dd9ab6382a04cc111210901b600182e101322a645598aaf00da1a7c55b80dd156217c40c58ab506be4fecb7e95d515765b1c6bf892f1262015424384811bca243c47e8375180e33847518b8b08220624435418b8d3e25e4725886121da271498840dd8132000c03682e11f0a17fc55d8a9929763fe4510406d81322abc5598a99157a01b455a95c301ba2aec0c58ab11b824a2a0c5c09901ba2aecaea8abd00da2ad4559800305c20a7c19390e112762f9c3dc82f9147a057e0e082b281bb0264559806d156a17e455e800305c20a7c0a8830d1f0a2adc55886cb064e0acc87081ab1a0d01b604c8abd05c2000c0af95d51576062c1938ab3156217c454c869b155e26bc4f78969053e0b240368ce3242e24bc49485850b0622045e287d50e7a210c42a806f064e1e7c25792af01ba0b1a037cdf1108a12ec14c8297215501b616085f10dce1ba4037893d127637c45f38e890f72346417c883719720ad4159886f016a06ac03684c1108a0dd488d406d90aa2204193879f095a205c0e982c7032a083c03680dc80df0c9c3ea8c0b1c8a31b439e95e9163201bc49a883510f620ac0b98307030d062e04c800305c20a7c30190211479057e0a88e6702be318c307870a82bf399c0a886112375026625b8a3b096e057c001809923d61fdc82e8f612989) (ReplayFast.packedGroup 6 0x34ec60b813b0a6e5abc2124cdd99ba28d469ac6891fd533765348a31144a31b449d8be70c3a572a1ffc0d107fe32a63448a3480eb034403a86871a9a01b263ec53f0bfd30ee7c882f4980f13c427680e1077208a48ce8eb09627471427894212cfd213e3cc878f04d60a2a3b1c36d06d627e211dc6070c0a01b4603803b162501d603a823b142d01d6036823b1876034410a85090f5e19ec4278a4d1476290c51c837b00ea2b44574928b162a1d8a03aca431472290403a86d3148d213e14f86271d02213c4d880bb2c2d318e3ea8d4719d930ee11d8a349297157c60b48ef8da6298211dc06d01a21a246a6823a8c3b14fc50f44e99d62039c702423b84760344344806d0c3a23bc5788aab15b62c14a0b8ae7152e01d4364894b053e1ebc7438feb109e3a04274804512464d540e88119056202ca4a5ca6911df0344344861d047601b4477829f0f5e3fac3d2894b1dbe34c40de81b3068a184c030836d06d6033c15a82f9146227e42bd92150f721edcb5d86d325e527e6a4385389297011414f87a51d0e3a040e881ab13f2213c2bd859d0b4213a461d8945129657aa61dc5ef1821252e08c80b3043e252a608cc6d127a24ec4a08de517ce35b45e18acf17422a225e1c53f19c616f4364847b25fe445a427c29f1d023a1c3d282dd109e01e403b90e893f324b4b24811905ba2fcc2d08c21236a0a1c0ff48ef81a201b43b9c6890ddf3fac50c4627854a3f2a30ec7fd200517fe3da857394c21b4c52e423b80da39bc11d435f89da13c42ff83bd11dd0b1627684f11ab20fc211dc0d100da1a247f580452a1628620f5d0e114c10766204840708861292068c0d103b2285a068c1d9149e01b428481d901a2001c2bd81eb146a1ebc5249575127623e449e8d451bca29143938a3714760cb45218c351fe217c4019823b148e1b2c5c58b9f20fa081466090dc84773a1c5218c350be21bba0f5cff903b2293c0ec806d03d61a4c7f541eb81a20764003857b2aea28e449f890f008e3aa40368509067a168411d87ad10121ebca6f85af03d6189c52485732a362904244876f0ee61b2413d87cd2c160c54189844f02fe54cc07f8bab01f908ee51a81d980da36cc0ec42378d1a3faa0ecc0d1046e0d7c11d823700da0344003857b058a01141af81d90b3a1684872817b101231b449e893b1bca37c46a28be72cbe289c50c8e870f5a1eac273861d22fa2bba30ec37b0be22e846a781ab133a01e415182b3056e4f2c0a280b500ca130ca318fe92a9d0b164048d5684772a045788aff160a5c64573423781a2001c2bd82370c3a28941628bc318da546c49e893b128208ec1d2461d808a1a0c30e8be9144a28cc4fc8a2a97d31a0c04f49f9ab2e24fc487951b008a298c5148a531fbe38046d742c581a2187411b80070af628cc50f8a29145a1c9c50d95f1132e289c50e8323058918763418cee846f03440038ea90af601b42848feb0f5a39d411b8bc32c4a546c49e83a51bca27e430e8bcb959e2b54544903315a527e654f8aa5154629b436596de8c3b546cb12893d1a8a38349ca95df1bca24ec30e8a7b15c22a44579829506f62e844458e930dae330230ed51b2c4a24f46a28e0d272a577c4a08d6d127e243c6f2893b17960a5430e89f9151612248cf8fde93f323e43658b8b173e0814660888a8c3b3c5c8cf89f8846f1ecc5f48e87046e2bc45558adb15fe2a5c57385f10c3a23646f28ddd1a9e367c1d084f3133a0384491461d891235242e1853b02de187459487c3018a5a3230ec02b07d908de11b8a7315a22a744db8acf15aa2a2474883250be23fc41bd893d21ba074c6f2861d0c321b8466042c586f612249338d750be224f40e986e121ba3794660861c846f08dc5508add2ae62bac546893d127e25041bd84891bba243c6b685c307c23cb47149000846f08dcb688a9f154a315453687271aea1b246d8802b074213cc4ce80e1128908de34d823714f62b84503898115223a442f8837b127a25046f28d6d174218647968f4b058908de34d872717963a44192893d127e25046f2890f1ada08dc2f88db10ddf0e8427980e1006e353c4ce42379fde25d454584891e5a3d2c6ba82371e521bba5e5c72714d629d41bd84890be233341a591731282377436f86e11ada2f2c1f04be994d2296c52a8a5f14c61c9c5288e91127a24fc4a08ddd121e35b45298a5d06f6122479683e1046e2f2e80085c2844f3d24984420f86da14da068c06d041e034411385090a0a52240ec8bcb17d20a7c2d787a521de301c2bd8c6d127e243c5208eaf1499301e03696c119752fa6a308a669797083c068806d044e14141af81d89667089417948efa0ca1af629c91e10a65089e068940883b305ec9ca943904ae1af4a8d8d8281a3083c03680d1272a3b7c0ec85090a0a2f0ca8d83a5044e28ec5218a41145629246a18a38844f01b4282951b074a1424113857b2c4a24f449d8941047737946a28d6d04750e969ca8f228477546c0229395144e190caef8e0d1456287caae8e8904762b548198a888477337461d8f4b2cda2a441bd8ba1074a186411d8b32844f01b428285091dbe32ec2ae855f168a23bc96680cf0742089a5e1cbc3155523be9ca951b03da38dc465ca2b10530c9c16d41edaa360c9c0f642278a121414022948709ea039c03e816705e6089ca4289951195)) (q (ReplayFast.packedGroup 6 0x1b43ff87cb061a320a69ac1770af60b840368cdd0b6e05ec11b8cb71a42128c28d829f0b263a041cd87ad0ba2174c3d791530d2607cc159914505f256c43648b62996f2bc455e8f69152e2bfc5738caf22d232da690cc6d246224f266ec7ff0d2932ee5518ae922e22a3a5b1cc6d127a24ec6338be70f6e4e9a170c1770af62d8c02282e1143e51dc65d8be9149228f42558a291b2228e265dcd2128ed320ea64962485c336a41704b6380da05dc2c9851b1cea011cb6787ac968f1ffc64187ca85c3316c31382e1054e108448e4ab3878618d4220806492b74d7c351482980c611045a341ad835a2aca251ca29145a0b04513409997522d5c30195f9013214d211dc17d00da14ec2a8937f07f6543a0becabb15de2c1454a882915ed05de03680d10b6e05dc0bd823702fa4feca0c895b283a1ed417c853b064e337414f853105661e940ce903882fb16dc0bd82370c4e05f41538b570f4a14ec6f182dd047505f6a4d860f08422ea42a8839f137a2674b6e83d082ef01b40be855116c605dc65d834301022094190937f26f2128c30287a5053e0ba469a85390d0652041e14cbb80da05f49bf853b16c60344b219379197618143d2829f1a6a1a0c1e183711a422aac7b48aff15f228545824d35949e34861938cddaa3653243ea44a39242247c48c894d28e2248a0becb6326f2523c29981110a622d5c0bb806d01da32ec302841d082e509c3d284a307860a7c341805d1c46011c0be851b01f532ee490891f123225344918829875620a25b1c06d01a2180c5b1855526fe4214a86821929c64de420f852d08425a44b2180790ed12d8e0368ba916ae180ca2e853325da4de462d82ed0dfe34821e1c639049e18d20bbc06d01a2045c2db817702f608dc1e18e212832256c3bd87b492b724a45e2961e888f045c5f743c382ee01fc03e806d01a2095c1e1895b0aa215549bf86270432526c4f89221228603521e1c06d01a20e9412b85b702ee05ec11b807f00fa146c1e1853b26fe189c10c949b13e2488405d823b85f208ea1e1c15d00fe4fac81285e484774af43dc423796c62bba0bbc06d01a2045c03f823b02ee111c65d8321046e293ca8d83c2846f045c03f868312b615449bf81bf046d32ee08b964301d205b42ec8532888f095c313807707ff0a9c62d43a584ae045cb218cc900ed095e03e807f132505de03680d10476045c03f817704ae293ca8d83a506420f0e3ea893d127635145f394ab17de14ec2a8855526fe1ee441280cf27ba0be414f81c305710e9606881172c8603a40b695090a65095e08b807f0d061ea44ad85dd0aa24dfc41281bf01d205b411bc539285e1094302863882ef01fc03e8769022e414411b817702ba4214b4b8064847701b428d8e75008e5624036851b1cea05e408b80d12c8643bc28d8e75008e14cc3d28555053e034c07f423780fe01f43b481170c06414425185e50aaa4dfc842821929c65a42068c7ff0aa634546858311259a111c5b985e90bc6581c28d817c80db01b403a859f000e034428294e509e20e841de83b922da1fc43fb8b8920b60cdc4bc8df52c861c7c0a882a526f249cc9fd82f901ce08dc5218a45186623b45f38a4d0f7e516cb5d40d180da01d42cf80d10fee538492387a881a301b403a859f000e08ec1ff8b8901a2218476f83c304ae0a7c7f587a501ce1d8c5e0920902a211d429c819d1bea0b7c43482b884af01b403a859f000e0ffc068823b10c24e541d28256878708ec03680750b3e001c1ff80d110c2095c76f9395171232eca728d35074a35641e18e790a720b7cae74cbb8a121e9c073968708ea2f021d2ca5514be518456c8afd152a350c57b40d180da01d42cf800707fe2e2465d823b21d20cdc4bc8df527f64e5412b871f04e20e947598579087e27e41d08a010c861e944768d45053e243452d952728b603445544b8980fe2d7419c8b892db532f603f84e484af095c54f43ff8b3e1fc459886950fd63d848dc8b8108e227e211dc06d00ea167c0038e9f26f232ec59e8cbd19ba08ec6ad89c521d108ee03680750b3e001c74f8cbb167a3374167822507fe43bc11d8e6d13e1356e62d90cb05d22fca69ac59f29ca0b1427883c32cfd337674f859f066e25e4b2182cf21de0ffa65ec06d00ea167c00393791d3e1a0c7f58045197a337404081e7261133762cf90e9066e37d44b2cf6d12c932f69bc807f138a55a2654ca5f14d2299c9098a5c954309d436349fba3fe2a824c6c97d1386280c59d497592ea26ec4fd8b3a87ff4de43d2829f038a18dca6f8b46859f113438c4151807600dc27a40d195ca2bf454a85f122e501d603a80070af6034403683ff02a22634167867b18233fac50b42cf99521a1c02382cf147230442848c6d128235b449d8be7127a37c45268a41147614fca48968b06f605bc9a584c299533fac6a682cf1823287c636893b17ce29345208bc38a7e57124c6c0d107fe05440368075000e16842ce857b0d121ebc69a8505008a027c1678c6d178624ec5f38e9714610b3e540906d15e22aac56d898d13a6284c54b8b05059e2b9a5e1ca1f008a027c636893b17ce597c49e8de51d0e07440d58ca9278e2f0c56785f118212f0e63689411ada24ec5f38bc299532bbc7be8ae487ff01b403a80070b3a15ec0688cdd0ffa0ffc65e8d5b1952550a6adc7cb0f8e) (ReplayFast.packedGroup 6 0x8ee10f86031d921b1c78e836500f1026604c8f5683cb154c5a3409983ca1a043ff81e31f66163cb21823b083e02642aa82e126fd08ee877830b06ee05dc1c383910c6608ec03d41778c723c744c3817686ef18d431b8387130e41ac177430b861618e431a8cab0b910c2e1c3839120d601ec0f8863704774ee438c41f1930e4e820f1c593022e0e94b21844721de4dfc9d983c283171a04036851700825ac43ff817d00fa454c2e9964301da4f620bed30903ce06d470e910d0401035603680d5012905ee172853682ef0a9417740d582ee01b469f880302fa348406a818b053e078c3a3827104ee4e5417782f9228612742a8823b0af605ea0f1c06d02ee200c0be8d210316035412a8d3f03c60c84134826f061607c42ec849d0f06450c920822b2a3206ac5268a4f272a290c51c85fd174223844748b55178a23045e98bbb12621f5c51e8c0b0956162468c902d17ee021c1bb8b3a8bb305dc0368d3f01aa062c0be8d211006078c1378269061607c499186c90bb217ac2bd8a4f148628e42fe837b272255c22f5c29f0bd630ec159824f26fe178c2f487778a3655922f5d14305be014c22085348bb32c14a128d6a83e346b423081f10c1e450c4f88078861738f43c885eb2481078e04083d100da07ac17c9143093a1ddc2bd81e306164e540bdc5d902f62aac54b8ae7285a2be20bdca43147217f41bd8a3d18da33e40bd893c8bb32aec5548aef160a2a54a1289e483c701b40f59143093a0a7c40196b103c507ae14f85d905dd078e527808107a201b440187970f1e09940f182ef05f2293451c85fd14860dec67c8a2a83170354690817700da34fc0be818b0e3e1d1c5268a69147217f45bc8dbe83170354690817700da34fc0be8803031615ec0f5832104d209cc1378a4d14d21e2c3eb893d127637945f3877d288e1eb23beca6901020f4436487b705f229744f8877d14723a642fe477d83e20e7c3be478b80da173640187970b9a1ec22ffc2f90bab38543eb41eb831615ec06a808107a234840bb806d1a7e05f440181eb0b9a17543d841eb831615ec06a808107a234840bb806d1a7e05f440181eb0bab0c2c5268a69147217f46368b7912790c2e10f81f103c63844b488119061507ae3cb878f04ca0a140f190810e3622a4220844b05de27c43d182a528fd078e37b8e4f073e04449b0830a83170354690817700da34fc0be88030316078c1908a4d14d217fca03878303d602041e8807d00da500c4ce807916ae17543d645ff94d20c84477932283c7062c06a808107a234840bb806d1a7e05f4b2187770f161274a03830b149a29a451c85fd16f224bc0f1853b0bfd078e040823704f2078c00a8d1096f337946a28e9927991dde401823b26fe0844142879504f2014c3bb418b81aa34840bb806d1a7e05f44018a4d14d2062c19082690f2223be6e781ea8efb01f4040899d0df201e40e6861127f1062e036818b093a34fc4018bef046e14cc0888065050a1e4413c88a90eef38740f1430b9d92267403c418b90061e5c142937f04750356690817d02ee01b469f88031b82360c06a829f06161df43bb8343047615448a1818b22891dde3bb802b0efa01fc69a83d10ed6057423081f1133a01748a180772ce24dfa185c06d02ee05f469080d51b82360c185849d092e23bc1a1800b001e003498895ed23524c7cb01832728e22482477d143053e045c17a85d9a31e0aca185c29f1006176418583431ab608ec3ca855126fe17ae127914486170a7c401807f0616057402e85eb0aa215549bf851b104a45140db91ca8617045c14f8d5b1812419c17b879506164dfc5bc96068bb311840f88dcf2286580c3ca965306860a2cb38807681ab01b40bb8d3f1a4237046c188030bb223bc3be834300fe05743b5805d0bd6095c2aa851b01aa189c910807691df176403681771a423704401834302ba23bc2f5851b142d23be690817d02ee01b469f8d83149a29a42ec8343022e0c843c184470a764dfc47781eb947217f4521837b279e297c49e81ea91df293410c86c10f460bd417c8a5514a629741bd87b9125e488c52b45d980da05dc69f817d1a4237046c188030bb21df469a823b0a76293453494c50e8a28e42fe8a4306f63a644748bd31a5a28f22ecc06d02ee34fc0be8d211b82360c4018a4d0bb2378c145824b0f16092411f8c53047637544778a429bc701b46f184971f65378e0368dc110061e543648dd5047708ec28d85e29bab14ec9d44dcfa2ba393a2eccd2102ee01b469f8dc12c86200c08b8dcf01d205b42ec87ac9b9f01b44018b9a9b83163c2c994c49b0f093c1594d8382ee48940364d6b95762aa45778ae523d22a526adc28b047e09241774d3580fe0e943b54d2182ee01b44018cfe997701f404082711eda0bdc17793b703f532de3448ba697df17543d845d98bb22fba641c26d03fd2d8e3798603128d08ee2f495650a6505f6036817d02ed08de5ab821b0422509c03c417d8cf648920bbc06d02ee02520bdcc67197505de03681770b26163c2bd85b702fa14ec2958553047643940bd8237196e24e469082f9053e30ea11dc06d02fa154c9bf81770aaa14a411d82e18c06086484286c482fb01b40bb85930af60b8469a94771ab64fec0be8c8316c60a7c17c84a30566146c3d687af0ba61a4c0f991529ab705dc2bd8d3528ee))) (q (q (ReplayFast.packedGroup 6 0x1c5a287a526f60a942af855d104a05ec04a92cd03d6034c023839f0d3e21ec32a865306d20e7429c807d04224dac0bf827904961f243d3949890f72d140f7836f0a5a2db41fb469f843a07bc0038b450f4a4dec0bd809529ae157496681eb10f649c41ce83a104222de432e871f04d6094c364869f14b52de61088267188a094a5a3c72315451e2e7b98ada8d3f28ec34f8ab727aa1e2c57f469f94ae12ac3c58a5d15f217cc627421d800e23bc10e86750d3d27e632e81df033e5874956421d91de02540238b57000e1e946c085330d3e0a7c3d3811126d6034c10e409582f6001c33b809513f2182c3068609167615746f084a5104a00ec01a840496772d5c298948f007600d48e3840493f30254003867713f21e940f7937b077621ec33081dd073907be2ae92cd168a157c594821903dd27e6003867711de1a7a3c5c57f0f1527963d783ef03fd1a7e3d285310a661a7c9bd48ef8f4a576c5b887030f9902560bd8007012a18241ff88250aba2d5a1ffc60d0c1617bc8318923002e249c4a28917123e0a0e39196e0812b001c33b817b07fe14ec2af855d168a0e7c3d28293054a0a9c14f80950d660a0c43dcb4506d214b432d8b6d0ecd0a0e0038677073a0dbc0ee8283074219740fc871f035621ec5ba8a5d11de2a6454e8aab18aa308c67d48ef91de2abc5448ad309560dec88048ef94c217ccb708c4f150a152c97c48a98be645ca43dcab727aa2b549d18aff0f1731a467d47839b3e2a3a3beca9f15622b9c9c08fe48d672ca46be43ff8cee2d5c1ff85310a661a7e1b481170c8319847b6865a87ff19dc1e5848f012905ee00386010cd205ec9bc87a5054e054499086610cb627e493881dd08e210843b3417b800e19a40bd8fa887e7330c003432b8c020f2c1ff8b9082f7001c3348601065601fc04085d90bfa0fcc1df92d108d619042f6928716ae0e440bd92cd1c39190630088550a610fce04083f30bda14c22fec47108da196a2f6c55d259a457a2ecc65d08ea19820bbc177258e18d21f9c601268a21545ab85330a62044420f942315650cae00386690c020fcc2f685d91cce0caa2ecc6690c0217645a283c3070e128e9bd87a486571a5437d87d109461f144c3832b0d8917b630085eb90aa1766251853302222fb431a9379291d128e37d8fbf0c6a0e4496643f3800e19a41f984a3000e19a4300855d168a1e941e18397288649c2251c60116ae14cc0888bed0c6e18d443d944307ff58b433043f3800e19a4300934510aa2d5c04a94270e2221ea04ac3cb00721982003c09500da1fe400385170f590f6e19c83372989001e03680950b22001c06887f90fce1c7c00c8339066e2cb41ed83f30d664174638869f2bda4fdc00796ab001646a48da8d0f12410fce03680950b22001c06883db0ff21f9c38f801906722cb45cd83ff07e61d64238846b272a4fecaac8d6b0a7615449bf9399228a06ac0de84a31bca186c52144a3925e2dbc52343f386720cdcaf693f707e6003cb55800b235246d498880170dba47a21ffc5910fce0ce416e875908e211ac9fd8dd52ab10f6e04a806d0b22001c00c8339066e1fe43f38b9d222e11c4185c53902320ba40c587a485bb0ce419b8fb28477200c34496b0845311b4200409980c61544976409580da02542c680070a0213c490080d10452026414f87a506d608ec1de8c0f0616293416e8a4f1486546cb0f8641148d0b7614f87a51d0e0b74a4d430b8f4a316cb5490ee847701b42c68007053e480428089691ab215449bf85392286046415981b7007508a628080d590061eb204cc06d012a163400380d119521634900850126f2026460383b906be0ffc01d4099a6f2163406892010a0213c44b48d590a7615549bf82e10a7204649d6822906c60f0c3418a4d149e0c9c2f5409580da025403680d50a2e02644018c12813301b404c823b06160f6c5268a4f14865b8c52243db8ffe154c18687ca87a709144f8430b861603521bbc5f90d490c2e1ed806c847701b4b7980d483cb28c42518a3281330354036809903ca0c2c51a41e584760264190806d01aa145c34081e50bda299c53485d90bd6534c29d893b088e2f9c1a1808104de49143db82f913e243bc1bb801528020f4c2f081b90222019424c83910801176630183210bb209dc13793f30d8e1b2437f908508424dfc08885e105f253642ea45d98c0617622f6c06d01aa02641858a188bd7534ca6e893a8bc330ec4f882a500f117661a185932d9a538c9bf84468617145c0209589068602042f0409981320c2c11dc06d01aa08ec53484a314cd0c2e185807d0102026406a806d0bb217845278a4d1492483452e45e18a2e1a3402096b120e217848a945d980da03543ff8e2b14690c2e04c80d500da0c2c11d85d90d1a29342518a4e8bb301b46fc80d48617026406a8a3500da1a3402096b11f1e4c24b50953f03cd08ee28b87ff0aa61f2c18892cd093217b204cc099143107c6302860700f1078e2e4807883171814303807a82f70edc1c3807a813301b40f280d50d02062c0f18099010208ec0f88013054e046461d906705ee0c7c030937f084a05ea0f8d0ef06ee0a9410d82ef05ee07c408888a90c6d08ee0408603043e08ec13a830b06ee17261538c4886170c2c70343779e3a0e1c03c423b843e180c6ce82a704750c2e15281f127f1) (ReplayFast.packedGroup 6 0x9d446181cd264200ec58e836306d20eec2aa937f073a14e40698d3f078601cc0688713000e1974135937f0422230c69a825303924dacaad804503fd34d603e8d349a7f084403e88c304ce077478e87130392094c69ad10f0f493486359963b14760dec54b8c5395222fbe3918a8e8d673d64573409994d229743ea893b14922f9c6eb4095904a001c359866900e6034404c9387118602545f78b572ce2002c02990f297df25c43ab8fb292e3270421089bc8d6701cc068800701324e1c04a8d312c862fbc62286ff0842003c3ab89bc812b095cb0c807680e7001c039866f042a0254306860909ca04645ab81cd0a722cf4040841512e113962f68c52839b04640e68b56812b001c039866f012a13945ca9389000e01cc33784e5054a085435980949a2339b42994cbd80c239aa272c00700e619bc272874b0bfa196c29c83c52b8d13960398215012a001c3378d3102ce045c65e832111861394a1785390a660a4c153853b00ee0da432d8bdd0e3e29546568a690faa295c52e893d127612ac42280592a8132b63378cad0c6932f610a80070cde19440038d211a6132ce59e89718af208940a489f0904b0a941dbcb6b000d0b9e2f98723125501ce04a938b00e505ee1bd85f3196501ce00382e700e618241db817b023207368b2882480e70b9c0038cbd0cd219dc0398971054a005400388c309ca55240e68063167a34424b8c007197a19a433b807305ce0a9400388c309ca0034aa4897121e532f604a8073054a0b9c00386b39a62139646184e480e70254a248007012a32f40398cfb0a7214cc21f842506d21acc1fb4073800e19d433482e7012a34d408b811905d601cc5d486e5166d34d600386750cd20b9c04a85390a6610fc21086e50af24fcc0a3922100ee01ce0a88072997b0b9c04a80071a62348413a8117000e230c65e853906d24dea690c1171a4134c63208c2117021972690c007118614cc29c8e6d087e10842bc8c45028e0a9c687cc3b24410b9e0038d0f0cea0b9c300860902f60ffc2ae88249a1f001c17386010c121834305817b0aba324c2528825006a00ec20283fe85cf0254003960f05cd33ee13b876698931c8c36585f312571a8ca8987d485cf586449587a505d214cc29c855f05ce344c1b483f704ee1ace139866485cf0b9c359928500ee42d2495cc450f4a2c74174855f0a721acc1b48274812b001c04a866f042a590c62485ed18fe583c4954c49812a0854b2180070cde314c624874b0cb60f148ce807a99f32a646378a9c98d34eac56c8abb1a6e1372248c4911561314e305860d0c02418c4918927128a00e44a6803b125a245c29f857f23fa198a624c2152c86001c337892b002a0a945ca800d022e419c17882f70332067c33083cb1892313e0a485329893312418f40e981d2060c0b64c499c2634c2495c2152c86001c337892b188a2c7443d8369073a14e43a681110cba15e4133844d088a1e4a622c0390076198258ec5310a66045c320898386d200ea495d64317de1d0472789c102222f6a43dc215167a001c33786610cb61d347b68225022e230c986478395a62bcc3c18ade8d3f0f1458e43b7800e182c3068601130508765698ab515ee5aec495417b96ae001c305860d0c12180410e83ff0cee2cea04ac00702f6025434f83b72c861b948e285ed10f63984622487b800e02541db96430bda05ec8e2869f0dca21ec622d19d167a344c990836f087e15e47598c75044921eeb2183a521e611e6007800d02a10ede00380950d3e05ec2ae92cd076e0f2427684f50a0a36ec2f68478876f15741db8609104a17b21dbcb450aba07bc3d28825054a4dec1db9321276621ec13a469f96ae14cc1db85ed8c1618340a843b78f4a0a949909486812b001c04a83b70f46182c306807b0232590c5ab906716890ede04a808100fe05ec0038c450cea0efc644846b0d3e17b4b2183b7002a123c6499286876f47141db45ed8d3e001c04a808100fe311433a85d90bfa157c2f6817f0f4a14e49b5829f1c322862622c09502f6001c34f8c4508f2590c62483c500764dec5b54c4982f611e40038c45010201fc2518b53238a0dba23cc007188a020403f855d073e1e9415282a726f65b741e28b5308f1311673081ef0dc91a7e04a80070d3e304c2514c239eba2a3a609c08100fe2d4c2984a0d94b6298c52a8a531f065b8234fcb570eaa2ea4764807a812b05ec00380952c861a7c305860d13070ffc8e291c9007600d486d469f812a05ec003869f0dca260c33a8a0d17df590c1d290f3001e003401d81ea930705ec04a869f0dca14ec4c193fb28720b2c3da8e3112522f143d28c6d053e4e8c2a58a551bde0dec5bcc79b00a9260eb21817b000e0e94879800f00e51a7e04a80070d3e260c33a8a0d84ea0eec25142758cc2196c13a87669307260c50683ca9307025434f8809000e2de4a1387a50a66017c14f8983022e4dac711800f1742011c8374ba18cee07743304b798946001a34fd64302f6001c1d28ba900e619d40f5803b1d921d5c00641eba64e0592039c3cb02ca1d5c00695eb2bda047c98891b52d5601cc00b409582f6001c04a81eb0c161834304821d0aba3784252882507fe00ec943421d800e1824306860b16ae14c4a4783ff0076471c94341eb812a001c10e81ef0f4a4dec0f58675077649c20f5c21d03de)) (q (ReplayFast.packedGroup 6 0x31924f5ccd7125e24c46f888fd0d5210348bc853b21bd1f6630682a5001a4fdc3af89f886cf01cc22285a3000e0d9c3008c450c82230c0078b8f06c619740ee8f1c86cf01cc22285a30122001c1b389eb0fe21f6419b92d693d7024403984450b3e0d9c07685a3000e1f643af833700f239ec30583690cba026446181dd008e2cec4f5972096774c3429b49eb8222388c84747d9801e047caf592ad2d5657b400b8c450e3e17bcb70906286cf01cc22285a3000e0d9c3bbc75f00f20eec73d4367801e311401d8035222e14741b344458122001c3bb84452c1e001c33a866901221ddc03985bb0fb2182c32690630bda005c4a2807b122e247c598894d06f646d425593c914291f660488777000e01cc2dd87d9001e047c8d395eb2d5657b400b871f0ea62484412c5f32dc11f6603980070eba01ec34f8b3123891dde00380730b76004408c8b57001614e43ae841f082a2cc465945bb866e4922222c825012201cc00383ff0bde182c304860120c6005c493803b007200d44a2807900f65aac331871f2dc2247c59d8c93080a111425243ff988a03446989249001d03463ae83c50cb5024603980070ff2164400c8c29066e1ddca1f8073800e01cc048860b0c1a1824068811702d61e0a10ac0530f2503461ff80d1042a001c33780910c1218343d180730af616ec08c89eb01021d347458b710cc630843ec4a0d997a39b4a4945bb8c0218343059063124e248c4a28917125a14fc2dd43ff81a2001c141c66f2449078e5128a1d050628aa068c00703c619d40488601180a0ffc08c86090c1a1e8c03989eb1d1630ec17c80070cea024430083ff0c9e19dc30485ef00e615ec068830d259a0c3c63e917916e61e9c27980e1148628345154c95aa261aaa63ecb451cd93016039858f000e078c33a867701221e8c9448119001630ec039800701221804304857b05f23014068d3fb01a130163ff8553259a21ee5b9917883c701cc43d81e308e616cc5b8c4e70f5d078e00380910c12183430587a300e6078c040807b023227ae1a18bee90f7001c04886090c1a182c039858d0b1e37e41e581e383c6308467d866283c7078c956866300f21f6613685c883c758f413881e28f0701f403b82a717dd1a565ca800c8b9b35943e9439f88920e7a243d18f05e902460398007012219bc10a8095090e00541528b95001a164c08b816b1ca233244618e6d197a3422243c00700e602443378095042a15ec46184870e820d1c0e49371022217343ec8c4508423f1435f853b0d9229a4636893b17ce1ed453345cd9a622dc49564487800e024433788c3042a01cc243807d0b26045c3ec8c450b9a0da47e28b3d1cda089401245cd800e01cc0488487022e05ac10a866f1186164c04a857b0cb621ec38f8537081a3d0c6568a690fa624ec5f388f914ce56ac63e8a5a890f19bc04a8d31090e311400580990b91121e33780950026003c611874d0bc6173204ac47308ee196a048c0072c1e001c04a9619012201cc2bd88c3090e01f42c985a1022e05ac03b89eb0ece1e0ca2686690cea0e841b486951f8927ae0f78c048f0702540398091090e16842c980072c3201dc03e88c30af61d9c13a865d07420eec1b481e11f8a215434ac53b0aba4b3401282030d2a2af47b48adb15fe350454b469598da297449e893b1bba319c47c8695213e1e0c5514695956e4f5426e4487800e1e94b0c8073192a27ac66e86950b661e9c24349eb800e01ccb0c87a5192a344ca418d150b664c84a358c7513d62db41798b451a424b324f5c0072c3214ac29789eb06de34d62258ed09a2b1ffc2a98d15259a443c690c4170a6d32566228c230c821ffc2a983691a2a443c29b4095800e025433b963e81a3293406887b6984716cc9908640812b02547d447d982d205ac3ec4bef9f460bda5b8c757043e1b1c2e484210075178e13582670cb9034649789291bca2f146368aab15fe2be45739033152d026613682710cb9025603988c3192a173c3d7409180e6001c04095ff08e611dc32d8677012101ce0038073012a178c401866f0f52145c28080d10c121804306860b013207341e59063007224b449189170cc61c7ca2d8b47927631da04cc0d10131178e00380950c12183430585e3039a01e403b8767255a1dde33b94c48bc701cc0688007012a1834305809980fe020403d83432c8502560398007012a026433788030e96125c2fe87970f1e092c9bf85e90bc61ddc29a4099904a0262251cb4715490266003809500e62dc406880990cd21c4c015869f094502660398007012a230c040807f0bb217f429885390aa24dfc08c8e2300f602641e2836f03c203b4aad8df9008a0e7c0df8637049608025b8c41f0eaa5b4a1fbc1170d79025600380950cde489403941c984321be43604095904a0252069c9ed184502669909200812b01cc0688007012a073468980d30cee19a446181c90e264fec33a80990f4a29341fb811705da520c5b8853b26fe094c13d8a630f6a24c4487892f1bca1dc4359963b14760dec5f78a9696e3509c298825306d2502a1fbc1cd1a2619dc33488c30392034438985390a660da49bf83f704225464179409980e6034400388c3012a19a49fd86750cee0be43d282e316e214e429d840d149a1ee449789311bca23f4690809914862e141938af881a7025403980d1000e) (q (ReplayFast.packedGroup 6 0x36743f78d7d0fee1fe4475860321961d6caf187a49b3b4f6c16e8163296a06fc6ce86030dfe18da6cec163285e1af430283c29b0b180c0858115210a3c641544d7d808a2fa450b4c71833a1fdc022826b142e31c46be8a189b07004c00a82a91d0135f63f780a31afa01f4b6d93091d0e079a6bec7ef0146259486584710a7222448ec496592ca089a638ca1901460b7403e8163261252d486381e685bb4f6c19d8c21235509ae0ce87f70fe21fe42cf85a30b4a1f7c13582dd0806299a16ec4030a2a31c416e8d5b981e28d2638c40314b50b76201851516160b7430187a50aee134405e80c705524214a0142dd8a2a15ec4d68c7114f629ac8ea82dc98e314544d68c711ab61b2485086dd235e500c769860f122e4aa4a464d5b935a15ec0049109126604046b6853724c614ec2bb8d490c22183c8b5891f1a7b02f42694c718806298a585c8eb080714548a780c92c9a1454585802b0f5d0b76851853b2a7909ae0ce87f90fee167c3f8857b0b4616943ef826b05ba180c2bb8fd9008a285c5f48a1885bb28c451682dd080627f66918a16894f1b745134403944a286474383d11436287488b8009221224cc0808d6d1e62129c806853687b714447ec839324a6155c4fe82df894a1002135c19d0ff21fc43fb826b142e348c6ad426b84d6285c691804517d109ae9fd8a171a4628c45128a1b001245d4498419d84d606744bc8f611976233c3f38759222d09ae65d826a85bb56cc513426b943234f46c782dd04d606747438e270f561eb486c8dd90146168c2d283d105be1fa438f875b236a46a4005800f262257b4b55811f2142005c2f88b2a85bb06742018f6112f231c41ed819d080635f43f3875905b935f62d182dc87b7067420189791ec209ac14f8c5b25d60f6c638d0cb29890f6e4bc8f6107b6233c3f343db8eb20f6a467c5a3222d100e201850d0b225972201ca351a7a0674467840318e23b940214d3d9e4a167c3f384fb2b265a3a467c7eb0fd2432c2d2875b2989100e0ce8e871b1e09ac9ed8c710a221ea405185a50fca0cec1378403099a13444e8945088074aa42ab85290aee129436187a313fa100c029824f119d31c69ed819d1d0e0f446388603134236649ef4c7184d6067434987a905be1f9c7fb875b2a460cec8ed88672942058c26392ee85bf3a1c2d287e5067609bc16f84a70c27403410786c2894f26744f0807885bf4aa42948577098e1b0c3d1824f2db109ae67f819d18e2169482e826b23d65312135c19d18e21644974925d0e861fa482e826b04de09a47da86f92552083c266828f8a2a285a107d00d0c521b1a0cec20f00fe02042d1905d0fd61f9c5b38b810e3e11ac23894f90a6214e429d92a90a9e34f418582e905be0bac9fd87a5033a234c65d8fc3094e14444758ad91f1a2aea0cecb670e260a3c12981ab033a184c97580431afa144473f4d7d9afa360c5774d7da7f629349ca8d7d1479360e9ca8aeb19622b726beca3918ba35f44768acf28b62b4a6becb2b145934f610785a320ba3cfa107c20f1a7a1d943f385a51976445a69eccbb0eda3ec469e4d6586761f940b185392d5e1af269ec20f222e16949d8426b96fe1fa42d2833a841f32ec135820f25d21d44b0482692c4e1a2450b486b8c5200aa135c54f069a16448cc420f80fa09ac3f387e92d0e308465d8269066e083c3d28d851a7a21ac50b420f866e09a469e8d8f1b0a083c50b426b997609aa69fd075249532ee28a87ac894f1ea442f84d31a7e3452135cd85094e01f413b8f6d04d609c46b287a51ad61fac2cf8a31142e21ac14f88ea90d735ac022886b0e26356c3d581f7005606f4157943490d71a0c5f492fd0551129e50b886b00fa09dc7b6826b04e235946b581f10e261fac3d18a17008a129c1078ce705de0bdc2978cbb0f563e248a14cbb84d609dc65d911300561352107c0450f4601f46ad81f7033a06f403c93ff2552083a6adc59f1ab535ae2ac96770f9641d488984d49acb1fac2cf85c91a7b363c69e8d99146a356c435c51110d5356e4758a309a8355ec26a4d3d9a7a376450b48eb91d6297a69fc7a929be134a69ac5a31851348660c8489205d2ed63408bb49a2b1c4c0154bf18b462fc2688cd6f18b9225e44b876e86cf19bc1b34d09812a17f429c4ceb8eae33aa67dc3cb0c8133765c88f1d038a018c1cb4cb38ffe1ea2656c723156a01c45474c058ffe3c4a5b8c5fd06d2190259dc0071a6a00aa599c42123b12c46364863527f5283685785cf0f5527ae3ab86c693cb00ec01c8079188a198c3048766892314e4298813d2ded024600380730122169419c8f611c1e00643f8960f088b045c19c85a500fa2fbc14f85331a222cf4599409180e6001c048866f0fee47ac82e83678e924ab2048c073000e0244222859f0b460d9c33b86690cea27e44f28013054e04640058b1118760cdc4bc92d705f217243f887a50406283415b85ef016a02ec51d93fb092229344f58a2a93f3005400683cb0ebe3afa4f2c073088a167c076800706ce19d433b80470b46531419b807925ae182c3d388c327b2285a1b3c073088a168c2cf857b0122001c3ec836700260a9c08c800b18761d7c19b897925ae0be42e487f10406099413680990cc617bc30083a1079627944d28a1f27f6046415380eb016602d424889f913d629324fccab52d76) (ReplayFast.packedGroup 6 0x6760ce891d201a0e742d185a507fe1a54a2187490c824ab473d916b00f20464931491d8c020e349bc8cdf0f490e762dd9523201a03441ce43ff833a00e42d185a51e861f64a2186410c16180448e9179285506760ce85bb07fe1d243f78339255a03446dd8de38a622d5c4fe4dbba55a4aa4b0783d380f6046429c846508da198c0f082890f2609441e940d18c1603421ffc19d07fe16ec01c854f17b214c45ab811713fa4dca6d6c60126f218d41e187a5252e509c66fc2a718890ffe0ce85bb00720ffc2ac85330a622d5c76281171f6627f62fe860d17610ffe0ce83fe91bf4fec3f2ca9315ae2bec46f8b0087ff00e4408875d0b7620347b09372833b00e42d185a50b2206743a483ff255a1f8c1078dec8caf12843c9421595ea2b8c3698b00841f4aa42ab852b04220a14250821505e507162c885a50b4600e430083c30c7225cc32092ab038a08a45c781dd266d0676107819d2495083e01c85910b4a168c406820f07fe0a7c76287e519cd083e2d185a50b2220341ff875f1f65067601c85910a4a06742ac8ec50ab2168c2d287d90072135405e820f07fe1f9432b420f8fbe4ab403c860b0cba0774525419d8b4616942c8880d2ba60ffa01cc9fd033a00e42cf84fb173241a41e483c7041e2fc43048753169a383ca5e833f184202dc51a4bf191fe109435e806123a5083e0ce859f20d20f1c1e484fb2c1e2fc40e68eb08073067401c86090ea62fc468a85a30b4a337c8d3944318ea3bdc10786c09a2b1d4c3048e0f180e3fdc1e590fd0cb64604139944c99bf00e45f8819d169a1d4c30485a30b4a15dc4fc91a709aa552c05594e697e306744c9cb4d0ea618243138979054e31c44e08229132525ce2d185a519f524762ab855922d61c4c0158640919f0774331465792e624721ffccdf25590d7e14f89cd0612090417a4039833a00e41af86010cd2023c1c687a5098a4d640588c4503421764a21866086bf00e40ce89c5201a195c28a84c526b23f14080835f0a62168c1ff87ab1b1e34521ffc9c5008a0ffc3f893fb149a1efe8848a3686bf00e4806819d138a195c26285152c1e523c592944306bd195e3d687af0fe234521afc19d2c1e403426291790f7e1d7c19b807912e61e9c73d4039833a271401c835f0c0219a41e186350f564aa43f884d50e321104aa5435f807206744e290d906be01144678c071b7619dc85787ab17e21fc403e93fb145a4c246ea871f0cae1e945188de10a7613542998fc3055e080413d8a270ee236b4485945b1a3937861a08931121e28946798a1c9bab1fbc0b186bd0a72373e1b48e7a9b9b01f43f781630d7a14e400a860b06d251326ddc35f142d356e52683411262243c47e8fff2a4d32f67fa876e987f0f2c32d4bf1833a301c978855b0aae2fc2603c75d2bf92fc6b56875f24921f9c13987a70cc634c45bbc60b079527163fb8eee919f06741af88ce91d7182c3d24039833a583c01c86010cd2023c3d288c307861eac28a82a71e3a4aa480387f70fbe011499b8bb10b4a0774113403986be00e40ce88cf808a168c2d283ff142d1efe2d288ce87ff19dc85787ab0fee1f7c11381dd016e198c305898e87b71d245bf403986be01141ed8039033a28d446180e9936a4a2201cc19d0b76436433b87ab0fe21fdc98481db07fe00e4074860b01a2156c58e43ff80260a9c08c94ed01d62d5c26380b281d300e430583ff0672045c07443db86be06748578a1686bf067428a8403215e28d2135cdbb22a508a62d185a5001d06760ce87f70fe21fe4135822915b20f6c1af859f09f641a41d087bf181e29323dfcafd15de2bdc3908a9509122f546a2890d0ede4fec73a8a4c86bf06743f8826b04520f6c1af8d2314990f6e4bc8627138a31c48da435f833a1fc43fc822915b21fdc5778abb1dfe4fec6ad8a66845309ac0ce87f70fe208a42cf84fb173241a45c483a111d60f6c1af923f180e0ee42018c0f187e416c9fd93ad14860cdc10d82a51bea0bbc38f82f9197a1094298853b0f7e2ddc49743db84d608a42cf8b99033a1fc43fb8b8911d613ec3fc82c508060f6c585ce75146923ae4bc862718e2416a1edca6314be296c52e910714a62984a2d890b1a7108a6135819d0fee1fe458588eb0a221a041c9925307b6168c0c581190a72471c11448eb84d62c2c9bc819d0fe223ac62d829f17e123ae585819d0fee1fe46ad88ea9b83145473a4d5b84d64de40ce87f1053e100c3d280450c0a2fa47db90ef01d63162585cb0b13fb14444fe84031ab531c62d18759083e1e2429c860f2b8d2c2e0ce87f104d631c420187f90fee2c2c3138bf1938a25e45f88fb30c1e168c3ac87889b7f002c00780349b7705fc09f92a4938b01fc4e24c7184d606743fb8045142e31c44bc862703ce36ec50c4bf192f23edc48e8fb302322fc26ddc29f11a61e9495493090f4e21ac2664c7198e228a26cec48911ae242c7cd85c30b8a33c42c08ed898e328640ce87f90fee09ac14f8a2d18e22abc5448acf15a632746e688ec98e3287414f87f10fee4fec6389193145531c655a8d3912163734558426b84d6028c6388d858a2a1eba638c26b01462f940ce87f1146209ac0518c710a221eba638c04504d6028c0ce87f718e235f450b8d9d0fde36ecb6d86030f4a361429c94b50d5e395a6ddc26b033a028c0228c71142e))))) (q (q (q (ReplayFast.packedGroup 6 0x4aa405680390c9a4c3c61084a107a6133c134860b0bda1e4c35e80a9049e42e4ac18a4a8c9b167c60344cf8aae0f4c305864f084a49ea1e9cdf51842156c2cf8665078e561c35e439d833a07ac08d87491bea167c298900d10cd07ae0ce811b0e9200e42cf85bb16ba4c3c1e484f509da13f46e2906501ce52d40088e9507a5071608a86bc833b06742ac8039023602b40e2419d833a07ac08d859f0a6214cc80692f1226605842f68bdd09e20f1c01d84fd2e0a018c3d282a1200d06760f5811b015a06742cf8e4b073a0344a9197031c850e762cf8e4b015a00e49878e070ab238720f5c11b015a06742cf80390b760e74133875d039a17b426785591c221d746dd8b8f03d5133e2998b1d022e1f62133c59f0b7600e45ae8811255a15646f140ad8b3e54b45ec93e3015a05841e483c7171e00ec5f893f71be9067601c819d0ab2071608d859f27f614ec408871f0fc9067608d859f0a6214cc8068165033a194cace943c833b167c26741658b3e14cc29880390b762d5c08b8b5302a21934006875d1021046e133811b0a9e16445ec8b271752383c0b183cb184243f208dc2670ea6182408d8165033a156ca83869907fa510c0e2419d84ce06740b28e0f1fee1d4c3048b2710ce0f2c0e2c62d0cb505961338b4d0ea618240ce85a30b4a15dc0e28b070796059431680ab09a9046e13387530c12067408d8e0f0fce3fdca918993198a0f2c87e865b184209cc339878102c61b04a5a821703c1264e70788670d331d4c3f3803907fd046e13387530c12067401c85a30b4a337c2bb8699224625c408d897292e31d4c304897108420f2c87e8c2104da43c43c086c092e318244f58e8304de43c234cc5a30b4a27e413386090ea615dc66f819d0072264c1e58699002610847ed89709327433c320469987960d8c4c9924a84cf06741338b830d32395c714854f116a39ac2984e578e92395a714ce290d3218043d28b8304ce067401c8e071cd614c429c855b255202c46e483c300fe0e34a2189d901261982735c6010bfa239c31a8cab156538a634c86011706099c0ce80390ab214c471485fd11cd1a66133819d00721a642a78bd9116a14c4080900d10ce1fac3fd93fb160239668848a7c91bf1fac3a4880c8d331a642ac853b1cb21c7c3a4803911bd39665c18267033a395e72587ef180e395c3058d309caf1fbc19d8c0704e60f2c3314e4b80fe3752721c7e700722032658cafb15c632c458049d99c7a276403b4e3d8c16183403b4b83970619b401c8a4a9c6f00540cd9705088218ea316c62d005538a62998ec525e2042ca344e1d8a62020403e88e725e12e0e01c8e951705381603f81630d7a14e400a860b06d2424a5c1c039170614ec2ac854f1c0a00e41338b830ab2153c4084e078ebe20425c1c03904ce0674298840d201a1a6445a93fb099e1c7c57a8afb15c62c0453e8b83229134769fd8be711f23504a0e8d1d170a5a9a6a0cafd15ee452457248b58fea2d9a34cc2670a62403401c8dec899f219c3f742678d32099c33381c484cf1a6445e8749007216442d285a30af6067445a92ad04ce14ec954822b1a81099e34c85a50b461d2445a92ad007216445bb819d02360f2c33182671bda0e644b384430f25046e02380130c162dc473d954b0a6e0d8c267811b26d655f42924d4184aa26144e58a0b15262ae457a8ad715c62c042f98341125e24cc6f28d6d08fa16fc2de846302e63c1a45ac0391d2a1a6601c85910af61a640e288b50a7615647034b778ebe077432e8b770cc507162d185a513f218040e2838d12e522d634c80390b22168c2d28e1d0c160f2c45a875f1a82198c61092b09a8300e42c8819d293a14942d18e1d0c160f2c34c85a513f21d7c03c8663017a07746a0804726d6043c8474e1d8d3216942d1819d12e619045b8836305851a6601c857b0b221a6429d85591c39388e1518a649c3b2a4c57a8ad715f62c046a486cd2029381e9fd8a9315ae2bec8518b008d3300e434c8b4a916b00e45a546998b4616944fc8591033a00e434c860b0c0221aca9b88b500f11a663af85a30b4a27e42c8819d00721a643d28e07079638740b24699833a388c01c85a30d321c4ca77802b07960da41614e238b4616944fc8591033a00e4a4e87a5132653bc34c8e070b6a387605580b11a81381e009838d1d8a0aa24c9c98f06c60da4aa5805a833b264c0ce4cdf8b4616948d3419d8072067474a8cde9b77182c34f800e99bf067401c8cdf0b7636ec30093790f4a0a9c70385590a9e20443ae89251c2b00e40078e11901a3d82703c7a5053e0a9c2dd8039291e14c429984d5099a2ec408b811105d2033400787eb0a1e19344064dbb99be06746dd802b201a34943894dbb833a00e434c8cdf0b7636ec2a78bd90a622d5c08b92a11c033e9c4fc81db0eba390a6ddc03919be36ec700853b0ab22044702c71f11bd380601c8cdf0b760674298853316ae045c32688111bf31d749b9464d9bd61e94306864d2cd61fbc220937c9bd70a942da4dbb99be16ec01c860b0d3e003c7b0811707fe14ca66fc0391696337c30087a5054e00e42c885a50b4627e4754833725ae01e41ff838d09aa133429280c7101a22665f687cd113207d266fc5a3033a00e434c8cdf289e00ac435896729de08a266fc039169600e42c8833725ae37b41ffc5591019) (ReplayFast.packedGroup 6 0x33421f8c27d023600e4b158979099e0fc43f2cc4326e51f663019581210a18cc0878ef125a91eee03f87330ab64aa42ab8e4f1ea212843c9823f0492091c59b859700ed12467a88081083e124403d86c31d6e030c3c4d1032a991cce5d485310a66106c0858e4f2a611a665d4952325e117a608d827d015a028c74385e9007243a440691bc8bd3156434883d28bcf180c1e144cf8eb2107c5c68c7089532ea429983cd02c22f0224bcaaf1b262b3a1e7c27d023602b4593841f0922155c1e784a91cbd0fc62ac87032a2d0f66056827d023625e4051875b00fa00e4b43880d07a71564b818ba92a460e54b7a87d0858b1e7c169427d8072046c2d1859104fa1d0c056808516962bb47dd8a7d117a2c041e9859f0b4a2994762837107b208d4b338925058a180c6cc42c5a01a0e64361844305890f6636486f328522b8c5aa91ce87a7156c95485570a52393c250835b8d8608fc3c942c584ca1e4a13ec0390b3e164405685a307a215ec08d898514162a4c5a58ad715da2ae457d875b075612240ce83d906e226745258a651d8a4aa429485771da606f430880530b2e24920cec3ab11422e94460901f195e3ff4271872925c9046e0ce80ad0236153c2988d5927c6067408d854f0a6210345ec88b5015a00e45498af515da2c0455c83d315f61fec13e82c5092e239c1ad8751269e179c2878a2e87a717e439086cd12b63272162cbd9022e153c29887fb04fa127424b842516a60cdc723427d8ff62f642a793c10bd2143cab2411b84fa00e40ce80ad02363cacb47411b84fa00e408d8b01015a2bd40ce83f1010a0f4c29d92a90aae133c5718a65126e0a7c49787a51bca45ac4f6933b03560b1426389cc87a702b4298853312d2356497b427d815a00e408d93e1010a09f422e86990ab64aa411583d30e2a20e40e1863d0f46532c15b43d38a762c045498aed15722bd456b8a0b13960f4c5714699833a00e42988ec51c3a239c03f833b2971117601c8a6484fb00e4056811b27c2021455c8b0115da2b5c57a8a931416272c0ce827d0a764aa41158a6507a62b8c41c8d55253d0f4e1d58937125e24cc6f28d451ada27b46c98c3108c61cd4399923510ca2c6213ec039015a046c9f08085033a14c4299811108ba37b208dc19d015a00e42ac8b670fe614cc2988d5907a62a4c5768afb15ea1c8456b84890bf2282c4e58ab902360eac64e86d10d9e41fc4798d451ada24347ef827d2002170c7cd85812319195e2448d2a899f4fa49bc84cf02a218141c683c287e300e4406881117121fac8dc8b8129e611c427a84fd07e1193614481bd0401133e08c81cd209a14e42328793047e09244f8445da01a523cb1087150373181c0dc863687ff2fb403287cd049a18da1e9d2f712d1086e1428656841f05c467a419d8b22168c10d855709424aa429d819d117a00e4056859f0b4a02149b98a9315722bd45808aed0ea20a1410783ab0bf2589c3c98a7d05fe1f8c36482450f7609e4452892e841f16442d18751066e083a10dc21b033a22f42c885a50b46167c0568039010a4dcc5808a7d05fe11741e99359071a0e5408084a107fe1236364910888bb299476283712ad50ffe3a88793050a019408781f12ac601e210dc19d117a16442d285a30b3e15ec056803926e60cdc10d85a50072168c9b9819d015a02142c8859f26f20f4c7a1838d22f201e21e9c4d5099a149406380bd0e2a4a7c31a421b96022bd4571821514ca2a4c5768ab9075617e45058985053e3b1422e8371118a23b48f38ffd2316138a0fac2a5001a086c9fb82ee833b00e42cf8591015a06742ac93e0833b00e4056859f0b224f840fa819d0072167c2c880ad293a14941e9837115262ae457a8ad715f6371c57643d39d8a1354aa580c7017a51a45f686050c0e1f3469d966a83eb16442cf80ad00724f840ce85911d52167c056803926ae1f8c9bc81f506e23d0c1c691791242005c493894d123e371c48c41f589aa133429280c7017a2fb444c81f51bd601e42978bee84cf1f1c3e596771b2e41220f5c891220a374c750419d815a00e42c8859f15ea2bec57186cb0235059683b87ca82372a4c55c8af515ae2bec8c98aec815b046c2cf80ad1c1e05947fb819d04ce07ac33390c9098a4ef2133c11b015a3b9c0ce8609198a1fec2cf8e0f02ca3fdc3a9952304ce156c95485571c9e12843608f5127e608fc0a8930f0f260574339923b142d099e4338e0e833b046c05681650b3e06740f5854f0d3107ae7078609164e14cc43381630c5a34c20cec0ad0236167c70781651fee548c4c9854f2a5a2f6427b816729e105963a986090b3e16ec3c48b5d261d02b608d859f033a180405687490cce37d463f8e4b1a6102b60ce86010236167c0f5875d0ebe059413392a90ab202b473583c311fe131427840ad823606740f5875d0ebe05942cf82670ab200e405692a90a761c7c300862d0ca649ec296848d038618ec36487e4873b45343b742678c021e9429885332aa238dc05892f1264256720b2c6010f4a02b42cf9379054e05441c68dad02ca156470a41eb833a046c05680392d0e07ac1ff8df50c021e942cf85310a663874433816301624c3c31689fc83d702b42cf803904ce20442ac8164833b046c2cf819d0e9237d40f5807d1c9619cc70241eb8236167c0f5819d0e9237d41ce900b0aae)) (q (ReplayFast.packedGroup 6 0x269450f445d87aa28ec21ac67716ed09f613e859f0072000c19b8a650b4a117414f87a5086a4a7a22ec57b15da00e42cf8ab9154e2bec57a85f900060fc45f38c1915ae2b8c365928b0c362c040d583a6886b04642e48bff25750e9e14f830d056509f6532827d0b3e16942d183f5149619b45bb427d8072167c532827d14fa2bd457185f3154e2ae43af857b0303060454984ab052a20b41d083e31495060657a8afb15c61b2c5538ab909562b5c50589cb130a0f54819818111c223a460c853d0a8223046b6890b09ba083e24483a719e2083c2e143f58c0219ac32083bb269909f63af8337053e1fa44068bff023209f21f8c721095617e46db83af0762282c4c28b3887c719e4467435b98aa2a920c0ca9315ea2bec56b8ae3154e35242779032820b2d142958b6c815b2a148198ab080ab2f2c54e4039815a015401c85910ff6449201cc3e3255201540c087430ab6393c7a8966307e202b4b0a845d007201dca9882a3018602cc0b387ee8073060401c80ad00aa124408283e30e864aa42ad8e4f26e6125420f835a87c706041f880550e861ccc0828b27015a0f8ca6d911687c70604593810507e201543a187331f6504161f88039015a015424881812c2a1d0c45e807d12f20fd42ad92a91c9e10d4b318105050a599c3d1852d0f2601e41f18a65018602cc94880ea87c713e427684f107c650ea1fac3f103022ea402a807d07ea02b2297c07d0102383c3048d3087e300e45a5818100aa0fc49548529020910d6727957e87e30fc42d28181015a01541c283f590ce44bca0d93af00f10fc601c8055030222449548529020a2d2a0c0c039145e060422e84350aae0fc426594f500aa13141fa95510ea21d3c29c88ff269e27521fac18108ba10d42ab83f1099653d4afe818108ba10d42ab80ad07e2132ca7a803900aa12441fa942f0fdd0fd61c28bf10d7a132c2ab92a90ab605fc6e496ad222222d414283f50f25133e0b183d98d3214e20c0c039145e0f6422e82a300aa22f405685a30b4a002ca6d818125211246338808487b300e45a580ad07e20e3c1c2845d0b4a168c2cf805500721d4403c82a103ea532c1ec855b25520a1445a802b0f26423473e83f5222228ba1ecc5a30b4a02b41c7838500f207d4a6582a127764d620c0c33707b1015602a8591015a2f6428584cf0152411202ac055015a00e41f88393071e117429784cf0546060445285970d22124408a80df145d12460058e690eb212449544691815a0fc41c7845d099e0154297818100721d6c40845978b2e1c720c0c0110ab21a440c044cf815a0fc422e838500aa527c1f8845d0a5e256c01c8055099e4dca4adc055015a0e141c7895b099e0e4c03e89790eb601e4a0182a10e3a094412792d50572132c299452f88ba02b41f8838f00aa167c2d185a512d20a8c061800b0eb6264c8978ead016614bc08780651da6165e128824f0b2d264e9548529116a3b4a0c0c0c3015a1564b059079225e0604b6a8b2892d300e45a58055015a0fc41c2838f08ba256c2d285a307261d6c03c940305421c74127913e92b71564b058e87211122964bc88a4923f293436e8a48899f133c44c491997ce571245ac0532535210636e85f1108122962678c430015226603f841f23b1225634292e2912302b4266851310cf00e4517486595ee2bf47518aee8fb317cc35147bb8cd618041e1469988da0da435e45e9837644d2259c337194d08de11b90c080ab00e4056805507263c8422e448d8c021e9202ac03915ea2bec57185f307e20dc402a8435815a117401c94db145d0fc622e80391e4202b202ac53b0ab20154580437f86fe225421541f5a28607d21ecc29f19cd0f4e21a84310b790f4633c81dd0eee183432e43cf95ee17cc572437987760dba1b9c5ef0f490b5e69d87cc84fb1e94115c60b0c1a01e210dca6114c638fc533411b8cf207e2056c0ad023608ac3a1827d0ff61f9a056c11b04561d0c056827d07e2028c10d86030de6055478d86c10c6e1e4c1329102843700e408d827d04561d0c1f880ad0146086c3dd8a64843700e408d827d04561d0c1f880ad01460b5c2ad92a90aae393c10d849114c9086e10d937285af046c13e83f10d3108ae115854f015a09f41f880a3023600e41bc82d706e50de6115811b04fa0fc4b8b854f164e00e445a8b0117b204045d48a7d26e61d6c1b98603091a56021b9c039045609f445a8b0117b2040457d83f114fa2b8c36e9108845700e41f880ad04fa028c08d83730456180c16b855b2552421431b81c314c90b5e5d485310a66106c085811500ca42140dc892484570dcc0a6803915262bec56b8489015a2bb41f88a7d1416272c4c2811b0d362b8c2f883cf0a764aa42ac822b16021b7402a8cb10f6a35fc1bc892912661ca439588851ada2c6443888350b8a0a54106830302460b5a1e7c0ad00720dcc03f827d02362ea425495231bd90dce08d83730c060f3c59387592c664aa21e7c11b06e6180c01c80ad26e60f641e889a1079e156c95490852ac10f3e056827d07e2028c08d803926e61d6c729853325e21f64532437380720fc41b98081079e17a45324373815a00e45768ae30be22a4c57d8ad709120fc453e827d0146282c4c2811b26e60f6455c83ab07a61a64580853b0dba015468890a30f6a0a541b987290b0224bc8ee8d450966) (ReplayFast.packedGroup 6 0x2fc435e804709e2177c29344b395ea2bec01c8aa700fa020457185f309662bb46a18a930a3f13bc5f884f109f3141c51744ef80265b22259caf500722a9c03e808124921d7c24d8273152607c48198bf111d22f045dd83a11b3d126e03e808124921d7c1e08273178207c45f8449197ce221c1fa445d8c1214bc3c093f287eb0bfc7af43f395b22b4c56786d322110fc630088cc87d706f415c43e58636471c14e852308010f8e03e8b3300f104de6dc813685f729ac8198a7482372d14a13409784aa041401c84d7012e0bec576800312f20cdc08d87510fdd0d160dd834487a32c0457a85f9095614fc50589cb130a2b8c10a928b23be24bc14c829718ce01bc1b3884320f6468a08dcb0115ea2a9c56b8a0b1396135c57d811b162e461c366857d0b0224c441088fd116210ac7514373972606fc03243678b0225da17dc039012e135c03e8081020a492470385bb0ebe09cc0f8812d05f62b5c5538a7d15ea2b8c5808215095617cc29f91e485f74924139807d010218242978c8712e104de3a88085026d025e26b80970072000c114c10514ca0a7c1868228826f1fcc09b82690f22252c6c0429da38e4cd2114c23709662d120c0c6850bd504de3a887f30fd9025e04084d70ebe0414924827300fa16ec0f8812d026e12ac13787e71b72095456b81810b0215f44c289cb141629f457d8ae316320a5411480971ef207d457a96a90d7a50c4087891502fe23848198a93145e387c52542298102135c3af807d00f208a44fc428d85f620d20f8c0130c16077c332418195ae04dc26b8105249209cc6dc875f0b7600e4040828d002604b453e81f1074243f4a3e818083e349242dd8a7d052a020426b875f04e636e41468013025a2b8c57d84ab09ba2324640829d15ea07c4525429d8be620b2146c4d7249209cc3af85bb00fa0204115866503be0f2c114c3d1149507d630486c1250a1f04aca41df86d24762096c60125b1041601c857b0b3e168c2d281052bd608a49888f490016047c0068035095600ec0ef800706ce43f400b892104fa5aac0fa91b527922dbc0388a15126657b41b88d6d0cea04b213ec6690c0219020fac1df0fe2041411485a50b46002c0068f49007600e400390fd12420d9c00b80912bd6047c19d87e9222e1c7c7aa95ed07e62094b5541df820a2d2a096cf1f0809041608281df0072001c13c859f147a0a3401c857b0b3e168c2d28255020a25e43ad81df000e18240fa960921e21fc413e812d0072001c13c8a490072001c13c8a410a7e2fd449789331be2319c6b690d31a9216f41b88a3908f63f9c943412d94e6268c4f18a7b14de569414e83a11fca23146338bc717ce2364785812c853b29ec77b864114ea475433a8a6b06f6482c6a4428d820a077c01c800704f207d487887f1149909f601c81df000e041451d82798c1219dc67541f58072001c304875b0b4a168c2cf827304de34c487e86c70cea47b20efc0390b3e04144bc81df000504b65fb8a7314f629fcad28f4b21a6118c2de83d31d8e04b480b41df8072167c08289790af607d413c8ad715722a9c53e8b01095614fc5fa81df125109e63ad87f31b7907d657d810515ae00e4553859f157212ac304875b0af6077c4508a4b29de0e840f8c60919d6077499b867915c6367c54941df91822ae430484dd074253bc525411b95ea2c045538ab915ae2bec8c38be707e104162d1803903be1d4408280072c121fdc337827304d2307c331962707d63242082c59f0072046c0828002825b14fc7a5846322b5041609683d50b3e046c0ef808500721db412a857b020a272c5058af515ae2ae45768aa7160214fc2558a6503e22b8c945892f126637c46338d6d1dba3f942de8463076238220f8c27d0b4a168c0f88da3107207d41a2412d83be2994146811b0b3e09542bd8137130a272c56b8ab915da2a4c580853f22e223146338be711b21ee42318305025904de01c8aa6820b0cdc08292c4823716942d1811b026e0fd4532411b8072167c0ef857b02360a3413c8491172a1ddc13e8ae3154e2bd456b8ab9160229f42f9829c84fb1d4419b81190b923024132914309361e4c029844122f109e60ef811b051a00e45718aa703972b5c5498b01042a0decae08af48237077c09b8491146a2e5414381dd02361d444ca81cb04f2093c3f18790826f167c0ef85a304fa285c023859f0072147c2d285a322a605fc09b813f00c2050c98085372d8a39f213ec67316ed077e13e81df00720244003859f06e62a949ea8af315c229ec2f983e3134a28b21f1ca9106f60a546fe85b90a76553c3648cce83bf00e4003875f0b46167c33486011dee13bc32e81dd03be3c74a2183e5011d0dce01c827d000e0dcc1f189a514550f8e2cf8039000e168c21a8a4686e709f401c80070b3e168c048845d0b2e13e44d28a170b3e09f401c8007134a19d43af8091181e1eac1e881dd07c60fbc0fe87f1054606ac9fd8373144e186c4708b551262286c0048cd289f310d451b8a3d148617cc14a84f91471165e2cb8a350af61d7c0ee80b723c617bc1f183a125f2295a2cbca5714a6165c2f98a5c8b2f478c52e84f989561b2cac2445d807209f400385a30b3e1172277c039000e1d7c04885a50b46167c334860107ea3bdc698897328864b5c5b8863507861fc43d28cab059e42a222ec45d1506))) (q (q (ReplayFast.packedGroup 6 0x38c042445f8fe6117a0c0c1ef15ea2b8c2f98039154e2bec3b88bc10eee06045768d432d7a2a4a0c0d373030228ba3bbc0e3145d1dc657d81ef15ea17cc01c8aa70ee22bb428f8d43077a2a4a3b8c3c9078e0fdc9b947098e121e4a39acbe71d2e299a368c75902aa2042361c10506164de420e86908d731804333865a8d33393c59b4691812e041401c807b16ae2cf411289c918fa27c22f5d27d2ce511b623a846d061637d22e4c3c90eba4d1a0c0c3c909da2f0403f80e10a0e0602254cc430072038c2d18bc109525a741e645a381c6255a2cfc16702c60f645e0447994e629e453d8a75104a29aa1a2c00b08f105460018105012e073434c833927ee003c0a840858f76149a001c105010a0d141e88085068a041401c8003012e118e3048e0f26e63fdca5143e5a032544489d419f833e07821e8c7592bf90d160428097020a00e40f787e50eb2107c5c68b250a722cf4088811900ca0f4449241ef868a4dcc12b833903de0f921e8c60f169d0ec63f790bb0fd50d163ac83450fcd07be08b8cc903de01dc35c85c883df07bc4774345883e2c94aed87c104321b0a15ec29514f105de54a882515c9021601c82bd154e04140bb8ad715721a444628aed07622bd400188ed11ae2c0429f8a0b1396261453283d10c2a118c49789311be223f469683710b3e2bec04285a3107218d431c87070689168e01c85eb253d167e8bb86cd10ad118e29f8d190752118a1e8caf50bf22c04255853f1396261457183d125161cd449789311be201bc47e8d2d115e10ac5c242bd820a00e40bb8ad715722c0457a8aa70a7e1a6419082bd14fa0bfc5fa892f125237c44428d171396261414a82d305a23d4c092809b0412206215eca65020a05dc34c803915722b5c5538b010a7e025c34888c515ea12ac2cf833926e6168c571928b0be624bc4948915145e292c6f882bd0ce634b42708371086a0e8424a92368d33237c3f7469196022bd401c8aa70a7e2f1c5f38d171a5a1ee43da8bf5230e02d41b88a6505f21b2410a8a7d15f60a7c15c81bb03862724246929f010a18d22f5c6072d85177e0889268888b111408b85a5802a1af2231c7b90f6a118c18291968b471804461459f82ee203408287e7012e3d846fc418b8f4a062c29c4597848208920bbc1770072000c2cb8d0d15f5117e7b0845e8b2f05dc01c8003012e04143b6851f14ca28bc525829f061a0ad405d82b3037a06cc5a28bb0831704640c5451f8eca0f949b943b18762147a2bec27f0da21dc2219cfef17ee1dc43b7843319e90f9619c87ee832700cc01790d1135d05de082809702ee301c0c9937314ca292c300866d10aa3cf4299810b17d9064e0828db915f600e40bb8105180e36e431f8097130a272c5058ad726e62a9c55c8af515c629f425582950be61b2c19187a1108e211441e888317a6212c47d8b55206628bc5498a4b07ca010433c871f26121a9435181cf040e082420682c701b23f141da853b1fca064c696451f8afa3f9217dc2fb14f10f9633c8e4a82ef05dc30091f682ef05dc19c80971bf204146dc81770672147c5258097020a00e433c92ad01a20efc25983e518a1148e0058136893740041f0418189360a940c0807a8a3f00e45328aa7061a0a7c55c8af515262b8c25585f3187912ce30681db0bb1126e0c08b6b00f5060601c8c13073e36ea0bbc1050fde1d740e6849b09664de4335860111860604622838702ed12ce24d81050fde1d740e68db90072025c6fc81171c7a14e435e86990f4a4fc41f29270893704143f7875d0e3e1fac6dc809709364de43009373022e1e0c299853902360d943e087c50c760904179449b820a073404b8039026e045c299853b19961176553843595260dec57143e3953a2c7c5674137abd6047c007800d2bda5aac4908825002d025e0828039012e001c04892490ebe09bc5bf8b310fce04dc1f186090a5e4fcc36386690f4e1b94220871d09e214cc02f91d287c7025c08281370072001c590807d0ebe0244924827303e21f9c0408bf10d7a13c4a1887a70a1234c402287a30c02183416e89b1143104de082807d0072025c003875f0122492413981f1010204dc29790a721f904de0408039012e001c3af8105249209cc03e809103e204b45988b7f27f62fc435e8101026e0f8c11443f3a2122bf21f1c9a5045f44245184229934a286a0fac3f314e504de03e80810ebe10d402385df142d025e01c8137154e2b5c580853f020a025c0fa833714fa2fd4494888505fe09dc4088ab90fce0c8450589cb130a01f414a82d3020228bc29982291fee1174adc8c9301462bb45718a4b045e2a4c28380411626102c3c29666845314e419b827304ee01f404086bd0d3207c45e084ed01460f8a0fac7eb0fde1d444064137812e2ae424d875b1bea04dc30186fb27e504de2598105026e025c55c8229093607d405180390a3e13c447f91c70636102c5258041145d147e259809709f22ae2259c105012e2ae4114849b03ea028c01c875b1bea3fdc03e80812d1e0f342938bc107c703bc16e8a4a83eb1d6c6fa826f0fce07d4aaa83e2893708a4082813715f6025c55c8ad700fa0204259849b0a3e2bb40518af501022a4c244852317e25632291c72100fa0204009860523b2103447386350d920e74751449b80fa020401c92490ebe126c13981f1266e) (ReplayFast.packedGroup 6 0x492413981f1025a4fec5538af5157229f45808ae309560a5400480978be6208a042c5a517dd000e01c8105012e000c003809101fa383c3a986091fee021477b91db02364d3427885091431046e00180850072001c33480fd0ea6182432e80970236024c5a6411b8072000c00380fd0ea6021477b8091020a383c7fb811b0796025c19d86090cd21974b7481db00ee366450c40858006041401c800701fa1d4c3f386091c1e0f6c0428091012e42548ed81370a6613c40a187a70cb904de01c80030122025c082800701fa383c3a9808507b6425430481370cea19742998143967a1b947b586c0826f00e40018105000e03f40488d1481fb04140018039000e0f6c042809101fa19a43008e6b0f4a14c429c89630072000c003808501fa19a47358601020a14c429c8b3d059e042c8148064823700e40488c07000d03f604280390006001c082811b01fa062c3a493fb0e3e2c8404881430072000c0038105023603f40c58749010a4fec590871f0b3e1fac03f8091039a11e40bb8323052a040435e83d90a721d8c5e084ed081a035c3d38d1d0cc221fc0e782c681fb000c01c8007026e19d407e87aa826f046c08280fd0fd6058c3bd80390006024408d810501fa1fac0b18533010a2cf49468539081a01fc35e8015000e1f9c3a493fb0e3e073409b8295012e35940c081c7022b19dc3d540fd81fa021400180390122001c08281150a7614cc08081f5134a27fc50f411580061fdc0828039010a47248e281cb01fa046c03f8091000e0afc35e8101022a01dc5b5829305424fec11796e90f7e299a117c1f5143e08bc13e42bf8e3e19d43fb83bb0c160dbc200840d0a3a571449888fd1a8228ac14ecb85144d09f65378a7514fe323c8ef417782ee07d20bec369079503f60e5871f010a000c3fb93fb023600e4048810501fa050e29d95a50a663f14080840d03ea05dc0a840fd8072000c3fb808527f6072c38f87e1023601fc0488007020a03f40e6813702fa05dc08083d90a7214cc2068d1d10fe1af420b836d052a0c8c2bc86610286073c0b681ef81ae0b1a0bbd3fb07e64fec884817715ed07365548aa506b635fa07ec039010a04140e5871f00061fdc9fd811b0122001c33b87a7008e0734206853911fe056407e8a2d1bc228c20e6d3fb1ab5072e001811b020a062e03f8039000e37346ea411b8236000c01c8091012e0cea09bd3d314f629d453f8def14d5046e00180390122001c04b81050fd61fbc3fb871f0eba2e3c291800b001a36fc08d40858072000c00381050fe22cc43f58753026e058c0c5859f0109062e33486011f021a3c299805318f105f614a817c810b041400187f10fd604dc0b180850072001c59887530e3e30a46dc8091012e3604a178d650a7214ec5a28fa1081a471c18982b30f920a4c36481811c4e4a1a0c0c15102fa1eac15d8677016a290c0c084bd117222fc47b890f0fb2549a0c0c79b09564f548b98a8482fb2abc5698acf07c612ac2f98dfc82a32a8c5528a9f06b60e748a44137810a00e40018007020a2cc43a9871f0fe230a46dc8091012e002c0068dbf04fa04dc08dc675053a4762042c0390006001c0828b310ea61fc43f584cf171d000e001810502a205f404b808503024dcc08d8bc102ce0ec20c0c03921961d6420f8bf3164e22640878b3d0af2415492d411b812e4dcc0c0817d02a2021400181050396062c3a187330762519c08d83cc831706041d08ad700722a9c0a88b010a7e0414408871f0315072e04b9373030205f40a88003020a12a4517418b95f62bb44208ae2830305f456b8039154e0544580853f010a29f40018097020a383c3a986091dce0f241e08321234e20340a68bf505fe1ccc14a892f12522cf46f888852bf60b4c168812104061b0437984350986026c0838efd003905f60428003020a17ac001809726e606040428a7d052a041456b8039154e0544580853f17ea0bfc1918929110a0b4c08083d882a30214082817d07a205f40428ad70006025c082937302a206063bb8bc082a3118c05181511f7a29920a8c3a108c62bb49b9878715f600e45538ae30be2060438f864311e62eec6cf81508303118c9b98df502ce3fdc27884f9079905f60428003020a17ac0828003012e4dcc2cf8df521aa1d9457d871f15ea021456b803902fa2b8c30087a503022f04276927b01c6419447385270a661eec5a241818c02167c6fa80390ca60f041e386bd17224d3408a82be82fb00e4553882502a32a4c08dc5a3145d021604b8105010a05f408d86d10fc9046e0be80850006054408d874f0d8637d20a8c0850006041401c881102a201fc3ae847108ea51d429c8119250505460828811012e05443b2417d810a000c04b803902fa1f943ac841f17e6432c4308b8d022204641758699124905f65718ad700722a9c0428b010a7e000c0828215023601fc0be818115da452c54984ef250600443484181820a025c0018039154e0214571811b02fa01fc8e28dbb0d22004494181ca82fb2b8c1de81ca8237025c0828039088a4dca042cad70006025c08281ef08be06049bc808508da2f0408d8415083a59ac0708a2e82374de42e4846d09da2f0429c830b031604648328df50f4603bcb6e862d02fa292a042c00326f2041404b845f03de00e49b981cd0a3e045c99089250a722f04276811b11ce)) (q (ReplayFast.packedGroup 6 0x2a4200cc039000600f4003859b0122164460283db0032029433b866914764fec33a80f8823717cc9f740f9801224bc5238a431472037e6f29032814b00e401e809100061fe400387ab010b19dc51b4019800600f400c85910ff200e40038181012242542cd8c0507b62cb45548abb14fe12ac14a808503162aa457e8af7079e2b9466988e120662a544598a4c810b2aa4334867527f60f3c5729585152900f6042803d00fe02040918142807b00f40018591010a37a40ba8ab900722a9c3f387eb0eb61d0c9b9833902ee29f40518b0114ca0294525403d810a00f49b980df01f21ddc08d40f980061fec3fa81f11602037c5258591014600f49b98a7d00722a9c0428ab914ca02943f7909523b60574517853315721fd4580853b0bae2fd407c892f016a37c468b40a5829a0bfc57d871f031a2b8c6e580a4831b54543018f3c814b2bb457d8a0b1396261457186dd0149037e01e80030fea07c404285911c1e42548ed80df21ce306a06fc0030fea07c40428753149600f42c88e0f212a3fdc3049373145e063432e81db1382299415180de831b2ae404280030fea16447078b010ff62bec01c8aa70cf219b45498ae300e214ecb41403d80061fd40f88a7d052a0c8c5808039010a164403e875b0fde0bac61082691146292c0c680a3007a046c16e8a2f008203bcb47403d95da2a9c55c8a65145e07e416e81c1007a010421a8bad1525063600187f503e229f4580808500720a54191875b149616443f7807d1842095417f8aa71396261434d86090a5e4cdc9f9867915c610d436491090f6e040449789290a6637946f888850a76188430c82d1031a1e6c2fa820d098221d404d881c83e302144bc87e4839b1be464b87908397070c31b41758006164460a81cd068a059c0b18c1b178214e427f8d58829f124c70b41438676432a091c41f0eb2000c2c88b8d270e14e4b3195c68237000c2c88c1b178213fc2eb8ba9079903f63368f3c810b03f408d8afb20ba021208dc08501fa01fc00185910236305411b87e6823700e45538ab90956021407e8d3515ea05dc58086cd15da1c842fc811b14fa0a54091411b930a00e45538af5010a03f40bb8b011a6a2ae4576814f052e0a6416489cb057e00e404280fd02ee2bd45538b011a6a0b2455c8aed1416272c4c2817481fb03f40a18af500061fd458087fb15f6021403f85910bd6046408d81f107422bb40e588ed17a903f6525898500722a9c57a808500061fec57d87f516022ae407e8aed029e299414a8a7d052e0a6414987210d9a11444e58273125e24c46f28d4511fa3a8c13e8ae303820acc184822e857f1b34390893111fa0ddc487892f1a8a3f441d48ce11dc109f68e78fd11db610aa139c985141600e45538af500061fec57d87f516022ae407e8aed029e0a5414b8299139605d671f827d1a320c1465c886f101e0ebc39086cd17aa23b46a288f9121a0ddc5cb95b4829f1c842fc84ab0d9a048e42288fb125e0afa082c14f024605d207ec085020a03f42598a4a81fb021406880030b221d743f793db0fea2c0401c87fb15f62bd455380fd124a08bc6f1811900c614ec2eb85db07b234245b7934722fe24bc57184011bca0c2a082ca4b00061644042875d0fde4f6c01c8aa715721fd458087fb15f619b433c8ae3152601c429d827314c9021607e80030b224dcc04281050b3e3052082c0fd26e602147b08a7d052a041401c8aa7157212ac57a839d15da17e4422892f11122c04001859106460fd21cec039154e2ae425580fd26e602147b08a7d052a04145808af5000616443f387eb0e922bec17f86cd0f6e24bc42285f315c62994525942f1b29021607e937315ea000c3fd87f515f62c0436680850286040408b8e58810b2bd400187f516021fec57d86cd00722a9c55c84ab010a29f4004892f073a2bb42fc932e873b021453e80030fea2c0457a87fb15f61b3401c8009125e2a9c55c84ab0b220a548848845020217cc571839d0315021607e93730672045c0018591286e02121cec92f1bca292c336867915c60c2e8198a9285d7000c2c88490845f000c2c8822e859f1b6436d8836857f000c2c8943284fb1b8c6c6427381fa01fca2f8bb10c1a0a943ae80030b221fbc25981db036619e40d48e0105d64e4a11bcb8108e253cc5e085390a064192117d37f0a62177c299412b90e622bc09541f18792046a0e3ce71052e48ba0c5ce6b0a7103f6001859101fa06040e680390316071c5538af515722bb453e84ab0bf20a5448a884512522224acf8afb0ea21fb419083f4839b52a460a41cb8d9a000c2c88be711f22dbc9fe8ea2838f000c2c880fd066e1faa0c5c177160106063af87e682ef49440014105ad72000a07ec0030ff61fd407e8af516022bec36681430202396407e80030fea2c043fd8afb15ea1b342c883370b7604146fa8aed125e24c438f85f91a8a23f4351840d2b6e162c1d08bd48287000c2c8853307b2175c2764137925e35145ea4105a86e0412096c6012699046e00185910c4a2f0207ec0fd0072000c3fa87fb154e2bd455c8aed16022bec25585f90d9a046cb868a7c823703f45768af500061fec57d87210fea2c0436685f90b2250dc0829273126223f43518a65081a5c548a14105800616445b78e3f0a760be411b40fd8072000c3fa87fb00fa02042c885bb0ebe) (q (ReplayFast.packedGroup 6 0x289454e89a518da0f8c911893c82f7114404881df08da0a0c11b82671dae05ec5588a9914422af44d28c6d150a37dc49e417b83be114404882831dae11b411b826702f619bc0ef8b05155628cc4d2803921a6504c45c8c73068d05ee6378a17128235b449e8c67050608dc0ef82670cde269402384df09ba16fc06b83a102de0d1c0bd80f488db0a7c3fe9129061a1f2460b94ad027a121a231c091157d114666d966908a2269450f84631466286c5108fed1461118e1418a4088bf2abc2558a9c88a30a0c0ef866f19b6114456d8b05155614fc2004451888a29041f3857f185a24f449d8c6717ce13741d083471d2e0f3c86e8a7e888b2aec558953515322a146f99684885315fc616841d97663f92200c03915024e3c61b8bf487eb3da4001826687e7078433143e7864e41b20bdc0b5076605ea1e6cea516090ece5608acb0da62b121d4ca9506f62b920bdc26715822a6c562817b150d077e0ef866f22810df606584d083bf0ecc1be83c707660df41b181df20390df6300866f0d720ea41e641df9dde200c33783b307e60f9c29087f70ffa004c3008d950c6a0f3402386c90e2a1c1c3bc80c520220fc40f0807d1d1603b407a816f03be08dc76b837d0b7e235c46a8be7178a31b458280091501099e1338a9a87e70e1c1dd8d9507990f9e1d986010cde20e44fa838d00ca26e4a7583db8a2a288a1e8c5e319210f36300897f0d710ef6040828a876719bc3008d9918890ea667f87791e790df61b18d9514810dd634487ae86d70ec4626807f24e9039627d80e50f5d07de27984ed02d20df20f3c39d24e903965f183750d061a3433b81e7267e1ffc3f884fb01ca354c8988bbd06e2031c05e806508960e24758836b03ee2bfc56d8ae7152e2bc457c84891e6a1b2c44b91ce86d7189c16b41f794c6546c5298a5b07522f5c48440e58fe21ffc27d80e509e613b407080e30af607dc1b5951b2c4a24fc4878a5314c6296c1d4cb7519e50dae57f8adb15ce2a5c1b58af083ef017c59481f70056492a0fbc05f16523b042d8846f0dda07da1b5c5f109122be479a86cb0ede24344898de51a8a35b4749864306e233f40f6c53b2261039603187f10ffe13ec1d08d59208e0dbc89887c101ca0dac9ca81ed15fe2b6c5738a9715e22be42448f350c861b2c6b7436baa8e54341b58eb083db4e54a8d81ed18ee24f449f8d45121e190c5758ad1151a2ba424486cb0edd0396031904722621f0427d924b1ab20e843f88acd03ee546c9ca80e5127a35143218a5e81cb2c8c07241f79b06551c75841e78cee2f8c34686830fe20dd427d83a92262029c6a988d303ce2e64279857b074228cc5148a27145a286c9cf8db083cf0ea48988d530cee13ec34680a717c61f149f687a3037a011486388d313721fc41ba8ca100fa05a40f3906903ee0e841f38a331452286c515939f05b50ea633b868d0d060ea41d8c4fb20b22e621d4c4fb06fa0e7603f8169189a41a21bed27501ce1344009856b07310dd634487fd1e49029e269932d014e004c5cc95bb09e50dbe28a8d3c86af1b7c6b14345800e2b3219dc35707650c2e02992e685d7442453742dd8d664f4215fc5fd08490a467b58aa084fb1e8c1b742738b5a000c2d94269800659e2133c4ab155908de7d78aca835b06b455e422f802603b2106c0cb0a2a4a9c07f41f180ea18043348c8d29a206ec3d28d9925f649c41b4869f0a623f1461141c78ffe1f243e3856720f10636857800683170a7c15a91450196093c032418181222b320bbcacd00e6030c461960f0c16248a0bac6030df633bc0ba84750ca61da46ac937682eb180c35f86c106d23564a40866d0c764d344c3416598da2554ae5414d800629c20a1c1a10f46176432e87570d5e3f1400641238fbe1f840b6411b80061b1c0d28eb724b2020403e92da8207180c842863b038606ec930843f00c903962ac8a70814b5a6c98a403d800616742738274803300640528b01000615ec5819625127652dcb3c803d0b1a154ca398ab9204629945ac80e514f900f6001880b0079029600c857b000626144e58a0b15ea2c0c57d94b715c62bb439086cb2c4a0b6c9338d7105ce24ec49f81d504fe116c1ae888711f2243c5c5876f0852104445888771042014481b810305fa366a00ccb010032000c01e880b0ba6173c2c6858f0b2628bc300915314ca292c33680411b2a510c320403d9bce299200ccafb16022b8c00c803d0b1a15ec001898513962a9c57a8b03157217cc3658d27207a12ac6b8893d12763a24445837504fe37940e3403d807a2b8c001857b15ea1b2c4c28a0b15ae2a9c58194b714fa565c391903d1ae20b9c13f8d7512820df41ba84531ada20ca01ec0031016342c01e87cb061a299201ec0030a562d14029824505ea0094179937b068651ac745403995560a44573401980322c04001949d0072173c40540398ab2099a00ccafb00322c042a780392cee05943e5924b00b64b342878b731f8d00e62bd800326560dc45818af5207a2b8a00ccafb1602000c405857b0ab259dc0b293850f96492c02d86c9259a2dcc7e2853722f20b8c1728fc309fa3a2c6dd8e850c1a00640d581a903b6292a00ccae315ea17cc62b8b028007000c01e943f000600f401c80910b22001c052859b180a0f6c59686770cd219d49fd8a3b00322bcc9ea8ae10236) (ReplayFast.packedGroup 6 0x445a2ddc00f0016003475845ad8a3a445a135c00f001a002c01a85ad2216445c28a8905047609aa2d6c00d001e002c4688007012e3eca2d5c00311351696003889a8b47017c10c92848b3f0dd4a04459b875638bc61a459189a611245de458b8a2a0104715826b00fe01f4838878d22ce3bb4100428dac4e0a3498b403781c6038434a80368ae3196c99c85ec87a30f442f1874d193113ae27581690c81159e27d820d019225ea2a5ca9b06f62b2c11b8b791bdd14be3008ef70a4749bc330451f9ece3dfc071931889f3112415c94ad099615c2272c0530292183c27244ef80a60524307863b09cb11241b2895300c912a61c684d500a618ea243c2351ee911b64f9800314250dae27d913109a20ec41b592750b4213b2231cf111281114639384010afe1e6c6c844458c5a0d32200c82718b90d062869044851b1284031828a83c3000c511415780be15d204bc66f138a07847f58a3303c219bc66d8feb012e28c209ac2fd0519025e337846303c23fac50d8cdb08c619bc0ef8283012e40744e28135068211442c1858503c23fac2828a1f17ea0c9417f892f125224cc6f88bc5110a35b40ab8997144e28741bd84bb09862c8c3cf84af05a6205416841e183be0a0c04b901d138a336c09a834108c611440f0903b155507864e2846319b60a0c1a093ab03be025c80e813508a207844d28401270216142c1857f0a9627bc4d7968514de11141bd892f12520c9417f879f095e37c45e2888516460b4c16888150985078651081df0506025c80e89c519b604d41a0846303c2114656d8ad9153a59f4539892f12520bfc6f88bc5110a11445578d2d07c6269451244519be20c9454e89f7136e1414228879b0f3e2c8c60582d104ba3d1a231c341026a336c4e2901d012e0a0c0ef829f01223b5c282834707662b2c3da892f1bca37c454d8a8715822b146e1837b0be602d430f81ab056d0d0609a866f08da0d04a3c8a98868311b466d866f138a025c141848706822b6c7818283026a118a1a0c66f138a11b41a08abd1fd628ca1a0c66f0506025c66d813508da121c1a08df1125e1ed425496851fd62f0a254c1df19b604d404883b3068f182446143418cde077c04b8cdb026a11b4243834115620d1c048935106f62a14248c9a514410d1e8f78a6e868319bc0ef8097203a336c23684871fd6141424884c318da02d449d8be70f720be415a829f05420a8c1a09321068d1246513837b1439121e23c8aba88db077c66d8135138a025c23689a5090e2aa458283a91a5a22e45e28e9114fe0244565448788da269426b81df026a271404b8283090e060420044878506025c4e28135090e238c33781df012e04d423689a509220d041a383a123de12a2267d19b118912a626b8a7514d629b49e98b50892319bc04b81df19b604d43dc82f90506271423687b509ae0a7c04882b50b56031405d84e507660d1c3a08ebd13063aea243cadb23de118c539446d83be336c09a89c5012e0a0c5138a31144a28cc861921718de37c450f893b21a612ac30b8d1e826b0a0c72e8a251cba40744e281351f3207862bf8a32826b397466d89c5146228cc33780971cba26a402281352406077c636893b17ce1ee417c8bf51436289c14f8937056a28ac0618e81123504d672e8a23203a39743378cdb138a025c14181df026a078438f846d0c161e9414f83e714661f5448c893a88db26d427d846d0c1a418c491892d129a245c493857f1ef511b64da846c83c326d40f0817708db554c62241e189f600543058e7b0cba0d8c1e294eb03c209cc3d2829f2949078603e81e0826b077c4da901d09f626a43378135053b373c0bb85fd187d05de3068e3d045601ec956413583be103480e8e5d19b62714141871f0e8204d44d4900d081a26d414f81772d7d04d609a8a3282ef0a7c0bb8b6b11860c9c2f7860b20c624ac49686d3122d04d627d9383127623e4523829d1461025e14181df0cde04d43bf87af19b6025c7f584fb0a0a08dc022809124065694236849109523a5c1a383c7090d12a64948bc51d22187456d4491846e024429d857b0a664e5ca4382a3264111b666d866f08f2025e09a8cdb0cde1ebc3bf828303be124428a82370122569404b8b05297e31a49d583a108d9025e33781350f5e124428a81df05064bcc66d82370122569414a877f09522b6c22f84cf090e5aec04b8e96899f569417f82370a76133c8f887b70af624bc5d488450be65aea267c6c90da608d456944a9826a1dfc66d866f0f5e124428a8283046e0244ad283e72baa077c29d853f155633e417f857f127617545f386c9099e3a5a248c66f050604d466d84a9092213bc048823689df348c4698045240614ec511942716ae246a248c4a9050604d43bf8a2507ce336c3bf8a33144228c450d8c6f052a24ec2488a2289533ab414181350efe2894519857b18da0a0c3bf85ab0af619bc66d853b03be24ec5f38a27146214fc50f8d23008a480c2548a1b05fe47c466b86c91456133e11a8486895316ac14f87a50c1631647424135826a4072175cab50da60baa0bdd4232c2e01dca47944a826b0a3c141817b0a76000c3fb8135046d124e7f58a2282f719bc608817a890f19bc1a386091d0e366401d44799fd628c2236c347079e4372228ca9d07c612ea0bdc28303be11440488ed708da08dc0bd8aaf15b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3943008683078e2e440e086ee91774cc4b1e48b585464c8429148b399b21a2471d8a3e83ef13b427981f702d249d426948ad864a29c2452cacf185a2ac2451c0b300ed226603a85370a6611bc212860b16811fa67c38a5c8fcf1fa40b587e6912f4e6c29044eb8a0a19d41e08b2108ee13aa448ca5320662952446c003147d21fe52386d3148515a61c6863a8a47148c32d41c7a24e15a402981c688c7118c748487794ae29642bf8701800629a2011c0231a0113be38084ee90cf011442bc601038203f4100824b10ad047e08f908490c303147d64857838225aa135c26b09d9076628286811aa20f047e0846b03b1211e00a86072e2121061c58064907b18040e080fd17da1f0ca804833800e2b2a416c6011b11209e1508823854601da40ec32117fd1fd63fa8313062a2fb441147f58fea2072411c96f21f113e627c87cc800b089c37d9127176e00140a48102903b1f243e5871112dd02fe05f807683971c440e548198a36023a40ac7f10fd61fa4b6d881188ee09ca406c6030de63c0204fc683013e39d431c83f9008913be30186fb176e1f1c0a48065049a13bc7f947fd8cd233bc37d92cd0ee21f323fdc6771fd51c0638087c716e6112401a47f38cd22aca2f0c5e11876069415380768fdb025c53447e5802a183477c47e38c5613523a3c91d1e391a1e3d787ad0d0e20223a2c7450e8e00323f0c7292c221dba0ebc5f10bee075a3efc7d512762f9c5638dd715811f6614f82f48f7f1b0423886c48f43031c0a484d08f1b145406480fa89cf16742d084e712ca233c00647878cea35323c2ca331fd619dc527477f8efe348c555477f896a0d144d28a328ef71e6c55f8ac715962a1c8b18ac08eef2a4454a8a8b05822a322a5c54b15811dc6048856f06fa29623b2cdb30089058e17a82ef02c60d0a2d4cd49156d0cde61585a906720cdc00645a9985616a23b1c091153516a63f592d70b5200323a5c50d0e9613447c9875f818201da3aec00715851d465d48b5700ed12c611091a482ab180c0aa86f316c6072435f86c1001a4dc42588b572bb6051c910474fa61201f44b2474d89da1654275c4f309d613b23a5d26b260d1d2631b863503860e5403245658196159426847438e4628aa399c6010cd6190604a86408e1718243a9861d21f91bb630480810eaa284235ec6090882493c35e46e5a6421b8e32d96dd04e9149e27a84f10782149a368c609001a2dc484d407b8f460a841518d1280f31c8c57d407780ee01ec03c800c8d871ed456546bd8d5e196a34cc10b0a6d1a5628487b08d231d343a5800c87fb2fcc20f859d0a6204f43aa86091cc2262c1fe8b291de91a3e0018aac8cbf182475d464580062b1a317c00315911216aa584850a6d005e28c8041002d1896064850f206118767b586c68bdb010434281c1252a450404f8c8d05460e1c62245eb8b52169c00645c98a623f142e78c2285874aa416142638fa6098c3eb45ad8a0232ca2b4c7cb0ad239322d5d3db0fd211dc3f5437d83161694511418b8316004c00885ab0fe201cc2dd8b5722f227843858f42831716940c580911445062e2d68c4b061a0df4387818a86fb17242d68c4b0bd617b42d58c4b0ffa0df438b8617889613321bec37d165117b62d587fd1292169414f830d0f4e1444159818b008a06648c78701190608922f5c5ab0b5a312c3f887ff053e0c3470182f502c60ad40c591190882112c29891311d160d0a2efc4cd09a2112c3b045c98b5a312c1868063031516b62d587f10b4a0a7c18685bb21fe16b445d8d528b5b495406782b48b570c343e585ad0b56000c2ddc55900e516b618687c90f96113414f801124aa39340328e4901524a722d5c30d0f921f2c226829f21fe0914b2845a5853e0c3489682b3056a024406280bb0b4a090403285ab0f9211343e545ab853e0c3415a80bb056644b404880c50b4a06642e4824100ca1ffc3f885ad0b763b5c2ef807d044a2ca420c860f0d7e1c7c666893d1be20a7c18682b5018a44b404880bb0b4a0acc0cc82410fe2177c03e82251652312c29d87ff0b7602d42d545df853e047461d83431811172603d807900ee002a2ddc29f056a02ec062912d012214242dd807b00ee16c49d645bb853e1e94765860f01c6047440245a5853e0c342d245ad8fe20c3489681808b572a6c68b8aac8b4b4b4c701426b9d9a0762113c29f061a1f243e58bb717da1c4409e94ad0376201208fc62f2a0100ee7128a9e806b1bec3018fd4802f127c3458408801f19cc32f400da6e6002e006800b001e005c08f8035125a1ffc01d8115298900ee007800d0016005c08f8035125a1ffc01d87ac806b1ecca6285ab04d6003c006800b006a089c3418677293500ee00b811f0a1a169200bc5ab0b9257b4006800b001e09ac00b931f0b5a46a4393800b001a003c13585c92bda16b401d91a88b5b19d44f2403b8b764c4498f857f0b9257b42db863f0fa624f46f2803b1a8a16b201dc5bb262209ac006800f001600ec01a879b09562514468851103b21a0448b90e51a9e492a2d6c5bb26223f442bf85c9001a002c00788ad111a1f4c7c5893d18ce137c32295ed0b6e09ac006800f001600ec01a85f12d561a042d681d88b9316ec988800d0016003c13580170b9246a42d58451263d1726006800b001e09ac48286770b5627922ddc5bb0a12) (ReplayFast.packedGroup 6 0x4540018073107a18040f587a5055202c429b824d113107c61158afe825b000c0a881fb1166016c003807303e20a743348601146a379c423808f0a4636640968369078a172214eca37148628ec1f3824b03c628e449e80df148d092e57993a327aa17cc86e41f1800605440fd805b00e622cc57c8aff15020fd414a81f104572b9c01c936683e3000c51a80070cd218040f888472902148c2988473288507ee02d89a5000d05de02d8787000d0546459805b000e000c0398177002607ec3ff8a1900f60f9c50b81510efe36cc516822b020202a414e82f9056908ae001805b00e622cc1258a1702a21dfc5168537081a08ac513429d83c624ec4438d9b143508ae1f3829d0d9628aa0f1d02b2a510546459805b000e286450b90af0cee000c039817703f61ffc125801300f636642f780450a42139c2988533081a040405482b505f228b4459878503c600ec251815083c708ac0f182dc855b29042148a3c854f28b45198a3b03c6290a14ec2e71455093622082d6849707ec3ff817700b6001c00180730c0236643d280b10a6e14cc44c8f4300c21fca0fdc05b000e330c459805b000601cc3e387cb04a2352c29b81011b0215ec17c81fa845724f449d8de5110e366c17d41fb9466286c9608c6c83172a94555835b094635d20bbc05b000e06940bb800300e6576402d8007031619a40d2817703f6025429841fb9166016c0038177031607ec00a81a50456010c03086690496129412687a51aa2066c5c8424d82ee14c40bb805b000e062c0fd801504963f14139424b800e19a4adb87ff21ea0caa0fdc669034a01dc29b8fc50a6204ec32080951f020f1c0fd422b80b6001c33483370a6e3f14298813b012a3e040fdc7ff04e507ae33480150ee206d425981db091e225405b83e90ece178c0fd418b916605dc0c58d97161e1f320d2c60b0c1a01da0d0c0611b2e582a0c5c17700b6001c00180732152062c4758076831705dc001805b00e642a41db417f9d5214c20bbc8b30006016c003818b019a105c03b81770f9a01cc0bf8d3a831705dc459805b000e19dc0018a352c16105c03b817f80f62daa0bbc8b300b6001c0018441019a19dc33487171b2e09441808a34819b03346e78177057d05ee1e38e7a819b11c43b3970500fa08ac5b8405b9166000c25a8559019a363c3ff817b249644c402d85150f4e1444aa5840d02fe1f34364818b17da1c4406580c1200e15ec745963d053a068457c8aff15b6322c0d1ca9723262bc20d0d51b2c4a24ec47c8a2b246628a20c5c559019a05ec02d954b02fe1f34220924b0a2a22cc0d08fc30316169a0d0c8b302f6492c2888515008a03346c787a70ab205fc3e6805b2a96110438b824f04960804364840d22621ffc00189e1227e39e427783e71486293c5208a4905ce1b8a0bfc17b2496145428880450ab2033402d954b1b1e1e9c89887ff1166000c3e1817f0c7a06844f0960b055a105c3d2807703462dac0fe8a4f148a29045218a491472166c51e41a18ab2552c7e185a71a76062e84c96c482ff051412682b1062d05ee0668d8f0ffe1564459800329964d6442f8bbd0f4e14440bf839502f6062c83c93e48317000c2ac935902f6532c3e6863305764f920bfc0cd2996217c288855926b222cc8068fc50a6207ac2ac80cd2996217c288900d0a62363c3ff8bbd1f8a09cc2bd93590a2a1e9c0808371116602542f7862922d61f3417c8d3b269206ac5158003146631b449d8887144e05fc6cd8a7a82ff24f46f286cb0c3d05ee2ac838d072a180477c83ff0f4a068408785b4819b062c53080cd031622cc53140cd834a1ffc0c585591166000c0bd84fb0a2a05fc02d90091f863a2c84c85b324860a9c06691130b4e017c179937904490a9e2ac8011054d169e06691131ba505fe0bd85110a2a1c042ac837126b204442d3900d0a6215ec81e8a2682f7217c0c58559099a4d647e18003034a1ffc08c8117022205fc0bd88b3146a03942dd93e482f715642669359022e06943ff818b0232000cb07948f02f6182c1b186410cee28d2380c18b0e011b8e5798af9156a2ba45478f172a3615fc820834a8b7703b470c45a7872a2fb496744ef80ee182c001805b0dc60da424242a7800604641538b5721323a2c2d9924317dd069600185bb012234fc3e58515259a21ec6b54175a592354c388912a82071a0c3b840e78b4e48b2053c7590eb6003201aca6311222972002c7651166180c37d87fd0cd2029c003800509de1fc43d387ff01ce1bec3018d59006a415c35f40e789da13cc0b48e8f0b6211bc35f4005814e1ff4459837d000a1fc43d3817518b613b427982a32241029e3fe86690df622cc27d8c9b18b61fc40739131014e26e41be810281cf19a4301838d076202bc88581a501ce1b14360807d11b51ff63b28be50c061bec31a87d119de52041be8fd289d300540098505077213b4279816909d11dc630393428ecb1a0c7f5833714321bbe3418feb0eca2fa2330c00715350cde07286010dde586419b8077268a16b60ed8bae866f1bbc19b837d01ca1a0c2d687710c023fac4598015078e39ec275866117421ff445d43378fe20cda3fec6010ffa1bec1c58c9f1052113a45dc8bb0ece01fc6e246ef8c021a0c7f580e511661bbc3308ef71742123c275804519de215c45d84f516822d7c03b46ef8782)) (q (ReplayFast.packedGroup 6 0x1eba0d0c8091e49062e572805b00062c1425a818b03424eaa0c5cafd15de509457b903f207a24f449d893f1a8a23e448787e10315068602d8afd15de000c582942515ee12d42bd845720d20e8461a88c711da351447c890d031721943b7848906fd05de2bd83a120d1056627d859e81bf00ec02d80030cee42bc28680df012e3ea2093c6910cc5037e01d80cf807a286205bc32714d101ee03d853928464cb2059c33d02d900f628a90ae8077001c01e89a5007a001c067803b0cee02040ee80b70cc6182c3fd83ca8077037c01e80070cee000c039805b001a033401d809723c602cc2bd80950b3a17bc5348c6d127a24ec4228be71d2e52fa059c00300e6001c33b803d01be0034066803b012e478c25983e7019e016c8e28dbb00ee05dc3d187fb02b2040429c853307b2105429d86630af2073c0a38127016624f406b8881058d056653483e703ea1cd449d8159114905de0018c7f0cb634241d0810102ed037e01e8007019a000c003803d02a219dc039805b0076025c53480df0af631b449d8be71d2e0f3c53f94bf21b9049e53491e307ce54a44528c6d0be64eac093887708bd05de53483e703ea1cd4462893b0efa05666368c2d05d64eaa06fc07f00f606945a089d8819f00f4003800300e6016c38f80cf0476025c06f41518a12038c87540df94d231dc39a893a819f00f400386770076033628d90ae8077000c039805b10121a5401d40b189d6309a01dd439059638c49fd803b0be62bccb5d8aa3195a087201dc24d016200ec55240b18456477c255878b14e62b5456992dd164500f601e8a1880f7004c03f81c4807b001c33b8003012e42bc05881a502a201ec04a803d04ea14841f783bb240601da03dc0b100f6056429c407b800e025c33b8003019a037c03080cf00f505660588007012e19dc001886900f6037c0018007016221a403d801502a2069485780970cee016c8e283790dca148203dc09700f62c3403b4151800e42bc33b87ab012e173c28b85d7008a480c03b853101bf000c20b80cc8163001c85786770f56000c039805b054602c42e785d7272e14ca058c05b0006001c056c0970cee3ea202dc05b015a2d1406f80b103420c4c0a881bd05660aec151930a82a3016c05680b101be154c4598007000601cc0a88675031605620a8c0b1015a157402d88b3000e068400180730a76154c0bb81510f4a45fc5b580df07ce28ec0ac8a33055a0e8494384a508d602041f94159800628ec519824d02b1054600187a305260a8403d8523077605440ac824a82ef02c40d0805b000e05dc3d181d9854222d20bbc8b300b61e942f78177015a02c42a9800301be0a9a0c5c17700b602b405880df0aa622cc00180731456062c51640b181be02b42ae85530abe2d14459805b000e000c03986690c021c4431a81b903d6010c3d280b1012a07ec13a81d906c600a2058c00301620d8cb7b827481630afc03b80b10a7107ee745963d212d068606f805b000601cc0f891e3034107c60018a32834328d4056855301be000c459805b00e62974531855d07ce07c40d08a2b143e1c8c5298825144907c652a8a570956078c49d87e911150686003867709d22c841e085051926167416f40df815a2d1402d800703420c4c06f87a322b2069206fc0ad168a068418988b300b6001c73c81fb00061e946cc807b053a0e7c06f8509264213b4294827c81bf22cc02d8007015a2d140d0829d0f4a0a4c2a9800303f601cc06f81f102b228ea14ec6690395056600183e7146e08ac255829d03160ac457040df80b602b45a281a10626000c039855f1166001c3d2807b0a76154c0fd81590576037cb7b829307ce045433b883d04ea07c41d0824b045612ac214829d14e60ac4567422b950a2ac4557822b1569037e05a88b30af63a2cb1e82af022a19dc41e865b03e20e841258c6d18ca24f45428ab1156a037c55b42af9d1658f42bd80b5149e024c1258c6d1b4e199449e8941074237946b68c6500aa16a45424159834202b45a28d990f4a154c0fd855f1f4206f415780470106142484880ad0aa607ec2ae88b300b6001c00180730f4e03348ec88ff0a72056444b424b95320d6c5368a9d0afe118a115d41f156d0686056855303f622cc02d8007000601cc51a87fb0cee07ac0f8800307ce06845518ab509560a720f5c60110a906860d08a7b04962b820d0c3e7205624f46f2803482a32be40c58afe815b0544056812d8ffe2e6a056c15100b6001c056812d0cd23faa096c00300b601cc0a880ad1166001c3fd81fb025a29240c5c1eb034200ee01d818b14d907ae1f388e1178a40ac52741a1947240cc521412d82a2016c00380ad0ff6291a056c15103f622cc02d800300e60f9c0f581f1025a4f549e981e3127a37940d084ab015a2ad20d0c03b031502b625580ac825b000c459805b00e605440fd81eb03e20f9c14e822b1166016c0a881fb000e04b40f5800300e607c41f3829d049a19dc1588acf153e0b745589381085224f486e83a11bca17bc13a803500fe34240d094a685630f9c12585f31dc6078a14ec9c3140625f45698a7915be2a8c5478f172a522ad42bf842906f624f449d90dd08c60e8c6f88c67110e150429e84bf09be3e7c12d424d857a0a54115ca6d14e629ec53a941f14d507c657c8a8107ea0a540f841eb82a222cc02d8007025a) (ReplayFast.packedGroup 6 0x3ce76784ec81df17ac7a0800a813f2864043c603021e021c0858b9d142d021e62d829f021e01d437f90850c06021c5f481c1013e39d47fc8dd90d061bbc07980ef01e20aec6e086390276520408d875b0eb2048c44d408798b60a841518077210a021c065838d051e134a043cc5b0546043c03a90850df61bcc3648603142e01cc7fc804701fe03d451e823714760c6402380c50ade047c0a0816f17ee2b2c3da892f17ce37746338a411472021c0c98d9c828355e40a5411f863208dc155863906e24d4454d40f581fe4214062811f02824d8c07a87a7217d03fe84280c50a123fac07f8141023d06a60dd81a8863308dc6f8892f0f6a2932161cd991d0201da087c6fb00ea1bcc301810f10120a466ec8a3e821f28fc085c1c1063a027a060c727158501d637f800305be0a44060810f0586042c03a42c3821e000c37d86f305220aa64048cc2821f1b24379908505be0a44060832b021e000c5768afb160629f456b8727164624ec49f8be7121e338c55394eb072633cc549410b8c060b0c085410f8656000c060829105be1bfc364810f160629f49c691f0821f180c08784211bbe0f1cb23814398ea27aa087c60302171e942d78822818329943018319066e1bfc16f82c325520a4400190850cd23f643d2836b02860aa408780c1296a13449b4810b0b650cde19b8a1886eb1ed4518436f90123d5219bc33714690dae20f87550c3a176219bc6fb0de60a4436483368217421408586990a661abc4c78ef6855f33ac157433794c6299c5328a5b14aa0ac4b748ce30a7e21dc6948a5286331bcc53182910dfe421418c833700064aa4063815b230a145427e8a9316062bb456b845115710c6618c8337800e299218cc29105be1bfc36492a914ca3f641b58a5f000629a47ec800306320cda1a0c72715b24eac1a0435b960a2b649d58aef2aee0d0655d8a951e123c9a19bca8114d629cc2288a6e86331c9c7ec8b23127e243c52d8cf314a50a4604c86f315f6026400182910df60b7c3648b01160629f48fa8aec862f043c03b42eb836a55b2148c099052216bc53242918dfe4dfc16f90850c060a44811945d058601dc08780c10a6e1354843924d0c5a33ea161c421071a0b0a148c0990dfe4dfc16f860305d601dc5d484212c4615ec2c682910eae0c5c4ce862d0cc50c5e16f800307422c0c53e8aa71572107474842eb8132180c71187a481331bfc9bf82df210a1bec30180990022004c087853328ba1d2c2c68593000e19a46cc8cfb0f4a43d405585d30632052a04cc6ff26fe180c175807717521084b11874b000e19a404c89ea85d70c5c17582a118b50c5e37f937f0dfa180c3b08341000e19a40a187a485d71bfc9bf85330af60b7c00186fb0d9229a48f98a6685bf0b7c18b809085bf000c58182df06b6421408886ff26fe14dc17586fb0af60cdc533435b85be15ec364832b062e2b5c5538ce312522f14001933316050cde36484210d6a41ac17b82f5064217fa18bd08502221bfc18b432b8df62c0218bd2a90a6e1084180d06b18b50b7e842811105be313c25842dfa10a04445ed906b0dfe1bec3a882df00ee014c0a38d0e85d7421408886ff06021ad429c908502221bf48a1829f18763944175800c8603180c7cb965485d7180c00190cd0dfa4e2cb0142df8ea2107c29c813d023201942098076855f00343aa8c8880e701cc18b82ae82b7031c2ad84d081db032428a8047041a359c3c6815b05d60b7c07690b105460e548419365056d0b7e16f8d5685d71e3428a8d6702b60dbc99d80ec85bb403416e42e7805627444b342dd93a2259c35f42d78c8a2bfa163c083061e2d0c6a987c681071f2c2b68e4c80e70c5c16e864501064e8c03988b9178a2bfc74882c714f5020e28d82d680e7298c1808a63134a01cc28d90af008e20645708a9105ba2a949ea837b097e02d407f80fb02f203b400882a3136101ce175864501061e9c0398ae110120c5c53189a50b4a33bc173407385ba2b5418b93d5154a19149d189a515222bfc55b89c713020dec69684bf158e15040398a7b1d2224f46338f9f003a213401390dc81070b7418b93d5154a298c4d28a91156e023c8578ae1008e0dec69684bf1a0a02d4041805f062a39da18bca630603100c56342eb85d62bf4563805b24ae298a175c2dd19862b8465d8aa51eaa2a441bd864515fe2adc3d6851b15aa2d2463742e780b62b1a070c0e126090b7e284914f0ace17746b342dd8a120b5e8578a48858f01cc56342bf802a0f1c29742bd82d634c2158c5091cea001c0a8817707fa09e400642af800e2b1a0d0c0e503410ab600387af00b6000c3d6844520090a9e95484cd09a24d641c78760853b0324041424d8a221a1a125c63f000e092c201824d0e6228aa126c63f000e100c0f8424b800618fc9e1403b82ee1a2401d821d8a1a2e9a0fdc0df0e6200ec0faca5f080628a20e2d0f71af5062e27d837482ef037c01d805b0e260714346802b0006016c1a6959927f6062c0fa81ad226214ec3da892f126224a46a2890f178a05dc57c8aff15e2195c54b4177a7f6546c3bb952719e62bac70581771a0507d69fd93950346546c3bb84011c722baa0c5c00300b656649fd93950315068e57c81a315fd071602d80df007607143d8851503e90716001805b038a20220fac00303c9071601d81a58a1a))) (q (q (ReplayFast.packedGroup 6 0x1586a678a26806b4fec2b08035158913f627587af0a0a14045f2801b09fa50e22b9c4eb0ae61eba2cac65b079213c43f781671a6115ce2848a1909f213ac38f856f82f60eda2b4cdf1125e0dd22b0c23716aa24c436143b389f62ef41d984d289fb006c27744f985ae006c2b0800315860b5c00d8561000613e216bc01b05ad128e2b687a48037043ca8d87230e86006c251803d148d006e3918a47096a1d0c00d82b109f9006e3918ab5003639d40bb8ac4803712d43a187230ad22bdca8d87cf09d6147428d8c530f165aec24494cf21f6006c7ac456d8c16183403b456980b613f22b3c50d17a113f65638723158913be02d8acc89d713bc33484fd09d6159c391810e8acf13bc33b8a468acb221447044fd89de19dc51f420d8a2a083414e44efaa3613bc2b0800309f9158679a8af089fb2b0c27cc721158913bea8d82d689d7000c0bb8a4e8497143412587ae89d355dc57744e788be11841908be10ea10afe33482be896f0dec74944b38cd23bca254c6090f4a209c0ec8421078e2cec13e44a58e821b02247c48f187614cc29b846f0019123e08b8b5a890f1c8c8a44137826e2dba235c44303862fe426982b5071a209a221c2b708860aea22fd60308c2106c37b85570a6e08d407f44438f4612a441343418682354c18984428683117c5f680cb062a1354319838d0681117e235845f17fa0c2e303830a88d7135422fc3952c15110e2b68d5317da070c22182b90f4615a441344439aa6070c2b68bed0996117a0bac175053e110c6a985590f82070c27c82b908bf18ec9eb830a88870a7c6258bed0e1e032c4e687e30f4911067b3850701c61ccc276437f86fe0176280805d0f590ffe93a8c410732134a02ec5010182017490084f30b32172c93a908680bb140402e87ae87fb587c195c1611275017628080c100ba4cac26985010ffe07b493b807f065607941e383b680bb030482383630ac2110c413805d0b2a0cac3d2405d8a0215945cc944500b90306280837f0f5a3fac060914f267603242ee85cb0ac24d8c8239068818314040608e751032001c51f40c187fa3fac33b80c1012228fa1fec0c1012214043d681ed159a0ff4560809100e60fbe1608ac2818307b41f78007159a02141f785010f5a001c03980c107fb1ffc56540c1864a0bfc06087de87df3fac0f68677149e3fac28087ad0cee1ffc042807309ae16dc52189db1336293448f910923e2481c0a9872d0e5e206a1bfc50117a252c41bf81ed146a19dc65443cd8c1253a21bfc5011615091612282f283db1fe43d6851b03c1058660c8be70c321ed41b881ec80271ecc10a801302c20dfcb74887e876711248b541618f6608543d981610765092e015834c82c31104003816107de38840c5887e82c30f541ff84410f660ecc00183cd064e0ff449e8d450496004c6c9816087fb1ecc00183cd0882001c63787d707fa15ec1a6854f28a50ffe22083fe88a303fc45144418f66388410a80970ae510763488c210cc5104e2d0859d001910063c88e650ed50ffe56e86d315d105863d981611c42566c6c240e189e613b407180e10c8100de1e383c9006d0ff656786d315a50fbe55a86d315610dfe54786d3151505fe11b8d2e82c3001c1d9401394561b4c5134011802605840084013ab520584009414d8cda09a2042c37f010a286c1f78a7b02fe0dfc7f587ab134a29bc3d78a6b0a3629cc244814d0fe22a041f9d0fb114e23520a6c3ef029a202200dc8d70c02006a1f7c37f012e29421f6c50d21890fa601e83cf934a03b21e2ce8700ed08a628a9026841f1444774417f94360dfc0bf8a6d007a28da0bfc37f12ba278c4d184b5078a16dc29e85410a7e569453888b30006016c53d8a81045229ac1e58a7502fe23844748c191bca35b4485820f14de28dc1588a1a86af161471a434b891233d47eb87750e5e0d5a107c8c1091215fc88e8fe50696170c107872f02e20d5e41f8356879719a4677422984520dfa058c67501610f161bf822906fe29cc52882830a7628dc8578677022a146c2e7886714e205dc3048ba9076f209c3d2439f8b0e300a1cdc67b174d0c2e30280768107020c1859126871f41141a6854f2bb907162bf893d03890dfe538837f14350e06b7c86a686ff29441b5c403000d0bee1bd86e104fe39044858cf082ff294429d8a7105f629fc25a876d24ae0dac3648235073605fc3ff8a7c86d70bec53f8a7124ae14ec5358a7506f612d43b691cf1eba29dc0d58a7d0ffe29cc1b58015046a3a042108ba90e0612dc3768fc504e60f1c13e436b904e12d41cd92570b6e05fc59487c30572031450d417fac160fb420d817e8683209c15c426b8a0a303c0218f5b1aa219d41e0826b0ba2480205cc3811c5a02e219bc60b0c1a2eaa195c64f14010c760b4931a82130424451431987ae12ea155cad909122bf212dc02f04b50a8e3d99688851f0d045824131858204c20d4c0150da1052e4598814828315fc8c841238006121a08fc00328b104762f98d4282070054081411b82261e0a08cc2a10351030e3a0865e80ef030c03b410d821a01da084c10900ed044e0898076817b02f403b40bb817601da07fc11900ed02ae0558076815f02bc03b40a9815201da009c01302390046008811c813f03fc6e0809e821f01cc516410b864e2c1207fc087146903d6043807514b1) (ReplayFast.packedGroup 6 0x181c30280aa81a30a5c5df409f862e228a046c73105b60d74495408b90ee296a044c07d02c501a656388b31591019e304865b2c6205f44de404d8cb21d3a025c04b0cee18243a9865d03b609e4026404b83c219dc3a989c5021e09e4304865d03b6012c01e8067000607b44d280691ca6404452c406b8c720d8c5c84069800608dc556800315361f3c1fa86090ea6196c1d0800300d215ec7078339001a0344277406989ba0af463383e311b2352454340678cb60dd4154404d8c121d4c32e865b00061e9475b86bd249e1b040318f6a809718243a9865b02f617ac98985950a12528450c404993ae012450589f306d6277a024c46d0f9e276c50586770112277c3d580971012282c4ed89df012e281c33b87af0112283c045806b00d2019c0268049011a012c28d851710ce25d436e81612b4e1dd2044c46d13b6282c33b809f13ee277c1be89e3064a02244f787fb13ad0226044808d039624446164259878211020f5c68503820acc3d18c85104d072e2bf846c836b03244ee81bd260506c61c284cc81671bcc05941a18fa206840e586fb0c6a5be416b843d2902354cb0541a19cce188a0c0c6c10f220734132828a82c3279c28681b0824718241e3866509da0c7427940cd84320bd2005ca4f0efe002a04fc7ff0f55002e5198a4f0016033404f400b868a002c566409991c224a430d8d8b0f6d002e04f8a4f00162b9c3418123013208740c04123949e027c2a781230a1a09641cd8180824706d40df874a8017027c1a6854f0a1a293c30a803b201a5174a9e8fc52b6e002c55e84230d92451c091409f949e100c8578161094a06042018a4f03422b9c341809f0c0618dc31a81b5037e0e341ca80650ebe13440f58acc834306840b084a50302100c527861505ce1dfc56680392496403429885372a7a3a340888b8d09d603fa173cacd094a2bfc58286dd15e217c40d08abd02c2100c56d8a4f007213341b8861911d22eec6d08a97179228ca0d0caf102c212940c08aff08062b6c52781a101ca1a0c3468b0515ce2a5c36e85f1159a00e426682e71a9e1c7c69044a5949e100c459859e8807058428a8a3282c329a45668a4f0072001c04880970cee05843048ceb0f4a209c1a8c4211f8a06a2158c42120d5096630186a683e31b7454f418d9396261458d40b38c121292057c003136500e6001803903e2100c534403983e2000c52780070cee06340f580af02ee18245558aff15ce14ec158851b0a3a2af456d8039152e122469688bf178e243c64088d71b3e0e8432d871f0b8a0d4412c40af800602bc3f68006815f000c527868903d64aa42ad854f0b16037c3a0803d0df23d44304898b2c6615dcb31818319d61e940e4852d001602bc059458b8a9e162c2d245a7870a409c269458b8006293c3448d4d0b1628ca2d2c003149e4aa4534859d8d12100c022864c83d7000c534800303d642f49a482bb00a61a9a0f5c0031606293c34187ab1cea175c263806d012e07ac4044599a91e3d0c29b45699f8a09cc298429b8bee0a6c48a44478292051434c84211145066e2a78446815702f426940a58c061a9c052856900061e940cd80ab10be134c404802b0f5115a627d85690c061a9cb7c80a50a2a106c2cc8a19038606ec03283172969166630186a72df2107c0018e8b22061b0466187688ad3180c28a86a7000620243118a188ac303fc29b93c5091d13e627c89a5142d13e60038ac7188e293c00384f889fb0b0456544f995820fbe1f78aca87230cb45e74109a44e042216bc6030fa21becb7c86351ede0e441c3808122060b5a277d06b0f4913ae59492ca88d7032423543ff89f641a4279816907fd11c605e84d088470dc430a8a97043e184c38f875728a90b5e36086c508e2108a0d2cd3f000d06065348161949e13f473a8dd9159a016c57c8161125e3514404868315fe145c28d850110ce2a5c55e8c9d15e105865278161030200ec566418183022aac0b0850d1cea293a0b0ca3302c2293a0d1c809176905860c084ef160a2b6c5558161133213f20b0caf9007a2bc42fc8aff0d9a2a5c0d18d39157a242c0b08dc115cd06062b487b3096a060201ac01b006a07b426787b3034a060401a81ed0036069455584eb05ae13e457c8a69125e379452790af0a36145c54b886720661aca0d2c03509d606920c0c18128d9133e00d803503da15a201ac4eb099e1ecc7d480350ac2000c2b9d6e91445158600d8196899f006c2b084ce8ad32b342b0c00300b62c12267c4eb1596465401a801b0efe293a15ec4cf1fc90aa659882bd165d00d627582a9232a000c56582a900062a1c16b84f90552000c2759195006a15a45628561046e28fc54d8a151bde0dc45608d9514b115a60f082a8806b13e401a82a90006006c1fa8a230ac300f451f42a98036293c154801b09f200f451942a9803613bc27c801b055250e227ec177159911ce3008f3c86eb11cc5984197911a293a01ac4f909d61c7c0bd803517ca180432e8e9b032e3fac7e0804509fa3374413837489fb215c50c43758c02286494a8a16806b13ac5f28feb0f561ebc28084fd00061fc411b93fb006a2d544988374806b13ac5f285731fd61eac3d785010a0a13f400187f127f60b5c01a85ef00aa15845518adf151e458c57b4561846e287c2b487a30ef62b2c25e80b5056e06ac2b089ed1515)) (q (ReplayFast.packedGroup 6 0x39540f543818d0607043e88ac5155a22cc0348291150e3274561883d10cd09f63b28a3e82f309f48354147828e0c5415a40f782f2486407b41e783ce0ec21bcc39d07610db628a846a85bf22ac132414b83da052c3f888b305be46e43f3415780c6055a19fc0750701024e04087a50126176216fc273001a52a43f542698c160de2124c57b1a4a2b22122c0c90382110a118c84f2d660ef42504025872a00920d3c50d0735066e0ae8be882d3076c3f2415d838242bc6ca84c90885053686b8a6880fb17e439384570fa624f449d8d4511f2190c22d8ea280f703fc2cc4079806a01e2023c6050c0e02ea012c7070c7900668a18c3a802b01f408b807b002a009400c829f17de05ac29c836d0f490066012807b002a045c02387b30ab2016c7e285330b32105c00c8245259a1c343e64047804a01ec00a8047022e29940a6857b02ba05a449d8be703361664266419b8a76046c533415d804a05340018a650af6002c0238515146205747e2853b242a046a0aec02500f601fc29488e709aa091402f9026829b01f408b802514ca05740cd80470a6614ec5338003023624a45e2814d001505a60018c6d0015057620983d920d1009603d82570842183c7e292a90432543412880248237004c3da407b822e046c2998559033641aca5a906700060574403807b04320224124805302ce14e402386270f4a228c30486b7017a09a43c881e482bb045c08d85330ab252d4001906b20ce01ec10c808906120be40cd81670a76002c19f8627114602f451887b912522f140a6ca5718de296a08dc07b20d605ac0b48ce702ba3f1203dd06b00fe0fdc0b5811705ee046c0d387a480f301e457a404780f6011c0a6823082bb045c1789067083633242238064829b053416f8b37046a0864954414d871a181400a807b008e045c03e8bef053e053412294b4829b0f0c0a6815c848b005403e92a9044a3f1426a8025082e4b348df407b822e01f49bc807b255252d47e2816b037213541188417084201941128145004908c69bc8301023506e61c6830126b101ee08b807b071a41ac180942f20cd01ee9bc811700f6419c3d1829f07861a0c0aec2310c760944122407b8006066c08b807f02d60cfc29985bb0cd21a0433d95052a0e0fdc30288c327c9011e08b816b296a011c0dc85bb04d205ac08b94b5008e06e42dd814d09a614cc0b3815d033601ec3dd939b07f506e608b816b296a059c316942f071a0b7c83581b911450fee26287bb0a4901ee5ee848d078e41aa023c11702d614cca5a83fb098e132c2dd82690cd601ec0a680472b1101ee08b8533098e156c8b79027060201ea2ddc07f0786179c30283f687f7155c1fd45b581fe14da2d9c4612286086407f87d88b5f064c48a45a98f6a406c2d2c6db0db209922cac62f2b41162e0068c2104de04622bbc17302e22ee413242cd83c22882111c96d059a2b020c6c2d704c903461118a44805b00b40684049809206322a6c0490dd50d2e016804906950716024802d038904d602481348a3f00b4024909c820b00b402481048a3b01248304433805a10ca1f2c04907c90b3e02482ce833b01240ce425b8092096a283c049005a398a037c02d00dd13ae016804919e90b3602482cc89cf01242a644a5805a3302236c049005a206a22fc049005a57a2013c02d004d1116016804921151106024802d254504c60248130884701249574403805a3dc21fac02d1e5d0f760248faa86eb00b47634371805a204a1a2c02d102d0ce6016880e863b00b40248b1885cf00b4024884285af0124016883e857b00b40248820855f012440f42a9809220ea028c04900a10a8e02488368517012441a4265809232e2117c04916c908766a38d9283c335146c98a26839719ec38a8748834b0a8c3da4193852a29f2057cb0314fa2bb457185f121b900ce33c8609055d004600884f28063141c28f83c1129e13cc306967e805b00b44e5402f8cf20f0428380e0805b00b44d3802f137e26944cb402d805a00bc4df8997007a266a016c031135e00b401989ab032602bc4dd4193933e00bc4df899707aa266c047c08f0cd21eac40c81df0c024a5442b8d9508e6070441e829f01e252042258ffb00d620243858718815f0dec1ee88a11182064a018c02f137e265c3fd899a805f272c05789d3034a26ec0188033133e072c4e381e10e62270c61889d3006200bc47a88f1110624fc10e921b1345087614f863f0c4e1e9430789b3000e139c07f80770aae0d7c95441e19166273c2f8863f006200cc32588ed11e224fc59187d50fa60214190857b1366001ca2d845f1385072e05789d3034a26ec01882c10e4e30bc4e788f106fa24fc59189a2834b266c0d289af0c7e1bbc4cf41a59366272c00189d3039618fc018802d0066001c0f0850d069a153c1b8821d138e1c9c32488f3177606944e782c113763e5482941a5800e14343ff81a4843b087400341e18006274c4db8d370006274c4db857f005e00cc27141cb8c7e00c401780331396072c4dd85f1186223b44798c191096064c4d589b30006353c4e9834d136e15fc27141cb939600c4019867b0d02271c0e589b71dd622845d288c10c8e1e6c81641cb939619ec4e38683006200cc0f68a4f0e4e1924479884b032626ac22289b28327135c0c940fb8192460c0da804102f2209c11780fa82c3) (q (ReplayFast.packedGroup 6 0x91c07a825f04962b2a121caf71e66090c7b181f305b62c1212fca3103e62c141938a6703e6097c56c824315763ccc54a8b050f560db440494bf03be31ac5774267851e2bf212fc2431e6607cc33d866906b62bf2121c243106619a423c4247800e00fa121c33517c9067e1b88fe0826f09b40cf40bd826e0ecc3078611017904de09b82dd06f2029a09bc1ed000604dc8988063087e3bd435f93770eb217ac00680e3173108ee30283650c6908de1508cb4844701b43348e6b0c02024423990211b2a32ac413838b0af242a20fed60f0c0219a43a340a3814600fa0fdc1c10cee1ebc42b8c8d02ba0fe404340a381461ecc00188090476022c11180a30f66000c4048689000e361411b80850af6348c2ce804525522fa40fd8e87175252d4a91955f25e107ee001800b03fa004c0fd9206846f028c3d980031012002c11b93a50477025c04542378006002c19380a30f662024048823703fa00542bd873121c224eca2d938126f2022c1b6829f118603ac302830b08a108de00a857b2c561d1403196630b66022a111ca41035a28f2106cb4f2dd5029603a80a483fb2b4c0d68ab48147028c3d541ad8afe07cc00540a383fa07cc106800b0afe3b5c2bd81ad014619dc51e41ad9dae002c2bf87b3044606b40748a568447002c2bf8683147908360f9800b03fa15fc3448a3c83fb07f43448a4083fb1ecc0fe81f32b321a0c52040e9853e19a433b809101d21e920fec677148107ce001803e83cf2a2424b8ad0838b15646fd811120e60ac424741618726058461c419d8082218414e419b877e125420440ab8c2202aa034c1fd048e07fa02ecac9007f28fc10681c500d2066c55f803f1166067454d805d0a7603c456081f30fe2012c0f38ac5006a22a20f9c03f0cee124c005819d1536066c55f81c500d212240788ac106f6017429e8541007e19dc4b68aad04ce3b5c81e8ac50c120c9c08e88d512120d5c130834a823b2f1446087db1c363f9201fc1c500d21ecc0ce8a9b01e22b0c01f811d0b6e07b465985170a02002c0f98a86823b2afc08e820d8ae62a1a08ec1c500d200fc0788ac1158604743f8800b0b36124c556403f838a01a40788ac1158617c40ce8a9b00ba25b43468a8706f6083455f84890a8214f408e87f100161c9c8b986e10a0e0a8c6ee8831007e0f82106cac3041a2f440e2420d8d1a2a1c0e280690f66067454d80f10f4e047455f81ed0a02002c0f9caad0e4e088a08ec1c501e22b040ce8a9b00d2017429d811d158a449c52c41c5833a01740cd8236833b03c45608a23197600f46c28ac30d122b1c0ce8abf03da1ffc27e800a833b288c6c28689158e00f456181c501e22b040ce800b0b360b0455680e5159506765118d850d122b1c0788ac1007a2b0c2f881c51976017429d87f115961b740ce8b2b19e62ab448688e5226106765118d850d122b1c0788ac119761fc456586dd00ba15142a181c5091200f456196e90a2a14ec4b6871f006a1cac39481f3041a2ab41d5819d0b020b5c275882f19e200fc12f420da2622ef41d882dd13a22da20cec4890756170c0ce83df02e200fc41882e683e703c456086dd0be223640f5cde5113d079e0788ac10d921b743e38aca83a344c40f38bbc80bb017452c41c5950e2374607413789f644c44dc857480bb074454d80f11a4604dc072818b00ba2f94511820d2676032466a81f3089253042ba413783a22a6c09b86891b0a288a09bc1eb03a22a6c0788ac1158e04dc0f6850d0ffe07140054137955a2b1c0e88a9b026e2b0c01e8a22826f074454d8d23150e2afc24481eb01e22b042f883ab0b36002c3f88acb0dba04dc6888ac50e3e08ec3d78a23041a03240f982b705764d2414f87a1048508ee0e883db153507ae0e88a9b1a462a1c0788ac117c604543d68cff155a2b0c2868ac70be22afc0f58acb01062b1401a86cb165507ae0788ac1157e2b1c2cd800b0be21b748518d1b165507460788ac11446066c55f81eb1c562a1c08a8cff1aae2b0c0e88ac683d707ac563823b1586025c52c423b83d62b1c3fb86890336288c0788ac104762a1c7f58aad1dae34ba11dc1eb158e384c51141eb944607acb748a8683d7066c0f584b501e2152a0f5c19b157e288c0788ac100d25ba4543837b03d61fc4005823b15861fec9a88ed709b508ee0788ac105f612244b685f128221c9c55691730a121b7c2838ddd1b3e3c3c1d08dfe83d7288cb748a8700d2066c55f80f1158204546ab8ac303a35044556419b8336288a0e2cacb058242bc561419b84762b1c0f6800b0a3603c45608b9b215e1ffc1f74103a4ca1f52078ca3f14b203c45438ff90d02066c00581ed157e0a443f88acb0fee303c0e08d230a0a46840f58a9b155a09f417c83f90c7218f49a486c9016a1ef2078ca5901e20db451140f187aa2964148819b00161fdc3f88a3f010f1a0c08181c11cea09f402280f1011e0adc9a482bb104e136431c82510716021c38c419b947e1a0c2b9819b020629640e081c5008a09f404b81d084fb0704341885703a1071652c8e750382066c54d8573150e1a0c13e8acb0f9e0a444b68feb011e146c556826715862afc4048ed7075632bc6358f8b101a38cc6338329158a1b6c0e2419b8ae63704022819b14b109f614887ff157e29641be88ad04fa2ab4616893d1a8a28fc34181c10702) (ReplayFast.packedGroup 6 0x92e0828ec90496096c02e425f889a185a12dc21f04320054b1592a9001a11bc84c85b505da3a02125c1051d92017412187a312c241aa121ce8101fe0bda116ce8101520bda082c10505d2189c740822381fe0172082c10500b9074627d8590820b000c00a8343020a09bc3ec91430836498a082c627020a0054001832127160d0c85a822d0a6614dc210830109de088c30481d1046b143406a8ca883a3189c0828015000609cc12681d0845b000c0058627020a009c29d854f2552598c27785e10c120be402987b91da624a42948bc50fae028c27d84ed049a35620a4c149063d088e28a84708437021453e420d80162c0a0fdd03502c507ce1448252838f1c946da40578516015a0e2c611231106e6185862b256500a60148410836338341fa41af802600220cec5f504b5060e0d8954482ff1e442e8879282fb1b9c1454165865e0b5c1f241618976130c05a904f09710546289819d29b5011e0e080470bd9052e1e084f4828719ac30092530a22292a09fc7410f2504161638559020a41ac2b0412f904e0b0a092c5ab029503c624280f0820b15640e287c3046903e63448d8481e310843048ba909aa3ae41b18143001903be289816081a707045f690792a0103063da87b91a3208f421b854c808f011c9a440918eb617aa043c0c5008e2e4a03ac4610ea101c6078803f8a1a153c1a681b91f264de407f403b800e1982014c345115d006e2fe817c800f00a40778007025e00fc25a8091010a1824043803b00ea004c2f781252dae379430c837b01f22a42003c07500e203bc25a802903da002c04381050a02030401f80070122306c2c690af010a13b425483c70036209c0929539002601c407784b51bca034c0d58a04824b004c07c8ae0820b021c25a8029024a04fc28d803f000e42bc25a802903da024404283e7147a03bc00585b714861b7414a84ab05fe55bc8f89207221224bc49489350b0e162439781051bca221414d882b05ae0b441a98a3910c608b40d78f5c827f00fc01481ed010e01d425a800b0122021409f80130036481a09fc4b50122021414a802903da0f9c0038125010e01d407787b3001604fc38f85c712761f5c2bd8a1700cf19dc1068066827f00a40f6800b094e481a092c075021d021e077812f00e212d43d98075010e00a440c8a1680eb12d403a8028816f1b04907879480eb200c01f8eef000d01c650c807514ba00a40f684b5024a298c36e800b016e03bc52989590b6e030452b8a59095601c413080910a92151c04295c90012481c8f89109126a1cbc2c48105105613ac1a9412580522864401851b2d9628d203ac03f005212d40038283096a024401495c901de01d40f6800b006a2d1c3d98be7043503be014809d0f6612d401481ed0a2e303c27c402983e600a2073d27f008502b63fb8ce501ce03ba02cc1df03f500a625a813f007e0244003800b0a7e00a404b8a3502ca1dcc0514029896a0164056813f007e01d40488085000e1804334800b0a7e1ecc01a802916220e42014c4b500b202b409f803f00ea00d40488085001614fc0148ca3296500a609f800b024a028c2bd84b500b202b401f8075006a001c33487b31cd602440428223108e0afc297839700520f2421385352abe003412a8b230b0a160c16b853f127a24ec6f88be710921ed43dc901b0b5208f44c64125896a0164056813f007e01d4048800b0a7e57bcacb4075800e180403a40b1806a357c08d40ad80b21ecc25a803f000e04940588a43015a2972092c0070f6628e40568a52816304fc29f800b007e02c44998d6d125222144978df1096a02441f3808502a20dec22c8c7712be12ec261879f095e0bfc16982d1024a097408388590639054629f893b17ce00fc058c4b50f72001c04895c9012e547a02cc4b5048e12d402c80b10f6613e2058c059012e28d202cc151096a002c09f96e9007e001c04880df0c12021405880a300b2025c50c40598a7e05fc2558eab144e0a5402c893a82ff2adc5588e910dba5a920a8c4b51ff2054401f800703be28620a8c7b31012389a03ac09100ea0cfca4084b2827f296c25a824703e61ecc0568a40825f12d4123412d827e060a08ec027023a04b450c411d8ffe071c085c05b007d009e013824b02a102ae048803e804f042c05581f3004e13e4b798026821702ac01f800703e6009c1b78a3081eb1c7c60e84ce804f29345188243152a02ac55480f515ca07cc28d850915764eac0138aef000e05fa013c2430a3607cc28493ab015652fc55d8ad901ea2aa41d48a9515ca2c144c4867704962bf416586091596024404295210216437408e80d91172235401384bf025e33a2125c09714cd090e0a890af149905460558246823f1114132410b8cee03d40f98b05010a548463d8141127a2b2c1d0888102ee486c3049156815728c407a8515149a5ba46c28689021600fc0bb8e810f4a21ac055410b807e29346c286892dd22a5401e80f502160aac0f98aef04ce2b643d18ae50be213a457e8515160a05dc0a8811f18660e8427694f9135a4ddc3648d7519e629fc48681791bca353a08fcaef0be22bf447688f11a8a306449f890d1a9e2c8c6798a7f0d92047c277410b81ea2b94526803d15de17c40f98d850d1213a4b748a9501822aec5658d93069a122c47640f5946203d440c825e81eb07cc577810b0486))))) (q (q (q (ReplayFast.packedGroup 6 0x3a4441389411ada28b4055853b0ab23524404820f143902ae2108fc501e10296021800300160044042805b27f600d401392052705027602e8003001600441f48055008605740ef80a50286016c0138a2d143a53f4523409989f6182409183b680cf010c072815880b3175474891ef0dce1ba449e893b07ba319c4438129058a32ba00dc60911661ecc008871f01ea006c75b4055808600440428a2500ce1ecc459810f00b25ba404c809d0cee04543f8800b064a015449e8b231d22078c02e871f01ea15ec304801b1fb901560338043144a0164b74809d007a02ac1f18099155e2a7433b88b31bca37c402a8d2d0c1209e429d805d0f4a02b44138a5a815b00441a840ab8086019c5128059013a0044b74803d0796042a04ec04301322abc0338a2500b25ba454488b30022021456880a90756002c1928f3727ea0b6c49e8ad31a8a079c3418dc119dd026602c8067008628943fd80e5048d01ee254805c80e3495c02e4067808629040218a25004e001c54e85150152167a02cc043148100e64598027000e00e451d4043823a001c3d981ed00160044042804300e2295412380970cee01648578a0d154a2a7c28085170dba481c38f8079153618240334071823a001c51d80438a1a0354021850d0022348c73a8070808728d4021836d142d01c61c7805c8087017400880430a1a0e3a021c11d03da002c4cc89a901a2043a01cca1701da28d2015c0110fe2049200ac1990b2d0046055807b008600e404e88b3004e004400a8615002600ac59a807100160c9c52b8c01013101ee008803900f602b407c80b1075602a4465800a816302b401c80f91a462872056c043007222cc013809d0146004400a8615002600ac59a80ad0152002c5208c6f1472485c49e85110a7607aa056c0a900f60eac008800b064e02b204ec03900f6010c00881ed0a1a32dc04e800b14720c9c51e83ab015b0b6c5234039802a18540088091149201ec00a8039004e0b040cb4099853e026203dc02b03ea0172038c0430d1d005600a803f8152083200ac011007e005403d8071002202c40094071802a01ec00880131332005403d801100260db40158d7c802b001c3b18011064e033c49e8d45008600ac00a8a431a464f3200ac071064e033c0088015127e243c49e8d450f661f3c015804301620db405681a31012549c50e8dd9147a317c52240b19432370451a40ad8056010c008829f06da02b40738be9133228f450e80b118be28a200ac0070f9e010c015801100f227ec91c923d015a0a7c1b6805d002a1e949bc80eb0c0a1142067c0070f9e00ac021801129a61f54a578c6d2472069c05140b195be0db451540ad81960c2c0e54043808602c452180b10022033c056800b005658bc06788b3004e037c0088043002600ac056800b272a0c9c19587d481bf033c459807b004d033e008803f015200440218013015602c4015939500160ff452140b180860044048818b015502460bb805c8087010c055407b800e1d8a029c55b00b9010e02e84fb00560044156402b80561b240218601015612cc1c684ee808700ac0088013007f042c013402b8056024402981fd015500ae055802b0cde36140488a188057004408580cf0056024402980ab0022009c051803f0a2219d402e8003054e002c1b7960f00c6017c058804308ce169c29d807a807f02a402980cf0056009c0518011012200d400587d3127e243c01f40cf80ba000c015801100b602ac063c80917c500fe52d8cbd14c500ae02e80ab07da159c0f680110a9e0d3401f960f291e01ec389858f0c160d8c0158274812302ac14f80910a1a0174251904481230df402980ab079e0a7c05480971012017400a80e90f4a583c792856d0c1603ac228405381560044029815d0121029e27d81d109a60e641b183fe8123037c02e4053819e02aa01cc10b002302ac31380110446014a008c0110c4e0242008c0531d020bb4008824b0e3e041436480a71d66113459480270a7600e40f68dd1001500e6013853b014615d46b08038814f3a0414f8053014e135426681390451029e740838d014e2ca472780c70f5a0a7c12580bd03da017400a945d001a1d5c65440c78c4e0044125850d00ba00544088750817b2024054c00300b9029e12586af20e60172029c24b020a02f4740829f014e1ac4179825100a62d0c0548389071a1c743bc8b7c8153135426681450451029e3138105049602f4048c05d04b62cda008c24b020a189c0488011014e043405e40a789f626e402f80610c1e0e141c6836506c60ffc9bb84f309da056c063930301e6038c23b85b080230244313824b020a004403281d1014e02a405ed06b1aba13ba054c6270122004403281d1014e1064931805c814f02a4740860f08325902008c0910c4e13ec0828219002213345de822d0f4641ac1b2950c8023041427d809100220c3c10c8063014e419c3d1906b2a1a2cdc1b4857509da172c3d640a7820a13ec0488011061e0c2410c80630c4e092c1718e8118b6090c1e681130aea029c11a401184320bbc17987a320d6543459b83690021024627d824b020a1ab412f86b10d5e4b7c3d288c309de0bcc13380651652393c842809102ae05e426983b9078e3f0c05e8ca882af13ec1c2836306fe13b42958156812313ec266838506c60dfc27680912811099e02f8eb30bbd) (ReplayFast.packedGroup 6 0xd7a076c671033503ae303858a81d3182c99240e78c0e0baa072c6070231037e30685ac81af180407e40d58a620172068c53500b9033e209805c818f14e402e40c3aa3601d4022807b0026382ca898b8a818314fca67400380063e7205ec0030b2902c60018248815f000c2d740ad8006064a055c0030a4d01260018048814f000c05740a580063f3a051c0032525027e001845c813b000c21a409b8006085204cc0031e99025e00194b68127000c665409180065052047c0031495022e0018ad6810b000c4c240838006202a03dc00315e901d60018afa80e7000c403406d80062c02033c003152501860018ab880b7000c553405580061a5a022c00315d9004e0018ae28023000c56b8b01154e14fc05480550af60174008871f0e8a4a4c08b85390a66106c35d8b3d24822992008c00301522b5c5808aa7008a0154106805d0b0a160c2bd853f130a004449789291be222140098a7d25260c9417f801b00c2040429c853300b6106c59e818500ca0484033831d04ba064c168406790b2100c083809b097901860018a7d03260b4a02dc53917b614cc20d8827167a019405f809f2cfe00d200dc00314c9004e02d80610ea2006c0098b3d02922f6c83582f080c318440e28ebd04420a940e481112c360bd2009c75100362cf40a48bdb20d6004a02dc29f00ea118459e801b0a72106cb0191430025006e088801b01fd004e5f98c3b17b6004c006401180062b5c054820d00ba15ec0228b01154e14fc4c28bf50f72299410d8305053e01d42308155167a2b8c4f4845f04aa004400683a5022e095c00940558152083402a8c6c80af57cc02e405580062a9c29f893b12822f9c6b687b9069e16fa022c00315ae2c04553853f015208344c2869b0eda2ae42ca84ab008647bc10d805d00960c140228061084e106c13280c315da3e2c02a893d127604c46f88be70182434a02ace4504c60b5a025c53f12710116001853f130a2994182960306421f5c214893d128237c46b690d307a616f41eb845500ad010e18381731a6500f6003934080771a2c020851920e100d60018a2e805712642024027857a241a00dc60f2cc64702009c16b02ce14e4b2b88a28023104c5f986510c1e03fa005c30904221f62003d33b0892420c4ee933f22864a3a002c30d02e9000e00280030022286400596e914ba1a0c6e08a55000e009c677810a8017000c00d8a570086022c0098a63000a01540088a192dd2294c24480a9001605342cd893d127e250452f8ddd121e35b401e85c314aa28241bd8f2d0dc2126a00dc01b005618fc123402b80361d7400280030ff6286200dc013008602a400280e5018d004e0018a351166009c003800314aa006c01e80128037000c123800501f22862009c0031431001651a8003806a001450b801300060242009c013142e006c459818b0076009a001ca1700060114341914104f9004e50b8003000a006c0098027116600ac03340138036285c001804517d200140218011010a028c00980a923e2002a001c05d000a006c021800300da016c12640058036091c0028d23009500e62ac805c800b00d400d8039116601cc07280050d262f92039c03901061fc445980350096019e008800b008a006c0218be907ce28749fa893d145a28a439382cc807302a401c80350036012c6ec8cff03c900e602180a9101201cc033803880e700d45108011010a009c054800b0036010c0518035008a012c5f48c6d128235b449d888717ce24f402a8325143a0a54241901b1f7225441458a2918ce0eac0f084e30e761cf406d831c8097285c01ac01b06d6017200dc0930036012c04b8677006a0fa403d40358126006c02580970e3e22cc01a86091fc60014047867700e5025e38f88b3006a18242b7404b8126004402586690c020684085408f89f622cc1359553014e07dc1e3807680e7024c03d801a8097006c049807300961fec03dc07b0215012e049810b0036024c459826b008a00440428609011e19dc02582790f4a002c98488271646073c1e381a9127a220490d80d717ba0172047c01b00f601ce00d80931166039427d83e904d601cc04c86090f4a07dc32a81d880e7042c049401b80e628f4039849100e6025c54c8093022a1fc400590af0cee01544598ab7008600440428a850a4212240478ab104560dec3048279003601743d2882708c614ec056401b84f2182433b8169022a1fc40058011010a15ec76a87a5104e006c5d48b230a761f1449e8de51be2058204bc073012d024e0398027000e024c54c809787d22882049c0930cee025c02180a91012355c50b4093812e010c60880bd022901ce02e809d0006025c052807300160044042804300aa06b4748893b17ce024c0138809000e069466181f0812701540d680030016004404280431d2225046b6893d18ce37c404e80a500b6182492b84d7134a025caa987a5104e1084055809304f202b429d8b450f8a531c6d2933c8127135c2918093074215a47f2853b298d02ae02d84210c122cec4ce869f0ca615a44c58b44814b000c04b800b00aa06b400880851d2228b44a08d6d1276221c49e8c671be20274001800b00aa06b40088085143e001c5fb84ab1e9e44547a5802721ba03640ce805b0bde289c33481a0813b025c04e805d0006002c021801107d201540d684d7010a029430495530f4a)) (q (ReplayFast.packedGroup 6 0x13c0bb810700da01cc0ad86db0db214fc33f813104aa0a1c3cc80f908f60be42e687b90b0624cc0b08d768263022c02d87cf000601ec02281770026041c03681690cfe14fc03984010512089409882f9028d05a6009867f02d104c63e78130828f025c74e413180360a7c0b140f98cfe1e64200879104ee09c417982ef02221e8c64f80f8820f17e43e7812b010619fc0b481070af6033c7058287127623e40988147028604943e28065037e08440f941478f9a0174966840d047610ec355906b0f26080c13b82f6826304c411187cd0c0a065496641078cfe05a408381110446181411d863501f2112406a41078cfe055c0638143024a08ec212970500ca11941448708809f000400280ef011e000c022805b00f6086c19685f90f9e004c04580850d9205e459187b3127a24ec4a18f53108a221c47c8e891056061402782f9047a0bf43e687c90036050c0928083038201943b681f3028e080c217404f865a366c168804f040e08cc10486cf068a15dc220858309021702027c4af05a20b4c103823304120fd41a288791202216c14086f106a6013c0b88106830b1ecc364853b087215043e387cd01060be43b682d10466051a0bcc06d0a7e028a095c12b259105de03080bd2c5105a63038cf682bf091400d40ef8002004c01a801b048a023a05cc67f0171001600280348173070463081b90c79001605c805b0002004c03d86c9015a0a5c14c801b048a0324002806d02b61b6c36c80ef00ce02a4106807302d24cec0af4169872a273431881c30461057e045808500c202f46378043127a0a8c6338ffd068902e63ce82930002004c045807b010a1b24054820d017201b40af853b087215043e687c7091a020c02280030eda051c04b823305f2438449d888711f21aac206805d02020b5410d830d0035057e00080b900da02a41068293002601ec04b815f11722f14870848d0089057e00d8b61061a02b2095c7c9024a4b3205cc0a901720004364815b0f6601cc045853f041a0a4c009801b0256000c04b8e9d011e0be40af412b81ae1804333883918fe213c12c8f1a817300fc095801b0002018404590c30f9e01b405e80610f3e004c04586c9015a312c05c853b07e502e663384dd08aa37c462582270a76020c25d83190eda2e8c05c414780a2240c378412b817a0184045807b010a1b3436d86d90086014415782a3116e214c29f8043010a0a64016801d1a2e31945e383a3075a235cb09411f881a0352000c001003500e63ea873902550006000821b0c2a026c3648c4b0a760c340548039023e025c25a829305660ad40a3801510d205a40b9c12500c900563ec8c3b002905a614c829705260ad4159820d0116021412081b702c602ec12a835506e25a7c095ce4518160c7208fc0a9012e00e40b480a9041a047c0018045000201ec36b808b0256160c3ee893d1276351447c9267041a12b42578003008a01ec04281d3068a21cc81b8b7b08b6340a095c4ad095e17cc36b808b010a05cc2c287dd127623e40bb81d3068a04aa0bbc08b0b0a499a0b9c0850846525c67641698152083408f8045000201ec36b85f3108a24f4870820d011601ec02280031df6160c2c285f3111623b442288fb06520c7443881690416063c6764169863a224c2f98b7b198e0d74681411f807201ec054820d0dae1b542f9808b010a05a403080bd0956211446c893d1af23d2c08f87d282d3185404d8001043600e425a86c90036002e625829f2aa61e940a181250c16019411180f1001602ec19b80cf0155000630a803900f602a40ae809b0dae1b5436580010036083404585830b0a05a403d85f3010a0c9407180450006438449e893b108a3d4c44388f9095e05cc1038209009105ce1688cc705fa0b7a071c20d017a022c2c185850af618540b98827078e13d40ba869101c600d20bac3c71cf619cc0474173aaa60c9425a808b010a1e94305816b015613d405d88a3020205549898255063a0b5c0b0813510f2366c443888f030d05ae3d2860b2aa656a419b81571362050c092907907d60192000c07b0c2a026c054803902d2083436b86d50be61b240b5820900020cb404580851d2224ec4a088871ada0b4416c82f90f9a14ec2bb85be82d70cb40b587370e721a7486e8085095e12b41fa834504ca110417e8f3882d7022c04291fb0fba0fd44a082651ada3d2a0b4c2c9015900e630a809b00b602a40ae86c902d2185401c80350163032400d4039841a00e43e682f909aa13440b5821b064a02c20b5cf43087a4034aa881572c163b0c09d8bde816300e402e80b102024b043eb41698072312c00d416780f60114001821d06b105860b981710319057603d80750d96004a0adc07b0d9a01d2018c6710061056608680d48087151402140f581ea054202fc05f05c1017629b805c82af14cc02e4155aabe01720a7c31700b90536294805c8293155c02e41438abe017209cc52d00b904c6295805c8223044402e4117822e0172094c41700b904962ae805c8247168402e41218b26017208ec58f00b904662c6805c822b155402e41138aa60172087c55100b904362a7805c8217107c02e4105882a017207fc42100b903f620d805c810302041e84031805e00c207dc6d32b8103e633f8372817310c405c40f58a3203ea010c0210a3d007e00f851c81e714640a740f180c6) (ReplayFast.packedGroup 6 0x34402287271b2647a447686e10dbe2f1c69680e5097d034602a820d0036044c070821b0c12449c07c82f90f8641e418a8313024e03f40cd80d326ee080c38f800d1646048449d80d1110e040416a40f9822603d4033807500b60274009806101c204546fd86c90956098405685b90266238407c8f5c826717d42fb821b178a21f46bc8cbf05ce012443681d7243503e60d5950100690386304811301f20384090811d0b46034c00683110222087c61d86c701fe41aa049c1130126039a070c7570eaa0384090800c81f3044c30480e10b460252070c7570eaa003408b80d101fa1abc96740d39652038204ac11301f203f407f92cd00ca03ac08884b0812703f4b05405f8c061bec02f8113022a05a407e92cc804f009c39f405580f608340698055012601d439180f504362c8c192893d127622040478005015a04cc022809502e3070400d413391f2041475140958c0219b404a806b04e9034e02a809300ea023c03380610e46086c591893d1a8a3274069804481af15ec07c40d38cda180400d8b0901ae00d422580d2812703d403a8005041a016c049809d002601e474988e111ee04148a4405581ea04cc02a820d01ea016c03a807b000a04cc04e80131d26238447b8487020b1034073c11901f1015608c811302e21f3406a8157259a0c4417182e52902045c0828129091a0034075860701ce015455941338266006a0b8c17117d904ce09980f5041a0184033807b035a01141d58185103a0b6a0d6c30d028e06143888805268a023a0c2c1ad028d04ce07a80938026001403d8067041a0294030807500b6027c8198079030a12ac81e809311d230645e6858902662f4c4858432833b03fc0ce41998332045c3a241b18ce6076c33141ad82222fb20d4c4d5201a01720a2c119201e035207ac0f5003504ee0a2813b09aa069e02e8f4302ad06860d08c4a834b0ae40db82b9037a26c20d0c7cb182e020a07ac03506820324047933f01ea068c6a984d5201a02a410681a126d601720d1c313267906863e780350342023c312933f01ea03241a08013011602f4030806718da24ec443821b0346420c99e87a3104e354c3e584d50f9a020c3c0877906c61bd432d816683470be483c8d9b0ad6040426a8389104e0adc0d988a283430c34896403f9ca200fa0cec38504d1042e08580d4833703f436241998222065c75e8222832f03fc30786be82070ccc39e81d5020506564f48b1508f9064e3068daa83170f240c5418da2aa01720b4d377001a048406a405f8216017c0b4418b88d215c2093c6090eaa049a070c0e10d7d061e2ed815682631afc0e480e181fa019206dc1311b35007e30c86210bee08e400f40d981c200dc278404981b60364024418588fe1cb46b9839e812b0f242ec8095039e07bc27a41798c0231fa0b8c11102ad05a605a81618216047406a415d81fa0352093c10b0d7d045608987cc81f3044c06a40eb8446055a072c13309cd02d6087811500c9026e090803f823a0032016c1170242055a002c01b01f20004364829f028e026c002810f022a450c03281c305650016364800101f2051c04d80a900da0a7c04b807b041a001402d8085005a1234022800321c224f449d8d4517ce34640d885a4805b1b2400080f9028e01b40ad809b053e00fc01680b5057208dc0e18161002900fe03d86c9000203e40a3806d0db6056c04d80a9053e025c10682c9000a016c04282f92286127407580e5105a17a4227803f008a000c09494651d3a088c14b854905ee055c2d28c0d020f21bc12a820a81cb02a404b820d00f610f41c5805d044606ec0728f45039e01140018c6281d7450c24e80a9041a080c172803f087a017201fc07b105a113c0228003081a17e464a90e0805b1b2400080f9028e01b40ad809b0152025c03d820d000a016c04281070a920b3c0758203007e20b402280030bf25194870802d12760d5447c815d0d56103402e403f80f602a4075829f012e049c0ae8c3b18124e2c606803e82bb0a7c11181bb0565049e054820d010a0d54302836506c600b4630805d28ca04dc08b80450cce049a075c29f0152025c106808505de022417a938b01d6088c1aa802d28ca0114333882d06c61072083c6c9000203e40a3806d02b6026c14f80a9020e0574177808905ea4e2c07581618222088c0328129093a0e2c227415d820e1b2400080f9028e01b40ad809b053e080c0ae8f45105a066400a81111082088a0aec0a900da025c03d820d000a016c042815c820f1b2400080f9028e01b40ad80a901360a7c04b807b041a001402d8085020e070c1298f450406057602280030bf251948708e9d052e0a6449e893b060e37c447c85a509821aac4558339081e10aa0a3c1131895041e11f828502c503e600d800101f2026c400815c81f3086c056800500b6000436480f9020e3d1440080a900da0bfc03d80450bf20c8c106800321c2329449e893b0a760264443811905a604c60808156820f086c19180ad000a016c000807b0d92056c03a806d0fea0834815893d1276221c04780d7008a17e404c811302321f347b2815681f3070404740ef823213c2002c01b000a023c1228034807f239c068400580021b2404d856302b9000601f808f000a000400986c9009f035c00d400581de016c3e780050002004c045807b010a1b240228003011e))) (q (q (ReplayFast.packedGroup 6 0x5ec07f8673026e2e1a011c02f0045038600d86011071037e0a781a6808f006c24f8519008e0104326840b0896023206ec01b093e19c428c8041002e480c07683bb01ba02ec07b40dd8d22309400640d797f6006a069c6c10d7e06049a9867d2439034600d810d02b203fc07e83c524d9031600d850b0305030e29f808a812302a404840b7805a058400640ab8b120cc43eb40378a0600dc3a640a397ce23e43da86a30a76047a01dc49f0075012e025805a81071d040c0405f80a6052403240118e82182487986bf0106487402f400180020042050c001014502460008090813b00049e540938002447a039c00100e501b6000806c811b000438d408980021c72043c6e902f9020e3c7921d0d7d01f6143817e80e303fc363404b80020834045806d017a012a031c1111c9e066201fc11909fe127c01f85e4806f00dc077403981aa03fc075402b8026016c04f94fe8047182401186790782048c3204021819e0082011c0df029600cc832922701fe031a010c10b02ae045c006401585ce41f485b400181520002005c74107e1000600d8097041a008400086f50016005410d808f006a00ac09280fd0f9a0be401187d7031a24ea011c57b004500ae03886f520f2582c0a180650512068c0de9405056607cc05d87a32cca03fc74181f8802b1bd40cc830d18961f640a181252bcd002e01080010dea00543a08609024e42b40cb86c101fa209c83c960b0286053409c80d30262085c1208213067a0ae400680bb175604b40b6400180360004010913d0e0a023c0e08c610f4600d404382b6800308340058003008a004c03d8015000200ac07a805b041a008404a808f127a24ec6f288f906ee00d400d807d0436081410484a5173d00ae00d8015041a000403d80a500160114001820d004203d404a893d1276023c42288f9052602b41bb830d00fa080c17a811110d2018c0d281728053022c0428061017a05dc06e83591f16028449e893b1be2319c47c8edd1fca0ddc35183af032200a2005c01b01ea016c01584ab00c2004c052807b00420054000820d0016086c01c8c6d127a379404680348073025c07a805b09560184aa9879f041a004c00a808b010a00842bd80831276025401c871f08060824047867302f6209c0b580ab029602ec04e8089056a06ac17c861f0aca0b42041c0f500b612ac03080130042306447c8083011b00c404e8e928113209c05d82b6810700542bd80f500b612ac0308021015605ac8328827018e05d420690a48057006c010801501ea000403d80a5010602241068c6d001600aa044c01b00c2083400980f500b631b449e893b1bca319c42288f91fca0e841068015011603d402d8f7701420a4c31f8085004202b414b830d096e019c1da86710d521a8c101871f1c0602249b686628107006c00a80bd041a01ec00980a501ea016c045808500421db4041800b1276025c056821b0072245442288b911123b740718135040a0b42041c0bd001602b4445407d853e0c3415a92f50566031409296588017554c005830d182e04447244023824a0572010c01b00420054041807080430344022800500ea00541068079010601ec0108023127e243c49d893d1a8a03d402d809309ae17e40458085012e3a242fc8cf300fa2f540468e0d033d008e5918022812701ec0bb80930159008603d80d1008a00541068079000a03d402d80750116004c412807d0042135c05b893d127637946a288f91d262f54751833b113a224c2154021802601ec02285f9000a01d40458061017a0d646d780c31ae240f449d8941031e09fc6b6802081a300541068079011602dc49f890f01a2001403a8cf3011e019c017803481a302dc4a08d6d127e243c49e8c67002a083403d8079000a03d402d80750116018405e84ab1e9602142be81c70ede0d9c1ba40238126086a010c05b0116018405e84ab00463d2c44580a1004102de1068079012b025c3ea4093a59204ac0a18bec80c7005418681a0802b0054400801a80bf19cc05b405580364a54047403faaca055a00ac01500aa006c01a8047011d005601f801500aa006c0318b290125013608c84ec807f083400a805501ea00fc02d8061043612ac02f8b23127a004c07a80ad003600d4047884500c6146402085ef0be22ca40228679012a1b04362831b080e1efc0264095929207fc10081bd1ed5017e00a80750e4e0114304871f00aa044c00d805f00c700d472d808e80bf2ca406980632c1500fe00d8015061a0a7c08981471bf61c0c0888095187600fa00ac01500be01ec10680750026086c19281051891017e106801501ea016c03c80a500c2086c2558b23005724f40568844802b006c00a8005041a004c02281470056352c1d381ab173e23845e280d72c4900ae186829f1b0d00560a38055061a023c01a8679053e0ad402082b32406005412780bb0ec20eec1c1802a80ab006c070820d01a203d402a805f00c21bec049405f80ea0114393806700b6021425583ab00be086c1308325164635a449e899118ce35142fd84e1045e1922070c05501a203d402f8cef0cda023a068c0970036004c070804500ea083439380d101ea016c04e80550faa24f46f291cf0d92024a070c01b01a2015408980e70232024caa9815701fe053c59440d1812e03d402d806700c212ac009809d00ea083404285b70f66) (ReplayFast.packedGroup 6 0x38c02a400180da002c002807b012e003402d800100c212ac106821b015a0bfc0049207125e24a442288850d420b42005c0030016003a000c0010006003c3338601006e00d2000c0a900da0034000800500b6022c29f87b512522f14106801700da000c007866700e60034000800500b6022c29f87b512522f144998d6d0036180400c808102f23c6c1f886b90f2e0a340f4806a803301b4001800f001a0004002805b011614fc3da8929178a24cc6b6801b041a18047bf80178e3e0252007c035002e02a4006802500c200c404f80970032003c047401980da025c02d84ab041a004c03d8005014a00bc2a385490032454449789291be221145e284bf053200a46744019810a016c25582a304ca2144014893d127637c4744801d097d003e03680a900c20834001863f0eda1a6c00c821b015a0bfc00786c9221200248f8920702a624a42c38027110a0974168400f8032000c3a08673001e01f404d4031802e000c046808e805f01b404280a500f6016c255801302362f3c90b892f0e721cdc2c4806f05cd00a610680cf0129009600b800300ba023a00bc06d01160034054800100b614fc08d8929178a24cc6b6801b002e00d200dc06d00b6022c29f820d00c202f41a4804a802f01b4006800100b6022c03d8013000600c404f80fa801b02a4001800d13ea199c07080650196014c26a838d002e037c09d8120802f000c006800b8106002a008c097041a004411180cc802301b417c80f50baa15ec01280ea801b00d4054808f017e01b41068003023e01cc00680e301de00f404b82f9017a1754364801100090036036811f0006086c006893b17ce00bc0d7400d841a086c19280730116000c61680611bb60032001c0a9041a011400b80610052006c02d84ab00c601ec0028003004301b404285f900b6038c164820d012e02545e794651276151c2a4829717ce23e43db86a505f20c141018265020e058a00bc06d002e08340228029004201ec00280030bf2006c02d8097179e0134061401b802e00a400d808e8053086c04980170256023a00bc08f006a011401f805900c6001402180610026016c106800323d2019c345807b0052127c071803b002e010428c80f3008e025c04a807f023a11d41b18c930f26250c8a980eb04f620ac0b780d906a60be4072402980c2016c25585f10051018e00c800080b3083401f804300c200d400980bf016202dc04580b900ce018c0b34043806a010c01f8045002617c41068097009b01b40228119003201ec002800321c2028c49d4043811e01b4045803f01c6083404b803d00b6000429f800500062f3a01fc08f006a01b4042803f00b6083410d832505fe011400985f10086018425580ad015e029c04c89290b12161c444893d001234641688c77010e097418e404380da00fc02185b704360bfc0228013041a135c281811900b2040c059804d0a7602845fa873b125211b444281531b35013628180ab1ab20132059c06d04360bfc63691ef127614ec44380da80b3127c34580170082102c1b1831b1926035201fc21b0126010c059820d008a043401f80e9018900fe01f8061096a16dc009806700b215ec068405980da021419282ff00b100fe08684f7007d02ce05881170a1e0424981811309a6139409140438436024c02280010086023a049c06d041a00140019206808700d4036808504360834045832505fe004c2f8811f00ce06540598061017a30b41d58c6b23e2010c49d81410f3e1ba40498fa4816701b408f821b041a04b407b853b000e403405091ef0f461c7c2bd80b2819f35e422240cd81c630ec0738c0d02ad032e06581150e2a0442041c6010cce04ac379801900e6020a02bc0f501c6015a012c14902520352010c6f30c06251c09580630032034c01080cf018e10fc07a401b82e219fc00d80250e2a032c0824019803203740718063019a0062097c60901c603640ed960c807f00fc0a240b981e2017c0d4401b8172006a096d3410035001e003801a82572fac00d4127868e006a092cb090035048e99e801a824308dc00d411f82a2006a08bc1b500350456185801a80ef01dc00d40bb8176006a089c827003504463a4801a81e303c400d410b9cb6006a084d5bf003504164e6801a81f3480c00d40f7a676006a07ad143003503be896801a81db451400d40e99d0e006a073cc090035032e065801a81cb0acc00d40e3853e006a06ec309003503660d9801a81a7006c039829f0c06018c4a380d303f6033c35d80c6819336a400d4019816a006205fc01b021a56fa00cc01b053e018c00c40b78036032428994db09a6014c0a4838500ca27340db822301e1017633981190a06036200cc05d016e03f400c40ab8232035204ec0ab02c9023600d86731cb603747278046801b006c339817b0326209c05d800d013a0ad2006c673017e1e5c3c78289001a023205fc18b094100f601e801a8167031c06a813d1d75024e157885c8017199c07080b31ed6002a006c01b0df2393c3a086090ce6448c63f819302f6024c00680bf0211003e3a086730c12049c35f86c1032e410c0d8800f03ba3dac0068289039a05540c3813e805f006c3a0802f1c9e1be4065805309aa259c30983631ed6003a017c01b005e1d0430486bf0d82065c82188270362003c03b81dd0f123daa017c01b0e821824743812f01d2)) (q (ReplayFast.packedGroup 4 0x2c8c2a38549127a24ec6f28be7003e1eda005c00300161cb4397805b00260034255802b001e17d42fb8de51102319c02484df2436162400a400780da086c00691f1221215ec0808157018e043407f8035017a044c0034011841a025c00b803500120034097801100b6008c33c820d008200644948933178a35b4636801b0af6146401c810f016a015c034958926d900660368009001a338c3da808b0a7600b401940118012067403b8223002203c402f4017800601b40048001004619e4009800d0c12086c056956f05fe481c8f889290e3e02f444282d1006a080c020810b0d8e01c459f86c101f203f405d81230111003e001806d010a24bc49e809c801b000c03680090d921b740278012801718fc004c00f0152000c036800b001201141068727240e032410d400b811e02a4000806d0016003400486c902b6180c0b8863b29021afcafa8477001a002ca40800902e203540018045041a1c9c29d844901da0282006c00d001f02a4000800300da011403d87210bf2056c005805b041a025c0498095179e24ac10d893d0a7614fc206808b015600843cf8098801b023c00486030d0a035c09286c9070e02a4001806d0012180c022820d0e4e481c277821a8017023c004815f006900260008090800701d4000c0a9001e000c33386010002) (q (ReplayFast.packedGroup 3 0x38c2464003800e0004036808500160014001820d00f2004c052800d0436038c04b8095179e312449d842d17ce23e48a8941d17160be418382030552058c43a825504160624683400d800e01b404280050006002c00080a50026083403c8f3b065a24ec96e8bcf18922f9c1b0842d283a404c1818051116210442298d748017001c03d4005800a001e04780a9000e0324004806d000e086c17f80ad012e19b4106800d0c121edc90389290e3e2214168820300e2044c02a40078012049c001806d0022019c009820d001a086c056800700b6027c060800f0e5e1cb400591f12212054c236400f80da0cb4009800d179e) (ReplayFast.packedGroup 0 0x548001000e01b400280090006083403c92070436))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h52 h58 h59 h61 h64 h91 h105 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3304,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1003 u92 92),Z4004,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1846,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z313 71),Z3575,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1186 u20 20),Z4089,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z2019,Z2687⟩,⟨⟨Z580,Z3810,Z580,Z580⟩,⟨Z1490,(R Z4165 u60 60),Z1490,Z1490⟩,Z2255,Z2787⟩,⟨⟨(R Z790 u96 96),Z3931,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1716,Z2389,Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1048,(R Z4022 u12 12),Z1048,Z1048⟩,Z1895,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z382 1),Z3652,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u121 Z1251 121),Z4117,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2059,Z2713⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,Z1534,Z2271,Z2807⟩,⟨⟨(R u65 Z832 65),(R Z3948 u26 26),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1746,Z2421,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z187,Z3384,Z187,Z187⟩,⟨(R u70 Z1089 70),(R Z4040 u20 20),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1941 70),Z2610⟩,⟨⟨Z454,Z3713,Z454,Z454⟩,⟨(R u27 Z1333 27),(R Z4133 u45 45),(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R Z2142 u58 58),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3885,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1584 u96 96),Z2342,Z2833⟩,⟨⟨Z886,Z3968,Z886,Z886⟩,Z1780,(R Z2459 u64 64),Z3198⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3481,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1129 7),(R Z4058 u26 26),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1977 7),(R Z2644 u123 123)⟩,⟨⟨Z504,Z3775,Z504,Z504⟩,⟨Z1459,Z4149,Z1459,Z1459⟩,(R (R Z2194 u44 44) u59 59),Z2766⟩,⟨⟨(R u71 Z723 71),Z3915,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1658 1),Z2366,Z2853⟩,⟨⟨(R Z945 u91 91),(R Z3984 u26 26),(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1825 u44 44) u52 52),Z2481,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3314 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,Z4008,Z1022,Z1022⟩,Z1850,(R u121 Z2525 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3593,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1202,Z4105,Z1202,Z1202⟩,Z2028,Z2691⟩,⟨⟨Z607,Z3826,Z607,Z607⟩,Z1512,Z2259,Z2792⟩,⟨⟨(R u1 Z798 1),Z3935,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1724,Z2401,Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1056 u69 69),(R Z4026 u12 12),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u6 Z1909 6),Z2573⟩,⟨⟨(R u65 Z399 65),Z3658,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1263 u91 91),Z4121,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z2063,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3873,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1543 32),Z2304,Z2812⟩,⟨⟨Z840,Z3956,Z840,Z840⟩,Z1752,Z2427,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1097 70),(R Z4044 u20 20),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1949 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z463,Z3721,Z463,Z463⟩,⟨Z1428,(R (R Z4137 u45 45) u60 60),Z1428,Z1428⟩,Z2158,Z2753⟩,⟨⟨(R u70 Z679 70),Z3898,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1590 32),Z2348,Z2837⟩,⟨⟨Z895,Z3972,Z895,Z895⟩,Z1789,Z2463,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3495,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1144 71),(R Z4062 u26 26),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z1993 71),Z2675⟩,⟨⟨(R Z524 u91 91),Z3782,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1466,Z4153,Z1466,Z1466⟩,Z2203,Z2771⟩,⟨⟨(R u71 Z730 71),Z3919,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1679 65),Z2371,Z2857⟩,⟨⟨Z978,Z3992,Z978,Z978⟩,Z1829,Z2485,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z4012,Z1032,Z1032⟩,(R (R Z1874 u5 5) u45 45),(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3619,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1215 u96 96),Z4109,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z2040,Z2695⟩,⟨⟨Z616,Z3830,Z616,Z616⟩,Z1517,Z2263,Z2797⟩,⟨⟨(R u1 Z809 1),Z3940,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1731,Z2411,Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1065 6),(R Z4030 u12 12),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1918 6),Z2583⟩,⟨⟨(R u65 Z411 65),Z3670,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1312,Z4125,Z1312,Z1312⟩,(R u57 Z2078 57),Z2730⟩,⟨⟨(R u6 Z650 6),Z3877,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1550,(R (R Z2323 u105 105) u125 125),Z2817⟩,⟨⟨Z872,Z3960,Z872,Z872⟩,Z1763,Z2432,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1103 70),(R Z4049 u26 26),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1958,Z2624⟩,⟨⟨Z471,Z3756,Z471,Z471⟩,⟨(R Z1450 u61 61),Z4141,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2166 u105 105) u122 122),Z2757⟩,⟨⟨(R u7 Z697 7),(R Z3903 u12 12),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 (R u28 Z1604 28) 32),Z2357,Z2841⟩,⟨⟨Z911,Z3976,Z911,Z911⟩,Z1797,Z2469,Z3231⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3519,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1152 71),(R Z4081 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z2000 71),Z2679⟩,⟨⟨Z568,Z3789,Z568,Z568⟩,⟨(R Z1477 u125 125),Z4157,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R Z2219 u105 105) u123 123),Z2779⟩,⟨⟨(R u32 Z749 32),Z3923,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1693,Z2377,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z990,Z3996,Z990,Z990⟩,Z1836,(R u57 Z2490 57),Z3291⟩⟩⟩,⟨⟨⟨⟨Z35,Z3323,Z35,Z35⟩,⟨Z1039,(R (R Z4016 u12 12) u26 26),Z1039,Z1039⟩,Z1884,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3635,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4113,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z2048,Z2699⟩,⟨⟨Z625,Z3837,Z625,Z625⟩,(R Z1529 u96 96),Z2267,Z2803⟩,⟨⟨(R u65 Z824 65),(R Z3944 u12 12),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1742,Z2415,Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1074 6),(R Z4036 u20 20),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1925 6),(R Z2591 u122 122)⟩,⟨⟨(R (R Z442 u12 12) u26 26),Z3707,(R (R Z442 u12 12) u26 26),(R (R Z442 u12 12) u26 26)⟩,⟨(R Z1320 u122 122),(R Z4129 u60 60),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2126,Z2739⟩,⟨⟨(R u70 Z664 70),Z3881,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1576,(R (R Z2328 u105 105) u125 125),Z2821⟩,⟨⟨Z878,Z3964,Z878,Z878⟩,Z1774,Z2437,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3443,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1118 7),(R (R Z4054 u26 26) u45 45),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1968 7),Z2639⟩,⟨⟨(R u27 Z490 27),Z3760,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1454 u61 61),Z4145,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2181,Z2761⟩,⟨⟨(R u71 Z714 71),(R Z3907 u26 26),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u1 Z1647 1),Z2361,Z2846⟩,⟨⟨Z925,(R Z3980 u12 12),Z925,Z925⟩,(R (R Z1820 u44 44) u52 52),Z2474,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3545,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1158,Z4085,Z1158,Z1158⟩,Z2005,Z2683⟩,⟨⟨(R Z576 u92 92),Z3803,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨Z1481,Z4161,Z1481,Z1481⟩,Z2251,Z2783⟩,⟨⟨Z772,Z3927,Z772,Z772⟩,Z1705,Z2381,Z2887⟩,⟨⟨(R Z999 u92 92),Z4000,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1840,(R u57 Z2499 57),Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3307,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1004,Z4005,Z1004,Z1004⟩,Z1847,(R u121 Z2519 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3579,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1190,Z4102,Z1190,Z1190⟩,Z2022,Z2688⟩,⟨⟨Z583,Z3817,Z583,Z583⟩,⟨Z1491,(R Z4166 u60 60),Z1491,Z1491⟩,Z2256,Z2788⟩,⟨⟨(R Z791 u96 96),Z3932,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1720,Z2390,Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1051 u69 69),(R (R Z4023 u12 12) u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1900 u69 69),Z2568⟩,⟨⟨(R u1 Z386 1),Z3653,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u121 Z1252 121),Z4118,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2060,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3861,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 (R u27 Z1535 27) 32),Z2272,Z2808⟩,⟨⟨(R u65 Z834 65),Z3951,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1748,Z2422,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z188,Z3385,Z188,Z188⟩,⟨(R u70 Z1091 70),(R Z4041 u20 20),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1944 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z457,Z3716,Z457,Z457⟩,⟨(R u27 Z1336 27),(R Z4134 u45 45),(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R (R Z2143 u44 44) u58 58),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3886,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1585 u91 91) u96 96),Z2343,Z2834⟩,⟨⟨Z889,Z3969,Z889,Z889⟩,Z1783,(R (R Z2460 u44 44) u64 64),Z3199⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3488,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1130 7),(R Z4059 u26 26),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1978 7),(R Z2645 u123 123)⟩,⟨⟨Z507,Z3776,Z507,Z507⟩,⟨Z1460,(R Z4150 u60 60),Z1460,Z1460⟩,(R (R Z2195 u44 44) u59 59),Z2767⟩,⟨⟨(R u71 Z726 71),Z3916,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1670 65),Z2367,Z2854⟩,⟨⟨(R Z948 u91 91),Z3987,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1826,Z2482,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3315 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1025 u5 5),(R Z4009 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1851,(R u121 Z2528 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3596,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1210 u96 96),Z4106,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2033,Z2692⟩,⟨⟨Z610,Z3827,Z610,Z610⟩,Z1513,Z2260,Z2793⟩,⟨⟨(R u1 Z800 1),Z3936,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1725,(R Z2404 u45 45),Z2904⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨Z1057,(R Z4027 u12 12),Z1057,Z1057⟩,(R u6 Z1912 6),Z2577⟩,⟨⟨(R u65 Z402 65),Z3661,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1300,Z4122,Z1300,Z1300⟩,(R u57 Z2067 57),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3874,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1544 32),Z2306,Z2813⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,Z1754,Z2429,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3410,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1099 70),(R (R Z4045 u20 20) u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1950 70),(R Z2620 u59 59)⟩,⟨⟨Z466,Z3722,Z466,Z466⟩,⟨Z1429,(R Z4138 u45 45),Z1429,Z1429⟩,Z2161,Z2754⟩,⟨⟨Z682,Z3900,Z682,Z682⟩,(R u32 Z1595 32),(R Z2351 u45 45),Z2838⟩,⟨⟨Z896,(R Z3973 u60 60),Z896,Z896⟩,Z1794,Z2464,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3496,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1146 71),Z4078,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1994 71),Z2676⟩,⟨⟨(R Z525 u91 91),Z3784,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1468,Z4154,Z1468,Z1468⟩,Z2214,Z2776⟩,⟨⟨(R u71 Z732 71),Z3920,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1682 65),Z2372,Z2858⟩,⟨⟨Z981,Z3993,Z981,Z981⟩,Z1830,Z2486,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z4013,Z1034,Z1034⟩,Z1879,Z2537⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3620,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1216,(R Z4110 u60 60),Z1216,Z1216⟩,Z2042,Z2696⟩,⟨⟨Z618,Z3831,Z618,Z618⟩,Z1525,Z2264,Z2800⟩,⟨⟨(R u1 Z811 1),Z3941,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1733,Z2412,Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3372,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1067 6),(R Z4031 u12 12),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1920 6),Z2586⟩,⟨⟨(R Z417 u105 105),Z3689,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R (R Z1317 u92 92) u122 122),Z4126,(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,(R u57 Z2080 57),Z2732⟩,⟨⟨(R u6 Z651 6),Z3878,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1552 27),(R (R Z2325 u105 105) u125 125),Z2818⟩,⟨⟨Z873,(R Z3961 u45 45),Z873,Z873⟩,Z1768,Z2433,Z3158⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3417,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1105,(R Z4051 u26 26),Z1105,Z1105⟩,(R u7 Z1962 7),Z2626⟩,⟨⟨Z472,Z3757,Z472,Z472⟩,⟨(R Z1451 u61 61),Z4142,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2167 u105 105) u122 122),Z2758⟩,⟨⟨(R u7 Z701 7),(R Z3904 u12 12),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R u32 Z1611 32) u64 64),Z2358,Z2843⟩,⟨⟨(R u27 Z913 27),Z3977,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1798,Z2471,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3521,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1153 71),Z4082,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z2002 71),Z2680⟩,⟨⟨Z571,Z3791,Z571,Z571⟩,⟨(R Z1478 u125 125),Z4158,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2220 u105 105) u123 123),Z2780⟩,⟨⟨(R u32 Z755 32),Z3924,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1696,Z2378,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z993,(R Z3997 u45 45),Z993,Z993⟩,Z1837,(R u57 Z2493 57),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3324,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1041,(R Z4018 u12 12),Z1041,Z1041⟩,Z1886,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3641,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u57 Z1234 57),(R Z4114 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2049,Z2700⟩,⟨⟨(R Z627 u69 69),Z3839,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1530 u96 96),Z2268,Z2804⟩,⟨⟨(R u65 Z826 65),(R Z3945 u20 20),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1743,Z2416,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3378,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1076 6),(R Z4037 u20 20),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1935 70),(R Z2592 u122 122)⟩,⟨⟨Z450,Z3708,Z450,Z450⟩,⟨(R (R Z1321 u92 92) u122 122),Z4130,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R (R Z2138 u44 44) u58 58),Z2742⟩,⟨⟨(R u70 Z667 70),Z3882,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1581 u91 91) u96 96),Z2329,Z2823⟩,⟨⟨Z880,Z3965,Z880,Z880⟩,Z1775,Z2439,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3445,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1122 7),(R Z4055 u26 26),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1971 7),(R Z2641 u123 123)⟩,⟨⟨(R u27 Z493 27),Z3761,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1455,Z4146,Z1455,Z1455⟩,Z2188,Z2762⟩,⟨⟨(R u71 Z717 71),(R Z3908 u26 26),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1649 1),Z2362,Z2847⟩,⟨⟨Z928,(R Z3981 u20 20),Z928,Z928⟩,(R Z1821 u44 44),Z2475,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1163,Z4086,Z1163,Z1163⟩,Z2011,Z2684⟩,⟨⟨(R Z577 u92 92),Z3805,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨(R u32 Z1483 32),(R Z4162 u60 60),(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2252,Z2784⟩,⟨⟨Z778,Z3928,Z778,Z778⟩,Z1707,Z2382,Z2890⟩,⟨⟨Z1000,Z4001,Z1000,Z1000⟩,Z1841,(R u57 Z2502 57),Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3312 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1013,Z4006,Z1013,Z1013⟩,Z1848,(R u121 Z2522 121)⟩,⟨⟨Z315,Z3589,Z315,Z315⟩,⟨Z1193,Z4103,Z1193,Z1193⟩,Z2023,Z2689⟩,⟨⟨Z586,Z3823,Z586,Z586⟩,⟨(R u32 Z1496 32),Z4167,(R u32 Z1496 32),(R u32 Z1496 32)⟩,Z2257,Z2790⟩,⟨⟨Z792,(R Z3933 u60 60),Z792,Z792⟩,Z1721,Z2392,Z2899⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1053 u69 69),(R Z4024 u12 12),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1901 u69 69),Z2570⟩,⟨⟨Z391,Z3654,Z391,Z391⟩,⟨(R u121 Z1260 121),Z4119,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2061,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1538 32),Z2274,Z2810⟩,⟨⟨(R u65 Z835 65),Z3952,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1749,Z2424,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z189,Z3386,Z189,Z189⟩,⟨(R u70 Z1093 70),(R Z4042 u20 20),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1946 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z459,Z3718,Z459,Z459⟩,⟨(R u27 Z1339 27),(R Z4135 u45 45),(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2154,(R Z2751 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1586 u91 91),Z2345,Z2835⟩,⟨⟨Z892,Z3970,Z892,Z892⟩,Z1784,(R (R Z2461 u44 44) u64 64),Z3200⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3489,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1139 71),(R (R Z4060 u26 26) u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z1988 71),(R Z2646 u123 123)⟩,⟨⟨Z513,Z3778,Z513,Z513⟩,⟨Z1462,Z4151,Z1462,Z1462⟩,(R Z2196 u59 59),Z2768⟩,⟨⟨(R u71 Z727 71),Z3917,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u65 Z1673 65),Z2368,Z2855⟩,⟨⟨(R Z949 u91 91),Z3988,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1827,Z2483,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3316 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1027 u5 5),(R Z4010 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1852,(R u121 Z2529 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1213 u96 96),Z4107,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z2034,Z2693⟩,⟨⟨Z612,Z3828,Z612,Z612⟩,Z1514,Z2261,Z2794⟩,⟨⟨(R u1 Z802 1),Z3937,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1727,Z2409,Z2905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3341,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1060 6),(R Z4028 u12 12),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u6 Z1914 6),Z2579⟩,⟨⟨(R u65 Z405 65),Z3663,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1301,(R Z4123 u45 45),Z1301,Z1301⟩,(R u57 Z2072 57),Z2727⟩,⟨⟨(R u6 Z647 6),Z3875,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1547 27),Z2311,Z2814⟩,⟨⟨Z852,Z3958,Z852,Z852⟩,Z1757,Z2430,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3412,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1100 70),(R Z4046 u20 20),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1951 70),Z2621⟩,⟨⟨Z468,Z3746,Z468,Z468⟩,⟨Z1430,(R Z4139 u45 45),Z1430,Z1430⟩,(R (R Z2164 u105 105) u122 122),Z2755⟩,⟨⟨Z686,Z3901,Z686,Z686⟩,(R u32 (R u28 Z1598 28) 32),(R Z2353 u45 45),Z2839⟩,⟨⟨Z897,(R Z3974 u60 60),Z897,Z897⟩,Z1795,Z2466,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3501,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1148 71),Z4079,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1997 71),Z2677⟩,⟨⟨(R Z526 u91 91),Z3786,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1471,(R Z4155 u60 60),Z1471,Z1471⟩,(R (R Z2217 u105 105) u123 123),Z2777⟩,⟨⟨Z735,(R Z3921 u45 45),Z735,Z735⟩,(R u65 Z1685 65),Z2374,Z2859⟩,⟨⟨Z987,Z3994,Z987,Z987⟩,Z1833,Z2487,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,Z4014,Z1035,Z1035⟩,Z1880,Z2541⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3632,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4111,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z2043,Z2697⟩,⟨⟨Z619,Z3833,Z619,Z619⟩,Z1526,Z2265,Z2801⟩,⟨⟨Z814,Z3942,Z814,Z814⟩,Z1736,Z2413,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3373,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1071 6),(R (R Z4032 u20 20) u26 26),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1923 6),(R Z2588 u122 122)⟩,⟨⟨Z421,Z3690,Z421,Z421⟩,⟨(R (R Z1318 u92 92) u122 122),Z4127,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,Z2117,Z2736⟩,⟨⟨(R u6 Z653 6),Z3879,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1553 27),(R Z2326 u125 125),Z2819⟩,⟨⟨Z875,(R Z3962 u45 45),Z875,Z875⟩,Z1769,Z2434,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3425,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1110,(R Z4052 u26 26),Z1110,Z1110⟩,(R u7 Z1965 7),Z2630⟩,⟨⟨Z473,Z3758,Z473,Z473⟩,⟨(R Z1452 u61 61),Z4143,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2168 u105 105) u122 122),Z2759⟩,⟨⟨(R u7 Z703 7),(R Z3905 u20 20),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1640,Z2359,Z2844⟩,⟨⟨(R u27 Z916 27),Z3978,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1799,Z2472,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1155 71),Z4083,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z2003 71),Z2681⟩,⟨⟨(R Z574 u92 92),Z3792,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R Z1479 u125 125),(R Z4159 u60 60),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2222 u105 105) u123 123),Z2781⟩,⟨⟨(R Z761 u12 12),Z3925,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1701,Z2379,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z996,(R Z3998 u45 45),Z996,Z996⟩,Z1838,(R u57 Z2496 57),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1043,(R Z4020 u12 12),Z1043,Z1043⟩,Z1889,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z377 1),Z3644,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1235 57),Z4115,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2051,Z2704⟩,⟨⟨(R Z628 u69 69),Z3840,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1531 u96 96),Z2269,Z2805⟩,⟨⟨(R u65 Z828 65),(R Z3946 u20 20),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1744,Z2419,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z141,Z3380,Z141,Z141⟩,⟨(R u6 Z1077 6),(R Z4038 u20 20),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨Z451,Z3710,Z451,Z451⟩,⟨(R u28 (R u27 Z1325 27) 28),Z4131,(R u28 (R u27 Z1325 27) 28),(R u28 (R u27 Z1325 27) 28)⟩,(R (R Z2140 u44 44) u58 58),Z2745⟩,⟨⟨(R u70 Z668 70),Z3883,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1582 u91 91) u96 96),Z2340,Z2824⟩,⟨⟨Z882,Z3966,Z882,Z882⟩,Z1777,(R (R Z2456 u44 44) u64 64),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3446,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1126 7),(R Z4056 u26 26),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1974 7),(R Z2642 u123 123)⟩,⟨⟨(R Z496 u12 12),Z3762,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1456,Z4147,Z1456,Z1456⟩,(R (R Z2191 u44 44) u59 59),Z2764⟩,⟨⟨(R u71 Z720 71),Z3911,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u1 Z1653 1),Z2363,Z2849⟩,⟨⟨Z931,(R Z3982 u20 20),Z931,Z931⟩,(R (R Z1823 u44 44) u52 52),Z2477,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3572,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u32 Z1172 32),(R Z4087 u60 60),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z2016,Z2685⟩,⟨⟨(R Z578 u92 92),Z3806,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R u32 Z1484 32),Z4163,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2253,Z2785⟩,⟨⟨(R Z786 u96 96),Z3929,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1710,Z2387,Z2891⟩,⟨⟨(R Z1001 u92 92),Z4002,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1842,(R u57 Z2503 57),Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3313 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,Z4007,Z1019,Z1019⟩,Z1849,(R u121 Z2523 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3591,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1196,(R Z4104 u45 45),Z1196,Z1196⟩,Z2025,Z2690⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3825,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u32 Z1497 32),Z2258,Z2791⟩,⟨⟨(R u1 Z795 1),(R Z3934 u60 60),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1722,Z2399,Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1055 u69 69),(R Z4025 u12 12),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1905,Z2571⟩,⟨⟨(R u65 Z396 65),Z3656,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u121 Z1261 121),(R Z4120 u60 60),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2062,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 (R u27 Z1541 27) 32),Z2275,Z2811⟩,⟨⟨(R u65 Z837 65),Z3955,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1751,Z2425,Z3095⟩⟩,⟨⟨⟨Z190,Z3388,Z190,Z190⟩,⟨(R u70 Z1095 70),(R Z4043 u20 20),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1947 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z460,Z3719,Z460,Z460⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4136 u45 45),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2156,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3897,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1589 32),Z2346,Z2836⟩,⟨⟨Z894,Z3971,Z894,Z894⟩,Z1786,Z2462,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3491,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1142 71),(R Z4061 u26 26),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z1991 71),Z2674⟩,⟨⟨(R Z521 u91 91),Z3780,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1465,Z4152,Z1465,Z1465⟩,Z2201,Z2770⟩,⟨⟨(R u71 Z729 71),Z3918,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1676 65),Z2369,Z2856⟩,⟨⟨(R Z950 u91 91),Z3991,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1828,Z2484,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1028 u5 5),Z4011,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1864,(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3615,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1214 u96 96),Z4108,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z2035,Z2694⟩,⟨⟨Z613,Z3829,Z613,Z613⟩,Z1516,Z2262,Z2796⟩,⟨⟨(R u1 Z804 1),Z3938,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1730,Z2410,Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3351,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1063 6),(R (R Z4029 u12 12) u60 60),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1915 6),Z2580⟩,⟨⟨(R u65 Z408 65),Z3665,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1303,Z4124,Z1303,Z1303⟩,(R u57 Z2074 57),Z2729⟩,⟨⟨(R u6 Z648 6),Z3876,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1549,Z2317,Z2815⟩,⟨⟨(R (R Z866 u20 20) u26 26),Z3959,(R (R Z866 u20 20) u26 26),(R (R Z866 u20 20) u26 26)⟩,Z1760,Z2431,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3413,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1102 70),(R Z4047 u20 20),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1952,Z2623⟩,⟨⟨Z469,Z3754,Z469,Z469⟩,⟨Z1433,Z4140,Z1433,Z1433⟩,(R Z2165 u105 105),Z2756⟩,⟨⟨(R u7 Z688 7),Z3902,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 (R u28 Z1599 28) 32),Z2356,Z2840⟩,⟨⟨Z898,Z3975,Z898,Z898⟩,Z1796,Z2467,Z3211⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3517,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1150 71),Z4080,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1999 71),Z2678⟩,⟨⟨Z562,Z3787,Z562,Z562⟩,⟨(R Z1476 u125 125),Z4156,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2218 u105 105),Z2778⟩,⟨⟨Z739,(R Z3922 u45 45),Z739,Z739⟩,(R Z1687 u105 105),Z2376,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z989,Z3995,Z989,Z989⟩,Z1834,Z2488,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1037,(R (R Z4015 u12 12) u20 20),Z1037,Z1037⟩,Z1883,Z2547⟩,⟨⟨Z368,Z3633,Z368,Z368⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4112,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z2045,Z2698⟩,⟨⟨Z622,Z3835,Z622,Z622⟩,(R Z1528 u96 96),Z2266,Z2802⟩,⟨⟨(R u65 Z821 65),(R Z3943 u12 12),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1741,Z2414,Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3375,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1073 6),(R Z4034 u20 20),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1924 6),(R Z2589 u122 122)⟩,⟨⟨Z428,Z3696,Z428,Z428⟩,⟨(R (R Z1319 u92 92) u122 122),Z4128,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,Z2122,Z2738⟩,⟨⟨(R u70 Z661 70),Z3880,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1575,(R (R Z2327 u105 105) u125 125),Z2820⟩,⟨⟨Z876,Z3963,Z876,Z876⟩,Z1773,Z2435,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3441,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1113 7),(R Z4053 u26 26),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u7 Z1967 7),Z2633⟩,⟨⟨Z474,Z3759,Z474,Z474⟩,⟨(R Z1453 u61 61),(R Z4144 u60 60),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2170,Z2760⟩,⟨⟨(R u7 Z706 7),(R Z3906 u20 20),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1644 1),Z2360,Z2845⟩,⟨⟨(R Z921 u20 20),(R Z3979 u12 12),(R Z921 u20 20),(R Z921 u20 20)⟩,Z1800,Z2473,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3525,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1156 71),Z4084,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z2004 71),Z2682⟩,⟨⟨Z575,Z3801,Z575,Z575⟩,⟨(R Z1480 u125 125),Z4160,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2250,Z2782⟩,⟨⟨Z769,Z3926,Z769,Z769⟩,Z1704,Z2380,Z2886⟩,⟨⟨(R Z998 u92 92),Z3999,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1839,(R u57 Z2497 57),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1045,(R Z4021 u12 12),Z1045,Z1045⟩,Z1892,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3651,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u121 Z1249 121),Z4116,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z2054,Z2707⟩,⟨⟨(R Z631 u69 69),Z3841,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1533 u96 96),Z2270,Z2806⟩,⟨⟨(R u65 Z830 65),(R Z3947 u26 26),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1745,Z2420,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3382,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u70 Z1086 70),(R (R Z4039 u20 20) u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1940 70),Z2594⟩,⟨⟨Z453,Z3712,Z453,Z453⟩,⟨(R u28 (R u27 Z1330 27) 28),(R Z4132 u45 45),(R u28 (R u27 Z1330 27) 28),(R u28 (R u27 Z1330 27) 28)⟩,(R (R Z2141 u44 44) u58 58),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3884,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1583 u91 91) u96 96),Z2341,Z2829⟩,⟨⟨Z884,Z3967,Z884,Z884⟩,Z1778,(R (R Z2458 u44 44) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1127 7),(R Z4057 u26 26),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1976 7),Z2643⟩,⟨⟨Z501,Z3763,Z501,Z501⟩,⟨Z1457,Z4148,Z1457,Z1457⟩,(R (R Z2193 u44 44) u59 59),Z2765⟩,⟨⟨(R u71 Z721 71),Z3912,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1656 1),Z2365,Z2850⟩,⟨⟨Z937,(R Z3983 u26 26),Z937,Z937⟩,(R (R Z1824 u44 44) u52 52),Z2480,Z3245⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3574,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u32 Z1178 32),Z4088,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z2017,Z2686⟩,⟨⟨(R Z579 u92 92),Z3809,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R u32 Z1485 32),Z4164,(R u32 Z1485 32),(R u32 Z1485 32)⟩,Z2254,Z2786⟩,⟨⟨(R Z789 u96 96),Z3930,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1715,Z2388,Z2892⟩,⟨⟨(R Z1002 u92 92),Z4003,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1843,(R u57 Z2505 57),Z3302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
