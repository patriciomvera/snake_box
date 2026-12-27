import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s2456925 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 17047027752) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 1153045214162190496)) (node (node (lf 1433759) (lf 3178813) (lf 1433759) (lf 1433759)) (lf 4094009387) (lf 15503843527) (lf 9076870068535266164902)) (node (node (lf 86871620378758) (lf 3539315) (lf 86871620378758) (lf 86871620378758)) (lf 12550840499) (lf 16040714439) (lf 16040960209)) (node (node (lf 10671579287) (lf 14227767303) (lf 10671579287) (lf 10671579287)) (lf 9224227824150619963546) (lf 1794139) (lf 2072701))) (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 6912598055) (lf 126456320278586) (lf 6912598055) (lf 6912598055)) (lf 106115557105825) (lf 1035953273856082082)) (node (node (lf 1812127763) (lf 3342663) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 15638143185) (lf 136904835915945)) (node (node (lf 7969714099905612644488) (lf 3539325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740181) (lf 6107603027) (lf 1153052362329948336)) (node (node (lf 123705863954589) (lf 10200743953) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 6510305309) (lf 140204578824383))) (node (node (node (lf 1368199) (lf 3211559) (lf 1368199) (lf 1368199)) (node (lf 10920940892388331929636) (lf 136353669906516) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 13356277955) (lf 128108474179749)) (node (node (lf 29139004497941) (lf 3490135) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 119860593524939) (lf 1630363545496010794)) (node (node (lf 120409073901723) (lf 12483338298) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703145) (lf 5704933397) (lf 1728691)) (node (node (lf 6644080675) (lf 15301640209) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 6510338139) (lf 141304358969537))) (node (node (node (lf 1679493) (lf 3375413) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 138553766936676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15369543875) (lf 13208364209916567371814)) (node (node (lf 117110136348821) (lf 3539301) (lf 117110136348821) (lf 117110136348821)) (lf 12953460911) (lf 1695823) (lf 139104127590605)) (node (node (lf 10805813397) (lf 16912523388) (lf 10805813397) (lf 10805813397)) (lf 34638710399027) (lf 188022797254726) (lf 141303956185305)) (node (node (lf 29140078338083) (lf 123155503644696) (lf 29140078338083) (lf 29140078338083)) (lf 4362592287) (lf 1144037465621381278) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 119858847760436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187619047702560) (lf 6778806339)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (lf 4094009381) (lf 14564253893) (lf 57731273498665)) (node (node (lf 1261025489527685140) (lf 3424633) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550824083) (lf 1513254010252525584) (lf 17248936113)) (node (node (lf 14966579351) (lf 15033171975) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 52232909905947) (lf 140754468946156))) (node (node (node (lf 565253) (lf 3490073) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545776) (lf 55531981545509)) (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 1044953874094915720) (lf 15638241449)) (node (node (lf 7969822190145161560200) (lf 1106053) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571364) (lf 680003) (lf 811059)) (node (node (lf 106113677893785) (lf 12080021521) (lf 106113677893785) (lf 106113677893785)) (lf 95509714830349899919622172) (lf 8389353549) (lf 9445881521099734106334))) (node (node (node (lf 9740061023700435124228) (lf 3424553) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318121824421) (lf 125358956118106) (lf 97318121824421) (lf 97318121824421)) (lf 13624729795) (lf 1044961022799544484)) (node (node (lf 83417800140907063963435012) (lf 3162463) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452267) (lf 630859) (lf 8389501029)) (node (node (lf 981886983818403986) (lf 14228168788) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280873) (lf 119311307530389) (lf 17114783975)) (node (node (lf 11208532131) (lf 16643981329) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 6376087583) (lf 17249050873))) (node (node (node (lf 918828892453732484) (lf 3506485) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3959791659) (lf 17047535718) (lf 3959791659) (lf 3959791659)) (lf 15369609413) (lf 13208364209366475784230)) (node (node (lf 7822230220957683957892) (lf 3457383) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953460905) (lf 6375989323) (lf 7449927759)) (node (node (lf 1302559) (lf 1187847) (lf 1302559) (lf 1302559)) (lf 11584834534455804051498) (lf 1540282755110715414) (lf 1153058410315186360)) (node (node (lf 55528357437477) (lf 138548666662936) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405487) (lf 1585320401457250336) (lf 3260675)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 136351522422836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691421857) (lf 6913024035)) (node (node (lf 663569) (lf 3522881) (lf 663569) (lf 663569)) (lf 11879686315) (lf 15638143175) (lf 15638257893)) (node (node (lf 119307280507029) (lf 3539321) (lf 119307280507029) (lf 119307280507029)) (lf 29140480991253) (lf 1712335) (lf 17248919761)) (node (node (lf 35736342749209) (lf 15435874311) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504349) (lf 999919527894007962) (lf 140754468831420))) (node (node (node (lf 1613957) (lf 3211553) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 126456722931776) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602263833815416992) (lf 13134568226422340206628)) (node (node (lf 14161207443) (lf 3391829) (lf 14161207443) (lf 14161207443)) (lf 3154468903) (lf 6107537483) (lf 2040041)) (node (node (lf 50031738707987) (lf 1187973) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 14698586323) (lf 2023651)) (node (node (lf 7084274890716363292816) (lf 12885426193) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 6510256157) (lf 9445881518900173848766))) (node (node (node (lf 368657) (lf 3195179) (lf 368657) (lf 368657)) (node (lf 101716168335497) (lf 17047437402) (lf 101716168335497) (lf 101716168335497)) (lf 8338874188302428700867) (lf 57731273482279)) (node (node (lf 99516071190675) (lf 3375457) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 893005) (lf 8389500973)) (node (node (lf 4093911069) (lf 15033475168) (lf 4093911069) (lf 4093911069)) (lf 136902151184537) (lf 972894631594852500) (lf 25233924200)) (node (node (lf 11476983971) (lf 2080785) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697948) (lf 123710025195679) (lf 17249050817))) (node (node (node (lf 385055) (lf 3424567) (lf 385055) (lf 385055)) (lf 102816082665643) (lf 1630279) (lf 135805726941383)) (node (node (lf 2080579607) (lf 3457387) (lf 2080579607) (lf 2080579607)) (lf 3959857203) (lf 7449862223) (lf 16040911023)) (node (node (lf 4228112411) (lf 10201653272) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 16711885013) (lf 1153058409375531192)) (node (node (lf 88255274378863047984037892) (lf 105564391079976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117023) (lf 141302345490641) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 116560715481146) (lf 3154452519) (lf 3154452519)) (lf 141300197744817) (lf 15369789635)) (node (node (lf 1712273) (lf 3178821) (lf 1712273) (lf 1712273)) (lf 11879686309) (lf 14027366537) (lf 16712016103)) (node (node (lf 101715094446217) (lf 3391869) (lf 101715094446217) (lf 101715094446217)) (lf 1387137825643986964) (lf 15101206733) (lf 17248690353)) (node (node (lf 53330676293661) (lf 16912449543) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 9224371956382669815962) (lf 141304358953151))) (node (node (node (lf 319495) (lf 3522851) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 119860995244116) (lf 26940786663433) (lf 26940786663433)) (lf 5570601027) (lf 130307766132963)) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 120410416455883) (lf 7315677227)) (node (node (lf 120407194837147) (lf 11275378728) (lf 120407194837147) (lf 120407194837147)) (lf 170428463464486) (lf 14698569875) (lf 2056403)) (node (node (lf 1335331) (lf 14630469649) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 8389304349) (lf 141304359002337))) (node (node (node (lf 1417361) (lf 3178801) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 138553498501216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11953868503918561476612) (lf 61029808365639)) (node (node (lf 117110136283283) (lf 3375461) (lf 117110136283283) (lf 117110136283283)) (lf 11215841098488869093392) (lf 14027432133) (lf 15906676941)) (node (node (lf 499741) (lf 15436128358) (lf 499741) (lf 499741)) (lf 1116998273120764056) (lf 118761551593620) (lf 141303956300009)) (node (node (lf 8338730055520019054755) (lf 102264782405656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4362592315) (lf 140202699612319) (lf 141303956119745))) (node (node (node (lf 1695889) (lf 3359035) (lf 1695889) (lf 1695889)) (lf 102266259734699) (lf 6912860231) (lf 9076870068535266394310)) (node (node (lf 188435) (lf 3391859) (lf 188435) (lf 188435)) (lf 417827) (lf 13893198023) (lf 140203773452463)) (node (node (lf 10805829787) (lf 12482723847) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 15101272217) (lf 17114816731)) (node (node (lf 125905424130211) (lf 125355600674856) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287689390) (lf 1013431976446263456) (lf 3547567))))) (node (node (node (node (node (lf 286727) (lf 3178765) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 102266661453876) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260913) (lf 1859683)) (node (node (lf 1695903) (lf 3277117) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 127007486173379) (lf 9076870067985174806694)) (node (node (lf 86871553228934) (lf 3252619) (lf 86871553228934) (lf 86871553228934)) (lf 12148170915) (lf 16040845519) (lf 16040960177)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 9224218816401005428890) (lf 6376087635) (lf 8389500989))) (node (node (node (lf 73733) (lf 3277077) (lf 73733) (lf 73733)) (node (lf 88859811084653856798556166) (lf 136351925076026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197728433) (lf 1876069)) (node (node (lf 3422740499) (lf 3162443) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 1044953874766020804) (lf 15638257833)) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447589) (lf 5704933443) (lf 1153052362061512880)) (node (node (lf 106113677910169) (lf 10201735192) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 6107603021) (lf 140204310388959))) (node (node (node (lf 1630343) (lf 3227943) (lf 1630343) (lf 1630343)) (node (lf 10920940888539839889416) (lf 138552693194836) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 13624713411) (lf 130307497435301)) (node (node (lf 46731190542357) (lf 3539287) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 119860593516738) (lf 1630362445313294378)) (node (node (lf 120409073868947) (lf 12885426181) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703129) (lf 46734814781461) (lf 1126035161941164210)) (node (node (lf 2886000675) (lf 15302008932) (lf 2886000675) (lf 2886000675)) (lf 139101174472885) (lf 6510338127) (lf 17249067233))) (node (node (node (lf 1417373) (lf 3391797) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 17047519332) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111747289283) (lf 108202919607636519910162470)) (node (node (lf 6641530511650192507012) (lf 3359079) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766697) (lf 5436465223) (lf 139104127590573)) (node (node (lf 12684894365) (lf 2080773) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 188022797254678) (lf 141303956054201)) (node (node (lf 55528357404707) (lf 125354526933016) (lf 55528357404707) (lf 55528357404707)) (lf 4228341807) (lf 1144036915530023070) (lf 3195139)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 123157382692916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441187619047604256) (lf 6778806307)) (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (lf 7315234853) (lf 15637995717) (lf 66527500754985)) (node (node (lf 1261021641035644936) (lf 3449251) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 837768498751226002) (lf 14027448525) (lf 16040730801)) (node (node (lf 14966841503) (lf 15033491552) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 12765570287405265141786) (lf 1153060609606910140))) (node (node (node (lf 1122437) (lf 3522841) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 119859653066816) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595545760) (lf 57731139018789)) (node (node (lf 12013707411) (lf 3211601) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 1044953874766020744) (lf 16712016101)) (node (node (lf 1269787) (lf 139269) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 679955) (lf 679987)) (node (node (lf 123705863938201) (lf 12080783412) (lf 123705863938201) (lf 123705863938201)) (lf 95509714816837451367415836) (lf 8389353501) (lf 9445881521099734106302))) (node (node (node (lf 11342651529) (lf 3457321) (lf 11342651529) (lf 11342651529)) (node (lf 101716168335525) (lf 126458467762266) (lf 101716168335525) (lf 101716168335525)) (lf 15235342531) (lf 1062975421309026468)) (node (node (lf 83418980732527781374738436) (lf 3244383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 663629) (lf 7315693645)) (node (node (lf 1286173) (lf 14630469637) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 117112149942421) (lf 139654621749478)) (node (node (lf 11476967587) (lf 16644186232) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 12913153249393756454942) (lf 141304224751841))) (node (node (node (lf 253969) (lf 3522869) (lf 253969) (lf 253969)) (node (lf 3959808043) (lf 138555109113976) (lf 3959808043) (lf 3959808043)) (lf 15369674949) (lf 131407277777063)) (node (node (lf 7822230220957885309060) (lf 3342697) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7084346957107568115856) (lf 7449731147) (lf 7449927727)) (node (node (lf 2214846487) (lf 1105937) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 15101272277) (lf 1153058410315055288)) (node (node (lf 55528894308389) (lf 17046896664) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405471) (lf 123710025179345) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (lf 106115691389089) (lf 811075)) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (lf 11611234469) (lf 14564253833) (lf 136904835916005)) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (lf 33538661720085) (lf 15101206735) (lf 17248919729)) (node (node (lf 53328528793625) (lf 15436144742) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 1126021967331868826) (lf 141304358985967))) (node (node (node (lf 1105927) (lf 3277089) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 136352327729216) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 13134550210374361710628)) (node (node (lf 12013756563) (lf 3473749) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 6107553867) (lf 16712016041)) (node (node (lf 10404368998033204142098) (lf 10200743941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228276263) (lf 14295916739) (lf 2023635)) (node (node (lf 8264866511433774596240) (lf 12886089792) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472891) (lf 8389402701) (lf 9408965512754617893054))) (node (node (node (lf 630801) (lf 3244331) (lf 630801) (lf 630801)) (node (lf 128105521160359) (lf 125359358771296) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 61029942616135)) (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 14027432139) (lf 68726792429645)) (node (node (lf 270365) (lf 15301640197) (lf 270365) (lf 270365)) (lf 136901614182553) (lf 118761551708308) (lf 3080313)) (node (node (lf 12013854883) (lf 2080913) (lf 12013854883) (lf 12013854883)) (lf 9298010295745849426076) (lf 140202833862863) (lf 141304224555201))) (node (node (node (lf 9961593105864873607174) (lf 3473719) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 5302181955) (lf 135805726941351)) (node (node (lf 2080579607) (lf 3285391) (lf 2080579607) (lf 2080579607)) (lf 3557187619) (lf 14027448523) (lf 17114718415)) (node (node (lf 4228112407) (lf 11275395112) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 14564368537) (lf 17114833147)) (node (node (lf 88255274414894044227608580) (lf 116559507521576) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 140200551866543) (lf 123710025113761) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 3490067) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 119859250413626) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744801) (lf 15369789603)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 15638143173) (lf 1908967)) (node (node (lf 119309428007061) (lf 3416479) (lf 119309428007061) (lf 119309428007061)) (lf 11363464594523139899412) (lf 1843409) (lf 1153052362330144976)) (node (node (lf 53330676293657) (lf 16912539772) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 6510305365) (lf 141304358887647))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 123159530176596) (lf 57727649128487) (lf 57727649128487)) (lf 5033746499) (lf 128108474425541)) (node (node (lf 29138736029715) (lf 3408215) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 120410282221763) (lf 1630363545496207434)) (node (node (lf 102814874558611) (lf 12080021509) (lf 102814874558611) (lf 102814874558611)) (lf 170428463464470) (lf 981901281160872082) (lf 2056371)) (node (node (lf 2617548835) (lf 14630920282) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 12839366270349736509468) (lf 141304359002305))) (node (node (node (lf 1679505) (lf 3211569) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 17047486560) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11953940561512599404548) (lf 56631493189671)) (node (node (lf 99516339658901) (lf 3391845) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 15906513101) (lf 15906676909)) (node (node (lf 10805813403) (lf 16643981317) (lf 10805813403) (lf 10805813403)) (lf 1116994424494424216) (lf 6376022039) (lf 141303956299961)) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 1144037465621479630) (lf 17248821441))) (node (node (node (lf 1302663) (lf 3391803) (lf 1302663) (lf 1302663)) (lf 102266125508770) (lf 12027736546106338197510) (lf 9076870068535266394278)) (node (node (lf 253975) (lf 3424627) (lf 253975) (lf 253975)) (lf 417811) (lf 14966972619) (lf 1144045712428351662)) (node (node (lf 10805829783) (lf 12483354682) (lf 10805829783) (lf 10805829783)) (lf 7010609527555859234970) (lf 136904298930329) (lf 17114816699)) (node (node (lf 99517413499043) (lf 126455112319016) (lf 99517413499043) (lf 99517413499043)) (lf 1144019871287689374) (lf 1153045214564909216) (lf 3383707))))) (node (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 105565196386356) (lf 125906229469349) (lf 125906229469349)) (lf 35738356260897) (lf 6913040483)) (node (node (lf 1695919) (lf 3162431) (lf 1695919) (lf 1695919)) (lf 4094042157) (lf 1035941177349128326) (lf 1908841)) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 8781650092566125297862) (lf 17248936169)) (node (node (lf 14966579355) (lf 14630469639) (lf 14966579355) (lf 14966579355)) (lf 9224227823600260169882) (lf 6107586635) (lf 208915598770236))) (node (node (node (lf 172037) (lf 3375385) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 138550948364346) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728417) (lf 57731139264549)) (node (node (lf 82814444134824463330082835) (lf 3195211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488486564) (lf 972891882010476680) (lf 16712016101)) (node (node (lf 7969822186296669536392) (lf 1105925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 5704933395) (lf 1153051262549885104)) (node (node (lf 123705863954585) (lf 11274616849) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 8389353557) (lf 140204310257855))) (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331929608) (lf 17047388244) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14161584323) (lf 1062977070778040516)) (node (node (lf 46732801155093) (lf 3490139) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 1679437) (lf 1630363544824922154)) (node (node (lf 837756402579759250) (lf 12885991488) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184565) (lf 5704818709) (lf 17114800375)) (node (node (lf 3422871587) (lf 15435874321) (lf 3422871587) (lf 3422871587)) (lf 139101174472877) (lf 6510338079) (lf 17249067201))) (node (node (node (lf 1679517) (lf 3424565) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 13208337187768711561254)) (node (node (lf 7822122132367603810436) (lf 3408231) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686313) (lf 7449747535) (lf 1135037413527748780)) (node (node (lf 12684861589) (lf 2080901) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 188021991850006) (lf 136904835801273)) (node (node (lf 55528894275619) (lf 126454038577176) (lf 55528894275619) (lf 55528894275619)) (lf 4228341791) (lf 1843297) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 125356405981236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1441187618913386528) (lf 843875)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (lf 7315365933) (lf 13356277897) (lf 66527500738601)) (node (node (lf 1261025489527685128) (lf 3473785) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1482805) (lf 14027448525) (lf 17248919785)) (node (node (lf 8191210140627843104918) (lf 15301640199) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 122610245066907) (lf 140754468946108))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 783718705347707014) (lf 123158187999296) (lf 783718705347707014) (lf 783718705347707014)) (lf 9445602264933595480224) (lf 59930162274341)) (node (node (lf 14161191059) (lf 3342673) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 1044953874766004360) (lf 136904835899561)) (node (node (lf 50031738724379) (lf 1187845) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 6107586627) (lf 203416228479026)) (node (node (lf 123708011454621) (lf 12482723857) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187765) (lf 6510256205) (lf 9445881521099733975230))) (node (node (node (lf 6198790635083801870468) (lf 3522857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 136354072559706) (lf 92919941079177) (lf 92919941079177)) (lf 14161633475) (lf 1062977070777794724)) (node (node (lf 83418980840616371454885892) (lf 3318163) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452263) (lf 630853) (lf 7315693613)) (node (node (lf 2214830107) (lf 14630821978) (lf 2214830107) (lf 2214830107)) (lf 106115288604825) (lf 119311307415701) (lf 2039929)) (node (node (lf 12013838499) (lf 16912449553) (lf 12013838499) (lf 12013838499)) (lf 7084401006900703232156) (lf 123710025195727) (lf 141304224751809))) (node (node (node (lf 385041) (lf 3359031) (lf 385041) (lf 385041)) (node (lf 3959775267) (lf 17047683192) (lf 3959775267) (lf 3959775267)) (lf 125908377247941) (lf 131407143526599)) (node (node (lf 1237015) (lf 3391851) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 6375989319) (lf 17114718439)) (node (node (lf 4228128799) (lf 1187975) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 136904298930389) (lf 1121531562716496056)) (node (node (lf 55528894341157) (lf 98967321215016) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117051) (lf 141302345490649) (lf 3326211)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 17047126068) (lf 2751782947) (lf 2751782947)) (lf 141300197744825) (lf 811043)) (node (node (lf 1319057) (lf 3391811) (lf 1319057) (lf 1319057)) (lf 12684992683) (lf 14564335813) (lf 15638257893)) (node (node (lf 101715631349909) (lf 3219847) (lf 101715631349909) (lf 101715631349909)) (lf 1387141674136125476) (lf 15101206733) (lf 17248886993)) (node (node (lf 53330676293663) (lf 16643981319) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 1126021967331803290) (lf 141304358985919))) (node (node (node (lf 73735) (lf 3391779) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 138551351017536) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 13134568224772871192612)) (node (node (lf 14161240211) (lf 3490133) (lf 14161240211) (lf 14161240211)) (lf 7449468971) (lf 6107521091) (lf 1908905)) (node (node (lf 87421711769747) (lf 10201636888) (lf 87421711769747) (lf 87421711769747)) (lf 4228276247) (lf 14295916691) (lf 2023603)) (node (node (lf 8265006124671624773776) (lf 14227767313) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665325) (lf 8389402653) (lf 141304359002361))) (node (node (node (lf 9887797121271134814212) (lf 3309867) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 126458870415456) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 61029942616103)) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 13758980293) (lf 68726792429613)) (node (node (lf 4093878293) (lf 15301910628) (lf 4093878293) (lf 4093878293)) (lf 864792845361676440) (lf 972894631594852500) (lf 25233924200)) (node (node (lf 15235080355) (lf 92369177608216) (lf 15235080355) (lf 15235080355)) (lf 9298023808193998979228) (lf 140202833862815) (lf 17249018081))) (node (node (node (lf 1302673) (lf 3506487) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 56630151012419) (lf 131407143297191)) (node (node (lf 204823) (lf 3482023) (lf 204823) (lf 204823)) (lf 3557187603) (lf 14966989007) (lf 17114718383)) (node (node (lf 6375596055) (lf 12080021511) (lf 6375596055) (lf 6375596055)) (lf 103916399648923) (lf 136903762026649) (lf 16980599003)) (node (node (lf 95119098552483) (lf 119858042454056) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 141302345490593) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 123157785346106) (lf 6912548903) (lf 6912548903)) (lf 106115557171377) (lf 15504007363)) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 14564237449) (lf 15638257833)) (node (node (lf 101715631349897) (lf 3441021) (lf 101715631349897) (lf 101715631349897)) (lf 1387141674136010772) (lf 1728595) (lf 1153052362330144944)) (node (node (lf 87045020344130017658339344) (lf 2080775) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311925) (lf 6510305357) (lf 141304358756543))) (node (node (node (lf 1122439) (lf 3227941) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (lf 5570617411) (lf 130307497681093)) (node (node (lf 46730922074131) (lf 3424599) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 120410416439491) (lf 1630363545496207402)) (node (node (lf 120407060603027) (lf 12080685108) (lf 120407060603027) (lf 120407060603027)) (lf 170427658059798) (lf 1744981) (lf 1859795)) (node (node (lf 2885984291) (lf 15033171985) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 12839492371139302883356) (lf 17249067257))) (node (node (node (lf 1286277) (lf 3244337) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 126459138850916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13758931139) (lf 61029808136231)) (node (node (lf 117108525703317) (lf 3424613) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 15906480325) (lf 16980484301)) (node (node (lf 10537361557) (lf 16644087928) (lf 10537361557) (lf 10537361557)) (lf 1116998273120665752) (lf 5570617367) (lf 136905775456441)) (node (node (lf 29139809902627) (lf 116558433779736) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244511) (lf 1008928926708908190) (lf 9482770506747171569856))) (node (node (node (lf 1433735) (lf 3440955) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 13893165251) (lf 8781695141208057757862)) (node (node (lf 87421443301523) (lf 3473779) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 16040714443) (lf 16040960233)) (node (node (lf 12819112095) (lf 12885426183) (lf 12819112095) (lf 12819112095)) (lf 9224227824150620029098) (lf 16711884953) (lf 16846119099)) (node (node (lf 125905692565667) (lf 136350717116456) (lf 125905692565667) (lf 125905692565667)) (lf 1144019871287591070) (lf 1153045214564843680) (lf 3178761))))) (node (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 116560312827956) (lf 125906229502117) (lf 125906229502117)) (lf 1441187619047702576) (lf 827491)) (node (node (lf 927837191354318982) (lf 3277119) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315267629) (lf 14027382981) (lf 66527500755045)) (node (node (lf 10330320810210796666888) (lf 3408249) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824099) (lf 1712209) (lf 16040927409)) (node (node (lf 12819095703) (lf 14630838362) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 6107586587) (lf 141304224653501))) (node (node (node (lf 303109) (lf 3408153) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 17047175226) (lf 127004935774371) (lf 127004935774371)) (lf 7121298999747529801888) (lf 59930162520101)) (node (node (lf 10134659219) (lf 3342667) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 1044949476048404616) (lf 1908965)) (node (node (lf 7969822190145161576584) (lf 1089543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 745555) (lf 811091)) (node (node (lf 123708011454623) (lf 11275477032) (lf 123708011454623) (lf 123708011454623)) (lf 95507501207548606221221916) (lf 6107602973) (lf 140203773386943))) (node (node (node (lf 9739988966106397196292) (lf 3408169) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920940892388331913224) (lf 123159932829786) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 15235326147) (lf 1062977070778040484)) (node (node (lf 46732801187861) (lf 3277149) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 5167996997) (lf 1941613)) (node (node (lf 981871590655615122) (lf 14227767301) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 1531270608053633044) (lf 16712130791)) (node (node (lf 87650737709102135901454371) (lf 15436226662) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472861) (lf 6376087631) (lf 141304358772929))) (node (node (node (lf 1679533) (lf 3473717) (lf 1679533) (lf 1679533)) (node (lf 3020251171) (lf 138553901154406) (lf 3020251171) (lf 3020251171)) (lf 14295867589) (lf 13208364209916567142438)) (node (node (lf 7822230218758660702340) (lf 3424615) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953460909) (lf 5302214727) (lf 1957999)) (node (node (lf 846764701413228692) (lf 139271) (lf 846764701413228692) (lf 846764701413228692)) (lf 94902964506261946789871642) (lf 188022797156374) (lf 1153058410315186392)) (node (node (lf 29140078370853) (lf 136349643374616) (lf 29140078370853) (lf 29140078370853)) (lf 11732417495893935505438) (lf 6510338081) (lf 3227907)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 126455917625396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421881) (lf 6913024067)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (lf 90673421238059478307651620) (lf 14564335815) (lf 1621353597059760168)) (node (node (lf 1261025489527668744) (lf 3506553) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33538661834789) (lf 15101206735) (lf 15906709713)) (node (node (lf 1318945) (lf 15301927012) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 1126021967331868874) (lf 139105000063164))) (node (node (node (lf 1351813) (lf 3277083) (lf 1351813) (lf 1351813)) (node (lf 1035923583082487942) (lf 125357211287616) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933327044768) (lf 13134568226422340206660)) (node (node (lf 10403111059) (lf 3375445) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 1663051) (lf 15638241449)) (node (node (lf 50031738740763) (lf 1089553) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 6107586579) (lf 2056439)) (node (node (lf 123708011454617) (lf 12483436602) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 8389402709) (lf 9445881521099197104318))) (node (node (node (lf 237585) (lf 3162411) (lf 237585) (lf 237585)) (node (lf 101716705222823) (lf 138553095848026) (lf 101716705222823) (lf 101716705222823)) (lf 15235375299) (lf 1892455)) (node (node (lf 86321931657363) (lf 3342687) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 7315497029) (lf 8389501005)) (node (node (lf 2214830101) (lf 15033171973) (lf 2214830101) (lf 2214830101)) (lf 136902151184553) (lf 118761551708356) (lf 25233924200)) (node (node (lf 15235063971) (lf 16912621692) (lf 15235063971) (lf 15235063971)) (lf 9298023808194401697964) (lf 140202833862875) (lf 17249050849))) (node (node (node (lf 647185) (lf 3408183) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 17047715964) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670172895966150788) (lf 131407143526567)) (node (node (lf 1677910035) (lf 3441003) (lf 1677910035) (lf 1677910035)) (lf 434227) (lf 7449731143) (lf 16040911055)) (node (node (lf 2080595991) (lf 10200743943) (lf 2080595991) (lf 2080595991)) (lf 105016045559987) (lf 123709622493337) (lf 9445854497302006923448)) (node (node (lf 88253503491431971867082756) (lf 102265856147496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117039) (lf 123710025179297) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 105565599039546) (lf 56627600613411) (lf 56627600613411)) (lf 106115691323553) (lf 15504023779)) (node (node (lf 1450129) (lf 3457347) (lf 1450129) (lf 1450129)) (lf 15906218155) (lf 15638077637) (lf 128108608659625)) (node (node (lf 119307817394325) (lf 3375485) (lf 119307817394325) (lf 119307817394325)) (lf 1387141674136125460) (lf 1712333) (lf 17248886961)) (node (node (lf 35736342732825) (lf 16644104312) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 1126020317460381850) (lf 141304358953183))) (node (node (node (lf 188423) (lf 3457315) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 17047224384) (lf 22542605918217) (lf 22542605918217)) (lf 5033730115) (lf 13134568226422339960868)) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 12175256455500821782594) (lf 16712016041)) (node (node (lf 102815008792731) (lf 11274616837) (lf 102815008792731) (lf 102815008792731)) (lf 3422871575) (lf 14698569923) (lf 2056419)) (node (node (lf 8265006124671490523280) (lf 14228267092) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103916399665309) (lf 8389304397) (lf 17249067261))) (node (node (node (lf 1286289) (lf 3457325) (lf 1286289) (lf 1286289)) (node (lf 101716705222793) (lf 136354475212896) (lf 101716705222793) (lf 101716705222793)) (lf 55531042086981) (lf 57731273252903)) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 15906480331) (lf 16980484325)) (node (node (lf 237589) (lf 15435874309) (lf 237589) (lf 237589)) (lf 1116998273120764072) (lf 117112082825364) (lf 25233924200)) (node (node (lf 15235113123) (lf 98966247473176) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 140202699612367) (lf 17249018049))) (node (node (node (lf 1433745) (lf 3522871) (lf 1433745) (lf 1433745)) (lf 95669055742114) (lf 6912794691) (lf 135805189808295)) (node (node (lf 2080563219) (lf 3359091) (lf 2080563219) (lf 2080563219)) (lf 483379) (lf 16040730831) (lf 140203773452495)) (node (node (lf 6375858207) (lf 12080701492) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 16711950553) (lf 16980598971)) (node (node (lf 99517145063587) (lf 123156577386536) (lf 99517145063587) (lf 99517145063587)) (lf 864796144299262110) (lf 1153045214564909264) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3195157) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912532515) (lf 125356808634426) (lf 6912532515) (lf 6912532515)) (lf 141300197728441) (lf 15504007331)) (node (node (lf 3422724115) (lf 3227975) (lf 3422724115) (lf 3422724115)) (lf 12684992677) (lf 15637979273) (lf 16712016103)) (node (node (lf 6789122479188201341064) (lf 3473789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447603) (lf 696403) (lf 1071986469257216176)) (node (node (lf 87046200935750735069642768) (lf 2080903) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311917) (lf 8389402715) (lf 140204578824415))) (node (node (node (lf 1237127) (lf 3309861) (lf 1237127) (lf 1237127)) (node (lf 10920688686960707141640) (lf 126458065109076) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97322144410151951708749891) (lf 125909316706469)) (node (node (lf 46732801122323) (lf 3473751) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 113263389532354) (lf 13355938164704931299370)) (node (node (lf 120409073885339) (lf 12482723845) (lf 120409073885339) (lf 120409073885339)) (lf 170428463366166) (lf 5704933445) (lf 1859763)) (node (node (lf 3422855203) (lf 15033573472) (lf 3422855203) (lf 3422855203)) (lf 106115557138605) (lf 1826911) (lf 141304358969569))) (node (node (node (lf 1417349) (lf 3309873) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 136354743648356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14295802051) (lf 13208364209916567371846)) (node (node (lf 117110136316053) (lf 3457381) (lf 117110136316053) (lf 117110136316053)) (lf 11879702697) (lf 1062963875027697860) (lf 16980484269)) (node (node (lf 12684861595) (lf 16912449541) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 6375923735) (lf 136905775325369)) (node (node (lf 55528088969251) (lf 119856968712216) (lf 55528088969251) (lf 55528088969251)) (lf 4362592303) (lf 1144037465621479582) (lf 3162371))) (node (node (node (lf 1695879) (lf 3522875) (lf 1695879) (lf 1695879)) (lf 3288703019) (lf 15503777987) (lf 9076843046387410583718)) (node (node (lf 83573018345606) (lf 3506547) (lf 83573018345606) (lf 83573018345606)) (lf 3959840787) (lf 14966972615) (lf 17248936173)) (node (node (lf 14966595743) (lf 12886007872) (lf 14966595743) (lf 14966595743)) (lf 9224227824150620029082) (lf 1117015867454554264) (lf 1144052860663316666)) (node (node (lf 125906229436579) (lf 138549740404776) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196232862) (lf 9445746397715736690848) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p2456925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21043f1c9150fc530060cd840c900b20140394bff8e560cf25fec4710ac92fee07a856497f3026404b805b00b21bb456e8bf78dca1c7a5fac289050610325f9c81d01992fc607a833c97df15c44db4be387c203ec5efc2ef0675198e45881db17c6198c5ef4bed8d6a09725f5c6c9150d198e5f5876313961d3c48287fb11c6236c30386230132025c049805b00b2274c3db89cf0dca1b2431784530d6a129c12e871f08e2084c373866297d7025c0498be98d6a098a5efc8b10132025c5f18bdf0d8e2f9e35a872497cb030418b4be383b6025c04986850d0e18ac13189cb069215c42be89ab136e268c59bc0c5166d2f7e46d81db0c0e18bc2298bde97c30e242044bdf8c9e026404b809300f201dc4b686b504ba129c118801d09092f763908bdb8dce2f6610e866097af0bc41c4831495bb026404b87b715b92f5610e89a697a7200c02a4bd18b7e17f25e7c69b0e452f3659687529797025c04a87c508592f261f6842c952f1f8454b4bc7818a0c5a451c91311450f4622184d508dd0f3e1e88063079d2f162988592976f1f445db4b0f878e2c3a5e1c6f1178308ac33d4bbf8dc21e225dec1390b212eee3788722976b016402d80990dca1c92371c7890dc21b8c5da4bb98c2e19225dbc7890dbe1b745dac06917670f1c3c64bb189fa13cc3914baf8de614443914bad869a06bc0934bab890219e25d4c73d0aa92e1e34d867a90d72e1c4354ba785d210a25d2c4610c912e8e39282c30e352e864838750973f2d343a74b9d8096049a5cdc46b0ab12e5e109833897271b244a94b439612241a59ec603042619ea49bc34b0ed5211e3fd88b90ac11d664ad8b970eb224ec07a8933004e009442389370e8e255c177831910ce21a43fa87f711be22d45cd87710d0a2be45c9493781ea24cc3ac893b167a211e013802506a624dc177831910c621a43f887f7108e22d45a18b9b0ece1d144b14b9b8aea2db25a1c02700461a145a14b998d561db25cbc95b0f7a258a45ec90b11792e562be87709707248c45c475981ea24cc1a5875912c61d1459ec57d0ed51d665c187590ec22cf25c1c0f512660d2c4b18745169315f43b64b3d960e1a7c5a48b3c96872d0c1214b3d8d0a1aac34f8b8316792e465c8895697271aac4a94b8392ae2e0c4a94b9195f2254a443c81511e6221a5c7c731171b0814354864697130f2c1e48b88971715ac2a94b17804e00941778b1696830d045a04b2186822c825c4c6dd00d12e1e3ab87f91221232648988c8970b0c041d6832890330d0417484268fdf01cc3f7881897072dac57c4b8182860e125bfc6d900d12df61e1878c909b1fe44264849921621225bdc6b70ed92be6014802715f12de636b8b7788d619125bac6dd0e492d6636e8b5896e729f44324b718c0a19925b7c60d0cc12db659d894696d72d6c4234b698dee1ea25b3c2cb010d2d9634c876691032d7444643a991020ea259ec02700461a1435b8b3c96c70d143b54b6190521fdc5afc90f0ea52d7648d886296b7246c46d4b598dbe01a25abc90f16ab235c4144b538d621d9a5a8c4670a9d2d3e436892311152d363f98908905b244c4164b4b9212242c4474b4992ae087449b4b4783160ff25a2c77b06fd2d0e10e869912ad2d06174842e967f0c9c3254b3d848624da59dc029004a2cda59cc54f0e721e2259bc51f0a8d212e3fa884a966b1aac3b3446388c6153a599c6e300d12cc61a78768965f1bb43d54b2d920e2cae48d891896532a344304b278ef60fb45444b258fe22392583c6b7160d2bde57b884a96472bd44364b2185d210c258fc6b70ed12c763fc886a96370ba41304b198a8e2c4c4584b1786322c564318b138fe22c464838752961f0f140344b0d8fee22d2585c8d710d12c2648d88b0960f0d243b64b059546219a581c341040a096a580c7570cbe2bfe567890495fb18cc57dcab50ea92be6302863295ef23d44864af58ff62bce48287529087240c42148798ff621e2578c2ed0e592bbe1788aed804e009418c4aeb8d261d9a574c5710ecd2b9e23c856109e2197a572c3450fae1da244fc903113d2b8e306872c95c3149c2e384790ac12b7e28e854695bb1bb43914ab39566218a56dc7d50ecd2b663b987bb07861e2a56bc6e90cbd2b56178839306292b4e30785290e592b46177821d063219944308acf9246238a566c6050c612b2e3a287bf0af61daa154c2a904dd2b26324864709ba1b6c0344ac18a022b02563c8b111b6151c31980b903b60cba562c7470e852b0e30386c90d752b061678086957f1d143de87a8957b135c14b8068957709d41c24ab989ae1e2255bc6f30f6e1ea255ac8db1567246c4834ab181f603e45554aaf867219844398aad91ea23a2555c21f04422a06540800a9553076c3254aa786fe062c2c94aa58286164a551c7f511bd2a8607a833a953f087419c4a9d86fe1cd43d54a9b8bb2175c0434a998fe2218c18b4a93801607b45494811860e0c2400f480590221f9602a87e510092a5e3ef800a952b002c549c0550fbe244c4014a9186722a3e4828a8d924621b2545c8b90ff624143a74a8986020eb41bf4a87873a1e12542c47d150712f42284a8180e61f8c48a881094ff20440394a7d8fe6247253dc8f71246241253cc46b0c9129de06f855494eb08143244a7388d6153a538c02d015205740a2807500d1) (ReplayFast.packedGroup 6 0x1d863648c190f92273a075c0eb134615f44e5809b01d6268c2b989b70a3e02e43b089cf0236188c04c8097012625b402c89310fe21a1434686871122269c4e382610392083c068801f08fe129c2298b188fe3181c3a789070fe2236c3188c378d8e304a617c3870f1d1d863b08573136d1d862d78579137d03ae04d8c2f01d6273c61b8761139530ee1a487689873064c2f44c3793a6181c3118a7d182f1a143438c1681d7274c3db80eb13a61dcc3c64c358d0e29ee3968a7b0ea930ce3ba878c986312fc2c74c2f81d61b1c36489cf13a630b63b987b70f1503ae07586c70d9230864e78c1393a6303e3b98bf38f6e1e22563c7730f1103ae07589cb070e02e404d8ac713562fbe58a831c958f181c1938325112229f657d86309123025c04986850d1a098c4d347f98ff22242075c803020a1f2435886230132024c03c896d00b6015c498857101d60394192801b0ed211bc3a38485094d200e4e787618aee26fc2d78bee8137076c04d87f1104e21bc40189cb0ec226cc5f98a7d134e07ac4d58ac706020cb405c857d181e268a563c1db14fa269c0f589ab158e15f44d14ac7936626bc56380b9181f03d46094ac783b60254049832d05da0f6419d80ed023e2b1c4d14bf38ec226cc40189cb01361fc44378bf313560d2c4d18c0f135e306e1ec82f71541303e40189cb01361fc4437876113662fcc4d5834b13461d943b1882703b60c0407a8c130172303c1974c158ef61eaa609c109033615dc4df4c0f8c46025c1dc8bb4981b22c46084bf38eca076c04b809303d6269c1a9825d1346084c589c2ef17e11d8640189cb0ec20d3c1a289a703d626aa3b0c8031396076c53e89a703d626ac5c287610d0a2c4a3b0c1db1006272c53e89a703d626ac5c2876116271f5c04b809500ee01d43b4842f0e8a0ffa3b0c1db1006272c53e89a703d626ac3118097012a016c02c876108620f0c372869f16252f7617b833a9627200c4e58761134e026c3f888e50c0e026404b8bdd138d29f604b80930d66098a458ca7d11b9200e589809a8fe71a1c3a746638dce19820a7c68d0e9d026e30388db11f2198c4d381eb1356303c4e5868d0136200c0a783250fe626cc1e183ad139e26bc3648c0b0c5e147461447f391f2246433189a7181e272c401814f0fe610041ae47f3870e1a343aa89090fe6223c48287fb10da07ac4d5860718260d0c4d9831f070e076c60683b90e5626bc1ec87e1867208d4203414f8136053c2b989a2829f303c4e58663134e1a343aa890f0fee20a448287fb10da026c29e81eb1356077c47c81db0c0e25a44968c15065e0bb457885290a5603d419e800b116208dc3ef810d0fc2053c5f94c15981e272c33189a70d1a1d5448787f7105224143fd886d013602e407a88b0979714a454b48b18216042411b856b137e066c4d9833f07ae2f2c4e948038136303c4e58663134e1a340f589ab03b622c44d18755120a243c3fd87f710da20a4401832906620bb405c80f5067a08dc0854ac785da03d41ec833a90070e1c0ed8663134e07ac4d5809b1162268c60789cb0d1a246446d860718260f0c1dc89b3135e1d5448487f3111e200c31786c7158e26fc0cd83d908112b1e04c809500f201d43e787890bfa1dcc3ba85e291630254049807512da037c196811f060a040a401c1eb1356076c22988b10172037c40189a291630cb43a0855690071a340f589ab184215ac4df409b981e272c33189a70d1a07ac4d581df03d2246447c88db1162076c3038057126226dc28f8c2315e230b44df880318360cb419483870af2268c072809b0eaa30bc484890f139e1fcc3fb83c3111e20a460a89b2900722c447c89190cc6269c0f481df03d626ac60788db13961a344db8c23185a181c28f8af103b625a4496808900f2016c02b8931185e273c6068c31065e2b1c07284550036026c05680a9001612fc3ef87e1100601542d389bb0eea165a618c1db1162236c48c8663134e07a40ef81eb1356303c4e5868d0c0e23e44db851f15e2308c6168c2f139e0ee44d7872d05fe0f0c4d98387181a268c3aa890f0fee20a448487f3111e26fc04c809700f201dc60a862f0d8e1f3c3c48c190e421dcc34d86fa982b077c0f48969125a022422a854500161f7c3f0880300aa065c60a4c2f937e26dc611860712d224b4044805712621b2431784550af216e402a88030fc21f7c005809b01ca0cbc1c38c10985b26dc0ed85e50afe181c28f8af112d224b404485af0b62273c02a88030fc21f7c6068c1b065211541dc800b135e0bfc3964c0d823630341974c2b8b5e26fa614c4530aad309e10e866498430e1c1e18c21136530961818305003d308e30386cb8d96115c3174c2183361d5c484890f0fe61fdc4478829182b103411e810e981f198c4d381eb1356246447c88b103b6303c60a4c1f821a307643689231049306e303851f15e2151c05c832c982b15c44db851f1829306604c80970d8e1c9260bcbf9138d3056303854715e202e41978387181626bc1dc8c13939e30463648784981f198c4d381df03d223e43038969125a02242b88577136e26fc22b84550a3e16c402a88030fc21f7c00582fb0e59030e4b4892d011202f40618a94981b0ee44d78c0b85ee1cb2604c19b1365301e23884a68cc7198c4e386230d3a2fe44e94c05832e03040844c038016)) (q (ReplayFast.packedGroup 6 0x1be451f8d1508f2002c55587df02da244c08687fd009119763738c150f5e1d242df8a3f01ea1d54482892310da22e419e865d0acd2fa602a8459100e226e481889a96930ab4155833890c70ba44318d0d140e2fa44ee80f50d5e347c4db8949085210bc1c383b1075e063c03484691a462d245208d030ee21cc439a872f0aee192468281b303f22d5e1c2808104ed2d263aa8b571a39218e68f8be913ba03d45a48a410eaa241c48d8863120a248c436890f11ae20a41748429085e0e1c1d6818f140e347417783151a120cf25a4cbe916921cbc39a8d1f130626dc4a487470d6e1dc42bb82e9085210bc1d683b1075e34140d98385010234b4685825a97d30ba468f8b951482012c2148387075a281c1778be8972b1adc5ca4b4985d22d244ee80f51a3e10a42178387075a063c50382ef163e29043aa8907120a243c48d892311ae218c4368829062a0cf468e8d0983b634225a4c2e916911dbe35b857d0edd2d260258d1f08520e1c1d68a0705de2d245208be98e9e241c48d8863062a076c5f44b498d6e2d22696c1cb041d34ae025811e9a530a4c13b4d2783a607441be4d258e6e1cfc30d8c769a470bbc131826103b6084c18a8b290679348607a89dc9a3f1f145224d1d808a012c4ee8d1b81ea0432635cc6b0f09346648588650629345e408847f0cf1246648d89190f09345610f86110cc1344e28a85f8910f01cc44383e69a2334141bf4d0f88c21912686c2051709342e0e882309a13084c12c4d078a3606b467a4d0582f2056c0d94cfb99f6197a681c6ad0ed134061c3878499ff1b9c5b74cfd8a4e28e267dc7270ac933e63ed8cf78a361c8a67acb7f0e4933ce09d837e98bb11a43224b7f8db62dfa05ac0b518b933c631886370c121162677c5310f1a2f14676c58f0546057c55c806899d7185c1fdc4810cfd0fe61fd808107f133a6164827699cf2acc18a4ce58b8617a4271856099c7019403383cc99c31d143de876695ff1a1c3a88aff0cc9337e3bc877d144d3376528877b1435336e018864899b30bdc66bc3d9067130ee3598c3a91f323e43964cd583f2191a5b3c04116cd334e37a83f30f55334616f86f50e45333e01680310aa9333614d83cc960b07ac5828c5a9997265c0434c458b26165422684be9817302c62287f0901f244c4074b05960a0c52664c443097d331e016816516b133163968c450ac12e264aa8b891419330e01680310aad242648589090ea5330665689d2997f0bc418a4cbd8f6a1d146504cb98e8a1ac465c4cbb85de2a82612c93112da309264fc571193d32e63e4876691bb242c46e4cb788122d3c19d4cb58d621db262cc6050d123162659c0d9065521de4498876996303b45ef4caf80ea015c0598144995b1edc3768749194122fe55688be99570264049896d00f212ac256845f090932a6185874296cb1d1c5b24ca78d3e1db2652c2270cf52e7e5cf891c993f1aac64f4ca38d0a327a650c7730f51327e2358099012612b264ec7cf0bfd326e36b8099012e1f2435287249617185c10286970c9122d645a8b0b062d3266626833a992f006400e853a992b2a344574c938c0e18c2648c749191f1bb43d44ad38eaa241c482891b124623e44368ad310270cec55883388f63204c03947af8f5e1cbc3d84c8d8d221912645c7f11345322636b8c2c9883026404b86851881321e3a98c85920a248c45c8c838a4e32062e087f091ab235c46a4c7f8ea6272a63ec45f0aa931ee23f84508fef1fdc4148c7981ea042263bc27706f9319e04a80930ae20d2c6334c758a4e1fc2638c34518e131ce363864698e3025c04a84270f3a10c2637cb8311a131b63428750984f18146134c6b92422c7418a4c6986020dfa633c0df02513196177831498c703641974c6186ba0cb2471c6a713851fee48287fb11c62f6256ec9c70d362b7262fc35701be0d7262ecc470e85316e0f58acc98b307ac3194c578132025c3e48c558d321c8a629c6c70c5d31460628318964b08743968661164a23e2438c90b10e1239e48588e6989f0e241b54c4d9182235c43a4c4b98160ce447c891b10dd312648282ef11ef1fec47b872c988f006400d8620988b22ec48d88f898871ac404c80931886112c22384a698870264049807912da016c498848508de129a3fac7b50d0a1a243b489a706a60d243fa89a3018a26aa620c7230e4a1bb436b89c70d0e270a61fc9a311671d4c459890495eb2bd445c4c3d9706241260cc56108e2129258cc7f1118203d41ec82f70fee21d419d4af18a3e1fc246fc2770709236e02b8931015a03a2459c0f50ff622e42b1476191b60c5a222c60701361ac43b0863111b21fec47b88e313a61d143118099012e024c02d89310f7a2fe43918bb5138e1b9c3b9865f08e215c425389b708de111428f844715e21d0a401c5cf0bf9073e0e787428feb1ac44e987f50f6a200a3fac9d3163215c44db851f0136181c3118099012e024c60c863111b2237c3fd87f511c622cc2a38453094e11c45fc8723138e1b9c32f4b198afa268c2bb89bf0136188c34289d30e8a2c642df85c113761de43de8bf90ed21eb44e383d70d12269c1a489ab01ea0bbc18c8b2906752c6634289d30e8a15c44db851f0afa268c04d86230f7a2fe43b489c70d12269c1a489ab01ea0bbc18c856311b72e0c43048918a7205123f8c0f50ac5) (q (ReplayFast.packedGroup 6 0xcac198830304153416006800f06152dce529859f1491267e07a89de9253267c4944b05860a14d43a1499f8f0a0e4c505859f1411266e460859f11fd25ce00c830512e5265e5b98784932701940a2498f805e00b4198498b8086010434149878c0a260e10e897f912619944bdc55d067925360e5894c92ef07ac56a497381b225c6196832b053e082a4b6c571194d25ae17881eb062925862b88b98929b0a4c1044929943a167c50d492583d22b323fac7450fe9246e1778d2e922b1f4468149138d122c12485c775176d007e4a4801e92072514481490192c2240247fc95111fd23f64ae88fc91f7259447d48f9927a23e247ac93511e923ce4ac88f291af255446b48cd92722332462c941118923064a688c0810f24c404348a59262229244bc92f112d00f6015803c8067249c019488980422222026c02f1a090126015804c806b022c01a40478116012201ac035008d012601a8048810f24a40434017802e021a00ac015010d004e0098086803f260c00f490392fe007a480c99b003d23fe4c5801e91fb265c00f48fb933e007a47cc977003d23d64b8801e91e7264c00f48d7931e007a466c973003d23164bd801e9183261c00f48a592da007a44bc96b003d01f603e801e80f701ec00f40438086007a020c041003d00f601e801e806700cc00f4889924a007a03fc07f003d00fe01f801e80ab222402a400b9112002a039c8cd00e51fae46687ea901323cc40447ed91e61fb23f4c8f30fd11f9e48187e6907b240c41e482192062082400c9031001225648a88a490a32454428481f922a207a442c9131109213e489884e906b242c41a4893923623e240bc91b102d205648d881490f7246c43d480d9126203243fc89310fd20ae449882a814b235c052485791ae231241cc8d7118110fe47a843e851f23d414741c791ea071a396c9010e5920de47f872c906b23ec396481b91fa1cb221fc897087d205e44a843e851f215c14741c7906e071a40ac835038d203641c81c6814b206c0524073902e01ca404c81500e501564068054900f201c02a47ed90120152005c7ed00151fae3f5800a8fd31fa400547e78fce002a558c03715612aae01c8aaa816b02cc05a47df804e1f7a57fc60515fd2e2636b8b88976b025c5da4a9d8ef62a72686c7770f192e561a98b948edf0d4c3b74ae38e922b8a675c69519d52cc63568b3098b71a2462d4c418f6e31025e1c61f17850b6604782d8833b02340ce419f811a067a065c0250195033601280cc83df009c0f741f3804e07ca0f8c02703e1088e01c822288f700ec23d445b8052116a22cc02908b12ade3b98ab6808f008c023450981221422024c0230091032601280c89a0b0a4c6964cdd86823432242c0430909038e01680e281cf00b407340e5805a0392074c02d01d10bae04b82ea836302540d8404d807a01320dbc095036d0aa613f82a8836702540d94ac180862b02080c03f020103fe01f80fe845f0104117422d808208b2081c03f020508460178210836b02540da4231808208c2237c03108dd083e017820e841700bc105420d805e0832104c02f0411332604a8d049247135466448b999be33721e8c03107a121b607a8753120a248c43688b91a770cfc19d82130e562ff43404d3183ee080413b47df8c0a183c308800b03e21f7c489883a9a5f1ca417c81ef0c61347e2e085270fe215f44ee4d0b83361022683c06707a9340e3bb8cf587661e32679c1a90861305628184f50e45197632e83ed14892e9e02584aa95c71bb460a48f191ea23c232eca450cba1bb4679424d849a129a408c04b02511976679865d0d0a26dc4a48a3f1a3e20441c383ad07660ec41d78a07148601a45718a410d0e0ba428b8cf514792b8e1778685130626dc1a78d1705d2145c21787250db2135c51e8c11123a242c47d8ae30a3a149c51c858f0a0605fc04386f51489204668f8a3f19e619743428983136e25245d38a410d0e0ba451e842d1a0e34bc214834d1a061cfc214834d085a34146818381060e0b246858810974f0d3c5d348118c8a191c4088469040601a2679ccf31a5f1dec5224d178e5e2cc2679c2e919e60ebc4db8949076201a468f865d0d0a221a679c2e91a3e34bc32e8685130626dc4a48429069e0d345208cf31a2e34c2679c42d0d0a28fc343871d147a183469d48118c8a191c23081f9102233cc00f48659216219269dc9b712921b1c5bf815b070209943a986bd120e23b648d88ec9a5f0ba46974d3982b610aa697c65d1a3e1b9c3428d2f076226dc4a483af110e01a269bc749182934d63a38b1e9a671d1460a4d2f9a3e10a41a686e70cba34bc5224d3199f2340a68bc73f0e6a345a697c42d0d0a26dc3bd8a9d19f23412691c4690c9934763a989199232241a688c18506fd203e40780729a170a5c13b4d0985760ae419c4cfb82ae0c5a405c055119a202a54dc5270ac123a62cf8a38910f1c7426d872290c705fc217465d880208cc431834f069a0d0452089dd140e347c32e8a449053181451e465d85de0d7c4da894713021dec32e80f50eaa2434482890f11ea248c46b88e910da22e4414833d06760adc54d8749147e345467d847908ee34240b688869a130434084804901761ffc3f1c7e30015340e688842c953703d44c189b5128e26044db87ab0f5a16fc3f885670a5214ac2938a391536) (ReplayFast.packedGroup 6 0x388e3a9890716ba388618b80b91bdd387e4348b550215387665f838f1c37077454a4e19905e04ca70bcb15071d38160a685af14b5380e4168bd29c0313bc2b04de38a82201c3f3861311ed05360a68a149b231b5c3c44d87813a0cea0a6c14d14b5150e36b8e0a829b0534537431b8a4614943f1414d9bc60c6c50082f11b2205344f580c50a8628dc43cc3891c01150e28f8d86829b3644500854314da27444b182f10b02380c51b83890a3e05346fa838f062e02fc43c8e0512d6298a702cb350c1a1d1c5344b358afa2cd243cc38905e220d443e888f06d637e4702414d87120bc44308b5d151a21e4446833b06d637e4204840701f2053416b8e059c0a04ca701c1050a3e380a6c8ca0113a226744b182f10a3e36444f580c51b0e28dc1c483db07ba066c18b886110d22d745c188d5111a339460085b10b5a203c16b8bd29b0f274c4b287750dc6298c0f58d8706313646500854314da147c17881051b22380e50089d312ca1dd43718e0b14c61b1c0f58e030c0e385647b88d90c61150e4e989d1133a258c4b2877505e216043a9890712222d7443d85430ff237d41c78a630dc628dc1c48317017e381470a8df902660daa702ce05105d38563a9890713a625943ba89d1133a258c2a18a630dc63642123c08b011e091a709c2af05720902708c12b06d536666ec8a7e8a872d745ad82f103d61a342a18d989c1f2d3443e47e1920a244454687f90fc1383670383169c171dd43c44e098eea2eca703c3870f1938162d687ec9c071a24485893512b215f45b24e01818a342c6ffc881062d37f627c8449097d37ee28f85629bf30e246fbc195081137d617883911bcb031c18b4de3863637946f18a6e9be705fc2164df1802e004c0204def88d6155a6f6c6171bd71a443234de386be1dd44b289d31402291453685310f1a1e246768387054637a453186e31bc60f326f4c1eb0d1a21ae4358cbe9bcf07ac31b4de5863629bc1af89d319de2912676c7750f1a1e2467685929bc7057c0b285970aae378627d892299df1dd43c68789054614c46618cef1bc205940348ab90b2e02a46aa4de18a62377e2b885529bbb1a545dc4ddb88a6151a6ecc5b10b5a1f921c7c2f1071d150e18c87270a8618ca6ebc1c904592ca6594896a9bab148c2928a969ba718cc2a183189ba337344498dcf8a5e1f9a4c8c9c5132220126e6c6131b9714b44494899901e22626e4c18f085937063248645054208226c5c6d70e350e3e1c78b7983ce0c5218dc31b1b15211e423890495d31b5c323431b86362de46c28a51142a0bc429386ab15d228dc1c48dc114d2183447b8861062e15c423580b90ece1ccc2aa4ae98a4e2ba4534860d181627ac2ba8dc29b8f08746c14dc58d4a191a6e1c3510ee136e60968db89b831a4c574c74715d12de618d8a6f142a29b4528852705e21d4c48388930c062de4306869514d136fe36b86449b7b1a44468c61716ed0c6e531835f0636234450a860714a20bc429388f7120a36ee3a98a6c91a336144688a509b73032c3f4882291a3234452d428f83d20e2c16b8269051d36de3f889ea9b5b1a1431848d191a22852098c131152923464688a009b4715d46d648d185e2149c29e860711ee20dc46888611072363c2b1874d0eb207ac17885270b4216743f880f9197e0c64065838f1b3f20844034d9589a22f4a6c8c3d9146d363e048808d0bd10c6e6c5831b1b1d347e17788928637347c6c8831b14a61704524431b9b2a0bc428f8d9f0b8227d418d8a4e9b3f0bc452c89f706371dcc0f5831a937726ec00b8013002a230268fcd1f1b3e368c51c8a071482149c6db4da38a3e36e46d1851f0b36252c4c289b913ea29340f587531b32241a579c8f715e536e652b8a0b1b6f0bc46d9c7531b36241a68fcd1f1b3f367c51e4db18c1a2972005c45b0016227268fc7451b6227cc51d8a39140e149c178860711ee20dc430883912d628a43f889dd06a2347c3b54db18a3e36cc4fa8a091b62293a6d9c59b1b6536d617b88929b67147c52c89f7141636c63b981eb05e20c6e303881b0e5a2a8c58e87890f1a1b1c1c386350a8a0c6a6d7c753149936b61a8876a9b57166c5294da98b36282a6d3ca43149e36962cd8a58851f1b341474da38b3628226d0c6890d9a24926cfca530b3629226ceca510b36296a6cdc6071125228601d84e708f6002c4504d9985e22d744498319197e182430580c7017e0e3c54b85ad17a5365e30688929b2b282c6c9c5c11411364651d85c11471363e50e8d8d9432166c50d4d8b94b63626522859b14a1361e430860711ed25ae1c4896a9b0b296c2e08a509b070bdc19c4d8194ae167c5264d7f89ea13fc2554d7d87b20e342034d7b892a126c38f4d7991fa235c6bbc7531aeb2cb46084d7381c20f04195456781ea159a6b8c185028d35be52d8d6d8b3e29426b5ca630d1a28026b4c17f0365359e5bf80691acb11b43254d6385920b340ec4d6184561a0a6afc6a70c89357634d86789ab713ec2614d5989fe12126a9cd531aaf1b245314d55830a05126a9cd4314c5354603c80750bc1353e07589c29a9b181c6a5c6c90c5d35265318a371a8f0e346084d4591ae350e303862e99b700bc66d4c2794c628046138a688bbf02042f045db8bbe020c2ed4d4180fe01ec2f04d3f989a0cf269ec189020534be30e86789a5b)))) (q (q (ReplayFast.packedGroup 6 0xc544308a8d06720f5c1ec8a27070a0df414f8ecc9da328dc1ce88671d9311ac5224c958182298c0fe845305de1d1c534846b148a147c7648a3706a20d3c4f58a0101ea031410e833d192a151a764c1fd0182298c2358a450a3e29bc177874714d20e743068e1f906a22d648e878490cf147c06288b50a8d030653781fd08a60bbc3a38a690eba1d7c39989d1133a1814706834f06a628dc4f5839d01ea3b2418b886710c22a8c5468b83067a030431786571c3e3b4402287fd1d7e138421f8ecf14b63a0e28d84aa818329bc3a381fd08a638341a78a3706a627ac07a82ef073a1ccc3af80c11d920c5c4308a8d1d5a2d7444681ed046627444b186d31d063b463a381fd08a6383411980471c3d3b3e22084849c3f1d1c0fe84531c1a0d3c51b835313d603d4177839d1c3e0c5a764c0b9018a154c52245698a4e20d221fc5c30acd041e449886e818303d45378a37073a08cc534860508a60bbc4e8899d12c60c54433886110d22d745518a8d17062d5444686350c660cf4756833b0daa1b4c32b821f07c23a0c02380c10fca2f4c53f810b01762a5c294843f09d215a2060c0c1032e041a741c39d0ffe20043f2885d032e0b642064e0d94d2181431182ef13a22674500821d03d61a2472088d911c22b3c546884d184e198419e824308f2342407d80f51d0507f6177830d0e8e29a43ae875b0e5e1cd43988e0d14de3b441a98351140228dc10e8ec9073a0c54433886110962ab4546833907ae0f6451381fd14c6181448986890d8e090433082d30dce1c720fec6491b8207f44a6837d070a3b360af83d49c1b0bbc3a38a690eba1d6c3af872f0e623834500821d1d9e289c76686c70dae298c4898c5b0712236451b8a8d06a20cf407a89ea9d9b28047648a69043a0bbc3c58645070e298c18a868910ce212c5568ecc9d9f1d6c39787891c1a2804177874714d2274c4b286c71d9e0e1c1de89130dc2298a767c75b0e5e1e32706c75d0eb61d7c3978733069e0d4c7068a369d9b309c76682429d93076c0f58ed49c1b0bbc4f580f51d923834413886f0676153c5228ecf0212101418b4e0d93d63b245ae8e0c95330cec54c886e9dab19245314ed18e661d7c4f58ec901ea1d745378ed11d9e153c5224ed3946e0f645134ed185de1d743988319062e076c1ce8649146e298c1a781eb14013b3e28f886110d22e0c5aa856502163b36238804509513b2e1bf829507093b2605c80c50aaa2912763c2b1038609ba762c2050c8d3b0e1ce81eb11b93b06301873d1d4a18ba75fc33b1d5a0f8440748dd91ba21943188ebd8e520c5275dc17f03613ae6263845896672ccc3174eb7937e005400988fe952707945494eb587461b543c24eb38c160bcc4494eaf80761f947574eb186862e12757c4ed02ee29fa756c33b056e0cf2755c0bb05ea0c5a754c015002e00fa753c02d00621562752c4530a9d3a8e2368c8c9d43146c3004e9f8a32180274ec51b0e353a6e173842c9d33146c2fb4e978e723a563e7878c9d2714a44494e91818a38f2747c1c103e131ce0ed8c729d1b0ad453f49219056230a423c51f108d21fe43f892095d71d1c5754dd39ba6224a745c0b90a8d2cce551881a8dc31b845994e89805a00c42ac89489d0f025404c86009d0b00ec01b85649d07203c740c7fd006939fe39c85529cfb084c6c1414d829a2852653c747194d2c5607a89d68fc30a2c3c242178c22085c330414d829a1f845008b1514da39f45318977163a1f5c4908d489cfb280458a8a6d14b635bc2d78a451cf714c47314e178b5e29125d4c5710d5611ac5d48648962b296c2d78a451ade14c458a47e1829a29bc3e487e09567200440347e194de1f845594de38a3e2912559ca5b140229b43a9890716ba24140a68a4512c60bc43e88a3707120c5c05f8ab313a2385c4ce8bd703ba16b46f14e798c261f9a468c45b0a8d1f865008a6d14de0bc40a687d1146e0e246f48a630dae23444838b5d17ae0f643f048d18ea21a1434588d114d139de07c87e69ceb0ab41224e738a62154a738c3e514fd39be2be8b989cdb14a42b04e6b8a4e224a733c7471ccd39a628f85609ccf15f4653496d8e8e25b2732cd550b2d398e2b88a72906720cc2c74e618b5e2902574c6910c2e2ba272fc60714bd39761c48d0a9cb7184c4494833830a165a0cec19d101220ca72cc9230b2d395e0ce84cb899617a272ac15d0152038a67dccfb0ea5394e345821d0ea22a3c6c14e5182ba02a40a28e4f8886135404184be87230bc41c84cfb921e23546c74391872233ea726c1dd06312f96178839117c921e6178887895671d4c5598df4829b053450a4e4b8daa2492548c68b043a2a443a84e49871a342a723c5af141539164d58013002e005447c4c598d9228320a6c14d18b235ba474c5af11d138862358bb89c0b05bc050813298b338140a68a45140214c458a8a6d072638844338aa3148a15c462c416d82e605b40864e4382ee170c53f4c598a9e114c5398b6514c631645344e418c0a1a243194e2185e20c5c05c8dde962b2c541c98a451bd2298c1788e209c7f16ec3f688c69c7b2c5418b4e3b802a233271cc807107a30440f84e37802a23f271ac87b06d538ce28485e89c631d4c4ca4d9f9b3e032a717c8b10f0938b604e852b0ac538ae01280231c5303d40854e2788d61932712c46b0aa9) (ReplayFast.packedGroup 6 0x1a1437688f304621a2c49c82e904b934565dc895890570044007800d0e621d2479788f28293003c008800d1e4223f41778d1512923cac3e281488f470f8c2024149801e00440068755120a2e0c4838b5d12a20fc404182b100ba20ac480878d070e0ecc18b80c5126a068c79a8f37118205242e0856311ee03b4301818d0f461d0a79bc5d90b1d3cd60088061097d3cae1f88011001a1ccc29d85d91e553456008800f001a3c8447e8755120a2e0c4a88169005a00ac68a8531118217043f88563126a03b40d18f338ae6048268ac011001e003447e8755120e0bbc37382b1199e34544ac87490e86180c4494d158022003c00688fd0eaa24345568d151e2a243c5aa890517062a344a882ef125e249c01080f50fe23ab419e85650b860874202880f01761ff4023810a814b3b7c27387930022003c0068f2111fa0fc437387c70baa1eb439887330e9223cc79780a5003e3cc62b58cce814b1d544868aad1a2a24145c18a8d121e069c1778169125e249c008800f004200342fd857911ea03fc07a80c5031a3ab42b2812b014a1012797c031005e1a14343864912a93cb62ea87ac9e430fc4008800f001a1d143e087ad0b7e06240bf8f2311ea1fc4461887701ea00ac008800f001a00bc3cf88f905de0cf41098f21043a1bb44ac4f23805a00ac1a8811e8f270044007800d0ee61de4480879313351e7e158802d005e3c8a3c9c77900ba00343bd81490f3e1e4c76f83f1034e063478780fe9e571f143d644e78a3a139a78ec011001e00342ec8f1c9e530e1c68e4aaf843a2aba793c2b1005a00bc792c3c3065d3c8e1a2832c9e4324e41a786b704bd3c7e1d6837c9e3b149c4604f1b8d5e19226fcc3dd1bf13c66016802b035e15e40904f1781ea23d278ac57312693c4e0ac8f1182a61022787c5790bf53c3639d873507da1f1c785c5cf0f593c2637c80869e0f0e4c68e4efd8b82158a158c2b112c938360f6839906290ac615887c312a2003400780110f6e3832158c2b11df93c162938d9a85630ac44824cdb801a003c008899b12010ac615887350e7625943d583d705da2a3419c821306762e0c3d485bf0022003c006873f125e249c01080f901f6336c2b084710d0623cc110821f0809336e3a084e7806200b4008800f001a0c2e28f8f00856325943738011001e003418588fd0e761cd4176873f125e249c0188021005e1bb437a86f311e6021c30681690562192c4aa86870ea2241c4868905155a2a34330865f09ce1eb41eb8d1504420cec07c840489cf0044007800d0bb239ac46042b18dea1bcc04381690022003400786ed11e60c2c47e86e70e7e1b1c37e870119b625543438755120e2d6c6a28011001e003418588fd0e7e336c4aa86870c1a1d544868aad0cc2241c5ad8acd0376197c47682ed125e249c0108f050d7a1aec21c82b109ce131c53f87b1112a374425b4f058022003c006830b11fa1cfc66d89550d0e0bb4018802b10362ab4603865e9e07151418c4f018aae007a77fc60714f93bf6008800f001a0c2c3a988fc9df7146c2564ef98a3e224a77bc68d03d629f277ac18b030a0e0255bc5d3156d3b2673b8ec903693bce1eb833a9de30034016802b025204940bd81029ddf03b40c7811e9dbf1bd476f4eed91ea32663f880f519312d8e3ec8b629dd719fc378822c86171cd418587d51dd31ac47734997932e0c5a773c5770ecd3b962b68cce9dc72d944ac47618a3e03143b087f09dc335642524edf8de6021a76ec3ed0f821eb276dc45708aa2a52706c9010e82341666185af12910c2e3a08cc312920034007801106162404415c5af12a10dbe47b891686170c2c4b2431f89f6165a185c73b0f6a1e344a887411986252428f873500ba0044007800d0616251476d831f06de1eb469e8e771a0a23d407a819b0fe220ac4614d05805a00ac4c7c57d02410c7e185873500ba0044007800d1a0a0c7c706898f11e93b6e39d87b50f1a0c2c39a87410022003c00685bf0b8232f43d688c106de0b3c76ac5931da3060c1fb482b85da0044007800d105621dc084833b018a0f6449e830111890c2e007800d07860ecc1854cb792620044007800d01ea0cec43a88390fe237ec293801f19de23024c7cd05131e0f0c4a2894107b20e1c39a87b50ed60bb42bb8951033603d465b4ecd836e06c42f78ec982fa1eb2706c7b50ee600b4015800d1596383469e811f1cef05fc0da4e0d997a1eb416783f7030e05f408f4a8183da324a45fc21d0c1e39dc19e48b781be0caa457c06500c61b92433c565117e19923adc6b10959101623b8479150107f61e483cb00d103063a3875b0e5e07f422980c1080a27ac1a98e0d1b22298a202c0c103fa1d1c534875b0e5e3b3451b80f508a60bbc7648ed1148a147c06288670a8e22bc45b8a8d10560cec20281089da3298c30289d312ca3b5452885271db23b445134ed987b23b5e083833a9dab33bc768c78d0f120eec1de84dd00d13b262298ec905de381c4334ecd818207f422987470eb61cbc4e98965069e38343718a62992b296c3aec59b148903060fe845305de1d1c5348a6f0182298c3ae89eb01ea32541a78a01043a11ac19e8a4510de147c0628b090a8d32564f5845305de3b423aec7310182298c3ae8c950d8e191c0ed8a6f05de0c343a38a690e5e1cd41a983511402253451b821d073a)) (q (ReplayFast.packedGroup 6 0x3cd2030c41f126a0694158805d001a3204030837f028e1f3c6194061814a0ac402e801100c200341fe8085058e0e0c0a38c330bea30c2640c2b100be0174007800d0f7230cc0a3837f07060fcc13b47df814a251443489490ea624443fc890517062a344868aad120e2d7428f841f126a0bbc186892f124e017c02e802d00560044007800d12020f541ce8317062a02fc5a28121031e10242068bf507b20f7c1f088c512ca1dec6408749105623cc3ef8ae7101e216416c4b4585de02944a282b10022003c00680ed0206060419d818707b223145a289649903107c49a80a5128a0ac402f805d0022003c006818f034a10241eb83d9118a25941bf837d028e173c67487b291871d4c48382ef1df121a620f89350ade3a9a20fc41f12a20034008800f014a2514177886911fa320448088b3118532060068011001e02944a2886911fa107c4a88c81071223143bb83871d2932061778011001e003474888c3803e15ac75348b3873a3a4220fc00d001e004443488fd0ea624145c1841f1166252220fc011001e003420f8cc31182147464048698022003c006886912a2230c48085af1e452d5e6b8808705920e12461c0a5128a21a44a882ef0562017c02e8011001e003407a88b3003e107c46085270b82158c4b288c30e8a1ed43b9887706760f5c1ec87ad0f5623142818d7116ae1772459c0f5014a25140cd82ef125e0084062851f0212209c4128b5d151a2e0c18b833b1d5a37ec2b285ad0b620e64757486985de03d479c87cb116603147938761062e16fc4348b550aee04240c785fa9e4f029479389449e7315dc006800f002224040528945073a03d41778031005a15644a480c50ec20c5c2df886916aa04240c789650f7e17ea793c011001e00341c3839d0712240446287cb1a193c8e00f85711d4d3c863998b529e33307419e4f018c921cc43b34efb86a215f40a4c7d702913456018802f0d0a1a2c68a478b8fa21e2a776c43908b1379e36984cd1bcd3b963a98e89987a1592586c031005e1aa4326462b906e1cb44498b0d163a241c2a383190c561d52682c5310aad336e3f68882996f00c401586851df52bae43a88390fe12b2e449886f15412506303860d12aa2bac4ac48b38022003c006801f0ada3a22052c0a512c90c2e07a80c5153105263588770814b0044007800d02920c2c48080a507de0fc44598086881f0cb4207832e91670034008800f0bae174c4cd47a389d61e7e21b84b6814b1f14006800f00220c2c48080a502921e7c47e88b30f561ccc4158d3d0eaa24145c187a31a0a25423d1c5bf0022003c00685cf1182149c3f887a291670044007800d014a052418585bf0562017c016802f0ef61de44a0827b11820bdc459893d065a0cbc1a1841d11ea336c2e985d5010e0b4429380f50fe2084c69f48b38022003c006830b1202139c3bd830b12820034007801112020e4c17b8739029216fc69e8cc312921d843d1cf1912691e7e006800f002224042df87450f821e7c69987ab11f2250439c877905de0e4c66d8acb11ea1d84772801e861702940a4800d1a7a1eec3b985bf0022003c79388f905de1e8c47e830b0a3a1ccc3d583d71dda1e34016802b0822103c08f47a3801e00340088f2711f20bbc3dd87730b7e1d143d583d707da32dc49a8f2308221e32185c00f001a004479388f9014a05243dd85bf061623d4177877301ea1e8c461883910ee243c19d875507ae20ac3d547a381ea00c40168011001e00346fd8f008617003c00680111e4e23e417787bb0ee605242df80a5006200b445983d70f561d2441588f31a7a1d54483890516ba2e0c79087a3010e0a9c1858b8305de24bc49380210ac6158407d80f91e3b101430888928f47003c00680111e4e23e417787bb0ee616fc4978927005a00ac010816903463c7408f85630ac20d3407c88cd0f1a0e1c1d98315128207743d14f218022003c00685d711822b4e2938d969167003c00680111e4e23e417787bb0ee616fc15888b30e861eac30183ef07e2021c27f85d71182149c3968893198a21dc48383390eaa084c34286570d022562459c5bf125e249c0158011001e0084006802f0e9220ac4798755120a2a345c183390676084c110821d043e03ec07c8405127215841a682591e3a14a416e808709c22aaa0a4c0a5005a00ac008800f001a00bc0a488f905de1f143d783d707de0fc44598901197a328447e8749020620ac47982310eaa241454683390676087407a8939126a0d3412c8417023d22ce3e287af001e0034008814911f20fbc1f8808709c20f5c177892f124e008445987450e9223f4479882b15a522ce45989510f8a3cbc007800d00221ea43bc8f2111813cc60d78f0e9e433cc47904acb86a22b2a797c7330e721ea258fc745163d3c862d2894891671794273479381f6158a273c9510022003c00685af003e266c20fc53119850526158802d005e0cb41978149081e1eba052cedf09ce1e4c052893d0022003c0068f2111fa0fc420f8f2f0f5a16fc158802d0022003c006802f065a0d0c45988f49e5f0ac40168011001e00340178749065a0cbc479834106860eb446688f512821d4c795c21d01ea0bdc4828a8d0679107e0a4893c874f1fb444183a682930ac4016802f065a107c19740a58022003c0068edf09ce1e4c79088fd010200ac01780a50292) (q (ReplayFast.packedGroup 6 0x1b2c3f24b4589a218ba4c7c031005e1a9478049419e42333a49ac011001e003419d8941111e2d344c788fd00c224f4158802d0022003c006802f065a03d449a8347119a1d443468d1512a9263e19d8061127a0ac40168011001e0034017832d06963c5a4acc7c916c9250619d80ed00c224f40528945056200b40158011001e0034017832f070e10240c781211e2d210e030893d056200b4008800f001a00bc1968349119a08744ac841f8faa2d92043c387065d01864b28061083e24d418680a5005a00ac008800f001a2d144628087108625041fa898e92832de4052830d00c20034008800f168a23140438843083e24d4016802b17c204844a0811e97c32de4040800d0022003c5a288c50ef6060464049418e8a1dec3b189410f592de6052830d00c20034008800f168a23140438843083e24d4016802b131f040c4c749418ef60ac402f800f0102237e0c288de90871d143bd82b100be01740da817d02f230647644087801a0044007808719720034008800f168a23143bd88fd0ea6241454689110ff2021c4a088431c0e147c0068011001e2d14462877b014a2514030895111fa1d4c4828a8d12221fe4043894107ae210c5f1890f11aa2e0c4838b5d083e24d417782b1125e249c02e802d005600840768121031e06d40bc8ce506fe29fc1c38dc51bb12506030841f126a0bbc052805d005a00ac19d80ed12820482421c41f126a0bbc0528945005a00ac1ef8b491d5a102c0768842810f01844a88011001e003447e80a5128a1d4c48788d5120a2e0c546841f126a0bbc1868d711292021c119835717c22de41ef821906712de6052894505de01844a88753120e2d745bc8905151a2f8c4978927004236625f0c51f005a00ac2e18ce51dde37ea5bcc39916f1021e0308d7112920044007800d11fa02944a2875312221fe44828b83151a0bbc49c8be107be2d2419c84070442021a5f0c939014a2514177806112a20044007800d11fa1d4c4838b5d1ae225244828a8d17c624443fc8b8317c20cec19c80f91c36300c0dd821f062a021e4ac839d1202021c2df8cac9dc30fcc1be40878a3e158423880869807147c3a98905170624bc49380211b32170c2b0840508e6300c1114e1b87320c546f2c283080d2f860308d71014a251417789510022003c00688fd0ea6241c4a4851f120a2a345f18b83125e249c0108e0701f237942b08471010e3c74479408792a20044007800d0e921a8c2d7859b1202230465685d90bae2f8404382290d0137963a989110ff2241c5ae892f124e3792703c0a5128a0bbc03089510ea6241c5ae890512221fe45c1892f124e37ec6f2ce43125e00842f38dd9073237165fa83149ae3107c78a4941831e06d40be81791281330e1cd81990fbd2d1620f89350022003c0068b45003e15cc0068011001e2d1465ccea7003d2d1603089510022003c0068b450b5e24025a2ccc3168a32e44ae4b45814a0c3402f805d06be0f344a2838907b2107c49a802d00561d4c3ef8905031e2a345a281209987107c49a8cc30ea615f44ae4cc3814a25141c4890716ba32fc1ec8905151a360c1098be305de24443fc8b8300c2254428f892f124e00ac008800f00420034017840705a60a0c5a482351b3224e42e1825d0ac21a8c23c88f299030ac402f800f11bd2506052894505620044007800d081217d41c3894098631a7433d4c1986fe1ed41ea4be18dee3c22557ce07081125061bf88c490d30b3c1fe4061883e24d41778011001e0034030857b1de20d4c46689650e8a1efc434877316ae2f844a08aae97c3107c49a8061002200342bd89650f7e00c4016802b1a7a04845b285f31dc12d5e052894505620174008800f001a0f5c1ec87ad0f5623142e985d50b9e2d5a557c57b0f7e1d143b3868519421b9c5578ee290d301844b287bf0e8a0c34052805f00ba0044007800d12020f5443480a5128a0ac402e8011001e00341eb83d9118a1dec3d6837f0b9e35c2434c0a5128a0e7403089650f7e0044007800d083e24d42bd8ef106a6233443489490a3e0bbc016802b183210240c78be098330e74017888f111a219441a8b2b062a180c54381eb0d8e37144aa4be1824234f42fd4061883e24d42bc806083cf079c70d4b4b8736379211dc2d3042600ac01786850476097449c47df8ea62d2c204453b8eee1e3a030c8690022003c00688fd00c21ccc39c853b12ca0c3405289450562017c02e8011001e00342e787df07ae0f643d687b3118a1ee41ea8ce906f91f7e20f8935014a2514186805f00ba00b40158011001e00343ef87b90ea624041ea890512220e7454687f908122d14421c18f02411f7e20f893505de02944a2802d00560044007800d0ea624144888a8d0ff20cec0768121031e10241c3839d18662402030c30d014a107c49a8ef106ae0044007800d11fa08cc43489490a3e107c49a82ef125e249c016802b004200343a98907120a24445ae8a8d17061fe43ef8061024203b40818b451d5a0cf42b1856502d20e1c2768317062a1ec405f81bb108610141114061814a2514008800f001a063c2fa88c50eee01822fac3d917c1018620f8935034a063c43489490a3e02944a282b100be0174007800d00c20e1c20483d712ca1ee42fa8147070a306467487ae983300c401585bf0be630622fac7b90b9e163c2fb87af09ee) (ReplayFast.packedGroup 6 0x2c605881029bbb0e7468e4dcf85e63932340c7310d0137160938129014e040a6ccc2bb0809365606f85529ae312ac76784ac9acf0ba438e4d4187720c041be497b8e5625ea676c32d065205946764d3b86020ca4699c3b5076e01a268ac3030c360cb419486470c92059426e8ced854601a2673c34906960122296c52d1b9d33960ad8146999f163c2c8877d02f2056c0a24cb985fa224a65bc7770f1a1e241de8a929927146c2b585f699031a74114867a98c30fc43d64c4d8f761dcc37c83ef0f5530662f387de9807146c3ed860097db00a4013863697d3149417c87e697c3189c75e4bd181b203840a3431f8a620c7c5e24bb79346005400b801311e92e26177833881cf02b40734b7f82ca038a401c7b910052de62298b598aae03ac2a74b57886a39b20fec07700ea01e428e85310ac217044dd400d801a07f25a1c00d1d511b8600686e0961f00346764b0d801a37c2564c00d1acd01f6006807c958f00346a0407b801a01ea01fc00d007d01fe006807e808300340204043801a010a4c5c00d13152af60068b7e952700345ac498f801a2eda371c00d0dc525960068b0e92170034485495d801a2af24acc00d159101a600680689007026404a880292ab224c2da84390b6616bc5f44951833602e463c49498c0e29ea4a2c57301c525060cd87de927b2424447493982be051249ac7cf0f1124c61e1841302c21e3439d832a925f0584216492785de339c3a848df8f722b1a460c45708aa2a4a421c51b0d36129a276c56509da158a3b1cacd124a1d8a415c21b1c261982331c5630cc60422400c18f0bf91d960f4876383be2a523afc51f0a8e07ac325845506320c7439482f502b218c43f3828d100d192e0f282f3063118b65a1854689cf1acc3b842b18f6e1eaa155c39f0f09090e2b8895884771c042fe41c58a4e17042b0419785ae07a41204153821a08e420540a58a261c6a043c19b021101863b987b70f59017e2938efc80bb1f343b440318a3e1592017c4fd097d00b63d987050f5900ae3c2802196562232007c2b7001d00460e281bb0629003e1558406801b0ac4498802d0022003c006802f00c224f402f88fd005625541978387004224e458686c717123474480402180220034007803111e6018449e82b1005a00bc0158955065e0e1c0cb805f11fa02944a2892f124e008468a8757121a24144888aad151a1fe4203840905ae0b5410e83390e520cfc332866102d6139c27781530ec900c60158955006200bc6ee4035989a1592015c011001e003402f88fd032e018449e80a5128a00ac0178753120a244454687f9010e101c16980350d6a192c1318213068e210a01ac0a5128a065c008800f001a017c47e875312221fe4043840704760a1c49780210ebe00d42688806806b0044007800d00be23f43a98907161224145468b83014a25140cb89110ff2021c204823b080e0a1c3b188cd05aa01744a4875f1056147c346890d1096018449380211002208401a80c90a8e18b422a8243042a1f9a415c51f014a25144978927004203d40c887f10aca13b43b2c80f1b291d8e0cb82fb01f20cea3afc011001e003402f88fd0ea624443fc8197014a3c4c4a2452585f61494449423b8022003400780a5128a065c02f88fd0ea624443fc8087080e0b4c4838b5b09ce084c11d864b119a08d4649405d80be0174030893d014a0ac4016802f0ae63182325c02b005e2fb2273c011001e003402f88fd0ea62414546819700c224f46c188c51a3a24d4480408780c224f4158802d005e021a0cbc061127a0ac4016802f010e0034007801100c224f4052894507b2231449a8901032e1cc4008800f001a017c47e8031005e35e432586c71a39065e008800f001a02944a28061127a0f644628935120225943bd84e70f862d5a02fc96500ba0ac4016802f00c224f419687630ebe02944a2805f0022003c006819707ae0f64462877b1a66334c3d688df1dbd065e02e876500220034007819711e6018449e82b1005a00bc1968349119a08741a588f501ea0cfc438882a832f01740cb87658aee2542331c18f17a1065e02e82b1005a00bc030893d065a1d7c3b286ed00220034007834b11ea03d43b181970cc620ae447832f070e029468589448cc721c445e8d3a832f02944a28011001e00341eb83d915c6231202ec965001a003c0088061127a065c17b88c5126a240439480a500ba1dec75389490b5e16944a888c10b9e25741c3898f11fa1d4c4868911155a1fe44a083d706661f0c5718b570f5e23cc4158662931f1dec3a287bf126e1eb42fd83f5036125062e7894092bb018449e82b1005a00bc1974941814a2514204818f0f8617ea49ac2b1005a00bc1dc832e908723d407a833e832f018449e80a5128a0ac40168011001e0034017819707b22314421832f0772139c480484392ca1f0c008800f001a065c42188fd014a25141ec88c512ca1dec018802d16ae1ccc3a4882b0aaa23cc4a487550a3e21ce6cb890690870034008800f014a25141ec88c512ca1dec3a287bf16ad065e030893d014a2514158802d0022003c006802f126a21bc439887110ee2d6c556888f12221d4c4ae832d065e0d241a58387119a23d4204840705aa0b5c0c8819b032e254442187d5196e2d94479898f12aa18145bc8941003d2de649789270042199433084ef14fe))))) (q (q (q (ReplayFast.packedGroup 6 0x17c4e389d30fe61ef44e5466f80e226fc03b807500f216bc2cf8c7f136d030e02f89c70c0a274c49289cf018630dc3de89cb0d0e19ba61bc9cf0d9236b45da4c0980e226fc0cd8301135e0e341ec8ec90f092de6204840d055a0b6211bc85b05b1030e04d8925139e1b24061805f138e18143118099012601e46a78b79176a1a1411b862e96f324944e786c900be271c30289d30f7a272c3438b790c5d2496061805f13a61edc3b987890d8e271c492809b0ae2272c3438acc924b32ac31189d31a9e1edc3b987890d8e271c3028099012601e43428acd0c5e026c11bc453090a1292061c071137e26dc4e98f0900be271c3028f1713961a1c3aa890f16aa24345568c230132024c61b8acd0c5e026c2298455095a129435a8471134e199462d892503be08dc4d580c3021e2df46044f1d8d8e303a78bc9d30fea3c563588ce09e133bf44e74f018d622ed63118bb49dfb30ac4db4e139c2626ba5bcc071137e01dc03a80790b5e167c4db89bb0a622de2778c9af070e384a743c485094d2df63b987bb16f9017e34d8ef100be274c3a481050c461bb403886390132024c02d867908fe15fc23784ac9a9f14cc22f8d4e80bf01c44df8ef113963a1c4e987490c7201dc03a807901ea1d4c4828a8d17060cf417682f7135e1dec3a1853100be26ea77cc2ef06793bc60a989d29ddf177479741538f7a054a757c60b037618c2754c0b91a093a1e31c89d304262e1a700c89311752e1e3a486ed170d37c600d80e280bb1a7c02e4c2b80e230aa6a5c575194d0a1e143828d0819322e302866098ff14c44dd4c558d92181c608863115530e1c0ed8328919f14e429b88a48fbf098c13081c9041d1e6e350823104b101c603889b70ad637c231ec6c7155104a605c831701be26aa074c39d05de0c5a038c07113a5029e04a809300ae04a409380a701d101c63e180710af23a1a0a9c099012e1bb462a407180e2054c63f407180e218f42df8099012a17f231ec9051706147c64541538c7a01c603887d5139501c63cd89cf0b6e16942dc851f134617944b48089125a1d4c4838905121e24445468b8316aa1fe407a87f10aca13b43ef8d4b073e01545e98807119e3afc3948be908ee054c03885ca82a702244b4892d17a63afc17c880b108a1f947578a7f067e06440a982228fbf1d4c4828b8301ea13b43f8879b139e179468e87df1a971f6c4d947df8ea624443fc8089125a352c1438055119e172c0c883e10fbd352e4b48089080e0f7c1f087ef8fde233c2e54cc189e2380265cc539028632be3be859298af07fc1974c3f8c72164c3a18301195d301e0598caf060e22925fbc38d0f092d66072832e90070e7c203479b8f9e274c31e8803013202542fe8e870af2272c03a807700f226ec29385bf187d18f62bb8e868c732d644e3863d139e18e42df8cc08c732fdc4e5863916b2271c3a989051706016c3cd8ea9136e0264049851f0d36301c2b04b5980f2193c61086390f36016c754809901262d642524c21889612125acc63913862fdc4e586870c062d6461089ab18ae026c57e4c5796b21cdc31e89cf0c721b1c3c783c313660e1c4e18bf713961a1c3cd89b70e9e24443fc83b9135e0f642038287120e3c4c301851f18ae0bfc4494c578f3626dc31c89c308aa115c39b863d139e1b1c3c783b9135e2fdc4e586870e9e241c28f860312d20224496880719721f9a610c7370c7a273c31c86c70f1e0e1c4e18bf713961a1c610892698870a1c2034c218c72026c4e14b598c72270c5fb89cb0d0e1d3c4838b5b01362b323cdc79b08a62fdc4e58639138618f44e7860313a6310460786c718ad1e6e31c89c30e7a2d62336c099012611ac25346398c72185c31e879b139d18e631c866c8f37026404b807700f21b5c38f87250f6e1bea336cc210c7b19b45fb89cb0f0218f44db8eef1386352c34389c718861e6a6a5cbf713962bec39e866d0c7a26dc2a78eef1386114c3018d4a9ddf1cf45394ee38b4a26ea31ec63d012a026433685f918553b7e36486308cdb01d403b80790e6e1cf431e805b0cda186425f858f1376149c5fb89cb0c2e271c30d88a50ea6169448389b71b2e11ac2ab80d905de3912726c6af04c52fe65ae83a502ae0c72336c7810cda270c5fb89cb0c06026c337c6c914f919b64e18bf71396026404b809300b2016c34286870d1a271c4d3861f17f2310c5da871f0cde19b4130825d094e083c75483410ad61f7231ec63d13a51e6e5fb89cb0132025c04986850d0e1c7c255866d138d18f63c0805900b61e6c62186e50132024c30c86a70c7a35642534c4380b2016c30b86e497f3185c5fc479b98861e6c39e86a71c9a26dc6a7c54f1a9e155a726c07700ea01e42d785a5137e173c4dd4c4388a62fdc4e586031886270c3cd86850d36271c3f9890716b6352a62bcafb0c5d310e31d879b8132025c38f879b0e492fde04c809300f22fdc4e186170c321aac24284a70c7a026404b807700f21c7c39287bd0df52fde726857117ee188c6214bf78c46393404c809300b61a645fb85710cda3b7a5fbc099012e016402d8c5717ed3b7e75484a69c9b39343de89d29d9300842044ea9888e11ba753c1430b2d39b6118825c9c9b1cc45a94e13812e02545e447f59c26271c64d89c30fea1112709c6ed18ad381e21783ed07a537c64e987c31d0d) (ReplayFast.packedGroup 6 0x391402f89c30c720bbc09489cb0ea6241c5ae80710126026403c807700ea0164722805f1386076c3218c2f062922965ae8cbe8feb0bdc19e4059914a274c02c89b316fa015c4e746a18a4207f617b8d9682a71834332412980ae054c4e740718ee6274a02cc05f1386016435089ce80b3016439787350e6607f44e58071137e01dc03a8079114a04a44db851f0ea6241c584887b0126114c2a3859b017226ec3fa832f070e0ee449189af0b2e0f6417b8e108feb017c4e186431825024e02f89c30c72024a02cc059025226da02cc8a500be270c31c80590127024c322405980e226fc0fe89cb0ea6241454689071612147c3fa89cf00be270c31c807700ea016403c845308c2151c612859b017226ec3ba8743119e07fc19783b9135e09e41ec8e7d03b1229602f88e28feb017c4e186a18d4e015e02b86c700be270c31c8645185611ac4db41fd80be270c64f89b702a630ac4e7415380be326c4e1412980be270c23586390126357a04cc0930c8d025e1ce8c64812b0c1c3a1409380be270c36386d7139e015e02b8efc80b70e4c4cb405780be270c04c8071137e01dc03a805700f207f4722805b0ea6241c595859f1376024c0718e5501561e140758a87070e26bc4d9877d06fe0fb44e9409380ea01dc03c8071137e167c4dd85310d41016e0a9805b00be270c04981f9114a14d406986a0812701e403b807503fa391402d805f1386025c04980951c9a017c4e1811b069a328c4d98751073a0bbc4838b5d0251025604a809300ea1a8429a81031e651a8602f8def138519b606f8347065907f602f89c308d6017c4e1805b040a18e478d415380be270c232805b0c72054c1028f1a82a7017c4e184650a66155c2a7801b00ae2512075c3930f0902263a4877b0e85016e02f89c300e226fc31c807700ea01e402d89a701121a140a989c701d6272c235866d08e211fc25f8753120a2e0c0fe859f0aae26ec350858f0b2e3544603879b8e921d0a350c07100ea016403c805b0ef21df42f08a710b21054e02f89c30d16026664f89ca8113269c03889bf12d2022449680eb1396054c4e3821d0ea2241c48689051656212c5568a8d013219943c287290c2219bc2d985b5117e201a04cc751120a2e0c546890d155a087404c466f85120a14120409988e2017c4e18071137e25a404c8093011224b44bd846b094a15cc4d187f101ea171419e833f0e520be417d8d990cc1054e4e986ed00ee19bc4e987490c72017c4e1807500f201c44df859f13761de43a18153088b1a5433d415383a608b2075c05f193e270a058c97b0fe1026e3eb8dc280bf274c04d87bd00bd029e1a98b7a80bf026c78089d301361d1402f89a3014e319c49b87f5136d029e04d89d302a6271c05387450c721dcc3a1805f13460254049807501d61a844d38689088a02c409040eb8136274c3b98789014e1d1431c874300e201d403c80eb11b61d9c29886fd1ddd1a864e9809b0e8a017c3b789a286a315f449b40a7814e274c04d874500be268c1a887bd126d0d4602f89a30afa026a053c9d301361d1402f89a30d421ed43cd89b31b460d442be80a68f371cec350809b13a61ed43c683870f121b1c03c807700ea3914176862300b2015c20083cd060e083c3cd89a71226054c4e346a18136274c3de89cf0136017c4d189d30d921a844d98351163d1a8603c807700ea3914176862300b20e7435089af060e083c3cd89a703d631aa3cdc09b00be268c04b809300ee0d4c3cd82628d430e74176809b00be268c04b809300ee2fdc48e886512d60c544d381db06a6098c12c86a103a608c260bc1cb041526ae1dc878e8137274c04d87b71355302666d83aa95bb15cc2a949ab939e1b244e58add0ea2241c59589ab0f092ed62b985509357274c04d87c51366272c56e8751120e2cac5fb89af0ef60e744d5830118112b764e589d30c46305a04dc9cb13a6026c3428c411769026e4e5805f1346025c04a809b139e1b2456e8c37068610c41c38918986f26cc3ab86c9120e2cac5fb89af0602274c3bd8c099812271c3a486390cde1d0a604c90716b601c44df805f13462b340ed8d1d070e16bc4db8bdd81be0cba56ec9cf0d9201dc03a80791c8a2b744d9839d123324643a84bd5873a3b0c45a4add93a601e403b80751c8a273c02f89a3163e0d344d38add17412c7e04b809500b2015c703843095bb2d7459586c913a625dc77887848137026c4e5492587b22f72061c3470ae6037c408409b93a62b744e986070ee60264049874f120e24345ad8aad0f121b1c317863108a6026c25284ad08e21ad45ea866480bf249458f89cf0d9201c44df805f138e030c551890d0fe6272c4e9807700ea01e461b83870b3e19bc4dd8c091c8a0e741c98e13136530263bc87450c721d0c6048c3f18e226ca61bcb1f139e1b2471780c2963f274c3b9892501862a8c48688e10ff2017c4e38071137e1fcc4e5878d070e2c7c4d9819b081230dc1dc83d9135d30de49289d300e226fc02f89c701862a8c48687f313961d143b988e10ff22c7c4d9819b0f1a0e1c20483d70f5a16fc20682ad163a01dc03a80791c8a319406188e1163a3aac46c8b8300be271c4b48089125a07941f084050acd2c7e4e989250ee61e243c683870d8e017c4e3807700ea01e41e18e4505de244c4d3834f163d24960618aa3121a)) (q (ReplayFast.packedGroup 6 0x1ac435383070efa021400e845308de0f44032806709b21a6c35a81cf0e7a3dd470985cd0a0616341b88211039626ac1c183ad1f210dc6183835f010a00641b8878f1f163e4a1b8c30706e23e227cbcf971429384e00e877d07a23dd4342845308de019434d86b51b62384c2ca83731f3a076c7cd4f9d9b620c1c00c8f8b1f193e3e7c78a669f1b3e345374f758bae1bcc7ba41cf8efa165c2c783730bae073a7cdca6d1f332bf45314f9794da28045318f9583d62bf20e7c30706be00643c78f930e96073c7c54f939b623e341204f9185d61f743904f8f94aa16bc51f4f8d94da28045318d571dee28527c5c08501060cbc0728eb107f909065308999139a299c4ff8a1305de0902562c61f158936c63038db09f1308bc0ec4f879c2e296a7c2c74b0e853e0e2d78a529f03181c57e4e138efa3dfc25c8e129eff1df42ca83730f1d3df61778a909ef72a1c7bcca291eef16bc5164b698e922da27bac58f0a6211bc26c848b0a093dce649856b0a361f6c7398c2b0bf12fc610e8bf097f72fec064418195560ce2057c181015e040a7b8c6a716ed2a9629c8aa49ce30f8c7384f6f840a0d041984f6d8fa61e327b5c21b1ed31bac3304f3f802a3cfa74fc7db1d3d3d9e174869d04c13d961dc8a26816322ec43780b09cb314c418f8e589c7b3c5419744d38aae02e471e445188ba129c26984509e1301a41df8f08963f07dc58f4f638a3617f27b0c6a918e13d7e2b58a729ebb0bfc47b4f5b8e860c0c18280429eb31cfc1964f5784020cc2098c6170d2e19ea096c12d02613d563b98f509ea71a6c33e4f518f6e3ae2038c61700e13d3e1c980eb10ff21fc1b542b18ee61bd41584f4d88be153a7a5c5ed0a9d336e3518cda9e931a8c12d4f47965a2fda12cc2dd04b1336e37b8cda98631bb46184f41873a102279ecf3d1e813d166b4842c9e870b043904e958f123a8c74a4f418316140c1678f3f8026005c47d4f3d8a06062c16780149e771bbc37889c29e731c8c38d829d05d53cd641e88069e5b1bb43e287ae9e4f1ff40234f238c3e187401f4f218ade154a78dc1ff06593c5e16f871e9e2b0c1418188fa9d13147c744874e9e13036c1954f01877226ac19580db15253bf638b870d05490efe1e083bf00d13bc644083149d77180475d85f69ddf15c478a405d8e8e017276fc1f90c913b260fb83289d731e343c48ea38dba0032726c7c50e721ccc72686f50de600541f88f2c9cfb0f641b44e4d8e721ccc79787ab0316174c1f780149c970bdc47b4e378df21eaa6b2ce3707920f2c6b24e378e7238dc370878e9c771c542fd4e378e8203841974e2f87620ebc03440718d2a01c2709c78f1c230ef41dd806894f31abc53c4e07896220126b2c73d00d21b846b24de58f6e32da6d6c32918be0cba6d1cbd1065d36663e78cb69ac31f3c7504d5f941e28fc4fd80c313c9310e1468c429aa30a246f24d4f81a62b726a0cd4113f21a2c52e4d418d0e1a344fd4ce794c21a344ff405780ae339a676c05719d934ee02b8d3a996f015c65b4d1580ae3452006c05700191b8602b86e0961f015c5874cef80ae33ba564c0571591005602b80148027015c009401780ae005a55ec0571579331e02b8cc69527015c549498f80ae263a371c0570dc5259602b89649217015c485495d80ae25724acc05712b1012602b80489583015c560406980ae01a2699c51f15e534b634381ed159a0a3418a4d118d361bbc66dc4810cf9334e02b80590026005c00a80430cf9332e3768749170e19e4240805e99571814343862e99471d042998535065a07dc01f4c9f8ee61dd45284c9b8c0e3b7a645c057002e38da640c0bb062d31fe02b85d70bb2332a638c057040a3b1432484dd19d923863998a72909b015c699402180422fda201c0db068634b211dc6ff04750ea602b80171c750a160c58d1084830874344860503d618cc46c88e1159e2a344268b1d1916199419c833d1056090418a831909de05cc142840302aa203c1d44c6b8e6a1cfc33f8d2f059a08b2633c057002a004c00b88c498830f6440944e7869e1f5c2734c3f803a09da61bc309060e23e2617c6f90f6530ae0b081b092d31ad44b44c25843a087c0f74c138de61ea2603c3f107de39125f4c2f714f52a2e3468a8a9757015c38d851912ca1e425bdc05704ae01225b3c35310212d0e07e807a963f089c12f4b0d853e0df2540cbd3109e09ba538c51b0aee17da4e9c6b10aee128a4e7c2f71405272e50f81eb13dd271e1ec8e489387015c0098b4291d323a451d85a5148d26fe1e8858e810f031404349b78a3e3314396847908ee21dc40949b387e20fd451a8389144926be17780f5018a066c5508c1d0211269e4ff876f13d1268e02b8015002e004c4804991890a262e25484ab09b211ba4c3c04b04c525a60258260926f0b3402cc05700b124b634489868ec30bbc3b049038d9a2a02340c05702ba01a233ec6810cf9238e3948be88ecb009c3b248c1804e2302202c03b08090676046819c91b7255c4c848cf8db23a8a450c43b114118e63448e4a886f1bc464041298c3e3582060c77b19a502663bb8d40812710dc75c40798e8a030203bc057002a004c00b88f280eb015c00a8013002e240a038cbab00ae004c00b80151315017e02b8b6680b30054586405780be270c3538057139e01e403b807500b2) (q (ReplayFast.packedGroup 6 0x3efc7cf49cb943e272c3038632999f154c06c8d95199e393c7b94fbf8252114c34287791f8a1ccc298802d0b9e303c34d86b51f9e1bd43d587c51f7e394a7f4c1eb14253f16607849b092e317c35a84530d0a3f143e28fe91f9e1bd47f6c2e10e413f3e2eb85d91f9d3fae009814498bf173c62f4fc58d361de43428fe90bb23f147f58e529f8b3f1472c4feb88a63efa7f4c7790e2f1c5c4df4e53944a28d41ec8e528e2f163c7278fb683af18840eb801503aa1bd43d5871705a13efe7c18aa38d923534551890d1f7e1d3c5114fe787b228ba7f2c5cd0a093f7e1808fde9fc70fcc2eb80169fc30fcc1fa80170bae1bcc2824fcb83163f2a7efc30704193f765098cbb13d13f261808fc88dc71f343714fdb978e27aa7ecc14d144d3f5e07a89d89edf0efc7b74fd58f761b8a7e9c393071a2812729ca2514ce29ac72989fe9fa30efc1954f43859e3d0a77fc6c91dfd3f3e4d18c7f1f67005c00a80131f653f3630186831b613f2e0418183124616627e4c84d065d3ede2988fb70b253f0e23480689f831df455283ff0b1d3a9e00984fb1ccb1df429c8ea69c6b0efc631c30518c504a635381289c570efc1974d4581aa02da499ce2b1265313e29b853915df240447fc01f0b5e23fa4c9ce35120d1e961788c4e8ed729145138a69142a29b417883f98c1a34ca1bbcaef127d073e04283f6825304a40e785311cca0fe43be8e5902860ffc2c7837707d20fb44c9876a86ef073c1fc877d025239640a183ff06e61e3c1bb8e6508a61e947e183fc8f4b14c43be858f0d0a0fcc7de87a5002e268c46b86070d9218bc551890d0e8618843ab869918fd264e2e68f3e8ed7117c56343ff9246110c03f43f9839e39941fc8775132639621fcc1cf1cca14c46a283f907fe3f047e48f9f0ada1f642a98f8b1cb21cbc3b584971f553f2673283ff010a17824e5c9cb14053f1e29885911f8b3e2c2a943f99a8a0fe27e1c45f00f939960418e649f83073c29880850102248c7db85909f7f243448f874f17ee28ca7dbcf8b1f393dfe1a3832a9a8b073c3bc8e590306264e7c585311f39073e0e783d11a8a3dfc7db879d13263e943e883fc9f73298c3038f969f6f1df43c44d458252073c4c986b11a8a3e7a7d9c8d70e9e3e6e55a8d4c9a8b1df41e88fa508a61a147de80170026268c46b86c91a8a2a8c486874f0d62322a4c9c1cf0efa0f4409483f3058e0b047d8859702860dcc09f807d08a6117403482a503b61ac434d8f9a839f0f447d28129039e3edc7dc83ff07a23e947de89931f6616427dcc3d11f4a0ffc1e88fbd13263ee27dec5d70b1e3eee29b853900fd3ee67ba8591002e004c4d185cf003e16bc75b4fb7839e3edc3bc818307fd264e00b8013132611ba7dbc779039e0f442c8818b07fd3ece3ce8788839f0f440e781291f623ecc2c74fab882a3eaa7c5c0a91f153d3e1778f4e9f67020416082cf010a125c390879d1f663ea42f04fb38f3a0fe27d8c5370a7201f27d5c4130c01073e35881ce863f1ad418f4fa79aa629ba18fcdb11f19073e3bc87751f3d04a60e78e65002a04a418f861b0c823ec218fc129039e0c7c732801507e61df472c83730f1e14c409f830706be0fa416082c708a63e9c5628fab0d663eca7daca2f073a28327d9c24114c628545008a69146e355c177839d12253eae233806903f60a927d3c1290efa0c7c72c83730f1e073c732801507e63e7e2298fa68253073c18f8e65002a11ac0944e658316060c7d941298d620c7c04082cb058e126c7cf81291cca114c7d54f9f8a6200647cf8fa38e6e3e8a094c2cf01020c7c29880190936122c094872f1f3f154c7c58e589ccb1de4040831f0a6200647cf8e58863f073c18f8e650c3619047d880150282062c7d9c9230b213ec618382cb1f5f09d40ec4fad87e60fd400a4e65863e073c00e845308de0f44033848b1cca1ac40c5801507e609d402f83070efa3e9c4d58fad03b21ad41084fad8efa1cf43c783730b2d3e9e35a8685093f29b45378a63093e18ea732c3070efa16442c7814106f21cf4399801500be0b3c1f981d90252076c3588f9a8c77053c500431f803a006418f87370e7a18ec23783d100ca39942c7431f8d4e0c7a5b1ca2314323a444ec431f839e125c245849b003a114c23783d11f4a019418f8067003200540a282cf0b223e9c7d685970e6604a42f08fab0d6e08445b183f89f5b0054167872f0d6200540948fab83b63e6e3428db11f353ea63ed87209f4f00640a28591002a0b04167879d0e410c7e18f8fa58316060c2c8c5910e72165218fc01500be0c7c1638fa38e76076218fc019002a017c0a282c70b2e1d040ec41cf839e0c7c7d0c083010a0ffa7c5c15d028909e60318278863f3e2c29881cf010600643bc831f1f3f05140ae8f9d8936154a0e9c7490d06074c3a14f8b8d4e3e2a316c62d0e9d3e4e3068a3e9f23147c50c4f8b839e0214041801d003211bc1e88065028a3dd41ff4f839f0628f27bac7790bae16521b8c7791ee9073e042877d060e073c18f837906e2186c32086a90d223e221b8c6b106e122de1a188b686e3073c3be831f06e60dc4342878f08a6384e5368a6f0e9e127e55a8d5286e31df418f813f0a62020c00e85d71eea12e4279849b093e1ad41b88c5f8f8617da1b8c06907da06d42a98c5f1b8a39540fd8d3a839f) (ReplayFast.packedGroup 6 0x2fac52e5041897601f281fc0d91a0940f604185d1188940ee36b893494ef15cc53b50398c1e197a53bc53114ed18f65ae8b2b01d618f456a50378a6240d607085569ceb0e4c17883688437086c73a5033875e0a5c1be5031897e3992815c13f07a93f3e7538aa49f7b3f3c7de4c138bae304a814c6f30e41407e1be87350059403e183838505a2050400a500d9fd21aea7f6c5370b26163c09f84bb00d13fa6257858e928b14c42ab89450a9d2a16542807e9fcf17f425085fa9e130d0c7844c8b8026322a7f2c7410709358e1f48d629fbf1b4454a4fcf897a01fa7e2c4bd002d3ebe6348383058e09da7beca6713fe29ac7be8a129f3728cc1ce8a109d373a6c0344f37843a27ca04bc865012d3ac67e4830105263cda71dc3d914490dd63de83749c6f0c043a14d6385c210b21bac7790e8a175c2ec87ab0dea005a094c6b10252110c29b83750b1e1dd43bc84530d0a1a9c70949cf9272273a24bce3b0bf10dd609484430a6e006c1ba84970eea165c41989390f1d125e0948375092e1de46b14aa38e9238da24bceb10b9e175c24b81290a6e110c419801706ea006c2cb8d55029610cc2298685161a118422f869b0d6a36c48189007004e2a8c5128999139a29ac52189ff14b207a40ef85ad17a62a5c17f8d329f2b3f9c50f4eb182520dd46b1c46108a61a147e24375825211741ba43bb940e07ac4f9437582521df422185370b2e04fc1dd81290a6e1df42218597027e358c2e788330bae005c24b869b06e9111e7588efc86eb118422384530d0a36c422f903103b6117437a806904e20b6c39082a50f2e0dd43a14f37909a0df2758cfdf06f9358e09484530d0a118470944f589ea140c3904d278e8a1eb2627cbd913f11c5e3a287bd018104a635886b5025119060cc8b7886e30894168412982521a9c1b8868508a63ee2108ce6114ad04a635a87170422313c353869b06e204a434284970c82303c807813f060e1df42298fcf0dea09d41be8b0d07aa0b6c168872103aa40a2586c6f50f8a3fb2320c717060e08443be81291fe623f43988273161a1902606ca6b181a297a627c2110e2e3f046f08e6511f61c5c10886a71f823784732807d08a61a146078fce8c831c5c3be8211060e1d0c79b8c4f0bae1e5c24b8640989f0c1c3be858f11fa248c13980851f1123f63be858f0b26135447cc13f00d10eee03483bb0f1d1c167c08d430d9223e2341c4ff0a061a0a2c6c3070c3e313c115801487a309cc0ec42118d620dc422986850d4e1a6c1088c0f0d6a36c47cb421182521c5c353869b0a6211bc03383710d6a084424d806509160f4424b851d08a61a146d8870511fa3ac42c648fd9b62401c81888f91a9a236447b900d061e303247ccfe913fd16363a0873d0b1a0f543ed901f0c811c1635a853908a61a1447e88f911ae3e54466458d9d621d0439e877d06fe349c2c68c4f0bee1c147f243718d62126c1b84aef86020eb445b4abb8d9228ba479c46d1f910dc638b877d13560dc429881290d0a154c07080d911e61a44180877d08a6119c426806906fa31a41398271028223f4480807f1f6523ce1b885310aa6036407087170efa26ac09484530d0a11ac2338301109a01a41be827311fa235c48088f31f361fca1b8c49b0d621a6c35387170d0a1ad41b8877d1356114c24f4641802a313c6b182bf0e410dc635381290e2e190434284530efa26ac7328faf15de36c424b830106e23cdc55d858f2062076c815873103ad40c68038afd205f2904816ca6b0b5e295a815c0150dea0c0462782bf0e4240a63cb8742a00f3e0c5304faf88a61c5c3be89ab0d4e1ad424b868518be127a758c1410ba21642627cfaf00292d6618083ad1d622d6255dc77d0e66313c01685d70b1a2aec803464186021df426a83d1109a19041be8c691f92050c340827307fd177e04285de9ca314c46238e511cb1409e52e89fb146225ac50747178d621c5a7fdcffb14cd3c2e3a287790f7e3c2a715ce351c560c0c47e5025843a3362811cfd32017402c50147178d4e1c5a810c17314fd407e2e685f6a03b15bc6ca501b871a347280cca25143a16bc50c50158ba240542c850178be610b280ac1790bf9404e06e8f20a0233ddc51a500f8ef2164c2cb85d7124505c60b88132a01b391c5034f378bb2020c3bc8129005a1ccc4918f36a0170e7450b4e198fda3862804caed127534e60af8d38a00f0054802ceb7134616bc00f492f82ca24ba6c7cd8f13792d8e5b18a02a0073cd40f7500182ae18b27ffc0f908093ff61ec8a289ff716bc52a4ff9862e28327fbc1f503b13fd67998125069a06d27f9c7b31f7e163a7f8c20106513fbe0758a0a9f7f13f44914f85834e300a727c39306d9311e2c78ff10b2d273e7c5832e93270bbc4e7471788a61a147df87170a3a1ce4298846f07a2131434d86b51b62384c48587890f1e1f3c1c389930b2216fc4e8899d14c6289c5368a5b14d22804522863b1f32241c48288930b622e0c17f8fef0ec9264e09589928e2f393c38b849b1fe611bc3ba83d10b2e01946aa869b188e02cc7df8f849fe71dd472c8e731fe306147c54fef88ee15824c9ca63144e29b451b863b05ee0f644c947178eea1c5a7e2c69b0d6a36c45318a2714de3e9c6ab8a6914020bdc46c821d16662b3c5468f9f92f619927b9c1af180530366068d4c9c9f)))) (q (q (ReplayFast.packedGroup 6 0x125e28f8e851f063fec2d79019137a125a0cfc3f51f5a005c009801e82d705ac0cf44e5988e3412267c5730a9d127e2988adc8873181453e431f897212ec242425996561e141878954847b2cac3c285b911260e7c40381bf047320f40f741df844a0962049c6b50126242c3538a6d063e024c21c8a5b14021dd42df8a6314d218144ce89d10d0a28dc3a88907121a2414487891116b62ab45c18b5511aa1fe462981df0a7a14c42ab907d0a9e02e41c3857313d6066c4a08c01099617a4087810902e60ab411e82390c6619845ab84e5113211620efc6a714c629a43028a6d140228dc342809308721d444838b5b18a62d743ba8a45093e289c7ec896b20fa0e1c0068c2303be1b7428b84af09bd127e3538a6d012610e452d8a450b6229a424f8a6d14c628043028a151dee1a147cb84cf0ea2241c5ae8b5b12c627444818dcf100d127e049877520f510e6500877514c61a143aa89070872263c51b4439a09e28543e78b5d12d632dc51340938d6a29bc3538a6314d218145368685140210e4513849f1f0e14f4049449f94c629a43028685093e1d544838b5b18a637da24fca69133a258c4e8849f148910e63538a0114de298c534860514da10e42a88f8d14b610041af8a6314d2258c4e8830d0fe6241c5ad86391aae16d468e85b3074d154621c86a714de0c7c53685cd0ba21f6c28d8f3f05c2355c5008a6314d21a142a88a1515f6316a2a8c5cd0ba23cfc1f48a6314d2181434283ad0bde1d44238890d155a309a21cc6a7140229bc18f85bf14c629a43028a6d12c627443428a3720ba18ec4698907121a2d6c5ae8aad18a618e421c8a5b1c2e14c427189eb14ee15cc50a839d03d60c7405c855089c7066c2d985b50bd21f94455850909ca138a21cca6d14c618ec4828b83120e29bc6fb8a010b7e1a145228de31bf6158423b8a630c0a2d6c22b899d12c627446ab85b91126028c3b143bd8fa21e4421881a915250c7e18f890b07790c7e35a8f5d102e14f418f8a2714de1a9c5318a690c0a29b43428a0101271fcc4838b5b0c72296c53785b511da29b44b189d11aae384c68e85b3100e226c04984590d8610e41b288929f3315cc6ca4f5d902e411c1de4817863e289c53786a70d6a29145318a6914da26744b189d10d0a280424fc755120e2d6c31c84978c0a2d6c22b85b917a63ee46a644759baa3d7454b43dd8dd62a0218fc3dd0d4e0c7a1eec35f14de0ef420086a714c629a43028a6d12c62744342830d07ba355c24b8a5b0fe634744838a7d16b60a247d384cd0b6a0e9a1eec3bd061a0d7c53784010d4e298c534860514da258c4e88685148a355c5d08b5b1656115c3188c11051216e41d343bd8d4e298c83f83bd144e0e1c53683dd142a37a435a8a0087bb127c83f83bd070e28dc5368685209e003452d86dd02520f7468280df13d61d3c0cd89110ff23b4c20443dda0fe127c00686a714d20ef436e81290eea1e2438a84df095e1314827830d144e0e1c51b8a6d03bf296c3428a450e9e24443fc890d155a241c5848a630c0a26744b189d10d6a28041478f6b0b6237645e9880710423ee47cc81df1baa151c44982ff0eca032440b819b08ea10241ee8a7e9f73115429f889305fe0bf454b43bda0fe127c3538fb9093e41fc1de8775154a384436e8129077225127dcc3b91f72366452d507f893e1dd483ec78d0e1a1e3a7dcca150d0a298c5368751120e2d6c4818b5d12c627445228c230b62201c35a8dcf942a298c4ce896314023ee40f584550a8a373c18c82f50fcd41ee4d5870d196d41e613981fb1df9351e18383d0893f417448e8a6f146e1a9c531849f1a8e289a477c36906da0f74099449f8d4e417448e8a6f1aae1e140ac8a37073e2a1c50a877d06be23bc5318a690c0a29b44b189d10d0a127c298858f092e12bc52d8ac30d8629f42d986eb20ef06f4540449f94de0d7c4b189d10d0a160452285b717a6213c45186b514c618145368a010c76127c4868aad1ed5127e53785b71aae298c3028a6d0c76127c48384550a7e365c53e81bf04de1af436186e9096d41763538a6314da2d3435a863a8e1f1c3c82e8a929be7062c6f95059a0b20dfa163c2c706fd41d617888f68e0f1c1c17082e7191601a425c85049123163c4488594a0e709c41be50718eea415e3c687891526331c0af8e591a0917be342842d0bde06bc024875520ae12921e2c6df078a1e42837c51b1fce17dc0bc857903613ade00b8eb69ba72d6c5ae8dd2a0db0064072506b8a321c82834c389080d419e50e82f11415419618885469163240c4588eb4a0c70ed410083010651418603f84bea0bf1f6c590505d82c617f261cc0550fca22b453f85091871416e5ab8458a0b30fa41f58c8aa0af2ad462950558a6240dc0708f9ca0a70234047840a8cbf004c1d444e389c6197a828c51709bd3c46006878e8d971b2c521480392221fe41d08f108da72d6c36984cd195500e601d80390cc90b5e16b88029bef14c42b5854e98a71a142298c530251333e3f28c091bee29fa60bc293182d125e298856b199e125a807c77d201d115e22b86d30c5d413e3ba8e958f9e3a52826cb5b16563152667cccf0a9d412e3e78790a09305e40ad81b0a08f1f6c649504596b62cac4818d4d193630442668159061e255471f504383d6326a7f4c8ed1fd22b0a5f5ca0f1462) (q (ReplayFast.packedGroup 6 0x2cac5aa8c5314ee0d746828c5501720e5a252c015002e235a0ebc093032e2e7c14786b509c6075c6d8868515f2129453044e39bca024a252c751120e2d745848b5b15f21c144af8999139a290c50989ff0d961d7a0ebc09303ae173c04981d70b7e1a1435a8751121e23544828b83151a24345568907032e1de482b853d094a2a0453044a58d0a14f43a8890703ae16fc48788d5121a2ab459585311b622fac2528953138228bc5298a0d150e1b1c368812909c6133c4f144a58ea2243c46a89051706129448341d78d0a1ad404981970ef2415c729828e832f0a3c1af8db101261de434285810f6e1f0c0cb85bf0f3a260c186830103ae1d3c483890d120a243c4888b5b165623b45568b8311aa1fe46c786b50ec6257c4cc8a6714c228d45218a590d9627fc2d8851f1bf63dac5738da10fca40846674763a00e111e6a68c110d92326c01484cd070e0564144837d17a6099445186bd0f461b0a0ebc30101261e5c3ce85d90bae1c3409487150ef214c43a181d7089e005c26f86b50ec6213413884469307024c0cb85bf0f6e1f0c6d8868513061d3c483890f16b62c245ae88d51b1e1ad457c895f133229845218a130d9627fc3af870495f31d3c4838b2b16b6391c7c149838126065c2df87b70f8636c4342853d18da241c4868905121e2ab45468b8311aa1ad44c18a8198b612965958b5b17d635346088af9099a05645958c1116b6326c1448d4d1b1e201c44d905a832f024c3db87c3051e36c45408ecd18da401c04987c312221fe44868aad1096241c5ad86b50f6e1a14252895f133227345338a351486296436589ff043a19940cb84771a66238c2d88806894b2cac5ad83010d6a024c38681290e2a1f0c3bc86851a9a304464d8029099a0e1c0ed8aa5056a1ccc29b8c55065e00b447f835d0232046c83c8fad01b6129403484f909bd0ad65958c1116b61a1464d828902b20e1c36488ed06be1de47f4858f095e1b0c13281bd056a09bc80f885507ae202c82989b09d9b0c0435a870d02521f0c3db868518da29dc483890f06ba2d6c5958b551a0a02e41cb8c5513952a0635a8093051e1edc3e186851ca6401c049828f0f6e1ad43428e530ea2241c5958b5b0f860d7c3bc8a810e6600b41eb8f7d1c8f1b2464d8f7b1c8e0eea729c751120a2a344868aad120e0d7c6d887790a622a044c1ca5d13f22834177898295031d444828a8d121a2ab44838c5b0b1e12bc3a8890711da2cac5ad8db11a9a2fac60886c919363fa45408029099a056436182890dd626a483b4c5b94ce284c4ff82ef125930e6332833711ed2a064818beb1a9a30443648ac319362be426683a5073a1b0c37581e513622a024e5ca2f14a637dc4f14397946a29646fb89e8851f024c14783971396173c37e49cb81260a3c1cb86b51ca616fc342874f120a2a344838b5d0ef2415c6d88c3918b61d3c48788d51b1e241c5ae8b0916b6287c49f8979143227bc50189cb18461d7e2a2875e98b7409c76682f118b634cc51e4ecd93da40945024c5b85e234cc62d4e5381260a3c37e839698b727cc4b58a289873303c751907c9803020c04286f307ee1eba37ec6fd0e662c3a37ecca10dfa303a1cbc28f01260e5c5cfc51b0b9e1de47f38c5f0af22e7c399859302b641ba5cfc77918263b34032815b18890e5e34283971ca61d3a1cbc397180118e629587e2872f1a143a886b5173e16fc04985310a7a36c43bc86850b02241c486890f16b62cac4768aad11aa316c7cc8d8f0c7214c43428c53072e155c2578c46973f024c14786850ea21ad46d88907120a2d6c4768a8d173e29744fc8a2f204a287a5cfc7790a62163c2578bc518a6155c7c581830f5e1b9c561428f9b62024c34287b70f862e7c2df8c390e9e241c4868905121e2d6c5958b8311aa373c6c7895f1332299c5308a35144a2964521851f0d9616c447b85610d6a0bf417f847713fe1f9c14788069873024c3db8c6d120e2cac60085310a7a024c5cf85bf0e1a04a43e18db10ef21a142c08c5b1a0a1ad453b8c470e9e12bc483890d121e2d6c4768aad11aa363c1cb863992a629745178a1f14a6278c5fb86d109c50e5e6c786390d92353464d8c1115862fdc5f686c3099a0a241cb8a31145a25f44ed826b0dd230e231cc93f1442285c50e89ef13b218e42714c5b9b621a1435a8751120e24145ae8b8318b6254c4e0898d13f228bc50f8a53141a0e3c1c48bd70b6a16cc178831703ba2f4c4498e2d1795316e62d8b5b1a9a00a450189ad2089392e28f8e4a973f024c3db87c3173e31b4729c907165630046e7d0191f061b245fb8f78973f2e7c04987b70e1a04a43bc8685206e2f14636903f1a0a241c482814501be2d6c5958a8d030600b435a873506ba394c6e78c5514ba384e4fc9025145d37de0cd8c789b9f315450f4c018d6a394a5cfc0930f6e1c3409487c318da241c5958b5d18022e7c80c8f8318b71b2444c4c018a623004613ca35144a284c269c38905e2134a600cd050172300444c900b0f0930064c987830d923fe25cfca61146a2894509896b0d6a27fa5abc5cf15f706b42fe48ab9156268a56ec531125e3e746824955869a10ba455cc671c8a2e7c07548999fa61e1209cc5310ef2164c09c8fb7102d128658684a10a9d205e29887790b263e2c2ab4763a0aa01a22f7c735065515461f885d90f5d) (ReplayFast.packedGroup 6 0x2a1c48e8ec303ad00b60cb8a6b022a297c5328093005a1f141f682b4805b065c0498779022a29ac5328a5f0c0a27243428581027200b439a82b50e1a1f0c0948a5706f2209c7308253832e295c519825305de284453b8d0512a2279a1bccb5b165623b42234253832e295c5198a650d0a0eec6828a7701721ad44f389fd033603d410e8f1918f104e60cb80930ef2045453583f307ea322c379813918263cbc398873504a629042d78b9f14ad094e04983f307ea322c3bc837905de28445528bc50b1e3ef409f8373097201a40fd83291b5a094c1e8437981260fcc1fa8c8b0ef21a145528bc50b1e3ef409f837306f212e403483bb03f63e241e8825306510eee5358a5f0d9228447cd8c0d132e114c75441398126065c53587c314ae3984386812901261e6438a8197022a0fcc1fa8c8b0ef229ac52f8a650a6204e417682ef142240dc3a183bb0c42104c03484b90b1d104e1da90788777113c2258fe082731de41f983f5191614c43648aa5178a163c7de813f06e60de425c80691dfa41e40fa8a111f36244c4fe4115822a242c0cb8093022a1edc3bc90571482288c5328a5f0c0a27244ca895b146604e41dd85bf07b2103e17b89b687771de43db90571482147c2098db511c904e60cb8093022a1edc3bc90571482288c5328a5f0c0a27244ca895b07ae0bdc09c85bf136d04e604987b70df904560cb8a6514be1814049868514d60eec3e281151482147c09c82b50b9e084215ac779005a1ccc15a41398f8a288c535877907e20fbc6458c7f05ee1bcc609883511ee3cbc39a891d11b21b2464d80eb03b628442c98f8b081d04560cb809307761f145358a5f14ca14c409c82b50b9e065c51180930ef20eec5328a5f14d61f142988139056a31fc37a82f70f561cd42df86050d0a1b2408a886f11ca1ad44fe821d0d961994508848b070e22dc05889e68917299410e8a6b14be1814608891d12f620d208ac19714be024c63f8a650c0a2d6c5958c5318220e1c08a42b58c0a104c27188e482731ad40cb8a6b14be0eec04983f107de1f1463f81390d92288c53286050d0a27f410e86cb14221414238848b0cca0ad447245059916144404987790f8a304c39887350de631fc28287071f8a12e439086e512ba0a847c48e3500fd1b2e17b83931225125e3e1875e88271a143d786e70cc208740eb43bb832e29ac52f8a2314660e34608891d10e2299435a902513f9075e35a89fc832f024c6d881970ec6024c0cb8db10d0a125c2e7890b03ae0fb435a874f120e2434556881683af024c0cb849703ae36c4342874f0a361ad43e285cf0d0a241c4868b5b165623b455688170776299c51287a313fd0eee1f88b570ef2173c3428c9b1822076c1c38fe71122104c2578ac30dce1ea439a8329132634cc1dd4497832e242c0cb8093092e0fb40eb86850e9e243c46a890517062434556890711da2cac5ad8db10ef2160435a88170b7e363c3658447193635341768301077614fc47b48178f8a1de4342802d0e66138c533881713fd125e0cb890b03ae1a143a789051b62125c455ca251c96290a24bc6850e9e241c595890517062d6c3648c9b18222fb480c8289092e28fc35a87a313e5075e04981971b62075c3b1ca5d1382254c3e286850e9e241c4868905155a2a345c188ab143e0fb435a89f911ea16fc3b148f58f5e1b9c62748ab8d0a1d3c35a89f90f472414546890d155a241c10e82f712fd075e04981970f8a1d7c3428ba1032e024c0eb83ed0d6a1de43e290570a6236c43428b5b18a61e8c53389ff0e9e243455688170bae17644d184a1022a1b1c1d68ef71425205e5ed87ae8f472cac5ad809307da0d7c29887c508021a143648c9b1a9a30445f684cd02b20e1c14484e30bae176408a8ea7002e00541d4889703d60e9a271c7791fd21b9c3d741d78d0a2e840498779032e1f1482b86b50d0a138c5338a2513fe1d3c4868905155a2a340eb44e381261de40cb87c520ae36c45ad8c5316561ad434286c918220ad41c385d70bb204546338077002622ac00b8015075229dc3ab8f2b11e9045604987c507de0b8456e8429085a35a408a8d04856b14c43bc8fe90dce0a3e2a8881683af0bdc49641978126075c0cb8b9e847b13341448159074e38fc29f823c83af024c3bc828f03ae41ec27183011b621a143a78907121a24144878b5b165623b45568b8311aa1ad415a90070b7e363c3d18d8f0d97257c4cc8a67148629644ff86cb0a3e37ec2d88f6b1b422b9c07d88048f4717642eb87790b02111c1f98fe31f5a3f3c47f42b58d6a138c049819703ae0c341478db11bca401c04986850e9e24443fc890706be0ad43a789110ff224145c1890d155a241c5ad895f133227345338a35148629644ff86cb0a3e3dac6d08bd915ce1b9c3d783d71e26333a15ac77916b61a146a68029099a0ad455287330a6e304c0168fad11fd138e0cb809309c61d7e2e78c9289c7024c3bc819720ae0a3c0eb83011b621a143af85bf0d6a1d3c483890d120a243c5568a8d170623546c784e312a629744fc8763843a3dac332897b1b2e158c382c2f905f61c123afc0930ef2065c82b828f03ae0c046d886850d6a1d3c2718907121a24144a989c114ba27e45568a8d1ed608745ec86650dce25ec3d78d9707ae0be417d833f0e0b03ec20244e38d0a1d3c483890f16b6))) (q (ReplayFast.packedGroup 6 0x2f4c42d8a9716f211dc2f38560820b08dc04d8a41147e28ec5038f930ea60bc44838893148a28a43a9890716ba0bc41c48317120a2a344c089470eea1edc43c81050c8222ce6c88a3c8c8314ac3a9890716ba2f5c48887f916b60e241788de91a5a07945b3881d10b219040654237846e4064082809b1166345c1fcca5714aa419c1fc4d1799020bc468b85af07f2299a68bc5af14d522ce5208a43147e251c4da8a3b1452281c3a98f07071a0bc448386cf0da22d746cb85b5062e14ac6cf42378136406411b8d1714ae29645168a0b20ce22cc4f04d179b86345c2d78a349a2f345c640c5af142508de5208a43128e26d44c08a3b1452281c4ee8f930ea63c1c1c6894103360bc448389110d9e1b441ed8b5d11261fe42da8c810a5210343f28e1d046d345e1788d169b8716bc4f44db59a6628ca68bc5af07123a445354ce39a66284243cca29183627722caca2713d628dc6f182f7020e306a0b4c9eb142a21e451b409b8136242c57c87c90eea05a4619878919c616545494cbd8f92150a279c4950e4905a604d8af90f9205a42798a2716f72e540a644f381361f2454085430f921dd43c48b0f0f1a2a4c36e87330a6e057c3b4846f0b2231145d884f909e62dec2534b15947628a450389dd1cba2d3c65d4169813632f43da87751a4e0b3c48583f702d205f411d8c0e90fb0c5c83a886082d3026c4858af915021d143da8767197a1dd469382cf07ae1d342c083f702d22c3c28e857d132636446d887591432287450b8a03135e27623acc75913b628140838cba8eb33b5c3ac8d21162a0e2468b89e1134225fc83a88351116218443e85ad1e26386c70c87a4826720b40994d1787120c2a68ac117040a098c12f82dd04612f2e26b864496cf14ac5e5411783fe3452073c20518e219242308f1481372a04073809b068a045c598c7450f821da204dc0e714e2026c0738a6f0fae1d143bc8d271826111a08dc57d16cd026e0738db5144e2a0408d80e71b6a2cc42be809a966305343eb8b3105d20d3c68b87310e66163c2c98bb11992248c218864502be2af26dac7d70e8a1de469383bb18260fc46b4c017002a004c47f422f8af608ba6afc57b06961dc2073cc4101cd08be1a9877081cf039c5378d5f01ce046c3bc8abf0dea1bcc11789a29abf039c53780e7146a296454087791426290c67087bd1a4e0f5c4d7857d13d1039e0738f8698c316bc4f04c5b869639ba62ac1cf0f65314e1ec89da879f0d4c73742799ffa314a073ca8119c215f43bc87bd1a4e1d1408d8a810ed22afc37a83f702fa060c073822f8ef21ef4693874515022afc37a8c3b045e0f3c39e87410a7214dc03d81ff12b209e40ec43cf8306164a073c3cf06aa164c39e85390a6e039c03d81f902ce2562629ca3b145227747248c4f969e306a538c7d914e131062bb84e2981b1d143df8ee6934f1f642bd8dc2923f366c43743a99b62224a08dc11b0752138e3ea8e98875315dc08dcbf30ef21d1454087bd157e349c60986f50ed2046c1a2834f088e0fc460384e30026005c633801510c20ea44bb88d682372fcc3bc87bd1a4e1d141eb8db1023628945338a43146a147c17b872d10ee2a8481289a682372fcc3bc87bd1a4e1d1455f8a810ed20f5c373891f0692046a473c2f7020e409208dcf8f1b62373c48e891710e2239c08d851f11ee0bdc4f78bd90d12287a48fcbf30ef21ef46938abf0dea1b9c6d88dcf0ef224744c983f7123e20d40c184af0a3a166248fc91d123e20d4478851f158628f202dc2f100b52fce5a28a5a97b716bc5374bc590c215f45cfcbc713c12d1670b8a6e822f1f5c5408ae5068a1ccc39787710b26163c5cf8b45022d2e7e07285ef168b0efc26b851709721c6c39282c30df50396054815d01c9045e2f781171f16060c2154ad18d12326a448c6050d122b421b7c51f05ee0dba2cac15f02c631142ca84f30bf9136e61987751c12259455c84db202a224257cc7750f923ae256ecea30f192b460f580c515a12a6614c829b065d129600984a495031ac40164983839201024bfc0f9017e2a624aec87d06d524b61f783f1191521fe17b838d17ee0f6443f491393f618344f989ed0a3e41d247ac2f71a6523665188df71abd205e50e8a171bee27620e7c083039d1e663dc87639e5e2c3a3afce031c091c562668b448e0f28343028a0e8dfb0f6403a46cb8f8e3182310c60f0c221f8c2028e430ac114163a788ab1209138e16783f118ce01dc00b80150026007c46b82f70a3e181447b44a185ee3102245c17d030e049a225c3411fa1111e1f783f11345104e1718426805b1a9c01643d1a04a29921ddc6f507de1eba15ac7790dae2fca129c779154a01ea0ebc5930bfa065e0bc815b1fd504e625c80688237286479b8d82822b39141c98c6681272f1468281831f1500b604981151bca04540cb809314d600b42e78c7f07e604e43e282e104222b7408d83ad15de3d1208dc197012600b463f813905c21f1453585cf022a1de41f980c10e6a084456e873303ae40cc37284dd09ae34142a78e6501c6045c08d842e83af024c08a802d032e31fc09c87c5018229ac2e782110e6604a42504139832e024c08a802d18fe0fcc2e78a6b14ca297c30289c90ef21a142c0813906020de4413821104a604a426e86e5109a41ca09cca3314d6297c36486851422) (q (ReplayFast.packedGroup 6 0x2e663be8b989a4f0bec3f342538bb2094a62dc0b718b60402671c063040e2562640c84d0efa01a409f8db498c31b6462e4c3b8a2e129a356c6ad069231c260acecb04ed2e7e23b9038973317645bdc3f50f592cd61778bc695d730cc6718e10924306542f44087810e24846fd419f87e6067a47fc74d042223fc56ec7c9196d23fe47f8a6f1f0e23fe3a682110efa1d1438b87bd182623fc2ec8adc91ff1ef438b8d2707ea23fc4d14add9ad2268a47fc7bd0e2e349c7d683f50026005c47f49b78aee1aac3b8459581f63ffa04dc09b0b2a173460a45958b2a280c04d85cd0d6226be3ea85770a361dc402b8d7090c715dc5cc45958136173c53488630c1a26bc04d85cf0a3e1f5451b859505ee357c44986b310de380a4d7c09b0b9e2912431c09b0b9e28521a8c7c50ef20d446098c7f125a26ba1a8c7790f8a1eb4609892c84230d441088a6c8eeb081408b86e284230d440828a1104220dd453546e384c6097c15f8230881f066c60d8c1d18f10dd63bc8f5086df2b74607421184220d46082835106de1b8c7c78351020a18341b7c36f15f240642078af9013616fc28f837518163bec4f44375813616fc77d8374881f103c522455d8aba1992207c3450d622cc21b7c09b14060dbc0a686b310c50dbe3bc85d70bb22dec7224351820a0d445078a3f15f23fea1a8c60d020a0dbc5348a3f14aa28c4510809b0b7e1d1428f8a0f163216bc4f28a670f6a0d421b7c10506de280c57c901886df04143ba836f17e62be450a4375966a31821b7c09b0b7e1d143bc85d70bb20dbc57c893b135225d47228b1507ae264c4db436f927e026c3de8745187616fc5cf86b106de28d44ff89e90a3e2bac812436f8ef2175c2ec87bd0e8a16fc1b78b1506ea004c00a86fd112e00cc444840e86df1e9c1fb82c106de1b1c38e436f86de26565fb8f76927f32045054775820a281c522877515f2290a3bacb9f04f104163ac81050eea173c53647758eb229943068759148224fc3ac8a41144604145328a3305e226544e4895b0b7e0f644db4759820a1d6470b87749c3315dc3558ba29c2f173c3068a68922f15dc3ea86b10ee2146c3b087250c8e005414c825504111dd608287590b9e289c3ac891712161dd25d1cba30ecd382e1aa87709c07409450047758f961dd43c6830d0f120a8c1e68163197b15dc7504917820a1d642e885cd0b9e245c60acefb0d622f162bb851b09ce01246b84917922e29125d1c0790ee1245e28f82f1061a29bc47b891711323cfc36387618faa1ac428d8ba28eb31d643b0860d1f1d218e3eb834f05d230542f0818b10c51b8e3718db08ec332f46d84759820a1d6448590191df6242c2df8bc5148a2f6c4f08a5907261d825e2c5bf0ef2175c2ec8b7b176e2cd44894b7b8e8a0fbc58a49138026005c4894b158f7a26be37a87aa9227005400f4759820a244c3ac8a19143a285c5138a250e8a175c2ec8c6705620f5c4d78b9f13b11d66489830d0eb205342ca8a6f0f922e523acc105162a2e7c2df875913b62cd628f8c0a8eb3147c1c482f10b021d6483a8b348eb30e24178830d20ea222c4308df9178e314c3ac4b159226290c5e28b150f920c345bd4bc5973e2c523b7c7c90edd2e7e358857d19c12c561868ffd1629244e3c0891320312cd64308b9e92273e1c3a287bd12261a946708b35061a3f4c178851f11ee16bc5e24b35966a09e2489c2f10f02373c48e891710ca21c441a851f0f7a0c345148a3d12d6244c5ca8878820b026c532860d0209136e77c865b0ac9041670181050136288c70b87d309b6382a70bc2f114d60e4c520851f11ee21843ed8f31178e279a701c09b14ca18347014ba78af2146c5d34e03813628cc04d8a231482041453683890a3e0bc447b8861178e279c62fc51b0af2317a082c09b148224fc0824b758a2e2dd2082c30d0209096601382588c431c9c31048bf8c2222fa6cfc04b1c050c2e177830a8e1f1c3438744038eee367a1e0c3c1080538263be8fec977f1f4c7b68bbf12c9060619d80fb01f20602667d053199d1e8e34587a29c0715cc7fa4dc38d1a2f52678cbed19e1246e5f6891a9b6b0c047d741d38c3e074a6cfc3011e01100e0318402950b3eec5424d4f80ce3ac2635c01d18d52eae3ed8baa99971a6c6654b578f8e2d5a365c5d50d95304e3bc8c129a5b1de47de4d1785e2393a672cea7197130c63a48c30985f14d46a744458c2e11124e9c749185d24c628d89d28837106c49843c58fa20f121ddc7c507751e662e7879899c71dd45df4c4d8eea40ea371c7750dc530fe1818f1a9357021461f479f8eee26aa263c4c70f3d30de3a48c4c919f185c46747a78f4e3cf25a5c301186d261e0bc8ce492f303ec6fd493f94ae16bc4858a6a90b70d344c34237811a023c2064105846e1dd404d8105127e26b45108a23143225e450e8f91142e280c3a98907121a24145ad8b5d155a2a345c18a270f6e264c5a58be30ed6364450f476b8c1a1a1c2d68d2d15ce2f4c40783f98dd608845b74105846e026c08283f901361dac5188a0505e218346da476b81361dac507860d1326338a3b5c85b01360bc4699876b056a36c242dc09b14da026c3ba87b714ca183450882f10a3e224c45d907510c2222c4e4899512b6216c6c88a5e90b716b41788389062e02fc5a58cbf0a3e25ac0f681e51bb2) (ReplayFast.packedGroup 6 0x1c7c1ab84991b89016e2ec85d70b7e3f4477785310ef2016c63f8f8b1d6e268c00a80431efa038c25286a7094e145c25f8597128a057468240e3802a3df40218e450c0e1b2477b88cd0d6a129c2838753121e347446a8387022a0e742f48075031e1f141748bc880b7175c298877900b61a9c7588a7316ee19246308e4b0ae61b1c55e8d051caa2dfc2cb84bf003a082416f892f0f8a0fbc071492f8a62341405c8eef1fa224bc4c98fa7184e1d4c68e890f1fa62d5440b492f85be395405c8eef1fa214c43bc83f31fde0e041ac82ed058a38a47d344d39b3e0d5c091444f942229ac7da8f9b05de265a224cb811f5d016e2eb85bf1fa23bbc29887790a9e25148138d050ae602e45bf815d0b2e12fc00e844f08922a74654805b0f8a0b841f7892e80b7134c5088a2314d63ed402d44d3a062134c3438f78953b1de42988597095e341405c854f0ae61bd47778fd107e60b1c7bb8a9d05da1cd413282c50f8a3f3482b8fb51f4d415e3a98907121e2d744768b551f5e0e5c36486c298c70a8c1508c62a0ab012c6b850159dce2832589c9e91626284a76fc35904b510f63578ede832714c42a78d050ae602e45db87f10ace31e4295843d12f611e40c98aaa89a7134c31cca57144628cc20789e689a740c43a7890f11aa363c5aa890517062a344868aad120e2d744c990091396205c3028039202a134c32589db0ace11e465d87f108ee18e47384fcb809608b220ac7490ef2163c7f98fbf12463f2c1fb87a91f6e0efc20a830506553de67bc8a2ea09f1a5430b8e4aa08f1de42674b9d869a2e72805c065097601ec0a244cf8a62133c805504587e641ca770c7791c123b82680c827165623b435e82651a020df281dc617011140e61b18aa0a063283c51884d3144140ae3a987f783361fdc4874e298ea6243c5aa890716ba1abc12d826103b6011418c8e2913ad3dde2718f76a03f21347d64f778a62153c68285731caa3dda5e0c749203e2f027a0c6071e8241d27cac60714c11e6e301879b1b613b9e7ca8ee691332cac44c4ca98e9232a2813c06508ce2512810c089203f187430f807c976b034c5da50159416275c6fb8a0491b3236452a500f88f210fa805c5310b263954682417182e20db27ffc3e115553fe610386db0c993ef6172820104c5383e51a8a13144a0f647de8e0f0ea50f7660886c915861b0c0ac83dc9af300546bc80749feb24143f94cab81be0cc255ac7f3156a32aa7f7c5d70ef204fc0b28597058e3e2c25f4fad860e005413a8fad06f93fb61a38c709fd729845098ef713fd3f9e43f8a329fcb0b8c213824b05493f8e3e28f6a9fc304a472c88af0289226644c8a17143e27bc6e18a029fa31edc8384fcf9fde28727deca250f4a28d2541c61d1506005a7dcc7790b1e32e47dbc74911fe187c6964fb594be1b245354faf94c23ed47fc4fa794d628447cd89969f3b08a40984d79934639141ce8d789f2f11fc2514f8d845219f262ac6f718a902c650b8a3513b602c444c4f7b9ef637127c5c5d70bb2005a7c4c0b90aa53b065ad8ec09efb004c00b803c9ef706d40b085529e8307945b346fd8dfa319a45ec531188e154a058c91d165622f40588566969f03d45a74c4f989e271a5a7c33b169e3d02724caa1169e39227bcca5313c6103c50f4f7796fe0e027b6c7790bae2da27b5c3ef1545038e49780e29e171a647ae4edd8f961d9a622c8ff0892245a38bc7bf0e8e1df46358717010617641fa814117323b7478587b5154a094c183837f188a0edc7a281b684a705042ec877d04a614dc2c9471798d61efc3a386990f7a1c5c6098f5d8dda334a7a2c34b1ccd3cf637c807d08fe34ba795c3f313a53c6e62090309ca71a643a38e529e332f0c00a4f1589fe140c33c4c15982a0e12780c2c3057e19ea2f5c5eb0be21d9a765c2c5059219ea635c7bf0e8e3b2c6354efd941a3b9e65d89e29daf285465d89ea9d9b1a7c3df4ecb8d32394e3ea8ee68ceb19d438f4d078efa1352635cadd17e531166228c4180ca341a560c91700be2b0433d41b781fe06dc0c64bcb8082010c33f4a8389062a0a5e2c085010614dc7e2858e97030bbc5064a7188fe31aa48bc67f126e19e247fc4fd09f219e226ac591188a13545e547bf813623fc3acc7450f7e3ba2117c7d50d6608ba12bc3070efa403c1be8385053640aa04dc8ff0e9a095c3ac809a84af23fc12b8efb0d622f142e68a7089c71df45c0425791fe15dc3ea86b10a36245c12b89af0b9a138a48bce530ba205f42ff425791fe15dc35887d50ece1cd439887711b32146c3be8917188217342e88d711d961ac412b8f3f0e461c9416488af1ad20df248bc7d50efa31042e685d1122e2af409f8cbd02c60dfa729c8691ca60ff2765ce0b023a32f2761c6470c8a07fc103846919013ac630c861b00f93aa630c861b00fd2a1666a8a8508c201fa5c0c30917013a9e28985cd1d471c8c20b85fc9d4309941684e998542083a737c77d1c123f942c94caf8e6632ba730c0791429394e16087229c1332e413a82711c1201f2727ce4b0c8a135c0344e4b8c920a84322480592a626344e088049c8f08c413040958c360252163c2c7070538d6392871b05860baa70bc6190c36007a0b4ca271da629140b48a5a9c07287451d8a2d13c2282c1c48bc69ad30a8c1ea4d319a62305a6afc90b17e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c43bc80b300b604a4049846b08ce04aa049c05b02521f143bc80af14ee40dc77780b30a62163c2c98cc9036a0a3c04986ed044a0efc74d42258a2e135c18f8725094e0ba402441b594ee1f141dd83ed075a050440c8f2d0f5e10b47e280490de61c2c74341459a821d42094c0af00b63bbc05985310ef2163c2c98f990252248c0418085036a39442a9849d044a05141fb8ff2828b1de472889230106119c2358eef0e6a05141ae85ef12e624e20a2c923010a020c0a2813d07fe07dc4e7414580d2051410082e5003239b2112c7791ca214c42c78923010a119c20a41b59dde14c40578f9900b61de42c78129124613e42888fd108d63efc2338593199212bc18680b30a7a0d7c1808fc111fa21347dc879b037207ec139827d065e0ca46d6837d0172153411982e507ae12ac38f82510d8e351c1128a5714be29ac51989e714ca03d46fb8827104a3fa47608a8d0caa0cfa094c531015e3e643bc805b0b26163c77780b31fa240fc81b8d05017204a437a86f3036a09d4727861b0c32402c83041b59dde05045db8075191640ac75b4129815e341405c8531206e1de402d858f095e3e6477780b31fa206d404987b30e62393c09441b5815e40dc81f85310ef2016c2c9858f1dde02cc1808141036a393c754903b0c3618647588c211efa30ec83041b580b602bc180835f1a0a02e42989037207e1de42c98f991992163c257830d1dde02cc7e8853d0f3606d42888bc509723ee427c807f094e01a442681b903f609cc024827d05ca0a9411986c7044a256c4e48a5714be29ac51989e714ca37dc4138b2b11da16cc1ee42258ea6241c4878b5b11da2d541cb89cb11b23fa436186870dd609bc64d823910a506d629887790b26050468280b91f323bbc11283f319a606d2112c5310ef2164c0a083011a0a02e481f8f990b1e3bbc3d98749036a3b84058884d0092145c18f84a6836b2edc03a84a519163adc03b87f70fe502c61808e091dc20b7c1b89041109902be02d8eef01663f442988779016211ac23380af0257163c3e28fbf124614445d7871b05ce1b9208ac04b1e6502be08a8eef00b614c405887790b1e248c2c9812b015e11ac2298fd1039e3fcc3a48256822b02c43bc80af1ca2127a057c0b108be11ac02d8fd11dde14c43bc80af1f7e1bd43798599197205046bc40af80b60d7c058846b08a63bbc7e880b30a621de42c785931972248c27c8fb7028204fc28880af036a395408a83d7044a295c16d8a10844b1d4c483890516b62cac5468efd1fba08945f541158a6223f47e08273060e1de41be82a3053604520dac573036a12ac05c804b0482113c6a08751120e2d6c5ae8d4d08910a3e3e2828e85b729ac51989e703360bbc5a741b5836a15cc26940b1a08e016e3bc85d70bb2016c00986f5064a378405884671cb2399445e813d00d20b6c6318d7a86cb121c38f40e3845202d6025825c81630c946f084670bae176402d80130dea3bbc05987791cb2038c09e806905b602c43e28723092a22f2059c69b005902c62eb85d900b6004c19284670ef2396409e806905b602cc09580e31dde3f442358de10dea16fc2988c2f117a1e6c24a849b1af61c8c36382970f3a1e5c16880b5042608a405883651422288c53583d91e9d0d963a98feb1132241a192c05b207e016c19285d70bb2004c35386f500360064298877901c6341406b8c47157a12fc32680670a2e3c5c104432580b640fc2eb85d900b6004c37a801b1dde14c43bc80e3064a3f8c3e282e1005a221c25f84e4864b175c02d85d90026038c777853100b62ed47e887791a0a02e41b240e380363f443bc81431cca0c241f9837f097e145c26b8b0d1881016e2ec85d71fa23bbc071845308d6117c02d8c7f00b2268c00a8fb3094a010c3438193836601da02dc0e300b61de42eb85d908ce117c03e901f1ca20c0c6f0846b1fa23bbc2988e591f32355449c88bd139e22bc195849503ee2c341ae40e380b617642eb8eef206e038c7c58eb700b200540218f7d1112225c0d9802d094e145c0348ff90bae176403b8eef18fe16fc25287f3120a243c5468b8316aa064a0d9c6ed1ea5038e02d903701c63ac455e8f7081c7016c81b85d914ee06cc68280e30f8a0b841f7842f064a10b2071c05b1a0a02e481b85d914ee06cc77785bf1fa214c429e87790b02038c1b2cc4704eb12bc094cf790c721d4c4838905121e2cac4768a8d16aa0e5c40b86c90c0e30445fb86c313b60d9481c40e381720c341f983010f36408407189c914ae297c5358fb51466279c5328df7104e209468083791706194c2b340e38ea6241c4878b5511aa272c1cb8d8f06f21a3434388d880b717642eb8fd11dde016c229846b01c631fc4d18fb3094a1a143438f5d00ed038e37a805b1bc2119c2358fd11dde1de40718fe30f8a0b841f7802d0e461eac38e84950e6a1b9481988bc81c7016c3bc8e590256117c03e86f508d6114c7778fd10bb2038c0948fe11782095e12b8a2314d63ed47f342579c1e1d4c483890516b62cac5468beb202a08963438d4c82531de472c8e550dea17642eb8fd10a623eb409f8d6907aa0b6c08acd7b0aa5038e02d87791cb2117c03e8eef01c639446aa815b0ae634f40918f3300960d5a071c5730dea17642eb8fd11dde1de41f98fad027e09d46b483d51cee095c09482db044a) (ReplayFast.packedGroup 6 0xe602d80391ff61a1c80340398e9e36c44838ffb07e61de402686f50f661cd42c080390b5e26f41bc8a528073147c3a78905170624345568ae70072241c5848b3b16b60fcc3bc804d0dea1ecc3998aa5054e273452c8a6105fa29fc1528a131bb2163c6d080b113fd0a9661189030b621f92146c74f120e2c2459d815917a60a341448a7c84071de415e804d07e62a9416d805b054e160451d8a3f14863e4c12b8eb10dea00b41dd87b314521cd40c0868b13e63184657813f12b2080c03441818ea624145c18a8d121a2ab44838b2b136a251c1528a070302224c17c82fb05fa101477283370cc90bf62e28792830326d44a385291f3e3cdc0c08fed08f210fc4ee42a5873a2a1c639892684af0a9439a83010f5a1f1412b42db80b60af402687790e92274c79586f907de0b2c22282d10ea640ba168c907120a2cac6e78f9511550af602686f50f6e1d8a15ac04d195907861c5840704fe0d9a026c05b0bae176402681e11e161efa0f0c5d90bae013400a8f8b0026016c802804d0bae17640f0807718fe3adc02d85d70bb2244c00a8f8b0026225c44480330b7e1d4c4828b831bf6016c48983751c8a1d4c48282ef01f6147c48385b1170624345568b5d16b60ad43b584a483c301340f0428f80b206ca0f0c5d90bae3e2c02c80150026010c0d9419d8a3e241c48288931706184473485951bf5013602d8779009a06743df87c11ed5067602683ef0bae016c3bc81e1033a084437a87c505c200b41a888870e3a1cd4717903311f241620cec1e100b601341f782a70b7e242c37a87c505c200b438e87230d8e141c147819d0ea5078e214842f1c5e0efc151816307a5067628f8401120e24144878b091706235459d8dfb1d0a39a46c7819d03c629543828d96833b147c5338a5908f217a43f880fb0b620672147ca3b14861d4c0f1c907121e2cac46a87850bd20e1c6e441e1809a1de47f1404d80b61de437a804d0f7e1d1458a87bd0d320b2c1608b650cfa123c5dd404d809a016c0f082110b7e16040f1828f0ea6241c482890f108e2e0c46a8f8f1bf6363c23b8b09167600ec595851f0c1a224c05182bd0b5e22aa15eca1d14b2265417e85b90b6e3f7a147c947136a260451d8f93145228fc50c8a430ea609ce1c68907120a2cac43d8b830b6a2fdc36886cf17a6099c449856105fe0bf41394267905a1cac2958b6704da23ba0f1c04d00b6078410887530ef2016c2df804d03c208443db837503c6147c4838905121e23546c7822b0c1a099c15e8d91051d0af650b907514090a3e5c18e6908ee11e428f8e8516122cec5468b5b054e0a3c2508a02851f16c43069075051e287a133ca0b20ea2872115c907141e288417885430751078e4a3898114763e4c5148a3f1432281c3a982f1120e224c45982f107121d4c4838b5d062e2f5c48887f916b62414343896b12063d0432088590455078602d8de5205e016c6f2804d005a16fc3bc858103c2099c3a983f306020a9428f8db1120e24144878b5b16122e0c46a8b3b1cd237ec7428d8f03c63fec6c782791f05078e6d882a714ce296453085b10d0e308c343847901f203ec53f84050fca1b340f142a5936a3e4c51f8a43147a1fcc13c890684cf099c2ec85d70ef23ac46308ce3203e320213cc68706f107863a9805b0b7e01346f2826f0a3e241c482890f16122e0c46a8b3b1cd23a146c782790b5e01346f2805b0b7e09bc4838b09167624145c18e690a3e3a1448788d51b1e09e46fd8a8d054e284c51a8a670c1a11e423b82a501f203ec55881e0854b11dc23c82f505e6101454b8195115216b4719428f8d0e308c48180550fca22b453f8509124109e6595851f14aa282c5168a5908ee2a1c6cb85b90da21b3c17a82f3152909be4a389b5130228ec7c98a29147e281c521839d0ea63474483890512221b443678b5d17061fe42da87ed10162f4c411885f04de23dc2b082f505e609ce23b8a9684df1cac2958b67062a0c5c0ee80cb0457066c5bc404d80b61bd42ec85d70b7e1de43a4804d0d22185c5e18ac1122e19ec1588471042608ac79e826f04e609e44238753205909e65208a071ffa1d4c5478b8884eb286413c8a42809b1d2402d85bf009a0dd40598bc31e7a099c13a8a5f14c22f346e7427584ea40b43a486f5051e04ac2388d5d0c060a946e7891d169a1d3c34685af13ed0a966738504851f04a4238812a84eb28a450c8a43071a0902133c6f50ef20fcc0a184e318d20af442685170e3e135c7324241948228f46bb8a42809b1d242ec85d70b7e016c0598bc31e7a09bc02682670e921bd44c9828f04ea28bc52985af0a3e298412082b10c06332a13ac2a504ea28ca152c6070a3e0902147c99304ce288c50f82758c0e34ca026c74917860b7c114804d01c60d647a4404d8dea013410782d105421e7438e427394463e4457a856084df006c3bc83f302860c241588f1b058d099e5208a29143228f450389f3071237a212bca41145228f45038a430d923772120c3d9198a1cb42388877172e19f20c0c52b0e563ffc0c041e383c629f2115c617088a1a5411589171f6211fc7ad41e183c2101453f82671bb1078623c8be301f2101453f881503c2376211cc2d31d41089607c88c0836b181c83a412b908e1d4a094c6a31f1902be22a876480b7125c02d409385a6103202dcfd11dde)) (q (ReplayFast.packedGroup 6 0x8ac01881e104a61de41f68aa50072099c01687c50f5a1ebc39887330de609cc13782ff0c8909be1f687c50f5e1b9c3bc87ad0e6a1ccc02d826f075a2a241be813f1a622d62139c7791246163a137c51f1b621d4c48388931fd22e02133c3ed007201343bc87c50f5a1ebc37989a304af0504657425387da28fc7c9865d13e61f1434587af0ea61b9c3fd423d8c0e230a0fcc80717a61f9c1b380f91d5907860188779009a067e3a486ed0f8a1ea2018c05b045600c481740b38c3e25c2018c05b04561604059803101623e3c05781818b5e0c92058ca191ffa02c2057ca4300770de45124031845602cc0168181202202bc01885af0ea6241c584851f009a00ec0cf8cb91a5a3aa40ff864918c2114c7458fc8833f00e40268eb704a6050430d8d0680631d4c4828a8d06be01342c08a67033e078434589ff047a0f5c65c8d2d1d5206e4183803104422e2419f8a1301ea09ca018c753120a2e0c01889cd14b21a2c4ff860d0a3e0bf416d890716122cec48887f9121e2d5454688ed14fe07e442888951bb20e5c2a384c71886099c7f686bf142619545c441f98ea624443fc8f13120a2e0c28f82fd05b629fc40f81f8847b1bcc3bc8aa50f663aa411e41e18c1a1d4c4828b830a3e296417e82db139a00c44838b09167624443fc890d155a23b41af804d0b020fe453f8851112a07841eb82570c5a37642638cb91a5a310c0dc86c304cf0aa4140840684af1d4c48887f91e2624145c182db0a3e0bf44868aad07f229fc40f860d03f31d4c4838b09167624145c1851f1a66149417c82ef080a2fea0f0c6f30ef22a943d98ea90e660bfc3228dd904fa23f20cfc039009a1de44d182530282186c26a40afa0223fec02d85810ea624145c18031033e02bc3438f82815f1d4c4838b09167616bc057419f8ea624145c18031120e2c2459d89110ff224345568b5b1ff636c428f835f009a273452c8a6105b60bf43438c2307f229fc40782a5051a284c0cf86f303c20f5c7898407199e0a0c3668a7c83c327343bc87b30e6637642c9858f04fa06de09f8138833f0c0453086871b6200e402687791346094c0a083f500320dfc1c28593076e34c40e88733036e1ecc3d686e70e122f6405a89fe830300b402d804d147628fc5148753121e2d540cf81810d1627cc0f0825707ae32e46968e17060e07e41338a071fda31844ee89511f91099e5218a2914760c341ce8c1904dd095e379805b0ef22a943d98e17047b0bfc54241e18072013402d877912262a940a08e1709a9060602d8a3f1f2607845148a430ea6243455683f91476013465c81811a59078602d8a2914861d4c4868aad07f228ec01c804d0ef2244c55282530303385c1838180833f016c3a989051706241c4768b5b147e1de42c08a3d04ae0904343819f02b2099a059c05b045600e402687790e9202cc62a86ed0f663b443a982d10d22185c26a40b38e921de402686ed0f660fd41158039056a02cc03880390dda1d243bc804d0f660fd43428cd3047a1bb401c87490ef201343d983f50d0a334c2d786850e920134529868d13ee32e40f08d2c847b1a143a48779009a1bb43d983d700b6339c43681e113d23eec02584810a2226fc25340b384560ad416a82b520220ad43a48779009a1bb43d983f5007201c43a7890716122cec3a48779009a1bb43d983f506be00e42c080af0b5e1d3c4838b09167624443fc890517062a345ad851f07ae27347ca8a6113460bf461184e11e2602cc57e8d430c5a0a2c6ec87ed14fe220c11e8b49080e0c4c1d5423d901620fc17c82ef057a07ba059c9a307ae1bb43a484530166332c68884810a2221b430f84a71f9627a2057cb2b16b60d7c4de8a5914a616e43648c111936181c6118d43150e08f429280ae856b1d243bc804d0dda1ecc1fa83d700b600e451d8a431452067c3a98803120e24145ad88ed17060ad451e82670d1a27cc65c8d2d044e336a15ac6ed0e9201c2133c4e100b6290c4c089b5128e160451e82410d92181c6a1839f0b6632e469687e500aa2f4c0dc88a716ce131c17e8ac31d1a1b0a115c90b056a016c1158de5042108ae15a8de504ce08ac3068375132634ca115c51f0f6e0dd41158752864b0c9452a43798c1a23d21b8c669067211dc471426780b616044a38981147628fc7c98a2906ea281c3a982ef120e24144888b5d10f62a343fc8de514320f646c1902520ea0e246618e1b20d2088416c826710b10b6e23c82da8077295450580378c1a230a018c03b006e00c21b3c80f152e03e427642db8b8639a216ac03b006e3a220dacc67094a391428f81b4857b333c60482d5080d078630f822707f500e602d80390f7e1be40268779157d02c64a389b514862864514838d0ea60bdc48389051006347443d8a8d0d9e1b441b5875f067500e602d82bd205e0b6c02d82bd009a160401c80b107763e3c0f085af064b147c50e82f7063f21cc3a941e18a3e0a9c4e6895f133229645128a3505ee0f643a98907120a244443d8a8d17061fe466b833b05fa3c4c10f80f9080a04ac2e1880f101216b44178bd31c0a0782139cfed13d1080e0fe8a1c8163251c4da8981147628fc5218a19077628a47fe8753071a3064306827280730b6c15e804d0ef20fcc10186f5005a1ecc3988733016200e217fcabd027e32ba058c0851cde163c09f89231c9d) (q (ReplayFast.packedGroup 6 0xb7442d826103ee0a7207ec03f069a012c351824901fa270c24082c30223034408140fd8d460d340258b1f007e03f40c381a300f6204423f80db095612a426c83bf082601a201fc34d00960a943518b1f0222020c08983bf007e046a088c04b069a0a943518249022215cc4e182d10d4609244e18481064a040c00d846f0a22129a168c2a50d46012c01f8336849308a416e8260823703f403d847f1875044e08882a50d46046c1a6804b163e044c19882d1138603f40c3807b1e46109c23f82490cfd0cde240850b094d00fe08882a50d460d340258b1f08ba137401f828305d23cec6bd43259ede11a45854313894e0bfe26e871e85ab1abc68a42a582260d3402582e90d6a25a442d81c905aa0efc1a6804b0d6a145c15281f7094e1374174871f04c20b3411842d59c8e0b46042808105ba098402f842685870d340258811095612a40d484d9057b0efc7ab8068854b0d3402582e904c2216c0e4829d8462021404082a482370d340258b1b069a1cd419681f70bde112c39887330096092415e8811023608a4339867708a20a7414180590a16129c26e8d7a82370d3439a832d03ee046c0408230857b0d3439a832d03ee17bc0d781a3082210945ca82bd04620214166874b005a17743d742bd869a1cd4225832d049217bc2128673110d0a96242801b0205046e1a6811b102215e43a58231005a02142ee83ba853b0d34025803f130634ac2108260850703f40d18d2a81770bd405d831884f32d6c64d81e512062cac3038c110e2a0c3c1d28893100e14b471f42738c2e3232129c4f70a0617fa111c0e10ae211ac5d4854f03fe088a115cf010e3d088e299853511f5075e2b888e0836b04e432282c3092a1c6a09cc4f30c8901e61a7807918d63b4c51b8349142a29141a989eb144e0e2418540798692285403c8a4514a204e452d8edd02d3169453741398ece29142d787c914dd039e35b834901cd017602e85e502d101763e68cef00ba1efa082c223108221143f180730a52170c239856080b71f3c64940318c2e1a5c1a38c710e6a245a016c05b0062303401640b1945e08ac4ed405b805a016c76640af8d2e3b12016c0310b9e00b41298f6d027100b601682831916094c1528a2305ee016c52080310a3e06d45408a65020a18346cb8a1111ca02bc5198351125a069c2a8873116821b9c4fe8bd90d12297c28d8c6119c62d5c03440af805a0a0c6458253054a288c17b805b1482147c0da8a651b2e21bc01885cf183609cc4f3402d8062173c12980af1eda2a0401686f31d4e1eba016c02d0062173c1298c01015f00b40da828304a602bc05841b793b22cd450140b18ef2016c01881b70162075c3658c6706f201da0ebca1706f228c2058c9130d9628a2057c0af005a094c14181b50ef200c42e780b10f5a06de39980310b9e1de428d81d68163016c3c084010b0202c413c86e707ae3b4428f8753120e2434482891116122ab45468b830ff22cec7429053057a0a7439e82d10c1a06dc6cb42d18062173c540877914420bdc26a83a8853b00c42e787790b2509e601885cf08021de47978ed50f5d09ce0d28f0e836b094c139402d84a609cc14e8b1104a600c42e782d105060a9403a83ed0f5e1b9c3bc87ad0e661cc4057805b04e6005c0098015005a3c3444b89130a3e01dc306858111da365c13c81b505de12943638ec31c890b4614180af04a609cc15282d1053b00c42e781398ef200b42898c130de61c6c3918733053a17f42c7859302b604e2168c03100b601dc489801700260054306851f112e222401987531a66241c15e88e308ee3b9407a8c5f176d0af62dc82b51a3a0e7c2db8806856b1b3c3688806836f147c471837108ee0cdc77241b58062173c3bc900c815f094c0da805b04e602bc1418253036a09cc01885cf0ef200b415289a30a26304c37987230e361ccc14e858f036e164a152c0310b9e05046578b9884e700c42e78779192106d615a8273050600c402d82a5057a2adc626837500ee244c25281b51fe90af615282b50062173c3bc82730f5a0f5c3cc86e705062bac6728db1057a01dc00b8015094a0dd444b888900661a1c3f98e4516022414177847908ee2a3440942bd8062173c3bc82730f5a1e6427e8f7506e630ca15ac0310b9e1de413987ad03063e9455c903c854b00c42e78cac851b224c59e8338850700c42e782530ef20a0c54086f50f5e0b0467b40af815e299a141c7490df21ea2139c7330062173c58742578c2e3d6a129c7c30061025e0d18954809b025c48e403180621d1402d87bf009a1de464787bd006108ae17b891f1541084651689e114a60bdc48f8c1a806b2864690803510f1078641c856483a31b6c38f41978c2e1a4433c4181844e30c201dc1d1045900e610e82448063016c0268779006200ec01c819f042100e601d8031007201341f683510f8a1ebc3798257191500ee0f08253045600c40cb8181007509be42d8267839208c201dc03b14cd065e0268a810072016c5218a3f1f2628640cb8a3d04ce09bc4f987a30ea509be17483411606045c118426780b60bdc3e28779140e1d4c78389070f461b1c5ae889313e6359c56a851d03b6163c7df864c832f016c50c82f70f8a00e402687790d921fcc48387a31656224c4f9878501d614741748387140e163c2c98b211762065a129c05b009a) (ReplayFast.packedGroup 6 0x1d4c4838f3f005a26ec29383d7002e0054009877b08260bbc4cd8d970f862b8c03b4413802e00540098e45169630540a38063076e31da148cb83151a2a8407a872b05f60be4202856483270a4412e411b9e7e104c75b840f1916005400b8013007a016401689bb02361a141748261069a321c5db411b881e322c3a78059002a005c00980430236064a224c2ef1cd510fe00b801500260bbc17b8e45164e231208dc413087e2edc35a811a887f24145c1802d1376320c75b411b8c9e046a212c773131d108628d86b5095510563a48603002a005c009804300b219fc34b860711ad104e35a82e91e7e01643e38015002e004c021803d04c209741a0851b094e1c943218e9888230ba435a8cf8881f3cfc01689bb002a005c0098043007a0ffc7778eb70b36007a14ec57105390ffe2bb83fe83af075c4b043ff8d623a0a1fdc6d7181d0f762358043007a1a9c16186d70952129c39b873d0ae6145c2ab878f1e222dfa1c0c6950cf9099e2948e5a814f15d402580a7172a0d4c3998f7b010602046b8871912d2099c13140c381861d4a1bdc3810e760dea010c0211af90f4e02484ac877b1cac18b43ab8e6a1cc41a08c7087530f0c36b878a872f27ac51b8b19144d0e2e6b88d7f0bed015e3a385770d56146c3ea89af136e02141a280571e721404255437589661ba435d43738a6611942ab43718d1a3bfa1b7c34120c50d9e4dc802d13a10d4646e88b4864315b47394211944e0bdc108426b84d60da2171ca3713d6306c51342758e2e3612121ca2d13c2306c50e42119da6296c51b8a6f13d6392451340b19ade29ba017c02f1dde00bc1218a6f016208442cf8a51005e02c4108859f194e0d2c34c874715ca394c29885530a9e02e406c832108be09d456289eb146e103c45c42758a620ffc563807b1f823f1a108c69905c502c62b8802f9ca600bc01687bd01fa1dcc1b7402f805e1c5c56e8e5301f900be729802f0d321d1c57283311e8a084457c8d8513d602c45168b19143902c64f58ed31b1a02c46c28b1884231a643a38ae51ca63d1413a86990e8e2b940178e5306623d141088a1c84eb2f6c13a43319bc600b40bd432587060df40c1886886270f5c1be8ed285ff360c7eb833e8447355c537418994921b24527402f8d321d1c01781ff1bda088c0cb86ff0ece15dc3a38223032e1bb434c802f0c2e07fc6f686d703122562111c2ff0faa088a17fc6170d3200bc0ff86490e8e12243b34223805e07fc6f686d70d32185c4ac87bd0313088c5f9402f805e1d1c34c810082f7147c67e410188c211fc5858100816f28d42d28a28805f185c34c874717960c14356802f0ece04042b88577091236fc3a386990c2e2f2c18286ad005e04043b4876719c6318403480d5091212042478bb90646057c0098135016e0bfc0bd816682bf3c045dd41018c2e3bac0cb40b78a7203f2017c6990c2e1d1c5e5802f160a0c143a185390faa1f2407e402f8f7a1f2430b86990e8e2f2c18286ad19c61ce405b80810202019409a82ff030e0624116867b005e09dc1898bbd0efd040630b869919c6040205bc6170d32338c05b8101957a317403440b78d32185c3a38bcb01aa1ce43de87c9060a057c1a58101016e04ec09e877e82bf035439c83050e8e0cac0af8c5a86270edc1bd42ff860a04d46a242e38e8e1d9c3ea8ce114b50b7617783891bfe17d216acff100d10b46534821d1df10b0e36b8f70857b11ac2b88e630ab21cf405c8649054b076c18e429d8fae2d4a004c89b00121162149c7770f110a0e179826f8c2a224a124ccbb183a37da107c8ff097d077e5228de30a8d06a64838dba820711fc23084a6812f01a43708c5c8083012c1a6824905d23d9c42d8059034601041508293053e3f94218848b07e21f443ed857317e50106025803f05d20d347b3885b044e01040d18069041e040c4c1847f08c2129c0d480970862061c0b2811e83531c441394103869a033c141404180ca019c28b820f08d22af433a84a6807f0d34025803f0352077c3518249163e040c03482e91ece216c13780590346047c068804108fe260a137c517066e1bbc17f41df83be00c2118c7bb07e210aa0efc3c3069a0ba41de40fd91d2369a018c0310ae615e42be834d009603f42388491091e0b5417489690426077c3e28cd10225077e81781df14c61a1c7c741df8e9e24345568a6316e23e3a07ec1a9046203f404281de835300fc1a680db035234aa118c08103bf1ad408dc2e902270d34025826f04c103f61a6804b01fa034400982bd05ba1ad413089370a2e0c4a07ec6b500960d340898041869a012c7de8069069a012c174851712d2129c22e804080630d3402580fd0236077c11881df023600fc5ce81a300960d3409280df0d4600c41248017131508c635a8d71095213647de806883bf1ad401f8b9d00960d3409280d101fa046c0d18113008611fc6b886e30402145c034411b807e012c1a6812501a21ad41a6804b05d21444130885b0956072423e8040822707dc0ef80148223177401685e08207080417186b510b503f61a680db0352204201fc6b5007d030e61e8dfa807f03f401f834d0096040c04181a31a2a030c088801d1321044601f834d0206068c40880fd0096061c37183271031040e07e834d009604440898103003208c458d4113807e0b0c07e834d0096)))) (q (q (ReplayFast.packedGroup 6 0x1adc0738a1500ba29142b887c91745017635b80e7142a0ff452d853d00ba0d4c1a789eb146e031412480f51da609d4043405d8a7a1adc0738a1507fa296c24e87bf18d6399c02e449d8d6e039c50a83fd1b39039e35b834900ee289c3e48d35172a1dc43b48a6913d615c42bb873106621efc0738d8514c6181460543fd8f9615dc5d1418387060df40c183fc89370fd41f9801281af035c03d449994d228dc5009025144d125e30b8bb90c8e137467644918fb62bea247c60f1b95007e1f883ef003d121629a853300f61cf421ec46b0879064e0fa81931fed11e623f845f094511ce3238645040e11b4034445d81c2154a22ac5350a6601ec0ff8e2088a3004c1168682889f3c5448b43eb97da254a16ac3eb002501fe29c853700f501f603f81e309ba0b541a0807d04b7089c0fb869d05d2096a16ac0d90a6a155a03ec07f03c6137426b807b0c3a14cc63d407b80f601f20f1c3411ae60efc16a407f8e7e1cd418183050d462f2c22f86a30e6a0c14181873f17961d0403f844f0d460ba439a830506061cfc5e5874106820efc23f8c7b0cf2311437f81e2889f1cec4c7407f89ae31ea03ec07f00fa004a0f1c43102fa078a225c6f10dde004a224c4811ab910fe5108a3118362792210c51b19a1104e3e38f6a816b02d476f440f8e72153c2a9846707bb03840344315862a2c4439789b112fa250c2938a370ef6285c17b88931b9a365c3038615146228bc3768691032e11c43a98ee5120a03e45468b830fc60a342b085c71ce10c6e2bc804b08410c5651b802d14550a463f1831b086a151a147c34700961abc1028fed022e1dd45dc8735060a11845e5422584962ee210dc6af16ed085e1a287d90ee1073e0e787ab0a061eb20b9c4dd0a9d01de3e4801480b30e0c021c2c7002f072c694401587723432009cf3f002a005c0098043003e0a3c03b403d8d1a410a019c56b1d05007e79f802d1376103c64580590cbe1a2c3aa89070a4e103c645801f121a1d4a00fc017002a004c01988d7007a268c5ad80590cbe2ab45688017002a004c2078c8b0066235c302802d137600f44d1889305de391417680590cbe2cac34581db0b4a007c17b8bd9118a1b9c0b982171b5a0e1c1da884d0f0a0bac363906b133505ce00b8013002a0bdc46282ef1c8a0bb4016843f075a368a01ec017002a004c01988d70c0a3d5468f8e448067005c00a8013007a240410d803307723222019c015002e004c019801f081e322c02c865f0d161d3c483802d137614840b9421b805a26ec00b8013002a23142078c8b00b2197c3458033003e1d3c3508906807b005400b80130066007c0168ee2806700f40194217805a005c00a80130f86266a0b9ce4505de365a019c01700260054462840f19161d4c01689bb00b2197c44b888900662414546821d1b060f8c1f282f717062b843d188bf0f6101d64828a8d043a2434556868b0cc21ca419e833902e6183c3338217109603d407c8405152e3a0410d403d80b2197c10e877b081e322c11289a30ea624345568907005a26ec345860d07f22dbc33284ef052200f41f68449082500f61c38059081e005c00a8013007a270c03a839d1c8a2d2c6d682071b6a261c5e8832b1e660d72148c40f19161d4c4828b83120e2cac01689bb002e00540098897111200cc3c285a90b561b443f28a7f0a4e17243c94225802e005400983dc80b3005400b80130086016479f8315094a0a44112807685231d2420a4225881e322c3a98905151a08942258b8917be2e0c4838f3f002e005400982ef005a26ec44b888915c237345584225802a005c0098225003e0c542528e45040a0a443988a788523016400a80170026010c18a84a5082a01dc2078c8b0ea61abc48887f9120a2a3418a84a51c8a081400a80170026112c08d8075112e00f4444805904be09741a382d3176e102c0c880f50522088419f44158d2e185c33f4315862a3cfc20a860500ed0c5679f802d1376005400b8013089e268c08d8075081e322c3a9890708a2167c75b8527111234741cf844b1006225c2d48807107a0c545ad8233008600f444982f9123607bc343863500ee114c4214451889e1b244d1431592221fe44838b5d1656225c444803305de386c1ce8a87100616a418a8be1100e07946e8444f9e7e005c00a8013044a007c3b987b71d723914177811b00ea103c645878d070e112c01689bb111200cc6f28c0f118a2a4c3038163089e3adc3a9890712222d7443d88931b9a1fe418b831506d614bc68581e51b71113e2b58d60844b3cfc00a8017002600b44dd85a512021dcc2cd8eb7044a3a547224225881e322c08d80750ea624443fc8905151a241c5ae8b091e7e00b44dd85a70b4614842258233002e00540098897111200cc1778b8917be386c403883d089e0c642a381bb044a07c2227cf3f005a26ec2d38017002a004c44488970b46112c08d8075081e322c3a9890716ba24443fc82ef1c361f944188905151a2f7c2d289010ee6166c75b87b9018a05ac557444b87ae3cfc016811b002e0054009844b12021dcc22784130df9113e08d807507be0f8479f82ef081e322c01689bb0a4e113c03b841515e5113e79f8017002a004c177840f191600b44dd8527112e22240198753120e24144498a8d1706183c3088ae114fe1f8c07c84da8897046c37e840f1916) (q (ReplayFast.packedGroup 6 0x1b264ef80c514711aae5ad90428b931f542b6877082d71b24382878101ce1dac7da40e78f02088c01681890ebe1aac3c080e702d605144828b830f82088c01681890e2e1b3c3b1870b0a361f0c2b585f7093a0a9c570870901e7149c2e480f30ac51aae3c08223005a062437e85a50e0a15cc3c080e70d562aec0b5814512221fe411186c70ec61c2c28d87c30f9231641ce85f70c0212740c786f50f1610323e4c78104461d8c38587c30a361b1c6ca85f70e661ce424e86f51e861eaa3c5c2d30e4105ae3c08223005a06240b586b50f02088c01681890a361f0c668849d0f151f063c08223005a16ac0c4479780ca146475d476b9dde088a0a4c57102911aae6ab86ab0ed61c2a355c6c70f2e146c3558d568f2f1e046ab802d03121f6c3c5cc930ebd1dd600981a70bf91dbe3ed82e90a362f9a38bc0e70edd1b263c0878b0e2d0a36289877481cf1e041118781005a0624073816b8b3e1c2a073c78101ce394c7da40e78f021e5c55d87630e16088c37687490f661b241ec879715761d8c385878104461bb43a487b30d920e3417b802d0312039c447888d10e22d3443d875106d61a142c3828c81cf2aec3858781005a06242d587b30d922e4c367905318861f9441880e70d0a1d444828a8d0f06249420480f502d51ece3e1879b8ef603043ccc49d0f51039e3e186c70e3a1c6c16985131afa1b243bd80e68f2f1e043cb86ed04451e5e34d86c70ec61c2c3ed8e9c8e33175438c47638f021e2c3b147938a22004a3c5c02d1aad1b263648a1e89f313fc27c858e8ef3112c02f867c8eeb1f14814476f8d9229723b5c781005a1d8e2cf81888ebf169438247178b4a0622052c7db0896029438b471987e23cb238bc44b00260b8438e426f85f209ba388c44b0e3d1c2e3648a528e131b4436488048e0b1b2451e46fd8d92278a37cc2e700d11b8e24e87ae8d7f0bdc2b346b78f8a1bb41f68d368d5b1d2437686911bda1f1415fc445057e375a26dc1a709b51aae586849c8d430b945f3469985de29ea340c52110e519ce3148f028cc31d1c14e46558caa198450c86730ceb15b420f4673943a026c512859f143600b451346698ae22d92333c1c90411198629e86610bca026c80c46618caa394c50e465f8d4a2b6a32dc61900f519565138eef013628943df8a1b0ca7169450c46418aea1db22fac7290cb60cf22eec1e50bba3aca2f5c09b005a286c2938a230f721dcc74a851b132617ac24e86f50bea287c31c856713dd18e635a8cd08beb1a9c6c545eb8ee63a54501805b195a286401b8a2089e3181c68f42af89e20abc40745e9860a0cba167c52114f5046e174851b0d6a10443928a93092206b42818df3085a0b3c08d45e19aca07fc06c45dd8e4e1cac6e94537893a1eb2210ccad0d3a108424e40a79df6029a080c01d020114d6177897e86eb18341ba45338a623e620a3c53715050366299814680f7036403d413b827601ea09ac13500f5033e067807a81a7034c03d40d181a201ea0a1c14300f502ae055807a815b02b403d41478a6a01ea054c0a900f5006e00d8146803300640a340ff803203fa2ecc5a513e5175e06e8b9a8ba717244bc45cf82c6058419745c78b3e28ea09ec13d00f516c608b80d506550c268118d1c860f0c1c18442a58f1e19341c382a48b3311847cb45958e4e14fc31745678d1a25222a8c07d015d150e17781eb1c2914e61f6842a8a5f062c560450b8a62153c2a98e5908ce1a0227bc73f196613da284c44b0cf9141e51b8a1504462a1a282c511095513f633d824f0e4513de30e861f00f513ce0b2829f064e0f32272c3531a69138e2f48c6f0fe112ce1c182c704ed12663a48b2e856312cc703409b8d62026a11dc3d9049106d62938a508137026c3e4872f0ece15c40da41b79412148450341b581361cbc3e48ee90ee6325464f409b836e1f2475c809b0ed206d4549878d078e1d9c2be8354827327bc17889ec813706dc0da8a930f921e3466383c71d7232dc09c87331bbe264c3a38db10e8a026c0bd872d10ee12620dbc1b70e8a01720dbc05d0f921dbc75c8cb7036a2a4c3c68163078e0e1c11d8eef036d08ee158823b157d0ac624e85eb19a10186158849d00c106de198802d0f92073c4c9813909c613943768db10e5a20dc58e8877107206dc43c84f307ae314c03085bf0fe113ce4c9872d163a380c43b859b1412267c5ef41b7836e2862277c6071419075633e867903aa08b2272c7ab03163282271c01302221bd455f44db87e210b220eca2705e228520dac7c90f1104e63e486d709b61b5c35287c90f121cbc3b381390d4a1b5c32387c90e5e1da412a81b5083a1e4209cc6d70d4a1f2427187890e5e04e43b344e38dae1f2426dc7370f110afe16682bf0e3906d609c81b50c8d13663d683f10025135e0d787db086113563538c60885f0b841f7842e89a71dcc74a44238e3e108c38d44c78af23dca25cc1af0af21802257c7d30f2112a66c984a5805a28520f0c87501ea0782251c18b0221128607a8c83043a34fa0dac1b505320baa182c303060a01ea06ac0d500f512762e9849c893f140c088449d8baa004a184c30900f50ff61a98d4a819b15b43ea8ba2813b0434087809d01990d3e2b58330816b1ad405a427586020e0a124c2f71895039e3d487ab0182062c00940878ac215942e0899e80bb) (ReplayFast.packedGroup 6 0x8ec2dd80bf05050016119839103e20e441198003072e009c192887b16560e4c1788a5b0b3e03ac14584d10fda20bc2aa82b5000a06f40b8457b8ad6300a1c8cb5d072115561cb887b1cea06f415ac397165603ac145839309a20c940138e3883e30bc41928397004e2cac1c980eb09a20b2c449851d051617945ae83170a8238fc15a81f113010ad61cb8b2b01d60a2c2688027064a0ad438b436d9f861932141c0250b6e15041418806856b2cac2d580eb09a20c9443d82f10aaa0b2c449423b864a2cac07585ab06da0ad2001c02d064a2d74595839305e203ac5768ad5062e0e4415a823b000615ec4c285a5130115ee178836d1472150405f82839cf2224a001c00305060db42a08a3884770c842bd851703e32cac075853d0da20e4c60884d10bca0c945ae82f115da2b5418b83911c7e02e415a8dcd0aa620f42b7836d000625bc11d81f086db1344192887b07260bc41b68555112515f6217849c8af715f42bd8b2b072603ac43d82f111261ae473e457d8af62cac1c980eb09a200b419282f1128625f4515889306db1854368836c8af700b42bd8527145515ee595839301d6134419085e5064a21ec5ae82f10af62f5c576831707220a2c2a08e3f100e26042aa457b8a7a0c842f28b2b01d613441928b5d05e22f5c57683910516149c71f45179c9a03621ffc7ab0f520fbc24e438b8e320292190c38b005a0ffc5ae8b2b07261e0417880eb0d8e03f45b98d8106422b540ed8516864300b41c58b730f0203f4595859f129e26242d580eb09a20c9443d8b5d05e22b5414588070aaa224c301832086db21ec6e686b906d915562c3852d037a345a28bcded1496365c27cc51d1c450db6096836c8717188c1c543ff87fe0e2a165c28b1e6a0b2a03cc6b300f21dc21ffc4f9005a0ffc5ae83930f020bc42b88a4517e615ec7ed45079e2a14ba27cc3ff09f21d643c0857101f913e63c08a51016215b420fc5a514890ffe5ae8b2b07261e0417886a5174603ac56a83170d8e076c05c86470e7a185c2a987bf0faa03f21cbc39311490e2e595816b01d50d2e2d28a3c864b0c944e489d1068b0d9c3ac859f13790c961928b2b01ce03aa192c3670a4e0bc4449860304e226d4190c46b0c790b2e3138e8e84e316941b3423b87260bc418b80b9178e3aac4bb8be504660c3470e8981131a08ec4c4825388d615ac2ac423b8bca05342cf802d130905a60b48a448447307c77c4217809a0d2473042118e5219ca0dacdf713d505562f0846b0aae0ac407086e1167e1e420a8c15102aa043a08ec0d30aa9033614f816500d101de28a84690959013604d804d019a2fcc04d87c0809b28045318077142a01345348689023a28dc04d8a6f14c6088c5ea411d823a15c403b8a150d621f5c5d1411d809a033408e404d80ee28540da8a37013629bc5008a6303d6013428341b58e8e033452d809b053a2d1203bc02f00ed0526538830480ef03340a480770e6a0c040da809b042106d62be834b196901de0a48a37140229a410e8a630c0a033410b8253036a02c403b823b0ca9094e29987be842f052451b8a0114d208740668a5b009227ac07a81830f7e15c4298809b0422085c28b8511109a094c1eb833f10ea2d547c48df684a71df41be837f0a1609c40a08012842f1ac43be87bf0a6215c46b884f90955060e52d8d85036a35b41cb807714dd05261a280cd0292047652d87bf1b1103363588e5314d215dc02b8217134e28544f5804914021ac43ea80cd07fe386452284711122298a08cc37d064a060c165867a80af1ac43ea851b04a6015c03384dd1c69015e129811900ae15dc35887d50ee2146c65e85f7023a06940d58d7f07fe004c2208761157a11ba129c9310faa146c2bb86b10ee2015c3ad811d0bfe13fc08c8759083e1efc2f180810df63ce208cc0570aee1ac43ea87710a363ba439982530aaa04643ad42538faa1ac433a80570aee1dc428d875907160ffc08c811d064217fc12980850102178a129cf3904a61bea1c5cecf010a140479c40578a361f54358857700920ffc25684410f2e015c23786750715015e3ea86b10aee197c02b8e0a8f8339ec058476d8e8e1db4222478b8ef6021404081111e551db62b88a7308d603640e48bb881671cfc30f861d00f602ca3b5c5211b2d1da61a28b308ec7187430f807a8ebf1dec71b47078b82302a36dc6db058e164c2cb84fb00251b6e0a08aa68cb70e8c3f08ebc89671a2c252cd9717410cb63bd84b285af0b5c19643738a4e29ea1aac1db1c810b5e1b983048563186c32d41b7836e28444eb8a0513da0d5425286db14261d4c4828b8301ea149c60d8c75190603cc2768a030b7e282c50a87490ef60ac41eb87c30f590ac660d80f512221fe448388ed135224ec4ba8aa1067e200c16b8729043201cc53f88550fca0ac476386cf0d851b6e25289d7140a306c5018de514291a7e24e8b7b002512960db8b2314210d562528a08836f0d540db87470d3e25b43b68769140e15dc5058a150b5e1ed450941b786aa1d7c50387bf141206dc36d88631b5106de50789ed141a1a24383875f0f7e06dc503821d0092275c07a886708e2026c1ff893e8ebf0d542b88cb50db71d1450a413b8c92193439b861b0c322af436d83b1027612ca38bc5ab100d1c2e29388e68e0b1bd424e46fd8a4e2b2a2b4c5691239))) (q (ReplayFast.packedGroup 6 0x26f2018c02b134a014c4e2803113a2146c35187c3170e1bb466887370f31018635a851b19a2127420886f30ee9014e3a98053006201841b3890f11aa094a030c9d1136200ac4d286b50a3601b44e687cf00c2134c668806f07ae0fdc4d4849d135a414c0be888b193a18341a7907480db24f4036406f8ef61f0c3d980c10de61a7a036c08f011a102c6be83d7135a27443bd87c3018214da035c48514e5014e3a9890f16aa00ac4d2808b00a30ba40a4404f8d5e0814194873f174a0c12018c06f00da01ac029804f00a200c415a88db13a20d9c4d68527047e26c417b84a50e5e00ac4d286850d0e27041d587c5135236444e68247800a2c4211fc2f707b2414c4478871169a33643a886511069046e3b7811b0dba25920a4c34d12d100c610d824700562694047808d1212223c469840b06ce26c4129823f0ea624144878a8d16aa05244d0804b006215e45d68cb11351091e10d8d1100562694351808f011a1d4c487891116aa1fe40a4840b134201044d8421b96c22d7c037806d00d6014c0278051107223544e883670e92236c0a489a1048e094c138821b139909c63dc829284a726f42e08d8e8437149c01589a500de01b40358053009e014410d88050d0e18142cf8a7b137a0cd435a8bfd174d086e398802b134a086c2d289b4848f149c398802b134a259c037806d00d6014c495804f00a21b1c18f872905de0be419a82fb1352159423b87eb051e20fc402802b00a21fcc343890714f62d6c48d408b8116023468d89a0847f1cbc3e98cf4847733ec111c5c106cd083601c901c821f14643ed842f093a17f201cc66d03ee0362017c68b0ea100ae01589c900d601b4028806f009e014c01788db0d161d44486884b00d601b4028806f009e014c01788db00562724345803880af166c4da402b84a600ac4d88057135201ac036805100de013c029802f11b6022c0468efb134203d410e822280af00ac4d886b10ed22742015c02b1352015c11b9053070e0e341eb89ad060227443a287590f7a1dec3d687ab050a127a02bc4010466223c087868500ae083467089d0841b1e044e88571030700b407e410f909201ac036805100de013c029802f11b600e6047808b007100ae1ce8237111e2194200878100d601b4037804f00a600bc119802b0e121a9402b82bd0f7e03f2017c02f05da043c4d48183136208344e4809b139a0e7401582370476223c0ed8d18841b043c4d481831362083411f82711bda2734363802a847f043c4d48183136200bc17681db047e27341ce8ef1046d08fe0878233005e0734104829f041a1a4439f8dc10c8630b44e8420d821e26a4017805100de014c036804f00d608cc1064183821e26a4017805100de014c036804f00d608cc0c189c9047e08364028247139a09c40e6820c847f043c0c189c9005e1cfc1198691047e07346e086430d5a274211fc10f135200bc1388bb9139a118418389ad0ea60c9448341838136273472989bd005e1cd414e82828293022c0468d1a821f00bc119869b029100be11f802f1392043c0ed805100a601ac036806f009e060c402402f80a601ac036806f009e08fc729809b137a273438482cf013627343eb802f136200ac4d442cf8cd20a0a15ac74913a108fe11f89c91ca6026c4de89cd048a0a0e2d789b4848b1a54334876d0dfe36f211fc617021e076c047808b0ea62434425823f04262e1c4e8410f821e26a412289c90506273412382b51381091e0f5868d007a2dac12342b5848a272408789a90506273430b869112b237b45dc86c708d626d43a9890716560c944d68a870f0a26c41c385a50b5e26e44de877d027e146c248837f0db61734399852e8507043c4d48245139209c6028806f00a601b4027806b15d220140f581838d1a060a122c24504a7026c4e64245821e26a411d802b1362394c4de85af0cc226d2015c39d005608da11dc06f00da01ac029804f0d8e1c2430b86930c8d043e087802f1391085e04d89c8821f0144029806b00da01bc0278245100a08ec4e68217029e243c5aa80b90116023408789a101be09c44da4245842e02e4045808d0c2e1a443a9890f16aa256408780db134108ee10b80b900a201bc029806d009e01ac047808b011a08ec402868d0c0e053c486890f1222212c5aa87f9048a043c4d080df136a094c19483431362414c19982cf06cd094e1c383c3046e26c211dc6170172022c0468753121e2d5408789a101b61b846f54217842e2734792832f13620e1c1e483cb046e223c5a6814f0eae27043428617012d085e19783871a3a1b1c6f6816a83e335d43a741838ea22bdc1234171800a2e82058c34309ad029e1a08b8480f315ac3998b5080bb2d44034404d80ba15dc053805d009a1f5403c40a780ba15b402687d50d661d9c10b877080bb026c5f9804d0d6601741fe80a680bb013402e84e7146e026c5378a5b13d602c41a48b0702e21cbc627850b20c6289a058ca5b009a01742738a3713d6066c50a80b10a62153c2a980b91caa0b7466f8e588163026c0584171809a0174273818280bb15c4026805d17e500161c982f1061a2d740018005140205344bb831714c602e40b88df504a629120eec02717a607746ea80bf1126184c0f34171861a000c002814d0bca2d741c982f1062e0e5c50081dd071e26740138325165603ac26887ed118e) (q (ReplayFast.packedGroup 6 0x6de399848508d6413c34a8bb908aa199c222861716ee15242358abd0e0203741e941a98ea63474483838716560df4494411799d6185c34a8ac102fa111433f847f03ae11ac5dc8b770d8e1d0c53987a10ae6124c36b88cf0dfe1c0c13081170aae03340d4843116560ad45378a87036d045e08b807b0aad10f630d843c84bb036433040e38096097407182270026034c090476185d210a45908d6702fa112a206caa309390f467aa8de513250cee3a48444823b2af42b9811c863b2ca41e842bf8ed62902003c6911bda1bb43a482be8003001c000833a844308841ef8338859728e42dc85b71656252c44982cb0f0902ee0628c5101760c74179839307460cca156c2ad08191d6e345821d0ea22a3c19f47479482169452646218c423d623a2c16b150d1c5e3e182e10e061b8a389c7c319251ae624e87c30bf901ce039885e8ca3146c2b587cf0c02016c1e286b9035a37c40348d5b0ca11c2628d8b0d093a324a152c55701720a92035c6a708d615ac28d806b07a519b606d862112b110ae1a68cf2884f109c389842a88b73bbc02643dd81920f74411433b8cda116a085c33b183a042a162c4b5096209a410b403b858a00ea221c6190886191237dc30318ad1b8601688e8817f02fc06382168b132fdc43f891d0b1220d236fc7ad0f521bcc00f46db87f21012247c907120a123c54684e48d9f1a2c03a87548d8b0d0c655411d88d63dc439e811c8d7339fc4c746b38e7a154a358c2791741141624085048d571aac4834287873e0a1c68e46ad8d361bb40608f388d4b015c01f8a4c80af013477787590e9a015c07e469f8b5e28e2349c3011e3d19d60428081022115d63958acf170615d2090c1a516860482257c965095d0a1614286df209519ce44f838e8cdb015444e466991460cca330c07b0aa5049606f83470ae6012c7cc8ca30249197e30e8c7a8ca31b7423390508c931d0401c464781be0d1c10282d68bd311b42f4406380c6074414c89588c831cdc7b8463d8d4e389a313c0dd02cd188630c861b01a117fe2428dee8bd31b6432645cf83ee029a1abc159081d0946091812104a20d5a2e4c5730ab116ee3c2891d169a36ea1eac01d010214c43be82771066155c77a84bb1c22059471783d48b6310cc03d45878da21b3c199457d94ae29b42e0802d149906666c08a6a832b0fc481189b2826706640ca8133066515de3dd8d028aeb30e42b2456d8e6a2e3c1028abd0b9e17f22aac59f14a9026e04d80fc8a73284c29bc59f141514ce4148a3e842f0e4c19941dd86ce0cca0bbc21702ed00ae10b802b03b90b2e01582ca855f00ac10b82ae8523085c14841e78056085c0f34075842e00ac03a452f842e00ac76d4105842e00ac08242798056085c13c419d80560672296c02b200507e610b802b03f1142e10b802b0fdd140e10b8b668017085c0054475842e11d21d3c02b074d0966015825889cf00ac10b862089cb085c0158812825b085c015812c89c700ac60444a9842e14b2232c21700561d92230c02b042e3afa202c02b080910be10b8dd4881f00ac71f43fd842e00ac72143dd842e1fa21d5c2170fc50e5e10b87e68727085c54b4391842e00ac53f438f842e00ac3d843678056085c4074073842e00ac039435380561fb21a7c02b101501560158054869300ac403434580561f92199c02b17a50c960158aaa85bb0a8467642cf88ce137a15ec5030bc50a0e52f8a650c0a0a0c53242b5862a28ca14ec3dd17150a162b5840e8507288c51988e713f908fe17b8a22846f1f14217403f807e2df401f8237005a08fc07e42718f8a00b41a183ad06022c9c1f682711a72068c00d801901a20caa11fc343047d09c61d68538807f00fc299803f098e357a0b4c02b042e0bec17c8729120e23b403a88a10d8900fe263823702f609c45288169007e28041e282830e6e1cec3bb8f09144e135435f8a6285071f443c64271878603f211bc57301be08dc1df84670ab1094e2b98237846e22da11fc7c7035e15f4798422f860a1d042b9822e8477062c2f14237860a1d04117c0df18f9088e208844b034e15ea10dc3050b61046e3e9811a81ab1924326873f0c36186455e80d5065d013e1a0804f0d5208141df86d91a45085e10b8985043626743ac89891dde166c4c0421b842e26142938e851072243c7184217805a267208ec61b0c3204720bbc2f91a4d0526399856b00f2154c300806901ba30aa060c69b0e92057c5dd873705821262048c4a91415023635a8d6680af026c526403181ea0cf419f872b02ee1fc2011c02b00462acc023402b86ce015c04680910a4e085c01889c90aee03040a489cd0b4a26d401889c90056269427387d50b9226c43b383490e66086a060c031139200ac35989a480af00c44e4802b134a268402b822f1379015e01889c90182268411187bf00ae26e2111c031139215d401589a506a61acc273864113621ccc6ca821b93523e240a489cd073a08dc44080e8842f26f411184e2829300c410b40c18056269401889c9011a02444e883670eb226f406089cd0f6a13944d082230a4e138a060c9d100620d144e4408f8e9201ba029c1ad0af500c63a980530056269401889b10fb601844e8403192221fe44828a8d0062084c66c9053135a086c03789d08117144c009406d8aae11b4232800d0bd100c601880538476) (ReplayFast.packedGroup 6 0x25c0b885bf12961d4c09580c301f602ec50d808f1496067417c8116817724443fc8905151a241c43d83d9017503be38e85f10e3d02ee17b838d19b235f41b48213047102d605a8d991435025e0c383d700ae293404b879d07e6286c17b851b0c7203044fa8a91149502c628d86a70e45025e0c380850475000e0018057149a02c450485e512961f6c04b86c70e0203bc52781950bfa12440d380bb157a112c3a88a491b62347453e8a4b120e1b4c4588ab506ae0c3c29f8a7a832b000c0b8c70514a103be38087030fb61b745498965035a10b43d385fc8177025c0018057149a06b40d38abd0896065204bc057149a072c3a881711496072c28d87db0972025c527876f13ea000c05d87090af6324c0d382bc8177277c0588a090d9228e44878b55120a2e0c4868aad120e2d740588a0900061b9c4a5817b173e198c2db85b901de079c05d417182e2000a0e5c76f13ea000c02b8a4d0d16292c0b8c6ed14a1025e02b8a4d016228243b789f50a361f6c1e2879109720e1c1d983c713be194450d8a3905e22f1c5ae89070eaa053c3428a49012e1cdc5df400383961f6c001851b0d4e1c6a001c00302e2072c3ed8abd035a10b438b8a50839b0acc0cc41cb949207340e58a4f0162282420889f50d56015c0a78a4c839b015c526868d03a105c628d83870396293c02b8a4d016228240b886c7039a292455e83b11e0e286a0e6c1cd03a310444fa41cd8396293c02b8a4d0162282434681eb06a105c61c381cb149e1f6c02b8a4d016228242f2894b0e361c8434282e913ea1d440b8890714362cac5ae8e2f0f0a13143538a4903d63ad45f08bef17f22bf42a2840e8397072c52486d70d4e2eaa0e5c1cb0fb6000c02b8a4d016228243c886c7152606b4303842d05d23bdc4fa41cb8fb6015c52680b114120e1c1d989651436146436e84230e421a1417489f503d621aa0ccc6bd0d82184c26484e90cd212da001c00314a105361f482d4800705341f683f107de127450d801300061dcc3e38513051a1c8c387907c80071f1c02b8a4d016228245278003120e143c6368722829b146c0a682c1030f1274528414d882e10642fe40b18fb6053402b8a4d14a206644fa81cb14961a2c10e8751120e24344828b2b155a2a345c181cd03a216fc24e86f505c2061c058822593be267c5ff87f083a333fc3d741cd87ae0fb46c18a1a83971f6c52886ed0e32057439b81cb05c2332c37141cb94a21c640d486ed0fb62f3a0d4c7db0a26146400983bf07760fbc170901683331f6c0308a50832b29243438a4a831b015c526868b0d1a292c06b8a4883170ba41a08428830f0e1c1df87850a321b1c7d4415d8e921f1c20986cb07fe1bdc009414d949e052e64f8e94828f013c4fa413781b2118c12e4131835e15bc74f83bf04a5043e08783be824f0ba426b411f840a1884147411781f21012085c3e1072103fe75782f90671033e02b8dae8193286c05ac057149a0e2418683d908021d4c483890512222d7454687f917ae336420381db042608d416980b513e902b602b8751149902ae534802d149502462a39001019100d637686170d2a1d24283802d01ae04c433c8f9d00e2089c23f818702fa0fc40488741015a3cbc0558035079e012c07f40ab81ae1a5430b8a75040a3b142438489065e1e1c2fc80fc81231d2434a86170cf211fc0488a75040a0c1412b8487092e1e5427e40918e923e7403883f102fa061c34a86170cf211fc098822701ae00d41e7804b012211a4243848904a2122c067824f03a201a2048c74902621a5430b86791f3a01c40c3817d07e2035c01a80ab079e012c238810b01722ee40ed824b024e15e408b8a11140e0244095411787ea00b40ca8bef0331042e112811e8157012c3a483cf08fe089c34a86170ee61d0c05580ff823e09441258489177100d63a4867908e2141c65683f107ea0cc401683d701fa1d6401a80ff142627a44d9830a81ff264c811874716c61d4c48380050b4a2822075c37b06fe1cbc0db40d781fe10f42358b0b0d2a185c0a68a730ae23d7c8278b770d8e1b5c55e8117031a04dc39a87490316035c085837f01d629ba085c15d0bfd03ae13d81a881af062c34a861716ee1b5c09b8749029a3d7c5398735031a03fc55e8117029611ac585843d046615cc5dc904f0d8e133c2ff85df0172035c0b0827708fe051c1ea8a2714de03ac189842705d210b412586ff0cf903ae4c981cb0f0a03ac7e783950b66275c01180f50215062e34a861716ee04dc3a48735031a2af446780ff087a11ac585814d14e615cc8278bb90bfe035c23f8c7b039a1de4260818b099d07367d089ab07a5072e48e88711dad04de34a861716ee03fc55e843d026d063634a861716ee03fc55e843d0e5e04de09b847f01ae17fa09bc0ff0d2a11ac5dc861716ee065c20a87010499045e0b285fe81ff1a5430b814d14e615cc2b88f5f08d62ee45bb88cf157a09140ff81cb0392073407f835b170e34447ec83d30e5e1df408b8f190bb604dc1bd816303190f4e2ab8e55019a0e0a15ac5bf1b0a1df426742458d2a185c5bb8abd029a11ac81a8dc083af112c22241b79d9609da0a6c1b70e661214235904f0d2a2ee422a866719d6253406c87410e72185c5bb86c70dae2af41228b871e3215642b5814d144e04dc1c183870b7629ba0d4c1a91b01))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc2d88458816b037c7bf409d820a293c05e809c8113294401c8105149e02f450486230602022405a8763185102761198a090a7a015c5268003148e021c515894b024a277c0cd8753121e24445aa87f9050e16d42d983490046208404e40ad94a2015c52680ad031a1a1c4fa8a4b0303187c0c040ad8c4600e40828189017a282418181b9149e015c0018a47010e252c05685b3120e16d45ad8b2b209a350c64d878508a60a242ab852d01be08cc1ae403980720362082ca51017a3d5450440bd820a293c5288087017a28aa088c5f50ac9041602b8a4d0ea6021c515839d0222292c0cc89050c1a04120cec1db0c7904165248105010e28ac1ce8057149a0bbc27c88f68333015c526868718222cb40564111810e28ac1ce878100ae2934088819583123472088c0d7020b1e04078c00301f9021e52880f11496021c5048105149e015c5268753120e001435b8a1a820b06540788a4b0006176c3b987bb020a0f5c24c410580ae29340438a09000603c452581950bb61d4c4828a8d120e0bbc3a4894b17be0ce407d80f90426041410c821503320fc408884e10d060e443018e930755066600180f1149606542ed87bb0ee61262082c0f11496000c0ca85db010e282402b8a4d148e1d4c4828a8d17be267c07c80fb05de0ce45c1890710f62d743a487bb0ee6252c4fa834d03321eac24f81a304620e1c1d98011143609ac082419981e2292c00185db00ae29340438a090ea6241454682ef0672084c1f88cdb022106560788a4b14a2061e3b987bb186e1d245b484d881e303c45278c9f131d05ee35787d10dae0ba40b8cb7512ca1e420b4c98f0e6e0b0a084c7731fa903c602b8003149a021c5048a4712961d4c4828a8d021203c429585290b8617142ad83251df103c608487270a3a015c5268753121e2d5448280f11472021c504816900ae000c5268753120e2cac5ad8781148e15cc5398a4903121a1c64d8ab51d6a09620b4c52b0a522e0c5468003148e252c4ef82251976403c10e821f028f0c942818f2702d904260438a0905de015c18f8a4c81e3000c2d78a4681930eb4180832f06560d041054087810e032402b8a4d01e21f4448a8a1b0d4a0bdc4cf8753120a294464f8a8d1de61262078c003149e021c0648a4701e2035c34f40f1810e032402b8a4d0006293c3a9890716561a14524868d182203f44fa8387068201f43b087c514a1021e02b8a4d00060c342008a471296021c524874f120e24145ad8b2b151a2e0c0a38a4f1822326c07885b301fa16d41c381db0d8a0e9c4cf82f704ce0cf40dd8108828f3d545284087810e293c64f83a8810f188c02b8a4d00060c34523894b015a241c4868905151a2e0c2d9808704660d0466e820514360bdc2da80e904ce0d3c41f81f302121854137826d02f6071c16b821f0562154452541098b6a03a419982f70a060422043c057149a000c52385b3015a24145c18a8d120e252c4fa803f133e051c137808714360bdc1338108828f1cac0bd833d01ae0874525408780ae293401f899f13be27d400180ad120a2e0c5468907148e0bf404387f109da36143bd83ed0d26099401d814704ce365c756867308f5051e2388057015a24345568a4d12960bec0b486e707021b6c525410985fa16d407481f881e31b441448d1c81d31b441ca8d1c8193015c5268a4b0d0e1a2c0a38a48807306e40018a4700ae29344a5851d0192293c3a98907120a2cac5c18039145616d42d980e90ac615840788785150e0e7c1998349107a05c40848a4882e32d6c4a586071126028c1c984351a8618d40c681ee821300e45158057149a000c0648a4f0ea6241c59580f1150e28243c28387120a2e0c28e894b148e06e407485630df6037c4cf40f181921cf43638f71031103a63a989071656170c2e280e90ea624443fc890711da16d42d985e7050e0ccc427836701e21e0c084840b055e0aa40cc410985760732078c2ad183103a62da838d17ee30642d986d107b60d141fe403994a21ce439980390b7e1f140cf86df149500e62008057149a000c0648a4f0ea624145c1851d0372291c4a58563007228243a989051706158c2da890f11aa2a344838b5d16560bf43f880f905de23dc133865b075607e44188e568073015c52687410a3a267c01c80df06862bbc4fa8c3f14361afc52440c994a21ce4064898f1455039e05c80df1bee277a064cf55141202f66f280c8816b015c5268a4901ce350a04bc19101e20422015c16b17ed000e0158a0914a2134c52787c300ae29340018a2b02e21d4c48887f9012e146c28f80b51436023c5258057149a05c43a9890f16aa24145c18a8d012e17944a585f70bfa15e40c789df133e31e457880bd1dca13b408684770bea34cc17c81770756232c3ff85cb008e087401840b5871a0f644008408805700ac5278003016a28aa015c00314560e741778057149a05c429e87531a3a241c2dc85b716ba03a46328541051600ac16541719472025c3898a508293146c3e186ac817703647a6825c812f294404b8a0905de015c52687c3093a146c31c80c113ea292c10e868b019e24344828aad151a3be4306855d11ed025e0018a2b093a025c0b884d3149e052405d80ce8293134c52781871472000c2ea849d143622e4180806f0f86146c03c8149109a41120c3c05700062934515849d054e) (ReplayFast.packedGroup 6 0x594067846708be05fc02e84af001a03340d886a1052a0a6c11881ef01a608ec0ec87250e4219ac04d439b80d607c21acc78f09e6155a0f8c04d02ae07c40e5823907f60d621b2c32b065e081412243438686055a116c0af0c2e1d243488ded05161bb432281ff045a065c780836486a30c1c15f80131e323b2c1a843858d2e185c378822905be19f438f84870c890e06354836b057e0c0c0a1844306150dae30d8cd486bb08145c681330c99010e195832901ca010a1adc59b03e50d662cf81f886a3050c1c2434f8b5e08e216cc59f04710b4e83686fa84eb10cc1c94043808609d2154cc9f0f1109b6303826d03ca087c40642698ae62d420f8c04d0c463c7412b415f8f861b8a016c7b903e100863db8498801f003c3a4802d141601bc50187c30dda057c50281490d36146c08b871b0e46284c36382d3004107c63a4840d0f5900b60f8802d03de055c2938753120e13bc44941f182ae003c06b834e805b17940ab83d10a71003e0f78a0f005a2834343815f02ae003c50981f10ea2241c2d2853916b6281c0378d4d0ad61ccc752400f82ae057c502802d0f6e1dcc0f78a0f141a1a1c49d8751120e2434482891110f62ab454687f905521cac6f2878d14060e1c00783d9204a336410f8369080e12a4134885d05b10aa60f78a0f005a28343438751120e365c1548de514050aa61af899283e307bc50786871426408c0f8402d86a200b41ac835b00d6281a007c60d001e3da2035c06b023b0aa408e435b86ae284a1acc02d0dae237a016c3fb03de284c0168b1086a30fec1a843578b4a055a1a8ca1302ae169429c8a0700de1ccc7af415f82be055c29b842514250d3e2cd8a0682bf057c03089ec82bf07bc1a7815f0f8e1a2c507851b01821274796434f82be1a141f7849d180e1f1c37985131d45057e3e381ef1276055c03089ed06a2241c4828a8d1706057c4c9808f07da283c03a86e70f5e16fc63a84c713ad057e0ab89ed0f8e0d3c1eb85271126365c30184ef141e1a443a486ed0e323cb422786e31786057c2438dc0869f055c19c8a9f0426283c145834e86a31d440f7434f89de39aa124c0cf04b2149c124434383e6166c11c41d780be075a0fac2f110f9038e18d84810096146c23c82e501c60a840fa871f01a60484225433b835617e215ec69d05790c86394857480af178402b431f8b02178a18ec5810efd00662c080188037160400d43158b02325a189c5810985000e2cb80028617163c00143038b26000a0a1c143000504f609e800285af12f4001413f827e000a0a0c14100050b5625d80028597174400142c38b9a000a03fc07f00050b062988002857f1df4001419f833e07e215ec3410ec1045e3e18420820303ec08b40bf8d36040202ec56b00b9009601280be80831a8c0204029805214ba013c0270a59002e014800a857718ec02642af8d361412030c7c500c10ab63e384da8167185c05942a98ae6175a153c6950b310a3e3778448851b15ac68941038d2a040a08fc347023d0a2e376833a850f2c5c11a40af8c2e02ba141cd6b009909fe18a823084f71644001426b88d615cc242854e8137026c18e426581360afa12ec09b0af908fe04d823e84b3026c72f42418136090212bc09b1f69094e04d8f9a84a3026c715424d813636b2122c09b06b908ee04d89fc8473026c52b42358136256a118c09b1465089604d857e8433026c1ac421581360d6a105c09b0fb907e604d8a6a83e7026c52041ef813628420f3c09b13cd074604d874a839b026c53241cb8136297a0e3ca550b3e299a0ddc09b050500b601680030b3e28741908a0a83472fdc2cf8a1c833f299c530860505ee30d20ccc6b520a9065650f8dc713f103c60b580f0831b1d4c026418985ee3b62096c02d0259055e0168002825f0f6437e412d8b3e000a082c59f1459026e22d874d009a00b43ac809a81fb03d42938e010ac503c62cf878514160e7451640e785e204bc41a895c819f195451140bd8562015a026c04d14d902b625a84b1042d027e17b8e6b120d021e3a9890710f6009c0f681e51da6289c51b87a51b9a1674096406d89960ccc0ab839b062d015e2ab806d08da190c7884039813e361a001c0bd1412000c50d83010071000e0828a4f00ae29340018a47010e28ac4a5838d0ea6347426880a0811324f44e3403981e202f450480871456000c52380cf121e2d5407380bd1412022452480f10072294450d80fd0ebe02b4426846d0aad02b601c808700ae17bc1978205015a0d72078c10501e103f60828a4f0112292405e8a09000603f406789110ff21cf40018a47010e28ac15880ad13be271c50d855702670ac431f88f2815b15cc71240a185ee0f644838905122221ec54687f9124a0da41b58409080e09fc0508132813b1c9c314862c8113000c5238089147202f45048a510b5e293c64f8f5081230d2429788210121022602b8a4d017a28240438a2b00720414527809d13ea053c346890716b602b406f8189070e0e3450d830101120cbc52581db185239020c4c057149a0414527809d13ea053c4838b2b0c4606243c240ad80ae29340828a4f0c46277c0ca8087145604145278057149a000c523809d13ea053c48887f903360a1c4838b5b0d1a02b405e8a090a7a252c1c3838d0742286c1808089149618142d98783069210e4317889b03b6)) (q (ReplayFast.packedGroup 6 0x28dc06180a3142a29a452d8753120a2a341778221170624345568963193e1b5c0e882db022a054c6fd812b08ee040427281b90d4e0f5c03f81610e8618640a18c150cea01ca0b0c73f1a1e0c1a0a9ca690b7e0584500821d0d160b442af815282c31b5c1c086a906d601fa051c0450dae028a061ca370ea6241c5ae80450dae2ba40ed80a3142a31945eb83870a76289a051c79f022902460068a44808b01343a98045142a0034522823d14c50116022800d0072298c3038a3701220a0c4828b83148a0cc46db81610229024652d8a4514c6181c19880c3022a298c30389071126028c1868a4512c61e041af826f066a0242022c045001a29145318a690d0e00e452d860712c60cc42e2810d920e224c4868aad120a0c84292826f0db5026630386cd02c501160068a4514c6181c4838525146e24145c18b090072296c4b187810662224c13788c30b86045417b8a1507721a6c022828301220cd408580990aca0eac1488c17086602e471e40458662243c5aa89051706296c4b1823302c227ac112819b01ea04342b28045008e11c44c582750ff905861a384028123241c58489110ff23c4c2d68b5b0c0e058427189410121058e0f4863082c31b346a88630826f0bd401490650c6503b60f585210c0e1d542b3890705e60bd45ad89030c66169c0144039809a00e46cc800d148a29a43068114807303b46cc86d70f9e0034574827303b6114c3c48c9f04fe3b4c3a98963148a0cc45138907120a09bc17b8b0916ba373454685a703be2f5c550803907b903b60068a4514c6181c076811591ea289a076c7771d2a230c50a40dd8c0e28f2065c14105960c0a05eca29145e08f4502409b8a421afa043c2cb002501ce03f83d480db21bc4838ee70fe610fa00ec74909361bdc3cd400d803a0fec026801d07f6007436b800d08d63dc431e87370e7a0d62006c00d003a1b5c3bb846b1ee21a9c39e8753120e2d74152405b8aae02e40ce8bee801b003450a401d80da021c0e6800d00b6003c1188073019e00740e5809b0476072c30280cf04621dcc0ab87b70f1a303c5498cc702c602f4293811501da0622043c05b00e60074043406d80b614f400e800d02ae003c039806d001a016c039899301ba055a036c753120e2d741bb89110ff2243c46a8905170628bc5298a1f0b82168429382f117ae0e2483a8267062e07047168393103a032c0cd8bf500d903763a980d39e0a241a043c7490ee61edc24c8cad039e128a039cde500b501960f28afc80b7003400e8065142a013451b841d144e298c52d818d120e2d745eb805b010e0b0202dc00d083a28545138a37071200740c6890716ba0c5c05c804d1c1a2f5c48887f9121e23547ec823314b6021c6fc838912c614f43c085530ae627ac0cd8e5d17ca016c5bc83db0b8601ca032c00d00ca0b0450a804d0ea6034c4834065801a298c0c6890f11aa2d544838b5d142a0194069c52709e2298a032c01d14b628dc4b1800d142a14f43c0806501a627ac0cd82ef01ea3834602805a81a71ddc2b982690aa6384406e828480cb1ddc00685bf060604fc1428e1108ce0ad202dc4cb06a5015e34e82270cf90076006801d0ade1f3c6cc805b0a3618040d581a51526412c1f983d3126a0f346668295053e117c79084f50e42034c49b8fa2803b15ac3e7851b1d7618040b081631d2e154a006c057001a10347aa805707723b4c1c38065003a1d4c4828a8d048628dc4a089ea803b015c00683cb0792119c2b5805d0a2a04dc1608ebb003a1e1c26f831309f6020c0d8828c836b320c4ec40579eaa015a05ac7410826036204cc3d701323b4a02bc1b5045e2f740ed80df00ae02d42b980650ab2114c21141b5836a108403282d70391108e53182831f010b5e3a9890517060b5a20bc68714c507260da805700ca327c160878d0f1e0a142a985570d8e1c3437f845308be1224182832f000604f40e4867d082d000e0018de1060510862b585530e723a52142ca930f1d06d60328753050a243c5aa8905151a038405c842104862a4c3c781b504fd1086549879e88330fd400d42d793d6320c52d40ff81fe12a2166c2d70599105e5318ab514d1105609b8068850b0a1474a40578dae190402b4413865e0cac0fb8244817b079c293825d163101967aa804c80af1b5c2f08f1100ae02f43c7806500ce0c9c564440d81be119c2e4410b87be042a162c0cd046a1aec16286bc8817117c32f43538b7a0d4c463437b8d260eb41bd8019057d101e1828ec900f50ffe30f8ca487e715cc59c408d8082020c1f9405180a202321fec62f0c6e182c144802686170ba454987d10615098e02586b50fbe0a84131430b878e10aa166c2c30615044e3b9815c80a3014435a82e9059a044c377804087e71ad417480850a221c4408943ef827e000a1ecc2c11ebd0f5615f814306050f4e39c893483e32e340f843d18f861eba1e7c4ab0a0235c20d3c1a708950eee5df873709aa12ba164c2e105921c821d9c7db0596069c7b143a98a260b0c2fe43a1898e079a1cdcd6300250d762d281f283e31a9c671851b1c69033606681f306ba07c436388df00990e2e269804c86bb07e41ab804c84af1aa41ae417f8fb60b9c1708069093a06b42fd41658d220e2a066c1f10d8e15ac1cd82570396016c3e789352096366428d87370e721cec59c86010aa6) (q (ReplayFast.packedGroup 6 0x3ad4012900900da024c0238752804b001c3a989070e521cac01280938d0e3fea048c00100ca055c35b85211b66166c8334065800201443a9890716562d740329009002216e475a806d1126150404d406d8c1618242db806c80cb00041778051800e24fa000c00103e60144003835703f10146000804c807b0ba41a68262804b2d6c5848b2b0bba224c75a85b9026d00060008a07007a28f451f80070d0e290c4a385e50d610056294852b00aa0ccc44e839308b20192000c0070002055c00a85a514c1005600081570b4a001c01e8a670d0e000401e8db102ae1484006c699001d000601e8a15001a00946a086850a362974000857900961d4c1e7890708222cac00a4001800e29844f187530b72241c2db8b0916562d7459b88c30c1e18440004025800e298452e89530a3e1d3c2dc890716122cac5ae88c30c1e18442db865b00aa009444e88d08003196c000400d942a00342bc851b007a004402886851a821a1c025831b033212b41e78d7f08fa11bc208875309ba28c42fc89110e3e0e740c787f9012501464b18a690c0a1fcc023c9070bba0142008c00714dd003650a803d0022003434389e512ae031417787531d22241c1d183a51b62026a006c0110ea2241c5ad8b9100190046003895f13d2299c06286870c0a1fcc1778907121e00446e98b5b16ba17742928b550a460ef421781eb03da0e5c3fe804702a21c541a4400d8e9e241c5958eb50b72177402886050b6e00344f240518e9e241c5958eb516b616e422b8333085e29ec17a802901222bf201ec051015a0134028803d015b1f0c2bc851b0182020e24e85f6807b00f4020c083140d00f653180ad142a05ac028803d063612040208d1d073a02f201ec16b0ea63474483839d16b6131c01e89f0815b001c50a8f9511850146003805102ae02b41ae81f8815b0144007808302ae1484047800f0b4a001c5308f9513d2289406282f10c55026e1778b5d0a4a224c2db864b0a46085a041c007148605ac51e80dd1dee27cc1208f07073a286432e8a28801b0034199405180a20132029c3b1018d014650a8a4514c60cc44f5860700a100363a9890716ba2c24062864b085e151c108800c80a30bbc008402191421b0a00ac007145e1d14530400d802216e417982f50051001e003800d002a1b5c1dd4015800e014c1c5800700a6134c5318015000e014c269805114010056003805309a60054010814a80a7020c006800700a600344c78739078a1f4c3c883c700b9014e0298a928107020c0e5825901ce07cc0f7852100a208ec006800701363664067409b83d60bc483a886118a20e82041c0e7000e0144006809b010628044f985770226148409c810c81370144003800d147a298c29085770226264c086408381360bbc3468007001a181c0768a45128e15dc08983310bd628fc041872d043a09b4592886f11ca3be433286eb0201026e0078a14802303143154007800e0044006809b0fa2055204dc0ad0136039a056c4250019026e026800d000e0144212801514c62804010ca270a4e1afa008c011001a001c1e1805101ce005404d8ad919122a4c19883c1004227e44fb89ef13aa181c383402180a2001c073800d002a026c1e18c8906622b6454983c10ee6042408a82f7021a30dc0c3802107ae0fc405686bf0c062b2c4f14115943e2a2c0da41098212294a04dc00d0fa2001c1e1809b0dae1e4204dc007002a039c0288a0114c6291404d8a26821328ec04d8a1c802b00343e88014800f003421280070099004611c835b01cd001e006801102d200440068109000e1d740734007802200343e886d70526264c073805113ee28ec29084b314aa001c52d4011801a263c3bb899301ce10940288a6300222802086cd411b6229ea076c68d01d9042e29084b280a300340bd800d0236042c006842501ce149c00687d114c6296c50a85c105de181c41b883900a236da085c00d0fa20f0c590818b08362a4c00682e90fa21ad40b840e7993e00343e880e680a30c2c02840f78e4604a43c940e785522ecc54940c7829a10b2056c74902ae004c24f845109fe0c540e940a38ad612b2005c37302ad0006000800a813b37f41f7403998ea2782016c90501422e0c2e940118a4e159a006c0a300720044016800d06850246188862c80db009418c8625013900b604880110072003c0ab800d066200b400e86071b5500b651e8607003b0bbc57940118072055c0368259019a024400782ef001a07cc29081cb046208d400881cd04ca23dc41b881b10de218442b88f10442169c2d18375003a0ccc1a2846106ce042c0b780f702ea0ce42c5821f015900760f6839918c9004603680910072055c00681f30462003c3b9802d003a0f5c0678389019e09641778521039608d41248535112623dc40d80e703ea21bc45d886111e2031c2d18cbf00220b140f68d0919820772041c533112501b60868db1012200e400787b9001a0cc46cc89931126241c03687550d0a350402585790a3633441e7819902be020c1fb410d8072045c0a4401d8ee61ee400e802c80870c0412280428187080c52a40a387f600e2050c60d021902467aa8038808b1a1c52a4039809a011401c800d19290116051860d0122327c02286d70072258c51b8a5b14d21d4c574890703b62d742d6878f070e3af40508f651429028e04880450072) (ReplayFast.packedGroup 6 0x1052007c41714d1002e8268000800b0c34000c00b02ae00040028037001e00d4038400f806e03b400282530016033400782ef02ae073430685271c3d00de002800b0002011c01b80358dda1f0c0a4851b006a030437140378016003c04a80370ea50256005800f02ae025429385a50ea63e4c624403782ae00dc065401d957a0db2002c00b001e000400e80ed05de0314089808f0516033c109800510de131c19e80f503cd044e0ab852705de07346cb886f098e079c0a38152818b055c038c2d901d90076005800f02ae0004023801d0a4e01c406586ed0e920a2c0cb821308e2131c07181e1022501c60ab852705de365c4378061098e00540a380e2803b011c00587c5000203143768749003a059438c8abd035a131c10a823700e10316005800f02ae025406280630a4e0bbc25985d8818b011c030800a812b0254023c00b02ae031408b804701a5045e0058157018a040e2d285c6818b002c0ab8001018a02f42e0810301ae032a081c00b001e0bbc0ab8527000218346cb84b31892331443780150eaa195c1358112818b000406b800b02ae15540058157001e1d4c01bc90705de2b4a005c00b022e00da04ec1f30b4a03b2031c5a5147d00de20f8010801701340008037001604ec031800102820b2c3488617018a09ec399844d09aa083a031c14b0d22185c0318733051e058a031c51b08960afc3488617013a012408184d500c601a409f83ef02aa0c0a04ec44b057e05a4009838502522af436c809c82d30afc68882c3059a089c039414b82960694165851b0af217e20b1c7331e3201fa0a5c44b057e1a4430b851b0af20a9c0a5873309aa018c034833b07de055616184be8297185c147814a82a30ecc3ed8691089605540d6815082ab1f6c348844b029e054655e871b0e3a146437c414f8fb60ec41d4839a82971a4430b81d706a104ee09d8010806f00dc026414785de2fc201bc11714d2291401b8a14827728541238a26822f002c04ac06b0001016e2d483328017296c08b800101ae046c026800100160254534801114b6285451b8a01073a00bc483859f16560b0454386c708d6016a04ac00b0002004452d8fd90b3e0744353846b05820afc04a8dc10e7e186409d8143129a08241d7838280172854000823304d60a1c3a98907120a243c5468b8316aa29a452d89eb1dae183407a900f05de0cf44498267043e14ac0a34001801607bc076814f02960554000808f019e0014437808f019e08c460d80ad03cd0006005814b019a09640f7814f0f86072c00081cd02a208ec0b0c51b0ad6057631c808282ab002c0a5814f0f8600040aa81cd003a00920aac00b0296033412c81ef029e072c0a8815380c208ea0a8c2ef02ae07ac34485271c29053e005823901da04b40a5c00b0099001e003831c8273001c71d4137800e067a095c0070305046e0038bf2816f001c05b4117800e2d1208ac0071f29044e0038b12821b001c2234109800e22ba080c00712bd03c6003820a81db001c0fc40e7800e28d2071c00713d1034e0038a428197001c53340bd800e2962045c0070dc901960038a60802b001c4ff400d800e2892005c007002a00345068a6100ca055c5c08db102d6002c5178569150d002e0068065002a36c45c081570136002c0308d4080cb298c006c007002a022c0328157038e0034032c08b002a00040088065142a296c3438751120e2d6c5c882ef0c0a1a1c3a8890711262d6c59580930b6a16cc1a4889b0a7a3bb46a940a392f62bfa045c08b002a003c051800d82ae149c30286870019028e0038a6702d6028c6ee8a30814701840038a6702d636c40ab8d4113f6149c2a140938daa1e1414486308117004400a85e5000214f403286870ea2241c5ad8b9104f22852032c01514d100f600385271f2a296438389e8803b1a74376874902ba1c6417487370e4610dc0454015803a00f40328014807b005400e803d011e05ac5e6878500c2408a01ec01d002a00f4032cbcd02ae05ac078859f0d6e3f3a01ec0150dda1f0c28d8149004703040ae871902be1cdc665401d800e005400781571f2a149c00e4015800e019452d896314c629bc50a80010a7a024c119875302d6241c482890f1e0e347430382ef151a2d541ce83a3074a099c4498a370a5616cc01e8023066600544f58ed7110a0e4c051816d07ce0adc15988148127001c0328a5b12c6298c5378a15000214f4500828303d6053c4838b5b16563ad42da8de70692226c0b58cf080cb001c000809314de02f4111806502d60c2205ec0070002298c5378a151402009405e8a3680cb000416080c508961a74032856b0a36031c161801304520b7c0948bbb043209842468f4a818f0b042fc9049060609ec39b872f11fe248c2a740c5857e032a05ec16b1b85028e0f28625061e140c44940938126298a04dc00714a6167c53040938ea6285417780d28123167c529408d8b3e27da036c69b0a36028a032c56b0a360b0434e804b01c612b4233901300d1014e0d6805280a31614361404182b218c438a8289081d009634d856b098e3e14024844b055e33e41708012800300940f98001000e0d3c0fc403d807a0232012c041000e00048038007000200940288753120e2cac03281570a4203c47ca8d1e804b00040288091004a055c2d28047800e3692012c0070ea6241c5958b5d0022)))) (q (q (ReplayFast.packedGroup 6 0xac00f8033014b008c03cc753120a2a3417140338002146c34d8579068e012c18d8b1f055e11fc05280d10241001e00080230056146c00f869b01ae15ac23c830500f2001c084803300920914036846705ba022a019c00100660a841518bdc806700042068068800f000400f802b004601e4061800701ae05ac28d869b0ad611e418280c70092091403680330166119c058871f0ce21d0c2a58f29016902c6000851b0d3615ac23c83050162000434d80c50539031e000851b0d3615ac23c830501ae031c38f844b01d2000402381fb01ce2f72074c001034a15ac20685f900d2061431380e7870e1e1448e8a63169a0aea063c00101be146c34d856b08f20c1454c8f21018b0bac02387331785030e000851b0d3615ac23c830505821174023901d0a9e01740fd8245018e119c1268ced05960a6c38840b185360a6412640798002007c015851b0d3615ac23c830501ae008c1068037016227aa02bc0010a361a6c2b58479060a011c30f822700ae0ffc39980790a9e0a742468192816305ac7698a63144e28dc17b86070a4e162464c40a588963c5c00940378002146c34d856b08f20c1410682c1018e154c22e804705961d8c01b805d044e112c0ec82e5052e03ba01cc56b0a36324c75d860103420c7a011c02b0a36007c3ed80390dda008a01cc01f0056009401c841f013f000434d861719c6135403481ad0fb60ecc1d4844b002600fe17080b08073000400f802b007e00940b58d1d070e00e40248063083e0eca031c69b0896029467c810905c20b9c034801309ba0cda01cc0010822069c82f40258002009403e876e8057018c0ab81030056018c0ab801f01ae05ac5e6809e8057018c0ab81030002018c00f80d7007e055c3a98907120a2e0c04d859f00560bdc01c85831b35027e0d1810480c73e1c031801f01ae01c63a989071656352451340638236000400f80d7007e1d4c4838905121e2cac4768a8d16aa24cc51389eb01ea0bdc5508ead14b6298c1f285b502d616cc3c2860701d20d8c1a286bd0d8613ac1c8403d8eaa241c4828893151a2e0c088401f803e032c0318015007a039c038860d001a1c2c0ab4063803e00f407380cb00e21834006806302720bdc04f40b781a61a043aa409f81c61bf40ab40958f86146c2bc815c80c7000408f801f00e200340ab8001024a034c2908136807b007c0658071001a00f403080150d160bdc03180e30c1a040404a40638002055c04f813100c6005201ec01f00e2003400080bd0196055c05180e3007a013c00a82f70941018e08580d2807b028c01e8156803f01c406280630186007c03581570ea6241454681170ca5018e0008071003e02dc0618157023e01ac031868b13e60de44f740c380e2055c3a989070b3e030a08bc5a510f1044e7b08000818b000400f807102ae013c05b80c500d6043e031868b0bb1031605b807102ae03143458554818b000400f804f00e202340ab40b7803e01c408780b7018a055a087c071016e007c0ab806b0a4e1d5448381fd120e2c245b68527021d02de03881570eaa241c05b80c38a4e030a05bc12d00e100ae0da8a1c803f05ac00f8113003e05ac0158a2114623d1c3a8402b974200ac038801f02d6055c595865317ee02da015c02b028a000400f802b024e09144838905151a01c46d881570a4e224c1768117209a384a093c02b028a00044838071003e00ac6d88157045e149c44982f7022f00045958b5b02d6287c5668c1103b60e1c126402b80e2007c01587c302c100ae0b5807102ae00ac089c1130d0e288480d8a308227287c80d8a2e80571d44483859f165628b40158a1c803f044c6a0807100c2007c3704113803e01c46d881570226288451f852117d1044e3aa8071003e36c40ab8907120a2d6c5c8852711ee0bdc087c9051706286407fc5d30141027e0008341035e043c093401f80e2055c00f809f1a8201842aa409f803e36c40388a2102ae027c3aa40898a2e153a00fc001000a10040388db102d6055c00f8d41028a241c482859f0b5216ac5ad8b2b151a2e443c28089072a0d2441e811301fe04c40ca8acd184a0bfa089c8ed06c20d8c0288892803f01c40ab801f0d0e018404d401f80020ba41a080710f8a10046d8816b02ae1d4448385a90b562d6c5958b910f0a0e1c21483d7003e138404482f7091d03fe5ad8b9114a603fc0614089800a287c04983a680e3004404480710b4a29142cf80f980d6296a062c06b00c50226062808914d2258c5138a37148a3b4c3a9860d05ee0e34483890510062cac43d8d97151a2fdc1b485231b06161c0e18474811301c41ec8001018a01c45348a27146e296c76982f701122a444f586471401031600080c5144e29a4038804f01f2280417b810b148903e60008071009e28040628a2714d20bdc03585270d16258c52d87510d9e29ec482865917060712062c001144e29a4038804f14021a2c17b80c506621292062c001009e0f645348a01043a0bdc345896314b61d44548890507c60f945468b830fea03e427387a2814700fc000407180e2004204ac2f701ea1d54483890d120a224c5568a8d0a5614a455087f51d5a0f9410f8325080a2b5a038ca63000a29a44b18a270c0a1a1c17b8751120e24145ad8b2b11262a3404980a3043e140c41d8c251935011e000856b017500de000820103ee) (q (ReplayFast.packedGroup 6 0x5b40a687db008603aa028c0e502be305c077400980ea055c00480510a4e02d2028c07502d600240118007028a241c5958785070e2d6c5c8890f16aa2434556884b11da055c2d585a91b62039c0288401073e091408f834500e203a40ed89e313f2297405c882b06ea025c1c8405182d600240038075028a241c595878516b62e44486884b02ae16ac2d4835f00a204b44fc8a5d043a19ba049c07b1f56060a03ac0071b6205ac004802301ce01d4531824500e101d62008a6300a31d544838b5b17222cac6d8816b000e0d7c48c80930e2a05640964009801201440ab8db104661d54483890516b62cac476816b00820d2a019c3310066298a028cdb102d600241198751120e2d6c595878514c629140ac85950b6e024c019ca7d006629ea004c00902ae01d40b58233004636c43a88907121a24142d485ab16b62cac4768aad17061e1402089e314ba28bc0798ae1073e0fe440240418b5616a43188093004e06fc0de805111ed00260b582331b6214f43a88907120a2d6c5958b910f0a05645318715012618c401381bf11ee00242f28527008100263a8890716b62e445958db114b616cc53180058f0a056429e8093000a18c41a48009004d01d600380e701b600b40b280a7022601d40ba80a302ae1dec0a383ed0036057c0408016814700b40b58db1000e039c0388a6280eb04c4064404399920422019c1bf004d00be07382bf05821d0a011c0a3000e00bc011817d0086001c0738023006600bc03a80cb05161a443c5816f1bae1b640b4812080eb00bc0ab80430a4e02f400380e7004600cc00a81010d16183410e8757121a241403a8aad17061ba4375811d0cca0bf41c780b708ee05da021c007004600bc051804302fb1f0c03787310af2146c0be8abd03561802021c02f02ae040c08e80228003010c0004005800a0ff20c1c37b000105f60f8800082f7095c0004175880e00020b8c365000105be1168000826704cc00040bb81760002064c0c9000105b615e800082d319b40004167835200020b2c5cf0001058e2b6800082c31d8c000415f8d2600020aec6fb0001055610d8000809f013c00040a7814e000206ac0d50001054e1388000829719240004149856200020a3cb27000101ee03d8000827b0c14000413b89ee000209cc45d000104de239800080fb01f400040af815e000209ac1e3000104c61b78000817f02fc0004027800a009a096c005074d04ae2f78000825336d400041279a9e0002092c2510001048e80e800082433f24000411f849a000208cc3bf0001045e4268000822b34ec00041139ae60002088ccdd00010436634800082172e14000410990320002070c0e100010416544800081f70ca400040ef865e0002074c32b0001039e180800081bf0ed400040dd876e000206dc3ad000103461938000818f081c00040c583fe0002061c201000103061028000812b07dc000402d86820002011c007005e055c011808f01560cc404a80d3020201940658687005902560178007004602ac198808f02ae025405a402d805a1fca05acd411b620514483890d0b4a16a42d58b5b11262ab44f98a3d147e3cdc64d8d4d05f62dc421a8464812b00bc04a80228157000403787332039008e003802f02ae02ac0808065022a02f43a98527120e2434482889304de2ab45c182fb038a0bf423880b301961d24376878b016a008c09540b58d360752059c6870db502ae017815702060004017816b000e055c18080231a3a0e1c5ee81db0b3e026c1b889f6805f00bc008403380020d1c1028621022500be019811d083e00ba043c9f30d1628fa017c001000e00cc08e811f0146021c1988a6912c6280451b8a450d1600bc05083e101f61d6a043c617010d022e4fb868b14a9021e00082bf0d4e1354671884d00d204fc06d86fb1b6900ce0088087083e00cc0458579000e02ac0a2890714c628045348b5b0002037c20685591f92114c1aa40ab8066028c04580070d36000406f85790602103480e86b3109a3f243998739182e0462043c033010e1d4c4838283140229142dc80a594c62d6c0b58d530b2a181c04c826f0a4a00a2045ca5b0236167c043c00105823e62019c0110002001c1808087041a107c019408780660004092810280970fac51e80dd008100ce0008007010e0d1c02586b5006615e428d831b095a11c42208d5900e607dc12f821314c62bfc05540878002049408d4079947e1a1c51e4071800224645548a7c80671a740458032806b1bbc286871e8057096c0004023824a000200fc2c3010d00363538d0e800f008c003800d003e1d4c4828b830c2e1d240ab86ed051e35742388a9b038a16fc05e8035021a0f42006c007001a008c17b811515e6149c0ab4023800e0042009c2d30001001e00f802b0a36008c00386ed0f86030424e815f07ee05f47b14007814a001c20f80010056146c011801f002615e43638071157a0a9c0d580db1a3a0e1c0b386fb0279004e0118079003e008c34d801300e202c6000861719c5004e000802b0af2007c01180b10a361a6c038861709aa09cc6f682a700d207fc0098001035603442fc80b305d61c7c2258b43026a048c191816681670214040831e80270cec03f813d05960b0c001844b00261cbc11540b18056007c34d80b1014a022e000851b0af2047c1a3804b1f7a12b426e808a8163) (ReplayFast.packedGroup 6 0x24cc48388ed02d634740ac80030c9e001c1af8a2f13b604b407a851f0c0e0a041378ee50a4a0082005c007001219742d28007005a002415f800701b6008c073810b01d2039402c40098016167c0048003000a1a14011800714b615ac28d804700ae11e430f8095044e1bbc1898d4700721bfc167803100d1002e0b580090582000c0028685000e039c01b80f11a3a0e1c0058141089600342a980e901de155c24a82550e4500361608003000e0584070802f001a030c04a80690056050a006c003000e050422580050d0a039c07d80750cee093c07b400b857e039c163810d168e0c0a004c03500070014011800701ce002400181570ef6002c065868b002a00ec06080d3002603bc072859b058e02f424e806f0f86146c0b1400b8006055c002800d0016043a006c0070006002401d8023022203043bd80e7002603bc07282c7021a0fd424d8c2b0a22055c35c81028007004400580050006021c2d2800f0006002c00382bf000a021c00480e70b5e022c3a989071612005c00c80ef02ba016409f8143157a003200cc51b004601240028685000e045c06f80130db201dc062800d1c6a17b403940178046001c15f80050d0a039c05c80e5002e007c02c851d1bb6035200bc0d10025000e001800b083d000e004800b000e030400286850046039c00980ef01aa02e40728453000e0afc0058753120e2c245228adf0005004e0028685000e037c06e801c801f002c0028009000e0444007810f000e036c01183b3002e2af4009800d00fe050c00f4017835a053a007c009001600140038111010e16bc045400d8c320032005c009000a1a14003803b08d601ac045800b0b3e0b042ab400b81c2052455e813680130014007800b00f20d5c004400f800a019434380ca801700146a086850012055c00587c30a3615ac6688082801700142cf80450135002600780058046001c0048157000a1d2400580e30eaa24145c18c8300de02f2005c0070012002c0028157011e040a002c019000a034c0048755120a2e0c0ab85210196040407f4005800a001c00b803b0036045c23680190196002400a821d0046012430680e302ae149c07a886708e21a9c61d4019802e008c003800900161dec0ab800501ce1d54483890d121e24445958aad16aa1fe4499801902e203942d2810d147e2774514849b07f216ac02084e106ce00ca00cc0090016001c0028117003201bc39884d480331b84004400b802e001c002803b00360014003811708da006439e800a8037001c00280090046091401e877b02ae039c0b8811f01c2031400d8059083202a200dc77b02ae039c1be837f04ee02a4040801a8033001400384d5022d005e00380090ef60fb40af814701b6001401180e70f8a0064072815d01de049c67480170f5e02141708d630cea17cc0298abd1619006600487c5000e1dec1f6815f028e055c00280230096056c0bc8cc9157a006400d8167059209dc03d81268097036c073842d1ac60b9c692801701de0384564400980120042021c151000d00ce02d858705550026019841f001228dc3a88907006629142dc80050662008c4f5890f16aa24cc48887f9120a2e0c54688ed0b5e01046db80f51d1213b428585cb1d5a0f7c46588c90e5205dc19f858708760ae435d4009801200140198a450b5e027c52d40338012035c00240098ea224443fc890f16aa241c584800500460024019853d167629a44f58331146e0284020c023000e039c0c883e1012e10241c380b902e100f603380c7022900ee06086a902f617a455e803181c20482004c751121e2d544828b83151a00140118007022200cc29e8009126629a45008331043a00c40504033800a001c3a88a45001200cc64280f880670b040e8802f0266002e0a485568013008c4f54005800a008c071800700160024019808f017a32143a84033800a0042005c0050196002400280650046038c080852701ea1fcc01e890d120a0be419082fb155a2e0c07980b2801300140ab8010800b00140ab80090046001c073808f0d6e05ac3a88907120a2d6c59588ed0136002c30382450466010200fc2bf01ce0b1c00f830280570b542054005800a107c0b580050e9e241c5ad8919006617940258159005602945004033800a046a015c0050e9e241c0b5891916b608cc08d85e5009616dc0ac803b073e298c3038032800b00ac01180050ea2241c5ad8049001201b42298d528057001c073816b0056008c0028751120e2cac3c28387048a03a405c890f16aa002c4e54005846605ac3a8890716b62cac1f58a631a86181c2668004807728dc015c00706be100401d874f120e2d6c0b5891907d60564015805f0b4a16a451e804313e5017e011803b00560124004805f0766018a02fc03b023500ae011800902d624643a7890702b22d6c1f5800701b610041af869d005a197401585a50b6e0afc096827d025203940a081430256112c30e8d2f036e19ec241805f02bd01c6157814c807700240128009006a05ac200800706be1d3c48c890716b60fac0ac8071001200d40118049000e036c073803b029a0fa434d8d11055e14442408dd7094e1534077403b800e002401a82bf020a057c60b803b00eb050434d8d110a12163423f814280e316a40468091008702640964035800e036c01180e70d3a00b40b2813502620ba403e813b006a))) (q (ReplayFast.packedGroup 4 0x1c00484c700c2079c11d80f5043a002c073877b01b6051c1f6805080170004067823f020e1fd2004c001000a001c0ab852703961f140e6860d019a145c004823b0d1215ac28d8709027202240b9805d08a6117c08c817f052e0a84599813d024a0ab407d8093047d00260028061000f000c000800505b2055a002c0010099000e07680018002001c0028003011e02f40118157190e038a002c0110003000c00380010d6e003a000c0050d0a003400180b10c2e13540348007022e002c00480230002091439780bf02a9003e007800b083d003e0028685001a000c058861709aa01a400580230012012400382bf008604fc11280710209002e005800d8012000c003800f02ae023c006400f80120a0c002400d800a167c529868d13ed002e06b80028013000c00286850046001c07380090c2e02c406080af0076256436c80dd0242039400581810659002e0038009000602bc3a989071612030436c81210076046c52285a5002d002600180070012055c0478103000e000c004816b0e9206043bd80e701b21d0c0b08d1d070e02ec2ab80e901de122412581b2801305ac005802300060024119864f000a1d4c68e8907121e05645ad8b55126629142db800d073e0154475868f0662181c1378525004e00a431a400d804616dc3a9890f16aa) (q (ReplayFast.packedGroup 3 0x2c0f3800d0462001c04780cf047e04ba006c009004a00040058009000a1adc11f825902ae00040f3825d01f9002e0028009015a001a004c009000a00340ab40098016000c000800502ae00241ae400d80020272004c001000a055c293800904620734306800d03ce03d40c480cf000e00140378733000a001c3e180090a3615ac09c8eba801b000400281570a4e001c00480ab0376052c091400b80d6001a004c001000a1f14004800700d6002c11f877b02a6036c0a383ed02be03940ae812719d200fc13b400b80020734004804f0476001c002815700d60994263886f17e2079a004c001039a001430681570a4e) (ReplayFast.packedGroup 0 0x8003000e07cc2d281570009001e00480d70002001412c800902ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456925 : (runProg 6 (evenMask 217) (s2456925,get4 s2456925 0) p2456925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h43 h44 h46 h53 h58 h59 h61 h63 h64 h91 h100 h107 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u110 := (R u46 Z2329 46)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456925 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z4047 u63 63),Z882,Z882⟩,Z1587,(R Z2487 u110 110)⟩,⟨⟨(R u71 Z311 71),Z3598,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1065 6),(R u100 Z1778 100),Z2645⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3841,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u121 Z1249 121),(R u71 Z2003 71),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z723 71),Z3957,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1478,Z2276,Z3158⟩⟩,⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨(R u27 Z916 27),Z4084,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1627,(R Z2537 u117 117)⟩,⟨⟨(R u1 Z379 1),Z3651,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),(R u100 Z1842 100),Z2682⟩,⟨⟨Z575,Z3879,Z575,Z575⟩,Z1298,(R u57 Z2070 57),(R u120 Z2909 120)⟩,⟨⟨Z769,Z3979,Z769,Z769⟩,Z1497,(R u46 Z2333 46),Z3252⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3500,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z973 u28 28),Z4120,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u65 Z1670 65),Z2583⟩,⟨⟨Z433,Z3722,Z433,Z433⟩,(R u71 Z1144 71),(R (R Z1902 u69 69) u117 117),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z622,Z3912,Z622,Z622⟩,Z1412,(R u46 Z2124 46),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z802 1),Z4001,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,(R u43 Z2383 43),Z3297⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3563,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z4151,Z1002,Z1002⟩,(R u100 Z1722 100),(R Z2616 u59 59)⟩,⟨⟨Z466,Z3783,Z466,Z466⟩,(R u120 Z1198 120),Z1958,Z2796⟩,⟨⟨(R u70 Z670 70),Z3936,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1429,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3095⟩,⟨⟨Z850,Z4024,Z850,Z850⟩,(R u27 Z1540 27),(R Z2433 u107 107),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z4054,Z892,Z892⟩,(R (R Z1610 u28 28) u64 64),(R u57 Z2496 57)⟩,⟨⟨Z315,Z3613,Z315,Z315⟩,(R u6 Z1074 6),(R u100 Z1827 100),Z2651⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3860,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u121 Z1261 121),(R (R Z2034 u36 36) u56 56),(R u120 Z2894 120)⟩,⟨⟨(R u71 Z730 71),Z3963,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1482,Z2289,(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3437,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4091,Z931,Z931⟩,Z1635,Z2551⟩,⟨⟨(R u65 Z399 65),Z3689,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1113 7),(R u100 Z1849 100),(R u120 Z2686 120)⟩,⟨⟨Z579,Z3898,Z579,Z579⟩,(R Z1317 u122 122),(R u57 (R u43 Z2078 43) 57),(R u57 Z2927 57)⟩,⟨⟨Z777,Z3983,Z777,Z777⟩,Z1505,(R u46 Z2337 46),Z3258⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3510,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z978,Z4133,Z978,Z978⟩,(R u65 Z1679 65),(R Z2591 u122 122)⟩,⟨⟨Z442,Z3750,Z442,Z442⟩,(R u71 Z1152 71),(R u46 (R u6 Z1914 6) 46),(R u53 Z2758 53)⟩,⟨⟨(R Z631 u69 69),Z3918,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1416,Z2147,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z821 65),Z4009,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,(R u43 Z2395 43),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3569,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u53 Z1013 53),(R Z4157 u63 63),(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u100 Z1731 100),(R Z2620 u59 59)⟩,⟨⟨Z472,Z3789,Z472,Z472⟩,(R u120 Z1207 120),(R u7 Z1973 7),(R u53 Z2818 53)⟩,⟨⟨Z686,Z3940,Z686,Z686⟩,(R Z1450 u61 61),(R (R u43 Z2196 43) u59 59),(R Z3100 u122 122)⟩,⟨⟨Z858,Z4030,Z858,Z858⟩,Z1562,(R (R Z2460 u44 44) u64 64),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z4060,Z897,Z897⟩,Z1616,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3619,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1086 70),(R u100 Z1833 100),(R u120 Z2674 120)⟩,⟨⟨Z557,Z3864,Z557,Z557⟩,Z1277,(R u120 (R u100 Z2043 100) 120),(R u120 Z2899 120)⟩,⟨⟨Z745,Z3967,Z745,Z745⟩,Z1487,(R Z2324 u110 110),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3470,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z950 u91 91),Z4096,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1639,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z409 65),Z3708,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1122 7),(R u53 Z1860 53),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z599,Z3902,Z599,Z599⟩,(R Z1321 u122 122),(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨⟨Z786,Z3989,Z786,Z786⟩,Z1510,(R u46 Z2342 46),Z3262⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3519,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z985,(R Z4139 u63 63),Z985,Z985⟩,Z1687,Z2598⟩,⟨⟨Z450,Z3758,Z450,Z450⟩,Z1158,(R u46 (R u6 Z1925 6) 46),(R u53 Z2762 53)⟩,⟨⟨(R u6 Z647 6),Z3924,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1420,(R Z2165 u110 110),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z4013 u63 63),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1530,Z2412,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3575,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1032,Z1746,Z2637⟩,⟨⟨(R u27 Z480 27),Z3806,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1223 57),(R u7 Z1978 7),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z700 7),Z3944,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,(R u100 Z2263 100),(R Z3104 u122 122)⟩,⟨⟨Z868,Z4035,Z868,Z868⟩,Z1570,Z2469,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z903 27),Z4079,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1622,(R u121 Z2522 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3632,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1095 70),(R u100 Z1838 100),(R u120 Z2678 120)⟩,⟨⟨Z567,Z3874,Z567,Z567⟩,(R (R Z1293 u28 28) u58 58),(R u120 Z2051 120),(R u120 Z2905 120)⟩,⟨⟨Z755,Z3975,Z755,Z755⟩,Z1492,Z2328,Z3244⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3486,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,Z4114,Z957,Z957⟩,(R u1 Z1649 1),Z2568⟩,⟨⟨Z421,Z3716,Z421,Z421⟩,(R u7 Z1129 7),Z1880,(R u53 Z2707 53)⟩,⟨⟨Z610,Z3906,Z610,Z610⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨Z792,Z3997,Z792,Z792⟩,Z1514,(R u46 Z2348 46),Z3293⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3545,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z4145,Z998,Z998⟩,(R Z1715 u36 36),Z2606⟩,⟨⟨Z457,Z3775,Z457,Z457⟩,(R Z1186 u56 56),(R u70 Z1944 70),(R u120 Z2791 120)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3928,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1424 u91 91),(R (R Z2169 u110 110) u122 122),Z3083⟩,⟨⟨Z840,Z4018,Z840,Z840⟩,(R u27 Z1535 27),Z2424,Z3309⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3589,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1054 u69 69) u117 117),(R u43 Z1763 43),Z2641⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3835,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1997 71),Z2850⟩,⟨⟨(R u71 Z714 71),Z3951,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R u100 Z2267 100),(R u121 Z3143 121)⟩,⟨⟨Z875,Z4041,Z875,Z875⟩,(R Z1582 u91 91),(R Z2483 u110 110),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z884,Z4049,Z884,Z884⟩,Z1589,Z2488⟩,⟨⟨(R u71 Z312 71),Z3602,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),Z1784,Z2646⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3854,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u121 Z1251 121),(R u71 Z2004 71),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1479,(R u46 Z2277 46),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3417,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z921,Z4087,Z921,Z921⟩,Z1628,Z2541⟩,⟨⟨(R u1 Z382 1),Z3661,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1103 70),(R u100 Z1846 100),(R u100 Z2683 100)⟩,⟨⟨Z576,Z3881,Z576,Z576⟩,Z1306,(R u57 Z2072 57),(R u120 Z2910 120)⟩,⟨⟨Z771,Z3980,Z771,Z771⟩,Z1499,(R u46 Z2334 46),Z3254⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3501,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z975 u28 28),Z4121,(R Z975 u28 28),(R Z975 u28 28)⟩,(R u65 Z1673 65),Z2586⟩,⟨⟨Z434,Z3724,Z434,Z434⟩,(R u71 Z1146 71),(R (R Z1904 u69 69) u117 117),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z625,Z3913,Z625,Z625⟩,Z1413,Z2126,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z804 1),Z4002,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1520,(R u43 Z2387 43),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3564,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,(R Z4152 u63 63),Z1003,Z1003⟩,Z1724,Z2617⟩,⟨⟨Z468,Z3784,Z468,Z468⟩,Z1200,(R u7 Z1965 7),Z2797⟩,⟨⟨(R u70 Z673 70),(R Z3937 u63 63),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3097⟩,⟨⟨Z852,Z4025,Z852,Z852⟩,(R u27 Z1545 27),(R Z2434 u107 107),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z4055,Z894,Z894⟩,(R (R Z1612 u28 28) u64 64),(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1076 6),(R u100 Z1828 100),Z2656⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3861,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1263 u91 91),(R u100 Z2038 100),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z732 71),Z3964,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1483,(R Z2302 u61 61),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3439,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z4093,Z937,Z937⟩,Z1636,Z2557⟩,⟨⟨(R u65 Z402 65),Z3690,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1116 7),(R u100 Z1850 100),(R u100 Z2687 100)⟩,⟨⟨Z580,Z3899,Z580,Z580⟩,(R Z1318 u122 122),(R u57 (R u43 Z2080 43) 57),(R u57 Z2928 57)⟩,⟨⟨Z778,Z3984,Z778,Z778⟩,Z1506,(R u46 Z2339 46),Z3259⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3512,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z979,Z4134,Z979,Z979⟩,(R u65 Z1682 65),(R Z2592 u122 122)⟩,⟨⟨Z443,Z3753,Z443,Z443⟩,(R u71 Z1153 71),(R u46 (R u6 Z1920 6) 46),(R u53 Z2759 53)⟩,⟨⟨Z633,Z3921,Z633,Z633⟩,Z1417,Z2152,(R (R Z3050 u91 91) u107 107)⟩,⟨⟨(R u65 Z824 65),Z4010,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,(R Z2406 u63 63),Z3302⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3570,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u53 Z1019 53),Z4165,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1733 100),Z2627⟩,⟨⟨Z473,Z3800,Z473,Z473⟩,Z1210,(R u7 Z1974 7),(R u53 Z2819 53)⟩,⟨⟨(R u7 Z691 7),Z3941,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),(R u100 Z2260 100),(R Z3101 u122 122)⟩,⟨⟨Z860,(R Z4031 u63 63),Z860,Z860⟩,Z1563,Z2466,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4061,Z898,Z898⟩,Z1619,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3620,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1089 70),(R u100 Z1834 100),Z2675⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,Z1286,(R u120 Z2045 120),(R u120 Z2900 120)⟩,⟨⟨Z746,Z3968,Z746,Z746⟩,Z1488,(R Z2325 u110 110),Z3239⟩⟩,⟨⟨⟨Z88,Z3472,Z88,Z88⟩,⟨Z951,Z4099,Z951,Z951⟩,Z1640,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z411 65),Z3712,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1124 7),(R u53 Z1866 53),(R u120 Z2691 120)⟩,⟨⟨(R Z602 u5 5),Z3903,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1333 27),(R u121 Z2098 121),(R u121 Z2937 121)⟩,⟨⟨Z787,Z3990,Z787,Z787⟩,Z1511,(R u46 Z2343 46),Z3263⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3521,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z986,Z4140,Z986,Z986⟩,Z1693,Z2600⟩,⟨⟨Z451,Z3760,Z451,Z451⟩,Z1163,(R u70 Z1935 70),Z2770⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3925,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1421,(R (R Z2166 u110 110) u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z832 65),(R Z4014 u63 63),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1532,Z2416,Z3306⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3577,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1035,(R u43 Z1757 43),Z2638⟩,⟨⟨(R u43 Z481 43),Z3823,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1225 57),(R u71 Z1988 71),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z703 7),Z3946,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R u100 Z2264 100),(R u121 Z3132 121)⟩,⟨⟨Z871,Z4037,Z871,Z871⟩,Z1575,Z2470,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3408,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4081,Z905,Z905⟩,Z1623,(R u121 Z2523 121)⟩,⟨⟨Z368,Z3635,Z368,Z368⟩,(R u70 Z1097 70),(R u100 Z1839 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z569,Z3875,Z569,Z569⟩,(R Z1294 u58 58),(R u120 (R u100 Z2054 100) 120),(R u120 Z2906 120)⟩,⟨⟨Z758,Z3976,Z758,Z758⟩,Z1493,(R u46 Z2330 46),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4115,Z958,Z958⟩,(R u1 Z1653 1),Z2570⟩,⟨⟨Z424,Z3718,Z424,Z424⟩,(R u7 Z1130 7),Z1883,(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z612,Z3907,Z612,Z612⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2112 u107 107),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z795 1),Z3998,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R u46 Z2351 46),Z3294⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3546,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,(R Z4146 u63 63),Z999,Z999⟩,(R Z1716 u36 36),Z2610⟩,⟨⟨Z459,Z3776,Z459,Z459⟩,(R u120 Z1193 120),(R u70 Z1947 70),(R u120 Z2792 120)⟩,⟨⟨(R u70 Z661 70),Z3933,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1425 u91 91),(R u43 Z2183 43),Z3085⟩,⟨⟨Z845,Z4019,Z845,Z845⟩,Z1536,(R Z2429 u107 107),(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3591,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1055 u69 69) u117 117),(R Z1769 u36 36),Z2642⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3837,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1999 71),(R Z2858 u117 117)⟩,⟨⟨(R u71 Z717 71),Z3952,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1475,Z2268,(R u121 Z3144 121)⟩,⟨⟨Z876,Z4042,Z876,Z876⟩,(R Z1583 u91 91),(R Z2484 u110 110),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z4050,Z886,Z886⟩,Z1590,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z313 71),Z3606,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1071 6),(R Z1798 u107 107),Z2647⟩,⟨⟨Z527,Z3858,Z527,Z527⟩,(R u121 Z1252 121),Z2005,(R u120 Z2890 120)⟩,⟨⟨(R u71 Z727 71),Z3961,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1480,(R u46 Z2281 46),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3432,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z4088,Z925,Z925⟩,Z1629,Z2545⟩,⟨⟨Z391,Z3663,Z391,Z391⟩,Z1105,(R u100 Z1847 100),(R u120 Z2684 120)⟩,⟨⟨Z577,Z3896,Z577,Z577⟩,Z1307,(R u57 Z2074 57),(R u120 Z2911 120)⟩,⟨⟨Z772,Z3981,Z772,Z772⟩,Z1500,(R u46 Z2335 46),Z3256⟩⟩,⟨⟨⟨Z141,Z3505,Z141,Z141⟩,⟨(R Z976 u28 28),(R Z4122 u63 63),(R Z976 u28 28),(R Z976 u28 28)⟩,(R u65 Z1675 65),(R Z2588 u122 122)⟩,⟨⟨Z437,Z3739,Z437,Z437⟩,(R u71 Z1148 71),Z1905,(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R Z627 u69 69),Z3914,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1414,(R u46 Z2135 46),(R u121 Z3026 121)⟩,⟨⟨(R u1 Z806 1),Z4003,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1522,(R u43 Z2389 43),(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3566,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z4155,Z1004,Z1004⟩,Z1727,(R Z2618 u59 59)⟩,⟨⟨Z469,Z3786,Z469,Z469⟩,(R u120 Z1202 120),(R u7 Z1968 7),(R Z2804 u117 117)⟩,⟨⟨(R u70 Z676 70),(R Z3938 u63 63),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3098⟩,⟨⟨Z854,Z4026,Z854,Z854⟩,(R u27 Z1546 27),Z2435,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z4056,Z895,Z895⟩,(R (R Z1613 u28 28) u64 64),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1077 6),(R u100 Z1829 100),Z2662⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3862,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1269,(R u120 Z2040 120),(R u120 Z2896 120)⟩,⟨⟨Z735,Z3965,Z735,Z735⟩,Z1485,Z2315,(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z945 u91 91),Z4094,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1637,Z2560⟩,⟨⟨(R u65 Z403 65),Z3696,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1118 7),(R u100 Z1851 100),Z2688⟩,⟨⟨Z590,Z3900,Z590,Z590⟩,(R Z1319 u122 122),(R u57 Z2081 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z781,Z3987,Z781,Z781⟩,Z1508,(R u46 Z2340 46),Z3260⟩⟩,⟨⟨⟨Z188,Z3515,Z188,Z188⟩,⟨Z980,Z4137,Z980,Z980⟩,(R u65 Z1684 65),(R Z2593 u122 122)⟩,⟨⟨Z446,Z3756,Z446,Z446⟩,(R u71 Z1155 71),(R u46 (R u6 Z1923 6) 46),(R u53 Z2760 53)⟩,⟨⟨(R u6 Z635 6),Z3922,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1418,Z2158,Z3052⟩,⟨⟨(R u65 Z826 65),Z4011,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1528,Z2410,Z3303⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3572,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u53 Z1022 53),(R Z4166 u63 63),(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1736,Z2632⟩,⟨⟨Z474,Z3803,Z474,Z474⟩,Z1216,(R u7 Z1976 7),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z694 7),Z3942,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),Z2261,(R Z3102 u122 122)⟩,⟨⟨Z863,Z4032,Z863,Z863⟩,Z1564,Z2467,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z900 27),(R Z4062 u63 63),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1620,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3623,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1091 70),(R u100 Z1836 100),(R u100 Z2676 100)⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,(R (R Z1291 u28 28) u58 58),(R u100 Z2048 100),(R u120 Z2902 120)⟩,⟨⟨Z749,Z3973,Z749,Z749⟩,Z1490,(R Z2326 u110 110),Z3241⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3479,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z4100,Z952,Z952⟩,(R u1 Z1644 1),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z412 65),Z3713,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1126 7),(R u53 Z1869 53),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z607,Z3904,Z607,Z607⟩,(R u27 Z1334 27),(R u121 Z2100 121),(R u121 Z2938 121)⟩,⟨⟨Z789,Z3993,Z789,Z789⟩,Z1512,(R u46 Z2345 46),Z3291⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3524,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z4141,Z988,Z988⟩,Z1701,Z2601⟩,⟨⟨Z453,Z3762,Z453,Z453⟩,Z1168,(R u70 Z1938 70),Z2771⟩,⟨⟨(R u6 Z650 6),Z3926,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1422 u91 91),(R Z2167 u122 122),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z834 65),Z4015,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1533,Z2418,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3578,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1041,Z1758,Z2639⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3830,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 Z1226 57),(R u71 Z1993 71),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z704 7),Z3947,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1460,Z2265,(R u121 Z3137 121)⟩,⟨⟨Z872,Z4039,Z872,Z872⟩,Z1576,Z2471,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z907 27),Z4082,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1624,(R u121 Z2528 121)⟩,⟨⟨(R u1 Z370 1),Z3641,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1099 70),(R u100 Z1840 100),(R u120 Z2680 120)⟩,⟨⟨Z570,Z3876,Z570,Z570⟩,(R (R Z1295 u28 28) u58 58),Z2064,(R u120 Z2907 120)⟩,⟨⟨Z760,(R Z3977 u63 63),Z760,Z760⟩,Z1494,(R u46 Z2331 46),Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3491,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z963,Z4116,Z963,Z963⟩,(R u1 Z1655 1),Z2573⟩,⟨⟨Z425,Z3719,Z425,Z425⟩,(R u71 Z1139 71),Z1889,(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z613,Z3908,Z613,Z613⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2117,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z798 1),Z3999,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R u46 Z2354 46),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3547,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z4147,Z1000,Z1000⟩,(R u100 Z1720 100),Z2613⟩,⟨⟨Z460,Z3778,Z460,Z460⟩,Z1194,(R u70 Z1950 70),(R u120 Z2793 120)⟩,⟨⟨(R u70 Z664 70),Z3934,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1426 u91 91),(R u43 Z2185 43),Z3087⟩,⟨⟨Z847,Z4021,Z847,Z847⟩,Z1537,(R Z2430 u107 107),Z3313⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3593,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1057,(R u100 Z1773 100),Z2643⟩,⟨⟨Z501,Z3839,Z501,Z501⟩,(R u57 Z1234 57),(R u71 Z2000 71),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z720 71),Z3953,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1476,(R u100 Z2269 100),(R u121 Z3150 121)⟩,⟨⟨Z878,Z4045,Z878,Z878⟩,(R Z1585 u91 91),(R Z2485 u110 110),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z4052,Z889,Z889⟩,(R (R Z1609 u28 28) u64 64),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3610,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1073 6),(R u100 Z1826 100),Z2649⟩,⟨⟨(R Z548 u28 28),Z3859,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u121 Z1260 121),Z2011,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z729 71),Z3962,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R u46 Z2283 46),Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3433,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,(R Z4089 u63 63),Z928,Z928⟩,Z1634,Z2548⟩,⟨⟨(R u65 Z396 65),Z3670,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1110,(R u100 Z1848 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z578,Z3897,Z578,Z578⟩,Z1312,(R u57 (R u43 Z2076 43) 57),(R u57 Z2926 57)⟩,⟨⟨Z775,Z3982,Z775,Z775⟩,Z1502,(R u46 Z2336 46),Z3257⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3509,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z977 u28 28),Z4132,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u65 Z1676 65),(R Z2589 u122 122)⟩,⟨⟨Z440,Z3746,Z440,Z440⟩,(R u71 Z1150 71),(R u6 Z1912 6),Z2753⟩,⟨⟨(R Z628 u69 69),Z3917,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,(R (R Z2141 u44 44) u58 58),(R u121 Z3027 121)⟩,⟨⟨Z814,Z4004,Z814,Z814⟩,Z1523,(R u43 Z2393 43),Z3300⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3568,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u53 Z1011 53),Z4156,(R u53 Z1011 53),(R u53 Z1011 53)⟩,(R u100 Z1730 100),(R Z2619 u59 59)⟩,⟨⟨Z471,Z3787,Z471,Z471⟩,(R u120 Z1204 120),(R u7 Z1971 7),Z2806⟩,⟨⟨(R Z682 u110 110),Z3939,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1449,(R (R (R u43 Z2195 43) u44 44) u59 59),(R Z3099 u122 122)⟩,⟨⟨Z856,Z4029,Z856,Z856⟩,(R Z1558 u63 63),(R u46 Z2439 46),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4057,Z896,Z896⟩,Z1614,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1079,(R u100 Z1830 100),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3863,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1274,(R u100 Z2042 100),(R u120 Z2897 120)⟩,⟨⟨Z739,Z3966,Z739,Z739⟩,Z1486,(R Z2323 u110 110),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3446,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z949 u91 91),Z4095,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1638,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z405 65),Z3707,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),Z1852,(R u100 Z2689 100)⟩,⟨⟨Z596,Z3901,Z596,Z596⟩,(R Z1320 u122 122),(R u57 Z2083 57),(R u121 Z2935 121)⟩,⟨⟨Z784,Z3988,Z784,Z784⟩,Z1509,(R u46 Z2341 46),Z3261⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3517,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z982,Z4138,Z982,Z982⟩,(R u65 Z1685 65),Z2594⟩,⟨⟨Z448,Z3757,Z448,Z448⟩,(R u71 Z1156 71),(R u6 Z1924 6),(R u53 Z2761 53)⟩,⟨⟨(R u6 Z644 6),Z3923,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1419,(R (R Z2164 u110 110) u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4012,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1529,Z2411,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3574,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),(R Z4167 u63 63),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1744,Z2633⟩,⟨⟨(R u43 Z478 43),Z3805,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1977 7),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z697 7),Z3943,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1455,Z2262,Z3103⟩,⟨⟨Z866,Z4034,Z866,Z866⟩,Z1569,Z2468,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4077,Z902,Z902⟩,Z1621,(R u121 Z2516 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3627,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1093 70),(R u100 Z1837 100),Z2677⟩,⟨⟨Z566,Z3873,Z566,Z566⟩,(R (R Z1292 u28 28) u58 58),(R u120 (R u100 Z2049 100) 120),(R u120 Z2903 120)⟩,⟨⟨Z751,Z3974,Z751,Z751⟩,Z1491,(R Z2327 u110 110),Z3243⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3483,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,(R Z4101 u63 63),Z954,Z954⟩,(R u1 Z1647 1),(R Z2567 u58 58)⟩,⟨⟨Z417,Z3715,Z417,Z417⟩,(R u7 Z1127 7),(R Z1874 u5 5),(R u100 Z2693 100)⟩,⟨⟨Z609,Z3905,Z609,Z609⟩,(R u27 Z1336 27),(R u121 Z2107 121),(R u121 Z2939 121)⟩,⟨⟨Z791,Z3994,Z791,Z791⟩,Z1513,(R u46 Z2346 46),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3531,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z994,Z4144,Z994,Z994⟩,Z1710,Z2604⟩,⟨⟨Z454,Z3763,Z454,Z454⟩,Z1174,(R u70 Z1941 70),(R u120 Z2790 120)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3927,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1423 u91 91),(R (R Z2168 u110 110) u122 122),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4016,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1534,Z2422,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3579,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1053 u69 69) u117 117),(R u43 Z1760 43),Z2640⟩,⟨⟨(R u27 Z486 27),Z3833,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1994 71),Z2849⟩,⟨⟨(R u7 Z706 7),Z3948,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,(R u100 Z2266 100),(R u121 Z3138 121)⟩,⟨⟨Z873,Z4040,Z873,Z873⟩,(R Z1581 u91 91),(R Z2482 u110 110),Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z913 27),Z4083,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1626,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z376 1),Z3645,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1100 70),(R u100 Z1841 100),(R u100 Z2681 100)⟩,⟨⟨Z574,Z3877,Z574,Z574⟩,Z1296,(R u57 (R u43 Z2067 43) 57),(R u120 Z2908 120)⟩,⟨⟨Z761,(R Z3978 u63 63),Z761,Z761⟩,Z1496,(R u46 Z2332 46),Z3251⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3495,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z972 u28 28),Z4117,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1661,Z2577⟩,⟨⟨Z431,Z3721,Z431,Z431⟩,(R u71 Z1142 71),(R (R Z1901 u69 69) u117 117),(R u53 Z2723 53)⟩,⟨⟨Z616,Z3911,Z616,Z616⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u46 Z2122 46),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z800 1),Z4000,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1518,Z2382,Z3296⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3550,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z4150,Z1001,Z1001⟩,(R u100 Z1721 100),(R Z2615 u59 59)⟩,⟨⟨Z463,Z3780,Z463,Z463⟩,(R u120 Z1196 120),(R Z1952 u110 110),(R u120 Z2794 120)⟩,⟨⟨(R u70 Z667 70),Z3935,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R u43 Z2188 43),Z3088⟩,⟨⟨Z849,Z4023,Z849,Z849⟩,(R u27 Z1539 27),(R Z2431 u107 107),Z3317⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3596,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1060 6),(R u100 Z1775 100),Z2644⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3840,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u57 Z1235 57),(R u71 Z2002 71),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z721 71),Z3954,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1477,(R Z2272 u107 107),(R Z3155 u117 117)⟩,⟨⟨Z880,Z4046,Z880,Z880⟩,(R Z1586 u91 91),Z2486,Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456925 ok2456925)
