import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 123155503644696) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 53332690034775)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 1785946) (lf 11879686309) (lf 11879686309)) (lf 119310502109321) (lf 811075)) (node (node (lf 32437539397651) (lf 3162431) (lf 32437539397651) (lf 32437539397651)) (lf 103916265447589) (lf 16040714443) (lf 130857655943338)) (node (node (lf 1297089471455674396) (lf 3506533) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 11584825526706189451290) (lf 1540278906820018198) (lf 140203773485231))) (node (node (node (lf 13423149193) (lf 17249067199) (lf 13423149193) (lf 13423149193)) (node (lf 128104447402121) (lf 125355600674856) (lf 128104447402121) (lf 128104447402121)) (lf 117111478853827) (lf 105784551419033653416149022)) (node (node (lf 47832446984211) (lf 3244315) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 113813212455107) (lf 130307497435301)) (node (node (lf 120409073868947) (lf 3424585) (lf 120409073868947) (lf 120409073868947)) (lf 34638307581975) (lf 114912858317001) (lf 68726792429613)) (node (node (lf 3422904355) (lf 3342701) (lf 3422904355) (lf 3422904355)) (lf 68723570860061) (lf 123709622493337) (lf 132507057856721))) (node (node (node (lf 13825851550) (lf 1157564759124410592) (lf 13825851550) (lf 13825851550)) (node (lf 10994736874783114616866) (lf 131953475846196) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 9371954918371161194702)) (node (node (lf 963870386419851410) (lf 3457321) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1369121227842879528) (lf 136353804124246) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 6241755211) (lf 136904835899593)) (node (node (lf 10537361557) (lf 3424597) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 5704933443) (lf 139104396091565)) (node (node (lf 10773348923201055662114) (lf 3375481) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1135011022027194524) (lf 51133398278219) (lf 811059))) (node (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 139650191573046) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 119309428007063) (lf 3522869) (lf 119309428007063) (lf 119309428007063)) (node (lf 3691405347) (lf 128658162139236) (lf 3691405347) (lf 3691405347)) (lf 5436465227) (lf 59930565173323)) (node (node (lf 6375858207) (lf 3277149) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 12544200348022960848916) (lf 69826572574799)) (node (node (lf 1368103) (lf 3359103) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 53332555816989) (lf 17249018089)))) (node (node (node (node (lf 1335443) (lf 17181941948) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 136349643374616) (lf 31338833174537) (lf 31338833174537)) (lf 1613893) (lf 53332690001999)) (node (node (lf 117110136316053) (lf 3522835) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 1966192) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3350935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366442524820) (lf 8781650092566125297862) (lf 62129722712141)) (node (node (lf 123705863938201) (lf 3424615) (lf 123705863938201) (lf 123705863938201)) (lf 103916399583387) (lf 14967038103) (lf 1144046262788145326))) (node (node (node (lf 147339658756124) (lf 17114718399) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521225897) (lf 138549740404776) (lf 128105521225897) (lf 128105521225897)) (lf 125908377182403) (lf 140202833862875)) (node (node (lf 87421443301523) (lf 3277089) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 129757741613220)) (node (node (lf 1286173) (lf 3195211) (lf 1286173) (lf 1286173)) (lf 11437260579666835849238) (lf 132506252353743) (lf 139104396091627)) (node (node (lf 11476967587) (lf 3375473) (lf 11476967587) (lf 11476967587)) (lf 11658900734477227884572) (lf 136904298930377) (lf 132507057660081))) (node (node (node (lf 3422724115) (lf 3162371) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 102266795671606) (lf 129204361732267) (lf 129204361732267)) (lf 5839069255) (lf 9371950412022486253726)) (node (node (lf 31337759301653) (lf 3244331) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849709) (lf 125358956118106) (lf 132503030849709) (lf 132503030849709)) (lf 7315529805) (lf 136905372803241)) (node (node (lf 12684861589) (lf 3359063) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 5839151123) (lf 9298240007368016167084)) (node (node (lf 99517413499043) (lf 3473785) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 12765570287955624935450) (lf 2040023))) (node (node (node (lf 46732801122323) (lf 3211529) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009387) (lf 117660227125306) (lf 4094009387) (lf 4094009387)) (lf 12101424440460528091144) (lf 141302345375905)) (node (node (lf 101715094446217) (lf 3473719) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482805) (lf 139653278580836) (lf 1482805) (lf 1482805)) (lf 5302214727) (lf 13355938164705535475754)) (node (node (lf 14966595743) (lf 3277151) (lf 14966595743) (lf 14966595743)) (lf 1116994424628641944) (lf 118761551593620) (lf 7449960495)) (node (node (lf 3154436131) (lf 3473791) (lf 3154436131) (lf 3154436131)) (lf 1144019321196298398) (lf 68725718605901) (lf 16712016057)))) (node (node (node (node (lf 1122313) (lf 69826438225983) (lf 1122313) (lf 1122313)) (node (lf 10920724715757726105608) (lf 100066832859176) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042021443) (lf 69825498701855)) (node (node (lf 954862087519248530) (lf 3277077) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288719403) (lf 116561655005256) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443769480) (lf 1603340847750594628)) (node (node (lf 102815008792731) (lf 3195205) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 62128917192783) (lf 68726792478797)) (node (node (lf 123156108116120) (lf 3359083) (lf 123156108116120) (lf 123156108116120)) (lf 855787295844155546) (lf 136903762043093) (lf 62129856946225))) (node (node (node (lf 13691617436) (lf 141304359002353) (lf 13691617436) (lf 13691617436)) (node (lf 8560118005452542083208) (lf 1474612) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377247941) (lf 123710025162911)) (node (node (lf 118209782161559) (lf 3178789) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452267) (lf 136353669906516) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 196819964149830)) (node (node (lf 6241361947) (lf 3178833) (lf 6241361947) (lf 6241361947)) (lf 12416639127) (lf 132506252353737) (lf 130307900350669)) (node (node (lf 29139809902627) (lf 3482023) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 9150593986187843240136) (lf 141303419117745))) (node (node (node (lf 5570224147) (lf 3227907) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 117659958689846) (lf 102816082649251) (lf 102816082649251)) (lf 113812943986883) (lf 1585320401457348688)) (node (node (lf 10330428896601853558792) (lf 3211569) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 131953275027628) (lf 138553095848026) (lf 131953275027628) (lf 131953275027628)) (lf 14027432139) (lf 1117024664621449384)) (node (node (lf 2214846487) (lf 3490135) (lf 2214846487) (lf 2214846487)) (lf 101717107974313) (lf 1744981) (lf 9298240007367613317292)) (node (node (lf 125905692598437) (lf 3219847) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 14899962058) (lf 1761463))) (node (node (node (lf 46732801187861) (lf 3195149) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 128655343566906) (lf 7315267629) (lf 7315267629)) (lf 128106595147973) (lf 1153045214564843680)) (node (node (lf 119309428007049) (lf 3359035) (lf 119309428007049) (lf 119309428007049)) (node (lf 33538661834773) (lf 139653681234026) (lf 33538661834773) (lf 33538661834773)) (lf 7449731143) (lf 131407546245323)) (node (node (lf 12819095703) (lf 3408225) (lf 12819095703) (lf 12819095703)) (lf 34638710399003) (lf 118761551593620) (lf 8523735087)) (node (node (lf 96218610196643) (lf 98966247473176) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 53332555767837) (lf 141303956054201)))) (node (node (node (node (lf 145140367032329) (lf 1720444884026638398) (lf 145140367032329) (lf 145140367032329)) (node (lf 101716705222823) (lf 116559507521576) (lf 101716705222823) (lf 101716705222823)) (lf 55531042086981) (lf 69825364451407)) (node (node (lf 47830433718291) (lf 3424537) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (lf 58829979639883) (lf 1603340847750348836)) (node (node (lf 120409073885339) (lf 3227975) (lf 120409073885339) (lf 120409073885339)) (lf 31339772698647) (lf 62128917192777) (lf 62129722662957)) (node (node (lf 3422855203) (lf 3178861) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 123709622509721) (lf 1657386792527724592))) (node (node (node (lf 148439304618014) (lf 141304224751841) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831877675) (lf 119858847760436) (lf 58827831877675) (lf 58827831877675)) (lf 1026937276964839618) (lf 140202699612375)) (node (node (lf 819742003801809042) (lf 3227943) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8781505959783715651750) (lf 123159664394326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053962173398212802) (lf 1612349146315407398)) (node (node (lf 4093878293) (lf 3195219) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 1080987069898670280) (lf 139104396091621)) (node (node (lf 55528357437477) (lf 3473779) (lf 55528357437477) (lf 55528357437477)) (lf 851282596235411612) (lf 9150593986187708924056) (lf 9445818464107209818288))) (node (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 128655075131446) (lf 837765199746654370) (lf 837765199746654370)) (lf 117661167575234) (lf 123710025179345)) (node (node (lf 119307280507029) (lf 3391797) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959857203) (lf 131956428636256) (lf 3959857203) (lf 3959857203)) (lf 15906513101) (lf 1925227)) (node (node (lf 4228112411) (lf 3440987) (lf 4228112411) (lf 4228112411)) (lf 136901614297241) (lf 51132995510293) (lf 62129856929871)) (node (node (lf 1026915284316102818) (lf 3441021) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 105015911309471) (lf 122060489179290) (lf 25233924152))) (node (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 139650460008506) (lf 11879686315) (lf 11879686315)) (lf 119311039013061) (lf 7181475939)) (node (node (lf 7969822186296669536392) (lf 3178813) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608782356) (lf 138555109113976) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966989007) (lf 130857723322570)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (lf 34638576115739) (lf 47834326425623) (lf 132507192090799)) (node (node (lf 95668787273890) (lf 109961363914776) (lf 95668787273890) (lf 95668787273890)) (lf 5033746499) (lf 68725718556701) (lf 68726792364093))))) (node (node (node (node (node (lf 548883) (lf 141304224653501) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 125354526933016) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 53332690034767)) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 1835104) (lf 12685025453) (lf 12685025453)) (lf 128106595131529) (lf 811043)) (node (node (lf 50031738724379) (lf 3211583) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447573) (lf 14966972615) (lf 1941613)) (node (node (lf 88521357631641) (lf 3539301) (lf 88521357631641) (lf 88521357631641)) (lf 11584834533905444192282) (lf 1540282755446259734) (lf 1144046262788374734))) (node (node (node (lf 368669) (lf 141304358887647) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 128654135607336) (lf 128104984289445) (lf 128104984289445)) (lf 125907571876035) (lf 105785658228184424664121374)) (node (node (lf 47832447049751) (lf 3277083) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449600047) (lf 139651399532616) (lf 7449600047) (lf 7449600047)) (lf 120410416455883) (lf 129757943210180)) (node (node (lf 837756402579759250) (lf 3457353) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835947558) (lf 132505178595533) (lf 110016382146554406048989228)) (node (node (lf 6644129827) (lf 3162479) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 136903762026697) (lf 132507057856689))) (node (node (node (lf 1204243) (lf 1157564759124345056) (lf 1204243) (lf 1204243)) (node (lf 10994736881380318609451) (lf 136351522422836) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 4899528771) (lf 8265145767599913156766)) (node (node (lf 1253401) (lf 3522857) (lf 1253401) (lf 1253401)) (node (lf 1369155862660497452) (lf 138552827412566) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 7315497035) (lf 136904835899561)) (node (node (lf 12684861595) (lf 3473749) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 5704933395) (lf 139104127590605)) (node (node (lf 95119098552483) (lf 3408249) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 51133398278171) (lf 679987))) (node (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 1523770) (lf 1417261) (lf 1417261)) (lf 40136939708425) (lf 141302345490593)) (node (node (lf 88520954912905) (lf 3359031) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405331) (lf 131956697071716) (lf 3691405331) (lf 3691405331)) (lf 5436465223) (lf 59930565173291)) (node (node (lf 10805829787) (lf 3342685) (lf 10805829787) (lf 10805829787)) (lf 833265998702641304) (lf 1531274456545656852) (lf 69826572574767)) (node (node (lf 2751782947) (lf 3383707) (lf 2751782947) (lf 2751782947)) (lf 140200551833759) (lf 51133398294605) (lf 17249018073)))) (node (node (node (node (lf 1597587) (lf 16980476092) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 138548666662936) (lf 31339370061861) (lf 31339370061861)) (lf 46734143692867) (lf 69825498701911)) (node (node (lf 117110136348821) (lf 3178773) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 2031736) (lf 15906349229) (lf 15906349229)) (lf 7969930299079227113608) (lf 59930162520133)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167217803412) (lf 1712209) (lf 68726792478821)) (node (node (lf 88521290514584) (lf 3457383) (lf 88521290514584) (lf 88521290514584)) (lf 105015911211163) (lf 999917878962077846) (lf 1144045712696787118))) (node (node (node (lf 1417373) (lf 17114587327) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 139649252048936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747322053) (lf 123710025195679)) (node (node (lf 100615582834835) (lf 3359011) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 2214830107) (lf 3244363) (lf 2214830107) (lf 2214830107)) (lf 11437260579116744491030) (lf 123709085556937) (lf 132507057873101)) (node (node (lf 11476983971) (lf 3408241) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 123709622395033) (lf 141303419314385))) (node (node (node (lf 5570207763) (lf 3187075) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 1490998) (lf 102815948431523) (lf 102815948431523)) (lf 5839052867) (lf 1843297)) (node (node (lf 31337759301641) (lf 3309867) (lf 31337759301641) (lf 31337759301641)) (node (lf 132503030849705) (lf 128657491050586) (lf 132503030849705) (lf 132503030849705)) (lf 6241755205) (lf 132506789159081)) (node (node (lf 846764701413228692) (lf 3408215) (lf 846764701413228692) (lf 846764701413228692)) (lf 66524279119897) (lf 6107586627) (lf 8855504637150434525356)) (node (node (lf 125905692565667) (lf 3506553) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 12765561280206010400794) (lf 2039991))) (node (node (node (lf 29139004497941) (lf 3293449) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 119859250413626) (lf 7315234859) (lf 7315234859)) (lf 1477220814650114056) (lf 1153045214564909264)) (node (node (lf 119307280490633) (lf 3506487) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339638579237) (lf 131957099724906) (lf 31339638579237) (lf 31339638579237)) (lf 6375989323) (lf 13355938164705535279146)) (node (node (lf 10671579287) (lf 3318163) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 14497259668) (lf 69826438324303)) (node (node (lf 3691307043) (lf 3506559) (lf 3691307043) (lf 3691307043)) (lf 1144019321196232862) (lf 68725718605853) (lf 16711884985)))) (node (node (node (node (lf 40134926082057) (lf 210015244632158) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145800) (lf 102265856147496) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 46734412161093) (lf 52232909938767)) (node (node (lf 954862087519273109) (lf 3162391) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288719399) (lf 117661166649416) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443753096) (lf 1603340847750594596)) (node (node (lf 120407194837147) (lf 3227973) (lf 120407194837147) (lf 120407194837147)) (lf 31339772796951) (lf 53331750395977) (lf 68726792478765)) (node (node (lf 1335331) (lf 3391851) (lf 1335331) (lf 1335331)) (lf 103366643761306) (lf 119311441764505) (lf 1657386792662171728))) (node (node (node (lf 385055) (lf 141304359002337) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 109963242962996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 954875284611965122) (lf 140202833862863)) (node (node (lf 100615985488019) (lf 3195173) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226791) (lf 138552693194836) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 196819964149798)) (node (node (lf 2214830101) (lf 3211601) (lf 2214830101) (lf 2214830101)) (lf 12819292327) (lf 1008921229322191048) (lf 130307900350637)) (node (node (lf 55528088969251) (lf 3359091) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 9150593986187843240088) (lf 9445818464107210014928))) (node (node (node (lf 3422773267) (lf 3260675) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 119858981978166) (lf 129204361715875) (lf 129204361715875)) (lf 118210990497987) (lf 1585320401457348640)) (node (node (lf 10330428900450345598984) (lf 3309873) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 131953275027624) (lf 139652607492186) (lf 131953275027624) (lf 131953275027624)) (lf 13758980293) (lf 1080992018976014504)) (node (node (lf 4228128799) (lf 3539287) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 51132995625029) (lf 1957999)) (node (node (lf 125906229469349) (lf 3375485) (lf 125906229469349) (lf 125906229469349)) (lf 11732412989545260630046) (lf 14899962010) (lf 139654621479094))) (node (node (node (lf 10182836931263069331474) (lf 3244301) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094009381) (lf 131953878499386) (lf 4094009381) (lf 4094009381)) (lf 110514274869385) (lf 9445746397715736690848)) (node (node (lf 6789122479188201341064) (lf 3391803) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 136355548954736) (lf 29140480991253) (lf 29140480991253)) (lf 7449862223) (lf 131407546245291)) (node (node (lf 14966579351) (lf 3440993) (lf 14966579351) (lf 14966579351)) (lf 33539064487979) (lf 1761367) (lf 110621361578709332567638062)) (node (node (lf 100616656707747) (lf 100065759117336) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 68725987057741) (lf 136904835801273)))) (node (node (node (node (lf 110512261243017) (lf 1720444884026638398) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 117659019165736) (lf 128104984289447) (lf 128104984289447)) (lf 11953868503918762827842) (lf 69825364451359)) (node (node (lf 30238650343447) (lf 3490073) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 128656283091016) (lf 4228243499) (lf 4228243499)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 102815008776339) (lf 3342663) (lf 102815008776339) (lf 102815008776339)) (lf 34638307680295) (lf 12396644407632502292552) (lf 68727060930637)) (node (node (lf 6644080675) (lf 3195245) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 119311441666201) (lf 141303419363561))) (node (node (node (lf 1433759) (lf 141304224686305) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 123157382692916) (lf 58827831894059) (lf 58827831894059)) (lf 1026937276964864197) (lf 122610245099679)) (node (node (lf 963857191877664914) (lf 3309863) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1450033) (lf 125358687682646) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 136905372803301)) (node (node (lf 6241361941) (lf 3277139) (lf 6241361941) (lf 6241361941)) (lf 31339772813353) (lf 1080987069898653896) (lf 132507057823949)) (node (node (lf 55528894308389) (lf 3506547) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429913260) (lf 1794139) (lf 9445818464106941382832))) (node (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 131953610063926) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117661570236615) (lf 141302345490649)) (node (node (lf 88520954929289) (lf 3424565) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187619) (lf 136354475212896) (lf 3557187619) (lf 3557187619)) (lf 15906480325) (lf 61030211084387)) (node (node (lf 6375596059) (lf 3490139) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 1531274456545771588) (lf 8523751535)) (node (node (lf 1026919682362613922) (lf 3473789) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 140200551866551) (lf 53332555817045) (lf 25233924152))) (node (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 1638472) (lf 11611234469) (lf 11611234469)) (lf 128107132035269) (lf 6778806339)) (node (node (lf 7969822190145161576584) (lf 3195197) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363446580124630417428) (lf 139654620758136) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040730831) (lf 130857723322538)) (node (node (lf 53328528793625) (lf 3391845) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455804051498) (lf 52232641372183) (lf 140203907735759)) (node (node (lf 100066833784994) (lf 116558433779736) (lf 100066833784994) (lf 100066833784994)) (lf 5570617411) (lf 105180088500219139439820828) (lf 208915598770268))))) (node (node (node (node (node (lf 548899) (lf 17181941996) (lf 548899) (lf 548899)) (node (lf 31338833174565) (lf 128653061865496) (lf 31338833174565) (lf 31338833174565)) (lf 13624729795) (lf 69825498701915)) (node (node (lf 99516339658901) (lf 3326223) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 1867876) (lf 15906250925) (lf 15906250925)) (lf 128107668971721) (lf 7181459523)) (node (node (lf 50031738740763) (lf 3277119) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 16040714439) (lf 62129722712165)) (node (node (lf 123705863954589) (lf 3359079) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559979) (lf 12617996332616565440534) (lf 1144046262788374702))) (node (node (node (lf 630813) (lf 141304358756543) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 131952670539816) (lf 128105521160357) (lf 128105521160357)) (lf 117111747289283) (lf 123710025195735)) (node (node (lf 10256632915856673923090) (lf 3178785) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11879702699) (lf 117661971955796) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 129757943210148)) (node (node (lf 981871590655615122) (lf 3490121) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835947542) (lf 123709085573321) (lf 110016824881924623630434348)) (node (node (lf 87650737709102135901454371) (lf 3285391) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 119311307448473) (lf 141303419347153))) (node (node (node (lf 1543675923) (lf 1157564758855909600) (lf 1543675923) (lf 1543675923)) (node (lf 96218878664867) (lf 138550545711156) (lf 96218878664867) (lf 96218878664867)) (lf 47834058006599) (lf 9371954918371161194654)) (node (node (lf 18143619768341) (lf 3162411) (lf 18143619768341) (lf 18143619768341)) (node (lf 1369155862660481064) (lf 139652339056726) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 5436448837) (lf 128108474212521)) (node (node (lf 10805813397) (lf 3490133) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 6107619411) (lf 139104127590573)) (node (node (lf 99517145063587) (lf 3424633) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148527) (lf 12765570287955625001034) (lf 203416228479026))) (node (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703019) (lf 109963645616186) (lf 3288703019) (lf 3288703019)) (lf 44535120453641) (lf 141302345441489)) (node (node (lf 101715631349909) (lf 3408183) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840803) (lf 136354743648356) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 61030076801067)) (node (node (lf 10805829783) (lf 3162463) (lf 10805829783) (lf 10805829783)) (lf 1116994424628740264) (lf 119311307415701) (lf 8523735147)) (node (node (lf 3154452519) (lf 3408255) (lf 3154452519) (lf 3154452519)) (lf 860289795624386718) (lf 68725718605909) (lf 17249018041)))) (node (node (node (node (lf 1597603) (lf 140754468831420) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 139648178307096) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530236715075) (lf 53332690001951)) (node (node (lf 810733705035423890) (lf 3195157) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8707709976289488486564) (lf 2064508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560226109437932765320) (lf 59930162520101)) (node (node (lf 10404369013426501156891) (lf 3490115) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103366241058964) (lf 53331750412361) (lf 59930565189709)) (node (node (lf 123156108132508) (lf 3506535) (lf 123156108132508) (lf 123156108132508)) (lf 104466222637226) (lf 123709622509781) (lf 1974385))) (node (node (node (lf 1679517) (lf 1153061708313116862) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 100067638165556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840344261) (lf 123710025162959)) (node (node (lf 118207768879251) (lf 3391779) (lf 118207768879251) (lf 118207768879251)) (node (lf 11745452199) (lf 128657088397396) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 7449894983)) (node (node (lf 1946378261) (lf 3293515) (lf 1946378261) (lf 1946378261)) (lf 12819308727) (lf 132505178579145) (lf 132507057873069)) (node (node (lf 93469629776035) (lf 3441009) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665309) (lf 136904298930329) (lf 141303419314353))) (node (node (node (lf 1812127763) (lf 3195139) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 109963377180726) (lf 129204227498147) (lf 129204227498147)) (lf 5839118407) (lf 53332690051153)) (node (node (lf 18143619751945) (lf 3326251) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 131956025983066) (lf 132503030833321) (lf 132503030833321)) (lf 7315497029) (lf 136904835670185)) (node (node (lf 1302559) (lf 3424599) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 6107586579) (lf 9298240007368015970476)) (node (node (lf 125906229436579) (lf 3539321) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 12765570287405265141786) (lf 2089175))) (node (node (node (lf 46731190542357) (lf 3326217) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 123157785346106) (lf 3288703013) (lf 3288703013)) (lf 1477224663142154248) (lf 1013431976446263456)) (node (node (lf 119309428007061) (lf 3522871) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638579221) (lf 136355146301546) (lf 31339638579221) (lf 31339638579221)) (lf 7449731147) (lf 13355929156955920744490)) (node (node (lf 12819095707) (lf 3342687) (lf 12819095707) (lf 12819095707)) (lf 34638710399027) (lf 118761551593620) (lf 69826438324271)) (node (node (lf 3691372583) (lf 3539327) (lf 3691372583) (lf 3691372583)) (lf 1144019320927797406) (lf 53332555767885) (lf 141303956185305)))) (node (node (node (node (lf 145138219417609) (lf 210015244632126) (lf 145138219417609) (lf 145138219417609)) (node (lf 10920724719606218129416) (lf 1376296) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55530505183301) (lf 69825364451415)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 1603336999258325028)) (node (node (lf 102814874558611) (lf 3342661) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930791) (lf 62127843418185) (lf 68727060930661)) (node (node (lf 2617548835) (lf 3441003) (lf 2617548835) (lf 2617548835)) (lf 104466155389082) (lf 123709622509769) (lf 1657386792662171696))) (node (node (node (lf 647199) (lf 141304358904033) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 116560312827956) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026932878649893058) (lf 140202833862815)) (node (node (lf 118208171532435) (lf 3227941) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 196819158614054)) (node (node (lf 4093911069) (lf 3244369) (lf 4093911069) (lf 4093911069)) (lf 12282290327) (lf 1080978823360118984) (lf 139104127639757)) (node (node (lf 55528894275619) (lf 3391859) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 9150562459341049888920) (lf 9445818464107210014896))) (node (node (node (lf 5570256915) (lf 3293443) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 123157516910646) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 1585320401457250336)) (node (node (lf 10330428900450345582600) (lf 3326257) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 131953275011240) (lf 125359358771296) (lf 131953275011240) (lf 131953275011240)) (lf 15906480331) (lf 1117020815994978472)) (node (node (lf 6375612447) (lf 3359067) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 51132995624981) (lf 7584211051)) (node (node (lf 125906229502117) (lf 3391869) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719070832476190) (lf 122060489179290) (lf 2039929))) (node (node (node (lf 10182981046451145187346) (lf 3260685) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315234853) (lf 136351925076026) (lf 7315234853) (lf 7315234853)) (lf 128107668906183) (lf 1153045214162190496)) (node (node (lf 7969714099905612644488) (lf 3440955) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538930286629) (lf 138554572243056) (lf 33538930286629) (lf 33538930286629)) (lf 14027448523) (lf 130307900137643)) (node (node (lf 14966841503) (lf 3490145) (lf 14966841503) (lf 14966841503)) (lf 33539064487963) (lf 52232641470535) (lf 140203907735787)) (node (node (lf 100617059377319) (lf 102264782405656) (lf 100617059377319) (lf 100617059377319)) (lf 5570601027) (lf 68725987057693) (lf 1153058409375531192)))) (node (node (node (node (lf 11275534473) (lf 17249067247) (lf 11275534473) (lf 11275534473)) (node (lf 101716168335497) (lf 119858042454056) (lf 101716168335497) (lf 101716168335497)) (lf 11953940561512800755778) (lf 69825364418639)) (node (node (lf 47830836387863) (lf 3162395) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 131954818023496) (lf 7449468971) (lf 7449468971)) (lf 12175328513094859710530) (lf 130307766132901)) (node (node (lf 120407194820755) (lf 3375433) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680279) (lf 12396716465226540220488) (lf 68727060930605)) (node (node (lf 2886000675) (lf 3244397) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 123709622493385) (lf 132507192074449))) (node (node (node (lf 1695903) (lf 141303956250849) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 125356405981236) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 140202699612367)) (node (node (lf 963870386017198226) (lf 3375401) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 62125695688745) (lf 128657222615126) (lf 62125695688745) (lf 62125695688745)) (lf 5436448843) (lf 132506789388489)) (node (node (lf 6241624093) (lf 3375445) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 5839167571) (lf 132507057823917)) (node (node (lf 55528894341157) (lf 3539315) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022429913244) (lf 52233044189267) (lf 9445818463007429755056))) (node (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064430763) (lf 136351656640566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117661570228418) (lf 123710025179297)) (node (node (lf 119307817394327) (lf 3473717) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187603) (lf 138553498501216) (lf 3557187603) (lf 3557187603)) (lf 1062963875027697860) (lf 61030211084363)) (node (node (lf 4228112407) (lf 3178845) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 1531274456545771540) (lf 7584211023)) (node (node (lf 1026919682631049378) (lf 3506557) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200551866543) (lf 53332555817037) (lf 25233924152))) (node (node (node (lf 117108257235091) (lf 3211535) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 1736788) (lf 12684992683) (lf 12684992683)) (lf 114912455598217) (lf 6778806307)) (node (node (lf 7969822190145161560200) (lf 3277117) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464594523139899412) (lf 139654889193596) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 53328528777241) (lf 3424613) (lf 53328528777241) (lf 53328528777241)) (lf 11584834534455804051482) (lf 1540282755446358086) (lf 140203907735727)) (node (node (lf 100067236446375) (lf 117657945423896) (lf 100067236446375) (lf 100067236446375)) (lf 6644359235) (lf 105181121531399715726917660) (lf 208915598770236))))) (node (node (node (node (node (lf 141841429446674) (lf 140754468831420) (lf 141841429446674) (lf 141841429446674)) (node (lf 31339370061863) (lf 131951596797976) (lf 31339370061863) (lf 31339370061863)) (lf 111063963566275) (lf 53332690034719)) (node (node (lf 117108525703317) (lf 3391763) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 1917034) (lf 12684992677) (lf 12684992677)) (lf 128107668906121) (lf 7181459491)) (node (node (lf 50031738707987) (lf 3309887) (lf 50031738707987) (lf 50031738707987)) (lf 103366442524836) (lf 16040845519) (lf 68727060930667)) (node (node (lf 123705863954585) (lf 3408231) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559963) (lf 14967054551) (lf 1080995317913600174))) (node (node (node (lf 630829) (lf 17114718431) (lf 630829) (lf 630829)) (node (lf 101716705222793) (lf 136350717116456) (lf 101716705222793) (lf 101716705222793)) (lf 125907840311491) (lf 123710025195727)) (node (node (lf 10256777031044749778962) (lf 3211553) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 981886983818403986) (lf 3162443) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437233557518980268054) (lf 132505178595529) (lf 132507057873125)) (node (node (lf 11208532131) (lf 3342703) (lf 11208532131) (lf 11208532131)) (lf 11658617006051033448476) (lf 136903762026649) (lf 141303419347121))) (node (node (node (lf 1812111379) (lf 1157563659344281824) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 139650057355316) (lf 102816082665643) (lf 102816082665643)) (lf 5302198343) (lf 9371954918370892693662)) (node (node (lf 13745439023113) (lf 3195179) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524526761) (lf 123159932829786) (lf 97318524526761) (lf 97318524526761)) (lf 6241787981) (lf 136905372803273)) (node (node (lf 12684894365) (lf 3539285) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 5839151171) (lf 9298240007368016167116)) (node (node (lf 125905424130211) (lf 3449251) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148511) (lf 12765570287955625000986) (lf 2089209))) (node (node (node (lf 46731190509587) (lf 3178761) (lf 46731190509587) (lf 46731190509587)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154308) (lf 141302345441441)) (node (node (lf 119307817394325) (lf 3424567) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840787) (lf 138553766936676) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 13355938164705535475786)) (node (node (lf 12819112095) (lf 3211615) (lf 12819112095) (lf 12819112095)) (lf 1116994424628740248) (lf 14497259716) (lf 7449960527)) (node (node (lf 3691323431) (lf 3441023) (lf 3691323431) (lf 3691323431)) (lf 1144019321196298414) (lf 51133398294557) (lf 16712016089)))) (node (node (node (node (lf 13020446866) (lf 2089087) (lf 13020446866) (lf 13020446866)) (node (lf 10920724719606218145828) (lf 98967321215016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 46734412128323) (lf 69825498701903)) (node (node (lf 954848893111279762) (lf 3227925) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1433647) (lf 2080894) (lf 1433647) (lf 1433647)) (lf 8560262138234951729288) (lf 59930162274341)) (node (node (lf 87421711769747) (lf 3178821) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 62127843434569) (lf 59930565189677)) (node (node (lf 123156108132504) (lf 3539303) (lf 123156108132504) (lf 123156108132504)) (lf 104466222637210) (lf 119311441764553) (lf 62129856946257))) (node (node (node (lf 1679533) (lf 141304359002361) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 102266661453876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377215173) (lf 140202833862871)) (node (node (lf 100615985504407) (lf 3457315) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226795) (lf 131955623329876) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 6644359207)) (node (node (lf 4093878299) (lf 3342667) (lf 4093878299) (lf 4093878299)) (lf 12416639143) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 1351717) (lf 3457393) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 136903761928345) (lf 132506789224625))) (node (node (node (lf 3422740499) (lf 3219847) (lf 3422740499) (lf 3422740499)) (node (lf 129205167038635) (lf 116560447045686) (lf 129205167038635) (lf 129205167038635)) (lf 12027664488512367419458) (lf 53332690051105)) (node (node (lf 10330428900450345598996) (lf 3178801) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318457409704) (lf 136354072559706) (lf 97318457409704) (lf 97318457409704)) (lf 7315628109) (lf 1117024664621449416)) (node (node (lf 2214846491) (lf 3473751) (lf 2214846491) (lf 2214846491)) (lf 11511308765289750265880) (lf 102157552558725185994768402) (lf 9298226494919463764140)) (node (node (lf 99517413531813) (lf 3187075) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 122610245001371) (lf 2089143))) (node (node (node (lf 46732801155093) (lf 3178765) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 125356808634426) (lf 4094042157) (lf 4094042157)) (lf 1477224663142137864) (lf 1153045214564909216)) (node (node (lf 101715631349897) (lf 3227961) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538661834789) (lf 138554169589866) (lf 33538661834789) (lf 33538661834789)) (lf 6375989319) (lf 13355938164155175485482)) (node (node (lf 14966579355) (lf 3375457) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 14295793812) (lf 8523735119)) (node (node (lf 10846928735012546469922) (lf 92369177608216) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1597507) (lf 68725987057749) (lf 141303956185273)))) (node (node (node (node (lf 145140366901257) (lf 210015244501054) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104447402149) (lf 109962437656616) (lf 128104447402149) (lf 128104447402149)) (lf 55531042054213) (lf 52232909938719)) (node (node (lf 30238247673875) (lf 3277079) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 123158724870216) (lf 7449485359) (lf 7449485359)) (lf 50032947060803) (lf 13134568224772871192612)) (node (node (lf 120407060603027) (lf 3211591) (lf 120407060603027) (lf 120407060603027)) (lf 34638441930775) (lf 62128917192781) (lf 62129722662989)) (node (node (lf 2885984291) (lf 3457387) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 136904298930391) (lf 1657386792661942320))) (node (node (node (lf 647215) (lf 141304224751857) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (lf 1026937276696404162) (lf 122610245099727)) (node (node (lf 118209782145171) (lf 3309861) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 196819963920422)) (node (node (lf 6241394717) (lf 3342673) (lf 6241394717) (lf 6241394717)) (lf 855785096552431766) (lf 1080987069898670284) (lf 139104127639725)) (node (node (lf 29140078370853) (lf 3424627) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 9150593986187843141784) (lf 8892402629997261095088))) (node (node (node (lf 82814444134824463330082835) (lf 3326211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167022243) (lf 125356540198966) (lf 129205167022243) (lf 129205167022243)) (lf 113263121064130) (lf 1585320401323032608)) (node (node (lf 88520954929301) (lf 3375413) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691421747) (lf 128657893703776) (lf 3691421747) (lf 3691421747)) (lf 14027432133) (lf 1117024664621220008)) (node (node (lf 2080595991) (lf 3391835) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 46734814781461) (lf 69826572574827)) (node (node (lf 810742502202319010) (lf 3416479) (lf 810742502202319010) (lf 810742502202319010)) (lf 105015911309487) (lf 14698496154) (lf 3080313))) (node (node (node (lf 10182981059645553156114) (lf 3293453) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7315365933) (lf 138550948364346) (lf 7315365933) (lf 7315365933)) (lf 119310502125705) (lf 827491)) (node (node (lf 7969822190145161576596) (lf 3522875) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782372) (lf 139654083887216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448519) (lf 131407411765419)) (node (node (lf 8191210140627843104918) (lf 3514795) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115755) (lf 52232641470487) (lf 132507192090831)) (node (node (lf 100617059360931) (lf 1245208) (lf 100617059360931) (lf 100617059360931)) (lf 6644342851) (lf 68725718556749) (lf 2072701)))) (node (node (node (node (lf 13423018121) (lf 17249067231) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160359) (lf 123156577386536) (lf 128105521160359) (lf 128105521160359)) (lf 112713432342723) (lf 69825364418591)) (node (node (lf 47832447000599) (lf 3195163) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (lf 12175328519692063703115) (lf 128108474179749)) (node (node (lf 120409073901723) (lf 3408201) (lf 120409073901723) (lf 120409073901723)) (lf 30239992635415) (lf 12396716473473078771788) (lf 68726792429645)) (node (node (lf 3422871587) (lf 3309933) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 136904298930389) (lf 141303419347177))) (node (node (node (lf 1695919) (lf 1157564759124410608) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 128654940913716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 43435608825923) (lf 140202699612319)) (node (node (lf 963870386419859607) (lf 3408169) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 62125695672361) (lf 131955757547606) (lf 62125695672361) (lf 62125695672361)) (lf 5167996997) (lf 132506789388457)) (node (node (lf 10805813403) (lf 3391829) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 6107603027) (lf 139104396091597)) (node (node (lf 10773132750418941878306) (lf 3252619) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1135011022429847708) (lf 52233044189211) (lf 811091))) (node (node (node (lf 84672462880915) (lf 3482023) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944578930204834) (lf 138550679928886) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1646665) (lf 141302345490641)) (node (node (lf 119307280507017) (lf 3506485) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959873587) (lf 139653010145376) (lf 3959873587) (lf 3959873587)) (lf 1695823) (lf 61030211084331)) (node (node (lf 6375596055) (lf 3195229) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 1531270608053633044) (lf 7584210991)) (node (node (lf 1026919682631073957) (lf 3539325) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 140200551866527) (lf 68725987057755) (lf 25233924152))) (node (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 1753174) (lf 15906218155) (lf 15906218155)) (lf 128107668906181) (lf 876643)) (node (node (lf 1269787) (lf 3309885) (lf 1269787) (lf 1269787)) (lf 11363464596172608667668) (lf 14966972619) (lf 129758144315562)) (node (node (lf 1297054836638056472) (lf 3457381) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 11584834534455803985946) (lf 1540282755446358038) (lf 140203773485263)) (node (node (lf 100067236438178) (lf 119856968712216) (lf 100067236438178) (lf 100067236438178)) (lf 97322144410151951708749891) (lf 1826911) (lf 208915598639164))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x34563ab88129a2732645ca4d118c16341a687c53d0ab905ee0bd865490df00a424d892710dd343664c86929a171f7c5b986929a1314f45884d078eca204a682c6790d25340e41888069a0320c44024cff973a0bfa67ec9e110ca25e43494cfb8eca1ac267cc75719ef182c4094cf585be2d5a679cb1319a533c6101879496272c4c4be4cef8a321e4a676c4490d6933ae3b286b299d310543484ce78a8e212a672c5ff0ba1338e41d880499c317bc3fd4cdf9076203266ec1e70d69336e2f88cd98a82150c59b4cd78cf21c3420c869099ab11242c04cd38e161ff2668c8371009333e16f87c4999b19e4665c7050d2133262c0846301a121364e8884c968b2d1401c48cd813e160242cc8cd093621644974cc798b6119a662c6ef0dd2130c24d4cc380d60be2460c06f11812cae5958984998321bc0144cbf872e32f642d87fe962b2fbc3ed49c5962a271265dc53d197301bc2ae4cb7882e1a4265ac34b0fb52cfe1e1838c92ff25fc348484b90962cfa659c7d7138232c64328949195f11242be4cad8e161fea655c7d700de32a64e58bd50ab9329e20b8ca58d22328e58a897c99431c1c64fc7fb10b7216c4ea4927939e249a1dec40309a610e21ddc3bd00560eea64ec7ff13a621944f08b1e988f14bc6234c9b89b2135c3514c9996e61f5a64bc7bd192b0aac3d94c938abe24fe49f885b90b632464e187d6991f306c3eb49239362248a646c9c90fad322e38186a2991318043294c87879230da642cbcf13852eae5d586b099071fec640cbc113a52f8e3ad8be298ff182c61b8c7d974e15f24a6c9c7129931ee5aa857c98f3278c4a44c7796a2204a63acb9712f131ce01c83d318e322044d2890498df074c35f86a491f7274447d4c63876e0ed46314c6d8cfe31ae22486b098d3074c35f8c678e4e1a92632c893139e2292616c4e51859318e39f803092cb273c4b24c6192da221601c88591109317e1ce837c98bb146432a4c5b930a278c48e4c598a8a18042e34c578c16303262ac93f13ae25c2629c7c30abd3146090839491871cec018486390c6230a627cbc112f131363b78812989731143ff48e392fe2e5245ec8e310ca22f41084c49885e1a8a623c73b0f79309639f8c24988b2c4c46d4bab97562632621cb13128131063ad8c3f8cee1ac261ec6770d6930ee33b875b0d6530e61ed838e986f182c40b4c35902a30ce59589e098630acc0204b5196a22782430c86113961f6a617c60f0caa30b62738812985723e41d448d993ae2362614cbd91025309e4eb897a984b1d040184c239396226e4bb889a98432e9440a4c1f8eca1ae260ec42b0acd306e42e89c4913b273c44e4c198eb6205260bc85d138a1f6260ac17507d9304e01c810b10fa227e4e8889e98231c545c94c0f90ca2784606c75b1025302e5e18816981315f42788812980f1d844094c0590ca278440b4c03875e0e3a600c3050d512ffe4f0886513521e525fec67f17f727245b486b297f310c401848c18a7a157a42fc85f11812fde31b84b10bb12fd6212856697e71d140184bf18fba1ffc5f7c9c317db275c4ea4beb9782235a5f4c85b130d2f9e3028816975f2ebc1084be5973a0bda5f1c86513c220525f0c87d0ee200e2470c86311c12f7e3be804097bb24fc42d8bdb93861f6a5eccbc30fb52f5e3ee89c313ae236417d4bd590c225124bfc55f128725fc4d8894297a725dc46f4bd1923e2f3e4eb893e979b2d6c46e4bcb8ede20525e4c1d304592f1e3ad87df178b20545e1c9c11783278c4f04bbf8d622ef65cb89c0977727144e389ac9773177c3ff4bb7888e1ac25dac6770d2922e64df88b897670dec478c86511e12ec643289c10fb92ebe460885f13921f725d6c9cb175711ac492c86112492ea6226857d09e61ac25d3c94d174b271c4f34ba390fe24664df8918974319fc3e246138a8a184c226857c973f10f43584b9d8fba2dc65b888d897370b641ce82f697330b5c19d81e705f61ad446b8b9793c626125cac4170d292e4e33b869297230a4411f4b8f924e273c4874b8d8d4e1a9426d873d00612e2e35386a509b610ca5c4c2570e012e1e33c87050dd12e1633c870b0dcd26464f1899097070adc0204b818cf21bba5bfc4d504fe00c25bec4d50bad2dee4c289e311792de626a880496ef0f7c5bac3dd00812dce4bd8b7193ae270a5b7c0a301422c6a5b6ca0100de28ea5b5c8e916d326c44c54b679096028c43d803896cb01842ae4b63835e1aa25b0c38f16bf05d42e94b5d8242174a5adc85f12fd2d6604f832496af079c1914b5596a225225a9c63f0c7a01025a8c86512792d3e35486a30d86075a59ac007037a2cd25a6c3b316492d2e37d870105162d2626a8030968f0acc0d64b4590fa2d0e014884f909e21c25a0c7550d652cfe4248006967b12cc37f4b3b80d22ce60388b37800e2cd60148849139e21ba599c7dd06462cc64e08b2f93c6238a593cb2710f52cb64a48b2b90ca27043eb4b29924e2c9e4e78930964b1cdc39a8030964712c4590c63d0ba12c7e1e48814963b11442568406963707ac0f68b19800e00e442689d110f92c5e43e8038962b1fec589c85d13b12c463e287d91366278c4e04b0f88061be2586c35701f52c2e044856c9613074c3534b079606292c582834303a62852582c339060e2c0e5258b01867e28c257fc1410061) (ReplayFast.packedGroup 6 0x275c4ab48f393ae23ca440c9e31101242e4f1895490f3242c43c48f7921623da1ffc97707fd24364bb895a915f25dc4a841a5936206923e2c9bd0f8922b64dd87c4915726dc3e2488993721f122a7c93b0a9d221e49c854e87ff24341ff41a5915e0692441c8ad0349220645581a480af221c02b48799112015a01cc883007121d64408038805321e4014487390e600a242bc8750051001e42b800690ab2154003485390a6001a428c851000d0f563ad83d498eb19dc63a4df38cee37ca744c75518d9307e33f8c1e9c7b0d8471e4e2f86c238ba71ac27b1c692e461328b909ba7134c6e948498cee1a043418007038221244e788b09d0f09e41684e85805e0f02741c4b10ba12e8631b85d0936b275c4da8ba09d0312c437c44fb8f6a13ec3de4e7f88c21e4a73ec01b092139ee25885089cf30cf45ac49979362265a4eac9d50fb5398e00d80fc93271bd42eb48db938e236a43ec9d7132521c6733876b007221f44e888711cc61c4c38880289cef091c15c4e75885a1aaa739c7310df2134c35149d593aa270a738c16f071d39be2a28aa49cdb1cac39680309cd7093c1c64dd59baa00e2734c27f04b538462248e109ccf17d4732c3a50ffd398e3fe87fb074a0e8c2f980289cc30a8c15083229cbf0f4472ec611102d396e03583a505f1396609d82f890ef00a44b588769caf18542a2857c9cab1efc3484e538e061aa2728caad1c9f1c1c3fe4e4d8bbe2a9a725c7b509b21eea724c75b155d391e33b8aaa909b2134003484f858200a442788d09c8b0fec2274e438052106c4398913937e244a720c397071938fe03082f8922327444884e3d8d9a38ee2d787f49c731c145564e3780b605040484e3583520772719c01b01e538c60d5838c9c5f006c2d780fa9c5b177c3fd4e2b974e349a714cc810ff9389e1cb89d593ae27543fe4e2584f60e32638c1eb0d061aca1eac75d0ebe00e463883d49c4718146834e218956174270fc51d164f2c9c01c4e1d84ae0e3270dc5ff1aa1386621186a29c2f0aec0f0822a9c2338443584d6d8f2626166b689849c2b19fc5564e138a8a2a9a708c7bf0b01383e3ca87fd1c1b2fb44d54e0b885a1a8a461c395071a050c5a5487b939e21ec3ae80388e931cf446147478e8e00bc3a44e0985be0f241be4e07963e292a702c02d00561d2a701c8091c03174c2e8828b07d3050c5bc803087cf0fa401d83e69bff11243eb8d2b0b05370e4ec89730bea370c3ff4dfd87a2187c40b4dfb9ade2c7a610c7c1131620524c4cc21131137e6158825a9bef00b401783b89beb14643aa87070f2537ce3ec8bbd0d6937c618583070292023a6f7c4d90a6537b64da87c49bd71aec5424ccf838e1a924d9c9e31366333a5d5c013175537a6165877d0f75379e5338a6514d6348629f8d209bcb1aec3554de3828600c26f0c2830771377e1f080409bbb0b6416b8a489bb716442b54bcd83762f346a94dd98f8e1f345604dd78286175a5f4c4490f8a2fa43584dd5939e21ea5e6cbcd05ed374e20184b698eb1ac463a86909ba305246124d318f8a34c42be49a3939e268a44bc039014a22044d2889692f7275c4bd4dcf85b20bda6e6cdb90af9372e5b583229b9306bc5c94dc78ff6310e621855a9283271c4a0497d938e25f244cc9c71131262e4c589e89b8b06ec5cc4db58e2a36d2490c9c71241370e09a86529b8319fc3b28d4491db242c4764dbf8cee1c5465b4dbd8ea61bea6ddc3c3102936e65b4894e97632ec44c24db79786204a5d2c7c510262e944db4db3902e36cc4f34c9f8e2a327a6dac7fb13b236ce4e38989188136c63a988149b5f2f8c4e94dad8eae35bc68a4dab887a15f26d4c9e90f2e26be4d889ae9b4f11246d2c51908cd32163eb8c850ab5368e35e8c4897a718146a84945928a2f4c17c4da187862f1a6cfc449187d36763828d049b371d6c2248d9998fa204a6cbc3210d6d36561928b6f064521fe43f8038977f2efc3eb4d93889236462be894f131726c44c586b09b1f1ce46814d8d807222044d288a902fd362e3a987b89b131d946a84d8787920b7c40b8d3d064925d64bb89749b0b1c1c3fd480197de20026c1c4210d9d360638a86909aff02542c14d7d835e1a4a6bdc5451a4d35e638186a49aef0e743ff4d75904e1be26b9c7d90e2a27126b8cd3b0d6d35be3c989e193c235b64f189a89ad732043ff4d698ff6359e64088129acb27143ec4d63981e274a6b0c5ff1abf1d6c6a84d5d97da25c24bdc97b1725356e3aa867f0d61346621e8d189aab01846aa4d5981060c326abc36501120da26aac4090ad9354e0dd8b929aa330cc409485d931221746a7c9e7102535363c486f89a971c0c3484ba3889e2e8c01c4d4980de0bea6a3c6771a8b079c3594d438a3219426a0c1e70f8a1acc5f4cbe9136931de63b855c9a7f0c8c69ec9e711cf271c4734d3b93ce34e64e389889a6f27ac5ea855a995301bc4a4cca90fb9219622485190afa2524432896f0ca134d64a8897711d5038607680e100bd34ce43289b30f8934c64a589d713692d5629e8449082e15f45aa855a9a5f0e5c3ff4c7b98f6343a696c34d0fb934ae63c89c09a532f746874d27813e15fa692c57f10c321844a84d23927a027c43289490afd345e68b82f89a43105c2ad4d1f8a7a156a68ec5191a3718043284d198ea61ac268bcc7911ad)) (q (ReplayFast.packedGroup 6 0xd24778c7db1de2270a632c2d90a7a176c7818a270cee34cc456896f138222bc48686530fb232d42bf85c7067e319277dca1f15b628ec1a48efa9e27107400389149e230ff42ae855b00d211842628f109e0319dc6994de79e02379a495c9390bb615742e2855b0ca604cc02283f9097e24ac33b8a0f1e0f0b6449d4de79dae29b45338a7914de28bc5358a690bb6205c6f3853f13ce2f3c49c894d1a3e343c2e3841100e201a47894f019dae3c1c55a8aab154e2a9451a88170a8a3c02783ced71e0e2aec5628ab7146e205c29f8f009e0f2a0429e8f0715aa28f457485db05b2205c4f389e513d625044a688ab127225d42ad8d0f0afa0ff42e28651097e11840348f109e0f14f47838a47141e28ec40b85db13ce27944f58941129a24e44ba855b1a1e15f42bf85c50ca610642088133008a24aa783cf07102e2b7c7818a2a9e0f14f4780cf0113c9351e6a387c71dae3c1c5368a6714f229bc5178a6b14d2176c29f8de7179e24e42ad8d0f0b8e1714208807100d23c4c4578c7913d625bc40b88130ca6054c27682a31dcb3b940844f138afe19dc0ab893b02120b6c42888a09bcf299c5368a6b0a7e176c4a5897113ca15f42bf86510ca6205c40984e302a20a8c4428875126e228c09585c712b225046f3855b08be10643ad851c82570544026812b02113c1e7838a309257309c274867712760b94428892b10e6127438789569e0f29f47838a849e2310744878f0f8d06212a774c3cb1dd13c3644a887e9e0f2a047838a149e173a5c784c93b13c93c1e76b8a7f15063c0e29f82d90bb63c0c4a589710afe194432981511e0e0cec1a38c650b8e256433b88aa98cb0544081810702fe31940524f078cee06ec29f82d9115622b43e2895917aa23842e385c51a1e373c08184bd00de0e64782c17f10ae22a2781c53f1e030b647764ef185b22f3c46c893b05f6373c33d867d00e201a41cc884b19823bbe2f68ed98832156a6a3ced9105a1d4c6a38ab1144e2b945678a75148614fc16c87cf14ba19dc6a04d479db220b43a98ef11dde284c5378a2f06921f6c4e487cf16d2351c5244eef9dde2aac50c8aa7154a28d477fc3490a8a3bee16c8efa9ddf3bbc5078a3d146e1f5c4e189c913821f3c5b48b2f1db628b416f89ce9ddf0b64777853f1dfe3c0450f8ad506923bea780c53f05b2176c7808a2106921f6c4e189c113962f3c49c893b18f225d4341867f0d02343c2ad85c50c26194403484c5093a21444954f0185b21f3c76d8efb9df61f6a77fcabb1dfb1f5c77dceed13853bbe7778c909de33bcc7788a6d14d618045344ef19de23be651d8ef79472180451b4ef185b23bc44e18ef59dbe1f62779caa9154e18045524ef19dde14fc49d867715aa180455d4eef95922adc29e8eed8cee24ea76cced915153b9e453817e9db33bb476b8ed914da299c5178a6b14d2176c29f87d717a6270c4e089cb179e24e463c8bc112ea343c2e385c50afe205c328807100d23b9a76cceed1dae3b62776ced715f62ba456f8a2b14f22b1455a8ad3148e06ec2a287d70bb60d2416c89c3190a2f3c46c893912761064208855d05ee171c33e8047025a0e6459b4eeb914a05fa774c53f0bb619443298c2d10ea22a40bf812b0266171c2ae894112b13b9e0ab810909c20a8c772c89f162d3b8e2a2857e9dc3194c61785ed16893b6676c8edf942a0d245184ed98fb6270c4e088d912722f0440b8a7d142a28c45418a8514fe2a0429e82d903760bdc2ed8ed89dbb1f6476dcedb06860d245164edb941e0cfc5084ed986e2171a76bced71db22b1c30a8ab89db318143058ab69daf2b7c562860115a53b5616f83229da7092437e4ed195b6177c5674ecf89f2140c2484ecd84ae230a765c5170a222d12764c47908fe1eda763c09f0b053b167628a11069a27ca762c345068627ba761c4030bad3b0652c870b14ad3afe3a4803108621aa275ec2b1056a06b275dca5d14ea3a5c57d4eb984ae39b437d4eb79cda1be275ac03f09fe1c044af82589d67140c27f84069d6305cc05f4eaf8a061172675c67f19d53ab67548a629d570f245254ea99d2e292a74ece9d1d4f2bc43858ae89d4b3a5c52d8d1514b13a8e5788af71d431d543734e9f82de048a74ecaf11d322ba274dc6770e161a4274cc6790d213a367468aeb0e162b8a74bc3c9102d3a5601d87889d27141c3c486458076191a320c645007a1902748c79b0f3e1be2747c75515ad3a36383871515c13a2e52b89b714593a1e4ff809f14a537b613c86fa936300244d849e3873a1c544db89d7988a1ff24e8c02d0245273e33b89c783ce26fe49d86b50af20c9a4dec6f912be1d424ddc6fb13731aa44adc1a912b526de0dd8b9a9363020c4d2c30b06120a1c0ec499b896612ac21a856692ef10a44b5c4b3080d257e37c827f0e01256e13d81d692af06e45c94909854a3a1a014c9090051001e484800691ab242446a486d921221b201cc96b007121564b58854925b25ac496486b92d621aa43ac9a510e9215e4d2885690a726944294851937e2142477c9bf11dd22d64df88b4912b26fc44a488f937e223a443c9d1110d25564e8899a92a327444af492993a224a2463c9d1118d22ce4e888b2911b27444464901939e2402462c9cf1189224e4e788929157271c455493b93ae37b2441c9d71105015e4eb80569273) (ReplayFast.packedGroup 6 0x2a2a7dfc33b1f593ed67da8a149f7b105c34c4fbb950e34545444fb9950a1aec7974fb795c61d5c5704fb59f5e3cea7d9ca871f631d5c5444faf8bfe38027d6c7cb14953eae3e58eaa9f533c143294fa7849a1bea7d2c53d0afd3e8629e88aa9f0f0b641cd807105f1380e0d28e031f0e2a327cdca2915f2182c1a487d913822cbc16c8f9b10223e827d1c2f9025a0df27d0ca2915f20d247d087d11585221e443893a9f432d5c52f4f9b958628a457c83491f361f627cfc68312753e7637484c30ddd3e6e4e08bc1163e3e663e88a5e9f2f313458b4f95913e231c1208381008e042a7c9c8c7162d3e4639986a89f1f004c2374f879f0e29f27c6c7170a2e1e4a7b2c1bb0cee354c3b88f649e3b19e43b68f1c9f0f28547c38f8b86922a2a7c3ca1506d63e1a7c4c1bb173a373a7c3c809100a0a2c3818a8b077238040a181490bae15bc27f84091ba61f6c39789c3150a309c7c2c1bb0d313e0e4f38f81982e2a2a701c1a51c062a327bfc75b15e9380e7018a7c98270a746094e01901238044024e0386d6375e40488050516380c6eb872f0e8600c40a181490bae15bc7bec4ff1ba53dee7b9837c9baf2024402828b1c06375c0a4803116f2175c02d8e9e9baf0a2c2b5856f0b46136c21a80310806375a7bcc68316313dde33f8d329eeb1d5c58f4f7391ee27b27b8c5f10bda2d0a7b7c3491e8b0b647a2455785f61efc2ab86949edb1d6c58f4f6b87ee10724a3c5db0a7e0b641a3806f197224f44a3890b11c2171c1b882f89ed315042a1884a9ecf17b47a54f3b8f963cec5254f638eca20520d2c1a514613d262a68850921b0f2467a41a5834a243450a8f49150a0d2416c87d913863d8c5464f658d2a2c5c2668b429ec706ec1a488d905ee3d861cb88089ebf1c9401489a09ebb18145404f498f922a2a6d6c7050a3236b27a1c7d917863a5a6aac1bb15a7309c46c86951aaa0bea0d2cf431e922b4c56f8add143e2b1c56d8a3b1e6a0d2430c861b034a2b5a569cf491e8624345698605143a28e45688acf1e6a2b2c1a487db13822f043b28b1f0fa2294a569cf491e862bec5158afd15a6291c79a83490c06181c57881a58fb2270c0d289c89eb71a147acc54b12753d5e0bf8656834b2da416c867f127615342a58f550d661da443f8851047a06c40d24f5583ca078c58c4f499e922a3a7a9c5930acd3d267a18f4915193d462ee8f4a9e933d247a7c9e718363d363eb8a8a9e97144c3284f4990261d9479a8a869e8f1a9c351828903ad326e64d85329e8b0e640db82f69e871f244864f418c0a2a0a082c54d0a96041458c4f3795d6146454d4ef1924e3302774c397101924ae7978812921b24ac4868ee91519319629e89e713d625044a68c6511553ba63448ed71e6e3ba457d8adf14562b1455a8ad31de2291a774cf371dae3d045528ac114362adc51b8ab90a7e176c1a487db138627044e58bcf12722f044ba855d0b8e205c03781051dd13cde76b8f4315be2b1455a8ad3148e176c29e82d91e6e3cd4578867f1a6224ec699843d0892252c4b8893d154615fc32886530aba156c28580c5081212242d78a0c9e873b5c7a08aa5156e28dc29f82d91e6a2e9455e4f4194623cd476b8f4105b22a9c565853d17493d0616c8f351dae151479fcba5150d3cf629e8d9a9e2f2e9c409490d92563c5c4868a8c9e773a5c1e4833b03ce3cca79ccaf51b362a82486c90d151d3cde3608aa3089234c433f8af11e6b1cbc402490d921a28c2799cd3d1da93cc633f8d92921b2a0c76b8a7f121a2a02796c3c9064924364868a14974b19fc3b28ba49a8f2794409490d9a8e19fc4864d478a8a3cb454486bb0e721a8c2048d47089215f44a788af124627ac23388130a161d4c3d94f2d8a8a30344f3894d0afa11246a3ca7b150e10bc360872f0d4524362a282d90aa234c449d8d33115a252c4b889e511ae24342bf88171026351c0d78f2d1e5f1d6c5444f2d8e723cae35d86a49e2f3c5c5184f278eca2f4a78bca8f1e2e29fa78cc76515793c5e50a8ed71e323c9c4f38c1b1e2d3ca621484069e4f2a2c1a488130f7e1f6c4e08c790d5a15f2792c5451e4724ec6484f218a8a2a02495c92b15093c7e33f8ae09de71d94570492b8c820dac779892a9e3b1a4c58b870d16853c6678c8a809e370f341e58b449e330b642a28d3313823c643eb8a269e330b642a28d3313823c5e5458f1586921f62779ced71de629fa781c0c50ca53bce7798a809dff0b7c7844ef395063bcc5184efb820e2cda779ca151de60b642a286771276279477cc817151d3bce0dd82d90a8a154433b8d33115a24ec698896f11ae22bc48689e50afe351c5474de7911e21ca6a3c15d0796204c27888751baa22444548de70b8e194c0818d469bcf0b642f085dd19820e6417e8dcf008a0d1c03a4d4786e205fc1a38dce9257351c1e18de714c624ac7798eff0f8e3be477d8ac7156e14f478a4efb8a7e3bec3008ac11e06286a77fcad515761804564492b8f8e24ac5558ae514422b5451e8abb15923bc61a482d90a7a176c3ed89c31382272c5e7893b18f231964ba857d1e221942495c92b14322a9c5528a351dfe2ac2495c92b1582286c55b8a3715720d240dd853f1de124ae29e8efb18ca290c51c87d7138627044e58bcf18f225d42be892b0afd319629e8c651e2b28745678f038376))) (q (q (ReplayFast.packedGroup 6 0x27644e988db11e22f0417c837d06f620540238c129f47182c50d860f0c2222641ce8d770ffa17cc7d187db1f971f245134fa385b2270c4e088d911e62f046e7837b102a09d47e5414f85b20e7453e814f06760d241a38fa3102e279c4f288db129a23cc1be837b17da08dc07f85bb05b20e746bb8e670ffa17cc1358a8b20161f2c2b585670f923b0c4f9900d80c201f42e985d705fa003c27f81af0c8e06b401d81fca017407c8054fa38c163e8c3e587c914a13e8e8068a5c829f22640a740d381a6226616c839d1f45053e2dd82d9073a053c4ec89d311b623c45e082f906fa205c023861102162284447901d00e9053e2dd80d385b20e746bb87fd0be62ecc80d881713ce27944f5889911b623cc4ba8dcf05f20df41bd8b431982215c0d880471ff624cc4628891006600d40ab814f00ea0904383865501a6004c28e501f9982215c439889d1122400403a810b05fa055c0d885830afe0fec4284fa39cce27644e988db11e23e8a72dce67188a396a80ec60f0c220b641ce901b13b2274c46d88f117820be41be837b102a018c609501b8c1e184416c839d1aee1ff42f98bb3168621dc58b899f203620544f389e511b623cc7fd837ca0370b641ce876d053a1d8c1bd872311ea236c4db4bb385b22eca80cc2d9073a270c4e08bed11b223cc5e08d771cce0df440b85f30c223fea21fc43f14293d2e2f98f4aa02f160c2be80510149405630590138fa2286a21fcfab087d40265a19009162d40463b28aec887f06947f08f8b087d403e0db82fca01b182c3e88ac0887f3eac21f500b8b22169c4fe50098c1e3f0c61685f31e0a19527cbc6e3048110fe21f8f819f022762452c42f0d5510fe6bb8e670be6229446d8921129a306c21f44698ad62ac221fc2d91e8a215c448839d05f201845a189b707960f343ed8ab115ca2c5c307856b0ade10242178a9f0a1a3e5c0318013200610fc2344f97956201d4504804b008a164c2bf8ac0914b22944f3839d0ffa1c0c6bb85f31cce0f2c1e685bb1fea2374470885f139a1f6c804860b19ee1d4c4388aed1f2e06dc390871d04e22b9457986fb12b61a9435e821500262a7a804c5bb1fea23844e683c90fb62b04803c7d114b93e5e4f383cb079a2d0c7cb4ff593ce23d46bb85f31cce0f2c1e682d9073a373c7a28ffb03622d0c43b8381162e232c307824110e2204a452cd770be6399c4528ff514123ffe1e583cd1ffd22966bb85f3073a1ff473385bb114940162178566a007373c7a288a783622cda452c60b11ea0f2c1e682d9114a229c5a18f4504d6235c1c08c79021640062a4804d0afd3fd66bb85f31cce0f2c1e68ff515823ffe3ed89c311b23d145a18b170c1e229a7fec4290acd3fee16c8f4505f2215c0238ff99146042a7fac3c905b20e743e88a5d149e1f6c2c989c311b238fe71f856a8a9f0004002854e914f279c4b988a71fea2c5a7fbcb9d1edd22964f389731146227443a88a50c1e3fd6616817f0ca93f867f08a8e9fe3054c3294fe1834a3f847f88a829fdf0b641ce8ff31796279c4f288db17da23cc7c38f451aee0df42fb8fef113a33027f9c2d9073a21d46ea88a31fe635dc3fe85f70bf233045d9cf4504d62ecc46b4ff385b227644e988db11e23fbc1be46e58dca09027f8c5ef1aee274c5e088170c1e184440a839d05b223c41bd829d06fa276446d89410b763fb443a8b171146042c03882fd0aba065c7e94fef85b23e1c17c806902153fb62a180690ab93f860d28fab1fc13fae5b48888981318746044fe989e215f263ec61d18fa31327f0cfe1143e289c2f7885b1aed3f861e583cd0b763f8456d8fe786921f647f2c34905b20e744e189c117da23644798d770ffa3dbc6e78f8705f2133c0d880690aaa330443988511a662274462868502163f8e12083809fc33e2c7efc5ef1aee27744ba89d31782276446d894107960f3416c839d1b9e3e1c7a282f9036201a42078fc38c1e3f0a207cdd5081e2c5a0d2c1a514613f763ad8a409fb7375458b8f711fa625242ad841908223304033884c9fb3375458b8f711fb23f4c4a44fd980da0194207ccc1081e21327ebc67d0cf621327eac60b1f49069654181a515193f4e2a0854310993f4620486a69e67079c79988149f9306ac12c4f61917e083a701c7db138623647a28f87139625d44e08bc103622f847e483cd0796204477041a59c0606947b08a8e9f6b2cbc5ab4faf8a7a2b127b0cfb51ec23ebc76f8a269f8b30cc40b4faf9ec23ed47c54ee19f8a05fc770420d85b21f6c4e188d905f601bc0348f451f0e272c4ba89c11782272442f88f3102a205c308860f1f9e3ebc6ea8b1710ce22944678cc1113e3dc40bf810b0cae0e0c2898517033a005c161820c9f9f0a5c150820e9f970a745a24faf8fb6270c5e78fae97c31f6c4e08bc1102e183c3088815138623647c388f3179e06c416c8fcb036e3dc45f04fcb9f8e3f2c2a0855b1f9b0fdc49d4fcb90a62144451887f02160a741c14fc98fb6270c46c8f8713822f045e78813102a184430783cb1f5f375443f8b1719823dc42078fc710a13d867da8a151f5e3d827e3c54300d22522207c541081e156a7c1c3251cc23c340534f619f060b6440b83cd07962a2c3ed89c3139623644ba8f871e8a3b847e2817f00de3d8417c4fc5914a229c6ea8f711f8730b43284fc18fb6) (ReplayFast.packedGroup 6 0x270463c89c311b20d2440b881305b229fc1fe84f10ed630bc2c180c505f20bec1cb81bb10163c743948a869e3b2bac8148ae287fb29fc65a83491386236466189c912463fdc061901916860ff453d85b70a26159c2048f8e87fb40641a48cb51386236466189c118f221f46138ff701860f3416c8f5d085e15bc0308eeb05f20bec2eb839706de06c424a880b20520ff43818f1d0afe2bac3df86ec87fb0264426854712760ff42be4f5d9eba3d945714f5d86923c74542880b072e3e22775c14100b60232609c81707960f3416c839b1c063bac17c488795163e6c50a8c1306961f6c4e189c910be18141068ff71eba2054540834b11b2330c47985ff05b20dac77085d301fe0e0c1be839710160a742ff85d10ba6309c305860f0c22221c58b8f1d118e2afc3ab8abd048212cc59281931f3f045c0074887853a309c305860f0c2218142a8858f1f3e1d5c58b88c70482000400281a3110d3e7e53d80130696183c30880391e3a234c3e882c314b6079c1094f578fa2292a770c5670ad6174c2e880610282016c091840309a60be401e8397096e3966592880a9827182c10682d9182628a456183491e2a1f444e08e5914bd304e770860505b2304c76b8a1d0fa20d2478a8a53138239661e48fb49827304c2ff85d301fe1744305836b1f46286c4f787db0fa2164c4e18a110ace15ac4798e090806134c043807d072e048c405803d164a12da609c3491e2a270c46c8e0313822cbc4798c271fee17fc2e980ff0c16183c308855105b2396440a837d07060e5c14e880b162e22344638f1d18261d5c1208001036201d417d4e0385b2380a770c6051eae3b5c50e87d106923c547708a529eaf182c7ab8a2915860d2478a87d11382297c597890c9eaf17fc2e985d101fe182c307861105b23e7c7d18a1b13de1f6c3e88593138627044e58a110ad6159c4798b2f12ea2c7c7308e09010e134c43a839707360e6401888a910161d047ab8a249f3f0d2478a89c3139625d44e08b2f11e6309c7fb860b0c1e184416c8f5d102a0df41c1839707360a74405887511523d5c6098f1d8e721ca45428a8703763c72609ccf518253d763058e59879232e680e8a4a9827296c3e88abe841b08345414be185b20be41be837b00d2056c6094947a032409c2638b42881f0f2c1e68bcf081e21d44b486210a7a3e7a106c20d1eba28548108a7d102e251c72c8ace841b32e41068a1517c23f6453e50298e5e202a7ecca8b1cb3205c1e583cd189a3f625f0cbe114f9380e1cd8e5897c317c4545881707960f347fb8e02841b28545f0820ca04f204480c8793099e2d0a106c20d14f9408e58b8fcb918e0902106c5bb04193b861e4902a841b2a2c307820c9d77101427e8456841b3fdc7b89019041932e61b5902319723a5c75d8a11149e40a47704cb985b21844307860b1f96289c50c8a111db61f6c1e48b1f1f8e270c4e08bcf11b22cbc7c18ed51cc201bc65c8b1705f606547e94fcb97c2409c5588a4f06923f2a816c7d9205727045978cf4a04f16ec5458eab0419408e8119027142a40a653e881707960f345458cb51fb2272c4ba8fc2a04f2f8450a50258e5e1aa25f0cbe114f9330e16c839b19852f862dd9025151601bc1a382d9196a270c46c8be105f540961e5860f0c222a2c7ecc06f068e0b6465a8ff713862f3c46c82fb03623f62811ca15203e408653e8a8b1dc3205c1e583cd1fee4084701cf15139625d4770420d8692380c106502186921f6c5b88f869fef0d247fb501f8c1640763e88a7e9eaf3b2c7ab501b873e1ff4135837aa0330f341e58b169e5b0b7c79640d381a628c27fac08102953f7e40b83cb079a1ffc3fd86511f860e7c2648b449f970b7c7c0c3c91667079c5994e5b89a214ca24bc1b90e422e4a0d2cf550d65034e0698a8e829f125c2e240d3942a034c0a781a506760d247c08e5b14aa1f2c56d4e5ba036396c5674f819f563e2c0694e4d8bde3932069ca1501a62a0a5cec68110a12c564798fca954f179480a40d3829e069458a901b20321f645678aa72036034c4e98bc1186e1f2455b40d3a03615440694b15962a23844ef8d770bbe2a0258acb1507960f3416c839d1b9e3d1417c81b11f02177c3028d7713a627744858bc112ea2e746bb89dd12ea274c5e08eeb9f86194c6ea81331dd53e061e48e5b8f96294a58acb150bbe3e046bb4b9d9cb6018c3028fc30ca22c5c5a1884d097a152c2e24b15959e2c545ce8c171fe92a9e16c839d1fbe406c55385ef1aee274c4788bc106f6205440b8bcb053a18447f9501b8bbe18146bb8c81102d3f7e7ef8a7c82af055c026810aa02b2c546bb414f829e2a3a806c29f052a084a805c1610c122c5a7f0c1591ff53f2e023804b070224ec14d8f96829f053c5414bb385b20e746bb87fd099e2ecc4b0813102760df417c88db11e925862fd885712c13b0e09d8899973a0be221fc4cf0bf6258c7fb8028829f3f842dd82d9034a0e7421f814f143222647e5881713ce279446d8c1b11e60df41bd80ff046e1f5c5138ec313de0cf43e58a109d87169c2b585670f961f24761900c9f97182c50d8fcb1f47405476d489985b20e7444c8fa3102e279c4f288db17da23cc6e782f91aee0df41bd8267032e011c2f9887310ee215c45a88cb114607040858cd3006609027d1c89905b20e74308860f1f46)) (q (ReplayFast.packedGroup 6 0x27b440a8a851f721a9201ac035006e18647f741a3835e35e20a7c39d05b2192c0a781a3073327644e988db11e22f045cd8f4506f60df484088150362056c7e541a38b7e2eca0a7c619179632045d9412d92c2186478d4105873a0b643258a89020a205c4f389e51282236c69c8bed11e635dc3fe906506f60df438d87070262215c43b8b431982228c4658933025a17940a781a304823da401987630532042c03486b71b52146c230855e8347236c0d881a305fa1554455414f806a00dc1cc810a825b04c46608d3905b2192c4b0875b20be04b2082ca891ac60f2c1ce82d91aee1ff4832871b0e0e04142f5909d10ee33043b088cb1026279c4f28d3911e6417c1208381025b041c2e19099109504161ce87fd0e0e1c6c8328d77020a0f2c1e6814f0bf2427c81c885710ee228c4658761102627a44d789e511e6279c69c82d920be09041c0810b00d20bf4102820b0259053e16c864b12c204ec098875b1026279c4f288db1a7223cc17e905f0702408c10582050ec2204c4f389e91a7226bc096c79709c61ada082c3cb079a0e7416c8b1513b2274c46d88f112162f045cd82f91e8a204c68a81b10ec22c5c4638241070204b40238b431f2a21342f48105029d2c561ce87fd0e0e1c6c6bb906507960b646078f1b10e621dc3b088cb1026279c4f288db11e62e6c17c8fe103622c54428854b2131303e7018c0f11ad3f0620790431fc63f022dfc61b0c320e7416c8d7720ca16fc2f485eb06fa2d0c47b8b1713da42027fdc39d05b23fbc7fd8f7b21013fce1ce82d911e22f041be90811796056c7f94fe3a1423f8c54550a38a2a1e4a7f1c39d05b20d243ec89c313822fb446c88f3178235dc3fe906505ee420438d87070362306470182d9073a33047f088c50b7e3f8a850c39d05b2192c57983491f123c547fb89c313822fb446c88f3178235dc3fe8e03099e21dc4cf87231fca0dec36f88149fcb270c5f68d77073a1ff426788d90692380c1e683cb1e3618647f2843ea13f17e42fb8f1aa13b17a42f58f1a93bf23dc4ef50998d0222aa207c40f1429424e5ea88ac9e7714f450c440f881e410c79d8a8d0bfe0dac41c90930b2e16a484c909ba12a29fa84cc805101237dc14583b90286051c2ea8671212f13d429a509390720dac2ff9092a12b185454050938cde2014404814721230a2c1dc4da9962e40646d4508f98c2188279dcf3b081d36760dd8d9ca11b1124548440f881e2852845c6310c5a01024a3cccd189e3452207d043128e103c546508986de2052843c9af0f25421603090838b4215aa840c3cb20ff1d8c40a4bf38e862fca83ec417199941ee0a28674a0f3104c2334947a0862a347c589471f8141de3ab8814a0bb219c00b4f8f8a362f8e0148936881f3e2c7e08a8917c62a2c3ec89c31392270446c89af17823d142078c189dc3178c2ad440f9d5640744fb82d911b217fc325836b0c2a103c5408a7d0b423b825f1ca891f162a2c3ec89c31392270446c89af12462f047a28cc3183229ec0098f8f17c53f067c58a8920ba2a2a7c7cc2d09de11b25f1c8111e3614543c984cd1f1d251e5448be31d562a2c1a487d9138623647b7901d0fb227244d789c311b217fc16c864b06d61854207894715012f8e7e08be31381251e53e859d1dc1103e30a861d11b22f3c16c8f87128e3fb420750758b3a4012839c44920e31ac43df857c9b531d8c15e8da8a0df41948358cc120db17cc38d87faa0d717d4834c3a10ffd419e4b98dc31e963302832c39f20c71c743fe4cf198761c546788b92852f0a5c1508212a0c31c4c3fe4da99b52205282fc68303c61aca82ec7db20b7303c4e050598ace415e201905589a610d2821d0431461414e2e990519dd615ba827c44908cd413629e8caea09715f4817d02f08cd412628b84cd0f25411e29f855aa08b03fc1c0504381a62a3a820c441206940fe217903d8b1e159a81dc5930ad5034e0698a829f2f068c7cb4fe190ee232c1ce82d91fc140e61ce88d711c22f044ef88131aee1ff43b085f70bf21c7478d4fcb962e1d5c7e54dab8a7a36aa81bc2c10f2d40ae35286a90d8210ca622cc4505f13f865cd8fe12055262e3b784471316313281ac5470af940ce5e090319a0e2a1a1ccc001008e0e6412042bf857e1c743ca4d5d9aee3574328502f98f22472815c38103620902069c0d31429405607c80fb028a0632069d01501a5409e29e857ca0433db452f50159e76182c807c7c914fd3ffe7e9893a9fb314643cb4fb588922b0a1ccc2d90732403a7d1c5a320093e6e6ed8f659dd6174a7aec4fd096d083610685d09e9f1c9c351417f84fa1bea069c0d302fe1fdc4204f1d909a4062617c5ef2029304e4ad86fe910f17c40388d0e8bbb17842ee417f9e9e05fc54147098a2a1c243c945dd8206171a0bfca8b01a605fc42043fd8eca2bba1b8c01308d505fe0bf8a14841b05bc2eb417f841a221c1b8881706920f2c1e68f151386272c60d88d912ea304c7ff8c4d10ea22a40bf8655098e194a1b8c349102e0f2c65a8ff71386272c46c893912ea330c60683fd1502313480c8b430bba194425e85c50b920dc408281b11b9d0ff640b8cb5139625d41a489c311b2330c4e48923184e3fdc1e6881307fa313480c8b43185e29ec2898f8f09961942617c58f200a3d723b5c4b3001d0ff665a89cb12ea) (ReplayFast.packedGroup 6 0x15148c1467b881a19ec34a51858a1612328c1c6150afd46064338014a2ff19dc359517d8c2a205a8bdc5450c0215fa8bcc5ef1a3d45de2d4848ea2eb14f449d51738d0245c63418850a2df17448b6c5070df145ae0a98155102d45a615482d0a2cf0b7449d51658f2a458e64789aca2c30584639419f833e065417b515f85c6150c49d515d8cee1a428adc26d17254566271851ea2af195c272851ca2ab027c7d2515393ce027c4738328a2a30ebc186514f8bca1ffa8a6c53f0bca15728a5c3dd071945262f78d76a28f164c2b6514584aa0e528a1c8b50381450627786b0a27f0ab437d513d856e0fb289dc25507ba0e5289cc25b072544de0518324914f06dc45351358c3a11142be513382ca0302664c84d1f8125163008d2691bf01bc29e894505f2235c46f8c7911363322691c53f1976185469150ad83ce42b2898cfd3162d44be616851aa25b0f44192815f102d3e1638f8f852257132c3fd5129808e0422831c3a320c5449e1e8809b064944966958580a247181440b85c70786448607f838e91fb0ea442b88fca23f19dc6984cb1996224f288ec5f70ff52f865f08960985f0cfc61744ed89da446e1f9849aa23323b41934ff18c1a3fc288bc0a30afd44562f78c9ea227215c47e83a6a22318fc2e8510f9a6627025fdc1e706862fec3ec4d418eaa19fc6a04e5d879a3972886c34b11ed442e26284c71a3d442609e81391a1d441e3b0860f102544160da8fd2881f1874207510390b61ff2880c3cf1cc2205287fc2550df543f62a28b108d172fb43fd8bcf12761a2c2ad50fb869206ec33c8d0aa1f306ec68550f782ea05bc1c850f59ed222c40df4d8b8cee079c76a88e511d2309c42f892316d21a44109846f0d661c0c15d850b1b1543ce33d867d1095275e4eb82f8a1e317dc59b50ef915a22bc4664d178a7a01bc68b8d26a1db03f407c81650319219629e8864a1d71ad404e8f54a1d310642088b36a1cf34cc4e950e58cfe3642871c4ff0bad43860b4818ca1bf16342b550dd837a341286dc7330e6200c286cc1e70d020c9c0508850a1af0d7c86ac0890611434e016802b0e9d43460d783970619433e2c090cd9b721ad2865c6c709254326225844d1631431e1da83b70061431626d8804a187375c860c809217f20141d883b3217b136c01850bb8b0224ec4a550af850e42ba85cc1190bad251629e806f128a157a85bc531092142d6200845ca16714c433a50b18c123b1a857c143078142b64c386b2a15709fc1c950a9871e0e5413e83c09aa70e3c13e839487ab0b5c33b8d5303ce25e45cb8b2f0d660c9c191815d07a9429e3c98bbb0fb142960b1866ca1430a640ce823ea1330e3c1c982af1cd1421e0e986a4a073309c4d550238f820bda4cdc56b1dd6266c2eb4ffb8cd619d40b4818a9fef12fc20d4ff383a63fbe3998731060e0c2c7f3c14900612cd60da8b349fc30e8c6dac7210ff933c633e82db127526a638a86770eb633c440a881302c23f844d486b118ea36d44c38d390996309c5f689ad17261ff43c9813d04e633046168dd493531d6c67888151fc2204c33b8715135226b44d5897d17da2e4c34887fb0ffa3f8e265813d04e63f924d4c75b19e2204c27789a9102a3f840b086770e2a1e4c6ea88851262246c7f1869116b6276c3fd84c70c9a146a7f1c4ef07e21314227860b0a3533c63ad86770e2a279c4f289e912fa34e45f689af17261a4461d8cf10ff61ff43ca827309960a4c09e884e9cff234416049a98eb619dc38a89a91026279c4f4897d135e39fc34849a99fc61d6c33b8715135a26ac4d4897d17da2f045c986910ff61ff440a8273082a04f47f08fe596863f027f1c75b0cee1c543c987950a2a1184348897916b62f044ed88150ff61ff47f08fc1027a09bc5a14fe18eb61c5414f8295187626143ca4fcb82d602e27e0c4ef1f57058458b4f95864a0a7c1934f898a8e11042c04f4580c60b7417c4f158d8a006c2474b418cfe2d026d7c69d0d3e13726d4c42b207936663418d32962b1864626443f8a8a3662096c12d087e2a2a553c6e3070110fe1a48b1507960f345538fe6825b2c54821812d087d1b6e1a48f88825b192c5458a7d0b4227dc1a3839d1e2a3fdc4e189c117da23645e08d770ffa330c2678f1b025a313221fcb15073a278c3c690430c963e2c5458a7d1f122a148028a7b0fb2270c4e08bed11b22f046bb87fd1e8a380c21f909d0db63f944c546db899e21dc096899f10261b6c3914d998c2a32ba58acfab162935e630e8c4c9ac718644094d258e72338a60cc9b517b5303e29f85c6962b2c545454b7180b2023258ac9e320862c541a48f8913c6410c546883b16e12ece030889896e3201439c8a84962b0e5c54689ed907620224f1c035142923de0378cb511e32dc417c45bf832e099c120440f8ec211146cc4399a10e276a0a7c19b0381041629e8d24806b103c8218fc1020a2a247d58daf006a0cec0a7839d05b2192c6bb90650bee17e40148b43126e32e430f861d162e1d8c15e908113ce27944f48d3911e626bc1bd82990f2e1adc224851a829f192c0a789e51831053e1ce82d917da23cc6bb87fd20ca16fc1be871b0262258201ac14f073a0b6401a8399029e23dc46b88f091ef35dc2f28ff291e3053c6bb85f913c617dc1ce87fd0e06179416c8b9b035e3fec0ad837d11ee)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0452353058c3e205c0ae8584a6071d9463a53018eca28fa97fc4490e1631d297ec41725f7112463a52f9945e0b7c51652f78a7a4bd687387faa5e729cc5378a1307aa2922978ca6f0376284a745ce8b14214bbe02e8122a5db1c545424da5882e3692975ca41146a36fc5194e4d9c9a2aa42f28ac6967315040da8b38a5d309441c652e789ea134429b52e5877a1742971cfeb1ab54b860c6818f028a006c07c52df82920f02825c53d0892105c28c904aa5bb006c11952db856a010286ec70b0e2a2af43ba8abe9e231efc788412d85d204b201ac2010069278e40789e281a70ba40694d1785ae345a3c2c70f21b91e0e3c1803f0f0947363e091cc92030e94480412d840204b201ac80f0069278e17489e281a7203c06951f9894247e287cc34921f1345e19e8d16a3eb19e48fa4eb58a0e3ad267dc67f19f53fde1f98ff6a5b31f1c5474f9784d63e5a7e4c2ad1f91469e0d491a69f9701747e544f7891e13dc24952d78bde2fc296ac1d70d514b4e1cb9028a5a310bc2b752cf85be0c9a966c2df13694b2e1e48ed4a593018418452c78c161124233907112394af628c92bca58b41ac78d52c38ffe194c13b916b1e954b0630285df0ca14afe03182fa8ec70a543b152bd8eaa458e8b18792a577256c1c64d6d8a321d546b68e88a573002404652b7a48633da95acb431f554ace2f78d64a5630e744eb52af80de0cf417c52ad88ce193465752ab81124aa61ad830aa54f18042e252a5873a1ff2951d119131d329e33b8ca6a54306a40ec529f875e202a5cfcb9f09154a762d2856aa53702242b7529984ae1bea94bc39722054a56044830c9cab2f3c6138e5487ab1c541ea52939baa4a4622690b091ab23541604e559caa156a947c2d7064d4a3620b85ef19494a2e33e81950d254a2633c87051a194a1e3078c4ca50b1dc440a829f22fd36d61cf8db4a36346c42b3528388121a42940c1af12f549fe0d78d0c92f71f5c4bd89c2a36746cc3eb527d984e1a4245ec8bd064d39e616b8e78a4f7002c04652799a76206293bc4cf0992195a93ac70b0cf2334c3499273872e06bc1835271834e0762937c719198149b64f48814a4d7279c4a68fa4a4d31f9c2b352678e5220123b1c7630f2d49963058b591a6a3b1a931c70316c549862f585e91685497e0048122a4bb205c92dc15d0afd49662fc87fe882717dc209855aa4af14f464252558d161072929c44921d62472928c3c31b61493e3b183cf10294936442896d0c45492e38e87fd04de1e527f4c4f31fd1302663c8bc1181149260e6830ca48f1dc440a505b8fae185482d524588121a8a921c9e713ca25045f6855b19171fec2048c8aa4831794823523f90b6453a90ed21d138548f627284f30f2548ee25985d0a47319dc65b52378f121bea91ac237246719fc3744c538eb630d247bc34b11ee01bc629523185ce24ea917c833101148b63eb8b730d2948ae3948ce2a45304841c9493f927e1572913c70b0d2548964478072a4470e7417c52218bd21fea4e2c5ef1389487e03e85b697c72f8c28e4ca58e2a32926e3c5ef0e0e371a90ecbed243717943fd4d938a7a364a90cc60b10b9485e2f78d84a42b04842eb521383fe08ba908cdf50bde26ac907cbed1b09329e2f78ca6979b0cec5e6520d984e252a905c2df1fd548262a28f0922f9481e5e08c06a40b44245a1520381fa03ec02c80c0a4031dc435b829f102947fe044856aa3fb124485a8492a3f700e445d81eea3f31cc421386f90a0a101a8fbc3af071947d638286e6a0ab2c3c82a51f3949229e46e08a70a3e3002c04751ef84ae1bfa8f3c30b060e05248f351ed860e47ae1d583ad006147a618583070d4a1a9c0a484db23cf0a2c01849a7910a269a5a3c6f105122d1c46151e584aa0e3415b86faa3c705d402051e1823e010283fc3930b9e1bfa14ac29520fd477e3fd87ff0e360e8466050eb972e31e4838857d0b061dbc3df85470a9243aa838cb9718f241c28eec35d06be00728edc01d091947662c885669e93152c7a451d78c0a1f5c4e189c113962f4c6428939178225d420c8417181e205c7e1865102b20a8c70f4ee58b9a17140ac81311dc947564048805076630928e9cb25076e20228e8c56f0d420c328e7c5310b3a19aa674c71f19d124061ce83a307a624046604f4b9e961944329850d026a2d128e6d15f05c221428e5c02913421c8a8e4c7d916e63332871d0e30ba5447e16b911e8a2f145c2f691a2a38f17c432951c5829202328e1ccf514d140d61f8903487ab0cec1ea4e4397da24ec3fd8e6707ea17cc2f78e42a3832cac74451bf89b610d28dec7d7136a270a8ddc56f193246c28dcc615102546de33c8f22a36b169404651b39386309c8ae51b1881245728d7c4d3096946b614182d0a357050c09151a998662c7a8d3c27b04b1469619f82d717c93eae2728faaa347182c3284cc99066201259ac41908222cd224fc29f19910ffe5d4844b093e0ffa8cfc677233a06cc7e7919ea3431604277857e83672e4c4ab81b2a33f3d5458b820f04e22d0a7e7c1e51f9e1aca0aac09d0afe0554067519d837206ce0d98b36a33718546065199836a0b6c17d51978c2a34528cac44923271514300857ca323112420b8370a31f17ac3ff518d8c36205a8c5c1e518e546261d2806b05fd44fe0fc82b5227d461e2ff8dfea307) (ReplayFast.packedGroup 6 0x510e2eb838b28831f2c0fe81aca87f2bd457e8ac315de2b9c56e87050d22313c67c4f1f8cee3c7a199c1ad066607f2a1ecafd271e2bbaa1ccc0d286f50f4562540fa82200f4a07869f286e438c217838b035a4e249fa5437a81e1a7ca0894390c6e13fca1b85d69b8f371c5795439a81e1a7ca089431287150f656f91791569371e5768ab11b8e2b6aa1dc5ef190950e62e994378fa60e2c19981aca8631a7c01f800d0fa217442e984a3071610cc0d686c503f9503e871838b070e50c425181190062503c36854359582182c56d5431a1c60e1c4059411081247bc2e885ff28460f0c2ff8e8d28622a2c3eb9433938627046138bc1181a3a72a18caf715d62b8c33c8817285f313c348542d908a2012a15c60b15a950a62f78ad4a84f0c1c186835b011d509633c922ca8472bd457e8aef128e2b9aa10caab156a2ab44a38aaea83f2aec55f8ccd157950463e39410a83b2ae45528abf1b8e2af2a08d4110d3e5074871842f08620e2c1c381190dae06b4018821b05195076a08869f0c7a0f6c01f941d0d8a07f40d6838b0ba55076006843309a61742971c2d708924b8aa0dca7f151229ec8e08a86a833293452d8a591bea2952650c5ef1941505e16b8b32a82b0b5c6a05413801a10cc26984d708b21422a08d411070e438aa08c63d0da21b3c97290e308560e2c08c8031281f070c146821b035950363fd940b94fa17bc5415409948628b45208a3f147a2c048e45407876600c2a02c47909ae10caa01c26f12c1500608c814907254ffe2649360a7fb18ec02053fb806212ac75b53f98df61cac736932da3d64cb29fbc17102d60e529fac2b307d924960b5805d018122b6224853d08ce24944564bb1976245fa9f9c3c5078e2c5a9f8c7070eaa19fc35886e910fa261a9f7c1e50ed21aca971c67f25c54fb620b8c27179e335c59ccb951fda158c59c855aa7d7438c6e985d697672ecc2b753e9901220143978bf3028605249f3d0e30bae374c2b753e58f721ecc15282790d7e0b3a82aceb71cda41529f1c03b007a1e1a9f0c6bf26a54f7e1738d32a7bb164c8ff53db90d200528a3c089228d3bee0818efaa7b30ef424653d79062470a4efc39d254a277c1be4109913a04229eac39d1c9d4f4e0da884aa7a307d419b40d98ade03642b353cf8cb6159a9e6c35707c602bc19b53cb80de275a9e4cad313854f1e15487b89707141c0ba8b8280ef212c2058076a78b1eec3d98285059d4f0e45a8872a78312cc9a153bf828e062a9ded3350ce14e9e3be93a6a2b311ac8ac846ea77708cc118828105a14ee601884310acd4ede5f68e2c98470d3400987df184603429dac34d00262eba9d9c1cd06154ec60ea91e70d514ebe22a858aa75b008407c80f30cce16c299bc62b266d4eae3bc93a985961eda885c53d1a6141e688590789e631d9479851258a7a44943eb53a78ef601029d2c08506114e8e2f285caa74300fc01e8031024a12c49cf82d30e8e0a329cfc7ad0f3e0a329cec53f0bb6252285ecddb23b2052485e539b8ba6174408c9399895600c2735c3b11cd54e5e1a891e6a72b27dc9c9c34514954e460e386a6a71f1d9442e8ceaa4c3071418351c39012318c402509d94a2470c50d4d63938627045f68bc12102498484e87611ac542761e69065213a37548ef526193822f0484089c317da419440b8bcb0c36375458b926123bd4e3616f8c18a717094c020538983e61b5a9c3c7ab0cdd4e161c9816d02493dde16b8f76a707202c9c0c3b326ff0ec4018537d901220141d98bf2a6f700f474a5379906247529bbc3071aae0c329bac755157d4dce41d91d4a6e327944798e08a6df092c1c6536d8a0e01029b5c33906163b6a9b4c77726cf1de402053658df21bfc158877700814d8e03e929ca6c309dc889535f8a82150c58d535d837a2e4c13b82f6a6b71ca437e5359838a003a913c679244d4d5e14381dca6ab0a24186535383a6421c35384db23cd4d465cb8b2f19ba1f04193534f83ce29529a6cbd922f93f3e2f78cac9ce32c9437d4c2b806202e625385d080b3016405c498382ea39c2286c4470a1a11b2431c33b03ce19dc0dd869512f2260c5cb8b2f10c623848bf86b506460c9c7e7820f05ee0bec278815d04de04e46ea8c2aa05f40bc2c0534b8cee48b29a4c56b0ade167421a534790324d1669d917ea6871bfc37c82b104b14d0641486f8a3a7474c402533f851200c262bcb6913d2315a99ec60b1b354cee2248e891b7336e42c15339801a12bc12d5337895621e601881018226174a033cb43109a019c0808878a3af19bc33885950a692f4e5e985db0a7e1d6c8eb52ef82d64bba3d2c66f0f4a19b299ac14503154cce3838a3ea66305d4994532f882e119a996c11907254cae9958a40a5bb1b2c96e532b947a26a4522532982da174a6efc3e31bbd4c9e0f381eb037d4c9633f86e6a647145420a8466a64342844628cc0a63f006c2d951298b9617140ad9128a63b020402f531b83c245fa887c53d05be443a05ac0b5001d4c66381850b0f65468e2f7860b16aa14f44f389e513d625044a68bed12ea347c687857d0ff61ffc8d18419027211343908be2a62f13d472d531593ca2c7a989c3c905be0caa988c0a9001d4c3e13c82ce80a7014c084530d9276279440d4d679ace32b2985c287071906860d08240a6133304462823ea60f)) (q (ReplayFast.packedGroup 6 0x332c57a54f79d1a1ff2a7acae9156a2a8c57e8ea7194e2b7aa79c9a915e553c674e8afca1f3313c78f8edf21f21f644e189c1184e2f0440a8ef329022a324e8c4370876002c4e854e788f6135c21d54e389ae1ee2a44c02d005e0efaa18c471080210da199c33326620104a4494e3298250c2a71c69f29b950c6a44833328624cc402083dd27d60e1c4058dd30ba217fc08c836b07ae0aa415782b707861024a7194e729d33c7ca7486c929df53bc5738afd15de2bd440b8705285d53be7468a8f102e279ca76c97d29d71a4454254e9a8b22a3c40b94c913ce25f4a4054e7801a1f84a72945f0da610ac01881c90519539636387b909ae10d2a71d48927d60e1c40583331ba61744998804107ba51a61e18a8d081217fca348a8ea9bf537c6058afca9bf4e54a6894bd1382301474e4c0b98165342a44c333266201041578c3129be1a7c0d6533b813e4ceaa36cf1f28da205ca4489e6a9ab3a34a6a8ae6a9c31ff4537839d1479537ea60803b2862003400493eb024652cc0169477a95610d2a18c333001a50c4a3b869f16ee5374020811f02ea17546e984ab04ae10cc37d86bd0f11537615994db84a206b2a3bd431066600341e18409077a10dc8f785d102ea01041ee83d728ee1b3436394cf29b317fca6bcf1f297e532440b89e712fa1a4474694d595de1c1457a547782ea01041ee94cf28ed534e54594d1a72a1f62a67c80b070e175aa3bd1ef0bfe0f0ca3b54cd9f8a2a3aa65c339060d531e78f94c90d2a531c4bc94af15dd53265108ae114ae3d8c69d8dc0a98f1a544bc8bc113523d8c57554bf94562bf45788af714c23a740f38979172e2d02a18c33328621a7ca5f8dd3298201040ba94c126520102a62c817102a1d6ca2954c394ea299c88689f4a9830adc15786faa97f17440ba804118620abc0d654b7806a290aa18c00d08720ef401694b6989f313c57d4ef99e3e17fca18869512f22f0477c5431a8622ba2a5ec97916b62f044e488170fb22beaa5dc2df149552dea5b94b982ea05b42ea54b78012048c2eb54b5a962410c53c8a6f135229caa59c141024552c68218a76a95f2f047b154ad838a06b2676cac519da2a8aa55c47f0ad552a657394a915e9317e16c8c5ea953333457749859d1226146fa54a7946e28fc7448a32a93706b43e781fc86670ccc01f803d29360faaa52ca8727aa28c2a51c307061a0d4c99a54a199262a2aa4fc0f901f60514048549d8cfe1acaa4dc7cf07c930be29e8ab9158229446178a36a9332abc29e8abea92f2be457a8aef1452297ca4ac755292719fc5fd534fa69e287aa48caaf14822304503548fa71e2ab2a46ca690a7a299aa43c6b3288719fc54354298d221feca07d4291555355e31e85d4870b17fca3b4333807e503c871838b070a1a7c35f8332870b0e1487183871016503c00683c30812355c36386c9086a00bc26991ef164217442ff8637288606bc0ef90d70f965216a43948529173c7ca44c97d1a721a54a3f5487954628ac5788afd15d22b145308a0d08923a6c0f3809f06824d444bc54438d9200fca21548593ce205aa41c97d1a7251fca40cf1f28f551fe5708abb153251f62248cfaa8f71a5474d8a3f0376288a9d0caa315fa2b142248e9d241a160a6abc38521c60e1c405940f078610246ab93a10bfe13fc8f79477a8a23f14627543b95da2b9474d8af8a743503c1c290e3070e202c6ab81190716003400483c30812174425184b10a0213d421a803108fe1b2ca3b866b274206bc0e48f1f21f2313c76f8f1f287551de018840910160f0c42087b9050251446279477189e3bd44e189c1184e2f04a3d8f6315dd51ee40a8ef328f33a6c5435477a3da0ce4a3ad4730fbd313e5768ae515f23d8c6278e9aa8e72704a37cbc128d73d8c543545195f62bf43eb8b731d3950ee3ec89c31382309c5e086951de62052a18cf1f28de3bcc91690109aaf438c08c803d001a18f459084a309ea10d423f84830d961f346ab926d906a19aa6abc3db006206342b58d5724063bac0e491ec870b503c00683850d8e1aec21b4385a81e00341e1946b0d7a1a7c35f8433005e134c26b91ef28e649b42ff86270a0e50c494f880b070a06b40f08a8f18163bd4a385431807e519aa09cafb15fa2ad4a1d8adea4db503ca359473001a1af421984d323de1a7c1e194310baa504c1c58753035a0784547926d16d25142a39c6bd0c7a1deca189412a8d7503c0068439077a10dc01784d70d9651aaa38d38f15d951be40a89e712fa306c34a87d715c943e687c8afca8d7175c2e883870c4e18f4283946aa8db48b4574546b807e202ca335469902e279c4be8c1b0fae2bb474d8ae4a8cf0b3ca32c8410f7143e657d8a2b15d23a9c87c8a46a8c71b0ca20546183ce4e3aa2fc35d24c15136550944d15e9517678f8e8d260640e460689e712fa34e43488ae115763a2454c541186ba0c1a81ccadf15462bc474e90391be94c0e7468af715d62b8c55f94452605503ea079411007e00f4a2dc7cb07d951665738a2914be2914431c2d710c54d1e0f39346a8af2bf4561860b15b951564d4942ba8562aea1eaca2b15d2291c1ea8a60a8a72bdc55f860b15b1514667586b71536513e2248abca89b2bf45618aef15ba315c74450e595ee2baca22876521c9512e57b938f15d551262be9447889229eaa22c4491539) (ReplayFast.packedGroup 6 0x4d0a07bc3db01ee202c1c393ea81ef0ccc07b83db28b610a4a88c38527d5516e19980f70d3e0f6caa794852ac61b04aa9951128b5559e69d8f62aac70ccc07b869f07b6553cab154af8fae52bc4e05563aac65214ab383ecaa9f00fc15782a91ba648542eb800f070e0464213954eaacf558cab2948507860f5cab384232ad7003cab4c04109fe4852ab3c7d10bfe102402086272a821f5c4e189c1179e3014a1b8afcaacb2d74a8285d0aac70f745a983dd290a2d74a829510a7ab29d45768af915e64f54521556195e22a8c57b91c115892eae5768a9f144e2b04504867f0eca11245d54bad95f62a8c5158a47158a28342248cb500262eb21b8ca9b14462af41b88a04aa93526429e9548aabf2bbc52f8dc1145155763ff85ef155a393c557555b95e22bf455a8aa315ee484456f54ffaab653fc51b555b9bba278c538948d1492284c6a08a72a9ff29045178a2d147e28d4a7f8a0e93bf0b644ef554595622bb4aa28af89943328457e55598a7a3cc2aabc30f2a06175a650caf1156a2bec57b8ca115bd555606f822aa3e747cc50954b794ea2beca5b8a26aaa7134c2018432aa3b1d6c5394f09938627045f68bc1102a29e45788af727aa291a1f3cad915ae29546658a1e87b7521407b869f07860f6c1f383eb007e374ca8e85ff1e12201440585d7072e050c07f95030246002c3e887e10c8e0cb432d830b0ad637dc5478433102e1b144f389e5183623cc77a955194ea290c16c837c9e1352141ed83eb007e374c19982a9055e0f9c07b869f1e1210a4218800f2aa60cb42eb830b022e5542aa9c083010255461dd954f851a00c2784d51d0bfe52141ed83eb007e374c1f380f70d3e0f0c3e587d1065a175ca81830b1e11553653b8afd13c62912aa5ca6913c628daaa4c7071579551e5788aa315ee2b14224853d0cfe1d546c84f09951e3f147845545953e2b6c9088af2aa87410c531437188920dc2a8ed48507b654741f5554195f62bb454f8ac11ec61124a9fcd3b19f554f6538870714e554ee578870715ed0f6e41583daaa730ce4a9bc7df2a6b27245b494e8aa6752345348d2713e953a65438a7f14f63a245445485807a374ca5c5477951e51d4784cab114ea2bb45608a4305b214f433f8f091ec551b633f8d08a8d3410c53c43db8f9e174c2e8816d1ba600fc1f240f781ee51dc19993eb024254142e885ff070e202c08c838b06d64cc41e1840907b651a41f6913d007e0aa40078421084a00c4146953328da521436981cf29d152160d786c903b6435ca42546d835e17fca368c4eaa671894a6787c92a6321043dc86cea8d30f74a8843db87b61f2ca3455058806003aa3bc0f7266251dc9f588052a0615ac23f90570ba2209432d83eb07ce00fca82503995fa40e457b52f1a5e228baa97c9e72a5b25f469c869128fd5496a9285d49a7b2bbc52f8a451586282c3b28e791a7a206aa90ca61067e291a753cae915fa2b145518ea725f553be31b8040a8ef51dc99883c307d654742ff952129dd54ae041800e816f02dc00755298eca2a1aa90c0f7266251dc1f582b70552547401f95212a46549e9f59525aa0615aaa91c6590cb61ee2a90d4cf0c8e1ee44208ddb2a3f540c9f5551d807e546e6e985d0aa3311fc3674f4d93923d32a8bd4cf0f721fb44205477905651da99dca9914ae2b8455d933b140554565348e8914c9544e5388a6f14ea472453954df86b60c22a67c47b09ae14caa3bc0f727d605b4a8185d109a6100ca3b50f98c4e010207bd0f9077a533c07b54d795821d946c954bd8bae0e16090800e81ef03dc1de94b907861024a8a8385297a4b942ff94df0082189ca6b94faa9bf1f2c1c254d993ca205aa5ec0f7070a0ef4a5c94e70d8e1b2421d8041005e174428387e1059e1ee21c2d515078610241c292e4a9171f5c77ccb731d35332e0f38b4081ef43e41b583bd06660f0c15b83dd055e0aa41eb85d70ba204841c38119001e202c07b497f96062a2a07bd4e7081203dc20f8031051a06bc4bf8ccb0d9a5362665c5ff199525fe3638ef881ef17fc07b897f199650ec36994e9102e50444f381af291550ee5788af729e22b145518979172e3a224bfc5ff0c4a53ea07bc5ff0f721f8442086250cb6198c492943b06723c7c62794df01ee018453e85ff1f8a2ba457e8ac51d4e14f44bf543ba97a53c440b89e718361f64a1d50f9a1f2544aa8ac3bd29725442a89c3bd29720fac1de951196420102a83cae715de19e4a1f528d95d22ad45788aa315fa2bdc56f867925195406224910aa1f30ef42e890f92a020f9c3e59506aa1f46ac405550780760ef487c85d12a020f9c2ff82a9056e00fca7383c30812541c665cf1f2a1a205c4f3897d18361f5c5728aed19962bcaa86cafb19325422a85c14325dd54265748af1199a2bdaa83c7b9107654163e88646aa03209440250f9877a0ccc2eb85d121f25402a6bc6cd29ad540e02d94b2aa030ef42e8882b0bfe0f0ca77c4091e3e53baa7fc2df0a7a3502a7ecf1f1d1b371c3eb89c3184e3a326e3cab115f22b0429e8dc6a1f300ec4e8848308fe0aa415b94e708121ee436586c70786209462785ff21f22a3c4208ef9102e189433181af13ce306c3ec833929fa03ec4d2805b1be153f602e80bb296603f2a7dcf1f29ea205c4f389e512fa3a365f694f91d1a50a2a7ccae715de))) (q (q (ReplayFast.packedGroup 6 0x4e545d88a84a9c31754336816302452c4e58992a4a95353543eb89c3184e2fb4a54869129c15466a6a8409077a59042e843339ee603dc9a583332a325782b26c1cf060d592e41f867102c6062ab24ca571352296aa19ca8528432a34987c9a91511313e9528a3a844b0c24112830c86674c3c2048439086e539c1de802d08fe17442eb820d25de0ccc313862500821f4c0fa883f1ff60d5c19b43338bfe5084a118f1f189e1f446e383330fae17bca198ad8ac8f26a45574c4f8bfe313ab22c9a915b14c3eb219519261d590ea6a8409077a17443e696419e3e18a46e383330fae270c61394f90d22503aaf0d60b2bc1576e2808dd2a1f318ac87c55bfa9120c329a5cf730da14c3eaf093eb0ad618fca814f7381ee576c9878d01269656fc365802d09a657ac2eb9627041a202c2ff80ff1d3e01741cb8df726d2581437e8237151e298c7558ea91ee60dfab1fd0c72a8558e61ce8380ac634e2c37d551782e6017a987d30f2bb64d2cadf86cb005a00bc26984372bd6175cb13820d1d3e00249b486fd04b215ac01f82cb2a46545aad0c113023a58a29a5d30f0daa11c423f934b2c6208341de856b2b4218ec3e955a18ba6050497795a0a6974c3caed86d508fe5894215856b0fa258c49a587530f3658e43159634ac7b410c53a8a792c773b7c6145639abf258d2b1bc60b185158d654587d713822f04b19ca8f2c5729fc67b8a82a6971024b10862b2c564d2ab18d5db0daa11fcb12856b2c4e12c421593670df64e2cb16962f84920102b16d619006158ae04580832c53587c01856278ba258242eb562588720ef4016802f0ba2588e2eb8e9f2c2f00249a1530fac2e1b2c23d847f2bb61dd437c86fb09560ef42b59621103e1ee4152930eac43174c57f805b2c3f3e9c007561daa5615aab0dd50306195866040800eac2f576c3ba90570df158565618caf15414be61c095831519419e0f5884b20cd37766ee92f8ac2727245b48ceb150d584600781f70081583e1e48a4eac1b06ec50855dbabc6576cb03ca8f2c0e2a2ab05d3eb0ad658260b79502ac0f17fcaff56058daa0d44ac98217066d49e65508ac32bf649e46355603abe61f62b00c647007e141ca334c4f989e5142affc7d72be740cc4e04c4f989e1f5c4e189c1184e2f04afb95f3102d57f61e48a5cabf729dc1e48a5eabe73b041e495f2a26703f44d8913301f153c65748af115fa53c45898cacabf311fc23d866aabef29dc5778a5f2beb1d9458f55f3abe629ba760cec114ad57ce74d8a709d8329647608e98abe307ec12f82b8abdf29bc53892f10cf21a52af6cb6919d557ae82b85d0abd31f5caf3c9c317da57545464c4f94ea29741e48c4eaaeb55d454655e583762912aedcd012bb611fc23d926d0f9a5792936c62924d95796af1863f2a4e2a342049574abc74b94af0c5d12ac600f46e95575950e55d4aefcae515562aeca079256abbb2ab496b8ad6abb7415c21a86d509ae2c8488885d100821df416595d9903e1ee26f9d5db2bb227644bf8df32baf575c5434df394ea29bc5328a69089237caaedcae715422be45618449272a37caaeccc1b0fae11a2aebd58319a62a12aeaca85195a2a1aae9cd4314f557463138508ab9f0f641eb8040ab9b3c7c4ec89db12fa265cae5c69115c23a8457155c98d761b1c21a55c7855e0aa41465491a9222afaae2ca870e0e2a2289cc3d722714db620186ff29822c3c1c585d902ea4db2ae1c24f0dfd57062848040a8df51bc4bc4d8195d22bdc6c08afcab7f1afc3658434ab7b2af43058ad6a90b52141f654179446505c52c55bb9f96162aadcd5a72b1d56de5618a4514be39e45054e7b8c7a1dfc73d55b5870a0e4aad9c7750df556c6a60824f0df61bfc2588788ab5f495c53f55ada3de003aad5c257001d56a652c870714b5569e5438d8515115696125800eab47552c56255a18b161f4aacfca751aee290aacbc343166554f6acb953d0ff556763eb94b6ab372acc29e8ac2ab332ab47b18ab4ab2f35dc5208d85147d565655992571585564e1a8830a9c1b2bb457c8adb153e2bcc9ea8e0d1be95646534809f13e9529ea538a40ab1f2bbc5508ac31d122bd2ac6d04f152d562e3e68458ab1306b4007558794ce2ad44f18a3497bb2f7468f558586a60c2a9a5d04314de29d4978934aab070e7451855818efe0102abdc05f001d53b676f8a8a99eb239c60d87d914ea289c67a8a5ca78f0adc9e34ca5a9aa1feca7689d88667329464894d5066555d67a68b5b1d3532965728af9194a2bcaab7c98116b62f544e487d71562347c5604b8395662b0c92b8af88667309c5f687fb29f103de19980f72ade2e0ca60957508524cc4ab5957c905320ac9cd824f10521beaabac0f717065304ab783332af605d4ab495752af3108c0075575aaf605d4ab780f72982554cabc554fa3d60c325c1d575266255bcabd954f2ad203dc1998b830842003a5c1d057170655daabfd2ed15110f561ea8af6aafb2d74007557b866603dcab78b5d2ae155d6ab780f706660ef4a5c92150ba255d4abcd36d2aef1bf41c585d6aaeb0adc587800eaae73a0c02043dbaaa60f6c2195571a476003aab7d54f26620fac07b93312a9e55b65918040aac717442e990572a0652aaaa7d4c101ed23c653c8a470fb20b6447854f395ca2beca798af8a8b748b454243db805e) (ReplayFast.packedGroup 6 0x57e433a862b0c4e051c1df8ffb04fa56141a986fb01ae4b6c19b40e186660384402880b1a023324b4e8de70f9e5a8c3e6881f0ba2134c6e990c709be37748d5804301fe0e5c204968d2a2a2a2c3eb8aa7138623cc543968114ca29a48e08a72ad035a042a38a7eaa2b3774a8a8af3237a2baaa8aca8b1bba1f5c54189c31392248c5b496211e6e5a94a8a544f9d1229a279bca9b1e6e513c23356a591e624ec54386852d015a3623f8483085e5a32b51c5d30bae18f46e9568d872e28c46ee81432a0624940c6968cad3b0384402881f2d395a861bd815902155a76070880b100a174c2e8814309a600c413e881d1ce15a3607a8a7d151644344fb551b8f2e09c43c9511195522ae451d88c1140109061c0837d05360902663c519089245e45e8846681c3038431f833304c2379c36c803b007a1a7c34484092222174c269811302c60474ad08031001e1d4c37b82630f9e1f3440e81ad2936078410f821b0d8a0a342198535072e0eec338830b0112331c3eb951b13922bd456e8ac31542248c6d34cc7953e2b6c5608af30a32112466386b6aa371f5c9ca89c3139227045418bed12462da45978c792a362994534966188921adaa8dd06b13aa1ffc26780291686268439196211daa29fc53d83c5201641ca6f3c63f007a546a130c63f007a44442e984d31ba61dd4ad040e1866603dc6f38431085e038431485d32a06437c1308b232cc259a602081172aab595c01842618c5217441309554ac2f560c5315555a8362bb454f8ac115e63d347444fc98e0e2a1a553ca4d14b629648e08a5084c318a441a96170eea20b2070c3331bce10bc34f80f704c22a9c3e68d750dae2c8c423966100821e04b2b96730df620b47e4856b1212173c2db80e12aaa017ab10ca4d14aa294428c968c954f379c1308b23299e0ccc34f87750df62a9c2e9881f27c92a9e3ba96311f3e59a475f42618666379c217869f27d6540c2b582610f9a1b5c2db92a907760c3470687d7138627245f689af16d2563c5418aa714e22994a52cdf514e52a9ea528a8884c30ccc6f3842f0d7e00849f595030ad61a7c07b82610c7218f42db94cf0f9e207c41389250f722a9c75f82c900812a9e0a1813f061a0d940794261885e1afc01093eb2a0615ac07f869f081217446e996170f9e1f3401f84df124a07f42db96211d7e048c0c68009008603cc1308339273e0e5c5458a8d0fae27544e189c913822fb4479892316d231e43ff8aa70f7e1f0c53f854714962a1cb408a6514265a6e2248cdcad030df41c083c5078e08f458c4aa7ad025a6cb4e864d2d3e2a9c6578a64ad3f32bc526569d94da2a9c52a569bad1a2a9c8278a64954f23cc16f8a87154e24eab46d04f14995a065348abd259a29426f3d68d0c520ccc34f84090f9a17442e984d32aa6540c23f848308f61b1435e866d027e062c018812325de030c07c826300860ce43e79681292e0d94174830d072e2a2c3eb89d514fa270c5f687ff0bee17e4aa48c931bce01cab4cca4f19962862b4bcaa5195e2a42b4acb4115ad5a3620487cd2d255a065919681085a174cb46881d2cdb58c47cf966cad272a3454587d713862f3c53e9691950645e453f568f957217bc552568d964603dc416968b8f0201026bacd750ba15a06aa99625ace20102b10cdd3007e00ac08b825d035a5412b0bcdd32bb618f44165533872e522421986c5292e55741f34c2f951637743eb89c3138231e4a9989b5185e29f2a61d4c3145d42969e181be9ee7324c09d8c8491e30b7c49d433386663dcc478820d20ae11fc23d88052c2e211431590a50ba5585e19988f1041a0ef482b847f0ad6201401e8dd3095618fc40e96209b03028486448f186663dccb4096251b02585c40588052ac60e5c32d85ff0c4e15ac0309627029212ac82b8031218e120c141828704fa1b44738875325b608ac19c8a8b185223c2b0bd68108720ef4016802f0bae585c091568795165a1cb44c9c129a15a1e5e08c792a663aa45628ab514c245545065533aa662922b12d68106663dccb1288052ac6207c422568186663dcc07b95e32d0218a431386251ba6175cb058439008200b401786d125de202c3e983b92d0b0d449e8560bac16196c402568386d22692b40c3332bc63dccb3d942cacff345c504567d95564724556567b903e2012b3cc62b29c159de091938b0a0e1752b23caab2c8e2acab3ac3370fa559ceb3884ab2c621bec124962cace31be415886feacdf29bc58f8a569b0318a4af585d10ba611fc23d83bd0cda058cab143339ee6102419994f30fae270c61394331b01598e3ad8a5b1d2e29cab11c97f0fb1360657486771b014b96124966b001d0cce7b983330d9e11fc238847b1cf64b9431f9623085615acb31966dacd200c2b35c1f1035959a6b2b8040accb295cb328a3caccf296c5209665867e0be2b31c0812cc301043c0965fac62003ab11c439077a00b40179622a6972b0c5598a451182282a972cf7306664d2c36792e5085611fc74a565d838606b2b2dca771c0e2bf2b2cc03b0f12568274ac5d1096215acab18e952c41595e3c0965584921beab29c0412ca30474007564f8e2a4a929a5c3330ba617449a58f730d9e11fc972842b090615acab1962115fe016c0b1816b0ea61bdc00781c30f9e06b40f0821f01f65906b208ae522fe3d365b48f4cac83)) (q (ReplayFast.packedGroup 6 0x3a96a5082452aa65af465095452c9617fc6198ea4ad7f55747278ad8ad7b18942e856bb9c9e296ab25d5530ba158463838794abfb2704aabcbc12a67381c5315525aaae0ce43ec89c117823ab42ff961b0ba94d9e41f86250baa19ac2cc964a9d4b3a949b38a70aa170e5c030830ca9430914afe50978cd6425ca924245848a1b1441f94a12a86091441f94a10d8a10bca4a869f2a1617fc31b96111d5a374c19c89e713ca555c69c8bed2a65542e238847f0d3e174ca85961aa9431894afc549595ee2bec5788a2b292a2982122c42f0d8a10b423d847f0d3e102441f83db151657e433a8a8f2c2253fc19c8ec5031200c41858a8f0bfe3ab44f28bed292e2a2cb088ec529fe0f6c313806100f601040078245160e06b41cb81e10ffa523caa494a0a58f1f4496356b9a1be18942c696b7a66a19bab08c5ff151e3ecca51cc2915154b1e070962900ba0ccc07b94a32c225adc21896591f662a2c3eb89c1178258cc40985ff258e425c2e856b7aaa610cc26b802d2cb23ecc22c8783151635442ff85d50a124bbc2e885ff008230a40fa8339066d5ab653989e31481500e3838e4f1b0a1d5c3ca8793027a131ca0156a994e2278c51f5611a9461b5a999d3331481528e070962900ba0ccc34f80f7081211fc23d842f0d8a20fc1ed866b0cea17fc3138a8f1f66204c4f38c1b2b3a528c0a38ffb2b0a035c1a9807b2c220cdab53cbbd23e55a4e4e4892316d233ac1b8568d95f62bc43eb867f139233b65b48cecacef29dc53685ef14cd504e7d794129e9b2a1c7a68ceaac530174b1455fdacb257f4a27cfb3154e1f5c4e489c116d22f0458f8a7114ca513c539563582e658d2a1ad43515f559ce67b8a6cabfb29d4afe9540acb3558457d563582d617527d7cfaf156958beb318812ac5300f46e9820ca6cf345453943dbad02371a02ed62906660f6c7c080e100ba1a7c9b35629ac5e0ccc1ed8f810862038402e869f22de533c35f803b03fa45bc10686bd108259643a986f72c6a174c2ff863b2c5158d608e9588ac5f0ccc1ed8f8101c2017434f963526cf58bca67936710825962b17cf8126ce1becb18962f0ba659dc2b59673008159de32d86592cb158be7cf962f1d7d58d619983db1f0210c4070805d0fa245bca67916f108258d4b2cd3e50df558d63a99634ac5358cc4f3894d1a72306c3eb8a9f20e62b028b7c62b0ba656840b1879b20071e7433843db8666017435e955307b61be437f8777041a4e2a6f3c9e32c51017607090031bce0ccc34f805d0dae40dc2188f8122dd58f61ce9629963e28b28b7d16f2c5258f4b2c8646acb7021c2b55659ad22161c020856b2ce20204b3980310dee0aac146563da2de174cb488041022e5a32b14d69d0a6a5a9c963551d810e420a963c83f2cee1684335516fad5a1f4a7c0c4b122dd2e8616f83431f010176199842f08124b1c545968100ba12c45d0405d81c20ccc2168409200610bc36292c715165a04b568de70d3e01742ff962928d2410ca8e963cac530c1c1868369010a01ec018804104924b9202ec42d2d5a11c423f869f0ba6162c02e9690a58f0384801883f2d51400eb2d90031bce0384199869f01ee102436b903708624b1c2b296592c525a4c8b6c4b122d95a4e32380410b26063cb495629807a00ec0b4817302de1e2402f814b2c5159662e985d1096259643e885b706ae0104b5ac1f5066e01740078ebd2c615ace536860b14d14b1e2b5962709625aac2e985ff0fa25acc54f8adb15f62bcc56085190eb64b1ab59c7d713822f04b58c92b151d5aaeb2c9502acb7038441f90031bce0ccc34f80f70dae40dc218969d2d4a14d4b2d85650b4259dc32e80412d2759c42e7814b2d1b00c412482c7051959de41f85d30ce204fcb25565b8ad619d499a80e500fa035c19b9389001d4dc61a88306a007379c07083330d3e102423f847b085e1b148019543060e0ce43e8968ca00720fc33a866b0c56189431394a32b0e5534ad194b724ae17dc76f853d0bfe1f5c4e189c111b231e47d2857d19263dcc04a804500c24dc453c958320054dc62ff8c290ea61be4b1885cf2af5400e53c8a471456112c80152d78c4a1634a855037aaa610cc1ed86f90dfe59c401680092cee00f43c44de7a912379c07083330d3e1a2496b86d708665a4c10083bb29120e5c36c87d32d5a5aac041856b0b0e174cab980ff02860a3c1df826304fa1bec3a9903714ea2bec52e93711c0d40de3eb89c3139227045f689af1782596c54187fd0ffe133c2fa887711a6267c39190372d5f3ab454750378c9a40dab55d1ab21c65a42b49c3bb29125a74b5296910fa6020c86f52d7a912038441f8de706661a7c204847f08e210bc3628a8d2d565a4cb56950b151618dc2ff83bb072e5a442c480412ce2173c02f814900f60efc96b827d1b794b5e7628a7d18524b5c56f550b8ba6542c2c556ad807a596431d85d2ad570384b54d5f92d4f18943e956a5ad3a18acb2c85d2ad3b12c431385d0ad234b949c5800ea5cb1bec96d95889bcf0eeca4480e106661a7c6f3969108661b5cac996270292020c25883bf04fa4b9491b5691881210bc3e89692ad035a043eb568d95161f7cb40c9c3179e545653e96911519379e1dd948901c220fc199869f1bce10cc36b95930aca589c0a48089096214d47fd4de787761a7c07b847f08f6) (ReplayFast.packedGroup 6 0x191601f86449d2b017465290371d2a517682b94c8a8ab40e4a26930328aa5172a64c7e7296b589c2b54e9580ba1b34b0594c9206e52d423f8ca50ad65aac652842b00ba11fc2b5808b0062020ca6490372c163a543e4800f1d263e9aa64c05d194a167c2b5903729921b1ca7054c980ba32942cf856b206e5324a70d0572c4d5326b05903700ba1b34a648a8f0f965b0c12292f2a9930174652859f0ad6022c8ff847b1c1b1f847fd4ca5994a017481b84370d9a1b1c7064ca580ba40dc21b86cd0d8e10e4b0594e108120ef465254c794ae0f24a644ca5805e52243e5968f035e07640d486ff1e3e2a3cadf94c7194a3aacb3b54e180ba40dc21b86cd0d8e11fca73960b01ee0ef421c802f005a522416a968f03b206a40d380090dfe59e4a7087830c4e5b2615c8040ad8f079c50a5037a06e0174b62c7e1100958a64f38f37924234e41f38f3719f633acb149445157d58a669c89212c4258a40f384491435551eaa38ab4ad87377453b8af51452291452f95fb03ce1d6c58f833b1a7d5b064f18a41141e27c451681e70eb60d041e48d3f163d5ae64f18a62ad6b283c6a28a2ca06f40dc02e86c30d763836b058e0cad57589c9f58dd32d4b00f4a8154ff93c62a3a81bd03700ba1aecb0594ff2d4e0834b5256a7ace23e046a654ff80ba582c34f86bb0d8240dc21894ff1ba600f4b52d3eb2a061f9c2b554ff896214d43f387c90fc21fa42b591ff060e022cb5583bf1ff6174c13e8e930df540de02e86c10d761a7cb05902b206e1b04aa9869f0d821b0c35d94892d1e1f243e594ff19d95a3eb13830ca5e74bcc517563fa9022a12b14ca9b1996285ab11c5ef1519582e3e3805c998f299453b8a6d14ce29cc6638a68abbb5a3c56155af95ea17bc56c5561861a0c1c1af808ea5af1f5c842c9c317da0ccc5464f3195862a846368aee90932b0c57a8add1b4e2a82199d6170ffd0386ad78a7c80bb2a2c070884906660174402880b210a4b5c7988431218e211435f8edf28d2549c82187d92a3f29c453289c90eca19fc5b48c6b28ef1f445344f31a10a554c42286bf151e3cc42e885ff0fa251da798ca871e6229fca85c53d14f93cc65418a7f1e6229ea956cab50fae270463c89c912462b147d7925708924ab296bc0e110920ccc02e88051016421434f85bb0c9620ec36b92d72c16174424a8dd3151e3ecc3eb89c31392270443e8b691782204ca8f8a86a5af1a7caa984331bee5af4ab0944f2c4e564a424c33301c2017440590850d3e03dca8586bf206e10c45458a8f14c6201440588452d4a3e0422b92d70fa61f5c8638f8104020e5c4e189c9138223645b48bc1125617fc2e991ab02860104b5a80430062092419c82631ce21d4c53f8a7b146231ac4248dceaa17201440590850dae20ec74884d32c7d4ed67aa86b4a10b1b1421686bd218e3836547896994c609164f18a3080bb0384199840900ba58a412286bd0d7e25a484287d31c1a4ed4a859524ab7f557c69d95f6aa4f410cb538edcaa1710243e98e0d276a2e843b287d7139227045b48bc11c0e47ca9daca7915f62bf45158aa314c22b7c82193dd0686079c16f87d7141a2ccc4e189c900264ed41e383c517da217c491850d042611bc58b906b04da144c5a152c7813e3cb2842c9690666091435f86bd00ba038434f9085258e542ca92ca7515da289c52e87651b8234ec58f550ba58e554c67294779b122e865388a2317422962963c4092aa65af457d8dfb28d1421602e8333048a1afc07089690d7a33b4963908519da4b1c76e89c916d247cc76d8eab28ed4b1e53a8aed144e2ac452e8ac105be370433f853d1fd54216070805d0666091435e86bf12d233b4b1484332aa61a7ca44952499db29e45788a2b14c23ebc16f81e70cfe33b444449698fa225a26fdcafd156a2b7c2f787d713862f3c5f685632a161ffa4b4c0e106660914b14805d1bf625a45459085151d3cc63058f30a10b1f5c4e08bc1150e1d94b1949698b76102435e86bf2bba421496384090d7a1afc2dd95dd2a4e4212482c7650cfe33ec6758813053e13bc0b0887512d2241431083d318d6285c0968a32aa4f192c35f86bd081216ecadf85a12a4d421653c8afb15fa28ac523839d05b20d2444c9085175957763258a8f15165294adf4bbd8eca2ef463555bf8fae27244e0892316d22f041b88cfb19d61d947b1829f14f6111c409816110ea11244b48620aa3f137c67d8ceb0eca19fc7b181e10dde058414f8237033a21d40d68969001e188402190c8a94b16848ff54a1a9421f5c5768a9f1562556456054a1938627045e78bc110261d94a0ccaef157a2b5c8bc8aac9d4b1d94aee8aee9bf70ccc12286bd0866554c07086bf2c52017434f84091bf63a92963ca75144e55040968a429d4b3a94aa98a8b1dbe17442ff96029d4b29e457d8af114563ebc52382d9069230626fdd5bf00c2540c2ea85ff196217fca448a8b060e1f5c19c8353139230a4491876506e132c655a8aa3158a3ebc658855e848b58a402e80e106664b1c12294a11bf63a9284bcfb3139227044d78bc12bee2054a0c83c914e22994a528a6c9c1b547c86f4dfb886220fc5478dfb212e57f4b118e0ca12f18942c690969bf73eccb5c95fd2d8229d45768a9f15f22bcc52e8adb0a321c1c6fd56c1a7ba5342afecfb32bf95ae686f80892d71))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5074a4d838d03c20804362839707622a9ca70897f0fb227244e08b69165e529c94782d7234a0c8c0e0815d116237541519486a9c32bb457994e115f15326a88805ca9473df4a5e548f806250c61d8880aa85f0cec009809f11792ffe68a875717fd507612581aca6cb0b5c52d8d9d14214cf654d8aeb267a2b5a5e8c37117a2506262dc84918b6563a99dc2170571494eaf28a288447088c15c4fb19f622a3a81cd5af155d389643e86e89c1b55143eb89c313922f3c4919419109250747068aaf23822a42706c7d713862f3c64291792b5e470454b4dfb975a328654596931de92ef612b83948fe747ac712954e8437086c3f387f30ad6020c10d87c9001e086c204805d0fe64a7c5de8ca123fe03dc2b5948f2bd617fc82b87c723de37ec21a802f041a191c01f85071c193d3654d8a051446494c1b84e0d8d921f8416794e49bf73c7c81c94d51f661f2c3e48813285e4cec5714ca18fe6086c2cf856b0106022c07b94a500ba2ef49b2843509ae38325dec69f08621fa48f6421b80ba4a7c3f98409043611fc2b28bbd20ae10d4af5921509ae328436a95ad26b21b542ff830b25520ce411485b70c7254c4a28875329453296a028a84994303dc3f9805d043611fc2b28bbd0b1a529482b921501765814b1a87d2977b1a7c218954e84371fcc2b58083001e01743f9840901ee4a7c8ff856b0116020c7a68ca1194a134c2e885ff0856007c36a820d09ae37ec0e2956f23de2c8431b850728a202ec10d8307045254c210dcbbd0daa0e5c181953104360cdc54593951852275477994058e162a1a650cdfb0d3e10c475f91eb194137ee6fd94049e9b1fcc02e80f70ad63d3404191ff2862532482b86d5003e57ac1068627001e55be0e2804104a207c4165838d060608aaa64c56b291f020c0459364a8633d34041808b280b1b3c9b2c42b19493d36041808b1bf710c4652d1eb00623286ad2838c8fe7017407b8ca5194211fc6f887f30fce16c26f8c5870ba11fce650847f086e1a7c02e80f7194a48546fd87f30b5a37c26fdc0f700ba329490a8ca108fe10dc34f94051bf659e4b1a800f2d7a16d4a1894db26ca3d32a18c30d01da0c1a5decaf915fa2b0c5778aa10fae19fc5de53658c4e196c75e4f4dad7a17541c481ad03c23d34b464dfbad7a116490a86d72b5a003ca6d96350f065744a644ca180ba03dc6529215253e10246508439086e00b46fd86c7001e47bc9b283971e3e5354542869116b6276ca7b8a8ca6cb0e340d495609d1b17bc5564dfb9942017494f94e7086e03dc652921508124d946fd86cb001e47bc74694310ba2083431b804104a20e341cb8a85150e2a34679ccf31d3550c690a8439001e00bc8f7929f286258042e84ebd80824d9c75e82a70f71519e02081f726cd50c601e803b0f16519a746cca101ee01746528409253e48549b28dfb001e47bc78f94e7164209843e685d1286206bc74654319c1e1a54916956f15622be42f78ada9d1b01043be9367054e5762707d5df15cd37ee9b28ca100ba4a7c07b8ca5242a1024368800f23de0714a6a8f1f2c861e0c74685d1041a17fc31b9423008209440f882b9071a0aec6fd83971f66383a9b2cca100ba539c07b8ca50812536ca18926d26ca523c78f81af150a2a3c34a897917821744b40c5ff2061523e204805d01ee329494f8ca1087212eca6d9431086e1b2ca73936524da536cb5e9215150a2a3c2e885ff0c4e003c020936703c207dca478a7f0a7a3c7c5458a7d14fe1f5c4e189c913823dcc6138b6917823024aaf86911d821c846fe960ba50a2d12a18c05d01ee3294a6d8ca1253e50c4a73921508121b44b1a800f23de53543c195d1008209440f8838d057217441cb82bb28a217fc7d994231c1f383c54454db823e18ac2ea54c9a6ce07c40204ca180ba03dc65292150d3e328435d902b005a55841cb9215253e56b42eb838929922a1c54494e11519509e4f38d3919d54d9ea6d804099431a7c02e80f7194a485494f840919421af435f8433005e135ca13960b2cf25a042e8863726ce1e2c75e800ea6cf21049f294670f724d9c0074dfb9bf62beab40d41329425a04a1a5679a42a56b2b05c05d01ee329465092150d3e509cb5e85d10c4e18ac00795ed808209440d681f70fa556265b48dc0a9930784ac4545dabda2722a13c2610d7a10cc26b869f00ba48542e888270c7a207c00787b927ca01049b3c2a7035939463ba93fa9943017494f869f01ee329490a840928ba1b5c219802d09ae509c1cb96791ca256b46508fb32a8a4d9c3e885d10bae16242ff90e1071230a419c939501f60884ac45367aa8a3284a2694a10fae514c4e18bcf17da393ca0c4e51907e4d9c3358ffb0bfe189c954806119625a3c7d9881313ce279469c8bed2b1e1ff4a6494992a923942a64d60b1c9e5322b47c6f92ce21e22b3cc05d01ee329490a929f28ba1b5c34f8433005a509c1cb84090f9a59e4ad695450fae270c4e48bcf17da248ca0c96bf109159e607b8ca52c6b18a42e8560b95e6324c55754e19c9e276469c8b40a9932bb46498aac954f2a9c52e545d8d3e10b48f5954f071a0e3cad28afe994b134c1de91eb0d3e0e341c7954f02422bfc125950480bb0174b628ca4a06f29bc509886314913a5674a8a82817758d405d4e958c1629fa652c05d194a40dc74a86c728b9) (ReplayFast.packedGroup 6 0x3dc204869f084610a435f8427004200c4a0982630082091c164828d072e47ac0488261299e191c87087b90fa2161c2c480f50ea653947d842618bfe18943e9826115f6291cb468afd158a32c455a8a2b03c6495c038806921e1098601085ff04c21d4c3dc82b92a4619840f0832f066a03ec6504261ac76204c5768a9f1582279c33f82239a7231aa10dc20d1f02589202ec22300ba098421b821b0ba2174cab294871ba60e24143803f28c657ac36694408437088cb62821aa5d32aec5718ae928fe315c56a4bd595e22a6c55e8ad715d63ecc4c0cc5718d5086e11187c700ba10dc1308f7d0bae0e5ca5183890bfe102410d8981175b3c7c8888fb31026279c4f2897d17da53dca7c49818bfe1a7c0d681e113012e6652c8abd1a2e28124c0d44b151e3034a138a868437098402e821b044610dc7be85d702323a14ae4443784c2088c02e821b01ee202c21b956526de521a21bcf7d242a083421b863d001e4ba402044379efa175c08c820d0bfe102421b94a3071a092c1288031008218dc3138b9929aa515478f86cd085650fc5d687fb281e40e4a3d897913022f045ea9438973300c420486c30d8210c43e5955b1f6658a440944379efa08342ff836b08121aec36386c92b9210dc25d94bd071a094402087cb09be18dc31394590fce15ac0308b99147a291c5198a3f146e4c0497f4b99a8e24e84a418b9913ce341c51153a195e253c488893a1158a3a9c53085f50746028c3b48b4497333c7ca4189e710263bcc3b281bb1536296455e8449173151c656b8adf269e4e3a130c05d04c251c45ae85d10ba64e6c08f828709625a42a38c26100ba03dca88947107660ec4a7e8030a8e3098407b805d2a2252f4a4880f700ba086c2e783bd20ae11fca38549181ee0174111821b0d82519caa985cf0fce51c685481490ad5098602e80f71c3a55f407b805d1c3a5244a5e42238446017407b826128e203dc02e822304c25444a5e80f700ba52441305511a3de173c5de54fd89a652f2a77d4670b9e2ef41ca824f04aa00c40a4800f2a2e55a2a64d68f2923173c1c75471a8ce134c2e78bbd28ce173c1ca9471049e05cc00780310292017aa38d4670b9e0e5412a956aa8cf175ca32c3890dfd4b9631f8121227655a2130c22300ba03dc2e885d3273612c4127838d049e047c5ae828725c9088e13096070445508e0f882b89aa31d4c6a8511195d22bc46798afc86e30e5c542848315da33cc57c422384460174a648371043603dc20495eb290e1b2c125838d07623af654584839dea270c6138f1f150a51ec929869484470dc4367826100ba532410d80f709063df42eb820d02323af4111880a9b6f3ecc6db422381ee017410d83712992098436784831efa08342eb81191d7a1e0c3688389285a189c31280410fa607c411194669d7b17fc2049423175a53dc1cb838d049609440188041085618dc31394fc975b27644e9897d17823eec74e44838da2521c125838d072e0ec4a79965d03e625fc5d64261a9920dc402e80f72d46047c24182610d96415c59080410efa09440f882cb05710986241805d29920dc410d80f70daa11ec1308d012d4604645a9877d04a20e341e08bab85925762130c05d01ee521c125930b04c1120e02e96a30232047ca64800906e2086c07b84090da21b3c23f84830f9a2eac2ff863d0c520104128838d072e3af41d88031031a10ac04887cf124a50244bf80f522222ac452e967f158144463ec89c3179e5244b3e88f7140a47245014ebdad46047c5d5863d008209441c6839703e204642049519085600c40e182c704560ce45d68bfd95da2be46798ae4975b53544ea8a8c975710242e89487092a092c1c683970762535454695cd29ed0dc602e821b08121a7ca64800917fa1afc35e802104c23af49b9880b072e0ec41d98ebf290e4384aa980910bfe175c1068389035a0784888803f0c6e07f42d8832f066a527c5d68bab0fae2724491938f06e144462ff94670c8e0d946f880fd1f6251c476e89c313922f3c5b48ceb147e2ab447b8a049f63444457d4ebd8d3e53245fe86bf04c21af402e821b01ee3ec47be85d7041a53bc125838d05063af43e9946709f2141c31394649d7b5af431b94cf10823af2a77c11908123afca09936728ba38c2a09c5ff0c6e189ca509412a8bb04641e04ea59d4a30a2888ca4714c22ad450682d722193ec62e894871ba6507401f81e103fa1f44545968d150e3b7ca2e87d884c301741308fb10c7a18a440f94cf1d793ec62e894871ba6092c01f949a97fb0174a64869f043603dc8888bfd285a202c1d894870c4e189431595ec97fb1a7c2048bfd0d8a3ec4a4385ff1efa175c1068119006210c4a7793670c6e189ca509658a9df4e240f894ef0fa5521e2e885d309a604640184fb1849650741c681e127120e5ca70897f0fb227245b48fb11f66521a7d8caf11f6252725fec69f0dae10bc2168bfd0bfe2a3c7d994e5ac762a2a5fec6d7081217442e98dd3023200fc018941d03c207f43e8883f151e57e47d98dc7150e2ff43eb511180ba532434f821b01ee1024b5187cf0f9a047c08c94e50ba218f4314881f26ce01044028e3103e20e5c36b847f090610bc71b8dc7292e1f5c4e1818d06ca2f3c5f680fd2aba4442a72d6a302321f343e781930d3e1a242698dd3006200fc26f82630496)) (q (ReplayFast.packedGroup 6 0x1b0c1b8c7cb06e130be2048429084251525feca550bde293a5e8ce8d15ad0dc620483712ab61b04a5f437188123eec4f389e512fa34e45f6955f06e2535478f942886e310242118f3684c30174201820d0c4e010410d80f701221f1c31285d70232036c2ff840904c20dc436686c329aa274678f95472a5e3eea1b8c403041a189c02087c70c4a175c08c85ff08120dc44c8c7cb286652fa1b8c00d0846109c3e587832a8e07ec0188fbb1f66091c4f389e9057234e44d782bb2b1e2a247e4879484c310242148421084a00c436982c70f063af41cb8bac81b70244668805d0806086c06d826101221b1c36486bb0bfe0034005840906e210ec016802f29123a7c0ec96a329ea5584818904313ce25f4af7437181221f9c048805d0806086c06d86bb2bc1036e0488cd101221aec36380db087600bc02e8403041a1f1c13087c90d92191c01f87e106e1036e02e84030bae0464212803101221f2c10687c70436098407b84090f922a3c407836b0d921b1c35d85ff0c8e26448f587e1071a09e406d4261812220f4402805d01220984201862b0d8e1aec5e889d10bad2f462cf94b4901b2a6455595011575098602e862b0c4e0104048883d0806175c08c826101ee1f1cb3886bb1e3e189436486c70bfe0034204880d0cc22f4421d802f03162ff43e5835f071a26941cb8061222229f453f853d0abe24f45e08c791a66205c7d2831d2d3d2ff61e0838c97a30dac41e8409084a1f2c01882c90f721d4c0c594a528b23a9ca418d4e901b100c2eb81190c56189c020883d0d762034a7387e70ce92646a2c94831047279c818480d907a1b24006859f084a1f2c33a803103f61ebc3ce8e768123017420180910ba1120e14a826f2569107e310829f18c10f6e8d5961a84434e1c3364217851a4e7c3d7867081230174201800b0122085c2eb820d2a1d085e02e84030436107c31c8629042e2ff4204842907b5085e20f86290c7a0174201820d008218e4006821b0122002c2eb8e9f0056097c09f802d2356589c2ff80f70812120c10b84212ae9085e3be843b0aa21b5416582b903c2085c10f822103ea0c3c49280f30b6e37ca241c4090d3e108c21486bf004216c43e7830d124a2a341b280fb185e2f4220fc05d0806086cb03409180ba100c2eb81190122120c10680f7132218f402093790d9e1b4420f803107620b1c40688231d79264602e84030bae046404884831322107c65886ce9bf728d40dd8a189b6f36dc3eb4d51901610949bf4cb180ba100c2eb81190122120c94f821b041a10244c8841f084a35449b9864715161f442ff8cb1151d360e97f8a9a9aa33c7c2ff86370c4e35445768afb153e535c5584d51abfe2a8c9568ade9323017420185d70232523c0484483884e523a048c05d0806086c2eb8119041a024431e86390c520104a67848313222ff66c195189323017420185d70232086c04886390c52083431e8041299e26425d5c09f251d264624185ff081226445d5841f17fa2be45618ab30fae14f44e08c792c292ff67078bfd15da2a7c55890f115b52ff63eb8ef926012eae3be8bab00612646241877d0842109436a8031058e5762241c4090d3e108c21484270062091c2418dc70fae270c5e7941917da383436b8c5b29320b1c72783970519120e3be8baa81772abc81c9257157d0246048805d0806086c2ff8409017653cc64789e71f76543205dc05d0806086c04887830bae046410685ff01ee10242118429084e1b5ca09803100820b1c75e824705720e5c8f581e103ea53843e9897f2d7a3a94aad409180ba100c10d820d0bae02ec3d6879b023217fc07b840913220e5c1c4809117fa444424191eb083e109442094130c4a010498082b9284e0784679943c890710241cb87ad0f3603dc5fe85ff1082120c7d8862700820cd60fa82b881231eb43cd800d0016102421184290d7e109ca0991eb0082024442082b90c4a07840fd832f066a4eb46fd499181ee10246a89451071a08dc6a88f1f08124dbc57c8aed15ca3a6c385876512f22644374536f871a17fc9d0841f084a2104312936ea84f2a6455d955915554e8601882470082189c420536f9b124c0654d8b2d25ff2ab48268abca1e31c2c65342f5867e0bd46898a4c9d7b091c99d828c9aa3102434f84230852109ca0980310082091c9cf4ca1949610de1a18a1486e3010416780da84c30a9465040bb80ba100c2eb820d0436098408c80f701760dc420f803123d60e34123827901b601021b8c5ff01ee102436a843700820b2c650838d072e47ac5fe911109ae354205dc05d0806175c106821b04c2102405d86cb1d7902ee05d805d0806175c106821b04c204642ff84090daa51441b8839717fa10dc02094cf059635466a887b8886f1024a0980db084a0b34018437188120984a2886d5023217fc07b83710062135c212941329421f4402082cb086e1ee21b8c2cd01b6010406fc2470719036e27c85070f7102ee02e84030bae083410d8261023217fc00684090c4e189402080bb083e1b2c01881db048e0b241b8828c81770174201821b0bae0464006800b01ee102436a82cb19420e341cb935717fa44447d882cb03ea0ae43a9879d18520ce419b822b0176036c06f86749f6344445fe8cb192fe580a650c2470562538c01844378ea62a2c4bf8c2884c304642ff83ef0016) (ReplayFast.packedGroup 6 0x148e0fc805d0d52148c0e687af07ba0f7c6ab8dafaad22d726abcb2100811ebe02e86a90a4607340ea86bd03f2355c8f58daf0f5613743d7881f0ba51ebe8f584a3039a048408f83890f5d36be0fc8daf072a37e426885d69b5f048408f838916421ebe3e786bf03f601043be800f0572129c3d78dae9aaf4e1c0908119164200c400784a7080e1f3422d452380ba1aa435f81f912b652fc2918d57256a046441083949aaf256c60583dd070e2ddc1678d570ef613d43dc4c0ba8aa0e52291cc0b0a4552fe35f895b03f20a1c0e59229164250665bb838c964350645904fb59f6a2a82a0bc9c916d2270c5f687ff1452297c33f8cdc981720841c6452387260e3408c83dd16ee00c4167877b0a461ee20fcc05d03f2302c354929f100a386c990941720520ecc01884ab2cf1505e14390289c371afc3cd8dbb92b61bea605ca8f151607e402e86a918163ecc6dd81c703a22014a16880b076600c4a0b800f1c362d72a0bd491094e197c6d74dbb83f20174354929f18163ecc3c186d712b6505c0e581a7285a202c1d98edf05aa00c43ec852b138213745e084a31b765282a41cedf2c05302e5478a8b0d7e01740fc86a9253e256c9b986bd0042520c00481cb034e201440587ab0f361eb41d9803109ba128ca5083c3070e174c0ba85ff0c8e1f442c3858906ca159ca4f8c0a980b2f046028f632b7952861ca82b923c1520e35f81f900ba505e354929f03ae0a1c40551e3a82e28fa25ed1eb071d07e625e81f9290645b4a5094c123c552868b6968f096612aca7794c8a90701740fc84bd0d522d74a4181cb2735520e02e800f264312cc20386f90a0a5a3a857d1ef04ae06b425886fb056a1e2225ec1f9097a2bf41b58afb0522291c02e86a903a628ac3eb8ea395e22bdc3aa867f2a76270c4e48bed10fa26bc5b48d851c9e3a8c37482bf0d662ffe09e84c126410a465788af70eaa19fca9d8c9117da21f46c28e4f20c63a8c374813d098221dc46588d321422d045b48d39139226b43ec879506920a441604b9195e219fca9d887d28e23a8a42ccc83102912f685781f91f660dac02e85bb0d52074ca4185ff1f76279c4f289e91a72306c43e89af0fae289c5798af915da444482f87070cfe2ffc37386e90f262e4427084bd07f22162a41d0af00ba1aa40e68b5d03aa02e2229c453080d42be85786c503f25284a4154a3a8e21b9aa50c5ff1f76279c4f48d39183626bc3eb8a9f15e62be45768e891bea2b043128ada9b6f17fc6db54918ba6174408c84a70061520e85794832882071ca47cb5d0173174c08c80310172003aa41d0af00ba074435454738e0e1baca38c4950ba1515608c92b4a15f4ff4a20895b071a42bc1ca5451918e3f028dac56f236a159a58ecb1d001d510602e86a8a55b19c4242866e90bb256c95681d683f3514442e90ff0d7e0174a2a86a9039a07e4a20817502e618ec4c183012ce9515687f930313725152a31d59b2c29515637f85cf008205d41ca545190ba43fc98180412897047c2e95441a1fe4c0c02054398a7a335287fc77921fd4ed61e78dd4a60712c43bb86f890bb2a3ca1c93030bfe1af435f93b5153e2bb4560876510ba31b29dac5ff0fae27244e08b69178231e44098817189a1d9454d8abd144641042248dff276a32ba830c3a320c150e6981805d287250fe2c38566a8731afc35e93030bfe18949618a2715da4e3c0f39006a8530e8c3ff52c38fae270c4e089cb17da2f044ba88130eca205c40982a315de2a6c5568ad70bde4b0c67054278ace15bc04485b6a76b05743df8549276922060ea954e8587375446782c2836306c416d81e311015066256800ea75b12b40204df99bf24f92981c6bd0d7e01745ae85d10ba6125408c930306d62a3c5458edf1dea4eb44e189c910fa2da4b01881102c22a1c33f8a7b19f633ac37786e7088e0a7c0ce826b1f273e4c11f54138bde3a929fec3c315164eb6a398ef4a74322144975387871e0e4c157825aa6ff2da45e08905920a3d8a9b7c1cd001d4a3694687d8a6071aa40ea81cd00624bfe253800ea56b0a1c1e052ad850e0e42946ca8713822f047b18a8ea22333ec57650f18082047c2ec4fb18efa20b279bceab151d3be650d8abd14a2079ca4e4e8d9d1a2af275ed1eb2ac13a9e141838c9d4b28640f38a4e9d1b2bb492b8aac9cef0a0c15c4df388b257026e3ca7b1b73367c5424cc78eea2c3a658c1f12cb9318663684491b712eb654d8ad710ca2ab24e8d54713233ecc409880d93ce0dc669c94e881b710dc7ab40bb9b8e565405d87d713862f3c5f68d852831024642d833280bb017420180912d8a036c2e842618b4e47fa07bc59f0441036e04887c704c2036c02e84030436024407b8371007e00ec658880d0bfe10243128bad13a21b344c849d1a9aa10244e84c2f9e3e54b25d6c3710806003400586c30f06175c74f802b04be0b5415c87cb03f520362018429084230bc214859f2bc10dc62ff840921f237cc7068c612a0e0dc4366928d1e3e3ecc7dd9303175a331c5ea94fb13ca0db41b7887d170e2032706c63727f937ce87c8409085210843e49454985f1024b138ddb28a9098604887c704c20174201820d01b6086c0488c2f007e32c63e48646985f100c10685ff0812010431b8c2f18c232c43669454996317fc201820d008218dc617837098c3))) (q (q (ReplayFast.packedGroup 6 0x41d43e895872a9a568cace853d13863c244da8bed06da393a1fdd6a92d5a1c1c7d98a13145e19fc1a487d9214e30a44e189c91e122fb45b481611c9e36149f784c7120108161488df50d7e1af41fd8727040a2bec53c8a2b154626ec35481af03aa07349a184ab096600c40078dbd022e01fc55a805f012a22f43e88ac50892449245ec09515f629843e982df03ce0d0c05688bd002628324ddcafd14f21afc3938df5148e0b641ce86a915f628ac5238349035e2f92102ca8b1bea08141fd87270d52075414881cd0d7a1afc4dd81d5039a29ec39393430fa212ac01884b3001e045c03f805f0ba602542ff8dff14fd26ee3e981af268612cc255803113762f84508800f05be0f2408b807f0fae017c4e08095015a2cbc762832497c32f841a18a4a97c34d0c2558031096606bc4dd8eab17c136f6045856e99eb045c2e94be1a68612ac01884b319ea279c40b85ff16c73e7c2e949bb94ca284c0078a491846045c03f81e70fb2017c4e487d310be02b4108801313e9081614883fb0e4e1af435f878d1bea2f8457c8205153d147e44289370a3d08165218a7505b20e7451386d90d1204b447a88db1a7236f43e88ac108922d8c4dd8a4314ea0b641ce88150d6e27941028bed11e60bf4acf901b0ffa04ec26791ca96c7236c5b18b9a9b7b289c52e833b19e923d647a89e706f6205411b8dbc97c30a441fd87270d7a1afc6fa8be11f3a3a8c3eb89c11782270c4798bed062216ec8098a29142e283c50d839d1aee0b646bc8bc50ea61bec11b90d90702204480c81311bfe227c0ab4bc5889227245b48bc518d61adc1e583cd23171a0c8fd50138fae26ec80950d9873a0b641bd5013978a04b45184ea39dba27045e08ea29f3b29945098a2f14d20d243ec89c913822da45e08b2f1f3a0c444dd83490fb227045e08d7918f227245b484491c22205461486b702be462a7cecd79089228bc1a48ddd14922ccc8968cdd079e21fc7b7c68321b12f863e88edd13822f045f08ea39376205458f8a11025a28b25f0cddd1db63b744e188d913822cbc4e48b69142628bc52481e716660c9c1e78be113771d4c4dd4be198521acc82f86b71f821a04426804516c60bea28fc46b08da131428f49058c3e206a1fdca8f151a241414886bd0d7e37d45f083fb1515389e1cf83a106de3e7478d43fb8fae1af435f89c916d20fec5118a170eca31b480943fb8d7a547c4e08bc113922da44e18a8717da16ec3b2867f19f633ac7b193ef102613bc1e683fb0ffe1ff426787131c4e15d422589b505ce3d52713c3cd110a3c6c4b685f50c410fee277867f0eca21f41b6836f136a1bbc7ce83fb093624a480c4be1aa4a2f843eb4c2394260d0c5244be1938627244e08b69178247cc5f08ba11b821d9467d8ceb1ec62934636844708860f345288f5505ce26d42a1804b00a23a94611914713e537d634d805c97c3288cafa8a10920b0a4435f86bd0b76241457d8a7928d22bf45788a2b148e0b641ce864b069222643ec89c317da23644da8d77254a3dbc2aa8e03099e2582482c5bb120a2be45778a29148a52c4adf83490c960c445f087d8920b24145768a27148629d40969043073a55047b1862513ca174c47980ff2aa124162dd8dcb062224145178a3f2086192c3eb8be193924dfc4e049058fae372c18885bb138627244e08bed11b223cc5b48bc12a3e410c6bb92a50c96133c5f0890514452f861ce812d1ede0d2440a88171796380c5f04dcb9dba27244e08b69178247cc6e58a3f145a37045074dcb97421d947b18b1f025a28426dbcddd15da289c5218a5d14ea0cec6e081e70792372a148c1f90522436c5458a8d02321c0c94b8db69be347ac6dbc99307252f0e3fd8a8c93c317fc4954291a58607e434e829113c22f0c3628db709aa2a2c1b585d10fae17fc4e08bc11f762bf47518a2a9b6f1d348f591ed04fe0cb41c64bc38fa21c0c36b9659272e4dc426a83970ba217fc7dd89e713ca34e45f687fd2b1d278614892c303f21a6c4f086c515161c0c5e1874d09aa525ca4a8fb30ba217fc7dd8c2913ca389c5834bc3805e4ec41d5827f06720e341e1949517231f645e193fc93c30a4496181f90d3a1a6c36b89e10e9a13545c88a8b1be236dc2e84df1acb25af4aad4b918ace37c43e949e1907e00bc01593b1075609fcaa7833906b648a41c68393011e0f0c08f83ed007e1f4c29a943f277a2e4456d8af315f62be45768a9f1ec627846fa4b918fbe270c4e08bc127fa2e4457e53fd9f662052992c27f0719264643e86e685234b0c0fc93fd0d8a0a443e89659264a1d3426a85d10bfe2642992c27f0516520a148c1f925861c0c1b593250bfe2a2c4bf87d913822f047dd8afd0522291aa41c7d1071a59641e18fb3186a5502992ca8d1516174424a897f0fb2270c43e8b911f664c9454353fd951e3ecc9fe874d09aa2a2c76f8ce518514ff654793fd04fe0a2c1c652c383f21a7439386bf0d7a1cf439d8749023252fc2ff948323d6553c8f69387071e260c1c9808b010a09441e1836900821f44313954125862a3aa41c5ff1516520c54754bf8232174aa0bc7af15414c062248caf0d6a14f47524df983ce0ca26abc7d7260237e44e08c7913862fb47528d57282e409caee4df98fae4c044e189c917da2da433f86b51aaf3ed453f87ff08921ebe54885ef152d) (ReplayFast.packedGroup 6 0x270461388d917821e1466b8f6302c20a7c7f28039162e3e1c038890723320f4c7e9901385ae24ea7f9c56f0b4a3baa721c70b184e2fb43c2947b244e32b466984cb027a0bbc72189609c4f3f6c8474c8f9442351452b4c8d90fa51c45c24ba3805e4ec25d0d39729124dc24c8c76514e107e60fc8a8e883f020c2b74205932240a20fcca8b1bea081420f872f0d522e840fc8c8d038e07449a184ab205200c40a18c331e5e2e8c4094c8d9bea081420f872f0d522e840fc872f101625a44c8c2870e5e073486384ab2685107e5458e27040a37d420f899103a64dc41db8bf30d512646619841f17423ecc10290310bfe2a1c33f8c8d0e062fcc3a1869d076e479c1868339028217543ef84951322270a646cba127fa2a1c81886d7083e3ecc1028df51016431c40288450c9614ac26e84950fae19fc0b085bb1386272443e8b690dce1bbc67d8ceb04d60a6c0ce84ef211e15d449d837728a208fa20fcba11f66323c4ca89e72062107c2ff8a870e0619fca51441f9fe62e849fe8a870cfe1b1453d90311f660814a1685bb0c9632340b08b6918d61ac43598447083d3fce5d081f912d1389e5458ba103f2389a7f7cc332a653e7652584370fb13c265398b1f14b53a565ec95329c4f57f43eb4db78c56174a0fcc20503f22fcc08c8ba10e5e2a2c6198fbb174717fc2e94ba1840a37d439c81f917462e8435481d5039a4d0c81484ab218d2e865d08a8a9b2f3a548184ba1840a1ce40fc8d250d7e2e843eb89c1178240c480f8a829743298c75594af17412e8e1028d250e7207e435f8df51b2e2e8c8218a7514e229b476f87651852182ca3b4d978e721aa470d88049747549c6db4205840a2a3a585cc8f132926ee2fc85f71981240631285950b150fee1e6908e840b081454542918b4a2c2a102c3fb120208146fa829106a222f44dd87d6917b074c7f986a8852322f41fd89010522081436b8ba30fad02ae055800e9747117c5d18a8d1e5e27045e08df5102a204c1e583cd0bfe2a246cb870326421aa40ea81cd268612ac708cb6300612e8e4e08bc113922da44e18fb327fa3eec1e583cd174628a457787d120be19fc67d8ac30aea48c48644ba393822f047dd83cd07963ecc22f8a891b2e1f445d14d9793862fb44e489af13822f043fd8793247a131c3268b27225d2e8e4e18bed20ca0f341e589c117821c6c3838abd0c1635e456b8dd51e3641d48ef85f9155924061fd8291040a37d4480845f0d8a2e8c6cb87d69bcf1a747f74d979b2e27045e08de720422bd26f3c9c11782379cb3188111c221d6c52d4e1185be1d6cacb8a249bcf27045e089c916d226bc4e18bed163e20544098a1114b60f2c15f905f1bce1ff43fd8793247a0e842638f1a9bcf296c381871b26421aa40ea81cd2686003c2558043006204a44398fe510a2308e34086b0974729cc5098a4918461d6c5fd87d90f8227244e08b6917822cbc5d14d979f6656fc5e28d970fad372ead48343144a1c1c51149ada47a13bc4d68d3919f5365e7d989c3139227045f6887d135e2f047dd93fd163e296452d95a90cfe393c91e8e26978b284c5389493149124061fd8291040a37d42dd86d703a62404354870321b636f45e287d713822f047978e06978b29dc5328a731492299c3ad87d7138627244e08bed135e2da45e08c7919c21e4c40a8813249e143c1e88be5211d24062dd8901178a365c7d991a92b512f165e28d97986657da5e2d44f0b7624043eb8fb31386270484b8bed10fa2f0431287fd27fa2c7c1b78a5928e6296a480c7d714e229dc5398707149229947d989c31392270484b8bed135e2da45e0864b1b0a393c38494030f2a33ec7dd93fd249e17e41378fe487f70a4410283fb178a117c362954d1b96240482190750fa2561caa696ad2b3a552c4e189c11b2e14f45f683cb079a30248328dd5213e477a480c6c52d5a37d45098a2f0eb60d2461487d913822f0440a81612d5a1d6c5098a2f06921f644e08bc1102a27244d789c317da117c6e583110fa2552c67b8d7914da41d4ac38de70e061ff43fd87950bee0af44804de78d52256c37d86ff09621e241478c729b975ab46ee8edb1dba27244e08b6917822cbc5d189e31fba379a5d1ca1314921d6c5fd81e7249e44b44098681064e1adc2bd84ef17452f163eb8291040a0fec36b8e111e120c4410087d11b2e372c5e24ea3a54a28c25e2c9c117822a8457a8ac30eb635e45e24d9793822f0440a8d9705b23f726e5cdf5052208141fd86d71c223c243e889c117820c4449589c317da08042ff881124763a8c95287030d5217442e981c703a212ac6e5800e9d4728cc7518a369eff23645f692a524c62e6a784c20114ca1f5c539875b062227244e08b691782205440981610fa229a42248c6b0c3a1adc341829f23f5384610283fb0522384445e4ea38c3a2f12708cddd0fae3aac6cb4dcb822e00c26cbc9c1178220547ee8f7f11eb270c5f68c1b073a4a9438188f497cb11246cb8e10917b0a4453143fb852208141fd88bd17c31f5c3629534917b0a4410283fb0d8a1f4445e49bb93922da436287d129d122f62dd88bd0fae3ecc4e189c117da2f04afb963d163e5aec52c48bd9f6629dc5328a7314e228bc52491c10e0e0cfc3ec90a718523c2428c850f07a20f3c84743fb9f661b5cb56954d2d52372c18883fb2086)) (q (ReplayFast.packedGroup 6 0x65c8bf881109e61dc41c1815b211d53262ff94c929f31cb49cd54f595ce53ce5509239156553c60a38670a99307e4a648a84a9df12ac8f754e59cce582aa64c0170bfe1f5c4e48b6929924e6aa71c3c30729538699684ab0dfd535e259930321fe43c2a67c5332a614cb69968030a99348ec5ae824f001e52ce7d3965d0ea64c6aa58c015099211ba8b3c52f22cd52be1d582cd049e073c1465495a18e2022888caed0eca3bc44098d3b22212fde0908b5d17ee0e5431d8255008105ee0148b43126e05ea7c2c76f089a1ac20bdcb170a3a05ea6c4d0350835005e00b8a8a88a7309c479849710ee2d0c4658b1702b60dfc0d0837c837312cc229401783f22a140fc86d51b12005ca4181b90e52499c02e880b03c615bc41d814900620ec4aa141b983f21b546c4801729061e340dc94950f3e1e8473694af03f23e1436a54ab9b7a022ca5554af8b3a19d4a51c1450ad552560fc878d0daa362400b9483037252547c2537f9b7a00c27c2ca1508be528c77a963b138627044e5876f0ee2309c5f68bc112ea2a0c5188a8d1cce3e147f0937ea9471f5c4e189c1184e2fb45e08c4d102e0f0c54682712256125c54192c514c5525602e81f926421b52a41c72b0956501e296842b09b906e650a87d713922da4a3b89c3184e272c4ba8bed03f21b546c480170bfe06e422f878d151a2a0c24b912b29054e5e2e9923b083e15bcad094b2a4c747ac1e18214837316742e991cf04425a7491d879f0f3604fc0b1805d031658c42b480a580fa003a00bc01703f2362436a80a503722a122acd04314dd06e6394805d0ab2117c3c6922b037228643eb89c31382272c6138bc112ea287c33b8813189a1dc48cf85ed0be2078c9bf904304c6284c01883b3101506e6915872900ba06e24abc4e30d6106e653e855908be1f5c4e08bc110261dc43eb89c31396309c46c89750371156639490688373313433b87290f1a2a0c8cf85ed0be2078c9bf8957037209dc5da85591dbe0bfc518519f8ca619448b58dd51262147420c84c90d2141a6255852d09b9407e10a8e6b280d078e863880a814b07e45428a15014a005c0fc86d508be1e340f18ab315521f5c4e189c91382272c60d8c2722562da45e089751b86125ca3b8c4d26fd40266268f1b102d078e3eb801703c60d240528a8d13822f044e189cb12ea2fb460d912b25862a0a0f1c0a5002e07e436a845f03c53f6e02d830c8c9f29b42bdcf1b063b17e483441e38cee1f644e08c79138630a43b8876f1782205c18e89cb12ea2fb460d8a8d150644ac0f192c2814b005c2bd8343069a19dc3eb89c3139227045b48bc118f251dc53e8c4d102e3d5c53f8fa50a7a057449d887f009e2254052457b83f2362436a801714fa1f644e48b6928ee19dc4e08c791782313440b8a8d0af60c7453f457b93822f0440b83c3189a14c47cc845f0ae61f440f18ead146209c68f58215871e0e3408c9450802f07e46c486d5213e15ec50a922b042a005c3ec42158686407a00bca7d13922da4a3b86771386309c4e5889b10be2f3c915845f1fb6008c0138957037209c45da821508222a0c3078611233e37542a18867002e01942ae864f1276013c0674fdba4563f6a7ccc72b00ba459a2bdca150fae15ec84f81f90daa1e349cb8343069a498c8048f9928ad40264e48b6928ee270c61384972011498e5548a4f0c161f445525009938644ac4e5897513822f045f68bcf08be16ec8049403292a2f2c9318ab8a013183c30885ef1baa40243ff8931026a147432b54958fa2295280fca83203e292a9cbc78d151a270c6138497225627245b49477139625d45f6845f272e2aa4a41c60f0c222c5c6ea8b43126217d428e87ff026a195a9cbc9c3184e125c7edc45f150627245b494770cee270c5e7860b0c1e18447ed939710fd15ee3eb909f0af62a32a3bc1e50ee245faa39cab308322e0c65cc4cf0d2115ee53e89c3225627045e089c916d24a14613849717da2f3c32585bb28062f2c931857b068632e22bdc9c3184e125c33b89c916d227045978bcf0b7615ec65c5451849e00c2a27cb3d001d459e39593bca2572fb4613871f225645720f1c6771386309c713849713922da45f681bb24b21a545a18cc110e6104448b81e31ed2459c42854038cee270c6138e2713822f044e48b69250a2fb45e7881102c21ac42779263211d4ef625584dca76313343fd5259874a49629cbc91903c54dfe0148b43126e2c5c28e916b0ca94c862ce85669a9710246a5805c920f09ec950431d9f4a342429e815d009e15f418e80392192241c17283d2a58733842f78dc31fbe4d843ff4d899b122a1a931c61f24632c5c8f98b429fb718447ed457b9666079c170857aa3e717e488487fe83c700140f1844f0d69389e20c871f0d2115ee35a83290af6057c713512f89d6446a6c4c1f90daa427c6c48a149de3204c4f2887d17da279c4be8d67244e3a6c6698b85099609cc09e84e91de2446a7f1c9c3139227046138bed16d22f049138e9b195a334c67d92851fc63d8a6c4cd8919223c7c22f87d7139227045b48bc1225e33aa8d4cc2717da49d2897ccfb1ec61d940b084ef10fa079c0f2803910fe241c48c83d31c8a44bc49d4e4589de15d4722512f85ce0ddc7aa83f91701427e0fc8a84a12f136c02e502182c604fc0c54f8799f613bc67587d91386) (ReplayFast.packedGroup 6 0x406478d88c7027604c417e81b5048115ee33b898b082e344c3eb89c31382309c5e78bed22562f0465b88170e42459c2bd8a2ea01329945488a330fae270c4e08bed22562f046da92592011267e365899f15322aac3eb89c1178231e440988170ea60f0c766904d15762fdc00784b312be1c0412a8e0d2735267e36c86cb04021e3433b926315422acc4e28a45082e344c0de81b5133a133c3928999133e3da4a7e52638d961f5c4e189c114f629f4613912b17da2f3c33b84171a2632dc13a8a3122cf49640da8cc11ed234cc179855e8c9f2a340fc8a8522ce0ba40808677238e262c93187d7138627044e58c1b17da44ac5e08975102e193c5548a67258736d4962464f902e44ac5f68c270cee32dc39092c30c9d498e8e3916702023e649318031025230cc33b898b102e29f433b87d71386309c8958cb70e423c6c53152639866098c33b898b102e298c53e87d713862fb4895857aa38f005c3658a7a9f3314bc7cc516783f2005c365916715422acc3eb89cb12ea27045e08ae7138a19dc68982750db204043c6898b1026498c3b88add1ece1c944cc899f1baa21dc8b591c6a2cf04040fc939905d22aac3eb89c31382272c60d8bed178225d440b83c304e212ec395805d22ce4b0c56a539982024e6453e52638fae270c4e08c271782352c40b916724c54e6633b82e90fae270c4e089cb1836309c5f6912b178225d46a58817078609c496191671505428664c939a820304045454b39882e309c5e78b3899b3158c2ad807119b1326639694ae820307e400b86cb040216ec0808f1f19323bcc54c8ae115ce1f5c4e189c9138221f45b48bc119d633ec7b1829f09de3f04221816110fe231c49488b9198a06740f783c9062a4284389826913a9326608081f91e3e005c36582010b7632645778aa107fa1f5c91cc9c313922704613887d16d22f046758cfb1ec60a7c2778fc10886058443f88c7125222e4662819d03de0f24850870f04ce1a4a64cc10119321f5a8acc1872a053fe61d5964c9fc713542e84c999fc62a1a4e2cc9929e521a66758cfb1ec60a7c2778161211d10ee385871f0ff22a6c55684170bf223dc5a18869126600548ac41018bfe005c36581f902021c0c3cf87a11cda10ec7fc8ae7155623d43eb89c515a910ee080872b1cda1cb43d0879f0e0653242ff81f9002e1b2c100843b1ff3174c2e88cf58282329e82b856e887704a42ff843b11ea1f5c4e18c2717da329ca7987fb254a59da653c7d71386309c4e08bc113922da45f68cf5194e1ff43fd839f282e3fe491c8aa89ff3183c30885f32c1523d6338813f0ba50406080909e85eb533c007410185ea0174a6486d90bfe005c36582010f1a23d40808aa1156629dc33b8d130fae270c4e08c2729e609d467a82e905b206d44ce8d331ed2133c4cc872499eb2acc55086771a261f5c4e18c2729e609d44e48b6911e62f3c20b8a770db21e342dd8cf515ba183c3088ff91dde3dcc7af4ff98f86150c87a8195032e45fc408877107060dec43a812f1ff133d65598aa10cee344c13a86d90f1a16ec325916729f600c426781291ebd23d62e985d109562bfc2b741018fae532417a93c10bfe005c3658201138627244e08bed16d22f04a72810119ea59dc9cc89c1178227245b489c317da003ca67814d11ea183c83585ef0be628d49428dd528073f8466048f593862fb42dd8aa92a1e0b647f0940311e933d63ff87fb04ee52c2080d3c100ba17fc8b3803119ea17fc0078101299d539617a94c90bfe005ca72950d2733174c2e881172731543636582e9194e270c9e082012a1e183c308950d0bde29f2a86c9c317da080436593c105d2543c83587ff0ff609dc38f950ca99f4c0ca67550f984e2a5c554800f0cee44ac20b8193196e2e5439081bf21ea22dca7ecf7310ed329e4e18bed14ca299c5369677194e53f43ff53c1801a4f02a86c9c1178227245b4960aa9fb1c7c4e18bcf14ca299c20b856302724d82a72c05d0bfe459c0188cf50bfe48ec02e916700621b2ca72800f29fa1e6c3ce866b0ce206242da54fda60607143659631030a08842da80852551539691d96bd2d3a4cdc00794cf80821de4b1842f583f20bd454245b98966101c68c8eb685eb07e42ff94c905ea16e402e80170d96174ca6794fd00b615baa67c5d1059a00bc9cb81cf284e1d4c37b856f228e1f5c1468303003e27241158b69263552c63ff87fb0e3e52c4307861122de0e84b0554b194da35dc51d516fa9ca28ba2dcc02f0ba648ec8b7950326910bd60158263299217fc00b86cb040252c43eb89c3138223cc5e08b2f299e2a845598add28ae29dc33b8d130c16183c30885d30ba203fc9778ebb0b161f442dc8a5f2bf6030c16f8b1f22be38241c18f831a66065c17a90f4a99f07e400b86cb0fae27045e089c317da48ec166802f2a1a533c007550d859a09347d394b30ea60e5c3ff9677163e2ff40f9965ca99f174c2e8811d09624da4a6755079ed22662a58d4b1002d53f691d82cd0776003ca59c1c3049a0a32a58c7d713922da42ff923b2962003c12694b2a963174cb4e811d00824da4b2a499d95422acc5228677082e344c3eb8c85036a270c4e485430a8221447b48bcf1caa248c4ce88670ac61c9403794b0a9f72a845598a770cee105c68987d724ae32144e189c90f8623cc5b490f5032a)))) (q (q (q (ReplayFast.packedGroup 6 0x27244e08b69178230ec0f0822b06ae54caa96c0171511549ea1080172a4e21144045527a842005c544880b2a4b1c0ca91c1f9002e1b3c2d586d100361f5c5cfc75b1386272461389af16d21e4c28586770eb6352c5cf55199e5e54ca238c4711515407e08c8993265911c6a10801708e2407c42291d32a0f1f5c9acc9c1212f2f046cb501fa84207e400b86cf0da2407c2ce94a52a0e15ac990808b00ba10ac9ac88030e963c7c0e78d4b26e22d6c4e494d0a03f005c3eb89c3138221f45e0901f1f662a248188a870bfe51c48fa501f83f211c400b86d10d9e508484b87d71386309c9ac802d03c61c0c80f8dc9076e4dc4b4385ff247600b40f183b7060e0c3410f807f0282003c2ea927f8dea06b280fc02d0056407c996939b055e43e284bc35b1cc64d6478f9519218e425c863852b075e006c2d5848b2a3e1374381927f2c4e4aa2a8fc4a3094e1172a8cc80b0e0649fc1835359964a01749ac880a9cc716ac1ad80850312398a9acd1d3218e200c480c52b277911c6a1081f9002e1b3c36884712842005c422890123a63ecc70085ff18521f449ca4901a842005c42281f90d9e1b441ad801b0b36474c7008805101218ec70283af218e06345bc962701f911c631285d326b25294990847112021f447e553598c4a174cb5e83bd15124d643e89518a6b318942e996bd037212ac86381e30e6e2c9457f811726b20c32a8ccfb3092a2a1c8fa899713d22054a9983c323ee4a7c08c8b7eaa2f257c9cd5511916a06fa93bcbed0ffa1fec13985f9222649dc6605421a8422a3a23dc66d08f64c82a87c02912c7258c2fe550d84ae06b2a83c59d294a15ac2b3808b08f63feaa7ec5ff29f71f5ca79c9c1178224aaa10c1f9150a005ca1054f1828a051c18454ef8a5619aaa72cabf13522b0a066cc27172a06f406654c98fba34ac82654b19ba22012a57c04b00e9396e3dc8e5b0df950fe3b38b6ea7cf16948ff43ff8cee24ec17282e7184e389c2fc8cc1124e49dc4258e9b07fd4f7e7b493df10954e663b49308a63b1caca7752c583b206a4a7052778822154c49d82e705ca212a931c8090f3e202a91cd29f0f3e475200bc017151d471e0cb9308a2df39b4a6751678f4253c4612511185ae19dc0dd833b1b82155c4c35105855e0e3a6f8c2d91a65336e4768328967320249338805184a37440a193e6911b06ec1a4855717b515ee29892ad0cd6058c2d5818a8aaf309c46c855712750406004808e802f2a2c0fc80171509033616c81b51672336c49d4017819a07e400b8f1f0402471c08085bb0fae1d944e08bc12472341a080ca87019b2a2c0668101002e07e4542872900ba15ec40588050ade1eac3cd8149277a05fc018457b8d9637c4394805d2456223453e872903c61b642bd50b984fa202a6f8c7d713822f04394805d102e0f0c80f888d895613743d5880485e70bcc649457b8fae27045e08817189a19dc4e187f70f1a298c80c888d12aa15ec6f88a7a8af72a5c51d8ef1082e15ea850cecd001d03360668a8a8af7309c49d91050d2903360fc8101002e2a142ff80cd0e5201742e985d1101648ec402856f09561e6c57f95a10762540a066c6cb0e5201742bd922b0d960332804ca6905b228da778ca6d05b228ea327ca930c162a5a066c7d70cee27045e089c916d217fc39486d90fee1e342e880cd14f612ac40a86b122fe367c0f18a7d053e28dc55c8d131f8206f444689550c9d15ee2ff87290af6174c2e885670ade12ac2c981e31dd515ee2ff86770fae27245b489c3184e27045e085730b7615ec53d80cd102a1ac48bf8161053e29f4277908f082e344c65b819504ea2c5c7e98f71190903363eb8a7b0cee270c61386d90fee1e3427987711506184453e8d13196e09d443a8885162e3dc444889a1019937c63eb89c3184e19dc6898cb704ea193e7b880cd8cee1f5c4e489c3184e272c4ba8923179e105c6898cb7190a158c39285431fa600942899277036a11bc06680728af720ec700410183f216ec080857b0c9e2b948888af897ef2a6c3b288131de254fa327c57b020257fa2dccc2717da33a4961457b951607e45428c330b72471c2bd86d90202005c365864f1be21f5c4e18c270cee352ca138a8d189a27245b489c317da205c8958bf7258628bc5348fe11bfe05748b74df18b7204044ce4bf794da459c51d499d8fa23ab2327c5b9020215ec00b87d7151a270c6138f9910261d4c36c86771a96193c6268a3122ce298a327c5670ade022c7368031272e0b34a9145b99866193c4ce857b020219dc3eb89c31392309c5b48d4b0b72204c40b875307863b34007812116ba2fdc6a9838f0c8a36bc0b9931d078116e625990b90b7126762bd80170d9607e4850899d287e509a327c57b0202005c7cc864f18662a343eb89c317da204c40b8753225628c47f083c31f32192c2a885bb042a0e5c3fe87ff0e0625840948031138b093c37d499f88923b1a4cec05d20ae42e4736464f993209c49968031071636f46f8805c8af72a2c08081f9002e1b2c100878d0c9e267c2bd8a99155629bc3eb89c1178231e474b904d14ae1f4455d457b8db219dc2bd8aa11566271453b8a451a2609d416c87d7036a26744e184cf1276541c392457b8cee1b64804898b0af6299c51a87d722cf0b641ce89c313822fb446c88f322562f046bb8db5102e) (ReplayFast.packedGroup 6 0x2b600b8cd90eea127c3e687d713862fb4613872b0e5a39b43d087a30e0602b4365893729ea1ff41cb8225001a116473d81c5061a479cb138141043e1bd45e14225844a01fc3b59626973f0214a6f493784e220ac9cd40ad802e336449b8775093e1f343eb89c317da1cac3968e6d0f421e8c38186d51c8a02b40068439151a1ff41cb8b9f003a16cc7654b9f810a0c340d7927125421c042588b9f02862f0e2e9863f10565b225cfc7d71386309c1848a8d06722f0c5c9940e815b1f343eb81d9015a00742d98ee90966589c2eb8143173d3ba621c8ecb89162c8c22e40ad810a02b425985d71ac3050c18640ad810a270463c800f022e017c2e98095015a17fc6b04bc38fb2270c5f68bc29c8b1cac3968e6d075a04649968c392542479c186808506d1351e31f882c893f005c3ba849f1a8e00b401593c11c8a1b2c3eb89c118f23b2c007807f1f3e003c2e9805f0bfe18e404a8a7f1f4a42342c14e45802e1dd424f8d4700564f040168e451d96005c007807f0f9e5a0a722cd470056005c3ba849f278200b47228ecba99e18fcad085d29c8b02147cf800f0ba617fc31c805f012a1f5c4e08c791ac329fc7d28a7c9a8f005c6b08e510eea3e9c0e793030df61be4b2b827d1a8d358600b877500ba1b5483480311f4e4c0c37d86f92cae09f413d8d478966003c7ed8ce5808218fc2e948ff90561f3c47f43ff8a7a503c1ff9676893f005c3ba849f005a00ac08c8271265a44ec1ef957704ae36bc3b5449f802e394464c805d0daa41a401880170eea3e9c12783ab093d336641891d2998702b40074b9f861e1f3c1b44b359496298c8168a1492c701ec0074937802e18a441a8f99126e1e8447a8e6c926f20d43ba862912031f3c416934129821bec25988ff8ba656841c583e491ab14f453f48d3810e4a72436cb69135e1d7c8bf82930f29166e38b859b198117c66618cc08b37466417d8f690d1e157a24fc1ab289d11c60348b3487371c5c66c4017802e2a3a0fcc809100a0ebc86384db09aa067eb13856e802f005c84f40fd925a234a035c67700d503565a6880880d72e4c59a869080af14f45cf4017951607e400b86d10d9e117c23880fd033e1c0c10085bb07363ecc72288ff1202127c2a887d70b76270c4e489cb00ae23542cd8c2716d2226c0128a0522ba31041a5817d00d60fc406a841b003221b448a449f8fae3ecc10089c91382015c46a89af17821e4c24f85f10c9a341c55649019f66391433b8d472a464fac23f8eeb0ad523fe00b81f90d9e11c4368845f033e0e6c7d98e450e0608043258a890fae23564e48901135e2da401180250f2a1e4c6208c3b0526138c28d88bb91aa24da1d4ceeb27d50e6e0fc80170da21b3c22f942108e2067c38182010b762c940948a3107361f5c02bc75b138627244808c27135e2da45c9915d0f2a1e4c8248c41187606d40de82930a2200a443b887307e23b2c48a891b11762144308841b089e07bc03480568737258c00b81f90d9e508423880fd033e1c0c5928a310cee281c65a89c3139227046868c2716d22f0463c81b51a9645741cd856f207a3bac0a49453157e174c87185d7206a3e1432386f521ee29cc78394c50a923c721cdc703140e34340de8cb5138623641a58b2502521fdc557839b08322cd41b588771e8a23fc1d44963802e07e4367942108e203f40cf8703164a04a4518845f0c96258c3eb89018eb6270c4e48c27135e2da45c9915d0f2631040de84c51201258e32586770fee16ec503834b0fb2270c6138bcf1a962e4c8ae9321037a2abc20c8b350052258c7f6490189c63e3a24fcce51f66290451d8a3f146a1f5c4e189c91382309c43e8e55135e2da45e08cd723ea1e546208fbb1ec6441c88d829512523f020cfc0fd08e250840fc80170d9e01744808f1f1f66127c7229523033e15bc7758d610ba5067e4228ee9033d548e7d98a071a8e0d2c81e94531851127e7d993211c8a202c1cb819fa85a351c4e189c913822f3c46c8b691782310461d89f70696067c7a28a7d11ee1044606849f27f950b63ec8f87869627da6a3cfb31a8e2aba722ca41147e166c3eb4d47940e2bac1a58cb5139230a45b48f8699cb2a243eb89c311b227244e08b69178231044fb8a7d069601bc65591991fa6303448b8e44920307e400b86cf284211c407e805d19ca2404a164ce5a85a4c844058397270227dc5188a6305b233921cdca41140e2b645578a73196a0d2c03782d913862c442ab8899179e15042a181b5037a0e6c4288b3510e617b42b14ce5a21a29f20d5c24f2451043615681ab03fd015e20c82d70cee14f45cf8c27172606f459a88570142015c4518fd5021a25340ac89e710312e7e7838d468b37270c4e0887d178247d468a849519c903f654580172a4607e436886cf01fa2a2400d95310e062a0c54387d713822e7c5e0859b2a4954c600b95232a6154b62d28566aa47005c07e8a892a46549e3828a86aa4b33e453f52818f86157270bc1f3045503f654594212a4e54b407e8703169a07e400b86cf0da24a043eb875b003627244d78b690f2a30eca928e1681fb005c07e9531908a2014a10552f850e0a0c11555258eb654c207ed52d2a4a07e400b86cf0b5654b4a9386d1003611c4a10805d12024e043ad952f077206240a480fd2a630ce41ab8e94aa5f1f5c3ad8283050e)) (q (ReplayFast.packedGroup 6 0x1c2c91384cb072e04f4139838d198208dc49386e909da1bb272dce5b15311eae54687d713862fb43d58a849c87005c40f8f98939f2a1c7748edf139e36265f68c271e3e51ec66984cb027a2fb46698c27244e09cca3d8e4310e628dc4898d88a0072c6c35a4fdb938231e44e48b6913862fb460d8f1f15c22bbc51f8ad71536296455e84491fc2410465786b50a92419a7ccc0cd015a3c7c3eb8a87150a005c4e188311ecf2a3478ecbed184e3a6c65684cb17da32b46698c27244e09cc09e870b10fa0dac64685d1092a1bb40cb829d2611271e3e78a871dea270459789c916d2270c76f836b1e3e1f3478e8a21157628f452b82d7138d3c767748ef513822cbc4e48b6913863b7c4e785d1092a3bd44e1887d17da309c78f947b19a61c2c9138c8d099604f437682730ed2471a774cef513822cbc4e48b6913863b7c5428bed195a273e5228ac314be28a416b89ce9d972cdca0b95dd1d9623fe47f8adc9d97334c9138bfd19d204f41398873089222d499386b49c8b31e454c8aab1576295c224853d287235d635a831f1a652e0e5e88aee966f32b45598aa1082e2e0a446cf1f150a2a1c5f68c27195a2acc55094f5148a1c3c9f6476b8a922c6a0bdd5e70fb1033600b876b02f603343148e00819b005c3b5817b015a03343658d750c722ce478f8b371dbe298c51882d9111a2aac6848aba911b3b7c16c8ecb05b22a944468a1a819b005c3b5817b16721f5c4e08c79015a3c7c3e68d750bfe360c7228b3718c6033472d4ecb9a1229f272dcaab209a2aea631ca91152628cc29e8df0966f34046319262819b29ec3eb89c118f239144e18c27019a41046808703184a34343488cb70252105451a96970f0a06d42a48b36819b1f5c4e5897513862a9455c8a371ece0332722ca6914ca52346574d758ed638040bd4d47953231ac55d4ce5954a367c5484cd9807a00fc3bd83e510592f0e9d684b682f71dac00b817b178615ee31492ad0ba604fc2bd4bc3951a005c0bd86290ba6005c0568f1f0ed605ec3148bc30f9a1f5c66c89c319ca20b43ce877d0ef649b433885b5030e0102672c16d2a062a1c5428bed184e489c8688cd299b3270c5f687cf1bba24ecaeb948c9787005c0bd86290ed6174c8e785d120ae15bca81816d02c6400c416417b815a24040bd8a8c938b1524426417b8fae2f0c22f89c50bfe02b478f878d1386272c6138bed10fa25d4aea893727ce2a146a5817b0ade1254b134bc3802e1f340568f1f0fae270c6138937173f509c6a58a84938b005c3b580ad0fae3c7c4e18c2710fa2a142e884950ba6352c2b7950302da20b43a98b85150d05ee5318a870e163a6c9138cd3170a1bb4265827307422a0c4fb823b0ece05ea49bc7d7194a0ffa3b5c0ad002e20c441a876b12031f5c4e18bed11ea2a3247fcab30a7a2ea45738cd7154253d4b0a844918d6105c387860d0d6a0a847b98b4491eb5754a078bd10f5729f47e78a828ed71dac00b88310f3e017441a80ad0fae15bc2b389c301121f346138bed0b6e1b2c3e78369151a2a1c93a8a848ed7005c418879f00ba20d405687d713862fb446c876b151a5754b3b940f1d461c2c51f8ad722922ab23b5ca8d2baa15bc03087cf05ea37740bfc7f9280a5992056c17f1cda02b408c80170eea1cb49cd8b230bae18fc97284b30082127e1ee90a0815b05fc3948703015a1f5c54683ff93862fb417acea314c50896ab181db893e174a0bfc22503b62ce40bf8017015a08940ed83ff0c7e18a431e82f50eea01743d594cf0776086c007876b126e39423d5c6d50a661ee4165804087ff005c1ff81db844a017405680170eea20c43d5817f0776076c36a88f50c7a18fc41294cf04364ef4020800f11fe00c4040856e91ff1eb44808249267523d60bf87ab044a017400b87752476174c9de88f483b7005c41880ad02fe0eec41a822500ba1b2c47f863d0c7e533c0ed821b0082520c0078901006224de08b80810ad2052c2d2818e920309249cf48ff844a520c0bf805d002e1dd491d85d311eb568424fd5030add0bd6016849e844b005c3ba82f5044a1b2c47a83ff0c7a18fc02082cb0f72396c2998249005a39421ffc775105a4d0437d94c109560ffa47ac0170eea0bd43148f9912010ffe25988fe85eb05fc11286cb015a005c2dd8831106a1f5c4e189c91382272c5f68b6918f229ec17a85ff0c7229fc3d183332cee503cac187fd0e420ffc53e47a3a09a2aca10dc4b304350bd63ba93030df212ac25985d32b4259a417a417f802e1dd40bf86fb04aa2d4c9cd4225802e340405682250f461b5402e801720d200c449b8629106a14c447a49379dbe3bd44e08b2f0f9e1f3453f8ddd151a27245b489c3126e503c5fe86771a12273c50c4937a10a3bd23d1c0ad044a005c7288119260643fc6724225802e089401587751ce209f46814225802e08943b5c775005e35d498186fb2cae12cc47f8d470081089600b822507761dd47d381db005e4e7c1248775103e4c0c91d85d32b420102112c01702ff1dd44e240ad802e02b40bf8e6d0f9a022c6de94ab0ad6415c36a85d70ba2050c3148b9f0b6d05fe056805d02fe36f400b8225093f00bc728422580621dd4112827d169508960e78fa70df20c34259952a82ff02b436a948302fe087ea55803082ff005c056877502fe1f3c37d827b26ed) (ReplayFast.packedGroup 6 0x1e1c01d822488f701dc36789bf0ba61674112816308f5386ea6a8f1f0ba212546abc7d71a03270c5fec87d150e1b9c3aa8a88937f01dc42349b394ee2acc5618a5f0a7a26ca4dccaf515ce4a24577452395662b0c65d8a44815b20c459c4077951602b435f86bd002e01dc59a8bfd0bfe18f431f86390c5226e44df85230e9204643e7804107ba0e3c1cb8d56937f26fc02049b9802e18a431c8b350d7a1afc6fa89b90a461d242b3856f010e16da5fec017015a01dc5fe8523297e1d225fec7750e4e535c37d82572af901de0568017166a005c03b80ad0d7a18e42ff86bf1bea340454686290c72509c3eb87cf17f926e631486390eea1c9c4dc86fa9a031f5c4e08c7914f629fc8268a7c97fb270c5f68edf06660ffc6ee87f9176628c24dcd427137101de056801700ee2cd639c8d0080ef02b435e86bf002e2cd403b882d0eea1d4c3e687cf17f9323e2e9867118db058c0204bfd8fae27245b48ef914f61f5c4e48b6918da2a1a070c1632a0501de00b87cd0f9e02b435e86bf106a323c70d8a8d0fae270c4e489c1179e2fb45b48c7914f629fc72180772816038454187fb0ffe11242668277150e19fc63686b526021da47529205201501de3eb8a7f00ee59dc5fe82df086e383a03bc7d713822cbc4e18bed179e1ffc03b839700c22c1c6878e449c87005c05686bf1c361f5c4e187cf151a20d46fa809181223b6cb3b8f7f1461386e00b87cf015a1afc6fa86bd0f9a20d43cf86a9284e3b6c6ee81af0fae270c46c856f00c20bec5184c8f815a37d400b879f0d521e6c3e686bd0df61be470d827b035212cc728800f1f3e36f403f805f0fae02544e08c7914f629fca1c8a7c966b02b435f8df5002e1f346c48b3514ee2bbc51487d715861f3c33f843b14bd2cd600b80ad191e390c59a4ecb8cfe10ea721cecb0c9637d46c487cd07861af435f880f0b761f5c4e489c116d22cbc63c87cf14f62f342e9816d07ca0a3c7218339160e2e8c0a183be9c87390c33f8e4518da4c04a1c876702be4932765c6bf1dbe37d43e687d7078636243e78a7f1bba383e4e08b2f1386390c7078e44966b323c00b8b3501593a36251803080ef0ba43eb89c317da1ffc03b839706720c2203bc7d713822cbc5e687d713862fb43fd87ff04ee27045978bcf1c861c4433f8e4517ba44246878d0910e6330488982e505be0b9c4478077149939165338ea51daa293a721c57b144629643e08b32979b427450d834314a12cd63eb89c1165e0f0c35f8b352cee1f3c5e64b358fae270c5f687ff072e1f3c5838b349c1f14f44da4d898eea1c9c59b4c8f815a37d45cf4bcd97fa10dc16f832328264d3a36fc6df18d92e7e2e9856f02da540a59bd4c1138f1bec8d386a8937f43fc7368119227513b66138bed10fa13b2480c4b12a2d23fe3948d00911b0b7c1ce8bcc8f5739b498140ad815a2a2a2bdcaad157a1f5c538910f14b110ee4e08b2f13922da44e1834303ce0b7c4df438b878620b210bc2df1276151c2a48b6f163618346ff40cd869226da056ca85002e0e2c72180ad0af61b52056c7ab002e0e2c32580cd087648e410b82e90f9a0dac0568f1f0b761b2c3eb89c317da2cdc613888d15663a34550488d97da309c66992271d36132c139813d22250e2e00b80cd087648e410b87cd015a3c7c3eb89c3139227046138bed10fa2da463c838b0d961eac44685ff0f9e23fc5108aab1576295c6478e0f27de14f47d28767206a26d405191cd10fd23fe546863d0b762ddc276488d8f56005c06680ad1e3e4de454287d71ece270a1c5c217002e1f5c4e089c916d21f340568f1f1c8a02b400b87cd042e1f5c4e48923138231e447f8b6913862fb4613843b05d2033478f87cf26f23b2a10bc43b1c86033400b888d0c52174c8e794a50ba2047c08c86d5031619c43d0879d09a220b48f580310716073c10b488d8f56005c7218b3908761f340568f1f111a1b2c3e78a850fae270c6138bed1a960a441b49275151922363eb89c3184e2e7a3d5c0ad150d10ee00b80cd015a271c21d8629150e4de43d5443b802e390c21d857b019a22344e380ad120122369bc80168877271c00b87cd019a02b478f878d0b761b54100888d0c9610ec9bc87d71b1227244e08b691c8b1f3c7224d8994f61f5c4e18bed166e309c6c48ab31d1b53d45619473082e14f43878f732a1d36266748e9b19a6489c20b813d139f09cc4b0443b9e3e2b8451f8aad15362af43eb8d13082e14f422489c3139206f47468f73184e2f3c4918cb720f210eca87488d802e03349bc888c91ff2b8456b8aad15362af46c18449082e4cbc3268e8c911b271c3eb89c118f227245b489c3184e005c3e680ad1e3e2a1c44695dd1e3a23fa4e3c017138e17fc7ed86cb1dea270463c8b2f13922da44e1845f1c861f3459c8551015a16ec6c48ae70f9e273a6c4c0ad002e3f6c36587cd0aa2117c4e385ff150e16ec5428ef5138231e44e18bed1b1232b24e3cfdb0d96005c7218b39019a02b44e34fdb802e390c59c80ad1fb618a4543902d0fad3f6e00b8e430f9a2ce406680ad1e3e419c2ff8fdb151a2a143eb863f0c7a270c43e8bed184e16ec02083dd09d93f6e3eb87cf1fb5419e7218b390fae02b4543902d951a3c7606680ad1e3e2a1478e89c29f33270c774cc2717da21f45438a8d150a13b66568e9b19a6))) (q (q (ReplayFast.packedGroup 6 0x30ae7f58cdc97c334e435b4977a47625da238c07108e11a762f792f68123024454542259be228c2048c091002e3c3c112436da72a54da112c091002e01dc1b682251bea38042e985d117c23a0488788210d3a200c0a183b5218e1aa416a8c2b094607340fd825f0572594a34ec80b17e61a7486851498ade36f45f98c019802202a87bc9c310fa43dc543510f8ba2174c7008df5104239ec016802b0286044c08b82d510161a7488784b7007e2c8412e949aa21f0034af893ac9cf72fcc40586a9050e0ee25f0c07706da089473d8be0a1a30504186500b83a6564a65cca89142a292c6658a8688f70ed423d448795124a24542422580ee1b441b68f1f0d9e024400b8cb90ba21f343e784950fae270c4e4887d16d208945318a871e3a4524868853d12760b7c8058a56844b1744af182250ace15bc01d8487150e443c4058305060646b411581e116822a228a4cabb157e4dd48fa510f892a1c0c87bcea1151143468058aaa997301dc1b686cf002e578c2e98ecb197142866848a7ea0171d548fa4ff385ee28c21b6c09100ee0db4368872f1bea1aa4102895b0dfe12ac6f1d0290ba612161438de286db02441b68df50e5e121435481d320520ee47bfc1430ba53dae4198e0086db005c1b680911e1f20747004ecb9fe6159a65cc7cd0f9e37744bf8eca954f19dc542453b899632e21b6c017012214ec00b809106da3a046ee897f0f9a2a9c7874ecb94fa2a147658a7e9e1f29bc5338a691d9719dc6844e818f9e005a553ca8514fa28c453f867705b2342229dc5d324762c8c2e884ab03c62c9437a8113022e003c02081f1295911ee0e7937086db174c112923b0ba2044c2558b252b410246546801700ee02441b68a630f9e1f343eb89c31d96174424a8a870cfe1c1c5fe436d951a11ec36280911bea01dc00b87cf0f9a0db4553853b03a61aa42e884d52a72479a29dc7d7138627245b494a7067e3dfa1b6ca7314ca29a48e08a708123005c1b68781012211ec7418df5008214ec2bd86a904f6072c59e897686db024423d8e8106da2a32740cdf50076271c399857a86db005c23d836d1d061f3c74087030d3a436c2e9950302864dac1868ef587fe1f62740c6f9095612cc5e2d66d0ba52cce1ff8ef48f0f1dfc740457ba66e174229cc1890cd90db6048847b1bea121491d969d0ba2174c25593370062045c020800f038e4e2cb35421f8e060bd205dc3ff0fad0246048847b00ee005c3c386d708be087c73d8f0f0fae270c43e8bed0d120db405d87ff0ff6133413b87cf178a3b2c1d08d8510e6244c7b5857a86db40e45c185d10e0e14e210fc36d00ee024410f8b3306d93c3e3e79496966714042e84787812211ec03b80170d8a1e1c3eb89c313922fb45b487cd21ed1e1e1b6807701222ccc10fc7870076087a599c47b0d8a024403b80170f9a2ccc3eb89c313922fb45b490f6966700f410fc47b1bea076a048ca8d043e11ec59986c506da005c3c0877f1bea1f3c3eb89c3008214ec35491a7167a02440e68976843f005c23d8df506da1dfc3c08b33008214ec35491a70dfe12ac78781d5043d3c3e8028ff30ba5383e13d8b3c966711ec599836c9b971f3c52f4b339bea005c3bf878100ee1b5c73d845b12d6010429d86a9038e25de00787a3823a174a29dd0db0de2044c2ea448583a23e421b6c47b00ee005c3e7836d090a14ec36294968a7701dc1b68af5154212145778e7b23822b0a29cc4951d41121623d8df500ee14e436b848506da005c3e78a5f0a7228a41a181e714ee0b7c56e8ab30fae39ec59989c115860f1c1e28b2f18f214f419380a11a661a04341884d2192402c2be4485890a076a29cc36d002e01dc3e78a5f08f637d410086c50a7614e473d845b12ee2a84561844915ea2b7428c8ab30fae44944e489c10146027c050892316d231e4424846d0f46102c00a86091636219c78786b492ef174c4bb81da86db005c03b87cf08f6428488786c521a22f1473d87d7138627244e08bed16d22cbc1f391492aba41ac05d87fb1c1e0e7c2668dcb2b520db47658d8514462af42bd8f6f10e545261f39039170617bcb4c4e0f93822cbc5e68bc50ff6372cad482df1c1d2f165e28a730eaa29c2887d0a100ee1f5c4e189c917da2da48688e7b21ef56e481c94172bba3a245c150d188f637d400b807721421f5c4e18bed108e20b459b87032819419e6708a829cf71f3400b453b807e12c483387010df20964398800d0a76562c73d50a1802e01dc23d8df5108e42165cf882c9d4319fc7504ecb957e2bac52d8ecb1449121680285d3090a11d44bbc11321b625dc9de95a0a0cf12c44af4e43a1b62cda23dca8d00ee005c3e787cd08f6419c3eb447b80ee421423d8e430fae005c842847b0f0201044e48b690ea601dc3688a852476174c2e8811d022612ac37b800f00624c6cb2e447b802e11ec41693290449421601e82249c4342143eb4e1b889a26fe2258b6e88f72a3403b8e1b002e207400b89bf08f601dc36786d10f9e1f3483387d929a20ce44bf8e63211a0c1c0e78e21006142365a5827d077d419e54289c317da309c33b908d20cd427e0b3817101f542365318f1d0e2a30448ae92a5099649dc53e508593862fb4834ca8520cf1fec816c715151103f607e82c09fb71c64686826d0f293d9e16f91749e3b52644788a5a9c87) (ReplayFast.packedGroup 6 0x2b145518ab515be0b6420b851911592fa655f9453288a442a369d0930ab5156607080910da620dc2ac89ed22ce20122acc09101c21b4c41b84970ab219dca34904314d252345328a6d24ce112430589911b21125e070809118ae088c5f48f0f0d9a125c327c20107f60ba4549864e97d3088c04880e107f629cc5718f0f0cee1b3424b8be91539315e41c8809100a3f8c863464f8c9e4ba2549d08d05d2474c41c864f15322ba4a158aab1e7a2aea327ca8f0eb6193c5348a6518ae29b2327c75b0cee381c4f3894d1a72339435886b3215a193c5498a4d1c363e92856c92112fa105c5ca96210d2209d40ca82df21ea22aa846c3fb14e62b8c54e867717d30fec52d82df15ee2abc78e9499157e252c5f4904d1f66514c41c91d2a11320e4700504b8a7a31fa7a6c60b20953cee3ad8a7b14fe2a0c62bcc571b3d3c3e04880e107f61b4c1118f0f0f922472787c8390b522024a7790c6923b298c5418a8f150a29fc5258a151e5e3aac305934687f720dc8e140e181221f1c07083fb012224745188a630d8653fa73fc84d1cfd3a06b568af6923f247c574494395ea2b9c5508ac3128637ae57a875b15f9379e5468d8b951216e45424d67a5d628f2291c5231415223638a888c938f34e48878ef887f7271c6fa8d6707f5271e4e383fb01221b34af58d67a4d202424e3c9c707f533b6b378ae899d33ecc3aa8af0938f03843698091138e0174215875105121fa48f349c781c2024436985a30acd26162cf856687f745d41fd479f955a1e7c5484415889214f40f384148f3f2aa44c28aa487f7125c54689c70122247436186c101c216ec3e5879f19da0fec5498a9b0cfe482a1fdc3fb14c52e8e36087e10fce1744374c66b08a713d4268853487f73ecc229864b1f921ba455e8ef91a760fea374c6e9150d114e5398aeb0cfe114a3cfd55b17463ecc5ea867f0e0e33a48e3879f0dd2484455243fb9026205484089ad07f51ba633f8e89130e2da45f6887d13d2393c84486e897ab2f5455e87bf26792e8e55f949928a643924e3c0910f92247407080910f961b0c36080211bea1fa43f3923b1746379c35481cd268612c425589c7006200ec00794f100fe045c90180bf00bd33a632787af1ad1271e3c489c699b734e44a68aa9154a182c839498f882e2a8a4c4c28105060c3248ec91d1519250e29e84171b3e4bec4c387190e2e3c3a48fcab51546105ca1d491d950a02443e3891c87330e643fd491d81c22a242dcc9a9151d114e5128a5b1e3a42b2111c7cb0121038604887c7151e2a3404887c70d76088c07087c9150a1b2435d86c714c6008482187cb0aee29fc53d8a1508923aac4fb845314960d049328a828aef02241af85a72265114e22486770f860b7c63e8a550c1631fcb4f85b91295088e04886bb04462a1220ac8cd013e0d0466d89528447024411184150f9215dc53186c714f629f433b883d0db2105c53f87cb1bba114c45685ad0a1619aa2bbca6301221b2411184150d8e1f243e58a7b14fe3aac33b883d089229f4a8589890ea615dc3878a1113de238e16f90ee8e1f105c4fb8943149515de1af85ad0aee42340c4866e88a719dc364844911c6105c29e8c7d0e1e34cc229893d1182283a471ca19149e3a9451a8dfb285e27ea229c53d082e19dc8c8891f123a309c5e78b9718f233a43488d1f1b3e51dc65785f90ff22044229470f93e227bc16c81bb1a6625e45ca45778cee1124471870f0a7a293c9318cdd131e2da447689e90aee3a5a471c67711c628647408a4e91c7105c184830700c206bc4714bf7834e003a20ac0910d8e105424b8a7b17ee2a0a63fc44918fd2fde53e8a7f0bde48e24c5c4490c163b1a3cfca1f15722aa452a84490a7a3a02387cf3b14351c362238b44892f1f2404844159bd60242111ca8d04461e7c02e8091107a1fb42b3870e84471c348ba80910d763c7c363822315fa0ff43e494570f9649e2111d175151e024436386bb0d9245d43868d671b163c7c2dd87c917ee088c5388abd15ae182c4c5904304c22af43058449144628147a690eb082a25e44e98497258641ac61b8cc113ce253469c858328ee02746ea42238b760244363870d0d761b248ba8d8b1e3e1f245fb87652c66279c1118a7e97ef193c5fb51c794d231ac5b489e92ce5362e5748a6f0f96531a6b3c70d151a1c3e04886bb22ea1b1c3e4870e9287004c1e483411b151c3e387894315362a8c54c87af240a193c6b349439e3e250c5748abb239a50ac6c94943882e250c8e38abd15ae2e0c91cc60b16a9471e3858765185e4bec4ec95dd0ff5250ea1b89431d391c3e78f8aa9154a299c5488aab156a471c3058cf7131627942dc92388e1b0244386859f0cd6159c3d0805c8e1b024435d91750d8e16ec3e4864b1e3e29f49388ac315fa2bbc5508ae70a7a11241fe841718ea1ac4386870f130e3c3e5e78f0f1a3d49c653d8a8514fa2a1c53f84171d3625e45cb844919f62a3a07bc417290103862e9859f01ee03842b55263ac1e299a787cf0f0abd482e50b8a9b15222994526853d241637024c4c98918d515de5338a4f1d4a0b7c195857711113c6678c8ac4a4733c7c635898716d2309c4f488152b32105c74e520595361d9455151cd9de62ba28e3caad0eca2ad28bac7c70121443e69c8c6b14f543463a188049e1f04eca874e8185be)) (q (ReplayFast.packedGroup 6 0x1fca877c5512a91439e33f93ee9a37176c68d50e585b24ac224fc781093d06c634181b0a17b0b64b1c50a1851642f2849c6291ed512fe25f912ea1130ba44bf5049807e4ce27bfc4bf22353d3620191ae9e7b412420e4f3b8e5e1a92784c057151507a63af81e90d65336e3ae8b1695271da40f6949c92671c9c981470f808e09022acd0e7066503868508a8a80af038484487c9212603842ac87c725b2015c048864f0e1e1f2c54489330eb6381c4f389211a7229ec66d8a93150a19dc20b8d452c4124ce5338a6d14d229947a68a6e8e1f1c3c48ed0ef1e762aaca158f3d15311c3e48e8a408c9f1cbc3518f7f0d49015e2ac909301c2024402b88e30e1e4b648498a890f96298c53e8a7f0eb6381c4f3894d13ee459c5254057a5b203842ac90930122015c32789259512298c3ad872f0d4610243e58a7d1c0e279c53f8941129a44cc46089f680af4b648498a89150a298c3ad867714fa28c45418a7f0c16015a471c72f040a1a92327c70f0e5e1a8c352842d1bc515663e487cb2126024407087c721ca20e449288e3151e3ecc1af89330c9e15649a98f0914da29a45248a711426182ca304f099c0e279443e8f088ab3193c04880e10f8e424c872883911c62a3c8ba81d30ab145d62e895530d4d3c262e88495150e3a843818e0b03c5193e04880e121261f1c8728839124a238c5478fb31266193c387c5af0ba24b9c387493394e62bac784867f1e3a2792471c0e121ca20e43e38ddd151e24cc53f87c721262a3c7d98e0713ce377453e853d11c524963e487cb1249443e21e9184924b0384872883921261f1c492910f14f1249653f87c72126038487288391e6e2a3ca6289e7129a29f429e8a4b05be24948b3c09f1faa2a0a73ac8031cea431a899ca3b13e228b404f8fd4a21f29b4534948d14e627d45248a710c1638ac67c493394da29a4a468932a21713543a5464f8c9e156287ac1d50d4943be79d8aba923b29cc16c891c97ab2f5453f50e59c020382868c83724cd42b63de84fb0a65424e07088371c01423639c880481c31f240704d2f96d61ada3f6cd2f0fd93f460e9937099cf15246734eab839a47a266dc75b19b5249650089251409386e29e85ef0c16490cb318cf6926729c4492c60b174903860708a8c915b3f4460942bd8b5a2492070c7cb14c602440708e1b115a1f1c755864b151229f453f8a4b151e3cbc29e82df163e279c4f488e71a7222ac4d786810d06412c50a81e726261adc05180a108921134864884d24860af449985f70a361e5a755c7c7012220f446b8ce514c610563e5904b151e3aac53e8a7f149627dc53d84151429412e0e9835d23d133962d6835f0fe9237e037894111b6230467282fe915b1f2c46f87c714c616ecac18a8914fa29fc5258a31151e3cbc29e8eab1c0e32744f389e50bf217dc5f688f320c64a94660889d118a22b246fce1b01c21f2c46f4c138e4e1a8c35295531825237e04888d711be29fa492c3610fe9237e6ee85d31c6e24948258a6314fa27dc53d8a4b1462560c04f833d11bd412e41e85ad0fea0d8401080f503123fae3a4964b0d45386e70d8a8c9fa31c9c35186a52aa607440e393429f4307345c54f7faaa63c3eb3891a70dfd386e531809101c21f1c53e87cb1506310e2f78a7f14962a3c29e9243190d088e53e8a830bde386c11187270f7e1a8c2048c429c3717bca21822299cb06bc7e84c4398860cca631c14b02ce063a471d443115503860708a8c8b2f14f433b859691af16a450840e181c22a12456c8e705be3824455837b02ae3e5c0f693128b7317442e983bd124a16a400d8e2f0cd2124a070c0e115121f1c2dc470f877a122420284fd08b9121621e850b091103863e487cb14c62a14070848511c629fc33b8a7d107a024429e870f06be377449d8987142222b453d470f8cee0ce441e80910f8e284438788d6942320f4298866a91c703842428a7d012229fc41e85a90b5a235c33b83390f8e1c3e4718eab18c6377416f835d149a1c3c5084c638a7a19dc49d88e5130e2d644568a4c890b121453148d793e60b7c46b44858f961212471cfaf15462b145068a610892238a46bc67713f227f429e85979fd622b2242ca8501c2024453e883d0fea16b42cb84850ba5165e41e87f50b5a165c2d48ddd1462235c52588dd867a27da46bd5830cee27dc03782f911ba235c5b48c63115a29fa5f4c69d14fd03863e380e11bcd2f567d089e696cb2b7456a964515bd235620b8cf2890b023c184830b29121212456c53d0cee22245ad84171b3e22b434887532631023e02d8141011d1fb63e18b650611088e51882d9151a0ccc4ec88d5115503863c687cb0f922a0c5318a7d151a2a3c7558a7f186e468c5424091812203841118dd70fda15ac2e985670282017459296aa96f72a145258a150cee079c0dd821116f635121f1c3e3056e5602111c0910f8e0244070822317aa20e440488051efe2fca5eac0e10122088c4e3c6c32a861f8424b45599f662f5433f89c713ce3eec70396b2892f202486890c6844702440708497044620e4404880522ce0a2c6fb83b90e96050c0a385d50ce212c49568534844702443e48223092e02442ac86cd0d92377448e8ce514de2a645748aab15aa2aec52b83c9209524765578ae30cee2fa22acc22301221564363891c99cb19dc79d8a79148e) (ReplayFast.packedGroup 6 0x4ade2559153884e52f2785c8df0faa22b48258d910f96490c984827107864c3c78583390fd2454c95b8a7ca2a72b7c9a78a0122a6464295bd6230a7a2a245478a8d0eb64ada785d1eb23da0c240ea808f265a00c403f8f0b0bad4c3e1af9300a6131cc425596a6a0971b0c8255301a3d647b418481d5010a00c271dc6c11c75490e52f8a4f14aa298452d85ef0a7a182c6cd892b149a1b0492152fb8e624cb26c8cd9125ca1f2c1d7929f17e61d0c3a28119265a300c84c825116be0fb2972c72f253d3ee6354805d0d49237e46f8a7e9a9f40d416d8f1291bf2a0c3ea88ad1a9e4b9446f8a7d151a28c43e38fb8a5ef2a243aa8a869f731d4c29e8689151e182c3b887651e5e3ee4543872712663fc487f86f90df6310c02084091296053478591790afa010c49e86ad21920b6c69949a7934e1dca46fc7532416364446f8af71f661cbc97b48df9b221d4c34487550eb633a446f92f7a5ee1be437d9553049e095c5a752e5a5ca279c5418cf725b14bde39786c10d4610b49c152eb9aa6096a972ca7d1a9e2504473894d1a722a0c518853d0f8e2a3c3058fd5195e15f421e92e5142a417c3e58a4b05ae0cec05181e701420c8c1e790c8a5cb29ec360809525d627dc97285af24163c542049514a5d7027c7d652e586c2006c2d78e2f1e2a1244970842d007a14da611c44b18451e1e381870715ae127c3c392c29fe31aec7a74d91905e4df26a7ca8514fe3fc45448a7d15061f1c5478f2f0c1619dc29e8d91089611349728d4ea5d305f432952e5929a34e47ea8c3b16de3eb26d2c4491b49477e6138bcf23bd4b0e02092a187be4a82958cb77254244ee020849f893e048489d52a1823e2ef401d863f2afa468e25990f0893f1e0412a849f09661c027f8c7d5115a3fc48cfc83723a93fc65188a8d14fe1f1c5478a7d150a1e343ea88ad06d62a0c2f7919f234630dc7f8815d254225ca8cfc53d0bde31f48d18c3719ee0a8c8cf8c72a55b205c40983c30ea63b328cfcc370c162d5429e8c7d0cee0b5c4558d33079e25cc4bc919e9e1712ccad54ea9a9ca2aea70dd64914bd36060518d80892f591c55a405794c628c47548057082b20e424b40578f96386c20a80571e1629f453f8629151a3cdc2ff892b13ca23cc5f689e7129a239c3e0901b0d061a045258a89255a02844258851235e17dc2fc8872a55b1efc2c286af2625386e3e58e1aa4f329ec8268a7e9c37015c2ff8f0b14fa386c53f441580ae18a4313883d0d76339420a9277907a16a429887f523ba47f2754ca7f154e3aa279fd30f15093c2e02b8629151d3aa653e80570c5217fc3e592769c3714f47544c8b85be3c2a621c5ef179e2fb46459178915b22b454549c783a63aac15342058e5e0814a2088e2854f08d411882a703fd22b653192790cfe19dc3e087bf00ae17fc4568c430f8e28c470d8a85138e238c79f8af09c3719dc3df8a7d14fe2a143e58f3715062a3c5468c7f1c361b0453d4c438f8e28c41fd8a7d0f9619dc54286bb1506310c5465279a4f2298a950c94d1fa9332e50a8ccb149549e693c8a7c8fdb2f3c5f687ed127549e602b87c70f9617fc53f92778a7a2a3c754cea913ce52ec4554f09a3ea335c24d4bd586ae4f42456ca8b04473c241118bd5115a298a932c8391e692e6633b87bf25422aea456c6290bfe0ba44568839101220141cb828b0772051c93c87bf0cee19fc46f9277173229fc956872f24ca2baa956c6770f7e4a865718d9b153149e690592671e3d2e6646f88391e722a1439787cb13c638f45cc52779c2a1cbc55548df95d21cbc57848ad8bfe18a453e87bf0c4e0ba433b867f11be22b4547892b13c62a144f386c3129a49dc561904d154149de49589e517da0ba475187030d46554cb478aeb157a49966cd8a9a915b2a1435d88ad150d237e33b85ff0c5229f417483bb0f82189c3159265151e24ac4f189e713ca1b3446d8bed11be198c5538a8d05d20e7475187030d461a942168423035e07440e382fd0062003c0309275822e052a46fc6cd0b521fd471e8339150a29fc546839d11be27da932c67f154e48143938a86a40b325c02043638fea1f2c1b150d1985e279a79cc5a92165325e41e86c70a62325a6aec2cb2409088e784822317a924963df8f3915f9088e531822314fd24763978f3b234e1bea111c7c705d2088c82187bf0cfe19dc6ae892524ca2474361864f267a2bc248ecae9123a2b8a492c2e920862a3c54286c3124a2a1a6aeca7d0cee17fc6ae8a8c84471f1c33b82232416434478f422385d2410c36482e9150a088c5464d5d95061efc17485ef066635744ec8941129a3c442be4def8f7637bc3da527183da07ac6c052658b5e006c3668ecf0c8e05cc0b48e2ea4731d545564bd597aa298a908c72729812f567848a7d0bfe1f1c16c87cb151e2f54756520b906e4232903cfed00d5481636487b4a3d3151c2258d309cfb16ac2988e7c966f1c9c41a8775105a1ecc37c8b370a62554a8efceef10e22d0c7b891c780e21572438c719037a2e4a3b6c76d10e146be83291dea323203ca625133823a44ca8c2c64b01a545d629f93a299d31e3467451679076470a2cdc7190b35019e7e98066a03f407c01851338f0e59a2897c61d240d04b6407812c98fb113463e511b83ce4d425a3c257168d00d6174803483d31a0c0f447f3805e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e65ae8251048e02e24e8c6bb0ba604647f5437185961aec3a480311aba074496d822e844702a43ea837100af088c02b4943929a34fa24bc39722090dc61b885ff13a21f2c5a780a906e218ac31385ff0c9616ec8578041092e386c12a89431ace24ac7548b9913ce14f44a68d27123e0d7c6df91eb265a47b4144907e9b7f00bc25594e10e021c0c89e8e412055359e5628faf15462bdc5748caf241a36fa5ccce1b092e24ac75489e70a7a25f46b382d7173222aa857c83901a92d3e1b885ff169e274269fcaad209a2a6a5a7c7cb01522e8c1b8862b0bfe4c2469f95530b9e2d3c1f694c1220a1c0c1cb8a8f205724ac4f389e5129a2fb43fe9462974720e49be4b49a77a2d243514b4785ae4aba48fca071352280a0d9d23b16ba56b40d985d486e302a49cf864b0b76512c1b884971286247c5ae85d12d3a4e6cab88041168e479414390ae86e32d74054939f28961f2c81585d1280a2e8c1b88ac51f5e2a8c57b8af114c24b8c5234ba3801a07345d18b8a86e312545468fb315122a1c33f87070dce0dc44ca540581525014007540b83aa3af2a02d56529222e8c9de502ba0560fb4a6093f98e664e6a815d30916ba0854138923b001e2ef408c90db256a40aa48fcf3f123d4fbe4e993ed97823cbc40a53d1a88e29fa5a7cbbd04e2354c1ca86f5169d4ef635382890d454e8e08f8db69c37386c53051a3a346047c5ae8bbd001d468e01d803d23454e7e41c8809100a0ecc9c084d916f219c433594db0b5a062a995d32b148d4dd603782fca6db28a452f81e728794dae3ad88dea6a30b2c0fa8232a20b44141c953478f7a1ecc15582ce9cd717fc735534195662b9c550841728b14cf63ff87fd17061c2ca07533b9f9e2a1299cc1dd054d4c76248848f09ae14da4e3c6c306ba271a98dd38f150d4c66ab38cfaa58b292c95bca31142a4444543526b901613749c0520f94ae29643828a5a812705240494d4994962fae16b8a3093e728b452c89f31a0e2fac6a44e93951e39ae5258daf942a518454340a98f9202a20efc28703bd35ae6b5892a9afb0a2c1e040d581aa201269fd6a70366175a622c4270d45237e69f8814900f31143ff47ed8962175a3cfc09f0d3b49ac68341b38232436a054ca7f14fa1f1c6be879f11be201c1fd80a9151a14f478f8a830fda0d7c54285ef280a1a743fd89d913a625f44a08bc122f23bbc6878411009236bc5158a0d00da06ca6d7cd11150d35f63e38a7d11be201c1fd80a906ba1e7c54187ed9e3e1fb46d78a8d0bde1fec4ec897d1282343c0308d7d061536be3f6940515191fb629e8f1f15aa2ba457391cd0bde1fb467b4cfd950e36144ec88199a72332a403c7c701521e7c6d78a8f0f3e201c46f87d5115a0ebc54180a9150a002478f929f0e063814ab081af035247dc1e18cfd1031201e054879f100e36bea6a8b65092e2a342f787fb13a62f045478c7b8c1624aa40cc60b10312e265e093fc900f1f5445688df075e02a45c4812124524e1c84c827b241e201a5c4c7d5115a237c1d780a90f3e2e2463d81192ac20764144929e90333ecc40c4c7ba70e0e4c017802b120e3af25c4c7d5115a0ebca0881cf1b224e1c94f84db09aa047c2e892b7001d02a63ea88ad11be2e2463d87c7015131ee12b924327f21ddc020811f07264c748f547ab889231ea054c8df17121e7c3ea88ad0f96490c96287ab024236bc73580a926323a4c5b05319a3da12ac90a4c7b8a7a31ea962c7d5115a237c5c492430f960d7464c87ab1b5e4b14a0891ed0e5612aca3352c5824202a4962830513064e6a962c12100be3ac45ae40a980f602a402f47ab8faa22b446f8b8924861f2c3d5800ea4871de412a93f88f5712cc46f8b890faa22b4106804107da1eac016827097131f1c5c44e93824247ac18184ab00be3ac42ec4e6b920e0764143922897131e7c3ea88ad11be39ac12b8b89035a3a4c3e581fd05660ad44614e938faa22b4a0883ab075a2d2c749939a97131f5445688df0f3e39ac9218b6504ae06bc0e281c90f964b14996870309aa2e243a98e930baa047c89e8e1d072e2a343fe89d913a625f45e08cf717262ba2921c25700120ebc8fb945f0726046459295612b624b12735c7d5115a237c3e58e6b2636490c183830d06be023c1c9838f04aa4cc41f65243a3d60eac2559243001e048498c85d922da5a3a98dc7d5115a4c6c0ec890705120a1cad8838ca6371f5445681cf2486003c0909319273645b4323968f130612ac8f5531996fa1d42921c4b324861d4426d923b041a4ade7598646a48712ccb534e6b875e474c735920f8fca0c1a735d20f03b20a24ad88e6aa41f073c94f8735203d454e39d8e0a8f3f1f1c3cf4ff1805a00ac3a64f0b9ada29ea5d6c1cd2a191e7e3ea88ad11be3c2c3cf86bb0f9638ec5d6800d039a2e3401683ad02324cb41c7825107da00f425b94b8975b38ec5d68d909c7700ac0ea8b8c9b2347ac0188119270d2eb639d8bac8fdb1fb44f24bad8d46134c8a9479f9e161f5445688df1b221f2c5478a7d1506182c7dd89e7129a1e7c305853d2486349c4fb479f90860d7c71d944d2ab62eb43cf8aae975b2a0c29e8fb319ee2eb42f789e515d619fc3f64bad99ee182c2f789e5241e2eb2785c7d5115a237c3e58f0b0d763fc439390ff0d4a073495b827123d64db41f689832af9) (ReplayFast.packedGroup 6 0x3dc32f8de6817b02f401d803f0f9606cc1b580f701520dc41ea85b98b521b3400d82bd06c247f4334920286e31f2c05480f710724e7c06a8e3d0bfe3a4a05ec0a901ee0dc43e585a9017a010431385250b720e3c810866c8b734efc33640bd8cbe02f21b8c7cb03660dac07b80a906e216e41eaca8d1e7e0f522dcc0a90d9a0af487c85b88cbf16a441c880907664e042958ffa86e343e49cf41b3815203dc2d486c117460dc446a801d06c606cc01f91fd0cbe2d743a741b391aa0dc40548ba301ee1b040d987cb03fa1fcc020862716ba1e820d9c1b3015123561b880f70d821f2c46a803b017e302c090805f01264412605c03b007e302c00781f1038e4d9a605c423277a52442ff8a8f173324ac5cac9e7129a2d3e53e8a7f149645544fb48d581ee02a43e5837117461b040d987f30082189c5ae88d5172a071c7f88b4f0d4e38c4216941d00612e5666788d4969f3fc46be48d5aaf22c723f9cba3017b18ac08f80bc8367198c02086270365198e31591a286e302a45d180f70d82198c9d187f3007e23543a7800b024244146a98395078200b425b83708e9f250c128838d072a1d3c08c8d7d0d49235601f82551a7e0ad446a8c511285235646a8e1c928755e47a348d58e9e4d9a3f9c6c10f962e8c9d181fd0082189c5ae87a12d3a01020d9c4b103651e863f988d51286108c21686a10f42003a4a1d2bb0d4d235695d86a48fe71fcc35386a31fe24ad23f9c423085a003c3a786a50f4350743a6474f92b6302a331c7cb0d8202a42d4801b057a0d843a7803b2406198c5ae80c1293d1d3e9dd81ff038e38c48d6823481ef02a43ea80f700ad0dc61c485d684472aec54c8a572d36288207bc22301524dcc41e8371173203dc3a7877905620adc78f838d072e47ac29787f30bfe23523a7c0a9044620f41b8874f01ee2e649b9894307860aa41578b4f2486325429787a123d64cb4ae381af151e3c7c5428a7b14fa51bc5ca4c95844602a49b98b9901ee0dc43a7883d1286490c9e38703192a17fc5478a8514f629f420b8823985e208a64acc95220a19ac33885ad204132568f5838709aa17525a7ce4b0f6a47ac9969229005627c24a1c0a918260e5c8f5852f169e17fc64a8f1f11ab364c4a18ab515462ba446a8af092872a1453d8a7d082e29fc8188cf31286279a6c9cac315662bf455083fd1b25304e1c7838d02320484483956081ef2e643a7822301524dcc1b8836b01ee1d4c3bc87cb268229ec53e8a8514fe329497e40f7982617fc07b83c3151e29f440b89e7129a49e26b3c3971abb38a440b4d3f84aa230a07bcc130bfe2e643a7822301524dcc1b8836b192a1f2c9a08a8f14f629f481880f713cd325612a8c950df5271e86989c6992b39b408c839498272e643a7822301520dc441e8c9518260f5c1578a8f1aba1e8452586fb1a7d35761eb8a8f1aba4f1a609cc95173200fc22d874f044602a41b88b5d169e539c60987cb151e29f49628a8481ef25f469c80f728fd32565cc874f044602a41b8883d0f962a3c64a82a90f6a357652594f91a7f29f495b8a84992b02a45a7852f0f964dcc41e80b90ba6046401882c90f6a0ae46be8e3103f5304e766896b001d2e66054822321f22d3c29493a300812d3e41e87f293e30a2475e49d1a7460fb23f9cb4f0b5a19aa3cfcb99059d1d3e11180a9107a1b2415e801f0e9e189c315804105961e7c1ae87f50466196415a87ba8f3f088c054883d0f961b2415e874f0c4e18ac02082cb003e0dc43f9913d0f76142c53e8a4b14fe14f43cf8a7b0b2e2a123f9d373107a1fca0eec28903b91fce16586c913a2357472589f121520e5412a90d28e9f02a4111883d0d920af400f87f305961d3c1ae8233046a07c40e7948e8e9f088c3f982cb007602a441e86c9057a007c3e5837126e6304c89e93f51aba392c117828927361d3a609c2230fe602a441e86c9057a007c9b982cb0d9227446ae8e4b0ba627c608c80311afa037a4e8c03b007e0ac496d8395071a515411747f38152088c41e86c9057a1fcc0208529169d271e6be838c8fe74e8c054479f85ae27c45198a3d013e112420b902e817b2d7405e8177030a42a21b8c0a9044620f435d87cb13a2189c3158371138e01043cf87f3227a0aa41578c470f6a1cf499647f39826046404787490fe600c42978c95188d304e1c7839523d60a94623479f8c561aec41e83630cb21e7c89e89f385521eea4e3c3710152274431586270f96088c35d883d19ca304c020879f227a0aa462387b50e9204642eb9553096e00347a3479fa6e61e7c08c8b8d256a4aea3cfc39504a2175caa98f4686e302a44e8862b0c4e088c35d883d057a007c02082cb188e0dc408c8497044602a49b987cb13a218ac313883d0d760af400f89c7008234fc1658c4706e204642ff8dbf1ace44f49fa8d5d046608bc3818339035e27cc2eb84950f3d359e11180a926e61f2c4e885ff107a1aec15e801f138e18ac31380411a7e36fc1658c4706e204646b387030bae0e5424a9553055a1a9c11981af067227cc3cfca7d0f82390416b89f1146e1e7c51f4e4194a2293452c904d0eca1b9c43e894a9b7f2ad45628a61148e345c50649f3951a29f44f98dbf146e4f2c4fe4dbf93ee345c5184d67907a357415883949a7f1c9c87f4b9984f23a9a5a7c6712042174a4e8c9d10445)) (q (ReplayFast.packedGroup 6 0x2c0c6ee87db138627245f688f316d22a340d18a33145e28dc51f92f90dbe3a8a0d1cb0311b22fb45318ea303462e6a0bfc7c71ac202b4a13807703be24dc2b78061151a1f3c5818ddd0fb6270c5f688d92baa05fc17a41df8f8e358403b84ed0ba6174408c81df20ae5594a4387491643072c35241df89da17442e981190f8e358403b8b490f8e3584056942709da174441585d3023e04645ae836b00ee12549d387cf03be0f0c02084a309ea2c84018819304c635b416688210f7535b658187db13922da44e1887d17da309c78f8223151a57a429d91e319a61c2c5c286ed027a4e620efc7c709da17442e9811f02322d7403b856f0ace3bac07680eb0082128c27a8b210062092c902838d03be526a6b0c7cd283533ce5f9803110160a1c3524c5b87122dfc4054bdf872e53da415c7cd10561f1c03b80ad09da174401f8dd30076174ca1381db0efa00fc1ee811901720e346be83c10f420b247e4482b8f9a1f1c27685d1007e374c8aa44ed8f8e2a2c62d87c700ee13b405686390c5220ac49b96ab27d610a4218863f0c7a0104314863d0a662f7c38187490d42045c0078d61151a0ffc3ed83391dbe07c4165822c97bf1df440f87b2926f15bc2b396270b6e021c5a4482b89da316c05687c70c7218a42ff893708125aac415856b0b6e2f7c542948b150d2f7e78f8ae70fae27244e0922d16d231e40d795851f6d24dea13882b926e2a32276c7c71516316c3e3807709da209c40f8c5b0c5218f464d87b30e9204648548cf289db316c31e86290f8e01dc40f88271bde20ac3e780ad0c7217fc2dd8bdf081213b41658b5297bf1f3c62d87c700ee02b431c86290c7e18f4a13856f0ace16dc076808701d62f7c54644ed8fae27244e08c7916d2270c6138f1f04463edc2768d6d1d81487e8ae8a84a41b325400750a9823205248828b529f6f3c7c5618aa115de2b9c52f84491bfe31ac820943f18792f7e52590a9006242a42998b030fb627245b48f1f17be3edc902c2cd046a0a243db50a996061f6c4e48b691e3e00bc3d08c9526723ede1118d6d0e163eda6b6cabd15365a6c5114c9580820944a0c4c5b8c7218a48548d6d0812325462d51a386b64d4a6b6c7c70c7218a4854915515da2bcc57c87071ad94556a1390fb8f9e43e65819536a15342a4869c81f27d142467029090a1531f1c31c862928362bb45798ae50e0a35b654f8ac115da2b6c6b68af2a0ff3c7c3eb89c31392309c5b4869115c62d04570502f9dbe2262815c5d1007e00ec6e981da911b2b9457c8a2714ea29744468a42989f313c5364ff18e0a458a7f5d21f0acd3f2629987b69f6f2a2c5428a87146243ec50a4ea79d4e480a785d0b526393af631e877f12013a9ea51818c858f092416382b89d274a0c2b64e85a0ae175a735d0e51461392e20f800e8e03415c3804e418b46304e5448c13150d38c64fb8a7f14f628545be8a4a9c53430c2b34dbfa38a0e426c9c1f91012430c8e2856e99e75a8c2b74c9595122a1c3838c1395063c2c53f4c0b96fa11243df88cc96fb11240f38341013e4a8c66e4a1194e63b5452d49f396f248524f8d2eb0729274651e89c79576295c73c8a0292872b145238a611cf2283246bc24f0e5a1bea334d2270cd1235654e875715351fce7db8ae88f4300b4742474f84960e4a334cfbd1535198e01f803d275a17421c3ca3d05ae295a1b8c42d270102f63e380bc844f112488f40f7907a1b2415e40bd8f92015a049d4a1071a0e54141945c80af02a43ea8057015203dc2d48093107a1b1c29887cb044e02f493b86271421089e1c3862b02ce19ca05ec0bd015203dc2d480930d8e20f43fa93730a62198c46b86270c5647f41b886c7044e01043dd87bd0562271a331c83d11ae189c31592050e92046479c85b9828e0e3a05ec0a901ee024c363883d0f9614c405e88d70c560e1e89e89f307d902f605480f70b52024c363883d0fea14c433188d70c4e47f405e837186c603bc79c40bd8d8e089c02087790f75024e0548093017a379c41c81ab875e202205ec0930f960e1c0d580f701522e8c1b88ff1017a47ac3a6940b04fe48a205ec0f7012602f43e5838703560dc454784d51cd617421b8c6c10cd106ae05490af0b720dc43a791eb0ea200ac0d589f08e9f12aca6d913d07da0abc38045b9a6120dc4399932d04aa1bd4a6d83ec870f02f4049838718260ebc6f343878f9602f404980a901ee16a43608ba3070e1e0c334874f0a5610b4249801d0b722a3a3a7d1eb264a1d32334c6a50d4607340ea842d1b2116e636080a9261e0d7c016802f085a3aac16a8b490d4607ec2e887030bfe43e415c82371f66204c1eac9e510fa48cc5434387a61209c21b8d4c12b620fb4315939a817b024c05480f7017a2a3c8258f3e8367129c26e40bd8b521b341ae87f510722a32049c36b01ee02a405e87cb01260dc40d983d5107220244029381070e2df21b8c37101271f2c05e83c3015203dc2d486c11746024c5468a8f0b724ff44f28a8927462fb41f6803f055e3f243fe83972452250c00694dd08ba44140e58119006214ac21684888b730f0c4e894c10e06436c08c9105072e16e232fc1e711bd024e05480f70d821f2c05e81b327460fb405f82af18160484914809300bd16e69f787fc836716a400d8361213e0fb401f85b8817b06cc05e83718152) (ReplayFast.packedGroup 6 0x8d40f08bab13dd15a608e8043001618f422f856f2c4e12dc25d84d50ad23c7c3e785511bba53543eb94a913862fb449d83f50836243c48986df2a7a53dc62785f510e60e7c1d18a2e8dbf26e457393d3148915a66fb880a8a27085431f851308124fac74f91ab1c0a202c28acf1f2951144e08e82150ade46d4b1381491c0a125440594d51e3e355a286c6d123b50ffe016842b2369085631f863d008208541ee85bb0fae077e0ef89c280fb01f41e2c5a50ad10856b3d87471c0a08540fcc81f03f1087e3aa8b410f2a09b499342158c7e18f408e8215043e12dc9c092152419087e21584d51d96175a10ac00b084246d208ec7c7023a2a2a0bfd0db2cad04761ff817f0ba62c8c91d85d1095604743ba86230a1a1454393966c823b05fc1ff82152476174c289821f078a024408e83c502fe0ffc2e884ab24762c8c2e981db10521e0436f4829aada05fa36fd66d21b61a8408b83da878b05fc1ff85d109564e6c13887331051087e289817f07fe085491d85d3078a024410f811d8af6047439986de843f05fc591968b042a0ffc2e883c50ba63dac0bf8b23095648ec54687d713862fb410f966c8a2705fc10a8b2307fe174425585352476174c289803b029a4a842bd811d02c6323c131800f0cda064c12685a10fae27244e08b69165e212417481c90f9e20740d6949b272a1bec0f082010e062a1433b8d0d22fe30f40df84f1116237543af82a3142121261ff821502fe2c8c2e884ab0a6a174c28981630cda1684af590528a270ffc1e28514842b0ffc0bf87c7042a1dd403b86230a261c9c4998f4f1ce6331c5e24623a47617442e984ab022639b4ad04513842a144c1ff8515abd6076a289c17f07fe1dd4286c8d72735139e0ea8f90878b05fc10bc49f1d7a4b0a10ac7cd12021f1c0bf83ff042a02445b38de3109201043e7814d101e085c53d436d813e0d147ca9292842f1b642dd82171a8e1a243eb89c91246270c5f6836d078a2afc56c8a73288a139c83584670c9a144c3ff87fb073e472a1e2c7d71392248c4e08b2f135e270c5f6850d0a2a146483784670892111c6ea875f078a1e4c5e68703210d145616f87d713862fb483289c9124623cc55c958d09ce139428a862312ce25b44b28b43110a46bc1d08131078a0df2286ca6d1b4e29a210bc7d71392248c4e08c7916d2270c43d8abf15b229cca228ae314b630f433b82df042e079c0f5893b0a1a42c4673918090f71f5c4e48923135e270c5f685511ada327c28c906f1ac22aec38a879310da21ea64fd06515722b542248715193e4c8c3fe83a112c135b63eb89c9124635b2424c7c702fe0ffc480821501223ec43eb89c91246351c4244fb191c657aca13421592022d9c0bf83ff27360eac017821507be3af4020470d8a32546c7ec867717623e3435882930e193a8e95287030df248ec2e984ab2b41378e591817e92031f3453d83ff120205fc7d887d713922da44e18bed1f6e1d4c0488de314c63a8c381923b0ba2174c2558113023a00c40078b21150a367c86e4de39202378c5464fb796ce05fcac08fb19202378c3e3884716ce0ffc3e7882d26520f926f1c3ff012205fc70085d3247617446f184ab1e63044c592881d2b4124060bf89010efe4ac2480c7c702fe0ffc9cd8ee9108e20b44808b769dd31cdca184b678f8e05fc3c083ff0076127c04887cd1dd2378c3e7828f108e29ec41694c10e063cc45b38a890fae27244d789c317da48f45318a8314fe41bc3068dd496cf1f5c4e08c7913922da449189c317da35b45418a7f1512292c8398dff20de1d745b34f3182fe00ec1ff849f0122378c5464ee98f8e1f5c4e18bed07fe05fc24f80910f0200ec6f18847105a530417ac70305ea2a326f1c1db2bd610c46f18f3a9d831a048f44d6d94da29a45398d61889214642338d478812509a1ffc7c707fe2a2a37ed057086a1bf426b8d4698db1c0c4b5c7d709db270c613921e87ff0ffc20486390bfe29ec53f84e708b71f3c52543ff82fe18f431484ed0f8e02b431c863f284e44ec3eb845b12d62a341ff8703299e31b40074d47854a1eda636cfeb0add13b63e38a8b0c5218e43e38c6d09da509a636cc6d0c7218a4276ca7b0bfe10243e784ec98db1f1c31c862918da16dc2b34c6d82fe18e431e863f18da068c0cf84ab2d161f5c22d896b0ade2a3403e808707fe00c4381961e98db05fc40f93e9100a202459281430292329c2eb44ed8fae2724491836d14fe139e3eb89c118f227245b48923089237fc8208caf08ce41c402880a30f7e139c801436dac42296a0d1c49f16a505fe3e687c7151613b40bf85d1092a3dac1b6809118da5294a0d88351ac214bc2948dd31b7a421401887531c761f3c78f94d11386272443e8b691e62351c5c281a298db0db4276817f0ba2174ca0d88351ac214a46e990850efa31b433785a120a10db6276817f1ada43eca5287cf06d935b62e9811f0ba220d46b0852f0a5212dc9d683dd1f61358641a85d324da19c42d0902082ff05fc49bc7c7151520ae16681cf04691b7e590800e82f72c0c0bd41df9e3e3ba20d1cabd1536367c570417f8f9a077c3e38d6100ee20ac27685d30ba205fcb5590572bb6374c269803d09ea15ac2db81a31c76468c01882cf022e1edc35083da83471f1c0ef817f09da174482b8d61015a01dc2e980ff0f9e))) (q (q (ReplayFast.packedGroup 6 0x143451e490f9dba27245b489c3184e3b6c6ee86772d6a1a5444c92f1073a494a480cfa70e06457451e8a6f1d462b9a446c5f10f8e04740bf842f0842102400c92b1001e01049c58781111a1bea2f8c11d02fe211c2158421003238042e98f310be122c63eb89c311b2373c54281bb142917c642385d302fe0474215842f081200643e388b1028617c2458c0311dd2048a446c70312d621ee5218a7515ca2be4589915c90d71c548d948478f8e047400c817f0c7e18f4b4588468be32a1440587030be1211e210842f08122a2c0078c6d2c6117c68d98a8a86db377457a8add15ce29dc5618a0b148a297c1b68f8d069617c2414cac31416291452f834b1755209e4468af28a1b29bc573839d2cc905fe0bf8019023a1f1c591923b0ba2174c25592e70a1a4f9c6de841f207a00c436d91e1001e0724126809108ba1f3c7c8949b035a12340f0821d23ce4e5c3a996408db700ec24f81228a1b05fc16944e795aa29bc5018a571576068e1b6906e82ff068c31c8019023a05fc9f38dbd083e15bcb1384b309564b9c36d803109ce18fc31e8019023a1f1c2868041001e092465843ff878e0db210ac02d005626f43a884b32cbd05fe5a981a30ade589c00c84ab09660ffc31f863d023a1f1c3c087cf042a209c040817f0061209e00796310e061d1c5458edb1dea2a323a3c6c5272108563e78639034615bc030811d0ace16942ff87c7042910ee6ee8b031462298c9118a8c8347068c00c43ff8c72006408e87c70ace15bc2d281a32c4e12ac1ff8dbd164a078a1ffc3ff1cf6052481443ff80c217fc14ec7cf042b2a2c3eb89c118f22cbc4e188d916062a145318a312332292c53f89f71d8e113473c8d27089627149f94019823a0064314859d0ba641d47b585d10e8e08546e9805d007a149427e866d092204fc0c580e30ad5085600c81f9a642047200cc7c71516047414e842f03f200641ff842b042a102478f94d50ba212543eb89c3184e21f4ae54215ad56085214ec7c7053a00640fc81db173e10ea2b4caef1d422bd214ec11d07fe0a44174801903f21f1c0ed85d1083e40ac0a684950f9e452478f93950fbe270c43e8a85150e15a44138d0d0dda06bc11b829d0402526c9bb92ff218d0a76376829d032e099c0df87671baa22c2413c9c310fa2a1454386790dcd0ffe3e38a8b023a0ffc21784090f8e1f3c4bf8697950a2a248e48a8688774f8c34b43ff83f20b4e08e8219aa5a414a00cc1f900320ffc08e842f16ba17442e9856f023e086401783ab01a210ec5e1421995fe1354a4780df839a1aa200cc93707fe07e400c80df0e8e047421591eb2aca521c375824b03920a348f6821905a5037e1ff811d003210ac8f5840903f24a7ca43870305121f3c58284ed0fbd03461ee80de803300643a387c703f20ffc08e82910ba2174c20f92e7023e034401783ab0dd64eb400784b70496072427e91ed051a143410cc2192cb91bae05c914a81a3174c08f85d125ce15bc08e903d05221f1c57f84a32a3e1434a47804103e2071405c81ac80331f1c0fc83ff023a0a4478f82e906d6117c2e983af253e40f42b787cf0ba2047c9ca8703221609fc1448061092a1f7c131838d26ee270c4e489cb07ba080443e889b275a2a145438e4b1a1a064c0df88b1116e2314435801914961bac55f80d1140d1bae3aa886d047e1baa1ffc1f9023a0ffc2178826887700fc08e842f163a4ef40e5824b0d8a526a1ffc1f9023a1f1c21d8aed15e62b9433c870507fe2be43aa85d10ba62d7424a8119170a26544be92832369209e2e98b5d023246d21ffc7c715ca290c5768af30e0a19e408e85d31d9617445ae83ff023210246e98c5b2702137c3e687cf071a2b0452e908907860b5c348875512f231d4597844b1b291a5e423882c887707e42e981190ba22d7408e91b508125594a438dd3049600fc3e7843b29aa1a5cb2e81e120fd1a5ea6a8f1f1dba526c4e181af184e1a5c542443b823a2d742e98119236a3c7c3e7840907fe4e04581880b0fb21c0c21d41f9926e04740fc842f200a15bc2d28827105221ecb1384950f9e4e545448a8d0fbe2a1c33f87071a0121ee0fc88271052047480285a5085e107c6de856f0c7e18f402083dd10f6173c1c78395060a2dfc354487b8f9e2a1ca6889c317da2a3454483dd1c9e0e5c64a838d001e08dc794843d27e120a608e842f2291209e0fc811d085e15bc80285a51dd6175c24a88271051212657a8a41073a29ca1b7c36f16b120a65468a89150e1c1c3eb867f1a01209e86981f881a3027c068451398a2144a10ac1e3042a1d2a0fcc1f9126d20967fb8b8f1efd07e641381f88dbf47ac64a45138ace15bc2d28eeb1b7d07e631f863d0082047428981f9083e020c78f840908564fac08b8031042a53543eb843b9386309ca75421583c6431c9aa41f98f9e08540fc87c729aa18e408e85130c7e1b7c20484212d564fac00791ab061a3c7c18481af038a0ce468687db2a262aec52b843b14411b7e0fc94d5042a15bcb13849521ee1f5a0fcc1f90a251b6e2028eae8ad31c1454444c589961314328451595de19e45734513842a047428993630ad2102421596ab27d615ac08b847f090200c428a86390f8e1f3ca68939506ce50244e189c12a26309c597941f150a4574381920f101620141cb8283050e09f441286db0572) (ReplayFast.packedGroup 6 0x852090c0831b7a01f42e887c7003201dc5a4807d01060dac08e8dbd083e4f9c2e8849505d21f1c00c8077015a3c7c09085270cc6128c27e800f091a00c48f581930392092c00e82632c9a0b3414682010672068e3818a8b0fb6270c613887d151a2a1c5428c8d0dda1da411f92272a222322090c5d3023e2dd42e9811f023a40f420f93e70ba2006402086eb024247ac00e852d2a3e1232090c0b90dd60b2ca1192ff23d5020e09087cf0f8e0474041842f0812006405681f88243047404181212d564a72090c08300fa006409095db0efa1dec878412180fa1f3c1b5811d010610bc20487c7003202b403b85d10ba6374c27e85270f9a048477581a307862a2ca6889c31382309c59789d128f256da0d1d4872aca092c00c811d071a0a2c14181c282431694248801b28b22a2c58187d91386309cb1f408385a601f608e8019010618f431f804100fa1df47be812108564fac90a94b5022e00c416482171d91048600c863d0c7e020c020811d00fa10ac9f5811700620b240908f7d0efa52d423c847f103e1eea03ec083083e020c03e863d0c7e010400c811d0d7a1df40058009024215bc04096270e9212dc355802f0a5a4ea40eb407d8106107c31e80830c7e010409087c70c720474041807d003202b4128856e8243002c00c80ad024248541ee838f0f4212da041c1a3010618f431f811d0856108400786df2d561f1c9f593e70f9e46ac1b683da834718fc31e8041010636f400c811d03461d246d141a3810615bc08e82910c721f1c00c80ad0b76068c128d627043b12543e78215950a2a2ca689395138627045f6887d165e2a1c5468a630e1619e466986ed149629fc4fb837306dd068e1ee8f1f0f9e2a2c7cc94d0810718fc31e80410106047400c842f08121f1c05681a30f9e07e65458a8d29a2270c61381f1a8f22a120e1cec90ad5068e04193eb023a10840078f7d0b4a52d408e85a500321df431f863d0c7202b43e383dd192a04641288d7d07824384049805d059207dc0f887b706ca11f4901408396a618f400c811d01061af48028c490d4e454c9de85a50e061d242b78eeb0bae12dc00681d70c7a15bc77585d7096e00343e38019015a42a412f81c31516068c54641c38efa0f8404641a396063bd20bfc35700364d42041c6390bfe04743e38567236a15bc2d28061238a0504041829c811b0b2c19a40838bae125408e85670b4a00643e380ad07ba144c61c82371e3e2a2ca6889c310fa2a145468a870e161bb200cc0830c5204742e9859d0032016c2b540198032020c31485d109561f1c08e90751ed6174c91d8b230b3a05fca529321081202340b187cf0cde2074ad08703151613b4a68408d811a01020bfc019010618a42e9811d20ea3dac591923b011a16740bf84090082003c0b1866d08fa020c3148f6b00322c8c950811d0b3a174c0b183bb0cda142c3e39075038605ac2bd85d1095648ec9a487cf00c23bac6ee8b0301f61f641b289c31392309c5f688d9135e24043a986f129660aec3cb88492ccd05fe0fc8082811b00ec3c082150db5020e08e817f085e10ac046821d0032020c0d18537042e1d420d1c00912ee068a10ec7c7023a05fc2178083011a10ac210801907fe08743a984e7001e21e43e7824d039206b4a4d81e125565902273c17f011a020c1ff9573003108760bf808d01060ffc00c811d084210ac74180412542003c43c87cd012200ac12681c916960c1c18681ad2936159410e8f0a87ff006408e842108560ffc741842f0076127c3c0800f2c621d4414483db0ba50ffe08e87c703c6431c9f38b25001e022c3e7830d06db0c240e283688107023408e817f0856006431c863d0c7e211c04180410f021f3c9b18eb100be173c08b80311da6085e14582891ab1068e041811d03c6431c9b1818f24ea2c92046c7cd042e068c00c957303461e8c04642178f8e05fc204811d085e17c40d18019011a085c0e1842b0f9e37741b687d7138627045f68b2f18f2139c29b870323660ffa29bd1330ba50db608e817f085e006421585f10f8e00fc29b82170b4a0db454245f18346023408e817f085600642e98117164a44ca1b6c409038610243eb89c3184e19dc6a5836d0a1b006c8fe436da36648b4286925303761c5452041a382fe102408e842f003218f431f8041093e068c3e3836d03850ffe5718ad5147a280c5738abb14ae271c1ff906e8a1b28a438a8a2489cf29cc53b886b14dd0db6544896b150a1c5454641a3803218f4046863f0082127c004817f023a1f1c9b187cf151637742178409160653444b589c30e062364405805d072e068c51884811c7d068e1b38a8b0fee2c0c4b5870310160e5c9ab82a7146222c481b408d8032211c74187c7023a05fc21788470856108420480190be22234950800f0f9e21e401581c306da02343e681a286db006408e817f0842223400787cf0be24a8442387c70f9a14320e1caf315ca2be438a887a834710ac43c82630122053421784090fae270c4e489c1184e2fb446c89af16d22cbc63c89010ea6139c0f0836d0346070c240856a83473774762934f25e63a2c0f38a1b13de068c51241c38386209a273cddd22fe20a42738ae2904f0d9c118450d812210bc21584090b4a234c78580310036209c76e89c3184e2fb448087530a1a018494e450d9dba270c46c8ddd121e)) (q (ReplayFast.packedGroup 6 0x63e29e87d7138231e44e48b690cfe2ea43aa91c11ab6308c0c7433590fa2fb456e8ad90f0e2b5c747833524660e5c11b838c831f14f43eb89c118f2270c4e48b69135e09440c7857e866b2b7456c87870ff90cce147811d06662bbc575911515c10cce3eb89c317da0ccc57a8fcf15c50cce3eb89c313922da45f687551682485c0df8ae6823b047456c42f5971a074401842d3863e1ad2148c60d222d097e5568aaf0fae1c1c3aa89c313922fb443e89af16d23614aae8ea10f2a1e4c61185f30bea09bc270886e844b270c4e08bed11ea14544d941a3803215cc0bd814b0a7a068c04888ad044a097c5318a870fae19fc4e1893b05be116a112c17b044a2a2400c8573029614f40d188ad02f608943eb89c118f2270c59789c916d2248c048828f007e0a443e78a6315062a1433b8da5175229ec07882c994960b7c29e8a311606477c58b93f3226d0a465438573003222b43eb89c916d20a3c1488a8283671f5c0d989c0834705ec112814b0a7a0a3c2dd849f15062a2c5448a87053a1f5c33f875523821a244e489c1135e2da463c8ba91ab6308c0d182bb84a23e9214ec11d150e1f5c4e48b6905231d545a08a85037f1f5c4e489af13862f3c61392890e0a335c0ca8795040609b4160884f11a2221c45981be823b1f5c4e08c7913922da44e1887d184e3c7c56a8ad720fa047212fc03b007e1e043978e732cae4f045e240f18032174497383bd096612ac22e90c7043a12242d980eb01e20c22128c60d110a2c5c48a8f3d24ae1934a8d8f70844b20c4700421da5ce4f620bdc17b16a5085e2f789c31382272c60d8bcf18f225d46e18d0f204e3e94328865309c6085a10aca7714be0b7c3eb81db8a7a270c4e0893b18f21a0c8138d811f4905ee0a587cf003217fc0bd849f0c7222b43eb89c118f20a3c53181db14fe292c29e8fa505be02840518d992191076e00c85ff0c7205ec24f88ad043a1f5a0c7cbed0a7a063c90b867f0f9e076c52f41c39e3a29ca0bdc019017a18e453f8639003205ec45685ff038629f43eb89c31382272c60d821d18f225d47d28a87089a2f3c147867f150608542f786531b86343c10bc151018a363210ac7cf1365077e2f78332838718e400c817b115a070c9eb87cf16061f6c5438019038605ec9eb8a7d0a7a270433f81b3844a298a0bdca8b0c7229fc0e1937902f601dc2dd81b3042a1f5c1ee81de842b18fc31e91531c761b7c6c841b384a200642ff81c30f1a29f40bd845f051e270c4e089cb179e31e44ba90271f4a2a0c0d985ef22f2194432984c509c614740a88b268367070c9bc8a8c82f718e453f80190bfe18e40bd88ad14fa14f43eb89c118f251220bdca8b0c7229fc0a5817b07ba0dac00c81c327ae0ba431c80770c7e18f42ff853d042e097c3ed83391d560854628838d001e47ac64d873b084e06ca10ac3dd055a0a943e794d11792085212fc53d138627044e58c1b179e2fb463c897500fa58542f791791b861ffc3fd84c526c1085e3eb89c313822fb463c8d8300fa58547e78e5a82f718e400c85ff02f622b453e8217151a4b5c53f9417170617bc29e84490cfe3bc4698421782f6070c03b877d0c7a20c46f782cb0f9e423410b417b951618e453f817b04a31f6c3e78b0282f7070c0bd801926f217fc31c8a7d00ee270c4e08c7900fa18e42ff853d188658520bdca8b0032070c9bc85ff0c7229f43e7817b1606505ca6495dc843b270463c902714fd085e00c8a7d0c7237745438a8529da19e40704215804216c4901818d027e16e20e1c019017a070a0fcd5dd1b0a2b0a0edcba9137e2d020e1ca8b15122a1c31c8a7f0bfe052c3eb89c118f227245b490271f4a068e5a0844d08962dbc22d418fad2a11342258b6f0f9e29520a5c01914f9047629e8ccd0822335c7478ba91e123fc4594851a815b2024848880481072a945578e89152101f65548a97209a2ae200cc11d003201f43148835239d01f603e8b23015a020c00c87750c460102056c937023a02b400c80830ba601f491d87750f9e127c21784090076540ca4181c30ad653440c789c3022e309c0078a85299e1c0c8ae40ad80fa127c01d81db010718fc31e804100fa020c3e3811d003201dca418775015a4f9c40f87cf0296022c6de856b08f21ecc6f4870306d20c24546839715163b144ea418f9cda00c41648ec88107020c5a9414b9cda00c416487b482431e9c15286fa810724dc31f811d003201f409084210386063c056808303461f3c0a541a3823a006403e94830345070e9b188d322de003a0d1ce6d2aa9052e1dd87d713862fb446c843b00c2052c2e782f52ce1048e08b8ff4824301f409080830c7217fc3e3801900ee3d3c2b7806105390486a96811c810718fc31e913b00fb020c03e87c7023a006403b85d10ba64f9c09081a32d5615ac24096ab1ba600f408e842b085e00643e387cf02460da418489b12355048e6e9803f007a048c08b9505038a0f6a091c0310246073c16680092425068e3e38083023a01f42e881211ba6006429380ad085e576c215849505d201dc1b59565290e1f3c8f58f1f03260724131830726ee0ce410082cd03461eda090c083023a4f9c03e85d30ba21f1c00c8077015a36f481e81210efa1dec8f08b4904390486041811d207a36f403e85d1092a4f9c3e3801900ee02b409087cf1692) (ReplayFast.packedGroup 6 0x1f3c008883500ee2a2400c801110664ac43e68067951a292c53f8a6314fa14f416f87d7138627044e68bed12762cbc63c906502aa089434086831096028489280672342024a03bc0771515024e35793f3065501de3e68a8714fe01dc00c87cf14fa14f45318a4b05be46f203bc7cd150e0814068829d012601dc5444093812607e40204077802218a403b85290ef61ecc3dd82850ce217442e9813f1d190a763e7836b00321c1c53e8a7f149614f43aa87d713862fb443e89b51b0a393c112923305ae04f4134911281a32a1c0088835040a0344544425f942a0d344fb42258e36447210ec755214d07e600886292895024e3e787cd1516024c00c81f881a3324438380110c5221f410e4093840a0044314809307ba20b43be82b1071a0e5c0688aed15e61c1c72789db132e0876a388ea081a3024c10280110c520f7441682b1072a0e340a183970efa1fdc3eb89c317da1ff438194d51f72034495a81cd291d081654681ffa1260042049ca8b012600444198835151a2a2454387070cfe32440088bfd092a5af2049c7cf1516006404981f994fe29f4525853d150e1f5c4e180b9936a0b7c5314093903a07e41ee80110c5220cc5ae883501260ab41c680b91f720a2c7f1874c817300443148bf701a25242049c3dd002218a44198b5d007e07fc0689491001e02e40e6809281a30a1c06841f983f2004441a88330c522d74a6a87d713862fb45428f1f07ba34340d781ff055a2f7c1c641ff87ba0044314803b007e4d9c007949101a2091c73b41f9802220cc546418f8d7a14ca008c019017a1f3400c81f9002222b20bdc10b032e0e020aad065137646ba008c155003200440fc817b14fe29f40488a8d068a2a0a0aac7cf003207e4078414b8ebe10ea078ca7f14fa14f45258a8501c3298c16f8efc80230384008817b1d05004653f87cf01c205ec0fc80910022081479d8ddd160606bc3ed89c311b240a41cb8ff28023038447f801103f2052c3a98a4b0fae270c5e7853d138231e44e48b69135e2734541829114c60b7c5448a8502aa31c4611917f03da2dbc33b8eef162e3f6c0334011949600640fc80e102f623fc2e8818f0966024422e8a7d123a1f5c4e189c913822cbc63c8923077a4b9c541815515122a145318da505be29ec24680f1043a004458182c9146239845bd41f981c2063c0bd944b2ae5069e0d381fe837f0cfc23e411d82160e02070ca8b0f9e006408e81bf151201dc0fc8a8714fe29f429e8225151a19fc5418a4b14c617bc1b982df0e0603843698559086e1024128c1d30d5507e653f8a4b023a06fc544807702960ccc1b58a83151a2a1c33f85ef03f22c0c9ca91a3086d07e63ed80e113860b5c5e78bed0ffe1fec884836c837f006408e87d713862fb40df81f9157906fe00c811d0f1a16ec1288a87037e2a0a128caa904be2aca0dfc7d713862fb490b81bf14bd04763e7811c843f09ec12d411d823a2a2a0e1c1d306b60c1a08eca8714fe047410f814b04a219fc00c87db1386070c9eb8ddd1a11087e08e821f26f2296a10fc11d043e094658193d71511087e0a58a830fb627245b48a930a7a1f6c4e08c79052227245b4867f28da0b8c17090c905a6160208ec11d150d055622683fe823b006408e8a7f14fa1f5c4e18155149606fe3eb89c9135e1d5429e867f138231e45b48ba918462d048e089c3052207b45b78b171f4a22cc12887052512477c10f41558cfe0f8208eca7f053a0ebc00c811d0d122c1c3ef89c3139227044e589af16d231e444d8a7d0a7a0aec29e83af0f1a295474783e72d2a19fc6118ba922be074c58d9151060e01841ad8155140104763c680190b7629f43eb811d13922da45258a850eaa2d040f681be853b2c0c3ed89c9138226bc5b48c79053a1a240a5853d08fe0aee52591c10eaa19fc6118b41175207b45b782ba88ff295451d867f08fb0b5c684429d80322c0c3ed89c916d216ec53e829d14962a143aa843b83da45fa08ec11d1551107e0d78fb887ff182481343e1957229b47b38a5487b7105c649418f803202f40c74373951a292c16f8be8843b0ef4973821d263e122219ad07d1509076e3e68a7e831f1f340c78a7e83470e5c44c418f951600640d1817b031e024419a8a7d0a7a076c3e78a8d1506298c3eb89c3179e08548bc87272489085654392cd1495076e2dd801902f6068c0c78a7d066a02443e7821503b62b641a2cc431921076e147880f0fae270c621853d0fae270463c89c3165e27245b489af17da29b452a906505be076c49d86810d060f6c1b98343067e0d1450f8a3b234628021edc75d09ca11348d087970d6e02840f38e7e86e70b7c6ca83c72499085629e86890ae60a3c57a8add14be1f5c4e489c1135e31e414882150c122c5c4d986090d021a0c42680a128724494356825086df29b456b92cd14a90cd60c781a302961f3c546853d0fae270c19a85ef150a298c52582df0d15089611287d6866b29b456a8a550cee23c20c7c1a302f6127c0a5818f00ee0cd401f85d30ba204646e98b48866b127c199ca870fae270c5f68a8326762a320c7c5bb0032068c24f83dd02960ccc344828f0fae270c5e78bed066a063c5c18aef15d61fec3ff82170e361c74884860d0c122d120c7c7d713862fb45e7853d06d6063c57a95af136a1ffc68787fb22120bc41b6c71126c1)))) (q (q (q (ReplayFast.packedGroup 6 0x29e41ce82d905f201842b78409209d273635186a51e1e256c4e3cf4d0a021bea47bc14317791a3e99b820c8b3732d44e188d9179e01bc1a587190d1e324c47b87c30b351a3e037834b23321a3c15d82ff027a43a24abc75d12ae1e4a4e2ca0714b62afc04f88b2855b00f415649bf87b2298a4dec6fb0a021bfa4ddc57d0b02180474349b987ae451222ec5af00361b34a4f8e2f00164b8401e845d2639080e4388719040526ce89c838e93633cbc8dc49a19fba46e20b6c393071a05b41f64997984e2f3c903498f8a7e2a024bbc6051ad125be2cf93b90ad63ff4b0c496d9c6e14524b5c257072525963b883cb102925163408f5882cb059433649378d4a1a8c0ea8bf89267022c2b541d98512076248ec7fb15f9243e00c9436921b044c2eb459b827a166a482cab10bca2b3a480d019120a2c5a47ec011156d23d6045803091e3333454248d38c0a397c43d8f4a8eab16ac00d875491a341ec7fd48b3a2fa2e9c8c147bb9b822dac3dd48b1951e22360088a80910f21347e983f10abd21ee40982a3102d21ae3628c48905f29848dc8a508fe32d1c52547efa4722aba23cc4db0acd0f566b79532855b00fc1f6407b835601ec156415394022954715847880f71fbc94f872f075e054c38181ab106e20bc03d808f07260e3c11b83c3151e3ecc1ea88148fdf0ebc3f781aa82a74a7c0d583af10d62fcc3a1808b02a645443f8886f8d4215c2435c2ad035521862b3856b09b62bfa3f7c7e5061101ee1d78809075e0d7c184808521aa02f403d87ef060e06a413d882f0f96218401d825b164a003c018803d106e12a46a64861824a44141f6838e8fdf0ebc3f742ad906e20bc41c83af15062a3c156835f21aa0c2405e8a7d00c22a042ed86050a7e3cbc63b42ad855a218454047efa70a47da156c3af10722a0c4178a8f106e2a243f7929f0e060ab41ae87c902a61cd426d8e410acd0ab61d78839150620bc547883715121fbc94f87030f9229fc305886b055a168c5928c1290d74a7c4178a8f075e15ac2b3808b09b62c940a98daf10d5218641c8a83105e2a3c4fb860510de2184807486f905e2a3c41b892a90c3279c4a680931f591fbe54280bd14fa2a042ed86050a7e218453d886f0ca2142c3f7893d1782242c89147ef8ab615742048061061247743f787f1092521be29f85db12e225bc49c8bc1224521ae1aa8a4a90c3176c6a18c551a41212638a8e2c908f38e455548298bee209e38887fa903f0bec17b813904ee23f2262c4c50ab52006009851e8f770d0c48647b183ce1e9e626876f09de1ada3d1c7c30f7e351440895968f43270459781e7068627245b486b30f820c9c191815d0d021adc82f8c7910be2f9404f80a12192212c82e900c8f0f218466a4781850a0b423bec5cb09861fea3bdcfc30ed3363432947558a621b2c24846af8c261514657844919aa185c357475199aa34ac65a47179b9a1ada375d1830c2a3c5a370c1e706760b5c04f8c0b1a6a4a3a36fc5a90d8e42da36dd22f05163322369c6cd034f169c00d8e3d06c23a9c01e803b23fa1ec496e81a704691abe0508b6f0d6e1ad43af8f788d0b16847fe46639c6a2424115464d984a022c86f464798365342321cab50bde2bf231fc08b23a112668fe8ecf0cd5102e40087d687cb12643b386e687c32fb45e7853f229e1fec2ad82770272133466088570052224448a89a1081618fc03982f107c20f9449d463f8006012492a440b979e14fc2ad84cd1272105c205872307c201cc024804712761b848ba43e1979e156c2668fed07c2212a31ec003008e45d460784eb093918e6305860114c20044529462f8eb6188c30587bf1b3518b630a85451b3518a66fa89848c474864635460d8b3e15aa304cab91586177c55b45f19f5e00441a245e187260e340b6913c8b670f0c1c685b8868b16cc1a28aa48b733cdc53143299daa564419445b3868a384a2bdca8d0ab3179453e45379e6e3b52296c62f0cd514768728a628a2b354c96f838e8a2727644ac8e970bbe15142e385c509f71fec3ff84c3025e4d82276c2d71495139e7428a8089cb4e041c744e39d5a279c69c84e314e6310453744e39e6e2a146d98a88893f1c5c937448183aa00c2223c443088e2c6223fc5e125d111f61f8844e84072e4c3ca928b04da080c852447995b2303456f444d95562b242ed8ad4887739345688add0bb62aca1ffc62d275d0f9687986850e450f8667882db0e460f76343893a877b05cc1a64373956a3ebc2af436d80622fcc705434d8c86004432340178022005a1a2c53f0a7a2ada157c601055d0cce7548ac485a707140f982308593002c06042bb86960b7495f42b1984e489c0da878517da19e46568cd30a760bbc1d2893b10e63d244b042af938627044e58bcf18f225d468f91930ca2102488742ad9b7a022c01690c3218e1fc41844205853a1a8c01f82ab040a1eca14ec6a309f61ef4102c479193507fe41c880482a70c248f6808b267d024e2a289448123383c9e0407782a60544192406780222a3a00ccab5131e2ba2008c019017a2a2c03b80110c523a0c03b809300ce1f3c00886292562024400c8a890eea20b459b80d10af6394461883e50ba60abca6081170e0655c40d687d7035e270c61381f997262a12068c72d1bda1ed2033c077003207fc3e687cf2562019a049c0771646) (ReplayFast.packedGroup 6 0x4408b91e700be0cc43e944838e4e2a241c88a8b0e5e041486d806710b62a343ad81290e061ff42638a670fae08944e489c11abe26bc5e087930f2a120c40a44c78e061fec3ad906514a6131c8b14a538eb604a43818b430fae27244e089af17821e4c8408a3d90263eac40a446394ce2abc55a8463149e0b7c9b5425384a6264c1c880110e5e1c9c08287030fa607dc0d681cd2a9a2ccca5b49938722004486d87310e5e1c9c312969d0ba604fc41f91d68de3071cb35440b896610a40cf4391a1b6102c1c880bd01161832205c7330e622bfc30680bc8723436c2e985ff0c4a1f2c05e951d0c1a018408280110e5e1c9c3818a8f146258bc2dc86e113ce147447395b6820b1ccc86d8119147a041405e8a532a3a18344b78081238a25aa082d3f90bfe28f486d811900220e44312862b0c4e010412a85d709661bc488288c3137250041cb8c3108162bec5238ac52a4229844c9800f00be025405f810521062ad24c9d367035e4692205d3f921b604642eb872f0bfe2c4c54643918e4e4fe42ff8703156e294c1c88af315b62ac467089d3178200446068afa8723294c55b80110e5e4fe42ff90db0e062c741c88d5d15be190c205439182320e5c1c881750fda44140204391872e264c1c84b1da1b604641e18b1d072e0e3a58ecab70e06440a589c7030dea0e541c983c31acd294e9fc90db0232294a55bc72f1519294e2eb90e30dea0e54a0081750ad6161c1a64a3da1b604643998a530dea176439990db02321cc48f59105130628f40204a53a5f6538251ed16d0e62407a511c53d18112886008910512d652121ffc59507fd154e3df87fb0aa61a42507c5730c9618045079452914f0bec2af9035114d085e4e08217178221ea50dc7dd068627244e087a116d22cbc63c911b19ba028c3df87c11ede3fa450bce6110fd284e09a813d0ca5283e0088acc92ef0224ac248bf8bbe25da3d3c2d70cee0cec6aa420f83ce22fc472898713ca083c89694770f4e0b0a4ffc5a711d215ac0438e588ed3182c49e8bcf12822f0460489711b8637f443d876893e7312c17b49478ace15ac9f5842b15fd0ea64a386c9017a167c41e87f5017a0d841ae83a90c19251e4748843a8664b622b4c01111d22d94a6a8f1f0ad1209642187f48ad32b9c474801115fa15442dd85690f92515a2b4caf507fa2bbc606894713ce27944f48d3910fa26bc4ab85690f26146441246e18dc2292a31cca550c7229421d4c3a9130923a647480bc931f41dc543492d805a38140f148f182920a1c18283b891d323a46eb8839042200445448a87151e2a0c49696ab0ad6376c478492d91d2375c1088011151e20e45418a871512159c8ec88f18b4629fc4068cf891d3084400888e910722a245438a8f15061f2453f8cf913ce34e447885670b4653a2478ca8711d220e454182111512004454787c914fe33e44f3897d08124fac08c88f108622fcc9c148e9817a38a440485a7270227cc6c948dd94620b5c46e42b3856607f246eca151a822a1a444c4951e1d218e4fb8a31068e28523bfca55143e2b5ca0a8ad88e831dfcb4546e191ba28c22bbc11113060e3c0b8858a87f702f45404227a086284a108c7cb0421088e22490cd195d08463e48a7f0e822a0410882230d92482c363802107f61f242bb82270c2a4b62108c21114f90fee1fd919f04461b1c3e486e10cee37743648e308dc3088c36386c9241628f45108a9914ae280c3e486e1157508463e382230d8e29ec3a08a810422218c03d87c90f96292c5478a7f14c60b7c33b86152a01218e9058a84906f2da4a3f42118f96084229bc61514fd084611186c924161fdc5428a15149628c420b81e70676084429b88628fe33c8453f478b8f861efc2a28a95143a27fc5be8a5288c7498c55a42278f92089a108c8e916d2217c4728c270cee285452581e719ba06ec19d821108c62ed2113c2230d8e29ec9058a8514fe292c11186c90e82467c3c584490cee337450e8a0f0a8a089a3c5cf2116d219dc6ee88888e8320dc59c80bc8b2f2024a58856a897f00f401d878a857b288c50b947d1435088e15e8cd1184a20dc40481471ba2470c8ea87290e06482c3e387cb0f9216e41118b390ad6168c2cf856f151e102486884be84471f2c6ee8f1f0f8e16e43e48057125a0d14455893b1112279c4c38b5b151e12fc79c8a7b04461a4c2cb8dfa857b3344394883723aa1f1c8e187cb1bba482c3a088091ba22adc78f87c900ae0d1445589e70b721fc415e898e8fe33344394883723aa1f1c8e187cb1bba482c3a088091ba22adc78f87c900ae0d143e288e1072e29f451887f113ed2ade2b585a30ade1fac2d3801f237e003499c4a2f945e29f24c7c4bf151d24b65628a37154a286c55d8a5122222af2059c0b3001d13ae4c78a7c897f1f1c3e48ed72a52206a102c29d040a1a9211fc4eb047e232c49680390c3612fa537c6bd22a5291651b8ef70c16004452342bd90720af2432c60110c928be2ed8a8093df00347d0436d8d8227bc1b683b713a128960ba834c840b081414082ce942348bc1db8bf31991282e0428353061101fe03f800e93df1d1487a446d8c6611b2240c481060d27461af93a492431c9c795436d8d820db2236c6350081119e5518af70a320ba44e8894d12422834224846d08ce032c20485830bfe414a4e8c92111b6)) (q (ReplayFast.packedGroup 6 0xd8447489ff0ace15aca5a8b2511e20ee402e82831e7608d400d905689f314d401e84f92d6d155e0da855719e123de3658de8917f052459248ad8bf221be036894890b31f6c4e18bed0bee4ec45ee4825a256582a3f2c61122d6194a1f0cbcf07c245323eac2dd00d20bea2abc7bf0f86155a087d0db126d02ce059810f2af5138e2d0856b1ffa0292111c6770445080e40784e2804f009c10145138c16144a37ec7c11edd1b4e33b89568cbb03dc369451d85d240ba1f2c7790df90aae00896a6824f1f5409641218cfe0f9208ac2ab0241015e0088056801f0454007410f821e003a08dc11b001d01e603c800e80b7016c00740438086003a005c00b024d049600581248013002409344eb80120492060c0090181120e2bd8a8088cf006c58641858c2e028c7d2408180be1cbc393870301021f243e38a8d15122a3c3ad8a8114fe15ec30a8d6881031f2405486c321b61cbc39380810b4e021c1b087c721062092040cfa30102017c39990db0e5e1c9c38184670b3e25bc2b588610f961f1c030814912d61b840c28a8f0a3a120c2758545146d119e3e58fa300be1cbc3938a89150629fc54085450c02119c4a6897314f63474321c5df151918fe4fb809314fd13ae53f90951256279c4a6846687ab051c09f896a81531f2c054439980c24532054c7c7151e1cbc3e387030e4e017c04083d501520e6454685b915120f0c540875b142a292c53d81e7117e2a0c2758a7f237211246b844eb8e66428470e896e87332a3c7978a31142a292c16b833b0cbd02a654480a909d62a345478a810eb629f450a8a4b14f615ec90d81e7073227642308be087ab1c9c3e3872f0102017c3818fa30c7e102454483d509d72a345188a8f0eb62a0453e8a15149613ac2bd921b079e0b5c0f3833b1ad24bd41cc89d90d061a047d5894111ce21342b08045251d0f56393872f0f8e3e8c544805f0e060f5231fc72715121c9c39780810f8e436c3818fa30c7e1b047a386a70352190c1e188f70b65190e381872f00be0f5231fce81151e2a34b0b87fd13a61d6caab462f80c2025407c44c7995e2a52241ca3921ca29aa233d69f0afe32bc04f89f888c732bc53f415393ee28541a08a4a81031f1c04041058ab629f2040c7cb01021cc4987805f21b61c9c3e4810502a62a3c540853717310cbe19783d5951e1d6c40a89e517da2a3454083bba43629f21aacf2f151d0cbe05d8af682a7022c2cf886f2a9d04163988081261e1cbc8f5832f0f922a3402f8ed70e4e1ccc86d8703020a0e3c1c68aff022a1bd431f954f001e10ec1a286a10ff629fc20389d902a610f44a689ba820b0f0c39880810e5e47ac3e48a8d0e4e017c86d87030c7e0414547432f84ae073470e94dd02d906e68be8a7e81532a3c54680a90ab22a020c2caf515fa2b0c568862d1541048e8c18a7e822f0ce41aa85b9151e2a3405481170bca2a0208bcea508c502a679788588103017c86d87310e5e1c9c381808123ce1a846de94f1015104168c8843b190502a63e587c90b722a3c54681050bfe3b5c08b850b01522a2208bc6710fc619b2082c7cb0f9258bc6ae89e7072e25344e88b4e8103412c3e587c900be436c393870306720d7c8ee87eb0fd21f942dc8a8f010224cc05d80a90a161264335867513de3ad40c286488177271456640a98eb60f52040c72f0e4e2a3c2dc8703151a2a248c889e713ca239c5f6909d150618bc6708a7b1f46391202fd0db00be020405d80a91b7a022c350856b0fd60c2a05dc05f01761f4439780110e4e041457a8afd15f2515c6af410580be020405d87d10e4e041486d870302461f5c4e18bed0ffa0e5c31f940c81771c0c39390db020a017c39780810176119c00b87330e620cbc24181b90fae270c5f68117085e36f208bc0110ffa0e5c3eb83bb0bfe174c57f811726de0c32241c08100221cbc393805f020a436c38187d713862fb43fe83970c7e27bc1dd85ff24762d8a233c01115e62bec53a8adb14ba1d6c58f89e513d22fb44d78ce1156236f42178cef153d06e621181b88777270c4e08bed17821fecb1783318c862b7a197c0110fa5048e00888ad15e62bec56d8ac11b7a10bc3178a9e817700443978727020a2bf457c95fb15fa37ac61a40818e5e04140408a8d0e0602ea040c0110e5e1c9c02f81050e06020457a8af715e629cc52092a513a61f245e094530f9658ba040c05f21b6020409180bd1515048e00880872cb64a742d38593153e2bec56d862f15810206040812284a757ecadb412380221cbc02f8105017a22b45588af915f629d456d8a430eb617bc1ce8c9d200d0206397872700be04143818253151602047068f9a81033e8c008808114f22bf456f8ac5148e4a9423389d881033e8c008832f0102048a129c0110e5e1c9c02f8a8b1f461f24322825315fa0cbe56e94571bd62b0c55089251301094e08285d30f9603fc7d1801100be1c0c0918081148e16e44ef412394f22994536862f14d102063ad8fa3010227944f48bed135e4a946278cef146502064098b1f0bfe3e6c3e5863880bf120c397805f21b604142058253001e045c04085d30ad619741dd812284a7436c399969d065e1a3c02086f104a50cbe37a890d2715017e08284830816264c1c880170022436c3988dbd01161a8402f800f1d560c343e98143065e49fc2eb405f8116) (ReplayFast.packedGroup 6 0x28545258f2f1e65041605d86c107f6041405480bd0d4a1a8c2168423261e045c7878485a34e00fc7a6410581760fec36080a9017a03be35286a312b610b4211811681771f2454786c1017602f42478fb301de1a2422f83451dae12144318105145e2b1c50f8aa914022ae451d8b6d23721bac2f185e713ce02644a088db129a229c6a788c0890b02f407786c10176123c242858514fa2a242ed8a1d15961dfc51c45858b0a2a22242c0ef0d8202ec05e848f151e2a247d984850b0b29f456b8a1f0efe28ea247cf3b0e5e256c35189c70dfd12163e585af017a03bc76b86c1151e3eec4f389eb1282253469c897514fa3be41accd1f081219442429026820b3b5c1a2801d020a2b1c5548a01157228ec8dc8b51197504164098b511026279c4f5894d12ea29fc328857d0a1610f42468409020903be360883901dd02ee360807b0176238c47440bb8f961054360807b06b20db43e48a8f0b7202ec76b8b95131d0d6679d872f1e1e1a8c7a6842d084600fc8d38116865f15ac2b38087164a35420ffc1e7067606ec3d38f6083e302942b541178df61bfc28084b481df045c0ff80e90f8e03bc05e8fa31bcd03be3e38a8f01d22a243ad8a81151a16a43e487cb022e03bc292852b0fea0ce41978a3106be47740f88a7f06be1f243e58615172a46e20f8c0e90f8e16a47d189330666386c48f80310c2a46e42a2809f13ce2d6c4be894d05be1614531843d091e10247a695c303e10cbe3e380e90b521f243e581170fea0ce41978fa328650cbe1748a7f0c2a46e44f388e71a7250cc2418a1514961a946b5895712b60e5c2d9411781d2045c2d487f506b23394077852b25b20cbca1987c90f8e12644b490af27023c7c3a58b7f146209fc1a285b327fa2a1459c89e6893338a405e432f8f8e03a405483fb14622e8cb5c41178e0603bc29585a90fea03a43e383630f961f24a4a8de71f4602a405e874d022e0cbc13f828b167d10e6ae7838c81df16a433585a90fea10e42d480ee8873206400e40ef9d9e16a43e491fc81d31b1c41e8531105e03a401784db268d03a641780e9093216a4363883d0fea14c479c866b01de061c0c48ecf0dbe01042008c970e9210e2417c83d0a6216a436387f50932432c40cc0ef0ce903a624c85a90d8e20f43fa8531103215b407490ca903320f436387c9093216a43fa853110321b7c0749082903342d401f850527891266298883d0d8e16a400e87c909310fee417855110320fea5c2c0bd16b920be53e85af2009206629f8a8f15124bdc3e58a8710322a342f28d8513a62f048cb87c9146e3ddc417481995121f2c8258a8d0bca33f23bfc8e915021f2c474877f151e18141008fbb1032279a3bfc201158e14fc3e5877e96ff20e44c290c101592c6641c8985101207fc26d90c6813b027404c8b18927b24f463c91828c87190c5404b7d99d22bda5b0c07f2af513fe5b091050ba6175c27f804096c3047c5b04a218eae47d2387ceeb0a290fde300860b1161031e16c87d7138623645f685511aee4a9472790630e061c5438d8a85018e04ec2f582fd083e2a02063ca8505b21f5c4e08c791392248c4e188f311b2330443988c5111e22d4387846b07ee151c0638f228e1f2a1416c87d71386236417c82fd069206bc0e08fb903363c94540446b80ea000438743f785b20d2c7a282f7109606bc0cd8fb921fa2a02063c44107ee3e24063846a93171d8430c8c288d7347fc3e88b0284e33eb4188827113ce1ae4807427180222a3c13896b08d73004454780bd129a1ae44c28a830c162dfa35ccd39129a239c0088a8f017a09844fb898b013e17fc305861d0c3e2a0c62b8a2114f611247c488cd0f7e1f0c2a48b1b0656204435c4a2180222a3c7d19433107a473a4c5c94d131634e4473831100222a3c4fb809f133e29ec21585a3084200c42b5952b144207245318b7d258e4c4c18391e702a60784141805d0459262e0088a8f011615ac30685a70b462a0c4fb898b14f528861888011151e2e148f58b8f023228841c74b8589b6134c5c291ef2a512e3e18891eb0062435ca2f824b13ee28540a985b3013e37e25c2c42b0862371a5bfc56f0ace02242d189f7288e3b1a138d0311d5a205c95683c304e212ac39585d704360e125bec33906be4b1c4fb4b7596ea2dee5f9808b076e47425bacb7b16ea30025bdc56f16eb10c40f14b6f88521aa25b5c6011e0645ea5b3c5df28512d96017874325a92d8e32389e696bb120c67e4b5b9256279c47396c7064d2d4e1228a8e968f17ac439475f8ebe336a59cc97d11564d9416b8a58966f0e5c1ce838d14c52cce46689f68107020c55646239e3e473454c8ae90c462b52594c83d0b3e1fd2593c5450c2e02742bf42a18d6a0a843584b2386a6435258ec05d130903e605280f882a30c6c49d41098c02177c4e189c113962fb463c89750ffe09dc49c85450afe284c329893b0b8e05440278cc106ea0422589c7131a0e3d8c7f28cfa961b17ac7324ab7872e448253ac50309fa17421f0c18701f50f762f283e085c30b841ee4a738c3e4972311c623157529ae6528a8c94a711b441649ff989a1dbc8a049f98fae2fbc92c49d1867e0b5c89649c58cee309c5f6893b18220bbe17787fc9377057440b49938d4a07540e6896e93031874603495796ae1f046a248658bb62192492c5a72cb6))) (q (q (ReplayFast.packedGroup 6 0x24ec5f692a5194a1b6446c839d05fa1ffc09d84cf006a031c479814f15d2472c135901b0702011c341868110a621544518891119604748a78074829f2fb41ce87ff02764a9426788f305b23f84678885710ee228c44888cb08d609042f2890c81932a2401ac0c700ba23cc46c8bed073a0b6495287ff1c9e418c38184cf0e2a1ae42a885870b7617ac01a8dcf05fa01845a1885710ee2244465846b069603241a38afb15ca3b44513886b0d0e2a7c5608545081e406445940358b0e23cc5f6839d018e1e3472790630ffe4a9426785eb10ee232c50085c3116e0b6449d814f006a2a3a2c3c6b90aa22fb41ce80c70ffe4a94267906311b20ba42c388c904020d248218e030c962582464c58712ae2fb49528715073a1ffc8318e4f11e623222c3c36b05d21fdc5f6805d018e1e3495287030e2a0e743ff86b90aa2133c8318e4f11e6236416c8acf27aa2b94a5b821b10d6005c35286a3083e06bc218846905fa161409d885710ee258444888cb0c9611ac06185870b6d1ae65f6805d143a031c3c68ab102aa231444e925915f61ae41ce87ff254a23cc46c82d9006a271c17e855500d2243449d811d06f9287635c8bed018e1e34952871520c60e7472787ff11e6255c50e8ab5006a23264e38131217a28040cb91431191271e5f692a50e2a0e743ff84cf20c6393c47982d910ae21dc12c88a3116e232c49d81c1140201544e34a1d92ae2fb49528715073a1ffc26790631c9e23cc46c82d924b2055443b889d118a22dc500890d05f20d240e08001138f065cb50490d97da49641ce87ff254a23cc16c855500d224ec08581591219255e5f6839d0ffe4a9426790631c9e23cc46c82d91b9e0bf41a5813b10ae21dc4398891119611ac2aa806922e624ea08ec3cb079a3e5c08e490da1b2317c4868f968d732fb41ce805d018e1e343ff92a5099e418c72788f311b20b642dd914f0bd6241455a885710ee21cc44888cb006a0f946e782fd069611aa1f2cbed073a1ffc2f592a5099e23cc16c8957138d031e5f6839d0fee00443ff80c709050e2e2df90d8818f0e2c5448bed073a0e2c3ff88d900220f9448f80c71c064a942678b9b04ea21dc46588f31c9e1ae4500c39d05b20df485e829b0b7d1ae65f6838b254a236400883e5123e031c5cd8275073a1ffc70182d9099e154432589610b8624ec0cd86811df5031e1ce87ff254a1c0c3fb82e91dbe0d2c544848313ee1c542d08a850d7221ac53f80c714f5271e12c893a923f01745454687a1be2412283c9b523950e2e4e38bed073a1ffc95284cf0e060f9441a801111e60b64540893b1402141c54386fb046e1a1c1c5837a8d0f0b641ce83e517da4a9438189c700ba2a2c50087ff099e0044540893b0a0e2a1c37c87f7090618cc3e78f4d123d141e34387130a0d28063ba89b5150d271e0088a810a8a076a4dbc54514fd263e20085088a0f23cc7ad86e30a0d255e2e18f49032e42f21f2c01117da0e743fb83e5158e190c3ff491fa1122eca283cefb07010f965f6839d17722a0a12cc2752786053a02ec05d25b102465ab81e71a5d017604888e300ba167c46c8bed05d22a2495287150e062a147fe825913c61b0c3e586a50dc2071c0f8425985d22e6c0d786a50d860912048c8e300ba167c46c839d05b220f40488a850d761fd419c82f900c21832048c05d11c623641ce82d9012228547df89b68123167c17480f70f961b8471f405d950602444798bed073a1fdc16c8e67254a1ffc38184cf00ba1a2412c81af04ea37944908877116e034c10081c10c86065c82293ea84b30e7447188d905b2373c17e806105d215ac2d387cb0dc101765428bed073a2ee45408bed254a32941ce87030122238c46c82d906d6086c48f82fd00c215bc6ed856b00ba168c21a905707ca57ac016802f105e175c106850724be0964380491f97da4a941ce87ff1fc21b642678e67177223cc16c81b50d1a21dc42b88cb1146090407f85d30bfe3eb41e48c8b21b2015448f433d867a361a048cbed0122593c544491f8b7e2436019810a81232fb43fb92a50e060e743ff88e306d62a0c5448a850c86393c0488a8691c702f45408a7d17da0e748a7441f80c2107c17e414f8d1a053a460c3f51f99180e2f58bf085e30bc494045118a22180c32848a7998655ea431cbed24b116162c28fb8905f08341a685d090331f5c5dd87988eff19f43acc2e51a651d3628887591fe10e6e5e7839b1ca9178e0a4890d096655ea2c8c7111625148e1438fe681233ee478780910f9212ac00885910ad6148c57f85d28b23298c0e881d516a502462c88fb91e1e024453184ab0022148c2c28a8f13c628c40ea81cd1c2116160e381d11c21148e7dc8f0f0962004432291a7246d123e53f9095169d054e84d8812820b02ec6f340ef8e3e328c71340bb8f9204140a9801d01761b0454780ef017a148c2478a41146a28dc51c9333147e465c640921a8a472b4457a8ac315de465c4f38941129a148c9a58e570876102421e9176891f29fc5448483150229f44fb8a8719762d448cb40ef817a054c360808101dd054e05e815301761f2c2c2848f151a2e145664585951a2d74557448f951a179467e8a8882a71f2c05486c10d4a1a8c0ea81cd0b0a10b40188423055a054c8f5800f071d054e0828153151e123c5314585817a3d34b47448f8b72) (ReplayFast.packedGroup 6 0x3ee40e680c91bea4fac2148f9f126d032693486a280bf01543e4805700be3ee4064821b1f0220bc2558031033e022c0e685551f3e0ef42e9419f8f92015c02a805f01923e0441784ab04363ee42c280310f8e075caa1939b023228945de40c980aa017c7dc87c703a2075413d81cb050e2cf4ada954280ab1f2415580c9033e1ddc41782ab0192067c9b486f700aa047c5af839484a734ec6cf40558192067c82b82ab0eee015401785330e5a1f2402b8a630ace1f1c3f187e70fd61ef4166828105060c1c8214055855603240cf93690ea601543e480571f5a1f1c54787cb041a12ac82b86f70dca00c443c8dbd010e50042ff8a6304a63a5c51b8a330c46279a0cfc0c905561f2402b832104f220bc2e886f9033e173c75a427981920aac13c93fb0f92015c7d687c7151e0c8453183c900aa4c5c82b86e50ace36f404387e30fce414c3d985ff0e062a34ac18d5c84f31cb44af86fb262e09e43dc87e10f6d0c863e4805711ae4fec08c85d709fe052437240c9a01e2a0c02a8fad0f8e2a3c3e4860b01922a841fe8aef1f6a31849c783212631188e69c894d133e367c50140c9994a1f1c547860b1e3e1f2402b86230ef640c44f389e5178230bc5f680c908121ff41cb856f0ace169cb0b879d9dd613fa3bdc7c7151e182c6d78fac8557210c02ac7c900ae084447480550fc6159c82b82ab0bae1cdc430411d876604723a8cee900611b962b7856b0b46415a2e7c00d237d16162c281d1038e0ef42e780312c3255ea347c7c70f960a1c2f0417b822e1bec9b4817b16421a3a054c7cb01524da2371c6bb0e9224da339c7c70f9605b4a6e838c8cbf03dc07444bf951e37742dc8a63142a197c516805d13ca54ca048ca2914be3ed404840a98b5a008441e87c904221f1c3a984bf030e1b8c33987e9015219ba0b7c6771462371450a40a98fa616b40108187151e17fc315817502e605bc07a85150b72206c4f38d3914fe29ec6dc80a9139919ce0c3883d0b5a03ec33987f48dc7061c41e85ad06be339407d86738f3a05cc33946db91ea4d2221bc449086e286a1c1d3a50061014647982df163e3a5c1e48f2d220244b42798f830072014402688cb127638241c182690dc91ae64b183088d1b21ec6e1877a8d0f00349a1463986f60e0c09781568bf74b248a645f582ea19222e1c5a110661b6c91794a50ace596c85f83b88933177c71687ff0b8a171c13b84c3025e472a05ec0bd0b3e20e424c4589907a02f4306859f0a623ce40a28ffa8b0f0fcc4888929083a1c2c24e45559f3e55ea283ca451475046e12b824f02360444254803088d700ec01e843902d911a67f680a11279094e531846913ce2794473805d04a511a658f86391025107e38a8ad4881f17dc76c440b8ade10c4863830c87cb003c018439d8b42420c04393b8871709fc430434f806a2f6a1a3c35105fb1b149a942c18842159a135cf3b0e5e1a8c78784d303c5096614a82c082f759446db414fa2ae194a096c24f0725049e60e8030823b046427f410b85d61f6a066c0c70d4903264bc89d30d261ff40d783972821031e0e381d112dd015606a8dd6809754743a44047813e15143a84035818e2a3c5f680350402011c92c8054806b247c5f6839d0ffe236417491851dbe034c01a804a808f247c5f6839d00ba1ffc9528703008e23cc46c82d9040201542fa81311c0617ac85e834b21122a040cb89f714fa2a0c2d087d114fe03240668a8480ab2fb4952839d0ffe133c023827511e60b6442b8259114624ec08583cd023a0154000817a82172fb41ce87ff008e23cc86c8c5f032e170c02ac04717da4a9413a839d0ffe133c43b88cb10e622d442b88a311e60b640e08cd304820154085803302b20e2a066c41f0ad5032613a88f317da334c34682411276232c2a4854710a9012e70182d9008e2fb41ce87ff254a133c12c893b04ea192c46c82f90aaa04744b04035808e2fb49528275073a1ffc267803511e6236416c80cd024e0d2462f82f91c06472c0648555009504760238bed254a09d41ce87ff099e0f945a3404b8b862582023c2d9009600d45f6839d0ffe4a9426788d905fa0474344813b008e141a064cbed254a017447982d9127604b437190d8808f236416c839d05fa2fb43ff813b254a373c063805d11e609ac80d838102b2011c06485e526ea042c45088ef068e2bec1e4814e868f236416c839d05fa2fb43ff813b11e64a941358381008e406c0ac80c90bca042c44f804b1b9e031c19f8a8f1eae406463e8a7e8193236416c839d05fa23cc5f692a504d60e0407f811d0e0603240308dcf05d2247c19f834b1dbe292c53e86bf0d4a1a8c0e384292af602ac4fb414f825a0d3a025c11d11b20b641ce82fd17da1ffc09d92a5099e1c0c0308dcf00ba23cc1b585550096053c389826b20360e040ac80ff0b86042c450889d111e257403a85fb01860d2c1a3864b15da2ac45678a270816005c2348fb91892174c0e385b70b1255ea0a7c04b0aaa04ec26788571122103a05bc0b72af5047646c82d9073a0bf45f687ff0276373c02e811d0aaa012c0a7840f80ea0d2c545414f97da0e743ff92a5099e031c47982d91116224444e88571fc209ac80d8ae907020f342e1810a823b236416c839d05fa2fb43ff813b254a133c6e7805d127604741a5806315ca43cca01411d85b2)) (q (ReplayFast.packedGroup 6 0x2a0453d8a7d150a252c4a786150892105c33b8223184e2f3c4918b55223e1a4434a81eb20f2179c13a90a48103403c02e87c900aa015c1a28fad0f8e2a3c3e5904b091e2a044fb8a7d1462252c30a8d2305ae26d468b848325a62a1a02ec05d01ee2a243e380550f92020202ec5ad00ae01547d687c7151e1f2402e835f012220f43fa86bb042201543e38a8f0f92426c53f8a7b14fa120c5aa8a8481232a243ad834514fe2a0450a8a7b0c2a079c224871680bb01543e387c900ba2a24040ca8f150229fc3168a7a80bb1f2402a8057068a3eb402e8a3114fe2a1450a8a7b05ae02f202ec83d042200842d680570f8e2a3c3e487cb0d761fd419c805d17162e3449086a5015216e40408ddd012102a60c482110b5a015c02a87c70f921f2c05480f512da1e9415685f4815300343e487cb059200ec73493f6810328c45478a6311c62794a35405d8b5a20f435d87f506721f1c1088057151e1f243e5895b00ba1c0c040873b0152148c0308e370b660e4c6ee80912c2e275c518405d8d7620f402b86a300ba0a049a381d70a5e003421940a98b5a20f401087c90f961d2439e818903ae03d406081730cdd02461fe809080bb20f435d8c4712b616b43fa83390422015c3e387c90f961a8c3da84330ea600340eb82870d1e16cc6ee84bf0121015e2cf80a900ae1aec02e804b073a1a8c590842903e101760a080a900ae1aec59483391f4620f4108859f00aa3eb43e38a8f0f921f2c00f8363019a02043a4856b018e05240a286750f4a14a43d485ff0c9208bc4c181e114c616e41948d3d11ca23ac02e88af146e28e421f8a328283015c054859f12661b8a02bc0a900ae054c0a0416f8892079c04f8341119a433c4a987c12231054e364835d1651050650a8a851f5a02a407487cb00ae529402a900f14f619dc3c5844919ba26344578b32817b112433b8c2a80af1f2453f8fad0152167c2b58061017a03dc32f8a8500ae29ea05ec7cb1f5a167c2b58061017a15147758a31150a1b844fb82d70cee027c3e28fad05ae1f1c54788e111da0be41928f2d072e0f0c1c78a62817b015454040a98f8e2a3c05480bd2865047633b9208819311e401840bd8152167c2b588391632201440488bf16fd02a67d180550f8e2a3c3e480a90d86033404092f7101a054a054c7c914fe3e8c3e380551f5a2a3c3e48a890eb6054c4f38d392d8e511c35b405f96ae285202bc44902dd01563e480570f8e1f2c02a860d130a167c02f93eb2d56047c054870310c20a2c144827f071a02f47fe805b27ea06b205ec98508122a3c1d482b3283a0e14ab284210bfe208a054c7c900ae01544c2805f27d610242cf860d017a1f1c54787cb163a03241d480a901d2415c2e885ff20624db44f38ca5185d03260a08ffd27722c8402d40a98192015202fc0a900aa017c064c0bd108502a602a805f0f925a7402b89850c1a1f1c54783910c5210c40668fb91326256c29186fb0f1247944b4405f8f92015c2cf898500be0e443148ffd08622484066899312b605ea02fc7c900ae167c02f80f70d922ca42c4835d1335017e3e480570b3e261402f965b0cbe02a482a405f8f92015c4c2969d216a167c00e86df1336415c499820d26d23ada02ac7c900aa067c13840558f92015c02a85a3183a017c7d18fad0f8e2a3c3e580c902ea08442b5811d1bba16e4b138925232212c43708eeb13ce174c47385ff069a0c941918a7f0406053493841758f92015c02a8fa30f8e2a3ca198fad0f961f243e3805700aa3e8c0648a3105ae1b3402f8a8f034e1b845428a8314fe27dc0cf8677013e0cf47608a6306421d4c9b48cf7029a279c473894d11560c9c948876a81931f2402b80550b46307402f8fa30f8e2a3c3e580c9286604742dc919114623eb43e389e5150a1e9c113411d823a1d42064c7c900ae01542d1856b00be3e8c3e382112086298c1909369023e4cc428a405f80aa017c3e480570b46251c01785670ad64fac21096ab00b647ac12581c90ce5017e3e4805700aa017c36385a3128e1f1c3e580c9034e410c531817504ba159a0bac6c70f92015c2d187c70f9600fc29382ad03fa1e7c6a98175091210841c2824b261650720bac52708a214141c287b705125072064c7c900ae01547d180c9194a3c7c2d187c7151e05d44ec89d312fa2f0481885ff28563d94749419f95060fdc53f41758ffa0e5cb0b879d0ad503264748a8c80bf1f2402b80551f4615a43e38a8f0f92015c02a8fa31e7d015602a805f02ea0324381873d0f92304a064c17500aa3ee40e5828103aa074402f87c900ae1f1c54787cb019237d49f5842900b60e142b58a631bba1f8c2d3829d2d8105d602f80550f92015c3e38a8f0f96067c0ba8fb9019237d49f58431085200c457f8f9f023215ac0e38a631bba1f8c2d382052d8105d602a805f033e1f2402b88e90e0605d49f5843108521a8443080310b4e3e7c08c821b04bb374c417421b9f5a1f1c5478a6307921f2c6ee80ff007e09740d68a8d0dc207844ef930711bd05d6381805500be067c3e4805711d21f1c3e5856f0ace01842d390531dd619142eb90e30082135425b8175001a27c45318a8d0dc239aa0cfc7c900ae067c10d85d727d613549bf421b8f92015c43087e70fd63aac10d8dbd0ade2d2402d882f1d66174210dc4310d42479a0cfc7c900ae) (ReplayFast.packedGroup 6 0x60603b8180819300bc064856709a61bfa241cbf52c3905568408dd502a911a6139911288bb1f5c4e189c913822fb45b48bc120d636d4226ce5d082b19dc4ff8824881b04e488942758f2e1e5413a84c91685100e564801115d10ff63ed89c1181221645a242198bfe086476b43fb8dfe1bec9bd850125b50fde2b3856b085658b205dcc1b06b202ea1f5c40b0aca1aa21f1c677187a0a848fd43638bd20d8a1e0c40d0d210ea62b58567010e10c4679439192e627644f38dc30ca21fec3ff8fdf27fd0db6218929a86c725644ec877c86c3074c65f937086bf02145c6435da70240a21acc9cb12ea27045e087e486af1c3c2b54345a55a40c215ac5f3104d0ace12a94e281f7061c05780fa83fb105c74c41fb83f607f415982b51d990d0e8138f111a350cf63028bc11216205c43d92870b8e0564639433b8ffe2adc2e3433380de0f72194d27b237d0c960a281908643234426b84f8863307cca864317985a387a18ac4030d45075e0eb8ad8861737540544303a176261c18c8c3c85572a4c864429d82920a2c064429395d22bc48e48af682d70d240b54281a3922b6213dc7d916e61a6213ccac315762afc199884911f909869e487d882d706ec5eb416382c605ac07d40f980360d5c130803109ee108413881f3015603e2138c231050208ca130c42b0a42124a0b4cecf077a0d340b480fa84bb34fc529422796861d7a111d3451029086e1548dee82df289c52e8a091bb205bc54f40578f862e5c63c80568423193466f420f8bfe175476b420787c6081a106d3a10939081e9bd83ea840b2a543008a9684072c9c6ea41ff838a564a0f8d65b164907be988957a83af283c55f41cb8e7e501a0e4c08906b6074c1854141886205020dbccc301e9069e35f835126a5066e0f9952e82f7074c36288a482eb3c3c354417391e21aa203ec07d0cfe1d6c4d6881313ce279469c887d0d6213a4750407d98663454585807d18a6058443f88b9162e1d6c750923302e627644ed8d39183626bc67587d90f2a0c540ce820703dd05ce3fe87fb027a09a42608b4280fb19fc3ad817313d241dc14a829b00fa58420b9c75b135e2da43ca829319d5054e3ad89c9138226bc5e082950f290336066804082831cec3554105836e0e8c8d240f7a3d64412074c13d12c103361ec89f0818f047c01d8d53071e27c42f183c08183047c1c78d5309562ef42f18030816b02d4abd40a98e261c44660409195b62b04a1a860100222b3a03ece25135501ee3e089c1165e0d0c3d086fd142d01d64e08c7913922da402bcd750b01015603d8a8d00ae2a0c03e80c3201e015c3e3807b00aa1f2476b8fad151e2a04321854500ea29f43b480a9229a28c402e806106be25341849195072e29ec6b587ff0b5e1b1c4ee897506b101d602a807b0c862a0403e80c3201e015c3e387c91dae3eb454787cb0aa2169c0608a3105ae01d40488a7b0f1a3e8c32e8a85142a06ec19d81ff0f4e083c13789f28183098403ec0570f8e1f2403d8a8d201e015476b8fad151e27dc54080c11506177c03e8a3081830ba480780570f8e01547d68a8f013e2a04541917b129a279c289407d85ae15145d2809f012601f4375894b0cee1d6c5f68939093101d62ef8075129625345f6897313ce1ffc5b388d280eb0b5c2ef807d0a8a410489a917b052201d44f289eb17da25d47338b671ea23ea203ac0a105ae30dc43d80bb062e21fc46d888f10a2066c81182fb074a01d205dc9730d1902a6234854518fa0b5c760807d0d0619dc63288511bfa21ec43f407d8a8a482449d88ab07a2252c4b889e501261a3203dcfad00fa0b7c531807b17d501f610887c70f92015402b8ed7151e1f2c49589e7129a02a41a288ab0182123c5478ed71256279c4a6834514fe15fc04a88ab13d625d454480bb2d2e01f426385db1a3a28cc33b8c648177031c05d8aa6818f0d8422e40c18f9229fc108807b01821f1c547805700aa1f2c2dc8a890f920d1476b892b13d625d44f3894d12823eb434186810cee031c1b68a8318fe29ea063cad5089a2aac56488651faa145c68f80a11e2503063e480550f961f1c02b8ed7151e24ac4f3894d091d02f61828303046902a610887c914fe02463e387c900aa015c76b8a8f1256279c3f888ab129a19dc6578a851f4629ea040c26d058501764ac89d913ce171c2e28e9709f5015e02b8a7d00aa2a0402e805700aa3eb43e38a8f0f921f2c04083c3213616e453f80a9151a120c0488a311a4627dc32f8f2f286635ac6b486c101760fec1cb8b370e06006c1b091e5021a4eea054c345042220e403d90af17462a245188f1f11ba0b5c49d8e3d1296123a040c7c7151e1f2402a8057068a3eb453f8615015208440408f2f1462206c16b89e5261a26d433b8a8724ca2a12054c7c7151e1f2453f861500ba015402b83451f5a2a34241809114620b5c69189f70cbe2a2479794331ad635a498686c101760e941d187030e361a0c34086a30d4a33044258423038e010a048c05d00ae1f1c54780912866412c08240918b5220f436380e906ba1fd2040c83904221f1c54787c900aa015c1a28fad082a01ec8e98a6325ee3c7c16f930d115618544f38abf1eea2af202ec081142a29ec3e48fad00ae01541a2805d14fe05bc4fb408180ba1f2402a80571f5a1f1c54787cb0402403c0408345091e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27044e58c7912ea062c28585270caa01040bc80af213e058c0bb418b80361b2c0c58491007a10f46bf90148a071b2c0bf801b01f614c473e883b0082140c33540c18e524c0c02083d9023e03042eb462d8d9605fc41a862c8c47330c322405580aa4042304c05512fd024602a8090802f015400b45b780aa509a2dac055298516ce02a93768b630154b2c459b80aa5022299c055271114a602a8f8a8a1b01542d8436980aa0da2278c055107d12f602a8a26895f015456d448f80aa2112242c05515d90d9e02a836686cb01541b2446380aa297221dc05515e50f5e02a884087ab015454f43a380aa16da1abc05515810cae02a85b486070154521430180aa2822164c0550fa5097602a86d6840b0154367415b80aa2b9208dc0550da103d602a86d480a717142e5815b00a5039e4e18109276d017e4b18e328067015447f8a8b01ea004436c878d02362a14546864300661f3c02a867700222a044078a4b21120b5c5f88d650fb20e941d1871f138627244e08cc110e624ec5b48b2f13463d240f58c71187a13c473087728067046c02f80f5150a00cc0088a8106d62a3432187cd033e1f5c4e18c1b17da4edc6e180e70ffd046e02f8a8281cf1c7c9b0403381ea017c3c6845b150a19dc53180111502203c16f8f23150a19dc53182df017e15cc5418643151a1b642a5854d05be0c4465e87d707420e7c4e189c913822fb45b48b2f1c5a1c7c6608b431126268c42581eb18e230f4278877327e600cc730832b2726029a05fcf2514fd017e02a80f50eea004454087cf106a1f3402f825d14a62a2c5318a85149629fc16f86770a8a24ec07389c314f614c447b8f9c80bf015454580bf16ee298c3e68a7f01ea1f3c1e180bf16ee046c3e68011150215142988a4b05be2a1433b893b11ca270c31185ab0316328402f418b8d9614320b7c6cb003616ac8fe411b8f9a0044540865f1496298c53f8a8505be29ec073c6770a8a43f422480e6822f231442585bf0cf501d6224807481cf24ec18140dd80aa4e5454540bf80aa1dd441a87cd0f9e03d401e86330a5233643358671017e03740c585b5266a00b42b7934920ae263a06ec775106a18cc3e78cd9031203740738eb91cda3adc32684af2af502fe01e85ab017e062c810933507aa55ec25784510a1103d608b88350eea1c9c37c868f00224f942948f4d01ea484402083df1b1103d602a8117106a1dd4393868f27ca14a437c80110a5e12d43e6848f0f9e203c12e882d24ce17fc33086590c6a12142e782c90d7e17c4010811b15822a7c57c8ab1120a1eac0b7806101e9046e40785f119421f744e08c7908c629ea08bc5b30d1e09543ba87270df2045c1ef804109ea20849f2411780aa16cc1ab868f0eea1c9c94c86f902361f3408b8f4f0d521af435f802110ba0e3c18083ad060a43b42cd85b0822f16cc1ab85330d1e1dd439392990df2046c32f87cd00222a0466384d3022e12f41c780790f9e0e5cabd8b030fb602544e189c117da31e410287ff07ae2b72102c5b30a66197c3e68011150210ec304868d0a8a3b8c3c3820486af16cc299865f0f9a1dd439386f9092a0044540880f0f9e0d5c2f8843b29a2270c49c819f0b890d5e02a868f0eea1c9c2d992990df2046c29987cd1b4616242db88210ace0e3c1ab84d323d51aee53d8a83232a29fa242c727090916ce3ba87270df21a3c00885b30d7a121635284851e9d16ce3ba87270df21f3498b865f092a1a3c9f28831033e004454087d71386270449c8c790b66004454086090a8a58542ef8caf152d1a562ef8a828d1f1c9cad9468d8e4e368a339c9c118f23b8a32fc05515151976204927c8c9b1bec08d86f88c8b01e4abd43d7a2f62b0a12ec83504b9023612a83d7011918b629885ab0c5311b4335462380aa534a306c055151e3cbc61a8a8a8beb169480245e38fb63e1c51845d594fe465453d421faa4e2a120d4c1a9043d16a62d48a7c8b9f2c3c2b345c782ee01022d9c9b70b8916be3a0913c8b5b38b454140cd807a00ec06645a98bb62a0a2d3c7db036a270478089c11782152c2a6884d151e168e3028be710261dbc80c8a62898f131c2b54501a3ca1bfc37d816d0a0210e22cfc5190439102e2b7840b08621a840f1459b9d9a230c39384f90df2046c1c745898e4e1bec6d185858df24c5c9f244c1a1920b7426044819ce61afc5b2405186a6431c505848080032f2c16f805100023e0a2bfc08929bd15a64058397176514ce3ba88310e52340c9c083b316f23ada237c2dd10a10e6e20b86770fae146468991b3138627240dd81bd036a248c1cd846f0b363dc49ed4521853e31ca28bc5a50581053e1e79246826b09dc47c893113320e9c0128139026a1c8c2b18417029d0116022884c8a2717cc3888d6489ff0b7c8db44fb8832457227bc9c1178227245b484f689f347ac21886a9060a15ba27bc75b13021124635918b0d6d10d66ea91810a3d0fde01685a1010e15c4197843485830b041fb44e98582587214ed22f1992167414e856a898f0cbc05244c18a9224ea07ec7d91386309c43889c916d226bc43e8d9d0e0a472437387950da621b407e8f7e822f514408b44bf9e5a449c04b8b1a89330b5c880448f8a621af43d943e5a1ce19fc4ff8dc11ec64584683411b84aa093c08d8041094a41241f24489806a536203ac0750fb9) (ReplayFast.packedGroup 6 0x21ca0d2c44b0349087e10f8a88883b113c48b891b109a07a444242ed8a3231742de865680eb151403a42eb8cfe1d9c5db42c58d461aa4362895a854348743eb40f9a6220102063c9c10d0231e45cb86ae80f7028c03d40178f2a13243cb40078c12407400886091dbe28c41a589f7000e15cc0638a7b0d96006c3aa85ab0a6247f42288eaf0c5a2a3c4fb875509fa141429886cb01f229f429e801681f316ac29c80f8802f27dc2d580170fae27244e08b6918f233ec2c08a87012a119c0c48eb6818f00443048edf14620d2c4fb8007002e14a4063415f8312309440240fb8b42071a063c78d0c961f5c4e489c112462da45e08c790f9e2a3c06387bf13fe0a8421a861f137637fa063ccaf19aa44d40af92010869005e21e87d10eaa4f42003c609000e29ec00b84492039005e304901d146218245808edf0a520d2c0038a7b018e0a3c54487d7139227045b48c79002e32cc66a815f0f9e13dc54740c795121f4453f87d7139227045b48bc118f2005c6598cd5018e010407d861d0c2622c207dc15f13ee03ec63586b70d0607848fd93cd053e205454740c782be137c07d8c6b0d6e1a0c8fd829f102a031a07dc75b018d005e3df85450d6222343ad8a8e800f28c41a589f71dbe18240088339000e005c80e85ab003603ec02082eb08120bb4162842f14fa44943178c9285db10242b98a890f7e1f0c2a282af111a12242178a8f150a3cbc63a8705015e0cfc54342eb8a4a124c36282c5818e2a145448b2b1881001e304801114620d2c4fb85ab15121f4453f800705d60b142b342eb8a8a15d46af88b0858b001c2178a85081219dc518922d05d63c8a003c6091dbe0044518834b13ee10f43e88a7f089616ac00d8a8914fa1f5c29e89c313922f3c4d780070cee1ab43418a850d8a3c5424884090a16156c64987932a36133c59d40079512182400387d1055d001e3048edf002228c41a589f7087a1f443eb89c3179e309c53f8a7d0a7a112c2d58339003603ec22f82dd05b20b6c17582ed000e298c2ae8c93122a1024265841d09163044944852b0a4a2a3454393810082095421c42af94fe29f429e8f2284b31804157402784b20b12011c023004d014e3e1805280af1f0402b42178c16085a281d2990c9901f6383807c89d716ec324400b8b76002a004c5bb001112f62dd84ea824b16ec09244b58b7612d225cc5bb097112ce2dd86408963175c54044ad8ba62a021c2c385150112ae7cf8a80894f12b4540411382262a0208cc1191501047e08f8a808947129c54044998c762a02246c62b150112263138a8086871894540433f89622a0219dc63715010bf62518a8085eb12cc54042d389562a02157c5db06850aa619f849884e3179431e42338fee4cf207cc5a501f1081e15b8206838f20ec2cb418d979a0d5a093c59d024d062e35f82f4830713342c3417f86a20b4a0b1c6cb02fd04761ad82fc80f31ccc87a40679dbe12f200bc6091dbe28c41a589f700221f4453f81f50b56006c19c87cf151e3cbc00b8337012a449453e90050cc615ac06c80870842049cb2e80aa802f0f0c1548c210466005c3628a81023a2a12008c609203a058c541807914f61f5c4e08c7913922da48ca907300222a043b780668023058c5188a8300f229ec3eb89c118f22f044e48b690696182418884491bfe46546578a810f7e152400882a1151e26ec44b4179a32a40720b1c609027f1f440cf40af8ba22a0203ccedf0c121f440cf80790d96060a03ccedf0c1228c41a589f70fa20ce40b181f500f202540578041033e29fc54181790fae270463c94fb22f622c203cca311dbe18241a589f70fa2067c53f801b15060ce403c803d202a169453e813f0fae53ec5478011150216a4157413f80f228c476f86090a4e0d2c4fb87d114fe006c0cf87d7067200f480a85a514fa14f44e189c1179e31e4813843d091a102468f855f0b5201841768a8101e634cc0c6813f0cfe1fb4543407982c63b7c30481f500821f440cf8079030753ec063c7cf151d01e676f860902c607cc51887d1033e29fc5418079151a1f5c4e18035137e2a345f68939006a298c0638a810c86151419d416394623b7c304834b13ee1f440cf8a7f0672058c0bf8183066e0f0c0c58ddf00822a3c03c83d9151a1224531418b8672182476f8a31069627dc0c18163003609c411887d1033e29fc01e8527202a16940c581c70fae29f429e89c313822f3c63c857d087a12342048423085a347c2af80310b5201842aa8a80831728c41a589f70672182476f8183003600f480a85a514fa058c2938231035e2a0c54286770f9e2a3c5e9922d1502102453a848c8307058c0bf87d1012a02bc02081798a4e2cb40cf8a7f1f4a062c2d28a7c82c7006c13882330fa2067c53f93bb22d21f5c01f8bd51382025463c8fa50b0629f421e85a5263903062ec8a8080f318243e78609069627dc0578573033e2a0c0a6803b1dbe0c4419c8a8f02d229ec0b185a514fa14f403c8a850cee1f5c5e989c313822a047838bc114c634440608a8682d31f5c22489c118f241c480b876f0ee23c3203cc55118661afc5418d11150e3cec7a781c700f239cc213842d09a61d4c32794bd23722a0203cc6bf1e76071c7a78739015e0bd40c180792706193a03cc42300f238ca0b1c6cb02fe006c2818a830fa229fc0b4819f0fae)) (q (ReplayFast.packedGroup 6 0x4ff21ffc24b0e9e11ac25e43eba07a36a4018858f0686028c1f5874f015e3f2c1ff8dd2803b197c005801d08f32a3c23ad3590fb5115e22b8c251015007605e865f0016167400e80a322ce11d223bc9c11782102c5474461a9a227041efcbc104a74ff454740a388a2094c2b3401d817a1674274808b253e4dcc5bd83df014600741f5874b09b6136408d849287d7092c3a7846b0872408425e85250aa90f7e005865f253e2dec9b980bd0b3a13a40458127001a00bc125874f08d605b425e803f096e159c05784090bfe11dc149421d9e3e0874186428194f62a1c544821f257907661ef8124839716e494640bd817a076414081d9245e4f742db80bd2052202c381865f0016076491793dd0fbe270c61389c118f2223420481cb22ba0db654c919515750a069178e5901161f341f541d9817a40a440587291cb2022c01691d3091e0a04186830906a207640069348850302f440591d30e52123c72c808b21be0b2210ec1af06d902f605e880b27ae2dd4917865f00161c0c3ef89c916d208745438a7b0b3e2a2210ec28115ae2a5c56c8d5b08c2087223bcbd91f7511d6547844b97b2102e5438a7f232e2a221e2c4a70c550ef65f3917d15710db66868a8485a318f48184231a3662ba20e5d1b315a9028640480a1091d02f632f800b16ea2a145478a871012202c33c87030fb2270c4e08c2710fa2f043488409017a29fc0e5883b15123eec51091970bfe133a0e5c5b7017b15bc2b3808b0b1a02f20c8c089078905ce86383af0e8610c40b9856e814748bc1a8847b26e207141848661270e132c09280a280ab015425740bf85a61142050c73903c6102c405802d005e0c1475f400b81421f3c05f800b0fa202820bfd36926b502fe3678231005a0ebc94f8809017b3094247400b8672028432f836d04be08c436780bf02fe10ac2b3802d032200bc23c83c3077a0cdcb4281f32a56002c0e58407091e0b4423a8477017a2022005c02d0946128400584b30b8d0ef6016809525de112c22882fd077a12b223cc19f2999112e0cf86c714fd05fe00f83a30b6e120c23c843103e607140bf822b040a1eb440240bf817e0fae1d1856a86db1b3c044865f014225dc0d7836d089619cc39f856f0812134c542942507d51b1e5968ee2878b10ac1e2467381424f743e786c68463529436a83af22ce1b3c32f825f046206bc47881d30ade134c26d848707d73c3c54342318d9e00b401783390142197c12f81270daa459c118874307d64ee2118c01f040a19cc11881f523591b568b386cf005a197c050833916460c1c72c81af150e097c0e984868d9f197c0508339218e2c8c1848307011600c40e7825e8ce7007c1028234817f0c242b7842b218d028e04583af1ff24a7c40486610062135421293cf015d028632f80dd294a4f740cf83390d9e028436a8a8f14fe1b34339888c81431b5c06e93dd294a067c19c86cf27ce030c5ba8a85151e29fc5418a4b14f61b34531888d27ae028c05083131386272c05f8545151224e44ba8fd70bba3b9c62e46d781ba4f74a5283390d9e197c36ac80f0da316e40cf8fc48d9f0ebc86a46cd8fae197a364cca10cbd1b1ea5293e7091e16dc40284db2929042e4be8c1b1156042c34946c38cee1d745db46c182c2496a356c6a71dd612c425684d3279d1a9e2b5856f0cb6134c05746998c0a30a2347ca07199a2812140cad705022b52346ca85043e1a4233ec74b0cf700c42b5814910150fa672c902919e90a2e4028809051602bc1f484ac8cc70cfc05742518d7e0942116c22b045a1b2c00f4661a4c254aa32cc2d30dfd195ea7887488c9b04641118eb90709029e58d887f26262254053422385ea1be20f6c3cf0ee207b41114649806a4c52322c2d32d1d111e6388b9d18e21acc35881ed088d190e9278a3c8c8359c4020848d015d188601b86208c7b17fc057463b8df2235c16980308c6f13f466785ba8c6b1a4434c867d04e64292287c50f0ec235bc4c04633806218be08c84ac8c5b0cfc315c489015d189e9dc808721bd02ee4e08bc10c0a177c05d462585a602ba309c75b0fae2efc7918d5f1392150429e854309de18445b4841c8bb31d6c8b245d78a7e176c49f45d3823212c22e8ca1304ee21ca1cac3950cbd115e2478808872b115c968842f0d8a1a9c0d78b0900c240fc83a8a310fb6270c4e088d917820bec16b8a4b0f9e0e5454744578d8a10bc58490750022197a1cac2191f750b5600887da85730b5c6e54165a116115c29a804102ca162a0fbc395023e0e14020874703ee0b5415c45bd8a7e02ba165c6bf05961ed22ddc3850959165e63785310d7a38ec9a345878e06338a2c1c353260115d63ac93de8683004c1a082128aab12243364405880a3d72293c67f089242ea285c309061a074c1b443158d7e333a15bc67f101e4df424786bf199e0c542ff833b1a0e0b2c4f2887d0a16202c2589381092a134437787b7046e0adc1ca450b870a202c6229380862b1afc66784ad070a0c54057450585363e4a27ec4290d45137e1c284b0872318141c844cf892a02ba0d4c393220a06a2265c03b035211aa245c3af23ee300c0478309061a0d444834467962e24a433c8b81198a0fe467d433b89320cec0204451815e582425842539efa374cb5284ac80ab121402a82531a21113e2d28c1c88970ebc59144359e92) (ReplayFast.packedGroup 6 0x742d082a70b62002c30482c105ff112c05142c18ace0ea4218869b27050a9e00586090fb227045e08a8f003a1684205856720ae0a4e05781b98bfe3eea00ec01d0b3a06e441d85311ff619d40a389ec8373197c00e859d001606e486f8eeb04c6077432389e72a322a3a131c00b207e40f42048da90c120a4c0e385b91721071e9c0867d2156202a0dcca8f001653444e081c7178206e400e859d065208162b581dd9dd607740a483b125720b020eece5912d600ac16041c7978206e400e859d001615ac77584b1095a0cfc2ff848d00825abc0b99104837300742ce800b02ca41d413141658ace01662b58eeb07d5007600e883b26e6059402c865e82cb16340e340598b72002c30487db13822f045978943102e17fc0dc828a803b197c00e816506f2437c2c6856700b240a43978ffd08620524018827d0dfe26f425a405980c2007c00583670c1253444e189c111b22f0402c839702924ae49ab8205054e28c428e82ff05ae58341c340598016159c204801f06ce1fdc72c880b237e003420081dd040a0a9c5188a8f1256278c2ff90370b1615dc02c437980160074547860905331f6c4e08bc105310ca62dc81b8853326c453f4165803a002c30482990652437c2c680610ace10c40b28397270237742dc94d1113227045c48a4682cb007414c83290016437c77581650b7211820b2c58d0ace10c47fe84e5055a44140b24329801618243ed89c117820bb620585b085330074005860929a2270c613826321be16340308567053210242cd880b072e226416b838714b2483c74c42999c0a0ca2131d4d113822f04304840b148e2ba45788a61158a19e416b90fc803b002c30487db13822f0400e826320521cbc0b98a8f1d5a54cc2ff8753095a1bec0a1827d0771098e00586090fb627045e0826302e62a3c75685ff095a0a0605782659dd6329a131c01d001618243ed89c11782202472c8253151e3ab42ff84ad07d202ba129c5d30232415c113d3cf0959007600586090fb6270400e81730b720f7a00ec01d0016007c1b386091012202c3568bf30e8a0874775811910c215bc2dc865b08521a6c35080af096e00fc3c082350fbe27045e08a8f151241dcb54421d895a0fac9e7401d801653444e08bc1003a05cc2dc825282e74e043568b79217e4144258401d80160874404880b02e616e400e421da1be0d0c0c9ceeb095905ce356874b04c61c0c1b594d113822cbc5e089c310fa18245188a85151e29fc53d8a8914962a1c7d986791a1606d44e8850f003a02fe2828b86803b2a1ca6889c1165e2f044a190771511002e0b987cf0cbe002c00e90c7017e06440b993d727ba52943ef89cb12ea270463c8b2f139226bc4e18939111a030c25d83af14c629fc53d8a891506067c5258545232614642ee8c5d05be01dc2228d8d1e0a3984a8d4173803a431c32f80bf27ba064406183af00162a3c5318a7f14f61f7c4e08bc102e62a0c0cf8e5d190e05a20b9d4a5017d040e5518ac5232a2b7a05fc1030f9e00748638173075e197c005821d017e36a40c98a85151e27dc5418a6314fe067c3ed934d079a0f2c2a289c313821dfc604893918f22c5c8c9917b013202747eb83f91a660de42e64193843a007486380bf1b5210ac1d7865f001615bc22882d308f102fe08187d1043a007486383af0cbe002c1d18483032602fc3ed89c1178231e453d8a8f13ee2a0c5318a7f033e0ef41e5854522f63024820809c817f028c05f856a843b00741db83b5024e459c00e8173075e197c005821d0fbe27244e08b69178231e41138a8514f62a3c4fb8a8914c629fc89790810a8a460c72b877f08820272113c01d08f653a210ec7d10205072e0dc8a8e82fb27f48be8a0c822f2bdc8be8abe82070074863865f0016072c44684a7020636a41084103803a431c10e84a703964f5c4468173075e0e5c32f800b0fbe272c4ba810315062a144fb8a89149629ec53182df078e19dc791811702fa0bb208bc5190fbe27245b489af1386309c25d81170e1a1d7c3c8915b1685045e25d88190f2e1c6411341038fbe270459789c9135e270c4798c270db2223425d8a4b15122a1453d8a8314c6146476a82df06f60df40ce8299020e040c08b8cc1093e09943cc421d894e072c9eb801d218e05cc32f82811b520872140c2811505129e0e593d7003a431c1db865f001620cc66491d309b2129c7fd858d2a6d072e2b6801d075e197c0e58a8f0b7253444e08bc117ce2a0a0e5c1cb003a431c1d785b90cbe0b4c05785ff299915b600e81cb24560ebc32f800b0b72155654484cf978e2a3a23dd0c7075e0b4c228847a8397002c32f801d075e072a051c0a30ad5129e1db83b5024d11ee2b786a7218909ee53f917b012a55ec07f8c588423292c3ef89c118f20842049c9f5012629a205ed68918f22a0c31f8a4a803b007472c808b10161c0c814865f001615bc204830d035e09ec542401d817a197c5ba801d0112169494a81af1e3e15b4204945a803b00743e6801d0f9e11ea250c9b7127511ee00e922f0cbe0876525968918f22234108c63f1505007600e93e7017902868dc88130c0a2ae200ec0bd003a0844050865f10161c0c10e43eb89623df425642118b3a15aa00ec08b08ae022c05e801d1b5200c42c784e907d60ffc3e882110016197c05e9075207a102414985b916c6))) (q (q (ReplayFast.packedGroup 6 0x49ec5b8856702ee415c26b870104aa37ca06cc2d309620246326811f26d100fe004803f07aa2a3c02ac35700aa056a01fca8f0012002c00887db13822f0401f83bd01422044056403f8016002400887db138200fc2b79057015e17fc819403f801200fc22b83970016024482b80af019317fc056c0112c05024604880110fb627245b489c10ace036407680ad180a0f0c19b81e1263650ac408917e815b018400887db1386236451884ed05f102461d18eeb07d6159a01fc11907d615bc2b380870745007600e8009091e002c0488809100a2c940a481430ade415c107865f151e004401f4091801602b200ec009091e2a3c06a801d0012123c06a8a8f001600443ed89c1178202447d980a08123002c004848f01aa0a2c2ff8164803b0f5421d815b090a12bc0488dac801300243e7801d1a4a0322071c7db13822f0429b90308193197c0058007019210243ed89c3184e00749158a85150e161c74c40c9803a15bc4f68dd119c5007600487d1003900fea7987d8803b197c0058009003a00fc2ce8567084215ac54780c9010e029409380e31cb22c9412688f107f606b2071c01d0b3a159c0049075001600fc2048a8f0146102c4f3897d06f1032606480cd94fe1854a7d40c98ad6002c77594fd095900fe2ce8567084210ac2b590752702202c01f82a7010e02940e3867d019a0ffc14482850a4a1224057866d080a039407184911c2e046a01fc5670856077477581c6803b197c00e8009007e168434290830752159c05280870d361a7c29993b9217206b201fc03f151e002c2f189c1178200f4064892b1022045a01fc00b0bc627045e08a8f001200740b981111e6a00fc19f800b0d5a40a4397801f062224ac2ff84ad028633cc018825d04fa08041fd86fb2a5e1d4c3c48339102a0a3c3ed8a7b02c229fc27b8a8882e7002c00395368223007408885a105810446004801d001605cc0be872f20520ec49c083b308624ee4088856e82fb0bb44f38d39183650b4a534173a6fa05cc814880b043a027608c8bf2803b00742d0800b2106159c043905702fa114404e8b251cb20ee413e83b682fb00742d0856720ae420c0be819303e20cbc19441938b623ecc619803c82fb00742d085672182002482b800b06f612c42ff8489019a4e04401842506ce05962d88fb3000e30a2066c80b071610e201ed1b914fd0076547803d14fe007406687d702bf270463c94471cad033600580cd02460ee4592827d100a0edc2b793cf0325048e0a4814309ce15ba066c809007e415c1f48226807f1144057865b0ad500f6005801d0fae27045e08009019a202c9c08a8f007e04442b3905709ae00f499a89e10cd900f601e968e8223035433386650cb6044201fc00b003a00fc066880b151e0ecc2b78d5120ae47bc3eb89c118f2057cabd80950245057e82b9464822f05f41a580fa8223202c1d993811dd615945b889b924d6129402083d902ed033600e800b007e03543eb89c117821c0c39b8b25169a1cd40668eeb022215bc9a4840920ae1004118811710c21bcc12a86650cb6570208bc70124a20e3207dcbc7022d03363eb89c1178203241c783c302fa045c1a584ce8193291c4d08a36807f03540b982531cb10076005801d013a059200ec01d007e027623b87d6807f002c056865b0502087200ec00b0fae270463c8bc113860074402880b0cca05cc064809d081200fc2b7409d984e5424a0f86152372460c72b854510f61fcc46a8fe9088233c404e868e807f202c1d9800b1dd6159493d92b924d600fc25c40c9946e291c51f9197148100767028009001600740b988032702430426c856f1dd64ae406693350ce213ac01fc03f13e20f0c0e5401d803a00bc26d856f1dd64ae44d9401d806209fc1c9843908d63bac9a4812507890026004922f199220cc3e6801d184a051c064859d2165032600487cd003a48ac00585c301f6032423140fb80121f3400e8b35199248bc6e88a850e0646ea00ec009053a007432f40c986ae0f54180809f111a12142a28a3105ae149a00ec00919921c0c917801d164a1cbc0a491bb1509007600590f8801300742d080c9001220ec298815f0ce90026064801d01f6068c004865e834740ec81e8421014a021c6d480310b420a9c592824d0dfe1bec4de84b5068612b49bd95028013007407d903b019240f421080a5010e36a42d081a30146002413141a380624e0412583ff071a0d0c15684b7015d03ee32f8a8f019200742d0800b0c1241d407d8293054e37748418061010e068c72c42a7889e07c49c14293801628c207dc01d0b42002c30482ff0016032400e85a10c12420c2278567010e4e0433e8421101609fc05287db02da0ffc4e0803f1782374c14940c9819203ec00e40c98cbe00742d0800b054e40ec7a9808706fa396459280c91bee0ee413e83b70d0a1bfc4de84b50a6a0d0c336915909590ede82b86fe86fb2a3c1be85b900160ed63048b9086fb00741538f5308121684005860905821a5a1bccf1f0d190a9e547801d0b420a9c1bc82c1001640a46fb872f0d0a168430490830cf6029412686fb0ea63a521bcca8f001618243ec89c1165e2f044e182a7003a168406183790b723ab440a85ff06f645f430d8a51000229a21bdd059015d0de61fb80c99cb24e042d084c704ae03221b3c2d30d4e0ca68f780a4854f) (ReplayFast.packedGroup 6 0x30ea0bcc173001229f454484170fae27045e089c916d226bc4e18bcf184e292c1e783d11e5e204c6cf815f022614fc30c8f731baa33040bbc49f0f2a09b47de415f8c96057a0b9c7d727da27020b2c3af0916282c72c415f8d86423a0adc9b90081048e25584ac82373e3c3cb41138a7e10647704111815e0b4c17a9381006216ec08c896a8207074c12e4101985230b4277932e81f31cbc316880b0c820b4c9c040ad868602fc25682d302321d42051ca87151e028c0568a890cbe1d5c3eb89c1178203b63e8953281d714fc30c8f1b01c7179c43740ad815a197a05fc343015d02b65438a8f151202b405f800914fa29ec00487d713822f0468a85ff01c6001c3eb89c11782345430c907702c227245b4875706d603ac1888c73053e5272075c7d713862f3c4e08bc11a2a186429f907702c21d5c4e489af0e122cbc46c8a3114960b5c15482e11eb62c5c43f8dd510a23fb403487d50bce0be413a826f1981038e04e880b015e12b49c083b30712554c08f82fd094601042dd86f104ba2d22056ca8f00120dac54480bf015a034e4238aab146a19e400387d91a16270c4e489c1037a06d4064c87d135e2f0400e40bf95122a3c3ab87d71386270443e8bc120ee4a7c1e18703246a47da056ca7b0fae270c6138334814b002453e40a3a836197a04ec62f17e5015604e929e803b345483b8757247a058405f400b8202023c84c40098cbe00740058055014610bc004872f1e6a0b1440e86fa8013002c0048011003a01540518b3515121f644e48b69150e0e543e78cca81470024541800b00aa22340088a7b0fb6270463c919503b501560058009002200745188a8f00aa298c16c80a314f610bc81f8bb3033e0e5c3ed90292be5028e004800b151e015454180110fb627045e08c79014618140bc8eac814701545318009151e002c51880110fb627045e089c311b2034c16c801d01461ce435f880b072e0bdc0d786a481470074004848f1e6a06e41454055801200749be848f0e7201546d18a7a80ab002400e937d091e1ce45418a8f001600443eb89c11782015434c8be71c461d4c1e18a871d9a202c9c0843109010156004801d26fa123c54187d713822f044e48b690e722a3c0058a31002201544058a8728d64e049438ceb1a0e33ec14f8161086221fc22180a2812f06bc79d406380c6025c06740a38ad2021e16d846e808710fc55c401d803a1f3432f804314fd01660da922c80872a1400e8009001600443ed89c30f9e22342a28d491dd90076547865f008600740058009002201640438a31150a298c16c8a830b1e19dc2d38260810f021c02c800b001200440218bd90bfe2672043c01d00b240f4210858f0ad6010c0518da90016002425680ff2a06016c57f81130fa2093422b8ddd0b7239c41cb875314c63dec70340598016002400887db1386236402189c11782067c5188059102e2a1449586770e52202c1cb8c4d14c629fc16c90191be2373c7608549036a213202cc0091b2d010e547865f0086279c60d800b00120b52021c043014a181400e80590b1e00240059031010e0812052c009150501660218009001600443ed89c117820ef405082a318f2270c5188a8514fe151472b86c119e219dc2604043803a00240058055010e010c2c780592079010e004801d00aa010c05240878b4a113c2b59381010e115a052c009001602b202ac0d5091e1ca440580d92701010e00585ff095a046422b93810856086201fc15f0fb50076547865f003a010c00580090fee00447a08a8314622a145318a7b0d9a0b644e189c11396309c46c8bc112ea3d44af986d91256168c3c685a712aa19dc9ae87251a19007632f800b0012004400e80430fb627045e0803f00aa02942ff833b14c63f148218c29078607d43a982c712561ca440581230771029600580090191015632f800b0086007401f85ff0b723f12021ca8f0cbe038c00480d5091e1ca402a801d001600440218593014a30a43a99299098d02962c986050c32186c3e88ad5147629543ec82d70cee07b44e189c115a634cc43f81b51e91010e00580090022038c06a848f0e521e3436c8055003a1fdc3ed89c11782029440992ad0ea6202c1cb93810976045c0218a830fa200445188a8513ee1f6c4e589751386309c23f8a4b05ae46945d981bd081233047af90f30d21038e32f800b001200445ec9031014b00247a08055951e002400e800b007e126419d80a500aa197a052c0d504aa123c0bf872905a64e0a02ac009003a002c064803f86f612b4057859304c90076547865f003a02943948055007e0024005801114621f6c4e189c111b22f0463c80a1077a29ec54288111506038c2d382f7072e202a071c7c3195e4022052c0090016015432f801101c501560528055151d029601f801d0012002c93387291016048c1dc8de104fa0a1c1db856f0ace0e8c07580ed16961e6c11a954280ab002402a8009007e028c1d1801d001600443ed89c1178202942b7905705a1029600580090022028c2b28087184a40c428396b305b215a202ac05507a900fe00e8009001600fc394880b27020ecc32f80d9096600443ed89c118f2040c00887db13822f0406c83bd01420f0c3a98ecd022e02942b5856f0746415c26b870104aa0e2422c957b0a1203e2052cecd014a044208bc4a90df104461d183251dd6)) (q (ReplayFast.packedGroup 6 0x6c0db405580d2007401e80510b7209ac36286c90aa9014601e85b900aa01441da8a8e80ab16e454786c917210146034801d001a00f42dc8009023a03740288b91156a29845788a790a7e4e32028c1d3023a1b140048343095a0a2c0478e750a1500f6006801d00d200f4397929f01624dec02887d10b5d014604b80f920524e041d9842d16ca12f45de403d801a1f44034800d0b2a00740288609007a1b22028ca8f00a200342b9806908be00247d98a8914fa2a1c5258a31178e19fc3ec82d707a2270c4e489c11832457c5b48bc10a8227fc20e86b080a301a40068595003a00f40288a6115e228ac5be949280a33ecc5438a4b2926285201ec3af00121b1408e81d30a16023c6018393220a0ab460a8909021a010411781710b1611cc3a390990d55003632f8069003a003402a803d013a001c397833900ce097c028802d0a5610b406f84dd227e12a40558337040e390a04ec65f000e00240338a8f14fe3ecc5448a7d150e298c50a87d70a7a19fc63e8d5f13923c8c5df861f16d20b9c0d240678d8a402c0e98fd1029239d45f9880480ab00f400e806900aa1cbc04b929f00ce3b7c294830280ab197c01e800d003a001c19c83af01920c24183825f010a06a40e684cb0d72049402a403d8cbe00f454740978e5e1b14705835c807b0a6401e801d013a1cbc034880b015a0e5c86387d9138623645188a63048a373c3628096807b007404e872f00d203e494f80b10ea61f644e08bc100790276004809d14fa3ecc5438a8914fe298c29e87db138627244e0887d16d22f04511919720ee4064494867f1832308c1bb8cc4813b003400e8069150e2a2453f87db13822f048cb8783013903261d78fd0813b3eec9fe85ff0786027494f880b07624e04295842d09ba128c17e82c503ed003600e8069001a182406e811d0d910036006865e815b14ac21680d2801b2a3c5ec80ad0b72007400695331d5a1d4c2ff80fb0e5e1bec37c880b05a609f40188143095902b60568a8e81631cbc37d82c506e240a2056c00d003a033407c400d803a002453e8a8f1f662a1c5448a7f149614f43ed89c11782465ca99800d1462008e16b8c18801b0ebc02a929f071e441484c8743182a0ab400684b70181007632f8069003a03240118a8f150a1f44003800914fa292c06e8ca11cc62c947978101253e19dc29f8a631dfe54ca011ca8900d2007406485950ae6192c00487d9138627244e08c27135e2da45e08a7d151e2a1408583111e5e19dc6208c3b004610f40568a63210224ac40a89ff0bfe0f342c5908f01fa02c401280eb13ed02b63ec89c117820dac056898b102a204c088c1610a41042e5428a8f001229f400e80c90fb227045e089c916d2270c5448a4b06aa2c7c53180ad0a7e205433b815118750326547865f019200247978a7d15122a1453f8a630a7a1f5c4e489c116d22f0463c877f210229cc33b8c3f21920b9c15740c98192197a00bc017023503f658b8dd51686127c27d40c986d600740048a7d150a29fc3eb89c913822da45e08c791e5e46e40648007146219dc5d88f850a7a205453981bf0a41034e16984dc81930ebc94f8e590e6e0464088910513061224020401d80d2002400e80c90cbe2a3c542845f0c9629f47d98a871512087c53180ed13ce27944f4897d183621f44d78cd71a0a1f645108b870f261e54270823b0472146c10588ba81932a3c00e865f00123ecc78f8a7f02be0abc5318bbf079a0b9417383cb21910076547821f001203241b58a890cbe034c5438f1f150a3ecc0038a3101fa1f6429f801c8193087c03480c91f662a2432f8f1f0ae6117c325800902162ab457087d71386272461389af16d21a443c98c410da6106423e851b123224d2085ca85075e042c83b89e712fa306c34987d9035e532a085c3af078647dc3e88237246626544be8c1b17261f640d78b0481930324004821f06d6197c5478a7f02162a147d987d713822f048dc8f1f150e001c07e8a3082173ecc78f8aeb155e2b8ca4c8a4118fa001c0858d0912f630a44ca89e705b606f430f92330a0a3d8a00ec9c313922704613887d19e226bc5e087850039034e0698aac8193032432f400b875e002a064c0c9253d05ce82d8a7e81930324547400ba2a20c1c1ad800a81931c0c78f836b00122a1c5448a85055e1f5c24385d9138627244e0819904da03220b2c5ff1b55057e7d98c3480d3197c0348a8e820302fc051c2d303c501a60518a7b0fae04040b980690b721f444e08bc114c60f345449081062200243278a7b14fe097410084f680d3028c53d81010fae27045e080f91e5e46e453f87d1014629ec08080f9001229f43eb89c117823cbc409861902e6058429f872f13922da44e188d914960f3c43f844702be10246498069253e28c20afc72f001229f481286a3035e09740e980070faa28c2080c00914fa2a243eb89c1178227244d789c3179e309c32587f7150a105c0b9810114c642041e68f2f102605940af81130a7e18647b98dd502ee3c6a0afca63079a1f5c4e08bc1210227245b4815e82cb1f5c4e08bc12102105c4e489af13862f3c29e912f1a3e46e44808f731baa25442fe849f2145011663c853d20823e941ed877f0089040654281730786002453e8a890fae27045e089c916d2248c1b58179062205940038f2f102604040b08c73053e) (ReplayFast.packedGroup 6 0x1f5a06ac7db019b0f744e140c9815e0bd42dd40b9813e460a053c36d15a9015e02b8a4e814b0b7c33b89651e46457c2a080a681470cec0354077964e31ca035c663095a047c0204067815e12b475d95ba801b296c52082d71dd9002e29f8e6e8013197c006845b0012002c0068a31000e01ac53e80670fb6270c4468bcf139625d44e08c790d12076c16b82591a1101ae005800d1462001c033888d001229f4541853f10664df453187dd05b2270c4da8a870e5e3322034c60700ee194a033c65f00d2002c035800d00121fdc0088a31111a019c542409d928a45c449d40678fb6270c5e78a7d00ce14fc46c89c102262a0c2d48a4b273a156c16b8677132e11c46f8881e80d7197c00687cf00160034003880f001201ac04e8ddd0f9a1f742f889c3154e24ea04ec83301a901ae00687cd1e3e002c0068a31000e223440780090be201ac9b98ddd162101ae78f80070fba270c4e08c27179e008c0338d33070e0b5c16e920f00d5008e5568023149d002e005865e80af286470a87ef17f5002e00687cf001a1f34006888d014a14fc00580570e5e284404e87d7138624e454185db190a10240ba8495254e29fa04ec00b25ca015e3eb8057001a223405289c3150e14fc05c8a4a80af003444680a50a7e015c00583af1b1e2c1c3ed8949139201845b4915103a632e202ac18500a9015e006800b1422027202ac67f00ad002e00687cf150a002c006888d001229f429f80e11495002e542800d0f9a0ebc0528055150600340058033111a2a242eb806106120ce405187d7139625d428889c118f227245b4853f149608440cf8a7f0186194c148813302963632051c00d00aa027644680090b51002e00580698f9e0032005c00d27ae2a14006888d014a002c543853f00d1002e5438a6300aa0024006888d1512029429f87d71386309c6668411251206bc33c8bcf02260ebc8a88b0500c24e742ae8a550bce457c496929f233a002c50f4055801a20cc8e9800d0f9e2a14006888d014a14fc02a8a63150e01a627f8a4a80ab20cc0d540458bb60152006c65f151e011403486d9001a002453e8a830b521f5c02ac6050a7e270c4e089cb06b22f3c49c8bc112ea02742ad85c510f62c541f9820c808b01a402a800d0012011406480cd014603e482180ec81f31f4406687290d7e333c3278f3b0d4629bc787842303160cfc255880b095a148c059834c81db015403480c9019a298a064c65f0012015403480450192028c394800d0022298c82186bf199e193c3518a6f0846062c25584ad0bfe2a3c7a18a4a81471ca48e9826b01463a42022c0450cbd032602a80690e52036403480550e524e0a022c0c9150a0154547800d150600243eb89c1178219dc4e48b6913fe272c4ba89c314fa0c443c680ed027e011480e40ed801a2a3c09f8fc481d713cc4d340cd8e52024406c89b927020e3c1c983d9049e0104018833f0ba50326547800d0012032400887db13822f0459780cd0b72377453e8a83150a292c5188a630cee0c8c6f88e5d250e4d7a066c009001a032400887db13822f04034805514fa2a0c5428a4b14620b5c06683cf07a219dc3ed89c11782270c943855722623c8a066c729102a205c3a985ff04464a642dd40c980d201540068009019229f42dc8a83150a292c53187d70cee0b7c0f68fc51e462704307860b0c2215042a18b2f26be029c9c992ca81931ca494f406980d2197a04ec5ed098901a6547809d00d23c9c54340b18a7e2f9c2ed8d36813b2a1c33f8a8f013a1f440069506813b2a3c0528055013a1ce400680b1019200443ed89c3139227045b48bc12062292c518946b05ae1d942dc893b056e1e8c50a40c9801a027405280b100aa1ce452580c914c61eec6378a1481931d945258055013a1ce400683af056e2c1c50a80c58fb656244e440b1833e292c53f90310a7a1a744f389e512760c4c60b409d8cbe02745474057938624ec4e48b691382015c8af82e10555027604e95fe808b2f0443d8c79179e14f45398fd5204e24ec7778b1718e60b9c1728045112e221c18b80c50ca902760068f41001201a430786111e3e29f45438a850eca1f5c5df89c31392270443e8b6917825274a35829f1f82025c639846706ee08f47ff4097a6be0542034c00d1505015632f8055001a123c79a8055001a123c547800914fa2a0c5448a851e5e474c0088a3118520e6c3eb89c916d230ec4e08bc10cee184430788150c260c6c14f82d918e5015632f87d700aa00345478fb3091e27045e0801d26fa03b202ac7d71e3e00345478fb30012270c4e489c1184e21f45b48bc114fa2a1c5448a85043e1a3402a8fbb170e47d424381530d660dac0ce8267047d01565418fb3150e2a245428a630e9a1f5c4e189c110fa2f045c38e5d210220541bb823d162e3f4c8db401d951e3eccb15400d8cbe00349158a8f001a349400680091e3e015400e8a7d0a7e459c0d940678a7e179c8e340558fae003441d89c1178240c42ff828a80a32ab433c8aaa807b047c24684ac803b4dcc006c65f003a1f44006401d807a16e402a8ddd003a3a040288a612b2e28aa028c609178d007602a8609007a3774034801d001a0144397859500121b14667880b1e761a8c1cb8df711e206bc2118cf3028e019c2da809714961f644e091a517823db45234097955e29048868a0680cf)))) (q (q (q (ReplayFast.packedGroup 6 0x1d2408c96810959077e35f803d0c6e0c5427e85ff09120e144098041043a1d4c16541dda0ea012c03381d182b60b22033c7d10b1a0d0c033413f8fb228c409f80ec8097012c18a84e2828b1d240a287a4821b16341a184e300cd02a610b8a7e80df02a49108cc080d71f6c0868948808b179429f8cab07b9003e32f8a8f1506003c0e88a7d01da1f6c0ed8689256628c44e18bed0bde1ffc1cb827713822f044e589751f860d645e7887d06d6218c178821714fe0114543946b0cfe1d94711806a808b272c4ba89c3179e1e3436c80452396024426484cd12d619442b185ff00c201bc06089f705ea229a0e8c1d10fb6270c5f68a3103ba077c07641dd82fe00d453341b99ed207ac60f406b936a01ac0dc8c730a82249c14d8cc483a328ec0b5834f14d9003e007865e8373399c15a81dc80d7270c4e08bed1782399c0dc400f951e2a0c007904314c6076c3ec819313822f0403580ed13822f048188a8713862fb415a89c1178227245b4867f0eca3d8c3588a31293a399c830829f1fc901ae2c487530ef2204c2ff860500d5072e0848e2c8373418415a81cb1981003e0078a8e816b06e4abd400f816a003c3ed89c103b60b245e081931b2e1afc3938f4f0d4a052c66784fd086207449b480312c3202ca0a3c7530b1102d600787db13822f040ed86bf085e3d3c6cb400f946203b454781db03261f440a381e3150640fc2188429016a003c381874903e218149db89e52061003e81f8431085202d435f8ccf215a0b3401881f1001e18143118b63206102d635f87270296062c6679369001e586405a41e38d7e3d3c7a994d113822f0454190310bfe18140f1862f0e91078e66784fd0d5606bc0f140699c5a177c034830a83e304641f541e3870a15bc31b80610676125c67f41dda0c23302088cf631a0e044467541db801a197a0adc03d012218b40ad41cb9cbe1db440988150c1e4ed2004c00904f1071e0048a6a837f002419841bd801224720ddc0090af506e60048514836f00245c141b580122e820d9c00928ad06c60049038835b0024afd41ab801252220d2c00909e1068e0048aee832700241eb41858012297a0bfc009156505ae0048adc82b3002457e412b80122a8207dc009158502de00483be811b00245734087801229da006c00d150901668bd8c890256316200acb1b088e2044191400d80122a3402c808d0fb2270c00a8a31111a03842a88087001a03ec56c400d8db228c444687d913862fb45868677184e05e401a89c1165e27245b48193109221cc43b88cb0f9e003452d87c31e9206d40f58c710646220c1518242811b002400a80331462223402c80e10aa21f644e18a8d010f2fb46528e2d05622b5a00ac0091bce01640708a8f1462002454687d913822f044e48b690cee27fc4e5897513862fb4613878d0aa205e4895808d082a45ac04380150c22195453f810b17c5021e0468551010d02363ec89c317da399c541408795061f644e18bed0cee309c0bc912b005224bc43b88cb10e6223c4e08b2f178227245b4841513a2330401a928513fe24e446c86111852205c6838a8714c6292c3a983c302b2090c956808702d605fc50a808d0145021e004803514c6292c49d8185010e02441f78515016d064e38f85f31ac905fe2a585df093a17220b5c7c302d605fca5740d98e5603620c2c5df067905fe0dd81b1176a0aec1fa884a802b19dc00a8ab882fb0cfc060405981c215443258a3100b203b407d8a88801b003438a89c480b30164019817d194a1f34518888d17b619dc6138bed17260bbc250417d80b228c43e680090cee2234561854502ba1f72080c54520250166004864b01c215440768059265603ec79f8af681f719dc3ec89c317da3f8461387151ae6271460887fd0a7606d409e843501d1005600a80fd0f8603ea00ac9a90fb2270c8958bed1fc2005202cc0ed01c22a3c3ec89c11782270c325855100b228c401a82b114c62a1c01e8091095a17fc24488170566010202cc7d913822f044e48b690cee27fc4e18c2717da05e463c8b2f146204045868a7f00b220920bcc7210ffa09cc34941778fb227045e089c916d2270c0af83a10c05057e5f68db50cee27fc89588251e36463202cc9d11ead005633b801500b203ea080c6770a8a24ec16e810080ef01dc8be415d8012270c15c893a82a31c6c2f48d6482971ecc98b86f8828f1f6c09fc9c3006a298a068c6fb01a21ed415282ce8267035c110411f8ff244a208dc13d0d2614ec4e7409d8a7e0272089c71515b1043619989c2806f00246f34017806e0a5400b40e181c2197a077c5f701dd01c61d285f900e2201a00ac7d713922da44e08bc1250a27fc4e18bed1fc2248c22480fb0a8e152461e87c3021620946ea851f1eaa03f4433834b0029042e30f8fc502ba37fa070c0e114f90406678928517da3f84895803512721854586917d19822094772884b07f24c1202cc5470a92016207ec3a51d862fc202cc02919822454425841b00b103ee3eb89c916d227045e0928513fe270c5f68fe118f223647918cf114e60b5c16e90c9104a16041f1889703760d248c44091823239b404840e181c22a1207cc3430b2a14c4336902109590386518800701c203b60048a8c81c31f5c4e185570cee1f5c4e18bed1fc2309c4fc8e2719823da479182dd21d20bcc91640cd819a) (ReplayFast.packedGroup 6 0x270459789c916d2236452582d701fa22344a28151001a1a2453f8545004e018c53d809b0bea27da008c7cf000f197c54780070c120044325800f146203b401a818714963cbc53e80e10fb20b5c3d0885900e20572070c609001e292c7978a7d0c9204ac099403581c2001c3048011001e29fc5258f2f0c1a00d43ec859d1392270453d8b6918f22f92070c0110b1a00d6003860901da28c40068011001e06945448a4b1e5e30a40a985ff20ea1ba40574007951e03b400380fb06221f443ec8a31030e00443258bc7138600d45f68bcf01c21a2453f8a7d020a47cc08640fb81da28c43e88007001a004483a87d9138600d400787d913822f044e48b69062200445448a7f14c600fc53d8111178e260408583c3018f03ec08040118cbe03b40078a8f0022062c5188a890fb2270c4e08bed1782418c4958a831cce184406381a3a49e292a0c5c7d1151e29fc00887db13822f04541800f18f5061e0078a8882df1cc4169862d0c8102b639880ac82d30d0c312863282bf0f348c6415385ae1f6407e89c313822fb45e08b2f20c6493c4e8807a82571f644c589c313822fb45e08b2f0256493c4e88b16823f38b43fd85e51551031e8838b1720da2d0a03dc98b02a22d12031c1e7138627043d0893b165e1d7403d8326804f43f406387dc80071f644e08bc1029e375449888cf162e24a443f89c916d231c47a48151135e270c49c807d00c6009c2f5879717e2146c09784470b96000c24e41058fb2270c5f68b0d02a2418c4e08bc113922da442f89af1272236403e875b178e262c40981611686330443b887312062c5c44e8927116e493c0a981e9053e04147a486b303821f0434082f705f6127408f410d93822f043ad881302c2270c5f6906313922da44d7801702562d0c552871b1af2054c63940178eb6204c0b08903021a0f4c14f9661002d026e16b809a82bb1f644e18bed20c627045e089c9135e018a099cbc70eb630a40b087d913862fb483189c1178227245b489af044a496409983cf211e1ec40314133821a04ae831822524b22d0a086c1611206259c31083d2820b1d6c5e38c290c360f4c3b181e5002e403423286b680c71d6c9278062820300f4316804081f70dac1478d3f18e636c206ac61f079a205a04dc87710e62d0c45b806f03820aec428406f83d631c4193809b0ebd01a654982eb00d101ae2f28fc70139018e5a1884f0c861e5a007c00f000e197a023c1b301f604ac022c10b02d100ae0af83a1231d008e39393690f6d00565f6906b0899003e32f806b001e28c4019801500de1f6a00ac06b001e28c4019888d0f1a005400587cf008a008a00ac015001e2234518806b03b641d401580330f9e011c3ed89c314fe292c33f8100805700540ed907500d6018c1ce802f0056062c05aca7f149629ec21b8a14802b003c518803303b61e3403587db002a01be44680fb0346151433f815c802b1f6c4e18bed111a1a2400a85ad161a1f3c3898a4b00de0b5c05a854d136902d616b8f5b109626dc17040958bbe2aa2035c7cd001d018e3e7800e809711240f04047957a296454d8047140901162f2806a802b2b5c55e85df0c0215143ed89c318362fb449c93b71b862d9c2e284c32395003e32f810d002a003c547803f807e29fa007c10d001e076c51880ed0f1a41d405a4015951e28c400a810d01da1e3405a40159462003c022858d0fa2018c086878d002a03b41b287d913822f0458a87d913822cbc5e089c910be00840a68a7b1496285408281e7029e0b0c9478341012a0f844fb4015801e1f440318133021a192c0ed804b002a03b2031ca31001e076c83a8531008a04342ca8631037629f429f8ca913ee061c3364045951e28c40318133021a003c0ed80ed0f1a05bc3ec89c301aa011453e40d586d603540dcc9f7142a03146968311139227045b48bc1022103562c6872726d2035494c90df2772173cb0c416f8f1a030c0b78181819a29f20b7c5990c4e1f4406a80c5942a292c0628a8681ab4da446b406382de04cc086800f01da1e3403180b58fb6270c0ef8a7c80c7035432587d1002b076c35f89f714f6292c65a82d7138627244e089cb01fa25145b48bc1165e226c58a814f13a221fc43a88a90302018c2238b1b002a1d4c947832320620d1404a83c30e4e140c27e80b481ab076c3c680c30096035453e416f9462003c0ed810d02de03b40dc85e50a7e32a44fb41b9a0ea29f20b7c0ed03b6003c08681b920ea04cc53e87d906d6270c4e489c117da2da45e0921b142a1c0c1f28a8702de4da46dd41b9a0ea1af429887d10eaa115402081e301da1f6c0dc8a7c83c71c9c9d541e19002004c0f282970d6d077e5e78333229907763ec8d6517e227244e083a116d22f044b2859082df1af4633410d8cbe2a3c51880ed02de04cc1b5810d14fa1f6c4e489c103722da45e083110223044454341b993822f0481889c317da496459789c916d2292c543946b05ae0aa44149061136a3f940dc8cc082df003c0ed81330e4e18b487f8041091a0244256413f8a6205ba088c67f13fe0442099c13f0cbd043632f8a8f001e076c09f813320ea077408687d906d627045e089c916d20af41f28a8683a30784b09414599d62af2099c1d1021b41d43e8858d21be0d0c033810d015e05143138ebb164204cc2c541dd8fb627045e081dd03be)) (q (ReplayFast.packedGroup 6 0x2b600380eb01860004019888d0fb2270c4e08c790f9e02b49ee85d5019d03f62b78429015503ee9f0800681d7012c000803301d620d483a80fb01fa0004446800b0fba015410a89c281fb16ac29888350a5903ee00385ab0a620d4c2cb86570ce903ae025800100661e3444687d9138627244e08bed12722da463c80eb01f62a0c53f85df1c5a1514300917b14962a1c4da85c5063e1b74a4e40fb800e1af41a98a6f1c763aac1c18397229e2ee428b8aa881d7001c000888d0fb2270c06193dd01c30f7453e40558016015453440cf957215141b740939492024c536406985be01a2056c00100661e3444680cf0fba272c4ba89c1165e27245b489c317da03345568a4f15522a4416f906b00d1012e0008033194a012c00080ad1119033e0668a66815b06ec6b2404b8fb203840678001006602b43258ca50f1a223407587cd138231e44e48b691246217c4e1887d150e27dc50a8a7f14f60484593804a81d7001c41a85310b3a24cc7fd40e1800200cc05980ac819f00040198f1f015a02cc3c6888d101e033c3e687cf00ea01ae0358a4a80eb2924534807514c9033e41a853111ee11b48e7406b94fe01ac4fb40b3a94a001a056c001111a329434a8d6480ab270463c8a4914e20154533409f8fba013e4e18bed023d00d60bc9112800303b45478001006a298c5448d630fb100065478007009e16e40008a6314960b7cacb8a1518d251d2027c035013e013c5318a8703760772027c001013e00d454387650d32013c83a8a82813f1e3401a80010d121b6404f8a6314fa06ec29f8bf11aca1f641cf83a11386270460d91cb17820d8c58a815f12ca041c1ba809d10fd027e00087271b46013e01a87d1007d00d65478035009e16e4306407f950e01f4544404f806a1f4402787d9138627045f68bc114fa298c18e8a8914fe2f1c112906513023c6a027c00700021f4401a81a50fb227045e0892b0bfe013c83a94a5015e12b42298067a04219c2027c1d70eb658aa01aca8f006a0b24033864b0ae6027c03380350b7200043938bd9009b0d0c2b9864b2a663ab45e587530ee2088c37d86f9211e0b4c19f814d00824e2c1248123006100d600387d10622019c01a878d00021f644e189c913822f3c5f688f312462f0463c807f18d2008c06780c314c6259453f8a7b14fa35e406a8449287241e48f9889700723754660804f009a232c1cf82af07023e5c4ea407f8fb227045e089c916d2270c43e8bed179e019c3258035013e2a1c8188d790eca19fc6758f630c3e29f4611829f110a20a48f9892f0b22126c3734023800e14c435e8727015a3d3c03c85970d4a108c01881cd00fe18b40598041022a008a04fc7d9139227045b48bc1206221a45434067951e000401a8193013e1f442dc87d9138627045f68bc1281a54cc7b187030ea6019c54385850df5019e00080350326027c3e887d913822f04a99875313862fb4a0687030b723d8c35e806701a22a1a033c007000231a4033409f800e1f6c4e189c117da2f04a06962b0e061d4c3b28a8718d21bec37c80d127ca1af498b406794c62a0c5438a7d0bde077201aca8f000e027ca52800120ea019c3ed89c117821e3406781a718d216e4a998f631e32264452c80351409033e3ed89c117822724491864b14c6259453f8a1513ee29ec6bc80d50892200204fca8f019e16e40c980010fb227045e08f63102a1d4c04f40cf8002064c3e887db13822f04b1587530eca027e2c48a868137001c2c68933021e40fc12e4099886200bc3988127000e24dc08186a8811b554c34384328023003400840878eb6492a000c00101d9005600380af05ea0b4c36d93490e5a3e9ca954001951e2a1400086770fb2270c4e489c1184e2fb45b48bc102f200545318a7f01aa105418e8a7c802b001c3ec89c1178219dc4e48b6913fe4a144e18c2717da05e44e5889b225623cc0008a6302ee005404d870b14fe035458b8415118e0e845f8813b026204dc54194a513ee033c04c80870f8615e41208381033a30f2043cc7911e619dc49d877f034243241bf86b1102215f2035c2df013e1f744e189c9138224ec5b48b2f18f215242a38b59259e3e541e381eb163643243588ec70ece03aa01ac7df16624b1a000ca85151e1f4401a8a630ae61f644e189c913822fb45b48bc1165e36d4000801501c2292a01ac7d1006a15cc0438159011a01ac0bf81850cee192c16f87d91386270449d853f01c30f2416f8bc1165e3a5c8808bcb01c103e62fc911281d300348a7840d22990386896908e81371f644e18c270cee2fb40bc89c11aca1ff48ae83a101d2104466085530ae900d601a80ec80e31c548d8400182be05dc58a8a5719da0b7c1e492cb0002251425f403594c600d45478177150900d601a80070b1a159c20494a506861f644e18c2700e2100c8ae8715015e2bdc07c905680e3001c2c68567294a0d0c057905701f23cfa035c08702b202340b58185035a19dc16f81ed0fb2270c4e088f317822cbc5f3881517963d8c72e92cb1e5a00e443a8001097e232c45188c10c7216fc9164035801e03b2008c5df0721003e5428a63151e1174541400d85d2001e32f80110c12001c518888d001e03b45448a4b0fb20b5c0a889c301fa2fb48318873001a01ac53e400d800e1f340038a3101da003c54480110c121f644e18bed20c6) (ReplayFast.packedGroup 6 0x2232027d3e7008e2232026cca5008f013c3eb401f8fae270463c80a713862fb40568c2713922da408681050cee2b6452a8ab907821aba00ac007220649cc686400f803e29f400a8a8901da2a3c0078a7f0fae357c4e189c10c3e18745f68bc102aa298a007c001001e036a00fc001001e097c65080ed01660252007c00700020ce400780dd151e013402381d320163f440d58149016e47c41418093003e10cc11587d7117a0742049c0070002003c06e8347008d01360038001001e037419c804703a6402c1a38fd1036a2dbc045801f2a56066c05b400f801e2a3c00a8a890eb63fba007c007002a003c02381d3201604740da80610d521024aa987d10fae270c4e08bcf17820dcc53e892b192617fc2de4047802a00da007c0070622030c04681c9294a4f9c547800f008d00e624482fd018100ae00384d70b6d009e5b08006802b000419c8015194216e45478027005600e407d80f08073001ca5280dc80571b445474027800e000407680dd19420ce4015859900721afc0e9908706be0c3c5c68703072e06240138d5c8073000401580dd01da02cc9c9878d14c62a1453e8a4b0cee1f5c16f80cd1e46270c4e08c2717da2f042a9946b0e060132015c57301da00ac01c8007000200ac06e8ca106721afc63481d316120d7c5c6830f08122a0c0a183eb016229f201cca7d00024e4c5318a851506292c3eb85ef1f8a270c4e083590c1e2f0459780a48057000404680dc802b0004049801504be2a3c3e88a7f016603b400087d713822f046bc8c7913922da449189c311e62fb45e7825f0056030c32583110f1a298c53e8a1512ca0354066853d23e600e443a8b171196228c0658a7b089250e4209851f112e055c5a1820905ce0e7c35a87fd1f2e0e02065c0070d7a14c42d58a6f004638ec81880310bfe14e2015c7d7138627045e08d7917da2f3c5318a8514fa36d44b280d5225648c200ac0ed002a1f44547800106721f5c4e189c913822da45e080fb179e2fb45318a8514fe29f46da80d523e6105200ac00701262a3c0d380150fae270c4e489c117da2da45e08a6300562a1200ac00700020ce43e881a7294a027453d80070fae27045e089c916d2248c4e1864b0f1a000419c8a63150a29fc4fb896501aa46a46bc84491b3e147c54387530196461c00a409d800e52942ce84e9126607cc0e28127059a08b2049c0ed01262a3c3e880950139033e37c86fb01a20b4c19f818f27c9027653f87d71506085c53e4095800e000412f833901122c8c4bb8287016e53c400785f52766008407e80f28127024c076406380c63242049c007034e003a046d3dd000d01e63eb89c118f20334552843f152101b6723811a80d31af470c40659baa04d2031cca5184e2a1c53d8a8500a707f453e401980323a72025c5e50129009e2ff87a4800303b4003804b00022234407802700d2014c3ec89c3179e2fb406785f100f217942ad87fb08121c0c35481030d45014e0258069004e0004446880f00c62a2406785f10fb6270c5e78bed127201e42f289490ab6453c11295a713ee1fec036806508121c0c13b885710e605d4451809d092a45d41ba805280f3009c53e4063800e012c03480270002223440780c3023a033c2f887d913862f3c5f6807100f229fc5318a1514960b7c0314079800e22341a98a7d229e0e5c2fd407187ba2aba034c0270096000403a888c804f012c000888d00d201c454487cd14c629ec5258a7f05be009a038c7cf000101a6038907500d101c6000888d00961f644e18bed20d217ac2f48069016601e453190651982270c4fb8c27111a01c454289c118f227245b489af0e2a1b4c436820314fd01c62c68071150901e60258a8880d303b4000888d150601a403c87cd0bbe1f6c4fb89cb12ea270463c8a7f14fa2dac69440798096000444685df00f21f644e589751512574c3e6819e80f3000408987d913861f3c0038001111a177c034804b17da24e47168bb90e0609dc0bd903f0fb627044e58b2f18f225d4049906b00f21c6c2888b43011a1514300919318b204242e283f90d063bea046ca5127e6063203cc1d7157e296c6bd8a0680d303b4003804b000203ac08980e704ba1f644e189c117da24e463c812113de5034381811f00d201e49a186a309a60232090c007111a4f7435d40e78096044c000888d0bea1f644e189c113962fb449c8c7912ea50345418a890bbe2ee40a887cd14fe067c62c80e70ba240048b9411f800e5034381880f06a61f442f88a83000e22342ef8bb92b4e067c1cb85c511120c1a08ac0cd155d044e0258001111a1f644e18bed021504364e18bed015a270463c80a7020a044a075c0070096000444687d913862f3c5f6810b03a60724a06870301d61aa2085c69520d1041e20f8ad8815b02b454c4105938231e44e18bed232a0022056ca9d10922a5a03ac7d913862fb4035c55920d1012e02580ec80ab20d429885ab11ee18a2025c00100661e34446880f015a033c02587cf00d629c433f80748097000401980ad019e0414025878d111a203c83a87dd0f9e0154035ca870cfe01aa082c001111a1f644e18bed150e2a0c53f85130cfe072a034c001111a1f644e18bed139625d44e08b2f13922da45318a8320d6292c543806914f503ae204924114f9033e3e68000815b001c00080ad01861e3444694a50301))) (q (q (ReplayFast.packedGroup 6 0x2b546e492948037001c94b857e803303b45478035000200643c680430036018c1648053800e166404491470c4e10c4440401b800e010c01a801b0f1a030ca5287d100f1010e003803500360064012878d0326010c65087d913822f0403193dd212e051c0504043800e00043c680c30b061cec3e8807909f22c8a01ac01b0032009401a8043016a014600387d713822f044e48b6900020c442c1816f008b00041b58110808700d4164803500360c440618a7f033e011453d40358002006401287d119421f644e08bc1006a010c40a875328d6235c0b44043994200041e180c50122354c0b44035803200943e88ca10fb227045e0878d0326023401a88150ea651ac39380ce806b29f40068ca10fb2272c4ba89c1178227245b489c3179e00041b58a83149628541f292b30bde0d647e183cf00ca2fc2012c00706b603ea00dc0190f1a030c2fa80350126001c00c811d0002006c65080350bea117c53e87d9001a270c5f6921b229e09dc29f85e5179e27045e08939183600041b58a4b01a201740a78b15004a186c58b88fb074d00d600c8001008600e401a4043803217d40008053000e064c08e80350e4e013c0488069019e258c0f79368806b001c35e8a6f1c7647ac0188119010a49249c3401b800e29bc2c1401981da00d400d801900861e3403180a8806b02cc0214019806a010c00d878d0032018c0038001011216844bb8b23120e0e5c8f5857120ae136c37f80b08033006c01a8043000202ec3eb89c3184e01440ad801880a31f5c4e18bed184e192c000806b02b632943fe813d00a217dc542800d00020dac234866880d71f5c4e18bed00d6000201ac01b0f1a030c01a80ad016e024c22f8ca10fb206ec4e189c1183635945e08a8519422fc449c8bcf0e3e0346006827700020dac53e8a4b222614fc0a78b1500ba04e4097861b0ac2172c0c18b16816f001c02185ab23fd02b605b80358086006c01a8049015332843ed89c317da000405480392ba902a60068ca10fb6270c6138bed00020dac01c8a85194a3c7c53e853b220605e407c40358092010c54787d713862fb4000803500d732f4aea8397012226e403540358fae270c613864b0002056c6529103027a01442fb8a85001a32948818f1f0fae270c6138bed00020dac01a40438f1a030c0568181003602a405680cb0fae27245b489c317da064c07a804315d228ac56f8a610bbe38b433b8d452baa1c0c3a9814a8087001c00d80a901ea02b40658ca10fae270463c8193000229ec0218bf1072e4a54483838d02da1784156821a8087001c2ef93dd0085032e003808912ee2c8c483839722061c0c65283b70add02b600d80cb151e017c05480ad0197006c05d800727ba0b2205dc007011200041a98b23134a0e5c02780b081532a3c00d80a9016e328406187d901762a0a05bc78d00c6001c0008b23032247aa054c01b009202a402fcca114fa017c65292b3150502a602487d714fa1f44036c0a9150501269f38006803703b4024806d0035024e0668ab480db001ca5280528093006c02480538f1a018a024c00706b643541cb86951979006e07680490036014c54740519556014408d4053800e000401c8ca5294a192c1ad820100a60d0c2cc9103072e02fc2568ebb0b160c1c18480d7039e2bfc297866c8073001c04884b102020b4c07b401b8002012401c8a8f194a3c7c365801b0b5614c424984090eaa10f43eb89c3184e1a447798bbe8073001c365835b003620ac731803102d2024401c813e80a7003465291030fae270c5f695d5027a27245b48c271e3e51fc03680ef1a1a05e465b8553214a2a6c0cc89b48093012404980b7151e014c02fc001004e013e003809100bd009e3eb89c117820004048804f072644141c783c3182a0fb440a80c102e21d4c01340b7800e0d6c00090d5072e47ac06c80b1994a440a049c0490002024c056c7d713862f3c05687d1121d02b60528053994a1f5c4e18c2717da5754a0787af00a606da053c007038a0c62052c001012226e4027806a8127001c0448b2303fe47ac06c856f07d610941c2402785ea1bd4013863a8093024c3eb89c317da012465290668093001c00080910092017e12b896b23d61cac32c4049800e000404893e700920d6c0279105071e30541f68167018205c417a805e8127001c9f38a7c8093001c9f387d102c629f400680c30fae270c5e78bed01262b1457481bf0be206f48f987210d16343c207887300924892049c7d713822f040278d9700d70004048838f07860f647e280410bfe05f2027c0070fae270c5f68001072e47ac06c8232801f2f3c5f680e880030004007804f0f9e0372031ca7d01860332027c001009e32843e7800e809f03b4003804f0392074c53e8007001e22342f28001067232f43eb839713860c3c5e7839880ab0d84003404f801e2234076804f00aa29f42f28e2080ab013c07680b3001e223442d810a809f013c53e800f0066071c07682a11119013e0038001009e003c01981c7194203b494b8b22809f03b4027806b000e03b40278a89150a1c5402a404f809e03b4007803300c6001c0768ca500ab5294076800f01262232027c0ed001e223402a8a89150a1c5402780b3012b216c1dd404f800e03b4027800e80ab003c0198055001e22340768ca50127216c2d6406b8fae270c5f6800f00d6) (ReplayFast.packedGroup 6 0x109425481171a32101a00dc61b07a2205a00ccca51512002e0008007007203a406c8091018a00c41c7808b18c5002606c8091018a4414051400781da00a453e800700160a82003c88d151e00640148007003a3e740158a15194227244d7802d1e5e0afa003c001111a0024014800b0036001c02e813502de007c01080250fae440c4e0839718f202dc05880790202109c251840702ca02ba012cac500fa2af2010cab500fa2ab200fc00700120064446805115ed0026014801d001600d402187cf0376002200ec00b000e02cc04a80350042002e00d8025005200746508f9d138624e401e800b00c606ec383871b0e3a2fc400f802914f900f60148025003a3e74650888d00561c7450a8a8f005b006c4e18bcf13822f045f68019125600b453f91f30c3e14f40d183fc805b293c5528e490f4100ae00c8a88803b00a400e87cf151e018c00d8172803b000400e8135000e0064446816f00a254ea014c0b3000d009600e870300360064000804d023e01ac08e810d01b61aa40308409084e554c3eb8101138627248f78bcf16d2020c877855e803b0064abf401b8002006400380250fa200740298029194235943ec89c317da1ff41cb85590b3222341a1801b017e12b40d2866f09aa0464086803101ca021405a4029803a0094010d2970255007606180010032001c01287030fa2006c02981150e361c1c00e8ca10fb2270c49c81bb17e209dc53e853f003d00760008019000e0094381801b00a6030c026806b0256047408680db072e04543548707084e554c08091ef247e2ab200dc88d034a0d0c2cc80bf095a00f4337866b0232134427a80c5021a00c402080e5010a091c078828c801332846b240078032030c02b801b000e0074025800b001232847ce809f13862fb449c80710ffe1c6c383871d14fa007e0618949027200a4439892f111e09c403940098012006c06f40098036007402b80190fae011c4e189c11396041c5f6893918f225d4004401d911a015c16480078036015c00c80c30f9e2a3c3eb89c113962f044ba8a83003a001c08a80a10f1e4b02003c01b000e00763eb89c317da0072003c01900ae006c02e80010f9e010c09a801f004230cc0034021805a109c21680210a1a097487680f9020100766708a7c800f015c00c80010f9e2a3c8c883c30086007c09a8703000e007402e913f0c8a0cdc8fc80aa803f006c00c8001027603cc09a806b00aa0e5c0d891030e061c1c3548bd1084e029c080401b80ae032c00d8ca1003e00ac2fa8049143e04cc52a4049803217d412e87db138231e44e1893917da02242ef8e2d0ffe1c0c1cb84fd022209ea015c0570196006c65087db1382007c4e5897518f2270c49c8bed1506002600c800106d6177c0048e2d18b201643ff86010a8a04bc45182770b8a130c42b401f911a0b2200dc0cb0112015c00c8001023e006c06b804901ea01a4381821f018a007c01582d3011a034a065c0e10002042c0628089009215bc21880ca81c3000408580c5072e040c044801900d6006c089821f020e32f42ef856f05a6023621284de80af03843e88ca1011a015c025800106d61f6c04f8a7d17e2270c29f8277179e15742ad80c982721334075405781c2023400c87d119421f6406489c900ae2da41f395c525650326000802501c21f440fd80ef194200644468a8f0fb227045e0892b0bfe0322070c08d004a037e00c8001009a04ac035811d021a0e5c06d9103197a1c0c0d886a90e0e554c2138bd123de0402021c0191b1500d600c888d1b15009600c87cd1b1500660768019101e010c3e680b30be200cc3e78035004a3284446878d01861f644e189c913822da463c83dd1432293c5528e15155a079c8738c1905c21ad417190c91b02185c771404380321f3c01a8025194222343c680c30fb6270c07080350bea009400c87cf1942010c3ed89c118f2223406f80ff143e04ce55c8437152d03fe00c888d000200cc3e78043006a009465087db138624e45f685df0ffe0e5c09981a901fe316453f40df949a29548ca8a50801b003431a400781be001a0a1cc6f000d04fe128800682773f4400341378a16001a09ac583000d04ce94a8006826331a4003412b8386001a093c4f9000d048e2418006823b0474003412189d2001a08fc1c9000d044e0ff800682234924003410f868e001a086d301000d042e59180068213043c0034105aa56001a081c977000d04064b1800681fb24cc00340f993de001a07bc00d214903d6955800681e7402c00340f19312001a077cbad000d03ae006911281d3326400340e7917a001a06dd2a9000d035ea6f800681ab553c00340d18b66001a067c00d26c103168f58006817747b4003408b8116001a044c089000d02de1838006816b0c3400340b18612001a039c00d00e502b61d5800681530eb40034093860a001a042c1d5000d01e60e6800680d7074c0034069838a001a032c351000d01761a98006809b0d6c00340438f9a006201ac0ed0032203c01a87cd016617c401987cf111a010c6508ca51e3e1f646b289c3139217942f485eb184e24ec5b48a191556293c5568ea5244e3a6c1718c3d07e24672021c007003200cc01a80b3111a1e34061835b000e1f5c06689c3155646a4556403581da001c00c8033194a1f3c446804d003632843ec8d6513aa270c2ef8397184e)) (q (ReplayFast.packedGroup 6 0x2c3e781370116026408490db00620214127801f051a08a4008400b818a02a404c400980061f3444680070f9e02f2001c0ed0012000c19c8005000e2a3c12f80dd001600340d2807f000a04ec1cb80f3000e1f44073810f06560c840258cbc801b001419c800701f6097a005c00701ba097c0798001011e0ce403580bb001601fc16984b0801704ec05487490262009a004c00306720014003800104be0374035813b01760e5c2188e532205000e004800300fe000c00487d913922da44d789c310fa2fb4000836b2a762bc457b8b7d1aca1ff45a092331d42492c5ff4003951e002c164800b0012003c0018a890fb227045e0892b0c3627244d789c317da001c53e8f2f149627dc925924f001a01ea001c00f0012002c54487d913822f0449586190c3618144e489af13862fb40028f2f14962a0c92580030402026a007c0090fb227045e08005000224ac2ff8a8900263684007401385a61cc432291ef018247e41c2400b80162a3a007c0c50031002e3e8800b0fb2270c5e7831100122fb4000836b001e17948a7921b229a411c13b80c8801f1f644e18bcf13822f044e48b69135e2fb4000836b1e5e29fc54488152c6e47cc42c80871686005a005ca8f00121f44009801d001e1f644e08bc1000a001c7dd8fb30bfe46e423a9075095a02bc229800a803b009455f401380262a3a00cc38f071a0464a28401380120c443e887d913822f040008a7f15123cbc5e3919b130230a41e18161018e067a007c021155d0026004800f00262a3c01487d880270064007c01d151e0b24004801d0fb21e344e080050026003c011806c803b00243ec8005003a2a3c3ec87d1005327045e089c916d2270c543946b149619fc67589ff07a2025a013c3eb027d00764e18bed179e001c00087d1003a453c1cb8399026d007639390ff01450026004801d14f9007e017808501750076002800100362a3c003800106d606e200dc06b0d7e050c0a087490116035200cc311151e1f644e08bc113922da4022400994fa002400287270fb227046d18013800a04c40038001151e28544fb8a7f14f600fc2248039033e43aa004c0050e4e04c43c687d913822f044e4885f000e00045478a1513ee29f46d180090fa229ec58a8a4b0026006c0a781e7042602045d7400f8fb2270c5f68bcf00020dac2f2853f229e03346b29047115a1334067400d8a7e038a002c00501d9002e0d28066800b0034005888d000a001c007825f00e9003e00580050fae270c6138bed001e1ff41cb8011035e07e2008c7cf01a1003e542902d001b002c019800c8017002c006c005000e097c54287dd1386309c5f68f1f194a00041b58d65220605e429d813d01d5002e01b800d0022003c003800106d61f5c00589c9138227ec55a8aab1c8e2a945b48bc118f23e1494280b900ed003e0008039001d00460068015000202440078169015a04b2007ca8f001a0014052805e801b0004002800d003a036404880c507260e3c48380d1065a02da006c001000a003c2c680fd1cda1f440fd90df0ace0034a86825721fe024c0b6400f800200243e88695000a001c12f80011aca2fc4381839723ca05b448380d0801b048c0908031049e0eda002c00d111a002c0028a7c801b003c002800d14f9003e01b80050022000400e8039009e003c0028001007202945474011806e00140088015801629f2008c001000a00e402787d1001f009c547400d9e3e3294000836b0fae440c4e18c2717da21f4aea85f90bee0032005c7d713862fb42f2800b0ff50036075817904d22ba45708ef32465002e29f85e500020dac3eb8cbd190a270c13b84cd001d0016002888d00320044100800700163c7c3e780dd29a235944e189c1184e2fb443e8a850bd617a4349817901ee06640cb8d330a8a17043768abc8017001400c8011040200cc3e78a85000e53444e18c2701ba27044e48b6917da19dc4468d650bd617a459780070d2605e407b8b43033234cc2a28a4b13fa01bc55f400580320044100800b1e3e00140328029002a007a002cf1f0aa2001c06e94d11aca270c4e489c1184e2fb45b487fd027a2a1429d81790d2603dc0ca81991a660014325811b0a8a05145624005800e53444e18c2717da03746b28f1f150617cc5428d650ffa04f42a8800702f20034349802b10e603dc1d18913000a117c20d402980163c7c00c801100ca00a404e87d7002a272441b8ae880533c7c3eb801513822ba45708bc12856341a005c0370032007400540198f9a006401b401f95c62ba403e8ae080330044003801f1e3e00a4542802d01ba359401585df003100b6032801480571f644e1865d0acd00a678f85730022154410080070fa2534406e89c31aca2a145f687fd027a309c34981790a7603dc42b854f033224ea00fc0110402001c00087d10012534406e89c3184e2fb43fe8a851aca17ac2f485df001a10242b380198b1a2a0a008d2ed194a00440198a8880232a2400c8011003e00763eb89c913822da45e08c790039007e00387d101b9004600c87d9139227045b48bc118f2004400ec007151e27dc53f80b9000e00041b58a8f13ee2a1453f8b15250a01da008c019000232940748ca50fa21f644e08bc113922da460d89c30e062a3c5428a4b162a1c8433b801b104a04a42f5803117e20e5c0088a8321be00042808257020a) (q (ReplayFast.packedGroup 2 0x6004800f0002000c3e7800b000a001ca6889c317da004400683952a6900461cb87fd0e06049a007c001000a006c00680c50e76049a006c001000a000c3e7800706d2007c446813701a2022c03c800d0352076402d400d911a0e341c7825b00b600ec092400b8f9a000a004c003000a001c00080330012) (ReplayFast.packedGroup 0 0x65f01da000400180151119))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h105 h110 h115 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3184 u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z4024,Z951,Z951⟩,(R u65 Z1670 65),Z2383⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨(R u70 Z1095 70),(R (R Z4093 u32 32) u96 96),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1840,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z586,Z3606,Z586,Z586⟩,Z1306,(R u71 Z2000 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3782,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R Z1453 u61 61),(R (R Z2194 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u123 Z3244 123),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z987,Z4041,Z987,Z987⟩,Z1721,Z2404⟩,⟨⟨Z490,Z3445,Z490,Z490⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1879,Z2586⟩,⟨⟨Z625,Z3654,Z625,Z625⟩,Z1339,Z2038,Z2771⟩,⟨⟨(R u1 Z809 1),Z3817,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1491,Z2262,Z2897⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3313 u96 96),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1027 u5 5),Z4059,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,Z2429⟩,⟨⟨(R Z526 u67 67),Z3512,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R (R Z1184 u8 8) u32 32),Z4129,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R u6 Z1914 6),Z2687⟩,⟨⟨(R u70 Z664 70),Z3710,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,(R u57 Z2072 57),Z2794⟩,⟨⟨(R Z868 u2 2),Z3858,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1533 u96 96),Z2281,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z421,Z3337,Z421,Z421⟩,⟨(R Z1056 u69 69),Z4076,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1800,Z2470⟩,⟨⟨Z563,Z3570,Z563,Z563⟩,⟨(R u57 Z1231 57),Z4148,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1962 7),Z2706⟩,⟨⟨(R u7 Z706 7),Z3746,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R Z2142 u58 58),Z2814⟩,⟨⟨Z898,Z3880,Z898,Z898⟩,Z1578,Z2333,(R u123 Z3083 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z959,Z4029,Z959,Z959⟩,Z1693,Z2387⟩,⟨⟨Z463,Z3410,Z463,Z463⟩,⟨(R u70 Z1102 70),(R (R Z4098 u32 32) u96 96),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1846,Z2541⟩,⟨⟨(R Z601 u5 5),Z3613,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1318 u89 89) u122 122),Z2005,Z2756⟩,⟨⟨Z778,Z3787,Z778,Z778⟩,Z1462,(R u123 Z2215 123),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u123 Z3255 123),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z995,Z4046,Z995,Z995⟩,Z1727,Z2411⟩,⟨⟨Z501,Z3472,Z501,Z501⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z633,Z3663,Z633,Z633⟩,(R Z1347 u59 59),Z2045,Z2781⟩,⟨⟨(R u65 Z824 65),Z3826,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1505 u32 32),Z2266,Z2901⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3317,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z4063,Z1034,Z1034⟩,(R u51 Z1754 51),Z2434⟩,⟨⟨Z530,Z3521,Z530,Z530⟩,⟨Z1193,Z4133,Z1193,Z1193⟩,(R u6 Z1921 6),Z2691⟩,⟨⟨(R u70 Z676 70),Z3716,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,(R u57 Z2080 57),Z2801⟩,⟨⟨Z876,Z3862,Z876,Z876⟩,Z1547,(R Z2300 u61 61),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨Z431,Z3352,Z431,Z431⟩,⟨(R u6 Z1065 6),Z4080,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1821 u44 44),Z2481⟩,⟨⟨Z567,Z3577,Z567,Z567⟩,⟨Z1269,Z4152,Z1269,Z1269⟩,(R u7 Z1971 7),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3754,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1426 u96 96),(R (R Z2165 u105 105) u110 110),(R u51 Z2819 51)⟩,⟨⟨(R u51 Z911 51),Z3884,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1583 u96 96),Z2337,(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3231,Z141,Z141⟩,⟨(R Z975 u52 52),Z4033,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1701,Z2392⟩,⟨⟨(R Z472 u66 66),Z3417,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1113 7),Z4102,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1850,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z609,Z3633,Z609,Z609⟩,Z1322,Z2019,Z2761⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3801,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R Z1478 u125 125),Z2252,Z2863⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3292,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1001,(R (R Z4050 u32 32) u96 96),Z1001,Z1001⟩,Z1736,Z2415⟩,⟨⟨Z510,Z3488,Z510,Z510⟩,⟨(R u71 Z1152 71),Z4120,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3689,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u123 Z1358 123),Z2054,Z2785⟩,⟨⟨Z847,Z3830,Z847,Z847⟩,Z1516,Z2270,Z2905⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3321,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z4067,Z1041,Z1041⟩,Z1773,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3546,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1213 u72 72) u96 96),Z4138,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u70 Z1935 70),(R Z2695 u115 115)⟩,⟨⟨(R u7 Z691 7),Z3722,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1403,Z2117,Z2805⟩,⟨⟨Z884,Z3868,Z884,Z884⟩,Z1553,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨Z440,Z3373,Z440,Z440⟩,⟨(R u6 Z1073 6),Z4085,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1828,(R Z2485 u110 110)⟩,⟨⟨Z573,Z3589,Z573,Z573⟩,⟨Z1275,Z4161,Z1275,Z1275⟩,(R u7 Z1977 7),Z2729⟩,⟨⟨(R u71 Z729 71),Z3759,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1431,(R (R Z2169 u110 110) u122 122),(R u51 Z2824 51)⟩,⟨⟨Z925,Z4016,Z925,Z925⟩,(R u1 Z1644 1),Z2342,Z3097⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z3236 u59 59) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z982,Z4037,Z982,Z982⟩,Z1710,Z2396⟩,⟨⟨Z478,Z3434,Z478,Z478⟩,⟨(R u7 Z1122 7),Z4106,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1866,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z616,Z3645,Z616,Z616⟩,Z1330,Z2028,Z2766⟩,⟨⟨(R u1 Z800 1),Z3810,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,Z2256,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3302,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1013,Z4054,Z1013,Z1013⟩,(R Z1744 u66 66),Z2420⟩,⟨⟨(R Z521 u67 67),Z3501,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1158,Z4124,Z1158,Z1158⟩,(R Z1904 u69 69),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3699,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R Z2062 u72 72),Z2790⟩,⟨⟨Z858,Z3839,Z858,Z858⟩,(R Z1528 u96 96),Z2275,Z2909⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3328,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z4072,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1796 u67 67) u115 115),Z2466⟩,⟨⟨Z557,Z3564,Z557,Z557⟩,⟨(R u57 Z1223 57),Z4143,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1947 70),Z2700⟩,⟨⟨(R u7 Z700 7),Z3737,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1411,Z2135,Z2809⟩,⟨⟨(R Z894 u66 66),Z3876,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1572,(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z448,Z3380,Z448,Z448⟩,⟨(R u70 Z1086 70),Z4089,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1836,(R u57 Z2493 57)⟩,⟨⟨Z577,Z3598,Z577,Z577⟩,⟨(R Z1292 u58 58),Z4165,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1993 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,Z1440,Z2185,Z2836⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4020,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,(R u1 Z1653 1),Z2348,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3199,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z4025,Z952,Z952⟩,(R u65 Z1673 65),Z2384⟩,⟨⟨Z457,Z3388,Z457,Z457⟩,⟨(R u70 Z1097 70),(R (R Z4094 u32 32) u96 96),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1841,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z590,Z3608,Z590,Z590⟩,Z1307,(R u71 Z2002 71),Z2753⟩,⟨⟨Z766,Z3783,Z766,Z766⟩,(R Z1454 u61 61),(R (R Z2195 u44 44) u59 59),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3245,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,Z4043,Z990,Z990⟩,Z1722,Z2406⟩,⟨⟨Z493,Z3446,Z493,Z493⟩,⟨(R u7 Z1130 7),Z4112,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1880,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3656,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1344 u59 59),Z2040,Z2776⟩,⟨⟨(R u1 Z811 1),Z3818,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2263,Z2898⟩⟩,⟨⟨⟨Z368,(R Z3314 u96 96),Z368,Z368⟩,⟨(R Z1028 u5 5),Z4060,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u51 Z1749 51),Z2430⟩,⟨⟨Z527,Z3515,Z527,Z527⟩,⟨(R (R Z1187 u8 8) u32 32),Z4130,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u6 Z1915 6),Z2688⟩,⟨⟨(R u70 Z667 70),Z3712,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R u57 Z2074 57),Z2796⟩,⟨⟨Z872,Z3859,Z872,Z872⟩,Z1534,Z2283,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z424,Z3339,Z424,Z424⟩,⟨Z1057,(R (R Z4077 u32 32) u96 96),Z1057,Z1057⟩,Z1803,Z2471⟩,⟨⟨Z564,Z3572,Z564,Z564⟩,⟨(R u57 Z1232 57),Z4149,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1965 7),Z2707⟩,⟨⟨(R u71 Z714 71),Z3749,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1422 u96 96),(R (R Z2143 u44 44) u58 58),Z2815⟩,⟨⟨(R u51 Z902 51),Z3881,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1579,Z2334,(R u123 Z3084 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,Z4030,Z962,Z962⟩,Z1695,Z2388⟩,⟨⟨Z466,Z3412,Z466,Z466⟩,⟨(R u70 Z1103 70),(R (R Z4099 u32 32) u96 96),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1847,Z2547⟩,⟨⟨(R Z602 u5 5),Z3620,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1319 u89 89) u122 122),Z2011,Z2758⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3789,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1468,(R Z2218 u105 105),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 Z3256 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4047,Z998,Z998⟩,Z1730,Z2412⟩,⟨⟨Z503,Z3477,Z503,Z503⟩,⟨(R u71 Z1146 71),Z4116,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3665,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1348 u59 59),Z2048,Z2782⟩,⟨⟨(R u65 Z830 65),Z3827,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2267,Z2902⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3318,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,(R (R Z4064 u32 32) u96 96),Z1035,Z1035⟩,(R u51 Z1760 51),Z2435⟩,⟨⟨Z535,Z3524,Z535,Z535⟩,⟨Z1196,Z4135,Z1196,Z1196⟩,(R u6 Z1923 6),Z2692⟩,⟨⟨(R Z682 u110 110),Z3718,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1391,(R u57 Z2081 57),Z2802⟩,⟨⟨Z878,Z3863,Z878,Z878⟩,Z1549,(R Z2301 u61 61),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨Z433,Z3357,Z433,Z433⟩,⟨(R u6 Z1067 6),Z4081,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1823 u44 44) u52 52),(R Z2482 u110 110)⟩,⟨⟨Z568,Z3578,Z568,Z568⟩,⟨Z1271,Z4158,Z1271,Z1271⟩,(R u7 Z1973 7),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3756,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2820⟩,⟨⟨(R u51 Z913 51),Z3885,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1584 u96 96),Z2339,(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3232 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨(R Z976 u52 52),Z4034,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1704,Z2393⟩,⟨⟨(R Z473 u66 66),Z3422,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1116 7),Z4103,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1851,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z610,Z3635,Z610,Z610⟩,Z1325,Z2022,Z2762⟩,⟨⟨Z792,Z3803,Z792,Z792⟩,(R (R Z1479 u89 89) u125 125),Z2253,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3293,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z4051,Z1002,Z1002⟩,(R Z1741 u66 66),Z2416⟩,⟨⟨Z512,Z3489,Z512,Z512⟩,⟨(R u71 Z1153 71),Z4121,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3690,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u123 Z1366 123),(R Z2059 u72 72),Z2786⟩,⟨⟨Z849,Z3833,Z849,Z849⟩,Z1517,Z2272,Z2906⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3323,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z4068,Z1043,Z1043⟩,Z1774,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3550,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1214 u72 72) u96 96),Z4139,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u70 Z1938 70),(R Z2696 u115 115)⟩,⟨⟨(R u7 Z694 7),Z3724,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,Z2122,Z2806⟩,⟨⟨Z886,Z3873,Z886,Z886⟩,(R Z1555 u32 32),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3375,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1074 6),Z4086,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1829,Z2486⟩,⟨⟨Z574,Z3591,Z574,Z574⟩,⟨Z1277,Z4162,Z1277,Z1277⟩,(R u7 Z1978 7),Z2730⟩,⟨⟨(R u71 Z730 71),Z3760,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1433,Z2170,Z2830⟩,⟨⟨Z926,Z4017,Z926,Z926⟩,(R u1 Z1647 1),Z2343,Z3098⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3237 u59 59) u61 61),Z187,Z187⟩,⟨Z984,Z4038,Z984,Z984⟩,(R Z1715 u2 2),Z2398⟩,⟨⟨Z480,Z3437,Z480,Z480⟩,⟨(R u7 Z1124 7),Z4108,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨Z618,Z3651,Z618,Z618⟩,Z1333,(R Z2033 u8 8),Z2767⟩,⟨⟨(R u1 Z802 1),Z3811,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2258,Z2890⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3304,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z4055,Z1019,Z1019⟩,(R Z1745 u66 66),Z2421⟩,⟨⟨(R Z522 u67 67),Z3505,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1163,Z4125,Z1163,Z1163⟩,Z1905,Z2684⟩,⟨⟨(R u6 Z651 6),Z3703,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1377,(R Z2063 u72 72),Z2791⟩,⟨⟨Z860,Z3840,Z860,Z860⟩,(R Z1529 u96 96),Z2276,Z2910⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3331,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z4073,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1797 u67 67) u115 115),Z2467⟩,⟨⟨Z558,Z3566,Z558,Z558⟩,⟨(R u57 Z1225 57),Z4144,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1950 70),Z2701⟩,⟨⟨(R u7 Z701 7),Z3739,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,(R (R Z2138 u44 44) u58 58),(R u51 Z2811 51)⟩,⟨⟨(R Z895 u66 66),Z3877,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1573,Z2330,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z450,Z3382,Z450,Z450⟩,⟨(R u70 Z1089 70),(R (R Z4090 u32 32) u96 96),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1837,(R u57 Z2496 57)⟩,⟨⟨Z578,Z3599,Z578,Z578⟩,⟨(R Z1293 u58 58),Z4166,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1994 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z746,Z3776,Z746,Z746⟩,(R Z1450 u61 61),Z2188,Z2840⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4021,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,(R u1 Z1655 1),Z2351,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z953,Z4027,Z953,Z953⟩,(R u65 Z1679 65),Z2385⟩,⟨⟨Z459,Z3390,Z459,Z459⟩,⟨(R u70 Z1099 70),(R (R Z4095 u32 32) u96 96),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1842,(R u57 Z2505 57)⟩,⟨⟨Z596,Z3610,Z596,Z596⟩,Z1312,(R u71 Z2003 71),Z2754⟩,⟨⟨Z769,Z3784,Z769,Z769⟩,Z1456,(R Z2196 u59 59),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3247,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z4044,Z992,Z992⟩,Z1724,Z2409⟩,⟨⟨(R Z495 u3 3),Z3469,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1139 71),Z4113,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3658,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1345 u59 59),Z2042,Z2777⟩,⟨⟨Z814,Z3823,Z814,Z814⟩,Z1500,Z2264,Z2899⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z3315 u96 96),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1031,Z4061,Z1031,Z1031⟩,Z1751,Z2431⟩,⟨⟨Z528,Z3517,Z528,Z528⟩,⟨(R (R Z1189 u8 8) u32 32),Z4131,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,(R u6 Z1918 6),Z2689⟩,⟨⟨(R u70 Z670 70),Z3713,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1385,(R u57 Z2076 57),Z2797⟩,⟨⟨Z873,Z3860,Z873,Z873⟩,Z1545,(R Z2297 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z425,Z3341,Z425,Z425⟩,⟨(R u6 Z1060 6),Z4078,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1806,Z2478⟩,⟨⟨Z565,Z3574,Z565,Z565⟩,⟨(R u57 Z1234 57),Z4150,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),Z2713⟩,⟨⟨(R u71 Z717 71),Z3750,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1423 u96 96),Z2158,(R u51 Z2817 51)⟩,⟨⟨(R u51 Z905 51),Z3882,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1581 u96 96),Z2335,(R u123 Z3085 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3210 u110 110) u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,Z4031,Z972,Z972⟩,Z1696,Z2389⟩,⟨⟨(R Z468 u66 66),Z3413,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1105,(R (R Z4100 u32 32) u96 96),Z1105,Z1105⟩,Z1848,Z2548⟩,⟨⟨(R Z604 u5 5),Z3629,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1320 u89 89) u122 122),Z2016,Z2759⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3791,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R (R Z1476 u89 89) u125 125),Z2250,Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3261 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4048,Z999,Z999⟩,Z1731,Z2413⟩,⟨⟨Z504,Z3479,Z504,Z504⟩,⟨(R u71 Z1148 71),Z4118,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,(R u51 Z2606 51)⟩,⟨⟨(R u6 Z638 6),Z3668,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u123 Z1355 123),Z2049,Z2783⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3828,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1513,Z2268,Z2903⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3319,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z4065,Z1037,Z1037⟩,(R u51 Z1763 51),Z2437⟩,⟨⟨Z538,Z3525,Z538,Z538⟩,⟨Z1202,Z4136,Z1202,Z1202⟩,(R u6 Z1924 6),Z2693⟩,⟨⟨Z686,Z3719,Z686,Z686⟩,Z1395,(R u57 Z2083 57),Z2803⟩,⟨⟨Z880,Z3864,Z880,Z880⟩,Z1550,(R Z2302 u61 61),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨Z434,Z3359,Z434,Z434⟩,⟨(R u6 Z1069 6),Z4082,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1824 u44 44) u52 52),(R Z2483 u110 110)⟩,⟨⟨Z569,Z3579,Z569,Z569⟩,⟨Z1272,Z4159,Z1272,Z1272⟩,(R u7 Z1974 7),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3757,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1429,(R (R Z2167 u105 105) u122 122),Z2821⟩,⟨⟨(R u51 Z916 51),Z3886,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1585 u96 96),Z2340,Z3095⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u52 52),(R (R Z4035 u32 32) u96 96),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1705,Z2394⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,⟨(R u7 Z1118 7),Z4104,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z612,Z3641,Z612,Z612⟩,Z1327,Z2023,Z2764⟩,⟨⟨(R u1 Z795 1),Z3805,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1480 u89 89) u125 125),Z2254,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3298,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z4052,Z1003,Z1003⟩,(R Z1742 u66 66),Z2418⟩,⟨⟨Z513,Z3491,Z513,Z513⟩,⟨(R u71 Z1155 71),Z4122,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3691,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u123 Z1368 123),(R Z2060 u72 72),Z2787⟩,⟨⟨Z854,Z3835,Z854,Z854⟩,Z1525,Z2273,Z2907⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3325,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z4069,Z1045,Z1045⟩,Z1777,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3551,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1215 u72 72) u96 96),Z4140,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u70 Z1941 70),(R Z2697 u115 115)⟩,⟨⟨(R u7 Z695 7),Z3733,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,Z2124,(R u51 Z2807 51)⟩,⟨⟨Z889,Z3874,Z889,Z889⟩,(R Z1558 u32 32),(R (R Z2326 u110 110) u125 125),Z3052⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3376,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1076 6),Z4087,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1833,(R Z2487 u110 110)⟩,⟨⟨Z575,Z3593,Z575,Z575⟩,⟨Z1280,Z4163,Z1280,Z1280⟩,(R u71 Z1988 71),Z2736⟩,⟨⟨(R u71 Z732 71),Z3762,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1434,Z2181,Z2834⟩,⟨⟨Z929,Z4018,Z929,Z929⟩,(R u1 Z1649 1),Z2345,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u123 Z3242 123),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z985,Z4039,Z985,Z985⟩,(R Z1716 u2 2),Z2399⟩,⟨⟨Z481,Z3441,Z481,Z481⟩,⟨(R u7 Z1126 7),Z4109,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1875 u5 5),Z2580⟩,⟨⟨Z619,Z3652,Z619,Z619⟩,Z1334,(R Z2034 u8 8),Z2768⟩,⟨⟨(R u1 Z804 1),Z3813,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2260,Z2891⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3307,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z4056,Z1022,Z1022⟩,Z1746,Z2422⟩,⟨⟨(R Z524 u67 67),Z3508,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1170,Z4127,Z1170,Z1170⟩,(R u6 Z1909 6),Z2685⟩,⟨⟨(R u6 Z653 6),Z3707,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,(R u57 Z2067 57),Z2792⟩,⟨⟨Z863,Z3841,Z863,Z863⟩,(R Z1530 u96 96),Z2277,Z2911⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3333,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1054 u69 69),Z4074,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1798 u67 67) u115 115),Z2468⟩,⟨⟨Z560,Z3568,Z560,Z560⟩,⟨(R u57 Z1226 57),Z4145,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1952 u110 110),Z2703⟩,⟨⟨(R u7 Z703 7),Z3742,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,(R (R Z2140 u44 44) u58 58),(R u51 Z2812 51)⟩,⟨⟨(R Z896 u66 66),Z3878,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1575,Z2331,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z451,Z3384,Z451,Z451⟩,⟨(R u70 Z1091 70),(R (R Z4091 u32 32) u96 96),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1838,(R u57 Z2497 57)⟩,⟨⟨Z579,Z3602,Z579,Z579⟩,⟨(R Z1294 u58 58),Z4167,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1997 71),(R Z2750 u125 125)⟩,⟨⟨Z752,Z3778,Z752,Z752⟩,(R Z1451 u61 61),(R (R Z2191 u44 44) u59 59),Z2841⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4022,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,(R u1 Z1656 1),Z2353,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3206 u122 122) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z956,Z4028,Z956,Z956⟩,(R (R Z1687 u105 105) u113 113),Z2386⟩,⟨⟨Z460,Z3403,Z460,Z460⟩,⟨(R u70 Z1100 70),(R (R Z4097 u32 32) u96 96),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1845,(R u57 Z2506 57)⟩,⟨⟨Z599,Z3611,Z599,Z599⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2004 71),Z2755⟩,⟨⟨Z772,Z3786,Z772,Z772⟩,Z1457,(R u123 Z2202 123),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u123 Z3254 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z994,Z4045,Z994,Z994⟩,Z1725,Z2410⟩,⟨⟨(R Z496 u3 3),Z3470,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3661,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1346 u59 59),Z2043,Z2780⟩,⟨⟨(R u65 Z821 65),Z3825,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1502 u32 32),Z2265,Z2900⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3316 u96 96),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z4062,Z1032,Z1032⟩,(R u51 Z1752 51),Z2433⟩,⟨⟨Z529,Z3519,Z529,Z529⟩,⟨Z1190,Z4132,Z1190,Z1190⟩,(R u6 Z1920 6),Z2690⟩,⟨⟨(R u70 Z673 70),Z3715,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,(R u57 Z2078 57),Z2800⟩,⟨⟨Z875,Z3861,Z875,Z875⟩,Z1546,(R Z2299 u61 61),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨Z428,Z3351,Z428,Z428⟩,⟨(R u6 Z1063 6),Z4079,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1820 u44 44) u52 52),Z2480⟩,⟨⟨Z566,Z3575,Z566,Z566⟩,⟨(R u57 Z1235 57),Z4151,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3752,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1424 u96 96),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u51 Z2818 51)⟩,⟨⟨(R u51 Z907 51),Z3883,(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1582 u96 96),Z2336,(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3211,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z973 u52 52),Z4032,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1698,Z2390⟩,⟨⟨(R Z469 u66 66),Z3415,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1110,(R (R Z4101 u32 32) u96 96),Z1110,Z1110⟩,Z1849,Z2560⟩,⟨⟨Z607,Z3632,Z607,Z607⟩,(R Z1321 u122 122),Z2017,Z2760⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3792,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R (R Z1477 u89 89) u125 125),Z2251,Z2862⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3291,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4049,Z1000,Z1000⟩,Z1733,Z2414⟩,⟨⟨Z506,Z3483,Z506,Z506⟩,⟨(R u71 Z1150 71),Z4119,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,(R u51 Z2610 51)⟩,⟨⟨(R u6 Z641 6),Z3670,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u123 Z1357 123),Z2051,Z2784⟩,⟨⟨Z845,Z3829,Z845,Z845⟩,Z1514,Z2269,Z2904⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3320,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1039,Z4066,Z1039,Z1039⟩,(R Z1768 u3 3),Z2439⟩,⟨⟨(R Z550 u44 44),Z3545,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1210 u72 72) u96 96),Z4137,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u6 Z1925 6),(R Z2694 u115 115)⟩,⟨⟨(R u7 Z688 7),Z3721,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1400 u32 32),Z2086,Z2804⟩,⟨⟨Z882,Z3866,Z882,Z882⟩,Z1552,Z2317,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨Z437,Z3372,Z437,Z437⟩,⟨(R u6 Z1071 6),Z4083,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1825 u44 44) u52 52),(R Z2484 u110 110)⟩,⟨⟨Z570,Z3583,Z570,Z570⟩,⟨Z1274,Z4160,Z1274,Z1274⟩,(R u7 Z1976 7),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3758,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u51 Z2823 51)⟩,⟨⟨(R Z919 u3 3),Z4015,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1640,Z2341,Z3096⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z981,Z4036,Z981,Z981⟩,Z1707,Z2395⟩,⟨⟨Z477,Z3427,Z477,Z477⟩,⟨(R u7 Z1120 7),Z4105,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1857,(R Z2566 u58 58)⟩,⟨⟨Z613,Z3644,Z613,Z613⟩,Z1328,Z2025,Z2765⟩,⟨⟨(R u1 Z798 1),Z3806,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,Z2255,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3301,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4053,Z1004,Z1004⟩,(R Z1743 u66 66),Z2419⟩,⟨⟨Z516,Z3495,Z516,Z516⟩,⟨(R u71 Z1156 71),Z4123,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3696,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1369 u89 89),(R Z2061 u72 72),Z2788⟩,⟨⟨Z856,Z3837,Z856,Z856⟩,Z1526,Z2274,Z2908⟩⟩,⟨⟨⟨Z391,Z3327,Z391,Z391⟩,⟨Z1048,Z4070,Z1048,Z1048⟩,(R (R Z1795 u67 67) u115 115),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z554,Z3563,Z554,Z554⟩,⟨(R u57 Z1220 57),Z4142,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1944 70),(R Z2698 u115 115)⟩,⟨⟨(R u7 Z697 7),Z3735,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,Z2126,Z2808⟩,⟨⟨(R Z892 u66 66),Z3875,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1571,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3378,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1077 6),Z4088,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1834,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z576,Z3596,Z576,Z576⟩,⟨(R Z1291 u58 58),Z4164,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1991 71),Z2742⟩,⟨⟨Z735,Z3763,Z735,Z735⟩,Z1439,Z2183,Z2835⟩,⟨⟨Z935,(R (R Z4019 u32 32) u96 96),Z935,Z935⟩,(R u1 Z1650 1),Z2346,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u123 Z3243 123),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z986,Z4040,Z986,Z986⟩,Z1720,Z2401⟩,⟨⟨Z484,Z3443,Z484,Z484⟩,⟨(R u7 Z1127 7),Z4110,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1876 u5 5),Z2583⟩,⟨⟨Z622,Z3653,Z622,Z622⟩,Z1336,(R Z2035 u8 8),Z2770⟩,⟨⟨(R u1 Z806 1),Z3816,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2261,Z2896⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3312 u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z4058,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1747,Z2424⟩,⟨⟨(R Z525 u67 67),Z3509,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1176,Z4128,Z1176,Z1176⟩,(R u6 Z1912 6),Z2686⟩,⟨⟨(R u70 Z661 70),Z3708,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,(R u57 Z2070 57),Z2793⟩,⟨⟨(R Z866 u2 2),Z3854,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1531 u96 96),Z2280,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3335,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1055 u69 69),Z4075,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1799,Z2469⟩,⟨⟨Z562,Z3569,Z562,Z562⟩,⟨(R u57 Z1229 57),Z4146,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1958,Z2704⟩,⟨⟨(R u7 Z704 7),Z3743,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,(R (R Z2141 u44 44) u58 58),(R u51 Z2813 51)⟩,⟨⟨(R Z897 u66 66),Z3879,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1576,Z2332,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u70 Z1093 70),(R (R Z4092 u32 32) u96 96),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1839,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z580,Z3603,Z580,Z580⟩,(R Z1295 u58 58),(R u71 Z1999 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3780,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1452 u61 61),(R (R Z2193 u44 44) u59 59),Z2846⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4023,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1661,Z2382,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
