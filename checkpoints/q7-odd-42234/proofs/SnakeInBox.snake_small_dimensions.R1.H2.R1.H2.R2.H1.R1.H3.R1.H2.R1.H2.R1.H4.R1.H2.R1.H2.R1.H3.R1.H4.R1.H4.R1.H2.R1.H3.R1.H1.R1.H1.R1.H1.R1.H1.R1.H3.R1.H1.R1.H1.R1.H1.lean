import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2438600 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375413) (lf 548869) (lf 548869)) (node (lf 128105521225897) (lf 102266661453876) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 1071984270166769830)) (node (node (lf 1433759) (lf 3457383) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 117661971955796) (lf 12819226791) (lf 12819226791)) (lf 6241755211) (lf 139104396091565)) (node (node (lf 1270031589472165906) (lf 14228168788) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 66524279119897) (lf 14295793812) (lf 8892402629997261095088)) (node (node (lf 6644129827) (lf 12080783412) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 1135028616360984732) (lf 1157564758855909568))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 1491016) (lf 129204227498147) (lf 129204227498147)) (lf 97926090784102505085681668) (lf 1117024664621449384)) (node (node (lf 5570256915) (lf 3359091) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783081) (lf 136353804124246) (lf 106114751783081) (lf 106114751783081)) (lf 15906480325) (lf 69826438324327)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 6510272585) (lf 8389615723)) (node (node (lf 88255274378863047984037892) (lf 15301640209) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 1004422578034032798) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3293515) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 14631256122) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 129758144315562)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532087) (lf 16912449632) (lf 1532087) (lf 1532087)) (lf 13893198023) (lf 140203907735727)) (node (node (lf 4228128799) (lf 12483354682) (lf 4228128799) (lf 4228128799)) (lf 12685107355) (lf 12691900401952093700120) (lf 140754468831420)) (node (node (lf 10846892702916925472774) (lf 12215058456) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551866551) (lf 6913024035) (lf 3227925))) (node (node (node (lf 1679517) (lf 3408225) (lf 1679517) (lf 1679517)) (node (lf 3288719403) (lf 128655746220096) (lf 3288719403) (lf 3288719403)) (lf 12101424440460528091144) (lf 68726792429645)) (node (node (lf 6715326495144419672198) (lf 1187973) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 846777897163456660) (lf 139653681234026) (lf 846777897163456660) (lf 846777897163456660)) (lf 5839167571) (lf 1657386792662171696)) (node (node (lf 35736342749209) (lf 15436144742) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860061) (lf 68725987057693) (lf 140754602934462)) (node (node (lf 26940786663461) (lf 12215189544) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238511067168) (lf 129757943210148) (lf 3326247)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 8560118005452542083208) (lf 117659824472116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 128108608659625)) (node (node (lf 139273) (lf 3441003) (lf 139273) (lf 139273)) (node (lf 1450033) (lf 126458065109076) (lf 1450033) (lf 1450033)) (lf 6241755205) (lf 9298240007368016167084)) (node (node (lf 120407194820755) (lf 1785989) (lf 120407194820755) (lf 120407194820755)) (lf 11511308769138242289688) (lf 6376054855) (lf 1007715)) (node (node (lf 1351843) (lf 12885426193) (lf 1351843) (lf 1351843)) (lf 139101174472877) (lf 69825498701855) (lf 3195139))) (node (node (node (lf 565253) (lf 3473729) (lf 565253) (lf 565253)) (node (lf 129205167022243) (lf 1491040) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 61030076801067)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 15302606948) (lf 132503030833321) (lf 132503030833321)) (lf 5436465223) (lf 69826438324271)) (node (node (lf 10537361557) (lf 139271) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 5839069209) (lf 8255266875)) (node (node (lf 125906229436579) (lf 15704342545) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 6510338141) (lf 3244301))) (node (node (node (lf 237585) (lf 3342673) (lf 237585) (lf 237585)) (node (lf 11879686315) (lf 128655343566906) (lf 11879686315) (lf 11879686315)) (lf 127007486173379) (lf 68727060930667)) (node (node (lf 117110136316053) (lf 3539325) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532051) (lf 131956697071716) (lf 1532051) (lf 1532051)) (lf 16040714439) (lf 140203773485263)) (node (node (lf 6375858207) (lf 1105992) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 122610245001371) (lf 2089087)) (node (node (lf 127004935774371) (lf 116558433779736) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833759) (lf 59930162520101) (lf 3195163))) (node (node (node (lf 385041) (lf 3195235) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 139650862661696) (lf 3154468903) (lf 3154468903)) (lf 1486230763086635074) (lf 139104396091627)) (node (node (lf 88520954929301) (lf 11275378728) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091735) (lf 138555109113976) (lf 105015777091735) (lf 105015777091735)) (lf 5839151123) (lf 1657386792527724592)) (node (node (lf 87045020344130017658339344) (lf 16107233392) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311917) (lf 12839492372788570325020) (lf 141304359002353)) (node (node (lf 10920724719606218145828) (lf 116559507521576) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691389105) (lf 1892455) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1597573) (lf 1597573)) (node (lf 32438613270563) (lf 126455917625396) (lf 32438613270563) (lf 32438613270563)) (lf 13624729795) (lf 136905372803301)) (node (node (lf 1187977) (lf 3162479) (lf 1187977) (lf 1187977)) (node (lf 62125695672361) (lf 138552693194836) (lf 62125695672361) (lf 62125695672361)) (lf 14027432139) (lf 1957999)) (node (node (lf 981886983952621714) (lf 15301910628) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184567) (lf 14899929238) (lf 25233924152)) (node (node (lf 1351717) (lf 14227767313) (lf 1351717) (lf 1351717)) (lf 7084401006900703232156) (lf 122610245099727) (lf 3285391))) (node (node (node (lf 1613957) (lf 3195205) (lf 1613957) (lf 1613957)) (node (lf 1053944579064422562) (lf 16107618416) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026932878448541828) (lf 109412288176133265261412394)) (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855234388183685070992) (lf 16644784248) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6375989323) (lf 132507192090855)) (node (node (lf 12684894365) (lf 10201653272) (lf 12684894365) (lf 12684894365)) (lf 9150449853405299277976) (lf 6510256153) (lf 1711436586065690684)) (node (node (lf 125906229502117) (lf 16643981329) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 6510321697) (lf 3162383))) (node (node (node (lf 368669) (lf 3342675) (lf 368669) (lf 368669)) (node (lf 11879686309) (lf 139650460008506) (lf 11879686309) (lf 11879686309)) (lf 1035941177349128326) (lf 59930565189677)) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387141674337476628) (lf 128658296356966) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 62128917192783) (lf 9372026984762366017742)) (node (node (lf 14966595743) (lf 14362402902) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 999920078253801626) (lf 1720444884831944766)) (node (node (lf 127005338427555) (lf 125354526933016) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751483038) (lf 1603336999258325028) (lf 3211553))) (node (node (node (lf 647199) (lf 3375461) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 786504) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 130307900350669)) (node (node (lf 6789122479188201341064) (lf 1491077) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282290327) (lf 51132995624981) (lf 132507192074417)) (node (node (lf 725166411895472272) (lf 16912539772) (lf 725166411895472272) (lf 725166411895472272)) (lf 95509714830349899919622172) (lf 139103053766861) (lf 141304358904001)) (node (node (lf 10920724719606218129416) (lf 125355600674856) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197728441) (lf 1612345298024710182) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 138550545711156) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042021443) (lf 1117024664621465828)) (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 125358687682646) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14027432133) (lf 62129856897103)) (node (node (lf 6241361947) (lf 15704563818) (lf 6241361947) (lf 6241361947)) (lf 106115288703145) (lf 6510272597) (lf 17181909176)) (node (node (lf 55528357437477) (lf 1785873) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 140202699612319) (lf 3416479))) (node (node (node (lf 1122439) (lf 3227975) (lf 1122439) (lf 1122439)) (node (lf 4094009387) (lf 105565599039546) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 131407411765419)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499317) (lf 15435874400) (lf 1499317) (lf 1499317)) (lf 14027448523) (lf 140203907735783)) (node (node (lf 14832607389) (lf 12080701492) (lf 14832607389) (lf 14832607389)) (lf 11585104750433446215706) (lf 8120967241) (lf 141304224653501)) (node (node (lf 8412526040113556504708) (lf 17046683665) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691372703) (lf 6778806339) (lf 3293455))) (node (node (node (lf 1417361) (lf 3277149) (lf 1417361) (lf 1417361)) (node (lf 15906218149) (lf 14631305280) (lf 15906218149) (lf 15906218149)) (lf 4899528773) (lf 62129722662989)) (node (node (lf 118208171548823) (lf 57349) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622757) (lf 139653412798566) (lf 12416622757) (lf 12416622757)) (lf 101553310987325458780586000) (lf 9372026984762097385646)) (node (node (lf 12819095703) (lf 1106016) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 53332555767885) (lf 141304358756543)) (node (node (lf 8486285992611741450374) (lf 136349643374616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738222010417) (lf 130307766132901) (lf 3309861))) (node (node (node (lf 1695889) (lf 3539301) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 16107044936) (lf 16040468655) (lf 16040468655)) (lf 129207314768067) (lf 139104396091621)) (node (node (lf 828750302635278472) (lf 12885991488) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953542169) (lf 12544200348022960848916) (lf 141303419314353)) (node (node (lf 2885984291) (lf 10201735192) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 1135028616763703500) (lf 141303956250817)) (node (node (lf 128105521160359) (lf 136350717116456) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595480224) (lf 131407277777063) (lf 3211569))))) (node (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 6789194545579406164104) (lf 105565196386356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 130857387475110)) (node (node (lf 1695903) (lf 3539303) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 14631469140) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 139104127590605)) (node (node (lf 120407194837147) (lf 14362001413) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 120960574849172) (lf 9445818464107209818288)) (node (node (lf 10699552938607316860963) (lf 1490961) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 106115557138605) (lf 1826911) (lf 1157563659344281792))) (node (node (node (lf 73733) (lf 3375425) (lf 73733) (lf 73733)) (node (lf 129205167038635) (lf 14228570196) (lf 129205167038635) (lf 129205167038635)) (lf 97926681079912863791333380) (lf 1925227)) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 138552827412566) (lf 132503030849705) (lf 132503030849705)) (lf 15906611405) (lf 61030076833871)) (node (node (lf 6241361941) (lf 16912449541) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 8120967255) (lf 8389615675)) (node (node (lf 95119098552483) (lf 15302008932) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 1144036915530088606) (lf 3227913))) (node (node (node (lf 79791760533807327459983364) (lf 3342667) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094009381) (lf 12483035194) (lf 4094009381) (lf 4094009381)) (lf 98530627489893313900199942) (lf 130857655943338)) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499299) (lf 17046683744) (lf 1499299) (lf 1499299)) (lf 14966972619) (lf 140203773485287)) (node (node (lf 6375612447) (lf 12885426183) (lf 6375612447) (lf 6375612447)) (lf 103916399583387) (lf 122610379350219) (lf 140754468700348)) (node (node (lf 10847144907794593103878) (lf 102264782405656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 140200551866543) (lf 7181459523) (lf 3277077))) (node (node (node (lf 1679533) (lf 3473761) (lf 1679533) (lf 1679533)) (node (lf 3288719399) (lf 131954281152576) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 68726792429613)) (node (node (lf 7895918115861830975622) (lf 10200743941) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819308727) (lf 136355548954736) (lf 12819308727) (lf 12819308727)) (lf 5704933443) (lf 13577312605488510795824)) (node (node (lf 53330676293663) (lf 15704342535) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977645) (lf 68725718556749) (lf 1153061708313116862)) (node (node (lf 31338833174565) (lf 102265856147496) (lf 31338833174565) (lf 31338833174565)) (lf 11806208974138999439392) (lf 127558718357668) (lf 3375401)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178809) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034123400) (lf 14631206964) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 136905372803303)) (node (node (lf 270353) (lf 3457387) (lf 270353) (lf 270353)) (node (lf 35737416622121) (lf 128657088397396) (lf 35737416622121) (lf 35737416622121)) (lf 7315497029) (lf 8855504637150434525356)) (node (node (lf 120409073901723) (lf 786437) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297269) (lf 12617996332616565440534) (lf 811091)) (node (node (lf 11476983971) (lf 12886089792) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 69825364418639) (lf 3219847))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 837765199746654370) (lf 15302312036) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 109412288176133265261609034)) (node (node (lf 1237139) (lf 3375481) (lf 1237139) (lf 1237139)) (node (lf 132504104607917) (lf 15436824678) (lf 132504104607917) (lf 132504104607917)) (lf 6376005711) (lf 69826438291535)) (node (node (lf 12684861595) (lf 1187847) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 8120885273) (lf 2072701)) (node (node (lf 99517413531813) (lf 15704662122) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 53332690051153) (lf 3260685))) (node (node (node (lf 368657) (lf 3162451) (lf 368657) (lf 368657)) (node (lf 11611234469) (lf 131953878499386) (lf 11611234469) (lf 11611234469)) (lf 127008023044291) (lf 62129722712141)) (node (node (lf 117110136348821) (lf 3359103) (lf 117110136348821) (lf 117110136348821)) (node (lf 837769598329962642) (lf 136354743648356) (lf 837769598329962642) (lf 837769598329962642)) (lf 16040845519) (lf 140203773485231)) (node (node (lf 10805829787) (lf 14227767303) (lf 10805829787) (lf 10805829787)) (lf 12550758555) (lf 122060556427466) (lf 69826438225983)) (node (node (lf 100617059377319) (lf 117657945423896) (lf 100617059377319) (lf 100617059377319)) (lf 7084410014100092207262) (lf 55531981545509) (lf 3244315))) (node (node (node (lf 647185) (lf 3228003) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 14227767368) (lf 4228243499) (lf 4228243499)) (lf 113813212455107) (lf 132507057873101)) (node (node (lf 101715094462613) (lf 12080021509) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 139654620758136) (lf 101717107859607) (lf 101717107859607)) (lf 12470386349580669698066) (lf 132507192107241)) (node (node (lf 87046200935750735069642768) (lf 16643981319) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311901) (lf 121510733455565) (lf 141304359002305)) (node (node (lf 10920688686960707141640) (lf 117659019165736) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197744825) (lf 61029808365607) (lf 3522857)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 128654940913716) (lf 58827831877675) (lf 58827831877675)) (lf 111063963566275) (lf 132506789388457)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (node (lf 62126769446953) (lf 139652204838996) (lf 62126769446953) (lf 62126769446953)) (lf 13758980293) (lf 62129856929895)) (node (node (lf 1286173) (lf 15435874309) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 14430027926) (lf 141303956185273)) (node (node (lf 29139809902627) (lf 14228267092) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697964) (lf 140202699612375) (lf 3293443))) (node (node (node (lf 73735) (lf 3227973) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 16644489336) (lf 1417261) (lf 1417261)) (lf 1026937276495052932) (lf 109412288176132714901618730)) (node (node (lf 29139004465171) (lf 3473785) (lf 29139004465171) (lf 29139004465171)) (node (lf 8855301943827497320592) (lf 16913219708) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6375989319) (lf 140203907735787)) (node (node (lf 14832378013) (lf 11274616839) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 8120868937) (lf 1711436586065559612)) (node (node (lf 6641602578041397330052) (lf 16644186232) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 12986944728738600452128) (lf 3211535))) (node (node (node (lf 630813) (lf 3424597) (lf 630813) (lf 630813)) (node (lf 12685025453) (lf 12885491776) (lf 12685025453) (lf 12685025453)) (lf 1035945575395639430) (lf 68726792478797)) (node (node (lf 7822230220957683957892) (lf 3473791) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 131956831289446) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 62127843418185) (lf 9372026984762366017710)) (node (node (lf 10671579287) (lf 1785863) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 120960977551514) (lf 14093884496544365527102)) (node (node (lf 127005875298467) (lf 126454038577176) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588483047582) (lf 13134568224772871192612) (lf 3277089))) (node (node (node (lf 647215) (lf 3391845) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 15301640264) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 130307900350637)) (node (node (lf 720660063086346376) (lf 12482723845) (lf 720660063086346376) (lf 720660063086346376)) (lf 855785096552431766) (lf 6241820741) (lf 141303419363505)) (node (node (lf 864779649745649808) (lf 17046683655) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187757) (lf 139103053766813) (lf 141304224751857)) (node (node (lf 101716168335525) (lf 126455112319016) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 1612349146650951718) (lf 3260715)))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 10994736881380318609451) (lf 139650057355316) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530505183301) (lf 1080992019110461608)) (node (node (lf 1543675923) (lf 3457393) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526761) (lf 126458199326806) (lf 97318524526761) (lf 97318524526761)) (lf 14832771277) (lf 62129856897071)) (node (node (lf 2214830101) (lf 16107044869) (lf 2214830101) (lf 2214830101)) (lf 106115288703129) (lf 5839167561) (lf 16712007864)) (node (node (lf 55528894308389) (lf 1786001) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 140202699579599) (lf 3449251))) (node (node (node (lf 1237127) (lf 3342663) (lf 1237127) (lf 1237127)) (node (lf 7315234859) (lf 12482838586) (lf 7315234859) (lf 7315234859)) (lf 56629748359235) (lf 130857723322570)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532085) (lf 15704342624) (lf 1532085) (lf 1532085)) (lf 14027448519) (lf 132507192058063)) (node (node (lf 8117414157133615939732) (lf 1490951) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819341499) (lf 6510157849) (lf 141304224522429)) (node (node (lf 1368103) (lf 17046839422) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 6778806307) (lf 3326223))) (node (node (node (lf 1679505) (lf 3342685) (lf 1679505) (lf 1679505)) (node (lf 15906349229) (lf 12885688384) (lf 15906349229) (lf 15906349229)) (lf 5436416071) (lf 62129722662957)) (node (node (lf 118209782161559) (lf 1105925) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622741) (lf 131957099724906) (lf 12416622741) (lf 12416622741)) (lf 101553901283135817486237712) (lf 9372022478413690945710)) (node (node (lf 14966579351) (lf 15301640199) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 68725987057749) (lf 140203773386943)) (node (node (lf 8486322021408760414342) (lf 138548666662936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11806208975238779568176) (lf 128108474179749) (lf 3162407))) (node (node (node (lf 1302663) (lf 3359079) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 16643981384) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 132507057823949)) (node (node (lf 828750302635262088) (lf 589829) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524816023605) (lf 121510330671253) (lf 132506789224625)) (node (node (lf 6644080675) (lf 11274616849) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 995415378645057692) (lf 1157564759124410608)) (node (node (lf 128104447402121) (lf 138549740404776) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933327044768) (lf 130857454854342) (lf 3260721))))) (node (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 12080185396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570601027) (lf 132506789404901)) (node (node (lf 1695919) (lf 3359083) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 14227865684) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 139104127590573)) (node (node (lf 120407060603027) (lf 14362386518) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023593) (lf 120960574849172) (lf 9445818464106941382832)) (node (node (lf 11208532131) (lf 1491089) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 69825498701911) (lf 3162371))) (node (node (node (lf 172037) (lf 3408193) (lf 172037) (lf 172037)) (node (lf 129204361715875) (lf 14362787926) (lf 129204361715875) (lf 129204361715875)) (lf 97926681115943859833552900) (lf 61030211084331)) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 139652339056726) (lf 132504104607919) (lf 132504104607919)) (lf 8707854109071898132676) (lf 61030076833839)) (node (node (lf 6241624093) (lf 16912523388) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 6510272537) (lf 8523833451)) (node (node (lf 125905424130211) (lf 15435874321) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956079) (lf 1144036915530023070) (lf 3178765))) (node (node (node (lf 684626317392527492) (lf 3391821) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234853) (lf 125356808634426) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 1941613)) (node (node (lf 99516339658901) (lf 3473789) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499283) (lf 126459138850916) (lf 1499283) (lf 1499283)) (lf 16040714443) (lf 131407411994831)) (node (node (lf 4228112411) (lf 12886007872) (lf 4228112411) (lf 4228112411)) (lf 12819325099) (lf 122610379350171) (lf 139104060407996)) (node (node (lf 96218610196643) (lf 105563317338136) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 106993846205060452603936802) (lf 3293461))) (node (node (node (lf 918828892453732484) (lf 3490145) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228259887) (lf 136352327729216) (lf 4228259887) (lf 4228259887)) (lf 43435877294147) (lf 110016382146554406048989228)) (node (node (lf 7896026205551422750854) (lf 10201636888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639143) (lf 138554572243056) (lf 12416639143) (lf 12416639143)) (lf 5704933395) (lf 13577312605488510795824)) (node (node (lf 53330676293661) (lf 15704580202) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977629) (lf 68725718556701) (lf 140203706269886)) (node (node (lf 31339370061863) (lf 105564391079976) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421881) (lf 129757741613220) (lf 3408169)))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034107016) (lf 12080382004) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 132506789404841)) (node (node (lf 401425) (lf 3309933) (lf 401425) (lf 401425)) (node (lf 62125695688745) (lf 131955623329876) (lf 62125695688745) (lf 62125695688745)) (lf 7315628109) (lf 9298240007368015970476)) (node (node (lf 120409073868947) (lf 1089632) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719529) (lf 122609976533143) (lf 203417839222866)) (node (node (lf 1368227) (lf 589841) (lf 1368227) (lf 1368227)) (lf 139100905971885) (lf 69825364418591) (lf 3227907))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 1053937981860438178) (lf 15436529766) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 109412288176133265261609002)) (node (node (lf 1269907) (lf 3408249) (lf 1269907) (lf 1269907)) (node (lf 132504104607913) (lf 15705260138) (lf 132504104607913) (lf 132504104607913)) (lf 7449747535) (lf 69826438291503)) (node (node (lf 14832345243) (lf 1187975) (lf 14832345243) (lf 14832345243)) (lf 7084382990303170461848) (lf 6510256201) (lf 68727732019261)) (node (node (lf 125905692598437) (lf 16107044881) (lf 125905692598437) (lf 125905692598437)) (lf 11732417495893935505438) (lf 6510338129) (lf 3293453))) (node (node (node (lf 630801) (lf 3227987) (lf 630801) (lf 630801)) (node (lf 12684992683) (lf 136351925076026) (lf 12684992683) (lf 12684992683)) (lf 127008023109831) (lf 68726792478821)) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 138553766936676) (lf 1482805) (lf 1482805)) (lf 8781650092566125297862) (lf 140203773452495)) (node (node (lf 10805829783) (lf 14228185172) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 999920078253801626) (lf 1720444884832075870)) (node (node (lf 127005338443943) (lf 14630977560) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751548590) (lf 1603340847750594628) (lf 3277083))) (node (node (node (lf 253959) (lf 3309923) (lf 253959) (lf 253959)) (node (lf 7449468971) (lf 14362001480) (lf 7449468971) (lf 7449468971)) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 88520954929289) (lf 12080685108) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819292327) (lf 139654889193596) (lf 12819292327) (lf 12819292327)) (lf 1744981) (lf 141303419363565)) (node (node (lf 106113677910169) (lf 16644104312) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 139103053766869) (lf 141304358969585)) (node (node (lf 10920724715757726105608) (lf 14631108648) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197744817) (lf 1612349146651181126) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 131953475846196) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 136904835899561)) (node (node (lf 1450129) (lf 3375473) (lf 1450129) (lf 1450129)) (node (lf 91880723694654925561987088) (lf 14631485526) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14832738507) (lf 69826572574827)) (node (node (lf 2214830107) (lf 15436128358) (lf 2214830107) (lf 2214830107)) (lf 136901614297257) (lf 122060220711062) (lf 17181909224)) (node (node (lf 55528894275619) (lf 14362001425) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697948) (lf 122610245099679) (lf 3326211))) (node (node (node (lf 319495) (lf 3162439) (lf 319495) (lf 319495)) (node (lf 3288703019) (lf 16912924796) (lf 3288703019) (lf 3288703019)) (lf 8412670172895966150788) (lf 131407546245323)) (node (node (lf 46732801122323) (lf 3506553) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497287824) (lf 17047437438) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7449731143) (lf 132507192090831)) (node (node (lf 12684861589) (lf 11275395112) (lf 12684861589) (lf 12684861589)) (lf 11585104751533025091626) (lf 5704851481) (lf 1711436585126035516)) (node (node (lf 8412490009117514285188) (lf 16912449553) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117051) (lf 6913040483) (lf 3244303))) (node (node (node (lf 630829) (lf 3424599) (lf 630829) (lf 630829)) (node (lf 15906250925) (lf 116561118134336) (lf 15906250925) (lf 15906250925)) (lf 1035945575865442438) (lf 68726792478765)) (node (node (lf 118207768879251) (lf 3506559) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387141674136010772) (lf 136354877866086) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 62128917192781) (lf 8855513644349823500462)) (node (node (lf 12819095707) (lf 1785991) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 122060489179290) (lf 141304358887647)) (node (node (lf 127005875364007) (lf 128653061865496) (lf 127005875364007) (lf 127005875364007)) (lf 9371806279240076607646) (lf 1603340847750348836) (lf 3359011))) (node (node (node (lf 9961593105864873607174) (lf 3424613) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702695) (lf 15435874376) (lf 11879702695) (lf 11879702695)) (lf 129206509461699) (lf 139104127639757)) (node (node (lf 828750302635278484) (lf 12483338298) (lf 828750302635278484) (lf 828750302635278484)) (lf 1515577) (lf 6241820693) (lf 141303419347177)) (node (node (lf 864779649745617040) (lf 17046757502) (lf 864779649745617040) (lf 864779649745617040)) (lf 106115557187741) (lf 139103053717709) (lf 141304224751809)) (node (node (lf 128104447402149) (lf 128654135607336) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545776) (lf 13208364209366475784230) (lf 3309867)))) (node (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 12483739706) (lf 102816082665643) (lf 102816082665643)) (lf 55531042054213) (lf 1117020816129425576)) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 128657222615126) (lf 106114751783085) (lf 106114751783085)) (lf 15906513101) (lf 69826572574799)) (node (node (lf 4093911069) (lf 16107217008) (lf 4093911069) (lf 4093911069)) (lf 136902151184565) (lf 8120885333) (lf 140754200363192)) (node (node (lf 55528894341157) (lf 786449) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 140202699579551) (lf 3482023))) (node (node (node (lf 1368199) (lf 3424585) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 116560715481146) (lf 3288703013) (lf 3288703013)) (lf 56630151028807) (lf 130857723322538)) (node (node (lf 83418980732527781374738436) (lf 3375485) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482915) (lf 16107044960) (lf 1482915) (lf 1482915)) (lf 14966989007) (lf 132507192058031)) (node (node (lf 1302559) (lf 1491079) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 8120967193) (lf 139104127525053)) (node (node (lf 56627600613411) (lf 92369177608216) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117039) (lf 7181492323) (lf 3178773))) (node (node (node (lf 1417349) (lf 3318163) (lf 1417349) (lf 1417349)) (node (lf 8707709976289488486564) (lf 125357211287616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436416069) (lf 68727060930637)) (node (node (lf 118209782145171) (lf 1089543) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148056213) (lf 136355146301546) (lf 12148056213) (lf 12148056213)) (lf 114912791199888) (lf 1974385)) (node (node (lf 14966841503) (lf 15301927012) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 53332555767837) (lf 140754603065566)) (node (node (lf 8486322024707295297670) (lf 139648178307096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11806208975238779568160) (lf 130307497435301) (lf 3211559))) (node (node (node (lf 1433735) (lf 3408231) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 16912449608) (lf 12819226795) (lf 12819226795)) (lf 1053955576194228418) (lf 132507057823917)) (node (node (lf 1269787) (lf 1089608) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 14765695172) (lf 9445818464107210014928)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 1135028616763703452) (lf 1157564759124410560)) (node (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (lf 9445602263833815416992) (lf 130857454854310) (lf 3309873))))) (node (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 8560081976655523119240) (lf 116560312827956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644342851) (lf 136904835916005)) (node (node (lf 927837191354318982) (lf 3391851) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8781505959783715651750) (lf 125358553464916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 9298240007368016167116)) (node (node (lf 120409073885339) (lf 1785861) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 1761367) (lf 9445818463007429755056)) (node (node (lf 11476967587) (lf 12482723857) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 69825498701903) (lf 3187075))) (node (node (node (lf 303109) (lf 3440961) (lf 303109) (lf 303109)) (node (lf 129205167055019) (lf 1786038) (lf 129205167055019) (lf 129205167055019)) (lf 117111747289283) (lf 59930565173291)) (node (node (lf 1220755) (lf 3473779) (lf 1220755) (lf 1220755)) (node (lf 106114751766697) (lf 1785952) (lf 106114751766697) (lf 106114751766697)) (lf 1695823) (lf 69826438324303)) (node (node (lf 10805813403) (lf 17046741118) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 8120885321) (lf 8523833403)) (node (node (lf 125905692565667) (lf 15436226662) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956063) (lf 1144036915261587614) (lf 3195149))) (node (node (node (lf 756683911430455428) (lf 3178833) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365933) (lf 126456320278586) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 62129722712165)) (node (node (lf 117108525703317) (lf 3506557) (lf 117108525703317) (lf 117108525703317)) (node (lf 1532067) (lf 128658162139236) (lf 1532067) (lf 1532067)) (lf 14966972615) (lf 131407411994799)) (node (node (lf 6375596059) (lf 589831) (lf 6375596059) (lf 6375596059)) (lf 12819325083) (lf 121510733373595) (lf 1153060608667254972)) (node (node (lf 100616656707747) (lf 10201137176) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 1876069) (lf 3162395))) (node (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 138551351017536) (lf 7449485359) (lf 7449485359)) (lf 58829040083011) (lf 132507057873125)) (node (node (lf 1253401) (lf 11274616837) (lf 1253401) (lf 1253401)) (node (lf 12416639127) (lf 139654083887216) (lf 12416639127) (lf 12416639127)) (lf 5839151171) (lf 1657386792661942320)) (node (node (lf 53330676293657) (lf 16107044871) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311925) (lf 12839366271999003951132) (lf 141304359002361)) (node (node (lf 31339370061861) (lf 11274879016) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744829) (lf 1062977070777794724) (lf 3424553)))) (node (node (node (node (lf 1335429) (lf 3227961) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 136904835915945)) (node (node (lf 663569) (lf 3342701) (lf 663569) (lf 663569)) (node (lf 35737416605737) (lf 136353669906516) (lf 35737416605737) (lf 35737416605737)) (lf 100344827939109294114947140) (lf 9298240007367613317292)) (node (node (lf 837756402579759250) (lf 15301640197) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719513) (lf 14899929286) (lf 2039929)) (node (node (lf 1400995) (lf 1187912) (lf 1400995) (lf 1400995)) (lf 139100905971869) (lf 12913153249393488019486) (lf 3260675))) (node (node (node (lf 1351813) (lf 3178821) (lf 1351813) (lf 1351813)) (node (lf 1053944578930204834) (lf 15704965226) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 954875284410613892) (lf 109411845445267746617638954)) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 7084346957107568115856) (lf 16107913328) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5302214727) (lf 110620845065368920025317422)) (node (node (lf 10805813397) (lf 10200743943) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594008) (lf 8120967253) (lf 1711436586065690716)) (node (node (lf 125906229469349) (lf 16107315312) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405495) (lf 6510321745) (lf 3326221))) (node (node (node (lf 237573) (lf 3277139) (lf 237573) (lf 237573)) (node (lf 15906218155) (lf 138550948364346) (lf 15906218155) (lf 15906218155)) (lf 963883583311200390) (lf 59930565189709)) (node (node (lf 7822122132367603810436) (lf 3408255) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387141674337476644) (lf 139653278580836) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 62127843434569) (lf 140203773452463)) (node (node (lf 12819112095) (lf 14362001415) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 122060556427418) (lf 1720444884832075838)) (node (node (lf 127005875314855) (lf 10201333784) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588751548574) (lf 1603340847750594596) (lf 3178785))) (node (node (node (lf 385055) (lf 3342691) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1785928) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 139104127639781)) (node (node (lf 88520954912905) (lf 1490949) (lf 88520954912905) (lf 88520954912905)) (lf 12819292311) (lf 5704933397) (lf 141303419363561)) (node (node (lf 106113677893785) (lf 16912449543) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 121510733455517) (lf 141304358969537)) (node (node (lf 10920724719606218145800) (lf 11275075624) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744801) (lf 1612349146651181094) (lf 3195179)))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833058) (lf 136351522422836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505150531) (lf 136905372803241)) (node (node (lf 1712273) (lf 3408241) (lf 1712273) (lf 1712273)) (node (lf 91882494582086001678942224) (lf 14362083414) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15906480331) (lf 69826572574823)) (node (node (lf 1946378261) (lf 15704342533) (lf 1946378261) (lf 1946378261)) (lf 136901614297241) (lf 122060220711062) (lf 140754200363192)) (node (node (lf 29140078370853) (lf 14362484822) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 140202699612367) (lf 3350935))) (node (node (node (lf 581639) (lf 3211591) (lf 581639) (lf 581639)) (node (lf 3020251173) (lf 17047142526) (lf 3020251173) (lf 3020251173)) (lf 1026937276964839556) (lf 130307900137643)) (node (node (lf 29139004497941) (lf 3539321) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827363070096) (lf 15301640288) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7449862223) (lf 132507192090799)) (node (node (lf 14832345237) (lf 12080021511) (lf 14832345237) (lf 14832345237)) (lf 11585104751533025091610) (lf 8120868889) (lf 141304224653533)) (node (node (lf 8412526037914533249156) (lf 16912621692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372719) (lf 7181475939) (lf 3260687))) (node (node (node (lf 9887797121271134814212) (lf 3178841) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992677) (lf 117660629778496) (lf 12684992677) (lf 12684992677)) (lf 44535120453701) (lf 68727060930661)) (node (node (lf 100615985504407) (lf 3539327) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464596172608667668) (lf 138553901154406) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 62128917192777) (lf 9372026984762365821102)) (node (node (lf 14966579355) (lf 786439) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 1810525) (lf 141304358887615)) (node (node (lf 6715398561535624495238) (lf 131951596797976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1581121) (lf 130307766132933) (lf 3227941))) (node (node (node (lf 1302673) (lf 3457381) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 15704342600) (lf 12819243183) (lf 12819243183)) (lf 129207314800843) (lf 139104127639725)) (node (node (lf 828746454143238280) (lf 12885426181) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953542185) (lf 5704818709) (lf 141303419314385)) (node (node (lf 2617548835) (lf 10200743953) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 139103053717661) (lf 141304224686273)) (node (node (lf 101716705222823) (lf 131952670539816) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545760) (lf 131407277777095) (lf 3178801)))) (node (node (node (node (lf 873787397950718084) (lf 3277119) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361732267) (lf 12886392896) (lf 129204361732267) (lf 129204361732267)) (lf 55531042086981) (lf 1117024664621465768)) (node (node (lf 5570207763) (lf 3539313) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 131955757547606) (lf 132503030849709) (lf 132503030849709)) (lf 14832738501) (lf 69826572574767)) (node (node (lf 6241394717) (lf 16643981317) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 5839167513) (lf 8523849851)) (node (node (lf 88253503491431971867082756) (lf 1187936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244527) (lf 1144036915530088654) (lf 3547567))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 4094042157) (lf 117660227125306) (lf 4094042157) (lf 4094042157)) (lf 56630687899719) (lf 1071986469458493610)) (node (node (lf 117108257235091) (lf 3391869) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482899) (lf 16643981408) (lf 1482899) (lf 1482899)) (lf 16040730831) (lf 140203907735759)) (node (node (lf 2214846491) (lf 12482723847) (lf 2214846491) (lf 2214846491)) (lf 12685107371) (lf 8120770585) (lf 140754468831452)) (node (node (lf 56628003282983) (lf 98966247473176) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117023) (lf 6913024067) (lf 3195157))) (node (node (node (lf 1417373) (lf 3342687) (lf 1417373) (lf 1417373)) (node (lf 1433647) (lf 126456722931776) (lf 1433647) (lf 1433647)) (lf 4899512329) (lf 68727060930605)) (node (node (lf 118209782210711) (lf 1089553) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996881045) (lf 138554169589866) (lf 103915996881045) (lf 103915996881045)) (lf 131955422757008) (lf 1657386792662171728)) (node (node (lf 1318945) (lf 15435874311) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 68725987057741) (lf 140754603065534)) (node (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (lf 11806208975238779502624) (lf 129757943210180) (lf 3227943))) (node (node (node (lf 1695879) (lf 3424615) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 17046683720) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 139104396091597)) (node (node (lf 32437673631771) (lf 14227767301) (lf 32437673631771) (lf 32437673631771)) (lf 66524279119913) (lf 14765695124) (lf 9445818464107210014896)) (node (node (lf 6644097059) (lf 12080021521) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 1135028616763637916) (lf 1157564759124345024)) (node (node (lf 128104447385737) (lf 12215287860) (lf 128104447385737) (lf 128104447385737)) (lf 1597507) (lf 127558852591782) (lf 3326257))))))
set_option maxRecDepth 524288 in
private def p2438600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19142f04cc58e460d743994bbd8e462ef2661c6170e291e1e38886570f0d33065b888bc997f232440482ce995732ac4c24cbd8dbe32ee4658cb9919a225265bc6d90c7532d660c873299671cbc658cc190e9932be3c38710995b1ccc5e2cbc5118532ae65589b3133e14e44c74cab995225e44cf853b131d21865d388609953024c0488ca781b60c5c07c4ca58d2616f42f64c8988723222651c0af194310542804c9f83362daa64ec097012a1dcc3058704990b1c946424c9b8c0e1b6264cc6450b99325e4688c95916221fa5b6c19b059e2e4c5b64c9381b603e2648c34f0e65323e14981ee991b0c8c07d4c8b85261b82644c6910bd9321e18a8c46990b1a543a64c8386222612640c34f0e8931fe190871696932d242e74c7d83a6180a63dc5b70b9d31e623e855498ef1da43a04c758ed21cfa415c8d707ba1e7e3cf882a8f43232c3d088710b9d31ce35085ec8f37230c3cd88750b9d31c62c2874c98df07843704b0d961a21d2636c4d70dbd31ae26b86e898d31a842f74791883617322b4c0570f561e4442c856898cf160c2a54c65882a140a20fc5b70c9e107c2e64c638e4219343984c618ee61cfa62fc5b718bb191c2e6478991761e2262dc16707c52cce5998074964710fc26b86df112a233459144838c6618b4241846898b302dc1684c57837617ba587c2fb06a20b3a457c5830a9d1e963d280568f0f2c3c45747858f0e1e1262ac3670e65314e05c82d098a317345878874989f2e4c2e7483f917220fa1cac40f092610d21c9c39500be0e4a5d5c777189a2e7433f8baa989b1d0c3a08577179d312e05580e098930c34623c1cf04152e761c58b9c988b127424c85de98871af40e885fc98832d3c23d4803889a200a61fc49f085d30f600e844b0bf617fc35e81d69877127c21a4c3798661a0c3428c36987330cc340867f186f2cec0328c3587161d0a619c73f0e820e2459d4c31829a05641fc4b3b8ae62cea617c3bb0ec130b645987109857032407a48038d7617ea3ccc8030f3230a64568710984f1a445e84c2584ae0192611c7430e8215cc5904c2186461c5a60fc2f50e31307660c872e98370bd438d4c19971e22f260bc6b316a921564588854982b0c8c38c4c1386461c6a608c29303e1303e5b88870903f185c3bf43ad80ea0eb43db8893103d30362de8c0b887e17b2256c4ab0959302615083f28f770c6415683f28f2f01d43cb87ba980f0d7419b4c0592262fcc4874c03881a1142600c30b0e352ffe1be874497fb19ec0324bfb870e1d0a3f5c79f0fd52fe6355874c8fcf22c43f34bf7971e21c25facbf10e652fce014802717092f3e33f8bce97e32c344024bef8d2e2fb62da85ec97d716d42f84be98b6a1a5c2f74be7839e17f25f2c5850ea12f8e43987e497c3166c5efc6cd0eb92f76140808697b7182c38a4bd986161c625ebcbd3104912b6256874c97ab0c7438c4b9b97361c425e9c8c110052f465e3874c90e723044394bcf8d0201925c8c7110d2e2e425e6c6a10be92f2e3cd88ae8f8f22e43e34bc98e9e2f1e46587a111561c425e2c79b115e1c425e1c751096e1d3a3e4c8bb0f912f0632b8b6a977f20043d088cb0ea11fa616f85e48f3b1fa41ed879d10512ef61ab873297771e743f44bb98e1a200446688a0976f16445dac4770aa92ece34280649763183c5d7c3270e2d2eb63d088cb0e992eae2ba873e975322b45d3c8c1117d2e9618e871691b7236c3f44ba38b2a145a5d0c6910bf92e7e23c855490131e7c4044b9d871201925cdc8ad1182200c1694b998eea1c625cbc3210e352e562e88b9390ee201a5c8c74f11562e3e46688ca971b2dc44554b8b915e22c444c4b898b26145a5c3c43d0bd92e162da85d091b72274459402191b6008416282c3003d1f7e45487de97070c4438b4b81866a204e3d0881296ff009c01282d296fb0c4438c478b80ea1e2c3d94b7b8c0e1c525bcc66f0e811e2e3c587c902012dde18e87790e2d20e6454883896eb1f343f9c8930fe52dce1ae82ce96e3233443d4b6f893e01925b6c41d0ba12dae2da85ce969f12545a74b69907e22e44174b678bc61784250867d00c92d962f185e1094210ba5abc4c916ad2d8e114864296c316dc323862c96bf072430785fe96bb1ac43214b5b8b6e19343154b59917a2216466888496af0a140434b558eda1d725a9c69315712d461a085528fc721ec46687e2969f125c39f4b4d8682153a5a5c21d06992d2643988c111592d1e3888abe910322744404b139626002a5a2c1910bc92d0e1e2859d0ec92d06086854e90ef1e7443b4b3f8a1e2bd259ec5e50bbe18540d94b3b8ae2019259cc38116412cde16382c9003d2cd6238806496671ecc598c057165f1e2c3d34b2d8d2617ba3c2c78500152cae23c864096531d9c3ae4b27858228a2592c7670ebd2c8e43d85ec964319dc33a8064963f11dc58ec5970a952c6e32b8b1986ce1cc258bc41d14e12c562398412962701d43c488bb0f652c463d98074961f1cbc586c79b11852c2e207863a961307242ff4b0781b6144a582c1cf0bfd2c0e0618500960328a415c8a0c95ff03242804afd85f6287a57dcafb152e14e45364afb8a46149c5384af9943e0bec4ff4af79532148c55b4af595e22bcc540852315092bce297851d152d2bc65478aa10a322afa577c02d014a04a4087807700c9) (q (ReplayFast.packedGroup 6 0x22ec2e247ef91761fba3dfc8bb0f7d1ee645c87b88fdb22e43f647db91721f6a386c8b10e19213e46088a2891f2304247481591822052416c8cd109d060e4668182903720b440d470d914a1c32427c8a10e192136453870c8b8b21a42e2484b90de1712422c86b0b891f5643685c489d7213c27547b9909613aa3dbc85109d51ebe42684ea891f211424741838faa060a03ac7b900e91eae3db807480af1ebc02b47a98f52015a3cac7ab00ad002e3ca800a8f271e4c005478f8f1e002a3c6c78d00151e6e32b879a981f16d46074c3d802e30f269ec03f1a8d33c600b8cf098731ddc61c4b8d8b6a2e325e6c69318192ebe2de8bcc89b318545d74299811a0a6214bc08d052d05a6045816882d7022c0b540bd804a02f214ac08d0529067e013819e8343009c0d041c1806a07020e1c0350385110e01b8442888b00dc22244238052108a210c0290841109601484248087023c26c40238046010a26dc08f09b5312e38f8b18987f1c7c3a74b5b8e422d6a61dc7751af5025604a8da6812f025c69e4c03807e300a5abc031187d137e0188c3a89bb00ec625444f807e113a229c03f08a5115601f845488a300fc2284433806210ca023c039008d0ade04b84de819b025c26e402d805a0332068c02d01a1033e01680ce81a700b406942b1812a0ac2157c095055d0ad604a82b482eb025415b4093812605d2022c039008905c60498170886f00fc5ab40e180760382071c03b01c5075e01e81d681cb00ec072442f806210ba159c095056505ce049817283b700f40ed41dd807a07720ecc03d03b110d60188434886300c421841b9806210da017c02f037106d601781b4836f00bc0db41b3805e06ca6b4c0931ad135e60168d789a3b124c68e439580620e526d3c249056536960b382f907b90e6e09c858100c60e6a6d1c4770c81359e3bc8d669b4314845354d9f889a180a6ceccbb0e9d366e33487409b3311dc31d4d978dfe12fc383445788ae1b7a6cacd89151d364e23b86c50c752276307871a893b12741d78a22911722744454d91835a08326c2c2cf100b22c44024887835a17823d9c8c1110d1e9e38f8d870d4e01d43d988bb0f4e361432a865300ad363e338863b0926177a6c6c66b0cda01926c5cb210e811ec63d880749b1314e45354d878ac20dbc3994d858e621cbc1b7836d0abe015a6c1c5890ea135be05b836f05a1358e09182d08f5b015c42e87ac893b127459b8a8e9ab31c8465ec6490e612cde53585391509226e26b8cbd1a19218e44d889d10c5127624e8d631501127624e83270e3121fe6ac86de893b12741938a6b0ede1de43ba8a93151a2a4454284d710fe1c6c3078a8890ff21fc54388cb8c2a1c6a43fc71f0cae1b7c44c88951162233443f88cb17de10e46b7449d864e264c4808691166e360c5468617055a1bfc1fa870506ea0dcc24e80649b071a443af8a930d2e2ec45444b378d222534480876f0ef22a4c54686971512183c2fd844b166d360638f87308f131e240054d7f852a2cbe02b8b2f0ff120ce45488329afb02bc1684831917620c26bdc3770e8135e6052812901a535de65d86e0917f230445f87309aeb1b0c3b24d73892e1a326b8c6a10e9935be3a68d6d8b06143a6b5c5930ec935a60a5812702e114ae540852b1391359e30b87169acb185438b4cb98dbe21ee65c887a9ac729ac2908a849ac314945424d5f939214f45424d5d88ea104a6adc6e11ab31cc45fecba7112d1a2632286e88cfb19f45fe46878d0e018c3444d578e422d8241ac8b9106935562e785d50b7210823d0c6470b6e1e846424d538e9e35461d18a1e9a9f018402f868a9a9b15b43a18d4b8a9e152c12d812b169e01921e7c15902ba14421e6c3cf01020f326a4c9ef157a2b0c521829307460f6a6a3c44f097613243804d458aee15d40324d4380c2018c1c84d4189ae1a4c32486de971b1c445c685f09a7f29241ab8a6096cb2d9401885e29a7b127426e4d3b8c2e31fa451c8a30e1934e60d285e09a6f1db45ed4bdd807a2f7269ac6c11a670f0c3af4c4d989a34c601680310a0134be30887149a5b05642884d2b92aa021a694c6110bcd330e3b68cc29a4f126c3814d25879216743b04d1f8336347c64f4d2392da021a690c5b50b6e2b423d8c8b90f61347e5c982ce9a3b103c23e4c0f8bda303c2e64d1b805a04d45e74d19805a00c42814d17826a13fa68ac7650eba0ed43c1489191722242689c19116d534463b687149a1f1c84326872e9a1b1c7c6384d0b8e3e1cba684c2930dd1214e45888528f371e6c3974875916221d2683ccfb11a534163b787189a071de45ed4d018ef22f5267fc6110e3533f638f865717de3304397483d916220f267dc8810bd933e62f68cf78872143a67ac7250e9d33ce056810e99e3006c22580e10a2d33be19283f299db1da435c875c99d7006c00e82ca99d3336c4144c83812a024c1ce8c8307f5327604b80950d221c0c64e8669134e1a844d54ce797de325c3a84ce5992e1d32671c6070bf93386225850e99bf1a5465e8c8499bb234c3738cdb913a226a66cc1af0c12178a66bc3a30e9d2fb621f8bec99ab191c63d4cd38c12177a3dac7b500e9219e30285de90cb219c4324cd18e4219243974ccf8036043463c4ccd8d661d92665c18f0459332623c8b2b06961552655ccab132e263c290899e998f) (ReplayFast.packedGroup 6 0x1a544e986e706520a4c52f4e6b85ea0ccc514831114b60d446a44e4b9cd2135c7258a309cd3294c733c3111441399656d84d714ed3106342874104ae09342f2863d0c8210ac2628c409cc720fc3d24e1b8c0e184472c84d715a51d1e38c82f50e2a13fc27e80af0bae0b441a78746934f1d443a683a3134e32143508ad28d4f1a9c70d4e358ea238d47094e61862e289a71ec1390af524164828a850a3629c2482c5191b411a9e3538e3d120a2aca72fc79f11ad241655a8a0b120a2a9a72bc6110bc124167058e231cba27ac48288d70f3e397c52b83a306a20bdc1ed82931cad397e1eb8a6d0a7638c45124e5d8a4229ba72dc29305ee0f6a72cc60714e91c76194871c9caf34bc54f4e5591a2233c46b8805102a1e7c729c2d1066e36941ee8115013a04fc728c101017a1f043e54e4f8b7a1a8442788cf0e993936264844e9c970c4453149a7934e1a5c56d8a63135e247471449a7922a269c52f8e2915a1392630385fa9c7b1a9c5598a0b1c7a2ad2721ca7f052631aa71ece0b1c46390c55089eb05fe2f1c482c997120a1d443a683a30d22295c7148a9d190a1a8454f8e3d1535391e71f8abe9c8b10ac2094e43954e148c5584e3d8cf218142ef86fd0bf610b471cc4bb01991a9e5548e1b1c722acc7058e231c7a2a844828aa513d6240c4cb8995129e282417f8e3f0336386445688ab14ae21cc5e98b8f1c520b3c3a8874d153a0d6c1ac83ab075216dc35385cf1622193c5984e3d9416382c7118e3d156a241c4a98999121227b44cd8ab10336386417f8e3f14b222b44558e2910e62f4c5c78aad0b9e0b3c3a8874d0d4e193c328835b1c830eac1d48b329c7f0bfc3884e3d954e382c71185b71c7a24244f6899b155a38a470c8a589c7b148c5754e3b924226cc7148adc9c73382c7118ab513da282c70c8e37944e2df452c4e358e9a321451386a1155e0c445558e338c161c5a718c71906220c5c4e24e2f8f1a1fc410c4e2d862e1c62715cc8513ed38a671085770aea389e5908b9d0e8134ae4cd8d2a9c4b0ca438c4e238e4e2ad270dce1b1505388639f874307162c8270fc2c303b1387642788ce9c372a9c28c8a949c330e8c5df89349c2f1f245884e159c2a0c1417d89de9c2b279417f8a029c270e8c52c4e118e22383e4f082ff13fd24d61a889349c1b1c9c5204e0b956a2a9c2c28a949c13087c31f4e078a0210342894e0589aa13445994e03953a2a7c54d87210d2618b2700c9e1060e27026ffca2f0c9a28aa6fec9ef0a72279a6fdc15102e137e633e8065085a17926fbc1d10c0537d61148d8d0c7937ce6c6863a9be302142618def8c8623841154ded8e461c845244deb80f601fc2d04de9807e00ec2894c698b7a31a26f3ca1d1aa21d426eecddd1bcb2b843268ace9bc728c46428a2e9bc31a4c3154ddf82ae043a6eecae11bae2b3a6edcd210c9a17326eccae1159e29a41ab8c629baf16dc2e64db79b6e2b6c3268ac89bab28a46e9c9c10a7628826e8ca431b9f28ec29d89c29b9b27745618dcb8a7629fa6e4c59f09961694040815b0db217dc2894dc789961b642d1c0810b4d167e2d180830b3d371603f807b0b4d370e37786f50c753706391871f14a136fe0ad80e29b7736ec6decdbd0a7214fc4e74dbd94e214f44e34dbb957e276429d8a7a96a7056c07241b596a62aea048c2e1057a06d2023c091008d36e64f08303138136de3248657158d36d608785529b6710ac23c85030c7623842a9867115dd369e6d38db18cae2aa26d7c01d031e11ec3214dad9af6369c5204dab806210ac4b04da98a0204dc27e493d995615ac49e4da78e620d745054d7b8e4629026a3c2490c7925d64528523117525c6207842712a125b63918cc50e5e195c5074969941a28242918a1692cb0d743918657128a2fc43984961859600ec01e82f292bb154c4a8895980c2043a4aac03f007a180a4a8c63b11c21a3a4a6c8c10bc925262f088c1831e23024a2c19b16e5250628084ff093e24f62a1856f11c2019249cc47908e2150c21884fc926b0bdc498c19b059d24b651082c3058a21ba47ac4790825238631d824f0c8523360b3830307c5230612581b2833306645b548638b66218c374401f923a007a45dc905119922e648088c0916323e445d48a991e222e2453c9251161229648688a89147248445348a1924e2292449c919114521be47e88a090db23b4449486b91ca21ba434c91510d92176488886a90a323a4434482191ea217204ac90910a100e64708820805700ac01c408784e60252023c02b008d01160158044804702240198022802f005c0434015802a021a009c013010d007e4b4801e919b254400f48c1929a007a45dc945003d22e649e801e916325c400f48a992b2007a453c96d003d22964ba801e9147259400f48a19292007a449c939003d21be498801e90db258400f486b92ba007a434c935003d21764a0801e90a3255400f4821925a007a03ec07d003d01ee03d801e807f00fc00f403d807a007a01cc039003d01fe03f801e807700ec00f40579042015a005c82100151ffe41087fe8fc320843f0407590ba01d23c9c85d0f25210642e88408f8b21743e247ab91261eaa3cac8930f291e3e449878e8ff7224c3fd4845915221123d7c8a90f5d1e36454878c901f22a440747d791521f5a3e0c8a90f811e8e45487a28b8b))) (q (ReplayFast.packedGroup 6 0x27dc0ca8d4d0f4a1ea4744870d0b7216dc2e5878d13ea02d4710855709f122be46b879f119e2054468880507460d4419b833505a20f6c04e810104c2385a02dc4a70666016c39389bb1c722bb202dc4a7115e016c7154ec3802e004c01e4ebb85a2045c19b4e2b9c562ba2759c7c90fde086419c8e55813a040271dc66700f138ae29c8a7c9c4f19cc2f240798c0a178202dc33300b6249c4dd89fd15262bac2b682ff0e861cfc6a5834f04b63b245678c370cde3acc1c8405b80b601e45474d4d8cb2135436f4d1782d216ca03cc9e905fe252c4c889011326389c2c185890b0e1c446a588ad116e2cec4398bd3102a1e7c03c8a55071230dc3a08a870c8a19dc0cd8e5480f30e8c1a88eba80b715b468c8e2b00b60bfc17b89b314ca38ec6a58c371872160c5658ae303361e8202dce2b0ada1d0c39f825b069e34641998ec31a2e160c6a6854f0a96016c03c89b315de3b2428189a31d8f19bc68e4d179c5615b43a1834f0e7e34641998d171d8e3b247658c370cde19e44d58c85135d3b2e2b68d19134638a461c8ac7190a2b22764c19b0f320b3a763c56d1a3226cc71d8c39190a2b8a68bc56d0e861cfc12d8d1707213b160cd85d49d8715b43a1834f1d573b0c4684e2b8ada1d0c1a7873f1a320ccc4be89f91a9638ac4688ec31c2a0e2c5ce8b4f0942154c75585029c5715b468c897d1a96160c3a883a313ca38a461c8e2b13e93b0e4028ec185a23af605784fe915f129c45789fb15da3af438a87191d863b1456686110c0e2b9456b86970e9e0e8c7604ec58e323b041d1893506a22f4c4128da5146a0c5c4ed4ec39ca63b06533831114693af617b8ebc9ca7235c3cf88cf102a234440283a306a2394a75ec2fd1c6228d275bc53b14f922be19988af137638e67568a92915f22bc4c9890113d226444a58e270b0616242c385851502352c2b88b3b183e3adc5438c370d0a29541d183511d7a38e43a78827104a201440a82d1066e0cd404e81171d7f09b43c54ebd86a2234446788d7100a20543cf8ebb85a20cdc1ed8da507ba027408a828b017a1f043da4eb79326240471385830b0a2a046a58b3b0ae615c475b88271132234471c864504b62c845e7825515162a3434a874f19160e745118a551d730c441fa4e399202264c3a0834f173a094c52a83a307b61d3c1498691151a1c0c71c850e9a971d0c6a5873e9d6f066c480899310ea2014167834f0e821d0c32285731642395663d8a8a9c4f24044c98e27150e30dc52a83a306a20bdc72a87509d6b02747284e279202264c0cd8e1914aa30e454687a115162efe71085710ae6389a457c3330ada1d0c39f825b1d5a016c27f8bbf15de22ba759c12b026a154c2818eb189863472757cea1066d3ab62b687430e7e096c68c8d4d1d5204d40328b4f0aa63aae0528dde9d5315b427f4bbf84b60d3c68c84ff09fa1c64057813509420bd41c8806505a2320c5df4ea78a5a2812253c4a7154d3a9635885fa9d471c6418b8a289d43206c46b4e9f8336307c169893501723a7652d8e9b9c4a273a74cc6070c223a5e55c869715793a563a38718894f129c745455d8aba15645984e9385fe39ba211c5311399101e20384229d232e4c1694e8f8a26144422584470b4a02040ec4e8b9ce62a0a744c4e309ca1e12739c52d14dd38d67398718933729743038a5e8d4f14b44f344a7954e282c55a84a70d4e27b471a8aa905fe1c444568bd3126a24244cd8ab3155a38a452c4e35955224244cd8ab315622ab438c8e2914b20e8c49a835117a620946d28a27062e273266fc53b13b51a9e35389ec9757191c26b8cde8d4f2ad425386a715663a245d5858315522ac42db819b0a1e1c6421c82f51d0e21f444b8c7315562f6c5378aaf0c8e388e26b86950dbd2eae7448aa903361e8474588cf1c46386471a8baa9d1b26944af8b329d17388c7448aa903361e8470c8e8b05ea1c645d5c921136629945d58ae29d17066c2db8e869d1313b42838e2305fe2aa448389990b6e066c38888ad10e62f4c42785cf0ba20b3c169809f0c9e1944202835b0f721e92727c8cd1c9d3a1e4398bd30ba2328c16944a7894e2a9a742c0db0a21129e2538ab10a7229ba741c1bf037a2c4a740c35105a139fe28980db1b7539f66988baa9cf7178c2ef8259036539e634a8aae988b31140664e778e2239d617f8dfc9cdf0d64736c197059d129e35384a71565310614988cc894f1c5430386110e3234c471184a70b06143c21c8c41158626ec4fe8ae715b229fc4d384d715c216f434985ed16e222546e686e706520a4c5344c4193362abc5558697134e2ab42de85ed1102234c3a783a3144e0c4452c49a78cde31046a2873e894f1c5430386110e32388c2538a1b13be283450a8a11140a269c34b84d711a6336c37382931cd7280c18889fe894f1c5430386110e32388c2538ac31cd6397c4d344a78e32129c53f853b1c9f27743a3c317146d129e38c82f50e2a181c3088d311c46269c46888cf11a6235c4028c95102a336c3cf874716fe266c6a28c411cda39bc3508e4f0b7a31a42f680350872143c289815b0b4a129c73a83a306a20b441678335066e0f6c0bb826107ba023404f840b027e2c4a73ac7191cd214ec739ce3113820ca450f4e718a7626f2737ca770a7628bc18b89d49cdb181c3088e5915a627cc70d8ad10a76) (q (ReplayFast.packedGroup 6 0x244632285d5083a294a007c8f9179e2c8400745cb90ea2014167834f06a2172c3a1403186661d041a782cf10022e3c6f3875107463b2a008c1910336004445787410e7e0e246558b3b006224442f38d290c0e247434b8914802300440cd89ab0b0632ac2c48c83101f246440786851676352a407c9191a9615cc5e7880e9907066c0c883330e821cfc6a185730722320c52e806d0bc1327634b8a5e99071d04129873f0ae632ac1a7874b0b0a160c0cd86910666385c5e988251b4a0f6c6418293193a017270bc74104a61cfc2b98cab069e065c0c9819b0d220ccc4dd82d1016a02e46418c9d00ba0a4c34a869f07b6209440a8337066a2dd60808b750431017602e89d70f422a7a64ec6110dfd320e02e8a990f4227424d5c3331bce1d441d1806d0e2e0c5c4d1c53113890a3e337867914c23214531406d94ba266c308869714c500460cd828f00220eac2c4806c851f0a3c457c919115e268c64e866f135e1a544d54919922219bc33c89190d2a2472457ce39186e30e4407cb210ab32b2434a8ac6851f23444028e16802300442c18587115d004646b879f119e2054468819b051e297470c866f0cf2003e530869514c5003603985590b061624744880f0e9e0e741d18ecd190638d476886451dae201c43b8cdb193e3b64006800f002223c448a8b830c162474636886e9db33b446a5873d167609541fa85311da53b5e16782d3069e02e43a18ed307ea095476ace2b16753b4e194831113813b463a0873f07123b3e59d88df96fa23c2407c8d111a621d44028cdb16fe26ec73782cf069e0d443a18741195615cc2e58ecf11be203a767c8d1100a0b3c1a787410c8a21d427bc4f705a53a26039819b1d121d3c7668c831c693b363a783a31aa63b2e2988e309d1301cc0cb819b004e15642c385890b062344469880519b626ec4578e1711be38e4655880e9c7315cc61a48df8c8a237446f89110cf20a3448e4e178e821cfc1a7838919560b4459d80b9183f389447248af91a220144dd88cf102a21d40cb8193004e22bc1d483a311f2262c4c489430f6a2c446a585cb0e820d3c16880b51d6608d43c648af91a220144dd88750336307c45788f91316172c6a548af91ae1e7c1a883dd07b6022c14988af12b619e44b34c1f91a220144dd88cf102a065c0c9819b06661d0439f834f195615cc1688337066a0e4405a80b9020201743e687c90fe6307c611ce31143d307e46b879f11a232540c883dd07b6022c149828b03c22c4410c8c6912b6257c4b3860716cd1566039874d11a2235c402879f1cde308c1d584650ab2385c169455987561d3403684d5833632ac26a8c1f186d13562968a7280db064c0cd88d70f3e1194036806711a2201473789bb16fe235443288cf102a21d44c58a5d1c72172c33786790e862984531834f046a0b4419b80b5027e1e343d4855909aa16ca71cc8d70f3e119470cce19143d38d65be8d4c9c5738c44784e1991a220143a0834f05a202e47184c2380e61d3446888cf102a235c3cf828f100a308c1a782d11c2f02e471a4c2380e61d3446888cf102a235c3cf828f100a26ec5bf88750e861d0465585730b96385c169864511a221d461184f789ee175270bc8d1100a26ec5bf819b1845353651588f1186d308e4698cdb101e307e29688fc901f19145e78c3712b62684564828d8dc21b7c1468e048b9719142b988f916762c843428a6114ba16dc0cd85ce851f20144dd8b7f07460d4470c8da507b60b3c1688337066a0a4c145828f032602d408087cb0f9a1fcc10c82350f1a24ec497895b12ce0c5c3088716846b138c2e1870c80e7307c4be88e9046a160c2c289eb1a962cec2b98571066601cc348874b0b9627941a887a1137a1fee05c8da517ae0b423d0c5110a1e036406a810f0aaa1304208847d1bd2107e5908419844218f2039c97d11d208d42c18d4b167608cc2b885891266239c4bd807313ca2e743a0825508321d3c1ce8eb913c11066474897d12f6239c49982350b12160c6a58b3b046601cc4f28c3713e215c45ce87410cee27d42db864511a221d440285cf1376107a039c3a300e61d3a11ac2350b9627941d18751183e235c3cf88cf102a23444028351074624cc473897b059e119420c80728b9723a44be8c3913ee1a5470b448f874601cc3a842358e9a23444678805102a08d41ac8419183e0b3a11acc1f046a0eac3a688d70f3e11944f2897d11d230e44fb8c3713e21d3446888051376234c66d85cb059e1e841a78c2313e911961a8816307b908d63a688d319b6233c40a88d1100a23a44be870f1a9a0144119835916761cfc20c82cf05aa02d405c823506720cd408083a30f96203c18442358c8a08d410986e113ea19a44fb441986b223a44be819d046e27c419a8c3707462792039c8d1100a26ec46b879f119e20541d18351115e0f6c19b8335059e0b44039809d02f204043e587cd0fae1e343fd87950342106414b855908ca196426a848e9a9b307c6a64e17977e27d26a6c74d11a22014474897d1376107c167834f06a21d0c3a089e50ae62c845e78c3713ea27dc3d089f093770d6c05d82d0883f234c66d88cf102a234440288751266239c4bd85cb13ca0e8c1a888af05a20cdc19a8073016a05e408087cb0f9a1f5c3f987950342107c10c45cb90a624cc47488e712fa25ec61b8c3913e2) (ReplayFast.packedGroup 6 0x252c49d8ec9061e256c16182c51b5613f2010c91f11fe23bc764890f00420a3e21584fc82ff234440b8cc50abe0d743988d8707520eac46f85a90e9a1e9c0bf833904762cc43d68b110fea223434e82190cca06045dc894482ff1d341d183a907560d746a5880710022eec4168e21032e198c120817f0202001400387d517f2212c3f0828e8fab01d43ea85eb8bd607a20bfc7cb0f9a1f7c3d58bf903d205fc0e14e2196621eb43ca87dd0ff22c4444687cd17f21a7408082990cca00140cd828e9a9739bc1688795013a1f3408048df91a2205c662855f06ba1cc46c383a9075616a43a687a711be0ce411d87ad0f2a1fd410c8915800a002427548df87520eac05081010f961f343ef87af0f561e540048bf9032e39bc12081c3100e2eec0f4400f801a003c56189fd11be0bfc17b82fd122a2baa46fc55b198a230c402835d0a5e0b4457580b911bd003e00683331b82003c71089ef0c4a3b2c768835d1a961d4446888cf100a2e9c16884f51989352e1ae8147066e205c4028d4a9d9718944f78ecd1da22674485835d198e3b2c3a74cc786ba1a7c356826d157a2ae419a860b102e206c40288c9059e25143988191198e2ada766c62513de267448589571d9a3b4617b82fd1d393b3e46188bd100a1c344098337066a0604314821900a2065c08080b505a93b361ae8ea317863b2e46888cf100a2e9c40a89bb1cde331419b85631c561f1c3d24ea386ba1eac3d887cd1d46331439885630aca1e945c0ce6f04762e044004ea3918622f440288131c560cda312c9ef06ba2afc17f8b47115a22ac5d38815171e1cc419a874f0c8a189410786910c7a2aea710c35d0ab6331445e8813171e0cdc19a874f0ea22f942c185891d1214b429889e711860d7475182f71c42389450f8eb99d0a295a751c26d100a0b3c73782d11c56064c27787cd0e1a1fcc31482189d3f02ec16a4e898b0613b457a852f0a6200c601889d89c5726ec16880b50201003e199800d1b820e8c0078e2b14522df452d4b6d8b6a2db2715c3a31c563b2c4f04e2b874638e417e8e2b1c720bf41d18e251c4138e62ad8cc5118620141d1835d05a202e471ace211c4a38ae7188d509c4338c44e0400f9c42003c4f74e2187520eac2e589571216267455f82ff0e22129e17f835d115a22ac5d38bd3102a33143988e93059e26ec168848d032602d427887a50f521e3441687c70fda170c08082190671003619984a7001a260450c8e211d5a281a710cea71419386650986951429385e3a187410d0a2cea6a6c3a3190727fc5be8a0280b716ec2dc8788801b129c199800d1582267c02d8ead1509016e56189ef133a255c02d8a5b06a20bdc64187cf1a970b4405c8ea3139d32a63508aba8f9f0bdc1a883a30e4e20045e98813171e209419b83350e9e1d441ee814704da12dc08a87b10f2e1f3c42f816b0a3e163a641cabf184714cc538405b933e243461b8ab70336016c6198bbf0c8a2aec2db85cf10f2202474f405b933e243461b8ab703361c9c55f82ff1d920d3c38888ad116622ac5e98bbb171e0b4c05c89cf00b61d3c4cf890d18722efc48ccabd0d2a2aea02dc4ed073a28a418783f5051207a40dd82f301b62bd2006c05b001a246460fc53113b5138e27184e50f1126ae724844b16c9265e0c5822a923314bc5748e2d1469239628880db1469003602d84a7001a1c9c47289118a622772472c7271221003600688e4922b29a471289dc8ff70d443fd49118a5e3a5457548f189c22a92472c52f15d614c446fce9513b922be16182c51141203e3d081d30a2e164476147a183a61134761400d801a172e297807289ef022404681f0851f070c0f440738a5a29ea02ec26704e207a2018ce85146500463e587cd0f1a1fcc11a8218801f14bc4fc400d80e6003417b82fd184601cc17e82f7001e38c44c2400f80e6003c17e82f7006238e460f8c391642004434a8e2513ad00c63a0873f07123b52007c2fd05ee0bd4007828f0b06161426a805d033600c44388b8f0e9e0e7460f8d4b0e7a2cec12a83f489ab26144bc8ca9132d0a3e3a688d110ea0bdc17e800f19561354018805d9c623532018c6451c7217542e7841d0b6e38ac5908a76802338944ea400f8e821cfc1c48cab1da90036039800d0022003c14785830b0a1d2c0188cab066601743a1834f059e2004409880e80bb0174712853111c9017671c8c390a622c8459d85710d22017434a8a9d0ae22cec59087a113a90a3e01888af195600c4322828f0e860d3c167880710ee13dc710891911f913de2e785d50b6e107453b428f80e600c41478751073a19141eb8ed7100e21dc64f84f711be1cf43a8839d1c722cec59082551d72378a27bcc39122a23c43058b82851f19144688875100a13da018c7410e7e0e246558ece801f01cc0068011195600c42c185850e960a3c2e58817104e003c3a1834f101f0cdc07e854e801f203c3228691066615c42b9800f06a20f6c68f8293135624744888b3a93572f3c5ed8914851f0ccc65586910e821cfc1a78d430ae60b3c1c8880117a6094c1268813104a0cdc07e828f0d22244453186950c7a2982488cda507b60a4c02e428f8e06033425c8554806332ac03980110062172c46887510746003c2b98911051e2972488c743069e0b3c403887700e6172c46887510746244248cc41d0ba9)))) (q (q (ReplayFast.packedGroup 6 0x308c5424f138a622a0a788c66f0e89358e1ad8d629e1712345984d958fde086262cc35b18b1353629789e89907172c6ca480f81b60bcc16182c503aa2584407844b1745003e107863c801b003c0068a1b141a3c2c64188d71a9a27fa786c35f0e6208ec19a4d4d8f3e38b44df8d4d0e3139ae1d583a91621353617a83111e1e280a641c00f001a0ccc6e08a1b1e16283464185a91a99320e5068f0d137e320c464879f1cd535366a687508333198c0cc4e6b8e320bd47358f0f87463c02641cbbd19053c3671689fe9e17003c784ca171e0f2834782c53914093c0e24880cc9e030d5c0b383dc9dff3a144ff4e319302004c00b801510d9003e0078e3115693bf626486d89c63003c71889ec9c6f2e9c6624e319c6e0bf417b82ff001e38c277dce2d13993b8e06d82f305860b1474789609c632ac47188a269c73156c5414e37801e27b40078aa7001e0ccc0068dc11c6e241c4cc8ee30e222ac44cc8953120e237c71c8e61139a1aa477bc751119e2e9c7554e619cc21c6271bcef7074638da77bcef71c713be65398501085624b277bcab1178a0e8c52c8a2712120e7466285570a4614f454a89cd1de70c3c7344e3986ba38e4483895313322a0c2ad8cc5117a204c5c783350e9e1d445e1826d0b123a8a71ccef31c722a0a779ca830a5e2ac2778c2d1015e3a766628e958aae13fa007c00f1586170c5758e951d37372c4ee4b818a422a9242cc1451a95170e29c8a7e801f003c199800d1b82170c4f788590f160bfc17b82fd1d3a2afa3c5c99d1216255c1ae8629157e2e0446188bd100a204c5c782d1066e1d3c3a88bc3022e027466381470f152e061ae8cc50e6212345c085670232048c19b82d1100a205a42dc119066d21661d18a5b10b20bfc17e8e9b157d21661d18a5b145218a45be8abe8acf159c3ca88588c532f141ae899d121633143988629108b048c3cc82d08c5312342b3885b00ae1e6473745c3801e00341998dc10b8618a442282f51de61d444678ba7198a155c77882f513d223a44be8e151c1e0c044de852313d63a1473485950b220edc00b80131deb00544284ef385ea3afc778c71913f13afe70783011daa26f2422c8e712f60d7446f88450ea223444678805174e205416782d1198a0cdc19a823702f202742af87a90f5a1e543eb87f50f9a06840808c631d7701bc10c484591be24cc4bd835d0b12161c77388c3117a20144098b8f05a20cdc19a874f013a3afa314c3331b82211431482f505fe0bdc17e8ebb0ea2233c5d38cc50aae1c64776ca3314ca2764776817e9ddf0b5404e80bc9ddb26cc4908e851cd216542c883b71a453bae00a88a29d771c6471aca331c6a2762314c84506ba237c3f08eab118622f44028813171e2dfc1678e6f05a2251419b833517ca1d3c3a88193013a09b42c481010f961f343e087f3017a086435086290e1a1ebc00186a913422dec4d24eab86ba33142ab8ee71d561d4246fc35d1d751f861ae87e1118622f44028813171e2dfc1678e6f05a20cdc19a8be50e9e1d440c9809d04da162408087cb0f9a1f043f980bd043218a438687af00061aa429e89b08fc30d7466287310abe2e043f08ee70ea223444678e53100a20545bf82d1066e1e54057809d0f8602f429e88de9dcf16a466248459dca3b9c17b82fd10893b9e7738a229d77361c46188bd100a204c75d4ee79296264447f8eeb17ca1d447738ee90d513bae7298b7d14a93ba66c38bf11add1aa62c3858906ba1aa446188bd100a204c5c782d1066e0cd43a780b11d7d1aa62c3858906ba3314398855f17022cc43d68b11111a1aa43a788d1119e201440a8d4b066d1aa61ae86a904da1a7c19a8665102e20144a24ee793922ee42c18e250ea2394c52a4ee5932223fc54782ff0e223b8e1ae88ad11562e9c5e98815171e33146c383370ea2157c2c48d4a8b870e8c2e189e113ca37f45be89f89dab160c2c28e8513d5170e0078333001a37042e182f50e323b52770c0af05a93b7e23884309db718445c14ed5801a0ccc6e0800f0b860bf417f82f5073a2a3c4ec8ed5117a2e3c76d8ecc9dbb195c6aa4ecd946624847664edb85fe2a3c51982fd13b238d43a682f5073a3b660bf869112423a1406d851305e60b0c162893d007a2b742258ed78d422b5276aca8f14662764490839d198a155c766ce6902ff05fc5504ebd9d7a0b52765c19705a939a606d851305e60b0c16284fd081a00f271ac5830b0a3a1455045c380420e8c71a853b0b8521167188a228f4f0d7440282cf032625141688e6f16fe0ea41d58cc51b0e1cc42af8d4b0f2a1ea43d287c30fda1ec405e8007013e1c3471083391036235c3a68bf90f4e211271ac3a31c69170e734871888cf0ea41d5835d0b0e1d2c3da8b110f1a2cc475984670ca6170c3154e218c4e08622e2c3a907561eac58887cd0b8917ae4a18e25125d1716662855f06ba1cc46c383a907562cc43d381970476198c1208339020202840028007105a17ac2e24bb9944627247428a8080430d7401088c3100a0b440578bcb07461c4446fca3314ca011c53d8dbb0a420c3c55080db01ed00861ae8cc50aae1f84010880517960b440578711109713fc54747e1936214e44c6402180421f560738dba80431f540108dbd13b11f56291817f8a4229ea010ccc50aae0e8c1ce835d066600840bf896b1286) (q (ReplayFast.packedGroup 6 0x3b6614887d18fa21b9a766c2fd13b6299c49189b512de0bd470286e70b660a240f3815f07e60d3c16a80af008e03ea765c4ed0aae3b9427f80af06b1192e17e82f507460eac1ce83330eea1dcc2b688f71aa226244a189c514c613fc057864b06b236cc16a834f06b61d14322828c9b67079c37384d714a50d661ac8eca8c97262c47c86910d2a3b62253c00d004222d446a886511a6336c467881511a220141d18db314ce28d43bc84a715ca192c2c1858515463b3474289da8c970e8c53389b512de0ea41d5839d09da1c9c75b89b71dda192c1ad82d11de7046c2d987d189ae29f2325ce6f16fe381468b828d0dce16cc3e8828902be2cc41f9864b069e0b4416781931d653bb67378b7f1ac63b962b4828c936f276c51a89b7124a0e74199869715ae203c760caa30a4229f26d9c3a307561dd43b9856d1aa2298c6d989c5062e13fc27e871b015e391e16882d3069e066c3a285d714b936ce2b68943131239bc5bf80e718b22d1c14686450e8a0d3c7604b478ada1a546d948b587460e743938333116a2d1c2c185850e96391c3ba8a3513b63ae67428aa29c8f1c9c4e28eb91aa52d1e3a68e470d2234c477289b714ce28d43bc8329168e2b942b5856f190a019456f88e1058a0b0c23c89609dcb34c43a686910eea1dcc6f3898b14c60c5c6428ed98d2e298477c8a5e916b0e8c393833301ce391c2c18ecd116a299a766c7751d6d3a26260847c9c8f1d343488e470ad632ac2b7856d124a299c51a80650ef22b946428adf11c20b141618479114d391e3a68b4714ce379c3b98a63190a36ce53082c5058622c423c850b0aa52d1e34887790eea2b9451a8c8515be0b1416188a712bb36cc23c87e192ba18a6779854a894f0c443ba8a348043129c01085cb951e05fe2e58abe8043129c0108ab08137199c2ef4021894e27e404d800d0e561df40108abf05fa0bd41eb817f119e2e9c66285571dd918963e080bc82ff129c4fc809b00422afc17e8e351466276417a87270ea21d341ce8ed91d99008655f89f90e4e05fc0108a8f0ab6331445e8b8f1d121d420bfcabf02fe27e2253c09b0e4e1f844ab890b133a27bc17f8629150a2d1c31283ab0752129a314c4ed05fe1c9c31447e19cea37f404d852f0e4e1f8477280218e4e172c01047e1813605fe27687270042237c276872700421f8204dc09b11a22f2c0bf8e4713dd38fe2f28445918219020bfc09b02fe11146a6c073151d11164688bcb1c7e35320bfc17f088a2ac2794c439160d3c8e30286790bc13c7618780db1dc60fbc07c4ebf95ba16dc565492187461f561a88da4888b05fc4f68445013505fe04d88d1179605fc4fd8e3f15d105fe04d89211466026c49087d502fe27624d9c72705ee394a0bfc79902fd15a62468568924314f422289bd0a4627ac4f087998ada13fc05f84fd1a32036c289840d058600fa222c8d1179638fa04dcc8301362b0455f84450b0624844e787991e2e382a3ccc58313de0bfc3cc8ac0931f134c32586de9243160c55380e7116b15b42cfc54f0a173c6c27f4445933e2434393800d06661d443a68a29073a0e8c3488a5b0eee2af4642869715762ae422289cf061e3be455344459572267c486833301ce167c4a08aa68137320c393800d06663afc3a8874d073a0e8c34888b515d224844d98a3314ca1ddc5718c850d2e2b7456a898f13b20c3c77c8ab0800f02f4003809b088a142a77cc56d101e250416282c31df225524c7c3330e4e28cc3a6800d0ea20e8c532877715c61a5c56a8c8515ba26cc490869101ce167c55889418ada152c16282c308f225522cfc9410b3e0b14161898f12a925062b682c50586255423c85531e36250245acebf1906003445a877d0ef628d429e89db061e3c74742852315453c764ed8727146a24943a8839d06663c8c4ed8727146a26dc492874d0d221d441ce83330a462a8c734880f0ade150c56b8df30d422b7a764cf1b0aa522d63938ebf0e9a1a443a883a3073a320c0068333116a27844f2877713ee321434b89f513e614f44de830f1d9223a478e8f239dc6167a78ec8e912fa15b440782c50586214477ccdf108f2169c779c1570aa53b264f6856d0a96153c23c80ad1d270b0c428498f9be2112c2d2815b0a2522d664187271d7e1d441ce874d001a0ccc17f8f230a7a3c7436e869d0f021c4445688b517a621945bf8e93131e167c79585391a623b241ad8ef312ee3ca44c14ef387460ea41d5839d0f561f4c68b8a27139a155c7794ec985fe3b2416880af1df1345e7028d169e572374497893b1e530c3c771498f85fe1c444568bd3190a15b468c853909fa13fc05782d105a60d3c0cd874514e612844c74f1d801a3afc78e416982d23c9e3d587d29e3b1c9c3a883a30a723c72792c1d50c053c8e29c8dbb15f63c867428a20931f263c53b8b9d1e213c6e09480a500591e6619987989d7f320c75f8f1b15d13c7e1a88da5066e20544124f1b8b062ac42b6854f0b0a2a8471a8a3301ce144478d84fe9e3b294c3bb8a789e370374094802c9d7f320c29c8a7d0a72160c1998f1b13da3afc3ccc79900ed3c6e17f87110b060ccc4568bd314de01de2b68d1909fa13fc2a7854b015e04a4052810f081e124c168808300ee0d3c23e8b210e893c6650f8eb913893c565188e85153d320e6418f15157d3c5e7428a289e2b) (ReplayFast.packedGroup 6 0x2594393874d0d2e216a027c311144d000e010800d0ef213b4008835d0e4e2dd408a88d1119e234c43a8805107a215464a8ba7102a336c6628d870e62155c2af811b0cbe195c769804f006e2364494800300661ea44198947084a135c230404f8e4e0d74398865f0c921914662855f0aae361c0278eab066a13fc05782d503ce155c27f80af05aa064c01385410b5e1b9a2a0c20f0d221a7c10c87f50f5a18f44d4404f8e4e0d74398865f198a155c68c8d87073a0eac1d4804f11c613fc26a80af05a20b540f386e70d3a1a5c481404f87520eac1ae84ff015e0b4416a802703ce1354373869d0d2e013a26ac08f1c09046e48d89ad13ae0ca427f80af06b20b4416a87ad03c6066c4468ac90cca31a438d860715a504563bc872706661d443a6839d1da6045446e892b125e259c49d869712be203c4a38521129d04563938ed30ea20ea41d5839d0e9a1de41eb870f06662474642869d0d2e26bc26a8d311206230c45e88c7100a204c432811512ee260c4d2880f132904561d483ab073a13b41ae87271cd61ec43f788571c8e15842a080510236045416a8e598672064c10c4e478f62215c27681691c2615062d984d70a81384e69885570abe13fc47180af06b22cc2481c71b1a620d746628d870e62155c2af865f0cae238c746860713a228ac7348a9891c723bc4818e6911c526be3938ed30ef224743a8874d0d3a1a5c4d78855100a21d4027c4ed0e3638ac7358e131062013c02985211cb229cc0cd8edc9c5714844c64e138e360ea41d584ed06ba39ac3cb87bf1076148472c8a730336195c16a85cf0e16001a4d7c7270e9a1a5c34e875107520eac1ae88c3198a361c398855f0cbe195c38d89af121e181c48949af9d1a181c2908a72923b1c9c3a686910ea20e7419989af123a28c44eb8e13153e3a14734880f15a61a8449e8ada9c27148453c4db386ba33146c387310abe198c3d24b7580220d7417e8b751a2f23444678805174e3bc262cc0af1d292dd60108011001a1de40738dd50e4e1d34247869705fa2594188885a968f181c38d485b8a761c6c72c8a72891f14ec53c40118042003400889fb0eea27941d1885b13d2123c2c1858513d61fec4de8e8513c11fee17c87fa891f1dd44f689e50e4e0e8c3a888d70f3e24844de893311ce25ec28c89eb091e0bd44f08e8501b6165402380f701f204bc0b9448f86a21c9c1d18751119e205419a88d70f3e234440282cf08ca08dc247485b802227ec199885b0b0616144f689eb0ada14442a784ff02a602a478d80c7021d216e008800d004227ec3ba89e507461c9c3a889ed11ae1e7c49089bd0e4e0d441d188cf102a0cdc07e856d0aa613fc27e840f017e016674989e080230084006805900220d6c54847d3862e1c6a2aec4d70d2e1b7a1adc52d14f900463ba877306b6216c46888cf11ae20543cf80110f322bba145cb110f5615743e98d16802320143938a8d12ce246c53183a306a20bdc23283db05a20b3c19b83351cde0a2c04e8193002238aa42dc72710b62d1c2c48aef07460d4417b82930e9e0f6c34f8695104e209440288151cde0b441678337066a027408b819316e92d1e393875107462bbe52a89b78a5a294a42dc72714c6275c1d1875117ca160c78a435b85fa0d6c42d88d70f3e26da472c4d70dcd216e17e872711ca2f943a786910d2e2bbc402885b06a21fec49a82cf15022a2454381911357181c4d54aef904e26de490885a92830b1416188b0924b18ec39b854a91cb0e8c42dc53114a90d6e5468a6307461fea02cc05906b62aca253c2fd18b239bc598435b804200343b9835b11ae1e7c55784a70f330e8c2b4c3511cb50d6e1ad87270ad20e8c3a885831c16192e4e68e85144d15a60068021094f1dd452c441f87461d421adc00d00421dd41ad88d70f3e248452c435b85fa1dcc3ba835b0e4e1d443a78bc30b12254c4cc8a59155e0d444908f1f0d3e209c3d588050f9a316416880b102010d6e3ba8e1280ef1c4c17285fc80b30084276800d094e016403b88cf11a623544d98cdb10ca299c3bc8eb713b60ca451a8ae5102a248c4da84ed0e4e3ae43258ed9008e29f426b841f0dbe15a41ad885a8c973ae438d8ae5124a1a4434a869715be2b5c303804714fa0b14161841f12aa155c4b884fc883f135c29085b31546057c64940778e4e1d445f2858315463adc47289da80b3129c01084ed0e4e00343ba87730ada01643a788d111a626cc43a880519b6298c03b89c509fe13f40578a1f082a0c5c38d8e471b660b541a787450c8a175c7628a5c80ef0ccc17e80e70ada13fc27e8077015e3c6c16982d10aa6066c1a784c314ba3b1c3a24059801a00843b9877509da1c9c19986910c9601644d98a1e80b315b468c87510b06152c2a784ff09fa124c2078f1b018e02fc577810f00b2020c03d841f1a39192e348856d1a3213b439383330f3226cc531864b0d2a1a5c18b8a6114be13fc38d89410c0e031c05f8939116b377c2a947998ada1d445f285830a96153c27f84fd1e3602fc2078799058622ea3e8c53b14a5192e5a38a62894f0084006839d07560ea41d188b511a2234c46a880519b6219425382f505fa192c5338a3513b61de457289b70fa23ae62c185851d711f463e88ecb06b60b540918ef29d9b2e1456647d183ce1f42765ced9124626d44b78ecb1d99))) (q (ReplayFast.packedGroup 6 0xa3647188d9051722f4409833504da0cdc4618805123a01d43d58b110fea1f3476784e509c604040c98e9e842301540cb85850387160c5dc419786ba1c9c3a888d1119e23544028ba7102a219448e8cc51b0e1cc419b83351e1a15042af855b1c72191410787a9151a1f04324865715162a1c595864108e205a40c88eee82d310bc2f240558e4e0d7402a8751009e046e2ad802301772fc4662404f85fa013c3938ee911fe252c354405585fa013c774835d11a2233c4028ba7102a24740118b731cde33143988337066a2a340c9855f0c921eb46a587f51d75001e1d1800715dd008e17e8c52800f1de400385830b0a008c02a8bb911b2238c2c185850fe60d7466288c3100a22f440988c51116336c3a5811b02d202ec32f82910b5a1b9205dccc5117a204c393835d075602ec2c38e6b0f9202d408083391186201448e88c51116119c0c084ef0e1905a616a81e70b5a14b43738a7882370d7448e872716e60b4473789bb032602d423340558ab62ee2011c35d05fa013c011894b0ab602e4662805397e20b42027c5311321008e39382fd1dd20d740118cc51186231445e88051116204c48e8b7305a239bc02740238e4e0bf4774874b0b0e157c2ad85ab11fe215c546400782363b4c2d4828d118e21942a08727117a2e3c3a688131186215440287e707460ea41d5835d00a6014402a819706b20a2c00380b50a5a129c73587970f6a05a43e488490f461f7c2d981010046136c19c8697052208440e181ea800f0e8c1d483ab073a0ccc4c9890114462a344e48a830d3a1a5c735879702d22a243df883b0b66203c05e84d7150213a4003428b87520eac1ce83330ab638e44c9890114462a344e4869d0d2e39ac3cb8a890f7e20ec40780bd150213a4290800680a70a3446388650a821c9c45e8b8f0e9a0d744618805123a123c2e2828b00a602ec16a8193033614b420384a71cd5101e429883109c61c3420384f885171c9c3a6835d100a24741d183a9075614b4253828b14f11716393874d073a0ccc4c9890114462a344e48a830d2e2a244078da11501123e2b0848e8b53252c29689468a8326442ad8540894f1a7453c448f8abe156c720869d15190a361d483ab06ba1c9c6628d870e62157c2ad88ff1322252c546865f0cae13547208a870d3a1d3446888d3192a1e9c66d871b0dce181c53581e5151210f42f9411b87520eac1ae872705fa3ba408d88c3117a20144098b8f16e60b44737874d032602e44c8894b151a321434e8eb31cd5046e39382fd1dd20ea41ae8cc50e62157c2ad88ff1322252c54686490cbe39043d6869d0fea1d3446888cf100a2054036cb7310b23962001c01106ba1cac0108727001a13b4001877f00da160c2c4858502360a3424788df1d56230c45e880510260b4475a8336891f0bdc78c428d8e4e0bf4755872705fa3ba41ae88c3119220143cf891d1e0226244a186a882370e8c6a888f91316296452b8e85138a167c17e85570ade33144618805128a2dcc52e81910c222d9a036c4ed06ba1c9c036811b0ea2234446789b3100a2e9c66285571d5613fc17a80af05aa066c38d861114b9046e1ae872707560ea41d18d5111ee26244a189c5062e1c6c308860b14ba297c529819b0b6a01dc3d88db3118621d440285d1022b328c16a40778d5610f46838bf880db1c9c17e8ef70746296417e835d0e4e01dc0368d170e9901b639382fd1dd21c6c1d18943131223dc1ae860b00da297c68f86630d56198472040778746262c47c835d0e2601dc1688b73128a02bc0c88a5d09fe15bc5b340778e4e20045d686910746250c4c488f71aa21c9c403880110122eec4098b8f119217145fc807714bd000e0108011001a1de400185830236382c557864b1332254c48385870b121c9c17e8ee90d521d2c08a8e6b118623144028cdb094e39bc32e828c82371de4247811b121216142c385890b060d7439388d911c616a466288c3117a20144098b8f066e0cd43a7869f0d2a01d43d587f50f9a24ac0808051022e08640c982d49257001404e8359043124262c285830fe5046e2c285870b12160c1ae8333073a1d2c76987f311b2238c08d8cc5118623144028cdb123a24a44848113125619143248657129a143c288871b134a27045178a2b01b20354303810f176e155423c8450934b1c6c288850f01b6037c06e89d513a2043c0168607176e300c280494d944a2a7454c82c5058622ec6d5894d165524ae2c285830dbe135c4e38f2114d924a6148865f0dc12476012802705a924261d484d51c82240e32e86de91c724bc49d8e85129d046e1ce85851a62155c47185ab0ac2157c2c188d90e96161c7358e410236384a46cc97713063a144ca47f39e2a275a247c5890ef20d7439382fd1dd2123c46c8ee7118622f4402881305a22dcc7378337066a02c40c981010f9a1fcc5c7874f0d3e1a5410c48d985fa1c9c774835d0b52331446188c5117a201466d888b10262dfc1688b731cde02c40c988d911bb14ec4a348d98e960ea42c4872709aa119c42dc08d0dcd215e7358e41094e046e148865f100e336c372404f8162064c23340038022008400683330006013c4e68a271212011c5378f1d02351506047808b0b651096537811b8a422a5208ac727066633146c38dad0abe197c48389991c81013e3bc835d05fa2abc0278d1705fa) (q (ReplayFast.packedGroup 6 0x156c5498557124e3a5427e80bf082a2e1456c86b1161618f40c7895480b32b0c02c8809119233142ab855b152613f421588af146d0166561813f158629fc02c85830a7614844ee8aa51d0a28da02cc04f15d629fc023872b158601643bf86110a7627743a3871a80b3013c575835d05a202bc53f8ac30ef22b9c26b853b1d2a2774662832901f6231c0af88650b6500860018ac3001a2bb40108058828f15b427e4021804204fe549852d14fd00864fe877514d21dcc573829305ee0d440108bd3104a23341f18e4f146e27740af804714fe03e429080db154900864fe877514d20bdc1a8802105a1046e07e833880b3000c5758003009f170c5614021815e3aa455a4007818e13fa001c00d0e4e00840018957121626744f7800715820d74027877914b60e8c17b8059150a046c3a88bc30e9e331c0c0813f118622f4464880510261e7c4dd833707ba051c793816a827f1c9c4ce82f706ba255c39886450f9e24d45b98ab70322395a08dc2f706ba234446788d7100a2e9c40a879f1376331419b83dd0ac604fc6a5405985ee0e8c0cb404f80060034010800715820d744f7899d12ae1c9c3bf8abd009e0164542811b0ea22f0c3a781c3117a204c19b81470515070e34a8abb0d220d7439387310c8a195c55b863d1d3225220c0c35d05fa008c4008813066e051c751411b950a0d744ce890b11a2233c4028ba7102a33143988337066a3c342b185650c8a192432b820f154e1e543d68abb156e1f343fa8b2b0c8211c40b4819105aa02d427881010e1a01bc059c1811c4101661ae899d1216255c39380590b06065c17a82fd139e28a40598e850e36382c54b858d0236230c45e8875100a204c5c78337066a1d3c34f86951d322c4455b87ef0336195c495805b0b9d046e1ae8333198a1cc42ab811b09fe0ee405f80c7021e153a0cbc4ed0e4e1e2a08ac80505a10166276835d133a242c3938751119e2e9c40a8cc50e623c3419b865d0232159a027c00d0042000c003877f157a28a4188804f150a01642c1806d139e3c5c4828a968167160c742858b152d01b629a8a7080b3000c542802114520e74006800715820d744f7899f121a267448589570e4e0ccc02c8023139e01b445e8b8f0e9a1a5c55c8905152e036c407804705e60b0c07b80a71d1e2292036c35d13de2a144ab890b133a016401189cf14520ea43938cc50e62158c2b2865f0c92390434e874d119e234c40a8cdb00da011c53884cf120a1b9c54b81e701b60b5405780f680db1eb43fa835d00d901661ae8727100220245c788c90e9a3314398869d0ac6159432f8e40809f00340108003000e1dfc514831107522af4560835d13de26744ab872700b2160c3a58115198a230c46288bd10ea201441e8c9519b6204c0e189cf1e2e1c6c54b89290b1639ac0598197156e066c32b804e832f1fbc48589570c0e29c455c843f0bda17cc2df85c10b7a078c3c4821905aa027419c40b392520eac1ae899d1216255c4b282d116e62adc0c9860714e22ae40cb843f0bda17cc05985bf1d05070e3a5835d133a242c4ab82fd1ade0b4473780af14e201040e18e4109a6240a0e1c4b309563284230419787520eac3938e6b1c82263c75941158e9628a41ce835d0e4e0ccc2ab8115139e13fc057811b0e62356c461880505a2079c16a411b8cae046c55b41158aae160c55380e70b3d016601084ed001a000c003877f14520c441ce8abd15820d744f7899d12161c9c199805911a2233c4028ba7198a1cc42ab865d0cbe195c55b8115139e046e27f84fd017e0b0c6d5411585fa35bc2b3405986ba27bc393874d0e363a6455b819b0cae1cc44618875100a013e08a8ec4800f27bc4ce89570e4e0ccc3ba877314b62af41d1835105ee352441388251046201440a8b8f1cde0b3c19b83350ea22f0c3a78193028e09b458886951b29000e00180070d4e27a2008c5311379001e00180110e560084393800d0666001c4f6804f13ee1de41c989e500b21d442c1811b137a3b544f0411b81ce0be4780859f104a155c71b40598ef227944f684ed11d225f41ae872711a2233c7298805174e205417a82f9198a1cc419b8335137a155c32280fd041e13fc27e871b015e031c37c82d50322097403284930aa5013e393804f0ea22f943a7858313d61a5c287851113e6112c0558058809f239c4bd835d11a2233c4028ba7102a33146c38731066e0cd478685570abe192432b87a90f2a1eb43eb87cd0fea013c0808005013a068416a404f80de086427f81791dc1001e0108003126625ec008835d0e1e1c9c00683ab07520e8c4f089e506221de44fb804f137a3b5438d8007198a230c46288bd100a336c5c7874d0d3a1a5c3d889f30fee202c303830913ce27c45b984d70cae067414a86e8809f000c027405589ae279a027c53b13cd001e4fb89e107460ea41d5839d1266239c4bd872b0e4e0ccc2ab855f0ac227b400388cf11a62e9c66d87310cbe390426a87ad0d3a1ff414a86e6800f27dc474874d190a1a444fa82c5058625744b0400380220d740108727001a000c00380550ef2013c08d855b198a22f44098b8f066e1d445f28bc30e9e051c2c1828c8237013c3938a5505ee394c3a88be50385013e1ae811b05fa1c9c52a804f1ca61d4202ac72706ba01540cb85830b12161c2c282110ab6331445e8b8f0e9e) (ReplayFast.packedGroup 6 0x72c1db82f2924f089c31e49258e4e335a48ec71f18a924360cd890996921c42481c15d02ae0d32480c5fb11ff17fc35e81d691fb03640b945b98b7216ec3c248f986561c6247bc4dd01061142476c71f0d2e356a475c8fd1a622404296890c91d3361441383da91cf03ec07b814d02e5238e2b6809491bf0ed43b7876091b3195c00f48d5905a22f2463c173029621942a748678986154a432c15102e521860ce8c7a90b719cc3388064871b0e341c7806490b31d0439f838d071e2dba42bc7410e7e178409c8c2490ab0dfc1c08d4500ca128439f48539d5a15b43a1873f06fe0e042508064909b041c2a9483d8a52277241dc8c3106f21d42e648318dbe2e2c388482384d205f410b47f9835e17823f0c36705ee066c6c246a78d4e17322d5c5b70d2a1734284cc8b09e721cc44b442188fe1082269c4d30b9912b6391845d964e290a22bc99f002a004c452440186da198c398419f8b76213a0bac71f0cae16d434b81750e9a067c2f68c0f19fa21f464a8029091221cc5d3889916d61cc424786df024a090c02b84ad0b56212422e8042833f1a5c38f81750e9a16d432b84570966067c44c889710ea2e9c2e6872f080213cc41b8509088513ce244883109e61082243c0370fc1067e38f869702ea1d342598457006e1d3c41181490b6a195c24786df0f621e5c423883b033e173443b88c50e5e121624385ab0085067e2598401090a110c2c2804282eb1a5c2da871f0cae234446788d310ea32545d38cdb16d617345f98be902ea1cbc398848f0dc2090c0bb848904c6049459887ad0ff21f6414a8c4b033d115e34b85b50e3e195c41e874d11a2234c43a8cdb08ae173241ec6970b6a195c41e848f113221d422c85cc907b1a5c32b883d08b61b7a41ec0370d2e16d438f86571132225c44a8875174e2e3c5b585cd17e61cbc398874f0486106c09288230fc32cc43f048238d2e195c137826517d2203e43d86e090171dbc71247f382a603823f0c4b302922c423e7c1cf062a08223e4c0b105a11e9e1b382f91b091e8e3bc8eda8f1716f4596474b802a005c01d47478d6217f2372c513098e300a354c4c918051a9e20a84fc8c9710b443345c585561c0a11bc179046e0862267c4cf118905ee0bd81a08b87195c37445b3903623222d8c2f918a5162e12d83908a9b10342184541900e21dc27cc19b19a913be3a68c850d2e2b42271cc5f09b72fdc64244d58a3a27a2269c8771099133e66d86de894f00cc01a895b033607b2247c08f10b5119e39383a908c31a7c3a743df8d062eca1aac41d18bd0d4e27b819b13410a6644b86de83e307c40f682630531078617f82f714c9058e28e8a54827f24d455440219c2a1c42006c333001a008450d89df141a058c09f83530ef2280c0f085830b0a282c5048355177a23243cf81e307bd0d562ab855b140e13fc28884fd0a1e028c2cf80d9018e03ac08784070a9a130460141e18ef2280c1d183570e4e28344ef875111a2233c46b8875192a2e9c3cf8bbd0e62155c2ad8645140e282c0f184fd082a11841aa840714221c6c30881e1141d11864df855709fe031c05f84fd074626044768a0d0d220d542038a110d42284c585886d0c7a18ec1108b34880f182c38d435585ea16c41ee41e386063c3a0f0c5b5170a17bc0f081e307b50d4e0108a1b141a0d4c2c1858514120d5450243df9dfe26fa1aac9ff1d0a0d521acc56106c21cca1a9c00d02c61cac3bf8021142a04fc50d8727141a281426b804706a61d4446888d3192a336c1ac86df0cae283c29d89bf06521484504871b0c0e28441ef85f30872144c06d89fe87bf0ca40dd89ff01b6324c1f782f286b31c9c50a8751119e2e9c5068a050e560ccc34886950d2e284c508853b137e0ca42968a070e36181c4b68da70aae13fc27e80bf12e23b7c3f043538042286c5068163027e0034395877f142a281402384d70e4e23b41ce89ff06220d4c3a688d510ca1484504853b137e036c64980f702be05bc16285b301a6155c73443538042286c4ff839d141a058c09f800d0e561dfc50a8a05130223b4199869714221484504835306ab14ec4df43538622203c771428d86be09b632f873082eb2fa432b8c6f16d5058e0108a1b0e4e28344ef800d0666286409f87750ee6280c50a83a30526058c2c185851416281426b817519ba1d3a0bac773142a28243ba8a1b0d221a54509892508ee11e429d89bf1d0a0f3428880ab01b221b4718818f031a0a1c31e825502e9058e4ef8a0305260e8c3938a0d0ea2234c46a88d719b621943cf826d137e058c17a89ff140a135c0238c6b0c8a0a340af8c9305231484504428d8b660f7c2ab8c8082c70e8c393875111ae1e7c4698cdb13be0a4c4bf893711d60f6c1f0835506a6058c50284d718d61b9c32286910d3e1a5434b869d14262844588863d1662230432c8a0f0517181c2f0426d8606059c1f042118a5e281a0f3c5c1037a17ba0e1c4fd032f103c0c0c493086104fe0108f0880b33c6c2814021801a000c01089fd009e2bac02c804714fe05ac09f8a9282d714b4561413f95860bdc534877915ce0bf44ee8a3705ea29fc26b89270a422a947428c930b06057c1f78e690aae331443085b280b327f40278aeb06ba0ccc6e08ac300b22b3c4b2819b128a2b9c40388090ef221dc4648cc50e6237643228e9b1586))))) (q (q (q (ReplayFast.packedGroup 6 0x1d847b2875c9b6336c4557474b9956004c3a54f7b8b6a1732475ca1511d628427bcce39154d3dde1ca85550a9604b424f85809eeb0f1c7b74f738b363dc6364875c9edf1b2c3af4f6d850a1b527b5ccab002a005c00988a69ed33b645634f678c8a18ec6db4f6582b210da7b1c2831be53d8606f85109ebf14c44e54df3995637ca79bce390e5d376e1668f0c90c3077c75b45ab8c8e16aa001c2cd00051b4e3118dda8ca3194443046d1995604a4032457d8da2021436945798af201842be4f0d83be003275bc74900193a36166800c9aa71c8c78640038e92000a235c46b1d6d243617f890c9227244c7464cd78e4e354a1bdc5b706f5107e393841e8cf70bdc66b436385ee0d8a1acc72306b1192e33d864a851b1c8c1464df1899637c2639c5bd18e53be63918f369d271af474949298d86180a210c30d1251100e2018420816708ec059499784f6265a709c4c11df125260c78948830f061c70947f381521fca7aeccab002a004c00b88689eb732ac00a8013002e22c27acccab0026005c00a89549eaf27e40e78ad497bb32ac5ee4df3802a37ca7aac29317a620944664f5386ee1d0a7a8ccdb1c453d3e3b78bd49e9b02c41694ef388c23bca7a5c7670e293d2626b869319722f327a3c8991a113d1606d830f1c3d3d0e34986de9e8318445bb4f3f8e460d744cf4f3d8c2a3cd279dc58717f12c262278b089e73155c27e4f3786ba1cc279ac32b0e353cce0dd8ba09e631de438e4f2f882237ba616c87718590a5e1ee83e304ca0a5a796c3b50ebd3cae19087188b7710742ad8c5082ef16ec0bb85ce9e4f1ab461f826f1e2d3c867128bd500593c7e5be8e2501c13c7665a874e9e33185c38d423f847e0a5a78bc5b50bdd3c5618584069dff0c14388465b8cb61e926cec6951b3a322a77cc41108a13bde334873e9de71a7c3734ef1823e0f724b8c42b12e13bbe36c863c9ddb15943994e1f9c3e0bca608c6070e2d0106020830318213ba638f874c896f1c8c1ab8730895712ac25b86de9dcf11e42a54b058c122c12772c29307c53b8e32685ce9dc30d9c1684c518cae314276fc88111a6343276ec55b19a13b6e08685529db335042ad8ed5912e2e9c6684ed389ae107436f84f30b993b3e64b874e9d970c8430d4ec7831a075a761c0fb01f2028c0724ebb819213fa75cc4110c753ade33884290c7613242094eb585760ae450f83571439175630485d4989f066c62789349d67185c18a871686f7191c315418196160602114c2290c810de61bc837b00c93aae16382c91151118613284609d47183c5cb43618e5e1ccc32e83610f493a7e14283d501061b5a74dc4a30272019274cc37f0e813a563a1873f07022f3a1c7cb21071e1d0a749c60d1d1f07342fe47918cc21e42741c59d1cdf0efc3b04e6d8ed639a636783bd0ebd26164c280150026005c4544e5b82b603825e1c2bd057e391a133c74f178605041338b108bab183434740298052009c2ea488f80ae223c332486790ce153a4bcc979002a005c009886a9c5304d401648eb8d26284a42cc8eb10b1214e475885290ab23ac42a438d91d60e323a5c8eb0e950f7e47583de90b723ac42d4d8b91d6362a70bc8eb1c51215e47588569bf323ac70b4df591d639a25dfc8eb177d30ce4758c328f4323ac3d04df391d63b0a6f5c8eb1bf1269e47589a69bd323ac6fa407d91d601f26e2c8eb1b8936364758df2927b23ac49e407b91d601ea01dc8eb00752586475896080ff23ac03f403d91d600f201fc8eb007d255647589549a8b23ac6a2467d91d619f261cc8eb1b192f3e4758bce986f23ac61b4b9d91d62e725b3c8eb18712cee4758b3a967b23ac5b34b3991d62cf2032c8eb00c92c864758b2091c723ac59c4095827204b41a640398072238c04a84fd12fb1284218403991d6238c04a807f0cde1a0c23e897d11d601fc04a866f0d0611f401c83df11c637a427f81290aa637aa723c8eb1bd102564718e4701293966249847a929309344a44e4791d601ec3a28e470e7e394c3b38e4e9ca723ac03d807f1bd2169a727cda11145391e2a78b4d1c6f04ac0874e2184620972709c24b045536ae4758daa9c0b04bc1fc4dd9826605c26d9c2b9115136ae348869712aa21a26d3c531117136864758de912e936561b387349a9706541694d49861a0bca05dc0bb16e534c636389269a331b0c3af4d178c1a2f9a683c5950a2133f6228851699af0d4468f4b3582ea007a0ecc1d905062cd266ac3f707e61be43bd4cc78d4233d2651c76f0e2d1f3e30787ce9943152c649c4cb0c75050e36485970ec905060a081430ea132063b286ef0ec131ee1888b9898df0a4c1b38d5a87b70f6c629c731184b2e9c4124bf38e461cc25f8c77107761d7a5dcc26f17712f6e0bb82ce9773098c1ed4bb38a6221aa5d6c77317b5239614988e486c70d8c7364b8b86c60b3c11e83da96eb156c6624b6f8c1a17f25b5c7d703412d2625985ec966b09ec31e4b2d844e190a4ddc36707b526ce34a8cf4829b053407249af8cae1cd24d2c19b0f35267e0298730903b075c301436d8cc23b14244872e84db0db4136437186e21e5440e4993880611a24c5c32901e1260636f845b0bd925f62a5809492bb09e41584465874211924a6c7270756360a08ec3e1023a0f6a34ec69d0b0e1d324a4c33f045524ae06d82f29253) (q (ReplayFast.packedGroup 6 0x432e14986930c92356a864c0f701f204bc06950c79572291c52f8a110faa274a862ca4b14c6285455e87fb13ad430e1dd9002a1830b1c0428083163a0b0c1ea50bf801a42f651d8a3f0a52270a85dcb9d0e8942e65768adf19ca2b5a83bd077150d42de3a283e70e7d42d643a8c95216242ce69090aea1632b1c54c8ac514e610fc63950af8ba21b4c509819b13e942b653f8aa50a422b0a855c71f0e4a2b7a1f5c3eb07d21c0a5fbcadd15962b545748cc717ee1b4a854d0a9187d3b5e76b8adca1532b1c3508ac4a14f2bac852d0611525428e55185231581428684f9093a12629f284fcd211b6e42247c9908f09de234443a8c950b9a2b1c84eca99158a2f34539508f958629fc5708ad91bba13cc6a04f939b6e2b9c5698adb15922a7c8478f92a1372bb455185851581426684b817520f741ec54c50979572161454d509595ce2a7c2c28abc907b20f4552509395461484560509194fa2a8c29489daa11f2b4c21f8a78907b20f453f508d803a10ca845c72519c934866908ac70b7a2b12844c71f0e422b82843caa10b0a2afa842cbf70b99420e34a889aa1032a7c5718523157941fe3a2873f06ee1e0283ec53113a141ee2c28ab6a0f3164457a50778ab62ada83acae515da2b7c2718acca0e72a1c5498a8b09c62a327afcf5f20e635866b089c8a0e7146428f89ce9ebf2a5c7af8a80a0e328845188a2f145a3504514506f893210ba836c07f1dd600fc01d85130a4e22ea835c2bb1e352cd659a885ca0d301942388d8ca0cf15bc27f506580c2018c1cc506381f6232c02341ed83360bdc0f650618a5e2b0a82fc1af06320b8282ec7b310f9416e0df90598d4a17ba80ec0152039415e4338d1d0aa541562b68df90e7e19bc1ef812b026a414e43385531a3a140a828c6b50d6e1d2a827c7030dfa09cc1248613055d413615e82bf007d3f2626b8fc8a04b0724812504b8bf6180c30481d6a09318240d28b64a08f2bfc06484ff093e35141c681ab05c1411657f8a22a08718242fe50418b3a166c6f9503f858a0b0c01c503d8c9231ba81dc4f90c8e142281cc35d1df216cc19b430f81b60c3c179503786ba32f281ac16706ce2c6c14b5033878e0f2400b50318a0236a4016502f83960bca816c0d705e52dbe35c8b6ea05711e431d5029889600fa802c0df2009409e29b8533138d409630485fea047112c3015021855637ec1fc501f84ee1c0a80ec013002e228280dc0dd0a2d406636386c50e95405e35d86bd0e9540563eb87a8a02711e47db501186ae1924807c2931ab54036225844d002600fa805c0170026005445d50098416082412882b2a00f10b427e4ba997522ef2802c6cd0d9e1d2a801c7830eb9400602380f69fff06340c48206856309d41584ffd89461dd47fe83f907ea04cc1948065049e35a41a64ffd89460954032809504e60b1c158866904593fee19383f507ee0a9c09980649ff31be437a825c87070e141c180649e1713fc27e8135094201924ddc54f0a96041c238806484cf0d9c38f8827118623444dd83dd189631541208267023e3c2a7fbcbd7059d3fd618a871a9fe71ca45204ff18e821cfc2ba838c9fdf13e45c989449fdb31ac5fe84b699cb1a846728c689fd71dd470b4fe98e861cfc33fc67f071939362fe8e4d0bfd089611280149fcf1b3c3af41d383a6071c30f437586ea0dcc0324fe58e8a0e061c08fe386fe01927f0c7430e7e0e041ef4fb186923ec27efc6b50d6e004a74dc63b0c8209fc35a8ef4995732ac74d4e9599563a5242cccab10b1214e655885290ab32ac42a438d99560e321efccab07bd216e655885a9b1732ac6c54e179956385a42bccab10ad37e66558df89d5b32ac7564c33995630ca3d0ccab0f4137ae6558dea934f32ac4d34de9995637a26c6ccab1b1900566558014802732ac00940179956005a6a2ccab1a8919f6655867c987332ac61c4d1b9956346a626ccab18992f3e6558bce9cfb32ac73e4c37995630da5ceccab17392d9e6558b66967732ac59d4b3d99562cf2022ccab008910de655843680cb32ac0324b2199562c82471ccab11c53f766558df30026005c00a803f0c013f6e655856f0ad601927ecc0c91faf04cc27f40ff8f5203fc3da4ee38b6e3b8a7eac257005d3bae65580171dd5348e65585970b32348a7e9ccab1a8a1a321bcccab06f13f4612d825905c103167878c25096d0246062831b01213f3e2ad8d0e9f9b32ac590863c9f9732ac0328b3b08de152a77accab002e3bd27e4c649099e33427e3c4c51f8b15545c4854b1f8704b47be4fc1814603827dfc5ff0bf60a0c0eb4fbd8ad6154a7ddcab50e3e2aca7dccae50e3e2b9a7dbc6410c7609fc1154fb599560054009801710413ece65586b31b193ec613e822a871f32ac1c7873e977f32ac3ba8bbe9acf0c9c6b34faf8982104423d4fad8c1e17f27d5c6cf0ec93df60a98f7c9f4b05747d24fa98c0a17f27d3c6a114253e960aa854e9f470f241e38e309f431afc3ae44b989723c0a659c71f19653e7e0068a009f3b05d450a4f9b84920aba7ccc925183212da7cbc41d181d3e563908cb11a1d3e4e3508c0e9f2312dc7c7cc19083d3e3621f8c0e9f17125423e48d591aa1cba7c4ca450336278a7c3c2f713c13e160ac83ca9f0715542a5812d021d3e0602f85809eff292c32b8a449efb02a40874f659956) (ReplayFast.packedGroup 6 0x152a21ac395086945460318fb6a21f0a1431d40f1a2a203c2886cc97198d203e14986930c92203a85bcb41229e152a174c01309863b6a078c0f1216e458c89d82e8a203293456e8ae915c6440450b45198d2a1462174c2e901e2443c2ed9155221a1844303861522be458c1ea80851a3a0c748ba83e717a945fe76c8751119e2e9c5148a3522fb1ccc2ad8a8b197a2a3276ccae115da2a4c53f8ae715b23b64561517394a22bb450d88191df144361749155223a443c6da839d22a6160c886917321de45ee88e914d0ea2234c66d91791e132a3c56e8f0915d145e68389112a1df160c30490eea2e7160c88e861321dd44366da910f01e20ba48aa916307aa021468e8281050a45cc88685db0c3e0c648ba8383085245de15f807ca21b0ba48b1915507aa021468e828501e2443c2ed910d22ea44bc1f5517585c243942a951738c06103422782bf205145765718abf0c92388a8aac0f105d2458c8878db522aa1844303861522a6457415c90e2a2bb0edc2c88f6b057245728b8c6d71eb1455607891551b6a458c8a48af49c3b38745274e199c32286a8b7c493081e10ba81cca4d15ba2b8c50b8649207140de52386971495146645688ab174e2e3c3a78a5115c22b9c81b8a1a85d303c48b18db522760ef48b191530b2e164c00b80130a3103c68b180f1079a0f440428d1d05d21d142a9812b058a043a8b5c33714990ba68b180f107a236d41e6910f05d210ac890c2c500f925a612e806485d303c488782e90c22181c30a89689c3b000c50c4af3947e000c5044969879a0cc615c915e85d345ac2c1916301e20f441408285010a447c1ce916f05d244dc30191211c3a1d444688bcb0e2225a457982fb14a90ba68b780f1221e0ba48898ae885d3458c1e880851a3a09dc14083cd0bb60e74174833101b60b142a9810f21ca049c07a4f0994f62afc56a8ed915c50cc60228203001a3c2451c8a4d05f645c2174c3cd073a0bd41748331062643448b8d159001a3c2438888f3127e261c51c8bcb04cd0cc619886091806144a8b7c0f122db0ae41e6516ba2c603c41e8808521db34742a54d61992e31ca40ccae10c922b9a078d163221e36d41ce88190856415c07e90e522a61d642cb9055223a02b4087807d1162229c015803b1042229409383cb06ae0ae417183371f4603c440a8979104a369240cd163221e176c6da839d22aa1d642cb875b0b261cfc68e8bdd226e447430190ed0c22154c05680fd21ca377c030812b02d240cc16582e1064642446b08819217935866b08a80903320645298a6114be45a65318ed914b520661ab83371032459e66d9070a1db43b48aa516594ae294c52f8bcd14c5458e0418d1d21d145861a883369c3b2a3c56e8aa115aa13842de8e1d198d44868908a92a2bf43548aed15922b6000c51e8a491476291c5258ed91485456e50a8a11140a28345098ed9140d45660068a50a2af02141e551559b6a454e2a7854b015a453a887d10f22a30d1c82b514f9a3a103c03f508f95da423c573514d958629fc29c8aea9f133e24500514b94e62b1c55b8e23159145261db9140a28f44b42a84fa79f4e28428a2c539156d450e3bc8b7ca283164400b80131c8d44fe288850f0e960374223803ea27b0c5438c513b89fe439482b5139948a297456789f1156e274487fd0ff083d44de206844ea26b2b7c899c6a115ad44c65398a990a522742897c4990199443e887905702aa44b687284fea2571c9453b8521153944a6307881ca24f14b454b510fa21e0e541a3855295fb2bf4519510f872a43a48874435886a154a28cc8b91176146422b49598a5e290a21ac0170026256421a5125959e2a4c5708a7f15da2b9c56185b70b75448e71b8744a2432a9428e8aeaa23f447c39387251491447e528872915c1443e1ca910f0aa5439605290e4a23b37b4527872915bd038e05480e321ca03ea62ecacd15be3174572511b9b6e1cc288cca93222f05ac53f511582ea2b8a889ca910a5e2b02888ca770a662a2a6eecddd15d9443e21981b900362562886c277050a0e0c1f3908d89321c0a1cbc06100c60e5a6dac2c71b6942166909089211a185c8868acd15da2b7c57287510c8e4212886cdb722121d4446888cf10ea2e9c2e68731221729741b38a0ea2132b3c50d8ae714d237745868b1aa11b422451a8a370ea228ac4688875216536d68468fa51b6a0052883ca3918de278a865cded143e287451789e106ae432a882c29314b9440e1db82e90efe1c62880c6491df143fe72f81e2a1fb29fc875c5271549433e6db90eb159936d687880811b6a006486790569b6b0b1c6da50fb87860f1400a50eb95be191c572451f9542147c4ec5089a11243aa87cc00d1c22293287bcdc10e4e293a87ac7510e9e425434b9096a1e7293451e8537138543c6142827d0c7943be51b875111a22f2c70889f910c22932876c59315e943ae8558aec97ef2fdc5754db5803a10bc03084931b6a43a60ae81550aa136d600c8db4a1cf43540068a51148a291c0ba8a4aa1cb04a408750e38c2a438600690df9476437651f85211485436e50490d9941a435e2908a04a1ab003452750d395f629ec5508521157d43460068a4ca11b423416380830032219c867c10f025213fa43dc87b1a8143365088a0914262f3450250c1831a180a846c01d211a176c860846d02d1))) (q (ReplayFast.packedGroup 6 0x184c73f917a87d703c417683e50856127c0c08581027204dc0ae8591002e0a14897906307d2176c170916d06320fac30f506387d20bb41f2842b081a060430483ef21fa057415c8ecb0b4d0fbe0ae859117ba005c142860287d30bb41f2842b003a006c0c080f10bb6127c2c987590b2e40cc16588590b0204dc09c82e115ea0c8c7af43e58302057407882ed235213ec1f283e90c0e0fbc710c5a721c60ae476543ef82ba1644228851305de13741e683291c4a0fbc83143e9a1a60f941f480f1235215b488e8fdb09f60bb40c0815d0b06176c24f8557073a164489784511c42187c73f83cd07aa46bc153827d2202097451b834f0ea2233c5d3873321df29f429c8ac09c4305741ce861323362f248a482bf057a01f41ea43e9a1a60bb430283e501e246a42b6911d1fb606040ae85db073a16445ee9171050a09f413b860304ba41341c9914921dd0f9607891a91fb613ec2b782ed030205742ed85930eb2165c86986150e32011c8c783bd07ca0fa400a8e20a31f0b8c0ae8865232a0f2a8c6c3cd07aa30dc5ce83ed04fa09728a4d149076e164400a44e195221384551418181e2463c0c05187998a443e50a8cd1142543f686890fd221e2bcc0018a070a362812887ca3d1476146c51f45198a362a8a0c0c2ed01e2155c8d4856d230e060428c8607221e3b2c8d384510a1e438a887c2b90c2a181c0068a49149e290c5238a4b147646cc66845198a323a7c765845123153b2e0418eca9d3f36ec74290d28a3315b488e839d0c12443c74f918d001a43e45248a4f14961464528518d857e0af44aa510fa1a60bbc2884181a30e03c48d4856d05da0e7430986050c222f2415f8181057a443a5e4d11d001a29245238a4d13c6294450086a105fe2f228c5c50f21a5461e07891a90ade46248c3918d231646ac28790d319e6155468e84c5010a1d743b783caa36b3344524510195ba2ba455f8a7b15aa2b8c88091b397fa3502866d0cd142946c656f8a7d15462b5c5e68ae4a35f0e0c82f518ba31203c47ed856d05da176c30391af077a462c5ef83ed07ce09740c78230a35f1e0c1e591ad850a1d728c6c0f105da46a48c385db231a44bc25f86f70eb946367ed856d0ade46b41de918d231546b68c483cb010a09f413b8d1d04ba15541c982bf021d461e1e39186a357384c6798554a3532d5c07851a7857e0af445451a5947a2a4c0018a06a32314dc28e89ca8a3f147c5475187a146462a887d14f0aa90bb607882ed232205742a1910f230e2c2c8d1c4cb002d46863918c509b4708846d18014a33f0b0c162807aa33b16cc19a5103857e0af403d50a186ba0d5c5014af7948a2ef452e443597961c4451943d18a9a143a176c0f1093e15348c2856d1fb62bdc8c8858302ba10d488185a7010a12f426583d107aa464c20a82ed0c064282881c435232205740788af7230a3f6c2b684fb093e15342c88bdd0a261d2c142919d22060f342a684310c06006c00e861b05960c9c0d5838305c146768c8859102ba03c424f854d230a10d4289874b050a44bc57b8fdb23260bbc1e64435a322160c57b80f1230a15b488e8557073a10548ce843521a5467686790750e5e230c45e8875171e1d446ee4435882a0e7457b80f1230a15b48c88583093e05742c88bdd202e3484897919b1fb610c400e801722920a1413e85c507ce3fe40c88434a02f153428990170c05466e1e8877d203f0a1480f4c9ba23a00345248a45149e193464d50a9893e065c8548430a333073c30151979936424a8c9c7790b893b2e04283d495ef03c48c2856d223a127c2ab8415232205743ac875b0b26165c89b8bdd225e464c57b8ecb002e10c2765c71904ee0f1c3818431003600743018ecb059546568cb82bf015646528cbc07d01ca0af48cac0f306592bde2cb85930eb61d640ae8af712eb348c00b801512e92bde13b870315ed464e3018d20a32303c48c3918f8036103c7d2518781e2127c21850a385860b1403f4af7a19e461c57b85cd10ee231439790a285d3433c174518d8ee21afc2e2518ba31234740098fa4a313020c0aa8d1d0aa9461e5658ae918a22b8a8c2c0f12307127c0dc51818a260bbc26e83cd22c71dd4712515585de144a8a8c38d059542a600d8fa58302155264dcd21193536d65488aa30a3a2ba264dc72f118622f443a8b8f1bba173485442e990e62e9c3978c5c830304b40aa810e81e336d4078818122aa43c464d842b1f4a46048a882e900fe21bc8b186110c0e1b648c15181a30a45461a3854e993746040ae818101e2455487882e9230e36d48b791510996005c4378c9b22c5461e0c080f1230246163ad9183868a18f28c0c0f122aa176c773854b08e205a28aac18101e2065c2a983490c81454631f83490aa506060c09151085636d47d280f121e244546f8801310de3ed48aa83d511420ae471891630c2a000a8b1c01320d945568a88fa501e206048788db5085644546f8801310de164c45d852108ad326e3088c9aa2a303c48788db522a205746f88017072945460788db51dce0e568b79151085d06060c08db501e20e547d29155002644b443351559b6a03c47d281970aa6043c02f8fb692eb004c4ba5115a25a153a0c0c0f1050a060488750e995962bac574911515a910d621a88d1146e43dc3a8443590ea17445154395872a43a488784351be2) (q (ReplayFast.packedGroup 6 0x45bc2a55105a20a27c290acf591bee2552909c0a3007548465158a2f09c628c2907c55b157148360878225099615428efd20b08e2479431e821f23bd482e31d827f0c81482618089c0a40f28b434b8a30966b004c59a5205a1ee2f4259acf6b1eba005459a901ca4071b2c704520181021b648ed40a58a9611dc27f9115014a47fe04086d8a3fb1cd439987231efd47ee5258cc5142947e6365821f0c7947de084807aa3eb195c77c4d199aea364c68c85990eaa24a431e827b1eb147ce3b291eb0a9547c65158175146147be0ba8a62a3db3be450642ed85da415c8e984fea3d7131468e51e985da415c27f859921c910d666b843511a1479e1ae83389b6713fc8ee847723ca477c10f80131f6a36cc00651e5844a18f28f1c2210c8147868ee84fea3b7040c08491db00c931c65348a5714b643dc63851df80ca08ac060807ca3bb152c8e98552814b153c88a86d1014a476e20c807aa3b3164c86951d7953a2aec8c78be4a3ab415c75491d382ae43923a9cc970ea5473e8e7919ca3a30b141618e46a39f065c218843300c23ef40568ddea39b2afc4ec8531151d472e57e89fea37b003452691bb947614e4521414d81f60afc0a680f69bbb2b3c5708aed1bba2c3468751b9945628bc6ff8dd6a36729145248f890b6e17428d1ca45074629728cec1970862127c2a55197949e0e8c533518f94920e8c530518583362862842c2a50e0525d62cb859912e90fb6009810e87a735a41fc42ed8a9644540418d1c83032bdc3998d0f1a7d03c65278ac114ce28643ea89da81cb03c424f818107da463c20791a323120bb42ed842b0c22181c30a82c122f2039402f91b907a630ec2c0498b94f22a7c29489d6867b0cf434b869515a10cf656986a115b50396023801b0aae0e7459d80652112041c09b81330aaa0aec76c85830ea2233c5d38a29146a443c62a8aef0762005c2c880e513163d7a176c181231e468c8c4840d081e00741f680f10aae0e7420a91850ada3f6c17690cf22f2422419e8017231a465c1609129099646f219ec2c1050a0a041d886030efe186c19e84bf83fa1c6219ec3b1073a0aec8e59085067a160c2aa42ed83020fb430b8bf701e246147ed818107da463c16091a32312103c20684bf233a0f4c15582eca33b185c13b8bf705d912fe1e191bb202e2d5425f8016a31f0604755c2c11d55407e4f5852113cd2fde15d918e8df7184421843ed830203c424f91b3081e10348d1918917ee176c80f8b3b06fe37e48e580170df60adc8ce878107da09741a491c70aa9467680b875709991bee8d98181234646245fb85db01e2407c59d837f2396005c206840f238e1bea80fd1b317ee10ac0c091a32312103420780f1093e467480f51cb84fa09dc12e51c38a362a828bcd0172379407e1ce8581020e15541608583202e42248a685cb0ea22bd446983ef19b645e237dc55506920cf412e86fb203d46765fb80f1093e06048d9840f081a468c8c4842b238616040838555058246741d891c9802e471e2c890d2a3870f0c8dd8017097a1554096858097ef46cc2068bf70c32470c86951a3881e19048788b0b069215540ae91a2a3870fbc28751c18b9a21dc43988c5112e1b845728d0f15b5405e1e18597002d2fde8d9840f030203c48c28fdb237e46cc8c280f1081a060420a91c1202e470c1d7839d0ada2fdc8e2ca210a7228a28e1c0f1230a46cc0c0840d0ada46248e082c12339405e07891850ada06048d9840d2312470400e849f0c1a0b048ce83b103ae405c869519d8efa46741e951c187ca434a8dfc2230c8146f61a38554a03f3fe412e901f0de2133400b51bb87860f1400b85970d7e13328dcc27705d946de3098430a36706048d5d1a921a546260ae9188a3530b241638e46a33b0214897901ea31f0b1c0db518d8a1e1644870c01522813b2e2c983e5086e1d721f2c5930a1d0f56517864914610d16390864906771a4c63742ed868a0cec12e418181e2127c17685db030243c41f2918d1d9618540b48fdb231e0f541e7910321c1466e51d91958a4228fa8c7c61521e2467c15c8da3115e428c1628821000638c28c6c01d079a37c40ae80169d9703c41f2818121e246a47ed8ecb02ba24f46d184cb2282169a8b6caf3154944fe2a1863b09961b62765c3e503020bb487880f116ae13ec7ed913f1d960f540ac814f22da1824228851521a545b602380f31b7544fe878919f1b4644fc8694fa59a1a28fa1f5c00d1f690f960c082ed21e2176c078849f0aae3e941e683e50c2218540b4856f0ada3f6c8b6917b231a0efc6d183eaa31b0e741c982b504ba083c4ff8a1d146a460639190a1233a33128bdd1031e9e0f2a8b6c39d07920eec15c90a305860b144a08fb51ed64284436801f10a215a43918c250e653e962a1875b0c7538865268cc5142d0f961f290d287d70b2c6798bb500250fa66c986090d8644dc763860287cb060487880f1079a2d5c7ed851102b202ac6d1803a879b006c23c8fa483030bb42ed80f1093e06041f2840d08560fa41f583cd02ba38828aac775186d0f360ae9181079945260068a4320c714b451d43cd8c2a181c3088581026e04e48af82b905c20c741e643eba1a60fa417683e5081a06040ae80f10bb6127c1f58b3b22aa46325e4c52d157d0fae0c083e920c60bb41f2842b081a160c1ce83eb1792) (ReplayFast.packedGroup 6 0x231445e8bcb19b62e3c3888dbb05ea0fec0b681d3146e30c42c189589863144407680d5040600ec0e28da320e1074e18782c503a5080610083f5064a05c46fd8083186233f2879cbc321e622b44558ba7171e2ea45278aed15ae2b945338697124943ce3888dbb05ea472c06d8e8510ca03d25d4cdc10e6642845288a01123a28e228fc31b0a3d034e5d480d28a3b147451e40d38e220c1406950ed81ca3abc869500185860b144534f518e6642845008c5514713abe1f28d6b099211426f5d0a1244628026a6d11d071246c226ac7330e121c8c51d8a47181628fa1c4c7330e5e34fc3248a4b177a298a069c4d513d502968e790ed014a1cfc3a280d307121814304878121760e1c24990d118cf447c8ac800d23be46f44f18a010d2a0bfc6338bd08aa3397c4924389a1da034c88f91cf014a1d141a78389149a2b7456a8aeb0d422afc6a6842d20ae2e7407e855114c90e2e2968a8e871343b406991cf014a1cfc3a28389085a415c1c68b9d02563df43c086131c2a0e2a2a8c3a31d5e24921c5d159223e00343888a491476291c45986a10b7a22045e88c731816160c21c8517147d0e268b785530c5248da069cdeb1b26473c304860521da029439f87450f0242ec1c3838907160fc4249842d1f6e487c00680190aa2034c80090f29bd7473c87680a50e7e1d146f58613241a10b47a84c9d8e4e107c64e874c9bd71cfc3a285db0c3e1bbc6e1863d22de09346f581351d513d465ce87808a3b147451f40a5a1da473c0528613240249247a88968a49348045198d89945214bc6c4523f94922b7c55d8a6113ea078c4ea523b94760e8c529515d951214bc55c513b8ea20cbe197918e872f37cc3a582f2865f1a8484340a5865e029487691cf01ca480489d8396a0cb131c2284f519d7636ea1cbd0d30bb645bc2178061072e3d44304877b229a3c248ae9065040205c419283f50542152c90bc591130945768b7911d0632485c8ba8583069e378c4678ba7222644448be8cbd157943e677c8a109ea345348ae90f921aa00348de91df116628ec52186491ea145768b792170b06378c46888cf11a62f2c5d38cdb24762b7453d915d15d148ee88e91130e220bd48889175069e32f451851538c921b821cbd16f223a176c1cb9207229a1824784915323961c44459921999b641c451a5207a2de447451990a712d2454e8ba82f50e2222ac5c78de70b060af48a95201865e0b0c162923b1259058e0b18a56a3bf292c0018a14a37b29240018a12a24300345215103949e290c2ad8a3ca10f291c1d18a5e865f0294197455182b61542827d08715d53f7e0a985169b673434521455182a61542478c8f115252566903874c865f020c68e8628844b00344ac40a5a1da473c0528613044a10b47ef832f1942413c6d9863ca09f1adc4c2432fa39e0894650842d21da029430286130bb60394897904f065e476c881432f8c52328422886910de21bbc881815302960cbc1fd838305ea00342898a4d1486294451f85852409413e314877d1f4a1bc482791038a9e1654869504f82120cbc03d82bd07253f7e8e78ca121da0294309919f057200347ef8fb523ca44827efc6b71fbe3ed477a8ddb1c613e96827863c872b31c44928a4f1f4a290a112c0a522de0e5431d86410d6a18a411240a5a43202946c9923f2206364c8de91df1eb146f63638984a207473c87680a50c12440c8de4cd5801a46ea4b4c00d14390cbe8ed81030c7225a2052d0ed243202948e785db01ca187c906842d19420cbc900877b19aa0802896c12719e53356896854f09fe04bc0328dfb054e0c941fa420199aa08041fc523b80fa41b2900cca10102480436c877b0a9e18f40a8818f04560a9c1fc432fa492114492585a724760cbc0558512865f0b2c4c2818f031a479413c825d065e49360038064a4974454924d23921a5328623b8ca0a48f087c922c29d04b9490e01d803d1a91324e23b8c92a483290c2c28a3ea43347448694c9d993a298a0e9c1d30079029687691cf243202943048d93247e10b41c191bca47f45bc314921e814b486487691cf01ca187c906842d07061dec05290d31b7613fc2c88325026a11441cc82530a2603a41fd520da2de10bc1ca863b0c82482c0308019241a020c36c523b857a0afc881923aa4330e4c90c91a6a47b0afc881807f247701f44c25239810648042ca854ea43343b48e792190c120ae44575219a432039430f82c3245922be45782c3058a2084001886ca4330ae41c951919ec60bca876d2190e8a46448769235246f04ac67952358a9e154c2cb8d1ca32347648c85233866a48c60a28100a3232c7c90c874501ca153c6ba812b1efa48a2295cab9181629c2197c045065e080a120c6e704821b7a28fc51f232214aa917ca5f1dca27ca915c339066e09ac10c51e78e46479a90cd2190b32153c07290ed02a635d4041922988a22e2486950ed8b32020c8765227802604148fc8064a4470d9c51c51dfa3be13fa90cd2272432488c8e7842d01ca48a43c191d9245548b615c82c5061a2582915cb1f0a9e1d946ba90e5015a3d8c365861f002a1d2c8d78d49059548a68ec8760a44f488c35980e5244b35ac8695223a2764862910c75507f1486690c8af49c0b04d4702521fa2de0e549058014a43b0fd41fc83251ad1486e68e91eb0b2e1d8a90cc593242f)))) (q (q (ReplayFast.packedGroup 6 0x2b8455d8e6515b60cf466e874c9b4f2a6469aca730a422ada62ecab91536148453a4c2d94ee309e54e852115752d363b68d34918f42246909257067a1d34435c8d1119e21d45d3911b18b90fa684490b886870d0c05283e9058e42da219c02d09fd0fa675882c71db60b044544343814a0d0c2198b4c86870d0c052926501ca0b1c1f484331682152c2a789bb007601f403d802b00fe00fc08382230c7a0b0428b894911be1d8445288c70e263b0c016886b09fe369a4a4c6d90c0e065a219c0a5058e10cc2c9892d8592228649688a4906314844374433814a0b1c65082c91c8e01ec2d343e9814a0b1c3a283430c2202940cb8edb10ba185c428860b10d21054932886d03362e144388b8f114e01fc03e919d0b0618a437d806300c230b21a1c3e91292186407280a5106249dc16385831b56309c8db84931db6154c4518343086618fc34886b30dde228439f8bd10e3e229a6d5d2770b0620c405280e5058e309c8db806100c6124c76d86290e8a228c03e88a700fe10cc38888ab171e30b692a9069203a1a447744c2787d218744a4d27710620fa405280e51292184c61391d9058e328419fc2c9067e01f47774c279e220b1c8ec85830592228c00f88a1114e10cc6d54949a4ee20c4052926501ca25247889279058e47642c18c270a920d34164822700f641b44374c279db618a431d8e9b114621b445088a70d2230b24a4d277106202949329279129249ec24982c70702160c16482c1067e228c45088a71c1e18f438f8c26a4f7154c1a186409293328405286b30b320b2431e91e500fa252293cc3e90c3d49de0528b41058e00fc451803b0a2e2bea0e2c1c5050d495e5678ae124ba2bb28f9c33d0e994216360877121093ef656e8ae924ba2b2a418c0a5058e20c24bac54b0a9e124c083806490630fa405280e5216e160c7588edb114621a4449843312ea2284350872517a110ce01d803d05ea0bcc45443e990620fa40528433032e10c47de8e4f86961902616c71f05fe2f421f4c0a5058e20c40528d3105820fa4302907f1062029469882c107d218243029265185a160c16488a3003e22844538e0f1b5736ac92b4c2d814a2d0472743e981ca1b0c6b583e8906320c405291f3032e49943068edb058e30b290ac64d230930b620a88a310da217444988510b6e066c17f8c2d0ba147ce41880a501ca415c085810d23e60b1c90a4d77990a1a546bb5273898e132c3015215882a42dc2c19272a3e747cc2c98597226e25d400a86cf242925d62c9807d12e949d60e88014a4e7217400f889309c62282418c0a524ca1814304883120ad49c61bf8744906304341608341058e1d14451886f12aa007c44988a7114a383c348864909ae20c2937c2c724d532c619e8cb0a2d318442e383671336294c8b48a54a4db07d41435185a30a27ea458c01f10a2224c4588691207549ae03e807f00f645c2876d0ed151949a63d9862ca4cf1c8452f8ad3197b0d9c65e4ee595b6298477289f4a4cb0aec052526394ee2aec29d89d4a4c31a4c645525f8ab62a2a92ec6d3161a318a92dcf27166533066608cbca4b31a5451852578e3e2f4292ac6b320d108a6114807f249f18ec90586d8a41b00348de91df148a278c5008a390d2a40ea2d1c0850b454806927839523ae379c3509096814b4804052920ca13f03a41f95099a11e424c7c99099213d494e03e807f00f62cd2928c1751489493e51a88d111ae21d43cf923f0da628aa457d11d212628dc19e8395119e2e9c1c440a5814a185426f91a7115e25a2925d1dd20ae347490fc08321c9473e00189fe996f11442894639a416328465b44df814a137c31c8607239d137e05287671d5a1cfc3a0849f09be2cec12b81688c73480431c920d832e10c424f91e0a1972b144f98a5f126a284231cc0a52402039431c876f10161d842c99091217a1dbc5ea80e50ebe1d842cb85930b32202c3088b7d2196155c7ed8543243e4832924ca79157a148454f52378a422a6a90fd20b23c6004c165520da41a33148b3d1671189486e290920f8a76272a906ca05141214a44df50cb89fe4774053921b05961b2c00a4639814a480430a86110bb603948d38393241e3f6c31c90cb2003400451a50cba19628c48fcc2c3058a007a865d20d1d5e487c5169237059602b42aa85990b2e004c8fc90caa46f478c865521f85860b1449646398a861d948f586cb0c720ad412e520fa402039475784ff241a483c51285211441483e05382c3125b24b429088baa41b28a416182c51149469e15c91a6a40348042194b958b6a066c5ca8934a4032d5c8b785db02d2449e03081d2920b24145369127150136866d08a88a1db2b942ad8abc9b43483c56b41d38aa618a467940a5814a074c2b68b56844b08948d241d3a39e074c30490ed1b424802879c79f0ad1368687691cf03a6182466a82bf057a3682876c1d301ca434c1f285f71ad5074e87691cf03a6184c8799201949a003415f91af857a228a7c7cf8f177943ce8698bc319a908066e0873283a743b4052849f239e03940e98b570ade13ec7ed90d30ef6187c56a8aeb15c61a5c5748a4d0aae30c453282a7235e0804880824d0c82150c6d1ce130a1d30c65de8c191249074e87680a50aae473c2ed80e516ae187c2b784fb1fb61dec86990f3054e08041a790ef0c3e0a9c6e087331186) (q (ReplayFast.packedGroup 6 0x5a579d0cf22b2003457991bd23be28ec8418a429d3716548c644bf89961b5a0fcc343081e154c0838629053e049c07281f90b2e164c00b84bf1209337615d915a918f2a4460f8ac0897f1034215842700ca0d041a58c6105363a6c12e8755097d20de8b28a6083f307e41a1840f0aa6041c14f85831b56049c0728837118e337476d860f0582422489290cf146228b41bc81751f793b6e2c19089082a449484482c1057636266338de299bb422400e86070c2a0b042be8ed903b60aec1a582871bc60a244678cdd174e28d4514915b22d245f241bc40f0c52005c2658591120a07f6206801d082a10ac1608d8883f30d0c2078553020e18a414f812701ca20dc2cb85930ede005c7f381fd120a1dbc3af827f084e202c30d83751ad207e241bc343081e154c0838629053e160c6d58127082a422476d8ee903fa433c81c860f1db234847d384ef06f2234441b8fbca07307f48679089082a0aec8928fa720720de2839ca2920db156c511437995be29f45488acd06f22b0281ccfbd116a21c443b8b8f118a32146858fe3a4be2aea7decac720ee1a546594fa794f22a34790c52d15793ba600b859112093b6e1a1840f0aa6041c314829f0b0636ac093840d003a039420a842b118e0b0400b84cb0b223626894909898cf433c46888cf10ea2e9c45a8acd18ce2b2245ac8b51bae284a633cac7141e32f452e48c7881a1054215842700ca3184307829b0afa3a6c1a788c698c3087430d834117ee097413c8fbc916b375c76289f483fb176c214837503fa019214fc343081e0a7c093801b1169308e310800d11a221d48d94b518b2e16643af86c1002d2cde88e822f24020ae43a9c22f223a1d4c85a88d10c4122d630891e10372018445a492b94924974522429f824e31840938611053e0d0c2078dab0c16185c20a82c114460aec5158d21146a42bc51488770ab623146878a2e853f0d0c2078553020e109c0328127058218a45a88dab0c2e1844206801b082a13fc14f892b166e28da5a8c597169a005a14fd18d053e08741a08bf704b92cde30586170c22160c15d895d945642ac51a90b511a21d345178fa71db524ae3bc8f208ea72b7c53e8ad71546465c3508753181905fe774874c824f0d0c207854b0686103c00d817f024e154c314912289b710342c88595225e41b400b42b198462cda0fcc1f905424882093d1d901ca0d0c0bf840f1b56154c00d8ddf024e018417681b8845f2944576925706ae29a2093c01d0036103c2a98ddf00be08bc093911d0c5238dc07e840d0bb610ac26d892b0c120ac485392070572319c86a8a4d14ca0e8c81c42b18aa6049c02f877b07f2257415886029257160c2be861f238e005c0fc8ed91e12169c19e920505ea45d48e58dbb039624aa0fcc2a107e607e414344db8856007400d840f0aa6377c02f822f024e18a471b85830c0a184c8e3801709b6429c88e8b51149a2ba45478a65157e156c7c74b518c4223445e5802105723622310d13b0e99136e3098605054a0fe41f986ef050e0b940ed43798b6e1a54769417f82fe0d0c207855306821d120fac745084e3f8a0bfd1d90686103c6d585530c52160c20a817f03ea2d44867837920e6188483a82b9146e308c26d5075a0ea433c84491090582378c8e58bc709b518861a08b5106f241e400b80e50c420a8485c437996a2188421384150b0641d48679089081a44cc1a7837906ea1cc488488bd171e1d346f18691233144ce083842700ca2d4431084150b0641d4867908901ca44cc8e48a37057244228e4c5832392136e56e8acb15c6136c6eb51c98b06471c00b81cd043a0a6c143869105822f4415d91caa2670a9c85cc77b24392d46215860905820aec853858316a22ba456e8a8f15c6192434a8cb30ab62afa5a8c5831c2222ac5c78de283fb087492241f582fe18641a1840f1b5605fc2be8553020e18a407284290c3e471c032801705360d0474d417f8686103c6d586290aa607d40bf840f16a105fe0bf860d0c0a1be408382bb03f9423613d860283fb10548468427058228cc70888ad10e607f488885b71bae48542e841fd94e607f4543508d803a06dc032825d043a47220bfc107068205fa611c52f18453fe653981fd8a5a2ada0bfc6f90dde03940fe91c7002e3a6c032842702fe1df27d3cfa70d422b5c1b38a5e9db74974899417f893a0b040bf853314413a6e10e926d04b907f60fe861c8933066c4fc41fd8bb610a48e38065002e08747fc41f5857607d41a1840f0c52154c0838e9b0c1a0d0400e81b7081a07f4032849905823b6c836c6bd0e063ef613a86029db7007400b84bd83ae49ca0fec4bd053e07f412e44bd802e0b04763927283eb0aec1a1840f0aa618a46d58e9b2112160c00e80e5082a18748a681f5069e3f547de91c7002e44bc2d382a30e061a447b1874d17a2233c17a8ba70406011425e842722264444399925d20ed12f61a7841503720dd46fa8eee83eb3a6c8a6861d2112041c2c180e503ea019424c91c70582005c15187030d22487476d41f58b060aa425e8017043a097416081f4897b12f426587029ddf495c7de908923962f445168ee98d4228ba0fec21d04fe423403241f583ea07f414383f50d223b6e51991cb17a13a6e08385db085201948e38017043a0a7c1a0825c9b5718a4650920b002d071615081c499bb) (ReplayFast.packedGroup 6 0x393c16090cf05d20adc5518a7d15ae3e3456642b78e420ada174cac714ee2b447c68a9c856f348417482ab912e41c2117c0a501ca10ac757892c814b07f4093849f05561534287822f0ada15bc2ab8415056e029400d840f0aaa043c041924f1a4242248498f9318a2369a15bc1fd024e127c155854d0a1e08bc2b680e5082a42647ed8b5304462caa155c127045e3f6c0fe849f01ca10ac15b80a5067e1d4c086854702160cbc1558453858e01f2197c2c710d50aae2be8453099a005422b8831201508be1e881fd024e127c308854d0a1e1bec00d8617008e065c2b68fdb09f615bc2ab80e5082a1554378908905563df408780830102052c89786db01e6464c11792010572326c1978cdc85570b0415582bb146e28ac5128a35216a257446185851a1e2aea155c77905560dd41fc83f5065235a2378c3d10c22065c0fe855501fa049c24f854d0a1e185c37d856d1fb6155c0728b0b1656482c8df8dc30d221ad4378820f049a005c0a58c8d19ba2f646388ac115462bb42c28eee98e3337475a820090770e5441d8c708403370410088bd171e204c1ca833914a1337686a91591b823d4460c839498671acc5854b539fb60cfe8df82230a8e11dc163833f06990f4609381fd093e434c1a183d096a329dc29c8aba868710ac1a1486b807e00ec28a483b86ae29423a9c555058e0b248a741b98c0e06e2214c24d0c8107f641d81fd0b2a16442c984290ea6049c2a285430b06127c07281b9085e176c3038615002e493c4358b3b09b62bbc15c892a95df2884514852d144521ae3038581026e04e44358fbd05720b8418e907490d704e409990891db2155c04a82c104e632348f988cf174e28d45148cdd18aa2bba41dc1270ada3f6c2b7842903fa16542c987530a8a150c2c1849f0aae039420a883b0a9a10c474d8513003600749058b510c1e39fc5a987130efe308c3bf829d0b063774619834f07060b2c7928691211200348de874d148a16dc4354c9393ee2b945648a4b142a275c0cd82fd017530ce86783f31bf6036c51a8d0b18572c348dc4c2386ea0d325a9d0890e323c7c17380e1064636246ee4b51a11e3484844858316a120ee2c884290c0e10ac60180a51d36087616382c900f907f62148127093e07f410e8b3b0ada1d9c3a0837f09be006c00e91511c5a3d7a10ec90503fa165c89b859901ca10a43a981270a8a127c2ab8415184608743078d190862433c00b86cf0c063c9413d883b223a424c8dc8877118a1cbc849483ba19e0aec1a6834f107622d46d3483b90ee231439a9092843b1d4c0fe8c23024e3f6c27d856f085216642cb80e50a8a150c24f8557082a087426f801b003a005c30d9203053630cc19081ab057234141708b5310ca0d3c615883a986744748678d2105960ba418a81cb10fa1c6468291b11a9a1d5446188c5050e21d4445820f0b9a34d4701421da37e0b241608b53082a10c430d8017043a0d341a7837510ca20ec19580f49077433c6909091226220ec39a4c23885624b605282c712592cde906915895e71dd461941fd824e07f42b68904925745248d241fd824e127c59b81b90b46049c24f8b370a9a1d4c2148557082a24ac00e8c230c1e324c25f912903fa0ae45798e1d1bb9324e0938fdb125610a4611860f008e13ec59b87530b06155c0728b0b1656324c3488223049a09242d3815b02a203cc6468dc5a15a0e544678ba721ee3ba476091390e5e3dfc32b8f8f14c532361fc871307e5308e0938fdb166e1d4c2c18557082a371c6119093211e30b419e8f951b4d308e0938543161618fc11180a496a347cc17488ce966f2414215892b814a0b1c1648dc48ea710a409385450a86160c24f855701ca105430886170c161bec2a681b9008e006c00e856f09f63f6c2b6892b0ea616548c68e0724162cdc5a882b91a0203844328c8c96a342241658ddd05ce1c643bc8c22966f0b0410e8a35069a0d3c515925d145d24ae3b68b508ea7049c2148611093e06e42b68fdb09f615bc37d801d0036185c023860b0b06039420a85a320724084118875305722d4c680886501e62cda3a9c753036e0034155825d21aa0d3c49550218b06155c16082bb1bba25743bc83751c4a408281cc1270852184424f81b90ada3f6c27d8617008e1bec2a185830aae03945858b2b1926370c3788223049a169c0ad815101e60fe485f82b9215a3bbe5128a210a423ba65608a431f1e296a214c429190539fe13f908c9c6f29e42998a8c9697165c2cc8fe7002d136e1bf8b4a885310a41a1840d003a006c86984db0572471451944db9cfe0b2a214c343085610a42068583082a0b0426d90d307ca48448a644db81ca049c2a28fdb05820aec24f856d068610ac214840d0b06105486983e51db608741a6834f06ea3bbc3be84da9bbf1f8446144298686049c2a1920b1db6434a1a1d1ab0149049e1a1801b081e07e4093854a853f186c57982b9225107e63a285530c520d0471b41278686103c6d5801b03f2049c14f92351bbe01848f481b8853f164c2158904824f07e414f85830686103c6d581271dd202041768429224e06e21bcd0cf06f22b92214c40f0bb6181c2148fbd20720ae483aced9223a28d46f188d319b628a450e8d5122fe34fc1ab8a6314be35045295039863a0e0c8ba4fbd8c0e18548af4ee985da241476dc5910b2a))) (q (q (ReplayFast.packedGroup 6 0x20fc0e08469042a18ca42fcc3707ae2b7456a85bd15c60cf488f91f30e9e160c1ce8d5110be191439b86df0a962e8c44b485f8bca06b459d8fcb00c242ea134c53f0b1e0ae40de90d0842714fc56e81bd149a079c5718ad50b1e0cf488f8a650746249446888cf11a6235c64a881519b61e7c0728c691b1226c44b5891f22c20d442b4833504d205f410981c114f61f7c4c7843d01fd20b63c0873e9033051c158472d95b62aec73286de8b1f14fc51945658f0237e229fc4b3124e31c429f44359116234a0f3c4b318e219e40de81e7086a17940d881a916763edc7888471071910d621a81e70ac70ae45194435896606f40f38b670c2631c415c8a1d053e28bc350885f0869079e2598679037a2d9c3098c710ac6447c00688f3127e261c5268a471402278c51d8a491486385401086a10b7a22b445988ab17a22f4c44085890b0e31cc0f3905b162210ec3c485e5032220b404f82d28ac719e42f2892d0e7e37e412b8b3a8967158c15c84b314fe2bac87581bd0b1e12cc56c8aeb0aca158c6388d688acb2b842de8ae70d262bb440c9173174e1cb22b1c4b3146d14ce2b285630f4912ce29982b90966368c2998ad50b1e2b8c34b81bd149a2ba46388a17168a25848694b4585ea0c345328925168a233a4b0c5330966285c6da81bd149a2ba42c78c711b8a233c5d38ef91c4219142ab88310c723284238923909be43c416182c512c137162998da31b6a12cc56a858f15c61a5c0de8a4d21ee31c43a789250e9a0e742c18d5108f220c47738dc38aaa04b442d4db58a6612cc2c781bd057244026d1c4b30a6606f452680031b130ae450b4d3586ae403a299ca33096734d415c8532895712ac2598899192a31ca299cd3518e214ca29fc4fd056114ce51085330a7d34d68e28d350b1e31c457d8d699a320b0c1628e53056220c46d4885a9aa30b0c9168940968b2f4c5d38ef916e619145a24d4d8da2140a69acafb21de06f42c790f718e247148dd8d190b0647cc15888cf09fa2e9c2ab91869a333a146dd4059967e3f6c02c4cd5857e228a2c7cc7119aa163c33385e5036206f40d482b91f6e11e491e4cfd81961bc229fc53f138133560de861321a206f43098cd498c30d7419a430785fe0c1c4df458f98c2163c66ec2b9146d326e15c8a348b1f31840de861318e20ae4519858f0e22217e7008533944214cc822458fa23a22cc4558881171e28744f08a2d145e1a842de8c73198e24ec4c18a21181a1d3482d843d07561e5c42f85390b1d31c62eb80a498c306f4309915921a23e7c73b911d001a22cc4408a3b148e278c52482ff0d4231cc5e88c0d0872160c2878a3e98a327cc5088ddb148d30c638f8a3498570cf43a74c1d8946152a5fbccdb1a812e8e23187b30c552d4e6d1854a967f3f6c2a74af78b2e3e82578c52912f126be00b834712bb11cc2aa492d8c261bbc460863c924f15b4158483b97fe06c459d483188f2104c31d87538992493a396c87d112e17b436f845b14fd1bee60e874e8de33f6c28146db9a822afa2edc54f0a96041c23780648b67155c397457d835a179228fc55708c6152a28ecfdb09f9049e46081270365137e0098eea899b1adc49343d1802e1d2c67e438988ee1ad431d4343858228ca1a0caff1b7506f616081bd14650a7e53a8539157106f616091c4832714e45104183832606f40c1424d88e6005a100c0631f0107f63c687f0824f095c1a640e595aa31cc56e40d3824e127c05280d30c0e07f40dc856d0ade183c0cb860b0aae039420a855506823df41008d750ec21d94389876f0d2217e417990cf049a2b7c4fd8ae5159a299c14983d0849b4474615838884030294069860f008e049c24f81b90ade181c0cb81fd0aaa0d047be84fb0862006c087814b01e6020404180fd003a1534287856d1fb6182c2ab80e5053e2c2c5958691041e09341248c8d1b8a425484d8dc1040220ec4678ba70e5e195c57b429f8c16183c30386d722520a7c15c90d4868302940698127093e06e4303819703fa1554218801d0ada3f6c2a6860f0c16155c20a8e4f0582318415d8bf706820d2c8679129056e097434886cd051242246ee83430e5e2b7c56683d18b6e47021a1c8c3118a21d466d88b52295034e07280a503fa034c3b285f723150ade00b810b0aa9034e09380d30ada07f424f842f081a2cfa069c1fd024e127c069854d2315034e1a180a50c0a18240fe8127093e155c072916f085e006c00e840d0aaa04b403282b71efa043c041808102962e8c6da83d11656093412480d307e6147c87e40d381a62bc21e8c6d721fa0ae482542b780ca0b048df850f1b6a2bc415d8e11115a2e9c8888cd12101029605282b72306049a19fca6506ce285a197c12d0aa90ba66a88a3682c72bac5268c3114c9034e28e80d302c50ade2ed80a503fa049c24f8169081a143c482422f95c2284c48e8a60814b07f4093849f0aae039420a856f09f63f6c2b683d1014a1d8464087650e261dbc348822f0a9a143c15b84df0036103c2aa861b01fa3df408780830102052c36a80f516560114107824d0492092c17082030376424c197833f15a6297c5088a4706ce0ba44d7433f8b6a3c5c43e8873174e17348fe872d1ea10cbe5078a4515ee0ba62d991e6856f07f4093849f045e153428780a501ca1d943488c810ada155c20a81970aaa) (ReplayFast.packedGroup 6 0x1d7a7bfd0d31ebf164c6408ecb1e3f164c6964f03a23a060488190771fc6193425b8a551f9e296a5f9d0a117e53bd677a854e992303948ec8c90925b3b9c2a7892d1e053c5e23b855521ca1402781d1db1deb43942814ef19de2165c0664ee980c23ba2778c6b30eb936ae23c8daa99fb017c67e4eef8b261d723b1c3bf0b321d8a776c0d500753bae4328ec29dd311c47d94ee38eb23ec42aa46338ada18ca34dc88119b61a6c78b82630dc138462b687430e7e0df41c684a1092e38268ee8502905720ac6634dc5964215cc47187429b4713fc27e8f1b20ad357e8138d5e9ae3280418089c29ad315c41c087409a272cec39b82a707e93396323872523e633946bb88d103760a2443a8d130405358664b8bee9a3732546344d198ae21cfa641c47900f9313612b825304052f265908744810f19dc043829b1f9a190426286d891f723844dd482d9fa23f6a0f3c1751579039607281e70c31206632e855f1a151e46546817515211b4654f817515450396072914c8c3b027c05e44eb8e063c0c31f445784e61c0a1fcc56d189a3bdc39f8bcf1a3604ac8294369802e115a1afcc390d6e3822120c37507620fe2072c0e50482320c2b6836906be475427e436981ca320c2b681e70a96065c0a3435f8ada1f6c74a42a98e4a35c2120c0e503ce19a4069835f05522b545658a7b0b6a09041b4861d09d623444028c950da2285c5e48a8f1cfa1d146a1873f0a060d3c37780af026a0b440328c8915fa106416288a28da319a40698c37071e1bdc49644eb86d213aa30ec56d1c210da633480d3094a0da433484a51fc9090615480e50482172a275ca4d083e35a2252cb3b0a8646fa1b4c471094a1bdc39f435f8552039453d858304823842154c2a901c90d0616182c524850aa633480d31031090633480d30ada153c2a587451dce1cfc28184710dde1b448ed837f21c9068e536858514e103960f38dc50346090456580e515d109060f38d8921de0a7c6e281a32112099412088d110ea32545a886d308b231ca08fc11f052d099647d898d14ee1a843a6882d1ac109063a686a116a1068e869834106d2293455f861d14f63714574871f15aa079c56585b500ee26c44b5891f190613b4311850703460aa446888cf10ea32545d3881504ca02943c8835f06b21eb43ca87f509d6285c2818241019632248d744eb8f9a301c630870d01420404275806f00120862154c71f0ea2107c1ce8a6514660c346fa8dba84cb21cc5d3879104c9068e38f85571fb615bc33682a901a6346446888cf192a2e9c6448e21057e068a68cc66d0e9a1a445198419058a228c23c8d8c86d3320c1a08ad503ce2b2c2da836911a2325443a80a51dd20b2416388a286d30d04574871f190637143a6869105920b1c1b488a30cda30e423c8fdb10990d060f38d8919063b8c7758d1911a2233c43a8ba70a722b0455c85b5014a0d0479c8da29a33434c77590f71b8a1d343a8839d0d223b8c641861d0a7246ec6dd841f14b628a41928d19127a37d2775cee30a722c9a774c4791912041c2b785529dc7371430e8a7d1d3e28ec75a8a051dc623444678bcb174e1c446488ef921a636ec17d8a210b2a191406d8a531b8e10848a04ee38e3e1d441ce923b1442324418690d31b7616442ca839703960c3a75ac2b914410d0643a80a506813a7e1608a209d370654915426586be099273bc651161a10026e2cdc5157e29ec29d8e349ccb157c3308d0a9cc73df470985149c2b3c5c137874e9c232f24547435f8cc60d7c6c04e0380fe11f2700c129032e140a6a6cfdb167e152c2388d4c9bf710043d24dc78712371c00a4ddd803a404a6e3c6b723c9322623c8413191236326e2c5831921368e5218cc51419324674f91c4834706ac64881a300fa368a0d1c1a3044209726dac47911c1368e410807b00fe00ac01e8bbd04060c647ad4d89a28a29ca6b6c4790712133415b4d6996ce2992072cad515ba1a8438f89b1123e20b43a68c9701c90da6163902b114506660cc8b0d06d118760f3861c93773f6c4dd4d51819613fa650c2c1140132660098ef4987f12a42f64c37871a1d12132c3591c8107a6393845c80bb017461f826504de07a21b4c66306d236020dfc1bf0d5a3c5a5d1c48d0b992d1645b879f115a2e9c1b58ef10e65263e5d388730cc23dec2448d0a92c300dc01a85f0925b11c4252492786de3bb2052c4151932029242fcaff13a512c62588992905b1c943a688cf0f662e9c46888751f2a3b8c3698c6316b612241218125095e398c4c947db8dea18ce06984fc8b1f10e46b6456583363b8a259c7b3174e343c28f8b5a84d3291c3508a488483030c28141e783ce4532109c2410b1d079e2598c7103ce06f4109866f0bca09a456a8ae30d2e1f6c52689f90aca18cc0064565949a2b8c5328565124a0e8c12088d721e6285a134cc710966084c33785e503ce06f413487db834a06b47db8b3b08e214fe39f90bb0f0109a663884b3042619bc2f281e7037a09a429f8633870e163e0d88b3b1e2114fe33788c10c8211c485d856d044909a6337856504ae2cec416424184ae19bc0d4838d08e23eda109c1bd03ce12cc638911f067a163c29f8ad515c6293456e85bd04260f5c55f826903be29ec26b885f11a2233c4698c950f66336c0728c69131e1b9c120843b087a098c14a87f70fb6)) (q (ReplayFast.packedGroup 6 0x28441ae819b197e3be2062c2f5063a305452f80c513a505ae26f81bd0c2e05ac52786eb146905ae26f81bd0c2e05ac3b1ccdd22b118de60584b310f916ce31b851082d706f4308861709be05ac3b1911d0b66099461381bd223a184430b84df02d61d8c2d988a304cb068c13248a38d4206f4308861709be05ac3b18d210b66228c350800d09660ae443e8bed1449228e51f8c0b1102234c6d945b3a23a143c21c85b3149200345ec8a2e8b6719343508c73181e21f420a8ba70b6613f23b1ca4514561bae5ec800c82d706f4308816b158a2ae45688a8914ea2b5c326841d1f9e2c346eb461f837a184426f91190c3e241478188bd171e1d8c3758a772476331a3b1cac72346331a0b5c16b152229f436dc52d158105ae0de861109be185c36d8ff9037a185c26f816b0e5328ec75a800c82d706f430b84df120a1b6c0b586eb8dd614b455d46eb8c9a1a8467b8f9682d7137c0b546db947a003415c8a228d07230c6c0461f9522295451e8a8b150e2a4c30f864d1f3118de2878e1307c9187e54586a11525137e0de86110eda1d847af8af70eba1a4436086eb01a6137c37b85570ad615bc1f683c9077e05542aa84630c6e187c5124637948e2b145688ad714be19345ad8b59096d187e690911d146a0e2c4618180871732541c544df837a1db47af89048717302c510422b8d0634620e2cf930ec506f60188c81037a07145718a4d15aa2b74394838b045629ec26f8f09157e135c69f8f931efd137e5748ad50d262a846068c9511321b6a1f2c54b1f8615521c5cc81038a06f46388031157e29ec1f28f931fc60e2a1f2c031037a0f94869422b8062187a0e2c1bd18e2320407281c50cde36642f2821304562304595863d14661b2c8cf84de845719bc2f28de1034a2cec7db84711f8d0716018861f01ca08ac2a584710a9e2c7c7739003190206f463881c50d96137c0818de100c90716238900f10b618dc081810509be228c1de81c4845700c430f80e5190208ac36486cb037a31c46a68a7b151e470c6388d4d15e908ae64081bd18e23334547900301ca29ec8e1822b1259400e0728c81037a31c480186c90d96137c778919f1465400e0189002a01f476c69184dea007400c0724ee99916280a640cc8100623ba40de8c71201e3e4c7f182b0a027131423e47e98fd21d12807cc81006206f41f28afa8afb2aec0b389d487cb03942be83e50a9515f6072861f0eba1cdc59d8c710af93f8e2b68ef49f97020c8ab48fb810623ea7e3cf110a9e095c7dec12b00c92e8e29889c0891312245d14fb3941e16d45084fa58d2619246378a389f27020c04086d49e3f15548f191f69b331b246cc4c81856232040188ee91e3e1b5404081bd15f63dfe0728c711dea15bc679855507cb384c1f24f1f9902039426484c51f8a2bea778cdc30ce6389c710c24b16552bd671083d104022bd2774c1bd18e200c430f8d4d0561388607283d11e3e3abc6e1c4791dce370c6ee4d4d9a9a37860d68e269a7f1a4c63880e51ad63c7c37b856f1fb606b42f286450dbe225c67987b30aaa118c66a4d23a3ca489c03e422b810a11dc6448643031e08aa66ac5bd1bc133362b78fdb10b6389c125863c925b35ac49685109903320457d4c91a30e46d48fd4c8988ee2382640c03101ca35ac86191c496072c0c3b04c6188ee2542581c2851e3e144421b8fc70e9503e60a7815901f12bd62a781530a212366009801511b221724aec2a707e524b61de8f1f0e9518665d387b30e6234fc3158693149612dc53141bd8c3200c60de80e523b232442e58c9101ca00c4519892d19020f2426f492d878e3202018c0e5192200c46388a330106320437b856f214623ee679895c8fb70b2403d45c58d66199c7748ef10c7a47947d285c5210a08aa3b4c4950aa91be63918c608def153c281815521c91bbe31e81870bc91a9659d86811d3100c607291d900610cbe23b841b065e2c7a0fec47711f500c60728c9100623e4c5194031806203943b48f5f07f22bd2018cc9101ca00c43b881fd192200c407283bf077a137c3b88af68ac742a488a441b98720e22018cc910b9603940188f7e83fb320469180ff8d821d7a018c0e50dde48940fe8c9115d22b2c5268a6506ae318c461887511921e7c45e8813192a20145d3925d082a2afc56a839d006203fc4fc8935142e2bfc4ec83031e0103fe5508ae9082a193453d843f181a106c5f586a50d4605dc27e8a4d15d20d5c7ed823303be0e745268ae90e4626c44b5891f03821f7c07f916a806303943ac839d14ca29340188563142d07f60fe86f6801f0d5c3918ba7102a12dc19a8645001d1bde7bf80e483fb03946488add0d662b545658fb310fa07f42c987591a462a8437c8a7b087e2fac0dd8287043e3f6c3ed41fd81ca324456e8ccd19222ba45328abf15ba1bd40728acb1f66322443e80d30dee1acc56a892d15ba0f347ed841911462a8406985b514f610fc5f68beb04e22c0c5268a17073a2b74391896b123e155c7ed83cd1c42460411984191146230c0be80990e1a086427381fc991321f406980e50d6632445268ad5159616d46b5839d1e3e371c0188a1719fa322466a4031904a1f540184fb3949a2ba45328ba7177a155c3ed4fb185fe25127d0c015002e21727c9c3c119013e36070851098f33f8c56f43ed87da005c63c4f81878e) (ReplayFast.packedGroup 6 0x35cc2094aa389ae133a10ac215090524464888ac295030c7438d4a3f893e177a4e5c3110e3525b60068941938628f42988a42925b199c2ef85e122de111208ac3a3022923ae33385df0bc245bc0d881a91f6d22be0d48b64914b45bc451d20b030e190243dc9211cbe2f92428cbb3114920867e5876490371db43b081bd0e2e305c8c4881785b2178a3eec30b0e2d04561ab811483cf2b0455b8ab903ce2b0a3c8c31d064e439a3c5c791150d045617c80b9022a099a24dc1bd0e3504ce24d81330b01126e251849a826704e409983fc8937126c383469b8e2a06f60de816b0ada13fc2a784fd0252034c590924a8cff28fc5408a9714ae1fec4e545639dd2277a273d0c51519135652e8a45141e2b3c5438ab713a20e8c3fd443f94fe2a4c7698ac284cb294c52b852114b5033e0678fd0838b19fc3a141bd837a2ae453a85b3246d033e05380ce837b16cc84982650ac606f421f8c7102d6031427385b30c2a1a6c88e878d14620714517878b0c921a4c88341c5837a16cc3b781c50ec21d7477a839d0d223db42ab84c50aaa03f450e835d180e205c40d8c95119213523c6ca15141a2814866887b14251a6e21f856304ca31c40b584fd0a023f6c0538e27034e0b2a2b1c5b3212606f421f8c7102d6031427384b70c2a099434d911d0ac61e2c52589e31f4a29223c5c5b30ac60d743c5878d13ce27ac4fa8cc117991e361ae85b309fa14042ab80af1ea2230c4028c9505a20bdc41b478b86ba27dc53182f709fa14042ab80af00a63d422b1ca1511d6158a34dcef105860b148cf894110a220844368ef505ee155c7ed80bb0322389a2b1ca0113be284c8088a0289d31d2c00990c889cf16cc0de843f04ca438a21fc5b3212610fc6d344b587ca0bca21fc8af037a05ac45180c50c36099421f8a25143a1c8c32b85b5096a2fcc46188c5192a1c3434d896109ce13a42b18bed1441158e46188751782195c01488bd10261a443498765073a436437c8195033a38ba25ac76f10160c9c3b0875d008a0efc34891151bb2155c7ed896d054e230c1fe8c9518ae313221fc8af0cae16d40de816b1146031430d8265096e10fc51f8a6d152e2fcc26b88c3118a21d466d80a51a821b7c54e86910eca0f1c1e48501201643945da443f896e195c1d08a3b1486135c21f8cb917d910fe34886930eca29241e383c91f6a158c78b43a18cae16d40ef872317e6230c46288bd10ea325434d881300522f044b090d9032a067438684e709d21e343c487f10fba07042f885ef0f1610fc25a8219131a294c3da83a10df122be06292489147424c0628da7249205d4856467b8cf63b64876837902ea41da2ddc5b502ea2a4c53f85bb1585134e20e84d290bf477c573467ba19e3b641bc8d0b0cf623145648a73156e2fdc56347638502077231bcae50d2e2bb230fc08323fd18665278a9115da2b044ed8a671432465c3fd42ab89461a3a132c16b04ca31c427e82ab04ca31c415c816b037a03147ed81b11c4e1864389831d0ec518660b58fdb04ca31c40d88e27223a15ac2d982bd19fa0ae4062861f0186217c47d85e508aa19147228463146228bc2de8cd50d2622241c5c38b14490aae0de816b04ca31c467e82b9018a16cc30c82ab063a3ce445742ab84ca05ac63884fd02d6099415e80c518e233f42d98619057244745188729146a15ac7ed81b10c3e030c42f88fb0bca11543228e4508c618dc66a87b3055518de5708a77153a226c55d461f83623f442f2461998e2216c375426582d606f4062861f064224b427e80c502d60ae430f8265037a0c844968637219e447415f8cfd0b6615ac68282bd10be23ec22a841308c618645728adf2362417466a46199a421864155485f80f601fc03e83ec8c6f06f415e85b3018a33f415f885f00f6229c03f807d003e208443788a51dea236439184d70aae133c348917b0ec9099630f816b018a228c88e85b31a42369c616909315460cf413286370da12a8e5738a7f154a1ca431b48a3837a0c8406288a3125b065c8ce80d30a96109c34784fb1fa1228e2d980c519fa217c15f82bd24a5217e47a88fb08a91d8e3b0875d1f963db2394c33d0d262b82377c12d19e51bae2f28831036206a47db847722ee1b64377467b9db205d43c88f2114f1187e062861a899f133c39741a38346294226fc0131f4112de3b78c2e8347494452540c5818a06f460b86170ec603140de8c170c2e068c5278c9b0019068e06281bd182e05ac2d984df0c2e437c023800d0572053451284b713ce294c53881a321fe271a0a6c0c90646053226fc1bd018a16cc60b86170e5243740de8779018a305c30b800d0572389425b920f152d12de29489c083c7061401e416b8b662412062c1bd0c2e184469084df018a1de437a80d302d6291c4f98ac515722b645688a7515ae297c3268357189e12dc92e8a11119210743cf8a8903c6217a0b5c1bd018a1de426f86111a4205ac5278aed15be29f489a8a67124a234464a8c73181610e42878aa282d7031437a80d3037a1de426f86110c2e187c27e855702d627f453f8a51159e37945618a690cf6286c57f83958a7627720b5d11d02d6060445e8b8f23ae1a841ca416ba23a143c21c81811186232464a879f18e648fc7428a2e818b137c0de86110c2e05ac52389f3158a2ae456c8ad115ae193438c82f5018a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc10450f3947a43ae18a8f18a1c3230c62a417f82fe28b2801d00314d614c44e350038a5a14ec4e447f38a1e144470987f29c9f400c333916f099a393c2aa85531db62d5a86cc67d0bbd420651a8c5513fd3e965218a8514b6273c50683510b6131d630a832118e92e8e5d18a28997332e451d4ba39746272429d8a6a947b28f45774bf7956e2af45388355157528f65fb8047147a1dfc840890517b233968708fa497ef28f43bf913c947b33940238a3d210205ac2c1890521c20ae448890d922422fdc19e911f23e6234c66d800d21cb28ec47289e2a1c30ae406d831721bb0b148644df39be64022672c315210228f488f890502d6160c4658d21211e0cf462691f311a232542f684390a26036c15c8045211e0cf462684d517ee33947d0cfa1151543660068a38947b420448290d9147a0ae430d87d31f4b00346e84a3d862a241484090d902d6160c854871b1f4a0ae426a891117ee43ac51e90dd157207a48704a3d9512439451e50eb9472297c872c72721c1437687290dd21c1439684389d314221fec52350e18d2e16d43a688d110ea325405285ed087223d48e850dd8e4e418a7d2c0db1f4a144c13e82851c26190a86cc16b0b220ae43378c81249e31c416185430bca2ce412b8f10a19b296c55e8ac11576252450650c5845a0d3285fc3151ac93e2e2aa8f8b0a9d42e690c88d2985f2b7c50c8a6715ca40ec4fd467b8f1634846f68f690cf60cf461750b581ba391a626cd211899423e8478a929e433c8451150b399762392857ca891526429c54550a98b22165487050a7a21a31ca64bcac5158e31cc64b8cf4a14727fc5178a1f146240ec4f04f219a4228bc5158a2d145228c47908a20981b298c6068a5ca13328ac51786471461423e6908ad9159e2b0c5738a7f1e422b82846c1ad0bcd421651682a9145d420e2608554a1030b048408a2288d711ac4f05081858228a42968a2083f307e43a2846f070141e62b98b3b07be221a3f9c7f30aa941d613c820aa0930b249294dc5858228d26b4cdc51ad1129616382c91c8e11e42528b210e6e2132252cdab094a332231cc6392092154a82ec3fb07ea04c40b8505b87fa0ecc6ec505580a61cca829c3b50ede0ddc7a985711ff73fec39e5049820e216a823c76d1a753b9661288cc8afb29842be8ee49ab72b1452e89f1159a2b1c14987210d26356a7b4cac9158a2adc5668f6914e541161908f18986330c43a6478b8f162a2281cc4790c7220c4905913f1eed40d6030805f0d1940be7a48a52a057017c0d88b3c88d70a4c6bb42298ce211c4905924f0c7244fc2358555021a08a241dc66f1076409e2f280d30bc13b8e5a6876d15ee33a48054d9988a640841e2900b0b2e366423b86c90eba19cc771502188a6050c7fc900aa02f005c7554ffd969a1db457b8fd31ffa3d6a771cb631dc6190a808c45302863fe47ad500f93ae2d343b68af719d225e2801c611013537e650a8b4d0eda2bdc7188ce98b320f143b043e38dc233a41f1422b8ece37e411583809ffb16643b045098a12327a6b4cd690e7d114e16484529ff30b1c3edc0810b323a543ed4fd387860f147ad4e9588f20ada229c6cb044e114c58ec4790c850d262cb814308ee1b2458e855504020aac1a4863e91e3080415546a58ee61a9474a48d5a1122a4c56188f115da37942ad88d48da31b4454c4fd1a3e228d23c5c78b15253f3e391872715d93f2e8f78a5c98eb06bc15e8209841a082413a81dc838b071463a4fc58c92386c26748eb8c2223aa7e1c5970b323ed407fc3c701fd3e96189902e9f432aec2968a769f3314c44bc4f7f919e107a7b7c3bd1edd3db61de80fe9e2f004c00b8f1681ff1db407f4f218d262f02437c013002e00544374f1f92f23dd44ea4f17802a22e2382c6171765025e37f80970e093c3e3088d109e17233c4924361851a0d82784c74921e936763238d9c9de30b249374ee98b2a450239ec73d187502461c280909d6b19dc8df43ef88960fba18fc31f208d1ca636e87288f4332ac3d049a7a0aa269a750c2f920690bb617684fc86c31c8c1b045c5871217126cec7251b3935560148d549cef2cac78f478d8bd21e3269ac7231a6937b68449124830337b40c04e5f878a45e2689c5c7216530b63938c2c997b32ac68949498e4232f20a9c4c51291038e0a980e2966b005c59a473d8e7a3ff2048c05f01212186166886091b3005c46c4e598e4239da197c597065d38be27d924a9c4f00748244de18b7a416a6d9c01d1f7d365e2c98fc49ae715bc003435f80be0d7a394c5e90e51060e2e08182879b0f347734c078e46301a6a6c15d202d1e8612d8f0a8963128c7e941d583aa1e8223fc47f0961264e23f89929a7f1d2487b414b829644b268cc40f1cb132ae12d8caa99fb022c04683e299ef19bc2f04cdd8b0a0aa21c4c6670711330604e922a997348ec5388a53140a1fec4e34c9b94e2294c5028921138d320633785df114a17825fbcbf71495315e33782130bc131365628a89185f2ae45698ad1178229d2616c3a3124a3a848b04c279346296a606ca5b14c22f045294bf794c6139e1d184e697cb277450d87fb14d12f063238ed284a715c42b98b3b179e1d0412987078e0e365c0664bb38ee61c5233fc67f14112d665de8c251e1d2c3628886670bc202ac0c4886a922324445494af58bbe) (q (ReplayFast.packedGroup 6 0x22644618c8b19a227d233dc3c50786405a316c5bd0c59142656b8acd15ca299c50c850913f518e6508926715a1176638f8751183236022ddc32d0e31143638f8f1c899b29145238a51149605d4527449da0162bc4437443f8446216c32043f3808a08321f5c2090bbe125c03243d38e3e1bea1adc6d115350d267e58a5e84b305041ee42098bc609642ef41db946e3f44516416ba19e356c56440ed920a00442c9816b11be03b43b681339ebe1c52076c0ed120a00442c9816b0266076c1a482091e41076e48280110b2605ac099833101da0f441e184531ad6433c69081db0d22313428784390bda21f464a82bb174e2264866872d09663394548433181062d0c7fc8f92841324140088593058205aa0edcf69150d04ce2c9876716521d8467484370a1d03b648280110b2605ac11582c716a6080407681330412076c3ed83d084132414008859302d608ac5a98201087d076e0a18347176d04ce1158453087d03b648280110b2605ac16086151e6a1fca008c13300220824076801103b619ec3ba8e2518f62e8a0edc13301da05ac2c1801122aa22e4008915501da04cc0ed833081db004409980ed04131de46b38e251a0225b2076c0ed041200445df890502660f4c5e140ed841200445df81e701da400a120ca11143628647ce8a0e81db0044482813302d616542c88bbf04122cd412090e705421e440f3878b0b060fac165801d031a062422882030a2603b41ad8dc10ab613341f990f10c8a127439744cd9b820d3c8fe849d917a2e3c4ac8a2b15b216ec57343eb803602ac65b4209826600441048d6711d618444964209920a0044099816b0b2a1644104892b063a0af415f83eb18e21bac42d85d9070a0b8409b91dd08f201f44db43eb802204cc1048a8112550a9605c82d4848300445df8905026605ac2ca8591062209041f587791c4a127415283b720b912761b48f991e2d0fae16282c324a60f4e23c903911e2074c1a5c06100be1a3a120c01106222414099816b0b2a164415c82c5058609041e98c7107d601f41db847911ea14341a543d3939600421a5c2f304f60a0c32142418022076e18888ca82ff32c46854133858224140088133093a05fc31c858311721de47128595122e0b240708a35058e076c4548edb07620a941e982870696376412084a31a4d0d2e1a585531c26144a1e9c3b10d2209fc266834f07a60d32266d089223213343a6491780220b0424e817f0c72160c45c88c78ef234ba45cd0891db242e48f94851922e258c4d48b328e7b243c4ad89a1166518e60088639093a24141608b53040205fc16482c70ef2389443588c707660ec44d74639893a24145a9820102fe04cc33d843f84520b1c15d81b30bc231c459c422989461a320bfc49d002224141148779087e05fc16482c71c4a214445c443f85920b1c482873d0cd6143c6b6803e8453127411489050f1618e42c185910b2a0b1c21f4639845212741638cbc845312740088905058e393c11482c90e7a16442ca8639076226da31cc905093a0b1c727822905921cf42ca859100220dd44db822700fa0d3423c85450c7126de00b8e528e7b24144db8b52893b0b0448280110eea389409986f507660b2407083b1093a10e490b8516893b004409986f5073a2efc857801116ce04cc37a839d15e619148aa8bbf211e0cf464b8c4d1f2e429c53b41338576004439e83270266359c24e88cb0cf5127648280111ace16542c885830e7a12741638209087f079c59a82270592494c23c8b2b0c861914348843f15b22b5c6d08cb2887f33942ad8cb315ce2b3c2da843e99cb2b345728a7d0b6a3b4a104ca3d002104ce4828011064e1cf45a98209147a19ec3bc82ad0c2e04ca51ec3271195231e7c680830102042c03d82b7045a12546114209920a004439e82c1064e2d4c10082c7118e28f40228cbd0c2e082265ec9051eee2d4c4788831209128f648282c700221cf426c877905922d4c11489b78b02041c2aa851108f200ea463c905058e004439e8327165a232c2888f7701aa00ec5a988f110611cf6193877515e60ddc7a98e25167632f4153905a8deb1dd439e8f5284a70a8c0e5820a80232bbc15c8905002205ac2c88583147a1bd44db8773118e3394129861712d133963a1873f1a862f3c095855316db33ac23e49b7936e25a4596c6171e6926de48886191a7e28a46f388cf174e41b45d448c7920a00440b585950b2228f43b98bb31dee185c59d854306be0faa37aca3d21d60044482804719c913a618a88ca899b306463c417f88f23b6c35b8b2c80230aec88c801105822e8a036d00300da273a008c2c1143e288c1608a29147a1a9400882c1146a42242ad84cd0b0605fc4678ba7210113368798a3d0d4a004448282c1146a42240238b530a1e14441008e1301b215540838d7902e6019407d84a3093e0bd483486110bbd00468798a3d099a0b0451189051c9e43d41608a29118e268c6dc907d1d4e14c41b3801113a62db44e344cd947a43d44828e4f21e6011c1608a3520a216442ca8a29099a0bd44db8a22899b1c6c38c84e90dea13324dbc9b70e3e41a62ad8a2b13c227fc8408cbf83360d9c65f5051920a2d4c28785110402384c06c90510aaa041c83450f58ee635a283bc64d1425307e60f8a9098f31ccc6c08c790c9a41da879d0f3147a185c79a8ba28413) (ReplayFast.packedGroup 6 0x10ac818420796461d842c980192122262c37882bb058e1e3403e8af50d0e44c410380d32061081e59190cf1a42011438b820705ea06440178fd500be0d3401685450a0610542e9887110f22dc44048837176b0d9c1674af58c2a10ac1048af48de32c8c0228c4d219e1a1c5da832118fe080c06981ab05ba1bc2626c61518ea3ffc165498b807e0aec163898b00fa391421585490a86140c714834c807f424485e803f146228bc32483e30b7a34d44f94bb58b2642f4848801922ce2fca591c56d1c221d0c4298e290a052b463b0859300320b2475682bf058a029c0568ad10aae447484891671ea12b4691a85028f1b1e3450848df8e2a31c428044b790fe2c8c7258c6f13cd00fe85e9091146228bc32483e306ae36e401f43e394be296c8178a56807f28bc324803f13a627cc55c8a5f0526059c1f1403f945e28a41c588991a82288200cc76f003200fc239c59717bd00fe3b780191cd23134405803e853321cc26b8298803331343b7847300320b1c25b80150b2e1d742628f82896f1dbc6268473096e0b1c75682bd003232cc40583bd0ebe09e446f8e05005912de7b780150b2e3dc2239c76f189a11cc05684b705923ab40538cb311bf1c542808c7111771a1c06944b79ede004c2cb8bb488e7313425b859700fe11cc46f8f82896f3134405876f096e2b447b7880b12f2005c72388bb174b14a443744b7989a1dbc25b83bb0622164c3af8dbf23212b4656883271a092b466598c4d10161dbc4c283bd00fa1d843af85930d22115465a8ba50596414c4c5842b1cf5262e848898b2262433c56889ef13e627d44f38f4913d52b46568878d193e13cc8384ad194ea2b4455c8a11196f135c27c84f30dbd32d630d8e4518e2150c27e4cb3989a202c3b78af71eda00fe00a8017002621bc4bc803f231a31ee29488ba98c30eec1888e1e989b1dbc2cc8e6e98871b1c7474c0d8d8a31825e0c44f122d10be5b28e7b0366018c2174b639472292c4f18a49149e40f45004b359152104448b4aa38c1e3fd20dcc0ed0372034a47ac4791f052366363864291ab15542a5812d11f50ebe07681f9075e16641e28ce911be35d43b382c702160f142cc80810576153c63d820121890ebe0fc80ed075e182c3b68b4d15ee1ae47ee43af83f20ebc3c8c59312091bd653e86a599be2b02252c01d002a113c3678df6875f07e407683ef05920ebc16380ed0c0e0b2407681f907de129400b83691eb23c5c26f886f003e1a44361889309b716dc5e044a583f203b4366807f162a2ca47bb43ef87863eaa1d7c3af002a03b40fc86cd0bf6113448243af83f203b401e821d16ce3eac00b421d8d9a11242fd41f981da07e4681821c8737310c00a421d91d60fbc10e422d8e3e32d43a6421d845a03b410e839b16c600521cdc0ed11d607e41168bbf0736181c10e83af06d23d6478b901d1ed6005c009886f0d22156c46c871f1546007a1d7c21d0c1e32cc939439b883a245c67285a6845b07e447580ed045a1bd41d783b122e212fc16384c722521072116c2c701da08b4303868701a607e44758ef100362c5400b839b2052169a1cdc3b11cfe104c2a4846f184508b616380ed11d610741648cce83f30b1c07688eb03f2182c20e822d0d623a941f78cbd1fb908b607681f90c160aec35288eb094a0204164803d09b610443148201073608b448144db81da23ac0fc84a50102042c0ae859505821a9430582bb211210742c185fb0bfe2cd434881d70aa63ac462688d51862233c5d38c0c894b182c5af860b083a006c667441d898e132c2fd41f9858e1074475879103f20fbe2ca890483f323ac0fc8d69094a169a0fcc0ed11d60b24667926b22e2169c81483ef1cfe07e426d834d167623d41c041f981da0b242a2854903f2104c0dcc4a1037123d62378552883b0b1c07682bb0f222a6c3078607083a087465b82c900f611e431488f10c76034c2fb88f4996f004c00b8cb699cb112c8d4421d8d8e089c3218479043932de7ad8e311eb240747b58c99003e1a4438f88d918dd107647580ed1536181c30782bb0b060b044ff8a35211232dc88d910b219e2c6452a8a69083a378a667c5a72052245a65ec6c7044e190c1648479007d09d613c82750bf932de46188bd10ea2e3c6f18a9315ce2b84633cacf06aa29fa13dc27b04fe17f23c8c8eb01da021493984c7099617ec3078790985f30bc566441da19e233c6338ba7083a312c52949b7936e2a32659c2c103ad325e111866d0c7931f653c869514ed15662ac8ace8ed304343b48b4098f70e6c2a748d595c22b3c2db88d4989b182c2f185df03e61bb438b4b6388ee1b145b14c27898a130463e47698ed2333a606ca1f146a41cc8404b67922e2f7421b85fc96bf0b2401e44358e4a10d2315d259214510d6315843519e900f601e803f0bfd2cd6352820101da182c2ff85fb0d7a3d8c116810b05760e6c1a648eb81da23ac4824b1588922c5237ac6f50eea2ec2599c7751ea52bc6226850e91730b1c45c4a9b8efe1c52141c5ff0bf60a0c36b49cb8c1e07342ff49b78d2a2a2a48cc919158526be6138a54925b295452e8a610b6e3032495ca23145228845178a2b0b6e3b4a48bc5ff1ec617ea375c60f089e2d7c37548eb858e0b2445cd0290a1d22a626284c10bf51e461608ec68f1717f426485fe8dd7113c01e85fe8da3))) (q (ReplayFast.packedGroup 6 0x10ac27f8557192223144648cdb0f3e15f413f85bd058a21a22f3c36711961c6c63885c505f212de17b89bc867701640d6820d04aa179a13fd2490c9209fc55c8a7509ae0cea13fc36704fe1a4c4f784b713d5171627e85010aae02bc82a449b858200aa22ac02b001e0c5c38d8c7109fa140405f82c1037a165c2cc87590a8611541cb8e45058601f20b5c00f0eda00ac3b3868702d60c5c38d80d309fa140405f849b058206f224dc5970b321d642a18455072e0b0c209807c82d700ac160800f005600643b3876d007e17143c6816b062a126c31cc5970b321d641cb81cb05e60b146df416b86ce433c0b5869b0c72318c4ea89f505f2347a34dc8c3118a1f8466d89f713de279c4f98d4113e9171615c802a8537165c2cc80168057003c3b6876700320a6c0158a6715821a6c2e285930a1e10e45728ad715be1a4c53e87f309ae329464a88990dbe23948678f3d13f51a6e22982c70de21d6c7b545c5801e1d9c849802b853600ac2c98511001e1d9c3b683310d36143c21c80190fe62d4c70983a10592155c2e282c71e7a391c2158e5f0a0235ac05786910f4e298c52d8a531f9229823d3ca2d13fe0d9c7c382d120aa201c3848cfa8d37114c3ad874a8b8b433c2e28a5f14c6296c5298a6109ae1c8434984ce8b8b28c45168a29144227fc51784d706ce1712275c40d233900ae14d802b058e1a6c2298d990de21d6c275469b8d36317219dcad31a1227ca13fc721067505ae885816a80570a6c007876d003200ac01f90110eb21d5c0fe8fd280570a6c007876d0032375413f8453058e1bc4097802b1baa0e842a4800f0eda28c2015c32b1d8600ac3adc5970d9207f2015c013002e00aa097c173025e3f5a378c0830fb509fe13f8a2c80a7014c6ca46d58fb6405a360c8df15711a6e007876d04fd1716390869310fd09fe5148a2104fe28922a4ca29144227fc51589e109ae195c3f08f4685370a6c2d9838a893b2cfc7ed850a879714a453843c79be63d8c83a429b8b260e2a143c21f05360a1a1d0cebb01920c8c416832315fe034c38d42e38a42289213fca3107aa3d245174133918a288466d84d71a12278201fca6314c2192413f400f803200fc099800f078e3ab42e282e31eea42fc18a8717037a165c2cc8f6b1eba004c00b900b1f6a005426f801f05720e821e3c03f058e114c674800f11f20f1c3ae86c9002625e4437801707a231ea1e3c5930b2e1272171c2e30d350bb632b887e85c7171400788f9007e165c2cc82e30ebe1b2c24e42e38032003c47c859901263ab41718393008a00fc3ad83cb05da09f413b893d0c7a190c626885b0a92029c09d42ed807e1d6c00c85990796171413e82e31d5a1c6449c82f50c7e191413c84fd0a02155c057909305da28e479f8a0285db0bb446188051dc227fa171cf2b001f00fc1e38f75001e33a41e08143202d003e01f83c71eea38b400c8ead0b8a003c3b081431035003e15c8f75001e06f41718716801f0f241ce85970eb63ed47b58f5b06d238c44bc87d5001e20921e3c03f078e33a422986c10ec2050c2c983692042148443746c1807e0f1c360875d0d9219ea360c5970cf50f1e01f83c70e2a06f4099803f0eb61c5430d8c71199a13f22e2c59316061d721e3c7610ebe050c2cc86cb130904ce661803f182e16640998af7078e2d3477184eb90de0f8e2908368878f00fc359875f073a305c2cc8af707f2188c00c85c507c60f1c15c8e2d1f863c7c7b58f5b06d2326426f8fa305f23c040cd87a7104d0f8e01f8c170b321714359875f15ee0064360827d04ee13ac3368fdb068f09e427e42ed97e636545004279832e190a01fc03f0b2e1d843ae84c50aaa0d1c13c427f94c60f8c5304279807e165c34d403f807e09e436a875d0ebe166400b8013002a0da4449801f0cf600647ad839d1d5a0f2c7da8f6b1c5a0ae41ab864912f23e8c6d28c251df109e601f80190dba0fe4099827f11f2305468887190c220bd413c8ce91ffa37e41648f5d002e00547b58c9909be0d9c449864d1a3d09e6099827f1a22184460a88f91c5a0fe401f8019223a1b0406282ed146a1a442cc855704f23d6c8708e3084ff00fc13f86f10ec2206e2cc849c8de30f2424e427f8dba00fc13f8ce91dc62e94807427f807e0064360827f208e206c1e5875b02aa33ac7c5427f803200fc360827f0c221c5c19686f110371d842cc89848de30f2c3ad881a84ff006401f86c10d220fe46908a35130a16643b091890dee155c13f81808d832d543af8599079500fe01f80ff0d823bbc1c5ca2514421484514427f91860e2c51642799a4220141c58207a196291a01fc0810032081c3ae875f1dde0f0c1e38bdd1d5a447401f8719182a09e417a89ff015e38bc51a84fd0aae41548509222807f09dc1e383c3106e006475686f104fe00fa4c5c9d311bf14ec53a4837814e09e213fca31145e1a4c516420780321a4414287610b26081c13f850990a6051a13fc279017e1c6405782f51c5a305438a88f908aa186c63884fd0a86391403e82c7031244744ff85e516c628d43228f3e84f31c54754850111be22ea103c01901021a441428f6304f209fc5688b230ec2164c6df8455040e0b0416182b905e6447403e839305ea0c545b185d3219e1a1c28481b717e61e34850825d11863cfc0b58fdb10ea02bc6328d128ba7) (q (ReplayFast.packedGroup 6 0x2d04085824d10d60bbc00a86cd1a2918e66ba86f70bcf1b0c3ae8d75001e3f6c2b68c8909621e0c1df8f588bb722a468e85df206a0faa2ccc0830b89165e584807a87db003c2588765218613ac76383ed19e6420c3014549803a062480984970bc915162eb80d28a83152c04280811a3a3bd2275c08302aa0f247c58555003a104440e44b18d9e3eac3ae83bd0f050cee37b8764849f47b4521412785760b1c007842b002e33a41e2810b0f06049c611824f0bc90bbe163803885cb0dbc2b342db88560b1c5af42b59152152a14dc2c70bbe082425885db16bd0a1e0b68cee84ff0334380426595ba2b2c3268ae88397073482140f9801e434a02ac5411269006682b84fc801f003c00c80550b261444287844d08963d943b3876d01f203fc3618d7517860f3c1778bdd16ce3eb43038a351462152450f40ff87ca11f47c580611ef903e600785930a1e112c22682c701f21da47234055801e006407f80550d8603e411585970b32072c7ac91371cfe392413c422b8d8635d424d83cd089e24a42fd90c1050244a20e5c05501f2003c36185970b3224f42528f590a0647740538c8281f3003c36182c708a60b243ad895505363a5202ac0ff001e006407c80550c0e072c115842b04ca126c7c59137178202b42ff80810dd63b1a132c5970b322f02115c2090bc63f6c16c81890a06029c16541cb801e181c163822b05760b2401e842b0412178c2ef8e7b1fb607cc79e850316de40d40164055801e34dc13f805501f203fc00781cb04ca13ac8ce801b003a36cc19082ca84ff003c69b8055032e03e400781cb04ca0fbc8ce821d056d099607c80550396003c2cb8599226e245a0e5c71301a6214c3434055801e34dc02a80f901fe003c00c814709fa14043438fdb03960e8419580bf07260b2c0c7818904ba0ad404280810949072e280805501f203fc00780190396126c16d90311e36006c7c541cb89fa155c0a3805501f203fc00780190b2e16640e5860f06421c5481887550036004c22781cd0c01072e51890cf0395015600780550eda2bdc30586b919d2099202ac00f058e03e417a80ff00320b941f7814709fa433c2ab827f07420cac19d81d70e2601545728a67158229f44fd8adf159a28648c284d71a1216dc743889680ab0154531828714b901565188ba100a909fe00c80f901fe09fc2a2405380a628322e9c16507b9151615d832c85cb003c16380f905ea03fc00c814709fa14048678557015e0b941d0832b017e15142f38d4d0ba6229a2f3cb4b0ebe2174458886c8ba7165c6a68fd300a621b22a2c5450aae006486785990b2e03e417a800f0e261d643aa8fdd04f60d341a785d3219a1cd476045d39186201416890da85cb140400c82e504ff0c8413f42e585b60cb2132cd331fb903e60078b4701f2003c13287190e361d9c45d40f9801e099417280f90c0e08242ef87171fb61d9c281868d092e47722e2c76502aa3e2c2aa857d882217ea07cc00f04ca03e22b1c0810eca05547c58555003a1044894449b8d9a2082132c76d1c6503e600c800f01f2227417280ff028e13f486785571462072e37a8265030228a44628cdb03960a4c6358a2085cb003c5a380f905c90e7e35c8b5481f303fc007801901f222746d48599008e3baa19dc00f07de00642398ce90ec21d7487d876909be005c7ad8c991c621a44449903b003d0b9615d827f859240c2029c36700a503e607f800f0bd200641d08407113a1c6c0a384fd219e011c2ab827f01f21d943488c2f146201544cd828794c2280c4f285b70e42269202ac6d110ea015444b8ba71b2a443a13fc12f1d8503fe00782c304fe1b0c16282c112aa11e46f788e11eea03fc7ed876712e2382213fc00f05860a1c18b830b04fe181c16285d3007909fe143800f04fe065c16082e50b2e44dc19d856b23c10cee218829b0d9e3c92172c19709d6467446a90330ec20b9438985fe84ff0c2c18b827e850f003c1618287008a0e7c30382b9058a00f438b842b1cf618e419d439f801e0b041cf8e2f080e1c6c75488ba873f0e7c143c00f168e0a1a015c02b1f05015639686df0dc2158c88284f900aa27ba22ac1cf20110e7e16282b920610a1e00780191c5a0e84203889d0e361d9c867868701a613f42808557015e0b041438a6713f62b7c5668a4f143216dc627428784ca072c14390da872f435c504428785ee0a1a0e5d01f13dd00ae1268c271c05003e007859300560b042d9416b8336050e1a888e8807f25944f2400f801e1d9c849802b058600fc15c8455058a174c450403f805600fc0078143039605ac3aa8939127a4782176ca0d137e14ec50242879e7e36545228ddf13c505ae007876700560c2c18a876d05ea05ac0a18019093a0a1c20a919d032e006c4b88ee70aaa23d4348855701fa324c1cf83971472296c7258a5d0e464284176439f94023ecc8d08a0e872f08cc311836723fa230c45e8875100a204c1678f890e46432c8b091e7073e083c0bc82371cee1fc432287d718de3dec0d04287805609fe1629030839700fc0b5802b001e050c3b6871b0c3618e40de416b801e00ac0a1876d062e1c6c30d81bd0b2e16643ac875512720e5c8f081cb050e3f6a0a1c3c108a60b1c0a186d4807f00ac15c802b02d6003c3b3849b223a11543b68019007e1e341b382c30bce0bd418a85c51c5e) (ReplayFast.packedGroup 6 0x181c2ed84bb0a9615541008229020628fc032410f801e0ebc07684730ede126a015c00f0b2603b425d802b0732043c299800f0b2603b425d802b021e1ae4348827c86d3183c63f427d86d228c2087c7650792020c00780ed0ac61712015c00f0b260ebc07680ff04fa043c3b78757073200ac7ac410f8b26003c1d780ed01fe12ec5ef8017002a004c7c58f830026043c23e427d8b26003c07680ff09761d843b2876d0d221b341fd4155801e164c07684bb0ece2ca43b086c304fa05541ccc00f120909f6236800f0b2603b425d8b290d861a443b38bdf19da03fc009839904f911b6007859301da12ec59487670bee1c52015c083089a00ac2368d9684ef18142fd415994be29d447289f282ab05640aa8277171114ce8028b8906c30b0c1629028851b0a3429983608b67062c0eb45999aea1b0c1e48f588b17040419c4549839e410a26fc549149112962c58a6087f7004c13e43d183921e2a1b4d09912550a065428b17156d09f678b8369002e005443784df1126136c00f40ff8976003c2c980ed075e3eac367827d16aa2ca425280ff07a243c4321860711e2125c34785110a9e017c7be40ff8b2612ec252800f01da020436783af1f560a041fd808501fd129625d8081001e164c07686cf075e3eac14083fb010a12942278928894b0214007859301da1b3c25d8fab050202041d783fb1f16020404284a5015a01f22c9c00f0b96003c158458b94a60d5452e454994760d545224541967a06b403243fb8036180c2088f828733181c48b43838c1e310a098c3f507f60dd41c1825b02620e62275c55b1ea112ee0078790896313cc635424d8e86093439f441997ee2a121e8c081010a2d9c6ba40f3825e03ca13bc2770aa90f364bf835312f50ef65648ab713a227c488288cd14b90e2652189c318b628e201cc0a700710d0e15f803c85372b7c5728cd515ad09fe7178ea884ef13042088f8a821f0184237807b021d092643a86a6824f2b9450a835d149503e6317863081d7100c5b48992819b2b7c2db8acc8063350c3a2400f853603ac093800f077a1acc01884b101f2033413b86670712026c8158d8f0bc218f46198b3f1a46061a066c0830a8215bc7ed856b18721064066870104922cac15f807a84ef0ef42588127001e00c407586b3053609fc2b78fdb18720d0c13b90d28687106404284771bdd03e61de84b1024e003c01880eb0d660a6c27580f91ad60f341a1845104ee05645c443438d662c7c23b856f1fb6365c61c84bb068509de075829b0d6635ac093827707a11506773854b0a9e11c40818c3923b513ae3338389188a178431e8701030e0a8c460427f9dce467477a4277879a09dc8ce86f70ade15ac61c827e896303ac14d86b3192e26ea1dec29b024e0ef42d980f888a72a5c5f68ab6877b03ac1de8127001e114c3648ff90e96005c9144453801e03ac14d89bb1a2a15b433b9270877b003c8698127053603ac22981bd0d9602040078eef1ad60ef43c1856d1fc63b9c8ce842d1f8e33da1f7c76b1c2d0fb69188338868718fc124870081d703e414d81270b66003c1a1829b024e03e407585b28663135c7a140eb857603e414d812701d616ca14ec2a71b2103ae1f7800f07da03e47ed829b024e0ed41b984b11ad60cc46dd850f0a223abc264840d07a20a7428080eb213d0fbe07c829b024e16cc00783ed0ada03e47ed85570536049c27580310582150457c854916a22f141f74549858e0b24435842b04110fbe3908d0f07de29722a0c3ed0ada43ba275c00f0f060cc4765876089630ed43b8876087df1ccc3978c5520ee442a0d3c1a70bc10fb6093829b16a603e2197c3df00ca1d1412b85e0856b0324170429b801e4762126cd4f0b1507f642a8742824f03e42c981271aea07f41e6824d05361814586429b81f2049c126832f0b2635d40fe83cd0d86467414d856f187243c46968f5885371bdc6ba424d81f2049c0fe8593049a179c6ba8b1f0a9e1bdc0aa854516cd093609380f90b2635d40fe83cd233a18e20fec6c30b260fbc0fe8b431eb1049e07c8593056a049c35c86051ad6200c2cc8b66824f0ad407c859307da1b343678127049a15b414d85db07cb0f94288429b81f20fb42c9868c849b152c2a791eb0a9202b477a90291fbd049e2c982c705920aec814886b0a2e10ac15b846f002e036414d80590c1209342b6812687db0ad407c8593001e35ac77784eb0a8215bc2b5856d07da12c43c18609208607241df900d0bf515066b585930a96153c2a086f702aa3d642a288a889d7164c0078d150ada093215ac0f90b260ad435c8d6b0d3602042cc860d09d51a6e07c869b056a1ae4368856b1dde1dc436a802b8b260214226849b203600aa36acd6b17ba15bc2c98603089633cc7c546d1856a1a6c07c86b91ad6164c2a581970ded1a6e15a80f90d72164c1f78b430d350cee5668a19121a27ea084c1091f150ad615a80f90676164c366850f089603fe07f851086770ad407c833b0b262bc42c98599001e3d64258856d0a810ad607c833b0b260ad4366876911710ad62c983ef001e2d0c68a8fdd0ada0ad219dc0f90b260cec346856d001e03e42c984b11ad63bbc3c183bf0d372bc47ac468d8bee143a317c7090c5d0cee07c85930a96153c0cb824d067617dc7ef91148677164c19d424d8b26153c2a5800f07de)))) (q (q (ReplayFast.packedGroup 6 0x14944e644318c1630f45e142b3881a24020e2c557038a0acc3b98fe8838b155c007876d038a179a1e7c00f154d0f2e5d682b387960acc3058c131e262732159c3cb0c162ddc60983af079e0aca1e8c60b209a3a92159ca23134636e415943cf879641b41e5860b1826307a1e5c60b182601b60368a8485d30ba450e42f19bfe28d2176cde515d909de5548ab30c9a2ab212ec2bd0c163004176825d08960bb412e840d19b20f3c30585df0dda3ea40eb87730eda0f445bb840705ea0c8c2d183cb11d628a48488a230ab60aca12ec60b04ee097417843d185da182c815864b085636a403243cf85da182c3ee8c7f0e2e0bc4206881687972a5453783438a522732178c8ff04ed0bb63058342856728a450f8a37146a27045ac8a1c84bb34ec37687f884630f2c54b41fb9e7e488c4cf40f181e2160c0ee8ba90aae167c51341dd83ba2322078c71f01e202bc27f85570a65059e0b384ff0a02127c218801b081a381c07081ab82b6143a0b3c087146a059c40288c3010e1c6c17a832703f6373438d832703be0bb451581ab0e3e10046258c5511de260c4e08a290cc215845978ea082cf1c6c1938167138a296c38d83270fa1059e043871b05ea02bc176816705a107ee4ff80af104e2014168816703572714529853b14b5059e1b386f481e303c4413880513fe287c7408a1c81e334fc6f388d1100a059c8cb80f082cf27fc168836706ba28e2043c6770ece021c79a8b9702ce06ac0fd85750ada08c420e85a502b6144c22584310a02029c81842318a1e144422580ab086240c20fdc1ab010e3cd438d8315172e13f427f81fb081a10c403080a70059080e6f181dd11ad07ee289850f02b618e20d5c0871e6a19dc3b3871b062a059c0228b970eea1c140d5842d085607ec27f82030a22144c2638231035a069403280c11c8d08c62158cf70bc23ac41ef86850d1a03042d28e471ffe02041594203a4263f040d283d10392020467b86d72085059e043871b062a3cd433b8167035619640fd84ff0c7e3f020fdcd450e6e221a0eec79f01b906ae043867709fa351439b908c82cf021c79a8b970cb61c6a06eca2913fe270450f89211439021e33b87750ece1c1430a87130c1e021c18f80dd01b63a145838659098e36a40a388650b4a329c1e781fb05e503763ba80dd1a8a13f427f80c7017e019425084271c8e0b1c01840dd8ece059c289850f01aa03642c180dd03560cf484288d319b628845188a29213231b20d5cae715862b3c53f81ab15b1037602f8b210c66017c59085a509863ad406e41ab8b6a135c57087290c8e1b7c44c8875192a375c22c85ec82cf018c2a68147144d037667591e31c8d021e30786770c2a1dd43b3870501ba13f405181470aae351439d873705760af40d582b9010e14442898583098e372421c8e130b4a18ec0408d210462447c12e828903ba080c5738a6915862b3c53f8ae102ce135c323886284070cf417841dd93ba274c4e889d713860ba4673408781ba13f46a2860f014619dc38981ab0572011415e82bb028e36a430a87750ece1c1426e808102b6077428782030872021c6908a37067a0e6466b88d1192a17b455542f19bce234464a85ed0d81037630786150cb2194415c860f0cb2185432880dd05e2143c2a680610aea10ca178c615032e1a3430786590ca2037c20a86770e261dd43b387050b0637242d2808505e213fc2ba873708622c2c160911f1b9a1a9c34789d113ae138c4ea468f8c42235c3cf868f19361a6c4908aa68d4f298452e84e314c51a6e29d8a0c8d1f290c29d8a3a85e30374022802d00c2017c21882b3003a00bc17882028d1b3aa42b68ec88cef1c5438c88f90c2a183c190865b862a028c32886598dca1442328c6390c7f020c0ad8c030a1d18e67e080e109fe006c2ba84308147140481880a30036144483285128c6b1de471246318cb2196a21ec59315690bbe16482ee887710ec21e8b128c5f32ac7f845f78c1e1c5a2d3c8a908f916860ad857a886f2f9c58283b9086d15ee2d0800f0b4d0a86251857a81cb003c072420b839a0a8410545e79ef22aca1adc35b154912261808f4c85cb21cc3288ba70b6e343c631848905c9171606583231fb203ea2c9c5930b3322740764593862a28da2b1c66f1902158c26485f70db2384c90545638c7618f42088e1322de18242f2904d118114ce6f38c191751134e0768a408977003c520449b943a3be44ff4473831a1e2c2fe86c70c6a18a400a446d949a3cfc50b43fb8a1e144c2cd859d015600ec3a586cb1b5d0e7e36486c308a106a642d85e5036206a47db849500c90e662b68a4084fb38846ee422b801e03942a284fd01d908a621591a6843b14e453c41fd83fa13f2100ca910c0e433c0668acd09a629f20f1c66d1a8e1bfa0aac1b10bc1043e0d68b3c81ff010c14a87ff109100ae4618c951949003e00784bb01fe164c07683af005635d4361875d0ede055408785991f0a14440f141558b2612ec00780ed00561b0c3ae876f1aea0e7c0aa83af01fe08047c28511001e164c07f84bb01da00ac0aa839f03c608062cc84771b26307460641e3801e164c25d80ed00561b0c3ae876f075e08aa015c4bb0b26003c076839f02aa0ebc01586070bb6152c2aa82010ddd043e00780ed0c0e08743c5810f16ca0b140f14201801e164c07681550056) (q (ReplayFast.packedGroup 6 0x13f4754841520ae02bc083882d0ba2021c89590ac8ba31fe43848853158e27d40cd85d105ee3a42429c7f90e4a27f45738acf05ee191c0cd8e91116920b621683df1fc9207e530872514d11fe65098725143512c61498647096213e23cec8a70d530b04513467b8ece3d4c61d83b509460dd22b1cfe11a8a1a1474c44dd85ee32fc58d43498692299a25fc8250f3112de25f89c5096e26fa25fc4bf05fa0be44f244bf94060c0c4ef42d98006270a150d0031509093655b8abb0c8e2af20f9c24d054221520b4c76f16f9054e29d89cc80db400c03640e189ba29aa01cc1f3068619bc01c860701c203b40a981690ece06a43378e13002e1aa431d41a98a1e144c0ad8dc90b4a130c31d415381c20d0c15d88530ece158c15c850f0a260afc72d40e18072181c3378343134e1d9c07084fd014636a415d81a881c3181c21586590156391c161818f01c2190431e808102a500e633781f319ee12fc222871b05b2062401c82ef1d521fe2222c66f0bbe33dc640916f0576111225fc66f0bbe33dc215840f10590f1e0768a8283e7021c0f980ed0c2a3cd425f83c7150512fe04381f301da2a9a1e3c08701da108a0f9c08703e60b241e38e2700f50f1e0f984bf010e185479a8343089617ec16085ff1396207c1e344bf8ece19ea1e3c4bf0dae020c67841f38f3a185404381f30bfe39244e58c81116107ce0f98615089a338c79a804506860f1c18a8a29010e185479a900283e7021c30a844b16ca07cc46548bb97ca2942458c3430a1e12fe82084be8ee70ae415f90291f7d13ae5338dc114aa13ac52d43f986663ab4555434391621dcc5ec877311620d0c71688cd07f22ecc30588bb1505235600689e28687235445883f90ee638b41a18a9481af004c06b83b91c3d21563a08d4310a9237e276890491ab0fe453748cd87f229bc45883f90ee614d477d48c98a422a9a45dc0a30e3222e617386589163289c1fccbb30c161dcc1fc80ec915f29641d18a409153154c2a784c316d9037606e8a36812b332c04a48a79fe62ab2450c9ff145624c44f048938ede3cb2420ca01058227fa23fc2170fea210423f43bf877e004a437c9ed001e383c436c00d0582278a435c42b0bc920de15e883690d33dcc7ba8d25002520765048a0b0b0a003c50d4169903a05a242eca5b158624945214859803a22ba42bc8a31152346242ac73f1c7a1d02429c2bb0cde0e3c5bc8859027206a20aac68502a91e763ba84d880830c0c149835707461e74020483785760afc7db840f00f510a63338e5682d319bc5bc873f0272019412b842902d120b63b288a29043239465d8924903f181c3b28c80903b19d439f8b4f093e005a1f5c60707d5206e189902c902f0074726480794a23a342748a368ff3177c2f088a311821fce68c84c50c791f6e56782c7059201ec21585df10b62ad42b7847910991e261638e7b05921ade215807a8d6b1ad435b80128d331a6461f86de882f1e2420b8b308fa318f426286408f4f1b146cf47918c7a190c24b847a8f1b0ca438d451d92e236d428e478394f229f4539817514e91d961d78aa70eca0ebc739475b8eb62a0a3b8c425154d1dae195889c8ed312547d7475b88462a9a33dcbe10cf62f843ad4765875e2a0a3adc7611fce1674009437586ea1dd47fd47598ade03b23abd08923e51d2e15c8a28878f402404083c682c7058c57441ab857e06aa39ac9dd0d2a2752382cd5f239912f625e80128ddf107448b41ab83561bba37bc029121d0ece1d980128de317f43c586d68ddf0af481485128ddb0af415f926a8dd71a5457146e5839e18343a346d98d7a1aec009441ba19e36b2096cbb708ee16442a5812d0d8a364c470841b16420aaa36ac00f155d1b460078ab08d9f477483585528d9b006c818459b8b3a166c00946cb9fb638221f1c60f00050dc630a8ca2827f19bc39f85df093e215a09dc9f5062a28ba088ca59027e27b2049c111012604ea03fc31d173101f62b681f880f701fc03e807b00250b4e3b78f6f1ee63a0c365424785a60b3c090824706e1099e15c800c802f19bc71f401585f6099a009c86f002e00540098e4707c6402a365c00f1a551b1e02f82231f991b063bb8d9a8d4f13f434dc54308251a3e80c8b1c81ab035438c468381ee30521cdc321080d035640f871a8077036406a839b0075137653f84ed197207e453742a19a9e0a821e5c40706160f2a0d5c2b9057a137481481aa81ef0c8c2e280c90a5203dc07d877511f900f6582844b0c120b14161803c885332ac09c85e5093e103c21480648cef003c5138a59155e2ab43598bf08cb7266400789b88ca3161431cca370c67003c51345a3857e0af415d8e47085606a414745339dbe302a294c5c507422bfc75d849f0afd0f3e6c28682830b39242258607135606140f9842e8303060429483cf158514a60c085291a6e372a294c407064606044ee800f1399149653484a1801e2962218c00f04ed0f4602f857e83030aec0c042b3939a071629d8a6e8303101c185871f06460bd43058b77145206041598dce8303071412e860b16ee1cbc0c086451d4a1ac475c83d0856723243cf89c10e920ba47808a1e838b3c543058b970c1634442ab81c508620aca22cd14f1ca601ec85b9146856728a420383230c1610cc27f84fd057a030c15983d11ca642dc7174433952a) (ReplayFast.packedGroup 6 0xe740de82c906e600b42f28255191a03a4288909314da350484a41fb806201f451a8c73087207ec518864902fd07ee2c185850a1e2892061c0ed0e36151427e8fdb0a0218440fd80c303620cf415c82bb0bca0af40de8a310c8a01ec2c186a71bc610e446888d3192a336c51486df0e5a31cc70d420381d6186a0fdc0ed0742003c6e641f987420e520fbcab919522b0a0facb2d208a028a0d3c90b133a2a5c2958a0d05ca21f2075c019015a00c434381a701a6003c01881e7219e01f4075816706b613f42ab872f1186231445e8c9519b62e3c0fa8ae115ce2b641988a7e83eb433c19e87830e5a31b456981dd8552163c6394167a19e34840b3833d0f0614cc44d8ad2834f00c4007815681d7003c01881e7219e3484075416795c20b7c57341578e2a1c6c0a5c3270efd04262c2875681d72b34018800f15da13b403e80eb0212426a075cae515ae44d456f84ef09c6234446788d3192a1ecc66d869901d504260188ae515ae003c576913515be13b403e85830956143c21c8bef181e21f464a87b3113203ae14d86df09ae03aa017c60f062a00ba041c9c113fe0be450f401b94521944512401981061a44056860f0e2a227418a83271d461dac018800f00fa1bd43bf86bb0db2052c00c85ff034e393200cc00f0036160c0ab81670212155c00c4167917a2e3c618883c82131cbc399822f05da3e54885401b8392042400d8555229e40c2084c10b0211020e056814b010607347d6414b913a0c54751876b0c1e003c0b34083815a183c38a889d062a0c9c0188ea30ed6003c03e86f50efe0bd42fe85fb039207dc0a58083089e069e89b86cc8297004c224807b1a7a0b24322897d0a0202bc0fd89fe8213020c00d8ceb0b2d038606c8d06815b02b41958598815b03846b3800f03f203b405680e30062244430c81dd1e05038e307831505860114017c7cf188e094401740e181c602b401890cf001e07e40a589110c323c0c46188c510ea336c20c80e109ae1b7c4db85310e69038e19385988037006c0418108819f2a8c07640ad9d4603b2030c2bd0ee500c60fa803100c22e8a018c0310572033a018c0310ae215cc59d834303ea03b400781f90c0e1a142ef81a7015a1074141840d16ad02b600780ad081a23ec14140ad8b4e01ec0568554819f07d407180cf029f003c2c940cf80c2003c0fa81f91282080c0678061001e0d0c0fa81f909aa052c0a782bf05421a5465c84db06aa2e4c7d242bf9576275454587fb1425080e0fa80cf00c226ba0a7d18f07461a54496414b94c62b9c2738a4a81c715f4067c061006215c459d8af30eea2e7412a80cf063a01843ba81f501da2ec400781f912d9033e1fe83f5029e3762030c0cf173200c459d8061068607d407682bd001e0afc376814b2306038c814869b0a1d052e303815481c707d4482406183ea0184101890480c30d0c0fa80ed001e07e43b58060819f003c0fa81f906860ca4195831706460186174800d019e4562018c03103ea03b4030831701c6227402340e380c20ae40308031062e1c6c03081f501da0b0c162807b0062080c18b800f03f206e458a90c90b42153c0a580e284070c5c076876b01b602a615c804721b9018601881f501da003c0fc876b00c2181c6098ceb16ca06242174061801e07d40fc803122c60d0c076876b04063e9c0548061144502a6174887110e62e3c44b8a2b0c8e26cc5348ac31c8627f2030c2e909be319c252841900c21a541aa80a8840707d47d040cf9492290c5258a3913c628ec34a90b3136500c60fa834301da033c018800f00361bb2054c82113e101865298a7314ee36744f3403180c20e441a181f501da003c0fc80310a9602a45518b368153160c1a181f5001e07e417480a9152622ec56140a99bc6234443a9003083100c61c8800f03ea07e403080cf00360d0c0768031202611f426184c10a9e02a428b8b370c1e18040e7834303ea003c0fc82e90cfe28dc5148585040500c624b803080c3033c0fa80ed001e07e416282bf015a154c2a788a91d6201841f5439183ea03b400781f90eea2ec45fd896c819f07d407680cf072211bc00e860703122d92237c60700f618a42a586ef083a112c2bd43918686033c1c88d4f0e8a04ac2a94391819e07d400781f903a5033e1a1800f03ea03b4315839108de033c3a281f915e61bb46a1462b819e0d0c0fa80ed0c0e183c0078af30afa30dc23786ec819f0d0c0fa80ed001e125c1c8860f0c0e1a2c6a7825b0e861c4c06787750afb0d0c0fa800f03f22cda1c8c3910afa169a22cc44b0bf50e4626286d72026020459a42df94fe3d2456c427f826a095c16f839083eb07d413f814683eb051c2b68b3303ea298452d834314c6003c534845914ae161420a9057020e20b42718a5c88b315b4599800f03ea29a453083430576021c27e84ff08b2031c41682c10c5629720fac1f50ba30b0451741f583ea0d0c235c2c1146111662b68da283eb17442b68b3305760d0c03e84fd082a415c083882d03ea0b0422c8087032e152c2c191f311a23254271909c88b318ac51541f58ada13f482b8107021604342e8800f058e42dc22c858303ea103416086450dde183c23545d1857615b40078a1b158613f482b8107105a2b3c2e889fd096229fa2e8c087215901f63ce800f2112447c03e8b33103e0aec59383af0686))) (q (q (ReplayFast.packedGroup 6 0x2904387803102c615b41c9cdab07d50e2e6ef8b1885cf0b9c453437f8e4e290c7068d3f0e4e1d2488f856d0e1e14f48f08ea9138611c40638b210a7d0b662c382d886c31ab41b04375931e496a1b9c69f06c30e943a742e7801e447a16cc4bb14a1016e02d85cf0b9a065420b42cb82b64062100c07d04010b168558c788513003c418420384060392112c375166508461cd83ca8263332475540bf977e00c203dc0bf00f50436086807a814f029c03d4099813201ea05cc9d7138a26f42b489c280e719bc0088ab280a701cc008866f156613a4337801102de179c03986151e6a04c4333864501720b4c10880830846014a108c01102de2a0a05cc5e71f761cbc4628cdb01722ad20b7c0730c2a04c400886710cce05bc79a80a309d210ac32c80c311ee0fea0b7c0731e7a00445538011086504ce3ed83728157282c0018a4081271d3464e903680e702ac333866f10b6024c099877f00e502ae42d80ab02660c446d485d70e3504ce33780111566199c099866f0022024c322816e831b007c4eb416f9f76179c39788c519b602e65578aab01722a9a099c01101262ad205cc55d14dd02ae0088a268127024c3378011015604c43338645031a0b4c52c806d003e179c5598aa7026605ba029ca0d139e296c05c8052831b02ac482416f9b2a282a0b4c76f1ede1d743b086c9077d03465fe8c6a812702ac482886902d219bc00880ab0af204c442d82c105860e4c162807b02de39ec38980a901a2024c04083c901be387a0b7c5d7081a1c6c1738512815702ac42d82c31b520b1435b40ab8022216c338838b1b52196421580ab1c8e0fec0c78faf073e190a098c01101830ae451340738e2a175c6d4401190b6003c03980c1026200443ac8d50826303040398131063a2d1a098c0c10c0e003c33786671535030603982b900e60d843398a3305620dfc8d3407382de04c4039867306c20dfc1f58fdb10b6181c23980c1059505be1b0800f031a290c0b7800c831b01cc42d8d73001e0d840b7915905b214f4868416f8ce601cc7ed81310ce219bc2ea84730ce60d84039837f1fb6216c03d80c1818213fa039c2b100e64734322866f001e0d84039813102de063486a821114a22a4c4ee89fd14360bf405c8f3e8423469429882d8831b19bc00786670262052e44e814b16f505be5218a0d1582273c54280b91e7e0bd45a34073801e0d84039912100e60d84007800d20c64692039c2b10cce01cc0b78abe80e7199c039816f151d01ce039866702df04b44824131801e19bc333836110b619c40b1818d1c6e1c3c382915d214a444c387877b072219140b78211073a04c4192822484231a5c3a786fb119e440c5d38ef90422093a0b7c6971bd61cc443f88bd171e1d342d6885c826319140b7813107ee0a241a788ec831b35cc6de4163801e19bc3338361072219cc322816315ca2b9c5718a4b142a004477c800306fe22f430a80c3171e42548fc895882c7003c33783610ce6216c1f48d7301da24145478ae915d6293456a8abf142e1a5c2ad835d02c608b42868583073a28cc1628dc3061e063403d43e9801e19bc3338361072219cc42d864507ea3f6c1bf84ff093a03042c18dbb00f60dcc1618959119e2e9c6e88a3507d243e21fac00f0cde0d8433980ed151e2ba45758a4d15aa2afc50b86970ab60d7411685831466370c1f5c2c5058601ea1f4c69707d2233c4698ba719b63be41278c6d14090fa63a685830b3d0416082807a87233f3c6e08a4e85b30b644df437f88f210ac3654373900e286a1b0c37306c20eba1b9c3610b960ac41b0c85b020e19cc7ed855308f23aaa14dc6d521290426812904a803f08bc00f81088153036c18b80a8803f007c518414d808e1a0c0a6401f8536007c57f8a14803f0b3418b871b0daa2b9c1b08b991f72007c30a82c123bd0d8636a829b1c5a1dfc0a38aae85370c5c38d822f053631c4557429b862e1c6c716829b155e0a8439c80d285371b5411783170e363ee400f8a6315ce2b940cb82c105350b7e06d865885370b7c5258f8f0aae4784557401f8536007c3c6417f832e05fa14dc77505350d56069897112f905fe4b8897d0c75059e2bf8495094618ec3a981a8803f2b94117880b15ce2b4c56485b514f228c455e82c3058a007c0bf8a9f02ce14cc348851d155d05fe16082c30c36202c06d8e85160e196421085831dd2372420884fd1ece37bc2ab817e86631b5457342df8b0606f455742c9857e0dfc4718d450e7d0afe3a185771b1508be117924880e301bc03886ae854300c42b68ea9018e2f2214dc509155d0a0e194871b168e2e6407082c9058e46a48148ce10a2646343538e7f01a61a3c343425597ea0b3a117ca3103f70d84583412d9e7a03b407080eb025a0e0c009410981da2aba061c08702ad00b6076871b0062003c03e86110a8a13f42ab802d15c22bb456c8a7f15862b9c32484d70e52133a016c0ed0e36151427e85570062003c38c86110efe030c01682c1037a438c2c190a901460edc18781bb021232441f441098c2201f4658402d945203b42a284fd0a0236a45178611067a03b47ed8557006201f411781fb0212220412b825111a647cc3a78583073a06f41648c8d005a03a4288801a845f184456b8fc515a504260078611067a1514018807d03f6220464a88d3113204248f9874f0b06) (ReplayFast.packedGroup 6 0x11c19181f900aa11640e980d1158229f450c89fb09622b34079ce490bfa113407980d924ea3bb2068c1f303f628a40fc81d30c920c8c19581f303f6034434881f300aa116475540d193c2126c510829301a107e60da81f883e7074c0da84ef001e2aac0e981b509de003c1fa41d3866206d63a48919036a074c0c641b58e9201540da81f30e361c54194877e83e71a5455d87490e6a1a5429d8a7683a714ec63e41b5806206d4557405583a600c4556805503a600c473c41b58d2a2ab202ac1d30062015455581d300620fd4557405583a600c453781d30a1a1d9c0188055182a054c553405583a61a442868b29036a166c73687670786183c3038055006207cc50581d301e21a44592839d006229641f2856913d90f960788031104e201408841f3803e16ea0dac1d3006229bc0e981b5006223220dac0311529015628681d30ece38b40e9876700aa42fc3078691164a0eec1e081f300622abc3488b25078203c43b3803107ea0fe202ac1d30d222ca43b38f810b3600c402a8525155e0f940da83f5246d14963038da680ab074c3488b25078203c41dd80310572498c2928a7913ce294c02a8a048a4b498c29585250c8e2aba295ce7113dd14962db852514c6313c50a452594b201544df853b00aa28320f9c76700622f640f9450d83a608b60188ab483a708b4303850d03a6143400785250d2a063453c853b1231149655d850d045a183c53b8adb001e149429d87348a4b14b4545800f15c20e842e891bc8a1b2ab4559822d0c1e27b4537850d0a4a08b4295880b139914ae348889301e2181c557853b1e9e2adc50682fd1fdd149673c8ab48a1b2ab41168607219e183c03e8aaf0a1a149456089ef156e296c26e8a0c8a4b27b41fdca590a4a0fec55484b1141514965668a7d0962286228ec0d119a1143611686070c1e2a9c4f690cf00fa2acc52c82b30526011c1fb8f37118a336c273cc6b14dd0fde19183f6845b0cf411684ef001e139a277c72915b1139e55583f58d262ab21f2ca750d2629da116c33d066107e61fa8ae083a707e4018868701a613f40e941f9801e2b9c53f855915c216dc07589fd00622bb403e855703a624643cd819b03f238620e9c00f006237b2093c2c103a6155c2b68fdb07d62b940078ae708f236d415c8691024e08b42c183e52129074e00f83eb08f2074c3679066882718dc56b41b98c0e177a030d1a700c211e422581b908250e26358863c841700f41c44163862a17dc0e7877f0416058c37844e3801e41821bdc7250d2a0dea015c02b19a108a6114850089bf161429241b1817a00146604185830a06c41ef80cb0452140a0d8c4df03621fa226fc503036310b461b41858aee35141ef81b110d6469a079cb7b168e14442ce859b0eaa338c0c281d1014e03ca26acc3d1d550f0e3ae875f0786166a269caed14d22b3c57384dd13f90f5650f89e1145a28bc1ea8ed524c113060ba8aaa8977278426e89fe894b203c5e6449d86d221647df44879d6e03c223ec60f17cd11ce8a1841888df359c4f0443190e62e9c2e6872f082a3ce220ccdd5082f105c515807d010618d450f8b2d029a27841c589fe882f0c5c7169143080e1c6c3b68617008e0fdc218841914d2000c20b443185823e7a20cc07d01062c644618c9508322b1c5628acf21623ca4639441980fa0e2c43643fb94e6279c529838b140909c61d38d82815b0dac2b08cac81070fec3958083015a099212cc5f104e217b20fac3a704b1020e395827708320ff4041800f01da10c46ff82b9010636dc0fa800d082d113e18b830b0145112638d8c01062e028a218c41907fa1cac17880830c8a034c45c871a8833148420c43f5801e2ab21f4c6550552331c2438c7281071cac04182f0815b14e420c4083815a020c1fe40ad88320fec0fd853b07d1020e6db80ad1e2a0fd40418417858203c2056c72b082d020e395827701060b34007800c810736dc39583330c2e10c41768277015a3fd404144318e5610c2219c00f01da08441d780ad085f003407844238a26143c06c86ee8077112c226803a8833106455b441d8caa193439e44198c9a2aea20bc2650a4e0fea1feca9d0c9a2a621fdca770c9a29ca1dbc3b70772004a1fbc0c90b8a239a1fad077141d0fa64ea864d13a10f2e5fc86ab16910f263a381e3132d0e3e25c870087130b0c15c8045005d03c66e880f1143a07ec86f42bf8ed605320b1c3eb1dce11e420e86290af503c626980f1143a058c1888a43071e0f248cd416382c60ae450e41638976058a0afc15f194d058e51c82bf13c60f2c525829314020bdc5238a43143a03c4528869702c64394527877f113e37ac716879f07110f2e0788611071f287438d83171ba10d7e85a8658857f287427480f1897603c2134c2bf0c5e0e3a078ca43147646540788a4083470c5406a408386862cb404140f183462872041d0451ace020c07841a389a629140d18343149e291c52885b506be2924134864d079613f420a85cd181e21c45c784390a1e160c15443cb8c9a16d42ab8d0b1f2a230c2c18c9519f10d7e26981a307d611e48f087591fb636341af86b521523d820d1c4d3148e068c5278a41006215b450e91e108f20faa1e4ca41005a06f411580530a860efe4519026873f18542f0439b9ae600c4150856d028e3aa48f08b2104fe034c67b819682c7)) (q (ReplayFast.packedGroup 6 0xb142e391f522362abc0938a30858b0b143a4872b000618540ab42c5974e1c8c1ae87330aae3be43228aa9223636ac1f58a2a837314841ad4023974e0d7419983c701da0fe4258802316ea2adc1628abd1ab23be455d86450372229481342c5956e1e8c514402387f22e9c8fa82c50ef22e9c8fa8023058b1cac8768cc480470d745e983c701da12c45d391f50046171c1ae872b06663be416286450d620f22258c3f9078e03b45d3835d0e560ccc5428ef90c8a12c42e391f5058a2a3435887790c160f261e4863c89632e9c391835d1df219140768bd306662a1c0dc86070bc2064416782f518221de4452917c8047182c307818d004627da1fcc2090e922e9c39582cd066613aa1e3cba70e56179c66242eb9ace27b2104c815174e312c1d186450df2083c10482eb0b8e020c1fc8389078e0bac5e989350e920b3419988d5174e24742ab820917a60d7430b847b8e3613fc17a8d7c87f32e9c2768b75154e0e2407642eb974e312c40a83a31aa6247424681c7180e04645e982eb16fe1eb45b986f90fb205e443081a085d7082417a82f705d633fc4f842eb84120bd478c4209974e247440a83a3180e0464625848d0df2354c0e38bd30e460d741048025013a1eb43d487a50fb21fd43e087c705d611ec58d83f9059e0be405e84f1020201bc059884e87f305e41fc81a088f72a342d8818c87f3247408c82cd0666077c8ef8949046e0e7e037810085d72e9c625891d091a20541d18c070232354c0e3835d0e462f4c37c8c5904130b4416a82f705f2009c0bc818d0f5a2c6c1fc41c797a62e9c391835d041226440e389b105d6262432d8c4b123a11ec3228557135a2c6c4d084ff015e0b4416a82f703220e7c4bd447b85d626240e389b117a62e9c39587491896191423d897b0346260a23dc3a300d601a4033804d01160124025835d126a0bdc4d08b73032210a403c88511056244a175c1c713622f4c23d877905d62dcc6b3897b033634bc4d0447b974e26b423d8982893705d446589a088f71c8c1ae8ef90e6635644cc86450aae0e4c4d442eb85d626e46b3800285d7202c6b3897705fa25ea0e3cbd306ba11ec05782d1060225dc17d898913060134024806900d6012c03382eb0e7a0b540c882f51f6225ec387820913222e9c3918ef90e66191404186570aae26b415689991b56111403d81c7040911ee1048991174e3a72175c20913222f4c5d3872306ba266477c87330c8a155c27f8279815e0b540c8902684132e9c662855b133905ee2e4817a835b003c4a9414b84f20f92087c00f146e003c0ad90eb001e056c0878acf15ce03ac0a5860f01da29fc2b68aed1586195c26b82c107d60e4423c82ea829706b415c814a835b003c0a7815a8297043c007815b15ce0c5456785570ada3f6c3e982c315da1c5c022877f005e0b041538ad9072208342da81910f35043e0a5810f01cb003c07284bd02b5043e087800f0296082423d80ed036a3f6c00881ad204d0826007849a821f003c0a5810f15d6082450d902b09610826007814b021e0824575410f801e056c08780ec84130b3400784e31526043c10491588297003c8a6800f02b618540a5814f021f3f6c2b7810e8297003c0ad861520f2052a277cd31002508267ed820909a710ac75544bd8c2a0392258cfdb2149126e0ad914c88f7003c8a644598c0a0392222c60d01c90fee008902687f31f640d043f5839e08121f4c4710cea15c493d43e580f614021e1c01d03e50e9632983e8872b409c13e80a7801e06240538ea90a021dfc0698714866306940d68065020a2cfa0dfc1bf0d5a0e94767432d8006282a187ccf70cde23042ef87f30c810bae2ab856b099e1a444a842e98ada35cc1508147164249ec116c40f1d55056e5618a7f02b62e020fcc60708890766064822882b7011c6e69117152628dc71681fb0fa60b7c5838ca71d0a36a47098151098e219422883b70b4a1de4160801d061e1b2c0da861b0ce607620a1c2e9028503ee8b182c923520b1c225850f0a263efc0ad8713025e12f407d8d31018e2c82099cacf0c0e04ca0f9c63d0c82131423d41d5956629644f6865718dd06d61168ae115ce2bb432481b5118a336c0688a7f15ce31b456141b59b9a2b8457381b5045a2bb43248ac3152603440ea89fd14fe31b444c887503e62b3c68784f90aae3aec50d41f380fa0344573822d15da2b8432481d513fa07cc194832314d231bc50d41f3968e00b455a41d5836a08b45768ac315262b843b58ad90b7a2b9c324807d14fe350444b84311e7a2b3a0dacab515862b845738edd03a903ce0da80f303ab003c0188aec81e706d402a8ab51e962aca068c0d101e6003c3b841d39cba2a9a0e8c6490a3903ce48c81b514fe2e04068c1b500aa03440e8832901e5074602a871a81e71c543b78a7f072a2462068c0550e36015407980d103e61a4422c85fb0bfa0744288859d0b3607540e691a70659074607981f300aa1a442fe800f05d6289a079c0d1036a3732068c1f903e60154348845903a606d40fd832b064603440188f4b1232286c5348a7f13fa12c45678e490bfa113407980811d8d03ce2d280130a22074477640d186460cac0f981b500fa034450d84d30efe2dea068c69103e60cac023832303f2015422c81d300fa003c0688a6714b6279432480f307f5034634881f30656) (ReplayFast.packedGroup 6 0x1f3440a81a118c648ac050810100de0514237411b816a008c08d8ae313ae14dc13c411b823606c44e6853d154d06c60118003174e3be432280b3032211142f0811b174e1c8c1ae873303620a342ad8537139d0a3613c89c883632e9c77c80830c46046c391835d0e6612340598245004e071c40a8bd309da0a3490482d11ac61e543d687c30fea09e40d8428d974e3be4322872306ba1ccc2ab8393010509e65d38ef90e460d74399848d0166091401381c717a60c046b7853d0acd046e01180b303220824558811b1bb627e41568a33061a0fca11dc30d07e9046e22c844509322b2a059cbd306ba0b5401280b5038e20545d387231df21ccc24681230166171c146823b0f2a223c3e6884f0c4e046a11dcbd306ba0b545d387230e6613d45e9835d05aa1c8c40a8ba71df208ec19c809d1aa605143998123059e09e41808e5084f32f4c1ae82d50e4620545d38ef904760ce404e8d530e66048c167820900462bac54783a304f202f43df880d10c20c2213cc279174e3be432280b3004628cc5e9835d059e0bf44fc86130bbe10ac1f5428d97a60d7416a8ba70e461ccc09185571df202bc1678023038e2054278809f073e08ec6a98339028a04043e587c105190e7e04f84f10246155c24680af004a1e543e1828d817a0c0442540b397a60d7416a8ba70e461ccc0918ef9091a191413c8025059e082401181c7102a020c31180b309e2027c14680bd06020be417e896b15d62b2c5198a6513f2100437287ad15aa1fd41cf833723ce48ac720800902fa1aac3d2870b0ace1ee479d844111a232542fa439f8f2a1f342ab80fd02022ac409e8dab0a9e219c6e3857b002642d4210428d974e1c8c1ae87331df2123410481c7102a1ef43e187c70f2a100411d8d53159e067e19c83ab020102ce5e9835d05aa2e9c391873302463be42468025059e008c0e3884f01660c04058896b159616e46fd40b38e46213c5d38ef90106188c5e9835d05aa1ccc091848d04f2009416780b50412008c0e38815059a067c565895b159e223c17f8a2b0476354c43786e506722b1404e85c10b7e1e3c3c987cd0fea02ca0cfcba70e460d7439981231df2123401281c7102a10040cf87950f5a1f343e187f503620e7c9154279816a0d745e982d5174e1c8c39587330aae02bc27f90ec816b08241668f0d016a11ec5d38ef90cae1c8c1ae873304da356440a83f8816b2e9c0118ef90c8a195c391835d0e66155c05a84ed17a62ac45658279109502d65d381c7004612f448f8209151e0a343f687c70e46249c575835d0e663be440a8bd310c212c416a84f1016a0e7c42780b3066d12f65d382091df2195c391826d06ba3564399881508f612f4549886107f312c408c91e707f205e45b587f08963009c5d38ef90cae1c8c1ae8733091a09b46ac81c7102a1e543d6817b0f9a1f643fa884f03420fe405084b0897b11ec0138ba71df2195c391835d0e6612341368d59038e20545e98927051a1eb43e387ed0fb20fe41cf82d105fe068400284b182f248ca1cfcba70e46249c1ae87331df2205427880b5109e04040a2839e88f72e9c391835d04121cac36e87330aae3be4246864504da35640e3881517a60b3419982cf05aa0c0401281230f2a1eb43e687c30fea06c427880b5109e0e7c0599173156a0e4c51b40b387520eac059858a873f1be4603839f016511be11b86f887f31c8c1ae833723ce09ac11b43c992d6247c58943c78c260ab4186820c84131cac0078ba70e460d7439985e700462ac42ab8aa704120bd417d8301144e29644e683bb1bea148c54a4209801e2e9c391835d0e662f4c10482d08047008c0938ba71df2020c0a7881506b61c8c1ae87330aae0d1c6d8417b848a40540bd43478eda1acc3af839d0df2083c1a34023829e008c55a435b878e053e011800f02b6053c011800f02b60d6c307810f17a60d7423d435b824e008c0078acf021e2f4c439835d15b203b42da84fd014a11ea175c75f18c21b242d04127824e2e9c391835d004613a40ad87330aae1cac00785e7058b0a3c1f5412797a62e9c093871b05ea3be45b98645043306442f04127824e008c5e98ba706ba185430380e504320b447c38a5884331c8c39982098e5631642f3412797a60d740118a3d02b6341417a82d1015e003c5d387230e561ccc2ab84ff0bcd046e19a8339028a3952011c20917a60d74093802314b61de408d8ab704320b3c76889ef1d6628a210cc19b1ace27ba08dc1270412008c4638a5a8047049c10481c7102a2e9c391835d1b0e3be43998645091a155c01185c70432064401382451a5210a43d687d90006077c6b381a114b205e408d90568433049c011861106ba2f4c60d82ce80472e9c391835d0e66155c77c848d0c8a361c09386dd004608240e38bd30106188c10c8a5d1552243c3bc888f048a0b540578a2b0a06034c5c14219974e3be404186230e460d74399848d1b0e049c0118209038e100410c890714b21eb43ca87790fea1f0c162819b05d50b16276881517a61c8c1ae82cf05aa06c417e8a271d6627b210ccba71df2020c391835d0e66155c093802317a63af45d38ef90c8a1c8c1ae87330aae36ac2008623091a361c10481c7102a009c0cd81950f5a1e543fa87cd24560b141618099020201bc1d582190df10b162378a1e824f008c5d3872306ba))))) (q (q (q (ReplayFast.packedGroup 6 0x154025806b009a01a40248067014e21440ef808d0112023c08d89ad038e00840fc88b3116e064466d8bbb0f3e1ba437381ef19fa191434881bb06a217943018987081a3aaa08dc1b112fe08244c48055009601ac02680690092019c053885102aa18140c4817b00f226d4322872106ce046a0c4c1b112fe08244c48055032206244da83671fee33f20c4c1b103be06240d9825702aa181473d85dd18ee26740068523130e26540f1c2c109a905560d8897f009601ac02680690092019c053885103be1cf40f589b502aa078a104c1190412084e4bb899d0a762632104c329031626b40d8897f00aa012c035804d00d2012403380a710a22d1c0e3418b8ef238ca02ac1b5041226c4025806b009a01a40248067014e214417b898903161dd43bc89b5135a192402a418b841226c417a804b00d60134034804900ce029c4288717182238cc39e89ad01a2191c0c541b7836e26d20f5c2ff033615945f184f682f705ec4d681e385fe012c035804d00d201240338f230e7a066c0fc417b85fe012c035804d00d2012403380a710a205ec0e3c06b00d2019c026804900961cf41a98be309f106de01889988317012c035804d00d2012403380a710a2023404786070dc61cf427984f880ab029c03e815b13120bd417e898312ee07ec4ca899d0f1a202c20380551372263444d89ac82b70d9c17b811b98a633f207dc06b00d2019c02680490c8a0a2c20e40a781f6046c0538a810231029e07d898902b626c418280a7134205ec4d6866700f206440fc417b811a023c0fc8711032222cc2f08cdb0d11029e0ad89b11312029c4da808d011e3bfc4598cdb02f6170c4d6417b811a26240ad89b1060a022407d81e31dfd056e0ef80a70236011c0bd898c828b1d2432d411b814e26d4046806b00d2019c0268049011e012c0a289ad02361cf432b86e9014e26d44bf8897038e056a08dc11b01f617840088998828b046c0a28e3b134105160f5897f01f6077c3a3827b0316075c05389b501f61d1c0dd81b70fca071c0a241eb92fe012c026806700d201ac02480fb027e1cf405389b51d4a1d1c5ae841103763aac0db898700de1f920dbc19b011a02240f5411b83be046c0aac189036d04fe3338388823725fc0ef88c1023603ec0c48e7a823717740ef8999001e04045958eab0006261a053c0fb0236268467b813f0322029c4c48775136205544bf82ff03f31c4446d84f682ab07e44cc40a78236268407d866f0bbe0f5c0538155106d07e641d8212814f077c07d811b1342029c09f866f19ee0c3c460800f0c7a1ac43c040a78cde33dc1a18245061e230459580a703f1091633785df19ee0aec62b8856823703ec13989b1183609cc4d8819f1312046c4d6808d011609e415d8987048a0f841d1865a848b03ec0468089104e20a43f38cdb048909e607d82731362067c4c4811b135a171c0ef808d011e25fc1e687e517761f9c5e98829113224d467e86e9091e261c1a786450d221b1c3a285fb0c762cec3b442738412046c4d680fb011a022438888b319b62eec122c48f1e6607ba08dc0fb03be0d0c4d8811b0eee262418280fb011a022438881e391662eec0f781bb0e8d046e35886690c7a18ec37f86fd03c609cc24882af173a1b0207dc0fb023626c207dc0fb04130bfc0da411b823606d64bf81b18572260a08dc11b01f60bdc4c4819f817e266208dc04b009a019c034806b0092046c39e81df011a26d44ce810f1362182c4d6898d008e195c635889702f625fc011815b93060516160898681f7077c0a289b1131a011c07d815b02f72674296853b132214a44bb415b80fe2674296853b13220fdc4bb40fb83be05144d88047131a182c4d6804b009a019c034806b0092046c39e897f079a1f943f38bd31132056c4da81df133a14b429d8521132225dc4ca8feb03f6262407d8935130d056e046808f0b85051638888b31776046c0ef808d01120f340f781bb234e04cc4ca8527131904ce22586030a1e0b2c289411b8c0e04664d8810f931a14e44ce4101a29a02960ad8101036a0464052876b0c1e227475181330e2a0c9c2e3877f156a051c0cb868c814b42b456c8119020206d45738ac302b6030c043861515da2b3c53f86570b6a2ad408784fd06aa02943488298823310f40ad410182b643ac51b40b5842202ce3bf836880df0b34104800d016a077c0598027038e20545d3872306ba3be43998245091a1e540bd87cd109e0464037800502f20fb205ac209016a2e9c1ac8ac2816b000c05a8ba70e460d7408d873317a6077c08085611ac60bec52d4101974e3be4391835d0e6612340598245004e071c40a879502f61f3408041198166205437c817900dd02d65d3802302363be4391835d0e6612340598245004e02d40e3881514ca0e8c37c8c0702f204643d6888d028a213c430806e828b09142e486270cc9046e0598027174e3be4391835d0e66123412281c7023605140cf879510221f0c07383d717a621840bd830905a2213c278861c833f008c2b08abe828b046c40a8bd3174e1c8c1ae87330aae05142b089270232358c19b82f5073a28a45428df515f505165d38ef90e460d74399848d0166091401381c7102a1e543e6800303be05ec080c84f00de00140bc819f066901be0598ba71df20914391835d0e6612340e380270f5a1fd43d487d70f2a) (q (ReplayFast.packedGroup 6 0x31a438886e102fa07940e040019b021cbc09282390902037400084688087233c4698ba70f66336c3978cd50dbe12042d78042814f03fc0e887250d2e211c42480a7025e1ffc3a68bd1211635dc1d388cf03ca2e9c3d982951b0208e431640ff83a216f439286970e9e0f4c8538b91086a234446788d3090212bc64a8ba70f66336c6348d810c5a1b8436f85af04720f640f2845b01fd029e2de8835025e05242c690a7014e110a0e8c5bd0e4a1a5c10488d31366118413581d122a5082634b8cdb11021b841318c6883df03440f74205810a0c341db8c0883f3020c39741ef8dd62b720f6cae918c62b2a0f5c6d1209d07469348896838f383c51941bb86ca174a0dbd1cf01e106d630a8782836704bc06c402180420f220d8c021111d016e01083a480570084015805a835f00ac01083ac835b00840158374833f008431841898056008421d4015804200ac00a417f80420b920bdc021048d05ce0108d7e822b00ac010811482db00ac0108e6a82b700842b3400b8056002a0aac02b0f09054601580211621051601580210f6904be010802b0f61046e01580210f2d043e01580210f5501d6015802100e903ee010879481ef00843d640578042015a07ac0210f5103760108b3081b300843d240d794b6137c52b4081817e0e6c06e401d803a39fc2d9401d8c86130c2d28791010200740eb40c582da036407a4091870e2f247888090806f1c7c31c40358c66076a015c9470056043c4a7403382fe13f2015c957127600ac4af81fb023500ae07d894f018a00ac2f48035006e00cc2de85b512c6256c02980f70be61a4406b89730d2e34bc4b340d78ebe1d74878859a8067031401580350066258443e888310e61fac07b895b025e051449980d7094e07b417e89430e3a24ba0a2c0c5028a0c5449d4145818a00ac38c412f818a24dc0158bd9127503de44187eb018a00ac01a80330e2a1c64308861505ea259c499893b191e0c444a140ef835e0c641568613057a083410280f720be0ae43b1804501de1eea07bc613035e0e1459e402b805603164b589570a72251a015c0fb129e00d4019802b12b606b44b980c501ee259c0ba8be912de220c3ba87eb1286255c0f68933010e16a207bc0c5035a00ac4ad83430ef2250c01a8033006e2fac44187eb03da24cc0d1893a818b06b4015895b006a00dc49b80f712ce1de44a18beb068625cc2f4888111a60aec49f841f0b06254c49d80c51801046615d80f081ef06b44b9802b12b600d40ba869717d225bc44087750576234c4a18925127d00ae01581ad12e500ae07b811901f6253c2f48035006e1d240a2896f0e3e04bc3bc800d12ce03c434b85f31102234c3a6858312a603b42878b531c26155c2b78fdb005610fc4b1412f92de1c7c49b8749126603ec4a785e9006a00dc4a182f7025e259c308800d01e205445d7896300a6026c21488c1045a19020a8c0fb129e18444ab8937128625bc2f4887d174e315449d85570ab6252c224828f058e0d7a097c035006600dc34b812e828b03dc49b8119126600d4019803706861dd44b389430d2e0bdc097c5f30fc6323a07bc95701ee046e46e892e81ef04644ab80fb129e251c02380f70a5a252a08cc4e91275043e290895681f7255c290894681af035c4b3895b006a00cc49981ed094e327c17e89430cae24bc8b1896e81af256c01a80330c2e24cc0f684a705fa250c3bc85ea814f1a8485384090869023e6bd8ab280d720745064069955e0d0c558406781e2013446780231469013600d874c809733141ae88c3100a0a92024c5e3081a2d92010c021132a38ac4ce4021811e043c4d8802112f601244da8087014d0126010897b021e26c4025832112fe0cac4bb82f5009226241b380fb104e20944028ba705a216c4057899109fe155c48e865a8097012408789b1004225ec0258087028a0352025c08f021e029c4d840498cb6035c4da802112f6043c4d883270092359c4d64049821e26c40338069009601ac024804d011e244c010849b12f5035e087819f1361023e010897b021e26c444e802112f6043c4d8831513050226392875080ab3cbc1f5402182320084053899d131a01544da8343135a019c034804b00d6012402680211226266432d80bf006215b434b8089131220844d089871e220fa41c0408d808e0fdc0a6877517b1022e7428ca702a204ba044c06700d2012c0358049009a00844898055136a0d0c4d68697091e22643f3887503be171c4c182b912fe0f340018c9f05ee261c3228c3b131101560ef898d1306084c02a89910152022202ac98d00aa2654290899c80ab008402a89ad1306084c18b81df008e2634046808b011e2c1c16f8e85194e384c27e8da90b06131c4ce81510aae05cc43180d703a2191490589a881f70d9c67e405580aa26248a18982814f03b44cc405580aa06d2044c51b132901560ef82cd05ee0d9c67e88270fce0f3402a89a906ce0bdc67e88270fce10a40c884f680ab0d9c17b8cfd104e1f9c033806900d60124026872102b6191420e8611043213da010c06b00d2019c02680490096029c4288055036225fc1048989004226c403e8089068626d41b3815b19fa03ec41381911b0902260538021136226b40db80a7004226c403e8209131206c44bf804b00d60134034804900ce2144324815a804308244c481b112fe) (ReplayFast.packedGroup 6 0x2467f58e170222054c39b8dbb063e02420a9c111070e3fac3a28d4502a6092c6dd831b0569054e08883870e8a35141f78e7d234e18f4320861f081e1314009924705ba140208cca7108a62ae2088cfeb1cfa36ec06290d281e7401c5ce40e99f5e1144264863a818b385c1f7800701d235142ba856d0e7603cc062800d073103ce11191bf03e63ebc23a82190a1d03a670b800707de3fac3a2907f07ce0fc40628df512d10316062874509fa13fc5ce8427092601ec0c78640818b0c9408883ef1c2e35142ba80f30e760a9c06284fb00f604640a980130b4a43c4905895d1f5e03a428a4153850e0ee46754119888e3572062c3250a02031408c840d160e33aa08cceed03e6087c0098df10a2104462b68d7323c22f242388b9c81e715d46a2856d04420f0a047c2ff011d032607b87fc811f066c5cd4033811e2acc0888aad01922abc13d8aa9006627b408c8a59015603cc81d8a0b0ece054a088c0c9155e00cc08c80ab154e023c559876704f6066413482c9141603c40888e6113990666055808f15661d9c5138e2d0eb50466055808f15661d9c13f408f833202ac04781690ede0324557803313da09ec5548e25139a3d3c50582fd12ca03c444986c3051a289a047c03313da29640648aaf04f62aa432b808f11322a9c14984e6811f1cac08c808f14b209ec554803313da1f8415d8a0a82332a9c745803313da09ec5548a5901922abc26e8a0b045a00cc4f6827b1552032455784dd14160a4c32b8aa7139a06cc1ab811883673b94398419981922abc13d8aa90cae2a9c01989ed00fa2ab406885b7033229646458897174e10c479b41998332282c7a780aa833303240688aad00fa2abc13d8aa90cae02ac3958aa7006627b416684f903aa21c443b876f110a23146ab841b1ab23cdc0fc820f076a0d3c71285570a160d32064c03313da09ec55483431566066450581b314b2071403e80c8838b00cc4f68199141606cc52c827b15520d0c55980ab0eda2a9c359875f038a03c41e08a26838b0bdc0cd8945017620042ab8e3910260d1a0d9c0ab0dba0f5c33b8199141600cc4f681b3139a0bf413d8aa903360d0c559856510f220245b982988367202c055419981561db40a9cbd9144d04e632b829307b502ae5538069814a01a43548e0c80d300cc35480f1001a02ac5578e73150600cc0348239139901a6052827b15521c3c055806915662abc0c08aab0d5203c401989ed120e04e452c90ff033206fc1818b590b0e16242af8561036504e60558d01155d032613b838a815739cc541803313da09ec55480c9156602ac52c84dd141629bc02383f702a502ae0528033038a02ac0648ab31ce62a0c537813905823aac0a980a504f62aa45598175155629bc019878d0a422a5400ec44b0266143c2fc801c838b29bc0198e731506054c0b5c2b9029904e613d8aa90cae1b74556828b0b6e10c444b40c982721dd406480f117aa00cc00641399ce62a0c52c8a2702d60b0409c416b806627b418182f7139a02345054139944e029445780f1006627b452c829304f62aa415c816b141503263878224806709e455381c5139a3cd430b8aaf0ed62aac537827b155200cc052852102ea2a540438ab2806707144e68f350c2e2abc13d8aa90ed62aac2da8a6f11f203242ab87671566195c0198c6d04922262019c1c5139a3cd430b827b11f21d9c06485570d2200cc06840c9954e09cc06483430ef21db40d18a2681930abc54180c91566021c3b840c9954e0324555876b05650326557827b1552195c0648a0b055e2a0c0ba80a50ede29646ca88c3118a21d466d8f7b082a29bc557827b15522a9c32b872b1a8231b4556869109fa04e403182ab092a18ea09cc4fd1b5215fa064c2af150609ec554832114de3cac3b88087208a1c6c5598aaf113a2a9c5558175014a1dbc29d89cd07ee2bfc0648ebb03fe127c2bf813905c10abe7398aa684f7030413cce8b154d074e208827881830a540e98a59154e1dd43b780a50ef209ec30a8425055e04dc07880c1065904de3038eab051e10ac0b381370a010abe14a81d314b22a9c3bc87750ede2acc13d8607084a2aac53780a5155a0774145427b83a629645378aa70f1a054a0e9ca2703a62a541eb827b054b13a4023808b015107160e28aa685331aa40784295944e2a9c71682b2851b0b4c7b783bb05d50a2e5568aa7155e03443248c6c84ff2df4513427b85662a9a13cc447249d09d63238cb6844b2ac40348aa70cf630ec59980a50c8a128c112839d04ea2ab44d988d319b6388c53742759fd61d92088ca5906a227b47aa811084e723e4159426b828a1f7c0e04263864e0dc2123c4a10149077644c8895192a2e3c0ee42458c7e196211ccd01045b011c1fb421992061692031c06307a1084e00883be841b15d427f42098d8a190a003c737000e2c82042c0851d8e1e2a0f2cc8704ea11520e8c57b002646b43b040b981e20e8c49080b88393112c72240ff8d221522053c1c9102d010e13f85e48003029c2de8697008603fc642800111121ecc64a8897130103fe46888d3192a336c4c040a78b7a1c9434b84ab0e9a23444678c950f6617b42578cd480871c9434b80a700863214000888b0f66231444b872f090a1b7a000c1d101fe05240a287df0236210c0a887250d2e335431680011186231464a8bcb19b6))) (q (ReplayFast.packedGroup 6 0x1ae50f89ff02862872003c3290e2a001c513800f0efe01ec191800f0656003403580f0800f1c54513856d000d020627f84fd018e10b4197407b818228aa003c4ff001e0cac194832305ea0d0c01882a1000e0d3c6d5807b058e02040d98bd7114103065138343146a007c5118d11146e1c6c17a8f31143e0c8c4ff836714422cb44f0819b079e19142e38419145214840068a2501e2038416386b5016a2cac0a540b5844e088c85489ba806b171c39586dd006a288450f80b5003e288c01b876b029a12ea05ac53b1381008e052871f0e560b34199800d0046068c4678de6809b044402680a5000603c4054c2c1143d01ae3088788809b294c0268a5b0c2e3cd429d89c4809b091c531872b003e295452d874906921dfc529852114ae1c5430a800301e2013403584fd0aae01641ea406b8e560d2400f8a5518e20302026c7190e2a1d24026844e80d3049c25f40538c7a3e6c381401f8222007a020c1fb0415007e00f8069008213b473980ed075e084407880cf0019007e46f801f057201a200fc4ed00a601a4276806b00d213b405281fb003e04b42608f3d155101ae105806680d32884296804080a700343b280f08093107c52d404191be012402086350092010419480531a0a2b0a029c05300921cac3a481e703f628a2029c04900820ca42768b4700cd0126276806c8083242c2768a5b0082283402989cf0222029401983af0091014e08884ed0e5602940298a29034602a2029c041141a296c276801900660ebc078835b1efd012608a80f08083296c53884ed0e5601ac034825d1d46181c55e89ef0066003c1d780a50efe03c46108053139e01240c8804080d713b4033811109da0a0455b8a5b0e56029410880b5157a27bc32b85ab00662aec1d7806101e200647c8406989da019a029c7dd0939006e074805300361dac4fd401b822201ac034801b03be0444075ce8d01e1006e0ef805301d201ac00d811115da286419182110e362acc07584e100c20de2075c06b022208440ef8a9114fa0804030851881d303a44ed4053822201ac02940e994fa01ac29a8a9081c7183c0ab406b80d61bd2017c2b9005d035e06181a30586035c1af80d3048a109c2a687a1069605c4102918c81af0ae4051406b946a01ac3b581111e6a185c2098ae515ae006c5668aed05820e44849807d9d0a2c1c2c184391ac21d32035ca3502222bb40b582c1090d01a61d780aa80cf0444029406386220a747ed81628037424c00d86110dea1c6c18b8a34803729f400d86db1521014e07680aa809b175c0698068803729f4026801b0f1a1a9200dc60702220134572801b00a6018c215842d01a603a40d440638c0e2b94026811100c6006c02984fd1b5217940b3827d2001006e56b8ac114fa04445768adf146a0774711831107d60b0c15c8645005a006a031c6070222013415d8eab0856028c1948059005a2aca02cceab0856181c09b8011051101365728a7d02222bb45338ac10efe1c545bd861515ae104c4fd882111ca293c0ee8adf15663aac00880d30511006e215828f00c62ce200cc0d700b200640888e0b01da181c00d8a8100d5006e02c81111c160ebc00c80ed0c0e0134033872b0bb6035c2c1801b062201f40e78437096901f608880a500b2382c1d7800301e10066033801902dd019e02c804d01ae05bc3a48e0b01da0ebc0c080f108661de426c800c80b3013406b805900ce3d04239406780b2035c2c181111c16029400c831d0e36181c15d81bc8033013400c40598066035c0718327009a359c07586151e7a011414e8fdb01a2003c052806b00fa1cac2c18059167e10ac216897500ca019c161810481c7003c00681c501e1006600c907a809b035c2c181691c160294482804d00220fec098827d114603c423891a706620032026c04d0572006a026d07b009a054c243876b01c6006a0a9c0f10e92382c06b8583212e06f40ba909516ee359c006404d8e92382c2c183af1376088c026909702ea063c84a404d9d5611e410488d9056d006614d8175212e195c3a48e0b0b06069c00c8199009a03c415d806b09f221c443b8885118a0dec28f8d0a809b0a6c0ba90970e92382c00c81a701a21c7c2c1800d0966233c15c804c81af00cc00d81c501e2035c007826681af0c540a9872b001e1dfc30b80d7014a071407883a31e6a011412981d1058603c400780a50b060fac15c8b9f08f201ac07e8def0d2230b20e8c6171e6a011400780a5034e075484b8cc7119e01bc0e841d5862a185c62386f308f9074615c806a838b0b0400d419993de06644f541b380220e520d3cabb03322a720a9c1530e2906662c2816f822202920a9c58302a6044470580a50b0a05bc14d81990c8a192432b8a9d20f6181c09881bc83330a6c05285851c16035c2c1819901e206f430789eb14da0a4c7f64199814a16141608a2482df0444052871f02a6161470580d70b06182c30b8611037a03b44f58a99031e0ff4512838b057220720a9c0d70b06054c0b7860b0c2206643b0875d078a1afc0e8419995722adc2da85831c160ebc276818f157628a40fb82b9034d063e4dd866d026105be54b872b0b062af40c78ab90222382c0f383af0c2a29c44f784a5157605bc098418f895a183c30389ef156e137415d8a0c82a7160c07881111c1606f4307800d17b2006a088c00f0065) (q (ReplayFast.packedGroup 6 0xbc18e871b0c1e01040d5402f8046281401787750ef200fc38d80e901e2000c1f181b4807f399c011402f81d203c450280230e320c9c001400794e2008c01c8007007e03e4052806700460c440c585070ed6183c0538045005e018c0194067800e03a403380f08083008c07480f110160104006403f81f2001c01f80e901e20294033c0030572281201fca750036008c00380e901e2359c53c803f04c60ae40528a050d2e012603788cf1a1900fe3878783024100e605f8032806303a4078870f0e4e0482011c007004613b406a8066804702cc011804900622a240fd9002806303e408680490166022c07480a50062421c01c87d3054a0c5c046861a807304c450880e901e2431c412806f0036021c01c4031814a02cc0458131004603a407880d103f612dc018801b0efe37ac5bd812700de20941de80b9007d00c605981fb0066022c09880e900621a340a381b3032d0436024808b026203a456980d1021a477c052410d81161b52024c0f900920c5405985e9011a019a059c0b3120903565518048816704c4011839701d2012404580b301f2008c052921b01d203c43938023138e294c536923b10f503463b58045062a022c30781e4816723e407c877f073600ca045c34301f201240d18006809b01bc7bf404981f204c403040478ada00ca020c2b9057d008e011812d008203a407880f90019008e0118231008e2d1c02089ef01f2029452d80e901e22ae40268abd01162c02023c0e901e2296c07c80a507461c9c011804113de0c0c4858ab7008e2ae40df804d157a3a5c149892511a2234c46b8c9519b61e7c5f78c8b0dce0f8408e819f095205840974047956e03a40788a5b01f202941d18023008227bc181874b141a0d440cd88e90526101c55e4041808e012407c808d00ce0104003408d810e0352024c315000d011e02383151451011e78c80f914520c54023804903ce1dfc6b24049808e03a407880a50e4e296c1d18f0911a2325474b8033120a00c40d98118808f03e407480f1014a011c00d80190092233c0378a29141a3c540594047821a0e0c1a1802301ce0114514860f062a1152011c9cf008e1dac0468023139e011c1a18a5b01d203c407c80a50e4e0e8c74b8f0911a2325479e8118811b011c01189cf0ed6021c033404781f2011c030c0e9085d011e02380230686063452d89ef139e03a40788323011a03e405283a301a22d1c55b8d9d1576018401940d1808e2412046c067008f008c4e7808d008d022e3cc86970aa1011e4e78023145203a40788e2d0ece0032011c023139e0cac07c80d48047273c00d801f150a03a40788a29045a2834023808b003203e40114039809a011c56980070072034415c8a1081a327cc55c8a5f01d203c41a882f7188248bc0af89d28073001c0268ad3157203a40788827104a20a44028cdb02b203440988a11040e01bc152803900350136026861101d203c4787871b025a0032026c3430036007c07480f1009a295454289e901da2a1c71c8bbd1186201449a8131140d013602681318572001a03bc58700ed04b61858006809b03a402680f91f3d013607480f1009a1c643b6800c809b001c07480f10686006c0268317089e105409681370262262a09bc9d10a7629ca098c343003603a46f580f124ba2e5446a813b0eda21a2096cab913de2e5455b41278e46277c5018a0f074604e2090c0f901c104561608a2c822315bc019410d806200ca07cc00f006503ae426803281d30b040034027821a00ca012c025004e0b5a072c0f1149903860528aea81bf1fb441f8217132603e2069c19b121a023c1678121033d033e3a290070701002663481c102fa0024241400b80161eda038c58900e21d32060c1cf0f4e0edc6a483eb01be406481140b5871e18ea055c28502ba132c009407b9bc216f41e58cc7055205240d7406b87620eca034c66101b901662da83cb035900ce5538a6f006614e4558403785f62f1a01ac06f185100762da8beb04b209aa003ca291ba601a40038713006e27fc01a8a1f1732202c3bc801d0c2a22740ed401d806e27fc01a8a1f1016016400e80ea80b3001c02c8607145600dc4ff8035143e28844f08a2900d21de45188a2f01a209d200ec069006e27fc01a8a1f0ef2001c5778059144228a4171880b23520a0c00e405995de00dc4ff8035143e28a40348779101628dc00387131732076c0018a2101e21484512805900d2001c389803713fe00d450f880b0ef22e640ed802d015500de57783a1144d00d61eb800715de00dc30a8617145628c45108a29006a28d404382e2806f01a4003871315de00dc3088b4700d600cc638814680d70f5c319877e806f2784166800700d22bbc515806b146a00dc1c580c10c8a0bc4518876d145202d4510400795de001c38d406b93c201a41a18a2b00f60b347c383d714620a4c3b3819b00d62bbc1748a2680d301a451040c1806e137203dca31145e034481d406995de01a451a8509144d01a65148aef182a27fc47c89e11c4a287c38a872b00f628b4060861114620d1451780cf0e9214840348a2500b203c2067c0e50529030631c8a2b15de1c5460a89ff1c4a287c47c89e1006e0e2c322807b0c36105c5148749016b14840068a2501e20b1c01980d3016a2cac1f2407b806e30544ff88f913c2389450f87150c1608bc30384dd1455) (ReplayFast.packedGroup 6 0x201440a879f161e0b445c5853d22c20cd40dd8179034202743ec87c5017907de5e381f683f3032c78341b985ce2924525869517a2011c0dc41b781f206da04bc2a3012d067e1b2819e83e702ac0174055858601520dbc0c7032f011c0a6c4ff032e13f2063c019008e02cc27f84fd018e05340db838083a705bc0198027804e042c35a41bd820e04a427e4081837e13f4040842d0bae3f920dcc58303e504d609a812b0252140a065c1b901960e342ba837d02de06f410641b983a6032e02380f901961d14334808b04d1032e07c8047019613fa094c0331d62068a065c047019604a40dc414d829a2f3c3a24085810a0402094c12917fd07de52189191249065e0cb81bc8087010c28141d386fa0042094c743179e022a084c2ed16322bb2077ccd303a610b46a290ba811301946a284ff026a1d12042c04703ee02145ce837706fe1d442c18143092613f2042c0850ea20dfc0238089179203ac0b882ee811302240ab4085808e1d142c181430346125c0fc80ef03f60f7c083812906fe140c615840f1a3a47ac2eb8109207e02120fdc0470387070c0a141f9808e2f247888e0083ef011c3a4808b03e6160c3a881fd06fd07ce39f874304b6050c0d18b4f1f79009e08381f31bd2009a0f9c1710c7506363e88223237e01ac0c68c2283db18ec0f5c1711d5505b6362816c8077108c01d851083cb044428241e1832a11fa06fc8d1119e234c43a87b319b6317c2e7852f06f62d8437086df047a100c130817909a2037c41741038206068a0eec5830256068a0eccc6d00810736514819300fd05b60be863a829b022c3a140f380de3c2a077c4111d1101e60908079003503a630486bd039a0a8c3008701029a177a010c11b0042210c10a40798e9203a401180870c8a01e407980610366195432981b501ca07640778613001a044e15c807e81df07543a48061014a177c21680ef234e0032077c02d0e4a028c077815d0062044c03780dd119e331c79d816c83b3181409381d58856177a079c04700f203a4011864501e61d120e9c609110d01e6074807900fe018402382c50045026630282db0bbd01e60748645036602642ab81d3010e008c052802f03b200c403c802d03ba233c03781a5836a039203cc02f0e921cac031864b0c0a01e438382512499026604386530caa06cc04680e9004613b405280a30c8a074c01781d90062038c0b188c3117a20145c781d5014e184c0ee802d0c9601e40ae85df03220694089842b05aa026431280f483bb02e415441d5811a058c45e8b8f0e4a02fc12a80b903220aa403c802c83a7039c05941d1831e062c03241c78e821cfc0c58b9c81d3071c07441cb85fa00ba0e3c0a5038b14b402040e98b8e03a401c8047036a06fe0dc84fe8023011c00881b9837a06e427e41bd8286474c01941b99d62347490f81a2836f109c8d441b5858201fa06bc03101ae02fc68b80a68367021c3248066835716f45dc9058835316f43518b86834f28347828030812b112c0e9405f80be0252000c649000104260e581088067154c01941a38a9e00ca082c105006506662b58032831f15cc019418d8a8e00ca081c1030065041e08380328217042c019418b8ae200ca0c0c595006505f623b803282eb1644019417188f200ca0b7c471006505ae395800f163505a6395800f1b0d059e395800f0f0d058e395800f18a900ae014802a82c30b9c310415f867601820aec6130a8104262a4810881570c4c05541599ae203920abcb51010d054e8dd80e4829f37f4053414d881a41ba0a5c6d91a2d02ae06d80aa82933c1c17d8a53028f14e452d41438a9600ca09dc517027342a401940ab839e0bcc1f5844b204602ac28b41378aaa00ca098ca1900c20bec533412d8e4e1d42093c3eb00fd001e0038ed6823b001c0e34119800e07aa086c00703d90086003802081e3001c75f40ed800e11b2074c00704c9038e003833e81af001c57e40d5800e43a2068c00721a1030e0038f56817f001c0f040b9800e38d2059c0071b75029e00389f8814b001c55f40a3800e247a046c00714c9022e0038780810f001c56e407f800e28ca033c00715c5018e003877c80c3001c5744041800e29ea01fc007154100e60038a8e8063001c50b402f800e2762016c00715a9008e0038aca803f1084133401b800e172a00cc00721a5003e0198007001e453438f800721de2ba2008cea90065001e0988023005e03e4395800701d203c400680231a06038a003c0230066003c0038d6700c1001e01980e9005a001c00f81bd0022084c2a1822a8023001c01980e9001e0294076801f037a42a401c8023017e006c01880f1048201840a788cf12b2035c06d8420800f00cc0168023017e006c0038019007e0a440078023017e006c0528007006203a4078814f119e25640dc80e907f6004413e83ea807f00cc0078023017e006c052803101d203c474b8a0d007e1d32016c023006602fc00d800f014a00c407480f1007200b48f990db007f053c467402d806603b4011801f040600b42a283290145007e019800f014a008c07680e9003d00e6019800f014a008c05f801b01da03a42c18019037a007e38d80c3062206da003c023000e29ac00f802f8072006a003c0f9000e29b401180a5005e340403f803f0f0600cc011831d0452032c2d1802c807f001c5368023014a)))) (q (q (ReplayFast.packedGroup 6 0x37e0cc866b03a5034e38888ad00de1172067c19b03062e14244840502a9032602b80af0e2222b44398ba70052301450680c906b22102066c17d026d03265068a1b0b6a1c444568873174e00ec4558b8f1166220402c894d108102be02b802914221c44456806f022a291a02bc00300520204576805715f637140018a4f146a000c0078ad70e2222ac5c785b5116622041e580471582253408780970a0e077c2768915003a10e458386f48013000c0078ad7079605143ef811b10862b7c89a8008812f003c0018ad700bb1c4445685b5109d015e001802915ae1c442da88ad17a621cc50c892307ae46140af800d1d9a122c0bd4053801e22fa021c00f0e2222ac5c788b31102011c456898f0b6a21cc5d3803b116e1e7c0298141074e2d14064804280a7003c2da83cb008e016403a836b0ffa047c656403b801e198c39882430b9d00a607c810100763c1c04080710052077c02b805d001e2adc4878711115a22cc4558ba700de336c5c7826d02d2291434e8a7309ae022c0298caf163231ac2af81728117003c779405d9e0e00ec0388711115a2e9c037805d0a723a7c51d405d8cae2c9c127405789da3624001800f0dba433c0b38711012e157c45688ab0ac221cc5d3806f171e1bdc136869d00ae210c045805c812f000c36e90cf0e2222b4439806f0dee05fc02e402980523622029c6450cba1cf409e80528053003c783803b00e21c444568ba704da21cc04084ed0cae059c0678029019a1cc202ec5d1149100ee027803b01a5014e0b684ee8077000c029805d00c600ea041c6fd097218ea01dc60d15f602cc211803b089a04e435e809680a7000c007805d1e0e020c5668ac914ba014c5e28b1880a7000c566806300a5020e001805d1e0e020c57289f714c61c440cd88ad17a62ed2041c00300ba0204783806300e2037c029c64501061ac431e863b0972115c029405d80ba3c1c03880af0e2222b4037846b149502be3068afb016600ec749813880e3000c877405d80ba0034036ca45058228aa02ec003001e0f5c78385e9010213b40368ae51236217c4fb8abd0e22066c45688b3115621cc5d38bbb171e159420080cf02d2017456d80d901ee03d444887fd106601c40f8812f0b0e1d3434881ed0c8a3b1422f8d5480db00340408f07015e01b406fc00f09da1c4465788ad10e62e9c01484010e62033c066c36f029e056c07a819b0a7220cc6aa406d8c8a020c0368152815f000c00680811e0e27ec8c28a4f0e2222b443980df02be3b140668415011e01b405781e51871037e0018711115a2f4c527892307ae19140368adf0c9e05ea067c00f1cca0db44f740cb8246049416b409d801e07d202cc00f00b10206158801a80fb0b045214017802e01140e7814b0772206a036c6b103d9011e00786ad1c29009e007836f108a32b2010c1071872009a00bc2ad0c1a3122007c00f0007000c010807e8007000c00b4021800603e415c8017018a0084001c047000500860108017007e010400b8521014900860018021008f1ddc0e38681179e074461a4021802e044c07c809d002e01b403e80470072005c043803d005a03840f78079014a019c16080e5008216f4392807718da226444b8895046a1c343d98b8f09ca119c4a68020808f01b40238080813b005c033802301c201b40f78087014a032c04e80388197005c03680e1010e011c01180a500ce01040e18583175501b6036807d002e031616080d080fb005c03f406d80da005c00d406d80fa01b200bc0f9002d020616081be802f005c027406d808e032c0a64017802e01b40c282b0802f0ac4023806d002e02040594017808e000c03e8f11173a10b40b7801681232454135407d8cde000c077809080db034c03682b9039901b607580cf01d6031403681cd01be1c9c00680fd067a2bec29c807d14e9037e06281cd01be0b048de8a011f1216dc3238e751211037e07580c5039a01b407e833d1a4203a41738a490c8e14e406f874d0b063a1492040fd81562bea075c0c500da073455b8abb03d224641268a0d0b6e24344f78afb015601f455c40c585620314036c06d032e03a616081cc818b000c0628afa81a7087455e40cf8a7229ca065c0cb0006063c0c58b2100ca088c0c640cb80060ddc5e481eb01d5031e09f80e9030d022601880e1014a0e8c00687fb03e5000e00180890035027626d804081171ecc4398c5f13260dea044c00305610216306805280870f8411f83dc806f1c444568bd310e604bc069826b02ee067c5ed4011820a068a001c0f90006031c0db80110cde011c78880430856049a008c0c70021000e07c800314a6051c001c0cf013a06dc04286790116032c0a485c7008e1d141a78d4300061c4445688b3116e00dc5e9881511021e7c53f8a5122b22b64587846503be184c27e819119ee0b9c09a812915c2019407e81ab035208cc19c814502f22daa01bc0cb0116033c02381b7010a19e43a28afb1a8622ac5c780370b06060409c81610d6a18f410f8088806f068c0a1812b1cc5000e06580cf036e021433c80470e8a350c04e8ac3148613f40018037085646dc20f81dd065d033e0db80850cf2011c067409d8196069a045c1b7010a19e4791864b008e1d1412b8088810b032c0a481b70b8e13b4080808b134e158c17381b9074607e41a8886103ee021446888cf11ae) (q (ReplayFast.packedGroup 6 0xde7498139006d004e4018e930272040c00940158132005433e406b8c0a078a02fc13f118238ea01bc80300d6004c08581370346017c24a803680eb1ac433381ed018e38ea00ac11103790046008801b0562004600a80830062004400681a480230294070801100b702340d2804f80b201bc4678074802303840da82ad0c2600b4052805901ca01bc4678011007e337468680870d22027a008c0e500b201bc467894d005a03a41ae84ed0a0e002c04380790b7a0aa46638ef9073a0ea4461807f0172046c402806d06821f241ff87b68017184c333809b1a720754216800b02ba160c0888010802b021400a80cf22b10056042800d002a013c5938085001a005402782c10325013e04185c70dba28040108deb147223cc5238a4313c63bfc06688ad116622ac2b0855f17a6014c4408b8f01be016c1b181b0802b2bec0278085001a0f5c0a98015015e2ae455d89ef0e2222cc4558881171e01ea057c3d702a6005438888ab171e22cc44081570a72053c03d8a74810b3c1c0428070813f199c05a4085810600d42698085010500d601a91ba810b184c6d490d8810703e4014c0050046001c014808d0062019c02c80e102d622f45c780850149018e16080e48053001c031800500b2038c05280310052020c467809e8107008c02c8ba700de03bc0728083010d027e00280a5000e02340708031010b01d40d24083811a0164041864501a6029c372807e81071ac4698863b010612e4042407580b201bc1d1841f104a1f5405c4029800a0384011808109da00b40da8028805701d4732816901b9001e0038018805300c402c80e5005219340154007800a008c00380af014a00c40d2805900ce195c070806f12ca225c053807f018207bc0ec400b80b201bc467812d073a0d0403f40078a0e00140038079010e03c400580050369002e00280e10062008c02c80a3010213b407280ed06ba3be41e788c3032a21d40368dd7013e101400540078102005400280810046001c01680e501eb003403bc01700fd003e00780768007000c098407b801e01ea077c003021903ae0078b9081d3003c79d40df801e0d8206cc0030825035600783728127003c04940d3801e0e2a066c00f1959032e007887e8193000c70e40bd801e133a05bc003213502be00180d4815b000c88140a9801e2f4204bc00f24550246007869c811f003c1364075801e1002036c00f0e1901a6007874c80cb000c56f40638006018a030c00314690166001806080af000c533405180062b92021c00315ad00ee0018aec806f000c2c04033801e1cc2010c003149d001e001800f01c202940188061014617a42da802100f2021c0038e59005600cc46188c5117a21d464a888b171e1b4c2e78b5b0c5a011c0f0874c806739642da8e651a1e05a42ab80f701ba1fd401985830b0e16240a1815108c610d45ad826f1a362222019c00f0552422c467882324d100ae00785b500de0d7468f887d119e0f3c1e58c69008e25340ca826a8043038405284ed0c4600a400ac015004201ac0ba80cc8053000c00785b50062018405180e500de0d7443e88cf0796011c4a6814500ea05443e087f5005200ac39880ed079e230c45e82370e1a204c8f381170c3900ae007835d0cc600cc0b48561117a415412a8813022e3a6a014c003001e018401880e506ba028c01480330e6203b41e788c30162067443a802a8067198c0344029801e0d742b080b720a9005606f80211846088c755806502e204440194005800600145668711141e22b4037806c800b03e40018029000a090438888ad002a2b5c03781150999005600780030052001438888ad10e630144558b8f1166220412081e7020216d41e58047002a0d24138803b0c6e2b9401b85ee8077003c5d3840102d206b200ac003001e001408080290e2222ac5c788b31102011c2da83cb0482079c1eb80150c6e2f443a7858900760ccc0d7403b801e000c01480050e2222cc44088ab171e04042da83cb008e079c04084ed0482005431b8bd10b12043c2c285ef21aa077c0488096802b000c38888ad00de133416081da800b00a414f800f0006015c01480810e2222b44398ba7180a00145768a1b14d201bc0b1810914a2155c01081eb00650016001800f0e2222ac5c788b3110222b45d388730b6a001450c8a0d140600ec13880ad00b1001600186dd002a2b045338043000a2bea021c00f0e2222ac5c788b31102011c2da83cb04e204bc3fb88b70f3e22b45e9805106ca05944988296800b003c38888ab171e22cc44080470b6a0f2c13881510f7e22b45e984ed0a7a010c00280bd1a95010e001800f13b61c444558b8f1166220402385b5079605443df88ad09da010c30e808f000628d4794801c8087003c42740158dba00540078711115a2f4c5d3816906de296c65680430336032a00ac711115a2e9c2da8873007622ac5c788b311022f2c02c80a914b60e9c00a40a9801e1c444568ba70b6a21cc01d88ab171e22cc440805900de09c402ec0a91471015e02b80af0192017438888ad00de2944067c2c1146d01760078711115a01bc2da8873174e00ec0148c0511562e3c459888117a60204276898f07963c9c069816900b203d407b80fb01b216243e087df10721fd4154821b15f6141c02e80cf122a07045c6840b0a72110a067c08f019e187202ec00f00b9) (ReplayFast.packedGroup 5 0x4052800d007200040e2400d8032000401480110026034405282c1001a000c033804109ae016400b80bd0c8a06cc69882c71d56075c09940178aae0a3c8d4400d8002000c070800d03dd004e00080290022004c00c401580b20b042a480e50d220122009c03d00fd0046059800101c2000c033802d0d2e0294018805901ce0044072806f119e02e40344011836a000607c800115f50036755817103910006000800d039a0b040a940018002073405580b2801f023c0b4809102a2206406e400781f200ea000c0b300020f5c00380f9001a04045148009145a0474388869701d622cc45580a919b62e3c2c385890b5a022c0d74009800628c2003c0f9000200340038e751941001e000800d00fa0b040018101000200341eb91df18a21a5c075852301520e748b682d90b123d1412f81ae8003073407c8f0700e20b0457d80070006040406d84210012003c55c8abb00022af2007c0030a72055c53a800114f1002606d800300263bf402a40078202001c16081df000600d402180650042014438885bd01d622b445988ab07520eac3d98881171e0022003c007058200d2003c0070006040406c804300e6014407580a9073a160c05b834101b6025428b400b860e072c0184003801617a400881cd001e0524001808d01c6035c01882f705f21ac435c86d9014e030c017807901c2206c055839d02321762007c0f9001e002c0e680f500c5003e008800b039a005c73a8f06801703e400c801501c200b4007801b00220bd40e68031005e0bf405382f9011a0ab430980a500b20b040ac800b0072156c025819107e5002e02c806f119e2534074835d005e141c276800b010e01e402285bd198e00cc1e3839d0752230c0c88341028a201403682d507fe02c43d7401b802a073400f801a801f005401680e1039a0204011801f0062004401782fd09da029405180590a0e073402080630b6a003c037835d10fa233c023894d02a2043c3f7802b118622f4402806d1026245400e826b031231a405880a105aa067404b401f9d0a2c1c26380a501c2039c05c80590272007c04682c1180613f407285571f1d007e06d82c1003e0392009c013027500560598011039a036c74282c10272004e0a481cd0842007c73a8a00802303e40098011002a00e401b808d00fe24140448062806f004c00a80830022181401b800d01ca078c482403780b2029401c855b0106181403a805b006e241202dc2ad00620164041860501ca02ec0c8823b00fd005600980a501c200c402d80830026004403b800d00be0054072401395f6020c0088013001a01ac0a940138562004457d80830c96057408886050025))) (q (q (ReplayFast.packedGroup 3 0x1c4406688ad00de0b0405640038002052416084ed01f200341b380030e22033445688ab116e2e9c5e9806f00a62e3c3cf80251496294432e865f01aa0274007802702b5003600081490e2222b4037805c801703e4005807f0202002c0528001011a00c40278062801747140598afb00020524080871111562e3c00180011d0a160c1608092800303e400581cd00220004052803101c2003401f801501890036000800b0022073401e80c4801703e400c800101c2016400180670046195c00880a5001a0734018804109ae004c00580a70582030407281ef06ba032a009c011039a000405580c4802303e4008400d81f2) (ReplayFast.packedGroup 2 0xc005860917ce1a4403180010006023401880f300b1000e783800300c200040a48003000a1c444558b8f000e0b0400080570016008406480ff1249000e00480030c7100260048003001a0d9c00081490e2222b445588b7174e2f4c5c7879f16fe027406a800f145100260048003800600341b380010292)) (q (ReplayFast.packedGroup 1 0x734160800301ca03e4001803100b2000400280bf014e0734005808d05f200bc05580e102320132002c00302420014001807e800b020c3a48003018a) (ReplayFast.packedGroup 0 0x1800100fd000e8e280018572)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438600 : (runProg 6 (evenMask 217) (s2438600,get4 s2438600 0) p2438600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h64 h100 h105 h112 h113 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2438600 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z995,Z4049,Z995,Z995⟩,(R u1 Z1644 1),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z311 71),Z3789,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1153 71),Z4113,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1914 6),Z2794⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3918,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1391,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2908⟩,⟨⟨(R u1 Z811 1),Z3984,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R Z2381 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z1037,(R (R Z4065 u27 27) u100 100),Z1037,Z1037⟩,Z1715,(R Z2699 u100 100)⟩,⟨⟨(R u1 Z386 1),Z3833,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1194,Z4129,Z1194,Z1194⟩,(R u70 Z1950 70),Z2817⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,(R u44 Z2228 44),(R u57 Z3110 57)⟩,⟨⟨Z868,Z4001,Z868,Z868⟩,Z1537,(R Z2430 u112 112),Z3341⟩⟩,⟨⟨⟨Z161,Z3668,Z161,Z161⟩,⟨(R u6 Z1073 6),(R Z4081 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z454,Z3875,Z454,Z454⟩,⟨(R u121 (R u89 Z1255 89) 121),(R Z4145 u112 112),(R u121 (R u89 Z1255 89) 121),(R u121 (R u89 Z1255 89) 121)⟩,(R u71 Z1997 71),Z2841⟩,⟨⟨(R u7 Z694 7),Z3952,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u89 Z1460 89),(R u44 Z2247 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z919 u27 27),(R Z4017 u27 27),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1573,(R u57 Z2503 57),Z3415⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3759,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1113 7),Z4097,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1822 u52 52),Z2770⟩,⟨⟨Z521,Z3902,Z521,Z521⟩,⟨(R Z1321 u122 122),Z4161,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2067 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z745,Z3968,Z745,Z745⟩,Z1491,Z2345,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z952,(R Z4033 u27 27),Z952,Z952⟩,(R Z1612 u64 64),(R (R Z2589 u113 113) u122 122),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1001,Z4053,Z1001,Z1001⟩,(R u1 Z1653 1),Z2677⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3805,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1163,Z4117,Z1163,Z1163⟩,(R u6 Z1923 6),Z2801⟩,⟨⟨Z619,(R Z3922 u45 45),Z619,Z619⟩,(R Z1400 u27 27),(R u44 Z2175 44),(R u57 Z2923 57)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3989,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1522,Z2392,Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3617,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1048,(R (R Z4069 u27 27) u112 112),Z1048,Z1048⟩,Z1725,Z2713⟩,⟨⟨(R u65 Z405 65),Z3854,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1202,(R Z4133 u45 45),Z1202,Z1202⟩,(R u7 Z1965 7),Z2821⟩,⟨⟨(R u70 Z664 70),Z3939,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,(R u44 Z2232 44),(R u57 Z3123 57)⟩,⟨⟨Z880,Z4005,Z880,Z880⟩,Z1549,(R u44 Z2436 44),Z3375⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3696,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1086 70),Z4085,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1784,Z2755⟩,⟨⟨Z463,Z3879,Z463,Z463⟩,⟨(R u121 (R u89 Z1261 89) 121),Z4149,(R u121 (R u89 Z1261 89) 121),(R u121 (R u89 Z1261 89) 121)⟩,(R u71 Z2003 71),Z2846⟩,⟨⟨(R u7 Z706 7),(R Z3956 u100 100),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2317,Z3211⟩,⟨⟨Z928,Z4021,Z928,Z928⟩,Z1579,Z2548,Z3443⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3767,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1122 7),Z4101,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1874 u5 5) u45 45),Z2781⟩,⟨⟨Z554,Z3906,Z554,Z554⟩,⟨Z1354,Z4165,Z1354,Z1354⟩,(R u57 Z2080 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z760,Z3972,Z760,Z760⟩,Z1496,(R Z2354 u45 45),Z3292⟩,⟨⟨(R Z973 u52 52),Z4037,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1618,Z2594,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,Z4057,Z1009,Z1009⟩,(R u65 Z1679 65),Z2684⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3818,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1176,Z4121,Z1176,Z1176⟩,(R u70 Z1935 70),Z2806⟩,⟨⟨(R Z632 u69 69),Z3926,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1408,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z845,Z3993,Z845,Z845⟩,Z1528,Z2419,Z3324⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3633,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1056 u69 69),(R Z4073 u27 27),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1742 u100 100),Z2724⟩,⟨⟨Z424,Z3861,Z424,Z424⟩,⟨Z1212,(R Z4137 u45 45),Z1212,Z1212⟩,(R u7 Z1973 7),Z2833⟩,⟨⟨(R u70 Z673 70),Z3944,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1427,(R u44 Z2236 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z889,Z4009,Z889,Z889⟩,Z1562,(R u44 Z2448 44),Z3382⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3706,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1095 70),Z4089,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1795 u100 100),Z2760⟩,⟨⟨Z471,Z3883,Z471,Z471⟩,⟨(R (R Z1292 u25 25) u58 58),Z4153,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z2019,Z2853⟩,⟨⟨(R u71 Z721 71),Z3960,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,(R Z2326 u125 125),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z937,Z4025,Z937,Z937⟩,Z1584,(R (R Z2565 u52 52) u58 58),Z3470⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3775,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1129 7),(R (R Z4105 u100 100) u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,Z2785⟩,⟨⟨Z574,(R Z3910 u27 27),Z574,Z574⟩,(R u89 Z1362 89),Z2124,Z2892⟩,⟨⟨(R Z787 u112 112),Z3976,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1505,Z2363,Z3299⟩,⟨⟨(R Z977 u52 52),Z4041,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1626,(R (R Z2618 u52 52) u59 59),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1027 u5 5),Z4061,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1701,(R Z2694 u100 100)⟩,⟨⟨Z368,Z3828,Z368,Z368⟩,⟨Z1187,Z4125,Z1187,Z1187⟩,(R u70 Z1944 70),Z2812⟩,⟨⟨(R u6 Z642 6),Z3930,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1412,(R u44 Z2224 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z858,(R Z3997 u45 45),Z858,Z858⟩,Z1532,Z2424,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3645,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1065 6),Z4077,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,Z2742⟩,⟨⟨Z437,Z3866,Z437,Z437⟩,⟨(R u121 (R u89 Z1246 89) 121),(R Z4141 u112 112),(R u121 (R u89 Z1246 89) 121),(R u121 (R u89 Z1246 89) 121)⟩,(R u71 Z1988 71),Z2837⟩,⟨⟨(R u70 Z679 70),Z3948,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u25 25),(R u44 Z2240 44),Z3199⟩,⟨⟨Z896,Z4013,Z896,Z896⟩,Z1566,(R u57 Z2496 57),Z3388⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3746,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1102 70),(R Z4093 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u44 Z1801 44),Z2765⟩,⟨⟨Z507,Z3895,Z507,Z507⟩,⟨(R u89 Z1297 89),Z4157,(R u89 Z1297 89),(R u89 Z1297 89)⟩,Z2033,Z2857⟩,⟨⟨(R u71 Z729 71),(R Z3964 u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2340,Z3247⟩,⟨⟨Z947,Z4029,Z947,Z947⟩,Z1598,Z2580,Z3495⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3783,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1146 71),(R Z4109 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1895,Z2790⟩,⟨⟨(R Z578 u108 108),Z3914,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1387,(R Z2142 u58 58),Z2903⟩,⟨⟨(R u1 Z798 1),Z3980,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,(R Z2376 u112 112),Z3308⟩,⟨⟨Z986,Z4045,Z986,Z986⟩,Z1637,Z2627,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z998,Z4050,Z998,Z998⟩,(R u1 Z1647 1),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z312 71),Z3792,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1155 71),(R Z4114 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),Z2796⟩,⟨⟨Z610,Z3919,Z610,Z610⟩,Z1392,(R (R Z2168 u105 105) u122 122),Z2909⟩,⟨⟨(R Z814 u25 25),(R Z3985 u27 27),(R Z814 u25 25),(R Z814 u25 25)⟩,Z1518,Z2382,(R Z3316 u112 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3614,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1039,(R Z4066 u27 27),Z1039,Z1039⟩,Z1716,Z2700⟩,⟨⟨(R u65 Z396 65),Z3835,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1196,Z4130,Z1196,Z1196⟩,(R u70 Z1951 70),Z2818⟩,⟨⟨(R u6 Z651 6),Z3935,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,(R u44 Z2229 44),(R u57 Z3112 57)⟩,⟨⟨Z872,Z4002,Z872,Z872⟩,Z1538,(R Z2431 u112 112),Z3353⟩⟩,⟨⟨⟨Z163,Z3670,Z163,Z163⟩,⟨(R u6 Z1074 6),(R Z4082 u112 112),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1768,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z457,Z3876,Z457,Z457⟩,⟨(R u121 (R u89 Z1257 89) 121),(R Z4146 u112 112),(R u121 (R u89 Z1257 89) 121),(R u121 (R u89 Z1257 89) 121)⟩,(R u71 Z1999 71),Z2843⟩,⟨⟨(R u7 Z695 7),Z3953,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1462,Z2304,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z924 u27 27),Z4018,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1575,(R u57 Z2505 57),Z3417⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3761,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1116 7),Z4098,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,Z2771⟩,⟨⟨Z522,Z3903,Z522,Z522⟩,⟨(R u89 Z1349 89),Z4162,(R u89 Z1349 89),(R u89 Z1349 89)⟩,(R u57 Z2072 57),(R Z2882 u52 52)⟩,⟨⟨Z749,Z3969,Z749,Z749⟩,Z1492,Z2346,(R Z3261 u125 125)⟩,⟨⟨Z953,Z4034,Z953,Z953⟩,(R Z1613 u64 64),(R (R Z2591 u113 113) u122 122),Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3581,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1002,(R Z4054 u45 45),Z1002,Z1002⟩,(R u1 Z1655 1),Z2678⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3806,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1168,Z4118,Z1168,Z1168⟩,(R u6 Z1924 6),Z2802⟩,⟨⟨Z622,(R Z3923 u112 112),Z622,Z622⟩,Z1405,(R Z2196 u59 59),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z830 65),Z3990,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,Z2399,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3619,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1051 u69 69),(R Z4070 u27 27),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,Z2721⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3858,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨Z1204,(R Z4134 u45 45),Z1204,Z1204⟩,(R u7 Z1967 7),Z2823⟩,⟨⟨(R u70 Z667 70),Z3940,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R u44 Z2233 44),Z3158⟩,⟨⟨Z882,Z4006,Z882,Z882⟩,Z1550,Z2437,Z3376⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3697,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1089 70),Z4086,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1786,Z2756⟩,⟨⟨Z466,Z3880,Z466,Z466⟩,⟨(R u89 Z1263 89),Z4150,(R u89 Z1263 89),(R u89 Z1263 89)⟩,(R u71 Z2004 71),Z2847⟩,⟨⟨(R u71 Z714 71),Z3957,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u89 Z1471 89),(R (R Z2323 u105 105) u125 125),Z3231⟩,⟨⟨Z929,Z4022,Z929,Z929⟩,Z1581,Z2551,Z3445⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3769,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1124 7),(R Z4102 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1879,Z2782⟩,⟨⟨Z556,Z3907,Z556,Z556⟩,⟨Z1356,Z4166,Z1356,Z1356⟩,(R Z2086 u45 45),Z2886⟩,⟨⟨Z761,Z3973,Z761,Z761⟩,Z1497,Z2360,Z3294⟩,⟨⟨(R Z974 u52 52),Z4038,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1620,Z2607,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1013,Z4058,Z1013,Z1013⟩,(R (R Z1687 u105 105) u113 113),Z2686⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3823,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1181,Z4122,Z1181,Z1181⟩,(R u70 Z1938 70),Z2807⟩,⟨⟨Z633,Z3927,Z633,Z633⟩,Z1409,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3096⟩,⟨⟨Z847,Z3994,Z847,Z847⟩,Z1529,Z2420,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1057,(R Z4074 u27 27),Z1057,Z1057⟩,(R Z1743 u100 100),Z2726⟩,⟨⟨Z427,Z3862,Z427,Z427⟩,⟨Z1213,(R Z4138 u45 45),Z1213,Z1213⟩,(R u7 Z1976 7),Z2834⟩,⟨⟨(R u70 Z674 70),Z3945,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R u44 Z2237 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z892,Z4010,Z892,Z892⟩,Z1563,(R Z2459 u64 64),Z3384⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3710,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1097 70),(R Z4090 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1796 u100 100),Z2761⟩,⟨⟨Z472,Z3884,Z472,Z472⟩,⟨(R (R Z1293 u25 25) u58 58),Z4154,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2023,Z2854⟩,⟨⟨(R u71 Z723 71),(R Z3961 u45 45),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1483,(R (R Z2327 u105 105) u125 125),(R Z3237 u59 59)⟩,⟨⟨Z939,Z4026,Z939,Z939⟩,Z1585,(R Z2566 u58 58),Z3472⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3776,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1139 71),(R Z4106 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,Z2786⟩,⟨⟨(R Z575 u108 108),Z3911,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1373 u123 123),(R u44 Z2128 44),Z2894⟩,⟨⟨(R Z789 u112 112),Z3977,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1509,Z2365,Z3301⟩,⟨⟨Z979,Z4042,Z979,Z979⟩,Z1634,(R (R Z2619 u52 52) u59 59),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1028 u5 5),Z4062,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1705,(R Z2696 u100 100)⟩,⟨⟨(R u1 Z370 1),Z3829,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1190,Z4126,Z1190,Z1190⟩,(R u70 Z1946 70),Z2813⟩,⟨⟨(R u6 Z644 6),Z3931,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1413,(R u44 Z2225 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z860,(R Z3998 u45 45),Z860,Z860⟩,Z1533,Z2425,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3651,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1067 6),(R Z4078 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1749,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z440,Z3868,Z440,Z440⟩,⟨(R u121 (R u89 Z1249 89) 121),(R Z4142 u112 112),(R u121 (R u89 Z1249 89) 121),(R u121 (R u89 Z1249 89) 121)⟩,(R u71 Z1991 71),Z2838⟩,⟨⟨Z682,(R Z3949 u27 27),Z682,Z682⟩,(R u89 Z1455 89),(R u44 Z2241 44),Z3200⟩,⟨⟨Z898,Z4014,Z898,Z898⟩,Z1567,(R u57 Z2497 57),Z3390⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3749,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1103 70),(R Z4094 u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u44 Z1804 44),Z2766⟩,⟨⟨Z510,Z3896,Z510,Z510⟩,⟨(R u89 Z1298 89),Z4158,(R u89 Z1298 89),(R u89 Z1298 89)⟩,Z2034,Z2858⟩,⟨⟨(R u71 Z730 71),Z3965,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2341,Z3257⟩,⟨⟨Z948,Z4030,Z948,Z948⟩,(R Z1609 u64 64),Z2583,Z3498⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3784,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1148 71),(R Z4110 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),Z2791⟩,⟨⟨(R Z579 u108 108),(R Z3915 u100 100),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1388,Z2161,Z2904⟩,⟨⟨(R u1 Z802 1),Z3981,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,(R Z2377 u112 112),(R Z3311 u112 112)⟩,⟨⟨Z987,Z4046,Z987,Z987⟩,Z1638,(R (R Z2641 u113 113) u123 123),Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,(R Z4051 u100 100),Z999,Z999⟩,(R u1 Z1649 1),Z2674⟩,⟨⟨(R u71 Z313 71),Z3801,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1156 71),(R Z4115 u112 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),Z2797⟩,⟨⟨Z613,Z3920,Z613,Z613⟩,Z1393,(R (R Z2169 u108 108) u122 122),Z2910⟩,⟨⟨(R u65 Z821 65),(R Z3986 u27 27),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,Z2388,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3615,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1043,(R Z4067 u27 27),Z1043,Z1043⟩,Z1718,Z2704⟩,⟨⟨(R u65 Z399 65),Z3837,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1198,Z4131,Z1198,Z1198⟩,Z1952,Z2819⟩,⟨⟨(R u6 Z653 6),Z3936,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,(R u44 Z2230 44),(R u57 Z3116 57)⟩,⟨⟨Z875,Z4003,Z875,Z875⟩,Z1543,(R Z2432 u112 112),Z3372⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3672,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u6 Z1076 6),Z4083,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,Z2753⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,⟨(R u121 (R u89 Z1258 89) 121),Z4147,(R u121 (R u89 Z1258 89) 121),(R u121 (R u89 Z1258 89) 121)⟩,(R u71 Z2000 71),Z2844⟩,⟨⟨(R u7 Z700 7),Z3954,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u89 Z1465 89),Z2306,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z925,Z4019,Z925,Z925⟩,Z1576,Z2511,Z3418⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3762,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1118 7),Z4099,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1853,Z2776⟩,⟨⟨Z526,Z3904,Z526,Z526⟩,⟨(R u89 Z1350 89),Z4163,(R u89 Z1350 89),(R u89 Z1350 89)⟩,(R u57 Z2074 57),(R Z2883 u64 64)⟩,⟨⟨Z755,Z3970,Z755,Z755⟩,Z1493,Z2348,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z956,Z4035,Z956,Z956⟩,Z1614,(R (R Z2592 u113 113) u122 122),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,(R Z4055 u112 112),Z1003,Z1003⟩,(R u65 Z1670 65),Z2680⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3816,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1170,Z4119,Z1170,Z1170⟩,(R u6 Z1925 6),Z2803⟩,⟨⟨Z625,(R Z3924 u112 112),Z625,Z625⟩,Z1406,Z2214,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),(R Z3991 u100 100),(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1525,Z2401,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3620,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1053 u69 69),(R Z4071 u27 27),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2722⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3859,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨Z1207,(R Z4135 u45 45),Z1207,Z1207⟩,(R u7 Z1968 7),Z2824⟩,⟨⟨(R u70 Z668 70),Z3942,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1422,(R u44 Z2234 44),Z3167⟩,⟨⟨Z884,Z4007,Z884,Z884⟩,(R Z1555 u27 27),(R u44 Z2440 44),Z3378⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3701,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1091 70),Z4087,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1789,Z2758⟩,⟨⟨Z468,Z3881,Z468,Z468⟩,⟨Z1269,Z4151,Z1269,Z1269⟩,Z2005,Z2849⟩,⟨⟨(R u71 Z717 71),Z3958,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),(R Z2324 u105 105),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z931,(R Z4023 u45 45),Z931,Z931⟩,Z1582,(R (R Z2562 u52 52) u58 58),Z3446⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3773,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1126 7),(R Z4103 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1880,Z2783⟩,⟨⟨Z558,Z3908,Z558,Z558⟩,⟨(R u89 Z1359 89),Z4167,(R u89 Z1359 89),(R u89 Z1359 89)⟩,Z2117,Z2887⟩,⟨⟨Z771,Z3974,Z771,Z771⟩,Z1499,Z2361,Z3295⟩,⟨⟨(R Z975 u52 52),(R Z4039 u45 45),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1622,(R (R Z2615 u52 52) u59 59),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z4059,Z1022,Z1022⟩,Z1693,Z2688⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3826,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1184,(R Z4123 u45 45),Z1184,Z1184⟩,(R u70 Z1940 70),Z2808⟩,⟨⟨(R u6 Z635 6),Z3928,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1410,(R (R Z2221 u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z854,Z3995,Z854,Z854⟩,Z1530,Z2421,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3642,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1060 6),(R Z4075 u27 27),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1744,Z2729⟩,⟨⟨Z431,Z3863,Z431,Z431⟩,⟨Z1214,(R Z4139 u45 45),Z1214,Z1214⟩,(R u7 Z1977 7),Z2835⟩,⟨⟨(R u70 Z676 70),Z3946,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u25 25),(R u44 Z2238 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z894,Z4011,Z894,Z894⟩,Z1564,(R u57 Z2490 57),Z3385⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3719,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1099 70),Z4091,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1797 u100 100),Z2762⟩,⟨⟨Z504,Z3885,Z504,Z504⟩,⟨(R (R Z1294 u25 25) u58 58),Z4155,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z2025,Z2855⟩,⟨⟨(R u71 Z726 71),(R Z3962 u45 45),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1484,(R (R Z2328 u105 105) u125 125),Z3245⟩,⟨⟨Z942,Z4027,Z942,Z942⟩,Z1586,(R (R Z2567 u52 52) u58 58),Z3477⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3778,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1142 71),(R Z4107 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1890,Z2787⟩,⟨⟨(R Z576 u108 108),Z3912,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1375,(R u44 Z2130 44),Z2896⟩,⟨⟨(R Z790 u112 112),Z3978,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1510,Z2372,Z3303⟩,⟨⟨Z981,Z4043,Z981,Z981⟩,Z1635,(R Z2620 u59 59),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R Z4063 u27 27),Z1032,Z1032⟩,Z1707,(R Z2697 u100 100)⟩,⟨⟨(R u1 Z373 1),Z3830,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1191,Z4127,Z1191,Z1191⟩,(R u70 Z1947 70),Z2814⟩,⟨⟨(R u6 Z647 6),Z3932,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1414,(R u44 Z2226 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z863,(R Z3999 u112 112),Z863,Z863⟩,Z1534,Z2427,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3654,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1069 6),Z4079,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1752,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z443,Z3873,Z443,Z443⟩,⟨(R u121 (R u89 Z1251 89) 121),(R Z4143 u112 112),(R u121 (R u89 Z1251 89) 121),(R u121 (R u89 Z1251 89) 121)⟩,(R u71 Z1993 71),Z2839⟩,⟨⟨Z686,(R Z3950 u27 27),Z686,Z686⟩,Z1457,(R u44 Z2242 44),Z3204⟩,⟨⟨Z902,Z4015,Z902,Z902⟩,Z1569,(R u57 Z2499 57),Z3412⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3756,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1105,Z4095,Z1105,Z1105⟩,(R u44 Z1810 44),Z2767⟩,⟨⟨Z516,Z3897,Z516,Z516⟩,⟨(R u89 Z1303 89),Z4159,(R u89 Z1303 89),(R u89 Z1303 89)⟩,(R (R Z2059 u100 100) u112 112),Z2859⟩,⟨⟨(R u71 Z732 71),Z3966,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2342,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z950,Z4031,Z950,Z950⟩,(R Z1610 u64 64),Z2586,Z3500⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3786,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1150 71),(R Z4111 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1901 u69 69),Z2792⟩,⟨⟨Z580,(R Z3916 u100 100),Z580,Z580⟩,Z1389,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2906⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,(R Z2378 u112 112),(R Z3313 u112 112)⟩,⟨⟨Z992,Z4047,Z992,Z992⟩,Z1639,(R (R Z2642 u113 113) u123 123),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1000,Z4052,Z1000,Z1000⟩,(R u1 Z1650 1),Z2675⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3803,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1158,Z4116,Z1158,Z1158⟩,(R u6 Z1920 6),Z2800⟩,⟨⟨Z616,(R Z3921 u45 45),Z616,Z616⟩,Z1395,Z2170,Z2911⟩,⟨⟨(R u65 Z824 65),Z3987,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,Z2390,Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3616,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1045,(R (R Z4068 u27 27) u45 45),Z1045,Z1045⟩,Z1724,Z2707⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3839,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨Z1200,(R (R Z4132 u45 45) u112 112),Z1200,Z1200⟩,Z1958,Z2820⟩,⟨⟨(R u70 Z661 70),Z3938,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,(R u44 Z2231 44),(R u57 Z3118 57)⟩,⟨⟨Z878,Z4004,Z878,Z878⟩,Z1544,(R Z2433 u112 112),Z3373⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3689,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u6 Z1077 6),Z4084,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,Z2754⟩,⟨⟨Z460,Z3878,Z460,Z460⟩,⟨(R u121 (R u89 Z1260 89) 121),Z4148,(R u121 (R u89 Z1260 89) 121),(R u121 (R u89 Z1260 89) 121)⟩,(R u71 Z2002 71),Z2845⟩,⟨⟨(R u7 Z701 7),(R Z3955 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u89 Z1466 89),Z2311,(R Z3210 u122 122)⟩,⟨⟨Z926,(R Z4020 u100 100),Z926,Z926⟩,Z1578,Z2541,Z3441⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3763,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1120 7),Z4100,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1858,Z2780⟩,⟨⟨Z527,Z3905,Z527,Z527⟩,⟨(R u89 Z1351 89),Z4164,(R u89 Z1351 89),(R u89 Z1351 89)⟩,(R u57 Z2078 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z758,Z3971,Z758,Z758⟩,Z1494,(R Z2351 u45 45),Z3291⟩,⟨⟨Z962,(R Z4036 u100 100),Z962,Z962⟩,Z1617,(R Z2593 u122 122),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3583,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z4056,Z1004,Z1004⟩,(R u65 Z1673 65),Z2682⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3817,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1174,Z4120,Z1174,Z1174⟩,Z1926,Z2805⟩,⟨⟨(R Z627 u69 69),Z3925,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1407,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3052⟩,⟨⟨(R u89 (R u65 Z835 65) 89),(R Z3992 u100 100),(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1526,(R Z2404 u45 45),Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3632,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1055 u69 69),(R Z4072 u27 27),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1741 u100 100),Z2723⟩,⟨⟨Z421,Z3860,Z421,Z421⟩,⟨Z1210,(R Z4136 u45 45),Z1210,Z1210⟩,(R u7 Z1971 7),Z2829⟩,⟨⟨(R u70 Z670 70),Z3943,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1424,(R u44 Z2235 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z886,Z4008,Z886,Z886⟩,Z1561,(R u44 Z2446 44),Z3380⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3703,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1093 70),Z4088,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1794 u100 100),Z2759⟩,⟨⟨Z469,Z3882,Z469,Z469⟩,⟨(R (R Z1291 u25 25) u58 58),Z4152,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z2017,Z2850⟩,⟨⟨(R u71 Z720 71),Z3959,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,(R (R Z2325 u105 105) u125 125),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z933,(R Z4024 u112 112),Z933,Z933⟩,Z1583,(R (R Z2563 u52 52) u58 58),Z3469⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3774,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1127 7),(R (R Z4104 u45 45) u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,Z2784⟩,⟨⟨Z564,(R Z3909 u27 27),Z564,Z564⟩,(R u89 Z1360 89),(R u44 Z2121 44),Z2890⟩,⟨⟨Z777,Z3975,Z777,Z777⟩,Z1500,Z2362,Z3297⟩,⟨⟨(R Z976 u52 52),(R Z4040 u112 112),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1623,(R (R Z2616 u52 52) u59 59),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1025 u5 5),Z4060,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1699,Z2691⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3827,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1186,(R Z4124 u112 112),Z1186,Z1186⟩,(R u70 Z1941 70),Z2811⟩,⟨⟨(R u6 Z638 6),Z3929,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1411,(R (R Z2222 u105 105) u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z856,Z3996,Z856,Z856⟩,Z1531,Z2422,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3644,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1063 6),(R Z4076 u27 27),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1745 u100 100),Z2736⟩,⟨⟨Z433,Z3864,Z433,Z433⟩,⟨Z1215,(R Z4140 u112 112),Z1215,Z1215⟩,(R u7 Z1978 7),Z2836⟩,⟨⟨(R u70 Z677 70),Z3947,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u25 25),(R u44 Z2239 44),Z3198⟩,⟨⟨Z895,Z4012,Z895,Z895⟩,Z1565,(R u57 Z2493 57),Z3386⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3725,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1100 70),Z4092,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1800,Z2764⟩,⟨⟨Z506,Z3886,Z506,Z506⟩,⟨(R Z1295 u58 58),Z4156,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2028,Z2856⟩,⟨⟨(R u71 Z727 71),(R Z3963 u112 112),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,Z2329,Z3246⟩,⟨⟨Z945,Z4028,Z945,Z945⟩,Z1587,Z2579,Z3491⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3780,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1144 71),(R Z4108 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1892,Z2788⟩,⟨⟨(R Z577 u108 108),Z3913,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1386,(R u44 Z2132 44),Z2902⟩,⟨⟨(R u1 Z795 1),Z3979,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,Z2374,Z3305⟩,⟨⟨Z982,Z4044,Z982,Z982⟩,Z1636,Z2626,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3610,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1034,(R Z4064 u27 27),Z1034,Z1034⟩,Z1710,(R Z2698 u100 100)⟩,⟨⟨(R u1 Z377 1),Z3832,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1193,Z4128,Z1193,Z1193⟩,(R u70 Z1949 70),Z2815⟩,⟨⟨(R u6 Z648 6),Z3933,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,(R u44 Z2227 44),(R u57 Z3106 57)⟩,⟨⟨Z866,(R Z4000 u112 112),Z866,Z866⟩,Z1536,(R Z2429 u112 112),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1071 6),Z4080,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1754,(R Z2750 u125 125)⟩,⟨⟨Z451,Z3874,Z451,Z451⟩,⟨(R u121 (R u89 Z1252 89) 121),(R Z4144 u112 112),(R u121 (R u89 Z1252 89) 121),(R u121 (R u89 Z1252 89) 121)⟩,(R u71 Z1994 71),Z2840⟩,⟨⟨(R u7 Z688 7),Z3951,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u89 Z1459 89),(R u44 Z2243 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z905,Z4016,Z905,Z905⟩,Z1570,(R u57 Z2502 57),Z3413⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3757,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1110,Z4096,Z1110,Z1110⟩,(R u44 Z1814 44),Z2768⟩,⟨⟨Z519,Z3901,Z519,Z519⟩,⟨Z1312,Z4160,Z1312,Z1312⟩,(R (R Z2063 u100 100) u112 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z739,Z3967,Z739,Z739⟩,Z1490,Z2343,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z951,Z4032,Z951,Z951⟩,(R Z1611 u64 64),(R (R Z2588 u113 113) u122 122),Z3501⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3787,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1152 71),(R Z4112 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),Z2793⟩,⟨⟨Z583,Z3917,Z583,Z583⟩,Z1390,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2907⟩,⟨⟨(R u1 Z808 1),Z3983,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R Z2379 u112 112),(R Z3314 u112 112)⟩,⟨⟨Z993,(R Z4048 u27 27),Z993,Z993⟩,Z1640,(R (R Z2644 u113 113) u123 123),Z3551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438600 ok2438600)
