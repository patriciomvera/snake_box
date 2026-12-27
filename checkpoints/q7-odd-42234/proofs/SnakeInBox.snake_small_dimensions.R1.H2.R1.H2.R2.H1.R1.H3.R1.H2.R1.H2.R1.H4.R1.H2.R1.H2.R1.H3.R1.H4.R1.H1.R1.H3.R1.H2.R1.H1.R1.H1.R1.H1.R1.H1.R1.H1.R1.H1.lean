import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192107241) (lf 286739) (lf 286739)) (node (lf 10994736881380318609451) (lf 100067638165556) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14161633475) (lf 122610379350227)) (node (node (lf 810733705035423890) (lf 3178765) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 131954281685166) (lf 123159664394326) (lf 131954281685166) (lf 131954281685166)) (lf 128107132035271) (lf 14967070935)) (node (node (lf 102815008792731) (lf 3277117) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542169) (lf 14027448519) (lf 1044961022799544484)) (node (node (lf 106113677910173) (lf 3424615) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971885) (lf 121510330671253) (lf 59930565189709))) (node (node (node (lf 1679517) (lf 1859795) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 116560447045686) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 68725718605909)) (node (node (lf 118208171548823) (lf 3227925) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550856883) (lf 138553498501216) (lf 12550856883) (lf 12550856883)) (lf 50033081294923) (lf 123710025212121)) (node (node (lf 4093878299) (lf 3342663) (lf 4093878299) (lf 4093878299)) (lf 105016045559987) (lf 12396716465226540220488) (lf 131407143297191)) (node (node (lf 2886000675) (lf 3539313) (lf 2886000675) (lf 2886000675)) (lf 106115691405487) (lf 122610110882003) (lf 130307900350637))) (node (node (node (lf 5570256915) (lf 1711436585126035516) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 139103053766861)) (node (node (lf 84628054252200188107210760) (lf 3522847) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101716973740181) (lf 1053955576194228418) (lf 7181492323)) (node (node (lf 14832345237) (lf 3473749) (lf 14832345237) (lf 14832345237)) (lf 35738222026805) (lf 5704933395) (lf 15638257865)) (node (node (lf 55528894341157) (lf 3506557) (lf 55528894341157) (lf 55528894341157)) (lf 35738356162593) (lf 53332287348809) (lf 1957999))) (node (node (node (lf 46732801122323) (lf 3195139) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (lf 127008023109831) (lf 53332690034767)) (node (node (lf 7969822190145161576596) (lf 3375413) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437233557518980268054) (lf 15906513101) (lf 59930162520133)) (node (node (lf 14966595743) (lf 3342687) (lf 14966595743) (lf 14966595743)) (lf 95507501207548606221221916) (lf 1744981) (lf 130307900334251)) (node (node (lf 100617059360931) (lf 131951596797976) (lf 100617059360931) (lf 100617059360931)) (lf 869298094524989600) (lf 15101272277) (lf 131407411994831)))) (node (node (node (node (lf 1335443) (lf 132507192074417) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 122610245066907)) (node (node (lf 954862087519273109) (lf 3293453) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (lf 128107132035269) (lf 14967038111)) (node (node (lf 120409073885339) (lf 3440961) (lf 120409073885339) (lf 120409073885339)) (lf 12953526455) (lf 14966972619) (lf 57731273482311)) (node (node (lf 123705863938201) (lf 3391851) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401697948) (lf 990909030104334484) (lf 62129722662989))) (node (node (node (lf 647215) (lf 15638143161) (lf 647215) (lf 647215)) (node (lf 7315234853) (lf 125356540198966) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 68725987057741)) (node (node (lf 118209782145171) (lf 3227927) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 138553766936676) (lf 12550824083) (lf 12550824083)) (lf 12175256455500821782594) (lf 123709890961617)) (node (node (lf 4093878293) (lf 3457353) (lf 4093878293) (lf 4093878293)) (lf 103916399648923) (lf 132506252353743) (lf 1071984270166769830)) (node (node (lf 11208532131) (lf 3473779) (lf 11208532131) (lf 11208532131)) (lf 12953575607) (lf 122609976631495) (lf 132507057823949))) (node (node (node (lf 12013707411) (lf 16980476092) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 109964048269376) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 123709890928797)) (node (node (lf 119307280507029) (lf 3522851) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447573) (lf 5167996997) (lf 7181459491)) (node (node (lf 2214846491) (lf 3408215) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 6107586627) (lf 16175145161)) (node (node (lf 125906229436579) (lf 98966247473176) (lf 125906229436579) (lf 125906229436579)) (lf 11806208975238779502624) (lf 53332287332377) (lf 62129856897071))) (node (node (node (lf 46732801187861) (lf 3293443) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (lf 1035945575865442498) (lf 52232909938767)) (node (node (lf 1269787) (lf 3506485) (lf 1269787) (lf 1269787)) (lf 105015777091751) (lf 8707854109071898132676) (lf 13134550210374361710628)) (node (node (lf 12819095703) (lf 3473761) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 12544200349672429731908) (lf 129207851638955)) (node (node (lf 100067236438178) (lf 1523770) (lf 100067236438178) (lf 100067236438178)) (lf 6644342851) (lf 15101272265) (lf 16040911023)))) (node (node (node (node (lf 1122313) (lf 1085498367919587504) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 125356405981236) (lf 129205167055019) (lf 129205167055019)) (lf 55531042021443) (lf 999920078253801626)) (node (node (lf 47830836387863) (lf 3244303) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405347) (lf 126458467762266) (lf 3691405347) (lf 3691405347)) (lf 128107132035209) (lf 53332690018385)) (node (node (lf 120409073868947) (lf 3547567) (lf 120409073868947) (lf 120409073868947)) (lf 12953526425) (lf 16040845519) (lf 13208337187768711561254)) (node (node (lf 1008911880453079196) (lf 3285391) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1564735) (lf 52232641470535) (lf 68726792429645))) (node (node (node (lf 1695919) (lf 15571026104) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 138550679928886) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 105181121531399715726917660)) (node (node (lf 963870386017198226) (lf 3490073) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 29140480991253) (lf 131957099724906) (lf 29140480991253) (lf 29140480991253)) (lf 120410282221763) (lf 1013431976714698912)) (node (node (lf 10805813403) (lf 3244363) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 1008921229322191048) (lf 57731273498697)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (lf 105015911309471) (lf 999917878962176150) (lf 139104127590605))) (node (node (node (lf 14161207443) (lf 16040845503) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 123158187999296) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 139103053717661)) (node (node (lf 119309428007063) (lf 3309863) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163571348) (lf 7315497029) (lf 15369789603)) (node (node (lf 6375596059) (lf 3539287) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 14295916739) (lf 59930565173323)) (node (node (lf 125356406513826) (lf 109961363914776) (lf 125356406513826) (lf 125356406513826)) (lf 106115691389105) (lf 14564384981) (lf 16175194347))) (node (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446959) (lf 119860995244116) (lf 62126769446959) (lf 62126769446959)) (lf 57729259987013) (lf 15101321435)) (node (node (lf 50029725442067) (lf 3424567) (lf 50029725442067) (lf 50029725442067)) (lf 855785096552530070) (lf 6376005711) (lf 128108474425509)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 12544200349672429617172) (lf 1062978719843958954)) (node (node (lf 1400875) (lf 1753174) (lf 1400875) (lf 1400875)) (lf 97322144410151951708749891) (lf 8265118743802991411352) (lf 62129856946225)))) (node (node (node (node (lf 1638537) (lf 811091) (lf 1638537) (lf 1638537)) (node (lf 1053944579064430763) (lf 138550545711156) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042086981) (lf 53332555817045)) (node (node (lf 10256632915856673923090) (lf 3490067) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12282405043) (lf 125359358771296) (lf 12282405043) (lf 12282405043)) (lf 8560262138234951729288) (lf 12986944728738600517664)) (node (node (lf 981886983952621714) (lf 3227973) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064487963) (lf 62128917192783) (lf 128108608643271)) (node (node (lf 2617548835) (lf 3441009) (lf 2617548835) (lf 2617548835)) (lf 35738356211759) (lf 12617996333166656897046) (lf 132507057873101))) (node (node (node (lf 1812111379) (lf 208915598770268) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 117660227125306) (lf 15906250925) (lf 15906250925)) (lf 1026937276964839618) (lf 123709890977949)) (node (node (lf 18143619768341) (lf 3244315) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 129206509461699) (lf 6913040483)) (node (node (lf 10805813397) (lf 3342673) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 1728595) (lf 15638257893)) (node (node (lf 8338730055520019054755) (lf 3391869) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819292335) (lf 1777753) (lf 8855504637150434525356))) (node (node (node (lf 1220629) (lf 15973728446) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 131954281152576) (lf 11879702695) (lf 11879702695)) (lf 127008023060679) (lf 9298167940976811278492)) (node (node (lf 119309428007061) (lf 3260715) (lf 119309428007061) (lf 119309428007061)) (lf 1499191) (lf 14832738507) (lf 15772442819)) (node (node (lf 86441664369572614550798358) (lf 3490139) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311917) (lf 14430134419) (lf 13355938164705535279146)) (node (node (lf 56628540137507) (lf 123155503644696) (lf 56628540137507) (lf 56628540137507)) (lf 869299194305118384) (lf 14564384969) (lf 132507192058031))) (node (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 128657088397396) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485877768) (lf 123710025162911)) (node (node (lf 50031738740763) (lf 3359035) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 6375989319) (lf 128108474179749)) (node (node (lf 53328528777241) (lf 3506533) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138589) (lf 117112149942421) (lf 68727060930667)) (node (node (lf 58827831894059) (lf 1884262) (lf 58827831894059) (lf 58827831894059)) (lf 15235326147) (lf 52232909905947) (lf 111225344864161882050265136))))) (node (node (node (node (node (lf 548883) (lf 132507192107217) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 102266661453876) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 122610379350219)) (node (node (lf 954848893111279762) (lf 3195149) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 131954281685164) (lf 125358687682646) (lf 131954281685164) (lf 131954281685164)) (lf 128107668906183) (lf 14967070927)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 14966989007) (lf 1062975421309026468)) (node (node (lf 123705863954589) (lf 3457383) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971869) (lf 990910679573217476) (lf 59930565189677))) (node (node (node (lf 1679533) (lf 1859763) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 117659958689846) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 53332555767885)) (node (node (lf 118209782161559) (lf 3277077) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388643) (lf 126459138850916) (lf 12282388643) (lf 12282388643)) (lf 58829979623499) (lf 123710025212113)) (node (node (lf 2214830101) (lf 3375433) (lf 2214830101) (lf 2214830101)) (lf 105016045559979) (lf 12396716473473078771788) (lf 1071984270166999238)) (node (node (lf 3422871587) (lf 3359091) (lf 3422871587) (lf 3422871587)) (lf 12953575611) (lf 119311441748119) (lf 139104127639757))) (node (node (node (lf 82814444134824463330082835) (lf 1711436585126035516) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 139103053766813)) (node (node (lf 84628054252200188107194376) (lf 3178785) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103915996995749) (lf 1053962173398221003) (lf 6913024067)) (node (node (lf 14832607389) (lf 3490133) (lf 14832607389) (lf 14832607389)) (lf 35738222026797) (lf 6107619411) (lf 16175145189)) (node (node (lf 1315106069726666786) (lf 3539325) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 35737953509409) (lf 53332287348761) (lf 62129856929895))) (node (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (lf 963883583378350274) (lf 53332690034719)) (node (node (lf 7969822186296669536392) (lf 3391797) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579116744491030) (lf 14832738501) (lf 59930162520101)) (node (node (lf 10671579287) (lf 3375457) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919622172) (lf 48933972369477) (lf 131407411962059)) (node (node (lf 127005338427555) (lf 138548666662936) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 14564368585) (lf 16040943823)))) (node (node (node (node (lf 1597587) (lf 132507057856721) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 122610245001371)) (node (node (lf 1237015) (lf 3326221) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 138552827412566) (lf 3557187619) (lf 3557187619)) (lf 128107668906181) (lf 8265145767599913156766)) (node (node (lf 102815008776339) (lf 3473729) (lf 102815008776339) (lf 102815008776339)) (lf 12416639129) (lf 16040714443) (lf 61029808365639)) (node (node (lf 123708011454621) (lf 3441003) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401632412) (lf 990910679573102740) (lf 62129722662957))) (node (node (node (lf 148439304618014) (lf 1900760) (lf 148439304618014) (lf 148439304618014)) (node (lf 7315365933) (lf 126456051843126) (lf 7315365933) (lf 7315365933)) (lf 117111747322053) (lf 68725987057693)) (node (node (lf 118209782210711) (lf 3277079) (lf 118209782210711) (lf 118209782210711)) (node (lf 6863008549520194945170) (lf 128658296356966) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12175328513094859710530) (lf 123709890961569)) (node (node (lf 6241361941) (lf 3490121) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 123709085556937) (lf 1071983720075411622)) (node (node (lf 11476967587) (lf 3506547) (lf 11476967587) (lf 11476967587)) (lf 12953575599) (lf 122609976631447) (lf 132507057823917))) (node (node (node (lf 14161191059) (lf 16980345020) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 116561118134336) (lf 3154468903) (lf 3154468903)) (lf 12027664488512367419458) (lf 139103322218701)) (node (node (lf 101715631349911) (lf 3178789) (lf 101715631349911) (lf 101715631349911)) (lf 101716973625493) (lf 5436448837) (lf 15504023779)) (node (node (lf 2214846487) (lf 3424599) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 6107586579) (lf 1080992019110461640)) (node (node (lf 125906229502117) (lf 100065759117336) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238511067168) (lf 48933972287513) (lf 61030076833871))) (node (node (node (lf 10182836931263069331474) (lf 3326211) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8781505959783715651750) (lf 131954818023496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 52232909938719)) (node (node (lf 32437673631771) (lf 3522869) (lf 32437673631771) (lf 32437673631771)) (lf 105015777091735) (lf 1695823) (lf 13134568226422339960868)) (node (node (lf 14966579351) (lf 3490145) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 12544200349672429731860) (lf 1071986469458690250)) (node (node (lf 126455515504802) (lf 1572928) (lf 126455515504802) (lf 126455515504802)) (lf 5033746499) (lf 123709622395033) (lf 8855513644349823500462)))) (node (node (node (node (lf 17716936713) (lf 1085498367919390896) (lf 17716936713) (lf 17716936713)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (lf 46734412161093) (lf 990912328639266970)) (node (node (lf 47832447000599) (lf 3260687) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405331) (lf 128657491050586) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443769540) (lf 53332689952801)) (node (node (lf 837756402579759250) (lf 3457347) (lf 837756402579759250) (lf 837756402579759250)) (lf 864792845495992472) (lf 8781650092566125297862) (lf 13208364209916567142438)) (node (node (lf 1008911880453079192) (lf 3342703) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 35738356244535) (lf 52232641470487) (lf 110016382146554406048989228))) (node (node (node (lf 13825851550) (lf 15571026104) (lf 13825851550) (lf 13825851550)) (node (lf 15906218155) (lf 105565599039546) (lf 15906218155) (lf 15906218155)) (lf 954875284611965122) (lf 123709890978005)) (node (node (lf 963870386419859607) (lf 3522841) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11363464596172608782372) (lf 138554169589866) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 1013431976446263456)) (node (node (lf 10537361557) (lf 3260747) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 1080978823360118984) (lf 62129454243913)) (node (node (lf 12013854883) (lf 3187075) (lf 12013854883) (lf 12013854883)) (lf 12819325111) (lf 972895731106496662) (lf 139104127590573))) (node (node (node (lf 12013756563) (lf 1949918) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 125357211287616) (lf 7449600047) (lf 7449600047)) (lf 127007083520195) (lf 9298167940976811344076)) (node (node (lf 101715631349909) (lf 3162411) (lf 101715631349909) (lf 101715631349909)) (lf 828761849185206420) (lf 7315628109) (lf 15772475619)) (node (node (lf 4228112407) (lf 3359067) (lf 4228112407) (lf 4228112407)) (lf 35738221977645) (lf 14295916691) (lf 13355938164705535475786)) (node (node (lf 125356406571173) (lf 116558433779736) (lf 125356406571173) (lf 125356406571173)) (lf 106115691389089) (lf 119311441764505) (lf 132507192090831))) (node (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 123159530176596) (lf 62126769446957) (lf 62126769446957)) (lf 40136939708425) (lf 123710025195679)) (node (node (lf 50031738724379) (lf 3473719) (lf 50031738724379) (lf 50031738724379)) (lf 828762948696850582) (lf 5302214727) (lf 130307497681093)) (node (node (lf 35736342749209) (lf 3391845) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021037) (lf 119311307530437) (lf 1071985919098699946)) (node (node (lf 58827026571307) (lf 1785946) (lf 58827026571307) (lf 58827026571307)) (lf 13356277955) (lf 1794139) (lf 62129722499121)))) (node (node (node (node (lf 630829) (lf 811059) (lf 630829) (lf 630829)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 11953868503918762827842) (lf 68725987057755)) (node (node (lf 10256777031044749778962) (lf 3522835) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12550840499) (lf 126458870415456) (lf 12550840499) (lf 12550840499)) (lf 8560262142083443769480) (lf 12986944728738600452128)) (node (node (lf 1286173) (lf 3342661) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 62127843418185) (lf 131407277777095)) (node (node (lf 2885984291) (lf 3457393) (lf 2885984291) (lf 2885984291)) (lf 35738356211743) (lf 12617969311018801217558) (lf 132507057873069))) (node (node (node (lf 3422724115) (lf 208915598770236) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 119859250413626) (lf 12684992677) (lf 12684992677)) (lf 1026937276964864197) (lf 121510733455565)) (node (node (lf 13745439023113) (lf 3277083) (lf 13745439023113) (lf 13745439023113)) (lf 11363464596172608667668) (lf 129207314800843) (lf 7181475939)) (node (node (lf 12684894365) (lf 3375445) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 5839167571) (lf 128108608659657)) (node (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (lf 12819292319) (lf 53332287348821) (lf 9298240007368015970476))) (node (node (node (lf 29138736029715) (lf 15973728446) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 138551351017536) (lf 12819243183) (lf 12819243183)) (lf 118211393151171) (lf 9298167940976408625308)) (node (node (lf 101715631349897) (lf 3309867) (lf 101715631349897) (lf 101715631349897)) (lf 30239992635415) (lf 15906480331) (lf 15772442787)) (node (node (lf 10805829787) (lf 3342685) (lf 10805829787) (lf 10805829787)) (lf 68723839311901) (lf 14698569923) (lf 131407546245347)) (node (node (lf 56628540203047) (lf 125354526933016) (lf 56628540203047) (lf 56628540203047)) (lf 869299194305118368) (lf 119311441666201) (lf 16175194319))) (node (node (node (lf 117108525703317) (lf 3178761) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 131955623329876) (lf 132504104607917) (lf 132504104607917)) (lf 119310502125765) (lf 15101321423)) (node (node (lf 50031738707987) (lf 3391803) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558581) (lf 7449731143) (lf 130307497435301)) (node (node (lf 53330676293661) (lf 3539301) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 121510599237829) (lf 62129722712141)) (node (node (lf 58827831861283) (lf 1917034) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 12765570287955625001034) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 548899) (lf 132507192107185) (lf 548899) (lf 548899)) (node (lf 129204361732267) (lf 105565196386356) (lf 129204361732267) (lf 129204361732267)) (lf 8338874188302428700867) (lf 122610379350171)) (node (node (lf 954862087250813074) (lf 3244301) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (lf 128106595147913) (lf 14967070879)) (node (node (lf 102814874558611) (lf 3375425) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 16040730831) (lf 1062977070777794724)) (node (node (lf 106113677910169) (lf 3506535) (lf 106113677910169) (lf 106113677910169)) (lf 7084401006900703232156) (lf 990910679573217428) (lf 68726792478765))) (node (node (node (lf 13691617436) (lf 1728691) (lf 13691617436) (lf 13691617436)) (node (lf 7315267629) (lf 119858981978166) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 68725987057749)) (node (node (lf 100615985488019) (lf 3326229) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 128658162139236) (lf 12282388627) (lf 12282388627)) (lf 58829979639883) (lf 123710025179345)) (node (node (lf 4093911069) (lf 3408201) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 123709085573321) (lf 1071984270166999206)) (node (node (lf 3422904355) (lf 3391859) (lf 3422904355) (lf 3422904355)) (lf 106115691372719) (lf 122610110881991) (lf 139104127639725))) (node (node (node (lf 10134659219) (lf 139104127525053) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 131953878499386) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 123709890928845)) (node (node (lf 88520954929301) (lf 3244321) (lf 88520954929301) (lf 88520954929301)) (lf 99517816152213) (lf 1679437) (lf 6913024035)) (node (node (lf 8117414157133615939732) (lf 3539285) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026781) (lf 5839151171) (lf 132506789388489)) (node (node (lf 99517413499043) (lf 3383707) (lf 99517413499043) (lf 99517413499043)) (lf 11806208975238779568176) (lf 48934106505241) (lf 62129856929839))) (node (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (lf 1035941177416278210) (lf 53332690001999)) (node (node (lf 7969822190145161576584) (lf 3424565) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091763) (lf 15906480325) (lf 13134568226422340206660)) (node (node (lf 12819095707) (lf 3408225) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 46734814781461) (lf 131407411962027)) (node (node (lf 127005875298467) (lf 1474612) (lf 127005875298467) (lf 127005875298467)) (lf 4765294659) (lf 119311307448473) (lf 16040943791)))) (node (node (node (node (lf 1597603) (lf 132507057856689) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128323) (lf 999920078253867210)) (node (node (lf 47830433718291) (lf 3162383) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 123159932829786) (lf 3557187603) (lf 3557187603)) (lf 128106595131529) (lf 1843297)) (node (node (lf 120407194820755) (lf 3506497) (lf 120407194820755) (lf 120407194820755)) (lf 12953526453) (lf 14966972615) (lf 13208364209916567371846)) (node (node (lf 864779649745649816) (lf 3457387) (lf 864779649745649816) (lf 864779649745649816)) (lf 9298010295745849426076) (lf 1761367) (lf 68727060930637))) (node (node (node (lf 1433759) (lf 1900728) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 128655075131446) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 68725718556749)) (node (node (lf 819742003801809042) (lf 3375385) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 1013431976714764496)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (lf 105015911276715) (lf 132505178579145) (lf 1908841)) (node (node (lf 12013838499) (lf 3539315) (lf 12013838499) (lf 12013838499)) (lf 12953575583) (lf 122609976533143) (lf 139104396091597))) (node (node (node (lf 10403111059) (lf 139104060407996) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 117660629778496) (lf 4228243499) (lf 4228243499)) (lf 12027736546106405347394) (lf 139103322218653)) (node (node (lf 119307817394327) (lf 3227941) (lf 119307817394327) (lf 119307817394327)) (lf 103915996881045) (lf 6241787981) (lf 15772459235)) (node (node (lf 6375612447) (lf 3473751) (lf 6375612447) (lf 6375612447)) (lf 68723570860085) (lf 14430150867) (lf 1925227)) (node (node (lf 98967590576290) (lf 102264782405656) (lf 98967590576290) (lf 98967590576290)) (lf 11806208974138999439392) (lf 53332287234073) (lf 13503521126143666798638))) (node (node (node (lf 10182981046451145187346) (lf 3350935) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1450033) (lf 138551887888456) (lf 1450033) (lf 1450033)) (lf 44535120453701) (lf 12913153249393756454942)) (node (node (lf 50029859676187) (lf 3359031) (lf 50029859676187) (lf 50029859676187)) (lf 105015642742935) (lf 5436465227) (lf 130307766132963)) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 12544182333624451366932) (lf 1071986469458690218)) (node (node (lf 126456052375714) (lf 1638472) (lf 126456052375714) (lf 126456052375714)) (lf 6644359235) (lf 15101272217) (lf 1974385)))) (node (node (node (node (lf 17717329929) (lf 1085498367650955440) (lf 17717329929) (lf 17717329929)) (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505183301) (lf 999919527894007962)) (node (node (lf 47832446984211) (lf 3293455) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840803) (lf 131956025983066) (lf 3959840803) (lf 3959840803)) (lf 7969930299079227113608) (lf 53332287299617)) (node (node (lf 981871590655615122) (lf 3178821) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 1712209) (lf 13208364209366475784230)) (node (node (lf 1008911880453062808) (lf 3375473) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738356244527) (lf 12617996333166656897094) (lf 132507057873125))) (node (node (node (lf 1204243) (lf 15571026104) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 109963645616186) (lf 11879686309) (lf 11879686309)) (lf 1026932878649893058) (lf 123709890977997)) (node (node (lf 963870386419851410) (lf 3162395) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11363464596172608782356) (lf 138554572243056) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 1013430876934635680)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 1080987069898670284) (lf 62129454227529)) (node (node (lf 12013887651) (lf 3219847) (lf 12013887651) (lf 12013887651)) (lf 12819325103) (lf 999917878962077846) (lf 9298240007368016167116))) (node (node (node (lf 14161240211) (lf 1949886) (lf 14161240211) (lf 14161240211)) (node (lf 91277957943850287122169894) (lf 126456722931776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118211393167559) (lf 8265136760400524181660)) (node (node (lf 119307817394325) (lf 3195179) (lf 119307817394325) (lf 119307817394325)) (lf 846776247694688404) (lf 14027432139) (lf 15504007363)) (node (node (lf 6375596055) (lf 3391835) (lf 6375596055) (lf 6375596055)) (lf 35738221977629) (lf 14698602707) (lf 13355938164705535475754)) (node (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (lf 106115557171377) (lf 123709622509769) (lf 16175194343))) (node (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369129474381430828) (lf 125358553464916) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 99135754527527676485877828) (lf 123710025162959)) (node (node (lf 32437673615379) (lf 3506487) (lf 32437673615379) (lf 32437673615379)) (lf 855785096552431766) (lf 6375989323) (lf 130307766132933)) (node (node (lf 53328528793625) (lf 3424613) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 121510330785989) (lf 1941613)) (node (node (lf 58827831877675) (lf 1835104) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 52233044189259) (lf 13577312605488510992464)))) (node (node (node (node (lf 147339658756124) (lf 679987) (lf 147339658756124) (lf 147339658756124)) (node (lf 3288703019) (lf 105565330604086) (lf 3288703019) (lf 3288703019)) (lf 11953940561512800755778) (lf 53332555816989)) (node (node (lf 118207768879251) (lf 3178773) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 128657893703776) (lf 12148170915) (lf 12148170915)) (lf 8560262142083443753096) (lf 12986944728738332016672)) (node (node (lf 2214830107) (lf 3162439) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 62128917192781) (lf 131407277777063)) (node (node (lf 3422855203) (lf 3482023) (lf 3422855203) (lf 3422855203)) (lf 34638576148511) (lf 12617996333166656798742) (lf 139104127639781))) (node (node (node (lf 1812127763) (lf 208915598639164) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 123157785346106) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 139103053766869)) (node (node (lf 84628054252200188107210772) (lf 3490077) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103916265447603) (lf 129207314768067) (lf 6778806339)) (node (node (lf 14832378013) (lf 3391829) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 6107603027) (lf 16175145191)) (node (node (lf 55528357404707) (lf 3441021) (lf 55528357404707) (lf 55528357404707)) (lf 7084410014100092207262) (lf 48934106603593) (lf 9298226494919463764140))) (node (node (node (lf 46730922074131) (lf 3162371) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 1826911)) (node (node (lf 6789122479188201341064) (lf 3457327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579666835947558) (lf 14027432133) (lf 8634112179769926238370)) (node (node (lf 10805829783) (lf 3211615) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 14698569875) (lf 131407546245323)) (node (node (lf 1324087980348203042) (lf 126454038577176) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 869299194305052832) (lf 14564384921) (lf 16175194287))) (node (node (node (lf 117110136316053) (lf 3211529) (lf 117110136316053) (lf 117110136316053)) (node (lf 105564995961004) (lf 138552693194836) (lf 105564995961004) (lf 105564995961004)) (lf 128106595147973) (lf 15101321375)) (node (node (lf 10404224882845128286226) (lf 3440955) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813337) (lf 7449862223) (lf 1062977070778040516)) (node (node (lf 53330676293657) (lf 3359079) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 121510599237781) (lf 62129722712109)) (node (node (lf 10994520702001000833058) (lf 1966192) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161600707) (lf 12765570287955625000986) (lf 13577312605488242360368))))) (node (node (node (node (node (lf 141841429446674) (lf 132507192074449) (lf 141841429446674) (lf 141841429446674)) (node (lf 102815948431523) (lf 109963242962996) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 121510733439131)) (node (node (lf 954862087519248530) (lf 3260685) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3691421747) (lf 128657222615126) (lf 3691421747) (lf 3691421747)) (lf 119311039013061) (lf 14967038159)) (node (node (lf 120407060603027) (lf 3408193) (lf 120407060603027) (lf 120407060603027)) (lf 12416639157) (lf 13893198023) (lf 1892455)) (node (node (lf 123705863954585) (lf 3359083) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401697964) (lf 972894631594852500) (lf 68727060930661))) (node (node (node (lf 647199) (lf 15168323762) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 123157516910646) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 53332555767837)) (node (node (lf 118208171532435) (lf 3211543) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 131956697071716) (lf 12550824099) (lf 12550824099)) (lf 58829979607107) (lf 123710025179297)) (node (node (lf 6241394717) (lf 3424585) (lf 6241394717) (lf 6241394717)) (lf 103916399648939) (lf 132505178595529) (lf 1044962122311188646)) (node (node (lf 87650737709102135901454371) (lf 3424627) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691372703) (lf 122610110881943) (lf 139104396091621))) (node (node (node (lf 10403094675) (lf 16980476124) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 139103322218709)) (node (node (lf 101715094462613) (lf 3277089) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447589) (lf 5436448843) (lf 7181459523)) (node (node (lf 1302559) (lf 3359063) (lf 1302559) (lf 1302559)) (lf 68723839311931) (lf 5839151123) (lf 15638241481)) (node (node (lf 125905692565667) (lf 1245208) (lf 125905692565667) (lf 125905692565667)) (lf 11806208975238779568160) (lf 53332287332425) (lf 62129856897103))) (node (node (node (lf 46732801155093) (lf 3260675) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (lf 1035945575865450695) (lf 53332690001951)) (node (node (lf 7969822190145161560200) (lf 3473717) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107957911) (lf 15906611405) (lf 13134568226422340206628)) (node (node (lf 14966579355) (lf 3440993) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 51132995510293) (lf 131407411765419)) (node (node (lf 127005875364007) (lf 1490998) (lf 127005875364007) (lf 127005875364007)) (lf 5033730115) (lf 14564368537) (lf 16040911055)))) (node (node (node (node (lf 13020446866) (lf 1085498367919587536) (lf 13020446866) (lf 13020446866)) (node (lf 129204361715875) (lf 123157382692916) (lf 129204361715875) (lf 129204361715875)) (lf 55530505150531) (lf 999920078253867162)) (node (node (lf 30238650343447) (lf 3211535) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 125358956118106) (lf 3959873587) (lf 3959873587)) (lf 128107668971721) (lf 53332690051153)) (node (node (lf 120409073901723) (lf 3522881) (lf 120409073901723) (lf 120409073901723)) (lf 12416622745) (lf 16040714439) (lf 13208364209916567371814)) (node (node (lf 1008894837821505688) (lf 3342701) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9298023808193998979228) (lf 48934106587207) (lf 68727060930605))) (node (node (node (lf 1695903) (lf 1769656) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 131953610063926) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 68725718556701)) (node (node (lf 963857191877664914) (lf 3424537) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 33538661834773) (lf 138553901154406) (lf 33538661834773) (lf 33538661834773)) (lf 129206509478091) (lf 1013431976714764448)) (node (node (lf 85837127663781805736280084) (lf 3195211) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911276699) (lf 132506252353737) (lf 62129454243941)) (node (node (lf 15235063971) (lf 3252619) (lf 15235063971) (lf 15235063971)) (lf 105015911309487) (lf 999917878962176198) (lf 139104396091565))) (node (node (node (lf 12013723795) (lf 139104060407996) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 119859653066816) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 139103053717709)) (node (node (lf 101715094462601) (lf 3162407) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163571364) (lf 6241755205) (lf 15369789635)) (node (node (lf 2080595991) (lf 3490135) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 14698586323) (lf 61030211084331)) (node (node (lf 125355869642914) (lf 105563317338136) (lf 125355869642914) (lf 125355869642914)) (lf 106115691421881) (lf 119311441764553) (lf 132507192090855))) (node (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688749) (lf 117661971955796) (lf 62125695688749) (lf 62125695688749)) (lf 48933166964805) (lf 123710025195735)) (node (node (lf 32437539397651) (lf 3408183) (lf 32437539397651) (lf 32437539397651)) (lf 855785096552530086) (lf 5436465223) (lf 128108474425541)) (node (node (lf 8191210140627843104918) (lf 3539297) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 12544200348022960848916) (lf 1071986469458493610)) (node (node (lf 126456052433063) (lf 1736788) (lf 126456052433063) (lf 126456052433063)) (lf 6644392003) (lf 14564270233) (lf 62129856946257)))) (node (node (node (node (lf 1245321) (lf 1085497268139327664) (lf 1245321) (lf 1245321)) (node (lf 1053937981860438178) (lf 131953475846196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042054213) (lf 1810525)) (node (node (lf 47832447049751) (lf 3326223) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840787) (lf 138553095848026) (lf 3959840787) (lf 3959840787)) (lf 8560226109437932765320) (lf 12986944728738600517712)) (node (node (lf 981886983818403986) (lf 3195205) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064487979) (lf 62127843434569) (lf 131407277777123)) (node (node (lf 1335331) (lf 3408241) (lf 1335331) (lf 1335331)) (lf 35738356244511) (lf 103366625961301253300994070) (lf 139104396091627))) (node (node (node (lf 1543675923) (lf 2072701) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 116560715481146) (lf 12685025453) (lf 12685025453)) (lf 1026937276696404162) (lf 139103322218715)) (node (node (lf 1253401) (lf 3195163) (lf 1253401) (lf 1253401)) (lf 11363446580124630417428) (lf 120410416439491) (lf 1859683)) (node (node (lf 14832345243) (lf 3178833) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 1080987069898670280) (lf 132506789404901)) (node (node (lf 15235113123) (lf 3375485) (lf 15235113123) (lf 15235113123)) (lf 12819325087) (lf 999917328870719638) (lf 9298240007368016167084))) (node (node (node (lf 7748434236364146507923) (lf 1818814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 128655746220096) (lf 11879702699) (lf 11879702699)) (lf 127007486189767) (lf 9298167940976811344028)) (node (node (lf 101715094446217) (lf 3244331) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163456660) (lf 13758980293) (lf 15504007331)) (node (node (lf 6375858207) (lf 3440987) (lf 6375858207) (lf 6375858207)) (lf 68723839311925) (lf 14430134467) (lf 109411845445267746617638954)) (node (node (lf 56628003266595) (lf 119856968712216) (lf 56628003266595) (lf 56628003266595)) (lf 106115557171361) (lf 15101272279) (lf 132507192058063))) (node (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 126458065109076) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527523827993837576) (lf 15101321431)) (node (node (lf 50029859659795) (lf 3522871) (lf 50029859659795) (lf 50029859659795)) (lf 855784546461073558) (lf 7449731147) (lf 130307766132901)) (node (node (lf 53330676293663) (lf 3457381) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 121510330785941) (lf 62129722712165)) (node (node (lf 32438747488291) (lf 1867876) (lf 32438747488291) (lf 32438747488291)) (lf 14161584323) (lf 51133398212635) (lf 13577312605488510992432)))) (node (node (node (node (lf 1417373) (lf 203416228479026) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 109963377180726) (lf 3020251173) (lf 3020251173)) (lf 112713432342723) (lf 51133398294605)) (node (node (lf 100615985504407) (lf 3195157) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170899) (lf 131956428636256) (lf 12148170899) (lf 12148170899)) (lf 1663051) (lf 12986944727638820388896)) (node (node (lf 1946378261) (lf 3211591) (lf 1946378261) (lf 1946378261)) (lf 11584825526706189451290) (lf 62128917192777) (lf 131407143526599)) (node (node (lf 6644080675) (lf 3506545) (lf 6644080675) (lf 6644080675)) (lf 106115691405495) (lf 12617996332616565440534) (lf 130307900350669))) (node (node (node (lf 3422773267) (lf 1711436585126035516) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 125356808634426) (lf 15906349229) (lf 15906349229)) (lf 47833655337027) (lf 121510733455517)) (node (node (lf 84628054252196339615170568) (lf 3408159) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101716973740197) (lf 981897982156300482) (lf 6778806307)) (node (node (lf 12684861589) (lf 3424597) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 5704933443) (lf 132506789404873)) (node (node (lf 55528894275619) (lf 3473789) (lf 55528894275619) (lf 55528894275619)) (lf 1581121) (lf 48934106603545) (lf 9298240007367613317292))) (node (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 11745452199) (lf 117661166649416) (lf 11745452199) (lf 11745452199)) (lf 127008023044291) (lf 53332690034775)) (node (node (lf 7969714099905612644488) (lf 3211569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437260579666835947542) (lf 14832771277) (lf 1876069)) (node (node (lf 12819112095) (lf 3318163) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 8043744303020015894674) (lf 131407546245291)) (node (node (lf 1324114368627269666) (lf 128653061865496) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 869299194036617376) (lf 123709622493385) (lf 16040943847))) (node (node (node (lf 117110136348821) (lf 3227913) (lf 117110136348821) (lf 117110136348821)) (node (lf 131953275027628) (lf 119861129461846) (lf 131953275027628) (lf 131953275027628)) (lf 119311039013063) (lf 122610245099727)) (node (node (lf 10404368998033204142098) (lf 3522875) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558553) (lf 14027448523) (lf 1062977070778040484)) (node (node (lf 10625612834976808796184) (lf 3408231) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 139101174472861) (lf 119311307415701) (lf 68726792478821)) (node (node (lf 10994736874783114616866) (lf 2064508) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235342531) (lf 12765561280206010400794) (lf 13577312604388730732592))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e3e5c789a491e326c447849819362260264ac6d30ed5324e4a7896d11e9036606c80d100ad3246004800b0db9323e4a489bb1349323629d8445082e165458185689917024c2cc4c8199020ad2644c4170ad1321e30b86b0990b19c43584c838a7615a2640cbf911c131fe2ae811298fb10f424b4c7b8a7615aa0bac1750d3931e60f2872a98ef07943934c758c6e212a487c6dd104d21de43b890e98e714ec312856b17b62102638c28f05bd31be420887190e225d2636c30705320b3a635c51f0fe931a628f87fe98cf10543724c6587260b7a631c77f10751e0635d878108321b92630c73d105922b647689c51159317e147881e88e7166c23980be90c326d4430488f911e00aa56ac4450a3e1fd44ca89c515a9317614382de80c7018c15a4bb380ce2eca62dc341078d316602d8b169103220400e4c578cba1ac262ac53b18a7019c2b54b7f882e1b92572cb7f0dc9217e42f8ae498a311142ca4c4f80ce0ad2626c4170dca2df42b44ba98aaa2ea2625c1f503f617f42fd80f301f6129c2518ada925b26cc496438987ea135c21c43878712007c1c34c498a9e183a5d0cc4717021eb45d04c47909621243288bbe988b013c0564b8186fe2e02621c4e109ba1bf23ecc7d903c61c92620cc410c961ec44234c41974a211c424864d170130fe59584be987b214c42b83ad167930ee27380250c9a1ef261cc4e3086530de3918c358e4e1f640f44c339532175c5414c319862298c2eb8a5e986317642f48a80985f138c21c4c2d93fa27b439a89f698571f6440a4c2995061cbc5424c2793fa27b401987330fce27e2610cc1d0f621ecc6104c258d961c02611cc1d0f5e1eb4610cafd004a307e1bf884a983b211c424837d15f9306e4fc8c198e6227b257ec64315f9305e3ed8527102930561d48856982717ac3594c1188ae1c8a5cac5d31729303e39f8724981b0e4c1e34929933a24a2605c7750df930260f282f2980f075416e4c0584760092601c30f105d3006187882c97ff1f444294bfd937a20e25fdc9c512e1252e4d8894a97f327144a34bf796aa25c25f7c38307022fba5fac4450e192fce366882697e3160416a4bef8f5a009244bc29b06ca0b3a436c02b10da225a5f6c34d06392fae4be89c512452f062aa8bc0927b24f44dd896497d30fcc2324be7860e20c25f2c11106792f8e3d4802497c30dec4254bdf885e1bf25dfc7ad177d2e361d48b8c97bb21c44724bdb90e224fa5ecc6b90e192f5e35c8710976f0e7c5db4bd585420ecc19b4bd38a1e20525e8c687179f1f9c4294bcd88b21c8a5c2c855170a215a5e5c26500652f2639e882a978f0c1c4174bc591c6241a5e1c30d105d238e4dd88e2978319bc2d84973937625ca5dfc7af004922c64b688b0977b1d244154bbb91da2ee64e28904916b26cc45a48b7936a22da5dbc2a105e12ed62188024976714ec2b64bb185320c1c1784baf868e20f25d6c81f175723844e289a2975319fc5d3c4bb0c292e963d9802497471f5442a4ba18c9e211a5cfc9bb137121be43789b910792e762eb882a973717444184b998ba220ba5cbc5d70cee1acc2d885b50aae1404415848108c92e562a685b2972717644154b9195ae2382568c3a315a12e3e437897e971b0a6418182f0971719dc2d84b898a9e18cc3074b8790ee23aa5c2c68917071f740194b8186fa009243ac87512852dfe2b68b7d92ee26744a04b7b856e2de64a18b7792da23a25bac92516e726ec49e4b718d0216da5b7c61b107923e6184882c90f321e447c4b6d861220ba5b5c739105524ae43a892a96d31e744244b678bc620aa5b2c4490b2a13f43864b63861a20b2334c5430cd211242ca4b6187762d7e1dc803296bb15342e785b296b70a6418382f291b322ec4c888d896b30a241a682b296af23845aac9c512f92d4e271802496a3105c3744b4f8d721b9a5a6c1430cb213642738770969717b4417437786ee00925a4c53d103d2cae26c8b2a968f15342e885b0968b09140fe4b4387ce1324254841d125a26cc48a4b418e021bfc27287ab00492cfe38086ff09ca10ca59ec50f165d2cee3f4850f00652ce61098772966f1aec3bb8754966b1f3c3b94b338d761dfc3a94b31936e261e4e28986965f09a40194b2d8f862a6a595c4db108d2ca641283290c1d2c9e1db8b25876a00ca591c6d1104d2c863ed8852963f025c04a8b16963b0b743878b1b91e62c664ce8982962f07640ed8ac7958e001a58ac0590ad52c4e1db868910b52c460a18336961f0444307487390e625da586c09305bd2c2e22289d90bde298a581cb03128d2c263428b078d0600ca582c6d3104d2c0e43c893a960307343814ad9800e070456c4aff8aba156c0074afd8c82009257dc37515a52be61ba837300492bde1538af58552003a579c76d0ee608fc578c4db00492bbe0dd81b895db12d40124aeb8fca2ba63f18032911f223c441c01d10c7218c4414ae78f861c3a572c85d000d2b8e36c84bd0ee12b8636c8adf8db6003a56ec06100d22b6e0038ad9803a21744d9888095af27144764ad592fa1c32569c7a50f460092568c29b06ca0cda567c787159b0d5c41d4acb88b216ba564c41714c52b1e0158861136a223a562c88f005521c643889bc95870fe41fa876a9583155c55fc559001d2af605185b2957710a42c34ab980fa161a55bc1330049) (q (ReplayFast.packedGroup 6 0x353c416872d13ee34d44fc89f313de1c345c78b489a931dd43d38d4313ed25de6ac86810aaa215c4298bff0fba00cc0b281690c1e18542db86411aa523ae6af8d591a960ab447586810aaa215c4298b270fba00cc1dd816918b123ae6ac8b851abe35244bb8d591a962c9c6aa88eb0b7217442ee884b1092185c3d38aa3151e2a9451f8a7513b614f4360828900ce15ac6b0c93b138a268c5a44d5f9ab21f5467b8bc90e7a215434485a517961ca26a4cd590f2e1f444248855164e35224bbcd5912ee34a46aec7dd1ab70ed442a4d598d0e2c824bbcd550ba2352c47588490f4e1e5c3ba89770faa33dc39e8d4590aa169441687230e521b5c13282e903d125de60d8d451aae2c844bb8d439836350a6a2c7dd1a8a21526abc6890d0e00ca6aacd4b11d621243d387970eea2f24415872d1002214c42a86810d0e1a2462380331a8b0ee46a24c898b8e14f46444d4b8bb22ef2475cd490fba1f6c3e888eb1a961a042aa864110ae00cc0b281690c2a16dc6a9c3fb0981352e47581431a921f6c3ee87d51a96008c019868910ae057c0b48b97168e19526a5c8eb028635243ee87db055a0e146a58d518d1200ca6a7c7430e09352e3ed87dd1a73215c5d5c3ad006523ae6a487db0fba25dc2c68847047e1e9c3d68801105a20ac17c85dd0bae23ac34085550c1e260e09a802492ef0a241438d3891d7260c2dc87d10faa0cfc475897715462a3c4ed8aa500ce1b045a48bab056925de3ea833f082e25dc5488a9b13ba14f430c8067128615a269ec8031a79352642988550d0e1a2469d8d49105a20ac2ee8d4a9a9b204440a87ad0a61352e1568b5f0625352642a88530d0e1a2469d86770d021cb439e87430e9234fc5af83bd04b6204c3ba88450f2e34b46928d459a8a351e1448287143535164fb8d439a6a27b44f98d4113dd34962a68d249a83105c5a486e510e626a269fc80b1a7b14c426f88469a770eac0194d399a7234a60198b271a5134e650d8d3780660eec694c68910ad25de4238801105a0be441587750faa1f4469a833f11d61cc420b86e512ee267447382b515df019c4e348eb8b72211c3d6833f0fba1f6c3e88c3113a22efc0338135056a34dc4758a61122214f430c89450ad5260e5778d291306211c400882b0ba227c2678c1690b6d260e3ea87d11a6a0cfc15687dd0fb61f045378a770066211c0a386890eea20045df8857105a20ac1ba83bb02d20be42ee85d9146e28844e98a5d0512260c62f853918b333c42db49838e6226a44d1899d138a25dc4c188e10dca1c3438782b50816110c62c4aef8faa1f446948d350fba1f6c3e08aef14f229dc0198847028e1dd440087ad177e20ac08d8375026a16e451b82891a6e29c42a18d3a9a6f2c24699c60f0c2210042604aef8faa1f4469a87db15de34cc4234d358d721aec5554d339a5a1eb42a785891a622efc697c1350c252bbe3e087d50fa21f6c4238d351a5a1f7469985890b16208441285510aa62bbc4fc4c8f98be323c6454aef8bc2178c2dc823f0eea2efc1ba821915de28ec6978289088a1cc440f8b8f0e192bbe5778d39088a1cc467a865f1a6e28f2577c9a9133a25dc4c18c1b0e1e07540078aef169d34ee40f89a9134a26744dd898d12921d4c3aa8669094607d469e4d338f821f543e887db108e34d44008775080e2efc1ba89f91a6634ec4154d3d83f2223a446c9b3111934ee2038d3b135226744bb86e50bc6306a69dc5e31a7328d469bc289103d34d669687ad0eea14e42a18589080e2efc6988585026a184c6978a911a6711143988bf69a630fd42604d2f8bc629825fbc70d17ee1b92696c13f177d34a63ee87d10faa2a8c5528a750d82211c4008bbf10560dd409a85b90ba2178c2f08a3f1506299454c8289088a34a469585390a862a3c584860e9a57207c64785949a53197432f8c49151d349e2a6813f1a4b17442c24d23805602644498991115534862b48b7d0dd1347e397841708ea2dd42b44d1d869a26f44204d1b850e2c3268cc77f1071345e39786e49a2b0cfc4204d138f0e105c688c8391a1f2f6c2b4493f936224fa686c7df10a5342e15088269a131cd441c8d0790e21b9a4bac9b112e934164a58594915f26c44574d01850e339c17d8d009a0706bc36e49279362249a680c9bd11e20b7a47bc91111ed33fe3b4833c99fb014c0894cfb8532209a67cc6b90f0e2dfa4dcc9bb137133de3ea885299eb16543868cf396322532678c465001600341ff8cef8556209a676c3710779325e2e08c9699d70a6c5f94ce98e721c924dcc9b91071339e1ab883c99cb1bc44134ce3933a266a670c4450a3e11d266fc29f104d2dde2a685ae9287250c5bb82b48abf0024006855e99bb1aec3734cdb85be2c7c16e4891912200aa66cc82907bd25ae4b6896a99af1de441c4cd596621d52669c17d191633466648698999f0c241ef4ccd867e20f2665c34d107933265fc8962998f2d544db4cc5938a2652661c29b066d330603e80e6997f1a6441e8cbd973e259265dc30b01c932e63e18cb78d821c3265ac287056532ce1c88854995301646544cb187221fdc657c7c110a932b603b82d49957028c5ca4ca9880e161a5fdcc91104d23b65fd88ec994f1d9419e4ca58bba300a651c7750dc932862ec8830993f172464ec17d0d31326e03382b69933171c64bc51f0d2d) (ReplayFast.packedGroup 6 0x22a645488909c2f0a8c0f54e1589c6211a709c86b118d3846279844d1c1f001c4904e0d8c46382e20c85689c13283432f8a0a9c0f29cc538865f14dd381656289130955380e14782dc9c0308143b74dff8a06143424d487b842621ea6fec51d0a32223a6fdc07f06f20b426fcc0930b3937de516877f145137d60b0818e9be71eac0128df188621c0a6f7c26304ce06e26f6c1e30e5537ae6cd876a9bd300c42848de78ee6255410a4de58e7e1c8a6f1c9e113ba317c4e84de182d602ca6efc5c51915377628684689bb71f0c3a94dd982ce044a6ebcd350efe1b926eac6bb0dc936f66de8ab10efe2a9a6e9c6db1ba30a744134dcf8aa21b644134dcd82d602ba6e5cc9305c1372621084949b8f05ac05a4dc58daa1c8a596cb2d1539370e14e8827035e0b3a6e0c2d105ae0a740e74dbf93ce0bfc4e34dbd8ef21e1c5524dbb93ae024c5124c8d801a06d425f8772981b10a400749c58b0e05042c149bb853e26d62a98826935318ec4d449b381520bc24d6c3f5084a26b24d3c009053e269a4d8cccb10721e1c50849af8042044a4d6c76b12aa1efa4a9c1ab12a526ae17c830f060e2784517817d181926a6301863f12aa00924d3c077134b0b4c168823b039d268e3a08830933b0a8c152800e93231b342a7842912db12f4202495f8bc625663a3883092ab1dac119877292a708bc0e6494f97760f12499c5bb18e5240e2de8c8c803b240c00e40079206001a452c903114900ae4af802a90d3257c43448879322221a435c99110d5219e4c88866925f26444994865935e2192466c9af119922a64d788a8914326bc450487f935e21fa489c9b5125d23564da88d4913f26d444f48d39366234a467c9b3119d226e4d8889a922326ec4d248ff9376255247dc9bb11f522664e2889891bb27144a941a79222069a0acc91102b1010e48880429193244447f48b3922222ca097c96d025d222e4b6888a918325b44ac48bf92da253a1f8c99d07e109564ce8254903f26b440f48bd9356207a44dc9a7103d22664d1881e912b26a440f43f192260fc212ac8dd04a9069e46481a682b323040ac4893917e0562097c8bd025d010e44d804291172264021402b912a00aa443c89300550076445801c910b221400e486b910e0072003c86b000d21a6434800690cf219c003486590ca001a6dcc4e700492ce636d8b389b6f1aec6a04d098f0e34225fbc6b917ed25de398897697f7014c5fd4cf98e6633e26d0c6cd1b4135961518d648fb31b5c3ec4b358da62cd25a2c7471941225e1868896843b08745a24d3189ae34c242ec6b90d861b1400381c310ba26cc4654db582fa0c041e34db38286196c6d8c023071d36be25d860c9b5b12ec3b54dab8a22140c40a4da99022141440b4da784720f826d2c4bb0a2526364ce898c91cb26c44724989937626226d1c13107b536863cf876b09ae1bf26cfc137066d36760b383369b371e643cd8024911b22340154d998466085a6cbc67710ad32de2228cb69b2b18ac1af883c9b27094c12882dc911300744af88889b231de441d4d8f8c3629c24cdc99b133a25a26b5cb9f1291237e6b587f490c71ae453a486190c2001a13ac275003a218c46f4919935e246248bc9b5122d36361b588489b17011c09980869b1306cc0d883349b0f186c41c4d858126274a6c1c22f066936060ec86c50e1d35fe10983349afb11442d74d7b8d02216a6bcc555104d35de0ad8131031d35be6b7870c9aeb101c28a8494998b1fd44beccc512f935ce25c84049ae3150c5384d6f9032166a6b6c7f71ad720ec6b4cb9f132d359e21686fc97c7022c17a487b867a0cd409a8af28f6f00ac446887a8f571eac5f147b58f6a008c3db4bfb80aa2fea48ec9b3123935960f282f69ac7008400f87b89aab153c31e884b1892354e306823f026a2cac0124bb982d205b45a3494785fe05f464583c71772251a092c9bd12ce18ac41e81250d3131de36b8c769a9b024c2e2859a9a87098c10b4d3f8ca2193c0124d3d8c9619340124d278cca1a74277859499db0084011838498bf147c3e187330ef21fd2626c5bb19052e5e16982cf171f04fc0414b8594860d1c52b4b4989c214c24bbc6b9189923ae1bd8cec85870e4c16e42bd9ab22e146a58d591abe23ac4bb8b27057a1f7412d83b910a619dc6a68c591a7e204c3cb8d350eea1cb41618a01143e28945138bbf0706212c6238617144214f42e38d41050a2e3a161cd59164e27a46a58d591abe25dc15e87dd04b6214c33b8d4d18b234fc409828f058526964d2881e85871e5c3ba8d43177e311c0a18d26857b35646af8d4b00661a241d683bb02be05a44298b971a7a0af42ab84650b6a17741618b4918b31d0c4fb4b1d8d822c725a4c82d062631643d389f68587356401986891abe05a46a582bd0aae11942da85dd0b722d1c0af8b9707760eb459389ef1a96357c4bb8d5900661a244298bff05862d2460d81ef1a6a209429c88211a7a317c4008849028619540118ac1043206e40dd8d211a93105c4f64c5f983620b41898b8f18b3212440b838104f92e3e69a8775108a1eb432a814105aa06ec69086e7082e25c451a8a1f138a268c62f4b498c2e0b0e423884b100220b45f78312857b1a2442987c102d22d1c5ff83bb1ab22c9c4bb8d5f1a9631642db843d17d211941ff8827050a352442482c3057a))) (q (ReplayFast.packedGroup 6 0xdcc1ba8f9c9f3f23dc40f4f9d9a7e009427288469f3734bc31e884b108e0dcc1ba8f9989ca00927a7c53b0b7e3d3a7cbc53b0b7e019c4a1856c9f2b0fcc2344f93826e0cea125c33704620cf20d0c24b034207f26ccccc3067609846cc4f9192e6265a7aec647108e212c11f8f5d004a138435686b507ae3e3e0b0818c9ebb04ec09f8f5c9f1b0ecc19a4f8b8992106a7aacf550dc93e2626c802495b306fc56c4e878da63a1a7c3c6bf051624427c2c30705dd3e0e1a6862116f30ad45bc856a9f03058c0564f7f8daa1b5c0074f7d85be093c1704f7b80b60a3415a4f798b0a161c0a18bb49bf737ec1bb4ae78d822b9a6f3c8231bcd1f3e3e787249eef16cc2868be89eeb17845b64f738a7a17f27b8c045010109ee13d8812833f067c0e14f6f916625427b6c23704fd3dae3c387f49ed326dc46e85fa9ecf332c7b2c8c9138501b607d80f300d93d8e43a88bc9ec31aec44d4f5f8602313a7aec6470b161ad4357850309ba20ac24485329eb714ec4f74f59847e0e127abc47d07e610d27a5c981129617147a54c418bd2394260fcc410c9a307a7aac87311292e963d88ba49ea71b044884f51803a24e27a7c0670ad93d362e08f4b888a3d2638688190b293d1e39e88309e8b3d0431588810c521e3441c462b8c560d4441e4f43923222127a0c34f1e7f1e3c41d4eef927e252c4b58c7b1dde3a6a79ec3f51e77135c21a4f399dca332a79bc87f11093cd643b896e9e373c6c23a4f338a3a13443fa443f887e3c82798c17b02561a62797c54d0b9e160a796c54f0c7a1612795c5ef12b10ae60e182b89e53147c4f64f278dfe1c0c3a384329e4b2f746654f2397ba0ad2790c5450b293c7e30d8f1d999632f434b4f1b97f2248a78cc73910613bd61808ef49e2f14ec2ca49a38bde268a65dc0a30bba32ea565c5d915953c5646e89629e27140429a4f119bb2184a787c5e31dbd231e463860c9e1b1c0c785c9530ee13c262ae82a5104d3c0630e8f009e0f1a6434b814b02fe1474709477b868236d228dc51b0ef61fd2782c2a31e071b6c4134f0181e617f277fc16700ad231e0b38612910f05fc44388c69dfb1a7426686989df704cc02380809df31e744274ef79d062b12031c2890696018a77ac2891d7108861a7883b04420c6a779c4d50a613bc61a3817d078d3bbe05c86989ddb2e7c6654d8f8c4a363a775c14f007a03fa0abc1570cca2b12774c5e7105d3b9e473892908e93b964e0896b0d313b8e39e89f89dc300dc2a385989dbf10bc2c14edd8a8e00f42cc4edb8852160a76cc8bb01fd3b5e2aa85dd1ce915062a080610ad53b5658c88949da720bc768c7470be113ee27d8594881b22342068ac49d1318f4423884b0a9e3a246a94ecf8d762852766c617067e212a765c84b10921ecc57e4ec982fa2722206c881081a2182763c91315893b1635f86bd10c13b0e5968a9e9d833a0c629853f8a7e15044304ebf880e1c0275ec6cd0dfd3aee0d882149d730d0474f4eb78bde394275ac94318f53ace2ee8e3e9d6321cc373467f8cfe00ca757c4610065103629f840d0ad122a616f8d931152026a375c4170dd53ab62ec8e3691b303fc46c81fe9d570c4418489ca8ae3105c2b84ea98c86307a742c3111d093a9e2f78e369d4b176424e4ea38e8620b2750c53f0d8e226a74fc0671b6a3a765e282b49d3714ec2cc4e99868205dc1e34e978126271a74ac9f10a76226a749c289069601a415a4e9182c20f72747c6cd0f421c0a746c7890a3a1fd2744c37f17022cac27286131d1216226a9c84b108e354c3074e33923a19043218e329aab2b4c4244d2f8c7a212c423823f0a9e3554697879d0f62009409a813f0c261624745c5091a6134be31e884b108e08fc2a78d551a5e04fc0128b2b0c263a260238dd89a5f08fc2a7863d0b0a16242f184e5086a00941fa8d2e9d0f1f3c3914e858bba20ba741c6270c46220a374c2b7103215943744b7b80ce2dec6294e818a7e150442f4e7f94a61ce452a4e7d8a3e173434b4c538b92314a73dc2df13cd39e6424884b0ca22b4a237c5d1105511b6237846d0d2d32a64b988e30dd232a415b4e778a9a174c73ac0a30b6139ce2a489109ce31c0437e823d039939be62185309cdb028c1784c3f8f3a30fc69f88469cd7152c2a480f9158d39a6558851f14d130fe3d986cd109208ec11887030eda1dc4214850b187d399e255892d1101399639c87431c9e147c5564e63927a15a2730c8471cbf212459588aa9cbb23f44ab8c4b063522ae0a1865490cf219c4554e5b83d2396600681a9167d395e6648c969cab395453985bd14c539562dd85c114b9394e2228cf49ca31d1c4154e4f8e721d1c5334835862220d2726c0ff00da228445c4e4b8a1e118a724c6cb0e721c8a723c55108521012722c6cb0df9390e0368867114539062f38e3f861620ba71ec0fb15b538ee17c82b49c73179c7124e378e8220aa71ac91d0ca2193c719cad317022122718c5ef105d38be54c8a830cbe2a3a716c9f50cbe27ca711ce2313e138ae20e844d800e246a1f6c3ed09de15ac2b4806108da132c2264e298d721aec53b87df14f1389e14489109c4b0c444174e238b7627d2710c8dd130e312c3aa4e1f8516219445c4e1d861620b270dc6b90d7e384270cc4f715892476423884b06fe2b4a226c41d122a247442f86c50899) (q (ReplayFast.packedGroup 6 0x2e5c8798009206145064de8eef138144fe3a18b62a27b157c413513b869a400289cc06705fa0ad289bc34d107544d60d981e8a1af1ae486b51338356073a898c371109d1ede3db801296e315545b8512f8012021a638c39318e144b63e8912b87462152894c3fd08d1449e00481a9172d0b8614382e0a24b105c31290d283331afc0cc86e6981f1f5460751238b1616142a88434a24338e45e18080a23f002c040511d96da3a140564225844a08ac1e6511b8d721c3a821c3012085446614c8f84a22f1e2c440511587f61192889c559104d44463cb8846935b10a44d64d6f888a35ba4dcc9b91291443e317883ca21b18b42098568a2170c2c4184ec184e23b02884c78f04e61fda70bc2f11c2e0bd2883c739105944160458bb0a207156c41344fb89fa13ea587c55d161d44060e482d4a1ff20e4605c407181543f61a3883aa1f720942ac808305a943e627884fd0fe943de25e860c996332c41e250f58e661b0485843c3878631a2879c2d3008a2e5a878c3ff08c943be3f883c8a1db0ffc23450eb872236d2874c1110675439e3bf86e6a1cb0d5c15a4f5182463d4429050d38f0e434a688c7791a21438e4c0870c9ca714ec72950e1a05a0f1a86fc62519ad43761fc843896ff1cd45bf50db8222184a86ccc5f0c4a265c5cf8cd69f23147c20b87f51f221b9286bc62521ab105c869c6e510e626fc41c50d187f210d2867c3f920f5433648888ef1619432e07380e5008a02d2864c07d0b09431e24d8f95093943163bb87529e772b0c79d503185e640c417850c38016020a860c2130ee142e616982cf027e42e285fc29b059e42f61b6836f004942ee14e86d105a60b3c37f8701027e139485cc23f004942de0b680329e932d545fc8f48a16b0c3c00b50b38be2005c24b4eab861a3aac5008c558b7e3152858c5c51ca52dfe3bb8b7ea15b153485650af8da21c0a856c5d10b0542ae2738143004942a6852864d1a7a2efc853c37310914296425884706ea2efa851cad30706212a633c79118cd42866308a2aa13f1a2484ec3ad10ad426e3f483ab10a9426636786d1001d425e14e9095853e003a849c7250e46114c0f2800ea12301dc03f81149f6f153c7db8c48a11f16ec0349089127a31ea497c4ab125e22ea846c0511b993fe61438ff8a1170a1c17d82dca11305ec3138698a10f209417782f302d202ba7d2c49d1f4a1262042c04b0109421609f8080a107281c50b8a0b0e66111467a90818f86285283fc8571b9a0bda826c48b18713c86169804b172d3b06139888e856f0f9479040c380ce05f415b904d01863b0443ec87d002941f60a18137067141ee27284348bcb179404050798bca037a83bc4d7097d41d609a8112a0e70e0469f50718f0e2d3a837c22f042941b611c827ea0d708d413f506986f604f4425506782720f72832c13d031d418e09b8114a0c31b4c395505f839e0b5282ec35710852b6620c841115b1416e2cd84f90b31315e2cc8c5701790ade0df828b056d416604980bca0af1d2482ac5e91055414e2f48e369e4b3c945ac50518fbe2152827c163015d200e40186b0a09b0d4c0e082baa097150c32f8594a0930244824415981f20e5c0ac50498cd63a6a823c0ab05ed404e0f58267202541160be80bca0871894804881d18a541062f0882ea07f150c32f8598a07b1894641503b8c1a14443b550398fc640de341885aa06b21dc4a2503399e6166a818c26503d540be13381eaa05b2e7c483502b87522152127c24f048e0f12814cc930b35409e2048ada98af05c462b50258b7e322a811c6211079408629e86210ad5407e1a982b30403088c1e241a7834e0d4c100501d816a371c0b48856a037087c56d50198c4a332a80bc2110679405679b8012a027097c3b6501184220ed419e4097850e0bec1cd809705bd316e17d839318b5403e0ae80b4a01b1044432500b8d8222f2804c35700ce189415a88e5200f26f467344738a7616fc0338f97056a23844748bf9116211ca4a1c0670b7e250c62a5005862620ba2b8c5cb0ae1400e3a48832a0033c8c41d4fff83d21caa7fec03901f93fee12f82169e7f0d7479f49018a9e16221b1c36310d624027fcc6b91a553fde31688389feb0b7c5c8cb9105693fce16983cf05a93fc644d8e5c9fdf0f9c2544fe58a7a3f927f6c3d30d5d3fae1888b4a9fd3025c2cc436190d624041b04fe7888a35327f2c0671f053f8e12e827e9d330e5c74c44cd899613346414127825a0f1c093812318f504b6096812918f53f862ed85b09fbf06fc4324fdd84e2364c3fb4fdb8ce2215a7ecc65f192d1b865cf883916e6244437085689faf05e434f4fd582da059c19c4fd38cf62c827b7c6bd0d7e217a05fcf6f017d3f4645e88bf1a993f3e2228cb8990314ec2df80671902322a7e6c0e701c63f2e0ae81909f9314ec6288cc919313f1e2dd817d18aa3f1649e86989f870e8c42b4fc1992e26e44b24fbf8832104456d4fbd913226da7ddc5bb0a76322c5818c529f731b0467a4fb78a12184a7dac25d07bd3ece0b283bc9f633cd41e34faf832a0634353815f10ad3eb60b081909b7308f46dc4cdd838233727d5c7a10f3e00927d4c07d05a11ef6010801f0f793e9e3a4849c9f4b0ff42808468958f111c2248ac69f470e041c1802496a72124423838107062d4a7d0c849108e1bfc0a18c049f3b) (ReplayFast.packedGroup 6 0x226c3618cdaa4b70dcc41288490466418c02a833aa4b320843b989551d75495e2ae800ea4ab300460192538bde1d2a5e2c3c5178a0aca928c30b002d493e2e88b769f1f1ad47c786ac97df311c5f7924e977b178c5de524f909241cc4234e638c32105c73191b4a49b1d04416524b8f3e1ce4724872500be06c43b9524990962fbc4234e4b8e4a392c3934317862e1d52923c017092949161078032a39f214c8e78854a4871a2c42d4df18fd221522bbc57707020e0c6f84577904a0b549208577174a213a920c82500fe0b5291fc36906ce009291ecaf9109d48ee425884706ea2e9291cc4a3111d37c64108025174a37c291bc3731a7d48d635d8c630efe3352919c8210fce216c286872aa4630e7c1774227888a34aa100c227040148be08a802502ca0dcc916c207066948ae42a885704c648a6288803286c308ac1b0506386760cd40b29062a44f042401252258c7e18ec01252238a86197c62845d38a9a174c2c3522180fa04ec09e8fa9104a1612075c88501d62242873c6bb21cd487e7d18849243b08f416a521b8cba215a86ac77f21a9486642a916705ed485e69f87baa42b208427284e70b1132e635786b309be14ca58dccb916360b7a240c6771b2e214c13483bd2352057c2da84810d65484e33b8d9710a60edc59e85af0b6a48462ac80aca41f050c1c5520d847e08f416b520b8c4a3462904c1770cce3b9229fc7410a7d3216310862513e632144fa52078ef2335c902cd690fe9480e28585550c2a2dc4306919f826e467a900c045015947fe1da833504c6216a6cec16d1b39371641187271b8a47f613381e89e373c6c2cd4b8b8bae2e2a322c6450c9200928fdc5c118a147e63b8876b04c608528fbc76b23ee1dba6f5c7d11bd61dbc42a91f78db647d61308214a3e70c346e051f185320c1c16851ef8c82190c7d18d54a147428c42351ed82820b4276fc7a71ace3e826dcc42f1dbe1bf438089c51b7147ae22285c5222a47a6679859c9dff208c410816b1dfd03be36881cc80bf141c1fd84be8087220c430805f01de010a8f3c0a905ed479600580aea3c71fa442d519f82c6467a8f0c7791429233e22a85ae9197233c46551df86b209cc1e24ffd8bfe17ec0a88ffc814f029c00751dd82d2015a8edc7750a2a203a8ecc4ff1de5475e04989c8a3ab14ec2de8d12a3a714cc35651d18d0a00ca8dec53b0a7a282c3408a0c8a7f124c24b85ef002d0d462ec90ce843f175c2d7419b882e46f2097c6251a3226fc4c68b37166626dc46e8ce3137a25d44e0877f0d76434c3c086e70fea1fdc208819b043e14641228dfd158a2354489853f10c2087425480fb00be3c041a88693025d473e0b683ab239b19ec01951cb86120bba8e4c7e90065471e116827ca38b12f423151c38e9214bc2f490030d5a0c4400b8fa709360fcc61751c1882e46fe22291bd8e622fda8ddc53b0b7a25da8dcca03051e28028dbc4d9098146d62dd865f0d2d319617d8c64a36729545288a5914a6292c52691b18d7218943c391af8a7646b67de8838a3570bec4f351a982d20ef28d3c6150c1a04dc08951a5803e196a8d1ca450f0e28fa8d0c0672275467e0268112a2d7215c8b58852a33b281450089c91406466e17f83931de14666398872f14d5465e50b8a09142633e4503518b942e462c50951958fca00ca8c8d19114ed463e35c918ea3271ae468b519194262a6c52a904313b9420650b90811425463e386918d8e5e27f28c5c6b90e5e1c326c7cd8f14e618845465189841a0cd28c3d1850c2a183409b84df0cb5461627f84d50a69460e1c486150c1a04dc271865aa3033b5465c4fc58b9205f47e28c52a08b019c1809044873704fc1c741a785f60a1c2dd853b0e5e1ae47fc881f112a24448be8449088e2e1c58c894907260e641cd8e9b112200ac04a8b1f10ca236c88d81bf0f86069c159517f867a06c40f5517d8a7616ec695881f0892111c47b8cdaa2f705ac8b35179877245ca8bbc68722eb1f8c42951738fca21528b8c5bb0a761cbc22284170a3e3c6c62848ad84d21faa05ec2fb0b760a1c049806702fa2c3445680bc98af0a1c29d809300ce16fc17e8b0d11de23d45b988b1117e15ac30b8c5697232e44586516f8932126c26e8438a2db0eb469d516b82d22cf28b4d009138d459e1338032a2cb02ac2d85163a012275287dcd8f1071435e4ee900914a90fb640c83eca1ab1cc486a50718e62435a7c1c53d1f05375e2a690fa99030a1c6404d1b8e9a375a66ec2fd1a3526ce39790708f071e0c66e4657854a26ca329c6530042195a86ac6b921a93e4639a8f90928f170c4a351618f0e35b2892c73522493e0e1448f82a1eb1f0c87a4fe585123f92640c2fd190126b61fc89ac991b208c64650c58d764312804c301201141262df90489c230fac7084e1b87de386a6f4c5111bd144563998fce96ff1aec5bf4ded8dae37b2860c6db218141863ef90609f170f9c7c54f8d85423e32723c6cf1c8d3aee12f8ebaa19f141c88a46f38de6433a837c1ab20dd3e060268f80a2bf344c50f4c11982200ca827c04d209d45761858f2aa2b70dac4255159851e3d4a8abc6251899455600481c9172d454e1ab8cb585f632d28a8c1e90e4d453e1538826a29b1534413514b980217c28a4c401097d451e15083b305dd451600480809def1f2477b51438532)))) (q (q (ReplayFast.packedGroup 6 0x213a99ac3890a262bfc309860d266a4cea98ac04726294cee01689af0916197457f83910e5a0ee41d586710d021d044ff92eb080e36f45fd933907f2003a99cc827105e0a1417c91b3266e28a45518a83153245f453a53378dca3d5443992fd137e43f299ac02d0e9226ba999cdbd10754ca643890fc935f10dc21d800b135d4c6624484dd08753c46010802307152c9623e83f3086d144e98c85131e224cac592531b94a60d5c50853198a263c44995803304c209a45e5854f001a0e4499486d10df210bc3b681b9263234c4142829d05464b04306931b01d204d432e884f0b4a37b43a185e70ba24cbc998ca6d15662abc5458ab513c64cb4518532f93ca27f44fd8779255627a2996c09323d516962d28462a65705b40b28c4885d70bac41753198a9e002498c92c0a5b736f496d8aa8a6534ca436d92dca65300b4788854f001a00249608113262a0084993d31308693c462898b271e214c961538265041a06e298fc3b700654b6e559877715693c46006800925b62084377843907120084788860ca5b7144c98f874725b54b7613482610ed94b6e289931f091211f4006840708720e2498e80212636008c01982690ed6002408986110066096c1348b61075619c43408613102637b40c88539108e074c0dd872d24aa4bac96d8a4715522ad4559877726454b6e97092eb1b7a4b6c96e932313d14b7696e8a74a6473d54990c28f13cd4c7e006843708661b4437c802109ae4c6e98d931d82da0594308531b801200cc5e5811304c2184c41281b8a6334c542c25317838a009298ac1330225086600f8218a5bf1b4415188268a27144c2a7868325bd4c4e2458584a6230a245f6530fa22a25f64be8c5ea61b284c5058a15222a281a971c72b0366209a289c00d25c61b4437c8513095a3c9a985c0e301ca04e404353098d821c3a983ca9b14822954509877b13b94c165228a59142e2a7c77a89e0a60729ec29d8a88a60329e43608a76a5ff15542d752fd947214ec51b4513a5c61be43688513005e00340048b2325ef044c0108f26a5c7144c017800d001210e41c4802102262c8a91ed2e314e92c8e34186108a270a9c97b854f164648f40068749086a135c28952fb9a3627ea97cc3d110254bde91e800d0e921d0c21b45138d061f6c28952f58dae209a979c445150d4bc66f189dea5df11144f652ed955a111453552eb9a6a2a943608aa2a5d325d437289f6a5cf07bc0dc52e5a012276a971c625153148f61538031001a0ecc341923d0da21d1c37c8739104e07bc2a781b908660cc426b8610a47b1a0c91e854f25bf1834969c50b10a548f60068683247a0e8c1d982a7006200bc203872d08720e2421b802100461374860860d0c22144c2458741104214e42aa833125a607bc0c881b90376074c92a89ff25be4b8697092e313a6170c53952e38b7616fc4ec52e1950229bc2e489d4a5bf4b6c4f792dd990a34444fd52db955a2a9c53d8a9f0d72189469052d9950229bc5448a870c4a344291ed2d9095a48f296cc611064a213a96bca1f145e28b45158c5f144d2b36566883914964b563128a508a2718342a78439086e137423e8512a5a74a1c35652d1890e137421952cf82d2058c19e52cd82c6013405a52cb955e1884548492b888a14ec23a892b11790e36010802307194b2600c80e68e8b1d145ef50f78ab643da963c8210d9616cc2d8850d21e14b1626e84e30d6946063609180a5870e043d78848a583153c7db8d310c254afe31e854f1d96211c3ce8ba5026a04fc7db86131a6216228e3c81304ae471a95ecc830ad214f453f4c138a5e304a95dc29711314ae63ef885aa56f425c41352b590460b4a959c6211a21302e67189290fea302c23a501582f605f480a52b180fa174a957c6d30ed938f60798e3ca55b09940f452918712125a945c0671395479e0b382a1067a3674118821683cf1a2434391e703ce4a4441182a325154a460f382f7252216b46f651e7854a00cc0f391e6a5570d3489b92a99eca0c72953c84710960dfc5d252a58c32314a951c7dd10a9233e2e788cea543063c1ef529f877600ca94ec587138a020294dc5890192160a94cc67b10a549ae019845b24d54a5e77a89dc814b0eec05282f6a52b0eec04f82f49f07019c5198f8314b54a4e22f800e815702ac8e45291a08e479c8e48f7f25174a2c00750478776411a947c01901bd4a364b5869ca517117c395528984b6204a943c51102da2cba942c815101e08e413e4abf919a2212390c68901560eec0168d650e4249ac55f85b6a50712f48fc528182760632757c1e71d5e16da1bcc379031d49fe1a38ef1120e2e7c5b7527d8fc6216a93dc0250862160a93cc6d5001d49de5cb808324eb007c0e752738a02118a938c1c905a549be0f383b905dd47263f391c8a4db072c85c8702a4d7355c2ab85b6a4d311542da52678766216a932c29d001d0d8e7dd80931936320431286270c4641140e08362a4c714ec695526189ce49841ee83d9027a0c44012823306720cd46bb815b055218dc08a526189ce08e4012813720fa0cdc12b82a704fe1e5c10b525f9aba21543ed803295db21145764f9980f20b42576c2d100f22efa2ffc6210bfd0dde1bc837691973494856813f1f31077e0ef860e849f153c62481df8c1a042457641c386ae093c159901f03be232c0e1525d91e2) (q (ReplayFast.packedGroup 6 0x92172ce0105ca10a421183f3001a002c969816d0a26180432e86f90dde138c30b84070d0219c44288683104e2d845e5803326960aac395928916a6196c0a0814305ae0c3c9b492e1266234ec29d8c83127624fc5fc89bd0b2a27ec41c877925d934ee52f8a81150e2a1486c8a8885cb144c9c7857b0b0218fc700842f0c664b4c0b686010dde1a04341882f003234ec41382e502da3eb49c3536ba7464dac41c52d38a264b4c005855b27014e8e66593a1942e335c50a539f8282050c16a52d38a264e3c31f8e010a9e1bbc9bd882719fa18549698d30a73b4c3450b539b956629b45458aaf222a2ad29ccc09316354e5e1348852a71f380437c86ef0a26138c793538d87a61aca9a8c1b9001d4c4e14c82d49e7726744134e019e76144c98986031c0205b458353138a263cec9a8931308421604244848d0916138c7ab938f075a0eac9c6538f8a9e4e3c4298269077a46a4417815f02ca037c18986151ba61d8c9cac9bb001d3d966658f6506354e4e1a6834714094e4602b800ea71f0eec1dc938d95d23694019538b8d72434a9b6ca3f175e294a9a8c4e326a210ea944c26925114d462a78f3d086a002c9be4f3b8a263cec31e86330c2e4db40b688510d021a0c9a88bcb269600cc9c1825b1026101c39689ff27134b6c41c92e9a5d226f29c3c827270e26ec0279384a70f003c05a829d270b037c18953838d6e1cac975536d9e76153c289936d00164e061fa937ca6db3cec2a7937b0a2618fc271843526da4e043a088530a1618545fd8112a7034dec019537d935e18529bdc02f02ca34c430a536d8a263cec31f854f006200b4698861502261d045fd4f3b8a26138c1c48c2f21ba002c2ad89af1e7618542ad800d00161a0c5b0933990924c667d18cee9e77144c271843b091643746179319164a0e242038f3aa6470a3c7aa5313871230bc00589af21b7156c30a4f3b801626bc2ad83910e5a185432e816d10a21a043418671179600cc5b0872b04b60eac975881325b64ce45238aa914fa2a2c29d93229b5f24fc64189f0935f04dc0b281128a27144c4d78daf21b61bbc96e8f3b08524cac9be93409e77436c3a393131b5e26bc9938f3aa5ef42f416a50dba5ee4cac6d7931326da436c4d7851327024dea9bed0db001d4dee79e8f3aa6db0ed46d75341961e003a989c513135e36bc58790f7001d4bde9a08dae9e774a1c3b5876f10420cc43094dafa5ee4cac4d78f3b0dde4b74289842926264b746d7800ea5ef26bc79d86ef25ba144c97b816d262737a401952f7935e3cec377851321ee1d1c97b4daf8aba36bc01952f7a64e4bdc2194f3ba6da144c4d7937d2656153c9bf937b001600cc7db8511262a4c4c79d537b8a2626bc9be932b0a9e4dec9c0c421001d4dee79e86130226008400f90d123f13cee79d937b08694dfe2a7860d0c1e3cf498a9312a6db144c4d7937d0a9e09a47008ac31e7612d4007848b0b0a01dc12d82610756211c0e8936ca6fb0e2498e8e0100662bfc3068de90a2243749bdc02323ed4bde01191f89c0309a470091f6935f144c4d792f726f610a49a192c0a6f7144c4d792f70dde1d1c9938dfb001e156c3099379865e209a9bbc2a126eb2bfc4135373961e4d7c30650db806614246fdc55d21b532b614f8cac86070a641818dfb059d4dc641e862514f2364453d52ab85124aaa9b7c5b70b5e17747c0536585ae4c54309532789ae0fd421952f7a5ee26bc28983ab0dde2bfc9b28b07264d4db603b8075070e0904012459f95124bb42cf536b94861de452252f7935e1bbc28992f70852153c960882700a6003a97bd365135e1be4377851307224bdc32e868310a219c434088471a622f2c9a593510e561d0c3a38aff104e184c142805301d24c546ec813502622d8415582d7061e4cc49b48c8513d14da653c8a6f1442297453b89d3265a29ea642cc851492295c52a8a5921b22942642c347063a23244e18c85175d4d9e5268a4914aa445452c5365805e34c498e536385120d0418e5361942e284c5038a0f142a436450452f78a264bdc57f860f0c1a0594698933f80620ef297bc9af0df21bbc28983bb264e156c2ae935f25ee1842993c8270c1e1834029935e935f26bc993851325820444197854f267d4d7e1fa800ea64f211c993535da52616ca9adc29905a54d66007804520614d5e1a689e897ef11145fb5355808a003a9a9c077001d4d4623e933ca69f02a4007534d9a62183299ec3f308c54ca602680aea64f26bc2a7851325820594993865d0d062144338868117964d2c0198165262a0e44203872d04b60ee41d58813269a002c1f98421084a0fe4089872b026a448c41385e710520aac99882d7037636f4975932926a21b949a78971149a292452b933d14a94d465328a29154a2a8c541932d13b54d3e6de92eb0dca25c44398b55137e4ccc87e8b851472290488a8a34a65336f45588a45154e296499490e6a69b03a400780530b0a20a44d289e51a8e27fc4f48dbd25554d2e24484dd0a614c9e4d792c102ca4c542a7860d09ae0fd499353498a7633d29a3c5c715014d1657f86132687044400749af935e4d061c4851315fe184c088832f267f003c1fc8826a67b2d5488a49af8a2626bc1c4931d071200cc99dc683266b2bfc3065263888a498a4d7c3890a262bfc3099335005a26bc3a08bfb20ea) (ReplayFast.packedGroup 6 0x374c9a94107964a153c17286ef0e861d1c41381071c72215c42a865d0d0a1a043418e0116da348430193d326620814773ca35148250745224e019c0220a493294111b46184a102c6f90862081417288550f82215c34186810d0a197471c86ef0e8e1d0c7ed872d16da348430b860327a63d3477389fc9e9b393c54d8a85142639942e08f1c9dcf3b9c66589bd1382252c4c0896b13ea27b47a68e7d13a93b9e5038a0b139228049968a149a43153c2c293b7232a40da102cbc3061a0ddc2bf82d6820f2c942a786ef104e1d1c3a186f905ca3f6c203872d1a420e1c08386171c0218fc2c0922528163b9c1028a35148e28f45208a45140628e451984450a3e17041ab847510de2492102c9ff13fa27d4a058387133a279466589bd138223c44b58019265e0aac029804f0c2a197434286831f5a00cc06f82052652279a997c019001206d4104824113ce0a04016825d016a064442d80df0cba4ca69a389f1192e33744e84ee78c06216c9e187e50ece0a041204107964a153c3778743104e0b947ed8d21050a1d1c203872d1dce179c2e8882924ca215c42a94110c26231c32e868301d2041c9949167001e0bd40da89fd0ee24cc49979347a68e28d4520941d9472273450d932d14854d1e9a3941594aa0e4c515534793ce0e4c5248a4d139e4cb452b4ee78a9e502c2c289e913fe27f477389f8a4cb215c42a90370d0a1a0c8ca4ee7a72601644fa8285133a27944f889ed13d6111428f85c123563b9c15a4d2193764992592c2e51fb6101c3969347185e10e421b8389164a0084011848b0e924bfc6908bc310ae21541c686851fc60f641ee8311031d34867ed941d1a424e269c48a7514fa29dc9c58a7aa71327d44ff940d137a24fc6268a83150a4e2c5444d21a83a3c440109411004650947ed8023104e14e42ae94150376073c0d5877125d627d49c48aa9151629f42dd8d20a84b20849db82d5035e417aa11c9f527ab18944ff534785ca1bbc37c87430e8e3c9c61c932700425044413885710aa1a1434193db27aa1faa5bace55146a291c51e8a41146e29145ba8a389cab395452f934714dd50864a0893f125226f4a068ce0a83f4f3453b541d9fb6506a9ebd3d71515506e4ff89ef283318944fa5417956a189454f53cda79a2abaa0ac0230042504c788830d178621541698b9701aa3f8c1ef541385aa0b3c1878082a823209430988c719f9503e23285b4a81b20f49c98a0319ce28caa05d2ff1af6143c2324ce1955e2a2c55a8aa119c229b2a04d39327ca280aa03c83d10722e143bc8a45175e2962a02cab3150e2a7481e8a78a80714342325401809a003a8f0d1e1142d4ffe5238a3d0c4a28da9fec16b02c618429fcc67327f218429fdd1c70ed94fe60ad86b0a07712ec81d427784ee09029a8d2450eda459c9a853f79496296c528903d14994fd68b382f4a5e72aac5348e6925e611d29f9c60f0c261a0c69853f195362fd453153ef950a322c4ee53ed950e322c4ef53eb80664f8400753e990b64f0c30853e794d6278451792ed1a9909365398a81141e2ecc4ec41ff863e0c7412681fe96eb147c222903d16ea11d29f2c35714653b664358ed89b4704d46d153e3943e314451553e1904a078417b53df94ee29bc53991fb14b94f7654e8ae715354f6e4128def15fd4f665818e9aa0cf04fc83353d79502189453753d5a64e4f4e9e58032a06f34c49e19036a7a329641c98a2ea79f4f3c51051d7a3ae282a9e7c39314954f363128a9aa7971dac1318770a7932a2c53e8a191766278a9e3ca451996285a102c7e5040a1db2086c10d001d44de3728871226d4f1629d8f54a787142c6984da59b4a4b042c2868526294f061a6831ea77f4d542d953bd8db649143b642098db608243b8407580ea003a56fc5b3104e02a456f53b78c1a4edc30951b99a8e46e29ddc82505ee0bbc182908ca7730bbc00781e100654ede0b39314a76b111c2ca500f81ce269c80780e2a7673cf421a84e30c194ec631e8c2ea75709e440953798c6630ba6d2c60d26fe00bc6984d03a6da20f468c8b849587291c5508a5b14321dec4f14513a33a283a190c30d05a10b9617283211586156c9bd83f907ea156c9d5937886430b9428984e3275a340c37786f91e4e153c19092249a07340c28984e305ca3d5c21a8489076a0edc6d280329a07144c27182e51a061bbc37c8f270a9e4e9a33fc67f249d0c861da83a305020c844134d038a26138c9d682e50c2e101c3968439086a153c31e92250e824b6c68189ff093e20e49d7d2eb137a26fc4ba898d0dca2a945538ddb1545340e1da83a305024ebc9d28d03104d4e9614d93a4a75f0c8441386dd040e2c9c1208683064a18529d6c7430e9210d2914c26104b60902561c3f907ea156c3b892dd15860cc430a816d24514eae1da8b06a6f34de430a53a984161dc29bdc16d26f54e9e57b8826a74b0a9c0e853a390461b6c9c84da58d061f8c6d2538f8126340297fc68125fd4bde14d92f6a09b05a40194f65945a1de45174321865a0c841204e018af64132172c2e51c021bbc96e86f90a26138c30b938726fa1d0c793854f0c7e18f49128827050a42547b283ad27013d961c88387050209040f889e513d227fc9c98f64a70f180c428876aa70333f45d38032a6fb156c9be5095904e374c84a537d801612f49be52d38c72))) (q (ReplayFast.packedGroup 6 0x3241fa83f90c16156c006800b05ca101c39683331fb64fcc34186850d024edc6ec90750066007c0988c8525ca122c24684210e82073c6d184272626506c9c44427a5d64b6c4fb86e512f221d496680df25c24fdc21382d5050a4cdc4ff4427a5c24bac96d89f70dca25e443a89e52372109c9e44da387ba3f8c42a4c858d061a1401982430ab64fcc0058dd90262046c010907501d23f6c9a583f5276e1a0432e83f9001a101c39686f9084610a439c87171caa0a145f58c8519f6368c9a3c72d0e722dd472a8beb00324d841a693450616037404588550f8246244de89bf136e24fc4a5898119c621e4a0293f726224f041cb81f5268e29ac5448d6f15594d1e3bc87f51bfa27d22cfd3030b3d46269b8918915394d1672a8beb16ea4d841a689fb231226f44df893f19c609349fb89ef2012378a8c4d4071b2234826d1c3091b45321614282ab23124d9418793691dce32149a393d0a3130c341bb93648667462406483f50ab6184c08488c7170619741fc860b05ca4d147d686830d0200cc9a8833325b6002c203872d25ca122c246841f0e82009497589f718c6080c372833f066a25e44b98f8d05364e9443a8997259a021c4ff824101be464413692e103be1fdc3e19404a5cb37c43a54427959a26f44ba893f24ca4fdc12692e514e90cce37c84270e2e009419483330482097442a52f3a5e63ef29b3d36714ad4d1606483f50ab6184c08488c717060b943418033275a37c49a2800d03a21d2c20f8276a7a710843a553af944e189451053ad85360d941869348a7571de44fd535187f20fcc2148421084a0094101874b104e0ca49d2824104ba09643955349866a095c1ec53458df2109c13bd23f04ee00925c1c2e51705368e6d18dd8a243419c89052e98b962752973c5bd0b7e274292bc53b13e146261728fdaa07718945d74e8b888a16f49a44d83a17a0cd213bc20304ed33fe29d8c509653140c28888128c17156c463903b27a5077e50b8a9f151229ec6908a2f1f762782064c0c9020e101c39681df19fe0cfc305860d0c1e4dcc6c18b29093e135c698832b25ea0dcc11d93ad00623a2c96d89ff275e4cca745c6ef2311182e423810719fe03240ef8e8b0c260ca4463860b25ea1a0c019871725d6357496d833f080e1cb44ff92e9266548b65168a871902277a8c4cd0b25cd33fe0ef80c9020e0b9467f93731b060a9c9164cff9d1637ec4638683001e0a9c8c480328c173a2c9a241df8192041c3058cff161e183430781df1652043c11d84bb001e1b6c9a84cff85ca041c92b934505ca041c92b80c919fe4d0657a88268c17041c1728d7f0c164d029c5c3330ee1182e17281071afe4d143058af5066d495e860860b041933fe411860b19fd35fe1538d7e841b0a9c10652278fba4eaa6c1c60d0c1e135c91344398a1a14443954389840e06e2064c1070a9e157492b83892716032221bc28713cd03262a79257086e1d2421c80231b06032417281d30aba209441093dd001d495e2a7855d020e1d1c993938b0a9e360c17293e924ad505e36089f8a7d31d0c37c882510424f7266ac77919aa36425f5cce117d64e6a979d3010d822ab49798aaea7bb215c42a8683265f37bc3f552d9850e46026c1c7390e8210da6bcd2d915153486a0b8a7a8c130d5c6c8420d84260cf2064c10705ca0a6c064820d09c6160491290bd1b064bda106c0c90a9e041c14d820d0c12122c2bf8829086a0b4c41380231a41182608380c90a9e0a6c2c280771af203242a7858500ee003c2038107019244c42a7820d05ca16143048f3d21820a6c3968f1b036e0cd419f89f713f621c44ff4f1b8536209a304c07700fe18226bcd2f5001d182614d842b217a0094916800e841b0a6c38b40c9819230bc3a38c3881933c6c24584370e72041c14d82e5265e3c6c24584370dde35e46fd843300421be49ee85f11052504ca0e82d3104e032457f8bb1041a18240dc53dd9e36122c21b86f9020e0b949978dfb053620a42f68b969e37041c172932f1bf644c4203872d1e3610e421b80210e921d047ed800f21824f7419f8c63a5d64b6c4fb86e510e626fc63189fea7bb0a6c19a81ab2825318e63188431a3727d43128a7890e3346c4388c628ce7043c33986109e37041c172932f1bf60a6c39686ef0df21d0c39c87471e4e0084a098fdb22620a6c203940b104e14e4a0e8aff041a06e478d8608841b0cac10693e916464742304c1ef036237bc19e860910b53c6e5d883071f0a022c16981d500b23c6a979d3cd1a213c6e72a92f3155e2ad45458a6d1e362a82979ce5525b24bcc53b8a7314f6297478dc51f088a3c6a979c56d127625045aa8bf91252166c97693dd0c4a3444979541d9bf64e2a9e1ccc71b214e2e860800ea65f0a6c26b8389217a1be419a8cc325ee044455b820726bd4cb699089e8a6534ff405752659baa27ea89bc54f276e1612690c1af039d2c962a793b7258234c401793148e2f1bbc413410785ca2c9408387390e823cf421a84370042138c2a79411104e1c5c42a4b259a5e211c42484e3185e2bf411d86ef1e4d041e4ff82e5164a041c9328d21080e27a44fc89fd0e5a27944fb86b90f0e44da932c857170721543428683170534863a589ff080e1cb4690861713f227f49c589f69c030a64183935b104e06bc4d24d218916153c6d28585040b) (q (ReplayFast.packedGroup 6 0x4dfe9bf947ea77b00842738c7ea6270edc00792278aba4c4a3e9c6cd0fa537ae36687d10f2a37aca2a876d277a4fec13d9227042952069a38032989331244808165262951fe6249315120151f636692dd0eda41bc38150e3a1c626f2127c4bb049d51ee1478910a8f30ecc92f5473a8e62992a3bd1a525990b6e38882db1131346e68d8ab2a8eb296c5508a31151641644f15473954629d467f8a82a8e3297452f8a0728df14eca1a546d94ee29bc21d8a5ca8d700bc01887db077a2162a34c85328cf200442354658aaa1a04a27934710ae1f74a2e8032a8c34d1ca30546387722152a30c85310ae1f7494f545d8d0205a40b2945d0c29517e68193ff247a346c3bf90fd1496482c528505982fa4162a2ec48325e5516e338863903161ac2a2cc3b5266e003aa2bd393107551565ff86830a6137ae01080231bd524e600f8938a8a729b49a89424a8a34d1c5b0544f8d02214a6f5cdeb004951361d6868510b125b62ad896ca8972a2c9eb8a4d175e28e2a24c09d001d37ae25a8dea848f2c6467187c92236091c3fb4f079e0e3a6aa23c06115b1511631e854f1096211c1b88fa309ca136c9db89009c1f383c225543f8d7250faa21cad30c86510657d884aa87f2d3c56c86e4a87b12f400751efa3de428a127c955049d256e90692248c6300744ad8630a877084c0dc5439827204ec1684d7d9afa425a95dc6350a561ab2779c8131de61dba740ce812576217a1c4c2a707114c66153833a9017202c98c8bbe9d2305b474846e98dd225faa1bc261066d50d61448898a8670a244a154319276315263fc60d18fe1842101c203066934b631e8c472222211c5df8d2d026a50be9608900909b1ebc1be884ca85b48fc1d083dc8dd325cc47186e9122150ae64882a9104d50a62a78582a84f28f41448a0ea507003436c9282a84b28d45d78a48a63304ec35851dd85524c648ee8032a8433e8c42553378db60a9c43d531385524c62127d225049d13be277870c9ea3185c57e856b0d321a5c10d8f50a5cb3e8c427496d8db225b2887c02503164c4a1afc35f221d177e2a785df25c9328e396840719460322899c22f22651e4620c87910dc93fbe27a8fee826304c40c64d1993122e7c68c9337166550760548451001d49b6011926ca80b01dc4804ef9a80a072c57e8ef8a80b08ec3ce86cd03923e8c25a91f8a7ef2ac454e8e690fe900f6147936318ca053c01e8b16a7e7185409b8faaa6b30a6438182d30d9e1b449ac53e98dee1e7c85c53dd80f20b5a9ecc6c30e192ae62a78ab8890716dc24185b09273153c49c534595fe337c007493980fe4d12291c86d1272148a9e9c34d05120c6a291c47708f2132c29153c98532155467d86cf0da21bc49ac92b4a7831bd40645351a6a229b29c4cd6b19cd4d96202800ea6a329743128a62a6970a1c4f253478d062c82874c2a921d144c689881cb15f94d169128588a59b0a6c08892cd161d4cde30b849f0c194c660888b0f04960cdc30a922525a6050c26c865a8bcb153c91285890bca160a989d2d3091f1ac424786aea5a718d496952f3a19e16da3e9c4bb0fa61daa972c6330b05469601191a4a59b185426c90bd251f330c19d8261042d47a635d89f685cb156c019810f0c29032606482e510ad3ee68538afc9b07057465c4c8594e6147c52e4c6399ae27ea5c1d0bd0536504a305d3090e261114534460191ca454a245d2f7053608bc6c1443b8d722fd2199c2310ee1032634080c8820f1ddc4fd40eba47e0ce2064cb830192180432e84e30c2e0b942038fdb0d061a140758afd0c8618f460e8fad16a6212442a837304621f048b3810715c6002c00683f90c16021c4139319050a0ccc21d848b1c7e4b844f892eb13de320c29d8f6286671d1c72a872d13e20ccc57a8c8518c6022c17a8829251e3ee45318a4914ba281c7e389d09f7332dc4bf898516e625ac64b824c990b393c54d8a77193224f46414c639caa0ccc57a8c6314ba2fac53b4c63a7b2320a5f5ccb7088a47a257aca69153a2aac7e48a788b3f28d451e8a371f922902199cab1155a4c0c9768fb881d71a1434182e51fb62e0c06486050c06138c30b84070e5a0ccc32d801f028204f40a180eb21ba10ec3a080331b464f2c4fb92eb25b61b944bc887310ea26fc2cf93891b82501c1878a7d15164b84641459f93ee4b6c97586e510e626fc19b829b18c627fc9d083571a32295a075c0c909c60b947ed83330cb6050c09e8141003e046c34286831706180c300865d0c2e101c39686ef0df21ce43a387171e4e00646d18e55050a002c00683e30066090c9e58beb15ea321467d9361268a4d1ca068b75061626f44df8f4d28420374671898d280a4fdc04588550f821b044a5834d0b3e226c3bc8cd50fea4424020875303f613b4263886501d5321672a8beb050a0aac16b830f26d234eca0389fb0a764bca57ad07d04c62152199c2e51fb62e0c064865d0c2e101c3968333190a1d0482892db13ee49944bc887312d626fc41c8af4990b2e0c19980c9244a0b943028c8527a6041a642c24b0e96108457b4af5954229b45458c9715690cce064860505ca10a4912810706662bd412548c784c6097c395460b8d061a146f88032884f25ac64b4333854e081c19e40c98192002c2ad83f507f2109c199860c884f213c30988c7104e0ca483a43339706) (ReplayFast.packedGroup 6 0x22b4a4c85050a164cfc256945b061a2f0c1bb802518fe52440e586ab1b4e1c0a18bc747278a214c4fe924710ae22b469d831712fe27b488a89faa48f29e49878a5c891f2e14241874727821b342478bc11fb6214c3f287e308ce25b469c83bd04124254381855d291d123e24186cd091e1554672d2832129123e9e2848310a61f8c3e093c113fa1d1c39689ef13ea27b4233896d0d9a147c3128ef70eea123c3814b8589061d1c9e28307053230549e49345170a2d2c8a1915515fe33925c2c01913fa2e144f69247261f29cc9878a6e970b39545348a79150e295c5c28d1b153a14ec22293711cd226f44e0893f129625ac63d859b0d3e0164045817101ba52a29a2c29927821b349f48cfb26b215742ad948ea48f43644fa4ce1853a4552247c1c92689120e241848e965f215c901885328ba45dc59744838aaa4f143a585d9090645ac2d74bf7a6aa269211ac235046e0b52247c48f13fd04ae29d84170b7a10ec5fb897f0f161e24095448f99c24f1424787b50192491aa70c5e9178d491e7ed8853293222b459e85050e9649542f49246891f123c4fb51618f0e538452f8a1f1492010c1a3827322c153863c38cf9082e21cc5fb89bf21fa2932663c787146e292ca368cc721f94fee5228a89260629ac97689e1145e35349fd8948a647105c991448f99c24f14396874b0bd23f6c5e18bc710a61f043f283bd02be123c35986170a2a27f43c38ef7a40a20e2670d4e113fd248e5508a8b0b7614ec35c8ab514da105c222851f22e2338468f86650cce2494491897316aa2d44372843b04523bdaa75c299060e2d845d88f85277206a404f9142a9c34f1439694e125b653ac5228a43147228dc97e8a3f147a4ffc3e1812f0b7620e433389bd1382252c4b5859902961a62a7ad07129e646baa75c9f7278a538496d92eb0e5a53d4a2f89bd12ea1b9c0dd94f729d627baa7bc30705324d6c1678059067e53dc4f789f529be27c2a7bca8914f624cc54f54f5a5b64bac60a89ef13ea27c499091aea9e70a3c50f54f195122a0452f8a6f29df1e1c83854e794d6348454f841728fe2f6c62654e193d227dc9e294e129ca27bc4fe878729ce43f4a76c9bd29d727c4a74c6b90a764c8444d54e7a3660a3c50e54e590ae214ca71c3ab075a2ba2a70d3c5060e30544f889ef13fa27d4a6fc6250b7651fc4de8975127e26cc63d94dd837601649ad53c597fe4f12807c07d061e179c80754db8bda38faa6cc8bf1179535e2f68c02a5d353549748a6ea9ab16f42e289d2a9a706a40074f5b9eb627c2a64c555299216c2181c3071ba60a64700882720621b649aa41139c820c0c31d86112652044c0b28bb082572dcc0958c82a9a326f441d54cf8bae27c2a66c00b015904ae095856c9783175c2aa8bc1299316bc867919e895b00bc0108635095a31fa9e2c7430e921cb442b9465268e214c3e087dd100203249e2854f1892185c01983ad02ca185424f94cd299227c2a66ca4115462aac5578a550efe2ccc59890fca9934bac4ff94c5137a340aa62c9812989518659989f6a78b214ca3294610e861f0497587490e5a27c49e294c913d2532e4f7828f146228a450f8df7082e2fda9e2d2eb14822aac9e28aaea9933d6ca63c895163253165fa89ec80870a3c35c853b112a207c7aa8b1908321044386870f1b0211240ed8b1f00862b12a61c54f0c7a354a901c8532406215a318c7b10c82211a095c12b0c614f165518a77150a299c515877f082e0a3c9e2544da9325132a60c4452301480e90188aca33f18348cf8614a97f21dc40f54bd8ebe06e2a5dc0370a760d1c41e89bd127e26dc1448c5500d22264362886510c222e444288a701fe1e3c9548098a97309c40ed83c522362d5448254b787263bd2a23c069288d52d64c389949feb02540308ff4a35f18948d752a9851e0d1c87e8393255152ce13887c922c152c63d981c70e0551be4fc89fb0d8227bc4f8946f13c952be28584c0a95b008426054ab950e2c344ef54a9953a05f44ef54a7801a1b3c67754a58c6e214ca4c94a50aba31d442b9075294e22b2a52c8530c6e5292a53c50b0c215296306850b115a215aa51ca850f862a2282cca3d1466286c51c905913994cfe017933ea94300bc00584b7022618524c1c23b130523661c98b0c848b0f141e3824502922362a4fca271442280462989caa93b284435c8a12a93748a41de53658a1e142c9b25499805e00b43f55497847e0b52a4ac9bd28ad08267d5875d0c725252086c615041204326d6c7e31b5952560818610a6d726245cf93f326d5480e2879202a7e7185c690941f1a3618343bc9494862f26245cf850b005e1f049e093f3292e14e457f94991a424ffca0f8d1b1b221b047a98779062d526641c87750e0607249b554978c2a183409b8cfd104d4fce41088230de2185430693150c2e20f419f82d526d54a0e87b91a5250508be2a792830f423a3c1178ae2a50712f487b93f32505525624f8ddaa9271b0c3628861158e055c2ca549190461bc416753519a424d449eb941f222a346aa47c1c9001d376e3608ddaa91b18fc9128fab1d1e08bc3b65487a90e215aa45c857291309a494f548784d21554a2e8b3d240600caa42caf304620e2a072c15f02d20392a41d36d28ff20e441e91a30f0e0d1c52c5455955a2a8ca0f878710714fee981947b145d))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc4fa8ef5138d389e021926d2506389c258885710a609a41de816527024e1642988470eba18429c0c043105e0be480c926d2506389c429948710ae09a41de814709620e443e0872d0c2e190c57e8d5504360cfc4f289fd237227e44f589ef13ee3d6c4fa89e713e23fd4a5c85bb1d6a01a49c08b57837e36045ab8cb4a70316ec35c8ac7231e4dfe67a897f0cca2dcc206410d821a20843b84e278086214c936874b10ae0eec4a78b3d002e1644456850b0a0a328c320930f135e18542ad93b11c4e4cae41484949c4f27a402188530f824064936874b129e164442b88ad0a16328c320930f25d6521c3968e2713f14ca6508877714294c3e5fd910e9c4f26bc30a8539210e0754387897f1c4e2792982d30514f54a0e936874b0086215c4298c1d187a3aa471983ad115a142c2828ca315fa211411c928310520c4400b8495257730bc2ad94a0a50720bc1f085ef031d49b680c804310a6215c1348749057a2ffc6118b21003251a4320864316c20ef48d4815f02ca443c043920d10524e12906c82f01ba17c2887c00b0aba52bc30a5019808605348f7885310ae22b42858ca318fe495411784b1060e450a651c857108e358c25a4c7f8c822bf47d1823d109113fe09a813b1a66184427f86b097db02a48184b899d9618c47d1497d98ea18dc7548b81165613849fc8c7e929f17bc71f48d19ec615a231fc63718ea211c7d184db09c24fe49de44b5a63a31fa117c14d183a0c34754837b17c22bf492a8113847a483408982ce829b4b0c57e924882270124041404393f227fc0898043278a1d1c0a6822e862f0d345f688c9138620f20eeca17141e281c9ce897d142905369e2804301ea077408993c1029a153c366882713ca0c5c25a85e710ae312430b839113e2279c4f5938f138d12d62a785830b0e48940248e8f038e0aaa18bc54f10ae31241d583ad0c7e4e020eec9ff00864f040a693c50e8e044c0ee822f93d203d44f2834d13fa27b44f889fb278644520eec54f0d9a08bc79d414da78a010c3a380f50226053418b91b910a61f0439684b503b9151652e89d3144229e42229398896b03d49e08fdb10a61f8c4f286cd04d20e443a38d39077a08240af87031972254c2f68771096a14cc4f789f113ce315c4e3431790a61f042c889e513d21cb414481dd9eb627b44f881dd13f505364ff93c500861d1c07a8545022646e418b89fd13ca05344f445df929e422a0a6c0f51caa17cca7289f513de189466589c112d627b464c851f0d3e053466589bd11e224fc7ad89f113ce27ac44d856b221a4c3c632454593fe15144f4459190ae214c2c7d17907762ba22a2d3c50226010c3a380f5182a27944fe8e550be60a244f78f5b13da27c44fa89eb088a189480c8fc9137a199c49f894b113631ec886932888371b349418f3a83bb1b040adced517e9010e9e280f513fe27dc9e281132922010c2f1854f0d7227f43c3815b237227a40ee89e528ae4e4c4de89751946161c4f58059235640020eec9f11c72215c1c8910f0c2e27941a6884113ce271c4de88f119b9056e9e28113008652440ad89fd13d2305416c87870d72178c235854f0ac21cb4a2b89f1137a26fc4ba8981048e26cc65186e50b06185c4f28289037e226c4fa85450a8e21a400388d11236077420d8711099616442c78f1c82b718cc2ef84890d622e240ad937e8b27164c92e510fa6564dfa01ec3930079010e9e280f500852cbe4fb89e5237227a44fe878728ae26f447889e718ca27aa07ac555165d010e089926d278a52444ff89f713d246e44fe89ef10ae214c1c887c128e21e1c35c872d13e214eca628f55113622642f492bb11fa26f44b8910f1366086c4f2834d262221044f3862f008603d456c54c5a35e27d2a48d3c50e9531be6378cf89a3b1ae429d91bb11363474503546d941251b41a6897f173e2102936c113278a3054a48948e82571f0409583bb077249b45538a75147e29945088a83088a0a2429d918115d22a92936c7c1298a53dc3c3926d147253e68e08a34a9ef1ae45228a89260629ac50b843b05123b52a62ccc714f55246901885722f245dc94f548f93fe27dca38c9ef13fa27a4a2ec78728ae26f44f893c98d7214ec44d934585122792994c59b261f1b0ca5d526d8f0e1ae4a2b89bd136e25d467c9470a32f105c7aa4f858aaa183c30690cf26dd37465448a7b154e46ec535412b956a2aa453e8a6d02562a2a378d19714210e9e27387be86ef2a2453d894313c1044e1bb83a727821aac1d393c102260ddc9e2922503963a3c378830d0961369ea6289f08de30ddc1d393c1244a1bc42be882e995b317c4f64b858da23742378c1cb256a483438146ab9892215a1d3c11306ee4f143a585e3074e2f0c258c85710a64cfc456442ba932216a1d3c54f1ba60e9c064842b08421efc11f823d195a003a1d3c54f1ba6178c2c1858700ee003c9be885682270ddc2a7830705321aac9e089390dda49b49128025215a50142c185e702260e2c16781c92062003c25893288227153c14c830724da48942c185e7280a42b449c8025074e072438184db02250e9e14c830720620e9c05746ed8de21bb49ac46ab86ee4f143a584ad8bc62f1a1d3c299005a0e9c0f58f84891f153c31985e10b050dde1bb89fe890704dc67e437789064f049e28b85091e480c18b8fdb10a6) (q (ReplayFast.packedGroup 6 0xc3ca2e89fc90fb0a3c17f88d88de30ac42f4892a8a5f11cc1588043146e29dc53a8a7b14961cbc35c8787068e214c41d87c1137a26fc66389751302338c2f486e50e1a1fd42038493887a145424944738562010c74782f913de14bc18491c3061a0c445e091b90de228fc5148a831422276c5328093069a11ca378d1b913f227c435c853b25ce2cba297ce8f0562010c37885550bae16c45e0852f16661acc356813d02ba0632378c87d0de20ac243ec9e913f227dc43e892a966714bc60986ad01b63e9c24d83f326f124ae021882a90fb0ac474789ef008627c42dc85e90bda21f417c8fdb17fe214c1c887c112563064a65492b8a761ae448888ef12fe2c344958a1e965f24444bf892b13d921f64e5828f10f926ae7ed8923a68e45b243ec6b913a2275429d8ed512551bc6a288fda8ae30bec17e89ce856327fc1588c1516663a3c17c830d062227bca0c89e9237251c44d889bd11ca27944e3834d189d0ac615889fe8acb2abc55a872f0bba17bc49142b196660ac42b28307061e1bc42b889f68de3290454d8a5528aa277451589c310ee466a2b8c9f50d722ccc1588565060e27bc18790b5008615c42aa9183230e3a943788a35234641c2378c625061e0c1ca3f89c310ee1bc489289d1143e466c52446f194b20d1c4d5457193de189497086f1139a15c450d46f193de53b4a3f456593ee27d41588043106216e459985650bba17bc4f786250de22ab454291d514cd1bc631286b929e214eca738d1f0f0e28d4a6f94f48acb0ac402188310b722ccc4f786250aca29045568a5528aa27743c3834702fa27044e1896b10ee1a7c8cd851f1456299c14c8ca113062a145cb89330c1e01648d2920f05a115964f782b1008620c42dc8b330aca468c4e69071146a32842b88a1b05322e5c8ed89830c2a469426c920f23da196a2b8ca39146629148d182ff012605f4838872f0d721894a3f90d3235e26f42088293052222bc430887d0181159635c89ef0c4a0ac4599804328fe26f44e18975127e21dc2b28ca127f2469490786f10ae244944d98a490376466c1678299143d15c635c862514b229ac8cd873116a215c4a6e8a2e8de3278489289d08acb2ccc4f7862528fe26f449f89750562010c41885b90aca0a1440e8b15051e260c2b5805905a606ec11d89b3241e28bc5cb860e8acb2ccc4f7862528fe270c43b89bd12ea1ae4158889b23664c0c29d89b313aa06ec8cd914314450ac659982b113f227bc02193990aaa460c8c386f10aca276c51f8a5315324f0c508456593f24e644f782f90aca28f454f9427141e27643c391a08de315545998ed70bba16c40458b2e8acb189417c86f10bb212749288565142e280c8ce902d136115968dc86250aca28cc80489cc8acb46e435c9393199651c44de87870e5e226c800856521a54e664fa89f713de1ae49cc830b13fa46e43c391af13e14e6631282f9273228cc5028a4d139e4e4ca1953998d7218949cc8a171406282c4d893c913794e663128357107a26f449f9043139a0a249c042b180860ac465094c90bba4e645208a771536295450993c313b94e66158804316663284a6485dd13de27d4378c6f1147e294c50893c313b51bc631286f1137a4f1ca7794248de318944ba893f0de24e6482189e119f22742158c9f513f20ac474ac6b913ed0ac6599804313de1894a0689c112d626f44c0894b127e25d474a881d298a291451c8a3f140616ec4d982b10ad5531640e862527260a2414a8297142e284450286f1141620c439785ef0b7640f4a598b65139210440be88610d32199c5624e958c4a503474a89bc9667215c9a3916d13fe215c9a388530fba010c41592f3105a0be41c88bff16660c1c18789f525d6517c4db89c310ee27c44f7853b113227a4a57c28f143a3bc44e54b3390ae4d1c42987dd008620ac97987c117fe2ccca2f52f38aaa1764019816502d24bcc30a4b33a5d62d844de91b9077a2ccc44d8165093e528629c8614966726f44df889b131a528429d8a8316662a1aa50ca75166629e2a48d1251032344aa38d1b9142e28bc4f093c7069a0bf40338f22a8d3292486a8a569307020c16882d31e22260a9fcc043106217742ec85551f0a476e30780831c012e5e14c855d0ab6421ca698b96925714ec35c889510e6105c398843b12561b943e091da8107011c0998082962b0a1440e8b1505a14f0e1449008a73329244e780670ae14e06a0689bd113614ec8b1d16314994a5e35c919f882e2342405c4e710153a3e021882c9017137c40b40f5983627da021c0431a5e010c4058743164618dc07a4b238c623b2c42b88531aa6211c2ad879d174a52bc4568135164503d640587470e8603d40218ecb067e2e2461093c110ae0e4442987c10e5a185c57e884504763a3c8578703115a12c457f86b71046142c8cf903105f20c2c4f29381148229dc54d929714a9406651c8a6f20322a029c0c9ef270228f47138a80a70327a47139019949a3bd44ea4e27851214ec4a1815b13a1202e02190191c4e18dc63a8847047e202c4be8385294a04d49c24b578d72347c50f82fb1fea3ad4a5c806916ae4dfe563937f0e194a0e5248a4d0a76347e222851f1a3d49b65098a091422282c8dd8a069ba337445564e27a032215c1c8926d0e964a0c71389e50bde27a49c089eaa71f2a044a189d8a703) (ReplayFast.packedGroup 6 0x8244ff89f11356010c4198fdb213a214c415882d07560f4c2f482f9184e538c3e089e9072246e445689e50a0a321c1a683770a8a250c4ee89df0d82389a2a2c54514ed248e03382fd172108264ff82090182010c42b8853105620b461e83ab062217c4a718311002e46e43f589e50a0a125c20389f126ae0c4417c89ef048b3e5c4e342098182248c42b412b8d822262060c9ff0256091410480c0924f21f44f3420980863f6c42988d904d2082410c83bc8b1f019c2df893f11ca2ecc66382ba818309140958043105a0304104882b1fb617b417c89e913e20eec429858f272622b4282850b13de271c098861728662792098c6b102621842104c043105617a47ed885304d212c41de86cd04121bf437f932716a10306060824491eb1b343ca86fd0dfe4c9c78548b18ae20bfc4e440c180863f6c415882d268e17b45b08312802314ec2dd817d01260bfc43e88ef11ea2dcc45888bf189a03042cd8407002231f2433c341051214ec2dd817d00ce0c0477a8f5f1d6a0e5c1ca88e111d2238c5fc896b120e349c1e68ac504e63a0a122c24513fd1ede49f88f1189a102466d4245848a27e2315c6cd0f2a1bf437f9327039607248fc442b99fe166c0aa94ba849b02643628866848b010c1268245105638742f84245848a27a21e1d14b1055091612289ef049a04ac1e1842b13ea02dc31586cd0f6d18ae72a804313e218944938a59149228742228fc90a3e1ccc14786650cce2c7c4b389bd0d3e20e43158f4102fe1e347094b1f8a7624fc4a58981113631ec2cd86c30d8a00dc58f88610e261f2456249278a7618945d789bd137e270449f892719c625ac81e84070dfa1dd44f689fd088a147c399910d08f21ffc34f898384e64052215c245078627bc126812b0f6e1b344f5824d13de091402185f1283204ac4188e550856101c38081c9057e4dd23f9cd4d138d1ede4fe89f513f61ea686c89ec8787010c6008b40848b09340958043237209149ff92fd1466280c51a8a1b06ae0f0c5ff86cd148a1ccc5ba84070e021bf40dd8775196a2f7441d43c39486339c3608fbc848b27bc126812b0086313c05b87a91b5e1b349c991b91caa17cc1228a8114a2283c5138a63153e14ec17d8393088a1ccc672861721ee2cfc4c181bb0a2e2f1492e87f3292909163a693930c4a50344de89b7138624fc47288f110f221dc1e18a23149a282c17d83930a8232d474982011c064d8c9e981d904890f0e312940d137a24fc4e0896b137e14ec81e84070e021bf40dd87751f56046c1e18a591492325c222851f0e661994333869f18161f2444343c3a81a26f44e0896b137e338c47291b90f6e285c5008a07192e0e4c28f87330cca1a7c1e1925c8f6f4e4c65a8a1f145e147c3db4dafa72646e472a8d3b03ba462429d89bd137e260444d8ce326ce4d4436092d7153a39a41c985928f534e4c8dc804317fe214c3ee87db10ae0ef40b28b33104214e42ae855b1cde003c59f81c704fa205c3ba87a91a66185c4208d1f937a347644d8d0f8d8227ea627c24d0be2401260cc1c9167d2f069e58b51a0de1dc23dbc733088a503478e89bd137e19943338927181611e43e487b693070a241a38b3f03762d645e288e711ca302c4de87f11599164e17d8289281a3c7468089bd0cca164a215cbaf1b5e26f220dc30f1e5509364f48b510256010c5e08983272627bc8ae841b104214e42c88043231226f449f824d080e1c0437e823d0f76136c27393bd263a10aa126d2e11af240f4126441b88364b849c9936b231225944de89bf127e23944c693f31832285c5078a051392282c50a908102fa31ec3608cd503f207d434f869900ca199c6fe4c19a7260a2460c89d913be1b049c04983860e0a64795915513062e5c62786cd19f533967928ca1198f06ec75f4ca19a1e5032637d33f10b5313e3078615234a136432d920f0f7605041688823053e4d7c37e4c3182be064a60ccc551ebe2932609c9cf0726272a597d3cf1442292c4e982ff165d2f065a8812b008620b442b88531d6e12c413486cd062607bc5e088250aba156c00781c9297a1bfa5e0c6cd19c92d46021882b0bde2d0642b88530fb62d8442b812b008620b442987dd077a0c4c10cc857008620b442987db0fba2ffc0f78b51104220942ae855b001e07245a0821903712d460b2937b0c1e185426c84c10d9e209c15f87009667183c30a84d90982443ca534b2f94e629bc5258a2113a61bc677884b5977621f2095c12b13fd11ce2aa82b18bae16c48b5821e825704ac15885d7125504ae23982b1008604ac25a8aa30de230545418a65088a2a9c3998a750a7628fc514828f2302539455244b5856204ac2398043096a290451b91a31472214c37887c129f112d625a89f8906717b441a44b58256010c47c82b1025611cc0218b2f096a20cc7ed885307564e342828d38896b466435c868d008617b49fd87871fb6214c1d587c11a72142c282945b096a185c5b191b924da51b468e834d18de30c2597c2b10256010c378c5e910663f6c84e83ab271a1494019412b93ee27a409589f88a5f43f44db8879068e0e4c954831b0072406a095c6f108e614bc8cc847300862364158868d0be63f6c095885291b30c1c416452f8de214bc23982b100862cbc2f688d8965f1ae49fd872f1fb6214c3e0826922c2051c1de48d99066))) (q (ReplayFast.packedGroup 6 0x3d42466c2ad222251ba45bc34105123d7c4e347fb85122a8452d89e300660d04384ce9f0fba32ca2c8c7430b2220aa336c749048917ae2a0943e857314ec15c44fd8016003415544f189c214d2269c03305462d849f08826885727a44f78f5b057336144fa41878bd6061c3574221919a0ae443241ff9172235c77581fe82a31b1436186c10d7214ec0a8878f04e63d044de89bf136e252c67188790442166c2ca842b09fa13c43fd442b82aa19b44ae8961116e21b4775839526c50886384870b2211006e7a089bd129624fc00d853b0ad615042b4885f122a1074222842a82a30544316822082a30d04144853b19ce26f44db893f129621e42a088651172235c0ff8eeb01fe05442cc422186820a2429d84d310d6220447088e51176234c42f887917f226f40ff8eeb1dba416c11044d39102221442f88cd0573018415c4221868220ec5d784d3051208840a8839726c50886336895d12c2220c43683950441423e03486270ad51e2e3c581c1169d0d8e2dd83629cc72064a494da58a9e36925f6c5bb1cc5045e0048116972f15545cb46ef80122fb2376c6ef0dd9079e1dc81e6a02b05b480a4845908a363221dc73108753b7e36c8ede8bff14f42ff40a5854a0292465cda9119530fe95f8c3ea08b1f7ca2786d320a22f444298689208942369618d3d249141de3ef88530ce21b4c33d885502da41165e5872b006609843b992dd09b6017a297c28f0a5d030e18080c29e0f16ec783436385fa0d8a6d2cda50b0512062ea84809bd70c344f247d38fa637aa81ec11123b9398e29d8e62a06b1b5c9254e9f86023a7a0eec70703b9177e17d85de822f48bc08b4f5d8bc23d727e4c5c71f91321e2dd8c8697db0a945f6501f8e5e52ca376c6cb0dd9091e397824687430e849a4501b85364a3a0f3c7e903cd406636b92e2a02b00b48f34ff59e564b22422c84524c13fbe011921e9f4f189c8474eab86123aaa6ccc29b1b313d16366948c9e170e849d6448b8046122a592c58116493b7e41093a29db317248224dc5801a371276bc61923693b56144913a98cb0a1c6324d7d904a35f267fc5bd19fd3afe3f294589d7b19f484e427b8f5e09ea75cd37d21ed232e11f88ca9d4b14f49524c798dae31e2467c54d119d3a3e273921691631704911466f877e22c2239c66f08e53a0e36894b09cdf18f4a144e2789923fba709c82127b5169628685a49b6b0a7493845ab8b5642326d7c3f520ed36a611f90aa83af220c4408ac503ae217a6c2c2890c4a3ef46654ce58a76314c34b869f0cce05fa651c79d1d79321e03486271d69313e3338c2382ee1a620ebc7c903ae1c3a605c7c715891f4e3ca87d296af3ef4a064b33954629dc54d8aad15561ba45334b23a5d624421a8c5b106a216da4d7d3ef145525f65378a4b13a621f4510492389b61ee2401c5d90b6250742d7463f94a2295c3748a4889ff177441843858c6e18fc63a8847047e25f467684ff07091d8e6df89ea8dd31ddc7c845919d961e9c64388470d9e2bf411d82371a9e4b4440b42458bde20aa086c3131059030640b8da90a6102f60608043105a02f408691ef061a0c1c258410d821a1644060885710a604341dd8b3d008620b49288e1d182a20ac05e8c0b0722529445685f10a0a125c20386e91d962c8c19f86171666091451b8a3d25fa28cc50189cd18a640d46da4245905a0be44f789e505120912374c8530a16328c32192ba821b0304021882b017a302c2dc882d05f2214c42b826907221f044018e330fc60ef40a38165270a185c320864315fa18dc9be85351aaa2b4c10d833f046204343b18fa10dd217bc4fe89e513de30b48dc89f9135e248c4f849af94a64a0c52849238a7627dc5ab89f48dd346e42dc85f1260a248c5998a3714061ba450d4923a3724c1459989af1246313c50e49238dd2283c4e4801114091ba629d89231fea3ad44ee89d9139e276c03486b90e5e52e49bf81bf0dd236024d7c9af14412cce80c8a0a935f29cc5378a4b1412274c482c77b17763372401c0c1008620ac05e8c0b105a215c42994a5096222b4a4c8c21183a0c4461e83cf0a0a142c9de80170be2212c24b930f135e436c9d840bd8182214c42b8269268e308c5b083bd017a057c31b8803108d02f60608c23029a2ffc15e8043105620b417c885310ae09a41c887c10be60ef40a381651666208429c8c87120a02f2663c341286a23847af49058bde2412643c6310f4e3e82482d2eb237227c44fc80f5298d02f68dc85b90be23b7c9758905146e28f451c8a331406273405e8a1a920b241452689cf140a28747cf8cdc920b313c4828f9f05bd313e5108a01144e3ae44e54905984e475c1a08c4f13b627644ea8ff5286a226c49d890511c223f47068127203e3b649b14c4f86823bd44918a80984f36145374b33a68e2ffc6a9861516661904321930f09822efc006840326712f7684c88269767010c4158bb318150306060804310562f74605c8532406215c8bb87e525e52f7602180c1178b20ac5d9c85310ae4d1c3ee92f2972327a4a2b89bd11e239ea5bac9ed0e6627f25a8ca4921b2295a5a0ca592012278258fc4db0df926ae0e490ba841318945b98b9f122231ec7a286c30d8a017442f40c1808603045b182089067138c37e42098182010c47c82088a8b147c78e437799962f6c62a42098182) (q (ReplayFast.packedGroup 6 0x1a0c3428c648b3f28f451b85bb0b3e334c20d89cc829b286c51c8a37147a16ec51992fd017a19740a693ff19a6273432e86830d0a00cc95187dd04b619b45a48a35120628fa0d3c01b13de069c05e87fb0cba34ec4f28b8923de0a64183925522862e5c63f88271c02212c6488b8e9a7727c44fa89e51712495469d89ea9c27276c4338a289a7716ec68ec53b199b279c4e388679916324c43e47fb93fe02f432e81a70ff627c405e86850d06197443389f5060e14ec31285bb00660ee45d8808b0b3225245b98b9f1222333458a4ca18b76189429d8baf137a270449f894b113625ac8ab8c7b056e0a5c14a90890d32217c0be8c59913a01aa433c53b141e281401993930c4a16ec121883d16ae26f44e08297052a252c4b58595189e2b1a3fdc9ff0ff639544338a8127ae297c544944b197a3262433c53b10ce0a3c5138a2f275e3f2450f4867913234ac4db844528a51fee4f2941913e227d43fd830f1e5627dca3f94e913791fee2dd87fb143a272c5d7881182fa3b923fdc53b051e323c44c89d9139e26dc81d43c3835207aa0d3c1a7029a27920d3c0bd0d0a1a0c32e87fb18ca069c4088c590785204605e866d0e9220b417c89ff0d061a146328811254600ca408c391250e0ef412d88670eea2042632c033183b0ee495141a7834e27fc4fa8625183a1f4442a83bd04b60984779877520e253d452f4c1d93f643544f641a78cda1d2441682f9034e1f4442a8391077a096c408877513fe219e5a0925710cd2d0687e92d51071219e4de89c3113621dc43341a796822a2c5508a5b14620a3c0d34b418dbe517c4de89c3006621dc4f892a30a760e4468e8867851e52bc51347fb941e46f40198a19254618945b091b916ad1e0613388548c5f3cac5cb4377a18a1e0425441a7872645f200dc0bd0ce202f40d389f90d821974341868500363a7c215852f06ee16466108e3325d514be0ff8a42885707fc543437784421b0401983ab10aa1f949758ab31562346c54e8fc906ee29a475b89de84434c040ffcbe30065006e342868300361b0435b80331d2a27ec0a8c79d0fca4b7442a401b8a5e27bc34286830cba27a436286c30d821ae440d82ad0be6006c0a88a81149a512c1a089bd136e270c21588e511e221e443b8a23196a319462d839305f608040bd822103fd05464ff86b913ea206415685bb0c4a503478e89bd127e252c1f685948037206c970803310ce090c00d91631501006e00d8a9f14a227640a8862f06ed006e36286c30d72206c5a0862506ee3ce478e89cf02ee05ec00d8dfc8a5f27bc34286830cba16444f486c10d72206c35b87fb00661f7495183b904b62d245548a990a5e2a0a5a4c7431d6e164e40a8b49102114be31282ad272616ec1c886c50d861ae440d88190d6e4bac5298a2925ba0bec2c987751f4e32848008f25099614ba2c8c6b70b224bac3e891110f2e4e1c42a47fb80664a8c1dc8c1d0ff62a2a60ed2a307720ab49c9922d0572294c4ed900915311fee52d89e314620d0464042b98ff64a8a0d3c9f9017a0ae40d345638612385a15cc6850d063a7c32e89ef057228e45228a3d006616ec1d5885504ba1f942b1831107be05c45fd8c21105e28fc2f7917114692fee5218a3d148e4ffc3bc8ee51071158e1d588550fca0ab44e6856303a63aa40c745639486291c9ff877918aa2f6c41c42b99d3e1a0c34289ef0cba0ae41888bfb00660eac42a825d0fca0f7c1ec8171067e30745438a8915022a2c9eb87791082361479c8d3b137a158c79589751a2e2a0a5fdc31117f630766108f5097f727d429d83110b763b348b6882d105e215439685ef0f8233d42228a6c97c70eac8b942b98d0a1a0c32e82ad05723aa46fa803303a730747198c210756215412e83dd17020df46d481d309b6384c3098bfb20e90ae6970828905722a0454593d7006627541a683ab00ce332c79c8855137a05c412e88e51c760f7a15cc2890a760ae48b689e310aa459c4888c8f129228c474d830917c53d464169253105d3d061888eeb8bde400a766c53b1b093a7e34186851c8700cc384c3ab254510ae5408a8914de4f5ca2589c112d6326452f915d291d069e4f480bd0e1227bc215865d0d061a144b081a713e132ce3e186e8834f27ac14481a71c860c2c8ae8e550a7600cc1dc885522ce32ca721c53b13fe3adc72a8b7513fa27b42228cf50f821f0c42a89fb0f3a0ef436692dc834f069c4c1c94f0e96387223cccff1296259c4a6892919c6111428f8fc90c2e188c42384790d3a1dd44c18c6899670bd4045891112923a6a0d3c9fd13ce27d40d389f692c327bc4f8896113d5306e6408ecd1f75258629d88b7286a23824aec3011395219e5508a5b15162ad443389e291af0bec65a82b5037e390a466c7c314f11c2638489e88ff71e5496e470988561c242c889fe8e1302f421589ef0e1219b44f8865d08560a244f78e550ff627dc4668617120627b2466cc1b108e4444466877512e227b420b92648ff72a2c9318a6c8e131a14341865d25c21fec3848a4d0066273c29d92a30772323c50e4709a5c20a241a0870912ba17c441782f911ae51cc4ed894911c63d7a46bc8b711ae23845fc8cfe8e132a04019870913a925763a4882d05f211ac4fb88d78a760d0497082890fda22dc47088e917f221d44b585950892233430b938f1c1a) (ReplayFast.packedGroup 6 0x26044f7810f0b1e0ddc4fa458f956a1d0c33688f514da32dc5594377927e455c20389fd0e8604264159347105a042441088230d9e1b44007811101b1042638086fd1ce2254c3d58b27054e042419e410f803600041aa88e513de4b840878a9f13b22a843a18d5d06020d5c9a38f5f0b1e00cc142882106ed043e1aa88af0e1e2ad44f18d5d00ce0c0476c934728ea022c01983b3021e167a387c93f0d1f410c4e346298412285a313c685076e215a2b3c51d0c521a5c65e905c89531b345a48dad159911e669d803286ab3b2c3188af886a71e3428e86290fea35a482e41a1964e05e6019868510ad030e0bc8698800300044fb40298f86147c88a8733198900064f2802900362e3ca218775057217cc4f589f513e227bc9758315018624244b3898b133227f44fc847900020d4c4f640018e5e345c28c851d0a7616ec347862713f61f0c3fb8cf504e6111c00e8889126a236c254875703421c3c4bf897304e207f4000943e86a71cbc68b85bb189e317c4a791ab0ace0d4c1aa89e71bfa0a1c7ee824711e5345e3fa88d58f8627ea2b3c72f196209cc13888d513f511e639785bb0ace11e262fc5bb189e1cbc68b894110e6091c3c58dbd02fa317c34f4dbd8e5e277c46ac7c311aa1fd268bc72f18aa277c3e187f70fea09cc13888d48acf19748e0828d8f82214a061d2eb12ea24fc45788e513fa27e42dd853b211e345c39784170dce36f430b856710960cfc4f68417287e030c14689c7056a253c8d54dbd8a822b6262fc17d189e1a646fe865d06aa43ac42b4b8f9f72211a014c2b9003600a45058a09141e28145088a1916be284c50b872f0c4a16ec50a93a1210248240974029805227fa46ac5190f861cbc35c85bb0a762b146fe88d5122601a47d3908f15ca389c49d875716aa06845734acd80660edc69d40298572006c2f989ef159a2a0c5298a99247a2a9c29d85bb06ae2d7c6de8aa520ba34444de802912652d7e5fd8b5e80532a9c5528609137e2704671898d12d6313c0144b5f964e34ec0198b4998be0aa408890108053252c55192eb16be226c014866505162e3a566c2b913de27e44fe8787169226f45664dcb805a1a1425e9312969327d44f88625127e25d429d85bb211e15045a44d3b805a1a140879227041a003c25ec4bd05c9317e3f282111d7e1b6425e877297f71a0c81c84bb0fc62ce457f933b0c2a46941d383310edd2e3e2ca8ee1158d2d7e5538aa51b7a317c5a18dda96931e1c397943e96170e64731462b850e3ef21bbc68506ed167e150917f05ed164647288d68a5f4cdc00786d9220510aea2382b286f30c2c7754377805a043c307861509b236cc8d2865b0676050481e83770982003410b4377897a084c00742b9803608266ae934723a2357498f885683a71ae40e941a78c4a2dcc5cf90ff22ad05363bb87c310e626341238ec706ed006e00d80bd029a069c2c882b9061a082454d8a77279a08be2c88aaf0d061a1441680330e5a1c241d58aad10aa1f043f28aab25d61de47328ef68413053400d82b90412069a110c0931b95082636086b90b22206c40c80bd0d061a14110820922da08bc5594209978602f43418685061a20b4721862b085616e4297865d04121d1c4fa862513fa07fc57a42098b7228a45538a99247a3f2453285ef0412276a15cc1a7017a284c3608a150d061a140ff422fa2e600ca0d3c0bd034e2a6c53b8a41142608bc5578a850d061a14019862b0e120eac5158aad10aa0a3c3f291af0ef22aaa0d3c1a7045e0c3405e865d17861a0c34285b905720de42978033148a1d341d58bfb10aa05c47da422f984208ba1bcc62b061a20b45e1837913e2167c3a389ff13ea18944fe862f9f9227b22cfc53b0b72167c513828f191e2c2c695462b875244643c080328b3f14ec2dc859f14622aa42b28c8f13c5167e29d85b90c4a167c7e4862b1452299464785ef13b518ae31285b90f0e46bca7a8839051e17bc4de89c11dde272a2cfc53b0b722a9c5178903191e29ac2f789e086f32f0c186803314fa29ec1d588550fca097492383df07b217bc1bc42b99d3e02f20e9c28f044d069e05e8a0b1d3e285c5048a0f0b7614ec32e86830d0a45b4019885522ce1f9450a908302a2069c75481d3031e37ac71841a79412286444c8625136e335a0a8c285239646e20a6c9f9034e206435b801b0d721b040a88a39140628fc521814d148a28cc05e865d1692286c2cf861721464ffa0a6c14d0e860c1c67d862f0c5505460d3801b057202f432e86830d0a05445af91ef17124baa5afc0bd0d0a1a0c32e89f11036206435b8b8f13de2d7c69d8a5114b6296450e85bb0c4a3f24524841b139e0826645820912912d7e183829919f63c242ad8b5f277134ee4fa89ff18cb16ec36286c30d720d1c312883d137a270449f894b12d6455c63d8cff1d361a5c01b84cd1c552e3e35c8a751552294c54c8b8f048600ca0a8c6c10d6e282c5048a0f140a527450a803304862e3c0a88a18971f16ec3628819068e189441e89bd138224fc4a5896b18f63a6c2ca8c4f006e2b1a15cc6c1017a197434186851a76319436086b71d2a0ae45c78a8685731adc3a1882b180216e415c8b8f14ad0ae640c86b700660ae4516886713bd34ee35b949d142a2e3e15c8032834f27e40d389e8969302f4341868500660ee43c091188ff7)))) (q (q (ReplayFast.packedGroup 6 0x1fac385825d0c5227bc4fa92db0746215c32e92eb045e284c5578845145508be18a824d0622077c18889f71bd608bc312888f0f9a3eec4ef488f8c4a28b47558bdb241508be518822f13c509362dd92db074621543e092eb105a20bc1ec83df0e5a0da40c78e53049a17bc5038a1f108b0a1c8d74629874614be422915a86c70354000801b1c662d7a117c2870a7640944a4895111c622cc1b140d5800208bc89f8001045e0c3400d829b06ca0b4444b81cb17860e8c6d180d50a5d08be00d8209045d182e416882b0acb0c442f8422f93de006c0008565289a0e8c42a88570d06459c385865d1842182c54d8a13155a2aac557941f14560a1c7dd877913ba46bc188822e8c1727d40008c210aca006c1d188570cba21542dd89ff0c4a14eca26868322ce1c2c30586c113ce1f3431481df050e0b349768d2a8f9b1b043bc934b235d1c2e18491468c1716ec50a8ab115ea1d1c16688f913be3eec51645658002308423c801a859b0c44795414d9b9600ca037c93f113615a41498291201900064f882b913de0b34037801b000215942f989f913ea27f44fb92db0b7627fc29d872f27aa27ec3e18cd71a223bdc4df89c1082214640a6896b189e27aa2c7caa715462a645548a6521b22a922b2c29b06e221244258d6315fa31fc11990e928250716004864315fa0714a0942cd80360824000801b00de47bc5af424d8aca2aa2037c01b0412006c0008b890e16182c47a88210d9e1b4416689330e8e395444790990b1e4264368882105364ad4167805900de0cfc1b687cd259a19749988f651326093454f49938a76189463d893b12822fe4671902525e10b3616689ee92671b443678821003600045c490991266163e187858f004646946fd8b0f0a121302499c6d10d9e208400d829b256a0b3c85f883100de0db42f892cd085a377438284e121650b3647a86d11042182c00d80010e162e2484c89f50b76072c00d829b02224b3480d865d0d0a0cfc1668057011602cc74d841b129225345cf8b1927364d4441e48f58c16006c000870b17120a6c41385390aba2bfc0e488f50e8e4f0472a90af0eea223c4c982f9061e21b4a0989f5159a24cc557486d804221b2566c625067e42f43e68843098a26f44df89c11386252c4c08ce312d621dc9b392f125ae313c0be809300ca349c1e6859b1d824bb24c9c1c9053636d41678059067e1f364fa87cd18e624ce55a8a6d00522aca47ac6ff0e0213945c1886d803e1eea305c01b00021c2c14d83070766451c5d8860b0d9e1b4484c93550222122c7fd833c8c17000400d83b31762022c183914703aa04243858b891a163c249bb85390ab62e5ca6994eb135636d46c4915d0d061cb49e08059067e499c9ac87c10eea182c436888f94ee29ec9238a7c8c17182c54d486d8c161f323fec02914911f364998aae8c17182c4c288bf0e274bbc2cd470b971211e22efc6cd05360724a1d458f85364b340888de120360b2402b456780de003a297ced310591036187829b217a42fc16881cb00f200920a9c6cd0f3a44c438180c90dfd000600089f0821339548ae92e0800327e44fa801b000204241aa8153041211e452c87c314ad055e6ae83b72901054e00d800102120d543e089ef0a7627fc31281530c520d5c0ab82870a5e1034332866710da264c3e686c11f7a20f2297c24904a609442ef440d850e0d5c31285bb0a7610344a585950e16226a206c9bd1079055e1ab86250b7614ec429865d0d061a140198fc71aba163c517915d107a4bb468289bc82a7006c3e086df0f86054c0ab8a1516922c2442941578f8e1f2431285bb0f820d5c14382fb190e055c49f88f1129616ec04b9157050e0d5c31282fb1d6a01846438891123214bc32e885b0722422c0ec840d0f1e477c816905c8a5f18942dd8fc9056e1074268856682af0d5c3e4890912ce26f482e87f10fde1e3c3c683c50d2e220c0ab41538f86006c3e08153142a2804366852e82a71f1c3e487c30c4a16ec3e0853b0e2624fc4a591572086150420381530ffa1664366865d24ce28b23fec71312961f1c3e487c102a616642cd865d0cce11149338ac7143e065c3a38e7082a70d5c6918177189e054c4b2896f173e21dc877905c8e271f1c3e48967137a313c82e87ef0f1e1e3434f817b111d14be15083b31e1214ba084c9ef0002006c08489bd0e2629441aa8a5b0c4a11e452b820919ae296223cc479164e1ede341917488f32d2481c84788e271c4c4fa47578496085a389c9e5000204244de89ef00361c4c1aa89fe8e270d5c312883c8e1f0e6413883ca86a7147c1a944a985420bba1bbca3122ba29b21a9cec10ff9042608489ea821f111c9ec410993ca006c000835513fe042400089ef021e27d2126c7750ef212a454e410f86ae1fb4472893f0a76410c8ab8407021e1cb45ba89c722ba279c1438cb503761c0435b889a821f16ec49f86250a82455c821801b13020d4c12689c70e1e11ac22283770e26043c0ea830b228d1c3e36f8e2b1b0227b48ae89e6849b111c1f4870c821f14ec4a585bb13024f8c50f866717ea35bc204824c8213043c4f7800100360d544ff810904122a7a084c93f0c52410c8ab84070b1e27f439681088b1f08244f04377929614ec2ca86650b36055449f854113020a1c17d8b170f6e2c2c38a410f803618a400d800106aa) (q (ReplayFast.packedGroup 6 0x118c3f48dec9da70c3c4d14ea99d521a0c00080331ab71fa46ad4ec3a8720642374c6bb0dd13aa60008db11ba32f3c0194db1876a478a699c4df0a69341e3f3845d0e452c2e5e78b26819f1b2c41084590bb22c2c2d98831019e005a63ac1e90e5130e60168c388acb15944164c638a1a14443914c3995ee1d5e3ab833c97bb0fcc738425984ba09643924b97907227fa5c7ca11150628a466e89da9707105c52f8c5513a12cce9738c828c7f439c31f4b1f804236c24aec9fb0eee27f2103c207067521160e38bcb167a1c92375c2a725e918fe3758a688c7328441438a288c23292c303ca5314ae1aec31f43ff9442289c50f8a2d14521aec7c841c78e4e459c39141318d96118c0988b3e82af142c2838722829b1c9428787268263534c39340bd8c2234cc26b8b1e8003000433880bd1fb60edc4298b3d1f86053409885e9105620bc3a38749164e14943f186ad0d661ed431c80c9031a036c24a4131800219c405e8209000219c405e814d02ae214c3e08fdb076e3f0c2398845038e2c9c3f1850b0a0a4bac96d8131171e185c31a86391ba24c3c5c181bb01ea0e244ba86e713ed0e264de8c6285774b6c97588431a0e27da0e3c3b30ce2214c3e083b707222c9c3f1850b0a0a4b6c3da8131172e2e3c30b863925a649b40c683570d6641742dc89bd138624fc472887705760e240e386150a7215ac0338deb13b9071e1c88331064a071a1c4ca21184e2cca15dc66f12b9071e1e2826d048206ec65a928b0575055e0008671017a3f6c1c48157038d0e260008671017a3f6c1db83b51f86214ca6b80330a16141409881110c6a18e4969855d07fd071e0008671017a05347ed83b71f86214c1c485ed164e1f8c285850502624b4c08888250ab62bfc3038c39038e081c8578c750675044630a8111065e2f721c4c6711fb60ecc1da885310564f040f78b270a0a1ab49698ea910422bfc0e383889d53142c7318615022242649b24e698a021aca713c4451ff136ce0af86b29af71b043aa4d3b949a28744e78cb38a76409263ac86d0f992f961548be49843108c0074bfb850e056a352c6a510552f16827833c972f292c52a8a4d149247045294b8f951629f45578aa9238229b2578c00d1ce1264e09c83e0908b17b457a46739ca627e232dc8e1196918de1aa8af10df9163e143913887ff072c5c143558e0208f437e419b850e0bec117414d8c6e31d45c7915b06ea2be42708b2b0d621ab433985ed0319000600085550d0205342ec92ff22d616c20a6c0010d0202f47e1814d28ca2f120a6c0010d0202f42aa814d06aa308469d865b17f650ac422819b0536349c41380ad07fe2dc41a8800f0a1e18540d78d7b064a020c16a419b80021a0405e8c2106aa196c7c2814d17f6317497589930b1e4b6c30b89ff03364d842ee8287172e29dc86b8a9a972f0a1c4fa89ef1bd64024a344845829a000434080bd06aa196c5fd858f1842264c2aa942b25d64b6c69d8f850c2e1cb45cb92ff108a3bbc0cd90cf08b60c3c6e18615064a502a5cbc5dd015a513c2878b7083371a042aa92ff0b6210f422d808b28160e44599819b14aa284c6808aae9667292c53e8d011411066e5999361172e066c8388ec2972f0a1c5358a4914d20bec58d4b3395422ad45368cb31565196e0008681017a0d5469d8c211f0a05342aa8033076a2d246bd92db25d6163c3e08263166641f48cc865b09b2389c21e90f10e1a209c4bf898105362e7c4cc8b9727ee34647348a7c9a7700bc58983b71a765262610c0010d0202f43408ba98766215a2c7c58f14e90d56340885306c6215c31383b3115a2cf42858e26829b000434080bd0aaa0d547318ed31f0a469476c8c2117520532610c0010d0202f41aa8f85234a3b6474f82171d5242646108db321d12ea62aa8bf320720cbc5d44eef8d02155497f88450b62116ca244ed986aa1a041da8b49244e3a7c84c8ea89da7155473183550d020ecc68592270d9e003a4d8c9b1278d3b363a588f8874b1b3c67d424d84f20e941264ec78042007c3df4eab84ce1dca754c5551cc6209c14d81cd0dfe4f045804e9f89ce1eea734caa9156a29b435c8f908573028c18582b91cd9398e368914e9ca350dc19d4e3b89be38ce40b880f04ba09f21ffc40307fe389a610c6d11842426204ec09d0b65389e2aa936f0c29385e1538f029bd727444ef90d513b5372e6e58a5d0b9227426e5c5c70b9a274a422c5550b5e16c486788449b7b189452d4dad8bb2394226ec49b0932137429a4da38fea35be28f89f49ad305f44e34d27861e13fa682ca3d14e629444ec8a0f06823d7a662ca4b13a60bfc5104c73961e295a62fca99153e298c5bf8a9c98bb2dd44fc4c2180021554a3b8f84972f294454f8aa1153a18245074b89828202225afc615236e183a599d2eb16652c3e54e94a91cd21a724c9c99314412c2e24c83f922dd2bd63a5882a959b46344fc4993a5d628b45148a2b144e28bc6598a1e8c7f296431f8a5292674ca450b48f585f63172459c00f013a3adc963489785f62792447cce311e521167c086148f9b08fc1c74363a8862e3a15ccbcb05e509361ef83d90276063a000c00113e108be791883c81ab3d8c629401ba2660cea000c2b90002006c06a889706ca0c341d18f0b20d60f6206ac0d50002006c1b183a310ae513442a868322ce) (ReplayFast.packedGroup 6 0xb42a78081104e27ac2608da50b7213543ba87bd19fa50bc02c859d938e16742f2d0fd13d116766df89bd138622bc43b90591de227d226ac5930a9e204c06485310b1213549db44c19a5a27fc121859c810334b43a189ff0e5a090c64885e5010213042cec6170c7614c4944877525d6340c4de89c1138625d44a5898112d621dc4f889f71202151c4ee87b71535151e4f686e5081611144fa89fb17ae47ec2e087cb0332151c2ce869910ca052c4484901937a270c4c08da710ee4fc44ee87b794aa29048cd8a2a8983153c2c18589276e20a4201800f09823c446e14081992234b44ff854f253a02042dc8617281a26f44e08975129625ac4f689f725f627d423689e713e237e44e340818a9e16249db8081080652b2378d2eb1b4e27e22f2c6f3019108be2a78633091e19c49a641ff80ae153c2f2885310aa513c1da83b91a5e07fc2f3882f1806240417c91b913ca016459289ff0b06185c117939327c907fe1dc83b50722015c2a781ff104e1bc42f1882f12020b0418946f18cba015c69793311dce1bc45f241ff8cba0e441da83b90f6e34bc02b90990f6a07fc2f1882b105e24046d2831305920b2c914922483ff1adc32e81ff108727f44fd87fd8f8627e23dbcd2f00ae153c3db882713760a140248053120250bc2f1861716cd1ede35b8c91071a4cc477381ff0de327f459689fb0ef21f0ca5187b713ba28ac6df86f08bcb1f04134826310ae1a043fe85e70bca3e6c73745e58bce240403d8071105e035c02c82f91c82300c415854f0bca209c1428ae11d6e4b6c3da89ff0192160c30b863b0c0a14d424a843d1bba00341558339067e27dc42189bd11ca260415a918a95c3153c233874b2782160c3018e47001e0a9c0d689e50e0627a44ff87751da9179687690990f6a1d2c06485e5092a008c29a49019056153c796858715c233623fec263005a09a43e0854f0ffa2e9c58788271202178c1c6882b105e1ed4064929d0582161a480c54f161e209c02b802d0f8209a48b3825d04c61ff45d388570d0237345f582a109a62ec417a800f070e0be462e89e9195a4b6c3da89ff03a2515c0ee8241137a3b544fb922512ea016497d8407120132b62148e7110524a725f5cba710ae1a0432e8be583fe2ecea0b89fa961f00b43e0826922ce098c3fe8ba710ae1a04411907f21da153c00b90990f6a2c3c2f184dd019212546998582974f153c31e944510963e6c8428588961f1adc32e81fe8ffb215c340865d00ae153c5f287fd104e26ec7848049161d2d9e773933127260774a0689bd137e270c478898119c621dc9b392d718b60bec0cd83931a0252ac05c8de313b12c3e697854f062620bc41689ff0bc61d2c77381ff278227ec2c486c10c2e3d320eec1dd14251ff6648838d10461adc02b8d2f10ae1a0432e8c5d03fe4864045804515c216e43fe8aaf156629b45f58a8a8ffb31743fe8aad14d62ac45f58a8895c3153c41593c10b0d1ff662e89f113f22b843bc8beb0ffa298a570ca5714d2277c5878f4b12cd1ff656a89ec83ff4cc40ff89fc8f6f295452887fd149907fe4fc89fb18ba27d46d389991959015e02b81ff062f1a0c5e741ff80ae426c25b40579d123e14721854f0f6e002402b86831f86305442b88531766010c1c887e30a162d8c415933b0c2a178c30b80e913fe46e40ff8a41062e284a0ffd1b903ba0c5c4f440578f6e07fc4118e891f0a390c7b18e3900660eac5f1885710aa48ac648865d0d021f048b3825d17ca0e348e58056871b1d1c5b340578166002c2a78c5d26623b9c5708b63105627f41c680571aee0f745d3833f15562a6c53387790a3e237a5d3c9fd18ba07741a689ed275635bc46f438d8a9e4c54833857d031e184c1ee838d09812b8677393310a9e4f045d3805920ce01dc0c7815107be0f7417c8829067e160c30b8f4d045e07723dbcf630a9e2b843418fc30f6d2b8657081ff1d123e147218f631c7200cc1d5885710aa005c340825d21da3e0400786d11f6a178c26e9121174d3e060ff8f631c862b8401983ab10ae1a047c28e890a9e1b3c7c08fb49d1318a47444ae195c207fa7c2c6330bc219c47ed8fed208112de7b1803283ff3d8c2a7882703fe002415384b700661a0c3dbc8530a16469a25bcf6303fe12dc2a78827054e34bc0d6829d0012390c71c83ab1fb6215c42a868104ba1edc5d3882b0bc63ed437f870110da40dc2bd94108f6f419c04044b797c61edc01941ff8a9e209c7b181ff00a612dc7c286831f6e214c31d910e9f0b153c7b181ff104e014c25b82a91a5e01244dd800b1c8638e40198b5f07561a04338885504ba2e9c41585e31f6a39c42bd92c0974f153c5d393c119b31ed40644ba78b12161c8328cd8896f2f8c0198683174d07fe7b1854f03fe1a0c00784b71f86469a0ffcf631c723ee40ff8f849f733d8c60a83a906121a0442a8dcd27e93e162a788271c863d8c71c80330756003c7ed885710aa1a0412e8f8108ce3e145b182ab0c523ed42148e709f6b27f496d89f513f227ec4f6802913e13e162a7874b1c8e4f0430185890b06419c41492a09f0338e421085e317864a72721cf63268e390a2b1c3a90ac53d8e342909c9ea3118c0e34f39967e39c40e6802308653c2e93b89a49a7734ec5254f038eea1bf496d4eef948a380c5174ea98c4e3aa276cc00d0066))) (q (ReplayFast.packedGroup 6 0xd8c2c381a1008622bc014805702f2184c247929d1df6002c5af448f8a9e01de1608077104e4bd493c41798a9e0d8c2c186171cde068424788af00ae19740bc43638342123c02188af0052015c2dc85e710520c5c69792db03a216943e087e906c6185c01986850d55169618b885310aa1a141de82650b4a21121b1c363111d1676513859d141d014e03b8f7e808700a42a780430c661b2c39c8f190852209c2bd92c100a6003c0d9814d267a1c9a319c04300523184319882d1a5e3362319c54f008600a4417857b0dd618cc9b940438052441c021488f94b62a845188a8b14da2aa452389e30a3e1cd443e888f0fe90d8e68189bf1382270c671896b10ee0d8c5288a5314921cd4635436393ea0d8c28f87f50d3e1cd44c8c17d13b50d8e50f89d1233628d2021c02918c2010c0d086ab034200a4630804306c6015c820854f0c2e18f496d885710a605943e08615093e24e64ff8c2d1a0626fc671898d28c24fda3e9cf290fe90d8e02b8029115e0d8c309c7e718dd0d8e01980e58fd2214a021c05701ca19740d09041115e153c0218e6f0b06185c0bcc17903a32ad41b18a5882f327fc68189c112d61f4a021c02901ca1a0c3428ed90cba068482080431272269c6ec8b09001e511401486d50fd2090c2dc88af00ae153c96d8df104ca1cac1fd86130c2e489410d817914b229445268a5b1f8229220bcc99113fe340c4fa89c112d61a6434b817702f637f2021c0290d061a1476c88af00ae153c0e880331a5e37c41c392db0f6a0e44a4d8179244a162402c8043146628744e78a0505fa3b52021c04313230d8c55a4043a5b636fc4ff89fb0086515c3048a0292db0aac00786d5104d06860d086338052356c58445a58e521b542d240e5a08222bc02b854f0bce03944e2868500323eb486541a1805236c418b81a08b3b0a1c1ab859c81cb4104457802900ae153c2f384b11e8e39bc2c1858725b6006430b805912da039442d87c113fe26443198a58932327ac482c905132e2e7c82e93a092db064486548af805222bc34286830066256e1dc8df092570a8c97a4905985a24063fa8f2913e922be01483170ff7522c42947d393ea27c464b89ec8f6f3e5426e46f3a09e0bda088d457022228ca378c3b910b519fe6068e708c6728bc50b819b86ae066a301c3f327651676791905c849f153c12744bb92ea26ca127c6830fc612ec12786150db24d0a0c8c191027204f42c245478d9a36e2289c72f21a51356005800d0556373a260c00f096b01c42c3447988f227b2258c5e70a9e432403e830f12b6179c1878ab9019220c223cc617192d0d8e4f08a2f153e2a24522822f896a466a0ffccc90d3907763c388de82f3291c52d8aa11462278c50c89051515010e8dc89bd1386239443b90e50a2500a6014804322f205e442b903923a105e68bc83bb02f22ba4429417987762c1a021c02900860d8c23c414f8fc62c9a021c0430bc219c44954043805208bc02b81dd0962010c0bc8d2f13ca27fc8dc80290ac217cc1c8885103fe178c1c6882f13d227f417c8313016e27dc3c392ab1daa2e4408f8039029e3932258c82b080720b42f3831283ff153c0ff85e710561d2c9e08f450b0507fe69789e513fe153c189882d0e964f047a2858928fa01643ba89eb1b7e3b544f441dd880600a411781ff03ba42d47188016880711bc340948710a508be42b885520721a148ca41ff8a9e00a46e98d2f02f2015c99f81dd0bc620ac021868510a20ef413081ff0b0616144d6935283ff489431d8603135214d43b7882321da12546d4823d17e1077602b933f0a9e00a46e9846703ba1b344c8939483bb05e401480570a9e1d2c41581dd10a63ae43f293b3077a46a4624909502ca15f476f41dd8a9e374c02b868510a20ef413081dd03fe082679e80810edd07fe4b69405001d07769128603135215f43b78823047a525a0bcc20900522ffc3fd802917fe19c43428bbd0fa61f4442a8391045e4d1c69680570a9e07fc130825b1de61dd43cd92250102160c2c485b900b2179c4f5859d13fd0446a2b905d1405020679e86f30ee500a602b854f010200bc0188683268e215c4298b3d0f821414285867f0c1a185430b92250c6605e4088832f064a0cc441394c30f6a153c1408241037606bc0e886dd24aa005c01485e31b9100a601481dd155d00a696d89ff18ba4bac01489f083bb4bac5568a671a122a8a014c9ed17ea00a44bf8a991a322a72014cad5156200a44fe417981021a0ca618057268e153c429850b0c1a18cc30a80e90c2e00bc0188857167a19fc1c884b10086236441585e313d227fc0ee8f672621020604081790fd647444294179841208bc0bc85e7105634b404091d1278908bea32846e82f302040bc929f0ff6215a0bcc081034205e210cc3bd10a2059430a8b5f001600342018cee82f3015c04081ff045e1d0c416831302f20ef44288218845f015c04081ff0f8234b45de822f0a9e4bac07a89ff00661a1442b937b1892185c4f889011a0507fe42988550d0a0ef2040c22f00ae090c0ff8d2d177a35743ee92a310a6513c12d865d0b261cb43a189ff0102179c6018da50c2e18ec29892890eea27e4975940d137a27044ba894b13021bc44b589f10a8e27da040c057045e07fc6968bbd1aba30743ee944f2546096c2c9874313fe1cb4429865d0722) (q (ReplayFast.packedGroup 6 0xa4000868110a61f7c42b863b077633dc3e08f63043215742ad800f002227bc7548a430e3e181c00c8e55032e14e4410815f02d20e448dc828115fa190c10d8087241a0be418980df10521c9c0ea89f713e2279c16188ef11e22dcc4848e0d189a049c4408411082e217c2a08a068e3f289c147871e84331a0442b863b02ca0eec7b180110052000442987df0f822f3c67b8ea91662354c9bd821916be185430b8afd0c8631fc005849f230a0e04a098849050a1dd429f881983421c7c4fb881913f61aec3a9889b1315206640c853b26063e4452f471f9caa2a0454e8a99159214ec35d88d0834329e453d8a751572297439a81a1218918ee01480010d022f3c5988032802300a4000868110a61f7c5e788570e3e2cec38d8b7102ca20ac283855b08c611ec008863b15fa02f2008c0291d5210f43408c3d10ae000442987df16762dc41dd871b105616e40b285070a722f3c2ad84631d4e25f423f8147072233dc38389e9180e279c0088617049f211c425824f26390046235882b0b7220b417c84fb184e00445294c27851e20b417c80111807293452b8c031619004600889f089f70a3c4ea89df139e276c4f086bb0eee234420c84fa980f2a045138a9d14a2276454c828f10fa300e35d8f9e92fb29bc51b8a21184e40a44be4bf1917e166a313c62721bd2fae47d93628e6f1b2c39b872297cb02847f04b718aaa05a40b2850716e1290e51e8a43148a28fc3748a3488572dcc471842b0ad10d8e3e48362974f06c40f44b438dfa032461283551d3e072499a40ff927e14ec84780fe8eb31de477b8f330a32147c20e8b43122a1d640fc888c91731adc48840ff927e150475086c901fe217c28e88c319c90c7e37e83551d3d03fe42f8865110222e40fa834901fe0c7a5c8c6d713491df6590929e821f043c58b46658892199228dc2730efa1fda266c7f70fea1334760436383b6446a04fc299013e0d8a27dc28f0a76226c4c588bd117e21d440f887711ee0e4c16f84fb012a1d543a981f903f6384428d86658cca3c5a27dc28f072614ec6c984fb0a352c965928a56969305f44e84ac994e62b2454c4b318d0200a40728000965f296c50e828f235e2932592ca4916fe294a584cb9f175e295c8ac8a1c8ccf199c7f4451b96122b121a9c51b06a52c3e8c292909613049c760888306860f12574c34311051a1639c86cb038d1a063408b088d0716ec4f8468195d200a400090510052000436987e50d0a1a0c340826504c2211483087730e824712574c02915d2426c0004ae98d0600a457487dd00024a8c39e826504b62f24394859308fe30aa583ca37165e29f2574c681005200045748b07185a3aa432e8b0f15c23b4c97089ef13d227ac68e89f0961f27ec4f789e90e5a197471187e916912c1e57489fd13f62c3c0148ea900021a045988b25160e3952592c02900021a047548b0f16622b8432e8b251da627a44f8853b1a3a294c50e89cf16cf1aec6474b2595c227a44f889f713ce1aec1478b2513d92cc671187e90cba2cc43a089e91693256c8dc89eb13ce27c429d91e90726225c695881f087a23dc60387289663256c4f889ed23d246e44fb8b258a761ddc8cb4b0f805227ba583ced325c12ba601480010d0a1a0c39c86cb108a37c2570c307053249ba55ccc8514f50a064258281108d26ce5378a7b14ba3f3c53b49a9953629cc5318cff1501269e62f8a7292db00b401892b90da62112283c5070c2907861dc81e105460bda463cbcb108a3d5c39548af8f0e285a447c9ff0f0e27f2436cda924391aae3c386b921c620e233fcaa917b22aba024c049001d18ee39d86cb06a9141e28383fb16bd18dea4c816510b5080e1da82028c671d4c59893328c4f1de44df898d1bb5184e365882685570aac520460389d242f22d2c1b7104d133e26784cb0d2d12f655986bb155112c62298404891f0bdc0ea8bd686c70c1417842e580320372155ca13069a2aba140cd631eb1093e11f892284833e7442541a1a96a1fd2064c6cb02ae34c437e886d0c6d010e36584291cc64d02014c0430bc638dc0144081a4ce07a2021c0430d02015e5a3916b249d010e01480570a9e22bc02186d30fbe032412086830d0a0684019933d118e3924040876c84831f7c36992b90c263ae42319061203209947ff41a180860324014854f160a1f7c36986830d0a26a476c8589276e0124a1e40c98052153c5828e1716920aa4127800f161212f2021c8af0052015c2a7804301921b2c39c88270342090421482810c264cf47a88727005a44d2140c6830d0a3d42120c54f06aa1c0491282bf035a162402482aa8343153c01486cb104e1ce43758f1b02f30aa433f40c9915e00a402b81a1048205e445780290a9e0324140860327661b546e28826850305e406481a11e7a22bc01480570d061a1499e8281226e00cc3f485a4834300a40d08bc902f23cf4014854f01920d8c6d893b30daa341c172436382f203242a780290dd63cf43418685267a0a046fd8362819303247cd87b486c749e40e342818c7618f486887b50192071a0d0c02902f23cf402188290af60c5c3138dfb267a3dfc0e34179915e00a402b81a102f2090639e87d50b4a20aa0bcc1a1115e00a402b854f06c639bc2c185870f6a48940bc84b100e20e1c4b692f5036a06b41208281006200b476c41798a9e) (ReplayFast.packedGroup 6 0x16cc2d7816b12712cc650d9200946717444828a3314852cbe30b90ac840f0a9c1034aff947a28d473e8a44948717442a68f77168d28ce2e8854d1272286e017816b17d2493a49cd201015a1614005864f086924162a68587253a01140058833968e500c2d948198126170c81f44b58bce154c25a47898bce039c071858b027a3f2a3acc789222d1cee051930a8e3f178441546f18352392a061c61d01851a2e53a8a8f0c322a62340cd8f152e2a8430c8a7c8ceb372c53185cb13b119c624280188c8719d493446419092211c1b98d3c8c7f3dbc36387928c773e1c14587930d92244231acebb1d5518ce0b586008c2b114c21184968c1f00945d28d668c1b208c4128404889f1144227860180221a2a2aec4e70ca9156e29d855b0ad514ee29e853b14fd156e6c78619152d141e00580b489f71b2c39d86fc897b211c27086b4896f141428886b289070724239c5510aa6003a219c01907ff01fc18785e72442039a1c2c37b10910c5e42488470563192c7d1424f904a3b6a10cc8250cee0ac20dac30106ae18844a140e580221dcc0da8de723ea00c40169242819316bc2d986870d12013c00780330fca323205ec7e30fbe1192014c6cd1f561c0c0e581c91f1247e2008c0c9002219c4429802900020c5ca4580bc81930044338802900020c5c07284b6817b00a40008011062e19c40728cf71d5241dc1c28fdb1f66093c05e824f00223f6c0148ea90ce20004064821907220c5c83b838519ee11cc96d83ff0866208429c855b105a20ac17c85e90bda118c39381d5090643f416189bd11e23bba241ca1d14a6273c1478c02886700440148ea90ce2000483b824f1fb603947d9831716be141c00686d522a10ffe00886710052000467b8ea920ee0e1496d8fdb01ca3ecc064821910a61f0453c8a4b144229d435d834721fa0a3c31989bd093e528444d424f802200a475486710002086483b838519ee11cc39687390e824b6c4f7824f15624c0c5178aa707fe29aa127c0290022000483b8ea90ce20e1467b8fdb01ca3ecc06482190e5a1ce44f792db0e821c1c12785390586295c50e8e7f14920ffe35d9322858743f44de89fb13ee27b44ba8b7e849f00a4008800120ee3aa43388cf710a61f0439c86150c1e127c30b9407137e26344fb90c513f508660148ea913d103260088671005200047549077070a27fa05ecb6b0d96032405e85e90c2a18d4969855b08660d520e2c1cb0dfd070e3f286f083431e347fb4131a72e365a081d393140503fe2dc8e371ca900460148681000234343408029000233dc0088ea903421ce436580c901fe1554413860d0c2a040c24140ff8052000400881a10e721a0467b80c90d963aa4598813101fe30540848f0921261f9c10c8103077614e457f8d6503ca4ff488c8617234a3a7c37e84071af227fca0689bd127e320c4f740ff826200a400081a10d961ce475480110d0233dc59881c504323d8c07f86171a3602f407481c3149636f452841c39a424ffc4ff93af0ef24aa207fc029000200443408cf703421ce40988b31038a086408186cb15fe14e47b18ea901fe1dd478186ff080e06ec0e481c3149629345288a5b14ae29642dd8d10838727fc7b2940d23c218044de40ff8d0200a40008cf71662068409881c50432040c29c8f63028e1b2c39c8ea9002217cc0e18a4b149a294452d8a571466296450e8b2f0b762d041478d11034e26f44db840712ca21e45a180ff1409070e014800100221a0467b81a10e7204c459881c50432040c3658aff032e14e47b186df1d521c1c4f789ff107226f44e1893f11ca23c443b824f0386106c5a192e103a227ec2038d10838746e44f38393112e27940e1908a849f1b2c51e8a391436455c2038c25168606ec8a98a0284331b2c39c8c1116761a12098c6810052000467b81c5005200040d08739166200cc081855b0aba04c2081c029000200440d0873901921b2c340860d0c2a469474f8103106600920e2c029062e00020d0c6810c7606845b88856834318ec7b18147002200a475480010d02215c4298391077606840e2853928361d0441682f90faa4b6c3218ea713ea38dc2dc846b0e0e19044ff945f138621dc4f489e71de213ea0e2c02900020684008863b0d02215c42987d502ca4dec8c385070a7d068601480110c761a0442b800110a61f5496d87c1038a185c98e849f284606820e2c02900021a0442987d500224b6c31d885707761f0472a8ea91ec6190c0a385f30432071438f82c30a7220942ae8c2d049e127c98e91a5241e0ffc31881bb097a517c4de89bf12ea24fc671898d0c7e15a49fb8aa714ca10243ac44bda5b62aa425e8ab51f2229b21ffc3ff13f90b0e0148ea90c761a0442b81650022185424f800110a61f5496d83bb0f820b0c10c8e55038a0a3c40c46439496294452b8a3314a61aec597464194fa29e451b8a2114ea0a3c35d91ac8c634e7ca0943ffa5b60ffa303c3fb08c50ffe48289fe85870ffc517421994fa29ec53a8ab904322972127d2db1271086639a8ef6838b4bf45228a3f148e344c51a401180520004340885310ae2f3c3ef863b02ca07145b88010838b1ce43658ecb0c6202f46d48fa0802318ec008802900021a0442987df179e215c67b8219104a156c2ae800f049e185c32081c5276214d429f82c2838b2bf41c081c48587)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44e18b85ed182a214c42b94890fc614146b18faf0d6236a40894f7793a20dc451a828f122223bc43e8a49062e2f846e2837b0227192c0894f678552444a68ccaad14ce34645514f6394d632245534f5994923f2452a492f989e1a5c07e84ed125d3d365268a05143a3eec4e74f0b9e16284a66dc8ef12924ed466d45eb92e62dcc2f54f4b854e3d1e2af92f49e8b358c4244b03941e2a044ec8c5516064092799cbd1164e35465e888571be23542664ca5d14e229cc537853b1caa3f646648c509e5b266c34b4f219396277479089de9e1b295450e8a570d823c32791ca2f155a2ac4790c28720153c6650b89c9141e281450388938a3e224a786c28701a93c2e5038cff1415362e2f089bb0b0a3b6c03a40bf8b7e02fc74d49a99b160e6a2adc94b127e14ec72a89a90ab64f7a784c30713563bbc14c903117ce02bc2d18cfa9de32f6c8104eef85320c1c818802d02d207ac88c4ee7a872063a772c1ef28753b7e29e85cb204215a4886806500ba409a76cc21326313b2e30d8f691b0d39ce3618e728bef1de46ed85f710812ed682780af02ba05120e3c5b3038e16ba4ddc64524f5263e37f86fd03962ed23dcc6cb0c2626ec4c744e19a7a1ab4851884709c21ee2617cc2f0d46125275dc03303d210e2750c23d039d263e4c78ea09d7320947904dfb8da61f7c6fd90609d3f1b4c26d805f1d3d3aae949872b19e22f2a750c825053a4d72678c16d19e1044e6b181130f713a7e3ae87229d2b188495e4e898bda2f223e7c6d30f9d39be0088a7e9cdb1aec35c89df20ee2772726ca4114aa28ac43e89dc9c872a545448a1713c22a7c55a85c30cbe05f430d8ee519cd2aa654c8aa91c5e20426ffc83124a237fa718d4630066388e1dd88549c2708b413f4e1194720a3c5114305860a39b2706c67710b118ee31d86ac9bf73aec3b94df7802237dc3b6876b23ea008c02f4df780221e7c3d0805f23ea1dca6f3c6471095378e19f88c11382408a6ecc51f0c363bda6e4c54302b5371675e8be31b8700cc33d91749b7f33645b14dbd8c822e9432683751095369e425864d1aa922de45b89ee9b4b3a5444d4d99908e1db43b7864b0db212fa466c8cd14f5364e5418a531c2628fa6bcd33f10aa144442b4d77823235c60c981449adf13942c14d67882e27426a9c5c319a52ade4ef8a93145a170c2a18cd28c63160c2c284e5156d0dc61b880110c610dc61b888491096139c683829b001234c46aa80251b32011c7f74d31803e050482f463186e2212442584e71a0e0a6c83182331a7e009431881410356417a697c61913dd34862b5893d1931346668c8c989a3b37fc26e4d1b8c3239f468cc93d1911341e14d83711092212c5b48ba50f6604dc9cf81c92035340e72583fd0e4d33f64ed89d313964c8c4e64cef945a2dfc51446e1946a297c4e88a5d0dc2287a66cc30d070a0dec5e18be119de336460f85e90e9533be1bd8385061a4954672cba519bf1bdc9ee4cd9995a0f6c42b813d1be932b61d683ab20ca41b41f04beb97c645dc84f803291d31e1c6c3489382fa173434f41318cee04c21cbc79d0d9a3c3219bc6190a7a2dea0b9c825066d024607c8173072e19ac0488beb1125016e144854301f6023402d8f7b111623a264ec30919230ea417a42e199260b8219bc3a3066d32362c384e31a4914c62c985312509071e2d6816b038d32165f0838518ff358c2ae4b3b83ca01124c7c299053a31149498b3a8f970c3c14c8cbb1cda057c76147938d9639243a8d1fd0e4d1b862df88668c7f1ab4359863b827a06322ffc4a50f961d4a157cda902861b6415743339b52050c36c8703055f138c1fa8333004900ee2a884290b1236a43814003973e2dcc29e9023107215a4115812909a22204435801d1146246c4c785ff000601ac157863b0c7e2442001c00300761b8420e45ff96e614f42b484d111fe105c20487930c7601ac01d803912221d442ff463b96e615a426885410c76217a27ac003007217fc7b984f5095531d632f80111449093e2a689bb170a209c78d800f085200a412745318a62008c13e4c6f803e196262fcdcf2729312640c89da95d30d145744c37a952295a408ca5313b620449b64c3583520112613ca811516186c53f4045934a01147854c0f8022303a608c6d507e630da607c61b13e5301e4f7861913e51f5e30b801124921a0200dc29b214a0dc44248bbf273e04dc00d46a58be220aa12cc73d11b21f5c00686d50e7a1f5439281e904ca09643528858968718844f947d78e7a2d8c5ce882b0bd22d0c231927300621f5a5a1c73d11b2301c5a1873d0faa357463a4b438e7a23645b187d510a62154394867d04ca0ef229dcb430a7629ba603c73d0dae1f543914c039bee28c23eccdbb14fd15b6810856d0e6f29b420b8aa888f7105c57242bf857e1f5439b42bf8d961cf415f81c90e021f640068b63105611ec59f846f24e6118c3ebc7d725092d7e41d89fe968714ec6b842bf96861b2c39e88d9105a2d7c1f983fd184a0afc4134b7193aa2a0464e8a4c96871b2c39e8b4311b220ac5af8c030bc617a45b84c03a4e6118c12c81e902992dc639e86cb11b22d7c4158c01168617c423f825903d2303a12cc25918552d7e3658c350e6d2d0e365800f0ab2337a41fc347107d0e6e125839b066d2d063238240967705ac2d749398a9a) (q (ReplayFast.packedGroup 6 0x150c1c988970682389c35488990b8223f447089f526c60f54159864701e601b402c81c11146448c262886a982327bc060874913da121c4fb8c11214a185c0608749215239545df853b082e4af449d8bf9182e31444f84c179dc60302608cbbf01821cf43a4848713de27b429d89f7237227e44f882278b7a1ae41134bbf81821cf4696800092c30c4c41780c10e9216e44b085f10a7642a44f889eb199a27a24b0c0c10b721d2439e872d090e17844058d79102e06bc3e087d113e64bac8dc831312c242845118dc9143d25864f58bbf1472150c4b04bbf93e2150c666480b9f0e311a3d7ca831b26150c54747a78d7627ea23fc54313e50dfe4f9853d13dd03664fd89f513da1aec30c919e81830364924882d01822efc425837f105630442f783130bb21e9c85287af0f2e121c60e827d08fe4bac4054c118f4e20ac41680c1177e0364425837f249242943ba8c110bda177418584871af2205c0d787c10faa27e44f889f713da47044f74c1186260af42f88fd3100a307494f4afda68a27a23d3c0d9249220b40608bbf10960dfc41585e7062617842f185d10f5e1e5c2438d2d15fa271c4f989f513da27c432f8543183a09f43d385310f821f5407a90b113f12bf635b92eb183a1f5467b8c630a612b2e77f8f7e92c3280c51c8a3f148228f451d8a350cbe389a40aca2b144e288c50f844518ea34aa402d2a307a32f4c42b40d981821ebc06c880510aa20b41e8825b04f9164e7678a10835f21540b6885281b306bc416848701821e5c3d78c3b01b20af43d385930cda205440bc0330c021f7442948158f5e34fc3cb92eb177e04f409b8da90f5a0c4c5ea880b93d225844f247ad875a0f722c9c2bd01b206bc41585b9105a03043d78d3f090e1e5c61d86170eea17c41858593145628a45108a232376287a2c9c2bd090e34fc30b926d15fa0a1c4f78f5b25d6185c2c988d11a9238ba3d3cdab1641164e9758911129227c44f68cff13f112c654e8a8d14c636dc539446388c627ba06cc0c10f2e1ebc06c8e1d105634fc2438c3b057a17c423fcc1d0faa33dc60b8033055305b442a40d9835e20b441580c1177e04f409b87af1a7e2bf42438797187636a406c831307ba0af4154446393ca27ec4e386bb01a9117639486d703d10aa62f887d5102a11fc6f287290dae4ab206cc82b105a177475380d91046209425886eb05521d44007845d0faa164a06cc0d9001a1b5441383fd0ea1036623187a710421b5c06c800e8f4f209c2af87508963208c27e84631c961c8c1339134835f20ac2dc882d01821ebc69f8afd090e1e5c61d8da90c2e2efc3d68b63060e0dc460082bd1af23d6c2f881af0986208c412829d053e003c3d38c1109611e9e9758285117a21d445f89f513e227bc95e8dbb080e10f430641afa73e34c40d7913c85cb0b942f846a9a37236944fc43d5a3720ad44f240c1908e21240a1882b07aa009411b88170d5203042f1801111550f5641680231016137c1ea8e32890f1d0c3d38487105a211c4248143046e0f5471d8024890f1e9c3a188171056211c42486a91016050c0608025090e08ec6a741c78bb21d0422c8acb0a22071a574cae9158940a65038b7f1411409e33b88530e3616d2812c9fd13da27dc4e389ef13e627fc4fd84170b964aca80dccb9004204f48e94baba1362f445d58d50849b00b41265011983a404280cc9fb0efe27da80bcfed10a9404660a8ebd23994036362891103461c426b3cd6713a51d463a887229f6305f417f8fb0a017197c669500999f6070c56093ba8abb212c2ae88489e8b0e0c7a247a386f624741c28d550f4a1e8a089cbd302250ac685182b11b4d38268bb91791a6d0e5e0088e0886670e5c19941b383663d1a68ec65f1f91337e66f8faa89bb347426e85af0b6a00bc9084c19801a1b4460c50038bae20ba5a4cb49149133961bd8b6319ca21225c2c55f170937064f489eb13e6197c6664d0782da18024c9c6ed19f520361bd8bbf0f5e20344c98dc09157211c455884896d3400c1c08383174a2d4e69e884680e70a7c03982d48053341c3ce90a316d22d4c0a18028a007212442587b31a794006039800e9e731ecc0e24bd38cf62f4a3c9c6cb1ce220b41898ea70f263ce422e933c9ff7157c7314ff98eea1d527fbc85710aa52647f6c5110c013fa6a6d830711b20c5ca7091430dee1d2a7f0cb3d0b693f763a188d89fb72b0478d4fcf992620627ccc61508a614d42828e4898633e64039810505a2330c0a2830d18613e661878f989f9704e47e3c3db07c2096c13f47a3828247ca199c6cd0f3a2da44238143004a08ec1998f26872f1e8c4238b2b09c60e5a7d8cfb111253f063a3860e97a719f4019446388c649cc5e94fb98a1a05ac0194bf197e222f27dbc5e30a8d2bc610986cd0dfa3e6c6d790c082f31b3470b817917e5010e0218e70829b05343938e4b267a2bc22b2c7390aca2daa7dacac10c253ece7b4883889df1cbc3e384ef0fe93e862ec8ac10b61103e430840f11053e7e14d833a9f3b0a3c7cf8e029f3720843b6850b0ee1136e3b6877309b612fa7cac85310aa357485b4f918cea352c9704dbb8b2a166c32f8dba9f130ebc80b4f8795f2193c8524f858bce0c3c03e80e29caf395c4584f8194e628f454d8a27051e4a5a7bdcaa714ca2a8c4ed8aa51452111488a80932065) (ReplayFast.packedGroup 6 0x296e4f18aa118a629f2523ca4b14a2314c4e74a4193d20d044f782891ebe34144e8884d13c528ce3408967137a3c645018ce71496294478689ce94072ad452d89e31542224c53645bd8b7a2a72095c6812372280ca0689bd136e24fc4728d05025616f240ac81510ad280e52d89e3146228645508a7d296e291a4b0ca4b139e28147c18a4e902b205405685a1200924f63bc8dd8909b278486c89de902b15642ab88570d121a1c2d593ea890f121c6a8480d96c2118463c480b93de3f944e34487815a2f445b08313105e16840568313105e175c8228f3310a633dc3e089f50aaa1534189882d0e7227cc396868d13fa27b42438709850231fc696448793fe4b6c6ec40ad97561df4384854d0aaa2b044128539104227d4056865d0b421a24343882f00660be45f183ab10aa098c6f781bb13e6121c53c89df142a28b41438336890f27944f786191016121ca4f86c10f2f0a1c3cb480b9276251443a88dd170e3c847b98c9b01d20cf48dc40ad8e12279c61e85590e12215c1d680ad0b6a0eac019917710a61f6c7e191b90a9a1df44fa8dcb0aaa155c29c8821101627745488aad14ee2aac5338a13090e290417e8fe5066e25044a28aaf037621cc5c38b7f0b1e2a8c19f8b3f1092212c4148cac901746e43eb4805942e40a450845bd8b7a29e23ebc9ef1a1e1e5e44c893b13ca271c75289f28efb156475e8d970bae19dc8e7911d1fc11c265b685a118290cce61f802980520cca339ca5513ba2a445568a77153630ec53384870c3224f4449466f939e28145278d611d4915c63378571140916f64ef8a931d4a2852243c9dd15222a6c9528a1285cf3c6430c8a0c856728ec51b89cd1d4a280a13dc299053e4a4c3a840d9894a48e2060c6d320a21f7c686816d0c0235e46f4850d18f101b600d85e11eba20ba00dc01b174209ea00dc06d003603640608bc70ba227ba060c2b300da0364759801b01821d2439e848713de17442a6882f120a290c1738c1088c727342e68a3c8567006c15940d980360acc4f4801b01b227ba15ec65d17fd0366060873d13f2121c060873d170633345f789f100da39043968c1d01b20af440b8b210cba118c62888bf13ee1ae44f284b1851222f2231c5c5138d0af660e80d9088a06bc1dd87c10fa2215c975865d19ea42c42e089d881b33f4c94f880480db118c13d82bd13e22efc4f9846304f6030424387490032036415e900f00da197432f89f510a6191ca33446381b2006c71c89ee857b03642a68b7681b303645f7827b803627ba06cc01b0566006c06087490e7a03645338a77174233fa06cc01b13de279c060873d0e92121c519880b0d7246e45c189ed13e2271c2228fd0813f0bc41778dcd001207aa00dc01b01821cf415e8709013e305481590110ac61f6c319409f8036030424380d90622027c4068384813f030400d86290e12027c01985611fa62c843cb82bd0e92395432e873d170646e44888815129209ec78540d98182006c3148bbf0e12027c01987db10aa15847e9884d164214244b08503057a2e0c3a4872d0be220bc5e183cf25f246e4405884b0eea185c23184b0813f0af4060801b0c5215845c18bbf0e9206bc75e88010fa239541c291b901b2202a00dc5611706030439e8487057a333404f801b0b7a35e467f908d0fae3e443cb881713ee06bc20b87c10ad224ec4688b5515ae384421d8e4c8b7b30743be8c1d0036027c66682bd0ac22e0c06087490e7a121c32e8bd30be22f1c2de89f08037027c66682bd0ac203043a4873d0e5a121c854801b1f2217c43cb89f1105e0c4c5d483b30cba21543e08672813f0af4243809f2152006c63a806d0cba089e42b8b21076e205a04fcccd057a15845c180c10e921cf4243809f19fe536c72a8797044d34b64248ced1155089e11389f08f2f2efc060873d090e1adc97591110f2e1f4472f876a844f30744fc84451a5a1f04429865d1a56089c5088289147d34b63968e530cba1df63be885699ff0af45c180c10e7a1cb4243806d237219744298bff0f824bac4f8815b13f1027e66682bd0ac22e0c5df80c10e921cf4396848729ae1f5c04f8e551af2205c0d787c10fa24bac4fb84170ad22344708893b19fe2d5421d8a9099ff158420b8f8111a2197c7298a2b051e2902666c0c10e9227b2576c3931f39027e9619249061e535c15e8bbf05323074576827d1156137c40987db102e522404f4c7597520c2c15083b305e205ac92f45bd93f216f42b08c511292238c1138a11147e22dc529422795fa089a623ce3d26c530ee548853d14ed305e4e9853d13ad2136011801f0caa21325c1c2bd17053046623882719da43425bbc5e70182121c652882f00da19745a38b77018e16142c3864f1ead24e62d785b3127205ac900858697072efc599c47f13e120264f689f118a227e213dc2bd177e01b45d0853b01821cf43148709050e202c3a4848710120eb401987db16423f4c28185091caa09ec4b092eb122225249ef80d981b227ca4b0c79723ed202615e8bbf174214ec060873d0e92121c42b8855100a1444300880110121f440b0884725d60f7c30b8899062224ec4f889ef17062cca405c48713ed0ace40589ee80db0af4060874913da121c4fb89f101821cf44fc89e7090e030439e8749177e258460885e710161ae48dc8561016e27cc4f489eb13ca))) (q (ReplayFast.packedGroup 6 0x3eac3ce8ac118be1804329850d0a0630c46108496972f298c52f89d11492334c50f4b8580e6060c3ce879f217a18d4895843308021b3441380111f561dd442a88530fae0edc1da865d0bbe064c0198ac118be142432986810ee627fc198814516bf01642ad8bfc8c6b1f943f1875f00660edc19a4183924e0edc1da8dc280e710cc2008fab0f3e1e5403987470dee4fa4414939f061a060c357813b02720b520c1c79f00221b344138d7922921e743ba863516be2154429877302da4912039c43308021b34413853900223eac3ce8775105a0c34039818316be072460c92410a9a0cfc4ff94d1160f23c44a589f513da27c472685c1160d2d7e41385391582317c34092e113fe20e44de88f1129627d44f689f11c9a2c1e2228dba8c6b1b3441380110f3a1e543ba87c10fca1d7c0f7863518be2b043408c5d03a227fc41c8ba1137d18d60e481b8830701cc416830d08661004366882700221e847d5879f0f3a1e543ba8b9d105635e42f085331832452449391f50c6a1dcc30b87e510a21ac40c18032924f215c42a87e517a518d618689eb13fe271c4f48347108226f4478892713e101ce82a882d061a0be43668433002e1004413853900223eac3cf879d0f2a1dd431a8b5f07224cfc5cb85b90bb2178c5c28b070d0201cc37d9129092d2e5e00b8775218e12748a684070d022e5c51b856913ea2efe2e489c6946f29f45388a3713a6292c93f8a72972f1a0449f89bd172d2d7e200882d0d9a10cc0088fab0f3a1dd442b830d10560e3442a85b90bb22c1c32986811fda2e140b3816100e60b1c165814480e71c042038423257a003c49f8073137a0cfc5af46358a6a140c99f927c88671004366882700223eac3ce87950eea535c03c89fd061e106c9f49439106213fc2198c5d05ca1a0402889ff016a371c41c8169137e216c67187c11201100636688270f421e7c18393e913563bbc81880511e12003c2068401177e0ee431a9008977f085401987e30ee52e866718900970717442a6846f0dea27125a1cb4313dd2dfe9658a7696170f8458583da88c7118c51a4b77a0020b425bac3870289190e57b8bf28bab17543214b4b8da625546fd4b0b84b641aa377c0a30616006437787cb26151abe35786b50cf614ca0aec07d061e179c00c83ff19823e140ae8b0b194a02d4807829f08623ea460282d296173e1418785e71982057425a92b1016926b679e89ad20f61daa55ed1470766215c42a867d0cf6459a32dc8990cb52a7636987df20a241dc68680c1035e0ed475d86010a122ce2469c7391c3a11623c9c6d30fbe2f8c830877303623ffa22ccb6b0e721b2c75b85e718021e4c72c814c813b3dfc38c809c85730c2c05182b9104a302456042b98616177473a8abd08c211640b688d310460ae222cc65708b1234e2ee8abd08c239d40b682b9167a0a8c1528eaa88b34a4c2d68d64838f05b442240cf8e8211640678c771582071a10ec9151236234c446885f003a0874331854b1e01296e03e8fcc8ae315c44e58a01060228720e3c1c7179909ee14e827a94830f841ec815f20c928fe39c8f38820f041c4fb4a339616215a4bbc33b1ca2085a40ad23b1a7e1ecc853404d85420ecc5d488550a2252643f5921904c63e3419e8375009a04523ebc26503dd1dee00d89fc817b1dec05e89f513fa1c1c05685dd0aae3f4c33b813108ca00cc05085b48f2f1d0c415473b815a006439d40bd8ef627d43f68707015a17742ab882f0cee215c42980bd115a12dc2878796817b19dc8bb80bd19721e5e06585b48ef727d4056877b13f11cee2ee854d0ab20c2c39d477b9d12177441586771696409c5e880cb19711a2e6c78ef119cd19be6e58c530ad2359c4ed463b8256155625b85050c75121e09582e782be32e2159c9c713ca0c044f5412b9972406c0c641039496273c52485cb12c102b62ab80ad090e205408185d70cee04c4429812b16c2143c173412b8cee484c8d4933f281d040e2aa854d015a121c40a83910206006c339812b07663824696877518ba27ac98289f50b4226644d0893f10ee0acc17589e48b433ca468b42eb8ef6271a173c2eb0b69080663f82808257153405684870aaa040c00d86730a7220540958b2722ee080440d86c10fae2a72100c5550a7208044f289f50f2e279a100c54d13dd04ae2a680ad090e1554081801b0ce614e440a839123724cfc9828d2d16ea1dd4173812b149629cc4e98a09146e1dec10094be82574c1433986750cde04ac100c6b9293a294c3458a2913b6299454c83411f6104ae8dc867302560802173c01b015a121c40a8333200a22b42d08852825719d48dc866f113225dc4b188e102560b9c682497793ae27446a089da8cdf28ec51e8a3f146a18644bb412b9dea04ac54642018cde2942095cef514c6350454c41038a7215542a680ad090e20540818d5916c22c9c80285a117fe04ac4fc41038aaa15343408539015a121c40a867304020ecc7048103146624fc4728a41148d28ce4b389bd281a280a100c54d0aaa19cc34083911582065c29c82011466259c4de917714062c9ca0641038d0228345048f191432040c42eccbd2045080649f8681293e15c41008a05142e27245068a0f1412281c50c8fb106b23b7a100c8f111ca24fc3408a47050e23d452d8357196a0ad467380371136270c42e88770401) (q (ReplayFast.packedGroup 6 0x209c3ce91770c6a0a9c0f68d29076a1f94108826a814b027c03d807900221e743ca8775014a29f40728a6e814b27f434080a513e2039608889f4814b2abc54b8aa115163474536409f8b72021403d807900e600443d0879f0f3a1e543ba86cd0e8e17bc2ec80171eb6027c5f1882d04fe0294a7280e3067e0f3c42a87e309e203942038e71092e003423440e58d0227bc2b48945127e2e1c4de883b143228c42c789e281c72f8c74880331fda37a4284855f01ca209a052cfc3225648fc7488fec813f17bc3a3808500e60432042c79d002201e403d865300e63eac366809f01c645743a385d911f205047388423001e0a94413808500aa01448bc81eb05ee02941d9819316e9038e704809f05b201ec03c80110f3a1e543ba89f113fa27d42f8868101c604464f98f5b0b72197c6c38109937a252c40440e3955e29f40888a96813f0b643ce801100f201ec34087950eea3824084809f13fa0c2c8ae80e3155e29f454b8aa11516044668e837681c727c44fa801913e6197c6c389bd1296156c81f80590116038a04fc07900f638243ca879d16da004434080730eea005c4f88119013e27fc4f589e520ba26f44e0893f12d627bc62a89d913ae3f644e8409f802201ec7048141013e04420a0c55f25bd04463a3807900e61e843ca86cd1ce21edc01887e31bd2085442d87731bee461424d409f8e8e382403d807900e600443ca86cd07663fec73887b71bfe49f203dcfab0d9a050403d914d0a9a1744151829e80f7050403c807300223eac3ce87950eea1b34231807b0bce0e1c41285530aa215cc007809f022220a4711885310aa421c05784d30a120ecc92c4111801e01e403980111f561e7c3ce87950eea1b3447c8701056627c40dd81ab022227fa04fc7e50fc62d8404f88f9023213fc4ff409f9052027c42b43878282118c03c87a10d9a342c4138f05054a003c1c387e30eba119c723438781ca215425c8b6080f705047d586cd00f6209c782829f938a0a94606407b8f2a01e43ce814116da118c03980111f561dd436688250aa61544007807b0dea15d42bc8831061604644ff84ff053e0ecc43d429f870e2ed414f83bb1aed0a7e412885b05ee49642848dae80f705045b68463003201e47d5829f00f60c2c3c4429f82822db43ca807908c601cc0088fab0f3a1dd4366882b0dee15442a9800f104a0acc4f889ff023213fc42a83910766502441782e9037207c425a89e5107626f44db89c3129621e443b93d3053e4c1c4588a3a896b283c51e9427096913fe08d87c10fca1f8c5b08033028e13fc4fa940918ba237c6b6851f0a3a14647608a4889ff040410641199c862962088c773097e00bc284819310b6499c1c883870232044430b814500b213fc30d8a0f1daa28f227fca0d1daa28ea088c4ff12ca25bc5cf887702222b0a27fca031e323c9451d89cd147a197c57f4463a2ba1d1c2f1842f002e3e947db420f8b86402a0a0c07900223eac3ce87950eea0e345c18c5d0282215c42a865d0f821f8c7f6863302c227fc4fe820f08032a0453f8dd914bd083e00c89ed041e10045488dd9153510062228f49132a368a107c5b90b8217144ec807b01bd05067d58b83071a006403c807300221e843ce87950d9a0e443eb8141041e0e8c5f183ad00661f8c429865d0a1227f40728773104e07c429c89ff23720e343ba84010b72118c417882b05f21bd425a8a0f1392170c50544b5a7a60d3447e88c911ca270c15a884100b2185c2c5440188022a0451c8a0b184e151452f4401843225244a588fb12ce0a7c2008a0f141a272430d8e7c88034f4c4f4429f940e4f4c51a4219935e4f8c2cc8c5101262742107c38d00321f5c0a08fab170601e403980110f3a1dd44ff820f281227c441d847f160e26f2107c6cd164e1f8c42985090a1a2ce43b98e47001e0cb44da41419f561b3403d8e390bce20ac37b86f5138a12d42c588250aa2003c6d48137027a06e476c80df041e46a203cc0731f561e7c3ca8dc5124e04ec03c90410c9217841c6831303121aba09dd1790776370a03cc183124e37140088fab0f3e1e543668d7900f206242f68eb70032406c357867717a619f4428814104c21dcc06f8507097d01e603981831b8a3eac08d879d0f2a1dd480285d7080101ce3d08fab0f3a1e543ba8073104a0a6414d829d00f23714a6b8219027619246c5413b9af2046c7ad840110561d1c80d89eb0cba1b8497486e1053e04ec4de44019eb616e42f48c5d13d60a7c4de89bf127e23c44a58ce313e239344fe89ed13de1114628859b0cba43e40aa88530f82133214fc5e513fd04ee478894b13e23144726407980e60a7414f800f05360a6441280110f423eac3ce87950eea01e403f84290b0e16242f385e30ba2185c6d4813d01ce27fc4f8847f160e26f44f5883f13d1039e1868fc680f301cc14f829908020c3c20d8019105a039c1878fab00f2337c09d901d01b9039e1878fab00f2177427f80e70276337a200c79d002201cc14d829908022fac31a4a45872649fa31ac76313ce27ac4f489ff13ea27cc1c9927f138d10ce55a8a9f148a278452c93d124fe2a52200cf5b08022f0c7688b6288034b844f88dc113e901ce3cf84010866005c03990bd030618d45c28bcd1742214a5e6c6cd0392177c99b932503dd2e863cf90bd1b3a1d1c36688270022) (ReplayFast.packedGroup 6 0x3bbc0f591e504ce4d5442c82d10cba0cfc2cc89ef129225345cf8b1915ce408c549404f836a1fb44f494cf124e175c2f08f5b0bd216e44e68a3f009e4e6c5598a6d12fe26147a98445117e0a24147859b14324414518404fa99e28fc4e681b50fda249c2eb85e11eb617a42f685b90022215442b87c10cba2f4c33d86a10d4e0974133884b108e0cfc3ba804f04324da44a4897302822da45f087af164a47043704141a3720bd448886c12459013e4258847047e0cfc23388570cba1fb442a94990f8227a47ad85b900224464667828119da05042618c5d039a0acc027882905ea1bd41449219011616ac2cc88271172252237ac823050a1c0420386f513be275c4e88a518d82372237acf9714f243d452e42f5942a1b04841404f905a0bbc17a86f50c1a013a51fc9cd13f128ee60c8750836b27a40da8a3b139a2ab251ec4170efe4af45be8dd4947717a453585e114f6249c55894cf0d8228ec553873110aa215c3e0865d1d1528ee4938ab10d82533c2f48a6b0bda27840088a950bc229ec2eb8f5b0b7228ec7a9878505122ad45b48a16947729ac383894912fe314432e88590f8231745fa47858c422dcc5cf8f53052a3b7c1a78785108106d649381b513f528e65529019237506d60da8ba313f106d6a6785d70bc217a42f687070d8228e400d89e9299e17b42eb85e11eb616e400881b5003627fc4f789c7168628eca1a943094772794416914322320a645d88743186906d617c8307061225844f289ff15fa27cc4f781b5138d28e63608f5b265a22f445f89e7146b271c7f389ec87a335741e849cd9be20f424daca331ab62f4a46fc9e711be3dd447c8b6d0ba2093639e8309049a158c60a902b0a2218ca4d5c973173e1b9441c8407165d237e72089e68007188400148a99aae233c5f280328e2319e48b2470d89c64342128c71104a21c3243dd0e1107921366ae8d591a5120ee2e8830b060e241241ace4102b9203e2e88bc290130a1c5d6858e9007179c5e447b79466140c7ca41e783ce355a176cc79269e0bb436a872a8f43150c30d93890b291e2e39e895b0faa33dc5d1880f0776140c01945bf8b7e18840498d4d17e225241488b731dbd1e2622f899c8f032f4c42c41638f02058c0044781a802058c08647058616268a377c0670d1503068229051075203021c1d15d0e7228fc14c83071f8226ac00b802107063e645bb46af8a12341a34fc5c7292119d62f08bc8841f150c1074665860e0a641778b5b02d24792324c307053207943244657853224ac41386d526a519261778b5b0c6f05a405746358bce447a317c5e31c6d118e2ee84628bff186468e413b8276249a278d34f148503be21784f10a6a2f7c382802301dd17962f388348bb71b3c9a945b58c36197c66888b08b3b39e483990a28af3197c310914111d115de2f78e248aeb179c41845599b4e00445a98231253236622aad09705a9154e30b90a2804f14f42fe85fb09ea03f401384aa8907120c2bb400396e6000c81045458d921d5227fc93b136e15ac4208a7c89df41042e8860089a71f5c3c081ee896b11cc413449b8e72399454d42bb906e0aea231c2b90ddd0136008804c8193004406442198b1a0862200c6b909dd0f0600d8ff6870f1ccc56a4377933a2b7a1b1c4731b150c162b08f90854f006c66c42a582ce18da14fd09717ed02962ab80a485071f7c5a5427f8d8217fa135c5bb0cc907b60438c3883871cbc3c5419395824efa08cc72f06c50456560880282230a847c4410b8fbe3252082c5511db5003e082800e810f042c007407180e2003a02ac055001d013e027800e8097012c0074047808e003a028c051001d00d601a800e8017002c043410d80160452058c00b016100260048114815f002405740b5801202d2054c84d13b1028e04f80a30d121a1c5e58657213233ea051c0a30152195c84c809f19f5039644989ec81530eec5e540a3806200bc0518ce101ca02a4007845b03d6472472440e5814600bc6708299013e3abc81840a38532027c18280a30772355c2ee85b0813f20942a685591582155c04f82f305e20784a6983a916c2355c0728eb9021a006480187ca821b11542ed85b481cb2d1439d40e38aaa214a04fc5a3158215340518ce112b21cea042c1c9158101ee30c8c2280f300c40168601038501ce04f882b01ca027c042879d002201e403d868100e61e843ca87750d9a1cb43a3810d17c620bca728beb04fe0c4432e80e31eb639540ef833f079e21543e089ff080208646b58840821b1d1c8dc868113de27fc4fa837f023207b42c6810d0b8e27b2072c0850f3a004403c807b00e61e543ba86cd02221bdc0c98beb01ca0a141bf858d0e8e1a040f689ff021a27d44f685c713dd04364fa89fd0e8e1cb408689f881cb209c2ab80e4821b02dc4f5810d137a26fc4e0893f11e2338c4b589e7112e27b428f8c6b18d21a5c34f87c7078227944f989ef0cc6150445441ed815a209c14281ed13fd08566e5867514e507b6159868113de07b450789d914a2019c2ce41ed83da293c5028d8717b6291a0f6d16913c9064e088807b00f200443ce879502331d1c4fe89f513e227cc4fc865f0d0218bc6644111813e20aa086d05d1b0e2832072c8271ece2b0475f8ee4814b355c2d7409f802201e43ca8073013e02942ee8beb010a1e8414186cd015a)))) (q (q (ReplayFast.packedGroup 6 0x27a47ad801113de27fc0aa8b9f01760e241a3870b05ea2a544f0878515610e2652489cf149e1e1452b42f585c636445494155929227f44fc84ff11b20c1c14c874b19c240c4045871281772abc1e88aac8027175c2f085e90bda004c4a489e71eb627b44e38fe713f1004e00985d7024e27a42f08f5b0bd217b40088b9f0176288450f8a25139628ac0aa8a2d1b8a2874171802914610b8e3108bae82ab00445128f530f0a46e45b48a30817727e409389e90bae17847ad85e902aa02ec4f64155851e343c48840bb888a175c2f08f5b0bda1fcc09385ed1b8a27a44a888f7138e21f44f540138bae049c4f485e11eb617a42f6801314ca2a8c51489db088a0a3c6a6894912a22c8c47b887d1b8a294a009c5d7024e27a42f08f5b0bd217b42dc80110d1a02ec00d82e30d72004c5b9815505ea28845128a31082e3a5217ac68d0b72175c2f085ed0bd2049c4f480bb05c6004c35c8f5b051e0e2417a8b2282ab51ec50f401380361fb47ad8011124a25244bf82190cba2ffc37a89ed04321ae422287310b3609445b287d902aa2244291887f002628843708a30802711146a6801285c7006c4f48f5b0022299c53b89dd14562dfc20b828f11a20b8c975894905eb2ffc32e8218817702ec4fc42e394ee2dcc59192bd1e9e185c5bf90a3142502ee00885d70bda17a42f08f5b024e27a417a85b923321ae423880bb051e244409389e9002216e42eb85e10bda17a47ad82f5233211c405d828f0432197435c804f072223bc4bf8b650876297453089d10cd6024c66e8b0d117a2fc41718a0705f221d42238f77162e01742b6443b851a10ea05dc6b91442287c4e58417088a166c266892512fe11d423b843b01761fbc23d44cd882e1ae44b98b73122233e467792bd2372154c51844718d7217842f485b9129225344b9892916320e245108a1f082e111421d84750fde1b921c4c949024e27a42eb85e11eb651ea17acaad145e0e2435c828f29b1049e02785d70bc23d6c2f485ed136a0ed41db83b317a600cc42987c10fb611c40938aa715122ab4535838919e610ea093c183136a11c49758127009e0edc1da803317a6214c3ed87c10a0a0ecc1d183910bae17847ad85e90bda16e400882f51ef613341b886410eea358c7d786b10c2e49b42df8a7714ba28843998bfa8b7f16fc4e88c57143d16fe20b873523822b9403389dc899b29f45578a6d25b61cdc8df4471824e36f44ff42f58bae17a42f0868d14be29fc5378a87150a288c545873306e219046de8a0b0eea30cc1438db6824f013c1db83b500662f4c42987db0f82060c1d983a3136a175c2f08f5b0bd217b42dc801105ea049c4bf8985173e22fc1c4847114fe29bc2fb8a8688e32e7c1c483d113121bd43bc8ddb08e229742fb8a6088e30e24222859b0fb217d466b43d1906e2aac5bf8cd687134f9c5444127809e0edc1da803317a6214c3ed89fd0bd226d42eb804f076e0ed40198bd310a61f6c0c185e10712049c4f8438994ee29e452e87331365049e2f489b50bae013c1d183b7076a00cc5e988530fb6060c9b380110bc217b47ad839107661f0417a84eb0b721a9c1e881271556277c37a8a2d0e66254417f8bf511ee206ca5541278ef2445466b8d111522277451589bd137e270c33582ff127e252c67188771a9a049c23884cc85eb16e49b482f514d2297c5358a610ef2086431089b885eb16e4350936726d20bd41ac838915122ab49768ab1152a278451786c10b7d0e269b485b907a227c410c894b07111a869b4897f130a2e7c45f821914fe2a1c54485f78c42335a17ad36905ea25fc4c28b9f11fe262445f8219135e29fc5438a890bee18842fe42f5a6d227f417a83d1906e2dfc310873314fe32dc54942f5907a26f44a5821913e1013e2eb85e11eb617a42f685b90022249ca67804f136a21541e888570f82526432e8bd30cf61a841338263036a08649b48949173e0bd41b8829b26620cf419a8135021a002419f8055104e1adc62e870b1d162ab46c88aaa8e1729a46c88a6a85eb3d6c42b865d0432253458c894916e622fc9b48141273a4e6c790923b10963d3c7bd833f082e320450f41419eb608644a48b73117e4da4008814105ea3c8c7908c550c421f6454991eb14c106d61508bc52431050641b8011155a284c5558a7713ba2dfc62a893b127e2fe44de82190c121c2c52a404fa99e249c2eb85e11eb617a42f685b9002227a40da804f028227344fc84ff901613fc50a930d1412272451e8a0689ff202c41b8289069a28645348a5d13a21b043bc862100ce226427f4a19943211148c089fa9017283453082891432202a51ec78512fd28663f68c5c9173284c5488a771fca2772405ca9129822a4a342c9e5101627ca0f1c14d0f5e00c401681e31ea22f7434247af9cb605320a0c141147d1b863108a3c8d4f17a44f64141809e06d44f494cf124e175c2f08f5b0bd217b42dc80110e0e050435382190cba21643e086f50dc225fc88a89ec8deb29a44ef8fe714591b864c48b730d821de47a98755051e0a540fa8a25143e272c51086211dbd1a9e4a4894d16321a9c88a94f31ea51a9e4a68b1912922e7c5b98a9314d229e44ef8621088a1ccc8068edf069e1e3c4204141a99e1c1c02781b5124e175c2f08f5b0bda16e4008911911b20c1c14c8bb103aa1cb404590f30352) (q (ReplayFast.packedGroup 6 0x27f424a840721a627fa0aac013105e0be4415872d1c6e415c05a885704d2049c3e089f70022055409d83bd02be1acc28a89ff01e6535c4fe940903b905564f488ad03122f1c99f4131816a04c40aa8856831327c49a284cc82ab09a48264131816a004c0178525096e18fc065882e824f02d40098677105e0554093802f08aa14942ea84b70b5e032c3be863e824f055433b8b9d024e2e2c42b877d164e2d84240412782aa2e743a08013016a049c0c4813100650626a4c8169124d055600980b5173a049c33b81550fd21f9c8138d830065055600980b5173a1d2c093c6770fba1f6c40380330d66057c6cb40b582aa02d40098bc713ce049c05a8013105e0be44158bc729ae2f0c23889e913ee00440c481b520ee0964087865d0562292452789cf149a295c2e283f18a862d9a15ec0110a7601b45458543152d0ac60098471016a2f1c0938bc329ae27dc415882f00220be40c481b504b2043c32e907713d227c423f89c707260a3c86688670d76171453441b593d20a3c008874b1522299c5428a5513ba150c43e85c511de219c15e8b22831327a414786b913d60e4c0c4412790aa004c05a8bc713ce11c400980b517862f1c415882f20ae1d04a6b812713ee0be407989e900220a3c0da8a91150a3934557854311de0ac459141b58d7211c44f4828f00262f0c5e3882b024e0e440da42518d4612242c58583058220840dc8472836b004c41782f929ae00440c4c9f3138e27c40adc5432199049e238848081e727a407989eb0726279a079c9eb13e203cc4fe878721f903ce4de88f113ce10ec4e340b5836a27e405a801310561cb41e88475036a11c44f489f7002203cc7f5874b0036049c4938e0d13ca056c50f8a25145a300c46f8db713dd056e4f886b908fe12c445f8a3481e703cc4f2410f90b24cfc24340f393ee02d4009882f05f220ac1e88475036a11c4008868d0e960c4c08780f30cee02f47068b8b17fe0e440458b2311de39ea087c01108e227cc009882f0a7214f42a189f10cee2e2c2d7946b018e2fa42c389ee81e71ae43a5801b13fe1cb44f489f111362254488889913da23f44398b1911de2384222815b18ce27cc5ac89e704a206fc0e089eb0726025c9b180f31c7a220c2058e1907e102d6009882b08ea06d423889e900221d2408788552532214c0d783910066197433b83ab016a4bac14086170c8e3d6c44d89e513e627ec4f583411cb902d6009882f07a2043c42a81af253200cc1d58313036a214c33b839105f220ac396847513ee369c2ac877515a636a408d8189027e1ad424484910b16037c4f7808b0a0e02d401a89f913ca279c16f88ed287d043e009882b0e9211d40da89f70022043c4298dc50cee27f44f289f913e627c435c854308ed043e1e88475036a11c402d815513e1016e009882b0e9220bc17c872d13d227dc00884cd1fd627944f992db25d6150c44d889513162c644ff89f9138e279c4fe89fb069a43343e18ae704fe016c1ce810e899b4bac4f2847f13fa11de44c89b713fe2b3c4f5447588e20bd48dc447190aa214c1da8bd285eb044c57e41b5936a27a49a281b505e90f4694c8e3085eb214c5e9895b13cd06d64fb8013105e279417c9077002620ac4fd86bb179227f43bb801113e6414c4f6872d105e26d44f4815513e2150c44c8f5512e2102c20a86e70f0606fc71e81b5072237c43c041b5903e23248669363138e0c444f541558cee214a093c3ab075a00cc5e98b2082270ecc55e8ba910aa365c185867d17a619ec13181b481a7191c6f3806d002620bc5a08af90b16034c25e404f86e2004c5e18bc71af20c5c00d94d717a6214c24384e120a61e943f5401382aa004c09389f680270f440aa801305ea096402785e107720c1c08941278bae178409389e9002641dc17a815507a227bc18b877504b23d6c2f48c2d13ce0a3c3d38d491ea910ee1478b0c87a300442eb85e10bda17a47ad801320ee0bd412c815520490e2699f83bd17961fa4395431f904e269475c804b24ea430a180c29d1e8d055600982f504b241dc093804f0bd217842eb91070e721b2c5b48307061a28ec99f8845038e055499e815f063e1ac217ac013009e0bd41dc83bb17a6374217ac2f5024e46e40099077009e0e442eb85e11eb60f4435b830113ce46e41c443018bae17847ad85e90bda16e400889d713a6276c6b3830111a22784310801b13c50f4617a8013024e27a402783910bae17847ad85ed07a21f5439e8c610e4a0be40ea843b1396276c7368f9c8877279c027801305ea049c8dc90770722175c2f08f5b07110f4617a81272372004c83b804f0722175c2f08f5b13fa0c044f3838987120bf44f2438993e227ec8f490cc8603004c83b81270bae17847ad85e90bda27444ed8e6d13be1cd43bb8cfc85eb004c02785d70bc217a42f6910706261b2c39c83ab0f5d055662185328027175c00989f0817727445248a0705120d0418089428027013c00983b917a602ec42987c1003604ec1d4812713d2175c2f08f5b0bd217b40088fe918ba05544fc82f513a229245348a070d820a2466342f59a1e2bf40ad415594ee2974538930114120a246e440bb809e004c1dc83bb006604ec1d481270bae17842f485ed0b72004405d85290fb64a14396874313fe27bc4f6901925d627dc20b86e512f221d45a192bc8177) (ReplayFast.packedGroup 6 0x27d435d88e9224a147c30d89bf138227bc68490d319c625ac71c8415138e03bc2e68fd682ab150c6ef41518bc22f0a0a0c00b13f6210c39c92db02621cb44fe814113ea27fc4f989ed13ee27ac4f2861b1b0e1aec89290d3138227bc203896b11263f644e389f10572174c4f38059033505064218739026227d400c89ff13e627b44fb89eb0c361aec89288e913de270409d896b1126271a09dc30f0bce0ffc52d413394ce1f0c534413193fa27ec3a087fc8257195c70041278a121dca089c5d70aae087c2d986792999043e39c8e4481e73bec1cd403b8076072c7bc858705a210a484b403b85a600ec16b40ef8fea1ffc111824904e903b621787470bc6127424c850101dd038e22285c51bf1036e57b86128077208c01d9096817b34fc1c080bc81a71b442ed40bd8ca234fc5d281cb017a0b544119097019710a438140bd9a7e072c3288ba50b021c0c74185da816b008c3d88b00811b214c42a83b51aad016e2a693a680ab447c8a2819280574804a6684350b0d004e099816280171a34009800b0f2e20ac41787470056535c02d80bd1716032c02a405b8016004c5b589f90056535c4f2800b00b627c401594db00261e5c4fe882b0e8e1cb400889ed13e6279c222854325b1016e4fd800b0056536c009882f062220ac3a38b6b0f2e060c49380730d9a35e496e805a80ab19dc2d78e69197100ae0468013105e004475e80e317a6036c1da912b04c601540c583d7066a00ac19c4055811a038c5e980db2256098c12e83b50026002c5b68b6b0cee2f0c3cb882b0e8e19744fe8c1f1b8a4cc475e801107ba0cfc1b38369016a27ec3bc80ed01a60a14420833d137a0024086893f130201549ce89f1138e26ec62a89ee81db004c04680e317a6036c895825d285a4b141da83dd06d20d9c0058c1f1b8a2dac33b8b6d10561d1c3cb865d2662134c5e180110c2e03b49b4862114fe2984a6a814081db004c0468bc300160d8c8a2858a81c73714009800b105e2dac3cb885310ae22b41e984b681b7004c005808d16da2f0c6e2882b0e8e1cb45b5867717a60eac42a87c113f246e400889fb13e21b0423f94c681a71b043bc8841137a2ccc44d408d8016004c415874716d61e5c0468183124e04ec03986cd267e4b745e98486811b002c009882b0e8e2dac3cb808d0cee034c06d810f293218ea06dc6770016004c4158747105e1e5c18380ad0e22087c09585010c7d034e009811324250236009800b16d627e4046800b002620ac3a3882f0f2e00444fe89f113da27cc4fd89c7222a11142a18985117e35344f3830702262bf4009882b0e5a0f443e08dc8816b004c0058b6b13f10236009800b16d62eca036c7c91815013e72689f08017002c05a8013009e1f543f487e7139a016e5e98033005e0b9a027c0b5002620ac027885704d2016c3ed88071b6600ca02dc0131056002c3a5404f802620ac00580b517a61f743a5402b821a2bda005c02b13ca016c009882f05f220ac396804f016a002c5e987e50fd24bac3ee867b0cfa049c4fb801129ae2f1c85a80f3057a27fc03683171e8a1dd40c6808d109634f432584c301a6430c4368823104a0a144888f5511de101c4f889fd13f61014726843d230102367d18da90979016e009882f009e02d40058bd304c61fa4428867b0cfa049c008805b011a535c85a829b066a0cf485e836f2502043429586b501a711a4617408d8056279202dc02b009e02d40058bd304c6099c42889e5002620bc41594d705360cd41b682c706de19141288f8e8057016c4c58957011a27dc156801310561cb402780b500162f4c3f287e925d61f74121865d024e1f0400889eb13e227cc4fd89fd0a8618248628b370eee27fc25284a70946036c18a811301a6279c1438895117a3ac41438543037e07040fe89ef11b62224434802b00d203b404a888a81b727a414086171895016e15680b500162f4c3f287e925d6049c00889f113e6150c02d82f511350236093801113e227cc2a189b7137a02d40058bd30fca1fa4975943500b6044c4f4405b886e226a027c013178602d40058bd30fca1fa4975826710a2049c4fb8011105620bc7f5872d05f2013c41b862900da0af44f48151113227bc47089f113ca3a4c02d877510920df45a9405b912a21cc45e8f550dce511c56c89f3138e03ec046888a809f049c05a800b17a61fa40098b6d105e20ac3968feb17861f94131825d04ce1f74428867d0f82004496d87b5009e054402d404f802e4bac0278825050a2bdc9d280db0042062ca1640db821a447c13b83390a56107c19f83d70d6a12542c38617087a3d6c44a8899163226dc420867e809f0cd419e8369021a002402a890e801702d4009800b29ca20bc82b8e37009e215a02dc05b13e1013e9c685251159002e05a885704d204c40938013105620bc82b8e3705f2055402780db01c604ec6d383bd06260cfc0af81870d66193432384911eb6037c02c800b225e012402588270d6e46e444c88e107a9038e00988ad29324cfca6d80e281b7215c05a826902aa013c009882b0e5a38dc82b882f024e27dc008818307660edc32080d3115a4bac1898b3d0eea3d6c29284b70d5a036c69e864b092a496c86e8407104e0a147aa4155802620ac3968e3720ae20bc42b80b513ee05540c18b27076e4bac29284b70a1e1ab431f80db0c2e))) (q (ReplayFast.packedGroup 6 0xe0213ec813251209f227cc2f30c6e0bba270c855067a137e0b38fec87772d6c88c83bb015d134e416882f0bb21d2a266c7730a12136a261c011190912f60b185b28977159ca2480e0818b031416844b783b627e212bc2571c250f861f082391f8d0e8642a885325ba355a1b2c36505363f0c1d08d5689430f9c48b8913083a1dfc25544938e7e30ac12d8ba284ef0c1c412882104ee01148184397872e283a243c487146112262ca821f1292252c5648b9f12ce325c53088e914c9121e8af8a28890318b470540159e6e005223bc8211a0511d605e8589086210a47d1855488e30a8491844698a9a179c73b8cbb02c2064222ec4210b05112e36587390dfd054e65181531e721e7437e8bc1062e135c9938d3f25c9054e0a98ef8838b1b340e2443b8d722a0a0f8c00b154e294c3e88beb03e108a600589f4833f08a455f819e83e3214c42a839102da4f4c30081f10a121dba213c011084e27ca216d05129ca071e63181c6884f002c77684238c3627d220fc54313e1105621485731e75101642a85630fc618ca17ec9e705fa271a0cfc6e3033d0ffe210911f0b0d0f5e28c86610d2d0f56412910115810ba623985cf25623cbc2c389c5002e4d4c012845105d10d7e5cf835e87a70f9c20e407b8cc601ea1e8c44b09e613e42fd43bd8d7e0a5444c439f873648dc73c439ba882211a1c4c86b110a22ec43283e71ff90e0600686db04c90df611d813f00490da635e80fb1c7a3b142508ac486cf1e8c7a2855c859744641658bb086c71d1c03986cd0dfe1bf44a9842d0846099218fcc4d0b76101c34b84931e2d0c6e5818a72862f1b34651879d05eb2f0437e8daf085a108c018906f04c90b9e17388e885d3137c24a42e7897626f2165d127008900ee03e803a8593031c52142c780b247c2160c5d11792203c482402b8a9a174492785b302d600aa15ec77510810ac6038858484ef0c1c14c8649063d09d60b2800884d30a6c62f821315e63b62132c76d0ee2142c25f418f8e8e10bc5cd80d70ba5057e186837b07b20f840af9069031d0976769815c84b3002c04e4251806200b43008db0843f3c5c4a48b73190507f652f8a8b14de344c541409d8f820274421818303fa214c42a816d0c0200c4286845d18c505065408a27151a283c0a089d883fb210c04e87c103bb214c42a83b902da20b401982e90a1a1ca20e0c30b0ae906d638081a91ce1064e2a18c8e831b1a144f4418b96e624fc4b289bd1072280a0c4c54d0ba2349438685868307210c04e87c11056351442941318bba20aa077c39f0a5d027604e884281cf18647b1409d8e8227b43e0885301ce355c84d808d13d204c44f5932101de1f0442a885301ce355c84d808d026206bc04e81890712208c6f68ac10e72004465287410cba002c4f9818300b22694414893913fa32944fb89f5138e346c4f741838f82215442980e71aae426c0468131035e02740c483890daa208c1328739270637b43a080110e5a060c5c8935313fa0dfc4f78ca5001608544fb89fb0eee11ea0c1c0ef0f82215442980e71aae426c0468131035e02740c48389104637b456082650e724e0c65287631e8a27a43a083910cba002c008872d1052060c49c8fef042a417c19f818b13fa27dc3f8837f08f627ba0c5c215078a2424483890b121a25d447d8ce312d6269c18d8c7313fa1d3c634418988be16a438c92b6830720a416582c9058248046eb88270e3216ca04ec0ef0f82215442980e71aae099484d808d0d0e1d0400c8739026206bc00591b9050227f40c1854d0ba2193c41782f90626027439588c708be16b42c3818700b2065c4f280ef0502060c69f821b13d21f0442a839100221cb40c583411d3a0f144f987f10311062e5298a4f14ae1ddc0c4c9f70312239c470887310f249942058415188e27aa0c4c2b5068227aa0c1c00b00221c22073c74113da27f400587c101de06bc42986010e821ce4098801101ce060c1b8815d190a35e20c1c01113e604c44f38739030627da0c3c5e7032201c406f41838e5a1f040d788530016180427589f113ea27ec2a185c10f82214c32e87c50eee1aec4f28287117a22647aa88bf12e2102c33385990dce224404a8fde81cf03bc3e08855035e214c0988739001618044f880e713ea1f0442a8391002227ec0c18a8f13b628a47e78b8e83071f0442a839100221aec4f289f3138e279c0a0c54305fa0a1c86641339032324c58640e78062002c1b88f4511d635e46fa884b1092039c1868239148104c63e088530022518c6ab8131129e27f472089f313e2002c4fa89ed02661ce428f89f717da27ba099c00b002204cc59689f90f86233454985ff150d04c607787c110aa0ecc4f4885328c6355c1d483910cba002c09881410306061c84089fd02662cb446a851f14aa2a144ee82eb02fa1704946890c830f27a438387391cfe2a9c54c8a8314ca284414082eb0c2e109c486418390a606bca3180330a1a355c0058307178e17c40c1874b025631e423941838dda120c67d41418e821d1c5518aa50f862a9a098c0ef0f8204c436f8853035e518c019850d10aa0ecc4f48d5707520e44005874b18f20504239812b0502185c4f689fd13d627d44e389e511263cd41754141801600442f88bc70e1103be00889fb13fe05041df88430e724b6c098872d001627f44f989ed13ee) (q (ReplayFast.packedGroup 6 0x3f144e344718a7a26f44db89c1127e23744b5856b0bfa327c844803900d50de64de89c1127e25ac6448c9f140e0de44e44413842207aa204c039023e03f21c4ca0119ce28721b1c57914210d464e48a0b1402069c4a48cb2864300441b142ffa2560c245d48471176e14448bd42258ac21a2c4f941298a7a2dcc5cf88ff221a15a441e8cd7081204a4442888110ca24b427a41cb861a441c4168ce11582089419082cf03f61be458581cb20024d547738df5004a00bc1a885370dee13a2112c30d05b2425c0fd82d7039608941d583ad299a49aa112c8551fc60f620fdd0c3003e3f2a032c2d90ac208541df83930ec6271c93f89ff066627b4013c7ed04b20e4c30c853d11263ec44b38965067e0d0c1a2893f131215a42b58409082601744fd888510ca21240fd86c91ff10016032805d0c32083c0be82ff0a7a361c5d7822509a227a41c48881032e001414888b5125a172c3278a8919ae009a2e5c29b1582209c35b88bc8b03042c80c447b842a27444e989db182e276430c9296832b1d2c0608280827304e40ca42c18ef627fa14bc7390e3e078a0fac5cb0a7a1b7c50a8593126620146db847b12e20a5c032898711321d4c3aa8295094e128c0fa8ada853f1744160864d105505e6332829e8257153409540d79e56106c2f7800b002210bc280858102f2035c11c85871d1e18ea2c0c5e30b011c4e14d86d103922c9c35a932f10b5146e62d8bbb18e1136e2f7910a88af1cbc4bf899717b236042008e0e87cb1cbc35c8911112a460445e8f5512fe265c4c6824707ca23046c084010a360872229c0110da61f7c392872308ae114c26d84bb84be2e9a0dcc01116260a6c76184bb001a1b6c10993371672136c3b687d7095e3b1c98b81b889772b0425d86d91e351c363868711880a5392386c3a900163fda118c8210532004463682d3027e3c44a42838b21721f8c11891490ee11c2e1d993368063002c3ea8cf7006214c237ac74b08dd195e7b683da89331fa42378d570e36493a1d3c3a703121b6436d8070874f0e9c4d6865715d50e9e0058011093242b401184d9074e1dac9e587e31aae00cc0508b468de72794213899712011bc621389488dc700c442d46e1805a0edc3ab45578d9e155c78d46d58d9e0fd437e40438dd61b2c39c804281031b3439c87df257225b47248ce91b42017c3b589550ee640d404091f48d7b04d40b146b58d9a01cc37f4013802647c2359c33f068e47c44f4801387662f540098bb0879b3b041e645f9a1fa4aa44de85f911351ac654d8a850d5f197c3254679a40a20fa327c9f1002238b231ec05f08ca143c3b5445b88b635ca08bc64f1a7e18f457c8117040d17de4108584889b2a2c5418a8911d239ba0dfc1bf089a3e2a10ec7c31bb635ec74687f7043a3e2a249c73f0faa124c94244ef9092358c2ae4255a9ca2d8c1868bc306ca178c3a59051075a095427744df8416417a1b2c30d00162b447e1836509be44aa24ed0ad0cf2349224cc54d0ba242b44e2865886ab0d5437e849d0932310c3dd44998dfa127424c879f1e2505e6366817908e61544578821300e63a7c2fb87df09b51ab68ae801908d2118a353c3b3183a51e40b581670b3d1a8e36687390d431a84686468790aa1abc3b5440597d62f8c00583a90809071e39c86cb038e1ce447c8b6316d61b2c84d8d510d0e1ebc0f49135036a15cc97a46a1838e41422d3c00b00360ea460a8b6d10aa3fdc6ab85a704ce3272343c6cb0e7205343938d57187907fe0ff91fa8507183457b4031806200b430042558a12143414141a58abe374a0d1c1a3034a095216dc81d16aa2fe416d467f8d961bc437f41f9869e220a061cf011e2a030a06cc1f903ea036233ecaad15362a44555861b0cbe1de42f44641943e274452f8a63045e292210cc641043217044e8467b8ba22daa33ccb3114850a8e15184f88cef26749a790308cd74d4c77791e48a0310bc24c849d0a0243b47d28db88caf286c521464d89c63d5c015464b802227ca298c8530a62140c942464785362ce485e905e8077179c187803a8c8b006409d46418b86086231fc01b24a9057e71c815e8b171f4c4fe4581885e257c78787471f4a16042c5463b90422f7a0c7c01b188203b40c7801689e313c4214883a8c6f002c1e0801b0b9e22b40d744f18a9a20ec96f84f086a705ec0bb83528c5b1a1c4674239804631ba0afc15f17c208e469f462187661bcc5ea407da6a6161201dc07d007636d42394613825619242394609994a15342e887b88bef1f843b945f5806200b47a845ed93fa17a628f8f2d18d5176e2e189c68bab338c3e945d3951e312451445cf8c0200cc9cb8856831f063c07645cd959a27da2e2ca9914a6083c0088a8e8b7f11cc2a681e508ed16b66a9861b002228322cdc9e115122a542cd8a2e8b5327745488a2b0b37186c107458181ae005a2b6c8a1110915663668bc10e0515560b58c4481a320bc06880c70b0d154e80c883881e3248448f81c3037e0074078886085b70b6c2cd412191fe2e7c3408cd7107220f42fe85fb0f1e1e3409083eb09e6399a299c2fb13d514ae5058543141914a64318a768a4b193c69f8b810f66212221dc43b1509148e23f8445138e27ec04985c50d822fc2071c9c7050e27dc35c89111292038c4f645198e861eac4c74507a50e09f227fd0c109b2) (ReplayFast.packedGroup 6 0xf0c15d84f9019b09dc18140c5813e02642b0803f0be2052441687470e9218ec14c82ca813300fc18585ef018a048c19f812d14920ea41ec809913fa0f6c13c80cd0ac50266062803f0bde048c0968a4913ea026486f871114d104b600886b306ae281a04cc123067e00fc2f780c5013e297c05b85b90c9e0b6400889f30a7a27d43128561106e26f44db89c1127e252c2ad88dd12d615a40968e9b1dc217ec2fe86990992052c074809917aa229c0fc89e88247027c01f85ef018a297c53380b70b72193c16c801113e614f44fa86250ac220dc0919023197e26f44df89b7127e252c2ad88dd0ad23a6c1358ee10bf613241f3814b0132348c45389170942091c20e4123807e17bc062809f14be299c05b85b90c9e00444f9853d13ea18942b0883713fa048c29b8a6513d21ae443789491e2e111c41e89bd136e156c44d88dd077a3b841448f011d023162062c03f0bde16e404f864f002227cc4fa86250ac207dc062822b024651cc43789488457189442e8c98818b07dc01f85ef0b72027c327801113e614f44fa86250ac220dc06289fd1932259c4b2894b1302156c5cf90fb024208ac78b8c5d0252403454240c5867e0c2c3f6853713d20d341a3812314a628441d48b8d07b60a6406241f7807e16e404f864f002227cc29e89f50c4a1b7c644893b127e23744de85fd11d227f429b89e9107a0d1c18c8899252e4bac52a840517fd0526184882d0e921c32091c30b1d4627f2078c53d0c4a408c65f89bd136e270449f88dd12d615ac2b485fb0bfa0f5c2678c9900720f9c0a4841d1c56245445a892d111a102425587c503ee335201fc03f013e2db4182864f002227cc4fa8625067e03c408e940926362f540748f7311ba27f44db88e8823b0cfc00889f30d6631b40dd866481e30cfc5b6864f002227cc29e89f50c4a04744b289fd01e2326449d88dd0bfa03a45ea89e928120d1c18389591491047619f801113e62e7c47f88390bf617f43ba849f01d22f54a04940717ce31b437c855881e30cfc327801113e614f44fa862513fa32640788ea506ae273c8ae8a4881e303c42e48c9f0ad60b1c50240f1850a16ec63d805923e2281c8ae89c8807f0c1441b809f16da193c00889f30a7a27d43128561204626f44db89c1127e252c46e896b0bfa27f464c80f1023a226401f82ef02460c1c4ac8e550ab6292465f8059193e05c47fa89d085df1b7c327801113e627d4752828b050a16ec8ab82b7099e38aa08ec0f10dbe0c1404f801113e6408c4e0896b13ea193c31289fd193226f44a5893f023a048c75281a3050b27548ae8a5e834716ec78b83ed1dad048e5058a070e8e0c7a08ec01113e627d4312809f0c9e14f4182883716da408c4db88dd0bf60fbc4e0896b13fa32642fe89bd127e15841838be712b2393c72a855b1492297c3608cbf0ad2133c01c812318ca24ba078c30513fa03c408e8bc72939047600889f3013e193c29e89f50c4a0c145b69023136e23742fe8899007e03c416c8285060e1a0c29e8625204626dc46e85fd007e17ec4e0896b137a24fc4df8cbf0ad615a41eb84cf023a052402c83e726b606ec33284711d82227445a892d111a217c20484ab0f8a0e540d14285a04627044b589bd129618945058a051422284c2dd8e9b0af2313c80f826b1a4503c600889f3013e193c29e89f50c4a0c145b69023136e23742fe85fb138225ac4de894b127e0ab44fe8c9903ae361444c89e9050a0ecc1aa80f083af10ec2dd8f171dae3b7470d83ec81e314f43129023136e23742fe85fb137a26044ba82f105de022c0ea81d70b8e16ec21d8a85150630a45eb879105ce0fac07883d083af14f43129023197e26f44db89c112ea24fc4a5898111ba25ac2b48541211e40fc2fd85fd07ae133c1f3843b150a2a0c61481490386075a1aac30b0c750c165b68537013e2f1ca04864f002227cc4fa8561106e20ac71f82b30e924b8427a8102813f0044759835516da027c29b8305178e0e944f4409f86aa2db4759809f178e18ea332ca5914a60b9c52a463b93d600444f989f50c4a18ec4de893f0d1e279231dcd87107a339c457931a8b97189452c8a530d3e29221d2c2b30b950d561aa8c1d1ab234da1aac09f1c12406497585d90b723acc00889f30a7a27d43128561106e09641aa83a50316039c2b5855326c201644de89bf060e4d6c46c897519c606ec3968c6b0dce29921d2c5d91d990d5600889f30a7a27d431285610cde24fc4de90fa813f027c74286ac813f199400889f313ea027c1aa8747168a23e41838a59139e28141908ea514ae24fc4de90de86ab38243328259002227cc4fa8c5d06aa2ab4533893d15550d564fa866513f61ea44fe411596a2296204fc561022a0be404f83a519c20d521d2c115077e0aca08ac9f5074a2efc08a43a58ac20c1c670809f06ab0e9433b411593ea0efc332801113e614f43128561106e18ec15083b31352005c34287470bb20c8408a882106aa101c2b4893f137a339c9d0411587660a8400889f313ea18947318d0b022a1b3c32e8d57269e4e4417b80e904be3dcc6f18f8c8d0b0a841df8665002227cc2b086730e762fcc9b086ef015302a44e8463b802218ea332c0110f2e3f743a1882d1d6616e417c85370c7727a42e5c5610d0913d631284f51d9232fa29bc6a7175113d629e862509a3))))) (q (q (q (ReplayFast.packedGroup 6 0x26f44db89c1197e24fc4a588dd12d605dc8ab85fb0bfa3b5c23684cf09e6075c2908d85126e22d420440e79446282c21d82871f7a339a001c9f10006036e01c89f8800727944fa8099016e193c00889f3015627d42dd86df016e004c00889f30a7a189406d89fd0cda1d0c50f80fd050e29246738003137a25244b2893f01cd036e36f80b7002227cc4fa80db00d316ec29e862500d22dcc5cf88ff06be15a479f80e9834217ec1f38f43083901a62dd853d0c4a25244b280690ad624fc4de81251e7e3c1a034c5bb0c4a259434c8949207e052c78b844700d20184783817f06ba230c07886c510bd036e2dd853d0c4a158441b87a119ce0d5c09089bd01e225244b2893f034502ae2dd88b10bfe000c4a4409993ca271c2b092e1002600e4327801113e614f44fa86251d4a24ec4a2893f17f22e1c4de89af19ce34ec17e8fe513d244ac7e18fed013232cc4f3409994460a1c2c780d5067e1b047488fd5150e1f4412b40658ba62a0a01cc0e90132036c0098453203202ac01c856100ca4b84327801113e614f44fa862521f626f44e0893f129625ac2b48697080e145429f843d1b7627547528a0a81d3036c03280390ac21a9206dc0ab013200e42b0806525c2193c009801113e614f44fa8625106e1cf43a081df13e2121c06d8fbb06c5036e31289d10d3e276a055c065007215840558b6317861d042f840ab813200e42b0806525c2193c009801113e614f44fa8625106e02ac39e874113ce2e5c2e5859b03fa1a7c2e289da8157026401c856100ca193c00989f50c4a02ac2a989bd1382252c4b58d3b193e271a055c0110fbe1b4c055809d0e490266351873901b62d8c15f80390ac20194970864f002600444f9853d13ea189404c84070ad224ec5b9893f17f225944de8d3b16e227f486f8ab6813320dc365856125c218943808f03039220e43a889c1087a25ac04c8b7081b7019408e85610aca1b2c39c8039002e4b843278013002227cc29e89f50c4a0d4408f893b16e624fc46e8965137a17f434b9023199603a428a833f13d218540b980da823f1b2c1a886df0ac24b8429e86250ad2527c7528407050e275427d81a70eea25244b281a3235d047636f80390ac20194970864f002600444f989f50c4a20dc4f283131e9a339c1ab8c61137a27040ef89f1127e252c4b581a301e1039e0d1889a80cb2eac41b801300723ab46af8763002227cc4fa90451e6609644f4843301ce279c03289ea81cf20dc3129019185a154c0c589bf0baa039a01ccea7007102ae00886e30e4a07a489a913c807300e40558ba313f903f6188882c815727d43f68039002618942b0905110aa354442b921b195e39547f68161018a116480c8c2d0155031618883df07b608dc7f140b9845627b2055c5e913d902760d992ac8133069c4a48f16807f27b464489f68073004c00889f30a7a27d43128561106e3a9c01c8a3313d233dc4fe828d007e0c4474294e5105a159432780ff0aa61cb480c85e9090e26f45348a65051e3d8201fc9f51d4e00e467b89fd051a28cc3128099137e2704671896b1a1a00fc41585dd13da193c64c403f8e5a1ce405540399d4e00e439e882b18c217741888030807321440b68ea7002600444f9853d13ea18942b0883713fa00e4742912b0c16159407f85cf13d21cb4243850d0a120a3c3c9901904b246b46ec8a690d76299201cc9f513fa05b432e8ea7002600444f9853d0c4a158441b803f062a0ed4799803308b203fc2848c2d0b9607f424480390eea160201cc9f5002227cc29e86250ac243ec76589bd137e26dc4e083eb127e338c46e896b0ad615a43e985fd211200e4264809d0e9a24ba01fc9fd02da27a499f86010bba41146528b6b2032096461686f2802727d401f8013061603141d983a913d2441c4d180c12032318405c40c5807e004c062885505720c2c7f68e1d0e3a4a52062c03f018a1f9c3fd40c5807e216c5e78b60817327f416185ca815740643e94013807e004c0f3803f0026027e055809f10b502ae3f387e901562d840198d650e422b0482387890b6d028e5708d5701462d843f3809e81470c1c14c8bb12232028c59d409f96c220342308ac105da16da04cc011280e0204a414013807e00444f989f50c4a158404f8099204620e419f8775017203145708c6d002641bca0387df255d03164fa8625007e158404f8099017200444f988390eea408c19f89fd281a23a47c6931b12a6112a05cc8390eea1e2a04cc561007e026404fc30916da49342f8409993ea18942b092e10c9e27044b586970a2a00fc04c89fd0e7a20ac24985f0813327d431289c112d61584970864f16e21a5c28a8699002227cc29e89bd127e15ac2b48407129600fc28f89c702fa02e45248597087a14fa01fc09f0132158401f85f1029211ac2dc864f002227cc4fa8625106e031417c8307023a1b7c19080fd023e339c4b083b30a6e3fda08fd40d0a6e4e8207ec53d0c4a15844de89b7127e252c46e856b0ad246442de85fb0bfa00e426483e7083a1b0408f8e2b122a226c45a828b052a2724505904901f90476183803f05f2027c04c85610be205242dc864f002227cc29e89f50c4a20dc31d853713d225844f888b9175e31945548d8506f1031606283b9013e02642b0803f0be205244fa8625105a1cb43a387490c760a648a1811d0376) (q (ReplayFast.packedGroup 6 0x15840088003034a1d3414d803f0072004c4f989f513fa0c3c4d280590ace0f8c06d85bb01cf288c5428a83087601a206dc03f106e000c18a864f055a00444f9853d13ea18942b0856b12762dcc49f8bf911ba25944de81250bf617f422690fb2046068476e892f06c1026e01f883700060d9414d80130072193c00889f30a7a158432989f50c4a526404d85ef08360c3c3da855325d640644188ec3137a46b476590cb127e127c4f8848d092216ec27490bd1629026e00889f30a7a158497089f50c4a000c1b2806f0ad601642b48407007e20dc01c8653002e026a054c56125c21a5c5b8851518fa3c5a04dd49905363fdc2e78b3d0a0a142c24b84950e8e20a43da860305a101be2b092e1007e193c00989f50c4a24ec5b9893f17f225944de8d3b13fa1a6486f94a8807f000c01c803f0cda1d246a5801716c6026c14d82271aba01bc6ce816d217a0db442a84e10a5a38cc3e8821709ca00346ee84968137000c01f8d4b0c9e1d245b185610cda4b841568039002600444f9853d13ea27a40278bff0fa202666bc82a9102d013e312804f137a2ebc5268a1d139e295c64786c114a9013e2b088f1129627ec02789f11a761b04650406f9aba089c3a488171fda149c942403f8006158401f806f0f2e1d0c8a5406f8ac200fc72a80130072193c00889f301b601bc97589e7013602644f4409b8a7a27c414792ef1a550266037803f000600442b0829b044e357404c84e110aa3fb40b387570abe169204cc03f044e000c14d8365002201bc80c80390ac2395432789f30a7a27d4312883710a23e5428180990abe209c0db809b0a0e1ef413a833b067e0424420409b803e0db413a8206813300fc11388511f2a140c001829b00de193c01c801113ea0264011809b00b24bdc11a8ea11025026e2b08625106e156c4de8552813300fc11388511f2a140c0b6800305360d94037901901b6193c01c801113ea18942b0883704fa1ef404d80590132156c41389bd0dba2104086833f12ed026e0e7800305360d9480c864f13ea189482f82d3067e0c3c42089eb138225ac64f8dea813300442b0883700b2012c2ad810d137a34544bb406f807e193c0018039002600444fa86250ac220dc5ff87d110aa05b440b850900de1dd43cd8d9b0f3202640d28de916be191a04cc8230db61b6475090011fe6191c99f406f97fe140c28487d110aa1dac3b78b290db608b48fa836504f900fe0018013002227cc4fa884d194a27a401f8beb00dd00fe42689e90072004c00889f30a7a27d4312809925d6279c1478899127600fa04cc003227e329442689e9002600444f989f500df026c3b18061938e29144f5400393ca01bc0018039002600444f9853d13ea18942b080db00c23a145f58dad1b960bf404c80a91fca3a944f48b7310ea0e8c4b28f23243639f44f6409980de018400980031d0a0bf46d689f50ac2372c008884d0319018606d806f0006004c00889f50c4a158441b80610f2e1d0c4268d4b0bba026c2b8810301e2401a030c0db000600444f989f5023a039c05b89fd013614cc2c6862500c2339c4f54061850e14f44de88f111361b0c36289eb050e18941ab819b00c2218404c80b881cf004c00889f30a7a27d431285610ae2039c143811f137a24fc75289c6823f14f43128ce71b2a20e452c89cf0f1a03540cf8336823b036c0378039002600444f9853d13ea189405540f1850e00e400889f30a7a27d43128561127e239444d8ea5148e454c36081bb0d6a277a073c38917b6527a055c32113ce0a1c4f58d1f19cd026e00989e68133229c3308663158a026c7be406f81b601bc04c89f7002600444f9853d13ea18944fe86b90f0e10dc8d6409980de000c01c8013002227cc29e89f50c4a02ac04c884d1a8d02ae00889f30d6e4bac5f58bff0fa219746ab808d0742215413094090eea1dcc420849f1ed102663f6801113e614f44fa862501aa226c44c88fd137a24ec673884d13d20d3442087752032026464481f0813340645f589cf0cda2922037c0030b1a00e4009801113e614f44fa86251402284ca4e8a1100d2285c4268d4b2372281c2e3929680d314f431288e90d3e1e1c39782e7137a26fc5cf91ad21a606744c08ce3048e0a4c2088419000e21842008457126a2b143e1866309563b2a001c039002600444f9853d13ea189441b864f013202dc00180ab0fda039c2dd80691402284ca4e8a1111d21e1c8d8872f137a26fc4db8ecb129601bc12382db09e6199c44840698b7614f43128069137a26dc4e0893f129623744b5856b22ae150481f85fb0bfa325c34c82b701e2052c44d8d851c3e1022078c5bb1e2e150470d81a280d3189467388e9154617fc03440e79446282c226843b0c5502ae0018099002600e400889f30a7a27d431289fd0156039c5118a83141610ec526828711323d0449d8c8914bd039e055809913fa000c00980390c9e00444f9853d13ea18942dd80e701e204744588903129218e452984271ea627a48968a38823b14f4312883714562a8c52a82871912105c49d893f11a223744de86b71a6a17ec3e8912d093e1dac15582bc81e327b47a089ea81cf284c508866d1206281a055c09913fa000c05b8013007200444f9853d13ea189407380f1142619b40558a0681e327d42dd80390c9e00444f9853d0c4a339c1ab82250f42) (ReplayFast.packedGroup 6 0x23fc43b856b0ad200144f34069938e27d4025858d0072004c00889f300d2013e4f3804f13f101ae18785dd06ca1f040dc818280d327dc001804b061e177400e829b06ca27d400889f3083610342ab801900423f342b381c9059e0cfc05c406584ea0cea027c6b900d100764fa803f00060ab400889f30c4a27a400e85b90b8e17245e1804f0f0e1e3c3c689c700ca0b8ca41841b1491019629e89bd136e24fc46e85fb0bfa3c0407d886b110a228c48c806b07a615ba027c01d13ea17244e3801113e627a429e89f50c4a158487d89b711ba17f407c80fb1e0227044b589bf19c626f449f8ecb003a17242e3804b00060ab4693872d00da01bc032804f1ed61a6c3ff8ec10492221a037c62500da132428e856f1dee1ffc035824911422242036c4ed09ee3bda032c0030096349c396830f002227cc4fa856121f626fc4c689bd127e0ab401c853d0c4a01bc2b7806b113a228c44f888d10d609bc1a78d6d00ca01b4533404f803a27d434a801113e614f476584ed0a3a27a4312856121f626dc46e85fd01f203ec78080030b722f0c2e4804f110237f44968f6f21a60f9c25587c51c41013e00889f313ea158487d89bd12ea1b7c4e18877127e012c01f8003055a00e4009853d0c4a0d3c027889d00d615bc1f3807b0cca2d3c7609415079101ee11181bd1ada21940c189310e9a12aa027cf6f21a61b9c1f381bd10bd00764f489f5009600fc00182ad002227cc29e86250ac2007405b8e851a4e013c3968c990d2e0f5c28e807b21f63b2c4de89bf136e25d449f898d11ba15ac2b485fd1e020f9c07d80f900d601bc44e88a31ede217c43581bd0dcd01ee4fa86250d2e147464c8003061e012c74282ad002227cc3c3878f00ca29241718471211215b2032cf2b13ed00764f489f5009600fc0018039002600444f9853d106e15843298625003a2fac5b18bc304b21cb42ec8065045617a419f901903963d92032ca1f14ce29a414787790d8246b200ec9e913ea012c01f8003055a00e400889f30a7a18940278c990d2e0f5c28e8065137a26fc4db893f131a23742b485fb0bfa3c041f380fb01f201bc3c3809b03061d34255893500f6007204dc53d0c4a26dc46e85fd01f617ec4de893f0ad20f9c780809b1f7e220435f892d1c4212aa04dc53d0c4a26dc46e85fd01f617ec4de893f0ad20f9c1a7807b126a12ac625923480f71b7c312853d136e23742fd89bd127e15a41f388a5000e11c40de866480df0f9c20e8e2b122a246c496888d003a12ac3e281f30f1e1512032c9e9002227cc17189ea809f14f44b38965127e2e7c47f85691072501ca4185fb080e1dd424f8558809727d400889f30c9e012c4f486250ac201bc03d92e1009e29345b88cbd05c5013e2b0807b25c2026c03789f5002227cc0098039000600fc327804b13fa27a4156853d00ca013c3a380730d9a0bd435a407b813601bc4fa801113e6000c01f864f009614f4312830f0bde3caca4189f1137a27042dd893f129625ac03d409b80de27d400889f30072000c01f864f009627f44f482ad13e2026c5338a55068e08aa04dc6251f9229246328ca080df20dc4fa801113e6004c01c8003007e193c02589fd13d214f43128bc30b7201bc2f789f1013634642438fc9051e46c4532409b93e2000c5e1806f0bde16e45b1872d13ea00444f98039007e27f404d825913da17fc33e409ba9ca01cc36686871fda21440c280c480df000c5e185b916c627d400889f3002600e401f804b13fa27a42b085f10e8e039c032c06f00ca27742bc8aa280df28a42bc89ca80cb0a3c8d889f6809700fc4fe804b00060d94327803913ea18940328f5914990196025883700060a6c3278039002600444f989f50c4a15840328a8514ce16a464b822b061e259c19f82d100b2156a032c03f009600e462e85611caa20dc327801113e614f44fa862500ca08ac64c835912ce25944c0855b02424034094406593da012e01f800306ca0c5432782ad002600444f9853d13ea18942b0804b00ca106c3a392e100de15a42038017013625244a58b9f12ce04949b8883913fa2dc426783610ef22ada04dc56125c214f431288371a76166c05489650242412c4f84065807e096400980390c9e000c00889f30a7a27d43128553137a270449f894b12d627f403285ef061e27c42dd807ba07e15ac34c808b00b205c407040658c4a154c4e0896b137a252c29e856125c226bc69d806516e201ec397812f156d012e04d803f00060d9414d80130c9e00444f9853d13ea18942b0874d034a012c06d92e101e202c42b5856900b2101c168905f05aa42d4011820b047a1dbc8c2805f26562c3a058c03f002600444f989f5127624fc5fc89bd00ca23a44fe404b8ac2004400181a50e9a026c41b83650536004c01c864f0ca627cc4fa841b0e8e01cc3668bf31b4203c40e2876b004a1b548a4804b001e00bc6b8409b80060d9414d80130072193c00889f313ea158404d874d034a1f943f18033076e02c420d874700e61b345f980f10dfa330c1fb80868163026c3f287e300660edc2b08011000606943a683650536004c32789f313ea036c0788d9d066a02c426f40f18ac24b8418a853d0c4a0cfc85e883d098a26f44db89c1127e252c46e896b0ad615a469d85fb0bfa2dc47988ee107ce24ba058c139010605bc058935481b7))) (q (ReplayFast.packedGroup 6 0x11cc76c836f029e09a2017c29b1b9e385c78d8ceb040a4e440b4802f15d60134105832320bd01367cf876f242a42f2017c7691f3e42f426c84d70b11002600883b3005e0a840348009009a21545d48d3f073e144406d8373040600ca026c02f001211cc03483b305fe002c1508239009a050c05791191762058c19e825f03d62c143ab404d87660a847c68bd5026e058c17b825f03d62c1410b400980d201341d982ff001600bc15080e7047201b40968079015e2f541528137001102be0a1838e80f30ecc1509119018a2ec2036cd7f0db6084c5a6406987660bfc150811f015e01b43858d7f041a084c5758135259e2ec43e6806880db00bc15080af1b9e047c1d982ff001611cc25a8129160a2fcc18180f300da34942c485e300f243440f58b1f0c4102be1d9800b005e0a8405784b5025e04e49a783f9215904e623981392802413c1fc929a82730cf412587571a861b8a097c02f054212d4239811f07660bfc0058bb105e20c2c0798d250b120fe45d4885503da3fb2057c04d07660a8409680af05ee07846c4859f026a0a9400440af823e01341d982ff005e0a84062914722320c2c079812f1a4a02ba097d49902d6499a062c1b1018a3622096c00b076600bc1508d650dae0794375914d246618cc5d4411f8766002c01788551752047c1cf84990fce3fb43198d65202904a623985e7056104964ff801b0b99048e5cf8d8681df27d46ec89fc809b0ecc026402f805e02e602589fe809b2e8c29b402f805e013401780ef00160a8405883b310aa2ea406d8fec81633aa47a5402f805e0ecc42a402f9d5203bc0928123005e002c05881eb01720ecc254830b0d4902e675480b901630ebc05840b981de3aa4092812303d60ecc15080b905ed04962af8f0481733aa401784db054202e43b288270b562ea2091c0a9005f00bc1d9905080a3367c2ae402f87660e6c0058ea9005e208436d86d906e20ccc00d89831712014415080b90eca2152028c39b05424e4409b8ad31aaa1954192832b16560bdc3b780b103d500be75480ef0542209c2af802f07360ecc15082f7202607ac569821120f900be75480ef0abe006c199874b001601441fe83f7024a048c185882924a2479424a839b005e34ca092cea901de157c028833300360ec44c191e482473aa415080b9082612a2077c0ef0666048a077c0ef019e013407785d9019e3aa409281291a16385c36c934f06ee1154096802d0762021c2cf412da2f200ca094cac1042613fc08f412595f6049456082131f19049657d8ad30542342c70b81218db21d84007833a81df048c09080ee82473ccc02640ef86e21cec685800b01de118c75482a1160a385c36c934f109222ac1ba8b2b01124e44192832b05ee40bc3b7412186e21cec685800b00363aa415081211b5213bc2ae87611f250486799811f87360132032c065066904760068551096a0fe42c186350b11013600d804c822f451488f81158dba12d2088cd2f13e9042614c82f3224e40c2081c58908ea10c437d92e481f71e54366876d0e8a1dac8ec91c681971b3c06540f1a1362f3c69c40e98a4a4a9a073c651022d03866bf820d02ce04d400440db82ce1b82042c3a9192205ac04240c98a2e1f1c3fa407d88e6117403e40c58d7a0cf205cc335067a0dd40b140b18542098c1338111066a1af417b407d88e601f2054c6d30d41029e6bc863681370a7c24e403f8e7a1f3c25d8e870da62f245de85d1007e2cd2042d0171829020e0ed839905b901ee3f28d5680df128c30f85fa80db03cc2c2858709c6196409b8b1080d710c4214842f0a9a004403986cd104e18f40644069842635fc58f8380809f2aec321404b800627ba01fc1570c0d00e616b82cf03f6425a00ec2fd13c9004e365873903c500163658739173a23e414b40038016000c01f89fc8007012c034801d000a19744fa858d000600e4009801113e6158441b804f17d601cc366806b00da2b04413909700de16dc2d785dd188a33c442b406fa19e0fcc2ac406d8d9a00340e4829d1ba63c9c0108f111bae0c3c167406b8d9a3f6c10985df0eda099c0f7406993f600fc12c801d13ea00e400889f30ef201a45338c5d1bb101a64fa87a9003b012c00185d9178627ac001804b0bb2001432e8d7d13ea00444f986630cc200fc01c80130c4a007441e89bd130201a420d8747002e137421e806b04b227ec4fc87790a7a189431384a70d82279c8d6871505262c5a035c6cd0d6a0214413406993ea00444f9804b0b1a00e4009804f809e27da00ec003000a197402585d91afa27d400889f30cc6198401f8039002614f441b833f068e0d6c1ac89e923fe007403488e9159a26f44df89c3127e338c43b806d0b921a447b5806b138d01b63c386250ad6120402c88811d820b4444687ff0fee0be43498253079501a60098039000600fc02580050cba0d1c4f485d91afa0cfc8ff89f7003b176420d85570e8e005c26e845500661c4c0538fa0800b27d400889f30a7a189403485c9000a11ac00e8c9f02fa259c4b28cbf127e2e7c47f835b06b215a447480e8803b000c00e836513d5001603480b70006007414d836513ea012c01f8039002227cc2b0800514aa29242e5811504562fcc19f8ac107aa020c76c400593ea01a42e48003007e004c00889f30a7a189464f896712ca25bc4b5893f173e) (q (ReplayFast.packedGroup 6 0x18bc4ff800f04b2002c616801113e603bc4f6405393ea30b42c5402f80160d94004801f04ba0dc44ff829b002227cc01789f500f6014c30d800f0012279c32789eb0b3601c43bc8ab7150d01ee4fa8371001e00444f989ff0012007c12e89e7071a3ab480c8071824601b64a48069938e20644f840538c124534029802a80bf193c0aa8a80805717442a6804d0b0e10d41f9802a80a31a5c34c851f1691013e4a5889b0d764fb2023c65d1465007e4f7800313fe28cc32e800b1e6603fc05882510c52003c00d83711d5227cc00489e703d200cc27783751f5a011c4fe8ea7003227b44fa804f00b2014406f80dd105227c400f843d0ea21ca45658fec803f186410f8f17082e252c4b3801e80a319740458fb902d647249c189f1269601b2027c53d0c323482023cfad06263784044882d105e1d04172403391a60c4c883402f8e7a1f546ae87b72509003e005800e8047103c562400f801e02e4011808d029e01ec42b4023801e3aa44f981110046003c754802f13f23984085402f801e3aa40118d8d06e200244f2884911560cfc26289ef00361c1c29d883713e60ccc09289fd13ee279c4f5828705f627d44f885bb190e3ad421588ef120e25244cb8083012e19a44468ec10eb232c2012caef16f1008e007839b106e1e7400d837100462bec56980250c2e002409b8ea9005e0144413853915820cec3af912b153a049459384eb10a619744fe811b0eea27cc3a689e713f2011c1f189f700661ae4149889b112a3d544ab82470bfa17ec07b84c91c09011e00489e7001e0dc41cd802315f62b4c012802f104e2b043ce81370a720cec3af912b153a27e441b812502361dd401a803393ee4d2c35c88991eaa25c45a789ef15b22792017cad3073604dc57d802f0ebe053c19c402f95a6008c57d802510aa214c1968127164d009641181208047008c57d8ad31db204dc1cd4023801e3aa410984ff108d003e007854f005e11cc0708856801f01c470b800f010e003c011802f002204340b38856804701c4007810115d5003e038802f0012017c6e7829b001e1d7c19c823f1b522bec01184250852009407587bf027e20042018584804716242c1813f0c69003e017807100be373c0118033008e161c2c4839f0bc2003a023c42500d20092007c5e30022003c6e780710af6196425982830a1e011a019ce17005e01c402f80110046373c14d86d90f8200244f38059223e179c005839f13fe00cc1058767004a10941418583160210f430b87d10fbe38e44fe80751422284c39786aa80671b6419c8771169a0fd42c14023805e01c402f8033027e0ce43b3804f084210a42bf8022809f00bc038805f1b9e003c14189c50a1e178c023c7df08cd00ce017807100be00cc1fa876720fa1622019c02f00e2017c6e7829b0db2003c00489e70ee2004419389f3006617842f185e7073e042c57587e313fe119c3278e470c1a15ec0a2818113ca02044f84033805e01c402f89c5009e1084011c10b0fa22bd200fca831fb22992007c071005e153470b801f004600cc007805e806715342e889c50db20fd41f993cb0149008e00f854d1c2e01c40178023004a0134023803300bf2bdc65393a68067153400f8023004a01340388dcf0db21094259829b08b64f2c88f8033014201ec5a34047808e373c36c84b32715008e00f854d1c2e1744017820b0046160c692805f00d3208c57b83f52751008e017854d0ba2007c03483730416008c00480b30496208c57b93a915c60abc1fd86590b66034408940b3805e15342e8801f00d2385c03883291b9e021e0438aea80d3082c19a833910462bdc9d48ae307f612f200fc54d1c2e1744038802f0eb602cc3af875d119612d478d93a70672007c0128ad31b363eac03480c50506161c228845f074e3bea062c5d10a9a0fcc00585af0c0a08e2034c5d10a9a160c69283f31df601a42d9401f803e41f431840b389ce35ba040c54313d6038c2d48a9a80e300bc42a406d8a8653642cc405f9b9e011c19e402f873e00bc198805f08e60cbc6e78047096a2fcc0b28aeb00da003c9a18b270016196425792150edd01b62fb85890bc6082202fc02f0662385c2a7832f1b9e1b6c13a802104ca059457584cd17fe0e7c036402f80be385c109802f1f362c9a017c3a300be3b6457d82130db6003401780110f9a2c9c3f184cd17fe01b6763808100e501a6063882e80bf017c6e7832d0db201a40a7877280d3017c25c8b2680bf0e8c239802f002227cc1c8800915ee190c9d386b70da601a43b4833b00be0e7c4ff8b1f00160edc25f850917fe01b430b861b0252050202fc39f0ba22bdc23993a700d21da419d83a3005e004458f83b51aae017c2d7406d93fe002c35b89e700da01649aa807100ea2d1c0a08a0514160e5c29585ad139101b64ff86b708e6279c9c8808b00da27f405985e70982101c03c8a130a26284203ccd0113d501b6316818880d30e7c4ff83b7076a00cc0a78473274e1adc3218af7074600bc1c8800913ce0234429850300d20cec105876100da185c03c9391011602cc2f384c11056101c13e872d13fa434c5298d01142101e6038857d200901d60cd89ea80db11cc09480b3272201d401284e90afe4012034c39f076e053c57b83a308e600bc00483230ede1f346d48075025202cc9c8404d8ba23232017c02f1042) (ReplayFast.packedGroup 6 0x20ac5cc89eb13f627d462e89fd0e960be41c9805b0ca234fc05e8ba513ca212411d80cb008e022c58d82df0a36110c4798ce306a5016e2e8854d0b0a42b4164849c808300ec005801113e627ac4fa89ff0c3627fc12c800913d227ec62e89fd0a3e016a01dc5d1001227a400889f300160a3c16c856100361e5c41589ff17324bac01d90190e5a0be44f589fb13ea27b44fb8393068e2914030861b175e21ec2fc8871255205747f889bd02f6102c020859113c9016e3bc8678805f0024053401f801215342e8801f0d9a01cc035914d138a161c38181ad049e1354024401f8ba22bd4007c00b00122ffc3e8809922ee03ec42a854d0ba2355c130825b04123bcc4e28d9a801300bc4f8805b00be01ec4ff8075000600244f38287003e003c4fc89ef177a38e44f680110a45017e005805e80f718a402d407580b60d944f2405b80b627aa02fc05b13d600bc00f800f07463fda02dc075005e27c403d805b177a27b202dc07b003627fc005800f00be016c00889f30112252445889f481131b7c80c812313e901ee007805f0016257400f805f159a003c12c89f513fa016c2b0800f003e017c69a8009005e279c32789f113f60e1c03d89ff0c96150c47481231d96186c1f289bf136e265c25284a721a60a444c6824711ba442410e407b801e007c02f8d3500b600bc00489e713e20e1c4fd856100220dc44f989e50a860a1c1f2405f803e27e403a800b002227cc017800f00f6006c5de89ff00be2a0c80c8a9914ca048c040c9491161017e03d83bf00ea1e5c2f38743105a3574017800b044e2ef400780090a620c4c7f688510536017c06d8d9d09161b440e4836f1be501ee01789f1002227cc005807500f627fc4fb802f0c9e00244f389f50c36083c4fe8e570101021e2f187470a010206017801f13da271c3a380d680f720544fb4075803e27e44f7800313fe0dc4004802f0022002c007801f07820e4431b84eb0a76279c44b89f5000627fc1b88009005e003c4f3864f13e227944fd85bb050e1b044888cda80e316a4542406580d227d202fc07f01a61462017c84d005d016e00f89f88087006c05c403b9d0a026a017c04313d6017c005802f001e096401d89ff06e227d400889f3003e049402d85d10a9a4bac2c6800913ce20ac3a5846b13fa27e444b856113f627943bb828707ca15242a5845712e6262465486e5037e431202fc02f13ed00ee005802f13ea27dc007801f005e4bac02d8acd203226ac4cb801113e620dc00585d10a9a010c12c800913ce186c6c389bd12ea1b9420390ad0b0e08e402c807500be18b459389e500220a6c8a682e9036e00ea02fcacd2032162a02dc00b017227bc004801f001e0dc475489f30a7a00bc41b812513fa016c12c92eb13ce27e4277882f067e2be417c84c513ca0a1c44a881f13f627dc4398b19131a2e1c8c0877703860ad46c08ddb07d62b7202dc0430bae17642ee805e8087003c12c802f003e010c2e885d70bb23aa407a805b13fe4b6c340800314f62ae477b405b9d52003c1b584ee808700bc00f800f008600441b88e8506d6456c2978d8d001613bc69f8bb91ac6153437a823300b60ffc0328114808727fc00189ef0016010a02dc54d003e002414d8af7188a16cc22883f31209010e2a6802f003e00247e18e390dea1a240218af7188a113c2d94043a2563f0c6ab82631c720e8c1b2854d067a0cd477d804d247d00ee19e82a5212100be0178043000618a44ff402f8016016c01d802f109a017e75489f3003e003c00489e701720dc433989e5050e27bc29e89f5138e186468780d480b72d1401d802f00120c4c1b880b88077002c01d805b13fe01c43d88e14807700ec010805f00e31774017801b13fa003c2068ea9003e00244f389fb13f20dfc4f289f50d820a1c44c899510563adc455872d0eea168201dc02f1d52007c007800913ce017c1b88ba51b1a00ec4108539104a2b0438181ab0376019419f89eb13f627e44f286c1050e196a02fc02f0171016e0018043805e27ba01dc5dd005e398c01d86cf116500ee5d283711d522c0405a83730caa213a017c54d0ba200bc21481050b0e016402d88150076185c4ff882f0622010a02dc5d1005e15342148587138a1b3c78d911e805f1534731802e808f17442a68832808700244f3807513c900be2a6802f26aa17442c38af70e2e11ba017c5d10a9a007c5a385b30a1a0e34232401f805e010c3ba80470d96007c39c8009071a043c214805b0d9619fc0a685f503d1011e02380430eea003c80c884913fd011e0078043008e40644ff801b020e27f2023c0430eea00bc00f86cb071a1ce408786ff086210a41be823b039a48fc57c867f015e3492021c0470e72007c1c686cb005e010c2a68477036a15cc415405393b2298c540809305c2017a023c64b001627d40388047003627fc0298839137a252c39e801f0012279c237806880e3011c39e801f0bce20aa029c047003627fc0058422808f002c017801f0ac2003c00489e704b23ccc038801113e618a4317804713ea27c461689ed00a617042a189fd0a3e26644cf89a10bd223944a5896b10ee185c30e8819087e16642ca86670d3a212c4238241012a10f4220833f06ea0dcc4918283023a01ec4e789e50ba60a1c46b407b9dd204a417c819710ca2314448817f04e20e641e24071803e)))) (q (q (ReplayFast.packedGroup 6 0x444f9801b001227a44f789c713da009c4fe404180820a6418380070032006c46c874b0dda120c41340418036001c00c800b178e01042f84007800e1d1c46c80070046006404b8dad005d001e003802b803227e2003c019002227cc0038561000627fc00d802b060e0a640848045224e0104151402b802227cc003853d0046279c00c92eb001227a414788bd117e22644b8889b1332000c4ff801b04b208a400b812513f627f44fb918100d21ddc3fa86e5087a17646ba4007800e12b44f74007801227a44f3828f0be6006401192eb08d608a43b189eb13ee271c4fd8393005609644fe8acd0eee2c740ec815b07ca15242a5800708ae246c4b989890dca3e2c862402b80360182011c07d13de00ac1148bbf003201f40008083004600ac052804f01621d34000804f106e04944f9853d003600244f489e7051e08a4059865d0cc2198c90d828d072227e46d28909133227ac4e389fd02fa27dc1e3870f1d1a2ba2059c9f90a7a08a430c800913d2279c1478da512ae259c2fd85fd0d2e1a644fe83d7098e03e405986b9112a234458c841102323812059c99114a5020e01580a50ec5008e059801900fa00044f980230a7a08a430c802b1b96029400489e913ce0a3c0418a5514924a5c529408380160064015807d000200244f489f3014a279c147808f0046020c027408f93e611ec4ee408393ce00244f4853d0452186400d828f13f236944b380e513f9008e03e802b0452006400080a5009e006c00489e913ce0a3c4f9800b14ee292c4e98a7b14ba4f3c6628733016a3ec44498333067e0d0c1a2896712d2258c53a8529109225d44788ce311321dd46388e030106152c06481990dca023c011404f93fe013c0018cc4814b0294183807d0056002c4178e090be102d630b90a30d0102ce03e83330171029600c807d000200ac05c80a5016200040d280cc816300243a38316814b00ac03e80190172006c02040998016000c00489e914962ebc4e0896b0452274c0be92e10c9e1a6203ec0990bc62f1c00c80990056005c03e80870b3a08a400489ff002227cc5de861b014a26f4a4140a593ce0294114407d81321534058807d013202c400c83028163178c3a3854680fb00ac04c85e300fa425c6be84510aaa2d7203ec0990bc615346e9807d0016373c102859d0162004411c40b18012483c82f40998b3a02640158019001202c400783071fba0c0c0468089035208c2058c9ff002227cc00c89f913e2028e005864f13da026e114861b1cae27f204cc02b0ba22f1c04b402b861e3ba405c8333003218fa010ca771c0e332200cc0190042006c04c82588043008400c802b0e721b2c13d8ead013630647da402b8032006c4fe8021194a00ac0108019003608a40058ead1b96026400880a31aa213bc4f38391067e184460380b113da00444f9800913d2009c4ed86e913bd02c64e98fb114b901de03b899b00a10266822802080ef30b408387d2805700840508ead0a9a17445cc8bc700ee00aa010c02113e100d63aa80d90ea5006601089f1006a002c04c8739003202c43e5812b014502c601a801913fe000c0058097027627ba04cc8d91a4e025e008806193e627fc114876313ce002403089e8809f27fc001800b001227a49e78a36806b3ab44ff8003004218bc5374021812e02e42c68097001602c4970801b001227a4008853b04521abc02786df0e721b2c79c8153105617c423583830c1e279c010828f1af250841808535002e1d4430b8615087a00d42ca897d1a56087c4a583e912ce1a642678c370d9238aa027c01b13fa025c4f780b30e82013c00882290b1a025c00580b125c214ec357800911b2364a027c01113e608a430c87410b1a025c00580b125c2006c00489e90a761abc05488d909de279c19f828f0132013c4ef8c131cb902ce2c68097001602c4970801113e608a435789ef0c3201444b3893f257a35244fb40b18b1a234c00d89fd1da6025c00889f3045227bc057c9ed014f147c5f689f6812f004404b40a5929601a204bc0970143390412e40978452176c04b40998a86219c1f88a56812f163404c80971d2e279a04dc7390d96120c05e88270206425c16284291849025e2c6809701330a6430986490d9612d204bc9f3045240fc4a888f7001227a44f3876318e227aa018c73d0061023614c89a50cd640c2044cb5b077605e203dc00b13ea01d64fc89f1002227cc32f807500f61704222808913fa272400d87a113fd022600889f302fa0b042e085b480f7197c00489e914d6281c4e8801b0682170c0be89ff0c3632fa03ac01113e627b432f85430b82147c6b481fe80e70acc2c689f9003e016c4f3405f8076002c17c82b30d5a118c3a5857480b7016c0058463042a017c4fa406b80160024696405b8076016a02fc04713d6002c23189e5002227cc00489e905120d044f7853d0c32009202dcb9908de13c43a540478032002c3e5803b00830c1c5cc882f11b2134c08485a3132500ee01d801b13fe012c2e887968077006c4ff800313de27e45cc803b0b1a0c1c00f89e680772e642c6803b13ce007c4fc403b81ea20ec20389f7003627fc004940910e238244fd401f85b200ec4f88beb003d00ee4f889ed00760964005801113e6010423786f50e5a03a44fd89f513fa24f44ff4041807609642e8800b001227a414782d90082) (q (ReplayFast.packedGroup 6 0x27ac1c9889713e2193c4fb8543128e1ae4022891115da02544bf81d9096e2b1c8c74025804a012c4ff800d0042001c0198011001a00840078007001600240358a9d0401009605c8837004e049401289ea804f00340108333005d0036015800d004e1c1c00089f3005a001c00480212372003c1148c5d009627fc199806b0eea27f44f7853d0b4227ec7a989968057009c383802d0042003c00384d30e9604c4189402793f2003c01585dd13fa2dac016800f185a411400889f3001a00b400780070452002c0048709004d00ae003802113ca003400489e7045227a44f5839305d60104484400d93d600844f3800d005a1634383801e801b27e433d802b005a001c00480212372279c00789e906820bec02389f9185a27dc01e82b500b2003201ec229005a003c4738ce3208a09644fd87770fa500362a685d1005a00840038009031201342c38435001a13f425a402d807a18bc4fc800713ca00844f3803d0bb21534005800717320c4c454802d0322090c4f58229001e27f405b8dad08de225c00489e90726158400889f323720d044fb86b9008a022c5ca843d0ce2114483c818700b2065c15a88e711c22c6443c8899231e0c743e38e6a808b1ae41a0839311ea146c477817b11c62444739854b11ad00de01089e70452001c44b800913d20e4c8dc94090c362dbc4f2807910f6066c4de803702f627dc47286a90a92235a01ec9eb0bb220ac7568dad0e5a0096008804b13fe001c03587750042279c44b800913d246e400789fd13f227944f789f706fe1ae47aa8da512222bb420888fd133223bc4bf84010079008602780450ac20094000800313fe00840078007001600246d68e090e11013e028802580420ae40228561019e00444f9800713ca08a430c853d000e0acc00489e913d60a242b08dcb06820092022c021008a079c04f404593f20114235870700a101164f78007008a1c1c027800913fe502400780210ba208a400889f30c362dbc4de898100a218b45b0805713ee27f435c854d0e5e434c20389c50b0e0ffc02a8f71133a10f424740578042002c0e08469090a32aa028c021000e017c02d404f801e0084003800b0d5a005c0768072808b00840038045031e27b2022c0210ba21c1c007882b0e9620dc0108707024a15342e8800f000e002400889f30c5a3904704805716c20a0432e868910aa19448b383ff133a0bdc08b808b0b0e101c0228047801e27f2022c70725d6003c12c8007056600244f4822913d627944e389fb13ee05f43bb8dd512e225ec4c38b8702b2018c01a4021804227bc02289f913e2000c4ff8021008a00044f982290c32003c02389fd061600244f4853b00560a24003800b0d5e16ec2ff89eb06823e9c416894f00d61cb43ba804f0666299435c85eb112a25944398247189e3b5c0e18dfc809f00244f483c114d20e443608ff0808f0084022802b00164b8400489e9000227cc29d800704520acc4f78619008e1abc26889ea808b00844f78045009e003c4fe8229002227cc46980af13e1013e0228021001617c40078007045200244f4801113e618644fe8b6b13e2029c05d40458c9600841148d2f004227bc382802100164b842f9853b001227a4015800705660114023c28913aa2934033834116f101162f9853b13d608a435784d08083239445b403b80ba38aa018cf1f13fd008672080208057001c4f2402193d6001c4f2822913e21abc00382b3002e0084007800913d20a241a0801113e601ec2a1808713f2271c4fe89f702fa170c04886b90962226c69580c312d624242248efd079900863178e4100421ce40058009018208a4011872d001e001c00580090062065430b89f10d5e00aa018c00f04b200244f48007001627fc4fe92db0de5008e4f885c10089008600381c10b7e003c00480a9105616e401081dd12561f9c5b0921b00460a0430b802b801e0964114807713f9008e36584151ce10086007801113e6001c114800b001227a44ff89fd0c9e186c02889650033109c4f2400f803627fc00189ef001e1cf45de846f0061003e0218bbd001e17442f38007045201d44f5400f803627fc114801113e6186c0218bbd000e0024a048797007600640079019108226f420f86a88033001c11489eb1c8201d2003c229001600244f48019000e0c3c010801b1dd627fc011800300021a0453b8a5d14962ebc4f989bd129622c401d8a6e8043001c00c8021061e3cac92a4021803208a4011800113e634bc4f680070056329401180190002002c4fe8021045227cc2ff89f0804f09644ff92db0006376452e4023800e002c3224007800e0064114802713fe010401d8011008e008c0388a548047002c11480190046001c01389ff008200ec023800913d2279c00889f30c360264327801f08fe08645848948808f008c01389ff00823f7480c8019000e03d4114801113e6186c005803b178e16e404c8307011a02240d48c6d067e21044db88dd10de2594004935b00fe0e2c10d81970c9e27a45b8869910221a5c2a18c3710e2132c2fd85fd07ce38f2020c01913f2009c4ff801113e60064001800713de01040038019009e011c4f8404f804e27fc003858d014501162e189d0808327fc114801113e6186c005800913d2279c00f858d0d5e190472b81d0804f001c0118019045201044f3802f0b1a27e400f89eb1b96) (ReplayFast.packedGroup 6 0x1974616801d0622008412c84ef13de0cfc0178a1103ea2722010c007001e03c45d580190022001436987df20a206bc04e84390b9d0076003800f01e2426c5d5801900220054002800108d620bc2f8801d075a02742e7850d20c2001c00780f11756005484d8005000211ac41785f1003a0eb42e7850d250e0064008809d0722004c32e853b01fe00248dc89f313d227d4277833f270627bc30c889b11a2397420b8aa4803b001c42a8021030a3fb200cc007001e0c245d5801c802b010c002c64b002a003c00c86750c9e001c002873d11f200fc4f38bc90b72200c00489e90be60094505852b1392164c64740258032006c4ff800f000e1cf447c89e7100619d400a800913d2109c4a48064803300644fe40218cae0f7a00ec021000d006600e8018804323e41d480f110aa1c74042401d8bce17842dc8005000211ac6168015000e00244f489e513e227dc4fa864f138e147c00e80111c6a27cc12c89fb0a861ddc35d80c318d6265c4cf898912d605d401a401d801227a44ff8c0f1e390066005800513ee00544f889e5000227d4327851f0c9600042e0800913d2150c0188007001227a471a8e3916da27ec4e38b6713cd00560078bab000d0016000846b001e001c00287390bca11bc5b585b9220e0be447c89e7001246e4365814d03aa004400a89f313d203a44ff842700da014a00aca0b072e14ac4e482211915003e008800f13de27cc000846b000e002400c801b1c6a03a42d3825925d6279c8dc89fd002a007c3998dc8802b001c00c8e350b4e279c07492eb04520054000846b1c72008c34689f3001227a43588a850326277200cc9f3045227fc30d80150d1a193c000846b000e38e4011800913d20064013801d0042147c72b8024804f001c12688f880330054000846b13ce003400a89f3045227fc346864f000e38e4000846b001227a42a1821900322522012cf1d14150086000800913d2285c5448427010100764f982290c36000400489e914262a14556842712ca3f6200ac2290d1a17442c6800108d6001c71c8beb16da11bc48289e7093a1cb4326801f0c2e03a424d8797155627fc5568259240d003e00589f5000627fc00d89fd001e27cc30c8007000627fc00d800b0ac214f4000846b00121d2c47c882b01fa46e42f8808f17d6279497580d4801f000400189ff000e006c2b089f308d600240148c5d04b2169c8dc800f13e227e452889fa801f000c4ff8561000e00a44f9853d003600242d391b913ca0964000846b18ba4a9c28f85c70c32002c74280ad05fa271c5bd806718a603540dd8b7912821adc19f8ce3104e157442484fd027a1dd41f08b3f0ff220a413683dd0f5a0eac6228d570b6100064f6800113ce001c184882d16da1d042ec81488003009c003800b002a00843a08749004a003c6df8bc324aa27fc2dc80030c9e0002007c025000e002c00e8577002a00244f489f513e2193c4e389e5001e27ba00ec2d9003a15dc0034025800e15dc00a802700421d240038beb0e824bac2ec8bc3001600444f980b909de0cfc4f7853d13ca20244e34021848a2e4c015802d1eb6001c5b1800913d2002c00892e1004227fc00d882d004a13bc19f83cf10aa00bc5378a7513a638a4647402f93e232044e34025800e002c7ad8b63004227fc970802d015224740008617160600944f8402d9eb6001c5b1800b001227a450583971412283c07e85bb1392323c35b8593085a5272013c007001600444f98015001227a436f82cd0e8e36b447c8b6325c23d6c4f3802113fe4a9c058861713de00ac0138a0b139228546478cb30d921b1c4a48b7311fe4af42b5806f007500ae005864e804f27c4005800716c63d6c47c89e7004227fc9538617063627bc012cc1b138d0086970800913d2000c3278a6f13a628243788c8a8003000429d800913d229bc4e98529191d005600a89ed13e22ef44fe85e3000e2db44f38bbd002227cc5e1800923720e34317882f05f22fac4fc92eb04b21534415872d13d227dc4fd87770042101c23e91931eaa16cc4b8854b0a92022c5aa898715ae0b7c984827f073a2c5a010c5e3000e2f0c1c68e390c5e2fac2a689c50b0e0ffc8a280490229005e2e88bc3000d00561148007002a27b42f18b6c802b005471c8006802b1a342c6800713da178c00a80111c6a20bc31782f9002e0e441e0401793e6279c00489e9051e04cc4e340158bc6001c5de801713ce00244f4828f0b1a27fc3178087002227cc5e185430c3626c44de894b113620642e986b913b9003e0498c811f76019c31183490696005405f400d803e2a12003c00d0042001c013803313d6001c4f2800f000e003400489e90042002c00889fd0452279c44b839313e646e41a080251d320f144f8864f13ee09cc1388543005627fc447861b16ae4aa47d986bf06d100ae00889f3001a27c42a1802113ee001c005864f004e00248dc800f13d22a7414089fb0c2e1aec7f84025804e00244f4800f000e003401089fd004a08a4483890d084e25ac4ff8a9d0c5e27c414086af08f1009e4fc800f000e003400489e90042002c00889fd13e600942b089e704521c1c01389ff13ca27c4327861b13d6150c1178e57006e02ac4f640278042279c383800913d200444f9800f000e003400580250ac246e41148027005e35e473c85cf067e051c0d789e50f82))) (q (ReplayFast.packedGroup 3 0x544000801113e6002c4ff864f0135002e0028007054e2d8a004c01113e6001c002913f0016150c00489f68017001c001800108d6001441a880f02a22d8c12689e7061a31840064009800e00141868c6113f2001c001800108d6001441a880f02a22d8c12689e7178616e4327830d18c200244f481d3003d000e0218007000a02e41bd80110006002c1b34003800602e40038005061a3392001c007000a0c344f7800313fe006c5b1837b001e00e437b8384801f002c000846b000e00144f7800313fe2f0c2f8801b17d6130a002c00b000a02e4004801913ce003c003801113e60054002800108d627a45d580f10026) (q (ReplayFast.packedGroup 2 0x71c12a400d80260014001800b0142003c000846b0452008c0048259002227cc0068c2d002a27fc96d861b0bd900560028003000e05440af83848027001400580070e722d8a005c00b13f1003e0038005101e000a006c003000e0014407802a8017002c0028003002e27c2005c58d0e0e002400380050006) (ReplayFast.packedGroup 0 0xe0004235800500060024005800d29ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h20 h58 h59 h60 h61 h63 h64 h84 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1028 u5 5),Z4048,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1684 65),Z2303⟩,⟨⟨(R Z468 u66 66),Z3372,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R (R Z1214 u72 72) u84 84),Z4124,(R (R Z1214 u72 72) u84 84),(R (R Z1214 u72 72) u84 84)⟩,Z1831,(R u127 Z2420 127)⟩,⟨⟨Z609,Z3602,Z609,Z609⟩,Z1387,(R u71 Z1991 71),(R Z2591 u122 122)⟩,⟨⟨Z768,Z3787,Z768,Z768⟩,Z1525,Z2161,Z2759⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2942 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),Z4066,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,Z2335⟩,⟨⟨Z507,Z3415,Z507,Z507⟩,⟨(R u121 Z1255 121),Z4145,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1854,Z2462⟩,⟨⟨(R u6 Z641 6),Z3651,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1455,(R Z2034 u8 8),Z2639⟩,⟨⟨(R u1 Z804 1),Z3832,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1562,Z2197,Z2786⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z3183 u58 58) u61 61),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z4084,Z1105,Z1105⟩,Z1751,Z2363⟩,⟨⟨Z552,Z3467,Z552,Z552⟩,Z1298,(R Z1901 u69 69),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z677 70),Z3712,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1482,(R u57 Z2074 57),(R u124 Z2681 124)⟩,⟨⟨Z863,Z3878,Z863,Z863⟩,Z1595,Z2228,Z2806⟩⟩,⟨⟨⟨Z431,Z3319,Z431,Z431⟩,⟨(R u71 Z1150 71),Z4104,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1789,Z2384⟩,⟨⟨Z576,Z3563,Z576,Z576⟩,(R Z1346 u59 59),(R u70 Z1947 70),Z2547⟩,⟨⟨(R u71 Z721 71),Z3757,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1502,Z2117,Z2733⟩,⟨⟨Z935,Z4028,Z935,Z935⟩,(R Z1639 u128 128),(R u124 Z2261 124),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2892,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,Z1695,Z2315⟩,⟨⟨(R Z473 u66 66),Z3378,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u57 Z1223 57),Z4128,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1837,(R u127 Z2427 127)⟩,⟨⟨Z616,Z3616,Z616,Z616⟩,(R u124 Z1408 124),(R u71 Z1999 71),Z2597⟩,⟨⟨Z778,Z3803,Z778,Z778⟩,Z1530,(R Z2168 u122 122),Z2765⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u124 Z3098 124),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1076 6),Z4070,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,Z2343⟩,⟨⟨Z516,Z3425,Z516,Z516⟩,⟨(R u121 Z1261 121),Z4151,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1874 u5 5),Z2472⟩,⟨⟨(R u6 Z650 6),Z3656,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1460,Z2045,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3839,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u127 Z1567 127),Z2207,Z2791⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1120 7),Z4090,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2368⟩,⟨⟨Z557,Z3486,Z557,Z557⟩,Z1307,(R u6 Z1912 6),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z688 7),Z3718,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,(R u57 Z2081 57),(R u124 Z2690 124)⟩,⟨⟨Z880,Z4016,Z880,Z880⟩,(R Z1611 u64 64),Z2236,Z2813⟩⟩,⟨⟨⟨Z440,Z3325,Z440,Z440⟩,⟨(R u71 Z1156 71),Z4108,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1798 u67 67),Z2393⟩,⟨⟨Z580,Z3569,Z580,Z580⟩,Z1353,Z1952,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3761,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1510,(R Z2138 u58 58),Z2745⟩,⟨⟨(R (R Z945 u67 67) u84 84),(R (R Z4034 u20 20) u84 84),(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,(R u1 Z1650 1),(R u124 Z2266 124),(R u127 Z2850 127)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z2907 u128 128),Z141,Z141⟩,⟨Z1045,Z4056,Z1045,Z1045⟩,Z1701,(R Z2326 u125 125)⟩,⟨⟨Z481,Z3385,Z481,Z481⟩,⟨(R u57 Z1231 57),Z4134,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1844,Z2440⟩,⟨⟨Z625,Z3620,Z625,Z625⟩,(R u124 Z1420 124),(R u71 Z2004 71),(R Z2618 u59 59)⟩,⟨⟨(R Z789 u72 72),Z3823,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1534,Z2181,Z2770⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4075,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,Z2353⟩,⟨⟨(R Z524 u67 67),Z3437,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1277,Z4158,Z1277,Z1277⟩,Z1883,(R Z2485 u128 128)⟩,⟨⟨(R u70 Z661 70),Z3665,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,(R Z2059 u72 72),Z2650⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1572,(R Z2219 u123 123),Z2796⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u127 Z3257 127),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1129 7),Z4094,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,Z2374⟩,⟨⟨Z563,Z3505,Z563,Z563⟩,(R Z1318 u122 122),(R u6 Z1924 6),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z701 7),Z3724,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,(R u121 Z2098 121),Z2706⟩,⟨⟨(R (R Z895 u66 66) u84 84),Z4020,(R (R Z895 u66 66) u84 84),(R (R Z895 u66 66) u84 84)⟩,Z1618,(R u124 Z2252 124),(R u127 Z2834 127)⟩⟩,⟨⟨⟨Z451,Z3333,Z451,Z451⟩,⟨Z1172,Z4114,Z1172,Z1172⟩,Z1802,(R u127 Z2411 127)⟩,⟨⟨Z587,Z3575,Z587,Z587⟩,(R Z1371 u123 123),(R u7 Z1967 7),Z2571⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,Z1514,(R Z2143 u58 58),(R Z2751 u125 125)⟩,⟨⟨Z1004,(R (R Z4038 u20 20) u84 84),Z1004,Z1004⟩,Z1661,Z2271,Z2863⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u57 Z2926 57),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R Z1054 u69 69),Z4061,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1710,Z2330⟩,⟨⟨(R Z495 u3 3),Z3408,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u121 Z1246 121),Z4140,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1849,(R Z2458 u64 64)⟩,⟨⟨(R Z632 u69 69),Z3635,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1434,Z2019,Z2623⟩,⟨⟨(R u1 Z795 1),Z3828,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1539,(R Z2193 u59 59),Z2782⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z4080,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1744 u66 66),Z2359⟩,⟨⟨Z528,Z3445,Z528,Z528⟩,(R Z1294 u58 58),Z1890,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z670 70),Z3696,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2064,(R u124 Z2675 124)⟩,⟨⟨Z840,Z3874,Z840,Z840⟩,(R u127 Z1578 127),Z2223,Z2802⟩⟩,⟨⟨⟨Z421,(R (R u127 (R Z3262 u123 123) 127) u128 128),Z421,Z421⟩,⟨(R u71 Z1142 71),Z4098,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1780,Z2379⟩,⟨⟨Z569,Z3522,Z569,Z569⟩,Z1322,(R u70 Z1940 70),(R u121 Z2531 121)⟩,⟨⟨Z709,Z3739,Z709,Z709⟩,Z1496,(R u121 Z2106 121),(R Z2724 u61 61)⟩,⟨⟨Z913,Z4024,Z913,Z913⟩,(R Z1635 u128 128),(R u124 Z2257 124),Z2839⟩⟩,⟨⟨⟨Z459,Z3341,Z459,Z459⟩,⟨Z1198,Z4118,Z1198,Z1198⟩,Z1824,Z2415⟩,⟨⟨Z596,Z3589,Z596,Z596⟩,Z1375,(R u7 Z1976 7),Z2583⟩,⟨⟨Z752,Z3782,Z752,Z752⟩,Z1519,Z2152,Z2755⟩,⟨⟨Z1019,(R (R Z4042 u20 20) u84 84),Z1019,Z1019⟩,(R u65 Z1676 65),Z2289,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2888,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z4049,Z1032,Z1032⟩,(R u65 Z1685 65),Z2304⟩,⟨⟨(R Z469 u66 66),Z3373,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R (R Z1215 u72 72) u84 84),Z4125,(R (R Z1215 u72 72) u84 84),(R (R Z1215 u72 72) u84 84)⟩,Z1833,(R u127 Z2422 127)⟩,⟨⟨Z610,Z3613,Z610,Z610⟩,Z1402,(R u71 Z1993 71),(R Z2592 u122 122)⟩,⟨⟨Z769,Z3789,Z769,Z769⟩,Z1526,(R Z2164 u122 122),Z2760⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2943 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4067,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2340⟩,⟨⟨Z510,Z3417,Z510,Z510⟩,⟨(R u121 Z1257 121),Z4147,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1860,Z2463⟩,⟨⟨(R u6 Z644 6),Z3652,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1456,(R Z2035 u8 8),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z806 1),Z3833,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u127 Z1564 127),Z2200,Z2787⟩⟩,⟨⟨⟨Z391,(R (R Z3184 u58 58) u64 64),Z391,Z391⟩,⟨Z1110,Z4085,Z1110,Z1110⟩,Z1752,Z2365⟩,⟨⟨Z553,Z3469,Z553,Z553⟩,Z1300,(R Z1902 u69 69),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z679 70),Z3713,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1483,(R u57 Z2076 57),(R u124 Z2684 124)⟩,⟨⟨(R (R Z868 u2 2) u20 20),Z3879,(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,Z1604,Z2230,Z2807⟩⟩,⟨⟨⟨Z433,Z3320,Z433,Z433⟩,⟨(R u71 Z1152 71),Z4105,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1794 u67 67),Z2386⟩,⟨⟨Z577,Z3564,Z577,Z577⟩,(R Z1348 u59 59),(R u70 Z1949 70),Z2548⟩,⟨⟨(R u71 Z723 71),Z3758,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1505,Z2119,Z2738⟩,⟨⟨Z937,Z4030,Z937,Z937⟩,Z1640,(R u124 Z2263 124),(R u127 Z2846 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2897,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,Z4053,Z1039,Z1039⟩,Z1696,Z2317⟩,⟨⟨Z474,Z3380,Z474,Z474⟩,⟨(R u57 Z1225 57),Z4130,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1839,Z2430⟩,⟨⟨Z618,Z3617,Z618,Z618⟩,(R u124 Z1411 124),(R u71 Z2000 71),Z2606⟩,⟨⟨Z781,Z3805,Z781,Z781⟩,Z1531,(R Z2169 u122 122),Z2766⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1077 6),Z4071,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1730,Z2345⟩,⟨⟨Z519,Z3427,Z519,Z519⟩,⟨Z1263,Z4153,Z1263,Z1263⟩,(R Z1875 u5 5),Z2474⟩,⟨⟨(R u6 Z651 6),Z3658,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2048,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3840,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u127 Z1569 127),Z2209,Z2792⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1122 7),Z4091,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1768 u3 3),Z2369⟩,⟨⟨Z559,Z3488,Z559,Z559⟩,Z1309,(R u6 Z1918 6),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z691 7),Z3719,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,(R u57 Z2083 57),(R Z2696 u84 84)⟩,⟨⟨Z889,Z4017,Z889,Z889⟩,(R Z1612 u64 64),Z2238,Z2818⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3327,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1158,Z4109,Z1158,Z1158⟩,Z1799,Z2395⟩,⟨⟨Z583,Z3570,Z583,Z583⟩,Z1354,Z1958,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3762,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1511,(R Z2140 u58 58),(R Z2747 u125 125)⟩,⟨⟨(R (R Z947 u67 67) u84 84),(R (R Z4035 u20 20) u84 84),(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,(R u1 Z1653 1),Z2267,Z2855⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R Z2909 u128 128),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1048,Z4057,Z1048,Z1048⟩,Z1704,(R Z2327 u125 125)⟩,⟨⟨Z484,Z3386,Z484,Z484⟩,⟨(R u57 Z1232 57),Z4135,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1846,Z2444⟩,⟨⟨(R Z627 u69 69),Z3627,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1422 u84 84),Z2005,(R Z2619 u59 59)⟩,⟨⟨(R Z790 u72 72),Z3825,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1535,Z2183,Z2776⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1093 70),Z4077,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1741 u66 66),Z2356⟩,⟨⟨(R Z525 u67 67),Z3439,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R Z1291 u58 58),Z4160,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,(R Z2486 u128 128)⟩,⟨⟨(R u70 Z664 70),Z3666,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1471,(R Z2060 u72 72),Z2653⟩,⟨⟨(R u65 Z832 65),Z3866,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u127 Z1573 127),(R Z2220 u123 123),Z2797⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),Z4095,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1775,Z2376⟩,⟨⟨Z565,Z3517,Z565,Z565⟩,(R Z1319 u122 122),(R u6 Z1925 6),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z703 7),Z3733,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1492,(R u121 Z2100 121),(R Z2721 u61 61)⟩,⟨⟨(R (R Z897 u66 66) u84 84),Z4021,(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,Z1619,Z2253,Z2835⟩⟩,⟨⟨⟨Z453,Z3335,Z453,Z453⟩,⟨Z1178,Z4115,Z1178,Z1178⟩,Z1803,Z2412⟩,⟨⟨Z590,Z3577,Z590,Z590⟩,(R Z1372 u123 123),(R u7 Z1971 7),Z2573⟩,⟨⟨Z745,Z3776,Z745,Z745⟩,Z1516,Z2145,(R Z2752 u125 125)⟩,⟨⟨Z1008,(R (R Z4039 u20 20) u84 84),Z1008,Z1008⟩,(R u65 Z1670 65),Z2276,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R u57 Z2927 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1057,Z4063,Z1057,Z1057⟩,(R Z1715 u2 2),Z2332⟩,⟨⟨(R Z496 u3 3),Z3410,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u121 Z1249 121),Z4141,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1850,(R Z2459 u64 64)⟩,⟨⟨Z633,Z3641,Z633,Z633⟩,(R Z1450 u61 61),Z2023,Z2626⟩,⟨⟨(R u1 Z798 1),Z3829,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1540,(R Z2194 u59 59),Z2783⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z4081,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1745 u66 66),Z2360⟩,⟨⟨Z529,Z3446,Z529,Z529⟩,(R Z1295 u58 58),Z1892,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z673 70),Z3707,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),(R u57 Z2067 57),Z2676⟩,⟨⟨Z845,Z3875,Z845,Z845⟩,(R u127 Z1579 127),Z2224,Z2803⟩⟩,⟨⟨⟨Z424,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z424,Z424⟩,⟨(R u71 Z1144 71),Z4100,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1783,Z2381⟩,⟨⟨Z570,Z3524,Z570,Z570⟩,Z1336,(R u70 Z1941 70),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z714 71),Z3749,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1497,(R u121 Z2107 121),Z2727⟩,⟨⟨Z916,Z4025,Z916,Z916⟩,(R Z1636 u128 128),Z2258,(R u127 Z2840 127)⟩⟩,⟨⟨⟨Z460,Z3351,Z460,Z460⟩,⟨Z1204,Z4119,Z1204,Z1204⟩,Z1827,(R u127 Z2416 127)⟩,⟨⟨Z599,Z3591,Z599,Z599⟩,Z1376,(R u7 Z1977 7),Z2586⟩,⟨⟨Z755,Z3783,Z755,Z755⟩,Z1520,Z2154,Z2756⟩,⟨⟨Z1022,(R (R Z4043 u20 20) u84 84),Z1022,Z1022⟩,(R u65 Z1679 65),(R Z2297 u61 61),(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2889,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1034,Z4050,Z1034,Z1034⟩,Z1687,Z2306⟩,⟨⟨(R Z471 u66 66),Z3375,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨Z1216,Z4126,Z1216,Z1216⟩,Z1835,(R u127 Z2424 127)⟩,⟨⟨Z612,Z3614,Z612,Z612⟩,Z1404,(R u71 Z1994 71),(R Z2593 u122 122)⟩,⟨⟨Z771,Z3791,Z771,Z771⟩,Z1528,(R Z2166 u122 122),Z2762⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z2944 121),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1073 6),Z4068,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,Z2341⟩,⟨⟨Z512,Z3420,Z512,Z512⟩,⟨(R u121 Z1258 121),Z4148,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1866,Z2466⟩,⟨⟨(R u6 Z647 6),Z3653,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,Z2042,(R Z2642 u123 123)⟩,⟨⟨(R u1 Z809 1),Z3835,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1565,Z2201,Z2788⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3204,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4086,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2366⟩,⟨⟨Z554,Z3471,Z554,Z554⟩,Z1303,Z1905,(R u57 Z2503 57)⟩,⟨⟨Z682,Z3715,Z682,Z682⟩,Z1484,(R u57 Z2078 57),Z2685⟩,⟨⟨Z876,Z3881,Z876,Z876⟩,(R Z1609 u64 64),Z2232,Z2810⟩⟩,⟨⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R u71 Z1153 71),Z4106,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1795 u67 67),Z2387⟩,⟨⟨Z578,Z3566,Z578,Z578⟩,Z1349,(R u70 Z1950 70),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3759,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1508,Z2126,Z2739⟩,⟨⟨Z939,(R (R Z4032 u20 20) u84 84),Z939,Z939⟩,(R u1 Z1644 1),Z2264,(R u127 Z2847 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2898,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z4054,Z1041,Z1041⟩,Z1698,(R Z2323 u125 125)⟩,⟨⟨Z478,Z3382,Z478,Z478⟩,⟨(R u57 Z1226 57),Z4132,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1841,Z2435⟩,⟨⟨Z619,Z3618,Z619,Z619⟩,(R u124 Z1414 124),(R u71 Z2002 71),(R Z2615 u59 59)⟩,⟨⟨(R Z786 u72 72),Z3806,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1532,Z2170,Z2767⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4072,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,Z2346⟩,⟨⟨(R Z521 u67 67),Z3432,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1269,Z4154,Z1269,Z1269⟩,Z1880,(R Z2482 u128 128)⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1465,Z2049,Z2647⟩,⟨⟨(R u65 Z826 65),Z3841,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u127 Z1570 127),Z2214,Z2793⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z3208 u125 125) u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4092,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1769 u3 3),Z2371⟩,⟨⟨Z560,Z3491,Z560,Z560⟩,Z1312,(R u6 Z1920 6),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z695 7),Z3721,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1488,(R u121 Z2093 121),Z2700⟩,⟨⟨(R (R Z892 u66 66) u84 84),Z4018,(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,(R Z1613 u64 64),Z2241,(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3328,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1163,Z4111,Z1163,Z1163⟩,Z1800,(R Z2406 u63 63)⟩,⟨⟨Z584,Z3572,Z584,Z584⟩,Z1365,(R u7 Z1962 7),Z2568⟩,⟨⟨(R u71 Z732 71),Z3763,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,(R Z2141 u58 58),(R Z2748 u125 125)⟩,⟨⟨(R (R Z948 u67 67) u84 84),(R (R Z4036 u20 20) u84 84),(R (R Z948 u67 67) u84 84),(R (R Z948 u67 67) u84 84)⟩,(R u1 Z1656 1),(R u124 Z2268 124),Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R Z2910 u128 128),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1705,(R Z2328 u125 125)⟩,⟨⟨Z490,Z3388,Z490,Z490⟩,⟨(R u57 Z1234 57),Z4136,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1847,Z2453⟩,⟨⟨(R Z628 u69 69),Z3632,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2011,(R Z2620 u59 59)⟩,⟨⟨(R Z791 u72 72),Z3826,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1536,(R Z2191 u59 59),Z2780⟩⟩,⟨⟨⟨Z368,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z368,Z368⟩,⟨(R u70 Z1095 70),Z4078,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1742 u66 66),Z2357⟩,⟨⟨(R Z526 u67 67),Z3441,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R Z1292 u58 58),Z4163,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,(R Z2487 u128 128)⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),(R Z2061 u72 72),Z2659⟩,⟨⟨(R u65 Z835 65),Z3868,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u127 Z1575 127),(R Z2221 u123 123),Z2800⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1132,Z4096,Z1132,Z1132⟩,Z1777,Z2377⟩,⟨⟨Z566,Z3519,Z566,Z566⟩,(R Z1320 u122 122),(R u70 Z1935 70),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z704 7),Z3735,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1493,(R u121 Z2102 121),(R Z2722 u61 61)⟩,⟨⟨Z898,Z4022,Z898,Z898⟩,Z1624,Z2254,(R u127 Z2837 127)⟩⟩,⟨⟨⟨Z454,Z3337,Z454,Z454⟩,⟨(R (R Z1184 u8 8) u20 20),Z4116,(R (R Z1184 u8 8) u20 20),(R (R Z1184 u8 8) u20 20)⟩,Z1820,Z2413⟩,⟨⟨Z592,Z3578,Z592,Z592⟩,(R Z1373 u123 123),(R u7 Z1973 7),Z2579⟩,⟨⟨Z746,Z3778,Z746,Z746⟩,Z1517,Z2148,Z2753⟩,⟨⟨Z1013,(R (R Z4040 u20 20) u84 84),Z1013,Z1013⟩,(R u65 Z1673 65),Z2278,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z2928 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1060 6),Z4064,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1716 u2 2),Z2333⟩,⟨⟨Z504,Z3412,Z504,Z504⟩,⟨(R u121 Z1251 121),Z4142,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1851,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3642,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),Z2025,Z2627⟩,⟨⟨(R u1 Z800 1),Z3830,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1546,(R Z2195 u59 59),Z2784⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),Z4082,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,Z2361⟩,⟨⟨Z550,Z3456,Z550,Z550⟩,Z1296,Z1895,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z674 70),Z3708,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),(R u57 Z2070 57),(R u124 Z2678 124)⟩,⟨⟨Z852,Z3876,Z852,Z852⟩,Z1581,Z2225,Z2804⟩⟩,⟨⟨⟨Z425,Z3317,Z425,Z425⟩,⟨(R u71 Z1146 71),Z4102,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,Z2382⟩,⟨⟨Z574,Z3540,Z574,Z574⟩,(R Z1344 u59 59),(R u70 Z1944 70),Z2537⟩,⟨⟨(R u71 Z717 71),Z3752,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,(R u121 Z2109 121),Z2729⟩,⟨⟨(R (R Z919 u3 3) u20 20),Z4026,(R (R Z919 u3 3) u20 20),(R (R Z919 u3 3) u20 20)⟩,(R Z1637 u128 128),(R u124 Z2259 124),(R u127 Z2841 127)⟩⟩,⟨⟨⟨Z463,Z3352,Z463,Z463⟩,⟨(R (R Z1210 u72 72) u84 84),Z4121,(R (R Z1210 u72 72) u84 84),(R (R Z1210 u72 72) u84 84)⟩,Z1828,(R u127 Z2418 127)⟩,⟨⟨(R Z601 u5 5),Z3593,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1378,(R u7 Z1978 7),(R Z2588 u122 122)⟩,⟨⟨Z758,Z3784,Z758,Z758⟩,Z1522,Z2156,Z2757⟩,⟨⟨(R Z1025 u5 5),(R (R Z4044 u20 20) u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1681 65),(R Z2299 u61 61),(R Z2884 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2891,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1035,Z4051,Z1035,Z1035⟩,Z1693,Z2309⟩,⟨⟨(R Z472 u66 66),Z3376,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u57 Z1220 57),Z4127,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1836,(R u127 Z2425 127)⟩,⟨⟨Z613,Z3615,Z613,Z613⟩,(R u124 Z1405 124),(R u71 Z1997 71),Z2594⟩,⟨⟨Z772,Z3801,Z772,Z772⟩,Z1529,(R Z2167 u122 122),Z2764⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),Z4069,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,Z2342⟩,⟨⟨Z513,Z3424,Z513,Z513⟩,⟨(R u121 Z1260 121),Z4149,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1869,Z2468⟩,⟨⟨(R u6 Z648 6),Z3654,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1459,Z2043,(R Z2644 u123 123)⟩,⟨⟨Z814,Z3837,Z814,Z814⟩,Z1566,Z2203,Z2790⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,Z2367⟩,⟨⟨Z556,Z3472,Z556,Z556⟩,Z1306,(R u6 Z1909 6),(R u57 Z2505 57)⟩,⟨⟨Z686,Z3716,Z686,Z686⟩,Z1485,(R u57 Z2080 57),(R u124 Z2687 124)⟩,⟨⟨Z878,(R (R Z4015 u20 20) u84 84),Z878,Z878⟩,(R Z1610 u64 64),Z2234,Z2812⟩⟩,⟨⟨⟨Z437,Z3323,Z437,Z437⟩,⟨(R u71 Z1155 71),Z4107,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1797 u67 67),Z2389⟩,⟨⟨Z579,Z3568,Z579,Z579⟩,Z1351,(R u70 Z1951 70),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3760,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,Z2135,Z2742⟩,⟨⟨Z942,(R (R Z4033 u20 20) u84 84),Z942,Z942⟩,(R u1 Z1647 1),(R u124 Z2265 124),(R u127 Z2849 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2906 u128 128),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1043,Z4055,Z1043,Z1043⟩,Z1699,(R Z2325 u125 125)⟩,⟨⟨Z480,Z3384,Z480,Z480⟩,⟨(R u57 Z1229 57),Z4133,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1842,Z2437⟩,⟨⟨Z622,Z3619,Z622,Z622⟩,(R u124 Z1417 124),(R u71 Z2003 71),(R Z2616 u59 59)⟩,⟨⟨(R Z787 u72 72),Z3817,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1533,Z2172,Z2768⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4073,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,Z2348⟩,⟨⟨(R Z522 u67 67),Z3434,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1275,Z4156,Z1275,Z1275⟩,Z1881,(R Z2484 u128 128)⟩,⟨⟨Z656,Z3663,Z656,Z656⟩,Z1466,Z2054,Z2648⟩,⟨⟨(R u65 Z828 65),Z3854,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1571,(R Z2217 u123 123),Z2794⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z3209 u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1127 7),Z4093,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,Z2372⟩,⟨⟨Z561,Z3498,Z561,Z561⟩,(R Z1317 u122 122),(R u6 Z1923 6),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z697 7),Z3722,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,(R u121 Z2096 121),Z2704⟩,⟨⟨(R (R Z894 u66 66) u84 84),Z4019,(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,Z1614,Z2251,Z2833⟩⟩,⟨⟨⟨Z450,Z3331,Z450,Z450⟩,⟨Z1167,Z4113,Z1167,Z1167⟩,Z1801,Z2409⟩,⟨⟨Z586,Z3574,Z586,Z586⟩,(R Z1370 u123 123),(R u7 Z1965 7),Z2570⟩,⟨⟨Z735,Z3764,Z735,Z735⟩,Z1513,(R Z2142 u58 58),(R Z2750 u125 125)⟩,⟨⟨(R (R Z949 u67 67) u84 84),(R (R Z4037 u20 20) u84 84),(R (R Z949 u67 67) u84 84),(R (R Z949 u67 67) u84 84)⟩,(R u1 Z1659 1),(R u124 Z2269 124),Z2862⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R Z2911 u128 128),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R Z1053 u69 69),Z4059,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1707,Z2329⟩,⟨⟨Z493,Z3390,Z493,Z493⟩,⟨(R u57 Z1235 57),Z4138,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1848,(R Z2456 u64 64)⟩,⟨⟨(R Z631 u69 69),Z3633,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1433,Z2017,Z2621⟩,⟨⟨Z792,Z3827,Z792,Z792⟩,Z1537,Z2192,Z2781⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3158,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z4079,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1743 u66 66),Z2358⟩,⟨⟨Z527,Z3443,Z527,Z527⟩,(R Z1293 u58 58),Z1889,Z2488⟩,⟨⟨(R u70 Z668 70),Z3689,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),(R Z2062 u72 72),Z2674⟩,⟨⟨(R u65 Z837 65),Z3873,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u127 Z1576 127),(R Z2222 u123 123),Z2801⟩⟩,⟨⟨⟨Z417,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z417,Z417⟩,⟨(R u71 Z1139 71),Z4097,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1778,Z2378⟩,⟨⟨Z567,Z3521,Z567,Z567⟩,(R Z1321 u122 122),(R u70 Z1938 70),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z706 7),Z3737,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1494,(R u121 Z2104 121),Z2723⟩,⟨⟨Z911,Z4023,Z911,Z911⟩,Z1625,(R u124 Z2255 124),Z2838⟩⟩,⟨⟨⟨Z457,Z3339,Z457,Z457⟩,⟨Z1191,Z4117,Z1191,Z1191⟩,Z1823,(R u127 Z2414 127)⟩,⟨⟨Z593,Z3579,Z593,Z593⟩,(R Z1374 u123 123),(R u7 Z1974 7),Z2580⟩,⟨⟨Z749,Z3780,Z749,Z749⟩,Z1518,Z2150,Z2754⟩,⟨⟨Z1015,(R (R Z4041 u20 20) u84 84),Z1015,Z1015⟩,(R u65 Z1675 65),Z2285,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4065,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1720,Z2334⟩,⟨⟨Z506,Z3413,Z506,Z506⟩,⟨(R u121 Z1252 121),Z4143,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1852,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3644,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1453 u61 61),Z2028,Z2632⟩,⟨⟨(R u1 Z802 1),Z3831,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1561,(R Z2196 u59 59),Z2785⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z3182 u61 61) u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z4083,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1748,Z2362⟩,⟨⟨Z551,Z3462,Z551,Z551⟩,Z1297,(R Z1900 u69 69),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z676 70),Z3710,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R u57 Z2072 57),Z2679⟩,⟨⟨Z854,Z3877,Z854,Z854⟩,Z1587,Z2227,Z2805⟩⟩,⟨⟨⟨Z428,Z3318,Z428,Z428⟩,⟨(R u71 Z1148 71),Z4103,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1786,Z2383⟩,⟨⟨Z575,Z3546,Z575,Z575⟩,(R Z1345 u59 59),(R u70 Z1946 70),Z2541⟩,⟨⟨(R u71 Z720 71),Z3756,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,Z2112,Z2730⟩,⟨⟨(R (R Z921 u3 3) u20 20),Z4027,(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,(R Z1638 u128 128),Z2260,(R u127 Z2843 127)⟩⟩,⟨⟨⟨Z466,Z3353,Z466,Z466⟩,⟨(R (R Z1212 u72 72) u84 84),Z4123,(R (R Z1212 u72 72) u84 84),(R (R Z1212 u72 72) u84 84)⟩,Z1830,Z2419⟩,⟨⟨(R Z602 u5 5),Z3596,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1381,(R u71 Z1988 71),(R Z2589 u122 122)⟩,⟨⟨(R Z760 u8 8),Z3786,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1523,Z2158,Z2758⟩,⟨⟨(R Z1027 u5 5),(R (R Z4046 u20 20) u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1682 65),(R Z2301 u61 61),(R Z2885 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
