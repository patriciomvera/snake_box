import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (lf 12685025453) (lf 14027432133) (lf 1630362445313294378)) (node (node (lf 10604437650) (lf 126454038577176) (lf 10604437650) (lf 10604437650)) (lf 1387141674136010772) (lf 118761551593620) (lf 141303419363537)) (node (node (lf 4228112411) (lf 2031736) (lf 4228112411) (lf 4228112411)) (lf 139100906021045) (lf 139103053717709) (lf 141304358772929)) (node (lf 99517413531813) (lf 13624713411) (lf 57731139018789) (lf 3408169))) (node (node (node (lf 1679533) (lf 3391851) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 7449862223) (lf 139104396091621)) (node (node (lf 7969714099905612644488) (lf 138549740404776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703129) (lf 15101272217) (lf 25233924184)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 8523358271) (lf 12913153249393756454942) (lf 3195139)) (node (lf 127005338443943) (lf 125908377247941) (lf 13208364209916567371846) (lf 3506485))) (node (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 132505178595533) (lf 62129856897071)) (node (node (lf 102815008776339) (lf 1523770) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399019) (lf 14967087323) (lf 68726792364093)) (node (lf 123708011454617) (lf 1144019871287689390) (lf 53332689952801) (lf 3195149)) (node (lf 101716705222821) (lf 14564237449) (lf 66528037642341) (lf 3473729))) (node (node (node (lf 99516339626131) (lf 3359103) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 51132995625029) (lf 140203773452463)) (node (node (lf 10805813403) (lf 138551351017536) (lf 10805813403) (lf 10805813403)) (lf 68723570860077) (lf 68725987057693) (lf 210015244632126)) (node (lf 1351717) (lf 141300197728417) (lf 9445746396616225063072) (lf 3227927)) (node (lf 3288703019) (lf 119860593524939) (lf 132506789388457) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 15906480325) (lf 7584194605)) (node (node (lf 48929945346069) (lf 139648178307096) (lf 48929945346069) (lf 48929945346069)) (lf 103915996881045) (lf 66526963769429) (lf 9445818464107210014896)) (node (node (lf 6375858207) (lf 125358956118106) (lf 6375858207) (lf 6375858207)) (lf 139101174472877) (lf 9298167940976811344028) (lf 141304224686305)) (node (lf 810742502202319010) (lf 55531042021443) (lf 13134568224772871192612) (lf 3195179))) (node (node (node (lf 1433759) (lf 3375473) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 16040730831) (lf 139104396091565)) (node (node (lf 7969822190145161560200) (lf 116560312827956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 52233044189259) (lf 140754200363192)) (node (node (lf 53330676293661) (lf 139653278580836) (lf 53330676293661) (lf 53330676293661)) (lf 4228341791) (lf 140202833862815) (lf 3326211)) (node (lf 1384489) (lf 13893165251) (lf 131407143297191) (lf 3424567))) (node (node (node (lf 46730922074131) (lf 3473785) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 15101206733) (lf 7449927759)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 53332555817037) (lf 1711436585126035516)) (node (lf 1008911880453062808) (lf 1441187619047702576) (lf 12986944728738600517664) (lf 3326221)) (node (lf 8560118009301034123428) (lf 1044949476048404616) (lf 132506789404901) (lf 3195205))) (node (node (node (lf 117108525703317) (lf 3473791) (lf 117108525703317) (lf 117108525703317)) (lf 417811) (lf 51133264076821) (lf 62129856946281)) (node (node (lf 12684894365) (lf 123159530176596) (lf 12684894365) (lf 12684894365)) (lf 68723839311925) (lf 105181121531399715324264476) (lf 1720444884026638398)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 6778806307) (lf 3195163)) (node (lf 3288703013) (lf 5167996997) (lf 16712081641) (lf 3490133)))) (node (node (node (node (lf 17716936713) (lf 3424613) (lf 17716936713) (lf 17716936713)) (lf 3288719399) (lf 5436465223) (lf 8389501005)) (node (node (lf 88520954929301) (lf 116559507521576) (lf 88520954929301) (lf 88520954929301)) (lf 103366241058964) (lf 1549291054346960920) (lf 9445818463007429755056)) (node (node (lf 14966595743) (lf 138553095848026) (lf 14966595743) (lf 14966595743)) (lf 7084401006900703232156) (lf 1826911) (lf 141303956250817)) (node (lf 2751782947) (lf 13758931139) (lf 129757943210148) (lf 3522861))) (node (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 16040714439) (lf 1135039063399366828)) (node (node (lf 50031738707987) (lf 125356405981236) (lf 50031738707987) (lf 50031738707987)) (lf 136901614182553) (lf 52232909905995) (lf 2089213)) (node (node (lf 10625756967207516225564) (lf 139653412798566) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 8523341871) (lf 1144037465621381278) (lf 3482023)) (node (lf 10920940892388331929636) (lf 14027382981) (lf 127558852591782) (lf 3391803))) (node (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 1080987069898670284) (lf 69826438291535)) (node (node (lf 6241361947) (lf 139650460008506) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 68725718605909) (lf 16980484317)) (node (lf 3422855203) (lf 1441187618913386528) (lf 141302345490653) (lf 3260687)) (node (lf 8560118009301034107016) (lf 1663051) (lf 136905372803303) (lf 3211591))) (node (node (node (lf 954848893111279762) (lf 98966247473176) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661834789) (lf 12544200349672429731860) (lf 13577312605488510992464)) (node (node (lf 14832607389) (lf 136353669906516) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 121510733455565) (lf 141304359002361)) (node (lf 10773132750418941878306) (lf 9445602263833815416992) (lf 811075) (lf 3178785)) (node (lf 7315234853) (lf 6241787981) (lf 7449976907) (lf 3277145)))) (node (node (node (node (lf 630813) (lf 3408231) (lf 630813) (lf 630813)) (lf 4228243499) (lf 6375989323) (lf 68727060930637)) (node (node (lf 119307817394325) (lf 125355600674856) (lf 119307817394325) (lf 119307817394325)) (lf 170428463464470) (lf 16711885013) (lf 203416228479026)) (node (node (lf 12819095703) (lf 131956428636256) (lf 12819095703) (lf 12819095703)) (lf 4362592315) (lf 69825498701903) (lf 9482770506747171569856)) (node (lf 6912598055) (lf 125908377182403) (lf 1892455) (lf 3375413))) (node (node (node (lf 3422773267) (lf 3473779) (lf 3422773267) (lf 3422773267)) (lf 62126769446959) (lf 62128917192781) (lf 7584211047)) (node (node (lf 102815008792731) (lf 138550545711156) (lf 102815008792731) (lf 102815008792731)) (lf 1116994424494424216) (lf 12765570287955625001034) (lf 2089147)) (node (node (lf 123708011454623) (lf 138555109113976) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117039) (lf 53332690051153) (lf 3178761)) (node (lf 101716168335525) (lf 14564335815) (lf 57731273498665) (lf 3350935))) (node (node (node (lf 10182981046451145187346) (lf 3441021) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1080961229026328744) (lf 6107586627) (lf 132507192058031)) (node (node (lf 4093878293) (lf 123158187999296) (lf 4093878293) (lf 4093878293)) (lf 68723839311931) (lf 53332555767885) (lf 1153060608667254972)) (node (lf 11208532131) (lf 106115557171377) (lf 8302034753247350751392) (lf 3178773)) (node (lf 102815948431523) (lf 12175256455500821782594) (lf 136904835915945) (lf 3293515))) (node (node (node (lf 1252017190694215698) (lf 1245208) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1387141674136125476) (lf 121510599237829) (lf 13577312604388730732592)) (node (node (lf 2214846487) (lf 1835104) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 139103322218709) (lf 141304358969569)) (node (lf 99517145063587) (lf 6644342851) (lf 59930162520133) (lf 3227941)) (node (lf 11611234469) (lf 7315628109) (lf 7449894955) (lf 3490139))))) (node (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (lf 15906250925) (lf 14832771277) (lf 1941613)) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 120960574849172) (lf 141303419363505)) (node (node (lf 6375596059) (lf 2064508) (lf 6375596059) (lf 6375596059)) (lf 106115557138605) (lf 139103053717661) (lf 141304224751857)) (node (lf 125905692598437) (lf 13624729795) (lf 13134568226422340206660) (lf 3457321))) (node (node (node (lf 13691617436) (lf 3441003) (lf 13691617436) (lf 13691617436)) (lf 11879702695) (lf 14027448523) (lf 132507057823949)) (node (node (lf 7969822190145161576596) (lf 139649252048936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184565) (lf 136904298930329) (lf 206716307046488)) (node (node (lf 53328528793625) (lf 131956697071716) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956079) (lf 123710025195727) (lf 3219847)) (node (lf 127005338427555) (lf 1026937276964839618) (lf 13208364209916567371814) (lf 3522869))) (node (node (node (lf 84672462880915) (lf 3408249) (lf 84672462880915) (lf 84672462880915)) (lf 11215908654132681343016) (lf 15101206735) (lf 69826572574799)) (node (node (lf 120407194820755) (lf 119859250413626) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487979) (lf 999920078253801626) (lf 208915598770268)) (node (lf 864779649745649816) (lf 1144019871287689374) (lf 53332555800657) (lf 3244301)) (node (lf 97318121808009) (lf 15637979273) (lf 62129454227497) (lf 3522881))) (node (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 51132995624981) (lf 1144046262788145326)) (node (node (lf 10537361557) (lf 139650862661696) (lf 10537361557) (lf 10537361557)) (lf 68723570860061) (lf 68725718556749) (lf 210015244501054)) (node (lf 29139809902627) (lf 106115288670369) (lf 6913040483) (lf 3277079)) (node (lf 3020251173) (lf 119860593516738) (lf 16712016101) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 15906611405) (lf 8389501029)) (node (node (lf 48930482233365) (lf 98967321215016) (lf 48930482233365) (lf 48930482233365)) (lf 103366442524836) (lf 53332287332377) (lf 8892402629997261095088)) (node (node (lf 10805829787) (lf 126458467762266) (lf 10805829787) (lf 10805829787)) (lf 139101174472861) (lf 9298167940976811278492) (lf 141304224686273)) (node (lf 1026915284316102818) (lf 55531042086981) (lf 13134568226422339960868) (lf 3244331))) (node (node (node (lf 1695903) (lf 3408241) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 13893198023) (lf 139104127590605)) (node (node (lf 1269787) (lf 1474612) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 52233044189211) (lf 140754200232120)) (node (node (lf 53330676293657) (lf 131956831289446) (lf 53330676293657) (lf 53330676293657)) (lf 8523341883) (lf 1144037465621479630) (lf 3350935)) (node (lf 26940786663461) (lf 15503777987) (lf 130857454854342) (lf 3473719))) (node (node (node (lf 46731190509587) (lf 3506553) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849705) (lf 16174948557) (lf 7449927727)) (node (node (lf 2214830107) (lf 131953878499386) (lf 2214830107) (lf 2214830107)) (lf 11584825526706189451290) (lf 68725987057755) (lf 1711436585126035516)) (node (lf 1335331) (lf 1441187619047702560) (lf 12986944728738600452128) (lf 3162383)) (node (lf 8560081976655523119240) (lf 1044953874094915720) (lf 136904835916005) (lf 3227973))) (node (node (node (lf 117110136316053) (lf 3506559) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 48933972254741) (lf 62129856913489)) (node (node (lf 14832378013) (lf 125358553464916) (lf 14832378013) (lf 14832378013)) (lf 68723839311917) (lf 123709890978005) (lf 17249067199)) (node (lf 55528357437477) (lf 9445602264933595545760) (lf 843875) (lf 3244315)) (node (lf 4094042157) (lf 6241755211) (lf 136905372803241) (lf 3539285)))) (node (node (node (node (lf 17717067785) (lf 3457381) (lf 17717067785) (lf 17717067785)) (lf 4228259887) (lf 6376005711) (lf 8389500973)) (node (node (lf 119307280507029) (lf 1376296) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163456660) (lf 15101272277) (lf 811091)) (node (node (lf 10671579287) (lf 139652607492186) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401632412) (lf 53332690034767) (lf 141303956119745)) (node (lf 56628003282983) (lf 14295802051) (lf 127558718357668) (lf 3178801))) (node (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 16040845519) (lf 1135039063399170220)) (node (node (lf 10404224882845128286226) (lf 126455917625396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 864792845361676440) (lf 52232909905947) (lf 2072795)) (node (node (lf 123705863954589) (lf 136355548954736) (lf 123705863954589) (lf 123705863954589)) (lf 8523341855) (lf 1144036915530023070) (lf 3514795)) (node (lf 10920940888539839889416) (lf 14564253893) (lf 1908841) (lf 3440955))) (node (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 6107603027) (lf 69826438291503)) (node (node (lf 2214830101) (lf 116561118134336) (lf 2214830101) (lf 2214830101)) (lf 35738222026805) (lf 51133398294557) (lf 16980353213)) (node (lf 6644080675) (lf 106115691421857) (lf 141302345474257) (lf 3293455)) (node (lf 3959791659) (lf 6107537483) (lf 16175145191) (lf 3342663))) (node (node (node (lf 954862087519248530) (lf 102264782405656) (lf 954862087519248530) (lf 954862087519248530)) (lf 33538661834773) (lf 12544182333624451366932) (lf 13577312605488510992432)) (node (node (lf 8117414157133615939732) (lf 138552693194836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95507501207548606221221916) (lf 139103053766869) (lf 141304359002353)) (node (lf 10773348923201055662114) (lf 4765294659) (lf 811043) (lf 3211553)) (node (lf 7315365933) (lf 7315529805) (lf 7315677259) (lf 3359067)))) (node (node (node (node (lf 147339658756124) (lf 3424615) (lf 147339658756124) (lf 147339658756124)) (lf 7449468971) (lf 7449731147) (lf 68727060930605)) (node (node (lf 101715094446217) (lf 126455112319016) (lf 101715094446217) (lf 101715094446217)) (lf 170427658059798) (lf 14564368537) (lf 2039929)) (node (node (lf 14966579351) (lf 136354475212896) (lf 14966579351) (lf 14966579351)) (lf 69823350956091) (lf 69825498701855) (lf 9482770506746634698944)) (node (lf 10847144907794660253730) (lf 14295867589) (lf 61029942616163) (lf 3391797))) (node (node (node (lf 82814444134824463330082835) (lf 3506547) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605737) (lf 1513262256791076940) (lf 8523751535)) (node (node (lf 120407194837147) (lf 139650057355316) (lf 120407194837147) (lf 120407194837147)) (lf 1116998273120665752) (lf 12765570287955625000986) (lf 1794235)) (node (node (lf 106113677893785) (lf 139654620758136) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 53332690051105) (lf 3211529)) (node (lf 92919941079177) (lf 15638077639) (lf 66528037642343) (lf 3375425))) (node (node (node (lf 86321931657363) (lf 3473789) (lf 86321931657363) (lf 86321931657363)) (lf 1080969475564880044) (lf 6107586579) (lf 140203907735759)) (node (node (lf 6241361941) (lf 125357211287616) (lf 6241361941) (lf 6241361941)) (lf 33539064504365) (lf 68725987057749) (lf 2089087)) (node (lf 11476967587) (lf 141300197728441) (lf 9445746397716005191840) (lf 3227925)) (node (lf 95669055742114) (lf 113813212455107) (lf 15638257833) (lf 3342667))) (node (node (node (lf 87421443301523) (lf 119856968712216) (lf 87421443301523) (lf 87421443301523)) (lf 1387141674136125460) (lf 121510330671253) (lf 141303419363565)) (node (node (lf 4228128799) (lf 1867876) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 123709890928797) (lf 141304358969537)) (node (lf 125905424130211) (lf 5033746499) (lf 59930162520101) (lf 3309861)) (node (lf 12684992683) (lf 14027432139) (lf 1630363545496207434) (lf 3277149))))) (node (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (lf 12684992677) (lf 15906513101) (lf 7584194661)) (node (node (lf 18143619768341) (lf 136349643374616) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447573) (lf 990910679573102740) (lf 141303419347153)) (node (node (lf 4228112407) (lf 2080894) (lf 4228112407) (lf 4228112407)) (lf 106115557138589) (lf 9298167940976811344076) (lf 141304224751841)) (node (lf 125906229469349) (lf 111063963566275) (lf 13134568226422340206628) (lf 3522857))) (node (node (node (lf 647199) (lf 3457387) (lf 647199) (lf 647199)) (lf 12819243183) (lf 14027448519) (lf 132507057823917)) (node (node (lf 7969822186296669536392) (lf 102266661453876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973658265) (lf 16711884953) (lf 206716307046488)) (node (node (lf 53330676293663) (lf 136354743648356) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 123710025195679) (lf 3227907)) (node (lf 95668787273890) (lf 1630279) (lf 13208337187768711561254) (lf 3359031))) (node (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (lf 11216124826914795126824) (lf 16174948559) (lf 69826572574767)) (node (node (lf 837756402579759250) (lf 123157785346106) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115755) (lf 1810525) (lf 208915598770236)) (node (lf 1008894837821505688) (lf 1144019321196232862) (lf 53332555800609) (lf 3260685)) (node (lf 128104984289445) (lf 1044953874766020804) (lf 66527500738601) (lf 3547567))) (node (node (node (lf 117110136283283) (lf 3408255) (lf 117110136283283) (lf 117110136283283)) (lf 483379) (lf 46734814781461) (lf 1144045712428351662)) (node (node (lf 12684861595) (lf 1736788) (lf 12684861595) (lf 12684861595)) (lf 35738221977645) (lf 68725718556701) (lf 1720444884026638398)) (node (lf 55528088969251) (lf 141300197630113) (lf 827491) (lf 3490073)) (node (lf 4094009387) (lf 1679437) (lf 136904835899561) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 8707854109071898132676) (lf 7315693645)) (node (node (lf 10330573015638421454856) (lf 102265856147496) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103366442524820) (lf 66526426865689) (lf 9445818464107209818288)) (node (node (lf 10805829783) (lf 131956025983066) (lf 10805829783) (lf 10805829783)) (lf 139100905971885) (lf 9298154428528259072156) (lf 141304224555201)) (node (lf 1026919682631049378) (lf 1459212463857246274) (lf 130307497435301) (lf 3309867))) (node (node (node (lf 1695919) (lf 3441009) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 16040714443) (lf 139104127590573)) (node (node (lf 50031738724379) (lf 119858847760436) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184553) (lf 51133398278219) (lf 136904768684216)) (node (node (lf 10625612834976808796184) (lf 136354877866086) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 69823216705583) (lf 1008928926708908190) (lf 3416479)) (node (lf 57727649128487) (lf 15503843527) (lf 130857454854310) (lf 3522871))) (node (node (node (lf 46732801122323) (lf 3539321) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 132506252353741) (lf 8523735119)) (node (node (lf 1946378261) (lf 136351925076026) (lf 1946378261) (lf 1946378261)) (lf 11584834533905444192282) (lf 53332555816989) (lf 1711436585126035516)) (node (lf 2617548835) (lf 11806208975238779502624) (lf 12986944728738332016672) (lf 3211535)) (node (lf 8560118005452542083208) (lf 1044953874766020744) (lf 15638257893) (lf 3342661))) (node (node (node (lf 117110136348821) (lf 3539327) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 51132995510293) (lf 62129856913457)) (node (node (lf 12684861589) (lf 126458065109076) (lf 12684861589) (lf 12684861589)) (lf 68723839311901) (lf 123709890977997) (lf 17114718399)) (node (lf 55528894308389) (lf 9445602264933595480224) (lf 6913024067) (lf 3277083)) (node (lf 7315267629) (lf 7315497035) (lf 16175145129) (lf 3178841)))) (node (node (node (node (lf 11342651529) (lf 3539301) (lf 11342651529) (lf 11342651529)) (lf 7449485359) (lf 7449747535) (lf 68727060930661)) (node (node (lf 119307817394327) (lf 119858042454056) (lf 119307817394327) (lf 119307817394327)) (lf 4228276263) (lf 136904298930389) (lf 811059)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 69825498701915) (lf 141303419248833)) (node (lf 6912548903) (lf 15369543875) (lf 129757741613220) (lf 3211569))) (node (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 1712209) (lf 1135037413527748780)) (node (node (lf 10404368998033204142098) (lf 131953475846196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116998273120764072) (lf 52232909840411) (lf 2072763)) (node (node (lf 106113677910169) (lf 138554572243056) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405487) (lf 1843297) (lf 3547567)) (node (lf 10920940892388331929608) (lf 15637995717) (lf 62129454243941) (lf 3522875))) (node (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 5704933443) (lf 140203907735783)) (node (node (lf 4093911069) (lf 1572928) (lf 4093911069) (lf 4093911069)) (lf 35738222026797) (lf 68725718605901) (lf 141304224653501)) (node (lf 2886000675) (lf 106115691389089) (lf 141302345474209) (lf 3326223)) (node (lf 3959775267) (lf 6107553867) (lf 132506789404841) (lf 3162443))) (node (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 12544200348022960848916) (lf 13577312605488510795824)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (lf 95509714830349899919622172) (lf 121510733455517) (lf 141304359002305)) (node (lf 10773348927599102173218) (lf 5033730115) (lf 1876069) (lf 3277089)) (node (lf 90673421238059478307651620) (lf 6241755205) (lf 7315677227) (lf 3391835)))) (node (node (node (node (lf 1417373) (lf 3457383) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 6375989319) (lf 68726792429645)) (node (node (lf 119309428007061) (lf 131952670539816) (lf 119309428007061) (lf 119309428007061)) (lf 170428463366166) (lf 136903762026649) (lf 206716307046488)) (node (node (lf 14966841503) (lf 138553498501216) (lf 14966841503) (lf 14966841503)) (lf 4362592303) (lf 69825364451407) (lf 3162371)) (node (lf 96218610196643) (lf 15369609413) (lf 61029942616103) (lf 3424565))) (node (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 1513271052884099148) (lf 69826572574823)) (node (node (lf 102814874558611) (lf 105565599039546) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 12765561280206010400794) (lf 139654889947322)) (node (node (lf 123705863938201) (lf 139654889193596) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866527) (lf 53332690018385) (lf 3227913)) (node (lf 101716705222823) (lf 14564335813) (lf 62129454243881) (lf 3408193))) (node (node (node (lf 99516071190675) (lf 3506557) (lf 99516071190675) (lf 99516071190675)) (lf 434227) (lf 1744981) (lf 140203907735727)) (node (node (lf 6241624093) (lf 126456722931776) (lf 6241624093) (lf 6241624093)) (lf 33539064504349) (lf 53332555767837) (lf 69826438225983)) (node (lf 11476983971) (lf 106115557105825) (lf 9445746397716005126304) (lf 3277077)) (node (lf 102266259734699) (lf 120410416455883) (lf 136905372803301) (lf 3178833))) (node (node (node (lf 10201784466) (lf 123155503644696) (lf 10201784466) (lf 10201784466)) (lf 1387137825643986964) (lf 120960776315076) (lf 132507192107217)) (node (node (lf 6375612447) (lf 1884262) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 139103322218701) (lf 141304358904033)) (node (lf 99517413499043) (lf 6644392003) (lf 55531981545509) (lf 3162407)) (node (lf 15906218155) (lf 13758980293) (lf 1630363545496207402) (lf 3342685))))) (node (node (node (node (node (lf 141841429446674) (lf 3440993) (lf 141841429446674) (lf 141841429446674)) (lf 15906218149) (lf 14832738501) (lf 8389533805)) (node (node (lf 13745439023113) (lf 138548666662936) (lf 13745439023113) (lf 13745439023113)) (lf 101716973625493) (lf 1777753) (lf 9445818464107210014928)) (node (node (lf 6375596055) (lf 123159932829786) (lf 6375596055) (lf 6375596055)) (lf 139101174472885) (lf 8265136760400524181660) (lf 141304224751809)) (node (lf 125906229502117) (lf 1613893) (lf 13134550210374361710628) (lf 3162411))) (node (node (node (lf 148439304618014) (lf 3285391) (lf 148439304618014) (lf 148439304618014)) (lf 16040468655) (lf 14966989007) (lf 139104396091597)) (node (node (lf 7969822190145161576584) (lf 105565196386356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280873) (lf 1794139) (lf 140754200363224)) (node (node (lf 35736342732825) (lf 138553766936676) (lf 35736342732825) (lf 35736342732825)) (lf 4228341807) (lf 140202833862863) (lf 3260675)) (node (lf 126455515504802) (lf 179225630400578) (lf 131407277777063) (lf 3408183))) (node (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (lf 11216124835161333678124) (lf 132506252353743) (lf 8523735143)) (node (node (lf 981886983818403986) (lf 125356808634426) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584834534455804051498) (lf 53332555817045) (lf 208915598639164)) (node (lf 1008911880453079196) (lf 1581121) (lf 12986944728738600517712) (lf 3293453)) (node (lf 6789194545579406164104) (lf 972891882010476680) (lf 66528037642281) (lf 3178821))) (node (node (node (lf 99516339658901) (lf 3441023) (lf 99516339658901) (lf 99516339658901)) (lf 417827) (lf 51133264076869) (lf 1974385)) (node (node (lf 10805813397) (lf 119860995244116) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 105180088500219139439820828) (lf 1720444884026638398)) (node (lf 55528894275619) (lf 7121298999747529801888) (lf 6778806339) (lf 3162395)) (node (lf 7315234859) (lf 5436448843) (lf 15638241449) (lf 3424597)))) (node (node (node (node (lf 13020446866) (lf 3391845) (lf 13020446866) (lf 13020446866)) (lf 3288719403) (lf 5436465227) (lf 7315693613)) (node (node (lf 10330573015638421438472) (lf 105564391079976) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 101167217803412) (lf 66526963769369) (lf 9445818464106941382832)) (node (node (lf 12819112095) (lf 136354072559706) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 9298167940976408625308) (lf 141303956250849)) (node (lf 1368103) (lf 1459221259950268482) (lf 129757943210180) (lf 3457325))) (node (node (node (lf 13825851550) (lf 3457393) (lf 13825851550) (lf 13825851550)) (lf 12819226791) (lf 14966972615) (lf 1135039063399366860)) (node (node (lf 50031738740763) (lf 123157382692916) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184537) (lf 51133398278171) (lf 1153058409375531192)) (node (node (lf 10625756950164884652056) (lf 138553901154406) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 69823216705567) (lf 1144037465621479582) (lf 3449251)) (node (lf 57727649128485) (lf 126457663250626) (lf 1071984270166769830) (lf 3359035))) (node (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 16175079633) (lf 8523735087)) (node (node (lf 4093878299) (lf 138550948364346) (lf 4093878299) (lf 4093878299)) (lf 855787295844155546) (lf 51133398294605) (lf 17249050861)) (node (lf 2885984291) (lf 1441187619047604256) (lf 12986944727638820388896) (lf 3244303)) (node (lf 8560118009301034123400) (lf 1044953874766004360) (lf 128108608659625) (lf 3162439))) (node (node (node (lf 810733705035423890) (lf 92369177608216) (lf 810733705035423890) (lf 810733705035423890)) (lf 1482805) (lf 12544200349672429731908) (lf 62129856716849)) (node (node (lf 14832345237) (lf 131955623329876) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 123709890977949) (lf 1153061708313116862)) (node (lf 55528894341157) (lf 9445602264933327044768) (lf 6913024035) (lf 3490077)) (node (lf 4094009381) (lf 5436448837) (lf 16712016041) (lf 3227993)))) (node (node (node (node (lf 11275534473) (lf 3359079) (lf 11275534473) (lf 11275534473)) (lf 3154468903) (lf 5302214727) (lf 62129722662989)) (node (node (lf 101715631349909) (lf 123156577386536) (lf 101715631349909) (lf 101715631349909)) (lf 170428463464486) (lf 123709622493337) (lf 679987)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 53332690034719) (lf 9482770506747171700960)) (node (lf 6912532515) (lf 117111747289283) (lf 1062977070777794724) (lf 3309873))) (node (node (node (lf 3422724115) (lf 3424627) (lf 3422724115) (lf 3422724115)) (lf 26941189365801) (lf 62128917192783) (lf 1957999)) (node (node (lf 87421711769747) (lf 136351522422836) (lf 87421711769747) (lf 87421711769747)) (lf 1116998273120764056) (lf 50033349713947) (lf 2089179)) (node (node (lf 123705863954585) (lf 139654083887216) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 53332690051161) (lf 3383707)) (node (lf 97318121824421) (lf 13356277897) (lf 66527500755045) (lf 3277117))) (node (node (node (lf 10182836931263069331474) (lf 3416479) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 864788446912544936) (lf 5704933395) (lf 132507192058063)) (node (node (lf 6241394717) (lf 119859653066816) (lf 6241394717) (lf 6241394717)) (lf 35738222026781) (lf 68725718605853) (lf 141304224522429)) (node (lf 3422871587) (lf 106115691323553) (lf 9445746397716005191888) (lf 3490067)) (node (lf 10994520702001000833058) (lf 6107521091) (lf 16712016103) (lf 3195211))) (node (node (node (lf 2080579607) (lf 116558433779736) (lf 2080579607) (lf 2080579607)) (lf 33538661720085) (lf 12544200349672429617172) (lf 13577312605488242360368)) (node (node (lf 2214846491) (lf 1785946) (lf 2214846491) (lf 2214846491)) (lf 106115557187765) (lf 123709890928845) (lf 141304358969585)) (node (lf 95119098552483) (lf 5570601027) (lf 57731139264549) (lf 3178789)) (node (lf 11879686315) (lf 7315497029) (lf 7449894987) (lf 3440987)))) (node (node (node (node (lf 1679517) (lf 3359083) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 7449731143) (lf 68726792429613)) (node (node (lf 6789122479188201341064) (lf 136350717116456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703145) (lf 16711950553) (lf 25233924200)) (node (node (lf 8191210140627843104918) (lf 139653010145376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592287) (lf 69825364451359) (lf 3187075)) (node (lf 127004935774371) (lf 15369674949) (lf 61029808365607) (lf 3473717))) (node (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 14027448525) (lf 62129856897103)) (node (node (lf 120407060603027) (lf 116560715481146) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399027) (lf 12765570287405265141786) (lf 2072701)) (node (lf 123708011454621) (lf 864796144299262110) (lf 53332690018337) (lf 3178765)) (node (lf 101716168335497) (lf 15638143173) (lf 66527500754985) (lf 3440961))) (node (node (node (lf 117108257235091) (lf 3539325) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 48933972369429) (lf 140203773452495)) (node (node (lf 85837127663781805736280084) (lf 131954281152576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860085) (lf 68725987057741) (lf 210015244632158)) (node (lf 93469629776035) (lf 141300197728433) (lf 9445746397715736690848) (lf 3162391)) (node (lf 1417261) (lf 113263389532354) (lf 16175145189) (lf 3211601))) (node (node (node (lf 10604445847) (lf 125354526933016) (lf 10604445847) (lf 10604445847)) (lf 11363464594523139899412) (lf 120960776315028) (lf 132507192107185)) (node (node (lf 2080595991) (lf 1966192) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 139103322218653) (lf 141304358904001)) (node (lf 125906229436579) (lf 13356277955) (lf 59930430971941) (lf 3211559)) (node (lf 11879686309) (lf 15906480331) (lf 1630363545496010794) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ca6430882990c620a2523c6c3148e214a593ca630d8d2c963618b2394c61b7a590ca450e6f218439b8853163f181c3614b1d8d8e2c6e4f58804963318e42b585a0962f097413c4b15815612ea588c04516211cbe247872e96270ad403582ba96230e1c2404b0f82da265a586c16d0b0d2c2e24486a096131a845238840960f122c5754b0580a609f24f1c1950d32168c4f1883496070a5c580c8670f53211c3d44aff90ce2bf6423881a95f7175c3534af990d61ccc237446b84fa11ac2c34af7891a014c3f2c7e508e12bd624686a095e7210412e88338e6e20cc34c4af1870e0f1a397c12b0d421524397884495df0b443634aed82da0a020dac195048206d2575c12b0a912ba6120867295cf18dc3454a498aca181431d8a490b092b9615386a895c726042c24ae18b6e253e34c894f0d452b7e18d89dc95bb274c14049b3936616123e1c34b0e6b1cd43e14adb8c8e168256cc1ab0ce525464a8881095af16dc34e4ad58c8e168a569c60b0d952b4618c8298959f136c3614acd8aca18341c585829597174438186a89593182c3624ac7852e285c3d44ac58aca18142e085829587001c3bf872190a21c82560c12b06a125c64b88026957f097414c4abd8c16256255dc5ed0d212ae6027827a956f06542d14ab584be0b4c13c4ab390821cdc4308ab18c8e29b239fc73f00352abe1748aad8d8e2aae4f686a09553254c422471f80a611c238ec71f0e392a9e42a8aa58c161b0a551c85d0e6611c2550c2e90d8d2a7e029827a83a7074c0ea84bb097202b40588a9d87ae0f4c4b54a9b86361b923eac84f0fa92a661c083fd07452a5e3638853152b1cdc430895c9473113451c49cd861627320d1c659034616b2549c40b004613fc31a40bb8176130a548c49f11f12a3e20383a2951b19643474a8b91f616d447e481f8a2a243a258c6cb10a61cdc40f88330bf612c434c4a898cb611143474a87855605040534a858942157a541c30705192a061d685aa94ff19542d549898cb2262253ec5d30b59293e424869e8f471e8c527869e94f709541b4497f90861a72407c97f101d29e6421869e94ef284434e4a758c06163a4bfc97f0d3d29ce00a80a694e30e7c2424a6f938e210a536c3210dc129ae0c785ac94d30aa43554a6785521aa2532c6c314c726ec4294a618c7a276252fc5e30d59297619086e294b712943574a59894a1ab252bc999101929560c285e10b21294e16c8a518c0e1b124eac25d13a9287e2098a1e94030a7c50049db853e276a527c7351099293617b828a8eab0a7c12a83668e57009c395875494970b7c1644a49947e1b7a523c73710c2291631d86de9487188c01147858e6a1e12520c6510dbd28fe4dd880c947b17bc3564a3b873e163a51cc6230d2128663138a18946f25443ce4a3592a21f9a519c63d1463158c2d04a2f8ac61692516c56b0b4528ae2b1863d0b6a168a514c9bb1005289e117802e8e5f1cbc4034a258f7a0d2a511c5d10d4d28863cd87bc943f105436f4a1d85461aaa3cdc8570f35286e42b880e943318a4011476590161d924dfc94d0c7a26fa50bc9a70dc128562f486a694270e6c23e47a58f4a218c3dd4a118e5e21123b3c84f0ecd283e42288470f7d283632686e09417009c05a874d0ed321443b44a098c2a16d44cb4a0394061e62503c6470dbd281635089bd0dc5280e39b88610dc5280612a836e93ff0a242ca49fd909220742d149fb8742008a3c1c2d90d8d1cc6398878293f3195434449f78bc61a9a1cbc39708f927d6316802293e717644f8c2ad0d5127be35286c713db210c4f5c85710a927a6265872d10aa1b1a4f3c7130d4d279615186a893c71cb440c49e18bde27124efc5ef0d4d277628a86e293b709541b849d98e6e218437049d78bde1aa24e8c7350f451f964e887e493ab09f44e9c79b13a31cb44e7c8430d41273618480228fd3210c42b879b04f91cce39987e893971c1c35549c984fa1e863f4880b0f41271e42b87e4938b0a9c35649c385d2264a4e0c73710c2268a4dfc6e1137b21044ddc86310c126e635285a1136f266442049b58b0e26ce4c086a29363132c36349af90c21cdc42086a0935b0b1c3d7c7370f5d26ae2e586a69353126435349a7908e219a4d2c2a30e221aa24d1c6470dc126864bf879a933f1c3c353499d84be0b7c13c499b84ba065413e85a50f3226664318816932f158c2c249958606008a4c9c25d10c2219c39b872f0f321eec3d4827b0696021414c4991841e075a4c7c5930b2210243128022931b10c44c1498b8aca18142fe49898cae00ba4c3c5650c1617ea4c2c85310c6207a4c1c233005d2606407897f90ae210a4bec2970b4625ee3d5881d906220720ccc1970332255e4ab800692f30114238497782c216524bac04504f9204e398881292e7065414b4969800e05bc4b449718e9a25be00d87238e461d024b6c6390b451c7638e800692d7001c4b4c01b0e3a213c39f4967852e2596420896390c61e924b0c5c10b09257e3a5884f0fb9257619586e092b718544acc2e90d89255e013872110a21d324aac74d004d254e36189518e5e21624a7c83310c621024a6c5bb0d3d252e2e0869e929324fc3504947830a164a4a2c8ed0b7623ba4a1c39f08f925064a08925125a16d44994941928224842dd8922928316dc2e0892a927f2404472848911f1) (ReplayFast.packedGroup 6 0x215c433886b0f3a1ea43a9880908b61164195829705322df413e819105ba0b6c392871d0e861d642648059010a02242a44c318ba21aa2617c85710ce09943a94c2d816225aa615c49d18451e9612087a4985315ac4904c27871e001c3e64c0184ca1f12501cc01182a280c4604c258e4a1daa501c8ab11ca280c47d4c0f865a0c6c6074c1b8ec21d3a501c8f71126303460d8487120a23e4501848b11aa21e4611c2af0d5530863e288649837303460d4c1f825a1ca43ba4c1d800e1f4a60dc16d08a6241447c8c1b10ca215a60dc25f138e1e6c3e2827d16fa159c2b48055009a0b6c38e873f09b230661c5846e980330546004c178ad61f1260ac6b11205304e2b288fa980324044608905181a3002608c7710259303e22984c70a8e152450f87450eea04b406580d3097611c43f387f694070c6c50187f89803215c4338a1118011fe616987f8981b241447c8c0b8a2a23da604c265052d301e48d84cb121d3016213842f0799300e18c82d90691300634f8bff91f62ff62e2889297f710e421b8970877f0ef41df868a97f301b4182828c97ef04440a24bf58ba616aa5f9c11b00fd2fc6095854a97df10bc1d74ad58ad62b525f2c85717c92fa65f48bed8c1624a25f5c6390bf52fa65f1892897cf1594305858297cb297445e4be38aca160a431c6070c16248a42bc32b0dc52146464826506560b1a297c0290a6114ae297802b0a5520e641c8900909f170c2e38924908f2454247887e907f245426589089077132c47c4839907223e23dcc7b910761b0a41ec48101de11f241dc6c505be22bc26588ac9073123c43c483785be18544138835946e1b12418c5c70d3d209e0b6899c901716d444d47b98f721b0a3ffc49916b91fe612f816d04f11fd618c83488fe7126452f47a584ca0c640ca82970f4a0d223dcc8c50996230a00dc7b90035001e3dc8006804f1ffc01347d98ffe1f623a2c8270e891ca641387288e4f209c3934725907e1c923f7c83f0fdd1de641f87788ec320fc3b0475b907e1d6a39ec83f0e791f5e42887d68f1321443c44787909e1e1a3bec84f0ef91d7e427875e8ea7211c3a947c590ae20d23dac8570fe91ec642b87b08f23218c3f941f58f8a07d23c7c7c50f69037e40580de8077202c01d476f90161fe23a4c8310e911a6641e86988eaf20ec34c4753906e1a623a8c8390d3107d63c881f48e931e3c0fa40df8ede037a01dc7570075009e3a980268e8b1d44013401b8e92006a3a1c74300351ca63a2801a800f1ca400347278e4e001a392c725000d2f862dd85b30b7e22745efc185073e164a519c5b51465295e2b18a5697bb252448d4a5b8562296a5d2c5cd068527c62f289f0961f16e45874991854629321fec29f174907860f0899087030ff41c04bdb8bca1ab25ecc12b0695281628a8a0497af2ca43704bd58bd61aa2412c83110492f4e0dd83c897a30cc43704bc9802a02a23cec8470f392086318868a8e9b215c4104741979a1934013874d10a21d045e486130c22006a5e7c39d0b2d2156350885510851d2e3a58026979b13845e5c2f10d8d2f2636286c305e20bbc26f801a978f088410f8296978b0ccc5e1c51b0dc52f0602782f104f52efe06d827a8e8f006c3ff8746818303040074bbd8996239a5ddc689080a1a3a590c51509962c825dcc13f06d92ede2b188ea8e431c840034bb589962c7a391c01b0e461e523e5c83f0f952ece1098211052d2ec63ef87c990a21f2252dc5ef14b52ebe00a809e975b132c3614bab94c61b125d4c0090082076c167485590ae21543624ba7832e15bc2d1495f887a257c0134ba5830a29325d1c10b01c205125d0c5e50d5120a630a8b9a902f20a440b4b9f823600ba5cec715089e1a3a5cdc6730d8a2e664f5882a972f008c5cac39d0b1d290e013874b0e7118c63128a428c5f18bc01086308f9f213c3e74b938b0a162c2b3838c9723170c5744b8f84ca0cac1644343875a16c21a0c34300520d0250bc859100e138436380d50a91206e50b881a971b0b3c11681da89ff140c280802289fb13f427f802297171bdc3534b898d6e1aec4684b8784ca0c6414b4b858bd62b9241ac8350d3125f62b5897c9707092c32e868e97030804188474b909e1d2a1c0c38107bd295e2d08a570b052dfe55586c2908b211c42286a096fb097c13c4b7b92f60a5a4a9c2410cf120462c1895310212de63618a3508dd1f9e42387e696ef211c4084b758df61aaa5b9c32116d52dc63888a2296df04ac120834e96d709745b58aa0961b158c2dc8b0c9467185451989990d852db62b58647156d2dae42c87a905312ace55986a08f5b1f143d64b69862e0db25b3c185038d2d9634f8845108e219c50349a78d321b7c4d3883696c716d45198aff0dc52d8628a8a4496bf2bfc36f4b5d8bae1ab25adc19f0b592a9e34f884310ae2a9a5acc5cb0b592186431886116af18ec3704b558f062d4e42c8847108a1a7a5a8c6e1169f26f434f46778cee20be418882e969b1a74537846e969717342c74b498e12157a5a3c1850b9e164a5a2c31b0dc12d0e3028b418aca16123a7c74f004d2cfe554869c967b17242c7480990162022396c72d10aa2c7a59dc9850bf92ce6421894c966f0eac1c24b358c0e19ca599c2df0d8d2cc6396885515412cbe4a58b2d8c2a2aa24ccc99910a52cae42f89d104f1)) (q (ReplayFast.packedGroup 6 0x97c16f891b08be30445998a0b0f321ebc2554c1190a626ec5eecc0d0dc5282e16f825f04f6011459984c514161a84243847e9417210c42087b1095726ec16484ab0dc5117e47484d1166621645088bdc8477117c11d832b14152c362fa875294171ecc47b49ad990a15243a580d318210f9e0418cbb008e20e428a8c850a8e25544b7872107ce116425c481f81d602a210dc4db1666214c3d789bb058e1b843718a0d0436146c65047b3899614545998a630dc51e7e26d8b3310b2214c50889bb1616207c371445f88be1ecc451825f04760b7c4d6893b0f3e21643ce827b104e24a402288f5093232ba3cfc8f5114626b449d82df1666282c3cf881311ea1264262847d070e250c57d8929161a24c2505c4c504be09ec0228c64935b23d412f82df0f4624a465f82df0f4624a447a8b33098a32ac16f88f50f4624a412f8cac8f67117c253823b18e2225c195825f05be1ecc42c88530f3a1ebc4dd827b05921b843718a0d019a00d4327810314151ece12f82df16661b141fc89ad1986034406d82c904f61e743d94cc389ce330639487fa997323a412f82df0f46245465c8cbf90b21e74508827b0d42011465ec487195d32e647482df0f46245412f8b330d8a131465c80db04f632ae4e8884d19561a8265cc3f909ce1ff4309801a98e3117c11d832b18e2224a652c7430ef22b240b94c718eb603fa012c75b04be0b7c59986c5098a137c4d68c710dc6219c432886b0f3a1ec4404827b0592011423f848712de32943ef802501ee181c65e4c7199721d6e12f82df18e103fe253825f05be03fc42c88530f3a1ebc4dd827b05921b8c01a851b016a1dac3ad8c6900b103fe253825f05be2ccc26f8cb90dc6219c432879d0f521ec416480ff194932f621e854c98e32f3442c88530f3a1ebc6384cbb979a28dc5e04c698a32146c12f82df19722164429879d0f5e26ec13d82c9058e1b840238c689973146428d825f05be2ccc36284df135a25bc4aa864f0dc2219c432879d0f62329416449ad84be26b265bc4a7129323c44a4825f05be210c42089eb0f361ec44dd8b33179a0b2437184df0a36329265ac2530d2132ce326874a99630e7c2cb4caf873e1202656c27b008a31ba655c487128532a60b1896a994f0e6423e4ca584be2b0413d8729006a1db405a445f920a08ec195845f11f1328e2fa82c69943097c16f87450e961db46508b330d8a138c272873f135b2b040f389ad0f31328612f885910a61e743d78c9d0591327e22e8bdc88bf097c16f827f89b62ccc42987af13760b1c370827f10b20b7c3ce825f04f6117c2fc875284ff136c599885313761b8c28c851b0dc20b7c12f87af058e086c16488590f3a1f9c2538c9b0e8a25543b680b500aa09fc238814f191d327612f8c7504f6013405a4c9b88ae01342384c99903a1d4264bc25f05be210c42089eb0f362ccc3628ac116fa31d413d83f902c6013423187430e4a15c44194c858a32321264ac8b50c7a22ca400c0330531148639588010a41324e31d89189923136438f8c8f88aa115c3904c8d870e164a645c781036128861698a20991318ec499437986f21f12643c299178e306c03c4c85943e151a63ccc790ed5320e31d88fe990318ec46f4c7f95f6248207fc0ff053131e663c872498fb129457d4c5b8692316c5be4c7b8bba1aa263cc4550ae21d4a510c05317b2288413d4c7785a604941a54c7584be0b7402a827a98e704441b64c7184f603341644c0f8b26163c0ac8c0e98df0e7c24146178b92164221cc617087219c23d1c16d0b8a1e8c5be4c6d82da162a11dc23b18d71acc4814c698436282a620c0351881319e2e18a4898cb126423f44dd8c76257226cc4dd09b225ba560c25f158127260ac81a486fb18f44ae42db8c9e1b8211bc05313921c7a0fac0b1015e0df443287b510da074c2b983d307aa17cc390871d0e7e255416d8169046e07d2631c45508ae1c72232c58708ca09f238fc48b0e3d3186029886e98bf314c3e28c5d88b61c9262dc1ab18113166623892098af05b4588ca1b0f36161c588827c98ab16fc323869f152b2a544204c538ae2314622c87c4969f2d3c36f4c4f96fa31360b08590835f2ad40d783489897164c2c78c0f840e0622560c2db02d209e2501c2411581132636f8a450c8e24aa11dc4c91406241411d893f181a239448088f7115623e422984c70d42210c420884b138e1ed44dd880908e212ec3718053015e303a11dc23b12091d260e982c684773034472889311ee22ac47c845304be131c2f186a7090e215c433886510d221ac3f387530f6a2024238846f0ae215cc0e984b90976152402a8053009a0e1c393871d07a617cc05785930eea1cfc0b0812d05b608ec3a44c3986563022501c4c91872280c4814c498e6a21b2623c857065606546234a03920a280c4554c4796023022622c1951811310e1208348987b0abc3574a03981a224c50188670f5230f412f832b12e530f661e88fc988302d402c875b0ed530fe1958298934f15ac32389a6987b172c4d44c3b8b9616aa61cc4c91206241460689011126280c4338a110d3e16cc2e3839f186a23fa501c6df148a191c47f8a0311f930de35088411376215a61ac6210b1d280e31085c91475132647d82bd0992280a619c32f065a25c2264c45d181a241444988f7115623e40b6825f0aca) (ReplayFast.packedGroup 6 0x160c5158ad90d861b1433981ef029a0fd410880dd12de1d1c3ca877b048625640b84ce392de338a672c63d0b6a185410e82131456205c33947a185be134413d87a108e1338e20e8ce18212255266fc299043a0a6a66ec5e719b700541e5496d8ad625b266cc5c50d3d335628e8a40997b174c3434cbb87422cf265cc51d0dbd31fe22984ba98b3094c3464c33891a014c35089a1934209ea530c5c11131054e0a9817293b3276442949ad8ada1d4a22fc45f00b30cac02c88fe8f3f1854338478f89aa135c619474990a61e4425c47198f1e217a22fc45f112519de399875688bf32e45ae845f0e9219dc49a871911c119de24f88ff0d6619dc3cd87bd135919de3828a610cee23543fc88fa8cef1c14288825f135619dc62c845311aa0c6c169879f0f7e1ef43dd87530f6226ec16385f90dc1316646988ed06361e7c31e89d90f7519de38289ab09f2155c21a88d511fa0c6c120879f0b7a18f433b87c094c3235c65d831b0f3e26ac3dd8a61121527de275847e8e9323fc24f89f7065613744338b770f5230240ca8749188f170c5a147498e2631fa22fccb916ba117c3a48935197a23823a4c49f0e921c1457d8cbd188e23723a4c74911bd117e65c8b5d08be3352232c4650f89117e389849f15f627dc22f8c5893ef1c4c24f89f699af12543554cd58e26127c57d8c47125532e665c889299a7204c3a84cd1865a27d632286e08c5718ac4fa4cb991fe32e4480403b88a6097c02680b10075333e35988f6968705b45a14cb9997220c2267c43b00361f8225fc4bf097202c405684cf12d5331e3028582997b0c6c3cf8c490dc532ee46b87f9121132e642089bb09b932de2e886ac995b137c30c86c29957138417186c6993f0b8464ec61b0d892b66515861515b2265a64bc54716361b0a63cc2e10d890b360ea82cc8c1318243394c778f9225bc0b58b9298d3191c4594b5d96ba22aa633c31b17b1316e404854a8feb09043fa473d8e7a1d0a620c45308dd2f762b8872496c300cc03c4b5d804a241256fc32912a9009601288f89573331c09747b38f3a09ea10dc4a514bd0096012889280b32d5c16f886513d62942012c05905be097c012832b0f66086c4724a37946e2cca3adca3704f5009602c82df04be117455c85150a360cac56f875b004a2164429879d0f5e09ec62082c895bf097c65d851518d12ae619587b30dc621944f5802490c308f430d867284770b7c52841f58d8a03fe30388fe80b3224c07f823b00b207d4481474986360b4c371886710da1e743d4873518b515fe1578a4888bf05b463341f58e0e1c0c2bf845f03ea1c6618d82d304820d2443087ba83eb097c46988d70a2a114c2638b6110ce21943a987b503e9117e12f88ef121a237c22f851508a6131c18d82d310ca1ec43da87488aff129c2bf886710ca21b43d887350e3226b64d688d48fa31f441d34a49894a2d7238cc79d04be23bc46f831b05a631dc13d8b7d059200d40b18c79193915fe47f88d504ff0c6c5ab405998d6240c22e80ff04761c1c381827f0afe219c432886d0f3a1cd402c8719135b0c6c3cfc2d318851c6638388d480b31ec412f890d11be0c6c169834b04f62df41648129006a058c02c875918a61c722bfc57f06362f722bfc23b01fe1c1c381845f16c2235a22fc90d15be237a1f3c31b0dc509fe11d80ff0e061c1c04183e710da1cd465688df002e18ec4368735195a219412f849904fe16cc2eb85e30e32237213fc86d0e6a32b446f8869105e219c5bb845f04fe180c2bf471991b605b42b18b1084ff19c421a83cf070e0e7c13f457f90da1cd465688d70a2a28ec52488da88bf237c2e188db073e0f3c2c783cb080a109422843e78e061c1c1f3825f0dc61b8450685150a36235c48682d3195a32ac32287bf0e8a1e743b68ab904f6011c05a43e78e061c1c18d88d716c2237a13fcc6d11b506be24c894281ff08ec0d786bf0e32117c48d82df04be03fc19588f104fe1e7a07fc91b113e0d1c16f825f01fe243c60385150f662ccc197832d10b2214c42e879d0f2226ec404899d04f62b044138163008a24941f38cbd1359117e0d7857f112e117c65b88e9192e327a22fc32b08bd32de22e84a719712526323889a8aff06bc16f8cd31292219c432879d142227ac4ce869f0d8a05842bf85b30c0632dc4488cb1113132de0d7894910ca27ac5998cd3199e0cac65b84aa999f06bc4a4886513d62ccc2658cce9293224c0d78cd319a20cac3d9894899a7136c58589ed166533460d788570a2a333e47b80ff86561d6c22e832b01fd07d626684b903ea12ea0d7c901120606bc4494ccb8b9218842c844cd899a332a524c16d149132b618d8ca185a62f620d7cca110ce284443687350f3a08ec34f85c7195a0cac16981ae999b15c43e24ccb815a12ea650cca110ad3326323892e825b04b4663c7450ee933162a683f10a9132fe071803f00dd32b646a870b11fd32ae12f82d317b20b243d887bc99432efc48149658b7e065434f896518112efe3598c0c85bb097c16e8bbe98e30fe44b74c658c7623ba55cc25f05ba2ae2510c25f1441079e17086c503ce0b1a61fc265187d304618d8a0a847708ec4554bbd8dc60cb419786c70d86151c64282e107e625c24b3c5bf032a259c34f4a0b85b22f6211dc23b120912ae26d8bbc847708ec47c445f920e))) (q (q (ReplayFast.packedGroup 6 0x1f82711c3cb084a0f3a540ca81005d2df63cd8b7c9c43171c2b589fc9c3f16fc5b64e1d88a6099460b4e1b8ad6169270cc6470dcd2c5e1748b169c2f145426585469c2b00240374e138bba26925bfc48909b62dfa708c2df1069383e16c87f49c1b01ac152828e9c170b7c3624e09864236220f5c1ef03d606c2703c5cd0b5938162e586ac98571bec6154e03856228f2534c4a514d129de53b86c49c0301ac1484dff80060e326fec2a5093601ac5e4421386960d4410982449bf717a45c549d7854e275a046c25d053501de03b808c9bf315a40a685849b8317042b28dc094fb195453e4df7908226ec323895c843b194c370821d1bdd37d650d85829abf175c6af4df3964e1b826f8c1eb048937be2b185a29bdb182c2b28ac90b0a0b440b0828a9bd7132c552481b8642158c2dc81951036168a5ebc63b17ae2e426f4c25d16570ba459589589bcf132c5328de58a2a29726f1c60312ed378606b834a9bbf12a42fd4ddd85d2097413d4ddb89ae13544b74dd985da375e27286c69bab12842ac4c91847232426e9c61b047e19ca6e8c5cb0d51373e2bc838e9b9b19145e84dcb8c361b140f586729b9305fc1484dc78646194c3704a7590ce21943f389eb08de1b0c1c38a749b8b18546db4db99b72210a210c2d90d89104e20984210ce1370e0b0899695d3171c5744dc18c0a26ca6dfc1ed0691293e40e8a4e9b7b182c2c24dbb89a22c7a408c61510212de63038b789b7327ac6dbc4d10d8536d66ac834a9b67180c3454db1814e02a401e80809b5f01ac23f4dad8b0e1a5413e4ce5879a33941e74dab8b6e1a7a6d4c2550d11369e30285fa9b3f0a3c14580ed1b3d36961458da385fa0bfc0114da1851e0a2c2c8859301da10246cfc209004527d610989f49b3b17644e24d9b8d861b1c30c82e30e7d366615382a9002d365e20580f10045317622c8c5c818b130c35d810b01c203126cac44f0926155a6c9c5d5034216b26c8c3ab0b61283e38582550d2114fe29f86c70a6f14ec29b8a0e8a7f216442f8a110e6a1a8429f834a842b1b8450680fd042a25526c7c44f0e2a15826c6c3ab001d362e2bd8a329303252c4c08ac49b13097414b4d8791fa31144604c91847e25c239dc053025635dc172808f19221cec0094d85908a1efa6c1c56b0ea5360620183c89aff1ac46bf4355860e0d54073828c9aff1ad41a24d7d81d605126bdc48f186d2d9e14f8b6699c3104c67046cd85d21b323e8c38b07121f426bcc16b02ca25aa6bbc16704c209f26bac49f15f529be53784729ae7127c69a4d718bd61aba51bca37133935be30f8d6d85d61b126a6c4991a9935ae2e086a49ad31c1467c42e585ca05bc1404d67908226ec3238b449acb147c371404f85e2013c1404d63888e1a1a6b0c32512e1357e38386a881fb03ec07e86e29abb10b41ef4d5b86921b146acc9eb0f79355610e8d549aaf055c0a682789aab08441a44d5384d2115c3e24d51806625aa6a7c4d10d8d35363818a229a97114c26884709a931c3c5114ac39586066a6a3c2e504f207a60f483489a8b136c5994d438baa16b26a0c41d0b412cc659887bc9a7f06ac654c2e9069105a60b48ca8941f1a84507834a9a7b17643564d3b87121c9269cc6e3141a148269bc2e900a6136c13d879d10b22a8269ac7110bd21aba699c713093e1aba698c63b131534be34f8849103a2db2696c3770719041e1998299020e1b8a636c61d18da34ae1fa86c2993b00d405947b785de327234cc33300ee0a622c0c7570d321f1439989d1108611cc13e85810d450bd617a87290f6d29ee3858a7a9a53138c3614d2786ea0f62692c9ed1615347e2298d1e965b1704596869c85e71ca43db82f29a47136c58f4d21893602825a1c5c31685347e02987a09a2f16f468b4d1d8d3e20cc4204d1b85a221524fec19513fa20c268cc56b106621044a64d178c7215ac4f14bc3865e2f0a68ac6430a321b7a53bca7710b1344e1988bc70dc1344619082969a1f21044dd8a6c8af327ac2bc86c288db11b413e4579938e1f142bc846e9a1b1cec0084d0b8b8a05b4571cae30d3d34263898a1c9a0f16ac682c5b10cb20692681c5670ad21c7212dc1cd03a2088c12d4d01832a06c267fc70f19fb17a467c4835906a09ea67dc71319f3127c353414781520294086814699ef0e2c1c4896a99eb20cc4294cf3898e04842a44b4182de2d02678c2a919df01ac1464ced803e007431a4ceb861a0c3c0114ce988a6339e263871e99cb0dfc1d74cdf91c60c6446847a585b21e92669c1850b2131de5c88a1b10552d0e2b28cd316852ca621d8c770fbd2b66176812706a1295e14c8cdf063e1d2a267c6c50d860bb417583f1099d28ce34a827892d32a6c5948b90822304440a147e187d20e323e9ccd30b051f460b389688f930bbc30f86c48f2b15a413087c48e5718542b185b50c7a1e5436f872b0b42295c519881915fa0fd450d89eb105a265c362867101ba07bc00d8a1f0a721f8421d472b8c7a1e5437086df0b6a158c30a841d0e5620b44158b7715fa27ac4cb858314561b0c1b987d107ea05343e48721071a115c14a87528e5718f43ca86df083a1b8467281090b6a158c30a86710e961cac3ee87d315b2160c409885b0d860fc429c843a95b310741b983a68f2b18f42da85630c2a219c432886916ee2bf44f5882f132e) (ReplayFast.packedGroup 6 0x13cc5474f43849a1a32798c8cf11c20c647984f418632236a79fcaa51e5d38d671a88ae9e7b0a8c146422b845608941054813927e204c76f4f1f823200ba6abc93b113e24b46ab89328e5b1cb447f4e5b9cb63c7c3614f3b9e7623d272dcb331cb53cee4d188ec81df03bc07882908b4726542d14f39891a21e272bc7011cad3cde16c88d29e6b0b7c16c88a69e67158c4084f31919e24bc49c896511413cbe463878311b53cb64ca828c9e5726541494eab84663aaa794c6c31205204e40988491db53c9e6d182909e4b0e740114d5792da2bfe57f89a28efb355c3be423b91a208ec49e4eff919a24ec77f889e88bf233c49e88a108be22e211dc937047622ea791cd8711253c8603080429e3f181c4654f1d8c0e24da610c56b1842268a78dc9a311b93c66016833e9c7338e44524f0f9e1e0f9a78bc2a5051925b60ca896c9d6f097475b4f15920623fc39588fc998f249c663893490c7218c3624f1391b60ba44584f118482236a787cc4918213c2e4318f0b124d3c361c084c29e17181449a4f099252260449b4f0799b2224a782c6e11e0723fc31e88fc9e03233445f8c3310e53bfe22f88b69dfb00ac01683449497097c5254a6f94de1a7277dc56b11d93be631c8e209def2d744604ee59dca23aa77ac2a119dd3bce4d188fc9de3191c4904eef8d3a24b26cdc2a71b353bb6153828a985315946144eeb90d220bc31d8672947f28fc2c14ee9926a24e4773cdc1124d3b9626d89149dc70a2c14882a500e13b862b289b49dbf240447d8ac511fd3b7647c88e5091621e276dc69d12013b6626d88d89daf24bc268890a94ff174453f4ed58e2a395a527c5b7149e37ba56fc5df1475192e1938ade8b47061414f82928327064c32585a29da710042038560963315ac58c4ed184aa17540e74ecf88de3b3622988f69d970e441e483fb87f60e12638c023132a31c2764c179041d3b1e2e08b5312b52a162278a849d8b113c2ae4ec389263ae2136c26d10653b060c08292985b173c2d640ad815a30b275fc22f03493af654c83c89d77181c4814eb98b9a39a263bcc470c0a31da75bc2df1c163ad638c82c89d670e4c23e406f890220f40374eb18bb60722757c249038d3a2e32f8e8a9a8719546a147a180a622f43d088e09d5b0ba41a54b119622210a755c2250d193aa634786870406095a753c7790e853a9632a86ff0ddd2e6e1208b9a9417171c44d49e985b2282c4f487bc9d4727ac5d64ea183fe09626a8c4971cd611fa6a3c9ed0f05198632f8661005d167e125868a842f053410b81e30b3d32ce3278cb298e3019c1464995860a26523bec2e91aaa0d2413c8d470356167e0cd877d02e50856190859f0ada35420f6c2e90f7e21644338ca90696256455081ed042a035c63841118ac204442ab4dfb893237ea6a8c2e904ba1b84433886510da1e743d489eb0e6a0a5c14c8aa112b2351c13d8d5701b60fe46a841dd83f607726edc17b0b252d7e3238b5f15a92c3658682c69b3705e41454cd192ba24123c7c843108227ac4dd8cd11bb61e3c3218cb88f1f0cbc64f878f0e96366a6edc8411376334442189eb193e1b8c506851f0e9625546ed8d9a8be717cc25c4e9f9086252a74ec31911810bee32388fc85f30bec17c80229d3717345404e998642235274bc38709092c4e1458b1305212cee2b28ac90c162cea6dfc1f31b7d07a60f781e89d2b3a5444c85bf12413a562db85c511353a4e49385c511413a4648d84c7121d3a3e0f982f28333115422b81989d1b174c32b8e8b875a16ba744c65514fa16ac1d68a269d0f158c2db85829d0b13d427880229d0703a46774dbd8aca36f2740c205031939fe10382909cfb13fc3194e7b830a334c2c984091b3d39e649b832111bd39de72a869e8627081407883129ceb35642104e7380ce0a841464e7189b62a925cccb990ce139367268a0a9cdf08c40d24e6d801600241d18021031939ae27b84fb00452b8e2e08ae29cd30e7c4a1858f0b2620f42058207004535c615687111ae1399e2ec85ac9ccb17242d64e638b6e22ca730c5ed1c51397e16c8d4e8efb1df43bb4e5d832a065c0b84e5b963e22d272cc2eb047e0d2272bc1410abd395642189eb14a5327625e84b902063272729c565129d38b619d8e2c9ca3094c1b84e4f84ca253a64bc68f0d1210d43018c969c9b35643c14e4b90ca2572724c07b001d391e39588b49c8b00e40594721968a298c210420f833e073206fcb231549012e26d8aa510b620944c5898710a61e44417885916ee2174305856510222b342c286710ce60e240a781e3086e083c5fd89550f121f5c647872103c20f64058804b099a0b8c2a080de9c8722d431d88ba9c83108471fca6307cd206e323881a9c7b09944524e3b99ea1b0a71cc8c702da223271bc8cb0c2a231a71ac8a710e22294719c319141512ae25588e909a2241a287c4030a1d326621183fb08a12c6664c8b189c630cec19e88e105a6233a717c3af07960f3420083a29c5b0ce40174e2b802a0742714c015039d389e118802e9c4b12ac361445f8352117a3d0c4530f412d0636d8e24804b09bc01245098c1e2d02282c505003e142225fc453097d117e36d845e93fb16fc4fe47a184be1e82712c26f08bd009636d80249a3f097c68f4da78aca369a65dc62319752b6e2b58ada9b2719646c947e186ea)) (q (ReplayFast.packedGroup 6 0x3f2648186b71f912c3631e832b0dc221943d889eb10ce0b7c5864fc991823f2447e503f91fa23fc44985bd207d3f267cd88ab120a408c7e4504f96ba1c444f840719206230446a8071209e417482f88ff120a03fc31c8720961b2c34705505f926224ac78186070e4141768159058a0b70ac435750598e1e33e282bc1ff0d21415624f8b8a80e301c447e4d839b062a82038c6b700e23ff2829c2a9043532360b08c8c9b07360c42c50518562086a827d02b0df233e23d9c2650f6530f638984a318792c361328b0ca09b1be4353504b98521f12824c8cf1172247447983191441411e7198878a08b1ea47b84eaf923a245448b8eaf123d384612f8e109fdf3fbc4824ff19fe223aa568c75303d91ece0f687a915a1038e3d981ec80e3214c4dd9027120900fe01f80e300e125e634b8979051940ae359902a98ef23ec45588d518ee224a821c6051161410633b846ea05740ac47e503f9f7a25ec7914a958c0e2a5281ecb5d114940ee49a863d127940e6491863d12513d9e4dd8f66a06f233c479893d123a221c47088b91e9228825bac2a316e93d9e7b38928a06b13ac24a847ca05720b42f1902aa06707fc1008290a063127c6844b9997321b0a54ac891152a234a817cafd156d40ae81586b7120940b657e8fbca0573fbc2f4882ca053056400750278c8e3de2812c32b117d408e3238904a04331a445d501f9de224a275ac26505b2108418c8eb4905308e43208828a03b0174007501b9802230280cc8fd0c7223fa78cc02b1e313f561fa8fd4a02f22c42b188b297d715ac5f55015933237ba809c923118e39dc46d5011821e04640534f2f9e5e1b0c3638e370c2a0b6446f4f2d853e3cb2807c4c51f8140361278366a017232c21088dea0133e6c3614ee79dce24d2803c8bf1f723022416c6b710591fe63fc8890a00b00ac016865b067e1bba738cf3f1f023b94305842111a639c446c4f919ffe3e443625003827e1572800c2ab06dd3ffe79a86c49ffb240c7cd88d51ff71e0c4604ff9903a20bc3208def042219ca7fbc38713010a5614a87c49b872ac446d4c1d983a0e9a5afc60509922d7c7758867031e08d45bb8dc3038d20b6359882c9feb12841528067027a2f22416c82d12093abe3958918833b06747574fef9fde23ea7f9c32103d920b641688fc9df3039c074828c905b20b447d8ef91fdd3fc6477872b11e53fbe47f872b12053fb638586d906e204ec50c4feb893636ba136cc6304da1c7277ccef9120931ce08e8c729fd3097c4194fe78c520c2436c446594361e6c2324fe5853e06040e34ef98bda3be27f1c2d306913f8606b82129fbf137c30e86c29fbb0bf47af4c798c3e31e27edc71513b53f66464878311b93be677c89009faf21640f68d6186463582208c4110b413f561fc85829bc3213439a884313d60bb46f086c69a5727ac50d861d1a563a1a6ebc2f11bad35866ec8d6087170e2c30e85829df33be447e4fd3942233627e8c4191a4d3be62d986471fa23be45a786b311421a7c42188491082286c4f5881d137636f45f38aa515922b6c10e89a303de0fd406e8ce29bdb286c4f58dec9df3191c77c4fd1905a191c61485b30d3e212440e8f429f9f1c54542c1411509050e38486d881c3042c07081429df306545274d5782da36f2416c5e71df21aec2d9882d0bbe355a416c5df0bce16cc35d882c9f9b191c4644d578bce355a710c95d11952e6e4128868952b0b645cd482d9e06388454a869e883b104c20e882d15fa2b6a54acf031529388646488cb1c4222326f1c79b13d6382c6f1899c9f970b7c12f82c69f930b7c54b4fc78e9a17ea7e2c65b0d193be62ef8ef89f870cdc19a802e94cb29943704c71854231c2123c74b0f26091a7e0cb530d853efe1958cde9f7b224c47e819514593eee5aa88d49f7306544484f159e2a23ea7dbc4330cc53ed6126836c9e833d044634fb3849a00ba7d8c8a902da22427d7c6e3148a39e27d6ca4511fd3eae52e88da9f53109c219868c9f4f181447f4f43956e226232ec65d0dfe3d0a775ceeb148907660ec815e96473c0c5914f479e8e22827d2c32111b93e8e3a685fc9f430ba4528409d852202741454f9f91f6241440dc8fd1126206c46a452f805a14ba581c1950c7a0cac581895c9f3b0c6446e4f9b9ede240a71fce3f0f053e663c18a6316893e5e0ca8b869f2b1b1c79a88a5154222f27c9cf351f230ca44524f8f8d86181c465878311bd3e3634f884313d63e2e36389029f132d4c3634f87892e36ba7c2c8571ef5355e466832b1aad3be649b893b12623be44514f8391962d0445a4f81919e231426d88be9eff232418d88dc8227046c0894f7d91a224f44718f1d0841044e08984c29ef729144654f7991aa2d144604f7780d235427bac10101693dce4808f3911c90ca617488bc864f0b241658327065207544ab4f719182235418c8f229cab22fc4778e5511a53dbe47c84db11c93c0678088a49edb3a9c0b84f6b8632237a788cf11113126864d0869e807b00f40074f698632234a7b3c95d118d3d9642b88c89ec705dc0af4f618c2a382a7afc18105153d7639588de9eb7382c4574f59865623027abc42d07013d5619088bc9ea704e46c74f5185be0b2a71ec25d1c793d3e56a88fc9e9b05046c74f4b8656233a779c32b1de53d26467831b11c13d1e0b688b89e8b) (ReplayFast.packedGroup 6 0x2c04046099202240c2558608a27312ac4814ac980f604d45d74271943636f40b3850913d615945528ac91faa09c417887c50e8631746615137885210cc2af513589320e7c41e4e8384461a2a054c06d0552127474180a8a26741542c78227077a1a1a82ad0550b1d2cc6174824116620d2269fc2e906422a840f6885f0f3a1ea439a82791a7e3442898c7a903d944be4668e11116d2d463848d9485330c845a840fb830a0a7c14540f981f603e414c4a3f8aca181451f8a44952b2a544774cd3893e26aa55cc5cf19a503de07b80cb157144b630886130e8534a630c8d28899f133c4a9512b82fe1642535ca6b052d39de45f89451ced44a62dd8e76a24f230447f88d511f6170473b5001826a4002707c48715f5356616c8e0f1ab21b22892c5d915c9448e13285651c752a5654a88f2a1eb43d469151218c4a1a2a88fc8f311de2cb4475511d8b9216aa1bec37d122d446e0ae81a4967f38ac0ac81a68c133c2c4a08b3e847f08fc3045119842e0b1a87cc5c11ca529860eb8600909f213c49990f91245213e4278a61113d36ae4768dab11d541ee00a907aa22f294448c511592f625b275ecc991d790b5616a896ea227136c7ca47a385a61e8a888cb1f1205443e46585651fd1443647f85c111f5025e1b6809706d143fe74a869e95532aa487f4d21802a348266dc49b19b5442e88088faa2130ec434551078342441600a81caa207108446a51018b6e23f287fc6a1120143f674a8a78a1f7005467250f98b8a227273fcd971cfd0ade15b81c89bb7179c6ed50f791560b7c46050af8b9a42ba539c2ab14e51fa63f4869e954f2a9c47d49858bf6261443150f58c0e216c4128bea8247048c5fd4f2993d63ca2554caa9120543ce1fa83ef0a8d43c62b28926a1df22d42e088b086b70d6c1b08db09eeb3dd416550ed84a206040e850eb886a2b9a874c25103a2081c34550e7854a39ea872c9271172342c45050e3926a170449350e1849e0d9c0dc820a9eb73d6c46250df85d2268286ec1a11859436e1d583c4a15b04a41a54c318dee30c23adc2e921591b3617486cd04ba1d6a52fc49d14bd43665bb8a08a1ab178c86a50d78c2a23ea86ac4991cd1434e24c89e0a1a338f442c885f0f3a1cd471a82e904f1277e24c89de9353178c4d450cf8e0a1a9a866c6030b1e3c2a865c2a9149143267888348a0b3174482c50c7834600ba593cb270dbd431619088e0a18710bc21985aa9e271b1c30a8f128447089c11185ac845b08a411685ac98ef31dc47f50c18e2635d285fc5a90d1526362168a27131a16b25cdc5fb17361b8285ec70713e53e9e7d388fa9927324c48f442d8b62389c2d5442b885a10ac2d54e298bde0ac471450b3a166221a85dc56b0bf942e61758cc2a16f25644554bab97561b8a85ad0af0b1e0ffc01150b39102220c395887e9ebb3d7446e50b181fa0d2a857c593040e163a856c25d2139391e45988bb1172391c4584b2396461b0a5eac2ad0e222f52855c1a7039d42a65808be486fb23141be88d8a14f1a44343822704ad429636386c50c163b92851ca071f4a1b8a850c053011d34de12e8d36a13f0f341e5840108a12bfe14c8c3f1ea91cee245873a95b72bfc56d5043a08622d2038c69b0d7601c284ec75b0d8d19de33b871ea1370abc10d50998fce1d4c2378d3b84d2099c69d50978dee2e1284ac05d00f6010a7f8cff111d9424e021905300fd18ce00f801d0c65424600e8187131d423e3118b94a11b17941538e7a9b4b368c6d2828d030e019c011508b8c723c0c49b4ad1863a08e41a7421584ba0854568487d90fa1f0612e8a9e8a730ba41a887bd0f8227ac41786cd0a7219d252fc2b114bd422639a834ea10f0c847825085847219ca841c4a51c053c5678a890495a309741908ad094b317a452c5081a0da216283fc25d1c753fbe47e86b31fdd3fc67f888f4a0fb21944f588d51206294c47f4f5d9eba236a83dc1851b4241e60e881cd0446069a83bc56b116541d61de858ea0e727ac7c74aef938e27ac3e28aef12f11e9646a87a511253b662108ed90d85205e2da8b91102e2ada838c2ad0bde1aba837c5f51f95085610a8d10a0b717ac82d506d84ba1d4a835c9eb1f4141a65a089049a6b0abc2528d3497430ac45d050678bd212945c54405880a1142832ce3f11a9418e02a84708e83193c3a04bd78c0a2f5a739c53500490c161828e7292db16f44b6432784ca0c9a3d9c3210f653ebe36d8fae905316d44144ff98b6a3fe27f3c5b70439064e2b581929d13174c7444fe5849e3f927a8c25f1ea139f62058e7c9f7f0af47df4fd18e163f9a1f4c3e91fa1349e1f48d269b2f08246cb506199ea2cca715c2ab1c5501c603889009ddb061477646d58daa2f3c675505f830e164282ec8fd11823efc47f8639207d41561de86909a67014c43c40718d6601c2510c8c111aa23944558879144223e2608c7831ab2304239bcda1030a07440e68249034d0df67cb889680e340ac038837d054634cc481902b00e20df41518fc920aa23f47cd88ff120a18f4460873712b936860bf8da0a0ab40ac03889a506f93f2637d86a886fb01c47e48903205630f471e905511fa239446088ff115621e416f805304f61e644dd86b706fa241282ad02b187a38f482a88e5118222ac482887906560b7c029827b0f32258c791849f1ae1)))) (q (q (q (ReplayFast.packedGroup 6 0x25e04b820b99ca0f2c84f840121da008a04bc5e70bda17bc1ab407b8016005415580a500ba025c539813502260254040806b00822a1c00783ab0706082c1ad85ef00f50d6e0058a73002a0aac052805d150e01040358081012e044c09a8095001e0eac1c1820b19ca41e439b81810046112c304420b80e220b4062850f19c9044e1058097002a0aac00580a500ba01ac5398041022601c4416835b049e008c21f83dd079e101c062435b8416002c00a82ab014a01ac038882d00ba01040e78e2b02b2003c0c083a91d96008a105c041002a176c1d683cd087e008c0cec181049e38aa089c02d001629cc09a82ab002a044c2f78a5b06b60d946cd90aa8227020400580150556029402e806b150e01ec089873706ad044e155801504aa11140e78e2b079a05641d4800e80f716cc2f385ed00f5025e040800b14e6048400a82ab014a01ac0228a870a22025c602842f084e16cc2f385ed0bb617bc41683c7070e24fc48d81130d3a3bbc49988f1127224947488f328227210c42589c710122a642a484ab11e5025e0058a73026a00545438090812b05e40ce802e812314b435b853081030054155800b014a017403580410cc2003c1838a73026a02041d4802f04921acc0488e61045e29ea048c00b002a0aac052805d00d60104330800f14e604d41d4802f04920eac1d28a8701220c5c19c8a27181a2d9c71481c702c223ec049c93f228224ec4998b63125902460058a73002a0aac052805d00d60104330800f026a0ea40178249060e2a1c04b8707127e02440b081852285024600a82ab0016029402e806b00820252040c0150556002c052805d00d60104330800f060e2a1c040802303023f941278e2b0bb6069c11485ed041600540d3802d080a2bc471585b30bce17bc409408187220f2c1e385ed19320e12020c2ab00ce04ec5e4400b8016010403584811fd6101c7964041812602042f7882d0bda179c2d9800b055600540208db102820244541807b927e246c480869d108627ac47d88ff120618547124041810217bc2f385ed0126002c1558015005601ec08c813502362f2402280670082008408983b507760ebc1c183fb140213f472b8f149403239450086bb0d6a1412500c93f098a16cc81585051d9a0c1c238836b0fc6271c37a89bb108630347c2869d12750fee08c8041081a18bc1838367038a3b8a089c11900820114089803d07220fec1e341138232010408d85ef0bce17b42d9800d0cc235ac49f8a01078e3264201811312362cb6480869d1086271c4728a999d9a452c2384a018cc224fc0068a99151e044c59682d114012cb60bc8ee29237246c48c891d122a12ac5964d6b88920f1c54785588cc305e404ac3071dc50206049800b05560054040802b026a1cdc6fe8095001a38ba304c3571f923c521abc93f0c110256040800b055604d45e480150126019c0158ce520f206040118119051211243aa81611bfa1cdc4f0893f22850206049800b0556005404a8bc9228a4534330802f180a10c404080091506069c0e7825506ca0d5c4a8c6ef1e291986005914501260aac00a82491c56073c0bc913a8127002c15580150bb63a2c049802f075a451404ac05d0101024e2ed82ab002a3b24005807b023204d40078bc90756019c1e683cb080201064ca900d0045002e155801512a2176c764800b005635ac6c889948017005415589510bb63a2c3308093012a126c25084a5005e0eb4020899500162a24149400b932a176c745802f075a168c040800b15060e8c1b883c9088a1c5a020c9510bb6005402083be9d17068412481ce9b2301ec00783ab1d9535ae04989510bb60aac00a8ec9012a0a4c8a3802f00f60464007836707562a260db85b0877f0eb41a2c43f0791010604989510b4619842ed82ab002a3b2404a849b094212941c88409080e003c564804115060a3454c85db090e0b4417b8a89039e06841a2836f0e2e26241df4a8984aa0924500802f2186130a2d1ca890b4519864a885db0936024c25084a5090e0aac35b8661052638ac1688307132a09545008a89873a2d1a500d1511b22249c49a8d6b1271198625289510bb60aac00a8ec9093612842438161030a2a241688307132a198412481b71401198635b85db039e0684330833b02363a947748d91895623ec47f8b2d1201198635b802f0cc20eb421f83c9070e102434589011dce12ac8a7911f10b21f9c7674a8981260aac1464a019d1600bc03d8d91001d25461558093051a44f435b80150556453404a849b0942129424382d1060e45240b08edb12a2095437f8a891cc2280419d8a2692a325048a8869d1dde24cc478890f1272249450489511a9d3b6e35b85b31db6454642189eb1206453e25586c6a293024c155828ea27b00541558093229a44f48a48293060e3c528a6c5e70e6d45261558093227a06145418f14a27b0254155801504aa17b47308e2b02b2452489e8994a27f0aac541513d830a126c04984a1094a0aac00a8a831e2a17b4225913f02f206141e48387081244f412a868b039e08c40d3514b8956131c4885149a156451e01680290492073c5138366a28b0aac00a8bc9079a0f2c09d84011d8326547608022a27f0aac00a913f039e38ac0ac913b834e00b4014913aa28723ec48091419b8223fa89fc25505562a0c8738f14a27b2504409513b875e) (ReplayFast.packedGroup 6 0xd164818f6f120a235460888c08527068c127823111821acc48188f90526239426d8c1111a90a4e47289031182093c34b845709b623547fe8f991c7e216428c851b0f52321a127c9050d6e08c676688e48347337c7df8f5482bb302446040ef97da24f2072c9090c16244201fc5d101ca05fc30b815d223a19ec353849f02ba447432a85d101ca3684006817f0c2e188431b86230102263c30182a901de269447c9135120a068c01f8903046214442618c0a84631b7c43289eb159e23920d1c2911e4e0b444728f7910ca21b44f58735159e093a0aec1a30e1e05720d1c5d101ca05fc2c983b30d4d0576072817f0c2e188430185d11b420aa44c781a3134a1bdc33d8e65031e057489a8e9b120a23e476e82930d7602e489c8c0d04620c5c371886b066b2024117429391ca23047df8c090f4e27ac567890281cb03942e88249872a0eac5a38292845f21e447c8aeb11a9043647084d111a503962e8908d01ca1a9c149849f076630d42e8800f211a039414986a90d4e299c84889a5211e008c03083b3075a0ee42c98283065200bc0d28ea9016e29f431b822f00ea04640868ba901e6092435e432984462a32149cd052239093e44388e118ce233a072c70f0dee1c0c2e8800f211a42444d280e50052093c00f80b7045e425403a8119023606942d686371aba076c11886bd0176092626282491ef2219c3d48c3f1181093e2e89091049d03962e8909101ca093e3188b9681cb003c03086f70e060394154807f008602f405f86bc81cb018414680e52125092649e88e31712247c4448cdf1c9908c617f82ce845f02dc79041c78d4e1c3c47c41a7927a40ec36f419d9c220ca441a418d9c7a2bfa09dcf5f0045038e6248ca0818f188456f408784ba203440a89630f0a274404681b3010e09f2062c711142902963e580050719027613080998ae61f1204bc2e901c50256678806b0dae33ac1cd84848127230475a88d481230e0c040c42b07bd01ee42188650dce1a8449d407387560e541e4405d804618ac5ca4041802a0aac745800b04aa3b44715802f026a010400e820703f208140c190e106e2404408c849b013e01cc736805d0b520ee4874405d87921a045fa4041802a002c12a82ab1da238ac0cf8041026a008c0c6805d20520eac1ca83c900f640041b8811901da027a03dc68516950176155805b1591010600f8021089606341ce8631217e0f22005c2ab002a002c09d80910bb63a2c76480930046010412a8ed11c5601ec0178135013e017404083ab205101ee22583bf0cae102434540418122005415585db1d1601ec02e8ac91502025c17b82d1002a02442ed82ab1d1601ec02e8ac9005e02940b085a30082129404a84870c6e197c48289011dce218c47d88531b8226ec7104097855601ec02e828c80f704ec049802301220aac00a85db1d9201ec6c68091055600542ed8ec9001e010400a80910bb6126c2508b471d7a2cda04ac13b0126008c04882ab002a176c7648041012a025c89f805d001e0eac1c883c8812702442ed819c8123010425084a5002a024404a80930bce0aac541882d0b660c1c24382ab013202741248367045e0cd419c81c7181a0584062409d81320c1c24382ab013a0a2c4168231181a16cc0b081c506ce0cdc062c0c50d3a4504420892120723d9a062c933125a24945af893a813b026418382ab013a07146bf83668127024404a83070276010424d84a1094a002c1558015034e093c1248023227e017404c8661001e025c1c880c507920e944a3809d02c208c435986b50a56303447d80c7023e0c5c04942318dea0cec1b541a781220aac5418e2b02f20aac00a81cf01220c1c0208099228e069a04bc30709420ef41dc8c99051a0e1480e4095860e04ec020849b09420aac12a85ed0d6628647f68a0f0806141a048c041094a126c25084870556005404a8045229a0a4c04b82550122398204bc903002a0aac8a68097002a0aac8a68041094a250425084870936240434e884313d608c2149c5b3105a240434e884313d6240c118c4ab04172a9447d41138ac626ca062c391005e0ea41a24091851a025402280a5036e002c1558baf026a04ec7608015229a0104250835306c2044c016823101222eec4a840a580160aac5d7829306ba38aa04ac0410936128425284870556005404a83a5229a031412a8e61031e240447e88fb0b6e2b5c4db8a2e812b04ec1058095005a010424d84a1094a121c1558015229a029209dc00b0556019c09d8bae84170aac00a914d0052010424d84a1094a121c052c0a50226095406241138556005459f81ce812b010424d84a1094a121c1558015012a0174017914d1d82092408980a58bda20b40524113839e389c062844b0d1610241e440c5814a025e35b8f14812b01042528097012a20b4017800b002a0aac04f8249228e0a2471540958082126c25084a5090e02542f385ed0149025600a82ab012a010424d84a1094a121c040873701490206155801521da02040114097802a0aac04a8041093612842528487013245347608097014a17b404040a59236250459640978942024424d84a5002a20b40408ebd001e0e446c080c48103005422583c900f70e44007404180160aac00a80a5150e01040358081022601ec1ab809700e220b410543578226002c5398135002a0aac2ed8e8b005d)) (q (ReplayFast.packedGroup 6 0x6262f4818896c7407c7a14b5f9216114c4764507804200742838fd08e07409447a40e38346230447c8879115623540718a5c83131c0c35384990e061a9c25281888e67145461741898e061aa435881890e662e1415182931f3d1cce3818cfd0d6a1acc0c482311c7a304c3ab87331156239447b88f90ccb33a443c402b805600a43324b1d8086003a41ac4c711ed11e619d836c877b234412f88ba846f230447e832b1c3107063d4815c8313177438186a7077a121c5af85dd0c4216440b0858f070e1c0c35986b5106a1aa40e08b1d055e0d6471e86d9098a11e40c4823116c623948209077046e23e25b1c877110215ac82043bd96be1774310859103fe163c38184fd0db21aa40e08359077a429a5afc6210bba1c0c82a86a6963b415458e85908fb310640eb878d0fb2009c28f83e8967f050438a8370965b177c8474a23849a0ce41b7435f8d160d7c3434309861213f22d3c4a11e990c261848e50860b050438582a1060e0dc41828253143213f42d3481f828212842b0414389f2050a091c5490246151a2d3c30703a31c3436c41c5854e061455c81d10406071212dc067103d07160c2825a8313177430b8b4b14460ef41d990550d0e16c40e281ff0b4e062258ed13303fe095a41ac8350c42384c38185dd0d4e424482a913304ad0186030800e8c5b18b482f4a2b8a4e28aa582cc7d05652bfe1518d5e93e31c1c4f8442980e60eac228842918752bc61b58371044a0962531c5e300b928ae294802e8e933c3423e442f885e2e7a2d3c00d001240a42d385908c7f1d2436144118b6a18fc20886708a1f1efc42c8e591bb2143a3c5c6e114c63ffa374c85313761ba448241d3855e272a0abc56307122bf42298a2b0c7a1d4c36f815710ca1ed43a68c7f00721c943c586051dd6262c0e981e095d715ac12e8676959f1454592406380c6003a0d3c1a7125d28d66db8a351a95194e77c8144865b194c19686e095971c54801456d8ada3142564c39f1bb507de0bb81f71ec52a461d5839307892a367b984871d7127ee2c8858f030e27ea544c06d09f611fa543c63b11112a0e441848d11dd2a061958a64948f18542688a46885b430c2164a7f8b9e39ea53dc929122a1454484411b823636c2533c19f02bd07160e28a88868716b41a1866287ff211c35041c9853e04ec20483ff081629ec0e4830714ce0a2a52dc70713c9072609d8409081629ec5a3829f14b6067c0bc862f0baa09540e44a7b80ca120a52dc13b08120ffc52d4a6782f2296e59b800e82770a7c5fc8995027528a64818905118223fc3c788f68947128c6a44a2791ea13444894a15875a2fd24a9c3f112a5280635b88f6936f23ac2e088ee856f441415b498f84ca23024a8c47d08fe0e6c03680229277124c4a1491b91ba16fc44744278942005421348358c422952409c4970791200e2298e3a8f0b3a147f5475d8bce439a2f9c5f30d851cde0dc859284431b7c11086e28deb0a84183836a8dcf17947e446e585461c4c35745538bc61fcc1cf89a91b320f3c2a981ae8daf18e447746858546272a330c6151759197e30288ea8c1317146ab45a38c260bbc362453189c614b630886c28a1f34a44b742f584fa09e406c81f305e9142e2e785b0889712f41f686c283ef07dc0e5412d990a04b42a4443f898e114c11b4427889e17b41e6440784aa17b45ce440184ba2c121fdc1950dc22b1c4338695205d021e623816d010d0f7e24c80c487bb0c8412e8096879313e423f43bb892613e44a140e5854e03921dac8f509b624f21d7ce7518050ea661d8e6f0b610e4634b827a871b0f5432485fa870b1c4c24f907086c30a7c7ee400393d6271c2298d4f0d8611bc0f980d907ee1cfc394801b0eba1f34001805704e633341b04003800600dc6e74361938e326c04e871c838f12544fb4093812614440e380e5054e17444d286f7171619543778a7f0d723c644c6802907723aa20e3c1c71209024e0e389050ba2269401f905901260394154820b1716121c19ac33510b9071e0728093007e17444d281c7070a0d8447d43858552145446a88f710f230441c1c6bb11810d8604985d1134a0d845524365803a142a1b0c85306bb26ec16bca5d11a9071e36d82930932071a16ac2d705a903968659059159630c448185d1134a024c07288f9120a23544608c1110f103960728c3120b20d6e35d8c0c86af24f428a891081cb1ffc4728cb7152230c448285d1134a00fc0498cb71596240c2438357138e1f9c40288590a8e1b0c1f98f3f0ba2269401f80931596240c3f388590d8e07cc3f1879113761aec072845309720f5455285f111b6358437243578ba2269482c8093196e2b2c3ff8903090e0d5c35d8a99008a0a3486582d1163a08ba1abcffd10ba2024865822e868b28a46f240ab91f2240c26588f681270d146fd83451a9a240c1ad81c7099623dc262834506b617444d2803f08fa0e4c1cd80810d76068c47d80930156130c288890511aa230416c8356812723ec3058092838f17440e3435b89320d121abc60b17550d4e1bf8d06868b416414986b70d6244e2149c293219621e2149c2930d761ad482c91390ba22694606835311aa020c76e812b0a92200c4dd8a5d12090a4e82c803f0ba2269414983450d6623046068905182630ba1a2c5d1134a41648658353068a21e21a9d05911f1) (ReplayFast.packedGroup 6 0x1d2c6598cb887970e7c2f18499079e0f2c2128d3c8b2b190c28e8b4e88f713fc18684ff030e0a4427f81870a0618ac23d859492f725ec4b943fb9166222c36d88b50b7a0fea0fbc19f03ed34c6698893487f70fec45946ab893e1aac2f1904c9c33135c3a14e0fa03240fa6c3c74d095a2faa67ec6b51e1520de0b688928df308cc78f46ab906e1be424f86ab054e413468486b9118233f42eb8e0f0d62238449788a1126a0c6488a8d869c1f235435f8b509be7185421048378d6237cc24f904d0bd21ae446088fb112622ac481883711fd37f626a86110d9537ce24f85ef2099376e5a088a68e331c645994dd589a2000a6e7c2a501dd36d626b8f889b630c948584d9b9b6a1b1a55dc71504aa2aea6ccce6b1b292aee2278aba9797135c5e547c3888e366a06bc2ed0dc237cc43680d70f8514a62948d989b371bfc7e24d638d6e01c414986bb01ca3bda344c7151312358c3444d9986763a92344c989005e0934344409984ce02626c8c9890d15363630588fa9b1328ac3774d8184ca13026bfc5d3088a1a1a6a0c515186d11e609c847894833b5432e8a2a8ca329043288d40905b176c416413181fa04c26bec69d13da375a6b5c25d020d357e0f78dbc9abb147c19286e29a93134472d49e784ba3472236c57d08d9105624a8d4887df12544f34351882a2b441a8895505d625bc1f78be29a9b1bc457dc49915f534fe15687fe933f17744cf4d3d880a28ea683c7131351074e25281d29a0b1274356479582ce32643ca4bb18bda2e0a207c4b90a8e43cc1ba840f071e2ec421e498384aa113c2f684070d2218843148a1915262b2c09f843318e6260c1b64cf189ca01443f24ce99bb214c439f8d6119661b82673cd2b1fce25c266fc645199b0c8c3704cb78cc2232a503c51b140d329e28d80fd0a91000e4e380031a953286131804d04f93266349869708c91c6638c8fca992b1c0440f4c8d892e11fc653805e954708c455140e38db6038a5a8c34718752a5e35f8a9688231afc73842498ac61042006c00d0491205e2b1881686a700341a9438d8ad60e3205ece0f127d019627c8b50801f019400740b7817a003a03ec0b7001d016e02d800e80bf017c00740318062003a004c00900f92a5647688bf0dae2a5263ec4d11121319608688d698af253434f85bf113929c603484fb14e1314645588f710f2014c51a41a786ae069a5c4cb8911d93126862893c987f23f42de88928d933e4c3644c3b8f4a23fa61ac31913d1304649a89191196220c46f8f6b13d224323d2c90311fa1e944604aa3920623dc4728aa317592fd647988e7117e21dc46989e911d12b3e45088911b6e225254cced711d908961b8822506d52a5e7c084211db2234a543c3b5123d29263f3879d08ee323420040bf817e003a3c5cda100c20a323a4c39521b51ba60a08dd48d5f12243f246818d2e122423844618d261b0c2308582899b007431581830bce1642260c5c51ca508961128ea0885b132c56743b784ba158c2dc8c56868344c46c4423b85b226c20f0cb0112e5071e2eb8c3c83830abc25285d70d5d0636477890d126a246426589c700062a620a4c11d1319051e3e387cd0f0e1d2c38e801b03c2145c22d84cc81df01ac0a340c3922e191c48f40bb80860bea037c6b71fde010e07284990382176435386b30d6e34f415681c70e361a0402181bf0b520f32021c5d901ca070435386b30d6e34f415681c70e361a0454886831312067448186371b3a16c411d86bb00de003c0a480c3076e03bc0e584c508f605847ca804310b2434403a87a9031a238a037c00900de3d5c1cd83b703ee3a1405d80228477176407281c10d4e1acc35b8d3d055a1c6c341819d120618dc6ce84c101df1adc23e847f076e011435d81cb1c7a058411d8f7911c622ec0778b2a847738f4433886d0f3a1cd413e8e34838f070431b80e50bb21a9c69e82ad0d6636740ce86b7038e40d4275870f008a32fc7ab84c31e161aec2888fb70a4a10b40d18e3d0342089c1db86e9039608ec0b08faf10ce1e7413e8a97120507060728d3d055a1acc6ce85d90d4e067435b878b149200bc2d685ab031e067c0de83ab001e030c0e084eb0a4a1d220e0c6b70d4e1acc481871b02920ec434586030d763e440d181c110b1052600780c30d6e11f4240883d007a052435d84c10682047a524c3ad0b5e06fc1e68443088a1c6a3c5c1a11ccd067624e82b11a79039603880e505622922072c19d17aa1acc072819d00e21adc35d90590f1527ce2d681bd0d1d1e2e81b887911ca23e446a8d371155067607286b70d761acc4f98f0b150e240c3c58e3d152e014c0ce4a8791062a1c443478b91a623d445f8c6506361e2a543c889150e21cc3908874952f229c72188bb0e4222924f9c9f30e26039435b86bb0d662a5c48149f393e601c254bd0f7152d03960388d9d093e01c435980e51e161adc35d8bf50d76230403886b301ca23fc26e890310ca30164f58f0b20112a5e7858a9717eb247c4688929049e24f41da9122952f23fc48188c11f3618ec54b4bed86e20da40878d7c8e0b1c146ba4bbb8bba2e2a1fdc599114e222c45d8c9506420fea5d7c25d1a7d2ea67ae88e0973f42cc4444b9791c2412444347a191a621d445387a111ad2e5647788911a2e23b25c4c8811216245c67388b296cf2384469911311b1))) (q (q (ReplayFast.packedGroup 6 0x1cb489c40ad8f62314c2fa80ac88bf12bc62e814f1ea102b605682ca83cf15d4251416982d2128a0a9c1f11d4e054a0e3c1c7008e27ac16f81e71226353c47a41e7838e27ac35f86ab0ff9071e35b804712090526861814882d31e6c4f581691c1626743018c4c82d327ac16f85dd03e903461568bda808f079c06881c7008e27ac16f8d0710c5034602380d113d60b7c22f404781a223540f381c7082a12543d8879b05be097c6b88d35133a09ec02289f7008e209c2b6890918a605a45c7456d892a267a0b4c79b04f600d406689eb1bfa05a2023c79b05be097c13d899d0f6227ac437889b112a2e3c19580470ada3f2c0f1814f015a1c7426a87770d9618740b941e783ce27ac70586030946177462687c185be2df2251c9eb1b1a382a0f3c9eb05be218c35f86db06aa071e3cd89eb05be071c03881e709461f0441a8d45222e1c4448a8dd1055e21f241ac9eb0aea128c16f90a48f83128c0e389eb05be1f042ba90a48f8327ac16f8e0b0c0601c43cd88eb0b96313a251c1e7038e430403841e7838e03444f586bf04de0af45b388d300e21e6c4f582df04be079c22fca5111bd079e2518a9f10e9071e06889eb0d7e071c6328b32838f27ac41a81e70f360b7c389845f038e21ec156888b19a61f02445c2df04be09ec4ce826f104e31847d8487b93d6079c22f871305be37443e08f611ae627ac16f88ef09a22b4a3e0c9eb1a9e23aa22fc7130f3627ac22f82af187a37442e889091ec2243222fc7c111cd079e068879b13d6079c22f88e71212242c46b883511161f063e0887a911730f42ee8231161a243241ac6bf0ffb44e4599445f84be117c4768231182d117e4f582df1a9d079e4f582df03ce23b46a7890a83cf097c2b182310f8903464f5895901a215d46c640d188be27ac550831b12b2180c12f879b05be1afc4ce827b02c2363430b80d108ba118c0388c21153103464f5895904be1ec418d81e715420fe452580d10f361d1c4ce8fcb0bea1dec0a781730352006c3fe89eb15421ec418d8a4b01a225641fc825f004a1f1429a84af09cd117e4f5895915420fe43d8831b1496034412f81e70f363f2c3a3877b068e1b6c35f826f057a26740a788350352117a41ac1730c2a23fa396c39f1bc5054e2bd815286f30e7c249848086ef0ddc1bc436f849a1c540a08b3f06de365c75546e591ea375449e401d80420074286465392de0fb41fb8c9d08e911ee2df88a288db10dc289854688531a54236419183220a6a1d4c39f08f6120c036862b13fe1b62135c56901ab09ac419408f81aa0364047435780be12020d3c20501da008a0abcc8301bf037c47d414591fe2414641830f028a2414481815703a6069c46a41d39d321b820d3c86510d227ac41788fb0c2a2e445674157920a240c35d88c103463de4432886d13d61cd446a8df305b243220a2d031120a0c3c1d485d700e205140e991391d5e3fc42d98f0b1646249c49a8911125e069c51f815710cd074e7578a7b111614541ab872b12150516151870703a605141838d3d0516194c0148ea087532414641830f14b60ea435d88c11206301472543a9920a0c3c7858c83181a44e45928902861f24142f1830f0c5a10a439683a90dca303489c866f12051b9624f86e4875318b421482a30e5a178c6d0830f120a320c8608e05227230341d486df076621948668f288e5b178c214862d054636841878905190601c435d90c11c0a23041d483b3219a240c7b78a80885318b421480710d761cb44604429861e18b448288351206430489c8c83181a10a436f488b921a145448c4835915623fc118825d1126345c47e472d96ba2d046ba445f920a320c460845f1f06376c79a888a8c5b0c3c4828c830c5a1aec460907d12b918b6187890311fe241464188e51d321b8443289eb1b7623da214c72d10c90c3e35a830f11822d742f18d68861f1acc2f186b5120a18b4531830f0852164c2c8838705220a2c02282a303461b3c3538487046223fc5ab88670fce11cc47244298bc618b4531801f106a0e542c789050bc61ad46419053002e1b3c52d8cf90852068c81f48358d6a178c316817f14c60c3c82980611e7a35a40d1890511fe3b745ab88f910d620244728835181a08ba645c66121b22162621c19502da0edc645444d889a13dc0884b418e262d72445c31b168a2d04436888b0e6a310a61fc02d005214ca4ecc32113b23e82337c8ff0c0e2c8a335cc3f1f790d564d4835521361c6a0a3c1470fc115fe1538bda86ab26a43f9871b055a005c1e541458e0e0a8c183836906e2043c1aa8144817b320c05e86ab12090d4664180bd0d564064382893c817b320c4828c151906241480c8e2f06a21adc47b86b90df6390c4608afb017a22ac472857f1a3e21e21a8c8d506a2224c47f82411906241430383af1ca10d4664188ff2032420c46a88f9120a1adc47b84cb0c0e1afc43c812b1cae434c12788e51c4a3b745bc885910ba217c551838716ee202439a8051168e153c11788fb0cde19ac28b83509caf23e409586b711ee132c45582e91b36394e18c8e518d722302726c2af1a0935663038d589c870a8c7e44d0985461ffa077c4951a1102a6154849d015203ba71ac639126138be2eb90188f830b7c3e04e29923e324c4ae4e218c76369a4bfc5bf182e25fa69ec307044a0a2a65ccd5d084b) (ReplayFast.packedGroup 6 0xd1c48188e511ee23e43f28d4f1c4a03646948e8e83234544132884313d644e434d893f0462240c3618c9f05c61864472801b0f9a096200ec11d00160a840a084a10e021b2c488801d10860b444ca89eb089232542628f8a803b1adc578822512120dac00e822b1456156a096ccd911f5033e09680cf0f0a0c0c77a40cf819e002c1508083120a08347cd869b127e1a8442189eb11ca0644132828905a20bdc36388ce85131a8442189c712f2064647c86a1108226ec4b18d13020e212c4048843190a1d2c3a789550f8e1d84449890316fe096422b8c8f00f2064212cc9c708de15e41bb83f7071d0836359812c82a70fc421d412d819e020c34d8153023a08c449f812d1226083437289ce841b002c45185070d6a31c44688b2d1b0224a2096c69b127e30340418347025a1c2c3508c371082212c4dd88090dc60c5c35a86f5118622fc67988c4825b1a6c49f8c0d22721a844218841109628444dd88090dc60ccc481812d11d23754483412d8442285c096411d893601ac77a811d1329054e067800b02a60c0c77a82a104b208340ff8a4c82a7033c606800b01061a6c0a98911127e0964421884113761ad44828a450319083660682a10d36244449f8843108227ac4dd820d0d6a09664888c0d120a21044dd869b127e30dc7bd420d8d361c5c4828c370dc60c5c1b482d105ee21f20a9c49b00d631c408ec39b0901033e0058141041a054c221802107ca112408e871505121ba42888c3f04b2242c150826f068e24444208a2913760af417b890306ce033c18b86e3144d033e48888411376210c3da89eb019d0a2608e871502a6110c1f2820d001609bc1a384c509ee24444218841145227ac3da89bb057a240c067c0cf03bb224c2e388fe819f241436188e51f1223dc47f8e8f1b9a033c28f8c7e823b054c2218021041a050400582a1023a2bc448882f714510476150820d02a6110c2248337023a0dbc40f840b09420504769855f121a0d7c1e29137085e14cc051828903ba00ac1d585a902be4072486c153088611240a084a10abe14442d985d312190cde150836f02a6110c22481410942157c288881f08160bdc1b58337005e10cc6bf86870b6624364828b6511f9110e25089951dea08340a0800b0886363c00e8c7088870a84488884313d628a46d288e511ee23fc4818dc511f508364c18fcf0a6a002c48888411376258c106899d120a263c083420d8282260c250820d001614d44868fcf0d6627dc01784430ab2244442189eb0542369448189ff898a082a4fbc0f50d76267648888411182258c4dd84a704ca2414689832b1a7108364c18fcf0a6a002c48286bb041a244442089631376129c46082650656041c69c49838542148c292802f06de14440058905122221044dd885707052446449883111fd0dbe2508141089e0dbc6c741538942054a357c453098e1aba486c44909da1562485c06b1dea0c0c6a846cb8e0205043658a8492130dc41018af0823b12840a087151b1e3b541b7836b14563bf408e853282a7050400582a10e1a054c69e48e798e6157a46bc25309f9225614f83090bc206144ca8623179d194e658818309fd147e28e851f0d3e210c4f58db71a9e07cc26884530f6a271c3a789550f96194c00c80d9019e11d425e8375154a0e3a329c76908a61ed44e386529117174c194437b8c8e2b6c1bd8b9a90fb22fc4678d4f118521ee2d9858f1281209e89c82311dba240c472825d0af223ea3fec66111f51fee78986c28f83185448a473d89c63062396d0d31c8d1ca639e801289cf1bc44ef4479827e0b2a22fc447005d0de609b8560865f17b42278b831456101c55d82550cb600bc09c84791b2e1572184c18505150b7655d89830c4e27320f3c5e11471058e0358e0d030235420a9c3091b1d02d62df869e815b247c24488f4813b0a7c5264025804639ac509400185be097c137879b013a009400088a316ba209c13d8929008a02b463a837911e902b6137809d004a00045ae85350f360b7c12f827b0f82228c0b18ac113d6382c36383f90e521fec05684e7009a1ff2000c1a903ce054c0f381a9013a00943e087b113d60b7c12f891f1362382c36381f107f21ca43b680b50e5a00040a78f748597124c6c741e78f3627ac16f82dd0d8d02d63e087b11f96053c39640258f3627ac16f86c705ba27ac70582df0d8e0fe43e081f10f62097c394876d08be00940d481e70e5a00040a782c705960cbc05a472d8f8227ac70581f105be1b1c1fc8ca488bf14d422f415384be1f044f582df0d8e382c1fc81530f8a07c429a879b04f6118c0f38cc288bf1f044f58e0b03e20b7c36383f90f621e6c12f832b149609ec16e845f08c61cb20f3c7c113d6382c0f882df0d8e0fe40f38e18906b3c942cb47fd89c6118c3fe87428e5b12bc661445f93d6382c3d8825f0f8a0cac83741e793d60b7c36384d71c160fe43d8825f08be054c3e240ad93d60b7c70586c709ae1cb204ec6b70f3627ac16f825f1c161b1c4ce827b05ba44b40f3809d04be02b44738463009a1ff65ee87c4813b0274056846311cd079e0f389eb1c16117430982df0d8e0fe429a879b133a0b74661872da25a02b61fc87b105be097c056845f0f891b2e5118a2a815b15cc30980ac8beb158c47d45dd8a521a22251c4d111d5079e35b89eb05be1b1c0f3883f0d7e)) (q (ReplayFast.packedGroup 6 0x8540ea86b7017a03fc02588d4842b241405e8215118203fc39088d483ab1adc47b8599017a085446080ff11aa23fc18c84211d6a0ebc42c885b096a02c412082390f5220942ff85fb03aa15c4561815c86af0b6447d85651d6a12d44c242158d761ae4606404b91f223dc35f88ff0996145c47e856b009615d43538487135223941188aa306ae43d471d803707a60f5c10a404b91fa23ec54588170096224c4ef88e486af23941188b7884f7181c48c425b84f6096c606427b8bd2235435c86bf0bae17bc5a84277902e224a12dc5d7205507e6752833b1d1107de201847c839f0eec00841cd84e23a7a0d9c27114f103ae1388b3880231a6c41c893f090e00444558daf000601ac24084c511aa0e1c1cf839b11f606cc481812d11263c1c075884302c227ac7938ffa825b0054152825b1b9d03ae47d85c501d604b20d9c8fb00d612041c38ceb05223c5c0b088931e0e1714075c8431436304c2c3401184ba073c47d8011112617140b68c1304f5004607580108217240c47d88ff1e2a198450040eb84ba073c47d8387021603ac0d9410b808a07da075c5ed070e09740e788fb010603ac47e8c290b6e1a7c4218a1b0b0e05840fb847f04ee1314085818f220a094427f8f8c821716dc34f884112c6212440e825d0b4a293c14b808d178e107c0828c1b16c103ae23f84c507260e6c12e81cf11f6042c01184ff01d6240c5e48d21055601d459788d516e623fc48283571a85042e2ed8015072609740e788fb04de0d940e682ab11aa3fdc47f82510396058410381f902ee3a0421c86370caa26244828e4906420284370810f0216219c167879d156a230221cc68b076216ba1b2c393070e09740e788fb03660d5e0d0819f0bb60054222802f1c9202840858b1c84f72c4434f41f7870e09740e788fb036610e447e825d039e0d5c00a839307361144011827b08fe07dc02f427b87360974228802304a210e447e88f9039e0d5c1c983650c523d1447b850311aa19cc13d87991376379448286f313f119ce16986b5118111161d684450799140e0208445141d0d96262825d12060d9484e82df07051146034847f098a140c0758903179242741748672887309740e78357073623ec2db84510872008c034847f0a0603ac4818bc921be19ce15588d488a309740e7840391f60e1c0d94357870e23ec2f681b3930223fa008c25d039e23ec24080450366005423e883d0022336c1e78e230806008c22884390b6e23f41d581f706ad10e6128801504ba1a7c4d0884310821e6c4b1827d02c238ac0e588d5031e0ba47048903076f1ac448241b3912617140b687e880231204022825d039e23ec04185b3087217b42e9889311fa30a40ca816d076e310c4cd87810f4e20645d981b312e6023455b8011020a107c52144398b66120402288f904ba073c47d869b11fe1a7c421884113d61e6c4dd827d02da224c41688f70cc2240c41685db0d62241460684c8839f0e7c4a18481107a13140228e690bce177c44988ff1062210c4f5879b039e25dc13e41cf8c5644420a3c63917d642ec21c81470ce507360e681ff039d21a62e9865511163aa241bc6150482356a411c71b15f5207e3218954901717a44d247d7856234123e7c1850bca0a9c0e290788f8f2d641d98c0e8f0b04dc72480a08e0f385424141d1939a0742380c1350deb18a40a146e7855a1b9a377c8d51206224c0558d588dd324bc48b88811e1e2372372c51109863032365c01b0f9919ae81188fc8cb725ec4b640958932025453446538bce140c315865287d706541f5436580420d922e1c00f08fd0ace38382b28b2f16cc51d42d585aa25522a1c5430b86202a2a1c89d0b7224aa29ec7d712a9107603582a5030a0a3a20bc3a10b2d0fae6f28b011a210f166cb8482874f06142f38cb086f7177c658421180d203ca0a9c5bb02a615ac31e841d0dbe219c4328afd0e9a168420b8bea82a716ec31e837b074e29141088823104a1d34508885b10561a7436186710a7a054a108c5bb042226fc08489550c7a2fac85d8b530d8a1b0c06e81e507d625ba1d3c5bb10ce21944348a1113d61d34417869d0d862fac33883eb0a8610ea1bdc5bb042218f43ee8b4f0ad61f3c3a5810915b60dec1d342118ad618f4108886916ae27d410c83c51669084631e882f103a19cc1088ad48c8302f464445978c46165a2d4c1790139147e06e8cc28a0f2d8c4904449808a110e12c88d4856b183417a41bf814602840df82b4885f126c242440b8c824212200c6c319560fc630986110e7d0f167d1882a871f24e4603909d116d0dde19d8f931c610dbe1db87a686cf0d54187435f976e23b219cc66b11fd0cde41b84008607291c490421584ce309a0f6c1ed0f520852150c9230312249a144c121069d096648183dd115508ae44d872b113108961cd840c841b22ac44988d5175e240a0c8ca970d85063674a8fc0826b39ac2498950823b3d9449840cf8b7e24aa00ec6ff1445000e06786b1019e047400582a101061a6c00e893f0d42063435c8003062e0ce419d802f11821a6c49f86a11082258c604818f1d1a3c8a001c0830d6e454416886ff1096202442191390d3624fc1b58369024204d4126802f0cb61bbc28889030a9223a40018906831b1a6c49f86a110861adc0c681910d3624fc350884313d61adc89c823104de) (ReplayFast.packedGroup 6 0x1aec47b851501ca0abc2f786bf09b635c412a87111a6a121c64b86370dbe209c432436593d6082a1a2c8c101ca241422e81c710ca010c42b40e5855e117407282af11f2241447b8515068a2f547d6886513d61ff447f434591ee420c2f788f9120a136c35f834515ca0d9438d43458a2a21c44538345160d0d9647c890511ee0abc2f7845d05262714153848711aa114c26d88fd1bca21942fa8aee855f23e4482845d20a20abc5ea835706ca0dbc1b388f686df01c401f88aa86cf414426d85151bca219443589eb1012353c58382d11dda21c21b2cbd511a90d5e1ab88f8855f414435f88f9055e1c6c4eb88ab06af235469b8878855f41442f788f9120a1afc06282ad090e010c157890509b619ba157c34d11fe0abc455434d86122d1c1ce8994855f34cc43c825d09b6292484e880710ce285c17781238442048a12dc71118f508fe16880fa847323fc4498b0311f908a648182158d56241410a86b51eb108560c48705093e1acc35590cf0bc617bc10a8685045216cc4828239113a22d45b6819504ba2dea11cc2150472127c86785ef112508e60c48705093e1acc86785e30bde1a14114865b0d6a38f2114c921113624ac459825d02da311c5a1881516be27444ba83c8842b1aac382849f219e17bc0c486b520b907e646f88dd111e099432d41d58ac6278a0e2c8650f6a219c3f384d308e2033425d4175943e257a0b9cd030b0d05c615684991479034612e836f12e503162f18cfb018a03441b341698b6a20644158a31174e092460e41678b6a158c3e2875116321d5c3e98819105620947fc83730ede2e9c124823f028d0166114911a8087059c0b8804302d20164455908d061d01660b48c0d0d7623040b88059120905a6021817111fe059c02586b70d7212ac47288c1163e21643ce817311560b7c12f8a9f02d20abc43c417380961bec02185e313c9010e0b888ff0c0e02f40b3804b0d7e18bc02189050d6e1bec47b84ab0a0a239447d8b1f0aca216442d8b770fce20942fd83d102e60a8c50e89e5090e16cc7678d4b173216141c38045086a05842068f2a82e705c402189050d72230447f86b711f615940b384ab163e214c1278fe9115505c60b3804b02e21b6c60680710d76024c460904f1ac505c602581670a22241412786b703f21ae425588fd118215ac0b88e13115638f4830417182ce241435b804b0a222f5444981f911fa12ac47d820b0b7221645bb8d57101622aa0b3c04b07be1afc0b3890506aa010a0b3c167009612645ba41679156059c60686b91182097c16f88f702e2363447d856502e602f44c284a9096105ce1ef804a82e3012c0b38c0d0df626a20b4c04b0df61ae446088ff0dce224c0b488191ba225b447e4167809608541568bd50fe601ba021c04311f502ee46086db16b9010e36d8c0d070623fc39588fd0db6303402186bf16ba0514684804a809f1e244aa404b809602ec60686f711fe00cc44988f711aa02f4303804f11f62e442b2882b13d61d346ef86c2809f02ec35f80ab0c0e235401988930482012c05d8c0d0dee02f447b8b1f10b6217c41787350cea23e428b8541009e22ac829887914062b641758ad117f5013e1208538806705c405d88f711f2144c28b804b181a1bdc47f803302ce23ec47e88d5017a181c5d6885910b61e744128beb07a6420c43c804f115606140b9404f825614e40278c9082e71794153857f1b4205d43e74171809602ec60686f711fe181c05d8c0d0066059c02586f7017a23dc47c85130a2e1afc05588ff11fa235436181a910b6217c412873517d642ec0a783d303c605cc84187770ef621e43a58747025608e410c82ed0699059e01988fd017623dc0258c0d0dee23542b1817111fe22ac30a85b512b60ba442c885b10522ddc4178a090826059c47c85170e9e3174836417184de02ec47b88f90a26145c0258c0d0dee23fc30a803311fa23542da85750d7e042c42d882f08161d3c3bc885915fa322c0d49019174e05c2019c04b0176303437b8033038a075447d41c5830a071210bd0d311c9075605d8c0d0c1623dc02586f7017a23542ba83571ca107162ec89c5038a05d61e0859282e305c40ba82eb03c62cea019c04b0176303437b80bd0bb216640d488d511fe22ac30382e91f42216442d879d0f52209458b8ddd04ba07546d385fb0bfe085c2b8857303c60a6c0b980330e3a1dda0eac161009602ec60686f7017a23dc46a86bf07aa12a41eb84b10aca15cc47d85930b2218cc204802303be05cc3bb871d0066295a026c04d00aa25aa05dc04b11aa1afc35b871b120a1aec46081d504b6024c45581690f4e2194704895d031e18dc61680ba84b7012c35f86b70e3607542f586bb1182235403887d704b622ac0b487bd208e23e212dc1d521a601c20eac6bb1182099435b88d5120a0c6c02586bf0e36224c5ae809311fa06543238ac68097012c12d88d503aa224c1b28c0d1ca61ae435483b911fa024c58243b991820b6447b86bf1f2e1e9c4f58dfb20ce353c5fa43658096096c1b288ab0d4e024c24c807086cb075413782158d6e1aec77b41d591aa075435b890506ca230418d804b170a096c4ef80711ac626ac6e88ba1042a1b8431b911d077227ca1b2c6bb03a9085646a83211156270c43c41d5981a394447b825b11aa0c6435482b111f227a443c404b84b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c0b088ab0d6a38f404840f1834e03c2107cec3073e173451d8073166e108c20241a78b9a0e7c2c9817f215e28ec73e8633090642d459b800e81e31734734849b073e42bc51d8c4b1cfa18cc3834091808a3bfc13e81cf13a501ee5d285cd131a043c08a8e0704660c5c31b85b107561fcc1cf859302c228ec3018ec31cd21bb4243849b0cc6188465d86310cf619fc048820f01e2120c37281a700f60dc44f588d5216e240a078c0f117da23544818de91155083e6d0800f078a0a320bdc17b0b9e083a1dcc47d08fe0e6c0318022839700540e59107033e00bc02f8784870b09541b489db1b52043c4c4435789aa0d5a1c1c6bf045206241e542b38ffe0acc57d43678c622b7a0a3cbeb071a0f5c0a34363900e21644338a170a8e1b0c3638bbd07e63a3a1acc6a112710d5e3fb885908950d1630c8952866f186c0f586c4866b221446688f1121e347c45b430386420abc29b8a5c855f219c4368a110e6a1a842a2834a84b71bf4126867f1b1108ae22784930cba28ac6cc855f04a604e43e1802e8307177c1cf8493089e07c41e78183002d01a63158069090107c62498e6b1285071e4258809108226ec65341c589be14b20e0c8d5038e070424a8d8d12b2214c4dd81c503e21c3c2f586a683e31aac8438904838f1aac0e081c514be15b4174890503e2220c73c81c683e31aac48281c10ada320c4ec41c793263c120e2c6ab120a070424a826f0d7e0714262820c838b24141ee804508fd070601c807111da00e446986ab120a0c8411881ec82af00e447241459aba33543a5410191aa23ec44982d9106d00e635f845d00721aac482849f028a267c062810102ae23dc35d88c11906074c43281c71155055e01c86ab0d7e11740a2849f133e0c3c0628101210622ac43c84d100a61d6c46a4145807233fc35f845d00721aac24f810102ae230448281c1028a22c445a88a70c2a320c390414588ba00e43558157038223040e388650289070635f845d00721aac24f810102ae1c4c1c281f120d223020abc039093e1aac22e86bf0d7633fc08081570e260e140e081c503e31aac6ba8e46838b23dc26888ff038a216486b86c2838b1e7447d833710f1070601c81570e26127c61141578d7e117401c86ab093e33fc08086bb11ee134447f87fb10a626ec0a2c905017a074a080c9e1028903966c6907e807f02f480a820a807323e401c86b711ee010c0e088c109b61174072803f1dba23541178b1b1cbd00fe07286bf007e055c0e088ff094a380c3d240e581ca00e472188f90d6e23dc01f815711fe178c08041c18d7200e2080c8fd11f630a4080415780721ae407280390bd2390c84b803f11f2230426d904510b21e0c46a412390de30d4447410188a6136c33086150b6a27ac71d881104d20e2431c816881cb00fc01c86b711ee114c47c86bf0246039433388ab021630a484040e582020392091c8ab04ba00fc47e80e500721adc47b845311f2136c84d8d8311a9040601c906711fd03964558879007e00e435b88f708a623e426d8aeb11f900fe01f80391b1a0404072845d0d6e23dc47c8e2510b21f9c0914101807204042eb8e42820300fc072845d1dba010c47c84db020100fe01c85cb02ae390c01f80e508ba3b7402186b711ee114c47c84db03820e1c23787e710b2348c47f41c18d7e117476e84db219a0cd436141578072039435b88f711f2136c45581230fce21645998e50824719944554101866a082a072c0390202420c07241018df60702072c0390bae12945c588ff0d6e1afc35c86ef1181037e01a80cd0165032e05e80de807323e448284db08ba055c03888f70a2a071483281c503e223e407281570246199c482845d00e223dc28a845309b608ac42c885310ba26ec3c888090dbe1b8c1108fab097212ec7d2841b0202158c4aa87530ed200e40598019019605d42a5422b83e223e426d820a838b07c422e815700e223e407281230bd2241447b84db068e269469a8b5d1dba071410585150442117476e845310b221743f38809171223ec6428563178a42643a741c58a2a114c26d886710ca07143f389eb08e223ec3618d4f1fbe0aba0f8c8f901ca055c09185e9120a117403888f70a2a114c35f850509b607c41a380c5134a1c44827825b090e08ac4338865038a1f9c4f58ecf08e21b0c6a783f7055f3a3c149c0531ba908ae243851508a6136c36f8637192e094c1b18359165a008c1158603175a28d442980450f222c54079422ba0ea1a1a0f8c8f901ca055c482845d00e223dc28a81f11dba428c26d886510d6202446a8549025637520f8c9050d7e136c829820c8247241422e807111ee145435f84db061e0514723825d0246020c47f822b060618f40ca83eb164a2c9c36f8ac70c361864178886b06620ccc60f8bfb18b5048e35f825d0a2a114c26d8b9f0916014c38f8677087e28d484e87e3138e15ec0f882f113762014091892282af0d14482804302ae0d1415780e508ba0a4c69a8b5d1dba230435d8d8d18a10d1615785d701ca23e448286bf08ba136c187909b018a0a4c76e8043209e230435d823114ea1b7c31b87c70b550abe07288f9120a1afc22e84db055e051410642af920a1afc22e84db05260832072c0e5055e420c1ab42af91f224141a286bb11ee1454157836702af23e426d815686cf23e4482845d068a) (ReplayFast.packedGroup 6 0x12c7238355115100fe1a080f9068e012c01f80ab1036032a055c03f0156032e6fd8904815700fc0c489030156010c07c85751b1a0c845d590d305d222aa055ccff007f03e42ba83470096087c01f86ab04521ad4065403f8d6a23e407c81d30aea087c03788ff0b6a08bc47b80bd08ba012c2b28903021602ac751885910b6214c01f881110562ddc4128ff90f2237e46e98146809f013c0eb422f91fe181407c421f81f215d467e80bd11fe074c13b80f883a7012c47e40f981f21ae448241af82ae240a07cc31f01f2055c86a8d8c81f30d1c19080f900721b6c0258f050dc23cec851901f0ada010a07cc03911ca21944f586c3098a06bc47d40ef817a240c6c6804b05422412065c1c10e5902365da899912d9012e1a080090096363418f404b8682002402580898d7623da025c0cb031203e435c8905011a0d04025834703a603ba025c0890095074e0658189120603e4361885d1012214c4dd85d10cce14542168bc5044218dc0e9871116e2121c70b8c97086a094c343863507ca05d20e9c0890196062407c804b8096083207cc4a7011a032c0c48903107e022426588af0096225c0b6825d06822cac077c3df11b1032e06580bd0112012c1a082b30bae393463b40cb8d760d0457d808d1206010c07786fb120a02ac06540ef811202f40258c76811b0d0400485d70682105405e808900960fbc63b408981121aac482834101de105424a804b0aa6235447d8e9911262f5c47f40898682342435a890306821ae4049882280970d0486983411a7e0d04004804b0d5624141a08415017a074c43289eb0d6a240c10584c5092a112423f404b8d760d344558341033a1ad448188f71b1a087c42c879d04ba217c39a808910ba20243d4804b0bb223e405588fb11aa21e41178bf105d22c5c6f38bc1090e24146aa80f902de2e2c5fd88fe8113240c47b8d8d043e21744048859009622ac3d4808d11f2363447b84cb11aa21e411780890d990d36004834191ca00e418fc6b512050b3e0ab822881f303e418f8d9a80b3016475f82ce854310b4757429d920606242a182a1124216f444c421f975a1b1445782e911b1036610f8759053a015c06c90ac853b00dc400421f8ebe1d2c5b0821f05390cf624487e50d02115c643433b941a33a219aca1101d10abe16c853f0dc60abc71f4315891e361471942678d2615f4537423388de0e1c5a5422d845a14644aa422d908621044f589bb0e821b7a0c5c2f705220a3414f818a841f137c3088fc083cf184c170885483b703f41a741bf9b1a10820deceb3077106ee22786fd10d106e675985c2834f113c2ef868e831f0ba41a0825d0ef9056e12a81e682b309746894149889e177c343412d853e0d3208cc3970b85045600580f1893604b47f540e980221a8205cc31f12a9027e6fc8267052d02466fc819a80f70a942f3907a80c70364179405d8e4e1dd202dc6ed21ba3a6c0878119022a17342d583ab185a067c36d8009049e052435b805b128e1d741d883b3163a423454686b10dd60114472855f120244e43f2405ba1ba3a6c19e833b021e04642e685ab075630b40cf86db0012093c0a486b700ba414400a86b100c60e741d883b3037e4044022805b037a14340118559224244e449f89010d421f9472a88f280c730b42e690dd1d3604640878009067a01743589051002a38f403180450b2605840dc80a7090e1284455833d0d6e0ddc56e838e80c71cdc04f405d8d620cec19e86b7062e01743558f7311ca240c71e8f93066a3c04350884313d600046a788ac80bb2fd402e80391205017676e87a122722e5c19a8aaf115500260048ac9073e2d1c2e68e69093612642438ec30b2605848578a3b0c0601ec73e8c6f008a32fc04880b900c61ae485a805d0dca241407480ed05a203c449c8add117103c6362885313761b7c42a864081db03c416740e98b9a39a424c839f00122d1c8578a3b00f639f46378ac90172018c02e8091216a1aec76186b9120a126c65f86e5090e180c18b86e310ce219450889eb12061b0c3508c06817317341cf800900f6164c1d5820f0376142a048c0090b9a28ec1cf90af00f639f46378ac9012202e42e681491cd2126c1cf8009168e28ec857807b1cfa31bc65f80450932121c7618603216a017426180e8817300242e68a3b073e42bc03d8e7d18de2b2405c8091803e18cc03186b301222cda05cc5cd1cd2126c1cf8009168e28ec857807b1cfa31bc65f80450932121c76185930c0642d402e831501721adc074c90301d221643dc40e994221a8489740b98d7a1b9438b890509862304635852f17ee39041a188d503720daa03dc5cd14760024318807b1cd212641cf8b470c4232ec564849b090e42bc30180f11b2602e407480ed0756018c03e8c6f163a38f426284f500ea2fcc08c86bd0caa3994752818f05361e9c3d689eb109a1b241ac40ed801217341cf859314764474285867d17a503a635d8091166e018c05b8b1d02320b3a05cc9891d35024621583e080f703b46cb8c6e80131734734849b09323b0c1cf85931476024431881a702fe056c0ac8009057229f47468ef70d7601ec863852b01720b3c074811e834f173451d80910c6218847348499090e180c1cf8c4b00da120c2628aa881e308b40ed409181e21ac42e68e69093228ec078862b073e42bc27f848300da)) (q (ReplayFast.packedGroup 6 0x2f687780bc83c3438c07141d79d26038a0eac8470155074e4a280c483830e5466e41af898623da0d5ca930aad001e003884e833b001c43d4197800e0ada0c4c007151905c60038f3082d3001c7b94167800e2c4a0abc0071dbd051e00388388247001c15d4103800e227a080c007057103e6003893281df001c38b40e3800e24e2065c007127d031600388f0817b001c45b40bb800e24b2055c007124902a60038940812b12e425e81031c89024e48b892f09963f62046c0071272233c49387a31141021e49789270ac6099457040718bda43ea037c8430b320974825404b918e311444c4047800e2402021c4d11f8100fe1c38df480731234237847100a233da019c49b1cd1001e003803302ae3052003c033000e00fc46080390bc633ec021830f1c262d72021c00713e206ba01cc0330072010c481803302ad010e003803f11821c1485e8aff16b900e601c8043042a30a40388c0d0462241401f8c2f118100e60388231120a00fc460818919fe240c606803906be30ba021c90300723fc2019c033120a001c01f804321821ffc15682a30175010e01989050932001c1ef80470d0a010a023c007018a3c52021c03f1c7a001c46080cb047100ce24c800707be1bec6158b7520e226a457d86a70b6622ac47f8879112623ec47e8195010d001e46a808d00de001c01f88c1008e00cc482804b05a60c64021887914422f643de800109ce240a046d083008500ce0218047011a00cc48186db177d0236003803f0086011c84180e28097001c45540438096235400388ab008600fc46088ff05a602343fa8892811b024c01f88c1011a1ef40008d4d1205024e47e8043007e23fc2cc86b10f49023604680931205023602586b7011a23da049c6b10095023601c88d3007e230418c8043000e01bc01c84cb11de22a45988890809700fc4608047000e2d72021c04b008630c40c4890300de1adc47b84cb0072001c01f88c1011a22a44698001146e1e9c3de80ab170e300c15881ab112102366fd8043920a0624021890280970624481804b120a010e0038047007e230402188ab010b021442b404b9bf606244818039000e01bc023803f118222a4038913911a61e0c47b88590f3a012c48280ab094a1bdc0c48903007200fc4608bbb20b61fe4475404b8a2a38fa003c00705522964003804b012a02a2025c00701260aa410d8a69185201bc01f88c100e223dc025803908a6240c37887331209012e049807111ee001c15484a50d5a16cc841821b14d202f447f806f007e23044698a9511d6197c44886f1120a14544b440078096001c2f18093054e434c4eb8309030a01c436a80aa8097001c137804b031243541b780aa8097012c00b8007011a0e0c358862c811b01bc023803f1182240c07786b711ee3044046812281df011c1aa862c8097001c049803f11823e747078189120600e486a88ec800f024c47e804b11ee001c01c8903031202f42298093185200fc46082650ea6219c07789d70de23342077c04b11ee001c2298093185200fc46082650ea2207401c89030202224a025c09300e21acc869804a800f085c01f88c104ca129c0498c2900de03e4447889111320c6407780bd113a150c302897d032e059c22c845b000e05a43e68a1b0e9a160c3f08da681df06246fd80ee81f3065401f88c104ca024c0a3831903463d047b48dfb0a8602f47b58def01f2181440c845908b61ec43a68da713160e3425b82c1064d051e01f88c104ca129c049806f12e61e9c3d589eb103a040448180ab01de132c6fd878303f1040661486bf03120d4414e8ab681f3236c0ea888e809700fc481804b1bf630ea025c0470086012a077c03f0346011c48289031182099403788f70a2a1ba45f281e10245012e482803f2152012a054c06b093a0aa46828047015200fc1e18cef051e0c4c242409381de2414358809281df03bc44988d500de024c0c488ff008e00fc46086db0636432c43c86b316de30343dd89bb017a2a6a077c8d500de024c0c488ff007e23048928d9d0de2121c48290cb10f2263c07786b3181503be0958a5d10ce21ac43687a910121cd434c854d198a2b44633843705a902ae4818039008e00fc4608f6917e9024e8658903007201bc023803f1182239446a887915f6024c38d86b7186a23da049c1890126240a042c00110c901be47c8047859e33fc023404b807e3dc2023c03f0d56012c869806f14be011a037c04b21a600fc355806f033a011e0d18229007e3e4c35f86ab120a230446a88ab10f2110c02387b3010a2892025c8ff0d5600fc0d1804b11820404114406f84521afc35581c11c8d012e24a82290d5624142a9800903820fea01fc6b5120600e447280ab07be01bc35a8903008600fc02580bd0d722414264886715fa0ce201fc03f0681032e15689ca807f00fc0b888d480df01bc0258229038200e438980cb11ca0ab466b40cb809608a403781c101961aac07783df0d7e3c52077c04b045201bc0e08d07019708a401c804b00de097435d823119fe2e52037c03f11aa01bc81888aa80df01bc0c48903007202ac40583df115102ae01f88d480df00fc46a86b50d7202ac4c880cb030a03bc03788f681970a8c06586ad0096240c02186b90b6602f448284c9205a219a065c90300721ae402580cb09323fc2065c6b909320c3a055c9030072) (ReplayFast.packedGroup 6 0x271c284858719ee114c2699062805700ac023409b8346210c42089bb1e763de42298c011f9901be73188b08057241404d827f00de1ad40d186210e12113c2ef81490d2218dc0158235044e3de4017886710da10cc50887350d42121c46a82891691026e13f806f0d6a017c2e480e70346026c48240e78c421c242438169089e05241b7898909fa0de204dc6a1108226ec4b18f79131e18dc535406f920a017c04d80e7036e333c45588e511fa114c03740e781361ad40ff8ccf01ce086a13bc56511d5086e13b88fa83ff1ad413f809b00be07fc35080e7199d07fe2e9844f0e12121c0b481ff002a109c4c483cf07561a1c31383a281cf210c42087b11376039c5f241ff8ba6113c2438169002a109c09b83cf07562a3c2b0409b84fe1ad40d1809b0cd61b844338a11036f442c34f409b8436113c38485d3065200bc02f81b71d5218dc370886714221a842438169026e158427e86d30da21a440ff90330516026c1e78353151d06de10d844f0e12174c194802f036e18dc370886714221a842438169002a0a9409b90ed014f13f405341b7854e16b4343868f0c4e06dc6cf40e781ce22aa164c3d712ad09fe02388d505921ad448281a300be23fc4df827f0aea219c432886d0f3a1ea450887b10e6a1a844888169131e08143ae88aa86330d3c6f8834a862315944b042c98796011a15cc8db12520f04491420591820b4c55a831918121fd488c41fba0323ef2034c39f093601a20e7c01107a9017e3588905008e017c35a80110d4221044dd8ccf07720f4446a86dd07ce23020afc0110d4221044dd83b907a21b7416b41438d420d7442040e791aa230460982d306363fa425982c8814322c482180bd17c5019647f89bf11f9017e35884f90572039c24b81cf0e121ad4032844f0ac204f409b8a1902860e141888b8103f608141c988131f521a3402f8e2702bd01d603a81370141039e27c8493039e1c2422781110ac2039c23f41cf808e124c1e58e690b66073c1e186a487970c341e1c84113760f0a186d10d0d3d0c062e088fe85730ae46758501074a0ae418082d1008e0c3446a8e9d028e23e4350884d0e6a0f2a1e6cf6b11950f2e5ec8878861b0c3415c43c5901e162a15cc6b1008e0f1403583cd07960ae41ec8011120a0f764d783b887b31ad40d143cb9fd60f161e583cd008e333c35a83c487ab26bc1e8c6df0a2a23e21e2c1470d4221044dd83c4879b13e4249847e87970f2c0a380470d420f2c1e643c3920a0f0c46a43cd908226ec35a88f903460e5c48243cb877601b401286f509f2124c02386b508fa0e1c784827f10ce2ddc0ab43c98d2e12f21e3c51512090f160d183b9120909fe46a88ff04fe23021e1c8ff07830c845ab43b993ba23e21d9c1a313ba030c7bc41198232008a1d8c30d0e010e96035839b085d0c7628a8b4e81730c7405c42c99c7a0b24460439987262cda1cbc9dd199d0e3e30085fd0c9a0f62166c7b118a6135422d84af0e860b34392438d89a2200a1c2c49b08f90e0e62e89ad0e490dee6e686df19c21b821adc645103d00f60a084a10079090e36f90eb0a8d07062c1858b0ad207bc7b6417b8c8a090a01ec015179229cc0bd803d0756070208dcfc306d1029e053811b0ab50ce60048033008e0d6c0a386a1109220744828f0306710d6e1ad83bb045d0dde0f6893a86b700cc023801700120e7c1ad84931cd216cc47e869f10922074417856b211616841d283c7086a19c449b8e1f11390d6e47e8c5704de2d74482884113760d6a019c04706ee194c637839f0bce164c0b08947008a00cc1dd88ab028e27521adc4c906b623021bbc00906f60ddc0238905120623f40a988fe86f7179c5ef43779402240c023837b06ee23fc117894d0b76210c6c38fc086f7002447e4377808e22ac12e8d1911fd00ce2f3803286e338d449b430d861a04d21b7c5c920ae185a06ac0d504d90ab615682b100450dae1e6843119c90d9e09c898883a31c5422785df165a1a4446b81d086c7111c219868682b71c540ad43598e2a0adc09c8ec486ab111c159855c868315c41a0433186621d2a1a8c63702910d3601a8474868315cc026428d870e2cf2111c5c90bb9085e1468291030a048a0d2cab90b92185c10b86550b1e05fc0d2911d04464422197c5cf0cb2068412585af0d160ec42c7404f8432013a193c3990b1d02ee00480ba812b1d9c04a4175844205d218fc51506c50c4e5068954824b04a40928970845f3aec47f41f18dfa36220c1c183045e0d9a0c1c18303e218941bd420785d625ba0e5c45319ea353a0bbc427075a00542278a9104a2072c10381770d16017c3c28988861f04f41588558812b1a5c04a42a98baa0aa2151c1e10545054e30381528613129c29942dd894e1af216ac4a707c502fe05f88f6859f13c447b42bb89ea23da15cc4f311ed0ade29288f68567148c47b42b189de23da156c4ed11ed07b627588f681c70c840f64087810e038a154c29f07090a9e2ea89f2854743c4663401f803e1132150c48d19e102ae1ff80aa801b174c00640c59b56031214ed0e501c50a3e80980aa804b124c01241138b6e044a020c5db008109de78380468473174c22242318dfe0cba117c49b14e108a62e68748843f1c3416e421b8cae2852039c5cd00e5085e32a8e6483bb07740234215950603e20fcc9b70189))) (q (q (ReplayFast.packedGroup 6 0x3f5c46a88930e2a0504203913700e1004e03780410026015c2db888100a6097457a8c3310860bbc1788c2901cd015e0098057126222242b1848d00a6097456b85811086115c22a8c9914361e6c3ca872502de0e2c5e0874280af1a7c4218849108227ac40e89bb12c61f246eb8d6b00ae1234440808f8ac6194467340138056221c497848d00a616dc2b18ad704ba210c42580c708ca286c4e3879b0f2a354c3b284550722318c0b6816f0e4a1ce4009808f0e861f447ea847680af1a7442189eb0f92271c6be8795015a1a4c34a85630e7a15e402b8880815b1a7442189eb0f92286c6be838b0e7e318c4a7826319ee04ac4da406f91760104037869f108600ac4f58a1b117201bc80b88b11b1a082c05684670b0502b601588b1116622e4037869d108226ec424881d1fce210c69589eb202e3634634820b02261b1437086df137213940f78ce28083011c056804102d71bf432a85d30942113c445868f0d0e28ac10181aa8083010447241478b8a05b466c8843143627ac3cd87950f92375c6368ca10e7e33dc0b940f99fe62352020c0ad115603e401584870a6a240c47d89051826182c6858893002a08e402088d512b2216442987a9137609746b5815906420e3469c41038d42375442140f991f6029c4558d8d015a03e421383ad0082215417488d481f33634350885510860ba450d89eb041613142d38609111d039e12e89eb0f36354c3e285311aee11544b5405780ae1cfa056c047115623940b480a71b1a215435082ef05e2210c4f5820b09c61cfc47d887900af1a84421879b138e014c6bb8c6308e610a402b40a78056240a02bc0c7054209841318cf68057051c053802b00ae18840e84057808e029c0568057076223ec073819d1125039e05380ad0056015c18286b5199e23040b481e91b0102b602380ad00ae00ac05384f901ce00ac27c8fd10e1a1b64185802481cf11e450c40ad808e333c0ce88fb112622ac12e80ac818f12340298580815b039c47240a7814e031c358819d005605ac1d4870b0d6a015c07c88c10206241405684dc82d7333c02380c70056029c183819d0d621ad477a890511f214540b5888d1af621ba0b5c5151182215c61b88671fa60752063c0470d62241401580a701761ad40b58cce8177000c76e40ad90ce2bf44b680ba814f011c02b80a7018e032c45586b1036e23e402b80a70c421ad471e8ccf033a02b46658b3d02c20e1c45188f511a2131c229904108de15c42b987e30fd61e444e88ac118ea328454e83c7097d06de47c86b5199e067473981fb117d029e00886b5199e1ac40ce80a711f240f40db8904814f029c49441b79c7a067401583470d7e145473986a1111a38e42b288431096171477089b30f3620240db421f9852141a0fdc5150d4221044dd86df0c9a088442187b5098e114c3578c7f0972071c04c8035059106de87982f481cf114c0b685c50aca09d407340ad836e228c1de88f5126202b4229897e836f39cc460419d876e051c015821f0d6a333c023801102d723e46a088c0828f015c02340a7922a35044634069909220740fd40578d6224140a38057000600aa02bcccf014e01a40b5891911de131c22984890a2a22d43508c3704ba210c0e3809918a6015a0b5c0a7036e14540088b0880d306dc0a3816b001201a41cf8f03033a0c720dbc0a71926073a0a3c8ff014e051c76e86a1108226ec0db8cce828f05ac05382270752051c35a8ccf0d9e099c4338a110b2e1a92113c16b067222aa0dbc63b07a106663ed81b682d71ad411380a702d6066446042679f0a14540b5419986560e5a0b5ce291189029e48286b5014e23fc0b589bd1221029e0cc826704fa00ac1558141090e1c342668015014d09f61338199077605a213ac833101a1e64235426791fe1ad40b5822790ce07fe508830c83330664482403d855600f20ccc19911fd078e31d8dc1158a38845ab8a45131643e40a7821903c60b143ec41e988a623920ccc6a1108226ec35a816b89ba230202bc9c700ae326c612412b84ea29ba026c04d04fa15dc13340df91da22444778efb0dae27f202fc98f182d00ae358802b008d015e22989c701bd00ae015805f0196333c13f80570c4200ac02f86b5025623d448f88d108a6131c58582651086305c4e38931051a11ba095c1a30aea199c0b581e90766219443587b51012114c0958515098e103c0cc41e9967a0e1c47c819988a627742638af882d723a46a088be828723a46f288d282572364559891680af015c02341258aca183c095405780ae241206fc7b508e2037c63f4057824a00ac46c805f11a6122402b8142825705ac2c2412580ae00ac02f8a5d10ce284406586a080f3066414a405783fe304c02f88e511f600ac46a827f00ae2c2c42089bb14da2354585884d0e6a212c40487651082258c421879b138e286c45580110a361464333864f0dba32cc3a289550f261d8c09285c50e760c6429d8c9b00f22afa02bc05f11ca23ec46a8b0b1a1e146428d864f19661e4c3ac89550dba09bc02f88e500562354008827f0cce2c2c42188411096213450d896310121cd409285c5063204a4095853b138e354c02b833c824b1f7456681e9087a04920ffc02b11f107a630781e90b09049609284d90a9d06de3a68a1b158a349c71040e782da114c2b286a30982210c13082631436) (ReplayFast.packedGroup 6 0x1e1c530408d8baa195429482550d1e364c22f40578926174c22780a1028e39ac10482030d1e262409c88e6803323ec00c88ab1402004c22e80570b82252c42189eb014e19841384057814e015c04640cd9b1a0332046c08d0031015e47f802b0026006405380db0b66015c32a86b90dfa3634070885914221a842438231089e05ac037801f0d1e094431a40e18d8a08c47c940db8a6a00d44554057814e006402b808d811a28046c68bad0d723d6a02bc01900ae001c32a86fd089e06ec055c88b0a523a240f840578a6a029c4558013006b11740d94019920a00644558013006a015c22e88fb165e252c05584df1086210427089eb13761edc68a801b033102ae2e081cc80af00ac01a8019124e252c421884114361d344dd802b124e199c1518d311c4229145ab821908320fa4084853c806b00644558035014e015c590891480af1704597894b006e135c4218849108227ac41789bb12c61edc4b78056806f186426a8fc0806b004c22e88ab003214d405388fb0b821a7c42189eb0f6e2f2c424882f143616547638615165e13543a3896f0e861e5c3ef87cb08762e4c3cf867902da05ea00cc90511fe00dc01a80191156029c05580110d4205bc42140ab8112004c7c985d50256124c22781a300aa14446c68baa80ab07b42ac80e1035e10ac1c0847c806f00ac01a88ab0b32015449388db006e256442c885f0f3a1cd4190818e80ab00d40098019115611740558055014d02ae29a88ab002611740538d8d17fa1a7c7e08843143627ac4ac87c90d8a223c636851e806b23ec01a80191156029c05580110d42210c4f587c901b63f7c00886a1108627ac6c686c505e225bc420896313762f140ac822c81b723e4055c8ff002607b40734035806a23ea027c859142202aa01ac0351156004c22e804f00ab36345fe80110d42210c4f586c50d8603743e48a1b112605b463686cb1725013e015803500221a84421879b16ba22ac7a3804f0aca0a72027c3470c1a097417a4035802600640f680a10056004c29a88ab08ba001c0d98934803323ec48281270d42004429a8055024e1a8424380a7006a06a4455801308ba2354174817312b221645bb879d01ca256442989bb1aba0ba442c879d10be1cd442d88250aca034c3b8879301b6084c00c83d3025e261c300808b0c9e19347088d77048a013c65441739b1a029a02ac1270d42029c01a8011061a004c6c6805510a626ec38a8255080e2aec07386371312365c370813916d1049e05388ab1086049c0b7c9eb1b1a256446a4127814e210c4f58035024e05bc6f5891882df049c12a85d5108226ec1e8801107721b7447c81299096202442089bb108627ac5d684cb0c06090a093c84313d623fc0098d8d00ab1b0c26280e6806b00d447d4037805636344934035920a22ac0098035006e2ff402a40e583be05bc1728e6b1466011474b858881b71e4c3f6873f0426049c24840d39aba05da066cbad011b0cd442c405588ba1a7c7e08843099609c201bc02b00aa00d66c6802b02e622ac009845d03ae22847a388e10d3e0234421884110960af450d879b0f6a26ec4048d5d006a183c0cd80370252036c28a81750a9500d600c83f707f20fb42c38dad0d2615a42b38c9d097a1dac01a8724806f1a7c42089bb1aba213439a88430f6a1e6c50d80e503360b9c6c58aed04f2161c01b80cd01a61a5c13083c9069612ec1ba83230a3a255a0cdcd5d0e7e05de6598ccd1971039606d80e482e722ac00981771b1a00ac34f88430f360d1c7a3825d02e62d7415a4177805636340eb4173805624d430181478e2a174c050844f196a39aa06dc0db01ba0a02072ccc109d1014e59786151296210c4f586c501ba21044dd8dcd109220bc2e084d5028e25bc0728d5d00a5051e4a58843143617046af412b8926113c2ea801502ee0f3c1cd8f770045044e18b8bb881cf0b2c1b3840681cb1a7c42089631376210c50d896f05e61dfc132832b1872344c04f819a818f2cbc30a894b108627ac36280dd108226ec2e085950f1e198426a80c705e61cfc66f8d5d0e95031e4a58849105e210c50d85c1047a2ca433c40bd895a1802056c0dd0b0a3f540f78cc28143174c24985a71ea6005c4c482391f662e72037c44f1979004e009804680af09740838dcd00a725541ad8a1f0f3d004e00988e4809b0a4c421401391f6013435c8a0108a622ac009805309a22cbc72d910f10a5014e01581e121e2014a026c04d11f50156878829c809b00ac0268013120623fc4a58b2f1086119c50d8156809b015400980a70602013202ac8bb005622e44588013116a185405e869f108627ac50d84610e9a2104597805508ce028202ac9bb03c5004e0098046809b1a8442189c70f3627ac3e480570d2a0132009c8e50056004c02a89271dca245458583651085015e02b86a080ab004c065801300aa1a8442189c713d61e6c03780a700821f2402687c50416118c073404d8d2615a42b3873d009901be009825d00ab00ac45c88af1b1a2dfa009c013008d010617884e500aa4272009c0131152010447588ed005616dc47985350365004e02080131852280422988ab014e134407240539402114c4f3401391f601bc0098041014e4404029890480af210c3ca80ac80a71284227869f108621244208a1113d620744dd87c9028e23f42b18d2b0ca2)) (q (ReplayFast.packedGroup 6 0x10648281c5041e044c10781c5006a011c053808300821a840818843108222a44f589bb12c6168c5e58159019501060a081e9090e363c7e784c50a222394455825d027201043d388650dbe05641f8863f0bee0e3209cc9eb0f6a17cc3e2411383d2011c05388ab10f2239407bc4d115ed038e0ef88a8811725744604001808e0004107803503c622ac48280a711fa23540c181e901c502162df886e80030004482403b938e0a4c6a54001814e00d40f18001041e23f40c188e509a200ec109821c80771c540ad8abb04aa101c17c86030c6218dc0898a648003011c48280a70272021410780350002229c0f18183115213446348f98800304e404280f701ea083c01a82091f2614d40f18183011600ec000886504be3e4c47688dd1efe13440e58b450bf21c6201dc00110ca082412f832d19aa1d143f8849109a2353c84e88590076217209cc085041e00d40d088a4810b241445580f7006a23040538209090e04e438a844f0abe144404240f7808e029c4558905006a078c0c185df089e05bc262820f0a6a05d40f588c1011603da0bac1830bbe1c540ba8fcf0a220c241b186030d86214c4dd823680770004432832d00761d3a045c083091a022a01dc7ef0ec20b7c12f8b61092200ec0e5856f070505be4558227006a078c0c1820f120a0884250808303c6177c227853501ee05bc06840f79f2603da113c03503c6060c2d38221915605d60b488c10412029a045c0010f7a097c46988770636022a0b7c25f0306113c0a2816f02ea05ac169845304420d2c09085590a22269a110c7bf0f7628443a989bb0d3e166c5a241a183c6060c06888c9117e22f422980e2832f128422785c9084e00541d683cf005e0684197824b0b1a065a07bc8c100021ef443288d506363f8c1a58b450c9e283411a80f70c6e36cc75b421d8d3e08662df8892841f022410742139092207470f8892841f2414107804683d71a840f58842841f071401a81e3089e177c10780a711563e4c0f188c100021ef442188650d42121c0b488d506360f9c5a283490a2218dc11a830f1041083e05381e3041e07ae0f588aa841f1c54227884310ca1a840b48fcf0b4e144415882ad0dbe18c431b8c58841b232405a888c841300044e741c5806a06760c181e2806b00d4023415982b235ac21240cb87e21cfc26a86c2809b1a8402687e4806b23e4053803501961a8442189eb038a23d40ce88bb049e1f9436386c30c2209cc0f983410f89071645580cb038900d60f180090069079e70f886e839f23b40e7889083bf05ac00088be806b011c48280a7006a00443508849103a079c0ef88aa83cf245c70f889683bf00440e2c6a1108226ec42189eb179a168c0e281de839f16fc697403591560044350884313d600d40e78129123e238c0008aa111a2132c04441cf80221a84508803511aa3fcc0534035806a22aa061c1e7041e25ba01ac0a7120a078c0fd85e104aa022400886a1006a030c0e741fb80221a8442181eb80022302048c64506b60244199829683c7004c02341df83be1cfa0f0ccb317a21d2a0efcbc50e821b7c37085190661075e2ce8c38805700ac16e41d1805608ba049c02b0125021e0158086821700ac08541cd805609620dbc02b041906ce0158a86836300ac62441ab80562ea2086c02b0219067601583b4833300ac78a418f805633220b8c02b02e105ee0158f7c82ef00ac7a5417580563d220b9c02b19d903be01580ee82df00ac470416d8056221a0b5c02b11e5051e0158934828b00ac497412b80562472094c02b12790416015863481cf00ac31740e580562282068c02b119d03360a98928812f00ac4938bad1229022e04b808b1d59023e34f8b4f1f82210c2548fc68027004c47d40358a2a04a2009c02b0032034401a8a01002624bc0668916802700ac009845d006a280445585b70d3e210c48189eb1b1a2eb4138403581a2004c05380e701ca00d448f825d0ac616dc34f88430f8a286c4f58127179a023c3a187cb08ba34b45f4408f8c3a137c7e040358b6e1a7c4218563143627ac09388411376212440e8013006a2f34503808e806b16dc01a40e581a222bc07385b700321a7c42189eb014e0394075c4e10415039645788bb0b6e158c34f8843143627ac09388411376212440e808f0a3640845a740d18032004c22e8535115623f42db80d1014e03ac47f40d1803223f406880a70b6e22ac53c89eb157a2352068c0e500260064455812b0462363447e814510862b5c24388190f4e1e041a386670b6e224c0b68b0f032620547de89d104ba03440ca864904f207ac14d81b1020a091a0a2ca1b161e224a095c0e5046203940098019115643f401588a10dfa23f450d8b0f0c0608aa013c5b70d3e21044dd8849103a08744218d2b0ac6286c4f58127109a1cd401380fd064a37843918318804f16dc2b18651043a023c01382ed0f2e3f847c441278c3e1b140f78584821316dc34f88411376212440e884302120b8c6da410993d631e42db85630ca2339c1958d6481cb039429a801308ba039c2db869f108616dc13888aa81cf006447e40e58056006449785630b6e24f445c85350d3e2124420881d13760874015892f127a1a7c42089bb10922074328884319922d3c37081090e9e148412e8ba718bd038634f88411376051439f80db85da36d2050c73f153a) (ReplayFast.packedGroup 6 0x12c4cb809b9cba057203dc74d057e0b0405e87c4809f00040208d8d140201ec2db82310006013c04b407b8002006412a829f00821bfc1a38c291b1a280434f8fc11086210426a84d7143627ac4b186c505a20da418b806505c21d0c3bc815d1cba265c47d40658032231c09382f28083029c03d80650082030c46840418002019403d804101362324495878f0d4201d43ae803302050196000807b00ca0104059893111a2238c16c81a304ca259c451856b039623d420e8889186a060c48f40b380f60194020809b1192237407e82d904ca060c47684d11a9e072c7cc88530f5e17e4428409b80ca068c03d80e1020e026c16c89c110a61eec6a784210f063cec6df84d704ca21941668c2081370104032807b0346038408380b3035215ac04d8100820f22f4469826508a63082070c00100ca068c02080e11182359c34f86a10b662704243885308421e0c30184c5064e44ac2e140e180ca2352059c07b117e083444684d108a6210c4208a110b7e3e247e089c713760bac1768cd51aba371c070874506ae0fdc3b6834d0165040e47680eb891a220203dc00100ca010407581031262234447188f5034609944b388a3020e2bd403d8888820f15ac13282d9108621046f089eb0f62305c4b18421058e115460483f102aa09b2081c8fd000201940d180eb0082270442086a102d21d7410e4101800222fc4468af500f621ca075c04106ee0004032804101d624c446888e3123e068c132831512ce222420e88a281d7019407580fd919223747bf82af122d03ae03280110d4221044dd902680cb0194094814501d6040c0a340eb8002019409480d1028a010444a80ea818724c449b894d10861d344f585bb1e3a0dc436186c521762fac2b582c3095a3472032c0651209023634f8849103a030c70d808d1459019646080fd0656019207ec00100822304080810702121c5444a800302d21a84421884113d626ec4b1808b01fa18dc6db8603029104260c18040820f0044350884113760cac1dc41018002010444a88c10202041c38a8183089e000c0b486a1108226ec4ae8351129218c42df82b11596144408e410780221a8442089bb12c625740eb88fc82031a7c42089bb1de62302067c0cf113903f64768703200d03e600180008077006401d4041814e23ec020890480930354460404191fa010408488c0808323f402085350b6e1a7c4218d2b0092230207bc001092606e2020c04111fa00446fb86a081ab0cac13289bb12c6215c6898a0d01a9018e00c8d4f00c6352a06ac1070a4101266c680d48073123422984d11a9609ac024803881ab16dc34f88431436158c4f5812710823f043628e8705c6147c1c4873f08c20352075cc5501c9038e000818102f239ac08c408d883e192a020c8c911a2231446385630b6e1a7c42188491082286c4f5881d1376049c3288bc501d6339a01ec019125224540ea803b89960c7a01acded000100661378001808e000445540138dc226f457a4001814e006448286b9007a0ba400088ff20d61e9c3de825d0076004c52888530f5e21643ce85750b32081200cc03d006a010400c87bd10ca0c84370866d195100660208141006a00f44f5879b154225643db86190cd2006404680d789a2239200cc0190d42284407c408d85d20c846ee830301ae11a466140418d3e210c4f5803d1f4200d201ec01911a900ee02080468033011c0538041003203f401d86b9115628040008141011a038c421803d1221038e00089eb1a92038a046c1690d42023442182df01c603dc43940fd814e22ac482803501fa010400c80090002244442089bb12c635ac424882f108627ac0ee88e502020d6c1bd81d10ce103f6455890501fa010401d8019006a06a429a8347001205a435088431082212c4f589bb0eca1edc47281011a52375c3b987290262428443c40fd8082006401e803a80ef03f403b41418082002400c403b8076029a09ccbad028100ee09c88ab14020004020801900120044350884313d600ec5da88f8807700ec47741399156241447c80110d4221044b189bb108627ac01a8dcd1ad604e20a0cdb711d104e63db8bcd022734544aa8cad12dd010602080a6820705dc4df4041915623f401a81030226253442189eb0f6e16ec01b8bcb0e86212440e825d174e0102089c6390069040e500890502a600d207bc45301ed04063db8d291bae25ba03ac831129a226a038c0330429010662e8d18806b000447f401d918e32dc4624001808e007400081e3006a010402dc6550dfa06ec227805b11163622020c0a7000222ac500807503d201c40b480410d423bec579407180021ae401a84a1089e01d400086fd003a22ac500810100e2149c802408d811a273a080cf93011a210c106825f11fa15ac05a81cb112102364f58d4f01c501363188834803b011c01a80010dfe078c0268655011a088c2948631027e040c080801d1d35040e2948e890271013601a80011156280403a8103022623f40b481e9009a224a09cc1410dfe113c25085a71482365c12d836c8227050437f844f0942169c7e78a411b2e149c5158e2d1f69040e01a8231000101d60ce8034809b09744bf404189a2013201ac0a7115607ec35c8001920a011c02081c50002083c01a80a70226020c0f188e509a2040c24388d50642073445581b716d601140cb801500e9)))) (q (q (q (ReplayFast.packedGroup 6 0x1a84049c843011b27ac88188c081172994482407b8926113c6ca81110ac204cc18440758082113c005871500ea195405540758002002c02080030e2a015c0b4844f0ba61a844218841138e27ac4dd8075025a42445968017004601cc03d86030d86131456585110116134447a87030dc5022e00085d321222cb4011813f0e2a0d641aa8989005e09340d3407b8002174c8488b2d004626543c5813f0e2a015c0a48689167a185c31b838702fe0a1c03e80f3098a0ab40f4808b08de23d203ac00100160104001871500ae05a4350884313d621044dd8d8d0416215426280dd05a201d400b88c105c201ec07a835909a2135439f88f51966022a03dc5d313121a245ce8173049a094c011802f08120efa03ac001080e0d9c7ed40578002015c0e48aba80d3000444688c70b8a37b2020c0010016010450080690022013c30181a51b19013e02786a080d30104005800900cb363450080110d42210c4f5804b975a23e2020c0010016174c02581a3008200443508843108221344f589bb0e6a0644460806521222cb4011890511aa032450682d907e236c40f0406580221a8442189eb0821017e350884313d623046c6910280970004020800301761a84421884113d626ec4b188c110f2099448288f91ede257434c8cb30801010600580090073230400886a11082258c4dd884313d6241447c88fb131e31e45e18fdf19560cac689896f0625002e05380411402012c00580650072017c03484d11f1e216450886a1129a03aa034ce7711a5017e46588df11de017c4414039800200e43ae8083009601940058041140201a403a884313d601ec04684d11f1d023605988ec80f7012c032806900ea2124398884313d6002c46488bd117e22342dd8dd91a5206d40ca833712de3432034c92b11960f344b2889c80cb000403d80410096002c01c80f9140201942dd81d30b8e220444d848d0c0e346c07d40658d3e210c4f58dbb0002037c11f8a508073002c0258041140202a401c869f108627ac79784d1021a22fc4758df311dd00e61a3804b0152002c0208a0101f201a401b80650d3e210c4248841138e27ac4b18c9f011a2484440803911d902364f58c9f143602342688b2f11f5023604988ea80d3012c054800b00822804491892b119623bc10a856308a6393a005c08d009601a40058033013601d442189eb127613147c7409b80020234025800b00d224ac46588df17c22d54262893a811b0104500804b00d202a434f884313d63cbc26b84d5098a286c424881d105e002c29a80f702960a3c47f808d193e37cc3a188dd18ba158c1328d1c811b006405488c9118e22f471b85630492282409384cf1ed901a6005808d092601a42d98e6880d30234025803300d21a7a049c019103a20bc30a8b2f1412092426b896f0e861de4325809a811b0104025800b01521a7c03d884313d60d1c0328c9f140200dc614801d04160b8c262874301ee052c62e898f1a39019602580a90082280401b869f1086286c4f588c9118e38dc2b18b2f0d8a135c032407b809623fa00ec69f13da218a005c0a70016012c0208a0100f6024c265801d1dba02343504093809601ec48b891911b244a4462408da0e6210a03dc00b00960104500807b1dba1a8442189eb027209ec4f589c7068e28044d881f3011a2ed44958e1d11dd01ee47c801d803a03a4421800100822804265804b13d62eb44d8860303e60e9c00886a11082212c4b18809118232ac47f861908da25bc3258f22803b010402580a90d3e210c47c89eb1402132c105400b801603e400e80010eba05c200ec00b01f2010409580d1140201ec000811502e1002e02580f9003a002c0208a0101c2024c62b8843108227ac4b1837d09963e3a070c00100d6126c657408d919622fc6948062803b002c0258041140243fc42189eb01f23cbc00e84cb123223646f98914810f1f0448c400b8002012c0208a01001604543ae80a911821a7c42189eb1e5e1344046407b82d6114c24480868097012c053405f89a2351c57a404b8082017c03d80e10096060c50081690d42210c4f588d51182397c47240e180be0104500801111aa1a8442189eb11f2132c7fd407b8002012c070875d00f5024e0208a01122e23b4692809281c3010402f80e1009628040c188c111ca13447dd40e18082280446088d510762d52059c8911ed22592046c8d3047623a203dc21911f9017e02f807b0b7e23f203dc00100962254449405f91fa010403d80f9009628040c181e902d21a8c02f884280f7000402588950022230447c86a31082258c42189eb19563c8c44981950119012e0208d8d009601ec37e80b30b663a542278b83145603842db88c911ba108416c885f10aa1cd4243855f02423e741a540e1889e1bf46c688c711b6108416c885f10aa1cd4243855f02423d041a540b394f202cc0208c29140207a480d40c388420432059c0b321fe21044b1804b1ee202ce0208d8d009601ec37e844f176228ac8078d9480f700046c68041140201ec74a80b30b6e232446e891705b22154244848f11da03c444040b38002231c48a88db05b2215424481d501e223aa03dcd8d0d3e3f0442184cb13d623640df88c4809f210c4f58138809723f400c8347008230a46c68a01009e3a5487f818d1086210426a84d7143627ac4b186c500ca0b843a1877900f6) (ReplayFast.packedGroup 6 0x12c070875d00c6019202cc0010bbe1d740188229165a368c01180671b9202dc02c8e8d00de381c37c8b1c80df00046d18b8d1c0d018e07c891b00d201bc0318843108227ac4dd8db71a9e35740f9833a80df0c8448d4069912216fc47640658096005407c80e10d3e210c42089eb137623946db8d4f11aa07cc1908d5d0675018e10e88fc80bf241400180f9002a0224070808300221a844218841137637540a14055912e16fc48b4015802a029a017c00103da3e1a00ac01500aa00bc06b8d8d17fe3f02017c001002a00bc250806b00be0004035802f089e128400185d301662a440308e6b09ee39fc793868b0d2205f46c689890aaa154404580c11c920c5c08f40619f0e000202fd0ff108627ac4ff847e80bb24a44f58a1b1b1a2fa42308565024a02646a98cf680b7258c4dd801a80ab00bc00a890517fe2a9c26280f911aa0c8422784a10d3e210c420884d143627ac3a689bb12c61cd452e85110ab204841a586c1003623ea005c321001500be482804b01f2057a00dc0190aca1b0c06e8003057a2f8c7ea812700361d1c17987db0f1a0c8452e829907d2027c3278a60802b0054000802f025604a402580f901e205ac0d88489140900be02d801580aa241400081630bda113c2508015079e109c1bf8a8f000217b4152801521da3fd4011844f09420f3c204842706fe00bc07c88d517de0dac34f855906421a2c4268121046a422202dc04b120a03e447c85151b1a3a8c43282d680af23ac13b80ac80ab00bc885404b8112000a024caab041501064e389eb00c500e62dd8a0a805f175405580548057195c220868a8053234c246887480431c5402b40038006029a00bc00100d63724646400b80220f72001c00b002e000c0108009005228040158911108627ac7c784d1021a22fc52988ee80570004005802100522804004800315721d74301818910aa1a84168884311aa085c4e389eb084201146a588be8053005c00180291222210c4f58f8f00561b040fa402b802e000c0148093122100a60008021002e000c0058ab90eba068c30181890d42210c42089eb137605ec5ab900a8043005c893800380020084005801700520024001818914021a8442189eb03a20172010c001002e00a4001802102d22804350884313d607a410584d103f209dc4a78265117d008600b802914020084003869f1086286c4f5802b0926082c262847d070e055a015c69f108627ac47f90d700950086000802900ca04d4010813a8053000400b800b0052180c01780390012000c0c486a1108627ac36184d1005500e600b80e7005100be00080290c0600bc00181690d42210c4f586c31ede14d448281690d4201244204029802e002c07c802f02d21a8442189c713d600a4015845309a208cc105402b91ea00ac45f4029800200bc07c8017001600e42e6812d169616441ce8395030e05fc0118061017e2c7403f802913920d0a01cc1690d42210401c853511820354482402f8032005c005845d001200bc47f89050082031c47d4041803223fc005859900a623ea017c00b0012005c01c849303da07da016c0071f8100ae3c788ee802f002c2e98041089e01d400b86550dfa016c445806f0d1e28ac0f88203067e043c5498ec4802f005c301808d002e180c0158075034600bc016405d81ae1b0a017c1e90016166446a88c1084209941d78eb510b2214c41980b10f5228442b8857318122ecc34f81ad158500b6020844f00ea026c00b84a10c0600bc318830f0a2200b2017c8d5118203ac210402d91aa23047208904802f002c04d802b00ea00b40b481230d42210c00b802f167a0e1c0f480d7014500be4f58d8d00d2030c79f4017800201d4005802b005a05a435088411376026c09180170082113c2e9805f120a2cb401880731b422f9401182ad017e144404081ae805b002c0208075013600ac22785d3094200b401880f5005d00c68488000805f068c6c688d501a2230426283af120a08d45738a64805b000402084a10016020c03a809b0056068c22785350ba6037c59686170452008c0bf80c9006200bc0f4802d098a2354460807d05b2099475a8d9b1c7602bc2b8857300ba04ba051c6a11086271c4f5846f0d8e3cdc45f407d91aa230416c82650f06216442987530f5e328a016c001027a40742ac802d04ae1a2c4c48e4900fa028c14180f2805b00b40148308805f0c3c15b82b313123a0c01740df81be03d606b8f3f01d72164508821a81bf363415680d18016235406f8559026e034206fc2b701a326243458235075e230204dc0410016174c04d8603011a02ae000844f09421d74152801521da0f3c204810481370004020800b1572363402a808d80ea00ac0b4809a80ab000422785d309420a9400a84271d9208e41d580ab203a1e12015c00b008201d4046802b00a9022e22785d301661a2c31b8989026e037c06884c501150346000849301ee15640be851101a2380206fc001026e124c73583a50ab2008c2888117042203461688bab120902ce000806b2066354202ac001089e174c24981ed151203dc7c3847d004a05f409180550736059c6cf82b704023642046c0010016010422785d309262a4400480751b1a02340598637017639ac0c082510d1607f473f8a67001d02ee2e98b5b01ed02ce7bc8904811b01d40468864815726242cf802e8137)) (q (ReplayFast.packedGroup 6 0x1c2ea80e7017e02dc12a80c3005603c47e18715002a03b2013c03f1402009c02181e900c5010e01f8d8d004e43fc42189eb0d8a0b4450d8a01031a135c26a8c29008602b40b0858511f5010e6c686c500060af41a380b1024e23ea01fc03f00963634013808f1b7243fa01fc04b185236340138003057a117401f808700860184351818d10aa26cc42188491082135426b82eb14361d3440e89bb0e7e1d0c2c187cb01a6228c4988165032637fc0504087810e00fe2438c291b1a00fc47d408f839e23d2030c06111b5021e01383470d46212440e821f00c31a8c4218a1b13d630a46c6802700060af40c68a77024e3f5406e80b0809f228c01d8896804f01840138007140230a40d481690d46210c4208a1b13d61d34016cd8d0416020c251402780c206a40438d8d1852009c333802d009e024434f801d1f822b8c17682eb1086210427180b5143627ac0a88461106501ae0038169049e024c494402798523634043806103521a7c7e088431082286c4e389eb13761b140358027011e0374230873d024e024e4d9809f129d02460d588e2804f023c0038029091a222443f80271101023e46988f511d6009c47640418d3a210c4f584d100821b0a043c34700c223946148d8d00060af434f8fc1108613942718a1b13d61d3436280b1024e079449089291de242ea020c45309a2000c15e869d13de2d3442181f307ee0102030c061140236340d48c290d3e3f044218841143627ac3a688fb0107135c26a8585024e02d40a8814f017a20ca030c0611b1a06a4614869f1f82210c4248841143627ac40e89bb0d8a03740358fd5024e161405a814d1e9e2412035c9211b8624a2032cfc10d8a037422e8127020216143a180a5016901860018067013a058404d80b71b1a012c01280110d3a210c50d89eb175a025c4cb8916809f248c0668920808730a44948ef1011d00fe7e0869f098a210c01f847c802f02dc07940159746024a003c0a7002a005c02185b3000e021c02780b31222210c4f588ff0d86171c63e404f810e001c0218017002a07e42688106800f010c027801501aa038400340438086021c0278fc1098a0182021c087002e010c472402f8032224200bc015002e077450089050006013c07c8015002e01ac7e0802f1222210c4f586c5021214d4424882f010634a406e884d0e6a21044dd809105d625bc4498ae90482190c032835a81230af444780b119022182041c0dd11a622441a290b880d700540e840659ac2076a00bca01002e03e400a806501d601ac1868841137604242e082b880d7005c03280eb0352280403581090106241400b859901f223ec46a83210d3e3f046f08843108228442718a1b13d626ec4b1850f0d8a35bc370877f02021d0c69d80908107013c01788e480d7005400b806501d63e9a00bc01711ca036404180870085017e47e8153120900b6476815311e9005e0418087009e000c0358497005a3f042628017090a0e84051402d809e125c035805f0106021c07c8015005a131487f8485108621241c389eb0e621b1416880fd02c20f1449189211e22340444c405f8106021c02781a901aa03ec063805f1f81027e0a880b48107005405480fb007300e4067405f802a02a407c84d109aa135c08688ef11d603141af88ed108621244208ae3143627ac417881d12c6049c124896f016a02e404f404f80be020c008804f010f005407f4083810e0054081810501061b0c42c8a111222019407540838212041404381030022005407c8a01120a017c30180c112222ab4421884103e627ac4dd8dcd11f2071c089808305da234a084c01511fd040e00a8103020a041e36181ff10b100b600a802c820b017c7b74083802203e442188411096213446a89c71376258c4048735190a020a02fc0e10096017c00a80070d3e210c50d89eb0022040c04b8bad14ee246416880fd02c20c42081c0151f4d01d616782bb015e01d40114087802a004404380d901fe013a06cc0f9002a280448280c71222210446a89bb210d031e50080fb002a0662043c0e101f2005402f80110d42212440e882f108627ac05480c7122a225c46c8919010e245c12484ce818f0054085408381060c8437080d90679006600c80c680a70064029410180320702000ca55000103f6700800081b3006406c40fb8eba000207ac1b9000103ce0c5800081e30aa400040eb94fe0002073c5a90001037e3c5800081ab058c000409d813a0002007c00f000103464fd80008187072400040c19572000205fc13b000102de1b08000801b003400040b580323db2059d0e7000102c600c82f2815f3c9c00040ad82ce0002055c0191d1d028e6d1800081372fe4000409987fa000204acb470001024e3aa800080db01b4000406b80d60002046c2850001022e148800081030bf4000407f85fe000203ec2f7000101d60c3800080e70614000406f82f20002033c29f000101961528000802b005435c800280c73a546c68c2921fe0634421884909a2135426b8a1b0f8a207444888eb11da3ee46de8be704d228bc1b98d7880bf000407c80f0802b005405340598642234a00ac001002a03e400182bd0eba038402f84a1089e012c02c80631146238c47a8931032a114c26885bf016a3e247e0884310920bb43da881d182e28b41f885f10129018e0008003002a017c250844f00b2) (ReplayFast.packedGroup 5 0x35b2017c02f006e1a7c424882f108627ac00182bd14a22c7c31d80dd007d00be01788ee808300ac00c8005068e012c00381890082239201fcdcb016100ae00c80090009006600c802a80773e940a98e78805f001c10a80408057017c47f4019805600bc48280071e721a7c01d88fd0d3e21044dd8019108627ac6ec8849103a15ac4d18651064a1d2c4aa83f11f8221542718206807b001c5588880807721044dd8849103a210c46e8f1b0ad62b54328833300f100d622e800700520102017c02b0d3e21044dd802f0d3e212440e80050006000447e90231f7900be47a80591e75000603985e10002105c318802d80da02ba015c69f000a000c04c89051092207417d8fbc804f0fdc0554021942200ec482401d80ea120a00dc849103a001c44481e71101006619182da800b029c00186b9000e001400c81690d3a210c4f5801d0416006c26888f511d600bc477401d800e00640b4869d10861d344f58a1b108206a4105801b005a134413b4019800a000c15e845d1b1a006c010834700321a7c7e0801d1252210c26b84d50aca02c450d89eb024d0086010801b1b1a001400182bd0d3e3f0400e88431082135c26a8a1b00560bac39f89051376034a010c01b1b1a00140d48021061a3f044218841143627ac3a689bb0572159404140218006019c05b809b004a006c6c680110d3a210c4f58035012d006e0028905003a363447d869f1082258c4dd88430e9a27ac50d801a80330014013859911fe23ec00c8052800b001c0108d8d008605a434e8a77108621044f589bb0416037400284d5021a1344175819b11e900166c68007008605a434e8843143627ac1058a77007a14d402b80dd000a00fc02e88a2807f363434e884313d6286c420874d11f6016c53b403d800e36340218169007d0016003804302d21a7442189eb0416363453b8a1b0e9a06a4002853500ae138c06e803d05d61ca403089290aca01aa030cd8d14ee1a7442189eb0416037450d84e305d61cfc42587651082258c4dd874d000e0c84506801b10fe01dc0f0400581ba36340d98ee51b7a15940f78fd50e7e02d43ea8005029e0e3a015c88f0056236a021c021000e010c34f8843024600d447d404f811607640368024808706a46c6869f1086286c4f588fb1f822f8c2b283f500c900f6010869f1082258c4dd88430e9a27ac50d8d8d11c6006c46d4021804200f201fca770d3a210c4f5820b1082258c4dd874d143606cc00d8ee4807b001c0b48003068e239402080888043009c0108027002a36341a3800700060af4008869d14ee210c5088a1b13d6082c06e804b09aa013c01e802b824a02c200ac00300fa))) (q (q (ReplayFast.packedGroup 4 0x195c16a81d900f619ec112802d0045002e46a800b123d005600a801380061ae400c8005000e000c00d816d028a04a42dd85bf028e039404c800102d6063c0d880128037001400e801b004e074c014804b09a2211442c88670d863c7401d8f048053001401c8019000e23f42dd8070804f006c00e8005005201a448d804b09a2009c01786a1155a210c42082ed13d626ec01b402f800a01a400388fd091a0212013c027000900a6025801900e6006c00e80050b66001c017808b0b2601141c38033006a114c3f284750052241424687e3137600f201ac01d11c900ce025801d01ad00be00285b30006020403f804c804f11ec498401b800e0074002801900060264025816900d213442298347057a1a843f28843003601444e389eb18821b1c010c0270d85007600c8005003a00cc01c401d8042006400285b3000e000c000891b073e060c02a802f003a132c1e3872f10f100be036863101a1008600c800500060d1c04c8039030601540088089004203a2015c4d100910066885800580061ae4053869f108627ac025802b000a006447a8dbb126d006601f802e800b00ac020804b000e1a7c0028019031221044dd884313d6271c01a80db006e23d42688fc11882180c1464035806a234a01fc0db0d3e21044dd884313d600de06980cb07e2) (ReplayFast.packedGroup 3 0x271c0448d4b11c90026004801280030004002800b002207e2005c0010796001400985b3000601f405b80e700ce027405f809b002e009400780ef07560e6476583db0386046a000c0030016004c0608603000e06240398623015e011400088e5146a012a005c0030d72002c4728011800e05a4015804a8017002c00980050b66000c02484870022113c5488015003213ec73580e30116003c0cf81d880330054009800301ea01bc0cf804e802b005400980070006028c040807f0736007c27b80e3090a06f405d808d033e1a0c758400b8096132c2628015002600142d980070006002c249844f01ee02ec548806f033e)) (q (ReplayFast.packedGroup 2 0x142d9800b002600c459680230006028c00080070246003406f4009800a16cc0058031165a008c0648347009600240f480070026002c0c48003057a1a8442189c713d62394268846f0042353a004c009001700045ff80048003000c35c80010012000c03980130182025420480af008a001c0c486a11086) (ReplayFast.packedGroup 0 0x11c05380030002077400240038012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h43 h53 h58 h59 h61 h64 h91 h100 h107 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1097 70),(R u70 Z1944 70),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z4026,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2167 u105 105) u122 122),Z2893⟩,⟨⟨(R u7 Z700 7),(R (R Z4129 u43 43) u107 107),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1514,Z2372,Z3300⟩,⟨Z882,(R u65 Z1673 65),Z2557,Z3509⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3803,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),(R u7 Z1978 7),Z2790⟩,⟨⟨Z575,Z4046,Z575,Z575⟩,Z1413,(R u100 Z2267 100),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z739,Z4147,Z739,Z739⟩,(R u27 Z1541 27),(R Z2404 u43 43),Z3319⟩,⟨Z931,Z1736,(R Z2615 u59 59),Z3569⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3858,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1181,Z2040,Z2813⟩,⟨⟨Z618,(R (R Z4080 u43 43) u107 107),Z618,Z618⟩,Z1430,(R u125 Z2305 125),Z3178⟩,⟨Z784,(R Z1582 u91 91),Z2444,Z3373⟩,⟨Z988,(R u100 Z1840 100),Z2658,Z3617⟩⟩,⟨⟨⟨Z453,Z3880,Z453,Z453⟩,(R u57 Z1225 57),Z2122,Z2850⟩,⟨⟨(R u70 Z661 70),Z4100,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1490,Z2345,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z845,Z1629,Z2487,Z3425⟩,⟨(R u6 Z1060 6),(R (R Z1902 u69 69) u117 117),Z2686,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),(R u70 Z1950 70),(R u53 Z2757 53)⟩,⟨⟨Z531,Z4031,Z531,Z531⟩,Z1312,Z2235,Z2907⟩,⟨⟨(R u7 Z706 7),Z4133,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1522,Z2378,Z3304⟩,⟨(R Z892 u66 66),Z1701,(R Z2566 u58 58),Z3519⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3826,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),(R u71 Z1994 71),Z2794⟩,⟨⟨Z579,Z4052,Z579,Z579⟩,Z1417,Z2278,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z755,Z4152,Z755,Z755⟩,(R u27 Z1546 27),Z2418,Z3327⟩,⟨Z951,(R u100 Z1773 100),Z2639,Z3575⟩⟩,⟨⟨⟨Z425,Z3862,Z425,Z425⟩,Z1194,(R u100 Z2048 100),(R u53 Z2818 53)⟩,⟨⟨Z633,Z4084,Z633,Z633⟩,(R Z1451 u61 61),Z2331,(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z791 u72 72),(R (R Z1609 u28 28) u64 64),(R Z2458 u64 64),Z3380⟩,⟨Z999,(R u100 Z1848 100),Z2674,Z3633⟩⟩,⟨⟨⟨Z460,Z3884,Z460,Z460⟩,(R u57 (R u27 Z1232 27) 57),Z2130,Z2860⟩,⟨⟨(R u70 Z673 70),Z4115,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1494,Z2355,(R (R Z3237 u59 59) u61 61)⟩,⟨Z856,Z1635,(R u57 Z2497 57),Z3443⟩,⟨(R u6 Z1069 6),(R u6 Z1912 6),(R u100 Z2690 100),Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3778,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1116 7),(R u7 Z1965 7),(R u53 Z2761 53)⟩,⟨⟨Z554,Z4037,Z554,Z554⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2245 u36 36) u43 43),Z2911⟩,⟨⟨(R u71 Z721 71),Z4138,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1528,Z2382,Z3308⟩,⟨(R u27 Z900 27),(R u100 Z1720 100),(R (R Z2589 u113 113) u122 122),Z3534⟩⟩,⟨⟨⟨Z368,Z3830,Z368,Z368⟩,(R u71 Z1155 71),(R u71 Z2003 71),(R Z2801 u117 117)⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,Z1421,Z2287,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R Z763 u8 8),Z4157,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u27 Z1552 27),(R Z2433 u107 107),Z3335⟩,⟨(R Z973 u28 28),(R u100 Z1826 100),(R (R Z2644 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨Z434,Z3868,Z434,Z434⟩,Z1202,(R Z2061 u72 72),Z2823⟩,⟨⟨(R u6 Z642 6),Z4089,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,Z2335,(R u125 Z3192 125)⟩,⟨(R u1 Z800 1),(R (R Z1613 u28 28) u64 64),Z2464,Z3386⟩,⟨Z1003,Z1852,Z2678,Z3644⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4016,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1274,(R Z2140 u58 58),(R Z2880 u64 64)⟩,⟨⟨(R u70 Z679 70),Z4120,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,Z2360,Z3291⟩,⟨(R Z866 u2 2),Z1639,(R u57 (R u53 Z2505 53) 57),Z3469⟩,⟨(R u6 Z1076 6),(R u6 Z1920 6),(R u53 Z2703 53),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3786,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1124 7),(R u7 Z1973 7),Z2767⟩,⟨⟨Z566,Z4041,Z566,Z566⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u100 Z2263 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z729 71),Z4143,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1535 27),Z2390,Z3313⟩,⟨(R u27 Z916 27),Z1727,Z2594,Z3563⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3839,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1172,Z2025,(R u53 Z2807 53)⟩,⟨⟨Z609,Z4061,Z609,Z609⟩,(R Z1425 u91 91),(R Z2297 u61 61),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z775,Z4165,Z775,Z775⟩,Z1569,Z2437,Z3351⟩,⟨Z979,(R u100 Z1830 100),Z2651,Z3613⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3876,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1212 u72 72),(R u57 Z2081 57),Z2839⟩,⟨⟨(R u6 Z650 6),Z4094,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1485,Z2340,(R Z3210 u122 122)⟩,⟨(R u65 Z821 65),Z1624,Z2483,Z3412⟩,⟨Z1035,(R Z1874 u5 5),Z2682,Z3668⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),(R (R Z4022 u43 43) u107 107),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R (R Z1291 u28 28) u58 58),Z2154,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z691 7),(R (R Z4124 u43 43) u107 107),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,Z2367,Z3296⟩,⟨Z873,(R u1 Z1650 1),Z2547,Z3491⟩,⟨(R u70 Z1089 70),(R u6 Z1925 6),(R u53 Z2713 53),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1099 70),(R u70 Z1946 70),Z2753⟩,⟨⟨Z527,Z4028,Z527,Z527⟩,Z1306,(R (R Z2168 u105 105) u122 122),Z2894⟩,⟨⟨(R u7 Z701 7),(R (R Z4130 u43 43) u107 107),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1518,Z2374,Z3301⟩,⟨Z884,(R u65 Z1679 65),(R Z2562 u58 58),Z3512⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3805,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1142 71),(R u71 Z1988 71),Z2791⟩,⟨⟨Z576,Z4047,Z576,Z576⟩,Z1414,Z2268,(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨Z746,Z4149,Z746,Z746⟩,Z1543,Z2410,Z3320⟩,⟨Z937,(R Z1744 u66 66),(R Z2616 u59 59),Z3570⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3859,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1184 u8 8),(R u100 Z2042 100),Z2814⟩,⟨⟨Z619,Z4081,Z619,Z619⟩,Z1433,(R Z2324 u105 105),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z786 u72 72),(R Z1583 u91 91),Z2446,Z3375⟩,⟨Z989,(R u100 Z1841 100),Z2660,Z3619⟩⟩,⟨⟨⟨Z454,Z3881,Z454,Z454⟩,(R u57 Z1226 57),Z2124,(R Z2856 u117 117)⟩,⟨⟨(R u70 Z664 70),Z4101,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1491,Z2346,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z847,Z1630,(R u57 Z2490 57),Z3427⟩,⟨(R u6 Z1063 6),(R (R Z1904 u69 69) u117 117),(R u100 Z2687 100),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R u70 Z1951 70),(R u53 Z2758 53)⟩,⟨⟨Z540,Z4032,Z540,Z540⟩,(R (R Z1317 u89 89) u122 122),Z2236,Z2908⟩,⟨⟨(R u71 Z714 71),Z4134,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1523,Z2379,Z3305⟩,⟨(R Z894 u66 66),Z1710,(R Z2567 u58 58),Z3521⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3827,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R u71 Z1997 71),Z2796⟩,⟨⟨Z580,(R (R Z4053 u43 43) u107 107),Z580,Z580⟩,Z1418,Z2280,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z758,Z4154,Z758,Z758⟩,(R u27 Z1547 27),(R Z2429 u107 107),Z3328⟩,⟨Z952,(R u100 Z1775 100),(R (R Z2641 u113 113) u123 123),Z3577⟩⟩,⟨⟨⟨Z428,Z3863,Z428,Z428⟩,Z1196,(R u100 Z2049 100),(R u53 Z2819 53)⟩,⟨⟨(R u6 Z635 6),Z4086,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1453 u61 61),Z2332,(R (R Z3183 u58 58) u61 61)⟩,⟨Z792,(R (R Z1610 u28 28) u64 64),(R Z2459 u64 64),Z3382⟩,⟨Z1000,(R u100 Z1849 100),Z2675,Z3635⟩⟩,⟨⟨⟨Z463,Z3885,Z463,Z463⟩,(R u57 Z1234 57),Z2132,Z2865⟩,⟨⟨(R u70 Z674 70),Z4116,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1496,Z2356,(R u125 Z3241 125)⟩,⟨Z858,Z1636,(R u57 (R u53 Z2499 53) 57),Z3445⟩,⟨(R u6 Z1071 6),(R u6 Z1914 6),Z2691,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3780,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1118 7),(R u7 Z1967 7),(R u53 Z2762 53)⟩,⟨⟨Z557,(R (R Z4038 u43 43) u107 107),Z557,Z557⟩,(R Z1321 u122 122),(R u100 Z2260 100),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z723 71),Z4139,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1531,Z2384,Z3309⟩,⟨Z905,(R u100 Z1721 100),(R (R Z2591 u113 113) u122 122),Z3545⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3833,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),(R u71 Z2004 71),(R Z2803 u117 117)⟩,⟨⟨(R Z601 u5 5),Z4057,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1422 u91 91),Z2289,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z769,Z4162,Z769,Z769⟩,(R u27 Z1553 27),(R Z2434 u107 107),Z3337⟩,⟨(R Z975 u28 28),(R u100 Z1827 100),Z2647,Z3593⟩⟩,⟨⟨⟨Z437,Z3873,Z437,Z437⟩,Z1204,(R u57 Z2070 57),Z2824⟩,⟨⟨(R u6 Z644 6),Z4091,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1482,Z2336,(R u125 Z3194 125)⟩,⟨(R u1 Z802 1),Z1616,Z2475,Z3388⟩,⟨(R u53 Z1013 53),(R u53 Z1860 53),(R u100 Z2679 100),Z3651⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4018,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1275,(R Z2141 u58 58),(R Z2881 u64 64)⟩,⟨⟨Z682,Z4121,Z682,Z682⟩,Z1502,Z2361,Z3292⟩,⟨(R Z868 u2 2),(R u1 Z1644 1),(R u57 (R u53 Z2506 53) 57),Z3470⟩,⟨(R u6 Z1077 6),(R u6 Z1921 6),(R u53 Z2706 53),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3787,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1126 7),(R u7 Z1974 7),Z2768⟩,⟨⟨Z567,Z4042,Z567,Z567⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u100 Z2264 100),Z3052⟩,⟨⟨(R u71 Z730 71),Z4144,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1538,Z2392,Z3314⟩,⟨(R Z921 u3 3),(R u100 Z1730 100),Z2595,Z3564⟩⟩,⟨⟨⟨Z391,Z3840,Z391,Z391⟩,Z1174,(R (R Z2033 u8 8) u36 36),(R u53 Z2808 53)⟩,⟨⟨Z610,Z4062,Z610,Z610⟩,(R Z1426 u91 91),(R Z2299 u61 61),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z777,Z4166,Z777,Z777⟩,Z1570,Z2439,Z3352⟩,⟨Z980,(R u100 Z1831 100),Z2652,Z3614⟩⟩,⟨⟨⟨Z448,Z3877,Z448,Z448⟩,(R Z1213 u72 72),(R u57 Z2083 57),Z2840⟩,⟨⟨(R u6 Z651 6),Z4095,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1486,Z2341,Z3211⟩,⟨(R u65 Z824 65),Z1626,Z2484,Z3415⟩,⟨(R (R Z1053 u69 69) u117 117),Z1879,(R u100 Z2683 100),Z3670⟩⟩,⟨⟨⟨Z501,Z4023,Z501,Z501⟩,(R (R Z1292 u28 28) u58 58),Z2161,Z2887⟩,⟨⟨(R u7 Z694 7),(R (R Z4125 u43 43) u107 107),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,Z2368,Z3297⟩,⟨Z875,(R u1 Z1653 1),Z2548,Z3495⟩,⟨(R u70 Z1091 70),(R u70 Z1935 70),(R (R u53 Z2721 53) u61 61),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1100 70),(R u70 Z1947 70),(R u53 Z2754 53)⟩,⟨⟨Z528,Z4029,Z528,Z528⟩,Z1307,(R Z2169 u122 122),Z2899⟩,⟨⟨(R u7 Z703 7),(R (R Z4131 u43 43) u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1519,Z2376,Z3302⟩,⟨Z886,(R (R Z1687 u105 105) u113 113),(R Z2563 u58 58),Z3515⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3806,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),(R u71 Z1991 71),Z2792⟩,⟨⟨Z577,Z4049,Z577,Z577⟩,Z1415,(R u100 Z2269 100),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨Z749,Z4150,Z749,Z749⟩,Z1544,Z2412,Z3321⟩,⟨(R (R Z945 u67 67) u91 91),Z1746,(R Z2618 u59 59),Z3572⟩⟩,⟨⟨⟨Z421,Z3860,Z421,Z421⟩,(R Z1186 u8 8),(R u100 Z2043 100),Z2815⟩,⟨⟨(R Z627 u69 69),Z4082,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1439,Z2329,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z787 u72 72),(R Z1586 u91 91),Z2448,Z3376⟩,⟨Z990,(R u100 Z1846 100),Z2662,Z3620⟩⟩,⟨⟨⟨Z457,Z3882,Z457,Z457⟩,(R u57 (R u27 Z1229 27) 57),Z2126,(R Z2858 u117 117)⟩,⟨⟨(R u70 Z667 70),(R (R Z4113 u43 43) u107 107),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1492,Z2348,(R (R Z3235 u61 61) u64 64)⟩,⟨Z849,Z1633,(R u57 (R u53 Z2493 53) 57),Z3437⟩,⟨(R u6 Z1065 6),Z1905,Z2688,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,Z1952,(R u53 Z2759 53)⟩,⟨⟨(R Z552 u28 28),Z4034,(R Z552 u28 28),(R Z552 u28 28)⟩,(R (R Z1318 u89 89) u122 122),Z2239,Z2909⟩,⟨⟨(R u71 Z717 71),Z4136,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1525,Z2380,Z3306⟩,⟨(R Z896 u66 66),(R (R Z1715 u2 2) u36 36),Z2586,Z3524⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3828,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R u71 Z2000 71),Z2797⟩,⟨⟨Z590,Z4054,Z590,Z590⟩,Z1419,Z2281,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z760 u8 8),Z4155,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1549,(R Z2430 u107 107),Z3331⟩,⟨Z958,(R u100 Z1778 100),(R (R Z2642 u113 113) u123 123),Z3579⟩⟩,⟨⟨⟨Z431,Z3864,Z431,Z431⟩,Z1198,Z2051,(R u53 Z2820 53)⟩,⟨⟨(R u6 Z638 6),Z4087,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1454 u61 61),Z2333,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u1 Z795 1),(R Z1611 u64 64),(R Z2460 u64 64),Z3384⟩,⟨Z1001,(R u100 Z1850 100),(R u100 Z2676 100),Z3641⟩⟩,⟨⟨⟨Z466,Z3886,Z466,Z466⟩,(R u57 Z1235 57),Z2135,Z2866⟩,⟨⟨(R u70 Z676 70),Z4117,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1497,Z2357,(R u125 Z3252 125)⟩,⟨Z860,Z1637,(R u57 Z2502 57),Z3446⟩,⟨(R u6 Z1073 6),(R u6 Z1915 6),(R u100 Z2692 100),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3783,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1120 7),(R u7 Z1968 7),Z2764⟩,⟨⟨Z560,Z4039,Z560,Z560⟩,(R u27 Z1333 27),Z2261,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z726 71),Z4140,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,Z2385,Z3310⟩,⟨(R u27 Z907 27),(R u100 Z1722 100),(R (R Z2592 u113 113) u122 122),Z3546⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3835,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,Z2011,(R Z2804 u117 117)⟩,⟨⟨(R Z602 u5 5),Z4059,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1423 u91 91),Z2291,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z771,Z4163,Z771,Z771⟩,Z1562,Z2435,Z3339⟩,⟨(R Z976 u28 28),(R u100 Z1828 100),Z2648,Z3596⟩⟩,⟨⟨⟨Z440,Z3874,Z440,Z440⟩,Z1207,(R u57 Z2072 57),Z2837⟩,⟨⟨(R u6 Z647 6),(R (R Z4092 u43 43) u107 107),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1483,Z2337,Z3199⟩,⟨(R u1 Z804 1),Z1619,Z2477,Z3390⟩,⟨(R u53 Z1022 53),(R u53 Z1866 53),Z2680,Z3661⟩⟩,⟨⟨⟨Z474,Z4019,Z474,Z474⟩,Z1277,(R Z2142 u58 58),(R Z2883 u64 64)⟩,⟨⟨Z686,Z4122,Z686,Z686⟩,Z1505,Z2362,Z3294⟩,⟨(R Z869 u2 2),(R u1 Z1647 1),Z2541,Z3472⟩,⟨Z1079,(R u6 Z1923 6),(R u53 Z2707 53),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3789,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),(R u7 Z1976 7),Z2770⟩,⟨⟨Z569,Z4044,Z569,Z569⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2265,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4145,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1539 27),Z2396,Z3317⟩,⟨Z925,(R u100 Z1731 100),Z2601,Z3566⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3841,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1176,(R (R Z2034 u8 8) u36 36),Z2811⟩,⟨⟨Z612,Z4077,Z612,Z612⟩,Z1428,(R Z2301 u61 61),(R u125 (R Z3155 u117 117) 125)⟩,⟨⟨Z778,Z4167,Z778,Z778⟩,Z1576,Z2440,Z3353⟩,⟨Z982,(R u100 Z1836 100),Z2654,Z3615⟩⟩,⟨⟨⟨Z450,Z3878,Z450,Z450⟩,(R u57 (R u27 Z1220 27) 57),Z2117,Z2841⟩,⟨⟨(R u6 Z653 6),Z4096,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1487,Z2342,Z3231⟩,⟨(R u65 Z830 65),Z1627,Z2485,Z3417⟩,⟨(R (R Z1054 u69 69) u117 117),Z1880,Z2684,Z3689⟩⟩,⟨⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z4024,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2164 u105 105) u122 122),Z2888⟩,⟨⟨(R u7 Z695 7),(R (R Z4126 u43 43) u107 107),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2369,Z3298⟩,⟨Z876,(R u1 Z1659 1),Z2551,Z3498⟩,⟨(R u70 Z1093 70),(R u70 Z1938 70),(R (R u53 Z2722 53) u61 61),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3760,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1102 70),(R u70 Z1949 70),(R u53 Z2755 53)⟩,⟨⟨Z529,Z4030,Z529,Z529⟩,Z1309,Z2223,Z2906⟩,⟨⟨(R u7 Z704 7),Z4132,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1520,Z2377,Z3303⟩,⟨Z889,Z1693,(R Z2565 u58 58),Z3517⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3823,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1146 71),(R u71 Z1993 71),Z2793⟩,⟨⟨Z578,Z4050,Z578,Z578⟩,Z1416,Z2276,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z751,Z4151,Z751,Z751⟩,(R u27 Z1545 27),Z2416,Z3323⟩,⟨(R (R Z950 u67 67) u91 91),(R (R (R Z1768 u3 3) u36 36) u43 43),Z2627,Z3574⟩⟩,⟨⟨⟨Z424,Z3861,Z424,Z424⟩,(R Z1187 u8 8),Z2045,(R u53 Z2817 53)⟩,⟨⟨(R Z631 u69 69),Z4083,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1450 u61 61),Z2330,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z789 u72 72),Z1587,(R Z2456 u64 64),Z3378⟩,⟨Z998,(R u100 Z1847 100),Z2665,Z3632⟩⟩,⟨⟨⟨Z459,Z3883,Z459,Z459⟩,(R u57 (R u27 Z1231 27) 57),Z2128,Z2859⟩,⟨⟨(R u70 Z670 70),Z4114,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,Z2351,(R (R Z3236 u59 59) u64 64)⟩,⟨Z854,Z1634,(R u57 Z2496 57),Z3441⟩,⟨(R u6 Z1067 6),(R u6 Z1909 6),(R u100 Z2689 100),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3776,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1113 7),(R u7 Z1962 7),(R u53 Z2760 53)⟩,⟨⟨(R Z553 u28 28),Z4035,(R Z553 u28 28),(R Z553 u28 28)⟩,(R (R Z1319 u89 89) u122 122),Z2242,Z2910⟩,⟨⟨(R u71 Z720 71),Z4137,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1526,Z2381,Z3307⟩,⟨Z898,(R (R Z1716 u2 2) u36 36),(R (R Z2588 u113 113) u122 122),Z3531⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3829,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1153 71),(R u71 Z2002 71),(R Z2800 u117 117)⟩,⟨⟨Z596,Z4055,Z596,Z596⟩,Z1420,Z2283,(R Z3104 u122 122)⟩,⟨⟨(R Z761 u8 8),Z4156,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1550,(R Z2431 u107 107),Z3333⟩,⟨Z964,(R (R Z1798 u67 67) u107 107),(R Z2643 u113 113),Z3589⟩⟩,⟨⟨⟨Z433,Z3866,Z433,Z433⟩,Z1200,(R u100 Z2054 100),(R u53 Z2821 53)⟩,⟨⟨(R u6 Z641 6),Z4088,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1475 u89 89),Z2334,(R u125 Z3186 125)⟩,⟨(R u1 Z798 1),(R (R Z1612 u28 28) u64 64),(R Z2461 u64 64),Z3385⟩,⟨Z1002,(R u100 Z1851 100),Z2677,Z3642⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4015,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1269,(R Z2138 u58 58),Z2869⟩,⟨⟨(R u70 Z677 70),Z4119,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,Z2359,(R Z3262 u123 123)⟩,⟨Z863,Z1638,(R u57 Z2503 57),Z3456⟩,⟨(R u6 Z1074 6),(R u6 Z1918 6),(R u100 Z2693 100),Z3727⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3784,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),(R u7 Z1971 7),Z2765⟩,⟨⟨Z565,Z4040,Z565,Z565⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2262,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z727 71),Z4141,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2386,Z3311⟩,⟨(R u27 Z913 27),Z1724,(R Z2593 u122 122),Z3550⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3837,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1164,Z2019,Z2806⟩,⟨⟨Z607,Z4060,Z607,Z607⟩,(R Z1424 u91 91),Z2294,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z772,Z4164,Z772,Z772⟩,Z1563,Z2436,Z3341⟩,⟨Z978,(R u100 Z1829 100),Z2649,Z3602⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3875,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1210 u72 72),(R u57 Z2074 57),Z2838⟩,⟨⟨(R u6 Z648 6),Z4093,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1484,Z2339,Z3200⟩,⟨(R u1 Z806 1),Z1621,Z2482,Z3408⟩,⟨(R Z1025 u5 5),(R u53 Z1869 53),(R u100 Z2681 100),Z3663⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4021,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1286,(R Z2143 u58 58),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z688 7),(R (R Z4123 u43 43) u107 107),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1508,Z2366,Z3295⟩,⟨Z872,(R u1 Z1649 1),Z2545,Z3488⟩,⟨(R u70 Z1086 70),(R u6 Z1924 6),(R u53 Z2712 53),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3801,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),(R u7 Z1977 7),Z2771⟩,⟨⟨Z574,Z4045,Z574,Z574⟩,Z1412,(R u100 Z2266 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z735,Z4146,Z735,Z735⟩,(R u27 Z1540 27),Z2398,Z3318⟩,⟨Z928,(R u100 Z1733 100),Z2607,Z3568⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3854,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1178,(R u100 Z2038 100),Z2812⟩,⟨⟨Z613,Z4079,Z613,Z613⟩,Z1429,(R Z2302 u61 61),Z3158⟩,⟨Z781,(R Z1581 u91 91),Z2442,Z3372⟩,⟨Z985,(R u100 Z1839 100),Z2656,Z3616⟩⟩,⟨⟨⟨Z451,Z3879,Z451,Z451⟩,(R u57 Z1223 57),Z2121,Z2849⟩,⟨⟨Z656,Z4098,Z656,Z656⟩,Z1488,Z2343,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R Z840 u89 89) u113 113),Z1628,Z2486,Z3422⟩,⟨Z1057,(R (R Z1901 u69 69) u117 117),(R u100 Z2685 100),Z3690⟩⟩,⟨⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z4025,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R Z1294 u58 58),(R (R Z2166 u105 105) u122 122),Z2889⟩,⟨⟨(R u7 Z697 7),(R (R Z4128 u43 43) u107 107),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,Z2371,Z3299⟩,⟨Z880,(R u65 Z1670 65),Z2554,Z3500⟩,⟨(R u70 Z1095 70),(R u70 Z1941 70),(R (R u53 Z2724 53) u61 61),Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
