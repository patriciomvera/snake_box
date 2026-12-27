import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 169328817668149) (lf 6107619411) (lf 1080995317913796782)) (node (node (lf 102815008792731) (lf 126457259802696) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 123709890977949) (lf 141304224686305)) (node (lf 125906229436579) (lf 141300197728433) (lf 9445746397716005126304) (lf 3473719)) (node (lf 11879686315) (lf 1663051) (lf 8855486620552901755048) (lf 3309935))) (node (node (node (lf 1695919) (lf 109963242962996) (lf 1695919) (lf 1695919)) (lf 11437260579666835849238) (lf 1540282755446358086) (lf 132507192107217)) (node (node (lf 12684861589) (lf 128657222615126) (lf 12684861589) (lf 12684861589)) (lf 139101174472861) (lf 9298167940976811278492) (lf 3514795)) (node (lf 127004935774371) (lf 117111747289283) (lf 127558718357668) (lf 3424585)) (node (lf 3154468903) (lf 14832738507) (lf 1941613) (lf 3187075))) (node (node (node (lf 954848893111279762) (lf 123157516910646) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737953443865) (lf 1745097) (lf 24831082578)) (node (node (lf 14966579355) (lf 131956697071716) (lf 14966579355) (lf 14966579355)) (lf 4228309023) (lf 105784551419033653416149022) (lf 3473689)) (node (lf 97318121824421) (lf 1468229558850879559) (lf 130857454854310) (lf 3473751)) (node (lf 62125695688745) (lf 7449731143) (lf 132507057823917) (lf 1245208))) (node (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 34638710399019) (lf 122610379350171) (lf 139104127525053)) (node (lf 123708011454621) (lf 35738356228129) (lf 1585320401457348688) (lf 3506473)) (node (lf 1400875) (lf 1477237857751474246) (lf 15638257893) (lf 3391845)) (node (lf 1080969475564880044) (lf 62128917192783) (lf 7584211023) (lf 92369177608216)))) (node (node (node (node (lf 110512261243017) (lf 116559507521576) (lf 110512261243017) (lf 110512261243017)) (lf 12416622757) (lf 186923151433810) (lf 1974385)) (node (node (lf 120407194820755) (lf 117661971955796) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311925) (lf 139103053766861) (lf 17248952513)) (node (lf 125906229502117) (lf 7121298999747529801888) (lf 1876069) (lf 3391803)) (node (lf 11879686309) (lf 120410416455883) (lf 61030076801099) (lf 3441009))) (node (node (node (lf 1220755) (lf 123157382692916) (lf 1220755) (lf 1220755)) (lf 12282290327) (lf 12617996332616565440534) (lf 141303419363505)) (node (node (lf 2214846491) (lf 125358956118106) (lf 2214846491) (lf 2214846491)) (lf 9298023808194401697964) (lf 53332690034775) (lf 3211535)) (node (lf 127005338427555) (lf 125908377215173) (lf 61029942616103) (lf 3293515)) (node (lf 11879702699) (lf 15906513101) (lf 68727060930661) (lf 3416479))) (node (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 101717107875993) (lf 1646745) (lf 1908921)) (node (node (lf 8191210140627843104918) (lf 138553901154406) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 122610245099727) (lf 3195163)) (node (lf 101716705222823) (lf 127007486189767) (lf 1908841) (lf 3391835)) (node (lf 97318524526761) (lf 14966989007) (lf 139104127590573) (lf 1523770))) (node (node (node (lf 1261038684137005078) (lf 119859653066816) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 1414164371881812010) (lf 122060556427418) (lf 139104060407996)) (node (lf 1008911880453079196) (lf 11806208975238779568160) (lf 15101321437) (lf 3309867)) (node (lf 102816082665643) (lf 180326886932553) (lf 132506789404873) (lf 3539301)) (node (lf 1532085) (lf 1513271053890756686) (lf 61030076833839) (lf 105563317338136)))) (node (node (node (node (lf 1417373) (lf 125355600674856) (lf 1417373) (lf 1417373)) (lf 846777897163456660) (lf 14832804037) (lf 62129856913457)) (node (node (lf 981871590655615122) (lf 126458065109076) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472891) (lf 123709890928797) (lf 3187075)) (node (lf 1026919682631049378) (lf 9445602264933327044768) (lf 195720318328930) (lf 3375425)) (node (lf 15906218149) (lf 120410416439491) (lf 131407546245291) (lf 3359091))) (node (node (node (lf 86321931657363) (lf 131953475846196) (lf 86321931657363) (lf 86321931657363)) (lf 31339772813353) (lf 122609976533143) (lf 132506789224625)) (node (node (lf 6375596055) (lf 138553095848026) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 53332690001951) (lf 3326223)) (node (lf 1035927981128999074) (lf 1026937276696404162) (lf 13208364209916567371814) (lf 3391829)) (node (lf 11745452199) (lf 8707854109071898132676) (lf 132507057873069) (lf 3539325))) (node (node (node (lf 1252047979033116695) (lf 116560715481146) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 12953526453) (lf 52233044189211) (lf 208915598770268)) (node (lf 1297071879269629976) (lf 105015911309471) (lf 1008928926708908190) (lf 3277089)) (node (lf 97318121808009) (lf 127008023044291) (lf 62129454243913) (lf 3375457)) (node (lf 132503030849705) (lf 16040714443) (lf 9298240007368015970476) (lf 1753174))) (node (node (node (lf 12416393367) (lf 128655746220096) (lf 12416393367) (lf 12416393367)) (lf 105016045559963) (lf 1810525) (lf 25636487230)) (node (lf 11476967587) (lf 106115691421873) (lf 15101321377) (lf 3391797)) (node (lf 102816082649251) (lf 13490512009) (lf 128108608430249) (lf 3457383)) (node (lf 1499299) (lf 132506252353741) (lf 132507192090855) (lf 119856968712216)))) (node (node (node (node (lf 647215) (lf 138549740404776) (lf 647215) (lf 647215)) (lf 34638307581975) (lf 120960574849172) (lf 13577312605488242360368)) (node (node (lf 14832345243) (lf 119861129461846) (lf 14832345243) (lf 14832345243)) (lf 106115557138605) (lf 139103053717661) (lf 3350935)) (node (lf 56628540153895) (lf 13624729795) (lf 128108474179749) (lf 3547567)) (node (lf 3288719403) (lf 981897982156300482) (lf 130857723322538) (lf 3506547))) (node (node (node (lf 117108525703317) (lf 109963377180726) (lf 117108525703317) (lf 117108525703317)) (lf 31339772715033) (lf 1843415) (lf 9445818464107209818288)) (node (node (lf 12819112095) (lf 131956428636256) (lf 12819112095) (lf 12819112095)) (lf 4228341815) (lf 6376087639) (lf 3277079)) (node (lf 1333096279248805926) (lf 47834058006599) (lf 131407277777095) (lf 3539285)) (node (lf 16040452263) (lf 7449747535) (lf 139104127639757) (lf 3441023))) (node (node (node (lf 819742003801809042) (lf 125356808634426) (lf 819742003801809042) (lf 819742003801809042)) (lf 12953526425) (lf 12765570287955625000986) (lf 1711436585126035516)) (node (lf 106113677910173) (lf 864796144030826654) (lf 53332690051153) (lf 3375401)) (node (lf 8560081976655523119240) (lf 1035945575462789314) (lf 62129454227497) (lf 3490145)) (node (lf 132504104607917) (lf 8781650092566125297862) (lf 62129856929895) (lf 1884262))) (node (node (node (lf 6789122479188201341064) (lf 117661166649416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819325083) (lf 68725987057749) (lf 210014103650366)) (node (lf 1400995) (lf 141300197744817) (lf 17248821469) (lf 3522869)) (node (lf 837765199746654370) (lf 13490495625) (lf 128108474212521) (lf 3391851)) (node (lf 837769598329962642) (lf 1080987069898670280) (lf 132507192058031) (lf 128653061865496))))) (node (node (node (node (node (lf 1597587) (lf 102265856147496) (lf 1597587) (lf 1597587)) (lf 20669988917) (lf 1744981) (lf 1080995317913600174)) (node (node (lf 120407194837147) (lf 128656283091016) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026805) (lf 121510733455565) (lf 141304224686273)) (node (lf 99517413531813) (lf 106115288670369) (lf 6913040483) (lf 3506487)) (node (lf 11611234469) (lf 181425459019851) (lf 1925227) (lf 3342703))) (node (node (node (lf 13825851550) (lf 116560312827956) (lf 13825851550) (lf 13825851550)) (lf 1396149973036613654) (lf 1540282755446358038) (lf 132507192107185)) (node (node (lf 14832345237) (lf 131955757547606) (lf 14832345237) (lf 14832345237)) (lf 139100905971885) (lf 9298154428528259072156) (lf 3547567)) (node (lf 100617059377319) (lf 125907840311491) (lf 129757741613220) (lf 3457353)) (node (lf 4228243495) (lf 15906480331) (lf 62129722712165) (lf 3219847))) (node (node (node (lf 954862087250813074) (lf 125356540198966) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416639157) (lf 1745049) (lf 2105577)) (node (node (lf 12819095703) (lf 138553766936676) (lf 12819095703) (lf 12819095703)) (lf 96111964126363120197550110) (lf 123710025195735) (lf 3490073)) (node (lf 101716168335525) (lf 1468229559387799623) (lf 127558852591782) (lf 3490135)) (node (lf 62126769446953) (lf 7449862223) (lf 139104396091597) (lf 1376296))) (node (node (node (lf 31338296188951) (lf 109964048269376) (lf 31338296188951) (lf 31338296188951)) (lf 34638710399003) (lf 121510733373595) (lf 140754468831452)) (node (lf 123708011454617) (lf 35738356162593) (lf 1585320401457348640) (lf 3162411)) (node (lf 58827831894059) (lf 180325276262470) (lf 128108608659657) (lf 3424613)) (node (lf 1080969475564880040) (lf 62128917192777) (lf 7584210991) (lf 98966247473176)))) (node (node (node (node (lf 11275534473) (lf 117659019165736) (lf 11275534473) (lf 11275534473)) (lf 12685058197) (lf 22817710162) (lf 62129856946257)) (node (node (lf 120409073901723) (lf 119860995244116) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187765) (lf 139103053766813) (lf 17248821441)) (node (lf 810742502202319010) (lf 9445602264933595545776) (lf 1603340847951945826) (lf 3440955)) (node (lf 12685025453) (lf 120410282221763) (lf 13355938164705535475786) (lf 3457393))) (node (node (node (lf 10403111059) (lf 125356405981236) (lf 10403111059) (lf 10403111059)) (lf 855785096552431766) (lf 14967038151) (lf 132507057856721)) (node (node (lf 2214846487) (lf 126458467762266) (lf 2214846487) (lf 2214846487)) (lf 9298023808194401697948) (lf 53332690034767) (lf 3244303)) (node (lf 127005875298467) (lf 125908377247941) (lf 61029808365639) (lf 3342667)) (node (lf 11879702695) (lf 14832738501) (lf 132507057873125) (lf 3441021))) (node (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 12416639145) (lf 1008923978503880856) (lf 17181769912)) (node (node (lf 1318945) (lf 131957099724906) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 122610245099679) (lf 3244315)) (node (lf 97318121824393) (lf 127008023060679) (lf 62129454243941) (lf 3440987)) (node (lf 106114751783085) (lf 16040730831) (lf 9298240007368016167116) (lf 1572928))) (node (node (node (lf 153935386247193) (lf 123158187999296) (lf 153935386247193) (lf 153935386247193)) (lf 1414164371881811994) (lf 999920078253801626) (lf 1153060608667254972)) (node (lf 1008911880453079192) (lf 11806208975238779502624) (lf 123710025212065) (lf 3178801)) (node (lf 129204361732267) (lf 13490512069) (lf 132506789404841) (lf 3359079)) (node (lf 1482915) (lf 132505178595529) (lf 7449927759) (lf 109961363914776)))) (node (node (node (node (lf 1679517) (lf 126455112319016) (lf 1679517) (lf 1679517)) (lf 1499191) (lf 14832803989) (lf 13577312605488510992464)) (node (node (lf 10805813403) (lf 128657088397396) (lf 10805813403) (lf 10805813403)) (lf 139100906021045) (lf 139103322218701) (lf 3219847)) (node (lf 1368103) (lf 9445602263833815416992) (lf 195720318353509) (lf 3408193)) (node (lf 15906349229) (lf 129206509461699) (lf 130307900137643) (lf 3391859))) (node (node (node (lf 99516071190675) (lf 138550545711156) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813337) (lf 122060220711062) (lf 9445818464107210014928)) (node (node (lf 6375858207) (lf 125359358771296) (lf 6375858207) (lf 6375858207)) (lf 35738356244535) (lf 6510338127) (lf 3162391)) (node (lf 1035927981531652258) (lf 1026937276964839618) (lf 13208337187768711561254) (lf 3424597)) (node (lf 12819226795) (lf 1695823) (lf 139104127639781) (lf 3359103))) (node (node (node (lf 100615985504407) (lf 117660227125306) (lf 100615985504407) (lf 100615985504407)) (lf 12416622761) (lf 52232909905947) (lf 208915598770236)) (node (lf 1297089471455674392) (lf 864796144299327662) (lf 1008928926440472734) (lf 3211559)) (node (lf 128104984289445) (lf 127008023109831) (lf 62129454243881) (lf 3408225)) (node (lf 132504104607919) (lf 14966972615) (lf 9298226494919463764140) (lf 1785946))) (node (node (node (lf 10805780629) (lf 131954281152576) (lf 10805780629) (lf 10805780629)) (lf 12685107371) (lf 53332555817045) (lf 25636356158)) (node (lf 1351843) (lf 141300197744829) (lf 123710025113761) (lf 3424565)) (node (lf 129204361715875) (lf 14027399365) (lf 16175145189) (lf 3506535)) (node (lf 1499283) (lf 132506252353737) (lf 132507192090831) (lf 123155503644696)))) (node (node (node (node (lf 148439304618014) (lf 100067638165556) (lf 148439304618014) (lf 148439304618014)) (lf 1396149973103861798) (lf 1761367) (lf 13577312604388730732592)) (node (node (lf 10805813397) (lf 123159664394326) (lf 10805813397) (lf 10805813397)) (lf 106115557138589) (lf 9298167940976811344076) (lf 3416479)) (node (lf 1324087980348211239) (lf 111063963566275) (lf 130307497435301) (lf 3227975)) (node (lf 3288719399) (lf 1053955576194228418) (lf 1071986469458493610) (lf 3539315))) (node (node (node (lf 117110136316053) (lf 116560447045686) (lf 117110136316053) (lf 117110136316053)) (lf 35737953542185) (lf 1761481) (lf 9445818464106941382832)) (node (node (lf 14966595743) (lf 138553498501216) (lf 14966595743) (lf 14966595743)) (lf 4228341807) (lf 6376087631) (lf 3375385)) (node (lf 1333122668064743462) (lf 56630151028807) (lf 128108608413863) (lf 3359063)) (node (lf 16040583343) (lf 5302214727) (lf 139104127639725) (lf 3473791))) (node (node (node (lf 963857191877664914) (lf 126456320278586) (lf 963857191877664914) (lf 963857191877664914)) (lf 12416524441) (lf 12765570287955624935450) (lf 141304224653533)) (node (lf 106113677910169) (lf 860289795624386718) (lf 53332690051105) (lf 3408169)) (node (lf 8560118005452542083208) (lf 1035945575865450695) (lf 57731139051561) (lf 3514795)) (node (lf 132504104607913) (lf 1712209) (lf 7584211051) (lf 1917034))) (node (node (node (lf 1269787) (lf 119860189937736) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 123709890978005) (lf 17249050865)) (node (lf 99517145063587) (lf 141300197744801) (lf 15101304993) (lf 3359031)) (node (lf 1053937981860438178) (lf 15638077641) (lf 16175145161) (lf 3441003)) (node (lf 1482805) (lf 1080987069898653896) (lf 131407411994831) (lf 131951596797976))))) (node (node (node (node (node (lf 1597603) (lf 105564391079976) (lf 1597603) (lf 1597603)) (lf 20670021685) (lf 186923151433810) (lf 1080995317645164718)) (node (node (lf 120407060603027) (lf 131954818023496) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311931) (lf 139103053766869) (lf 141304224555201)) (node (lf 125905692598437) (lf 141300197695649) (lf 7181475939) (lf 3522871)) (node (lf 12684992683) (lf 181426532761675) (lf 61030211084363) (lf 3375473))) (node (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 12416639143) (lf 1540278906820018198) (lf 132507192074449)) (node (node (lf 14832607389) (lf 138552827412566) (lf 14832607389) (lf 14832607389)) (lf 139100905971869) (lf 9298167940976408625308) (lf 3383707)) (node (lf 127005338443943) (lf 125908377182403) (lf 1062977070777794724) (lf 3490121)) (node (lf 7449468967) (lf 14027432133) (lf 68727060930667) (lf 3375485))) (node (node (node (lf 954862087519248530) (lf 126456051843126) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115288719529) (lf 1843401) (lf 17248886969)) (node (node (lf 14966579351) (lf 128658296356966) (lf 14966579351) (lf 14966579351)) (lf 106115691405495) (lf 123710025195727) (lf 3522841)) (node (lf 92919941079177) (lf 113812943986883) (lf 1071984270166769830) (lf 3539287)) (node (lf 1369155862660497448) (lf 14027448523) (lf 139104396091565) (lf 1474612))) (node (node (node (lf 1261038684137005078) (lf 116561118134336) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 33539064422427) (lf 122610245001371) (lf 140754468831420)) (node (lf 864779649745649816) (lf 35738221944865) (lf 1585320401457250336) (lf 3195179)) (node (lf 163831125229611) (lf 180326886875206) (lf 128108608659625) (lf 3457381)) (node (lf 1080969475564863656) (lf 1513262256791076936) (lf 7449960551) (lf 100065759117336)))) (node (node (node (node (lf 13423018121) (lf 119858042454056) (lf 13423018121) (lf 13423018121)) (lf 12148056213) (lf 186923151433810) (lf 62129856946225)) (node (node (lf 120409073868947) (lf 123159530176596) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187757) (lf 123709890928845) (lf 141303419248833)) (node (lf 1026915284316102818) (lf 9445602264933595545760) (lf 1603340847951945826) (lf 3522875)) (node (lf 15906250925) (lf 129206375243971) (lf 13355938164705535475754) (lf 3482023))) (node (node (node (lf 1237139) (lf 126455917625396) (lf 1237139) (lf 1237139)) (lf 1515577) (lf 14967038103) (lf 132507057856689)) (node (node (lf 2080595991) (lf 128657491050586) (lf 2080595991) (lf 2080595991)) (lf 9298010295745849426076) (lf 6510338139) (lf 3260687)) (node (lf 819750800968704162) (lf 954875284611965122) (lf 56631493189671) (lf 3178833)) (node (lf 12819243183) (lf 15906480325) (lf 139104396091627) (lf 3473789))) (node (node (node (lf 1252030385236410391) (lf 105565599039546) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 12416639129) (lf 1794139) (lf 2072701)) (node (node (lf 53330676293663) (lf 138554169589866) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372703) (lf 1008928926708973774) (lf 3277083)) (node (lf 128104984289447) (lf 118211393151171) (lf 57731273498697) (lf 3318163)) (node (lf 132503030849709) (lf 13893198023) (lf 9298240007368016167084) (lf 1638472))) (node (node (node (lf 10805780631) (lf 125357211287616) (lf 10805780631) (lf 10805780631)) (lf 1414163272302936090) (lf 120960977551514) (lf 7449862207)) (node (lf 1008911880453062808) (lf 11806208975238511067168) (lf 15101321425) (lf 3260721)) (node (lf 129204227498147) (lf 110514274869385) (lf 15638257865) (lf 3408231)) (node (lf 1482899) (lf 132506252353743) (lf 7449927727) (lf 116558433779736)))) (node (node (node (node (lf 1679533) (lf 128654135607336) (lf 1679533) (lf 1679533)) (lf 34638441930775) (lf 14295802005) (lf 13577312605488510992432)) (node (node (lf 10537361557) (lf 131955623329876) (lf 10537361557) (lf 10537361557)) (lf 139100906021037) (lf 139103322218653) (lf 3252619)) (node (lf 30239724216359) (lf 13356277955) (lf 130307766132933) (lf 3440961)) (node (lf 8707709976289488486564) (lf 129207314800843) (lf 131407411765419) (lf 3424627))) (node (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (lf 35737953558569) (lf 1761493) (lf 9445818464107210014896)) (node (node (lf 10805829787) (lf 126458870415456) (lf 10805829787) (lf 10805829787)) (lf 4362592315) (lf 6510338079) (lf 3211543)) (node (lf 1384489) (lf 1026937276964864197) (lf 13208364209916567142438) (lf 3473749)) (node (lf 16040452267) (lf 5436465223) (lf 130307900350669) (lf 3383707))) (node (node (node (lf 118209782145171) (lf 119859250413626) (lf 118209782145171) (lf 118209782145171)) (lf 12416622745) (lf 50033349713947) (lf 208915598639164)) (node (lf 1297089473536073758) (lf 864796144299327646) (lf 1004422578034032798) (lf 3227943)) (node (lf 6789194545579406164104) (lf 963883583378350274) (lf 57731273269289) (lf 3440993)) (node (lf 106114751766697) (lf 16040714439) (lf 9298240007367613317292) (lf 1835104))) (node (node (node (lf 10268876937) (lf 138551351017536) (lf 10268876937) (lf 10268876937)) (lf 12685107355) (lf 68725987057755) (lf 210014103650366)) (node (lf 11476983971) (lf 106115691389105) (lf 141302345490593) (lf 3473717)) (node (lf 129205167055019) (lf 128107132035269) (lf 15638241481) (lf 3539303)) (node (lf 1532067) (lf 1008921229322191048) (lf 132507192090799) (lf 125354526933016)))) (node (node (node (node (lf 1433759) (lf 102266661453876) (lf 1433759) (lf 1433759)) (lf 1396149973103861782) (lf 52232641470487) (lf 132507192107241)) (node (node (lf 12684894365) (lf 125358687682646) (lf 12684894365) (lf 12684894365)) (lf 139101174472885) (lf 8265136760400524181660) (lf 3449251)) (node (lf 1324114369164197927) (lf 117111478853827) (lf 129757943210180) (lf 3375433)) (node (lf 4228259887) (lf 1053962173263995074) (lf 129758144315562) (lf 3252619))) (node (node (node (lf 117110136348821) (lf 117659958689846) (lf 117110136348821) (lf 117110136348821)) (lf 35737953542169) (lf 1761433) (lf 9445818463007429755056)) (node (node (lf 10671579287) (lf 126459138850916) (lf 10671579287) (lf 10671579287)) (lf 4228341791) (lf 6376054863) (lf 3408153)) (node (lf 10920940896786848227366) (lf 56630687899719) (lf 131407143297191) (lf 3408215)) (node (lf 8781505959783715651750) (lf 7449731147) (lf 139104396091621) (lf 3506559))) (node (node (node (lf 963870386017198226) (lf 128655343566906) (lf 963870386017198226) (lf 963870386017198226)) (lf 7084382990303170461848) (lf 12765570287405265141786) (lf 141304224653501)) (node (lf 123708011454623) (lf 1581121) (lf 53332689952801) (lf 3424553)) (node (lf 8560118009301034123400) (lf 1646665) (lf 62129453998121) (lf 3539297)) (node (lf 864788446912544936) (lf 53331750412361) (lf 62129856929871) (lf 1966192))) (node (node (node (lf 155035032076315) (lf 123158724870216) (lf 155035032076315) (lf 155035032076315)) (lf 12550758555) (lf 123709890977997) (lf 17249050849)) (node (lf 125905424130211) (lf 106115557171377) (lf 123709890896033) (lf 3408183)) (node (lf 1053944578930204834) (lf 14027399305) (lf 16175145129) (lf 3457387)) (node (lf 169328817668149) (lf 5839167571) (lf 131407411994799) (lf 138548666662936))))) (node (node (node (node (node (lf 13020446866) (lf 109962437656616) (lf 13020446866) (lf 13020446866)) (lf 169328817668149) (lf 186923151433810) (lf 1076488969238724782)) (node (node (lf 120409073885339) (lf 138551887888456) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 121510733455517) (lf 17248952545)) (node (lf 125906229469349) (lf 141300197630113) (lf 7181492323) (lf 3359035)) (node (lf 15906218155) (lf 113813212455107) (lf 61030211084331) (lf 3408241))) (node (node (node (lf 10403094675) (lf 119858847760436) (lf 10403094675) (lf 10403094675)) (lf 12819292311) (lf 1540282755446259734) (lf 132507192074417)) (node (node (lf 8117414157133615939732) (lf 123159932829786) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084401006900703232156) (lf 1826911) (lf 3162383)) (node (lf 127005875314855) (lf 125907840344261) (lf 1892455) (lf 3539273)) (node (lf 7449600047) (lf 14832771277) (lf 68726792478821) (lf 3391869))) (node (node (node (lf 1237015) (lf 128655075131446) (lf 1237015) (lf 1237015)) (lf 12953526455) (lf 1843353) (lf 2105529)) (node (node (lf 14966841503) (lf 131956831289446) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 123710025195679) (lf 3162395)) (node (lf 128104447402149) (lf 127007083520195) (lf 130857387475110) (lf 3359067)) (node (lf 1369155863667154990) (lf 14027448519) (lf 139104127590605) (lf 1490998))) (node (node (node (lf 153935386189846) (lf 117660629778496) (lf 153935386189846) (lf 153935386189846)) (lf 34638576050203) (lf 122060556427466) (lf 140754468700348)) (node (lf 1008894837821505688) (lf 11806208975238779568176) (lf 1585320401323032608) (lf 3260715)) (node (lf 163834346455083) (lf 1477237857751474246) (lf 16175145191) (lf 3506533)) (node (lf 1499317) (lf 1513271052884099144) (lf 61030076833871) (lf 102264782405656)))) (node (node (node (node (lf 13423149193) (lf 123156577386536) (lf 13423149193) (lf 13423149193)) (lf 103915996881045) (lf 22817767509) (lf 62129856913489)) (node (node (lf 837756402579759250) (lf 125358553464916) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187741) (lf 139103322218709) (lf 1157563658807279808)) (node (lf 1026919682362613922) (lf 9445602264933595480224) (lf 195720049893474) (lf 3277119)) (node (lf 12684992677) (lf 129207314784459) (lf 131407546245323) (lf 3506545))) (node (node (node (lf 1269907) (lf 128654940913716) (lf 1269907) (lf 1269907)) (lf 35737953558581) (lf 14430036119) (lf 132507057660081)) (node (node (lf 4228112411) (lf 131956025983066) (lf 4228112411) (lf 4228112411)) (lf 9298023808193998979228) (lf 6510338135) (lf 3293455)) (node (lf 1035923583082487970) (lf 1026932878649893058) (lf 13208364209916567371846) (lf 3375445)) (node (lf 16040468655) (lf 15906611405) (lf 132507057873101) (lf 3506557))) (node (node (node (lf 1252047977422454807) (lf 109963645616186) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 106115288703145) (lf 52233044189267) (lf 68726792364093)) (node (node (lf 53330676293657) (lf 138554572243056) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309487) (lf 1008928926708973726) (lf 3178785)) (node (lf 101716705222821) (lf 127007486173379) (lf 57731273498665) (lf 3342687)) (node (lf 106114751783081) (lf 14966972619) (lf 8855504637150434525356) (lf 1736788))) (node (node (node (lf 10268893321) (lf 126456722931776) (lf 10268893321) (lf 10268893321)) (lf 12819341499) (lf 122060489179290) (lf 25636487262)) (node (lf 11208532131) (lf 11806208974138999439392) (lf 17248821471) (lf 3375413)) (node (lf 129205167038635) (lf 14027399367) (lf 15638257833) (lf 3424615)) (node (lf 1532087) (lf 132505178579145) (lf 110620845065368920025317422) (lf 117657945423896)))) (node (node (node (node (lf 13691617436) (lf 131952670539816) (lf 13691617436) (lf 13691617436)) (lf 31339772698647) (lf 121510330671253) (lf 13577312605488510795824)) (node (node (lf 12684861595) (lf 138552693194836) (lf 12684861595) (lf 12684861595)) (lf 139100906021021) (lf 139103053717709) (lf 3285391)) (node (lf 56628003282983) (lf 13624713411) (lf 130307766132901) (lf 3522881)) (node (lf 1433647) (lf 129207314768067) (lf 130857723322570) (lf 3473779))) (node (node (node (lf 99516339658901) (lf 105565330604086) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558553) (lf 14430150809) (lf 8892402629997261095088)) (node (node (lf 10805829783) (lf 128657893703776) (lf 10805829783) (lf 10805829783)) (lf 4362592311) (lf 52232909938767) (lf 3227927)) (node (lf 57727649128487) (lf 1630279) (lf 13208364209366475784230) (lf 3490133)) (node (lf 12819226791) (lf 6376005711) (lf 130307900350637) (lf 3408255))) (node (node (node (lf 118209782210711) (lf 123157785346106) (lf 118209782210711) (lf 118209782210711)) (lf 12953526441) (lf 12765570287955625001034) (lf 1711436585126035516)) (node (lf 88521357631641) (lf 864796144299262110) (lf 1843297) (lf 3260711)) (node (lf 8560118009301034123428) (lf 1035941177416278210) (lf 62129454227529) (lf 3473761)) (node (lf 132503030833321) (lf 16040845519) (lf 1957999) (lf 1867876))) (node (node (node (lf 12416393365) (lf 116561655005256) (lf 12416393365) (lf 12416393365)) (lf 12819325099) (lf 68725718605909) (lf 210014103650366)) (node (lf 1368227) (lf 106115691323553) (lf 15101305041) (lf 3506485)) (node (lf 129205167022243) (lf 15638012101) (lf 15638241449) (lf 3359083)) (node (lf 1532051) (lf 1080978823360118984) (lf 132507192058063) (lf 126454038577176)))) (node (node (node (node (lf 1695903) (lf 105565196386356) (lf 1695903) (lf 1695903)) (lf 1396146674501730326) (lf 47834326425623) (lf 141303419363565)) (node (node (lf 14832378013) (lf 126458199326806) (lf 14832378013) (lf 14832378013)) (lf 139101174472877) (lf 9298167940976811344028) (lf 3482023)) (node (lf 96218610196643) (lf 125907571876035) (lf 129757943210148) (lf 3408201)) (node (lf 7449485359) (lf 13758980293) (lf 130857655943338) (lf 3449251))) (node (node (node (lf 810733705035423890) (lf 119858981978166) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339638497305) (lf 1843413) (lf 811091)) (node (node (lf 12819095707) (lf 128658162139236) (lf 12819095707) (lf 12819095707)) (lf 4228309039) (lf 6376054815) (lf 3424537)) (node (lf 1333122668064800809) (lf 56630687948871) (lf 130857454854342) (lf 3424599)) (node (lf 1450033) (lf 6375989319) (lf 132507057823949) (lf 3539327))) (node (node (node (lf 963870386419851410) (lf 131953878499386) (lf 963870386419851410) (lf 963870386419851410)) (lf 1531963) (lf 122610379350219) (lf 141304224522429)) (node (lf 106113677893785) (lf 35738356260897) (lf 53332555735073) (lf 3457321)) (node (lf 8560118009301034107016) (lf 57729796874311) (lf 132506789404901) (lf 3375461)) (node (lf 1080961229026328744) (lf 62127843434569) (lf 7584211047) (lf 2064508))) (node (node (node (lf 155037179559963) (lf 125357748158536) (lf 155037179559963) (lf 155037179559963)) (lf 855787295844155546) (lf 139103322218715) (lf 17249050817)) (node (lf 125905692565667) (lf 106115557171361) (lf 15101206689) (lf 3424567)) (node (lf 1053944579064422562) (lf 8560226109437932765320) (lf 15638012073) (lf 3285391)) (node (lf 169328817668149) (lf 6107603027) (lf 1080995317913796814) (lf 98967321215016))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c4b7857f0aee15f42b789818f9a1f5c3ee87d90a0626044a849858816260e350873693030f8c4bfc3690e3e1a6c4bec7610a1d25ee2878979881625de3b2878d0e6925d610189738e6e25c63ad86f692df01844a987cb04ae10ec00687cd02ba076c3ee864b087210d433f87d50f9e1f7c1f1847906d2103c4b6c71f12d71ea439849698c96150c17c83530856032401149678bbe0da4338894d0e39259610189638a1e257648686f4929b1ed43d94949820e07b40f585210e4b0c7c00346d788ea19520fec7d7026f140c287401980c6011c09b81fd0a92006402587c7022612ac0f387c507661bbc35287070dae1f2c14182b504d11b5e0f387c5048e08ac158864b04d219fc14387de8d2f07cc08ac1f1000d00660fe8549026e018c05687d1022a1f1c02881e70d6a1adc35c87c50d261a5434b86c90d561b5c03e82030dde1a9438380190036068c134828705061f7c3e583e98cfe0476123864a8033006408e855507bb10ec3e64115822615240318219023204543ec843b0f9a15743ee85430a820cdc2eb86710f661a94377871d06c60f7400d86a70d221cb41f480cf0f961a24172c7250c9507f609b8063015a011c0fe804b0f8e0b9409f86db128f1a6c37883b2895707bc3e443b383ce1b8a172c1130f8e12ac0cd81e70f8a0b9400d86a90d261b2403e8407129a09a41a1c6a50e0d0b960f787c90766251c3e582e505c625343da8342928f091c115871b859a12de165802283fb04dc03180ad008e07f43e380510d6a1adc34986950d921aac03e81e70f8a080c378869b0db604fc08981e70f8a066c00d8407129a1a941a184ab85620b8c11582470f95101e0df80cb05020b9414387cb0fbe091c33f8312868706fc06587070f6609a414082e50f96091c25b831283fb1f4409b8063015a086408c8115095610ec3e687d103fa006c35386a90d561a4434986950d9e1b2438d807d00fe0d0c1b2871d0e3e1a9434d87070f661cc413482e5080d07f60df80cb12921c7438f86a50d361c1c3d986f1128e09a40fe87c90f8a254c3e584b7051609441894947837e032c14082e50f9612dc189872584a21b8e10187c48a5310d43e744b78d121f742f0867084cf1a8439242658b66199209bc063015a06844a3826704ca04dc25b81190f8e1b8c29481e70f8a252e0fe86ef0d4a1ecc33846e38f8e02b44a3826500c6252a25bc137015a06844a3826504ce044c03187d912ba1f1c08e86d30daa1b5c34986950d2e1b2435586b900fe006c02884b70802252c2a481e70f8a07f437786a50e761b8a4b0c4210cf2257e39f879f0f71252e09f86db0d361bc44a5495d8fb2044c031804b0fa212ac2a4843b0f9a15743ee85410a86175c19b86710f661a94377871d03fa0d8c3e283dd00361a9c348872d07d2033c3e5895b84a21b9e344864a87bb0f744a846e58696150a255c7d1027e1b84350872508761f344a4836500360d0c1f0c6ab07bf1e7438d4137815a06844a3826500c604dc1f0807f07be1f1c25587d108021b9c4a686a50e761e4419f801b0d521a4c37281670a0e19024acc7cd12af0cf41b2433f880212dc19f8420929b1bbc4a5c1fd0ddb079c3e246e788021f1c0d081130fb2047436a86950d56006c25b81e70f8a07f437786f10d4a1a6c39d871f129615b4371c4210d9b0cdc2a144ab8f8e068420d80510d6e1a54355801b03ce1f140fe86f10d361c7c4a643df815a06844a3826507c201fc09b804b02320f7a229c3ff08150f7e3e8894704ce10ec3e683df00361a9c35586910d2a1b3c38d834306ca1c7438f86a50d361ecc3988953080f035433984db08a610d420387ce87bf252438e86a50f660f7c4a981670dc61a4436780d5095619ca1efc95307be1bb434b86d101aa0f7425583690e3a179e35287b30ce517761ff87ce87bf071c1ef85dc87c304dc0d086c70d921b3434886930d2e1aa435a86d30dce006c0b385e70f8a0f844aac1e70f8d0f8637586cf026e012c3e8843b0f9a0f844a9c0cf12a310e43ea43e181aa071c1f085dd86d21c7435287b3038e1774471494f853a19922f3c06303fa1bbc37886a50d361dac38f85e700961f444a6c43b12971f344a4c365076a0da22f3c051023a0cfc28385e70a5d251e03e8165128b1b343bf86e692870a1c0ff49418462046410185330dde24fe3da876a927b0eac00b493b8a06143249cc299002d24de1ff8640922f0e8448b49358f661a9447f49338a42147c1d685c1002d24c6290851f075a0cb2497c3d5123924b61ea8022925705dc2cf49298a0a168c2c64927824215bc2a149258bee008a491c5f10b3d248628285a70b15247e28285a711be162c3d287778f6a1dda48ec1bb0045246e1d18187002d24663da86d8922f0e8c331491584ea11a2489c16904fd244638087718f1a1dc2487c08d08d1243634f87649217012c10e49098232086a483c9030e75241619e887c92071a9439749018a4614742bb810a91ff1bbc10048fd8912005a47dc29711c923e614b8295002d23de0fa88f583ee001a479c5990b3e064c478c3a3002d23be1c7801691db176429848eb872e1672474c7b50df5239e35387a10e5923962dd85b9002d238e15c867091c316a446fc2890ca523761a288db87220c6a46cc6a90035235e34e87aa91ab0c5c2cb48d38242150a468c1270a85) (q (ReplayFast.packedGroup 6 0x66e2df863c8273170c4e740198032066c02587c700f6011c09c82b103ce1f144f487cb048e07bc11587c90d2e26ec131864b0d6a08fc4ac87c30d4a1dac4f249bb8d1619fc3ea87df050e08144dd89eb91ae1bca4f4c23d0d6a098c255499f88f2267c4cb46a991ae1cca09cc0ad0032066c02587c7027208b435486930f962564352876b03ce1f1411f87c30c9626742a4857f0afa15dc3ec87cd0fba1f5c19e89e78bbe140c29749e58a92044c093857f0aee1f643e687d7067a278e281853292b308b438e81e70f8a08fc3e186df8c961b262a4899d0afe25643ec46a98d521f2c345867f0d121f543ef87dd095e19cc3d986a50ea2139427183e308f21f3422087ce8d5304e4349c23d0dd9067e28185df0a9614c209cc06b0d821a7c36f86bb0d4a1ecc339819f0ce212f425c85d700fe1b2434986a9003606942f685e302721f643ee87c30ace2786093854093bf1ad43e241c7895e19ca0cfc6730ce212f425c819f038d27763b086da93b70f5431d49d9869614fa4ebc66f13ab25343a846b580d6081c4c086bc833702b40cd821300a21ad434986c900fe1f4400c8439086a1f543e78473081e1cc434d8753095a138a4e9c1b70045273620783e313931ccc27389ab8d3a1d524cfc7370caa1a843d74903881e0afe48187b2843311d4271421793021c4a0cdc7d1003202b43e3819b0f96085c10a8219057e267a1dcc3b90cdd267e3e5806b0d7a1b0434d869f0de21b7c39182e50a92267c09d87cd0f860da42be87dd08720f8c3ea499f8a9215fc4d549818f521bc215fc68b0faa0afc15c807d0d921a4c354801b0966267c3d986a50d7601aa10bc019015a260410b806b0d761a943d989c8934715244d1836913970f8c3ee49c9939a25424c0c9cb0032272411682390f86192c4ce85490afe15dc2be898092ff0f8c281897e93a31c7c3b0c7a90ec1273e2e280168db323a436c49cd8ce619c425984ad034a071a4e5c01913951b0e3ad86c293971a2c33f86890faa1f7c3ee84350f9e11e4207872f0e621ccc352869b0d3a1ecc3a987ab0ce2139c3058650939301ac35d86a50df6086a0cdc19b0fa1271e49f87508a6f179429b49bf8df6269e3da87109347159c2be87d902321f0a0cdc7c7046e006403586bb0d4a1bec0cd87a3856e086a0cdc0ad04321afc34e87150d761a943d984390faa0bb4339867103360f0c25681c7803601fc354814d8f461b2200cc04700c600640e3804b134e1f1c06589a30faa053415884af137d27164cb864b0f9e1524220813b0f9a1f0c1b2833d133a1f624e1c4410f9927062a5893a937f079c3e289bd840626de2f386ee936715f43ee414d8faa1f2c3e3807b048e079c11587c503de07c434b87c9136e1f7c14382030de21bcc34d869d0db61eac4dd83110c9606fc0a689b293771a2432986550fba11c423a85a50fa61f6c4dcc39708d926de33f830d0622192c14f81ab029a077c2b3812e9347268c3e349b588420f0433749b382721f0a4d8c2b5095526be1078522935b0a2410349ab82761f0a4d4c289040e1bbc37886f30d4a1a6c34e87b30e261eac33882e70c1a194a4d3c1c700c6012c3e389a5819e1f544d1c1e70f8a080c37b86a10e6e10fc4d0c7cf132f0ff4205498b850a19524a9c6f502761b3e34f86de8d8f190437787b50f211a46264839508dd18462e48016838f18443e88063015a254c0e387c700a2079c35a87c50d26080c36486f700fe1a8439b8996838f1f2c00c8063015a262c3ec82b9057e1f2403e81e90d8e1b243e286910d26080c36786eb0d521bbc37880d500361a9434d84b30f661b6c4cf899d0f8604e409d81c70aba0f724cfc6890cde17843ee499d8ade266e12b864a93170ae415f87c900fa1b1c36486910d261b3c35480d5003617ac25981e90f8a25be10186ef0d4a1ecc3374953815a0ad415b807d00a21b243d186b48f4f1ea43d346b38ac214fa34ac94d0ddd18463e8801900c602b44c587c700a21acc35a86b70d221a4c34a86cf0dd61b24355807f12de1f0c4a980d5095a079c3e282030dde1bc4352869b0f661b6c33c8139027618440cf81c692df25bc3ec89998ade1a5c1a888d092df254c06a84ad03ce1f1410186ef0d4a1ecc33c85eb12dd265e2298528932b177c3ee499384a2192a4c8c21b131f23a4377498b88721f5410d86fb0dfe10d4352869d0f9e1cbc3dc840f09b619ca4b4c69b0ed90cfe26584328237175c2a04019808e00644b4804b02361f1c3e181130562092c11541a1856a1f2a08dc047015a018c00c896900960cfc2a487c708361f0c08980cb00c2092c0f387c503de1f240d0820702361bbc3ec86a50a821ecc36ac5d70ce10cfe3e3841b0f86044c06580610496079c11587c503de0ac43e481a1040e1bc434d871f067e046c3ec46d3872e11ba19fc6970ade234419b834706ca1f320d0c281050e0a0c3ef87cb0cfe192c3328667062615fc1d781d5002e125424c844a8237081c37786a50e0e1cec13481a102361b4c36a86930d2a1b24355807f067e006a4b7c5ed00351be635186f892d325bc3e880190f8601ec02385490226262c4b487d8931b095c0ed815c92d3018421d800d0196254c3e5825702ba073c4b4498b8a92254c3e582570c961a2421d87dd0aa21f324c4c29f002d261e3d486f1040525be3e880190f86) (ReplayFast.packedGroup 6 0xba2524c4a70a01291e1fe8408948b25e42854a43867a1082520c7af147f260c2044a3d8a1625dc2024a3b803617bc357874d0f0128e64ae850c8ceb0ad433a42ab862e0e7c19942a9855600441544a378cce199424c8138946b19543d286a50f66238a0cdc3f1033528ce016805894630914517c12702b926261508988945b0ea41d2851c945717e40948540945328a424985c70cc528a630886630cca12544c449a186a62682513c3af002e12542e94a2587560cb2511c351144214fc21985f90bee015c0114a21800a0d4450fc53f143b150c2fc812c943722cc21c889c9433286443e843910f1286621d8445113528265048a19100e156443f4a198aba155c4084a178bf218ea50ac89d0a96227a504ca091181284650685c70b922842509ca0d0b8a170c508c8fd002e283e1508666941b198c332829f11f9282e11f806a941322142ad8816940f2814440855b102528162a6854f100d280e05b80c3061d23f624588fc94030d2429f49258bf224924e7c09f075e273a4ffc1d10c7527f631e81af0c65272e0ea815e8e471e3439149a18bee14fa4cfc3370a8d25fe15c81c692fb1f6c2d387d6928f063c00b4731856e19c234fc1130a81137612a864a85c31374170869e8d4325ac207469f80321f04350854908861124223843d0f9e1f343ea87d10d3e265a350c22d0c950b8626e86a100321f0417087cb0d1619fc34487d50fbe1f744fe897f0fa11a6e3b2865085c300643e089fd0fa2110c224844713421f3c3e687d50e621a6c3a989470fbe19ec3ee83e312fa12bc17084e4928f0a244cf4765929a1e92350c9470f8907f62a485750ada07f226ec0190f8213743e289fd0d421f4234fc7310e6a1a6c34f871f0eca272c1b446a184061bdc35087371343110c4d049fd803210f43e049fb8b521f724fcc0bb01d127de35287b313eb12bc4e449ef851211e44dd49cb8d92272a4efc7b50ebd274623987d293930adc33949c5895e071c3a7c95f08411cfe3cf873e89bb1d3c3e5894700321f0412a864b0886112422387cf0f9a1f5426e89de9363241c21049ab8f6a1cea4a3c74f0f96251c00c87c10d1619fc34487d50fbe1f744bfc4af12fd26a64cb89a5857e19ba4bfc44308921f3c3e6899708f20f8c39989ab09c11376398869b09ba25523a7c94700321f043a7897d8886111c3e787d512cf265c15f81c6928f00643e0843d0fa11d3e15b89548e1f070c09f46ed927e1d7a364c5490ace15cc0fec1fd0fb10b0e00d82c30d5a1dfc3874699854a0a8c34c46b1867a14ba1dcc3b707711a662e180168d271d3c172c01b0d321ac200cc2e500961f1c00c822d00c61bb434987cb12ce1f1411f87c30c961b244ce85490aee1c7c3ec87d70e0f1a6c281897c8de30a1c13546ed83ce1f1411e87cb0d1619fc34481ef0faa1f7c3ee87c9095e0a1c4cf82050f9e1bc4220869b0f9a1d4c36fc3e309c9101e15f899684db27943374019808e0b9402587c7003209b437687cb128e01ac4b387c5048e07bc3e4864b0a92080c37786f10dee1a9434d86a10e0e1b6c38f8737138a1b7c08987c3045604fc158840704d5259e172804b12a91bb64d2806b0d761af4352869b0e8e1cc40f387c50d6a259c14087df0cce11c420787cf087e12143ea87d3080212a422c426d8f8e09b43ea868b0cfa1a1c3e587df0fba1bb44d889a892cf0a2435a426d8f8e259c067826c92cf259c136c7cb0cfe1a240f787df0fba1f24257826d0dd9259e0f387c503de1ad414187c884db0a1c4a186ef0de61a9434e87070f661eac136866f0ca605842eb85db0b4216643ed42e58fa20b94031896713921f2c21d87cd08721f54116864b0a9227443e2823f0f8626742be857712fe1f624e8c22d0c9615244e487cb08761f3421a87cf08721f544e8840f0e621a6c38f836907c61f742be87c303ce08e43e349d188e211e44f487de939310ec3e684390faa08b411b82410f8e1f0c4cc864b0fb215242be857712ff1f744bf87d6934727441b44967887210d421d87d50f9e1f344b389a30f95259e33f868912cd268e11b823d0dda1f1a4b3c7df0fba11e44e646c19392103a1d9c7310f521d4a1b1c3e30aa2259a172c7d10032011c3608439086a10ec3ea87cf0f9a0d8c17289a30f950b964ef87310e6e1a6c35086f705ca0ecc3e349df881e11c423c87df0cce198c140829d05420a7c2d087c5002e081c2e3840b0dea1f5c31f89b38d3e1d9428849a3819e0adc03587c7128f251c35e42e585ca137638f86db0a92268c09d83690f860f8c4d9436388721f5421a87cf08761f344fa87cb13be27dc207872f0e621a9434d87b30e3e19cc25384dd13de0d8a4fbc47108f21f7c3338281053a0a443e287c9040e1bcc135869d0e15277e03586bd0d361cc4207847108f21f7c3338281053a277a4fac0cf00d61af435f869b0d3a1cc438a840f05d211c423c82810cce1f7a4f9c479081d27c62f5866e8d831f4402386c10f961a2c33f86890faa1f7c3ee843508761f3c3e6847907c6103c398869b0e3e1d4c1b189f109c11b063e88047087210d421d87d50f9e1f34067806b0d7a1afc360869b0d3a1a7c39887550e46103c23c87df0cf61f741f184e506c627c625389ef866e10ca4f6c5bf002d27a614e86668dbb1e7c36e49e5929a1d7a4ddc20713d619524acc3290a39))) (q (ReplayFast.packedGroup 6 0x8dc3f04bcb848208d43f24bc98b4a16a445f4bc7916611d44544bc59286206a5e1c7f1009620fa5e0c1df031a2efe0c08598977b0c5c1908b0097772a9c32885a9105527ae14385a9128627ac3294bb18026023a20fc41f043d2c062cb879f0ba91e6e078879a9453152c40949e7847607fa3dac2b3046a0b9a3d4c39706351e7e2cb81870b3d1e76067824105dd1e6e0c1810a8f330acc11a8119043626fc17347958a9e2c023c9c68514511dfe2a589e68e9b06a45d8401b8e9a006a394c74d0e511ab63bf86ac8d6f1e7435b47918f3e1e523adc7a90f251d263d487488e131ea438447478f6a1e4238cc7b50e8d1c3638c870c8d8b1c6436247438eb61d0a320c79b0c811e5e3cc86408f2b1e5432047918f221902357c7970c81006e357801a8d5b1ab400d4bb98a0a24da5dbc2331269258e2ad896295f7140c57d4a3d8a9a28f2509c683142514de2838536976b15dc4cd4bb38a9e24ea5b2c18316c92dae33f8b6a95ff0e7c57f4bb1830207825d7c0cf047a0ba25d6c0a5094a00541574bab872a119a4e7c9cf06252ea63d98670974f0f5c1e4863a879718d41e5863c974b0e542fd85968f1b2754272477d8f1a1df2366c1130d992e8e082815e8de71e7c3794ba188021d3a3bcc7a90ef12e7e0a08540973b024c1864b9b864e14925ccc5b50b2e0e7c28e4b9787e214024e7c665139e199a5cac5af0b62005a5c9c35307b11a9e353801a9723061c0bd49df867a277a0d2c1a7034a086a5c7c2c1171b12d43394b8b897210042104b898c7e142a5c3c5a50ca52e1623a888a970713fc31e4b818c6a0ea431d4a9d87c62a7452e4b7f837e057a3c5c78b0f1a1d5a5bec0bb06212dee0258233043e29ec21343678e460d9a5bcc7a70e792dde04f80168ec7184c3b1878896732ce43094b758eca2ac25b9c7ab16e31e7c379820496df03841874b6d8a06223a5b5c2910cc92da62d1889296cf009c04a804496cb03c40884b638bae0cdc29f4b618f6618525afc4750ca12d7602587ec96b72a7c3294b598226055a5abc95f14e52d563b2865296a709fc0fa817a96a30e8c2e848e78bca19ba1f3c3e711ce006a5a7c3d700452d362d28892969706fc089815c969303d40994b478d7601a25a2c0b50126039a06ec0dd011603225a1c00d02bd2d062bb864a95370eac19a476b95361daa59fc311061602740734b3d8802222a59dc6151673194c4f6c7a70f0d17362e089ec8b97172c00a85cc966f15645384b35857209aa599c8e30ce22cc615a8836965f004c00885ce9577121433389a788d2119c0c98097122e005a16ac04b1576293a169c2d5003a0b4a39dc237019e29cc17489a70e7512fe16084bf0ce52cb654e88e2965714d43b7c76f0f3e1ee43384b298932125c00b4b278926125400b4b25802600541534b23818e0b5a590c3e30bb215442d28612963f21741428870963b0ea41fa4a3d8a0628f258dc23516330acc10d4b178afa299a3c9c7930c812c562a48512962715cc3eb4b1187fe1012587c5730a492c3604b801696171cdc2024937926e142c486879696130e9c31c4b01960224ea583c0c308652c16001800503f12c0e2818505118929e604b846c93bb190453c8a728f43277409d46a78f421a9a580c95d03fd2bfe18b839a95fb110443d4afb8a5e1bb42854af9814204e257bc64114f21082026c01b009a1ab43bf86b892ef10144bb850e95eb169c3284af38a96142a578c7af1306291a3b1c79f0ec6142a577c5a915db290432847338f3e1cca575c65115d3235c2864ae78f3e1d8a35fc79f0d7d2b96568822f15c12b8e281854f0a1d1c863cf872095c31eac37f821c8e0b1c643824adf805e023a56ec00306a201642194adb884214bc56cc7710e812b5e2a589e714fe19ca56aca7f0cdd2b4e2b0854095a30a2432a4acf8f762b3630c8acb8f1a1e2a564c33d158f0f8c1b04971820e159429047378e6e25c41004ac5856a19c2561c5a315712b062ef833d157f1d3c3374abd809608dc53982b7157729ec10e4ab98a0a1432355c6ab00352ade2af851c956b175c31c4ab393aa138a3acc75b0eb12ac62d2865094c3000c0468a608d3b1a743798200955f0e5c475827d08dd2ab628e853906352aae0678a73154a138a554c2730b392a9e1438654954b26ac3a849198c8204ec48c87909547177c3374aa1927e1e9254fc7b10df207fa54ec6130f671ecc54dc7b50f092a663028596952f1d9432a4a958eca19ba549c7a70ea52a462ec89df8a0e14ba37dc9df0df52a3e2eb866e951b168428543e187c2006a545c0cf09c52a2608c8530950f0f8c27049698232190429889690f252a1615b89c91507086c540c7b90dff1e7c37f4a7f8f7229f63cf876e92c7258c0ff4a3f947e1ef253dc7430eb61c0a53cc73d0f521e4a53bc3fd067a26c64d88a4694eb070c09e4a738096108a352c72f00961a9439d842294df29bc1004a7183861852537c9ab0ddd29b62ed866e94d714142d1826d8bb609b42864a6993ca1432533c2530c952996095854294c711fc33346df819e1b7a530c39b08dd1c5e3df82e90d471a8c38b4a5f8bca14ba52ec4af0cdd296e067824100d5235e46b876294b30f8c309461b87c6186a52bc5e50a6129562d3865294a7159c33d864a94a301a437d87b50d75293e0258424949b012c10f4a4b8506) (q (ReplayFast.packedGroup 6 0x31a663284a7095e22244d388fd0916122463487150f121ee463685a10326239409c818d112622542ed867111c62cdc158883b10ca31be123830a98db1994140898910ca0ad45d78c6b887a1fb24d3c667134e198a634cae70de608044f3828110ca19943338a130b42122c44a88e50ab2319e55c889298cb31944478a11136e2192632c9b710ca284c44a855914d6224c606cc050912122c6064c6391ca1992621c25f15771214333866303262aec62185b30b8e005c04b80a108da1064630c3cf15fd315662d826a98871214333866303262aec62180a1002e245c236802717ad310e0c98485083211041d6832f002e0c5c53c401b80361f12395c5f10a7d006e621872b111a229c1ff880f003631541018985930a1bda62fc5db11c5316e38687be98ab08fc21e87f297eb22d42ef88b88e57310c00d87c30fbe315462d872a92e7177c471472b8ce60ad45fa888b10d21cac456843d180a1fc4238823f040625cc2074bf58ce60ad415d82bd0f9e0ffc239843d18ba30845fa4c5d847e25d64ba840898b712b43e94c5598aa1f4a62cca870ff5315e436856110dd31563dc8733187a08fc21e87ed18a70ffc6134c518cca199c24c88e4989f0f8c2ed8612989b033c0344c4b85060802624c5210a3a06440854c47945a0fd2622c1c305cd310e21a801a8f3b070c3ce4c419652198a61fc11914ad30f63dc8c398de6080a61bc863048e20e2612c8cb07c6220a068c5610ae62bf41f188c68037006c0688c250fbd30ce3ac84e0984b30943e847818ce61e0415a886693af177c4eb8a86984b2fc46128c3717e230e461987d49873222c45683fd187230ee3dc8733081530e6339872b056a21a261bc5b30cc6199428e83ab186b029424e4c3388022fc4619873d0e8625ac3de867317a20ad461a811d184e20ea61acc2710c930ce2008bfa986304b4617c00501de24c2612c5750ac215cc612888b10f622bc4558c2d87fa2b02615c95f0cdd30962ba85610ae6100461288b9116a30a6560887c984b10042b98c2517f61cf43a1896b0f7a19bc2ef8895184f11cc2044c25880215842b9889115fa231c2398a8718431d54399840881a3006c5f880d1116222ec41988a508023084612884b17a21ee439f8a7308861ff2612c11d10ea110c15a82830ffa071c5d78c238d461efa610c5730ac215d446788c9183f2b0444340d181a21f125efc33d15b503465f880d1101e229c44d840117be26dc4354bdf981e22dc60b88b50ac20474221884117a2257c5ef4c1b838608ec1734afd8ac215d444040d197e203443e8438584622422068c0d1101a2bf41c2886895fb303c456872b0f721bfc39f8a7d183618fc57e88ab0ac2192c221822d048e20fc5e18c1d8572087257ec80d0bca3074297855515f9307619e8afc9837305c21188ab0ac2192c22182471785034606887c2982f141c2f28c118eb629963db866e81a303441c2c2b504760a0c49a81c681a303441c285610c96110c2208c170b7a304428e8325065610443358989031e097408580ef14ca150460cc3d506a9305e2c18401182e10843a187bd14da2f6c1238872982f100419b86b30bae0f043374c1594e621221c2c3850a0e1f62068c0d1182e16f42b9851d0822198a068c401078219cc33780d10bae177c60a85610d66192c19b82470882108443187410aba0f8c1b3438588020e1260bc8cb181e21ca60ac86f181e2312608c5bd17fb15cc28f4bf9864a0c6a00dc7d717f22fc400d87d08f032f443378a6d107a1794451824707c2227a00dc01b0fa51cae5e8866f14da20fc2f288af048e22ac1f0c5670c95006e2008c110f8a1f0c00d8401038e0f063dc873f17f5006e200801b070b1e5c3a18bfa80371f7c2008bfd13021d2400d845904c6081200dc47113ce14142818401003610843a08723070a199c1408201047e110c3f4438581a2091c3258441181e152446288830ace2b1c465401b8a0a279c281840100362fea068c2b917ba303c423401b85760af43a189ab0f7a1d4433783c107c2006c17286ad0f021cac36885ef070a0f8c22e84e504c60344609c23f04012ff62008bfc87c30aec33783c107c20d02608c8bb101e20a44db886b181e22dc282875b15ee1edc53688b918222f444204c11848e192c220887d067a159c45a4c0f980a126424b8c0d91ca26243324c0b8e8e1cbc204479983861e62604c7b908a71ccc2294c07849a192a5fccbf90f9d301633186670d6f0a8447246ab8d6e1aaa5fccbf90fa504be0f8812e98072f44600c75b0f6d2fe65f88bf90fa12ffe48b831b075a0eac3314bf987fe2fe45fec73d17f70b842114bf992d6114a5fbc88d111612a44444bf58fe61fc423984e109c60ee45f9c6ad0da203424dbc2b5136e279e14189e697e32fc445384b911352fc625684af113105ae0b5859a97df20142ac887297db012c2134beb908e169c4214be98176039a5f3c1290a8d2f9601083cf17c7167c3cf81788ad315a429f4be18fce2f443f24bdf91361fcc539884094af141c52b4bd396622f4a5eec2b5057220da598c67317a22cc25edcbd1109229b44234bd98bb2162a5ebc0c1011d2f5658185a70a152f4e42689c910692f265e488cb0b4e23025e8c2b90ce52f3e1eb8605099f007426944cd899e007c2664bcd818a017a086c21103d604325e5cbcb1002) (ReplayFast.packedGroup 6 0x92c0ad49f18d1232ca476c50711d912ee25d89f09a5f17c42a04ab786562ada633c5a10b5a319a696c4b9113934ae0ec830e9a530ffc22c4d2783b218e2692cd230f852afe2f08339157d348e67784470f82348611f8ca29a3f2b9c28945878e161ee42c34ca385c2080c65187c09a3b1b143a2458784d2161c3384d1b8f4a1c6422b470d8e1a1ec268cc9830f2d345e11e82009a2b0ff44044d1383260a9a349c5591585130634984c09a23238c3e34d0f980219c2686ca7d0e7e33e2682c68b1a09283e3378a6d0bbe23123c9c793092a283a682cc05092a3412685c2610ce1342648686ae9a0f0aec2f186708c23171c3084d05980a318c681c29f164d34062ed867099ff141c3ad4cfd8b46142a67dc5a10cd133e619e8cf78a5e18fc2104cf58482330a679c7b919e31ccc5234cef80361f1265fc72106d10bb612080cf05d932d618b8caf873e0cba639cccf08312dce15a8cbe96e30cf41b049bd99da0d8200dc01b0fa9034e35680d289b71e9c37e401b8f8631cc00d84da8d6b147c29185750659136e1438b73154e10de23c87ce803731cc143801b034212bc26d86b5086e2a7c4de4437847610da35ac23f195d136e15a843510cd068614381a10d6a19ca00dcc730036136c65a46b596e21ee226dc23f187208fc14384db0d6933a65f984e2993f2a9c54984e08037006c6398ce9196e327a676c9ab0e39327e16e86890fba327c33785e10ce60aec15e82870eaa1eac329860b19d72fcc2724ce9847e080c37b86c30031339e11e8c7a98e71f0c00d8c730fbd33961fe842099c70f8c2ef861293b315b44ec4c738cfe19ec3ee87cb056a0a0c11d81c318e60b9a670c2b518370a0c60d4cdf856a19ca368c6d108cd33762d5851c99b7148c66cc79b0b39335e15a8cd585062eba669c55d06d1267e089899e8da3030423646ad8d5a1b42668c397000d333e04a8027007d333604a841899971c2438944378fd210dc4334cc98ac62762663c5b30cd133160b085988037006c3e24cc3856a33061428cbf819e0ba25c2c479170932f623a84ad154e32ee3b2867299731bcc4a14c3998722a9a65bcc9f0f7132d62578cb0995f26f461ccc390f5526f64de8aa709b612bc14386b51961006e3e1801b195e1f3c11f8cac996715cc08e4cb1886a110c3f74caf84061bdc3618caf003300640334caf8f9e32b622187c099571fb4654c43d1111328e37b86c300cd006e00d8ca30fa9329e3b886ae994b140c4b149b5897a26d2651c479154e32863d58c9f8de63276143820499371eac64cc73313e50f1625983c48037006c3e24c978a0a20ba64ac1390cc9324e41885df1059322e41785db1061322623882810ccd320e33386650b9223f263fc4af18e9006e00d87d498fb22e42ed88b68037006c3ef44df8dee1b0c4c186f50e4624343558a0b09be0da2621c6b306a224c225bc0f502f1014626484b68037310c028801a98f70a0c63b4c6f8e6e291a5f7c505162b1d1c3af850c8f0310cc26480228d57156c202863f0a1d013e10e81a50d56013a1e2c3b909c101463e18051047608fc3e58c8117de0f142578a1318de28321e2c7c317de08fc5068c89162a1d7c3b3894d1306265c6408a1311ca0f142ed8781087a1fea62ec753150d2fbe11f822d141a2fbc25384af18fe2c543af894d0ce20ac46414bef8cde1ee43998ae7047e283458a899718fd2c562d08c7d0a250f165f788a080a31f0c02883c5162a129c257866d141a3174333828104021bbc1a1826b00f611ac48b898898bb11c464485090b4232045098c6f18ba080c31f86f5121a14342ac8a090876228a637c8e5191a176c45088e517df10f43fc4b15941a322450685a1187a2fbc333828104021bd4509890d180a2f6c58a811c97df283461e8a130cc219cc1588c8111fa23940c68c6f17b50f163e1805117de129c257866d078a31ec38587151916199c1408c9184d6323e03d84689917122c64882830272322a1e2c25f0bae19943318281164a122c10082a70dde26040c5818506861c4c135807b078a175c64588730bb616644384c8b975e0b9c0e18c8c878b18d431c857b07ea0f142374bef8f86175c6478c7b0f7219cc15a8c9109162fbc645886c97df199c14082010dde26ac37a890d0f8631ec3dc8673056a16843ca886f17de219c1fe8421066e2c5429f4bef8b42269c6498bef0a25324e2b3842b0a7d324609c88e512dd31ee57386f304020a041418c7b0ccd323e332828104021bbc4a681a10ce525162ef886e82cf01fc4a28166991b1fec21e88a2991716cc2de887114da21ca644cc811422284c4728c859182176c45f496f90e2176c439405192de129c25a84b3095e30f433888e305620aec0288c849907320c4d3405184061bdc3618a0d00a2269a35cc5051141014633088fd031a0c2c1878c870196019435686b900a1321e12c82470fc932160d0867098ff284463f4c838cc20c2c0c688fc9903122c5074c7f8fea10f444e4c7d8a1215645098a0908921fea63dc5a1091623f447281390b9221c4439886d0a0a15642864c7995961cd263bcc73175d05b60b6859898eb0ff42114c7180961f82636c3fd0f2131a605d830e98cb16dc2914c4380361f7c621880918ca129c2578889134e122447e8c7118d2223c50885c910ca0a0c6368c738d3a1c52638c23f18d5)))) (q (q (ReplayFast.packedGroup 6 0x385e2828e169b7b08ec6de4ab78b7e2ada5f2c3d717c9297e2838a5e9c6315446b24dff8a0a38c26e8c5e50ce135be2fc8dfe848b09146b744b7836212da6bac3cd1ca503e607c8d7481e303c46e84d31805634c2500ca0100453a6e14886669d330ae410d4e9785123a5611781fe9d2712bc19e836119ee1c72748c67f0cc53a3e4ea8a489d1b12b423a84e09d1725ac523413f848204fa744c4af14d93a1e213895f038d254e4a982029d0b000c0474e83947e2972740c57312b5313e2ae8c4e9cff0a1c5ad4e7d8466080273dc2850f69234e1aa88d29cf30a1c3294e77856e37ba73ac41f14e536066c087749c53140c7144e7381ee04ca738c2930cd12e264b58761171139be159821c97132e242024e6d88f238e2735c00506a91b6610f86d9027539a6001803e9ccf29fc33b4e65952e19c2731c4790ca139162ad8241019e070c1f184e51c8a1d52730ca930ca1397e25783fd08f2108472ecb790ca1396e281853093df08f44f74e598b4e2ae272bc2b70a06153c08c876f0a612ea62ed8ba9166d395625689c89ca70c641ab4e518b5a198a727c73f0f7227d2726c4af121629ec5f64e4b880212e45214bbd864a2ef2097c12f045539262b0864a9c8f08dc1448d831c81391636e813e936b26ac4a689b48e1f1574120870e9c870a1432943b7876e0f0c3094e41856e242a71fc39708cd38f62b288d085df070c1774e3b8aa2141c5ef460d8b421834334828105cd38e62d48aea9c6f1dc43dd8a5c9c6b0ff45ef42078502081a719c0cf156538c62ab8cfc9c5f154452c4e2d811a11b2715cb2108f21e1c3d38ab08ec70f8c3b14e2988f22baa713c75b0dfa242a712c401180236d2711c0f7025917864a685e10cdd388608985429c3f16d4191859707aa0c6a70ec285106937ce2b28df29473156c51c89e69c3715f470cc24b0c95385e2d1858a995f23546574e15906a30fc42e4e1381462894708c0030081383e0bb859c99ef24fc4d58cf69c1b094c12a800a9c17021c0534e0983760b6c00f86029c0f0ebc05280169c0b380c24a8b2702720a543324e038cce198c14b81389c03239415286669bff15ac6fec1250a8137ee3448dfb061a036400b4dfb8d1207641854df983d637de0f680069beb07b40f5800703ce07a45f183a3062e0c6429f8547025a25c46f9c56b0ba9354e6a984689be30ecc5234def845e086a6f6c0a1007d37ae4108831104a154419e8adb0bb220ba6f4cde50436087408c804b0fed379e3ff882d103620c440f879910393796484889e9bc70ddc5124de182b219240aa4ddf814a026413f4ddd875a0cba6edc4b90cdd376633f8c0e9baf0e7c1cc4d75830a35d26eac18b03c1374e04b808e9ba3060c0bc4dcf853a027c3334dcd8a0a25da6e5c09b061d372604f80e69b8f0ff455e4a49895e1382032c423149201926e2c2450455370e02580649b8317f46b64dbf897229b2310c6210a0125e64bc89849b7b0a0c3ca4db9880236e26ddc11302b536e625c84229b6f175c2cc4db5897219ca6d9c4010952108a6d8c479148d36be33f864a996715bc6594dad88ce36ae1eb85969b532b6421246e194161b0c3704da783860a2459d4da58f4e1c4a6d1ca7b084901a637e87010e0625ac39186c30e86291c1b4806918ea11c41ed8a49819629226d0c4770ca9367e1ff8477081136760e18d9b87c618626ccc479154d365e38987a715a136560ba859e9b2706ec16c4935851208bc49a4d9188ee12e465d8ad09b1f0a241734339897a0ce42104a4b845e0acc5254d8d8a0e1e5a352c3ff148e12e43524d3f823234fa6c5c1191b130cf45bd49858ab626126c3c5db12510b06096854680930b04024821c9b0b140c57b4d83931e08026c0c705043d34ce1ff8d329aff0cf45274d7d8ab224ea6bdc25900f135e62ec89698a0e25a26bbc1af03bd2e3615e8b8c9aeb09cc0bc4abf897a2afa6b9c4a9150d35c61f184e69adf048c165822a9adb05d42cc4d6b92d6101255ac0c7018209fa09ec5030232086c37e87010ec21b3c39187710a1604f41b485310b4206fc1ed8ab489bf137c10149858a1e080c31f89849ad3177c59d4d678c8614023dac1c30f69359619e8a9094df0ff45378a72954b0ff45218aa5150d358e4ea8a869ac3033c5238d5f8766138a6aec2250c92150a6adc7470f4935661fe890794e6241c20440e981d202d44fc84689aaf141c56d4d558bf62f8a6a9c3cf08d935462578bd29a9f16dc2da80169a9b004c00885d29a970464025833d0aaa293c3a087450d9e1b14382813d00d20b8c1104d4985460a9400b493d8cca198c15182a51279251e33286630a3e02944a34d478e0a19026a2cabb090a199c3318295052e0eb400b4d43810e11b239bc3fd0e6e102a6a0c5d70c6934fe3b685309a7b0a143cc4d3b820e147a69cc1f5000d2b8615b8ae111bd34d62ac85050bb6142c561cb370ec21e1a49dc5051a122b0a396c6750f662cda1f2c3a1002d06762d4854b0bbe2bec2a585a91276177c69c866f077e34d4338819d0166152c28185a90c261a9c396850b121a1eb432884d907c934e62a585a90347068c3dc4d35867a177c2a585a91a6a184c1f187d51a6f10e43e84d358a9616a449dc78903472b9c49d419d8bbe152c2d481a3033a067c3b586149a670a1c23b8b0a9a6302f402c4cb3824e) (q (ReplayFast.packedGroup 6 0x40360dd81b30b31401e1bb9006a0171a3431c50098b4a3b62803c005065a004c1cf9003a006401606380bf08d5400e000808f08d94006677885910b6067442f4fff812a023a7fdc5490ae615dc7fd4ffd8a9210d42b98577087e3fee677884f10a6216c42e885710be0cf478c8a5e9ff320b4412882910623c647fbc82d104a20bc71888209837204c42d886f183620b27fac5070a613fce45a885b10de20b466a87f69fe3217c43988311172339c3fd4fef912a0ff44514fed9126141c4484f3f9e7e203a7f5c1f50042007c0f882da9fd3214c1fe88509fcf142c3288fb39f66223a7f2c7b90ce53f8e33987b91fc32b9c53e8fdd1fbf3ee42874fdd917e227445e887f1fb70cf452f4fd9917e179445e4fc5910e3f144674fd79f722f2457d8a0f0f722b9c53e850b117e227445e8e3110fd2bee5e488c7119623044518fbd15f53f5646188c91032212c79888329e5304647944fd3914a12bc45d4fd19f9e06747dacfb511393f3e45a84af113d3f3645184af11713f2e32186629f930cf44504fc790de22d444f8813118a1fdc7448c231ead3f1645288cd117623247e1cf191c613f064518d57918e232c7de85e51aad3efe4638ad511953ef6463833d11093eee46788a5119a230c45d85a30a1627947444fb9960622fc28388bc9f6f176c54e4fb5895e22ca7d9c47911653ec641c8849108e211459088409f5f11e44354fad83d2333a7d5c3af0b2d3ea60db82d89f4f02f4015805e9f4b232423b88aa9f470cf41fe836104ce1e5a7d0c23b027517a6083824f0421045e08b85e90a612a462838a909f3f0b2c1884f9d854617143324e758e7a1bf473a4f9b9aa62bfc2364f999aa611b457f84189f2f291c20283ff11313b9607d8ee49f2b15947c9c0fd12613e4608182109f1f15942a04f8d836e04b27c5c5a51b4d2b0e34985a315853e261438e791f0f1c341354f858ae20d1c4684f8399ce1fda7c0c053045534ce4268d3310e93dfe1a880069efb0d442a34f7b835a18e27bcc38108ad24761eb80c71239015602a84329eef18ec319818d03b93dd61cb8f209ee7070c59d4cfb88e233ea7b8c98b04d611c464746d7850a330438987a70dad3dbe05180409edb05740ad818903c13dae0c481de9ed30f1c1aa4f0f898e3c3a7b3c5f503a218da7b2c0f701e605627b1c3fd15ed02461d7867f1ec60c3c185809f04b2005c0c3827f168a02d40fb847f01213d8e1d7818d002e377c0d481f503be16b40bd4b7784ae0c2c18681d516ed24e614d89389ec311a4233808711dd3d7e26e84490b011a6651b86990cca198c24b8d489ebb11cc6108ec89eb715b46d74f5981fa148256ac5e515aa295a7abc1c305d93d5633386990cc53d4e4f385030d8d30662a08c190a8505ce0b980228ac7151c2a0856306a90a3e147828d002d3d4647c86689c0b1a047024f4f867a12e443d4bdf89722f7a7a6c5f30bea008a7a5c4870906005a7a4c4010952290a7a3c18f02213d162d38aea9e870eb41d784189e830adc4394f3f9082046445a4f3d832606441084f3b88f22bd2005c56d06fe11240054f3991ca1662310c61f0c413cde4f686129e6b026475d4f33857207a44304f3184623cbe2a7850312c93cb62a1853f1e5706e409649bd937a1092246c48d0922005a794c67714fe396a733c5df1cce067a793c48308d93c9615b86769e4712bc55e4f218b3a165c0da81789e3f06cc0bc4f1d8912122c6a48c629c0338043314f1b8cfe303278cc7710f76177c52e4f17895e2b0278ac1190aaa14ca789c33d1c622b642134f11879a0c641cc4f0f871e005c240808308d13c362b785408dcb15c43724ebb817a3aea785c5a5105d3c160638f049e13157c2a04f0788ee1942782c0bf08d13c0e2f2882e9e03031c76d4eff8a0e162a77ec1bf02b93bee2d083db0c65398631d863507b6168473084e09df30ae41114ef787fa2bba77aca950ca13bce677881c9de319443b289c89ddf06744184eed89e603845ca86389dd72e243a94ee9887635d2773cac50eca390a772c12102b53b8e3ad87b70cf13b8654a8af49dbf1a2c4144edd867a2bee2f28afa9db713140114ed99c863b5e3b28cde9dab179472b4ed3872a0e5c1aa471f97121c7a768c33d1d9f153457d4ecd87fa28f2765c3a107353b2625484e09d8f0ff4762cd5b0ca13b0e117823b1001379e40f881d050a379a760c46f08ce02640474ebf8022129275ec85f0b52216275dc02b011d3ae640f881b0fc6207475bc23705663302563c557158d3ad62a6854b11093ace4168e3b11693ac65c2888d08ee229a757c2ab08de119c756c09907561292548cca715213aae0678ea99abe1022626c23d18993a9e117804b019e2944485406587fa012c119890b0dfa1c0c4b586c30e86102423880649d4b360c4854ea3835a0572750cad10f561bcc74a4e9f93de1f8274ec1b9004539b641b89ef0fc939064f787ee9c771fdc4f7886e95d715345754d798aa635e2691c1351a4538a62a68e2889bf08fc26f4d358b4634d26a8c2dd1aa1006e0fd801a988708dc7204bd58ac2310a300c58317a917fe119890a893f17fc01086008937126c009849e95d7140c57547638aae1d8a70fc5571cd9137e2ad84de9a9708d46a54d2583f63492664c5d91c750e1e1c38e1e95c308bc5704a6f846629ba621ccc91885) (ReplayFast.packedGroup 6 0x22345438894a1573fc4854ccef10ae2a1c42750a78aee15842b984a50146029482181e70422094416950a58902005a851c0c70992274c01181bb0a8d426643c889b1142227c71588a2a0b7426482d8650a1430b4c16d8a1113120be40d98194a13f225c1fe88a4a13b01448438003062e0aaa84dc8511a4a208a84ad09511254266553909790622ac441750959ba22242843c0510822421a83dc01f20f5424e4f68b20a123214c02587e6a11f3fdc418508d919a221c45288c91c62233a845c9390bd1422656f846ea10f404c28c805107561ad2842c28510c94006677900110c1420e2578ef48e1b1c341345081850e0a1440f507f90b2262c436507d88220cd2809c0510822404a7bdc1bb1ef5349e3448d26a0f7008416d507790c2212c43a88c9119e1e6440c42f3a0320bca155c2ab08dd41d600f80bf15fe11ba809c051075632be1bb8334975735240fc46f19026404c45e42f38ec21e9c32883a48557026405f808e80a31bc40288bab0556403465783251e0a0bcc83b4caf855615d483a805120ce32ba179c2f3000d41e64248873126a20c283bc90f000d41d637880511756412e4878e3f000d32be48e859697573c14028900d0de232bc8068baaa077031c657cbe500452eae5d5802285570aac0288f052096008c1eb8377195d3a4618e8006995f32bc2cb42ab80a206ec1558377195d0aae0dd859680a31bc415580511d223ff61928cfd1f353a4615580510aea419c7484c1b94fe3742194c90f1f96119a179c023079e38b2028cc1b00a2198c179866880a30aac3788051064a0ca400381ed0ac23ff2802c883118a255c450405198360aac28c86f100a215cc2b085770aea40ec8029043098641b2802d00505b6008457f82511e0224e41918df6a0c73fbc1fe9062a0e719cc3dc87b714fa1e9c81b906f20e3233442588c9187e2062837c65508f2224c5c38894a0db41bc8368824a0df349442e8fe9106a216c4018d7910bd41b6418881b105e208c3ff9025105941ae219843d1a613c061088fff08d9385642d8e151005014660d82cb200a0aac37885610aea40ec02881e71e023fea834c3fb07b1419e1cf83170659418642d85df10bd379641e8de5101540de45c88b5116e2104476880e9837401416982d700422bfc60d866908da025c0f9808e98371bc416982ab18360c940f98006983740dc25382d305560ac42a485730ac215dc2ba906103ce306c804c8611a4a20ca60dd0090ce641943dc87bf07fa355c39f8a7d0d4610847fb8c1b067a3494427506590a63494412442991463ef421450099126214443290091129418e2d288a0a0c30b4c261905f83ce410a82ecce70ff940de802903705ad006600c87c0a0b721742d2885ea0b300bc00350579fd221344298835109e216c4018d4b0fcd3c4e4498889107621dc44887ed1e26225282ac8731c5621aa829c86710c621bc7188872a00b007c57f9004a0a30a0c1355043a086413e6778860a08740fc692885110ba213c42d885f1c56215a81fc831105a2084414882f1c56208a81dc46908ce00bc7e542ab855609e47cd4fe38bca19e27e5c317000d0aae7e582ab1e0a40fc8218fe305b640dc21f8f051fc640ec16d4fe3887e412c2538f05056215240288377209e15bc7f1504fa03219cc3dc87bb209b2b9c565851310fe22fc40888b3189e2302825c37720813c0e781882c9dbb169c76e5049919a212c41988a511921ff42f285ff150219e2012c025000d410e15582b10a92410c2538377086a159c7f150479a1a1ee2822c23f1285410e2bd9041996a119a81fc2ab1e0a0b5c81b903d887e40ee0109039886a134a80fd01f19bd40de0108aff08cd40d618a8354a0672334818c5e5119140b643f8843117e22f444e8f130fe90b062b782c099fb023400348ed823223b2155ccfd05563a4613c846c99fb0aac8028cfd205a3a4416b502d855640142a482db205a0cc40118467099213142bd856d0afe3eec817c1e7200140b6155846ca05733bc4284fbb918623342828fbaa0530cf47b146838d0618e2813c0971d753ffe0138ffe99fb0aac236801d19f940961fe8d78a03b3ee433987b90f6e2b9c3d383a517923f9a67ec37706610e961d288c297632f2432943a5919a33f4467433186620cd40018bb086eb0dd41d283348de307d437850079f7215247f5857d200e230c46688cf0ce6168c5345007979219cc3dc87b715ce1e9c2858653200721b4144882a9fd719cc80b87b915ce3f7a5f3c9e51cb11bc67f590071e0a008c0d681b3037600141588549203a0ca42cc8aff03d607c47cd8467200601ec04b8093094e19a48118be70ae615dc22186430c9210d421f83130de2379e44388cd1192229446787fd1e26212a378cde71b161bc4812902710ba20544388b1f0f31409e2ec85a51f1221346d38802a04b20dc41a884710020a140e18ccb8bb2169459d46f190b63fcc66586f09b17231c40b888510921fec6c588a29e27012c789502388560d5280ed00d06ee4072810c1c310d9407e6118cf4a03b00740028001065e004c0478f9aa0332f2480c88c2a00f07d4803501b9f72405c33987b915ce142c5e49019919a168c4675017902222f445f88431ba2405653f8c3ea027231c4628d3510dd4046449883b10ca223c44a88911012176c72b500f8ce619c47e685df1f9d))) (q (q (ReplayFast.packedGroup 6 0x228453787f8a32f169c3ed5195916e464e79f8ad4865f23dc197519184fa16728c7d0c70cdd463642382b710e11b66118804b0db12d8653685db16c141561e983d70a8d3f1e46391891f8d3c5e44188cb1e2e22da62bc5750ae614241448c5710c64154432518b828e06f27a0cf411091462643782b71089452e8a58894a30f0a245c35017908621b415b9016a05b40b446046599f7240648a8850b121a1d843d687870cb2206446488cf119a21d42ec8b368cb3295432c91858faa11e444951519f72406445e88c31182204443688bf1f6617640e182f322a1460e30088d714a9460644f880b10ce228476a883ca2ff2244404886511263b5441d517d8116131c235516790e2220c46288a1108e0cf48b34e0f9c1e001a8bdc59721ee18128bcc8591006216c7988834a2ef433480b4d3599de3c2c8958859100634d44265175989e22fa7ebc7b914fa3852267c021099d0cbe8ad8377196a0cbc00983ab15bd3f467e28afb1fa23f5a8b9c5df1cad45c60ce8858a2df3494415516d850e1cda8b5c8430572405a5b8c01315bd1ed68638b330f721efc3518361118e204c43787b510890d863908a7d206e0d8452f8a5716e23ef44514b7194fa1c845b8915702320cf440551699a4a20c441687ff0fc6206c08c85df04720ae454188e2a2cf0adc595515ba2b615d42bb85611bf21a5c2218435087e45966778d88a2c708c4100516181823e6c57f801f1ffd457e11c8e4c8f3321c442388c50f32205254cd0f71b5a2a628aec1eb000d456e28c915b0d69409646488cf103223344528897204a212a8adc0130aea419c5128adea2b3204c43789e71059362e6c58830a2af220c4768806a2ab21bc1598844a2a70ff44bb51518f0e18524b6c84f10c2215c42d885110be25b4429514fa1f222428a6d1011149452e4678479117143e687c88c895bf11b43688ade9daf3b5c4c5514993161d9456251478bbe2b1258dc1191635451632a9081103a2b444265143a102443440e51418caa194458f85a510be262c439513f8986119a89eccdf128a19ba869d07114fe434a89dca7f11c5421e45a8857210e21aa89cc85d119a22dc438881519ea1fe289bc84f056a218a89ac8cd114222dc6d88892a26719cc81d85e5224d44c62d28b2ca25f169430a50db97b6436c42e512d90ba295c42d512b90be34944184f0b90ba3494417478f9e1620c2133c2670f1d44a6430885708f22142893c85b056a21ba891c0c52245449652e8856a24702f42355121a1e619ba86dca6d10bd429e86d8ac5214e215a88fc09315bd36b61ca8daca23b072c0ca4dab872a36aa88dc4af10a525164a28872a233025c56f4fc9872a13142334361918a220c6128fc906c1445e44f8a730fed44564508a730ff1444e6bc87e0a2231fb4404879d10c925b61f1833d1b6225b41b0510f90a64404553510d851221325b8c839108220f41f18b70973b025c5ce510b8ee23c52884c33d1e29441e429883d10ce0acc6f251059072290c4224b7190722dc44225103912222245218876a1fb43f44284dcb8142372a880c89b08f2222287fd0f7004543f61438822a1f743ec41d5021a042204287dc2b310c943e623c88b4a1ef165c0da859ca1eb21644718842a1e743c42ef884917a2217a878c85b17a221120bcc02102f143be4528997112d43b600e8604a1d7217c5538830a1d3022400350e79086067442450cf833a21ca4f2c9e5219d43960e7830aa1c739e441450e187fa2c5276dc4c71db5437e42682b71069437662d826882e705cc2cc416d810602240b68016a1b7219c52e886a8183119c060846c82db05b400350d9914a23245218886a1af228445b903b038d435615c883a818303047ff50d190c20ae442550cfa19e0ae486850d390c22324466884b0bca238a868d0d110b1433e8678842a1a3396442e50cf908e2fac55c50cd90b20ad443650cb996a0cbc1d58466a177218415a8874a10f1794562503b90ba0ad44385013968a0c3a6f1c2b310d935ee83f865515ea2c7a5a7ceb9105101462a480510756378c8438317169e41d48098519063e0c942b985610aee07bc6bd80112076008c16c8b6b094a131485d50c9a18e19c453f90c8a18f431c2ef85db1189432633887bb1596186446388851146277c46550c7918e17944655099a11e2a8484b4d7b801e000c23882b111fa005c04380a3013e120423781e9094e19cc3dc87b70e6629f43d3903720e2425c56890c5058e008c264805f1af63c4c6d89098a18b1ef43ac907921872a1c43150c1898a0f6285ac1e9216942fe0d981ad032942f62d28872969f0c5c2ce900d11aa09ec23780c7169d42ee13c846ea17305bc2ce503b835a40ea85bc8a1095e22da83ac0c720e91ae635c889ca16b07d408750b3914a20cc42585ff0ff942c6806816f0b3216741ca8604a13b211c2d28848a07709dc13781949bc7014484e900d2076378a6c4c857106a200c40e884f10b6214c3f38119095e362281dc00520760aaa857c45f0b2e0f5c3024de38822378a853ca5d10a51c36840870d154d428610881ed00810aae001839705554276809851900a20eac84e9087063e0c9485084e90ac2031c269907b1ff7079c7fd4a118cfe2842850c5770ae6031c2538471056213242618023214e23f4850843d03ce0b2c855c6730f7a1d6485550ad90ee) (ReplayFast.packedGroup 6 0x142c48687ad03d207bc32c8fd5212e0a2457a8870808b07941d582f3090a011465742618cfe2832022c1e505e611fc47e832f000a000c267848509163edc25383ab08e2152428c85610aee15d4857800f218e0d840bf866f0f721ef4390873f14fa1d6450889f903c606541408d49008a1ed457e824d00f2011c854826095fb315c2a490c7215640148939137056a277c42947b58f6a38521b0c1e505e623f4199c2950c86320a179cfb703ca129c1d5805115fa0bcc2678fe706660cd425280050afe15b40088bcf215e05ec6ef83609fcf10440f24fbb861e191418442f395fa3edc0f2845f094e0eac238854908f63b6c19a90f70ada3ee48c782f30f6d2bf67db81e508be129c1d585610aee15d47dd8bcf099e165c7f3832d15fa0d827f3c325065d3eee27481e49f6f07941d585730af641f2785c84f100e220441c8b1b10c53c0645d88571dae21aa76ec1b50362151a57dc295122507961978003062e0ddc0f28466959f215c71588508853221c46488a51176225c19e84af1ec50e967f3883286ef19a423686d104ea374a130cfef085107965678edd094e0cbc18b8dad00a2098400e83a503ca2bec1bb49e5a036434c4f2918e973b40648e388ce95f70c5c2a48519063e15842bb832312da2bec0f38b71a1a6436c3dc87bb14fa2b2c81b8e1517ba41cc58f828510e621bc590886295f7094449c8f0092db15842bb904283cb0e9418b81e506ef0ddc5b849299f7246fa0f2c261062e0014001831f0aee130c2a485611252129c8c787b914fa127c2368bd7002205f40f281bd022604c47df912d03ce34947fb492988da1a2c3248fea874b098400e903c84c3129c2a48edb1fa22e747fd8fb71f760d842bf856f1f72431c8c78afb074a25b48ce901d0f6e09843bc892923710d862a48fb71f760d84785856d205d3c2e0f38f0a9ff7132426580229f6f15dc2b0831f1ff60d825cecedb062e000c192831d17393c2e80c8cef20ca3c2c895884f1f6e215a7e8c3d70c052e762a4846d0da203045eb8dd3086a190c3248011173a3f440868d34a26b131c011505383d240fa7f3c887112e206446188bb09be1ff262bd05310e12b3e7f39135065e0c5c23680871dba129c6d680512382462c8d280050a920c7c2b0857703de127c09881e904fa06f48d681bf0f721edc5678a7d0f4e41c481b903f18ae41ba8e0c4a7062e1b4401183d70992470457e91a58a92469257ec57715f9470618a80050a920c9418e81ef23813f9e89a832f062e11b43688edd1b5a01448e18fe70042134c13a86432389472642084791075471e4668887118646cc45d51c5887a2d14324830c9fcf129c2a4802307ae132457e857f0aee3f462b78fd095fb07bc1b0c315000a0b042a4918f0f721edc3de8ae714fa1e9c3ac907106c240647dc8fe686c3152453e9037063e0d844638afd112243e454351c3a26a0cbc18b846d010e1b4476e84a71b5a0c5400280510a920c9418e918b03de008c1eb84c923830b047e85167912a228c4248a6f0ff544d619783171b5a0144261846d1dba129c2a4913522ce15fc2bb856f20323ee48c787b9237f2b9c53e850b1fb9459e18b86d1098a008c261846d010e129c2a49167234b129c0f781e9235a465680c87b90f6e2b9c3d385131186230445f882b230e21b28b3c0050a920c7c2b0832303de127c0988017235a431c0b487b90f7606f453e8acb037e42340f490790c2a16944628815108e04648b3518b862a1524192831d0642005c8ca856f0392127c8c58281074946560b4858104ea42d40ca9183835e06ac2a351358d1609d432484f1061944764418815114220bc44983fd12f1401e147911d002d3b7619783171dba15ec2b9900716e32dc419a500780a20cbc00183171b5a3b7480385670af615cc2538549086a3f843dc9132a00f1a24324846d1fd72e745eb4edd9dba19ec3314edd9fd6159c2be857b0ae6129c197831700a211b46d6918303de07a413a8fd50c92190c2a48edd087a2d14186901722fe152480b8fb9200e3f548c4850f232a1d7c4868479129a1eb457a90fe9dbb3ee47f087ab0f7219bc7ec8edd0a1e1d9c4c191350bca3cec45a5183865e0c5c368846d010e36b47f5832103de005c21a864309a646940ec85670afa15ec2b984a70a9207a4818d0171fc21ee433790ff230640c27f5c32f1fd60c5c263857b0ae610fc198846ca37b2b9c3644edd9dba224a8dcc87f111e227481488bc9fd70cbc26384c500460c5c02890f709e20c5c23685670986131c2be857b0ae6129c2a481ef04ea46e47f08feb0f7246248ddc66f0bca43fa574c50515d22952526c83b149a1fb26f1cde310b146e634684c5236f0c3c0e98022a26744cc33751b58b4646ce28285db0ec546c615b881a989b20bc43888b7189a1fe28d7c28d223946b633990ff14da3d0288ec169223946ae43689c910853b7644b888910ee3b7444851839e061794464828910dd40c68c19030a3530ff452151a788f23bd28c5c169231606528d2c3c907ae18e287fc8711392211a6d6c6d11b5a43fa8d1c8a3112a452c4248d590ff5468641888491e8221cc11782e6959f22dc61288cb218e2b3c337519f913a23047ee8f19116546764628883114222dc46590c71e321ac28cdc27508d90e967dc90c70cde1ee43db8ae70f4e2ec41d25199908e)) (q (ReplayFast.packedGroup 6 0x93c07d8210a497231c45e914f249316a432852479fde1d6a7d5c38f1f5549161d78466a487225c52388a4a4830cf491fcb1b12223c5287cc89121f2476a91ec3a108dd48ee7df821b10753ffe2348419017e3ffa91cc0f10a4548de5ca9004a46b0a143d387091c8609a42d08cc4a45f48bc43f523380060e6a918d1851199489643a88bb1096229491287fca45f22f444791a9113948b643b887907fa1d1a915c85b10a6213c7f48a42a45322444448b7110ed489e6bd91291f6646142d38e4310ca3cec4355225819e370a911d0810ca536b61cb8daca3b3250c5a74db7802236da855c88721564762910c4e32435487e452914d10ce262c429521d913622944298cc110cd486e435898b10ad486624286670cc60a4c6a483ad0746485e06084188e2f1c5c6e8521598221d6c3a387870e5e184c26c8408a4272394245921191f6199a907c3fd1821483647e865b03aa0c2a0d1c5a30346463a5a4c1b11691482e0c7818b02a9482615a82830e1547be127829d11fa040c0ea91ef03ce07ac09981b703620c2c32d8194a40f093c14e848511fa122c850c1032141446e88d90869e3b3c747005205833a22e28a3c8cf10ea451c43052038fce1fa48a387faa4031f9c3f4898b0ff947fe44a819d112d47f6451819d114947ee3408a62a3ab18ac8ea813898d3031c6344987846230fc4c3876c972f0a34147901b172d47e61c491f907613bb60e985f51dd947e630e83d8a3ef1dd48fac70504413e662428a371ca2198c09c8af9012e3e628f9c3fd107505ae5ca85f502d547c614782c7061d47be127810302a947b644088e7110547ae47e845f217147a643c84af10f9477e8ef8006a3cf207466f881ea3cb048c01151cd87e247328f1c82f050e21728f0c6511cf244a28efd00523be008a7bac0051ee9477e2fa8172a3bb0e5c3cf51db90b6262c43751d9909e262c43151d7a0363d828eac09d0a01474e1cb90051ada078a8e8c08708dd473e6a48668a39b16bc0f285af071e472e23e83b0a38f1d8472c51c5816a024c07251c390b6179442e51c1806a10628dfd1bf021223f466351bf831e16cc0808d49071e3c828dcc8cb116e309430951a190be238c424518b898e11a28bac77d0f75456e8998ac5210e45462578866a2830e5c8218e3f225b11bc04c8d4e9ee70a147b943bf806e08421dbc3b7077e1e2453e8a5ea05f42dc7a58c729b6f00f4817470b8e161ee4134867102c236da862c28704d1011628a8044a1830a1c51a50bd8ce619bc7a085df23112c865658b20a16f3d2c23450aba14a221a299c33d148614cc1fe8fbea1530c6c00350a590ee11e443e5097804641f613c839108dd41ce14a88fca0a7046461f89110f4541364a685e71f9e374485b4e719ce2042447e5043872e0c6c2cb83d522f540f634d8670a05f3d2c20c502588d2119c043838b002d237646e800686f70dec28045198f361464085501d9bbe12926b6c5f51ad9406e23e90a4a00b0e542f98596a003179456d4fe78722008a75fc0151d7d32be40788b7187e210228cc18f04fd07960f283ab008a1044378426784ce0da2199c7ab209a1eb20f1c023011611ba028c23d0e6d01167f381e5075632bc0f2900108fe3f9c199915b063e011418a848b062e11bc75d843307560bcc13085770006023c00e81e3000a007c47e851900a245ec0bf8195050235247fc8bab025e08b48025007895e2222802ccef21361cdc429500183ca0eac0228fe70a320ccc8ad8317063e0bcc8008577000a000c23880510a9211bc04c808f002e129400f801d016a45ec0bf90050d161924186818b062140160f181950552079c8699141218e1eac3d28a7d129a315c5628e14a00310e4252809908dd34ae24084fb09f234ac00b4ff59016227c450883d02323fd27f5c88d07c621da199c5730a323f9c02281e5075601442bb85750d6a419c18a81ef08de02640458017217207a41998fea9fef3f346c54feb8132127c00b8549094a10e47f59007004613dc1ec4feb893e0014098847109ee0f640118169037a06fc81290991fd61eac3d88a7d0d46315c761828923420b9c8638b3b056e16944234feb8caa194484b8fb7051242f27dfc809023220ea7dbc82f15a221c272dc3ed218137c640991891bd12dc628186b095fb169c43649e588de07d40fb8fca92db076414781948de315842b6833485e715cc2bd8334808b0794230845f094e0eac02885491f6e011426184c909963f9c4b685750afe15b4011917b05e627941308d3503ce2b347dc90c722ee1bc48d687b915ce29f42858e5b0b46205408c884693cb129400880a3014a2794800824302190bce1798afb11f90bce2388549094a027c0528ddf05e606a47dd496d9fce011426584c909863edc0f2846108be129c1d5847100a2152419a85190ac215dc011917b12da23f41308afb15fa079c8c787bd0eb242a48954afd959a46b43dc87bd0dfe29f43ac8f0b150e40da566c817118e212408c8fbe92db15dc2b08549094a028c0528acd12da079c108825116e12b36052809f08e215246ef81e903de06a47dd918f0f721edc53e87a720e240dc8298ad12189283645d83e3110d27e6408887f22ea22ca3dac28f04fd19664048893111e2b0c43243619be22a1a197c8a3113621e44058867150e0f8c0e18acd0ead0bce8a890191f72) (ReplayFast.packedGroup 6 0x4ad415e81e721a50af615e92b524ee15dc2ba82210a92079c058c439016114d63cc885c81631f348638d0b01622b3c2d290c70a6a38ac420913b206d14d641d8feb165902c6685885d102a48c445b88472292309415c88e302321ee43dd87bd0dfe29f456587590446086c29a8619150e139c0588239067607045f94d0b9196205c424901523410af695a92770aea088415e8897114a221c8468fc507fa0cf43b9874303ce212c52783b7888e1ff215ed2b524ee15dc2ba82210a9211340f383b7057a21e4441850725110af686382bd088e4ae215ed0c71a7e135c94e8d0b11423fd453f82bc9a170cf468588151126211c08c83fd088e0ae4892529d8b4a427440a889311420ae408c83fd067a111c892d1f50ff134fe46585071a7d0ede6ab90c7257a141c2d292b7224a4a746858e2b11110af633786711a0e0edc15e84c09a17141c718876d0ee21e9c3bc87bb170e342c2c652bf8eca398a95ed19d114218fc78b4d5791463fbc7e68d56a57738fc6fc52b990a63fa440188350fce0cf408c8a4f15b214d295ad27704424ad295bd1e9214a3bd295ac045228345046fc52b38a46410c958c1011bed4abe53e873f111a22242578cf8a55b06748ff88851c5222e2955c43b0b013cde79b86509ee720247b98864a4ef49dc3ef4d3f902e21249238d3ea553205c424924710e61bf458d5297912a202441d8d3d10c949de110922ca2e345c442f4b75918222fc4598fb3113a2dd4744522d8fae06743ee422184421f628fbca470d52476a8afc733081d088611087de883b226c4058867107a1fbc67a89bf163508862bd841d086a10fc2be8573044221fc42c88111166227419e8cef03ce110c42187f50572457a110c57b083a10d421f857d23ee201c43e884f10f233bc0f3844310721fac15c8119009608e44bf8a81044147de3e4841d087e15f467781e708861f4419e91f710021f8440784af12fe257c5f651f7867a140c91687c70572046478a804b047247da916c33d0fe64a5c3f2441d8ae610743eb51f5949e012c11c91f50e89180637789e6883b18043e485030af610e42be8549083a49dc91688210dde327236cc80910763efc41186d90fd949de281857d088e49dc40587ef104a0a1c953c23f12c549de28187cf0eeb0ff468c8996883b140c34381e7088e10743f5880710ee21e441c804b07fa04646a38ef8883b1074405883d027a1fba20ec503067a49dc68a83fd1076435478a87750ee21c143dd841d17a149de281897b101249dc41d52a58e8e1d7c28752a381de001a589c86d1f6a3b5a300c57d0af6180494d8b1319dd4a8643190a523d23b5a94fd29f056a1f444e2c33d13894a7e432886708f24a12589cb130c02079c299529b90a62144427885722524a12299c57b0f9a4a7c2be8503253a152494c873d0a66453494d529fa5321db294ec80f11362234420833d07fa49da299c4af0a654a6e28187d122a61f3a94cc7610d914a5e4bf929594fe3c5268acd15101518062b986010afa15ec3248025252733bc3e4402583d6079c0128d7508de119c04c8ebf172a3c82012c1eb1d5e10cc83587a91e6a11a4012838f1d7e1294052810c8c03190c30051c78f4a25344efd0d70bca429a300c7d90c021f7a46bc6b1238e1db2300c7db0af61f342f285490af615cc2be89df0c02235c7dc8435224a179467791c703ce1db45b88ff4a24b214c35887710f76449246bc8bf086a3ed47ee8a7f11cd18064ef85730a92180445e88b5118a224446485a71e76235c55c52918f722b9c287460193be15cc7dc857d0af615243008861112e221c81992911fa638d44525291910e230c40c928d109604f4947c43d0ff94a360f38cee8c0315cc3eb85490ae615f44ef928d0c021f6a09ec2b9047204f2300c5a70c0224343d68e630fa94a364288893111e202467791c70eda30fc0f3883aa50b12bc53b50e18f56194a69bc89710ca2144449888f24fe34262d38ee693bf34dc21f85730af615247dc92851f7234244668897110e40cc4ef83fd194d34267dc8d09110621dc870887e9a133ee468486b10eda1d8494683fd0eb54a364498e59111d34267dc927f1fb20ff46848fdea51710943ad873ca1ab43544285289900e220c43b883907fa329c61f441d90763efc111841d0d5d4a1e2f288a0a50b22f4462889121c22322941cfb90ede1ac2940c5e5110549fe2f28892a4fb1bfc53e927ca4832184443881910ea4904425527d8d623c2a93dc86510ee20ec9208808a4f3171c2448662a1c3169c8705277994e3c5279ac4671e6a11ba3bbc6150eee1e12763c4791d8d3e1e1428e4305663e1a93ac8fd0cb60424291527390be200c538884ca4e3080c40f526f87a20e6a4d7c4191b6e18444d78668a4db231c935c87310922c6c40b5269918a21c44238b1b1029499e30886690a46063c15352659142242c3fc5263916e033c3fc5261965e19a292fc01f00060e44047846e961b331c234818f16194976159890a82cf0b9c17481990152059a92dc40910754966415850310591e6658f8798a4af0f541e890a89e1f406c7878466a4ab3afc23452538d2e494671f8ebf2259060e0c188eaa25b0e5c71f912d1ee948e691c859897b3141c5ec4c65890e3d2c6a78c6503061662927c3950f3d49361ca8b009d7b41fc32886551d7a16a4142887281f7))))) (q (q (q (ReplayFast.packedGroup 6 0x4a1441e52f790a2223c444850324f54bce23892f3045a094412b825925a24bd621d92d2a5e34bbc97884a4a5df0ebc97752f383fa192a978c0a5013e0c4a977c3a70c794bb61438962a5a340ac6778fe912ea207295ec64b04b2112a8eac1fd12b543667e990d88443225c4288a35107507f611081fd0c862aea88dc8531136219c67387ee9d9b0ff43e84d57905a208c41588251d9a208267bc89d10ce202c56188a0987720ac2d1882e966f20ac3ff8b37103d303603c844a8f0b025c23441fd844207f402286431906269c47e8661031e148a068ca110ae615dc2ba854901a244ac64686a18bbe33bc4298803109e215c426833d095e0f8c0e18cf70f0a1862068c575142215cc2bb80450a92079c3508d57057a462440988b510de03440e190c8857b431c95e8507057a1ee48d68b3322351a862d992b286f7320c93c8d4883fb08840fe86a10cfa11fc531866323aa064c4b38b25054e173c04b809d08d614041ca837b07ed259e531847f1312245c23346a192ce07f41108c0d083630ec2bf857d1aea11c447e86490c8610f400692d10d424b9a975c82d116a3e0c43752e985062eda973cf411fe14b4647e848904c226240ea8191241a0554904c31320f602e44e94c3b981a10ec60681fd087a4b4a581c8c7112a23042818b0292cf08849689209049615fc4b381fd0442303420d843d0c86269c23888fd18761a8635092e590da216441588b30fea4b8e15a8ce68d431a8442d92e1905a22d43fb886f25bf449c673520b87c6033c36046a18bbe4b7c350885710d6240c56246a1801a1a844278821226e1fac67388628d43177c28187630b4219949058113033e1a843b652df90a2208c446886519562b148cfcc2319ad30ee47e848b0912092c130898903aa483418982cd01cd3036904857f12ce18241108549181a22f443f888f233e22cc44e8f1b07fa43344e24c0da41215fc4b3860904424b7c42d8891116a227c7e7888107fa303461d913c981b1824130867f181a16847dc90c70ec54b7e2a48e938a06177c91487d525aa0f8c74987d0a5ab21e48f4920ea45322244468f19245148264b3860903fa16048fdc44525253236677885a92cf07f411089670afe15f444a88c110624b44463850310be08842a488b91606106c6468643134e11c420787350e722434351850b19ae47ea581c8a31f9a3ef47b1496783fa08844b3885b118e22f4409882d0af6284c440886f22b20a0c11d86f312c62c0c2d6920892cf07f44b392d50af644aa96ac43d03fa10e4969d0a119de3bcc4288803109e215c26f87e692cf07f411089670af6217c4608831102e3fbc28187470ebe1bbc5d989e723f71684130887292cf08842c0867b12ce47ec23f91d50cc5259e11085810cf607f42a490a10a06259c677847110a63fa442788571ca20cf425791c315b5428642c801b1055259e677885310a2213c942885683fb08842a4920703ce4b4c0fe857f214245cc42d8891116a211444f82b912cd45ce96092d523de45ca0fec1fd0fb14b4e0f382212582152446388c103fa140c2bf90a125a62212922c407201d481e33e847f14c6198c6a483a3248945ce8b9919ea3df094c130867f13d2481c8f788fd00ea3cf296ad2d51e3a3c6c33e917310fe3ed44478c2d113945ce2ef92dd10a6213c8b98856a5bb177c96dcb3325b31ee496bcae7026d4b5696088c1110a140c96950a184a615fc1108d750912122c47e843d1a924282969d2c1112a491c7f788a30e7a4a5c8d490c71f9a19f478e52d18cfa4b3e23f89a6a59b0ff44e251739e322dc20fec221258215242c0917303ce342c7af8445087607f27afd2c104c219fc1288c8113d223f47af92b9a5723cf2685d0c71a154b2e42988591006215c42e884d095e070c2d18b609753168c5d4517384424b049558f1d1e3619f43ee81e703fb07f442c8803106a45cc42641fd83fa4b26459880f108245cc43541fd8b02152479481fd102234542ef8ac50a063002963cfb510864b1608c92c3846a2a120fec7c716361bf43b081fc9e5321b44338837100a25145ee84af1e514b0633d8f9d11fa3d5295cc0290081088611087d8a56f3fd44888de4a55b08c411f87e49ee73dcc40552779a2a201c40592b510293dce4338f8b11412d365a68f72844308849569276a56b141c94b52ad8f8a1f2494ec5771a494a5e65386b0a51347f40ce88851f7a3b3a590cb2122962e740ce8fb2a2bf457c3d54d7588d2119c6ba906a964340645ce8651255a1eb4460887f11662c8445f527d8bbe233a8cec5df118143b6237879f005e023c7ffc01f21d93f16345830a91af218445d87fd10ea20cc85d8ce68a6b0ebc2ea4413839606f215eca7d24fa3fd2110c6490442235c15e80451b6e10d47e2854903ce15dc21f9289218e434c209841908d2119c7ff864308862d141c0820b041a0c3429190a70a6a1684865c7b70ef22f62209c2bd11ae01147a5841302123cf42914fc5808a353c95948d7a52e15fc15e82210a92432c21f84351f72467c8ce8fc5218e1f3446b91fca197094c2bf8221253a32d486581e508ce0c842ea84171e794a762bf84351b6e37e43d4925f06b54a5e15e822108821602944cfcd159944ee184868ea24b0cf41fe8d3f823247d269ed2511bf12b3e40788411a7a21aa3ccd29710a10af693b85770a92) (q (ReplayFast.packedGroup 6 0x4cf44338825056a45244ef870d0bae16ac662533d88f236c48a2533b8b56147428f9067020a03f479053398f96071623c81c49b631eac3998db0a66f1ccc4cb53358dfe1e442839268a66704044985329820e34ec49885b722594c9e8339301a1ee03c42ce4d3d84b6192a20ec7c908924c040f3841c963f28fc4ef470b88f2219c41b83fd147e25fa20ec1fd004a4c04993870b0d1e192c129932917ba1074679900e8e174cc458f889b10d621041fe8285056601248b685070dfe22dc2d5870a963f34f423c9331238e487c32a898b07fa2c7c41b8507095e2772993c44910a2079c6605301a602214442b912910a621342578d6108921f9a980c4491c811a9e4468889260211c43534e41a65e1f5423c8e410c7e4c9a998c7f30fd21fbc97fc47925fd4cbe446888910ca208c996c7ed056a4cae66b8c23038d4ca68a58479159d4c9e5209144a64b027c064531ba2da1fca660d0fb107621943f68237111a2224432883b0fda3304976c9bf22d9329e1fe8503194d00963ef87d9004a48b292ec2430c9545b611b925ca0ef06747f74025804a41dc11687cf26361114128825704b210e49768859113a45b441552eda6464bb47f4881d10061f9c98b884ea5db140c9928879104a4bb440553258a06281c1fe87470ebe04da991c89f105a204c3fb931911014c6e012843920ee4c6c121824d264308b465187c4a63700943e7931b1fd220d4223885310b61f9c9908445109d4c8619e8a4f263f1cf498ec96b132d4c6e3ec931b0fad0b56222844710fe1fd419e82d4a637009483b87cf03fa1f443438445088e4c1c1168bdd07870ff4281875b0dfa1db448583c310714c661fe9317847e25e2989d2a710154c460ed815d02be03bc7a38111062606445c1530f83b605740af80ef026606e40db863b09fe0c42983c5030fd61fbc1fe8ca7994e0f0a83bc02503fa41da982c86725fb0ff460552f3845e08cc3f450778d0e192a4f5c88f104627ac44a42ef919e21d445d886105060bbc3fe825b049a41da177c283045a033c67382b30402212c4c0824b0e260bbc40c52d1959e22e2950c54d0a1d4a6e43290fb260a20ea759ceb311214a3e28187d6a41f154443f5205911e248444951ff98da1ee28eac8bb1166481445a4025804a1f6270fce1f0c7e2bba012c0250fbd42ee4528fd3241d41fe6798a5c804b00949164fa3a3fe223a77dc22d229e10f42604ecd887635d2648c4790f96262c3d587b10dfe1a8c66187e516361f8221bd31310a1009601287d480931d6c37e8c42804b10dc01280491922218443a90bb1066339c9474c91804a01243e78c5588f241fa21bc049086e453c97e4437809210dc4308897118622947e988750a062c4e1fe8c0119bd10de0128049086d1b9e3848c90886f1f3c23c86e708924b942818e410f9100963ec8025086e1bae21d81e71ae910de3ef84370dd51a9e234807b0d4d1bae02486eb03ce4a82375c4490dcf2c4c94d46a788f2472443290fb13ea0a1462a4049a3aa01241168257048e096435388bb10ae20a44208f3f12860ae44c846a7a5ea40ac3ef847925a10f0e1fe85030d5e24342a68b711f46142c2eb8efa809307f43734027804e0254020402580921a241e180250fa90f0e23888c925fa22441e1843d1d650f0e4378471087a13043fb81e7046e2112012cecd1d7e01243448471087610f4012885110c221644278f451c5221742d083c323b220721e1cf751bf10096766843d00921a24238802523b21f12012c7df00921a2401284710f96071664d898a804b3b3421e843b0092191c34484710c12225c4328d370fda0a144c58ed7056a452401280cf0f620f0c25a85ed026a1a8c35382eb0dd60712766c0490d123b32950c7c9260e4bca766d2a10f9211c49798ecd03ce4b942818e41a5f6390478052fb904a20cc97f881ea543112494d844908e22c4a94fd29f25414bce9808850a3b347644288861109a486e4f787e6a3b34c4483f905d90ea42ec82e507f99364512780c8a51fa621d46b087fc9c8345143d5879107fa39044334b13a6022c4c4528fd314ee221a024c47103fa4bcc325822d25f610f402484c190b6232445a886f224e1fdc8ed8da519810126238864b25f610ec21e930f08363afc226804910a2218442c8857109a213c3f38f451c5221742d08f750982094c4f7881c898337e412e4049a61e08b483f88bb10d6210478087f3243645241e187ab0bda1bfc02484c0a0ff4c3c116907f04a62f748ec87fd10ea339c41951d9a28a1eac3d886f30d464762988c8970fda219441191451b4a335a83fd07f1186212c40c88870ffa281409e507fa62e204483f886d2622210a98bca05262e262c96b87aaa62f28144318837100a4c5609e87e8a627225c87d88090fda219491d89bf19e94c3e121824b25a54bee98792fb0f914c4626d8b1aa61f301c121824b261b33bc985c85310a2215c42687e7095e358297dd2fd1d9a22ec45992fb11193b369808ecd08924c1e983884b114a4c267e987fd1b8e21d2983cbdd0f8e1f2c76b898b095e1ec43f786a3260b08dc66053038a06302a766d2fd26022c4c461850308512c4e58985031d9a302a980c8971112219497fc4af1dad3b56459880f10d622dc76a8840a5fb216c4648fcf1dae21ba97dc89b2436140c1fe8d5aa5f33b5c3e552859072) (ReplayFast.packedGroup 6 0x94028843b0442192c3478db1087a00345bf885710d622dc84387b90dfe079c99ec8b5267e476e4208b1b101d2dfe5bf87c89faf217442d933f106a200c15b85551fae37425bfc1fd004a014421e843b001a192c110868f1b624cf423c934910de449c3fb84c123b60a1406782410f62204c3518b7ea69307f40128051087a10ec006864b04421a3c6d8933d08f2079c4dfc00d267e4d2493489bf22714d265ee85070bca37448a487b910c620dc4028a7d0aaa2a2299ec8511122223443287ed112649fc14282b5158a033c38b87bf04821a8c4048b7f85d6041c5bf422184421f7a849cfe7000d088602881fd0c964abc344843b06ae08843ea8973a12625cc42d435780a200940fe843b24a224c40798007005e00b434883570865424e23c903f1942416a110c1fd004a4abc028864b0d1210ec4288891111a208c43b8895050e177c8499251126203cc00381f31aea11c41105093912a224c849906ea55f014421e87cf18aa235a4b9c85f10ba38ac427452d90e627bc3fd405183fa01444b9852d22171a2c4c9507f90a2224444487ed1076435443b88091f7e012c19e8ef923ea1c0431f910a8a5b1f7c3e8897303ce41fc3e7852d2682215a296d07f0f9e14b49a088b48a5b41fc3e792530bbe4cf43dc873313e61f52212c3fd084a216c42b885f106a1f9c25785df16ae19ba212c3fd084a22d44228fcf222e257c4bf4425a4a6177c99e87b90e7e1bfc1fe8791147e4d048e487f30572012c212852d0445494e9a088b8a183177c2a892aea0ff07f4028895b12e71f7c4b987d09a970ff451f8a5d0fa925ce02881fd004a25cc08e868b13e2352c4118829192611e483f4d4b80a207f40128973023a1a2c4f88d4b10b6214442b91291fd2217c25784090bbe26926a5c05103fa00944b9811d0d1627c46a59253269243043ee5349a29e415a860c3fd050e415c8c285071ab62e1a82bcaf1154d35fe3f990570ff1352e1438891111a225425785df0cde1edc3d3925320dd25ce02880251a961f7c22390c11afe227c42988a3107a20943f7828704660804377894d12e535fe86087c9088e4d1c1fe9349105a206c3f18c9311c611143dc88210e7e35fa9a4c4470f8e0a1c15c8ea50f814d1e44888231076225486a87ed0bbe17fc5408670a18307f4223868b268a4304429883d104a1fbc15c82870466080437788e9176a37929a2c4450dcd430622390c110b63fa440e883510ba1f9c67f823300961af403350c1888e430441688450fee0a1c15c8ea4a183111c3e783fd2182206c41787e319fe012c39e8425067a111441050c187fa0a1c86088470a0e081632086f90409430614383fd088e1a2c15c8ea50ff2141c67f876d088a1fac19e8bb51e2a1f82752c2331d49352e3ef8d4b21824d0e42888572682214a860cd4b2686227c8a688a3107a20942ef90c0a687352c3e787d526830ff423c84af147e43cc52e533d94ba4cee4718840a56f227c451880b0aa64ada6a5c051004a07f499d8d4b0fb14cee2d5851d0dce11249948cef0fce21448948fe9103a20d41198974a6531a240ed83730c794b464468823107643543f6897f150217fa6a5cd4b24d7215c4298fe910ba415e2578c169a97009436a8050954b06ec30346d599de10763448bb480a300940fe841d00a221844648897114a21d41fe86d5154a49f456287b90dfe0edc0f3884a876f45b41db4aa590ea22944648687088a49742238887001a212c3fe933f1a96206236ac051119221d4430841d10660a0c36a84470ffa345c377894d228d1b5620e80511066229444b88c9004a07f422286d50dcf4cec58f46d590ea218414183fd154a0eda028c05103ce1f243e581fd004a1074028905725a24ca45ee86e7108a231c4098e7b0e261c4491a894d0da91b9e5ee86e70bae177c91a86fd24d51b9e14286e6a653111499452d1a5a249ec8928fef20c6177c7735125a4f6431c5628ee70f72168469d9334a0af07f4343844524ba36c4223800d267e415c528d25d001a4cfc5ee8a511be321bc4328867106e1fa443191251009294692e800d267e2f2c6a086ff220e29441fe933d1be2211299fc10704a607ac0af815b03a204ca99ecbcb266a350615a82850e2a1eac3dc82e71c8619c40df85a11a8129464488b1714a14ce668b87f880a310743e487cb0fa21f143e7908100a24ce2373cac522921edc23886e6a673111c3e0527b918a231c863927aa5a3224444a889324fe49ee2d28ee69f171f8c3fd87f91f161f828fbc5e5252d2c7e2d5851d0a3e419c66c4aa59a2e1bbc3a385070fb529467f6927a93bf4bcc11b87e28e1b20d472387e68d4f033c025823714a245b220ec7df083a22448a791f7113d107620e89df0d4e214442b912910a6213c42f84af15491a9e0fe870d13be1a3c92e86a714ce4b42353c1fd0e1a277c347925d26721a9a4efc70d083a00940fe8db1163e215c42984af13be257c9154b1f83fa009420e870d1b621f3c3ea8479163e219c9439148963f0ff423c8b1e9b6316ac28e851f20ce04240808f20998b11e43858cc5131620f43d591c70dfe16ac58d8d3b1015331623c870b1b62262a386c41d03fa3314677870d0d1e386420e8cc50d4e315662a87d48e1b1074662870d0049331642b912910a6451425787ab0e7e48aa386c7cf0faa11e48a287a5129a))) (q (ReplayFast.packedGroup 6 0x40447e79215a22e211239dc86d1166210c3fa8fb50e75483e433889b107a1fbc11b8b72a023152c96b4fc7911221943f6916d10753ca645c8fef114621cc3fd8fcd0e762122729cc6f004a00243348b2f18f704fc56f408f801200944b3867f18de3ca42348467005e31ec0088ebb011e10cc00f843b1ca53ca601289670cfa19fc9728fb918de431c6dd932f1ce63ca47e385a310e13ca69978e731f8e21bc43588670a960ff490a4c7b827e19a404b82a68d4331ec9978bdd1e522cca09fc3a30b9d002601289670cfa19fc63781fd11fa196c09f86a103ce10f437080091b7749ac42d400984aa48a48638fb916661ee453e80091a8231b444f4d41a45211246a0854b241d35068b982bc801322444478d412022067c08180091b7548a646392099fde232c7e68c168d4304fc4b380250cb623f40fe86a10dc3042428f46a1827e259c01288fd08e219f433f8c6f03fa3ee435081e7218e1b8442c885710be21742d187630876213a370d0c716661ee457387dd0dc222f44628dff08762202370cb330f7229f437f8ae72452482443686e110e1482659987bd0eb21ee453e86ff24121f02914c8b3116e1b866ff86e0a413033c27383e30dc210ec43f46e1833e044c323843b001a3c2c081815a8d4311c433e867f03ce31ec86386a10dc21f448a0cb330f721cfc37f8f2310d64c6c4204f2385c231fa370c88d111221943f68893095e38cc74446a1917221cc3fd8fcd1c662b1209fc967004a196c47e867d0cfe31bc0fe8f23027e10f42248b89225633bc42d934b0d4104fe7918967004a196c47e867d0cfe31bc0fe851f020a33bc42d8857109a207442f87e71006033c0e185530dc204fa791c471004a259c33e8c6f1f723c8c21e84491606350497e911b913e2854749889c9e4700944b3867d0cfe4b947dc847118de446c21d90c72282215c791885ea283431c7398fb922ee45044148c3b0ec620828bbc86b10e23bec431514185062b143dc86f31a2e1f0288dd30b265e431c7dc906d8f963f1e15a8ac51e5347fc5bf4e7390e60ad47f84b89820a147a4b3cc6f004a07f43c28b89023a4974325824b134e12242458e731a691e1623f920714c6198c0c989670f0a0a9a5c4c0251712269a76ac7b90d7e00625c4c02503fa12242458b891ce718444a34b89804a31bc0fe8b8909ba3b5421e8e7320d93b5669e8d349a83224493f888f1d6a48a25c4c025091211c463781fd1a82299c7af8d490cca16847dc90111daa10ec50491771a16431c5c48671166644dc3b1885697132e243db4d0b9a16231a76acfb91f8e3b548a0920922364aa45e5854b1e51482643692c71021450642c885f0a964b2a88dd01117ba431c95b83fd147e2cca6a0c47118de00940fe8d411ce64bd48364fd7918220c43fd888509be205a739c8fd04c206340c884891312095c906920902ad35067dc8c6f25ce4b946a0843b218e39cc42b8f2390ba213c77dc5a30ec539ce63790c725ce2f7459987b90f6e1efc35f8a7d0ef21a8c7f9877f066e41ac219846f008e0e0470b8c4c9a8331ec9978bdd25fa2dfa637c02503fa19ec9608a1318de3944238847f1d6610ec1be8e1b180e4c321bec67b1ca211fc75984490cf639442d6866511fa4b0423f8eb3031618d42fa863d031e284c325825d06fa330e739815898df009433d8c6f08fe298c3318785027131be012867b03fa31bc21d8eb3134d2d7633d8b5c98df009433d81fd1a82192c1168e1b2582330c238848b027219941408cef10a2214c637881c9a83009433d81fd1a82330c2248eb38912122c47e81390cca062c7064d41804a284c960867b03fa350421d864b134e0974244848b11fa075c09c8e0d8c7a0f2c1fa4d41804a284c0fe8c7b17ba4b0433d8cc319de252e509894b265d330e33d89a69297284c24588fd0272075c332863507960a040c785d70c0e06e40ab822d1296209441487e3103e206c1fe84af0e7531ee42b88531fd221343f38f2310692dfe88d882496bb49e42de89468443206c4208c7b0fc901465ae8888804b014421c8221004a091c028825704a208b421d89bf991a3bcc677884f106a200c08c855512a50096110864700491c5e5408c1c886f262c6d28cc2816310dc446402584424abc129824300a210ec38b8025016223249a590d281634abc028843b0e2e00941108253048602c477d40258442090c028914100491c5e028802503fa10ec11092af04a6090c6d887171192221c869855510311c5e0fe8025255e08841218e0d00a210ec6d889bf04a6095411687171df526fe4268fd7109d1c5e38b886b267a1bfc6a04717886e11e44df42ef85de20ca1abceb318aa214444688650fda224c84082b5019e1c5a110c051004a07f421d864b087a00341108b7f0d120d5c92888c9119e221c2a881e726912d4628e8b5106354d269a490d2a4a307f43258b7f0d120d5c863822124a2216c8a788c7118a2ac43d2894d11c6079c422525186ae4d328a0d2511aea28948a0534d80a200940fe8b7f0442079c3258689087a10ec0069349016302c49a5d34b0aaa154440b534b910a154c403534983d6041c0af815b039e04ca898c877112a224c41d83e30aa244c25bfc22100a200940fe864b087a10ec006868f1b622dfc430887520662b143dc86ff03ce232499f908790962c6c40c4b7f83fa) (q (ReplayFast.packedGroup 6 0x96c5a04eed8bb2224a75dc44b1c3315fc70c494b8f9200243e78ebb094e07ec677894b1a7a2c4a774c839194e210a589c875162622924a5c1fb1d9a33bc33d8e1b17ba15f41be894b0cce2f4c14087b90f7e1e4435183fd241d3b3682e88ba9d930a0c68b89e70fc12d762b98b5c9a7b19ec2be8d3c9d771f2425387cf1d660ff43c887770f72337c4354eb38c9a453476b8866920b0ff43bb890515ed3a562be86349d27036c1884dd78bbe30424d7cdd7135d02460488b6a96e315345b84e7386a2428a476c55311d9323e3048c8e8d031a047ce8b271ea91e4e34287928667282419946d98a9a1b625d5c8f917551a3634693109ca70ff47ae4c77847a31da4a9c01123ad178611f8952897b12f42f04e1388fe3aca5cbc68d172d381e5ec920c9a5708ec829466188fa34aa048c6610121348e0fd8d2289eb13d47764dd7a4ea0dea4b6c01512d9105e20b91609b9f100c8314d7f800a3e5208bc507022d356e0028f2c9aa311cc7644d4184be35420b5c01102d5323e29390c685570aac71f42fb85f6373a4efc2dd13bd31be1e9902298b7105c7094c4d84ea446205ac0b5223d305618b8dd697b3064c703477788f2356c55344b18b66147a066c4b1019a138a0fec4af11cd00962d59004801300940048c6f17b207f43bb81eb1e3a10ec0f38d750cb631346fb46c18a9604da0fec1fd004a31bc0048bd90eee3c6c21d8b57087a4b941138c1510b6214442b884d0fce213c2ef850307c6033c3b186c10b4211c423384690cd2409c02d4c15804a31bc0048bd90eee10f478d92e1182a31bc01280091e3607f45ec8777087610f41138b5725ca177c6168c5b10d620a43f98283158a1a5468b4c5b8a06177c3b185a10d2e313671f83971eea122c8764c2da26e21f4431882119ce1faa60acc6f004a002478d81fd17b21ddc21d843d044e2d5c9728bdd25d6177c2a592da97b33c6c33e847f240e298c3318b2511ca025c04e846b0a0211141ca83f6960721fc75a92dc8eef31bc01280090eee07f45ab8b030fb2446c5ec888f1f6a30b443f4bd99d6a3a4a5abc5b30a3a4c9c28f47778892009400487771e3631bc3ee81e71736216c42b88531fd221343f388350bbe12bc5ab8f2497372f745ac900f1122227c7e788450f720ff439f911696b3177c59987b90dfe3f1c3e885df2281259e39f8f228eef00940048c6f03fa1ddc103c4491e36089c1038967128a324c2ef82b51f0622d2103c85110ae214c7f4884d0fce2074257823d132e3aac39c84710df2081c66349678b66147418f8f1b0d2e4cbc5998bdd0f724cdc5bf4777889200940048f1b18de1f6411392e50f92177c281906d265d089e739885e804f16cc8df851e8013009c21e822703ce0022375c8bd0d4322d446388c51df622022e3c2b5138900266378967004a19fc33e80270892431c0048ff90b8e216c350886e8b8f009c012844912ce19f46378ff90cfe431c00492090b8e1a8442b885310ba3f0c42746a1991e0af22e3c86b10ce3c6462b42bd856a2b1462d9050844f089c3ec42299f721d6a113c027089208a40fe802518de259c33f867d044e00242e3810726960af22e3c46720ce1482114c02518de259c33f867d004e3504113c02512ce19f46dd8c6f12ce009433f90c716661ee4379822710de20b442282831d29089e4b38c6f004a19fc8638b330f6e1c245ee8009044e219c4128c8f20a1089e4b380250cfe19f40138c6f218e2ccc3dc9209044e0ff411485070f2108a62248f16844f4304047c44910ed009e004802512ce19f433f8c6f093e009c23484671d9a0e0402d80471d76015c00880970cd2079c2d081f1044e08a434b843b02fa3f9c0de81bf218e023c42d85c710bd023e73990c7011e171c45a886f25be20b22e3c5c70ce21ee43db86bf0ef22f6462645c7a07644dc5ec85510eed023e3fb87f92196480a02dcee90865009e01289670cfa31bc01381e700b6214442b885310be21742038e8880b700944b3867d0cfe016c43382b516fd016e6378967004a19fc33e932f218e009c047800903fa1a8437581f319de092c2348467089607c47e5851d24ce23742e380830736016c7f3812304560ac480787bf0d463fcc2838871105e335445b46eba18e0ff4922903b1802456a350c3fd0fee1fcc3fc84af0a0e3042013c02512ce19f46378e53011e002401289670cfa19fc6378bdd201e1ee43df873f0d46067c350886711361fbc5bf920f1eae0a04405810704a6009a350cc6f004a259c33e867f17ba403c3dc873f033e1bfc7e387bf0d46023c00481fd07fa1a843758b591afe1fda375c67d0cfe20dc42087e51eae12bc40086eb22092d668b6804b18fe21aa375c10704a6009c32e8b9b1a91009e108802708d11a865ee900f0f721bfc7e383fd0f7e1a8c39f90c71fe61bac3508d7f0a0e1cee2ff88468dd720a43f1881b009631fa0cfcfef11461fec7e68c14811f002404786eb011e079c01289670cfa023c7dc80090cfe31bc0fe90c71ca62ccc39d87b90f6e005437f91cf1f8e06440c69247033e21b442187f522da22720cfcb330f7229f4794889f2302067c1298b589e531cfc1fe90109ca7215c4298fe910be1f9c41a885d095e2d5c744473b98de00944b3867f218e19f45ee8b330f721efc37f873f0d46394c1408f291f8e483c1fe873b2023) (ReplayFast.packedGroup 6 0x2c0c4b3886b1082203c79f92c292cf081400487cf1826129c85e89670f713a4e40288ed106d2c0e10280090f9e304c7498b1316063aee1298009099e034408381eb0266055c0f0818d1a752c0e10280090f9e304c7498b13094e3a545ac91730aa22c0a5acc44916b13a5685e92470f6d3a4e1fe8bdd094e20a440f881b138a2af441084490fc52c4e58980089d07094c2bf864a9b771fd44218d4b94e629ec8b64c7595262a1a609c009094e304c960882523fe479a609cb7d03ce2c4e2538c1308922f7458988a511764b344434b1396263aca609cc13114a21d44258dc70ff9304e9988eb307fa277441b91c91dad2df6414883308f24bea3bad24111491a567218faf0ca1081600482050eea1a543e44af388fe19f42d986628d2b131426384a70d2a24145798891113e008c4648287088a2df44638d251826194c5c385a10b5223148bd88bd20ce15dc28e4c138f561e9439f894d18ea43c4023824496fb008c44f88910d16129c22381d30fee29bc422824713e20b2c7dc84f506212bce48285030a0e1f3c2228af318262df2647c68b1769304e3458bb51a492df6281863f1b762272579c1fb088e2df44f885730dce2bca5bec00d03f6230c44e887f0fea0a1c8d4873d1302304c5be88108d2b129c647847f0cfa298c33182811a961a54437913d0f721bcc68b8e41888e1fda34ac63f0a0e111422386951c8216cc4658ac111053906281863f1b772304560887e9a972d747288fb8991f1f6425387cf03f6140c2838445191e44f43dc873f1a9622948d488869a9732dc89e4c8f9a9615cc373903b1142323c4414d4ba19a227443f8c8f8ce631ee4af91a88eeb1f643ba87c8963b177c653477580120814253877508fe19f4331866703262c745088f1b1426320463d4b1d8cfa11fc3338281163a352c2228447191e1a5643388a30fde177c68b86950ce9352e4328889112a0ad42ef86790f721efc37f8a7d0d4633844048c2910ee329e2a886b09853112470c8fc6963b19f423f86630b422d742d687cf088a2c744338879113a4a1c15a854d0cf224a43dc4b1d87fa1e5c3ad87430f6e46a443192810ce92c4e1fe87970eb61d0c3db91a916391dd600482050fbe131c26284a716261f3c3ba8ca7185234942bb857f191e2272653c68b088e349412b84f1088a003401181cf0622274c0ae4c8f87fa2bdc6eb8fbc985341dc3a387a513f639e23bac28703f62c4c3e784470eea323c1fe87970e8646a461485730af621fa614c4451851323e3f7889d13e220f45db8bd098530ff43cb875b15ee1d0c3db833d245e4d148f64775850e30a42be857b0eea1fbc40592a710f130a6284828703f630a43f7844510f20034346931298531a2c65384450f992df62be868d84ae1a32589c7cf0fa20ff40fd8b130f2e1d1c3ad87430f4a1edc8d492230046168458e8f5d13fb1a1c2bd83f313f92c7666f88628f2b21b468b87f486fb074474a4205801208143ec837d120a1f24281837d163a129c3ca88a3114a177c54a910e8f2b18fc1be85030a0e2c743ca8bcf099e129c5be8449183e323c61488b8983f18fc60f88ce991f11e44ca8d4a96fb2df445d88b7084a07cc0f88cd117c52df63ef847920ad1e562538889111a22542ef866f0f721edc39f87a70f2a440a58ec1fb163a15ec5be4b1d9426129c0fd8b1d0ae62df64a58cee963b230c7d9922f050e2de432a4af3919a0a1c8cc494b8d12095c0ed8ba709a6031c5be437d8f92133c2838503094e07ec1be8bcf19de252c759889d114222942bb85b3096203c42cc494b83f60df431f894b094e101c89e437d8a0e140c31f81fb15e62d7433d8fb92142386c2be837c95e707ec4a58cef0afa2bcc2248b1d0dce471c4668d99116d2c76461929f11652bce0fd8e411d99252e42888651112223499782b50892271443b490594223c6c7dc47778c762c7431a42058fb200244a587d1040a2bcc3bb89051e3636ea482c85f10ae177c1fe91291d051dde57983fd099e08142538e930eee241478d87910f72129c8c7477787fa07ec3bb867f0eb61cf463a8047191e0b6c75d92929d272bcc2678205094e031c06280bb191e09644828a111e36098433f8c8106220c340c68bd918f5241625384491209323e1fe87771e3619fc3ad873d1d26067c6478c109d27091c75d812e8eef0ff474987771bae22e2749d27d21752bce10284a710a2225444685df0cde1ee43db90c10f4e21dc57987959d26134c224879495e722542ef866f0f722b9c5088261111e16845794e93912e0a1c73c906f0b4236aa3cac4a7112a177c33787b70f4e031c05d8e9314223c6c130867f111e224c2d0854b0f2a06fc5b04e93911a21440fd8897050e4d1c32a8e7920de11c42d08dad0d2d2a3e88c846c8f2b0c44187822d04ae0a043ca8808840b284c1028fe910a244a4605420583f62a3c1024905920a40a44434a8f84b21a2467781db0afa2e9c26980c71d2508160fd8a130d12129c7ce8205113622948a6910f193e33bc3d283db03b615f44a68a8f0c7508161fe8ff311760a1c1024ff387fa1ddc3a3872f21dd1dde1fe87769f871d945e84f9d8d1222249688f959c3633ba4a5c94b0f913e0e4f3898f1635252e004894b0f9e129c3e883fd1ebb300489e45d98bb23bea644ca6f19123562794c90d026d3c8e11e87e49e2f)))) (q (q (ReplayFast.packedGroup 6 0x2724066804c82ef03442a589fd02ee175c3e783fd24fa3f4c2b99033173230a42d588d5065a07bc4258449157a1ff20bbc5d716ba431c2d98dab0b2e1664833816f02ee24026d5c5b30aea147469bc31f11ed27f64fe87d499f70974325406b8e721b140354cdd9c26380a4fec9fd0f722972662c4af1e4932562d08f36985315cc66e49fda66e1f3a355d27911f1152e2a587d685c71ee43c4875505c6139234ecae70e661a743558513050233ea171c67705c618622a5c9fd0fa21f3c3ee87d90a96265c79487349827198c839866497370e5c0f14b7d872e167a5accebf0a6927f606889fd163b19ec7018489091623e464a49fd8f8a1f7c3e789fd0fa929461ca91d1246d27f63e5847919362b42299c88911222194447883b24fe21dc15b854d25050f26444888d10ca225c41d89f50eca2b42071c009098e13140f3896704a21a2c25383c9004614cc448889f117a232442288c707fa16a487887b90f6e1cfc3d38a730ca61fdc14080e3062606b4186453392ce14cc3bad1fd113914ce3968fa307fa14ca396d0e7109514ce9478c028793002426384c503ce094434584a70a66224444f802307fa13d47dc83c88a67079c3e785330fa113d60e985f509ea0c4c49c91cd170114ce0048445094e14cc281887f108646a44af8bd08a670ff46018843107210962a6897a876f1f2400484c5094e1f142128533076e21bc46482b51dae3b6433984710b421efc351872d118e49ec6d6917b071e1ad4083881303ce39ec422472d8a660edc4378009094e232476c85a1098e131401186870ae61dd44fe84470b062942299c67d06f50ede0f385330a0e1dd400484a7227a1ee437f872d0fa2129c89e87b90e7e1bfc283863f23522c745be8b5910ea0edc4254b59894e44f43db8b590f952df62ba85771e152d663d3898b1c8611c42d08dad2562147a58ec88310e223342ba91248eeb1a1c2b98447088a36c452888cc8a67002426284a70a6644f43dc87b70e7e29f43d384450eea2d648d48867114a228c1428e43170e168458e88a096b322144438863050a390c5c385a111062c769598ad7a0ce45ea3bac889112a2c7443b472d888e3f1a299c6870ae6111c92e84451b622944006933f0ee910963ec87c5084a19f423f86671a92245c00484c7151d109600484c5098e129c2128867114a22740118ed919be47f42d085a70f721a1c45086ff0bea0df40f3880b163620f2212d28f084a0ff400484a70a66079c3964905a19e21b2396ce951806212c0ce88428a67109400484c5098e129c0f38bdd07fa19cc60187b9106e008c425873f1db246a42d089fd1071109600484a710ca222444782b5084a4b0423f867d0cc6225478e85a10bbe283c56b872d0f720cf440486ff185221da212c009098e13140118865094e225c69b8fa31db21a1c2fa85a106fa27f40f392f6840f041c0f581c582be056c0d5813281a3081400484a701a2081c48281c5084a22d444888c90a6628564b589f28a671edc0f390f0884b034410281c5040e241431f8009094e140c2838425114a230c466853324fa307c33787b90e7e079c4258a73160514ce1288532884b08140688207038a28540f3934300122f3c48284cf0a0e129c91684251146453445085df1dea16846d5917b247223542cc838f01e21ad2212c7cf0012129c9a0884117a21ee439f91a910fa11242124a15840a034410381c50a062d640f38a1496b33a0442c4a15840a034410381c50a0618fc00484a71d02227442188b30572071c4e287b910fe1cfc2248a730fe914ce2d580250ae614742698db1064e031c49c8dfa88533a2c39e41c5840e241431f8009103a20944118829038a20cc23c8a3f19262972103c009094e081c448889f105a0ff40f383c9980243c2103c20703ce259c3ef87d100120f2425387cf07fa375c92943c98f92079c0048a1509a60f5c1e487cf0d12259c2538e810852226c452883d113a2f4429987b70c661e9c2d08e628853259c00487cf094e0ff421487cf07fa1f54589c797130627ca50ac7cf0d12259c1288009094e031c05d81e7061a0a0450a88a5229a20f47e18654942b002425383fd142a10a6425842913ba2c0e22487fc942b0ff43ea8479148219524b3ca1123de3d7a385c76d1e290dfe5788650840f0024253881d104a208c1fe81c51bae20c20e2ccef0afa252a068c7d90f920dfc28385030c7e002425382050e16081c0e2896701a2009c89987b903ce3aec99a4967913a230486688b3138a21fc0f38b58838b00245e784a70f9e28540f381c510d64d0443a41c58a0e2f740e288b71176337c91a87b6838b07143ef420790462df492c882f01a2081c5ab470b8012129c4b392c10f9e079c3854a159d662292385ca1510d61c2c43a4a158a0628542b98507160634ec5898841258a203a589c573198a1f7a581c5a10b563b644664a15918621b445984791dad259e4118b7d16ba49621bfc7d90f9208143e7896706fe079c412437fa51a304c0048a1503ce133c591824b03e20ff42538829103e0ad48f389c50f721ef4410873f0eb211242bf8c7f08421f8c0238337019e08ac272811303e60f6c733800725ca0c7c1bf81450a4128560f3883092cf08143e78c130012129c5898967104a219c451883d217a1ee437f8b1b10163aec50a8b9b089245ca4b3c009094e) (q (ReplayFast.packedGroup 6 0x8b45c484a71daa42f25c4c2670d1e0094296843b0a5e2d0412981ef087a35d475f8bad03ee35d42bb8b2100b611bc0438017075e0eac28e4b219a62016400e80c316a51a861258b408bb311bc76584688a5f399c7dc8f5f1642431c35042678a5a00945c48fb90876431c37581ef1d3e14bc75d8ecd14123a5472b8267102e1764403452f804a10ec86386eb087a14bc2538c950f722b9c70542679196220c40a8c2504ce3672375cfb90dd5382e3a68eb5026d271e45b9263184a13923a6c86d1166230445f87f510fe033c1f18e0a8a5f009421d843d03ee35d423884890a5e23e419b874c8a5f3a7c7dc90c71bc2409c3508eb50a5e271c8085027a2ee21ca808d01120470adc60d5011916e498c61284e69bc3431c45e886d1182210c43f82b70aa21dba3a6c43d08760034835843300b20074061827f03ea07a45b2874d02663782802c46707b212241fd46598cb222527f9cac310253ef645b88cb11061fe472288149837306c52f476f917a22fc3b78a5e9f5f21bc40f8805130e21c27aec22f046a1ffa74fcfb9108e210c42288411092176441c4e9590e645dc4364c3b987620c2736c22f043938ee42188470b462122705c4e513aa239a64ace9523123a54473918c9757206c4238845187a239a5c4c02503ee07d40f781e90a5a325421e843b00862eac26580eb11ee3fec705861109162e22705c4a706ee11c447e846115f60ac474a8e0b0f7a4d2c3ac88b5118e2a1c4404bab887635d42448bab1906190c6248fcb065a11bc18a906a9c173a543dc87bd0de629f43ac90371cda382c71d8e71950e455c4404e6d903620dc76182029c77231c41888171a56232a705c86f100a21c408c8ad49b37211c41b88491b3620021bbc3770cd20e2c47c4c95804a07dc0f781e90aee10f421d804311ee160c6ba84cb01d61a443088b89852e382a348c51d0cd20c8c47c4583891623f43088b888a5b07a429686910b06399a541c1ef10751a46348852d150623da589c1af02b92a0e32691d51c1e16845ac8e3f094e07bc5414a9983260aba541ce631ce21e9251dc3ad06691a463ef85838b0617b69098c128b0707d40fb8007072e160c472865b1a85160e6d691eb155d14b60f785830d1e14b444888651046225444b883b0bbe0a2415b822f02ee19c47df8bb71e2e1fb2296c7d50bda160c347802503ee07d40f78691087a097421d864b0a92011423c852d105a207c3ff88311036277c51d452d88f214b473692f3139a38ec51dc5df023205dc15b800710c6410c1f18c94939b3a7c40246918bda160c34780251e2e2d04116843b08f207bc651881f1062324c40d88210fc60adc1f180cf0ce2275427345ed8b061a3c01281ef03ee07d41c38875000e232445d88cf072e49f42f58471094a021c2378691094e17b48bd90bd08923c5c2d087bb269620645658a708bdb21d43fe843b019e273444345eb95323ef42364583870e16cc47c85ed0cd110962f590b8883f0c4c1648dc8804b00943e8437f83ee1c946244177950619c2068c503084900960128177083e284c0688b13112222f446288c9229e169c1bf42158d1215ec08e41a58d120472068c177083e1824509858301a22c4c44888b5229e21141fe8d6b0dfa1cf43a987b718fe0f1452e8b8f038e08540d28a3a96271f3c3ea841f004a05dc50987df0fae140c1fe8b129d671a242be899a81a307bc0684dab9cce475445e88c71192453c5e7c5a91607291c3548e62883f00945818bcf23aa399c20f87de979f1f543e7817701a219fc74d826111fa0634581867f1d3611c45e7825701220ac47594bcf8cfe3a6c238829106160c4c15880cb095e2acc7ae4b03804a05dc78d89a98fbe14ae91687d8804b05dc0128e810a5514de7df8ad4883f11e4523872f129a1076257918e83fb0e54236402582ee14ac4f88a1101a2009420e89a9112222344118893101220ec7df81fd046212bc3dc8c170dfe29f420f8536935327c41fe89a9116a20a445b880f1e7e210467f82310dfa1db410f8caf009615543f9844910f926a63ec89f113522c0c5e7844908f20ff450a8a3f0e7a12bc0fe9114979f11e41fe8a15147e1cf42578a4323d9107620e8176960727c46d549a987fa23247e988cd1096141c3cb8743160500962b98025185216ac4d48d37163d26a6344857303b64ca4623863c8a571f3c29587d5218e12bc4d4452b8f9e1f643ea80d103ea3ebc06881f70a5616845e780068a5712bc23c8ec71cbe14ac77a4fbd810e353a7d7c17714221f7a5e7c397155e2f3c2cb4f5f9ebe23027d1c90f1f3b40940034f5f917a22cc461887f1c5622fa7aec4af1d293ca686386709e3b155c4404eb3895e3aca766c8b5259222e275dc8bd118220442a990169d67291c397894d1d2b431c33b4e8b87fa26c2738c94d2179399e7d188909c1f0e5c54c904321ee42bc7574dd7802600442e8417781a207a40bb4933802204244994dab87fa212c423884508f228fc0fe4d9b83862d821c3c5b5071e43dc8bd8a99215e0e1c237808d1c1d2c0e5398b0321b12af62d98e7113fb148c0f2851e82ef05dc3e845ed91fa05bc85c90b10bd7118c13f454b8aa2366a0bbc7d90faa1f2c3e780d10a9627f40bb85d70bd617b455e8f03192616ac61488d511ed2af6257847915a235843d587a50f5e1cfc4a6875918fe) (ReplayFast.packedGroup 6 0x1efc3d386a3228a11e4525416b804a099c00484cb099205ac05842d784ce009416b835705ae1b9c1338009094e02c40128b89087610f49728a0716fa44cc67787b910a220743f3884f1006090434e42d7804a099c00484cb099202c40b582d704ce413c012843d198e3bcc815847923b105ae33d8e5111fa117c0b580228dcf00941338009099602c45ae86e706af10f446b8c5506ae21943f6823d10451b9e2b986e7185216ac0f9831f23bd099e133843b004938a63b290629b2b45fc4474d3188f23cea66ec3971ff617d46ca4caf8c7a18cc0d781dc874b0e9443f4a05916a203c2aa8cae84cf07a413343a591024a044038e571071099e0588b1d19ba0e9429681ef0faa273413388911a622192133ccdd01622814437883710c620144388e290aaa15cc80a8266940b1e6415b8a05105a1ffc4108f03105e04642aa867114fe295a502c9ef0fee1fac3f08a050ff134c64498809107621dc4118a058aaa34aa4e6c8c910ea206444385551a610e9666e80b10a5a1f3c01288e720da07bc3ea83a51c522f2c50284a7139938a643187e9100a21b426f881e939b2f2c74989cd105a208447b8e290b42474a4e6c9ef051227343fb8ca50fd528163e5847920de27243dc87b715ce1e9c568882d10564964502850ea0df11e440d82ef05122a7a836c67b0bd93376012843b03d23372831c6550ca648c42d38fb2a0bb41ac237505793921ee43db87bd15ce1e9c3ac8f6711664a8443e4f6788f2398c27085a107b63d9c0114cdd99ba02c27c5c843108220e45f58e289e773edc79d8e2b10d933763e780250afa10f466e87d50fbe3e2c3e55011822207127c5c7c113de1f12749c7f513de20aa66ec67b19b91bb63768a569c5719445688fb70b4e20aa705c7eb0ff23d143fa4b898cf6386a590d1bb231219ca56bc7ed112e208c1448bb684cf02c4012826711cf30a42d590671ada46447fd846e8f331f944f7881a84cf099c25380b116ba00946ba8ebf175a07dc590843300b607d4003846f062a021c2e6851c85df212c568881a84cf239c3ed41a3968215f421e800d185216ac8338d6d03ea165c09981238c520572058c1a3024602c429682670012129c17787b90f7e2b9c37f86a31ebe382c2ef8eb50d823b32058c1a3024600941338009094e0bbc3dc86ff1ebe10ec13381a30a5a0024253812305de1efc3518e0b0f3208b42ef87b90dfe3c2c76580250f762b2c5c48a7d099210ac323837b01622b3c2d08ad721a640dc70a8e2b24d12b5e0f58ad71f152b3e939861307c62b3c45d4e0b916a21bc89388131eae1fda3ccc52d004a099c09181a30012129c17787b90dfe1eec5658b8903d63c2c76587bd0eb229f42ef8e0b008a3a4c2158f8b21a640dc70a92691c561e627c5c7a91bed3a4e321837a9c173b2c325868f004e271c81b8e9307c613946ce80cf0fc12e268958b7d198e2e2421d934b0bbe382a7afd26d10bd3b3643688431636204275ac84d1006216472b88348347009421d81a297b7215c43587f310522d2e1418d1685df43cc177478d96e61f8a177cb3121be19da0d1c1a3004a099c00484a7024610f400682ef23aa1a3c85e87b90f6e2b9c3d390ab17b61e34129864b16963a8e92588c89697152409b478d97b64b9c7af85571d990bbe3479027168208b417790bd0f721edc3df86f30f4e1a8c8a28b4f128644a20d1c7d504ce002425381230a5a2d2c5ed81a310be231c59885031d6a4a420d1cea3034621bc878878d1101068e75a81370ebe253459881a310993a8e3fb8eb51f152f6e45e919d118240443fa4b4b801a15dc751902717b6436c5a587bd0eb2271a829c8650fda08dc41d50278aee094c1034b4ba1b61eec56590c7001a4b9c8138f5f185a08b42a8854b16962b525edc85710d621043f9882925d22f6a525c8650fda20ec4118851019e292a813ced521b530b6616884e938f271c438501190da21fc87a878d819e0f8c3c64f8ba4064b643fa4f5f971221ba766cecd109a218c5ee83629d9b068c61682b506c53a8e2bb8b568a5b10f401241b3916622e443e8dff116d068e2ef884f07c632fc1714123804a10f409181a304ce079c5be8cc7209e3bcc84d8cef2435048e0d1868f004a099c00484cb0992092c350843b004614bc091842d0365068e012843b034614b401282670012129c21e81e716fa331c11390c71d96463c3dd8acb1c1733bc4278d9d1005068e012843b049614b401282670012132c26484a7087a10b40068e0b0a9215dc0f381a29c17008c0918ea30455068e86386eb231e1ef43ac8fb925ca089c81381a3138d331e677885696fb33bc426452d804a10ec1338009094e00942968b7d03ce10f4972822719de215c426884f100639143f34b7d804a099c00482d789961324125842d23ca06ce11581f103e60b5c0d981bb16fa001a5c4d1270fee20b4673885a8a5b002426481e70b662d5c8bd804503e2117c2918901031e331a133c0250a5a099c347843d087607bc5c481e91c153b2e9a588c7102615744404e71959a41c423c8e709c17431c12e864b0a923b2c705889110ca224c404883b1a56208a765c86b10823cfc5e58e9f856e05da705ce0b10de21cc43a88631c5621c2705d0c71a6240fc4f78f8a9a63233441988c9103234ac4254b898a5a099c012843b0a5e07bc21e868f1682))) (q (q (ReplayFast.packedGroup 6 0x284c759843d048a0a7c969895b0a92071429b8431229e48c423c9192886310c426088c521e21d9457a44c188623e2c70587cd1e8a217409e8814886345ac42c429f816204fc0128689087a068c00484cb0992091c2184245816204fc3448eb3034627c42b98e810c9608b44df413f808a00940d18009099602c4122852f0cfe09844b38c81087a2fa409f88fd17b20634189825725a504fe333829f027e2a3a122c1a3008a009400484a70162284412286eb21b61ee43dd843d0de62b2c00690270982431c448888d112e44c442844c19b6240fc7d8897310ae1fcc179c2871cf909160588a11008a00940d180090996132482f842d048a008a022c025087602c401281a30012132c26484c1008a3acc21e92d303d6256c215802303da001c1cb87a921ee0eb417941c59192218440c884b1186221c09e87fc808b02c478d84c1034601140f581c486c732643dc41c583da0712022c4c101623c6c02281a30012129c1b1876f905a20cc777882a86c74754733836308f21e047518aa722e10d8e46488cf110e43441b144c1834602c4012876f1d6613042b98b1e8edf009405881a30012129c78d80450ede297c21e81ed03d60944264842b000e0e5c3d4917b0646146c49c821118b6030252fd09b201244ac6778cc7224211e46b1884e8edf02c478d81a30012129c01282570aee10f400690271ff6073c0ae8113036206e42cc85a10ede297c5508287104620a464991a69543216c42f91290bbe3bd252fc6530f031e944a691208edf2324419884b0ffa49f486883f5846605da022c0b11e3600940d1800909961324123804507ea1a2421e84318046107e0e982cb167d0fd60f981f1038b001c1cb8e0f16b22b7c00980110ba901160588247004a068c00484cb099207cc0f881c5008a008c00382cb072e1ea421883f4838b071401281f10162079c12381a30012312421690671ff60b2c1fac22b036206e42cf41c5804a02c40d18009085a09147fd41a3804a10ec0f481ef004a02c40d183f5038a107c25386eb0d1210f43b784c91faa07d40988ffb058e074c3c081bd0eee0b1c13988e78c920c2a3c0c2c70bae06d43c08281202609fa3c0ce290cdd1dbe01280b103de068c1fa81c5083e129c3758689087a13240fa85731d0207dc0038ffb058e074c6248c470c760c8c0da91f1168a1ed2375cecb231e1ee43dd87bd14fa2b2c3ac903720e23ec47388537912214dc44945d19542297a20fc0b1083e0fd401281ef1aea3afc0e281f703ea10f400385d105920b1c84b45d1800e1a242968dc900b2016c219846f069a31348db441f87ea00940f78d751d7e07140d1852f06ae07d40f4810b0a3e01144804357875e17420e2c02508760fd40f78025038a0d5c66e88f686af07dc0fa83570b5e474c00341c587ea07140128e67083e129c26484cb03ea324220fc1c507ea07d420f41c5804a07bc1fa81f511ce0e1c0fb83570996132405881c5004a07bc1fa81f511ce0e1c0fb835709961324058828f004605d4003827f072e11842f54357804a0d5c6ba43f5804a10ec0f78025016210f40d1816b059207dc02c82c707ea0cdc3c043f58162284c0d18ecb02d60ac413085a114223c6c863876f0dd63b3c60d8882834707a40d1426785920716163802283470094058826704ae07bc21d83f51d66068c297857703ea10f4215800d038a041447a8ffb058e3fec5a881cf0646057414780170362021c13f4db19066212c3fe8cd18466080a0d1c02501623acc26584c9094e10ec13387cf03ea068c648d1d5004605d40fb8007072e23ac2cf85a10bae3244464914f1de932468d388c3119e221c62ac5030ec5068e01281f50162095c21d81ef0aee068c21e8387001a0a3c0e28105002e021c7fd82c702ea09fa1fac0250162095c21d826703de35d41fa8c550a5e1a240ed857d25e131560128257087635d41338bb50aee07d421e800d18aa0b1c17c813302b9315601281f51d7e07dc296805900b610cc2378007010e0c5425283af0a3914b600f801d0116078c0bd83a10f690fd601280b104ce07bc12b843b1aea3afc0fa852d07ea003420f857d2021107e0128eaf03de35d45ac904311e90fd601281f50162099c0f78bb508761a240fb8d75070e0d5e25282d7810e3344237426784ae19fc13082911d3610f447e8e0703aa107a0b5c67f01223a6a058c2670012129c058802502d64b041ab83f505ad2df65408bd285af10f416b4b5d90ae476c43542d785ae2f4c3dc86ff16ba4354829923a96bb2f4c3dc86ff0dce1ef43ac87b70f4e2d74426886b106e1fa4402823919212d763738b5d149711e4525920096bb476c42b4a4b819e4882373c861210e21d2260c573087636c21fac357016205ac960802504ce002426584c9094e15f421e8253087600341038bd309821ee43db8ae70f4e489c1fa90aa89832f4c3df86a3098222343f6889725362142260c00d040e2f4c3db87a721561ee457383f521f2130443588411166140c82b44c197a61ef43ac87b70f4e3d9a1fac8c91186140c950435783ce05aa16bc86f10261fdc8a78241098105ae01282670012132425380b105ae0d5c5ae867b02d610ec3738489091623f470983f5027215f4332818b0c72175c6778eb510b51b9e3338663164a04e404b846d0d3b2c141cd4357887a235c3ea8bd30f6e) (ReplayFast.packedGroup 6 0xb541e19306852722944198ea50ff909160458687088e386c29b4165804a03940f78165038a07a4122417d800a31220b2c02502ca131c26281ef01ca15cc3438447001a409c01181d1033605f4240808705260a040fb804309e2029a149c0e5004a07bc0b28573088e003481384c7098a008c149829f0b42129c34384471c0a192c1168383070e219441d8ad713910e1e5d5838716b620921c3c3870fd229bc40f43879b8e1f021c1c87510960adc824429f83a21a1c2b984ed0c790a4e2d58d6c82cb07bc0728573004a1a1c0b28293088e07a467d429387da15cc34384470396120480d85cd03ae0f2a0e5c501238a11a20b2c02501ca05940f781cb03d20a4a0b8c90f02e205a47ce4293888e09162b9868719f5072e01285730d0e111c006802303a2066c0be8481010e11a20bec1d10ae6173400b837d020a3a740ac41658ae60094343801f003a13041228607090213dc2e6863281cb00940728205076e1f140f3816501c6259c42c885b10be06744304165804a08141db87c504a21a2c00484c7098a129c5088447001a07ac8138ecb20fe05948638edb1bce05f40e581bf1f8a0ac433c87b90e7e29f47fa83fd072244145399215187e1f820e5c1cb114622842d28b608397431c1fe8fc1141e1ee43dd873f159644bc1c8417da0fe431c24f8ecb02620a0414c817d039606fc0de82b10cf21ee43db873f14fa1e9c7fa83fd07222e1c7e041cb8396227c4518ccb1141072e86383fd1f82283c59d87b90b4a1cfc1c8416582ca072c14981ad201a0c4c0708d4e85270c3418580e1035e06a46a7859883970b6c3028bc10615059649c8299071e16d479040e5804a039426284c702ca1a2c14984eb08fa406c01181cb23e10a4e01280e502ca07bc34584a71d360a4c73383a90fbe1dd41fe84470f024c7c5394293804a05943458e9b01ca07bc25383871db607a416384471e26431c34589cd05260a7c7658d8b141e1ee439f8a7d1fea0ff48828ae524290a7e12b90e485270a0464784471e262cfc6c58dcf16aa283a0cbc09b06250596012816509d203920b2c02501ca131426384a704be113414f81ef08263ee48638293004640643ba8197192a1ee43db8ae70e7e1de41c8858b0b1a059437487291f720e0c1dd85111bc10a4e07284a7082607bc14f80250cfa199c1408293088e40b42f587b9192917ae7898ae714fa423c8cc91671bfe21e441c8a6f0fd5104e07284a7053e07bc01284131cce1f7c3ba83fd075242f43dc873f14e6111c3c044138cfa17b21c8c893118a46a4441429f804a104c07284a7038a00340f783871e26431c8c787b90e7e29f414f90271d962b347fa83fd220a48545609156853f463c3db87a71bce3c4c1c8829f0f1e193c8b38b8723310a7e8c787b90f6e29f43d3829e882719f43558666870f07d450985ea81cb00940d184131cce1f7c1c380e51d962eea072c02501ca104c0d18e670fbe0e1c34582570c9615245ddc77507fa3ee480c8bbb162a22f25ddd0c720324a243eb4b9b84ae15dc0ea8105088e2d0a478c97311e21472209c025082611c4072868b176a3b2c0d1838703de273459f863f1a2a431c5a88b9b0f5629f45448ff507fa22425cdcfef0ca22ac46e7889296a347cc41e441381ca104c16482c7121e07d4849846688270094072868b176a0e1c24f81ef08252cfe3e387d9218e3b2c572d27715ca228c46592b511092b966bc87da8827243c0fa846908ce0ca409881e90116021c13e8aa1002e001c2098fe6954300541d18900939b232446788cd2066141c4e64387804a068c1c38ae4951f38fc69c47758eea227a3c0c7f70ff606743fa4387804a03941c389be8ba30cf469f4387870e120480d8d4f02de42c485c84630f690a7e14f8c5687230e442e88f2923123d048c6878115610e4645288c9119e221c43a88cd1542212a072c025034603943ef81ef07522b9480c8a8f03d20e42547d1891e820adc5474ae583ea07dc00383971c7e11f419a8b010f52495c1ad4905920a21ba547c19d10d917463dc87b714fa1e9c62b908d15a2423a072c02501ca406c2388a8f034607bc0f485d10aee041428f85a1218e0e448c48f41231a141c4e686510f031eac3c08a7d107a38c441c49cd914a225c44383fd0aa24a5a2e8cecb218e273484c8ae523123d048c685d124ee3dcc2d2833d1b4e218a572c9cd218e0e44338909d20f21e042d28fb68ba346247a0918d0ba22ac21c8d0c70ce21ee43db8a7d0f4e315c846829f91be423a072c1f5065211a40438467121e0a7c012800707220e2c81283f712e603946b34aa1867a15448114a8f804a26fc240901b1a9e42e452fc1f514270e5c47a49bf9c7e243c69c49738a42064428e429f804a068c0f7808b053e0ea43ef84c117921e04328847108d11e063d587a514fa253462b872da18e1cc2375cef710d90ea63968844853f00940d181ef0116071426086eb05620a7c6f890c70ce21ee43db8a7d0f4e42341d4918a853f15dc122901b020a0a7a375c08b0a6f07dc297c05d019213ec23444c191ee10c600e801f17350ea62388ad103d2423a14fd0750a4109160458468838b111c01241a38cfa11fc5318c131d360a5c47c83a9122e14048be80e5888e039209fc865112e2b944114045977643aa012c0250876011401281a30012129c058813f0d12)) (q (ReplayFast.packedGroup 6 0xe941c1835b03a61a1c0cd854902e605c42d082ff061608b420983f103a214bc089816103790fc67ec85e526450bfe2d0828105fd07461c48fb903a213ac99186ed1fbd0bfe27490e083a323144508ed1117d05c60e9900b07e247c407084f309fa005c0b885328337074c3438b810c7613fc8f8416583a600943438573033647c407085cd170504c607280251c0a047c34381650bae04c40e281ef1faa111c76d81d100460fb41e885f305fe152430e862703ca472c1478fbb061603841168017082614cc0b083a50a5f3ee427483890ef614bc2c64533a16a25b2297cfb90b4e13ae44e88bd07fa4a5a17fc0e5004a059408f8edb03a2008c1e882ff0cc2119a274cfb914fa127c5038fe0893f227443f88bd108644244084413a23a22fa1c4c38910410bfe3438b9705fe192a098c0250d0e27c42b98447001a04c458f860707da13141ba819b07960a3c5b785cc86eb1a1c0ec901b0a020c0c325416581ca009408f868702ca07bc2238edb03ee017406e802306b218b41ba828f11cd0e96444889110ee1b644474389910220e44418987100d0dd600a847d07110d661f686871a4e079480d90250a020d6407091f9002d059601281651c0a1a1c223811d1db607dc1ba805d01ba008c1f6863b0c66076480d85d3071340941c4841286eb3b6c260802307da0eec31941c58afa1a34223800c82cb009434389f10ae6111c006813102ca071431a8bfd03b207d408541c587e20a3c2e085cd0c5e406c07080871b96029a0b2c63b0c6607642df85cd20360a3c0708087014e07dc02141318d0e095c987411f83d2071408f80e5004a38140b281310bae17d40f78fd5074a0dd41c3ca070fad0dd680b8fe10f7219c48c09189093e3b4216ac68705a90a7e5aa8672826304c401284ed0262129c0e2802106b6047c07280251c0a0594343829f0a9205cc0f7903082e705d40b98598853f18ec31981cd02e6174c1d183ad039707dc0fa90a882e716bc19a81f7070d04c60e2811f01ca009470281650d0e0a7c2a4813105620b3c7ea81cb06ea18ac3e38173202e465c297417380420d6c00e802502e61ea400384f7121d072e16782b11ef616841dd8fe109d6072a098c29f0a920714010835b023e03940128e0502ca07dc098863106ea0e1c0f78fd51fc21eac0e584e908e238aa274c17109d1072e4378805103e21c44c3883682631a1c0e5901b02d207340de80f703de04c214fc1c5023e03940128e0502ca1a1c0f78fd5053e0ac40d686350b421f1c1dd852f8fae281c7f08faf09d71ee43d588df1e0619c214fc025053e0fc40f784f702e211a40438017039a13a60de80f702610e1e0fa87a9000d0a7e343863b039a406c0e541c583d2009476d81c5053e07bc0e882d8853f0714158802501ca38140b2811f1db60e1c2a481ef1faa0b6405c84e91ace0a7c238901b088e06340c08df1179616641d28533202e44747a2932289d300940f781c505b213dc240c08b23150a7e2a480250d0e359c31c8471088e16841dd83a50a66405c5759322838b00940728165023e3b6c1c385490d0e07142eb862503a2072c23881ef004617cc29990171fbe1d7c3b3893f1306291c7fa41c5804a03947028165023e3b6c1c385490d0e07bc7ea81c5090207740c68631031606042cc827f074a14cc0e58471053e405c2d38fe10f563eda24fcbeb231a0adc57e4481804a12041f6802289033f540128edb0d0e18e42d083bb074a14cc6a68a99090209fc14f81cb888e072a14fcfb908e2118c6ab80231cb60cdc24f829f1fb23f7c3af8b15127e34545a883fd1e2a227a14fce6505120a7a24fd189231a179493b829f1d9e34ac42144819722246c002802308270d6472d43bb92a62e520e2c0251db607bc0fb808b038a14ba1d2c3a510c50e1e0f4811f01ca009434381c503de33ea1c1c8a5112e230c443883310324c643fe429f90de219c4318ed110d9074600f84c10c0d047e07280250d0e15f4223800d023e1314263802303a20a7c129815d09da06e431d429f81ca0094223811f098a131c011800d02ca0a7a16ac4ed0c750a7e0e884c7098a15f434384ed0c7618f474e815903ea09160c88110823f0094072857d088e003412281d1053e094c0ae815f023e040c0fb82d486fb406c812429f81ca09140e8801d004a1a1c2be8447001a386c0b28e05053e364c7d4837d170205640c8901b1ec2174a14fc0e5048a074400e8021004a1a1c2be8447001a386c0b28e050c9608b41c18087238a0a7c5ca83871d3a18840ac819120350e1e31d84f702e206f4089846707020e1c4488865112649fc1dd4387870e3ee4209889f250e0e42209c3fd0eb61bf43d1821f0787012c3f4429f83a20094343857d088e0df431e85d70bea13dc23383811f720e4414f886511260eee44b888f123e208a1c8c8a110ce209444e891f11490a7e343838707fa1d1c3779271056e0a7a1c3c83d1dd221121c1c38308d2406c5ec8912870707442be868706fa18f40da84f7122a09fa16ad01b1f39091601280e50d0e15f4223800d1c36091401183ed0396406c0eb83cb0322330a122c0e50afa0094343801f0116091405c82d50c0e0e0c28086330c76063480d438389ee462a16ac02501ca0b542d88f0e85ab0094072857d05aa075c78742d5804a022c343863d09ee11a214fc7d90d0e) (ReplayFast.packedGroup 6 0x15b45ce83330ca1055e80c85c1066e0d1c38f8b9d16ea2bd4088833304ae04940e7815691cf158428e85c1062a23da46ec463001203943b1877b16b213023bdc4c11a9e021c6ef859308dd1d8e0b586ab8cfe2672231c6ab08c51d3e45b88a1119a48c4841472d973a4064140833320c51ca643c887d110a3a24441471f8e3e224a231c0e50012119c234808b137e008c23188f68e3f22dc4508e5f1199118e0749025063217042c68561216a172c8d740e98cfe3a6a072c00901ca03a438f846303ee2d64757872d174a1ca2396c00901d2118c0fb80e51d5e1c7c5ac84c10e5307d4374cebf000e3dfc18d83a1094a377c76e817a88c70024074871f01ca118c21d86e888c7122421281ef14c207d447b86d91efe279423185c08e3f243c376c4690db307bc0fa8f7f20d503a636c8471001203a4010801f0dda15b450085fb0bae13f408980e503de07a4224871f0fae14143e38725260a2192392c9df1d3d1c7e45b88a110e24634423882f1d4e1fe2376c0e900121b64376834f11ed1bb607286e90042007c47b8fe71d5e0c6a374c0090042007c244833503ea07dc47b9257069e3f9c80246d981d21aae35588f6837b406450481bd0c620adc8ca86708d57008400f8fe708cd06f641e8841095e366a074c1bd01ca00240748b590db215b426086aa8db303940de80e916b211c436c9019173a19445ba87a5129a07bc8d681e91f9a47a42ab83c915de18fc71c43c98792208a36cc009098313046e0802281d300244df80e90ada1aae2e08621868e23da2e0c5430a7e06e430140e981d20d5418c846681d3002447b902503de11a400881e901d2022c7d38b67004616340078d5b0c9230322c6c56f024a150a0dec5c1001207bc47b81bd0ada14ee1a38d5a837b163400488fd11ee07d424480e511f207bc19a862108c614ec29c831903c605a40de818d0c861992348cfd71171118e47e84250636118c57d864f8c060b02310c58d084a002447e88f701ca170485a81ef091223e43278d5b03c60cdc0b486910a82175c0d781950b421882348c16908e206ac0ca85a10c4231f4312c6250cb322542ed88928c4b282431288a31182232c28291528c4b176c44188bf0e3e2b1a310c6590c42219c402886d10e621c41fe8d7c8c431f5432c862511463fbc31088488c4b33dc31283fd0c41163600489a70c8616322e0c5c1001215bc348842511ee0d1c3278543024a078a212c48911f223f424588e502de1092348c0090ade1632346c86510ce21ac40f88370fd212bc5374621895e1882303c37102b9163623384690b1a23da2e0c0090ade03942e084710916122419a81ef03ea07dc0f480070ba6181c327c8fd0632118c29f8afb0c05181e004856f03c60c6c09283370a82175c303863190da21c42828e948c0f181c4518fef11723f3431088488c0f181c31287d70c6222244468feb1d1e3312318c631113621f445b83fd0aae3732318c7db0a0a3bec43c91e91ec518964208839108e210c28287628c0f38ec30388a31fde22e47e686218e9e3312303cc3b045e1b8c37a86ef0e4626ac2f585a3116e17b656388828bd7223c44e8fb519c9174e4728aae8b8315bc487812b08ce11a42c6c319011613ae2a18e9d0a7d04ae1aa8927000d0396004856101ca07bc0fa81f7000e3dfc2a1853f20ba356c09283d1072e180a072c0090ac213ac34781f70c96163401084fd0ba60d2422480e5124e04ac2e045d3801215842258f17180e388a2c6c0090ac213ac347864b03ee13fc224858d03de17060f4825c8b1b13ac347800903ee13fc2b0858d1d7e17041ab851f0a3a03f439245c183ee07d400385af868e0c7c3d4458d83ee00242b084690116008c09281f508ce150c29bc319000d13fe00485610c96112c12a8f17180e13d40028c49064613fa27ac35509ea24c2275c0090ac213ac01084fd0a6614bc2c184668a670f441e6853e8a5f07bc71144fd8a820f542a144eb801213ac2b084fd11fa34dc4b944fd88d2021c308851d0cd20c9c47c44eb8012158427584fd0012158424488fd03de25cc27fc32d206a356a27ec90f08d2021c308851f0a3a1a4481a84f5a546150a275c0090ac235fc2c1890f000e40942e48690827f20ec028813e89d3277c79143f1867a36121ddd28111010ede00a847d1ec10026012843900110e963c087fc871334746e14009804a1114004419b8e5a066a1c1c55314e10d6646488cf10ea206442588cd0e5a29fc47642ff9186233c43a88191752233217bc38b07610a4e46488751096206493e8f5d040b04640bb41d18aa6369a0cdd0cf10dd05ce43a82b7052505c609888df1036209408f87e28263219c41b87e9023f0ff453940e58e4a2372071c5df02ed002601280e50d0e047c1028009076e1f1425384c5098e094474080e310a6216c428884f004621642a6850309ea470c71a411f83d2047c07280250d0e04c415882c9058a0b1c0b881c5088e008c76d83a507da05cc2f983bb06b205920b9c38702e63c0c1f888a1108e01943fc4171804a1a1c2b9802307da13140b28375079617042e6901b01c218820b2c3ed098a18ec0ec82f720361402098c0e5004a047c098844702ca07140f783a502e2175c2fa838702e73ee41c484eb26463f7c3af893f0d623fd20b8c0e5023e04c40b28025038a00842238e0503de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165c2eb81ef00121a3c32583970da211c426584a707920cd419b83470896096c5048e8b065d0cd626584a7072e1ea4368847107560f2419a844923460df478088ba86fb2a541bac6510caa16a4801417181ca037404680090b8205c426782ff83ee3dfa0b8c00901ba0234253802303de46b43db87a711ee40641a38319173a1b44238865081cb00240f480dd011a130c26384eb226a0bbc0b881f703de001c18a851d0b420392177c5fd02ea284c2cf4271810e005c27683b082e307bc0b841ab835e06ac2a041b5836206d42a04171811a130c80c81e901cb129c277864b088e08b43ef91ad0f721edc379873f0f4e49c40b888df104503760468009004241541e983d70a7e15bc297408d81ca002406e808d0ace1a1c2fb83ed0a6618ec319818d20361404235844706ea47120ffc82b036f227442185ff0fe9068e0d18830811b07d404641a3912a3fbc09fc8c10ff6205c98b8884811b002407280dd027e068c0db808d0ac2172c0f288db11e90236010800909fa14cc233846f08fa406c0468007069e0c6c2228335173614ba0dbc00901ba039409f81a3036e15842e581e503c7236c47b41b781ca068c00480dd03d2008427e853308ce11bc23e901b011a001c21c834f063606dc0e6c1ef025906de29f85d708e2044c09384470fbe11140068335020a147c2d0818d0ca2057c3d5822d0e661bfc0b48a47107a1c944334169949a222209fc3950bf6493c80d846681bb07d400480e502d206dc343856704e2001c231837d08fa04fc14781d9039a008c1648a0301b904fe072800902d2159c0db8271000e0df423181cd03c60c6409f41cd8d0e159c0e684f7142d04fe00481690ace03940db827108c611c421c81a303d214fc27585d7011607bc22384fb00ba03241588671120604fa0dbc5f123ae05ce0b785b10b3105a60fa80e503460bbc00481730ac2172c2b781e904e2043c00381b706fa46bc1468023011607bc0b441b781ca068c00482ef04e2001c0b9856f0ac207a408785cb203215240db81ef03fe05a4045827d00460bfc238901b0ca206543d881bf0d460edc7a0883110e6205c42482351b1d0ede32887ad15961eac57383b70c290bfe8128467032a0c648c1416984e2001c2b7856103d2043c0d185cb08de11a418c901b0c9e05a485f827e836f03940d1800903d20bbc2b090190ade152414081ef04ea24542378471070207fc32a87ab0f5a2b9c565877d076e06dc7a08615204224848c641ff85fe212a0b9c2ef01ca068c00485c103d209c47bf800708c60c5418c834708fa406c0f1846f003a1ba426089730b9605cc34591af051e2ddc087417381ca068c2e59019001215040d785d7203605a423881e909ea06540f7810f088e00340ae822d02e61f7c80186510f562b9c3799271051220c44178dff104105ce0b986551cca1eac37981ff236249c20b9c173109513d600e8c4c898305a400e81e90356049462485cb021e31340ca43b78a26321217fc875056e0bfa177c1f505dd06de0db83b7105506de0db83b78ce21edc83c87a70b52194a0dbc86d036e210a1c8c44509e90bbe07281a300120edc8eb86ed03ee130400385b7072e008c2fe8b0084e30234138890e81cb07d407241b7926a19c2072c009036e159c07285f70a6614fc237834f19f903960db8b1d01ca00242b386e90592030c168808b05de0ac40f4907508de11a40fb838108e2001c18c853f1ab6150c19f85d70792162c3388cf30721162e2b385210a3a050c30f864a85df00242b38a5100121bb437441b783ea06da167c395059d0b5e28285db0b150b3e2fd892a84f714144bd41b781ca06dc0fb907d000d09c691e8a60836f07d40db41bd906e212c8e482ee836f039413382d700121dec2b6856104f6172c80c80e50bda15bc0f4810f036e022c04682710046274c00382cf217e151c81283371efe11c43ea8625037906de00480e50ef609ec2f6846f08d20e841cd81ef063206dc327427b8012158416b80e50db2023413d80071c7e2d64475477b81ca002437486ed0b82022c237831911ed1bb604586d88dd313ac4e9892f0a811b66509846e85af039400481f505ad17b60dd86028ba714142c5c58b22ea19c216bc1f705ae07bc13c846908de122c2e980070632193c0dd81b7836e151a2e9c5d3000d0b5e003846304f2122c23785d306321702072c0e503ee00242b382d70bee14fc1a78d388a6f2224446886513ea20ea296cfd31176229443a884b1c9e108216bc53703ea1a2458e81f70012159c16b800708c63afc29684eb00460d1c0e985f90eed14de0fa8b1d03ee00242b382d7000e118c0ab831903c611bc2fc80870a8212940d583af074e18da231c46708d2022c29b84ea85af07dc26082d71729055e58e8ebf0012159c2a1853f0bf23a740bd808b03d22eb413f40e5801207dc0ab80e5003e0d4c219843d03de0162072c1f501c90cce45b88cb0bda22fa072c00901ca1d8c0ab81f70666118c75786e90dd9118e0fb800909822d64547433383ee15840fa86d91efe11a43bd85c082af0024072876303ee118c0ab833303ea00240038eaf11b70d3c46d433380423afc2b084fd06660d5c28f851d01de0eac0bd901c866717ec0fa86b3069e001a0abc1f511ba0024072876303ee118c75f835711ce406423880070a5a008c0f481570ade) (q (ReplayFast.packedGroup 6 0x225443b8d65112128ae43c8dff1139284e4468a471135283e00189150045281e05f89cd939a11ba501c23d1cfd28067668858836f06dc41549e58af23d624e6c3cd063217624dfc0cf046e370a495c92b10b526e64668505118526b61a3831a836f210c6f181b6934f20bc4188b87106525b671f846708d20e3c0418b9502d9259e639846892a7044c4f1494b83aa2e8a49fc1d70206057a47ac8f5106503fe07f851e926b184400b8669031e147a495c82d050e232248fcb2f1a25246e0178dd324c22f5a48ac0890bb1244e2998aff0a3a375c47848d391a6001a487c841163221aa481d0e310ad23d6430905110e9239e46d802291bb0c9447b4785890a10623bec55714b11dee18c853e8ed70d5429f46ed919e1bb4439472d8a0a28e2392c23b0fc11c361448ea08de3008c74e8b128ddb1fec42488b91146217c36cd2ed1d6d193e3d587b10de61a8c4d68b4e8c4b110c12e45d3996a167a2c5c76b1b3914be43787e910ce218c40284a5106d13fe8ac885a89eb121490c86671a8a37b420c44f3894a0cf431f8a4e8983154c56444a5867a046411c804b1b023c5223ec0e50a6611ba232c5fd1bf9118e1aa84ea865b24c4624810b002a0cb2230c81d0e1a2132212c5db1dee22821e4c67d0f090df6299831909d50b562b7812704963c340038543125e0c6411582d51e690dde00484ff03c90d5e438886d12de174a17fcfe910b22fbc42e42ef90a63fa441a8a730fcd04c6098886485ab13bc32542cf8bfa167a163c46f08ce026492f41cd9f7a21c20b8c865101221dc4478e450fd9055e3ca882a8297141477d410f8dfe39b206ec9171c59023600480dd021e052c00e808d098e132c2b3894b03de23dc3448567000a04b42a183472579052e004808d021e159c072814b1456008a0a5c0dd0012043c2b38689011a0394275814b05fe134a0a5c0e5226a17e40e98a17170213cc8f8410f811a043c063815703ea002406e8763098e052c2b084c08297023406e810f03de031c0ab81f503d202ec06284cb098e00240b881f7000e0e5c36885af02960c54290851d1892353c5ec82571bbe0c242c88b9e82971d8c2a18d5b0636095c191828f094a112c18480a3029601e20b8c08d021e132c06e81570012031c3b184c7003e129c0b882c7066e0d5418c86d108e23afc29a85970bae0732163c10f02e2055c0fa88f5072e0c6c54d86d082e307d40b888f484e32a5c33741cd839a225c74588a4839b19bc3dc87b70e7e1e9c1bb92490bd505c60ab8397011a043c263800901ba031c3b186d11d7e14d42cb85d708e2132c25381ef08921f3c8d1866f0f721edc39987a7148e490c924889c82af07d400480dd011a043c06387630176131c00e81570ade15842b6872d156a3eec0c0817a82af023408784cb0012031c47b80dd0ec6007c26384a70b820cdc1a383190da21f3c2388ebf06ae239c80c8b9d0e3e2dd47708aed0bb63fba087c10f00120df40ab82cf0045055e004808d021e055c0b8837d00460df42b781cd20a905c607284eb08c6134a0abc00903ea13141779134821f03740468009021e1d8c16282c700463f440fa83d305820392087c1f50012055c2b085cb03ca0374046810f11ee000c46d802302e23dfc269410f8012055c2b7856103d2043c2e580dd011a131401191af11ea406c06e8009011a131401181570ac2172c0f28171063209c42364171858e3b7418d846507161ed20abc1f50012023407286e9004607dc0d584eb01ba001c19783190d16055c278830e82af0374147847d233503760fa8009011a03742b380e5163a129c0f481570be21cac2a08337022605c426384cb03ee001c1cb86d10b2e11c42d081ef05aa0f221dbc875056e212a16ac3b70f721edc37f873f0f4e0ccc32882d4876f0edc3d381bd0ca2272443a43b78dfa1cf419989c905aa21ac72f8866866720f45a8842082e30bbc0114157801203740f48b1d011a05c400e84c703ee001c0ab83190da23afc5d6817b1569055e004808d01ba05c400e808b018e07bc58e856703d2131c07284a70a7e150c0ab85d7022604b4236838118c2162c33787b90f6e1bfc3d38779037a0b5490290631a62400c4358829123e22da16ac8331cee21d20b8c8f50ace03940018023065e17e40d582d481cb0f4c1eb853e81bb07d400480e503ee037404684a703de05c400e84c70996022c0638007084a180c1db82c10ac215b419b831906661b42212c42513710ede07281ef011a03740b884cb098e00240fb8007003a129c30185c10a820cdc1a38319025a1b442c18333891223e455a8161235a1f5c3dc87b70e421cfc3bc83771b0e0cca1bbc8a31fde10820b8c009011a07dc0b88007004613d42698f7f1ce63b741bb8afb04fe23f41db88f886ef00240fb846108ca0ddc18d84ff875a1bc227ac67d08fe298c47c8c4d076f0e2c2364171800e0cbc275867d08fe0c645318c4d08d903960fa800901ba03942b083b702e20df401184c183ee001c1cb86d116b2165c0f285390f51118e1a888f6876f002406e808d02e244d41bec5fd02ea0cd652f859e82e3023400480e50ac24692072c0dd011a0024072868f02e207dc003832f099613fc1a3831f0f521702197c4d31efe13aa0b8c0e501ba0234004817109a60bfc275417182e203940f4808d03ee001c1cb86d116b2) (ReplayFast.packedGroup 6 0x136c3ea8bdd095e071c3dc87b70e7e1e9c21083370e561cc491389b91806218226dc8a522022224520921e884f112c034c68100d1082625c8ce480d3159c343925d14ce08240028a1f063201a42f88541025a06d42cf406980be159c343843f04120014325822d088a299c92e8439088e256c213808d17ba1cc40348fe9213e26f42fb8893111e3f1c26d8a548bef3fa45ee85f707fa382c2eb889d1a1222824dece2b21091cc670e8ae880d3159c343843f12b649745338209000a287c19b8427011a111c21c8b6100be11146768bdd05a60d3c18c800300ba192c11685f70bae17e40118d3b00f62cd471588590fce213c4299091109a200c621855b00d117de5ee8a1f066e1504089812d1bc2378c0d587ab1c5618d42d08652884f159c21c868724ba017c21f8a670412001450f83370c9608b4222844712b62adc67685f716de175c2a08113025a06ac50b863507b616840f48bdd16c226f457484270ca517de02f86870ace111c21c925d14ce111421f8209000a287c19b8ab70c9608b426b895b0bee1cc42eb8541022607a45ee89339a8e086a2fbc83b1086200441c8a1d0bed1cc655b8ced1c521cc450d886d1c6a0adc709473192661cf43db8e350e62219a71aca4f19ca12e43f849338ec225ac7cb847712661442676c8870ffa206442588a51186293c2ad8ced06c938a643282b71c512dbe5b78843172f14144234b6f8d722e5c5b786710f721bfc9328c430a0a1fd25cbd18d056e2e5a4dece1d1c5626f270ec8371c3a212a716c3fd009126f642c884f10a6200c7f490910ab626f2715c2851c1508262b3868714ce256c21c84451c560d547b48021041138ae2b3868714ce49740f58a1e9c5320ec4448051111636e4709c95f0ce1383e09685449c17219c703c3fd17552ade55b8cc111112cd659a87b71b8d2cd63d38709166a381a574c843108e200441c884b143a156c5744bdd97ba437a703c85910c2295442e4d3b898e11ac27d80c8943b2fac4254933915222c42d388ac8d7711dc81e45f78ab629122e6c83f056e21a22afc84b1e663f4c91285e70d7508262fb8f7680bf07ac0f38df704120d446fb8209062a017a213cde10f5508262b3855f1a76287202fc2090d0e159c6fb8933084e112c323867b0006256c4b8851d143a003c2e6861f006e07a4784812d003a133c02f807901962b246ab8bf10faa138c3a88b3d929a2f4a55bccc1167924ce18f834712e22872213c2090d0e37dc2b3893312b62adc19280170a3a00f46db861f086a110c20c8bf10d6611c419b81e903ce109c5e942099bee159c92e8a670c96287418a82090a41109e3dc87bd0e7e1d646fe8421084e10045e14dfd8fde226c54588669be321d423b88649bcf344c4524de38fce214c4018fe923e9378637f873f1bc21f9c4298fe9149d37865ee821a942f06ac50b4a1d943a157a6ebc865019e1fb232bc6730f721edc39f87a70842195c4524d3b962e187c69d4dd3904239fc4274b5b9cfe44345ad410f93920adc08787b89b9f2104256883e9b9b1bcc3714dcba35a1ee43df86ff0d46370c3d1821b057221326e1cdc31081371e59990df0ce1370e40d87e5106e335c41a4da3964a19a26cdc82910d6210415b8e6c9b2f0f8c2d186129b0f22ac25688b49b03012c6d94d758cce16ec593471d8e3a26ac7a44d6d81de30626b2c88f115211cc4594d579d6222c445d8473112d351645488b31a7f0ffc2398eaa9a7319f4698c6650cc60a545934d278ade192a68eca710f662cca689c83d10a63e1c4334cfb990a43d267bc31919bb14cc1cd4ccb82ba056c0ea8110998b32640114cc3875e1272648ccc119221022660c3ff07fa226264cc125039e057264ac7331f2d324675884731161320649c8f91002d31ce14e867f0cc9316e33e86650cc631362498d488ac7158427e8562982743745984bfd97a61d948a24bd78512070c6cb82e6979320d473c881a978303dc27e85410bfa163c368802287cb353c291810902020f94790418383063dd25dfc43500112eee0898544975b132421585c0975720dc5b7c86d16de1fa25d2d2f304352e8e5738dfe969b2d3444a45b18b622efc31a4565831a064c18740d38aca34ea054c0a901a52e7e3f38e7d10391a7e34f821a9737420440e4b978a0a21b25c8c857243620724f5c9eb10a12e1e2b78a6680171a5c7c2834700152bf6432886b10e221b42828afc969b2d3444b4b8386320d525c0c897112a223c52888770aae3cda5b7c86710e2242c2828d4696c32224428883b00a2368c7e3458b8b162a2247ac7a70e12489c47a455f8abe14fa5aecebf0a6a3dd25accb5d11692b1e4358ac710e52bae575885e96ab03d40964b3f911a21944118cd50fd92cee0938f8e963f21741598846963b2b5c42e4ae595ca21c258cc0cf0fd52c4e09084fc95fb21d4763886695db2bb442b49e38ee2278a57dc2851ee12bb645d8841116e21ac45985a71f0d2b1e4318ac710d92bae42b8859158e213a572c8631bfe21b256bc84f1bfe2162566c50515ed2b2618c8ec0955f15842754a998ade119254bc84b2392262a156c30b06220a3c49c8193013a0ab2547c85114ff330444b4a6f8fc2352c400499f8dfe1cfc10d899f19c9298e349886c921f243c42b4a61916e22cc349880e94a33fac44a491f8cce247c3314a4d9112))) (q (ReplayFast.packedGroup 6 0x1fb406784e30ea61e9c4c581e910a10d7e1358a530abe159c091806912b60d7c29b886b03d23b5c42b45378ace256c034812314a6157c135835f0a6e25ac39987530f5607a490f843d14961f2a29bc123081d0d7e45d8875114a10f43fe80cf09c61d543a88733129a101466f83ff10c20234458426b80be294c2af8567024601a44ad841b04d6112429b88bb10ea225c461909f110e291c397873512d625344d58719121a1d4c66f8ce509c2218419b835f011a1cac45889b9119a19bc22b85850a1514de2b3895b00d2157c3ea841b0bce1eac3d28733129a27cc0f385368bcf159c4ad805f0246157c0f48d7b0e560cdc2f38ed71d1621922f3c41b10a23fa44d8426b94a6157c2b3812300d2256c2f3826b03ce2102135c56712b61f2c2b3895b00d2048c529855f0bce106c0f38b5104d61f922f3c41b0bce1ff435388748bcf1f543e5821312422eac39989f30fd9157e03487d503ce110c220800d0ace157c772893f086a294c091806912b6179c2538bf11fa63d2c2578867107a32c411b84371f46214a2f3c1e7086a110c2b38a53024601a44ad85e714aa287650e87fc94ab159c4ad81230886079c52a84e313ea1edc3d387cb1316033c0f487e694ab159c4ad8751129a27d60f48bd28bcf219c41e8dfd13aa27222afc56712b601a40918443086a157c0f387d517e2179c4fa8867107a37f44ea8e5493eb2fc420087cb1796248439f8421066e27d43de875909c6033c5a387e493eb19bc2eb853e92431d543dc84e313ea033c3f2455f886a110c2b38a53024601a402f895b0abe24842eb85f103d2079c5ee86710f6e1efc3d386a32272295444e8af5114929566bd9201143b21d4353884a924307b48ae8435000a14fc2a08315069e36dc49084d303d24222490c01d03ce04b22afc4350882159c2af876b8ef614cc3b5455f80be0e04221856714a601a44ad85d70be207a42af412383ce048a2afc435214e1ee43db87bf0d7e1de435191390abe2484459886d0fea204467a88588abf1ff440c88bb14b621d2296c89b114a11d444c44db94aa226a091c06900be159c4ad855f04a6294c091843d086a10ec6ab8a1d001a0234772912909b614b47e1922715f71cac1a88df88a5b355c23884a708d241ac0f68f7e89b7157c1298a530fbd048e2af825314a6159c034805f12b6048c2218d57011a44a450e8afb213e14b47e9833709b52bee2b3855f0246110c02f80691f66094c5298d57011a256c57d886b02ce37e489482851aae11c45b78ed90ca6129c3d58e3f0f2214149184b6f8b42169c6d688b695f7157c1298a530ace048c22180691aae0234894895b17ba453402f847108f2219429b8285095e1edc14f87a70b42304c9134a1da392212a091c55f04a6294c238806900be159c4ad87d5024620dc41e884b095e11d441f81e9106a3b642d08c131439048e0f4812294ab11c445284751f462262353cfd316de2722091ca550ace256c034855f04a6294c3ea8bdd0246453454784792611048e2b38b1704a6294c034895b0882003409186a70fde1ff43f389f508ea1edc57d87f08d4f1a9c4298bab96de27d2353c2370d4e229490e84750e26226457dc7a70e122bea091c7e910ce2134257804b12fe1ee437f873f02463be252ac56712b601a42af825314a62c5c3ea84a714aa21d43f4886708f2012c4328441001a07a45ee8bd30f721bfc39f822302472fb408983370246151252ac55f094e272403484cd094e159c1298a5308e2017c4ad87b70f4e2eac3fa87fd03d21f9c1428ed914aa16843fc8c139b5a37e25d5c7bf0d461ee437f82b7046e310c0f4921c8713033c1c48d8096df1ee437f8c4296c322842d38d128abf159c4ad806908e2013c5b08443086a157c3ea843508862dbc3f48837100a219c11c804b095e07a45e9871710992dbe21a844317962dbc41e88010fca12bc80f81e910692dbe21a84430fa22d1e76a89f48bcf20fc3f888690b9a08dc2f3455f8ffa21d442582370abd287e18a8a1e8bcf22643f888691786179c0678b4696c319ec7aa4b358a0a21c2574ce5515670ffc51f4a978fa60ffc53fc0cf095a3aa24dec7fd10ea212c458899f819e12b45598e54809f159c0278a211bf11cc643287ed20a610dc42844db8e5626e46014427880a2232027c1e9009d09ae06784e30ea2253413589c9107909ae55587c6809f01a402f856712b6013c213844904d64b045298bf1045a136c2fb889b10d621046a588568bef136c5f88bdd0bee214c4288835109a21542398aaa8bef17dc41b886717561cac19b8e4c8bef2fc43988d4b0bee20ea398c83d1806272435c87b90be21bfc34f45f7819e352c41f8d4108e62aca26dcbf117ba1f943f987e90fda1fd43f787f113ea38943dc8505133e17c43fc426b8ace256c02f8069009e109c2248a8f09b609ac3f387e90fde4bfc3fe44db80d21f52135cbdd04d612bc0e387b90f6e1cfc3d382ef026229cc54b426b914a44044338853179610da027cbdd16a2345455b8fe92582427c0b3804f00c208e453f83fd08f210dc433416791360ff4446404fa13e2adc2268fe916a2013c43288890a6e223c1428235095e1edc3df8ed918261c2435185a702ce09aa027d09f1fd20ff423c8867243e452476b82350f5612cc25a86ff009d109e034805f0ace256c213825514a6) (q (ReplayFast.packedGroup 6 0x253456587ab234203ec30b887b07c6229a07dd1a11e0e283430b40c3912a222c44b8a51111a3a343c58616817b15bc54c86b7006a02340f6800708ca0e5c36883af1ede3a5203ac4ad111900de45984ad115100ce35b80350b42112401b8d4f00660a0449c8bd905160e8c2b7843d088e079c56f8ab717e2355c03a85d70a7e0cdc32b90d10ca61eac3d287210e7e25345758bd1066501d66ab8bf1170201d405e88cf110e22c471588ba817b2fc4138407584e22292019c0bd0066457405e820d018602f412780fb0a7214f403a815a81f73c340618319000a04940f48be28187030c2b7853e818700d422486b7006e353c51d858f063637e205ec0bd01b6093c35b8f3d018600842fd8df481872a6401140bd849e1adc01b8c81074608446a78f3d0a6a00d42248a3b0b4203ec0e78153028205442a0854309fa01e42eb859103ce008c891842f018602f413f84471aae2fc42f4866f0d36434207dc1ed01f5051e29f81470a8d29fe23b889881f7093c18480fb0892001c15881e915be0c6c78f8f7f0b3e175c22385e99aae2fc4337903d17021ee43998a7e806f004c008829b006e17a42ea4d559efe2c1e29f92570b81272e4e58b070616073c0a08b438a8213f43014b07817241ec37449cb86260c340a08e090a8124fe0638b0688cb008c1be8d54807719fc4c94035849e07ac0f6856f000e00d435b8465064a0eb46a68c81007608344e544658d6e15bc01a81ed03d6001c12789710b96076c23283a3075e26b420c803b041a2d0a232c6b70ade00d44b885cb03b635340f681eb000e093c49c8c81002e00ec49f800d068e26b429f837d0c3e119235bc56f049e36ba232c31301720ab201ac6b7041a07ac01e88e5007600d412780071396119400b81d502be00341a389ad1d3b163c29f49cb875a0c7400b800d139511962328015074637d418d89ad0a7a00340ad46b78ade119435b8f431d2b093c79e908b0baa17c46fa46b78ade093c79e85b311ca1adc594821101f607a40f6800701e2106418e83150ba6150c2fd81411d3a036405380bf06113a4e041846c930b0a3c164830e8ad7049c2b58d2e8bef08c4101895d130904c655b8bf1068207ec5e987b90f7e1bcc39f87910d462f6c09882ef0a06370c71c89df1a6217da745c85b10de21148b687f69cef1fbc405887911124c5c44e4e7381823eb42364b35966a21b2738ca7b1b71396e6da895f1b71395e25b859e9c9b1a842bb81271c7a2cec27e83370bae07bc0f981f10d2e39347bf83150632187c43389731cae21a46ed8ba189722e8272bce530cb6406c3474e5388ce1b44277832e9c9f3d2c90b4e4d8d2e07c435085770a3e14740828315064a0c5c7908e3d10ca0024438886f10d2179428383ff1822302c2568df10cfa21aa0d3c66f034e19ca698c56f1a4912561f184751e6d0a5e6988611092a0a5c3334a7589724002366cddb10790d962ae86cf0e4629d43668364928f16cc331851d0756251a6a8c8150496211a546c4451a0a19f45008281194a36ec37b89830dde23a437a890d09ae2a344278d5110c52a36201867d081e2a34238840b0aae394421c8fee9b77345c73e88369aa320e48b68a18951b103c238840b0cc618fc5464a018cce125463146cb90d2279c40643df8dfe1e442818a00876b3bb444a4341913a21b46dd885885b3008416c40cd91422ea4405407d88e63544066845909c60ed403e80cf0d961fec1ef8d73068139164458895107601442ef8c2a9c731fdc44f8891108a2dbc45a4e378fee231c45a86df110138d6242808c9c570f8c7294e299546227a70ec4731c272a1c6f1c3b3162137864238dff108535ee42788790fd6352c41c4d758c22145c1df4d418b522d7a69dc0cf09cd34562568cde9a270a8c3324d0990fe168c4414b6996d2223a66dc5b319b533d60c681e099db23943344ca59a7223ec6ba4c2b9b7212e46154c7f880212e45604c338e66314a609c7331b3d2dbe0258e4f18fd26362be898c89e70464118804b09e62d1e53d821e967b12e45424afb85063292383c54f0e0d2bd6129826a937b22ec6ab89bc8eff0cf478c877e943b287445244a3814a128a53fcb111161268e431840309ae1fac616808d10f60ffc2398a7e87bb11cc1ff83dd080a25ac2568c5c8f1312b4543404f84d6090c02747278ab60f8c4d18dfe86d30f8c2ac8e4506d21c9c39086a30f123d5c3368d9c94ab1acc795854294a738f41a8869694972f64052852307560c5c00b81850b3926c6192841917b2148a4cfcc330f791c7642285df095a19ba260c71d098124862ef85510d6212bc31f8ac08d6338dc358473180221282353c43517e1179e43687f51152267c421453783d214da2afcd810fe914de13582530486013c11680690ace256c3ea85370246017c2b3895b0ca235ec2d0872b0be237e418c85968a6f2f743d287b1129a1a8c0e38cb117ba193421a921c86bf12b476b42eb967a1e92135ca530fbe017c529855f0ace256c09181e904d60d7c6bd87ab0e660baa1afc56715f50bae03487d5087a10ec006840f10ca225c42887310fda262c15a8285086e033c3d882410d46202417581271df909ae034855f04d61f5480381e914a601a4135856712b6048c2af87d5095e457c90f426b94a6157c2b3812300d2256c135835f111a219444b8889087a) (ReplayFast.packedGroup 6 0x16e433189170756336a6c6c7b30cdd32fe65f875491e3158447849db86aa3da44ed424984923e026b1c00518312a4e5498d729abf30541e885989a8b2374624417d89fa150c60c903502f934ee33e86629a37346c32845718ae2092c3258c89888a1a3a640c7fb1092228c0258e5a85b3007c16c4bc3904e207c40d8825104612e423b8ef095c32f0c4348ae1107d1bee1188bb30df6242262ac25b02b200341b8837906353136338876524452e262cc859f07460e625a0c3ff262d2aae60089c8950723e433d84971c0528f644693031169103e2b7857d0aee190c0f3840f137f38046268a00881f106c21f8009156e111c20789be941b4ae468949bf918221fc45e87f5117e210c19e8e31009636a2207c43f0012111c2a489bf0836103c78949bf9f72106c55b897a881f12e43e9419d833a0b1654387dc833b114c3aa407d910a221c43f819d110101ae0468471093607a4162807d0cf601ac4188829104e207c256840f0ea225344e481ef1035103e543882108922a2c3f1436188760032035c7d50f9e023424d807d0cf60b1423889bf00d6103c1ff836110e63aac3fd440f90d21fc406784e30ea225340f7840e86c3023423881e9058a0d843e789bf00d62c4435bc96b0ea62a1c21d89a2881f272435b406b895a21a43f8823d00d6103a4dfc43d06c11b164638e1311010d8604682c508e22fc455b83610d8a219444688890fda2aac54146c597e22d043ea86c510ce3aac3f746c5880e36d43628213056e30ca362c6c503de20da362c1ef0d6d0e26543844910410d86046849b00fa2fc433d8471071207bc2248361111a225444488771ac63a221b0c08d093601f45f8867b058a11c43ea89bf0d8a0d843ee46c591321b14506887886c30d843e649bf909220fc41e8839137e2a1a506c9d5147926fe4ea8dbe871307bc1c4471d99e61b362ef8dda8713023424d807d17e219ec162847107122194446888b112a20ec72a87bd0eb22a1c0474389811a126c03e865b0cf611c43ea8389109220fc41e884719e61c74366856f0bae165c29f83a11e210e2604687d3011a11c4162807d093619ec3ea8bf107121d4c3db84491caa430c43946c59caa219a1c4d31d0fa101f6162808d093607a4238849d00fa2e2439c8ab70d8a0e24420889b120e096c2248a0c87131b140468471093607a4162849d00fa1ce455b8b89137e30cc1c4881b0fca496c274806a871311c404681e91866277c1c488990fde314c035c0cf00d50e2604681e913be31543f18389104d31560f489df194530ce43388371ab21fa24dfc08d093634f403e46c5811a11c424d81e9058a127403e8739156e2e24432883b1a7a222444687ed14e61d1436289be8e732e2421e873910ca2234445883b0fda2cd67198e548e7315f4325822d087a2e243ea8c33103e21a441b87e907fe314c39787390e8e1be473e82810cca16b42de8b3498671adc76a89c88d6f20fc3f283ff1d5501f63ea808d00fa10f43e7843b093a0b140f484710d6e268a5c0c7f51a8a21b235bcb810d6e21a470e887297031fec70987f08d6f033c6af840e80fb01f43e7849d08e21adc420889b1c32092c506c87d1a4e29dc45a46b780fa1f3c24e82c508e2283435b8d2704b6112a506c4491c321f9441b8d6110791ade3e7808d0d6e22ac463889f1c56220235bc08d0f9e127423887cd14ee22646f18a3c80fb1f3c24e808d08e201f435b843d156e112421e8a0d0f9a3e5c397896b13561d4c51e8a43115635cc4634a3d950e228a506c8b5113629dc43e46b780fa1f3c24e82c5011a126c0f48471141a10ec3ea8b810f8a084c35b83ff10d221ec90588ae8d6f102439c89830df236ec14086650b4230cc44288c70d6e28f413288c0986710244b587531d56430a5c0c7f30ff61fc470987ea941b1f3c24e82c5011a126c0f48471156e241c3e08b811d56219a03ec7cf093a0b1423885271a4e096c506807c97c72cbc3324b8199122aac40f49079136241c3f9407d811a2adc12f8b4100fa226c35287f280fb1f2c4e487b90f6e1ef439f87490eb237f403e8420941b02343e7849d058a11c421d8213141a17347a082b710c6384c4354a0d941a2dde51f8672968321a44538eab0fe128361ff8673114e21ec6b188ae8f171e2c27046b7918e3634465454b87c634ea24ec08d0fa612b43ea42c5811a126c23887cf04ae0a445b5867f0b420ebc5bb899d093a0ac4162809f062606fc0ed8a0d0d6e229c457883f0bbe152c5f8843b10f62d0462a80368a9722bc2ef86730f762b2c2a5887b0876112444c8d590fe11ade3ea84ad0f9e023424d867f16d60ebc1488b7705621ada575c759150d283645a88ab095a1ade33986a998661ee232bc4ad1de917a614880e916d619fc0b585b916ed13ae004889111561a9423880e91f490eb6404888f17662242199c88d11162944746428b9122093e783820d8d52367a0a9c4751a362d7a0a8c84117a2215a07dcf6d003a1bc2061c5db0ff1010614f87fc806b03942754033806615bc0f580bd008207a401a404187463c4474e4035806607ac2b789930d1600d402083ad03da001c18d89ad06a2112a020c03303d602f42b789930d162a6435b8035049e3a546ab856f153216840f381ed17c6083400380410bae00442ea8971063e00340af81bf0186103c39787350e66)))) (q (q (ReplayFast.packedGroup 6 0x243460583ac80b30dcc0c585ad0b8a289c47e80191652002c31184710cf60f8402c81ab03b901661168bf1156e091c17a825902d6016417782471086211c31e883a85df0bbc539873d0e8a25ac3828a4721aa1a7a1cecc9710550bbe3f387f50ff20ae42828acd12660cdc5dd405991121ae460540198316002c31786230272027c04c85c5165223f41b985ad144e11c42e185a10cf610ec32584970032091c75981d305ea05ac2de805914420e74637853e80b30bbc41190d500b10bbe1c382ef105620bc5dc882685df0e1c7dc82ef115a22ac4c3880c873b288c1ce8b9300460324217853e803319ec24b818b0b8a2ca447e83730b5a289c23880190df61ce200cc67b087a125c325800b031617140ee825d0356006237dc4710d85002e0c585c5165223f41b985ad144e11c433d864b092e002c69e806b04963acc09887390d870dcc01b87d3095a22dc446850505df0ffc6054131956e04c477640599122223c37d88088017062c2d683730016125c33d864b0b8a2ca409c809f11fa289c5ec84710b860064177805904b210f455b850d1b29179e4229285108114367dc8c0a80b3192c12e830f0a1a41ec02c844a8a1b2a943bb4059861e47c44c28023174e07dc02c8433078e24bc31d42ef8b5a0dcc7dc867b0c9617145948139013e23f45138bd908e2170c21d8449156e2fc412e82ef061e47c44c282b100460fac31d85d71dc500660c585ad06e6125c33d864b045a171459488fd144e11c42d0811d180e143421d836f17e2179c00c880510161f844078d611011179e44888b510de1fdc6b0889e80332ecc3b386c3003114361c3836f0bce07bc2b4850d110220844318dbd109d179e45b88a7177222321b7c0371702223a038c3871f721d6c3db8b151fb200dc33c400b831616b42e2867b0c9601c40f78c07023a125c1168b2906e6289c2f3844b1aba0dbc1b5800a8bcf171459488fd06e616b451384710b4210ec0ff87cd25ca14362b485e70a1915a640287ff10064b8c3f0450d8ab614342b445e78c7e14143cb88928ad3209c41187e3095a3bac661450d8ab614343b3876913061be49388c4b10aa2c4442841ff8876106c45b8829101e21f450d886b0e5a215a038c4970cf6192c116818b0272027c04c85c5165223f41b985ad144e2f6423885a100e2097418782b103fe106c21d85690bae16f44ba88b7114e203c43e8a1b0bce22324bac9751116223c449880910ee12b4282855b14d219e24bac97507fe209c454887b0bee20324bac797006e258651f86788f2f25d441787ff104e179c410463d8a0a302a2f3c5050ab624da2dec81b108620044208c871072137c41d456993421dda0ffc44b03fe18ec1b7856883ff2adc15885d717e219e477187b90e661bfc92d81ff09d7141493240718c9610f42248071156e13ac0fa81f71e5a001c19b834f0eee175c4928bf1099a03241588ee312c21ae2275cb0513b6306429f81b91c45125e33d864b0316171459488fd06e616b4513895b048607a458b84dd08e2013c7dc84eb0876125c1c38fb91b2a25dc2f388b2892f36541ff8869114e2a5c3f844279f722f743cb864113061c142138497095a373c75b88aa892f3ee424b44eb97e22adc24bc7910f722f4a1efc4eb0fed0bbe7dc87910f2e1ee44c187430892496c1779215222a0ae47f143cb913e12e445543ab9a5a22a2112c6f307be13fa0c5c67b0cc61994052864b075608b400b8d49131223e40c5863d0c6a0f2c27b85d71c1a1124220836f127a02c439585f90a86125c11280f703f1125e08981f3141e2f7425384938cf21ee43df86ff0d46086c6e143ab8cf6192c052801525de124c24b83a705fa32bc0358b17054d0dce33d85730b7a0dcc32586630cca02940c582fd002e0eac1d38b0f029e32ba777c88910763fb44ee4eed8fc6207c413881d104a206c25c8d4a86e716f42b9867b0c7a198c33284f725de0294706801706e6063c5874cc390522a2c40f441f803a107a026c1a70099318e0e98f9e85db0ad468a8c2305d90de60f583788d0b08e4102466b853a1a143354be38cce330c33242a5854a2f8a525c67f053a30146398c630b76292a4cfc99f19bd3ba668a84ad08e6267a767c2b7103d2e665cc8da89d4f12bc4124cdb809608e45398a7b18391ad666d86b48e1f0cdc75346dd809630aa163c6dd0e1d034e32584390d1d02f6128808d087a003475a810701a625c464c80bd12622f548338fd1058e180a760c55d1b753ade484880c9d6b00149994b5996b2244481b4ea9895a275a58ccb1910c535d614e867f007635d43324ea78bae1aca1dfc10701a6184432e83be98b719f462d8ea7054a1842719c57714cd30d61288f5a832f21cc7198cde821b0a7409c85c50c5a065c086493d8cc630d433243e58bbe1a0444a426583d216cc7008265127a02941f24ea78cca199c2e48b268dc317243704ea39892192c12e844914aa0cb41a790349d43155c3094d9d8aba367274ec3371c793a5674487b3189d39f60238c2a9c630f5c2694e19888a10e443b8c7f1111382633f8bb486f307a40f68fcb1e41081e2bb82070a420de40064df58136378e1868313035a077a525c0a304a23a0c08646b58b66099433180a5002e063c52586b49b7736743d98ac49b5315845ab84b10b6607a447c851d0cd2419c0358cd899b7) (q (ReplayFast.packedGroup 6 0xae410d891114ad0296289800b0ace15f42a483730cf605844158811108621b445488bd023234ac15b8def117e1bfc72885ad0f72199472a8679014a22cc2eb8b27030a23ca0b0c00b0ace1f64005857d075a0fc40b088051e6220da0b0c3ad07e2140c005857d1d860584797880082c3002c2be8ec302c20adc48484390a26002c2be880d19de2aac40183ff098a20221f8c00b0afa144c3ff88271036207c58d881d1c0a1314414842710450eb637e87610a06002c2a4850e844b1c0436781191f410586289800b0af6159c2be8373044a13140b0887f10f221ec4408f0b0802140c6a34161844a1314289800b0ace15f41b9867b02c2204442c889d108621b445488bd1d9a0cf4381923f0e863ee47a48e51091e22ca0b0c225098a002c2b3857d02c2214c4128867107a202c7c1889e82c30894262800b0ace144c2be83730cf60eb4416885b115621bc27f915508020a0c37783430e321d1c1348fb902c239442d6859d08e23de21d6c225098a002c289857d075a20dc40d8801106a20fc2008f52875b002c2be8513044a13141d6833d0a063c543e143ad8eda26041d68401104e1b2c42a43ad8ee61d0c52142258016159c289857b0afa15241b98ab7044a222444788771012224441d910302320cf44f18740844b19ec1128e0308e2144c7cb8735121a1b2400542258016159c2bd857d06e617141b9800b0afa159c2898ab70af615a426f8447156e14bc2de82250f722f741d69179092e0fc4455886f084e22d22e2c81110b2210c436922f117a29ec58d45bd913a214c412886710163d4c44f456990fe2084427880710c63d4c440452f911e2144404889110463d4c43245138016159c33d8f990011137e005857b0ace15f41b984df08962adc70285131af6218a289c34109d6087428987e30fce1f843f487f725e62bea289c34114e61cf44c084ff0a0612942978a6f100513ae40d880110761f9498b883885a70b4c41f44df801615ec2b3857d087e4594262c67b150628da24bc837103626dc40043c9809e04f41e4844f8fca20dc4208473152d109e2398ae887930ffc7dc8bdd12663cfc2398426827b0e1c454887b101a1fc442a883f027a22aa169c8a910f6203441385f71115085e4118865111a202442887ed13ce085c66b4221904e0ffc411421d9cee20920ffc2b91215062e40e885110b2200c4bc884e81631fbc3fc87eb23ee1fda02cc84710ba205466d87f8801719ec0058e031eaa01648fd82210cf6192c1168059031604e4005866705420a047aa8e030b5a16841b980b105a610e40ff843d185a4b942b4821d0fd2207c26f8864843b15a42ad85130ed21be4351821d175e3b243f342d3816219ec325800b0cce3d5402c818b0b5a0dcc1108139012e0a8470185c30b420f24223824d2142113c24b82d30e8e208442788070c02218a24bc2ef156d113e1ce850500362172169c75b0f6e0b4c2ad8b14879319ec325822d0016199c1408f5500b2062c2d68373044204e41508e030b42104c1e487d7156e0974109822d0a0a113c410884f186e1b1c764444f889e125a1e4c2210792112a227c5050ab6258c4138bb9104502c6110867b0c9608b402c818b0272002c333809705420a047aa8e030b8616b42d0837317ba44dc81d90cd180e1414058843907922adc22784979012202c39b87fe889f113c15a89631039113e3f4881f262e21921e4c67b0442002c70183c900123b6c2768a168163433489b844b03fe15a424b844f016211b423483cf0736132c1be4497892e1fa440f8b4110c9125e25682b510a234fc3f342218cf6192c1168059031604e4005866705420a047aa8e030b5a16841b98f99086a110421f8443044244dc81d90cd0a0a113c24b88251016214c51c8866892f40ec2828401092e207c3a388fe892f0ad43e4444f90d20ad442a422197e2088433943ad904e36d441242d3901e071c4054221845a3b5210ec829103a1e3440f4157902a201c7ed880a80b319ec70d818b0016199c57c8f551c060dcc0ab844100b1055e1698157031604e433d800b0cce0a847018e1b17ba16b469e8f55012e0a042e182ef043a1b0c2278869104e229c63b87f0843b19ec0058e031eaa062c09c86670542386c69e864b045a2f74169822116fa0b8410e42f58dfe3f92177c46d08d20f3c34e42d382ae19ec0058e03087210fc55b83c9098e002426284ed124a27fc0114157831604e433d800b0cce0a847018e1b17ba16b4325822d1a7a3d541b9815708721b8c37788e90e8e0bbc5cb81b682af062c09c867b0016199c1508e031c362f742d6864b045a34f47aa828106e60b4c21d84410d1a088417787110dde2f6c00c815716e6300c25787ee85df23a43a384eb036d0b4e0c581390cf6002c33382a11c06386c5ee82d30b5a192c1168d3d1eaa027404b82810b420dcc177844b04420bd47dc89a11ade008c0ab86ef11d2087410d804702260324215854282af0e740ab8505267221c217ac6410df20bd40ab4221906e088441a42f593661aba177c18b0cf6002c3338e031c363d5457c837300b104c6429885910b6215c42a884f09520fc202cc419160a377200ccb9f1069002e005818b0b8a2ca447e83730b5a289c33d801900b201ac0ed8e1b092e34f4098405986e6062c2d685c511fa006459485a100b211c47dc8ab70d5e) (ReplayFast.packedGroup 6 0x134289800b0af615f41b9843d0886223c43b888b101220ec4448503067a3c543b987431e92111c4464071809a002c2b388910886015e02b800b0ace1f6202bc05700e2034633d869880e3015c0f4804d0122002c2be8373111e202441d87ed1f7e140c11c90d51265015e02680910a26002c2b38057105a21144488435079601c202bc057009a0244005857d0a92140c06888090fda208c7df823f1231034602b85030122144c005857b086a034441c883f107a0cf425c8af681a3002c2bd843500ae140c048857d01a2201c40587e1067a012c94540d1801615ec21a80570a06024408c80d110f220843f5804b0462351c10f40d1886a015c28180d10fc6129441240d18016015c28180910a9208c408c891880af0134005857b0ace15f41b9882b102221fc45e888f10861fd421a84f3113901360488513001615ec2b3857d0a920dcc201804d00ae04340688e051a0a08a43b6813905a610e40368fb90806087424f81570972016461f84ea8273111c068c10d0016159c02b804d0122144c2bd867b027a04e421e825917e2034433184710bce01c4981882c82730dcc005857d0ace15ec048810d00da04f4281840300ae144c169804d0cf61d6c09c876d08e211cc6028a0510f904f608680570a260dcc01b816082730244605410d801601342be83730cf6094414e810d0cc904be3a3875f0d9101b645e81851101015e0268247001619ec06886650cc6340c33d800b009a091c06886630806144c2b3857d00da10f420f893d122e0e9c09c812f085a015c21780231b920f64313831082730dcc00580910cf60134123856701a2198c23882cd027a3d3428640d18b8618b44c489ce80db100c02682470cf6002c2bd844b01a204e4036818b027a170c31689890625062e33d804d048e002c2b3809106e60c3418889890c5a245c331859708e2143209cc0d1009a091c20185130016159c2be867b0272198c49e813d074e04bc0e9868282730134005857b0806112c09c80df001618b40268247080615ec2be800f0cf6303457c8312827b013420185130cf61994331893d05e22c22068c04d0cf6002c2bd84030896144c5f88567048e02442be83730bae1874313866308e204f406885f31f72062c09782b112c1062e036831105623b8a09ec1bb0372318c036822a81a3008c02982cd025d0136005857b0f9a013409e818b0a26002c2b388ab012203420c5c04d03ce062c21c82210cf6013409e81e90016159c2be8549044a201441b886f262a2132112c04d03d2144c20182210cf6002c2b3813d012215ec2be837317960f247008471147a109c227418b84420134201800b0af6062a110c04d027a07a40488513001615ec2b385490cf610f419c844717e20884112433990de219c28184b92051089645a889b0a060cf453b8a7508e2380445b4221880611cc588872f129a26ac68a922a827b07a4289800b0ace15f41b981e70279062e340844a827b22f442c88a910da210c76686ff0f72395434088b2809b100c0488513001615ec2b3857d06e619ec026843d027a20ac408886d06de1fd411d8e0503162d2c37786f70e8e260c7dc840908e2394209ec04d087a024400585670afa04f40c2c82d10264c5c3fb413d812202b628180a59a32102a026c0910a26002c2b3857d06e601344548899101a22ac41393170fe22b8c223875f17e226ac521404d8016159c05282130122144c2bd857d06e619ec09e8e051c062fc423887d7080a1cbc39a89ab121a06140568a77009a018499140ad95c6227a026c4050e5e1c6469489ab129a0ce46dc80ad009904f60058567012215f42a483730b7a12e409e882d10de204c4db885a827b290c3a0872312ad029604885130016159c2be854906e6029409e822117e2381425c85bc8443002c2b387d9001615f41b9822110da201441b8f31103d08861b98513014a088421c80368443002c2b380910a2615f41b982211002206c6e78e051ea645e2110c503001602442be8f5d04421ffc15b811912650886005857d0a921f0c7ae8119044104f6406883f115621a44138119044902462898091156e10f409e4225846a088611287a2827b137c1ff8221001615ec28980910ace15f41b9867b05a607a409e42218a2602441f881e704410fc62898091156e10f4098800b06e60fc42be83ad0c7e152411f896489bf02443e7407580ea222a24bc8ab07fe2242247c87b07fe21da1f8c8a907fe223a1d6c80d07fe2022098c7ed07fe1fc2048c435012102c644f8ad51141024628987d108021f4a038c00b0ace02942bd857d0a920dcc33d8071181e13147dc82290dfa1db42218e1501620ae411981ff1bc901c6005856702c202942a4837300e234147dc92a480e30294005856700e20eb4289857b0afa0dcc33d813107e211c4602822901210fc61b9800b0ace15ec28980a500e204c41d6857d07e104c615c813087e30fc4404838511210fc66b580918e7a061411889090fb101c6289800b0af6159c2be83731c0a03a45b580910b4216b41588070875b002c94c86fc830b201c4058a431025058605283731056210c1b9800b0ace22f42be8811046204640b0821b05620ae40b5885882c30dcc00585490ace22f42be8811023208c40b088b30a2622a433d86fd0e0225ac3b88c3f117e303c629888e82c338146828859117e))) (q (q (ReplayFast.packedGroup 6 0xa4004820b006a001404b82a78da2134a04bc0090ac244fc1c840358ac2001c23686d108ce025c01a80e519060d441534091805200242b0809108da1b44233809701ca320c153c67d09a5083e2b080051f2603f45898121124e2794786836d0c0606ac0ac420b801606441058b2f14f219a2105c1910052023456f41f791421fe45b788468323002c0148009011a0644334826103ee03041c58df9164907de0c88029001215842b78d3b04c2063c8e7838b1bf10646005802900120e8c060856f0ac2173c59781930cce19f432292b90cfe063e0058029011a34d2060c0c10ef6337207bc3510a7d03061e8860324de00741be4029801612140fb8abb0cfe19f401480f7086a1e142218643088203041c0818f0cd216840c886110b9200f481784a7099e3f443b590c7231e1edc3de87790eb2271c77f8e36832312140fb80f70f0a03040c786690746110c0058191199e083c2d64191801603dc2208443001a07dc55d8643090a063c334878501820e8c2e781910c8e06340af8a090b420e0421a80290cfa19fc8e081eb03ce13d45ee8ebb16b2342c16b853c831f03dc22181f70f0a2aec321867f001619740c78525041612140608ccf0b5a2c94107cd532465063e050818f041e0a9a07bc02903ee2aec33e848500163e6c21a84430c86191c2208569065603dc04b893481ef12147cd852f064a003403d84170cd2184428d80850422001c7fc81f101ee056c6c490c7057915a60fb8441090a3e6c0058cb50da2246c233402983ee2aec33e867f090a002c439887110d625bc0148f9b086a190c220886710c63a241f187b90f7629f45658c570a5e21b42d18ea08a5f1214192832b183224d407b8057810a001a014c1f7157619fc005896f0cfa21ac4388873090a10d43c286430882219c06088631d120e041f187b90f6e1c8453e877918ae385c4368521135e015c01480f31c9a07e20fbc485001607a406e80e90cfa15a4439887110d610d40fb88671d121ee453e852f0f0a110c3218441199e00fc62b846d002607d467b8b068a5f1214074856910e2037433e886b001621cc21a8867095e07dc7cd80870a5e21b4535855710c607d474845698886037433e8569116e1214074800b24c610d422088a1184a12bc2728751129a07bc87f456980161f7406e867d03d2121421a84430ad21e144b38ccf099e354c2698f0503ee00fc6f6801116a516b601f8ded24c115a606e84410c86110c21a867d090a03a40058f9b010e022c2978cb508ce129c26784d31fa20f4c29f918f0f721ef457387591c6e1d342d18a6b13823c7229ec8cb114223144418c25218e12bc2a882e39a1a0b8a297c32b0c223d4227ac0070f0a2c1c18c8e7281bb38d40468667088623e406e84f48a27096c69342978cfa0a5a286c4d719de44ac4278ea910a913fe4028d7910e113ae2ef8e9e89bf149c40f87ff1926131615b82048953084c2938ec3056e0a4c0bb82891f7e046473284771019127e15b86711b9a1ee2227c5771f2510b61068ad088573acc6774427857232f220fc74914c90fc6482887487cb451c46443c9905e207c4188ba910550ece23b8bd687630ec43f487250fc50ec61d8823f047a20121d8c81f04821ffa1d3c7e31a4a1f9a1b9c9df09d2206a09ec13d116d0dbe432881f1a6621a219cc841101e22dc6bc88b8827b04f4449432398f21022178c7f922261fda169c9a310ed0b360b08229086a0b3432186b4859b08a432182648453058421a85b30a3a12c45ab906703d233620b0c43b086a1f3c21a8091001205841ff87d282c3102c21c87d5086a024400487d312d61d4c21e800b08e605843fd87890fd505867048091087a0034112816083bb21bc3fb88ab118e224445a8497110204bc23981dc844b079c8134221908206e45ed898f121d087662981dd8766152a0dcc9df25e6207a0c5c43d06c2409a0c2cc530fa5058600583ff08e612b475586b710e504f662988ac825f22ac61388b4812310d404881f7025e001c6bf81210dc904be04881e9086a15dc21c806b087a002c00283510a7e10ec0f7858d01a236a42d98323145a2a841d840d19fa2180c00f8adc812338242bb843d086a002c04886b30b1a38f4493843b16ae3f4421980d1021b00b400340d195ba007c2e04091801610d42bb843d06960d44498810701220d4c569800d264203ea048c34b086a15dc1a88931020e35fc0038353087a10e408981270a7a050c6d7842b1732002c0fb802f17ba3fc42ec87cb012225ac4c08bdb01a2414c03a8dca81a3034461683e31dd21fc44138cd1107d034642a8c5310a1024637e87131b86277c3d14057801621cc6698804809b079c0f68f7f1e59002e33d8057009a002c60783730122159c7dc812e809b01343e7405780ae079c08680d1009a024400585670afa0dcc21a852e821b013426287ce81a301340488513001615ec2b3857d0a920dcc33d80d11c0a380c262888d111e21dc4458891111212a47a48503067a2b6c39e85d70ec2319c49e8015122e0e9c31c81dd0352166c93f40d18f92043402680910a26002c2bd85670afa15241b980d1111e222c44888651112140c297813d088e171c446413d9112112c1f28bde81a3002c2be80d1027310fc677410d809a0244005857b0ace15f41b9867b10ee1a642b440718972203202bc07100ae) (ReplayFast.packedGroup 6 0x59c0c7808d017e00a480c856f0bae06442c6812503560d1c006815d045a095c5ee8dc70f721edc37986ff0f4e49c48598bb111be2e6a0c8c0090ade02440468edb0c06007c46d844515360cc4235418f801215bc04682d513c2007c00e860281a300142b78f7f01ee16342a1812701a1059e01480db001202fc2b7808d02ce0d1c22540ff81fe00aa0b3d0190a8614fc09385d700561d3c07f812b937242ec44b40ffa0322dd428290fd01fe0a1c4148ec7104903fe8948fe91815036e0048029203202fc2b7808d000e2c4c09089270a82180c0d780db01fe0d2c0f8802b0256095c303412b95fa2a3c46b9081172103fe004856f162604842a08603035e00347b240db887200242b780071626111409540c188c2214a05fc0090ade2bd412981ed017e03040728bad0b82112c1b883471dca001a060c00915ea15bc6fc8091001207b46fc8005017e2bd42b780291d5e26b46aa844a817f094c004856f14ce2bd4277844509f20034772800708ce02461c580c0805f3f4c017403590ba2b5c42f402ba03200d40158fcc806b436c3db87a7176226e43fe884b005f427c4ee88a480573f4c32987a5129a00ac2578c7d2676215a015c83d1142214c8a685db146900a6014802b11fa00d401780db054602440818253042207b47b74091805200ac47e802f01b600d424580910c92190c5064091805200ac01780db017e11fc238800b0012023407f809082970084707409183d637e40f38f2d068e024410740ff805e036c0148009009b07ac026402f8056122423f848b11fa002c0148009011a15842e4851d01fe160c01780e50296170421d8315144900be017831524be1702017ccdd000e00bc237414b899e03947e885c10a820c5434b812c81b700a404687c9031e036c05f802b08fe00d40058029011a4b94113800902ce064421d81f70bb630b40a58dff12ba2f6a0fbc8b70ff2339c4174191a5ca4cbc5bf83fd05ae1edc3df89810eb61a8c5ed8505073a33543fc418f801600a405f802b08fe00d404692e508e221c4432896f0a0a18c421d930482cf2f7481d82b50bb61a5c7c2863081b702fc015847f031d02fe01a802b091211fc47e82610cfe26240c6807304a200ac23f80350cfe12244c488fd04c206340398247001600a4004899d1422122c0468b0501b6159483d80bf0dd215b40c840bf98d202fc2ec40db97d22d146e4801f0bb101ce189830b0172372201ac02b091211fc47e802900120234224803502ce2844130867f087a262454d818d06260c2c03980db1e7a02d40fb82db20f62c1426785d883ef0b2c0f981f111ce001a048cbdd05fe082c1fe87db012207dc460420b90f2227444d820b1141059e015847f0892122c47e8471001600a4004808d087a059c2b085c90a3a289418a85c101ca497a0b3c20f02ce22dc61290d71d1e2282107c86511122944428888d095e267a0b3c16710e6217c4608fcd1fde337c2828c0082cf176c3188167116621fc42c8fb507c6267a0b3c5db0a0a4b54282814b02ce302a105d1b51145025e1078846806b00ac23f844900520234005825904b6093412a8bdd19de0bfa015c02b088e00d40f38035005200240f8802b049a02340f980971b5e192c105846701ca394a105c00b06fa030204bc00b0052002404685610c86199c48f89890542082a01ac02b087a00d2048c09117ba1d7c4a68d0081232f7458e8ae50366282404885db1bfe088201ac02b0892002c0148009011a00d4289867f17ba025c1778fef1fd20b5c3dc8ae706da0ff41ab88a086db21dc5b4888f0aae0caa1abc3fd14550bbe0058029011a00ac22480970fb60bbc00580290056002401a8513012e023433f87db0fae07de5ee81f70a0a300416b42ef90ae217c42c91b5109d083e4218849108246d441c40978056002c0148009006a144c33f825b011a0efc10781f9005e11b41be82ee806b00ac2248029011a002c01a8a1104c219fc50485a113d2025a01ac02b0892002c0148009011a2f7401a856105fe33bc1bd8eb51e5a07b46fc8319069e394a17fc85d10ae217c4268803109e176c68087b31b3900d65ee803510ba217c42c884d1752200a01aca09006a230443688b3190a088443f403597ba07dc16b8091006a1ee45d1881483ef232c4248fcd1fde1414601403594120b5c04881f70f761efc43888b7108e2b2c3518235038636ec306861a805700d40f6802a85af340486b42219b7620420fbc5db175218c2048c86310fe220c5d48806805700d4015802f08d900ae17f80910cfa00a4046836d25ca00d4001800b00120e041be926f07360f3c1e68469005610cc69a856f0a8a044c0938bdd06e63fc411082810cd216841ab82d703ee224a1b9c00b005200240468bdd0d1a2dfc69a856f0a8a044c11084af06e6372a1bec3a31b450db601a8029001202340f981ed005e11b423482ef18c2004c478409185fe00d400180290012198c1b6856106f649e4308864b03e63374048825c86db002c014803500060bfc0468df9123d0cae44a8a511076196459642ff801600a40468a1104c219fc59786671312082e48b8ade832333bc42e885710be21644018727109d025e67782fe806b00a40c8808d15be00a4004820b0ac2064401a80e508cd00d601480090322082c01a80050ac2025c21d80f31261025e0c884670322)) (q (ReplayFast.packedGroup 6 0x3b942e5868f193202240af81ed02063d2c0038091012e106418a84671fa2051a04bcf4b007a105400b88db07f20bda044c1d506023d2c5a18141042237e40488e72807f00ac2218441001a10d42b7803f04ae0224093856f005610d42208443001a00fc12b808902263acc21a8029203210fc22080ff017e0494095814f0aae1fac43c88390e5208cc04b414f8fea321444e8fb5108608cc33780978096025a095c8cb0ff623047e688a3109208cc2828b7b1cea1d842884125887e110421a812b024a232c3fd88c11f9a228c42482331cb22dec3b08e74825721fc4418be70e51049621a843f0fb6176c09288b3153a2272092c5db1cb21d7c4868761129a1eb43c38a6d0ca2184c26c87d481ff406446688c31372233c7e988870aae09b205fc831191620ac410882501fe20a2044cd63199500fe01584430882003421f84350ade00a40448d63006a02fc323803f024a04ac01f4149924a1512095c00d02b2075c7a585411832150c49283190da104960a780db848a044400a8e0c807f358c00680db02b20444008803e81ff155c54e403f943a150460c85430bae000c18a803f083211c480c86510f4a25343d58ae7207a1ca43378f41231a3ed42ab8e5881b7036c0d581e081b707245a140bf8ade349c05f868e806b15bc1258034811300ac2218127087e10d43e380d10112207a068cca3018706e43f2881b047a20da05fc15d02b6358c0eb8110812f2a0410f40898fc620945d5882880ab2104257883c8057000422480090ade022402a89e1005501560928f0c80570234004856f000200ac04b8023088e015457a80890052268429f847d066e01ec05f40978002111c0048001087a00ac2b7808d0052015457a8097094e2f4c3db87a7244e06f44dc8861213e300a05fcbdd15da23d439e87b70bd62f4c0e38b611fa5025e00f80db160a234a044c02b0002002404680290bae022422385f9124a025c21e8dc70f6e1e9c913812a812f15bc093824911a22c8c50340898056000412d80090052349c223868e80ab0234014843d00a900ae000843d000211240008eb3088e00242b78029011a01540938d63005607cc27e832f011101565ce8b752032015428288cb2462224c212874e811315bc09381f30a862b2460c4055812e015444a836d10a101561058ec707fa31f442b8c0111c500ae00e801f0c062e745ba901913c2170404b83370e3e1414015914d229644a42ed836d23fe238a015c6511d8a1eac7f78fe915ce0d5c1b6400180023acc015843b011a002405f802b00922f74014800d011206fc02a822d0872235c91387ab0f621ccc37986a317b62d3c6c789f310c903064a68dc681130034044808d017e002401580490ade00a40ae822d0872235c91387ab0c9e1bcc9384089811a002405f802b00922f74014808880ab023400480bf005601245ee856f005201540ad8089822610e446b92270f561ec437f86a31b862e945a74055800200240a08f0d0c520f82024c56f049610ec0f8800d006b32cc0248a2e805702fc004856f011a00a4015800d006a092c0938cb3145e358c024c189022100d63e78035103e1f8c1ce88251c5a206a01acbdd006a1f3c02484e90f8201545f58b5a80ab0a2468b8e4716b61bcc450858710a5012641b92f31c1500ae01480bf011a1114015403580921ff2017c541029218ea015d2e511ae489c3d587a5129a435c28285a7005600bc9978850805f31b444d886713de2092015c7ed0fe63b1c3f74001817e00240468029000200ac0178571203200d402a80499372427c45288750092212a02ac055018225bc11e8b5a806b1fec04487fc805f00ac00080d10052406405f808d005e015406180ff006a02243fd4035806a21cc501885e81ff21944288659056a3132061c86d190a3b9c42c408981861f9c77387e8806b02242ab80348113218c11e8dd280ab207c6458ee7103900d601a88671406214a01ac3fd132e2914397850511d207cc4388b1f0e7500be80c88c31372225c467909f110e155c522402b800202fc21c80292032023411392e511ae10ec91387ab0f5a2b9c56581b305a60f8c2ab86130cb2322c06189ef12dd000606880090ade095c0178055005600d4000836102bd00060018001017e02340148111002a004475f839b15bd0156345899c8057034405f808d005207cc0154035805e095c0688001017e00242b7802909920d4c21d843900aa41ac006815f24aa0442017c1cf02ce1a2c18382f901a202fc004856f011a00a40f9802b08762eb401785c1004610bc04480c8805f00a404b8b9d2032002404683530a6614fc83585d708d611c482d903d0f560ae45738034805700ac07f89b90ffa00bc42540ff81fe478a0b3c99d0011036e001801f12290346046800901b603440028167031e06447868113017e00a40bf88cd0ffa233c42590d11066176c1fa417f811a036c002800901a2059c0c7856f0052406405f817f03ee03065ee8c4d018105fe05f80292032172c004856f01b602440688167000a063c0c88f0d011a14fc1a381251db605fc0ca800d191606bc0af81bf03ee2f744b788df09d236946c741f78d16266a0d7cc8b0ade3d1c0d7896f0d16272a0d7c8df051213a454f4195811a00a412b814302920aa45ee8195203611ac03d8de708c231347c48c8a8323002406d80d1000a) (ReplayFast.packedGroup 6 0x3e943d285df0181092643483ff10c9090e44f8553101508a652c8a7110c5089e4138e7f10a9088e46788c91162206445d84c1110d00b6016805c840f485488284231486012c3f54079814e3e9c03c41f797961fa44028239106d07ce43788670fd2201441b85d110c506f644b888b10a21fb443286d7111900f60f4803c837312e441e82b710cd06d6323850081c720644048f071019034e464884510de22447d283cb1de100f62d980071a9e16d42d585a101a600f407182511272422c0f382110886146c20c8471092210d45f881ed0d364482071c0d3000e16cc2d581e70b422f7421f868f1c6611042218ecb01c610d480786ed0f721eec2ef86ff15962b3c78540e3918e216c45588130fee21bc45a81c305d9034e2d980070b5616840f381f317ba034c2a48577010606646ab81af088e06d423b905301c5034e069868f1c6606e432540d383ee06e406984450106111c0de41f784a6041c223820683e716cc3ef85b5127209440f385b3000e16dc6a785ab0b4207dc2a485750aee145c108809b1bc61a2c6ab86510f5607cc110c813101e205c403820b13ad07ce3e38a7d0e66355c32887a5129a448403a84091b3e18fc0f941f784a2192c3458151031607da107c4ad1155082e40784ad101907e63f984ad0fe107de6ab86510f4a25343d58a7d0e660544890843b00ea373c76584091b3e18fc1d681f3892e22bc2ef8a8883db232440c87fd21a2212c93e868483af233c45288c9116231fc44341bd9d962f7483f819908ee06d47d241b9845a09441218bdd010606640d780e308ee22bc40685530369038e7df80e2836b22bc406885510d2177c68e41af9f4a22420ccc651207a1eac3d889450dfe1a8c7af85df10b6211473d8812832b177c1e541519aae2fc455b8085028b448451f90d4810f0c4c0ca830c810b403c6ab869a810723243738a8107c900c664088ae800f16dc04381af0062001c0428024800f00c40d780870b6e353c2d580830ac202140f68151028a00cc128899303d6001c0f383970b5e44b4729844b001e2f3426980bb014601e20a2c5b7010e00c404281ed010616cc2d581af0d1e051c22585af22b904568948e430d2a2192042c1bd1bf1020e6fc8397225a0d447fd80559dba0b3a018c115006216dc04381bd0d2e3d2c0d78d4f0ac211040a88bc103f2021485b8435028a134a018c5b3035e021c2d0814d0062015203fce791cc6208a031d045101101568048cef213644a48af8e62806316842d98087035e16ac08a8031029a16dc2b08151089a353c54c8023010601542258d7f099644b42378469000e1a5c2c78471013e00b478680c902260ac4031883310961ff46d882331321018e32887ab0de6066432887af0eb21e941a187ad15961eac37f821b0446018c3f187e70ff61fac03f87ec80c708cc03188311ae220820ccc835193a206a02ac5b3035e045404385a1006205342d78697087606640da811300a906d67e990d10ce62a04859405580aa11e48a684af0369015632887ab0dfe06e475384af00aa214c3f782b90466086a0dcc6510f5606d467881b8833316cc08a85b7010e15840a885a11532008c2d78d4f0106158c2eb858f0da211bc23884a70cde1ee43db87330f4e1944921414d90ae20a445d8ca11cf100c60d780870062112466380310b6616ac0d78087029905461ca85fb1cae13f20a6c7dd087a402483284af19de426c894884f142a3172018c1150b6616ac0d785a103ae00c43ef41459a9e020c74984690b1e31bc35940318b4216cc04381af0b5647842da85b71be6353c0a6888d087a096c28984491afe226c34780df02a2129c89689311832001c0a28031005a01e20a8c7a5129a1eac39f81511d3a33920a6c5a10b66021c0d785ab23c21ebc3ac87a5129a01840f98851112a10f4289844911121a3c5288b8d1a0e12bc25e82dd19d501fe23c83e3150e139c25a84b300fe178c15d86170332431203fc8d917e6053415a807f20a107ce2d085b3010e06bc64d91e083af20c44198829104610f42248e6308f23a9c63a882083ab13f407d41158b5604543ee41cf8886002208ac0090b6616ac0d780870b6e353c2d08f4b037a10d408a885b119224ac7e7829f05721a5c4224115888204542ef88bb1fa622944438c1f1e32329a08ac1150393213c42b892110a504562ef8441022a1edc3dd87a7159639e44818e2f1041045633788e3094e11a421a8085022a0152071c89521aa20ec0718890837b0e5c1928e4e836b214441190d5036906e6412883d10a60ae40dac287053d06be2db901b1a9e06bc001808508d23f2421f84c3098e00242b0844508c506be2db901b035e001c71f83971db610fc0048561036a0b3a0d7c5b7203610fc0048561178106b621f8008810f02346a780870b6e3d2c52f846c832b06b47b54191897231ec6da418f867a10042838cff0e1505fe23a865682cf314414a88fb1881053e257872f12d625344da8753097e069c67441478ac2301c78b85610892110c26e8ea3185e05f2095c22900510496002835114a9040e06386e881ff025c2c040bfa0323ee4863807d0d622a744634097805600fc0448435088200a43ba91d52032431c20e807d0f7224a404888c11da2231a048c9210aae22f2044c43f005500fe01580290ade110c220843f001a00fc57a8a6704a6))))) (q (q (q (ReplayFast.packedGroup 6 0x6be08c81af176507e6239871c83db11dc5788d4083bf4c044fe41d7847613120e4c6f31a2d045632681148383100c64841af84721e820d4c41b040d06660028464832b12bc74341518a0e29d20a2c005143d038e002844e80672bd4019404f95ea013a069caf3005102ce7c2869680873c6c01440038006010a02ec00300b901260f38a53009102164488851076a2d3201ecdf110d100660038d4f0b6a16cc2d585a1007a003c05980e3028a006446488b1112e229493e84b91bb61ee439f91a9088a221a00cc447088a0064350868b010a22544488e1911150216060824f104e21a446f8065a66e1eaa00ccab700ca006434587dd1786034c04288670bbe1fbc41e82b705122edc338406591223914444401980ca0064060c24f113100661588ab7010a095c070830d05020a3c32987ab0de61cfc00c8207057212e441f40658062030403287ef0fd61fdc0c887f080cb093c4558899107e21ec03282331216154419e83db06ce1c020a2cd5717e21f7c32887a5129a05440a287ce82a338a445141458f561ccc6ab8a4681c716cc3ef85b3000e02cc21c85ab0b42355c32887ab0f5a1ebc3998acb0eb210ec1998d9f115e22ac453887b0bbe38ba059c435087e110400385ab016622e445388b510fa31fc44d40b38b5616cc003844103ae2fc42d080b308ea2d7c3d587a50f5e1cfc4a6875909c2110400385ab0b42403c33780e3118e221472588a281c7183c0ca40b3915e22ac43d892111310276418882d104231fc41240938aa233e2042c08509722b844134085a17a1ee439f820680f319bc89e9060801f16ac0078079007a10fc22081ef086a33bc64681c9225501e600785b3007a01e40f7900880f3003c2d98007007a16d42d585a100f220c4413882d19261ffc41184771e0e40f42a987ad0f4a0ac4565894d07061854337881f037e12b41238edf055901e600780070b6616ac2d08079010a02740498d25115e038c059409d892e22ac0d7809c8127001c2d985df1a4a024c071c3ff03de2152059c477013b29047834093887611145f88d57147e19ba042c00f007a07bc84d4079801e001c01e85b71a9e16d42d585a11d9601e444a88912136222c40488770bbe369c24a8865111a091c34580e1051e378a03cc5ab1d96003c2d980070b4201e4042809308ee3c1c3d687a5159625347208d250fba02740f78802813b177c1098da70c2a070472084bb1a4a40f433780b30585024e22387f0810b1684003800f007a093c406823f03de089a03ccd570ca21eac3d687331596367c45788ab0126229a02dc7eb0fe607e462c400f80b611042d085ab000e00f42d9800f00b601e4222843b0109016e00785b3000e00f42d585a100b601e421f80c1013a0a2c45540c1904e324c35d8822813b265421f86710f721edc37f87a701c6111c95689090f8d016e00785b3007a16ac02d807990662324425881924fa096a02dc5b30b563b2c0078007007a168402d80790ce61ee43db87bb0dfe1e9c565809d105222d44208385101d02765af88af1156024e671887a80f3001c353405b9aae088481e865119261eac3d286ff129a19cc6e782311212361a007c0c10b66001c01e85b71a9e16d42d585a1056206640a8800f013a06a403c828f03ea016c624832d20ce0c54049814503a3191c184409387f6355c2d080cb012603643da81750b22008c1ec84a703a2194446788c9110e275c45d41d18f5e1d6427187d483530274007815103320ac4060803d000e353c2d985ab0d1610e4070814521aa07440f641458b6e16d42d5828f03ea0c3c62481df1aee06a4833859e813b003c0a881990562030401e80070b6e353c2da85b30b56168428a809d051e088c070868b0289088e14785a11aae016c7dd809301b21ed447b81750b26008c18d834d156e3fdc5f882230ca23bd43d585df0e66037e097889080b7355c0ef8d770352008400e859f09a228cc1c0805b156e3fdc5f880df0447088c45240df9a363bd42ef88aa813b0ac406f809d00f203840a2c6491bc5027606f8281094602740a286490621051676581bf03be008400e83f7028a359c21c84d4828b32348958d6903d9037e34580799aae33bc646850d10ad003e06082591a9e037c0a8800f03320ac42d98007007a16dc2da85ab088e10f424d8d5717e22adc0a2828f00f20c245b381df03521ed20a8c449007a15d412a8199000e16cc2d585a1088a10ec0a8425583ea0dfa0e8d169074e419441a885508ee1a920a8c15103d9066622085ab087e001c2d985a11d96066446788c9116249f444388bb095a363452c41999d961f743ea8195832a220443d85df02fd06560ca84751156248421a8898832b0f8c3288f370f5e19b457540c18b6616842d58007007a030476581d1032a0edc12a8f41231217342ef819902fe10fc4354195852606544a2886f103e201441b825b846208120cac7dd032a206c40088450bbe369a0cacf5d032a137c416419591be0a243d2829f129a19c421a819483a31f740e8829304b6098441f881b100220ec76183b284c309842ef87d884c3096c7ae903d035e12a426f425b928a21a46f8903c83a30edc12a81d123110956767881a83a31f2c0ccc5df056e074440040c18b5616cc01e84410b42001c0608d37007a15d462480f30a410306895808322862f7484d86530332) (q (ReplayFast.packedGroup 6 0x3af2138c0090ada0d820dcc66f037219c20e0c3ab0fea210c08f889c8107111400780830ada00244d4829d0cfe292c1528be280631f743ba8bf11b5600c45514083801e00ec21d844906c2002473383a5156e079c5f8877523aa0ea40e08a728063355c55b87b70f4e1ee439984091426225c4458d41111d003e013800f089200c421d8271010611140f38bf11aae2adc14f918f0f721edc39f87a7033e2ac488a8846853f20644678897119a1ff445888a51192212c25c811f15b223b2041c083006109c60188083001100c614f8027001e10ec13884451aae06945f880310cdd0afe45784ad117100c63dc87b70e661e9c09e8ab10fb9003e0078031053f02348fd40318062003e2ba8083001e147c28e810906f1020e2ba8360806301942ba8031010604743458292810715d416b87c903ea31241b58a5480cb10ec03240318aea003c01840658892020c1d88027053e069418f808d04e201944188823104a209c3c7882f1b7e1d9478342719162233c45288cd1b7e0db43dc40658672019444a88af04e221ca032c065007a21a44328871148e0afc6df406585120194449888b0b4a0dc46df406580ca0a248c38da111590ce655b888910ce226414483731b410c7e0d287c920120c7c3ee429f867215d414f808d04a90a7e041802706fa1f24804829f21364194692882708ee12e476b437d83de0ce21b9c7ab0e664cdc53f840c86e31ee43db87a70ca60db644b933711490ce60418449004e15d43e2825d1a4a1f240468339006200646448e488063147c018851c8673009c224833886971fec439884922da228a0dcc1b90b990ce622281a51aae26f421d8ab717e246b43dc87b70e661cfc3d38371033e2ac445b40838aea009c193836101050c9e644925c810707a422481f7004e00243e4808317ba0814222843b1d622fc476b4205900a20dc437894504090c7e14f9081067100c63cd8327063e0d2a013c43b0aea009c018837d034a11141b6844906e60dfe3ea89d10f9d0df625885b30f3614746af859c86e72fc455b8373114e223444d837b99e6376a1b9c66f057e0dc633787bd0eb2138c2028dd686db0db42228031004e15d433f8b6b02d60a440748947023a10ec2e48611056211c404f81a5156e2fc433c8de30f72096439986ff24b63e5c41188890bfe1fb21b6c02723f50b5e2228cee8063009c069807e804f15d40f48031004e00a2018c5750076079c62d857503d20d94224843b03ee2f740188ed505ad0d9625885b32602147460a8327063e0084078834a8383070439e436183ce14ec6fc435798721f221a9c7070ed90d363458cee869716642ce83d107310ce615a8ac51a4a1efc3ff86a3188909c61448477097209c217dc3391169090e1218ff481cf19fc128829d06160c4c05c82fb01cd0cc6452888915de2272197c52101de3122196d19f1a290cae524860b16050c46442887b110621fc43c8d09060f10045f74217914e22dc4598401127501ce5948bd9031a01ca0d2c7db0bb61f720b6c40114e5053633e8ca4824b158409241418ac21472071c0e30fa5048e2d28c4e81c7254405e8435087210ec3e680e314a2225440483330aba32fa071c3ff080a25ac3a984ad058902f63268435087210f421d8eb1011a02f48a580e3230a169409181a503ce0532091c001042e11e43ea40e3887210d421d843d00023ac404687c9004a013467740bd886a10e47588025024610ec21e800100ff023494940019d6202343e480250c9a11c42b7804923920ae4000807f1d6602f401f80e31342311c0a085d711c61ee43df86f30d462f6c23c8b3e828302f401f8d6f0ade26840118ffb1e1203dc5ea90e9028211ac31b85bf19b902f62b78a990be226847fd896d004501fe32684711d62000404687c9004a01248e482b9001a452c05e8eb1011a1f2432691850b4a34040a6876500fd02f6758808d0f92472415c80250ade11c454c8ffb08d2119c5828395071e41640118d7f178203cc090816d1f66056c2eb85a904ae3132000c0250ade00341298af5170e1a3c64c80bd1ff64aec00042179d6202343e48025214a2024677804f112a157402691850b4a0caa026cdf9009a0e5c1a883770635069621c84351d62009421d843d0092079c23c88090fda3ac404687c9004a429441181a5050e08fc2b08255230a085c3ee8a510cb215742d28b38842f27c44328cd719721c520d2c47910121fb4411823f0c9a355c046802513d6085c2b381a48603092c69381270d1e32641118b4285ff176c70b42f7941202fa16dc2db04210bbe19e8bec85db012c19b8e211df10b6e4d88df885ab12645948611021237e41928522833729a40cd42d3814209fa167c18704fd0b2e40f882d10363d7426f42bb8802389a156c5a91c85099613286b48553224444988770aa22932094c17d0552008400e812908c62abc18a8c48855330c40be42a7905e141c6f542a38f9234943e242a18ade278214fcd25103d054e23a840102a6162476242958f8e10fc75981e7052733bc255428b8bca1ac2136c3d3079a119a130c1ff150225fa0e0c96b0381096e1448da083ab049c0ea89e084ab001c34b81830a3d0906059844703e2079c00680348443152c11087568477110c73442278b4a3a52111c6971c7e0e5c07282a6844309041b242078aea25620ebc5df03ad) (ReplayFast.packedGroup 6 0x37120adc24b03e205740ad81e702210ee61dc83e681ab1ab406a403583ce00d21a9c50306a62a22103c9e11c7a081c34b44878eaa1d4439f894d17161c3c6ed44818bae39f4115447f848e10fc4a58f4b060111f64f880b30882003a0d8c1b116a911ee0fa85611a8911b6012808d08ce1b4c71f80070ac23ab428e446796ba38fa186cebf1ee902d66fc82ab0da602d41864465901e12bc40544639f560e3c2334057800e015a15fc7d5045312bc3e8420f84522964403418997ea0afc2ef820e82bb056c0c4815c88c3354c269445f8cca2cbc5f1444f801619fc128829d074a380404f8be2886307c401a428d83e20a32195c753065510be0b0800b08820192212c5610016278471e812703de0f541158b570bd9024e53e873f0125108e6b6851e883b08e448443d1847207fc5408c5e876f0cf40a8438b90721fac43c887d0db2218a1adc4a708d62fc21acc04b0dfe1cfc6218db910d10c2600587dc85b719fc22182da860b2ad42684015802a1cc217bc00713f9077e00381de85b7039c4f4818d16510b462fd859e859f008400e8462819b2274066886685931f741f1878b14b10abe0108e2309f90a3e3f788670dbe21e2146c035088200320e8c8a90abe210a0c3c8290303207c40d83d1104905ee3f9889b1082012c6cd4121824215645144121902e153c463411b8fd6155c3ee41078bae2cea07dc4430882003405b8224818f031c43e40f190f2155444f40c78aaa22d205dc1211ac502de083825312e2105416d408b8072029a03bc1e9016e00a447b8005016e0074045843503de129c03b80f1018e007c2208443143a02ec368847108220ecc18d87a506b6253401f91ad0cde04b42b3811a817702dc47b801f08be2bfc20c817b002239a2045c08b016e10d403b80f1018e23dc23489cd08e2121c0f780bb01f625f41d987a5088603b406482b1207a41342eb81a50ace14fa07dcfd310660edc43a884b0ce608bc61e40bb8886017205bc8f708620e5c3688f4b02de42e40c98ab480ef23dc00280c701e2022c16482af00ee07bc23490b7139a1214241828d0f6a061c0c080bb016e10cc0e8830b0d121104321809701f5074618282570882192470680fb9e5a475417b877481770b24045807708d2120c3da90b703020a340e84077855e0b240f488f7000a022c05d82cf0da203ec1c5841902f60a3c3da8011030239a403b8308859f02ec164808b1e96120c14687b5030207460e88984855f0b2447b808b072e1b447938f4b02de1ed20bdc005003a3d2c0bd86d108322ad41c588f901420a3c15740c7811600740fa80c71e9642dc36888dd083223dc1c58397002e05ec0508ab4818f23740fa808b018e07a44b985770a32148c0c982ce818f03c404582b1018e0b44164843508d225cc23884850ac215d42b985771ffe31947948359209a1ee43d281e914fa3fe45688c56882f012c20b8e5b056e1f2a20bc8a7175621a2206cbab0f95053e0a78a4688132fc485e87b90e7e2adc3998bfb113622646298888880b3a2c44f43bf877e21e21fcc8250802209a1fbc00b0c9a231c28183f487a72db444841098212227a09ac1351d96362c2ef83d287eb230400588c287e70adc0258e471cb6209a0c8c2b71dda3a943f881910fd508d61f9880b023208d427543f387e6177c08c823516563d3c79287b90dfe24221f9c80d100e064440441d7917a21b440881d7105501c640580710ffe1f8440385ff14f60bba1f6c33d0232012c11c8b47149d0f9644f88ab0dba1fda1e9c1190cde1ee439f8a7d0a6218fc0d487d087a32eac3f1410f85c2043a1e7d15110d50f361da87b8877f218c5d587ea876b29f439f82ef16e21fd208ac1150ca10eb672c83ac876725f432843ad918626e428743a7a556192a1d2c29d1bc6344c189c313031a378a1d1c687003230a431983ed182a165a131c45904c619ca1cfc88908e6226a1cdcea710510e6615b86eb076d0e466ab8ab71ad61f3a1c2cd4103810e0e29f924d17062c021bcce1f10710dd642088bb11660ae42d4903c81b7071406d410b86f2212a01ec375007a238408541b9837202346e3424596ca09142cc437d8a420c54498437995de210a1b9c86b1d6622e21b8c5a314890db62bc894886c30adc6e843398d120f82194c4b106521b842d9851d26020d941cf90671652473a194cabd237d0c9e7a580f8863f19f432542eb894e41044b342d7809e03be3478b8681b7095c34481db0afa263458b815f01de036a138c3970da20662103c3190c3e0c5455641ab8b52223a085c88f08ee22a2084c5031139040e31986350a8214fc1f683f3035639ac09640e581ca040a082c4750fa90406119871717a1018e03187ec81fb260464e40fb8652318423640f98da2134c23340f3a422198a078c47b0901015e4fe81830d2e10d4079820713fa4c041ca818306aa110c3e4838f01e203e469287c50212040402b40f981fa041402bc01700ae42da078c9fd26020e540c184cf01e2166430285611c92150c6fc814304b903ce1038443001a27f4980838f072a060c34786470c8612148df8b0d126a19a425384cf0d2e03cc07c80110b32042c2eb80fb0226030c5ee8492806310ec22282710106003c16b83270ada00c216bc271088a2fc46ab8083001e11244de81e9053d0a960d2901916ea3b843a7429f85d6))) (q (q (ReplayFast.packedGroup 6 0xa7c04687d70fba1f4c2d4824e822f100c23c804f0fa22ff404687d308520b846d940e1822e10ec0ac814f08761f54201811f011a1f4c25680e10afe058c22481310cde175c310853e82bb1f5423c84030c9a0a920a7c43b0faa100c08f808d0fa60ffc070864d08f2057416e816307521dd4352814e82c710ec3ea8403023e02343e984ad0afe193423c81db0d1239842eb866f07221eda0aec43b022e056622480ec823f1f2421d87d5022e36643d5873301fa1edc23c82bf17a2291c41e411781c2100c3ea8449022e002404687c908760afc08f8eb3009e060208fc479029a0ff408f8a3f17c10536451883d113a2f442d492be823f11e408f8849179e210a08fcbd112be047a08bc44901c21f5432684030fa612b408b8eb3087604c40a681e9234620940f6882a829b12b43e48bd11092210c0f6883c8263100c3dc87b70e7e1e9c1c2819e822f1f4c224857f0faa11e4326811b14ce045c347411b895a1f8c40d8b35103d045e3ea87d308920384201804f0876045c3f48837081a219a08bc3ff080638e43e38e550f721edc39f875b0a060702070c7d5080611240708eb3022e046c0a687d302620db440d414d8876002402f81808263112423c84ad1caa1ef43ac8a8b06da1f8a08dceb308061fa441b881f009e00240c5841710cd045e21d80ed83f61f5423c82bf01d90386224864d0faa11e4070868f08763a0c15f818101db30cc56889ef0f321e944fb87ee81c311243ea82dd08760afc3ee847901c220f46798a1506562972070c47901c21fbc1fe814e81c311e46ac87d081bb001c0ef9067028103564cc844a81a738440088df4815302a411b82b30dae0352054c7cd08e60872052c7ed0fea04c43f984732605019e04d80ec80b31f7c2228059014a019c06a843f0f920ad433e80a9104226fc0148883091e034c440850718023742069c67d137e00a424787d311061f2415a844709ae2e1c4038ba910fe158421c925d143212e46bd40a98f8a079c33e89bf00521f4c00581a505ba111c069864b0a9210e455b81b90f722b9c37f873f01ba1e4407080a906b21ae2070c7c9056a0b747198e49046a101206ec83d1bc212e4724910481a71f1c116867d137e002c0d287c911c61ee437f82e11cdd02a63fc8dff0fe9019e05280590fbe111400580670fba034c3e48283056a111c26b800b087e037455b929d16ae0c7c0d2822d158a0af43dc87b70f7e1bcc38486a31a2e09a417487eb0ff21fbc0b18abf015103763e481611a49019e02c80a50fbe111406a843f0f920a0c0fd82b505ba111c006867d09ae03743fa887f111e1e5411e86ef1302253447483430e264144670881100ce1f4c0d68431087206da033c3ff00ce2c2c22891aa81bb1f2400580dd034a00a43e980e11f722b1415e87b90f6e1e443bc83ff08aa0bfc44940e180521f4c15a82dd088e19f40708e251b6a349469185050f72349c3fc83591aa1038607084391111038601487d307fe10e443c855711421ae41b840dd8f9210e406e80e1022e0904692411785060ad422381ad0fa6330408b80ad113d045e7128db50a061ee40e487f681c31f2414181fb05ba111c54680c30fca1fbc1fe80e1035a06443fb40e18016349433e8a0103f60b74223800d1a622a6405d8dd51e8e05640898a85167a129c96787d281bb10e414182dd088e1fb443b8889047a349406e82411b063f1a06ec1ad112231fc3e940d586121f7a052c05905ba1f7c22284470cfa002c0f4814d1a72037414b843f034a16843e981ef014a030c24f40678496349c45e8c7f143501663ef844500b207bc33e80dd0fa634e42d0814d052e10fc0058067014b212442388431072035441d40678cfa03743e9843f0bba19f406e87d31a7216840a6843f052e07a400580a500ce20c4410882f105603562ab8bb880cf0a5c21f814d014a19f406e87d31a72168422384d700ce035443187eb1d3611c43528a1881ab111c33e800b01aa15245048557063e095c43940678cfa03743e98297088e135c0338a1a81ab24dc5dc8fb910e21fe44ce931710290296447811b10c9019e43687f51d3611c4352405988721f7c3e5804300b210fc55b40598fbe11143e487cb00b2029402187d3088e019c3c9882b0fea2274421823303fe012c73840ab991e158421f812880cf1f7c22287c90f96016405280431a0a111c33e84d7001604742a487d7191e15840708879104a228445187ef1016227c11f8a9119fe0cec35e876d1416019c08b80ab01a903862b085490fa612e40ae87cd01c234843fc83b70fed0576153882c81c320541db8812814b010c21f910b08722adc07081e701490386128867d0016323c1d284fb01c2184433540a5888e210c3fa889d0756336c207881080b3010c3e98d05014a10fc8858439156e079c2a4850900b21ae44bd888880b3152400581a50f92111c25c840f00b214140ae40a5887e02920aec509162a3b8c15c8e3a814b010c052811b08722ada08dcd051126141400588950cfa35f43ad88090eda267421c82a8814b010c3e98d05088e002c1ff80a50ff21fec08d893a814b1f3402187d307fe1424682867d02ba26747dc80a482bb010c3e9800b1a0a111c21c850914120ffc0d187c5262e20542d18bb8818b0234004824b00561a5c093856f1a4e15ac1208a9908ce066434780c501ca) (ReplayFast.packedGroup 6 0x19840da402f8be234bc39585b1096e3b4c491402b829e100c022802b020e1a1c097843902621f4c004856707c217c4395825d0b6200bc80d84ed1c7e3da2097c4470089041e022809d0f8a111c20187dd018604bc004808d0f922f7407e86fd0f6e050c10d88e3020e34920a1c8430b522d6a097c0450fa610e409841078bae044c786402b808a111c04e8403025e04c43e9808d00560a8a04ec0450872027207ac47707fe1d2c3d580f4813b02740a187d308ee0ffc0a78403008a041c094844702b212e40d4873d0e7e1e9c3a480f58f7203d20acc045088e100c0a7809d02861f4c0838129104a20f4405889f0fde046407885e0820f01146478447026102760a187d3029e041c2b08573025e0274083929d095504be21c8044820f011421c8045029a111c10981430fa6053c09786a10d0e1f7408381591c9a218c4338c7f10dd041e23b881f104a12e4083412f82860ec43e287d308ee0ffc097815910ce12e4057ca47015e1cba0acc477085904be3e984030c9a097c84080fd06de1edc15a812f1b6a1fba0a1c4030286054e04682a28253158409440ab8ac210e4055814d8d1604720a1c045191e100c04687c90012053c0a98687088e10e470d83e10286175c0a68b32828715847c786b302860df20a9c403011a011464791430f92053c06e8009034a054c3db8dc7158a39320a9c64d0f4e03f44d3414f888a01120a6c7b90f6e1bfc07e881f104a1f8c8b6881a82631134098881f104a1f8c1f9881a826304c43f787e90fca0adc6c8413188ee04c412d870d0f5633c441e413190ce1a9441b412f847a1cdc3e8411f8fa611dc3ee8c130f5619442d4889d10861a943fa410d848a165c67a815e81db074444e407f8ade15840d283b313da15242b0897d041d0116022803301da3acc03f829281db00cc3ea87cb01da1f4c23c84ad020f3b5c25540ed808a00cc3ea847908061934004808d009e1f246779149020e0312057c94d0e3219cc33781a708ae116405783bd0585011608687d50066011415f807f01da100c0048ab70cde324c08f840300121eac39987dd0bbe04ba08fcd9909550436201804501da002455b87d508f228fa076c033080601fc07681ef054503b6326824b024e15bc693868f01da08ac05984fd01aa014c0378cc481db15bc09384fd0e3503860c1869680ff079c01940458066079c3ea840301c201143d5873300fe0612022c0e10faa11e421d80e3080602343e4905b01ba0112070c0330faa100c21d843d009200243e984ad01c2220444285df134a314a070c7d5080600243e984ad07fe11e43ee8a870eaa1ccc4eb812e80bb275c45e403388061f5407087d3011a1f2400484790066013c6778eb317fa45148a182bf0f561ec421e86f30d46030c1008eb880671f54201805d006603843e980dd034a02343e483631a210376004808d01b9038607087b90e6603b2070c7d501c212b41ff84790e5e1ccc38c87ab01eb19442d08457070219bc2eb85850b2e1f6a019c0330fa61f5423c8ab30faa12b41ff84790cde175c076872f0e661c643d584570ca20ecc1c085a10b2d03b63ea80e188f22c42060c1a5152a0eca019c0c100ba1f54326840308f2002404687c901c203b407a804f021a00cc0d291a111c60de2019c00900660132086c403001203d402780ed01c202343e487d508f20afc5e8814d1dee2122019c009011a00cc6fc830d1b5903d60608403011a1f2407080f501da01743ea8479021a047c41c8e1f1091047e3ea8d990f561bcc23c8bd105e60afc3ee843d1c3e1faa086c08d08561f2207ac05d0faa11e44108e1f19de3acc41840ed81c2100c04687c901821f5423c87b70f4e19442d480ed08560112076c009009e1f72070c403011a1f24004805d0faa193423c887f01da1edc3de87a701fa1d641d9882b009e230454384a701c103b64218403011a1f243ea864d17a20afc076882b1b321eac379843d05e61fd2076c08d0f92210c5e884a70012013c67d80e188da37e2060c7d508f203043e9915f01c103060608479095a2c444b587330ea61eac27186550ce60b7c3e540c188f21edc3d380e101821f4a070c4030caa00240469143009e3af2060c479156501763ea84790806030400487d3095a017497c87c908921f5402e843b01da07a40c0405d88060304004843b099a1f5407080f50af61f4c256847912b61a242248cef0f92302433786730bae0ac473081d903a604343288da10b420a04319805d07de0fac1818dfb0045043622987aa80bb19442d081f50c660fbc1f5801700460204064805d0219045e64a87b881eb100c007852a818310ec08b856d01c2193420182bf0182057401882a3011a03d41a48347023e19bc0fa85d70a822e240ba812c823f100c3ea811701c203043268031054602343e984790f6e1e9c3ee8d4119e6227207ac1f51e59030615f81170ada03843ea840308f2013c67787c9011a1f4c07a872b12fa0ecc06087ab0f4a1ccc4a6813d02a619ba07ac33706920d1c08f85a112fa370469785f1025a03d45c4411f9cbe030208bc1170ada03843ea840308f2003c027843b057e1b543e4808d156e28fc33785d70a7e15041b5832e822f15b407087d5080611e408b800f009e10ec15f87d117fa0ff450a808d147e1cf43e9866f16c6082208bc43b0faa100c23c82bf022e)) (q (ReplayFast.packedGroup 6 0x1f7c2d087d302ba00643e8415d882a0c6a00cc337087e2e2c5bc811e8027053c13e88f703d203ac0a987d302ea07bc3e38dd90fbe10fc15f84cd0882110c016815d082a39a4009809b0192008c1c985970396168419b834f00322c04759838702c610040af8475178e361445a4163904a227c4058109128105760f780eb029e05bc0a988f7087e110c01684cd04fa05d40ae841902c6165c1c68393002e4c94011416381d6057420c847103de053c0b7815311ee10fc221802d088213346ec87df057e09f43e981750f8e16842c983af0396005c04f80c900460d3c00c85351d660e1c0af889f113a1fbc0d7880a82bf100472e81a882bb03ac0fa814f02de054c47b8273087e110c22084cd1bb21f7c15f81ef04fa1f4c0ba87c7064210445de8317062a235400b8eb30d12029c09680d90a8e008c1ec83db0c5e18ac185822d02ba10040d481590e8a1cfc3828755043e3a3479f415d89b6398444d4159809632b20a9c17502de01dc7a5802304fa354a0a7c335029e03ac0f488f7088639a466782d2829f054c0a783af0742166a0a7c0eb02a6377c0a741538832110446e85d2829f005c47b8f3902e62ef420c843f094103ae13c80ea827f207c4108d9d0ffd03ae21a827704de054c0f4814f0fa60ac409f843f02ce2fc433987b70e9203ac0ac84710cb616741c0845708021f420acc43f03de19cc3dc86ff0de633b404580c302f6080c0c040eb8172110c075413f84ee054c0f4814f0fa60ac40f787df087e110c15f80c30ce632ec3dc87bd023e1bfc3ac85a102f6166423a85d7027e37f20a9c8f71bb21f7c133814f0fa60e4c13b859f0b3a0b442eb85f30b4200640bf843f23a9053e0a7826703fa0e547a5846f123a493a0a7c07703de0b646c9814f08d210fc03b9038829f3d2c8ee88f6829b10d415f40ff8aee15f42b780fe8287110c146413f9daa376a09bc80b10f2367445141318fbe002c09083f5117a154c408412f94122d7c3d587ad0fba2b9c5658495237227e43498806823f2d7c3298829051221aa071c0e30fbd045e3de875908e633cc6fe40cd819a11cc6fe410b8eaa1d4439f894d17162d8c33741079146226c444839f1c2621e2081cba11b6903d647c88fb122e165a06ec02b0fbd034e23984ad089210ec0fc8dfc819b11cc1bd40c5917221ac45988b71586203a05ac00500b222d41ff84731d561fdc3ef800b08921b12057c6c10fad027611d84188113059c32d859902de2ca2043c0050fbd01b669287fe80ab36b447b403d9ce600f2022c8dd03c500f61cb8e3f08322f9418a8055004500be21f802b8f9e001602284390fa2100c0028045005e0944345802b1c9200243e984b9182603d2015c7d7008a10e40158403007a1f4c55b8477148227ec783403d805e00ac0028045080601b40d2803c80db1a2c004899d011a111c128806d00d2021c27880b480db0a6449c829b20360e3c56f403d800a0114885854912fa347c01e40698422034c6fc403d880602343e48005008a442c2a484390f72238c0f3884716a209ea017c045087200bc022844700d200f4326840300da1f4c55b84770662042c25c8399022e19ca036c069008a00f40158403011a1f245ee806d12fa069404480cd1dce07dc703406d8f8e1f2c201808d0f922f740048069007a00ac0a7864d00da175c91a86fd0e261edc73d8673094e02740fb87e11216202a04ec56f08c60e0a036c40303723b9c3dc85a90dfe1fd4621889c80d300ac3ee403d808a10e43e8802f029e100c015803d0fa6023406e87c9034a101c599403d87fa00bc0028477097228fc4fa402f83ce0012015c00508060114343806900121f4c1ff847700563a042b9843924ba28fc0dc85d707462c8425c9287079500ae2018005008a01a400487d308ee0ffc343802b132610e48de874b0f561ee46d0840b0e5e07a43e4874704c612e4084402b800a079c022800500d210e420180090fa611dc1ff8687088e2c5c0a781f703d21f245ee81f313163b5c3d584b90dfe441a002c7c5005e1f4c23b83ff000a29043e98477005500be01e8005008a1a1c70d809d029e100c004808d0ace0f843e48439029a08b4017897d0826488c3d58ae70de6250c41587ff1042156c55c403d880601b40a987d308ee0ffc036812f000a084c04e814f008a135c062813f007a2bbc16e843922de286c1d580ae818b11dc1ff882b15de20c201ec4030c9a04fc520803c80db053c097800d000a0274201864d018a10c43e9876f07fe11dc20587330f5600ae55384aa800b0114223804500561a2c04e814f08061934002806d133a00243c0807d07521dbc21c87d30fba08cc3ba847706ae31fc1ef406d800a011404e84030f8a34943e4808d0872047a002c0050fa6083404e802b029e01140e280050fa611dc1ff868b07663c1c2d0810702061f5c3a3875f070e04dc0364107808a00143e98f070b42027423b83b307fe00ac0a781c50d16040c947806c8207159c2f88439020500160a7809d0806011401581c50d161934004808d0ace0f843e48439045a00bc09881070bae0012098c97d1cf22f241ce87e3104a0ae41fe8e26820f1eac3d286f3129a238c5e240058d16159c21c802f07c214fc2a081031a9a041c0028319025a007450b8e8509da13dc235410788721a2c63783551ed2276c0b282fd0606) (ReplayFast.packedGroup 6 0x23dc0968f7c806f0084008800316d607a400580f30cca01ac14080370cde175c07a403783de1f1c3dc87bf0de61a8c3ee8037103e458c4024037856e3d7417381c3021e1ffa016c3510c863cb2010c0110939007e008808d06fd00763e9839f0f8e2adc00c83c113910066432847310d5005e04687d303de1f1c3de87590fba005c08788290712046a00bc86510d630cc543844910c5004e00a801303de1f1c087800316d61f2a00ac1e90f89004e008808d17e1000e472800301e602642d988fb001607bc00b859104fe06ec00c8015003e0f5c1ea8012802b163c47b8011002a181200cc011011a1f4c00b88e5000603cc04c88fb0b2209fc158858f0bae23dc04f806b0b7616cc2d081e9001607bc3ee8bf1003219e42fd87bb04ce2b2c59b80d1089200dc0838337020500660468bf1156e175c0f4800b03de10246f182591dc608b46519258802f000c079801100d6002c04681ef002e006420488f702d609dc13383930b3d006600b88f703de07d447d8011000603cc03588e5013200642d9800b011a151c18c859f02ea09dc3b1801c802f23dc0f781f511f6004400180f300d6239404c80191efa005a00cc1b11f1a09fa00bc8f70022000c079806b0b6607a400581ef074e005c18c859f04ee10f42f4825c802f16cc0058011011a07bc00c8021127e005a010c4d10025006600580110b6602340f788f70726167c13b80178bd200b2001c1f50b66004447b8003002e008400c400391ee004404681ef0cfe16cc005858f000600b400ac351087628ec18d400383de0044046800b03d219fc47b80150b22163c2eb87d30cb623ec47285b317e210240dc85fd0f72008c39f808104fe02e40538003006e0cdc1a38b8b020d00de18d84491475005600f83d707aa17ec00a40178b6607d4008801702ea23dc00cc67f001602340f7801d005a0d4400c402d8fa61f1c01684ad031201d401b886b116a0ffc15b85031a1d00b685e87b90fba2b9c05787d8803b1f4c5f884090f8e006419b8347020e040c5c582b70e821c8c5634017802202343e981ef0f8e19fc47d81f500162e24182859f07020c6400b827f00f641ac55b8bf108ba1d243db89c90f95005e04681ef002e007449f840900330b0429f401793a6151c00ac409002710cc21e8a32802323dc00a80eb04fa00442ce83170026377c6664013802a09f4008859d062e0e0403381e900f610fc04e87d3086a004c2eb847117e2107c22d4011802a09f421a80130bae03ac2d080111bbe239421f87df08e20afc77a401183d200540088419012a08ea008c5a106420c74192801111ca2e5400b818d03d2005413a81f5086a004c2eb80eb087e110c15f8b4500320c3c01680771c62412a016c7df0fa62a5408f40198c8e44ea008c0130b1e168400a81e9086a175c0f787c70022350c040843f08863d345f885d51bb219bc3dc87bb0dfe1cfc565817b01da0efc3be87dc802b07d400980eb03de23dc0f480150b22163c13f819317b223ec00c8321064a1ed42ea8111124617d430f86230c3a04cc3258c550c49006620c80a10475005607588f703ea00e40458019083200b421f8443002900b602a816680330c8400c8016802b110403387d3086a0afc0f7802d03d2004c2eb80eb08e21044250801512020e3487b81cb066e0324065866f0f721ef439f87591716138c44d408b91ee00e40f4823a80cf054c47540558cbe2ca40b7827e807303ac009843503de019c05080a30072026c13f8055005a05d42ca84150115035e3d1821f0786219a064c2bf0bae1f1c26680c91e9a008c2fd866f07ca1dd41e6807c811703ac009843503960f5421f815f0045019e075801311ee019c18b85951bbe1062033c43503de03ac00988f7088600b421f859d02a61f4c13990f703d2175c3e384cd17e2019c33480a708321f7c06583250116036433787b9021a1ef2045c5d71e9a008c2fd87750113056461540678822027c0e580c91259006647b83172171004e21a814f04fa23dc075815302ea05bc0f780130b2e23541c68393002e008c21f8443005a1334064809f01361062009c8f701120c540a781750032008c009827d01d6054c0f7808b083210fc221802d00ce057a045c14f02ea0064011827d01d6054c0b781ef091a0ebc00b8443013e0552044c14f02ea006401185930b42004c13e827311ee07a40a9816f03de0c6c190801701121f7c0458471091a0afc06b4155805a057a06bc15d0f8d022e0aa80d7011505560aa87d282bf13340644155887e105415f80a70196047c3d587af021b1bfc3ac821902f5022647b814f0b262fe418d831d02ea1684009827d03d207d40f787c70c9a002c21f816701120d6c221800d0c8e190c0868d5b1fee075c09890bd0f722b9c39f850b138218fc88b40198032168400988f7029e05bc0f787c702aa0c5420c8471165212343ef82bf02bb3bc43e54155829e164c00988f703d2054c0f7831b063a0c840aa843f0fa6168426683d9023e0f6c3d587af0dfe1d642218e8d02f505563ef8059001613348344019829e164c009827d11ee07a40fa81530fa605d40b781ef00321934005843f02ce02242d988e50b7207841ad84cd048a00e40aa831b07b20c741fd41558f8e0cdc1a2834f001a2d2485e86470f72055439f81311716058a00cc14f0b26004c47b81e902a6)))) (q (q (ReplayFast.packedGroup 6 0x223440785070882110c43e84a50fe500ce019801f005e07bc3e380150026005c001800b005205ac0d287d317e20ac43ee86790f721ccc37f8a7d048610042ff82f11dc6110c4cb8fec803f007c3e5802f006e01ac3e780e9010d00de017801503f6007c00b80030886110400680450f96095c759803700ee025c07f894b03ea3d2c7fe8f4b0832022481740458882110c017801f002e004c001800b00521f4c02282570cfe03a40398b6a808b219c1e7887110de21cc4318401199100e621f8822805f00bc02c4033803e1f2a013c441004d008e39e8f48803f0b7400981ef002e000c00f87df00b2002c0148409002e004c00f805903de1f1c15b87df0016403c3dc86ff00460b84736402383d2000c0058017002611047fc401f83de1f1c15b82dd003e1ee4379802b03d23a5c0f782dd002e10fc0114027877e21f2011c8290886060200fc005002607bc00b8003212a2c8421f82be802f10d400b801d8016037200bc01f0006069400e8017002607bc3e380230262009c019886f06a62012019c027002e000c0d2801d0046004c09881ef0f8e1f740198ff3118900ce1a987c2804f005c3eb40238006005c4be801f003a004c7dc81ef0f8e3aec090819a803f000c0d2801d002e004c21a8439087602341c3801f0fbe40646ab8005112a294479b401f811a000c148867f08bd007621a87cf011a1f4c0098003002e3ee41ff800500b2007445b84731815007600287df00b201ac074808d0fa6004c00e88b510de12b405a401d802e07bc3e380050fbe016403580e9000602343e983ff00263ee460b875b095a1edc1b0886a802f10d400f8435011a004c00181ef0872005c005843b0039005e21c8017086a02343e98013000607bc0d2852907fe00143ef816b05f60ac425686790f721edc39980df19fe04f200bc439004610ec21e8435011a004c00181ef002e002c00ec7df006601d44498891101221dc7df855515a9005e04687d30026000c0f787c7034a3b2c0ee8017112a232c40b83ff12d1005e765801707fe0bec27f8473181600742838814804710d400fc16101b900762a9801d07fe005e00b888c803b154c17d801708e60c8c6ce8d791105005e4488fed101221942c58876802707bc009801d03d2005c2d0801f088215840a08325086a108c0be82cf0259007e00b85a103d2007400181ef0f8e25f43ef8059001600a45b581a518761f4c06284ad0cde1ee457380550fb9005e00b801303d2007423d401783de005c2b38045003a004c00180270fa601dc0fa82af086a134c00f8cfd0bb1007e00981ef002e009c3e98077008a00742b38023055e10d4269800b0fbe110c49281e9028a15044b3811308e2007c3284023802601dc49281f50ace00740f784410d12008c31d8777078e052a011c01300ee159c00e81ef03a6076471180231e9609b40a440278006005c00587df004e19443d58ae7008a0074009803900161f7c45b880f11663964220855b10f900e603d801700161f7c01386510f5e1d643d2894d0f561cfc573844d0c120074009852703de1f1c256817f171e069c21a80ed00723a341e282e50f0617bc1dc855b1cb1009e00b800b0fbe01140824017800602040148027034a011400e801317e219bc3dd8acb0882005a02ac10f00a9005e3e98a090622019c52c80168103004c220801d1412009c02287df057e000c2e581a5018211c404087d300ce04bc00b408183d2007400981ef00ee110c040841912ce02266678460810332d40f282af01f1019e4658067114501ee221801280cf0c1c46040658fa60eac44e816d0fe901564028a6310e1011621f801280731f846c0880a805b0afc0b6889a803b07a42b780130886000c00e843f0d56095c7598435088200340168913129600dc0228326806f000c3ef82bf034a19bc3db87a70fa600dc45088a30a5a2ac201bc1ef01121f1a016c013003a10d40f780030d561f7c21f82bf1d66069433787b70f4e1f1c01f83b30fa60224296401d802610d400e4027886a004a010c4e109c60f8c58c401d8026110c0f7843f018600740c3401f8f561bfc0f780c301ae1f1a00ec0130886328a00bc2171135004e3e780050fbe002c02c808d000607bc00980170ec619fc148826708be15841574017802607bc3e780050fbe002c02c808d0fa60ffc001801710e221ac4398805003212b46be91ad10da1ef401387592185005e3e780050fbe002c00981ef0f8e000c0d281e9011a1f4c15b86710f721eec56587dd002e12b408787ff027e01941e440178f9e00143ef800b03d201643ee8ae70026000c0f78a61004e04a409288f6802707bc00187cf000a1f7c00581a503d2016404686ab002605840dc8bf1003a005a009c7cf000a1f7c355800300b202343e983ff002621c400c863d10d9004e3e780050fbe1aac0f787c70006002c0d281e900b20adc33887b915ce1bfc00981b3089210ec0bd4013811a00143ef800b03d2016400181a503de1f1c15b86710f7a1d643e98473095a2a2c00b810f087a1f8a008c02b00b1000e0018059000a00443e7400380220374008801303de007c0fa800316d6002c010803700aa19a403580390f721ef43ac88f7005a023400581e90fba07bc3e382cb021e0924435886f150e1e444318503085e075a02ac00311ee23e41c68aa8807342f43378dc10bae) (q (ReplayFast.packedGroup 6 0x4c0048015004e079c02780490f8e1f4c035802f00061f24829847307fe10ec5f88c03068204242148503222d005602a8027001a004c010800903ce013c01782cd204e2fc400a40558042004c00487d300aa0ffc035847300b621bc981886c80b700bc0108027002600243e981e700be016c02a405f8fa602943fb405b8f8e000c3e480a900d5015600987ce809f1f7c02f800520a501360108013004e006600487d300d600bc00187c9009a12b423980190fda225415a80cf009e2754339404d80d600243e984ad005e000c3e4804d0d5201e2026c865112a3fac4cf4049800615d41b240138882004a018c02f057e0052009c4350026002c013803103ce0112023c5df00f21ee43de80930eb20a3a022c0030f920034010806b005e1f1c8138bdd077e403c3dc87bd0dfe1d641a584050bbe00cc1da828e806708a4035403180061f24009800b004e0084035802f03ce1f1c0fb8bdd002a0efc10284651f9a00cc7e74013805e10d415f80130006009c010806b006238cc58b83f10eea01e403e87bd0eb21f744908e36802710d43ef8027005e01140098954808b008401782bf0d1e009c0068031044a01143dc8a7d0e7e1bfc2be804703ce1f1c62187c0808f003443787e910c621b4177833d0a9a1f1c4a9815a808b000c0f38bd2806300bc15f8021004e079c00ac00317ba07dc5be8014804f01ac01081cf0fa612b4224802f00061f2421e8443156e00c400587df1aae00140134031805e01ac25680030fba01e408387b90e7e440c23981f90d89009e76b88648043009c21e8031004e011402385d7001606944ec82cd086a15bc02680490fa601ac256817108e60ffc6108020808f175c07b8df8808b009c018800b000601140b08561087a0ca421d8029086a01ac3e984ad005e000c3e4866f0f7a1d64023847300b600840cb4047808e2252022c031001601143ee404d861200c2024c04d00510116013843d0089011e43288771d822022022c027006210ec023804900521f4c005806b005e000c3e48631056a12b433b87b300890126018804700521f4c013800b08760154035802f00061f2402487c70c62238c25687bd0eb2013c01080cf08e61fb2023c0270062002c21d800d00aa01ac00187c900ce094c2b7804915321f1c5ee8f6d1bf2238c089835103321ee43de81770dfe1d648298ef9008e10cc19f84a70fa611cc0104067804e10ec02a806b00061f2402687d3095a05c423980210ea2253433a8e1d10c5015621a8026808b28241078d0907c6186481085a30399009e01387d08063009c035802f00061f243ef8005006201144448867057e110c03382850fde228c14787530eba1e9c35182ad0f3a227405b880a808b00c402a80450ade1f7c002806b01c610d405e8895009a01fa022c055005e01dc077804480ef0154017868f24b9011621e81f70089017e3ef8005005e000c3e490fb037901163ef800500d6000c3e48435017a219421b87ec806310ec3ef8005004e1104444402780d600bc00187c9004e01143e9805f0fbe355c002853710ca22544c587af0eb235cc43b84490061017e20d802700be011455b806b095e000c3e480770fda21946a5895480ef01dc02287d30836009c02f8ab700d611cc2b684af083600bc214810b019a2d8c21040778836009c017844b00bf002c3ee8449004e01143e9806b0f9e38ac3e6404f89ca138c2398fea808b079c013804f00be1f7400187c9005e01ac257841b16621edc3d380450fbe1a3c0028115028e06aa022c06b095e000c3e4802f16621ef43ac87b90e7e1ccc013805f0052106c224804f03d637e41cb807700f62a640228471148e42b203dc41b1e5a0abc19b80f919ca11c4856407780520e5c1bb87a911b614e407c879f11f9017e03584af00061f240f3805f166100c6013804f083600bc16b80310895017e3dc86ff0e66106c01380030f92265c7e3402780ce017c03b802f0006110c03584af08361f2403d81e703d61f1c5988df90f721ef437f8759069600f42388a87004d00f61cb86d1007901ee017806b00061f2404b8029203206943ef90a708821edc3dd8a090f4e2b2c1078e4310e5017e03b80030886106c035802f0f9202dc02f80570ac211040d28029214e1f7c34787b90f7e497437f86a30f8e07dc376838b03fe44e411387e080ef079c3e387d30006110c03587c912fe1ee439f8d810f8101ce200850513b901ae01787d480cf002c02ac5370fbd01160018270806f005c3ee87cb005e10f43ec80030f9200dc40387e107c6033c2ef8ac50f7a1d64272820b086a009201bc43d003e1f02019c5df1d81007e00187c9056a3d5a00bc00b0fbe10d4002802f00061f24432888d101200245c2898b0f561afc21e8a5b0fd9005600187c90f8e37a460e8c71220d004e10988670fde08dc00187c910ce0a1444d82bf16e6308c598400383de1f1c0018013002e00bc00f80330fbe001415f80151112227c4058441023203c40584015803e1f0c00987d9002a07bc3e3823100661f7c0028013002e000c08c8037011a2adc3e988931fda1d6c0c786fd10ee11240b44037806e000c2208443008a1fe43f585070aaa0a2a022c44103de1f1c08c8015046200dc0098003009613cc10f86ff0f720eec52e403780661f7c002801f005e07bc3e380170026000c44d88b5116e) (ReplayFast.packedGroup 6 0xc3e480230f8e0ae421a87d3003e12b4007835d0026002c6ec84430fba06941f1866f07ca04d43dc8c7f0aa201c439f88a1165a38242d180648047004c01183e90a92003c1ae801f001610d46ec81a50fa612b48c787b90f7629f456580271c123f747dc8c110802228c6cb88a0804f007c26b80208047004c21a801f09ae000c3e487df00461a247ca4023803e1f4c23a84ad001e000c3e4802700460f8c4908c9f1049008e00780030f9220c445180fd0045009e3e9801f08ea003c00187c9105a227c46380fd0ea635ca00fc019003e10e421a888c803f006401387d3003e003c45a889b116e100419e8151116a003c1ae801305ba031c2a88373101d007e00c801f004f00e400c8027087e2242013c7d30032009c00187c900b203f439e8e4b001d009e21f8888803f00643e9800f0026000c3e4888d105222d444d8dd908021f7c15f80fd0e7a290a00cc00f000a01643ef800b003222e445a8551002619fc20187d307fe02b44598bb504ca0bec45b8a91066e009a00cc7d3095a003c23980050fbe002c0ce4017800a003c02e83f4801f1f344e1801300061f2400b844500321f1c00f800f1d0233ba00fc0030f92004c22284491c1210ec3ef8005057e1fb4028810106da208a00cc0130aea000c3e4847d13e20fa421d80090fbe1f4c00288891122225436687b703ce03f441140179386006400b801f000647ea013c64d00b2004c123869717fe262449e8be30cce027c189401f8026005c10a8082802f007c009857f1d660fa400b401f83ce111400187c9016633ba00cc9c30032007c3ef89c30055007e00980030f9211143558c3519dd00663e3843b002600243e98ab70032005c33f8449088a2fc400f802702120fdc7dc8c0508e2241c35281f90fed009e0048bf1156e000c3e48c030f8d007e0048ab711121fb41e989dc803310ec0048ab700061f2400584450fbe2fc400283d31805005e3ef80051ccd005600982470672106c221856f1a4e049c05d800d146200d423f82f9167612043e940138f9600543e380030f92004c5e880170f71004e0098032802f00543e38029045e000c3798c4b0f91004e00987c50026005421e80d0802b005c21d8017087a005c00f80150031007e00b801f0876266421e8015002601ac01780310d22009c40f88210ffe20ac1b487e2804f004c00b843d1332009a018c017087a266400f843b000a1f7c00a856102561f4c3ee806b08e615840098031103e20843ff82210fc500c600980278762328a00fc017002601ac00187c90062009c00f882310ca2244141843d133210ec3f69111101221dc16387148063005c009852700d6000c3e484351046219400487d3065a31aa013c0150fb9007e21a8017802a00bc00b801f00122adc01387dd006222245fb808f15822242018c7d1002e007c00487d300d6005400187c9095e11cc679913c804f005c01780030f92007c00487d3005200540358bf10062045c89e401f802e1f3c00b802f006e00540098003000a1f7c020824d003e15bc09382a1008a10c4037802704560cdc1ea8355056203942f682ab0fa62fc40818106808b049c2b7824d084a13f403780530de1010601b8017005e112a01bc0b3003d00c6432932d111100a600987c4804f15bc4684017802a004c035802f003e11040138031002e207c4128831073620842a883e319260b8a00bc0150fba110c018801f004e110400a801300d600bc0018017006e1f4c014848500ae010417580468083000c3e4806b0fd6218c43c9137265500de00187c9002a01ac25680470fd60cb443140278882110c00680268063007c2208443001a1f64013c24b002a15bc0ea4025805e00860019292803f000c3e4802f002633ba00ac0030f92004c0178cef00161f7c00280030f92004c03580151046219407e82b50e261edc66b81c71955005600a85670026007c0a182071c35007e221800b003e1f7a00ac00b002e005200fc435002601ac01780030f920afc0c08cb71661005e01780130fbe10d415f87c5000606843e4401580161f7c002806b005e000c3e480091aae21941af87d2802701ac01780030f92008400a8017001611243ef8013000a00246ab889110ee21944c587d30f561cfc7a48ca8802f0054224804c802b00840128015002e006621a8018802f0054010802f00061f2400584350fbe02f4004800510ca01d476b401583ce005c01280150fbe002c02240158042005c012800d204e005401780030f920afc4be801f1db2219a00fc0030f9201ac01087c7003e005400b8025001a409c4be802f07160afc19e802710e221b42a68bdd1835009e32682b3050a1b64020401f90de1fdc36c889e802f008400f8017004d007e00f87df000a009400a802100063b2c04284350042009e0f38030803f00843ec806b002a00a43e984ad004a00840058ecb034a000c3e487cb227a1ee43dd87bf0e7e29f456586a3006e055c09b8f490fba007c3f5402580421f6401287d3004e00143ef800b0fa601ac010802f000610ec5f880790f7a1d6406987dc804b008401784410049009e0f3844d002a0084017844108761fb455b8bf71ddd005601080030f92009c00980090fa6079c3e3804f002a012402a805b0fda43ec1e982bb0876222202dc021002600243e981e707fe01ac239800317ba12b45bb40558042))) (q (q (ReplayFast.packedGroup 6 0xcdc1b3855d1016002c3f040218026010c3ef8007000a10fc007835d012e25f44fc401f801200142d0897d064a050200dc0050002000c004844303d600f46fc400d801e0f8c00980430fbe001c00080050006002422187c90a12155c2d4800d002207ac3e38df9165a00f41cb85d709062c02006c00d0026010c3ef85a9001e155c00e8007034a2a74450400d8026010c3ef85a92366003a004c009001a1f4a004c00f0026001421f8009116a001c46383e300061f2400d88bd0aae007c3ef8dd90022069446287c70b462cb200fc009003622f400e889f000e231c002843f116a003c23a8a931a81006e004801d113e0004002843f116a003c00388c707c60d7407d80191d961f7c23a8cbf1ae50036004801d113e0004002843f116a000c3e484430fee006c07d881303ce00343e3401b8012001c00980430fbe0014007835d003a227c4638001087e22d400188bd012216a405f8a9d0bae07ac00f8f4b003632d42e9817901f1007e00091dd1bed006e00280011b6e000c4778e4e8033001400080130cfe0a7416a86668013003c00485550a4e001c002843f086a0afc00c801b17ea411c337401b801e0064003801a8033001421a87d0801300140048cb10012001c3ee8005087e003c22189210fe500263e1800900c2149c000800501f6007c00e8018803f149c0008013000a03ec003843f001e10043e9804323aa006e49087dc8033001c00c877480130014293800900c2006421a801a803b10d4002401b800e0014000880b01f61dd200cc00700260004002843f001e0d7400187c91bb200ec0738011086a15240df87c71146226c15c83e32191005e002843f0299002600080030f92002415c89548023079c0004009801e106c0038005087e002445c82bf158100264e2800e800f004c0008005087e003c00187c90d1210d458b8007057200440048019002e202c4e2880e803300440048005001e000c3e480070572110c21a843f0fe627143f74017800e004408c8009001e00040098e81000a000c21a87c905720944135823907da04244994011800e0014009800104a209ac2218689162e10d421f80030f921fdc40988b5113e003611c82608013001400780030f92001c15c80130002110c3448b17086a10fc004880b0fc2203c19e800b80960652004c63f000a003c00187c9000e0ae42218435087e00243f987ef067a4a540e34009800a000c3e48007057210d421f82bf05ea1072003c013052a001600e80050022004c000800f06ba0374021803b087a1f4c55b854900122fc4005856f000e25ec28188b508e61b12003c0130002037401d800b0ade00440218005087a2fc400480071aca005c459400b8026000406e829d0cfe010c0038011089e117a004c0050026000406e843d0086001c3ee8011001e223444788890efe2244355844f10122da474a8892800f001406e8013000209446ba40058026000412887cf000a1f7c005867f00760a740038e0900d2145c63940078022003c1ae80130f9e00143ef844b00861f4c005800711820f7445940078002004400987cf000a1f7c01d80430fa60ffc007835d089615244bd85030a0a00241ee80130086002c0088001118e001c46540098026010c0088001116a22dc003c6ab089d0006001800100b2001c00280130d1600244ce909a8003004c00080090d560082000c00d000e0024007835d00061f243ef800510462254528888d01fa1d4c3db8001057e0ccc6988a6d17a2327c44987c708e2088a000c0030fbe001c0028823001e0d740048019087a035400087ed0f8e08cc1ab4019800e1f7c002800321350036006800900260ce412c8018801b0024007835d002602ac003800b0fbe00140048567088e1fb4007800d1012208c11f80030f9203f436d888f00c6156c09d86f50226243469783ad11250036007835d0026111c0068c8f01b50066003800b0fbe001400480130d12208c00c8e4900061f24143800f06ba00343f680db089602f4404823f1375006600980030f92095c00d4015805a1fca003c435000e00240098025088615bc0a186ab087e1f1c00f87de800f10d400980190cfe1f7c00485610886003c1ae80ab00061f2400f87c7000e226c00a834c800f00240098561001e0d740558443003219fc3ef801f0f8e0afc344800d00061f240038825114603f41f18787193e11c4296825506022284091806c800f00240098561001e0d740558443003219fc3ef801f0f8e1a2400187c9002a01b469287dd044e0f8c41780070fa6121c746401f857e002400187c917a21ee43db86ff0e7e03f441287e305da2fb200cc0130012158408e8bb5001e0d7421a817d02261f1c724822d0156000c3e482b91d320afc17a400980260064004801f1d66000c09c87c8803f009c011801e804f06b400c401f8032007c00782bf004e00a4412882d124220c2014c01300861f7c00780030f9203f43db9121000e1dd43ee89210fb1001e00182f7000e0382013c0190026010c3ef80030f922fd44148cb70cdd007e00c8009035a10d400c801f0026010c3ef80030f9220a415f80fd0f6e463a00fc0130032010c3ef800f06ba000c3e484d7003e008c8c78cb71ff1008e5df8018803f006426b814d0011006600c87cf086a007c3e9800f00061f2401187c70572009c3ef8427104a20b41fc89c4804f) (ReplayFast.packedGroup 3 0x19fc3ef901902fd00660068007034a002c3e9800100321f7c6fc801f02fd003600080050006110c00e8007087e1f2445c87f3113622dc00680fb00410036002843f116e007444d84430fe622cc00680110f8d003600587d3002e01ca005c001000a000c221801d000e10fc3e4800b11721fcc44d800d116e006c010c80f07a2255200dc00d0012001400080b7007d00360028013000210fc0058003000e22e402187c90022006c2388f4b1bf247741cb85d703be0dd2005c0070fba00040f3800d001e0f8c000800500060024221801d002e1f243e382b917a21eec3de8acb0eb21384238801b004203ec2b081eb1e5a)) (q (ReplayFast.packedGroup 2 0x5c21f87c9057219cc3dc873f002a00443e38007002600140008dd9002e000c3e482b90ce61ef43ac87df00161f4c007847505890006004800100362e1c00d8019001e0d740068007034a002c3e980171412007c3ef901908ea0b2200fc001000a004c21f82db129d006e00c800d000e069400587d30026) (ReplayFast.packedGroup 0 0x443e3800500161f4c0018443003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  intro h2 h58 h59 h60 h61 h63 h64 h89 h108 h122 h123 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1292 u10 10) u25 25) u58 58),(R u57 Z2076 57),(R Z2854 u127 127)⟩,⟨⟨Z609,Z4107,Z609,Z609⟩,Z1481,Z2359,Z3304⟩,⟨Z880,Z1628,Z2485,Z3577⟩,⟨(R u70 Z1086 70),Z1852,Z2696,Z3824⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4051,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1347 u59 59),(R (R Z2191 u44 44) u59 59),Z2888⟩,⟨⟨(R u70 Z676 70),Z4127,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1523,Z2379,Z3337⟩,⟨Z928,Z1724,(R (R Z2591 u113 113) u122 122),Z3654⟩,⟨(R u7 Z1122 7),(R u70 Z1940 70),Z2753,Z3866⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4069,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1392,(R u124 (R u108 Z2263 108) 124),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z727 71),Z4149,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u63 Z1553 63),Z2404,Z3436⟩,⟨Z978,(R (R Z1769 u3 3) u33 33),(R (R Z2642 u113 113) u123 123),Z3721⟩,⟨Z1170,(R u7 Z1977 7),Z2792,(R u2 Z3903 2)⟩⟩,⟨⟨⟨Z527,Z4088,Z527,Z527⟩,Z1430,Z2306,Z3204⟩,⟨Z781,Z1593,(R (R Z2456 u44 44) u64 64),Z3514⟩,⟨Z1004,(R (R Z1820 u34 34) u44 44),(R u124 Z2675 124),Z3776⟩,⟨(R Z1213 u72 72),Z2019,(R u63 Z2814 63),Z4015⟩⟩⟩,⟨⟨⟨⟨Z187,Z4037,Z187,Z187⟩,(R u89 Z1297 89),(R (R (R Z2140 u10 10) u44 44) u58 58),Z2859⟩,⟨⟨Z619,Z4113,Z619,Z619⟩,Z1494,Z2363,(R u124 Z3308 124)⟩,⟨Z889,Z1634,Z2541,Z3591⟩,⟨(R u70 Z1095 70),Z1880,Z2712,Z3828⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z4055,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u89 Z1362 89),(R Z2196 u59 59),Z2894⟩,⟨⟨(R u7 Z688 7),Z4133,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1529,Z2383,Z3384⟩,⟨Z937,Z1733,Z2601,Z3668⟩,⟨(R u71 Z1139 71),(R u70 Z1947 70),Z2764,Z3875⟩⟩,⟨⟨⟨Z480,Z4073,Z480,Z480⟩,Z1409,(R u124 (R u108 Z2269 108) 124),(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z735,Z4156,Z735,Z735⟩,Z1563,Z2419,Z3443⟩,⟨Z982,Z1778,Z2647,Z3735⟩,⟨Z1190,(R u71 Z1993 71),Z2797,(R u2 Z3911 2)⟩⟩,⟨⟨⟨(R (R Z552 u4 4) u44 44),Z4093,(R (R Z552 u4 4) u44 44),(R (R Z552 u4 4) u44 44)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2325 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z789 u72 72),(R Z1610 u64 64),(R u108 Z2462 108),Z3524⟩,⟨Z1032,(R (R (R Z1825 u4 4) u34 34) u44 44),Z2679,Z3783⟩,⟨(R u121 (R u89 Z1249 89) 121),(R (R Z2035 u8 8) u38 38),Z2819,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4041,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1321 u122 122),(R u108 Z2154 108),Z2866⟩,⟨⟨(R Z628 u69 69),Z4117,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1511,Z2368,Z3318⟩,⟨(R Z896 u66 66),Z1638,(R (R (R Z2566 u18 18) u34 34) u58 58),Z3614⟩,⟨(R u70 Z1102 70),Z1889,Z2730,Z3833⟩⟩,⟨⟨⟨Z448,Z4059,Z448,Z448⟩,Z1377,Z2214,Z2904⟩,⟨⟨(R u7 Z704 7),Z4138,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1534,Z2389,Z3390⟩,⟨(R Z948 u67 67),(R Z1743 u66 66),(R Z2616 u59 59),Z3708⟩,⟨(R u71 Z1148 71),Z1952,Z2783,Z3879⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),Z4079,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,(R u124 Z1414 124),Z2280,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R (R Z760 u8 8) u14 14),Z1572,(R Z2432 u127 127),Z3472⟩,⟨Z989,Z1786,Z2653,Z3758⟩,⟨Z1196,(R u71 Z2000 71),Z2803,(R u2 Z3919 2)⟩⟩,⟨⟨⟨(R u108 Z563 108),Z4097,(R u108 Z563 108),(R u108 Z563 108)⟩,Z1457,Z2329,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z824 65),Z1615,(R u108 Z2468 108),Z3564⟩,⟨Z1041,(R u108 Z1834 108),Z2683,Z3789⟩,⟨(R u121 (R u89 Z1257 89) 121),Z2051,Z2833,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z4046,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1339,(R (R Z2168 u105 105) u122 122),(R Z2884 u64 64)⟩,⟨⟨(R u70 Z668 70),Z4123,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1518,Z2374,Z3328⟩,⟨Z907,(R u65 Z1679 65),Z2583,Z3620⟩,⟨(R u7 Z1113 7),(R Z1900 u69 69),(R (R Z2748 u113 113) u125 125),Z3840⟩⟩,⟨⟨⟨Z460,Z4065,Z460,Z460⟩,Z1383,(R u124 (R u108 Z2255 108) 124),Z2909⟩,⟨⟨(R u71 Z720 71),Z4143,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u63 Z1547 63),(R u63 Z2394 63),Z3427⟩,⟨(R (R Z972 u4 4) u18 18),Z1751,Z2626,Z3715⟩,⟨(R u71 Z1155 71),(R u7 Z1968 7),Z2787,Z3883⟩⟩,⟨⟨⟨(R Z521 u67 67),Z4083,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u124 Z1420 124),(R Z2299 u61 61),(R (R Z3184 u58 58) u64 64)⟩,⟨Z768,(R Z1585 u127 127),Z2437,Z3508⟩,⟨Z1000,(R Z1796 u67 67),Z2660,Z3762⟩,⟨Z1204,Z2005,Z2807,(R u2 Z3927 2)⟩⟩,⟨⟨⟨Z574,Z4103,Z574,Z574⟩,(R u89 Z1466 89),Z2341,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u89 (R u65 Z835 65) 89),Z1622,(R u108 Z2473 108),Z3570⟩,⟨(R Z1051 u69 69),(R u108 Z1840 108),Z2689,Z3803⟩,⟨(R u89 Z1263 89),(R Z2062 u72 72),Z2839,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R (R Z1293 u10 10) u18 18) u25 25) u58 58),Z2117,(R Z2856 u127 127)⟩,⟨⟨Z610,Z4108,Z610,Z610⟩,Z1482,Z2360,Z3305⟩,⟨Z882,Z1630,(R u57 Z2490 57),Z3578⟩,⟨(R u70 Z1089 70),(R (R (R Z1874 u5 5) u33 33) u38 38),Z2700,Z3825⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4052,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2193 u44 44) u59 59),Z2889⟩,⟨⟨(R u70 Z677 70),Z4128,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1525,Z2380,Z3339⟩,⟨Z929,Z1725,(R (R Z2592 u113 113) u122 122),Z3656⟩,⟨(R u7 Z1127 7),(R u70 Z1941 70),Z2754,Z3868⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4070,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u124 Z1405 124),(R u124 (R u108 Z2265 108) 124),(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R u71 Z729 71),Z4151,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1555,Z2409,Z3437⟩,⟨Z979,(R (R Z1772 u3 3) u33 33),(R (R Z2644 u113 113) u123 123),Z3722⟩,⟨Z1181,(R u7 Z1978 7),Z2793,(R u2 Z3905 2)⟩⟩,⟨⟨⟨Z533,Z4090,Z533,Z533⟩,Z1431,Z2311,(R (R Z3205 u122 122) u125 125)⟩,⟨Z784,Z1595,(R (R Z2458 u44 44) u64 64),Z3517⟩,⟨Z1019,(R (R (R Z1821 u4 4) u34 34) u44 44),Z2676,Z3778⟩,⟨(R Z1214 u72 72),Z2028,(R u63 Z2815 63),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4038,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u89 Z1301 89),(R (R (R (R Z2141 u10 10) u34 34) u44 44) u58 58),Z2862⟩,⟨⟨Z622,Z4114,Z622,Z622⟩,Z1508,Z2365,(R u124 Z3309 124)⟩,⟨(R Z892 u66 66),Z1635,(R (R Z2562 u34 34) u58 58),Z3593⟩,⟨(R u70 Z1097 70),Z1883,(R Z2721 u61 61),Z3829⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4056,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1373 u123 123),(R u108 Z2201 108),Z2897⟩,⟨⟨(R u7 Z691 7),Z4134,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1530,Z2384,Z3385⟩,⟨Z939,Z1736,Z2606,Z3670⟩,⟨(R u71 Z1142 71),(R u70 Z1949 70),Z2780,Z3876⟩⟩,⟨⟨⟨Z484,Z4075,Z484,Z484⟩,(R u124 Z1410 124),(R u108 Z2271 108),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z739,Z4158,Z739,Z739⟩,Z1565,Z2421,Z3445⟩,⟨Z983,Z1780,Z2648,Z3737⟩,⟨Z1191,(R u71 Z1994 71),Z2800,(R u2 Z3913 2)⟩⟩,⟨⟨⟨(R (R (R Z553 u4 4) u10 10) u44 44),Z4094,(R (R (R Z553 u4 4) u10 10) u44 44),(R (R (R Z553 u4 4) u10 10) u44 44)⟩,(R (R Z1451 u25 25) u61 61),(R Z2326 u125 125),(R Z3210 u122 122)⟩,⟨(R Z790 u72 72),(R Z1611 u64 64),Z2465,Z3545⟩,⟨Z1034,(R u108 Z1827 108),Z2680,Z3784⟩,⟨(R u121 (R u89 Z1251 89) 121),Z2043,(R u63 Z2823 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4042,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1322,(R u108 Z2156 108),(R Z2880 u64 64)⟩,⟨⟨(R u70 Z661 70),Z4118,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1514,Z2369,Z3320⟩,⟨Z898,Z1639,(R (R (R Z2567 u18 18) u34 34) u58 58),Z3615⟩,⟨(R u70 Z1103 70),Z1890,Z2736,Z3835⟩⟩,⟨⟨⟨Z450,Z4061,Z450,Z450⟩,Z1378,(R (R Z2222 u105 105) u123 123),Z2906⟩,⟨⟨(R u7 Z706 7),Z4140,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1535,(R u63 Z2390 63),Z3422⟩,⟨(R Z950 u67 67),(R Z1744 u66 66),(R Z2618 u59 59),Z3710⟩,⟨(R u71 Z1150 71),Z1958,Z2784,Z3880⟩⟩,⟨⟨⟨Z506,Z4080,Z506,Z506⟩,(R u124 Z1416 124),Z2289,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R (R Z761 u8 8) u14 14),(R Z1582 u127 127),(R Z2433 u127 127),Z3500⟩,⟨Z990,Z1789,Z2654,Z3759⟩,⟨Z1198,(R u71 Z2002 71),Z2804,(R u2 Z3921 2)⟩⟩,⟨⟨⟨(R u108 Z566 108),Z4098,(R u108 Z566 108),(R u108 Z566 108)⟩,(R u89 Z1459 89),Z2330,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u89 (R u65 Z826 65) 89),Z1617,Z2470,Z3566⟩,⟨Z1043,(R u108 Z1836 108),(R u124 Z2684 124),Z3791⟩,⟨(R u121 (R u89 Z1258 89) 121),Z2054,Z2835,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4048,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1344 u25 25) u59 59),Z2170,(R Z2885 u64 64)⟩,⟨⟨(R u70 Z670 70),Z4124,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1519,Z2376,Z3331⟩,⟨(R (R Z919 u3 3) u17 17),(R (R Z1687 u105 105) u113 113),Z2586,Z3645⟩,⟨(R u7 Z1116 7),(R Z1901 u69 69),(R Z2750 u125 125),Z3841⟩⟩,⟨⟨⟨Z463,Z4066,Z463,Z463⟩,Z1386,(R u124 (R u108 Z2257 108) 124),Z2910⟩,⟨⟨(R u71 Z721 71),Z4145,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u63 Z1549 63),(R u63 Z2396 63),Z3432⟩,⟨(R (R Z975 u4 4) u18 18),Z1752,Z2630,Z3716⟩,⟨(R u71 Z1156 71),(R u7 Z1971 7),Z2788,Z3884⟩⟩,⟨⟨⟨(R Z522 u67 67),Z4084,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u124 Z1421 124),(R Z2300 u61 61),Z3198⟩,⟨Z771,(R Z1586 u127 127),Z2439,Z3509⟩,⟨Z1001,(R Z1797 u67 67),Z2663,Z3763⟩,⟨Z1207,Z2011,(R u63 Z2808 63),(R u2 Z3929 2)⟩⟩,⟨⟨⟨Z580,Z4104,Z580,Z580⟩,Z1468,Z2356,(R u124 Z3301 124)⟩,⟨Z873,Z1623,(R u108 Z2474 108),Z3572⟩,⟨(R Z1053 u69 69),(R u108 Z1842 108),(R u124 Z2690 124),Z3805⟩,⟨Z1269,(R Z2063 u72 72),Z2844,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4035,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R (R Z1294 u10 10) u18 18) u25 25) u58 58),(R (R (R Z2138 u34 34) u44 44) u58 58),(R Z2857 u127 127)⟩,⟨⟨Z613,Z4109,Z613,Z613⟩,Z1485,Z2361,Z3306⟩,⟨Z884,Z1632,(R u57 Z2493 57),Z3579⟩,⟨(R u70 Z1091 70),(R (R (R Z1875 u5 5) u33 33) u38 38),Z2703,Z3826⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4053,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u89 Z1350 89),(R (R Z2194 u44 44) u59 59),Z2891⟩,⟨⟨(R u70 Z679 70),Z4130,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1526,Z2381,Z3341⟩,⟨Z931,Z1727,(R Z2593 u122 122),Z3658⟩,⟨(R u7 Z1129 7),(R u70 Z1944 70),Z2755,Z3873⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4071,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1406,(R u124 (R u108 Z2266 108) 124),(R u124 Z3096 124)⟩,⟨⟨(R u71 Z730 71),Z4153,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1561,Z2410,Z3439⟩,⟨Z980,Z1773,(R Z2645 u123 123),Z3724⟩,⟨(R (R Z1186 u8 8) u22 22),(R u71 Z1988 71),Z2794,(R u2 Z3907 2)⟩⟩,⟨⟨⟨(R (R Z550 u10 10) u44 44),Z4091,(R (R Z550 u10 10) u44 44),(R (R Z550 u10 10) u44 44)⟩,Z1436,Z2317,(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z786 u72 72),Z1601,(R (R Z2460 u44 44) u64 64),Z3519⟩,⟨(R (R (R Z1025 u5 5) u17 17) u22 22),(R (R (R Z1823 u4 4) u34 34) u44 44),Z2677,Z3780⟩,⟨(R Z1215 u72 72),(R (R Z2033 u8 8) u38 38),(R u63 Z2817 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4039,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u89 Z1303 89),(R (R (R Z2142 u10 10) u34 34) u58 58),Z2863⟩,⟨⟨Z625,Z4115,Z625,Z625⟩,Z1509,Z2366,Z3310⟩,⟨(R Z894 u66 66),Z1636,(R (R Z2563 u18 18) u58 58),Z3596⟩,⟨(R u70 Z1099 70),Z1884,(R Z2722 u61 61),Z3830⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z4057,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,Z1375,(R u108 Z2203 108),Z2898⟩,⟨⟨(R u7 Z697 7),Z4135,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1532,(R u63 Z2385 63),Z3386⟩,⟨(R Z945 u67 67),(R Z1741 u66 66),Z2610,Z3689⟩,⟨(R u71 Z1144 71),(R u70 Z1950 70),Z2781,Z3877⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),Z4077,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,(R u124 Z1411 124),Z2276,Z3158⟩,⟨⟨Z749,Z4160,Z749,Z749⟩,Z1566,(R Z2429 u127 127),Z3446⟩,⟨Z984,Z1783,Z2650,Z3756⟩,⟨Z1193,(R u71 Z1997 71),Z2801,(R u2 Z3915 2)⟩⟩,⟨⟨⟨(R u108 Z560 108),Z4095,(R u108 Z560 108),(R u108 Z560 108)⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2327 u105 105) u125 125),(R u63 Z3231 63)⟩,⟨(R Z791 u72 72),(R Z1612 u64 64),(R u108 Z2466 108),Z3548⟩,⟨Z1037,Z1829,(R u124 Z2681 124),Z3786⟩,⟨(R u121 (R u89 Z1252 89) 121),Z2045,(R u63 Z2824 63),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4043,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1328,(R u108 Z2158 108),(R Z2881 u64 64)⟩,⟨⟨(R u70 Z664 70),Z4119,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1516,Z2371,Z3322⟩,⟨Z903,(R u65 Z1670 65),Z2579,Z3616⟩,⟨Z1105,Z1892,Z2742,Z3837⟩⟩,⟨⟨⟨Z457,Z4063,Z457,Z457⟩,Z1380,(R u124 (R u108 Z2252 108) 124),Z2907⟩,⟨⟨(R u71 Z714 71),Z4141,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u63 Z1538 63),(R u63 Z2392 63),Z3424⟩,⟨Z951,(R Z1745 u66 66),(R Z2619 u59 59),Z3712⟩,⟨(R u71 Z1152 71),(R u7 Z1965 7),Z2785,Z3881⟩⟩,⟨⟨⟨Z516,Z4081,Z516,Z516⟩,(R u124 Z1417 124),Z2294,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R (R Z763 u8 8) u14 14),(R Z1583 u127 127),(R Z2434 u127 127),Z3501⟩,⟨Z998,(R Z1794 u67 67),Z2657,Z3760⟩,⟨Z1200,(R u71 Z2003 71),Z2805,(R u2 Z3923 2)⟩⟩,⟨⟨⟨(R u108 Z568 108),Z4100,(R u108 Z568 108),(R u108 Z568 108)⟩,(R u89 Z1460 89),Z2332,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R u65 Z830 65),Z1618,Z2471,Z3568⟩,⟨Z1045,Z1837,(R u124 Z2687 124),Z3792⟩,⟨(R u121 (R u89 Z1260 89) 121),(R Z2059 u72 72),Z2836,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4049,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1345 u25 25) u59 59),Z2183,Z2886⟩,⟨⟨(R u70 Z673 70),Z4125,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1520,Z2377,Z3333⟩,⟨(R (R Z924 u3 3) u17 17),Z1721,(R (R Z2588 u113 113) u122 122),Z3652⟩,⟨(R u7 Z1118 7),(R Z1903 u69 69),(R (R Z2751 u113 113) u125 125),Z3854⟩⟩,⟨⟨⟨Z466,Z4067,Z466,Z466⟩,Z1387,(R u124 (R u108 Z2259 108) 124),Z2911⟩,⟨⟨(R u71 Z723 71),Z4147,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u63 Z1550 63),(R u63 Z2399 63),Z3433⟩,⟨(R Z976 u4 4),Z1754,Z2639,Z3718⟩,⟨Z1158,(R u7 Z1974 7),Z2790,Z3885⟩⟩,⟨⟨⟨(R Z524 u67 67),Z4085,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1422,(R Z2302 u61 61),Z3199⟩,⟨Z775,Z1587,Z2444,Z3510⟩,⟨Z1002,Z1799,Z2666,Z3764⟩,⟨(R Z1210 u72 72),Z2016,Z2809,(R u2 Z3931 2)⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z4105,(R (R (R Z601 u5 5) u9 9) u14 14),(R (R (R Z601 u5 5) u9 9) u14 14)⟩,(R u89 Z1471 89),Z2357,(R u124 Z3302 124)⟩,⟨Z875,Z1624,Z2476,Z3574⟩,⟨(R Z1055 u69 69),(R u108 Z1843 108),(R u124 Z2691 124),Z3806⟩,⟨(R (R (R Z1290 u10 10) u18 18) u25 25),(R u57 Z2067 57),Z2845,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4036,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R (R Z1295 u10 10) u18 18) u58 58),(R (R (R Z2139 u10 10) u34 34) u44 44),(R Z2858 u127 127)⟩,⟨⟨Z616,Z4111,Z616,Z616⟩,Z1488,Z2362,(R u124 Z3307 124)⟩,⟨Z886,Z1633,(R u57 Z2499 57),Z3589⟩,⟨(R u70 Z1093 70),Z1879,Z2704,Z3827⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4054,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u89 Z1360 89),(R (R Z2195 u44 44) u59 59),Z2892⟩,⟨⟨Z682,Z4132,Z682,Z682⟩,Z1528,Z2382,Z3382⟩,⟨Z933,Z1731,Z2594,Z3660⟩,⟨(R u7 Z1130 7),(R u70 Z1946 70),Z2758,Z3874⟩⟩,⟨⟨⟨Z474,Z4072,Z474,Z474⟩,(R u124 Z1408 124),(R u124 (R u108 Z2268 108) 124),(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R u71 Z732 71),Z4154,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1562,Z2412,Z3441⟩,⟨Z981,Z1775,(R (R Z2646 u113 113) u123 123),Z3733⟩,⟨(R (R Z1187 u8 8) u22 22),(R u71 Z1991 71),Z2796,(R u2 Z3909 2)⟩⟩,⟨⟨⟨(R (R (R Z551 u4 4) u10 10) u44 44),Z4092,(R (R (R Z551 u4 4) u10 10) u44 44),(R (R (R Z551 u4 4) u10 10) u44 44)⟩,Z1442,(R (R Z2323 u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z787 u72 72),(R Z1609 u64 64),(R (R Z2461 u44 44) u64 64),Z3522⟩,⟨(R (R (R Z1027 u5 5) u17 17) u22 22),(R (R Z1824 u4 4) u44 44),(R u124 Z2678 124),Z3782⟩,⟨(R u121 (R u89 Z1246 89) 121),(R (R Z2034 u8 8) u38 38),Z2818,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4040,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1312,(R (R (R (R Z2143 u10 10) u34 34) u44 44) u58 58),Z2865⟩,⟨⟨(R Z627 u69 69),Z4116,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1510,Z2367,(R Z3314 u127 127)⟩,⟨(R Z895 u66 66),Z1637,(R (R (R Z2565 u18 18) u34 34) u58 58),Z3610⟩,⟨(R u70 Z1100 70),Z1886,Z2729,Z3831⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z4058,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1376,(R u108 Z2205 108),Z2901⟩,⟨⟨(R u7 Z700 7),Z4136,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1533,(R u63 Z2388 63),Z3388⟩,⟨(R Z947 u67 67),(R Z1742 u66 66),(R Z2615 u59 59),Z3707⟩,⟨(R u71 Z1146 71),(R u70 Z1951 70),Z2782,Z3878⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u9 9),Z4078,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,Z1412,Z2277,Z3178⟩,⟨⟨Z758,Z4163,Z758,Z758⟩,Z1571,(R Z2431 u127 127),Z3469⟩,⟨Z988,Z1784,Z2651,Z3757⟩,⟨Z1194,(R u71 Z1999 71),Z2802,(R u2 Z3917 2)⟩⟩,⟨⟨⟨(R u108 Z562 108),Z4096,(R u108 Z562 108),(R u108 Z562 108)⟩,(R u89 Z1455 89),(R (R Z2328 u105 105) u125 125),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z821 65),(R Z1613 u64 64),(R u108 Z2467 108),Z3563⟩,⟨Z1039,(R u108 Z1830 108),(R u124 Z2682 124),Z3787⟩,⟨(R u121 (R u89 Z1255 89) 121),Z2049,Z2829,Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4044,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1330,Z2161,(R Z2883 u64 64)⟩,⟨⟨(R u70 Z667 70),Z4121,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1517,Z2372,Z3324⟩,⟨Z905,(R u65 Z1673 65),Z2580,Z3619⟩,⟨Z1110,Z1895,(R (R Z2747 u113 113) u125 125),Z3839⟩⟩,⟨⟨⟨Z459,Z4064,Z459,Z459⟩,Z1381,(R u108 Z2253 108),Z2908⟩,⟨⟨(R u71 Z717 71),Z4142,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u63 Z1541 63),Z2393,Z3425⟩,⟨Z958,Z1746,(R Z2620 u59 59),Z3713⟩,⟨(R u71 Z1153 71),(R u7 Z1967 7),Z2786,Z3882⟩⟩,⟨⟨⟨Z519,Z4082,Z519,Z519⟩,(R u124 Z1419 124),(R Z2297 u61 61),(R (R Z3182 u61 61) u64 64)⟩,⟨Z766,(R Z1584 u127 127),Z2435,Z3503⟩,⟨Z999,(R Z1795 u67 67),Z2659,Z3761⟩,⟨Z1202,(R u71 Z2004 71),Z2806,(R u2 Z3925 2)⟩⟩,⟨⟨⟨(R u108 Z569 108),Z4102,(R u108 Z569 108),(R u108 Z569 108)⟩,(R u89 Z1465 89),Z2335,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u89 (R u65 Z832 65) 89),Z1621,(R u108 Z2472 108),Z3569⟩,⟨Z1048,(R u108 Z1839 108),(R u124 Z2688 124),Z3801⟩,⟨(R u121 (R u89 Z1261 89) 121),(R Z2060 u72 72),Z2838,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z4050,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1346 u25 25) u59 59),Z2185,Z2887⟩,⟨⟨(R u70 Z674 70),Z4126,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1522,Z2378,Z3335⟩,⟨Z925,Z1722,(R (R Z2589 u113 113) u122 122),Z3653⟩,⟨(R u7 Z1120 7),(R u70 Z1938 70),(R (R Z2752 u113 113) u125 125),Z3861⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4068,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1389,(R u124 (R u108 Z2261 108) 124),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z726 71),Z4148,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u63 Z1552 63),(R u63 Z2401 63),Z3434⟩,⟨(R (R Z977 u4 4) u18 18),Z1763,(R (R Z2641 u113 113) u123 123),Z3719⟩,⟨Z1163,(R u7 Z1976 7),Z2791,Z3886⟩⟩,⟨⟨⟨(R Z526 u67 67),Z4086,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1428,Z2304,Z3200⟩,⟨Z777,Z1590,Z2450,Z3512⟩,⟨Z1003,Z1805,Z2674,Z3775⟩,⟨(R Z1212 u72 72),Z2017,(R u63 Z2811 63),(R u2 Z3935 2)⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z4106,(R (R (R Z602 u5 5) u9 9) u14 14),(R (R (R Z602 u5 5) u9 9) u14 14)⟩,(R Z1478 u125 125),Z2358,(R u124 Z3303 124)⟩,⟨Z878,Z1625,(R u108 Z2479 108),Z3575⟩,⟨(R Z1056 u69 69),Z1848,(R u124 Z2693 124),Z3823⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u57 Z2070 57),(R Z2853 u127 127),Z4032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
