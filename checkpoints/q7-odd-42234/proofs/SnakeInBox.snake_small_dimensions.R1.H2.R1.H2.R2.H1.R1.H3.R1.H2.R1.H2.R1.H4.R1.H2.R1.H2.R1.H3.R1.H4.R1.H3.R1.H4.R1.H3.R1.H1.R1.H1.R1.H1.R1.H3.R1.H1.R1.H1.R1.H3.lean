import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 15034171488) (lf 1417261) (lf 1417261)) (lf 47834058006599) (lf 195720318328868)) (node (node (lf 12147957909) (lf 3441009) (lf 12147957909) (lf 12147957909)) (lf 1532083) (lf 1695823) (lf 130307900350637)) (node (node (lf 2214830101) (lf 1523729) (lf 2214830101) (lf 2214830101)) (lf 106115288703129) (lf 188022797295686) (lf 140754200363192)) (node (node (lf 55528894275619) (lf 15704948788) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117023) (lf 123709890928845) (lf 3178773))) (node (node (node (lf 110512261243017) (lf 3244369) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349229) (lf 17047519332) (lf 15906349229) (lf 15906349229)) (lf 1477220814650114056) (lf 61029808136231)) (node (node (lf 10671562903) (lf 3391869) (lf 10671562903) (lf 10671562903)) (lf 846776247694688404) (lf 16040845519) (lf 140203907735759)) (node (node (lf 8117414157133615939732) (lf 1187942) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 123709622509769) (lf 140754602934462)) (node (node (lf 25841275035683) (lf 17047142454) (lf 25841275035683) (lf 25841275035683)) (lf 11806208975238779568176) (lf 123710025162959) (lf 3391779))) (node (node (node (lf 1433745) (lf 3162463) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 128107668906121) (lf 1117024664621449416)) (node (node (lf 10330428900450345598996) (lf 13422362629) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1515577) (lf 123709085556937) (lf 132507192107241)) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (lf 35738221977629) (lf 9150593986187843240136) (lf 1157564758318907584)) (node (node (lf 10920724719606218145828) (lf 14631305280) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197630113) (lf 53332689952801) (lf 3309867))) (node (node (node (lf 1269909) (lf 3506533) (lf 1269909) (lf 1269909)) (lf 106114751783081) (lf 6241787981) (lf 1071986469458493610)) (node (node (lf 6789122479188201341064) (lf 13422362631) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119897) (lf 186923151433796) (lf 9445818463007429755056)) (node (node (lf 106113677893785) (lf 125355600674856) (lf 106113677893785) (lf 106113677893785)) (lf 864795044787617948) (lf 990912328639266970) (lf 3178761)) (node (node (lf 128105521160329) (lf 117661971955796) (lf 128105521160329) (lf 128105521160329)) (lf 55530505183301) (lf 141302345474265) (lf 3522871)))) (node (node (node (node (lf 172037) (lf 3211591) (lf 172037) (lf 172037)) (node (lf 7315267629) (lf 16107913328) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 128108474425541)) (node (node (lf 14295670933) (lf 3539313) (lf 14295670933) (lf 14295670933)) (lf 33538661720085) (lf 6375989319) (lf 1080994218402152620)) (node (node (lf 6241361941) (lf 13422362641) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 122610110881991) (lf 1153058409375531192)) (node (node (lf 55528894341157) (lf 12483739702) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 1008927827197264028) (lf 3211543))) (node (node (node (lf 630801) (lf 3424597) (lf 630801) (lf 630801)) (node (lf 4228259887) (lf 2080870) (lf 4228259887) (lf 4228259887)) (lf 119310502125765) (lf 1612349146650951718)) (node (node (lf 118208171548823) (lf 3506557) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 62127843434569) (lf 1080995317913600174)) (node (node (lf 6375612447) (lf 16107315312) (lf 6375612447) (lf 6375612447)) (lf 103916399583387) (lf 119311441666201) (lf 141304358969569)) (node (node (lf 56628003266595) (lf 14362820694) (lf 56628003266595) (lf 56628003266595)) (lf 11806208974138999439392) (lf 122610245099727) (lf 3227941))) (node (node (node (lf 1695919) (lf 3342687) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 8560262138234951729288) (lf 1117024664621220008)) (node (node (lf 101715094462613) (lf 15033171973) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136309) (lf 8265082710607389065360) (lf 132507191877809)) (node (node (lf 35736342749209) (lf 131951596797976) (lf 35736342749209) (lf 35736342749209)) (lf 4094074925) (lf 9150593986187843141784) (lf 3195139)) (node (node (lf 10920724719606218129416) (lf 15705047104) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9445602264933595480224) (lf 1585320401457250336) (lf 3326257))) (node (node (node (lf 1466519) (lf 3424615) (lf 1466519) (lf 1466519)) (lf 132503030833321) (lf 7315628109) (lf 7584194661)) (node (node (lf 7969822190145161576584) (lf 835591) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279021593) (lf 121510599237843) (lf 15168323762)) (node (node (lf 7084274890716363292816) (lf 136350717116456) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356211759) (lf 6510321749) (lf 3178765)) (node (node (lf 8560118005452542083208) (lf 14227914836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926681079912863791333380) (lf 141302345375905) (lf 3309887)))) (node (node (node (node (lf 188423) (lf 3424585) (lf 188423) (lf 188423)) (node (lf 11611234469) (lf 15033221216) (lf 11611234469) (lf 11611234469)) (lf 13826064583) (lf 130307766132933)) (node (node (lf 117110136348821) (lf 3424633) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608667668) (lf 14027448519) (lf 1957999)) (node (node (lf 12684861595) (lf 14362001425) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 999917878962176150) (lf 7315628093)) (node (node (lf 125905692598437) (lf 117659958689846) (lf 125905692598437) (lf 125905692598437)) (lf 7084410014100092207262) (lf 53332690001999) (lf 3424537))) (node (node (node (lf 1679505) (lf 3359063) (lf 1679505) (lf 1679505)) (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (lf 128107668906183) (lf 132506789388457)) (node (node (lf 14429905047) (lf 139269) (lf 14429905047) (lf 14429905047)) (lf 11437260579666835849238) (lf 62128917192777) (lf 62129856946257)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 123709622493337) (lf 141304358772929)) (node (node (lf 88859811120685952352403462) (lf 1523814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 141300197744825) (lf 140202699612319) (lf 3227943))) (node (node (node (lf 270353) (lf 3473761) (lf 270353) (lf 270353)) (lf 62125695672361) (lf 120410416455883) (lf 130307900334251)) (node (node (lf 101715094462601) (lf 16107044869) (lf 101715094462601) (lf 101715094462601)) (lf 31339772715033) (lf 14430150867) (lf 141303419314385)) (node (node (lf 53328528777241) (lf 100066832859176) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187757) (lf 122610379350171) (lf 3326211)) (node (node (lf 128105521160359) (lf 116561655005256) (lf 128105521160359) (lf 128105521160359)) (lf 1450199766641705027) (lf 123710025212065) (lf 3473717))) (node (node (node (lf 945853788618670228) (lf 3342701) (lf 945853788618670228) (lf 945853788618670228)) (lf 8855234388183685070992) (lf 15906480331) (lf 7584194605)) (node (node (lf 14698127515) (lf 2080775) (lf 14698127515) (lf 14698127515)) (lf 136901614297269) (lf 990910679573217476) (lf 25233924152)) (node (node (lf 8265006124671490523280) (lf 105565196386356) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691405495) (lf 6241820749) (lf 3293453)) (node (node (lf 163830319906859) (lf 17047388244) (lf 163830319906859) (lf 163830319906859)) (lf 125908377247941) (lf 9445746397716005126304) (lf 3440961)))) (node (node (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685025453) (lf 17047486560) (lf 12685025453) (lf 12685025453)) (lf 44535120453701) (lf 1062977070778040484)) (node (node (lf 47830836387863) (lf 3539321) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 14966972619) (lf 1648378493358686254)) (node (node (lf 14832378013) (lf 15033171985) (lf 14832378013) (lf 14832378013)) (lf 9150418326558640242840) (lf 123709622509781) (lf 141304358756543)) (node (node (lf 125355869667493) (lf 12214648886) (lf 125355869667493) (lf 125355869667493)) (lf 35738356260913) (lf 123710025195735) (lf 3178785))) (node (node (node (lf 112161730035856) (lf 3490135) (lf 112161730035856) (lf 112161730035856)) (lf 16040468655) (lf 128107668906181) (lf 136905372803273)) (node (node (lf 18143619768341) (lf 12080021509) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552530070) (lf 132505178595533) (lf 1657386792662171728)) (node (node (lf 10671579287) (lf 105563317338136) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 136904298930377) (lf 141303419248833)) (node (node (lf 1384489) (lf 2080954) (lf 1384489) (lf 1384489)) (lf 141300197728441) (lf 9371954918370892693662) (lf 3424553))) (node (node (node (lf 1319057) (lf 3375461) (lf 1319057) (lf 1319057)) (lf 91882494582086001678942224) (lf 119860593524939) (lf 131407411765419)) (node (node (lf 119307817394325) (lf 10200743943) (lf 119307817394325) (lf 119307817394325)) (lf 35737953542169) (lf 1761491) (lf 9445818464107210014896)) (node (node (lf 87046200935750735069642768) (lf 116559507521576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557138605) (lf 122610245001371) (lf 3482023)) (node (node (lf 128105521160357) (lf 13422608456) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 141302345490641) (lf 3408183))) (node (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 14832738501) (lf 132507057873125)) (node (node (lf 120409073901723) (lf 12080021521) (lf 120409073901723) (lf 120409073901723)) (lf 101717107875993) (lf 990909030104334484) (lf 141303956185273)) (node (node (lf 29139809902627) (lf 14631206964) (lf 29139809902627) (lf 29139809902627)) (lf 106115691372719) (lf 123709890977997) (lf 3244303)) (node (node (lf 129205167055019) (lf 15705227350) (lf 129205167055019) (lf 129205167055019)) (lf 125358554316997) (lf 15705342179) (lf 3547567))))) (node (node (node (node (node (lf 548899) (lf 3227973) (lf 548899) (lf 548899)) (node (lf 7315234859) (lf 15302606948) (lf 7315234859) (lf 7315234859)) (lf 56630151028807) (lf 195719848296484)) (node (node (lf 14295441557) (lf 3457393) (lf 14295441557) (lf 14295441557)) (lf 1482805) (lf 5436465223) (lf 132507057823949)) (node (node (lf 4093911069) (lf 1523857) (lf 4093911069) (lf 4093911069)) (lf 136902151184565) (lf 188022797295638) (lf 140754200232120)) (node (node (lf 29140078370853) (lf 131953475846196) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 123709890928797) (lf 3195157))) (node (node (node (lf 92369178460297) (lf 3342673) (lf 92369178460297) (lf 92369178460297)) (node (lf 8707709976289488486564) (lf 1917030) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142154248) (lf 196819964190790)) (node (node (lf 12282175639) (lf 3416479) (lf 12282175639) (lf 12282175639)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 140203907735727)) (node (node (lf 1302559) (lf 1916945) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 136904298930391) (lf 1153061708313116862)) (node (node (lf 56627600613411) (lf 12886425664) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238779568160) (lf 140202833862871) (lf 3457315))) (node (node (node (lf 1695889) (lf 3211615) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 8560262142083443769540) (lf 1117024664621449384)) (node (node (lf 10330428896601853558792) (lf 14227767301) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35737953558581) (lf 132505178579145) (lf 141303419363561)) (node (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (lf 4362575925) (lf 8265118743802991411352) (lf 1157561459784024256)) (node (node (lf 10920688686960707141640) (lf 123158187999296) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7121298999747529801888) (lf 53332555735073) (lf 3178801))) (node (node (node (lf 1466517) (lf 3539301) (lf 1466517) (lf 1466517)) (lf 132503030849705) (lf 7315529805) (lf 1062978719843958954)) (node (node (lf 7969714099905612644488) (lf 14227767303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953443865) (lf 186923151433748) (lf 1859795)) (node (node (lf 123705863938201) (lf 11275124776) (lf 123705863938201) (lf 123705863938201)) (lf 851282596235411612) (lf 999919527894007962) (lf 3211529)) (node (node (lf 6789194545579406164104) (lf 14631469140) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042054213) (lf 141302345474257) (lf 3277117)))) (node (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (node (lf 4094009381) (lf 16644784248) (lf 4094009381) (lf 4094009381)) (lf 98530627489893313900199942) (lf 128108474425509)) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674337476644) (lf 7449731143) (lf 1080994218401956012)) (node (node (lf 6241624093) (lf 13422960712) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 122610110881943) (lf 893021)) (node (node (lf 88253503491431971867082756) (lf 105565330604086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 995415378645057692) (lf 3277079))) (node (node (node (lf 9887797121271134814212) (lf 3473749) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449485359) (lf 16108044400) (lf 7449485359) (lf 7449485359)) (lf 128106595147973) (lf 1612349146650951718)) (node (node (lf 118209782161559) (lf 3539325) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973103861798) (lf 62128917192783) (lf 1144046262788145326)) (node (node (lf 4228112407) (lf 16644186232) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 136903762043033) (lf 141304358969537)) (node (node (lf 56628540137507) (lf 1786042) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421881) (lf 140202699612375) (lf 3309861))) (node (node (node (lf 113261375897744) (lf 3375457) (lf 113261375897744) (lf 113261375897744)) (lf 35737416622121) (lf 8560262142083443769480) (lf 131407546245323)) (node (node (lf 119307280507029) (lf 15301640197) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558569) (lf 8855378520966094717072) (lf 141303419347177)) (node (node (lf 53328528793625) (lf 136349643374616) (lf 53328528793625) (lf 53328528793625)) (lf 4094074909) (lf 9150593986187708924056) (lf 3219847)) (node (node (lf 97318121824421) (lf 131954281152576) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933327044768) (lf 1585320401323032608) (lf 3375413))) (node (node (node (lf 1728663) (lf 3457383) (lf 1728663) (lf 1728663)) (lf 132504104607917) (lf 14027432139) (lf 62129722662989)) (node (node (lf 7969822190145161560200) (lf 1916935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719541) (lf 121510599237829) (lf 2039929)) (node (node (lf 8264866511433774596240) (lf 17047027752) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356211743) (lf 53332555767837) (lf 3195149)) (node (node (lf 8560118009301034123400) (lf 15705210964) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747322053) (lf 9445746397716005191888) (lf 3350935)))) (node (node (node (node (lf 319495) (lf 3457353) (lf 319495) (lf 319495)) (node (lf 12684992683) (lf 15705309280) (lf 12684992683) (lf 12684992683)) (lf 14362935495) (lf 130307766132901)) (node (node (lf 954862087519273109) (lf 3449251) (lf 954862087519273109) (lf 954862087519273109)) (lf 103915996995749) (lf 14966989007) (lf 62129856897103)) (node (node (lf 14832345243) (lf 14362484822) (lf 14832345243) (lf 14832345243)) (lf 7084382990303170461848) (lf 972895731106496662) (lf 208914457788476)) (node (node (lf 125906229469349) (lf 14631223350) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751483038) (lf 53332690001951) (lf 3473689))) (node (node (node (lf 1417373) (lf 3408215) (lf 1417373) (lf 1417373)) (node (lf 11879702699) (lf 17047617648) (lf 11879702699) (lf 11879702699)) (lf 128106595147913) (lf 136904835899593)) (node (node (lf 118209782210711) (lf 1187845) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 101553310987325458780586000) (lf 62129856946225)) (node (node (lf 10805829783) (lf 98966247473176) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 136903762026697) (lf 141303956250849)) (node (node (lf 100617059377319) (lf 1917114) (lf 100617059377319) (lf 100617059377319)) (lf 106115691323553) (lf 140202699579599) (lf 3326247))) (node (node (node (lf 401425) (lf 3490145) (lf 401425) (lf 401425)) (lf 62126769446957) (lf 129206509478091) (lf 130307900137643)) (node (node (lf 119307280507017) (lf 16643981317) (lf 119307280507017) (lf 119307280507017)) (lf 66524279136297) (lf 14698586323) (lf 141303419314353)) (node (node (lf 53330676293661) (lf 12483625000) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187741) (lf 121510733439179) (lf 3350935)) (node (node (lf 128104447402121) (lf 117661166649416) (lf 128104447402121) (lf 128104447402121)) (lf 1613893) (lf 123710025179345) (lf 3506485))) (node (node (node (lf 1220629) (lf 3162479) (lf 1220629) (lf 1220629)) (lf 8855301943827497320592) (lf 14027432133) (lf 7315693645)) (node (node (lf 120409073885339) (lf 10200743953) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 8117540287063797563540) (lf 25233924152)) (node (node (lf 2617548835) (lf 109963242962996) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 6241820701) (lf 3326221)) (node (node (lf 102816082665643) (lf 14631485526) (lf 102816082665643) (lf 102816082665643)) (lf 116561924391109) (lf 9445746397715736690848) (lf 3473729)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3342667) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906250925) (lf 15301656676) (lf 15906250925) (lf 15906250925)) (lf 40136939708425) (lf 1044961022799544484)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571364) (lf 16040714443) (lf 140203907735787)) (node (node (lf 12684861589) (lf 15033573472) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433495704) (lf 119311441764553) (lf 140203773386943)) (node (node (lf 125356406538405) (lf 15704965174) (lf 125356406538405) (lf 125356406538405)) (lf 35738356162593) (lf 123710025195727) (lf 3211553))) (node (node (node (lf 647215) (lf 3539287) (lf 647215) (lf 647215)) (lf 11745452199) (lf 119310502109321) (lf 136905372803241)) (node (node (lf 18143619768329) (lf 12214255621) (lf 18143619768329) (lf 18143619768329)) (lf 828762948696850582) (lf 123709085573321) (lf 1657386792662171696)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 123709622395033) (lf 1157564758855909600)) (node (node (lf 22542605918217) (lf 109964048269376) (lf 22542605918217) (lf 22542605918217)) (lf 141300197728433) (lf 1843297) (lf 3457321))) (node (node (node (lf 1450129) (lf 3391845) (lf 1450129) (lf 1450129)) (lf 91882494649641645491191824) (lf 128656686547147) (lf 129207851638955)) (node (node (lf 119307280490633) (lf 12080021511) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023605) (lf 1794259) (lf 8892402629997261095088)) (node (node (lf 106113677910169) (lf 117659019165736) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138589) (lf 999920078253867210) (lf 3514795)) (node (node (lf 128104447385737) (lf 15705112648) (lf 128104447385737) (lf 128104447385737)) (lf 55530505150531) (lf 123710025113761) (lf 3424567))) (node (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (lf 1482931) (lf 15906480325) (lf 132507057873101)) (node (node (lf 14698373275) (lf 12080783412) (lf 14698373275) (lf 14698373275)) (lf 136901614297257) (lf 990910679573102740) (lf 141303956054201)) (node (node (lf 55528088969251) (lf 123157382692916) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372703) (lf 123709890977949) (lf 3260687)) (node (node (lf 102266259734699) (lf 131955757547606) (lf 102266259734699) (lf 102266259734699)) (lf 1630279) (lf 1876069) (lf 3359043))))) (node (node (node (node (node (lf 1161964990027055108) (lf 3342661) (lf 1161964990027055108) (lf 1161964990027055108)) (node (lf 3288703013) (lf 1785958) (lf 3288703013) (lf 3288703013)) (lf 56630687899719) (lf 1603340847750348836)) (node (node (lf 12147990677) (lf 3482023) (lf 12147990677) (lf 12147990677)) (lf 33538930286629) (lf 6376005711) (lf 132507057823917)) (node (node (lf 6241394717) (lf 12885426193) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 188022327394326) (lf 136904768684216)) (node (node (lf 55528357437477) (lf 136351522422836) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 1008927827197329612) (lf 3227925))) (node (node (node (lf 109961364504713) (lf 3375445) (lf 109961364504713) (lf 109961364504713)) (node (lf 1433647) (lf 16107044966) (lf 1433647) (lf 1433647)) (lf 1477224663142137864) (lf 196819964190758)) (node (node (lf 14429659287) (lf 3441021) (lf 14429659287) (lf 14429659287)) (lf 1499191) (lf 1712209) (lf 140203773485263)) (node (node (lf 2214846487) (lf 1917073) (lf 2214846487) (lf 2214846487)) (lf 103916399648939) (lf 123709622509721) (lf 140203706269886)) (node (node (lf 56628003282983) (lf 13423296584) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238779502624) (lf 140202833862863) (lf 3178789))) (node (node (node (lf 1433759) (lf 3277151) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 7969930299079227113608) (lf 1080992018976014504)) (node (node (lf 10330428900450345598984) (lf 14362001413) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339772813353) (lf 132506252353741) (lf 132507192074449)) (node (node (lf 8191210140627843104918) (lf 10201382936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362575917) (lf 9150593986187843240088) (lf 3162371)) (node (node (lf 10920724715757726105608) (lf 125357211287616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9445602264933595545776) (lf 1585320401457348688) (lf 3211569))) (node (node (node (lf 1728661) (lf 3359079) (lf 1728661) (lf 1728661)) (lf 132504104607919) (lf 6241755205) (lf 1071985919098699946)) (node (node (lf 7969822190145161576596) (lf 14362001415) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023593) (lf 186922681532436) (lf 1859763)) (node (node (lf 123708011454621) (lf 15704850472) (lf 123708011454621) (lf 123708011454621)) (lf 864795044384964764) (lf 1810525) (lf 3227913)) (node (node (lf 8560118009301034123428) (lf 123159530176596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042086981) (lf 123709890896033) (lf 3211583)))) (node (node (node (node (lf 565253) (lf 3375433) (lf 565253) (lf 565253)) (node (lf 7315234853) (lf 2080986) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 130307497681093)) (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674337476628) (lf 7449862223) (lf 1067481769849749676)) (node (node (lf 10805813403) (lf 14227767313) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 122609976533143) (lf 892989)) (node (node (lf 88255274378863047984037892) (lf 109963377180726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833775) (lf 1008927826794610844) (lf 3375385))) (node (node (node (lf 1286289) (lf 3490133) (lf 1286289) (lf 1286289)) (node (lf 4228243495) (lf 16644915320) (lf 4228243495) (lf 4228243495)) (lf 119311039013063) (lf 136905372803301)) (node (node (lf 12282224791) (lf 3383707) (lf 12282224791) (lf 12282224791)) (lf 1396149973103861782) (lf 53331750395977) (lf 1144045712696787118)) (node (node (lf 6375596055) (lf 2080785) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 123709622493385) (lf 141304358904033)) (node (node (lf 56628540203047) (lf 15033909344) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744829) (lf 122610245099679) (lf 3162407))) (node (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 8560262142083443753096) (lf 131407546245291)) (node (node (lf 88520954929289) (lf 835589) (lf 88520954929289) (lf 88520954929289)) (lf 35737953558553) (lf 8855446076609906966672) (lf 132507057856721)) (node (node (lf 53330676293663) (lf 17046896664) (lf 53330676293663) (lf 53330676293663)) (lf 11658630518499183001628) (lf 122610379350227) (lf 3227907)) (node (node (lf 101716168335525) (lf 136352327729216) (lf 101716168335525) (lf 101716168335525)) (lf 9445602263833815416992) (lf 123710025212121) (lf 3391797))) (node (node (node (lf 1466523) (lf 3506535) (lf 1466523) (lf 1466523)) (lf 132504104607913) (lf 13758980293) (lf 62129722662957)) (node (node (lf 120407194837147) (lf 16107044871) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 121510599237781) (lf 3080313)) (node (node (lf 8265006124671624773776) (lf 100067638165556) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1432179870104141854) (lf 6510321741) (lf 3244301)) (node (node (lf 8560118009301034107016) (lf 131955623329876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840344261) (lf 8302034753247350751392) (lf 3375425)))) (node (node (node (node (lf 581639) (lf 3490121) (lf 581639) (lf 581639)) (node (lf 15906218155) (lf 131956428636256) (lf 15906218155) (lf 15906218155)) (lf 14362984647) (lf 128108474179749)) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 16040730831) (lf 62129856897071)) (node (node (lf 10805813397) (lf 1785873) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594024) (lf 999917878962077846) (lf 141304358887647)) (node (node (lf 125906229502117) (lf 123157516910646) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588483047582) (lf 1576312652513787934) (lf 3490073))) (node (node (node (lf 1679517) (lf 3424599) (lf 1679517) (lf 1679517)) (node (lf 11879702695) (lf 17047683192) (lf 11879702695) (lf 11879702695)) (lf 119311039013061) (lf 136904835899561)) (node (node (lf 963870386419859607) (lf 10200743941) (lf 963870386419859607) (lf 963870386419859607)) (lf 105015642742935) (lf 101553901283135817486237712) (lf 62129856716849)) (node (node (lf 12819112095) (lf 100065759117336) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 119311307448473) (lf 141303956250817)) (node (node (lf 11678318759) (lf 16107651184) (lf 11678318759) (lf 11678318759)) (lf 141300197744817) (lf 140202699579551) (lf 3375401))) (node (node (node (lf 663569) (lf 3514795) (lf 663569) (lf 663569)) (lf 62126769446953) (lf 129207314784459) (lf 131407411962059)) (node (node (lf 119309428007063) (lf 2080773) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136281) (lf 1745107) (lf 132506789224625)) (node (node (lf 53330676293657) (lf 105564391079976) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665325) (lf 121510733373595) (lf 3416479)) (node (node (lf 97318121808009) (lf 14631370824) (lf 97318121808009) (lf 97318121808009)) (lf 46734143692867) (lf 141302345490649) (lf 3522869))) (node (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497287824) (lf 14832771277) (lf 7315693613)) (node (node (lf 12550660251) (lf 10201735192) (lf 12550660251) (lf 12550660251)) (lf 106115288719513) (lf 990910679573217428) (lf 25233924152)) (node (node (lf 1306066984232058915) (lf 116560312827956) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691405471) (lf 12839366271999003951132) (lf 3162383)) (node (node (lf 129204361732267) (lf 123159664394326) (lf 129204361732267) (lf 129204361732267)) (lf 125358017413317) (lf 9445746396616225063072) (lf 3506497)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12684992677) (lf 15705342052) (lf 12684992677) (lf 12684992677)) (lf 1477224663142154308) (lf 1062975421309026468)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163571348) (lf 14966972615) (lf 132507192090831)) (node (node (lf 14832345237) (lf 15302008932) (lf 14832345237) (lf 14832345237)) (lf 9150449853405299277976) (lf 136903762043093) (lf 140754603065566)) (node (node (lf 125356406571173) (lf 131953610063926) (lf 125356406571173) (lf 125356406571173)) (lf 35738222010417) (lf 140202833862875) (lf 3277089))) (node (node (node (lf 9961593105864873607174) (lf 3195229) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 128106595131529) (lf 132506789159081)) (node (node (lf 31338296188951) (lf 1523717) (lf 31338296188951) (lf 31338296188951)) (lf 855785096552431766) (lf 132505178595529) (lf 1657386792661942320)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 136904298930329) (lf 1157564758855909568)) (node (node (lf 26940786647049) (lf 116561118134336) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728417) (lf 53332690051153) (lf 3506473))) (node (node (node (lf 1712273) (lf 3424613) (lf 1712273) (lf 1712273)) (lf 97318524526761) (lf 1679437) (lf 1071986469458690250)) (node (node (lf 119309428007061) (lf 1523719) (lf 119309428007061) (lf 119309428007061)) (lf 31339638497305) (lf 1744981) (lf 9445818464107209818288)) (node (node (lf 123705863954585) (lf 14631108648) (lf 123705863954585) (lf 123705863954585)) (lf 864795044787683500) (lf 999920078253867162) (lf 3547567)) (node (node (lf 101716705222793) (lf 131954818023496) (lf 101716705222793) (lf 101716705222793)) (lf 55531042021443) (lf 141302345490593) (lf 3473719))) (node (node (node (lf 10182836931263069331460) (lf 3375473) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 12550856883) (lf 15906611405) (lf 132507057873069)) (node (node (lf 981886983952629915) (lf 12214255633) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297241) (lf 1761367) (lf 136904835801273)) (node (node (lf 29140078338083) (lf 125356405981236) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117047) (lf 121510733455565) (lf 3293455)) (node (node (lf 128654538801323) (lf 136353804124246) (lf 128654538801323) (lf 128654538801323)) (lf 47833655337027) (lf 59930162274341) (lf 3490115))))) (node (node (node (node (node (lf 73733) (lf 3162439) (lf 73733) (lf 73733)) (node (lf 4094042157) (lf 1917146) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 130307766132963)) (node (node (lf 14295474325) (lf 3506545) (lf 14295474325) (lf 14295474325)) (lf 31339638464533) (lf 7449747535) (lf 1080994218402152652)) (node (node (lf 4093878293) (lf 12886089792) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 1540282755446259734) (lf 1153058409375531192)) (node (node (lf 55528894308389) (lf 17047126068) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866551) (lf 1008927827197329564) (lf 3277077))) (node (node (node (lf 109962438246537) (lf 3391829) (lf 109962438246537) (lf 109962438246537)) (node (lf 3288719399) (lf 16643981414) (lf 3288719399) (lf 3288719399)) (lf 114912455614661) (lf 196819494158374)) (node (node (lf 100615985504407) (lf 3473789) (lf 100615985504407) (lf 100615985504407)) (lf 31339772698647) (lf 53331750412361) (lf 140203773485231)) (node (node (lf 4228128799) (lf 16107044881) (lf 4228128799) (lf 4228128799)) (lf 103916399648923) (lf 136903762043081) (lf 141304358969585)) (node (node (lf 56628540153895) (lf 14228602964) (lf 56628540153895) (lf 56628540153895)) (lf 11806208975238511067168) (lf 140202833862815) (lf 3195173))) (node (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 8560226109437932765320) (lf 1117020815994978472)) (node (node (lf 10330428900450345582600) (lf 1785861) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339772813337) (lf 132506252353737) (lf 132507192074417)) (node (node (lf 1318945) (lf 15704719384) (lf 1318945) (lf 1318945)) (lf 4362575901) (lf 9150562459341049888920) (lf 3187075)) (node (node (lf 10920724719606218145800) (lf 12885737536) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9445602264933595545760) (lf 1585320401457348640) (lf 3309873))) (node (node (node (lf 1269911) (lf 3408231) (lf 1269911) (lf 1269911)) (lf 106114751766697) (lf 7315497029) (lf 1941613)) (node (node (lf 7969822186296669536392) (lf 1785863) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023577) (lf 1531274456545656852) (lf 1728691)) (node (node (lf 123708011454617) (lf 131952670539816) (lf 123708011454617) (lf 123708011454617)) (lf 1564735) (lf 53332555767885) (lf 3326217)) (node (node (lf 8560081976655523119240) (lf 125358553464916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926090784102505085681668) (lf 141302345474209) (lf 3277119)))) (node (node (node (node (lf 73735) (lf 3408201) (lf 73735) (lf 73735)) (node (lf 11879686315) (lf 125359358771296) (lf 11879686315) (lf 11879686315)) (lf 118211393167559) (lf 125909316706469)) (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (lf 1387139475112755220) (lf 14027448523) (lf 1080994217999302828)) (node (node (lf 10537361557) (lf 14228267092) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 999917878962176198) (lf 761917)) (node (node (lf 99517413531813) (lf 116560447045686) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833759) (lf 1826911) (lf 3408153))) (node (node (node (lf 1417361) (lf 3539285) (lf 1417361) (lf 1417361)) (node (lf 7449468967) (lf 2081002) (lf 7449468967) (lf 7449468967)) (lf 128107132035271) (lf 132506789388489)) (node (node (lf 14429708439) (lf 57349) (lf 14429708439) (lf 14429708439)) (lf 1396146674501730326) (lf 62128917192781) (lf 1974385)) (node (node (lf 6375858207) (lf 2080913) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 136904298930389) (lf 141304358904001)) (node (node (lf 88858040197222780681601030) (lf 15302344804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691389105) (lf 140202699612367) (lf 3211559))) (node (node (node (lf 139273) (lf 3440993) (lf 139273) (lf 139273)) (lf 62126769446959) (lf 181424653697099) (lf 130307900334283)) (node (node (lf 119307817394327) (lf 1916933) (lf 119307817394327) (lf 119307817394327)) (lf 66524816023607) (lf 8855446076609772716176) (lf 132507057856689)) (node (node (lf 35736342732825) (lf 98967321215016) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187765) (lf 122610379350219) (lf 3260675)) (node (node (lf 128104447402149) (lf 17047224384) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 141302345490653) (lf 3424565))) (node (node (node (lf 1728667) (lf 3539303) (lf 1728667) (lf 1728667)) (lf 7084346957107568115856) (lf 14832738507) (lf 7584194637)) (node (node (lf 12550643867) (lf 16643981319) (lf 12550643867) (lf 12550643867)) (lf 101717107974297) (lf 121510330671253) (lf 25233924152)) (node (node (lf 8265006124671624741008) (lf 12483723316) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1432179319744348190) (lf 6510321693) (lf 3260685)) (node (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (lf 125908377215173) (lf 9445746397716005191840) (lf 3408193)))) (node (node (node (node (lf 1122313) (lf 3539273) (lf 1122313) (lf 1122313)) (node (lf 11879686309) (lf 136354475212896) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 1062977070778040516)) (node (node (lf 30238650343447) (lf 3506553) (lf 30238650343447) (lf 30238650343447)) (lf 103916265447573) (lf 13893198023) (lf 1648379043718479918)) (node (node (lf 12684894365) (lf 1786001) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433594008) (lf 999917328870719638) (lf 141304358887615)) (node (node (lf 98967590600869) (lf 125356540198966) (lf 98967590600869) (lf 98967590600869)) (lf 1581121) (lf 1576312102153994270) (lf 3522841))) (node (node (node (lf 1679533) (lf 3473751) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 128107132035269) (lf 128108474212521)) (node (node (lf 1253401) (lf 11274616837) (lf 1253401) (lf 1253401)) (lf 855785096552530086) (lf 101553901350691461298487312) (lf 62129722499121)) (node (node (lf 14966595743) (lf 12483493912) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 136903762026649) (lf 141303956119745)) (node (node (lf 12215238823) (lf 16644522104) (lf 12215238823) (lf 12215238823)) (lf 141300197744801) (lf 8265145767599913156766) (lf 3408169))) (node (node (node (lf 1187977) (lf 3539297) (lf 1187977) (lf 1187977)) (lf 91880723694654925561987088) (lf 129207314800843) (lf 131407411962027)) (node (node (lf 88520954912905) (lf 1187847) (lf 88520954912905) (lf 88520954912905)) (lf 35737953542185) (lf 14698602707) (lf 9445818464107210014928)) (node (node (lf 87045020344130017658339344) (lf 109962437656616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399665309) (lf 122610245066955) (lf 3449251)) (node (node (lf 128104984289445) (lf 123158724870216) (lf 128104984289445) (lf 128104984289445)) (lf 55530236715075) (lf 123710025179297) (lf 3359031))) (node (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (lf 12282405043) (lf 15906513101) (lf 13429734148748914294828)) (node (node (lf 14698143899) (lf 11275477032) (lf 14698143899) (lf 14698143899)) (lf 136902151184567) (lf 972894631594852500) (lf 141303956185305)) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 123709890978005) (lf 3211535)) (node (node (lf 129205167038635) (lf 14362132566) (lf 129205167038635) (lf 129205167038635)) (lf 125358554284229) (lf 15772459235) (lf 3522881)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3211601) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218149) (lf 136354743648356) (lf 15906218149) (lf 15906218149)) (lf 12101424440460528091144) (lf 1062977070777794724)) (node (node (lf 10256632915856673923078) (lf 3375485) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 828761849185206420) (lf 16040714439) (lf 132507192090799)) (node (node (lf 14832607389) (lf 835601) (lf 14832607389) (lf 14832607389)) (lf 105016045559987) (lf 119311441764505) (lf 140754603065534)) (node (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (lf 35738221944865) (lf 123710025195679) (lf 3359011))) (node (node (node (lf 1302673) (lf 3277149) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 128107668971721) (lf 136904835670185)) (node (node (lf 18143619751945) (lf 12885426181) (lf 18143619751945) (lf 18143619751945)) (lf 855784546461073558) (lf 132506252353743) (lf 1657386792527724592)) (node (node (lf 12819095703) (lf 14630977560) (lf 12819095703) (lf 12819095703)) (lf 35738221977645) (lf 136903761928345) (lf 1157564758855778496)) (node (node (lf 89462576903014139050622984) (lf 117660629778496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197695665) (lf 53332690051105) (lf 3522857))) (node (node (node (lf 1237141) (lf 3457381) (lf 1237141) (lf 1237141)) (lf 132503030849709) (lf 5436448837) (lf 1071986469458690218)) (node (node (lf 101715631349897) (lf 12885426183) (lf 101715631349897) (lf 101715631349897)) (lf 66524279119913) (lf 51132995510293) (lf 9445818464106941382832)) (node (node (lf 123708011454623) (lf 123156577386536) (lf 123708011454623) (lf 123708011454623)) (lf 864795044787683484) (lf 999920078253801626) (lf 3383707)) (node (node (lf 128105521225897) (lf 17047289928) (lf 128105521225897) (lf 128105521225897)) (lf 46734412161093) (lf 123709890961617) (lf 3506487))) (node (node (node (lf 10182981046451145187332) (lf 3408241) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1499315) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 1286173) (lf 12215001142) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 52232641372183) (lf 140754200363224)) (node (node (lf 55528357404707) (lf 12080431156) (lf 55528357404707) (lf 55528357404707)) (lf 140200686117039) (lf 121510733455517) (lf 3326223)) (node (node (lf 128655344124075) (lf 17047404630) (lf 128655344124075) (lf 128655344124075)) (lf 56629748359235) (lf 195720318328900) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203c21284b111a218ec45b8b2f05a222ea5d9cbad0a4e230429188c90582003400382e3116e1c045d8c63b0c6a234446584b1173e2ebe5bb8424975b0b043814b89801a002439388d10ad22e225b4c827114621325accb59160622fa5acc8b3059a0b6417188bb117222dc5a08ac5036613642898511093a050c0254ae59652209c41687550eb61f4c57288bb16822b82572cae5161b203c3db800d0016001c5b481c5084a22dc2588b5895c72dfc45c800d0016002457188c3051e2c343e94ae396d61d643e88ae2885f22cc2d185150e421c745548135085d2dae37f84d10a260fec00680070f76204c21088c117222d3c5b588ba975712c42124ba98b1e17225d3c2f10e092e965c78b9e974703ec19d4ba18d0600e23dfc75d0f7d1ee644987b8973f00340058602973b067c0e24b9b86fa2c8a5ccca450f9d2b565cc840515aa21b25ccc19f0c7e23344608b97880a189a5a5c00d000e18fc5a54b9586e22d425c9c27d070e0cd25c8c00d0016001c38186ff05f60bdc31c8633116e22fc46888cb04aa07243018b8f96ea1eda5c6cb7d0f1d2e2e120804a9713139c25888290b962e1e3ab884e970b1fbc1d14b8385e21c0a5c0c75b112e1bc25a7c00b000e18fc5a74b7f86061c0a571c00b00122b8a5bec8a30f992b96005800915c92da6006800716d210945bdc4b111a12de62cc851095c72b8c3814b6b8a4e2dac37f4b77901e2dd6451885a96e721543ca4b718c721bfa5b7c7d7115a1fb25b6c75711212da631d8b6911992dae466863f16d3069c45b4b678eae22443774b658c7e2bda5b1c14307292d862d9804a96bf2d7c1be88d496bf22cc46388bd11aa09f419d8b570e420afc11d8a7696bb00340038b290e06230c2998b4b969623025adc6690c012d6631d88d096af09f415c83b906692d5613683ca96a722f41c388d496a309f415c4b4f838a22da5a6ca970c4d2d2e210840511992d2635084bf0db92d1e44a8a970c492d161f88038968713944614b4184ee0bc415c4b3f8eb21eea590c2ed16412cf62d48b3b88ae158a59cc37711792cde2b484e6966b223c599c8a311412cc628e8704965f2b145918b2d848206d2595c51d0e0510be29187290b4617cc28a84910dfe10bc2084b29801a00242724b278a4e1bfa592c37714992c8e13b82eb0571146626885190b461442590c8b7163f002c0038ad995b2071258ec5ad0a2d2c6e13683cc962f134c58b4b19958e0a2a58bc5770ab91f563ae87d4962b0c3413681ea96232c444134b13961e22e2588c755111e1bc2587c6f3111e228c3e6828e961b1394585c75b10592c263aa885b0c052c1e2728b0590be22144154b038e562352580c28f15ff20b457ec8550fa52bee4078af99146209a57bc3070e092bd63018af3950e1f42578c47d0b112bbe26885190a22168c46a4aed8c462bae55c888c95d300340058603153a1bca458c89111262202457c5ab0a2d06c639488d4800322c400088af007a06c43bc87b191161ec2573c2f70e012b963808ae386060a3c45c4ae191722b7e0058009051d2b7617b870295b31eec3ac8ad895b70fbc2264ad9912a1bca56bc89715ab108440ac75b10292b4e29986fe95a31024280848d0c452b3e18187350e01202e3bc888b10152b36202842095970fec3114ac989a2146c2894ac78de62a6e54d87cc957f00340038abe958b09dc17882ba95871ccc37f4ac1834e233255fc4210906109255ec2c5034e0a3c3138abb8f962ae64568864956f0f8c3014ab58e5214f43814ab38cde19c40154ab186b200e2557c4d10a3a1442556c61b0c3211ec34280389557186c30c847b07e52aa624f824500952a9e393871c954b11c410a803894cf299c5094aa388e21582193c6e7064e1572550c1f3066d2a7e1c5838900952a7642d8a9b9146223a54cc09d14952a5e442886a952b01c4549c07309c52a460bb861c951b0e2c2da872494db13543744a6794ce29b40fc81f712362864500845708aa136c0258039151a03ec140838b023e0cd2547c33502861572546ca6d03f2246c50c8a0114ee2a2e07d855c95130dd419a4a6794ce136c5004a878eb2217a542c09b05592a0e1f184e09503069c1554a7f813601e453cc50309c629be537883094cf299c53c4a7d88fa197253cca790ac6280253dc6510dd129e653681f91402246c50c8a778b6216bc0254a758eaa1f341464a738cae1c7a538c755104e138a537c75f104929463af8a5094bf00140c48a5e94db28645378a6714da1b9419d86e312360e2c1c4804b140216bc2b14a6f94ce29b4372833b123628641c583890096115c5004a6d923628645368a650cca299c500845700960e245354a6d9432299c1c58a6b85020cea534c65f0cca0884238803894cf03ec5004a658d4e1a940254a638eee1d2e01587478e961daa3a2c7470e8a0012530c00514bf00ac3a2889b0ed1297637982ab14b7223452cc8ad0fad295652a877494af20c43af888d0dd9295644d881c94a71d7c2028a5190ca188a527c4570b5e156a526c279069e0cd2525c1ab035a2926002803d0e9222743bb4a478eee00f2522c7571149290e04784f694830b3c3784a3f811e0a7a51dca3b147128f616d898a947728ec51e819313160b944a84a3d94760b4c167819312a928ee160829b147328dc4c582db12d928de16482cf12e1) (ReplayFast.packedGroup 6 0x2c00482c1161d2c7e0d88001116a2c7c5a1c53516052c7e0d88001116a0c14010809501ce023c5814b138eaa21342e34b03918600340048aef89ca2b064138ab58eaa232e44786ec90270fec40948c596da1bb2153c2a71189204e0068007119117464428812854f23342e882a6919310842e8c8130eb2107e44a86ec837f06c40df8b5511710e7e5aa81b0837f06c400088b5001a00240df86f1111e22543aa8759104e204c27288c30a3e14d41cf88c4837f06c400088b5001a0024378888f112a1d543ac882710261394461808f037e23142e8839f03620fbc57488ca837f003400481b10de2223c3aa882709ca230c4488757109e000445a841f037d174627b84d3118d107e1778305163e22ea1cfc8c1119a0a9e00680071599070e57c888e837f000445a8095011e134407284f50a22051c2b285d10b1e171c46441b1800222d446981bf058206c43808bc70e0506c646981b111922c0c45f81bf001a002c00381c311720b5c45b82a70c6a18fc31d88cb1182234430184b1175d0a9e46981bf0582107a0e1c8d303622c0c45f81bf0582000445a809511662ecc37b81c3156a231415388bb16822b141cf8bc0956b025446981bf160622fc1608bb30dee070c46081b1119200340048007156a230c5bd84e48387002c0038b650c722eb445b88d110b60b2c12a875511761edc562819f038506fe4698001116a06fc005800915de2f1c58688b9051e1f343aa87030f6e0bf418888bb158222da586c3090e052bbe006800b0012074c45c828f0fa61d6c37f882d1685074e1848700837f234c58188bf001a002c00481bf03a622e414787cd16261f420e9c8d3160622fc0df8b910df21bdc0d888c9000222d404a88b3001a002457784e51186023c0738027161a074c5d24b91801a002c413882b16271d543ac87b710be2c4c30188d1119618d45c888b6956b234c00088b5012a22cc55a88d4837f06fc5d94b438a6e2d0a5d9c8d3083f1c1446a800d0012000445a88d30a6e230c27288270eaa203c29588c50a7a232429f88c1000e1c9c4688bb3096213fc20f41bf91a62c0c45f8001116a002c004830905fa0c4445c88bb037e22da5e3c00d000e14dc29f853d118623044648b7b16512f163af88310a012f0e2958704854f0a9c16588b70c6a2d9446588cd118210145cf8b4f0c4d2eb63198bac9783009c07480e7022a04d40b64bbf8ebe21943134b7b904e20ac3aa8759101e217c5bd8424977b1a6c5534ac18016001c5604bbb91461eda0dfc28f0f9a1d543db87ef11aa002c003872711a209540df82a917730d0c1d04b7b96262dea5dbcaf3052120d64498834976b22b44184bb38a6e14fc46188c1165215a42588829170e1712586c63516ca232c4608b9f16ea2c32577cb6515de22dc466819f034e2e9656288ba95832b040e24b918016001c5a94b89843a0a7a5a9c25503912d3e55c885895df18cc5778b4e962718b45d64ab586122ad4295808f09a22abc07284f50b6a04640b64aef974a232a000c0950002234c577809b11762c4c17082e7117222fc590cb9b11a92c4e577809b117600044698095001600245898b5316412de63bd88770fcd2dae25285f0967310143114b2184ee2c82591c5f70dd12bbe00088d3012a2bbc16082d505ce22ec45f8b9511792bbe00088d30de2231404a800111a62bbc45f88d51672002c004888f0eaa1f3414788b9164622ec37888c515de22fc0058009111e1d543e6828f117223343bf8ae9116e232c17f819315aa22f25aec08916b303ec0384aef8de200340048007111e225c3aa875b104e1e5427280c71186055457788c896ab002c0048b0e96430afc15c819f16412d2e27782a0966f0bfc5aa4b1f916e1dfc4664b1b85fe2c6a420c89b10812c260068009166d2b5613c834f05351dfe0d38b1e8ea7212405ec03d0ea61dfa000c095017a026c04c88bb16962c2445c800105820b7456a88b6800322ec58488b91696002c0048007051e00043e687d30eaa1d6c3c7880f105a031c59488c30a5e23240aa88bf05ee2d725a5c00b0012001c58188bf161222e416c828f0f9a1d543c780c702aa2ed2584cb5316812b56006800b0e022d2c31a880f1612232a55fc4b10b910e7e006800716ca230456a88cc800322ec0008abf170622e40058009000e1c0c37f82fb116e0e7c0e487b7165f1d543e6834305210e7e0058009073e095414888d10fa218b43ac88cb10be2e7a000c8bb00022afe56e88be8003001c00480c70f261d6440987bb11760034005870317220bec46088b7157e10840e281c904961014000442f8dca197a05ec095118a10bc05e8b2f085e2d64291851d0a4e232446188c117122352571c0fb0ac510be5d98ae31192148c21788d495cb135c5bc4ae397660034004800715c6147429388c31182139441387550f1e031c0aa88bf15ca2ce446a4ae3976600240038b6b018e055457188be96d70034004878f0f261d543ac882716d62d0a5d9cb03117e2ecc5dac1b111912ece006800b0012001c0aa80c70f1e1e443aa87570f9a209c427828f09ca22e446184d10a3a2abc2c785c70aca2ec604484f4975b2e7c4654b2f975a149c460852311920b0400680070e022cbc45c82dd176222da597c2c10e022ecc45f8bad0a4e230428e88c30a4623240068009000e15a427388270eaa)) (q (ReplayFast.packedGroup 6 0x22443ab884f0f9a22343af883118aa244c3ac89290b1e010c01f891b0b6e2e1c2e38551121630dc47f8c551226310c2c7805d00b2015c2818501184e02541fd88f50a6a318c0714c3791f6240c61b82f511ea2e4c19e850301720a3261bc37d00b60164017802d079630dc1e14b3d91f61bb4446875f10622fb44838c55122624bc2c7805b00b2010c01f802f005a0b041648b3d11fe173c38c85b70786154461bc36314f62d5a5f6cbed11421d544478759125224bc621858f0aca31fc2ce891b170e30d4378890b11ea14d461b4c7f97da22843aa888f006200b42c485cd0dde30de16782e7186e23fc05188f498fb134c3744bed925e159448187591252310c2c7805900ae00bc49289170b3a134c48d8b87186a242c47a853517da1c4c19e834311f6023c13c80eb09ee0a8418283ef03312fb629a805d00ae00bc3338669123a17dc1f784f70c3a11340478637032d1d664978c551226310c2c78565008600fc3ac85cf0e321c54393872f123616dc495890709a6153c2a88c3511ea2fb447f82cf0de22234447875f0eaa20c44508c7d011e240c13c8503012a01c263ec907005e00b447d8365068631ee3898667124a240c32e86e506692fb62c7892f0eb21c9c495872f120e15942e7891b18aa30d447a803f008616dc2a8871917da00bc01682ef18f52fb6489802f005a1bb4446875f10622fb463dc3651726240a5f6c277057229ee04a85028eb324bc3ac88ff18e6240c1c3871e8eb315946218c55122624bc5f6890700ba016c3ac892b18e61b74376888f0eaa228463d833d068623ec4818925122e09e4269855114f60ce23accc730eb131de5da884a8eb3017402d86df0c7618e449088f71216069c16584050e3e189c1b3875897db2fb463ac37712052fb663a88ff00b601641e583c905820cf463d889f18ee1d7c49587d7061a0c3c47b88f501362fb263dc05d00b61c4c63cc667124a1a6c36e4c7785822d9a63ac37d0e3e31ce34d892498e3246c5c3890a98df2ae444f4c6d915a21f2635c279066931a602c805705820b2416a88fb11ea147c633c08f01d52d9e5b388a498ab31544974c6596662132631c4ef088931861b382aa98b301cc62c475b8eb6214a62fc6910e3d317604482a098b70c54047831a98b30f4c27b4c57830e18023acc86b0eb21f741554c558b5600b401885a30b11314e2958b0c98a31aac32e4c4f8cce17fa626c62315722092405c80b00792e1e6228b870dd9312e2938704989318fc47b8c47834e1892622c4b10b891f6e44987da90d3224c4344ab7830e0a2c5798ab6988724bc018802d0b1a16742c54c418356189261fc405187b12c428088310ebe212c2e2475b97fe1d6c4434c3b907221543ef4c3981ba03540384b139626209a537c40507c6140453784e09813017402b80430062302261bc05900ae0b0417380e911e930d617381550de2171c5c3cb87112130ce31689211252069c618c255038d30be04d81550a0620c43af884b0b8d30b60aa85c698572ed44464c299622138a613c09b0a0530962818b81970220e2611c09b00f2140c60dcc1b0519308612a86ba983f16742f84c1d8d22188a60dcbb50f9530662c786910e39305e17d82ba974b2e9455b4c15860e1c02609c14b0b9130465d28600981f1bd454e8600981b116c2b14c0b85ce1bca3fbc5f90dd11d763ae87f698130fe420a8446980f2294602c75710ba1802522ca4510b9300e17882770535300625886b897ff12c435f4bfd8d2218925fdc3e10bfd2fe60dd80c297ef15941e984f897eb069c3134bf38ad2246a52dc6f314b60ab2272c3e309c92fc6202892097df1d7c3eb8bed855e069c4904beb867a0a6a5f4c14f00ea03023a4c89d0e912f9e0aa83a897cb1a4435a8ba90e492f8e0a98a6394c600f25f0c09b0a092f7e105820507512f7604d82ae97b7101425886b914a221f25ecc36b013a0ab25ebc14d06d60e9a59ec05b00b20b6c1648b3d120d2f5603c84e497a71a445e8c19f0c491da63b4802a979f0b043794bcd830e2ada5e5c5ab12252f261bb83c8978f01e42714bc187c617fa5d9cba50bfd2ebe17086f0975b2c1c2ff4b9d8dda22343af883112422e462028500967b2cf447f4b438dda01e45a1889696bf22a45a1cb0b09c52cf61be83ca964301e41464ab5956a228258fc3e30bfe2c142704b0f89ae2cf240cc89b10310d7e23683f886bb0d7c019835c9607134c2ae4adf88ee11cc30b48cd85e60ada460c47907e522de23c83f89027016402e89131236148c2f947bb85ba0064063442d93fe14744f8439f8a2210b428b42a78d4212f436f41bf86fa1c820d8c095073e22fc0d882a7116e06fc16f88b905a62c8445d477f8a7617ca1cfc1b10efe0e7c45c477f902606c415388b705ca233415388b70362025400580070efe1bbc45d889504ee1d6415d87bb1739204e00088b503620bbc45d82a7116e0b94466877f83620a9c3bf88b6854f2b7c46081b1054e06c400088b51026147c581481395be23040d8809509b2204c2894adf8362000445a8b43163e22e45878001116a008404a80e71722230c5948061105a1d6c3e98ade96ab0b6c3784adf836202545aa88bf15be0b245af88ba974b2a743764b91812a2c7c45c8b0f000222d4010808301cd2c3e58781b096f7090c0f54b5583620e7e16d839e961f) (q (ReplayFast.packedGroup 6 0x101448b8577123612c429b88f5064a159405d8c93080a32d205dc86510d622b4442884b101a20dc21185050176172a407c4e912420c9402e8059005a00c42b2890f0b1a32b42f9853d0a7223d44858405101e24744138cb58c46217e348871d125d209e020886710d6228c4428827106e138c2828079012a026c47d88ff158a0bc438086350369203e02e805b07c613844128827105622b4451888510ca203c42f8623084232843488019125223dc31d86de90bb224c1e9885d0bfd294e529882495b714cc56d4829912620a2659c89310b91e4644987909027061c55e44e9902613a44958913005a00c428e85230b1932c61408902995f1cac3814813922e13a449583251226135c2888813008200fc021803100d2019c49786e9181a158c32a87250e3a1cac3aa8390994f196c2b1481389d224ac1928ca70b76204c656c729125d329e48984e912560c9401680310b1a02c4557481191262042274c91309d224ba3f0c7f90fc131d62fb861695db0b3c15644e989d224a46398aec981b019c6064aed864a324438e44e9922e329c2bb891b15da146c48584b10a3e23d42b286ed1122224c42785cb02aa241c4978c7509d2240a655c65b067132a632d833a994f243c576802d006216342908525121623d42b286ed111e2494451885b194224742fb8b4311f609ec48b8ca589ae1ba2651c2770dd132863348bc095db245c1928aed09ae3276058851098d309f43744aed924223fc6508095122e135c192850f125e31a4377888d15da22b434887d7193a1c92634c32500ba0164016803118d20b3c2c689070e6217ca576c3fb15d9328648b84d7064a144264fc06900ce0cd264ec3670559326e54b88369933017402b8043192f10542254c95991a1fca649c92f19231d544814adb8c662b6a647cb810a012b6e02e805715b53236442888299171014258841c991309e43744c7b8082010c63d4c838dda070e0e184e0990309ec3744afd89a2143a416c82d15fa0a3263dc5f70d512c4658884e098ab0ab454c82aa8ef31de401e4c43813630de2028504986710145b3c501106e2214435862290a7172c3afc85510a51d5648b84e9070e23fc1bb89070eaa1ca4396892b12520b3c3af8b67170b1b9437183250aca24942fb80fb123a158c334865b0e260cf419c475f89b62cf23aac031005a16342698b3d09d20e1c47f8377120e1c5c1b383250eaa2a9c49582cf0dde241c167802d00621634492888d0ebe1f5c37284d3064a00bc01680fb0ac6196c19c83650112162c03847558dca00b4018858d09a6246c48383250aca00bc4948743124a17dc07d891d0ac619a432d8339067a0d943898c81114223d43aa82cd02aa2e125f7c0fb18192eee222890a967b0a043744b358d361c923abc75700e61f3c1464759966a1c4a2c5c095055913a61408759064a010c018802d0e4a30dc2c584e9006200b426d858a94e719a42ff4759864a010c018802d0b1a1624269872509d303ec2b1833b0cb2116a192c565005e00b42c78c430eb224a459e892b17de241c5dd88ff14e60bc413b84e90b9e246c63d884d01121d5414e88a1064a0d82274cbbb11fe29cc13b8b3d12560bc45f7892f188631540218041007e00bc0168b830a5e13b427485b7053a15441b086e9070e1c7c19d865703f929ce5dd88ff17de24bc018802f005a0d944818b9304fa0e1c2a8806f0b12173c020802f0dd20ccc53981fc97772fbc6218b3d12561d64494892f18aa244c2c78565008600fc61985cf0e321c5448d85b70a9e15444838bbb18f6212c3af88311906320602c8057061214dc6334c7b80b2015c2e285c70962055448588f50a660c246334bbb920e017402c8057005e00b447d836506860b0c5dd8c7b113e2284452875f0eaa1d5c418884d0f9e17142e3828d09620554039890b11ea14cc22580e307f6318e04a8506986731544898bef120e2cf44958c430b1e15946198c630dfd30ce2b2858f188631544898b3d125624bc5f789070eb224a4020802f177623ec619833d120609e4640875510b6245c26985510dd20ce40fe85f7123a022433482a1190f05dc3004c858cd22472640cbef120e2cf44958759125231544898c430b1e1594419884d1902246c2978b0d1907309c47a4c818b8a171c2588155121623d42998b0c98672eec47d8c8111ee0b2c12a8c8311421d543f7887f07420d9c38f869118661aea641c713186719a4619891c97770d0c1618c8111ee09545dd4c818c6a18fc48e8921121619a42028713178a227a5ddcbbb1216248463ec1a718e310142808b4d969a20da5ddc633124224740d38669030e1c4c0e08bbb114130ce63186ff0e062c343198635058223d448588f7184e006441d87bf1865318e29b852f11ea30bc48d4bef925e31d462a8913125e2cf44958bed11fe1cac02d8059005e00b41e583c905820c0c186830f06c623dc47a809b064a2fbc44f4325867a310c3ac89290aca1c4c3338669124a245c48e85f70a9e31f4192866297db1cac02d805906fa0bdc1e54b3d925e2fb44838b3d18c623fc5cd806718e1318e62a891318c623d4376888d0ebe20c463fc58f184d31c61be8a4d1205318e59e8bed120e1d644948c430b1e159402c8057011e0c0407585cd0a6a31c259ecb3d188630de2bb8916967b2fb4483892f0aca1bb44478755167a) (ReplayFast.packedGroup 6 0x24ea5f2c9e719de263c06684170786051c66a89ef0dda225c42a879519c227c439789ed17ca27a242dccef131e033420b890d1186243c31f863d13d227bc4f686ed111e223445188ad10b622843e688311a020cf41a78353077a0d444ba8ce5007219a4146828b08ba17fc3898189021200ac3b7876d10ee222c3c3880307ce101c5f0807e9a0333bc4c780cd0c7e27bc376889710aa1e5431e89ed13d2105c1e1814719c227c45f2c3c3028e1cc45f289e499c3005c010893b01360b540624be5911e228c42d86690c0205dc2ff88911126213c44a888510d6220c48688c3121e078c680819f0d222f9431387250d7e101c2c784af0b8e0f9c2b7880313c6222c53b876d047600ac199818904f225d25bdcce119de263c5bd8d0b12ea18dc04a80cd09fa33544f782c90dde223c44688a3115a1f343eb82af033e07ac6838021078604cc05a4b7b99c22dec4f84d158a7e1c125bdc9e716f60254677898f0e561cbc4f789ed0cd21bb4447888d114622b442d87d70c0205dc0f28ad5033e25d416482ae96f72dec670c3bb193d3366348872496f718fc4f789e90c7a27b404a8cef131e033427e83970372243447189f10e62279433486ed111e225444688a3110a22b442d88830fae18040bb8ad512ea0b2415782ad033e06b40f18021016a048c68f8cd8819b03344f44145833e0aba066c9e1121e03346708637028a27c438f87211a0a16cc0108a9f04c22dea0a2cd1513e20f04130890f13d6347438a814514c9345631b8d0b12ea33bc4c78c4b13de0b24377888f11461f3468a89f1127618dc62589ef19de263c685897505921bbc44688ad0fae2254442886b111e228c3e68397121a238c487872f0e6227b468d8d07033e0abc15580971a43189468fc6930d2a2de601e8b7906d9346e1408d1a9a2b14a401080e701d201cc1e0828f02ee07b2670c9e1121e345467089f11a0b1c7c39084a10b6a168c54f8261078a0f2c1a9816a99c3345406689e119aa341467089f094ab295401e4ce193de33bc4c7893b05aa1bbc44a888510d6220c44788a310b6279c487872f13da19a430081771a3e07940cf8ce10c49347e12482610d761a4468eca8d16c21c92682cd0513e13466250804a9a0b18f44f689ef19de263c49d82d513ce34641408731121e346c1de8d050b6a051607a81449a370cd467e83c29a3319a43778895110a220c12486bb1a2f1a446844d15819a2784294802101d2056c4f08d0513e1335e31f8704819b278466b80cd13e1344e13689ec9a231dac3d38ab3031a343e03a828e9a1b05dc14540cd8c6e243c686871f0e4216d42d185b3153e098412183c5079607ac1a980cd02d53436677898f1a1625d431b80950e5627bc16486ef111e223445188ad0f9a1f5c157819f193e341e19e83bb1a0d342e0c98ad499af279c66b89f09a0f0a2c0bb81e499af278466b8cf797421c8266bccef131e33dc4f789e1082e0e5c39789ed0cd2341c49d82d50dde223c44a88a3110a216c441886b0c0205dc68486910d7618941248227033e335c0f24d09951a3412683c0a91a09340644788951146221442d888310d6180435d862502ee3402682c90f13d6278c5328d038b561c92680c24919ff067c0f14ce18d22338267bc9e10c7e149c67b4cfd826204340b54cfb8042059c29d80e899f30f4c252844499eb18d43804cef921e0bcc5ca827d056e06cc67789ef19ea27c2636c6b910cb31b44324cf799aa1c1a67ac72b19e533be67789e10dda2254442886b05e609f415b819f13d22e54059890f0366012c4f885b317f933ce38f8721094205040254cf1910a1a44435862899df27c4179827d056e27a40cf8b95012a1bb444a888d110a22b4435883119da2ff65fe872499db163c2814ceb966621fa674c3ed0c2d339e19d8333022229a2672c2c1059225d41a783c299c727c44f486f5112a2214435819f19c62e5c4f04ce384860904670c725174316ac4f146898d0a2e82343c687006e1a2266fc06f0fed337648787130aca278c4d389eb19b603e45324cdb89b6157266cc6690d721aec30084ab040a095c01e87750f85335e4de872f13da1a444e8890d11c6335c4ac863713d2279c33486010bfe188c35c86bb079e120c102825708161f0c403c89b100d335e0d389e899ab1cac4f84cd3827e050c5574cd18b221724667c4830a0133361dc83ad056d332e39386fe95d71bbc575862686f70dec05382b8999311dc2644cc78c7630525bbcb770841331635183890e3d330e0c383e315b53306316861e997f0e3c3904cbd89ae157265dc4d10a3a13d265bc8630faa0a3254fc04b153e32da65cc38f196f16d43904c93830e324c62b4cb5827e145a64cc45b0abd1dd644d877499272bcc1454b4f880a2d3a639ca0b0a6627525a7c623169e17fa5ddc7250e3a0ddc3a14873913621ca5c2c03d013e1dec43b878a95b71384582860290bf326c280482787c6107457d84e0817702ec4948325125e31cc553480f84aa1afa05dc3250176324c42f40bb89d2248405d890b080a209a05dc4e91242203c05d84fd15b6326431f891d11ee19a44138b8507a617fc42c885b115a228c432887f18921aec47f8255120e2fb449748279242188c43388a31142209a5c2c05d00ae0fec2028bba904f245c40784d312062e1459e40bb9242203c299890b09d2)))) (q (q (ReplayFast.packedGroup 6 0x1ddc33489e113ce27ac63f8ce58bee1974236861c97430f141e3824904da051c5d089ec975303344e8836d13de33bc4c78cdd12ea0b2437788911126213c44a8885110610045d489ed13d6338e34d871e975312c45ff86b904921a441e58723028e2ea266ec36d13de100406689d1121e0d3c52683c5078e04c4124826d04c2051c4f6804b174227942d28720974312c43768895112222144498883109e1af42e486910b1e1c8a200c4011a352de6118822f05551f9603a834b051910061b689ef019a27443f2830b127633bc4c782ff12ea2ebc44688ad10621f5c4488893109e0b041cb890d11c627c439889e509622e844f0809b055a0abc11684010b2616445bc44018b92141c0a5840116f12e8606689d10e62279425887e506160db42a589ef127633bc4c782ff12ea2ebc44a888510d6220c44788a30f9a0b041cb81b9121a230c67f8d1717421af435c820913d2347462081ad1a451dc601588470ee11f963f289f099ab1b9c19a47e586da27bc06689d10e6227943768895110a21ac3bb89e10fca31fe34888a1967227a23f2ccef131e0db44f780cd13a21bb44488893109e12c448787250b1e17240a389e314ee09846728ce31a411dde677898f06da27bc06689d113ca1bb44488893109e2254442886b1106223c45187cd096206e448688c3121e2e8439286910d721af433486710cde09244f589e714ca342c4f4897518820b243bb833d05160a340c687ab108e1dc4015856f0f2b04042e5477789b20f0c0ad81330a9614421dfc6d908ee1b7a1b6ccd506da278406689d113d227c438f87210d22163c619436d93e2335467b40cd83720e5c677898f082e0334160830d13de0c2c49d836d13e2243446188e318be0efc04d86f3112a223444b8885115a215443587d70f2a0abc156822d13d231043118409080e1ddc0938b788eef031400f87630e931d2400243bf99ee27821b6c9f1019a0b04677898f061a27bc17f89750dde223445687d7061624ec1df809b055a0abc63f8831072e1cbc39889ed13ca34044f486ef111a22b43eb809b055a0abc1168831112a22144358883111e228c3e688a103723104613890d1186163c2c9872506da33743f2889d1a210efe066830d13de0c2c49d8cef131e0bfc4ba83bf058231fc4f08d09037227a43bb89f09a47344412b889d0f89347644688ad0fae2254442886b055e18a404a83fb0a291dde1cb872f0e6227b44f286ef112a22144358883111e228c3e688a1121a230c471890f18822d1c0cf81ad1a3a1c5466e867113d629940918d11113a1ddc3e2803d04ae12ac35e4d118ce2344266ec90d1186337268ec90f1a3a348612381f913d52d1e5a386ee9a13345c4f84d01872e2434471872f13da34044f44c7f819a0b0418689ef19de263c17f89750dde223445688310fae22544428883111e228c450830b127606e4684809b055e0ab41168d2113e20e5c48688c30e5e1cc463f89ed13ca1c543348cdd8d761ae466e84af06960d243a3c25700561d1c3e24d218d2227c463fcc7f0e4934266848d1b93da1cbc4f8442f885e0cca68cc02b07ce1db4401c88b100534264f080cd13e233fe160830d13de33bc4c782ff12ea1bbc44688ad0fae22544428883111e228c450839703722434461873113ca19a468486910e2a337435d86b906960d24257802b0ed622743e2825719f708a411382aa99c307e419943bd877a27a25f2c81f1003227440043bd921a238c34887230b1e140c280809d0c42347c15540cd877a03345f2824904da09844f68ce113d233bc4c7890f1a3627c438f87210b4e3462670c3bd19e52f96677898f019a2f9449d809b077a0f141e5833d069e051c4ba82c719e627bc379888f111a225c45188ad10aa1f343eb879505160abc670817719fd33ce31f870097cb0ef4677898f019a2f94124826d04c227b46838cf319f627a468dc9ef13ca1bb444688ad10622254442886b110627c448688c311c61c7c39086910b1e1af431286230956101c54c850299e70ef44878cf313e1341e31f87078a7e1c1a5f2c021077a33bc4c780cd072e243447183c5067a0d3c4ba8b7b13de0b24376888f112a22344518885115a1f3443587d7051605dc0f681e30c7a067c4f489ed055e0aac04e8d2096f718fc68a485b804203821dec9f119de263c0668b7b077a216c4f3826119aa27bc27e86ed112e21543ca888d115a20c43eb8895110a21ac441888f11461f346858975059209b44f683c104920e5c48688c311c61cc44f28be51276151404d82af055a08b46838ce102a2052c1b687e50fd22274423876b0efa2acc01e86bb090e1afa683c637121a238c4f48d010d7a188c25283fb0895340668f8621025e141a5f2c9750c6e00840708073051e05dc0db81e890b70ef413689ed04c2092466a89ef0dda27c444a88851106243c33486bb0d221c9453b89e2877b33bc4c780cd10b618dc685897517ca0cf41de8d0097cb33bc4c7885b1a1625d431b80cd121a230c48783c3028e33544f782c90dda223c4468897114622b442a87cd0fae1e5467081ed03d605dc0c8819f05160a3c1578107013624ec03f81610f0a00e4445845d0eda0d24015485b99de263c06689e710b62f9419e834f077a25d4680ccd513de3394376888f111a228c45687cd0fae0a2c6838177033e07b415780210136) (q (ReplayFast.packedGroup 6 0x11ac2644dc391f6012a6e0c56913c536fe26884f69b7b10145144dbb8256049c0624db9825e1644523483f8aea1d4441f4ac7958e0a326dbc7d10ba210726b8c56d1ae136d625385c89b6709fc15c4db18a3a14dc49e40018012001c00080c29b5f0fbc30f4dad884a24226d5c3ef09e136a60bc8a609b4f049c2e34da58e0618cc2a14da3891614026d0c36d148e1da41ec87489b3f00740e24d9d8aca366e1e98c829b3314fc6c8482d905a138a0ddc1bb0c4d365e115822f03810f661ec84e09b2b0f4c30e4d9387c6139a6c8c6330dfd35fe1878d7e9b1f149c2264d8d80f60a326c5c1370791362600c81c69b0f17dc340861c9b0b0064212466b8cd612bc35c4d8380fe1e143bc4d81893233726bfc52b0e0535f62b585670e952c0603c8b01178d35ee6a086ee9af3147437f4d77830e31665ba8b7d0c0631641474d75815614426b9c1a5034629226b8c4ad0b8935be30d8617043e065a6b6cadf099135ae12a83a09ad302ac15c4d6783060a2a6b2c2550ff5358e51584b113b5358631686189abf0c3c3844d5d8f0201fa6adc9df1ab309545ff4d578a6e355617e87029a9714dc6a54d538962108a6a8c05500a217226a7c53f0e05353648b804a800b0fa400288049a970c3c3814d4985fa1c026a3c1570ea21e726a2c5671a870f942704d419a820b9416d894e9a83255416f89709a7f1bbc69f82d305be25b269fc94f0592254269ec1f50cc134ee249849d089534e625784ab14c534de21a84390db534d6048835b053934ce04d85069a6304dc0b54d2f8d1200e41f8861c9a5b100432e4d2b80921264694c6650ffa07ea693c1410169349624e84149a2334445154d23896200642114d2192d628a45fa89a09a3b01143554d1b808a16e268bc6c30d96197261dc50318760aba013c057004d344e6898951059a24c2689c2e3059624d2688c6691439342e11d81fb005e012a684c93f0136264a683c4f7023a13c2682c27b14d92276192857d113922b605882b8913709ec44d48a38cba1ff4347489d8a9e15fc3fe803891370224445c29f053a221610e819890ef134c22a854f10ab0fd42784847830e0a2a41ec533107318cc38247fd8cba085433247fb82aa0b8c1d447f98422065a3f5cb6f07411f260c28600803b013c00e401b809e006a00fc04f003d0076007801c8037003c00d401f801e007a015c7eb005500163f580048f671fac3e447ad8fd61eca3b3c7eb0ecd00f6423803c8edf21dc3b7475190ee1d423a7c8770e9d1d36445874c8f53222c3d4478591161e123b2c88b0ec91e9e44e883c8f4722743d34783913a1e0a3d0c89b0f591dee451877a8efb22b43be4773915a1dca3cbc7f90f2d0f4642a83d08f3f215441c4175910a05d21e8c7fd07a11df63fd83d082eb1e8c0ba477b8f4205d23b9c79f02e900f63be803c8edf1dec01e402b8ee600aa3b6c76d00551d463b7802a800b1d44002474f8e9e00123a6c74d00092a660088a989497004c5254cdf80da337a606c4db18192fbe26d8bee8eeb17dc3ba4be985b22fa25abc38716ad34061888d0699ff18d4418437b85ea0dea12dc05304b50966029825882af01440ab415980a2056203fc00900fd095e02982568317002c0c5418d8016063204fc011013d06be00981ae88170054205440d802a10321f4c00d07d10f9e00683e689670154259401d800e007200dc007003512de02a84b6896b015425a401f800e007a03ec00900f933f6108819c99ef0c0c56a4cef85fe342a664c05d1991133e02e84ce8993017426444cd80ba1332265c05d099509c602d827084df016c137427580b609d20b4c05902d105be02c816e82e301640b8416b80b205aa139c05b04e505b602c816c99cb016467e4cdd88da116a63fc6350e092ea60c781fc9743055416c83a296c3047c2c68ab3806e0d9254fc4570ab5299622b865c93df1b6424a86e09143309c49d489388ae128a441c4d70a1d0336066837713e121ae1638a8490630c3438047d7804203aa3e7c6530ac11f36145877791261f3a3bac67f0cba11b430b476b827a0cd2200c67b0cfa00e21dec20505150db63ba803c828b08540fe40cd93e210041b689ef019a27440a2830b05fe24ec4ba8baf112a317c442886b077a27944488776877b0db44f780cd13a227c40a2830b12760bfc4ba8cef131e2ebc44688ad0fae2254442886b1106223c45187cd0582100462f890f03720ef44f6876b0eef22844f0476b8e4233142d98a9e877b24ec1cb890d118612c435c86bd041233ec12b87c5113a1dac3f28ab2828b1004677898f06da27bc0668cdd12ea0b24377888f112a22344518885115a1f3444187d710621ddc4f2889113c20514124826104ce344c44889e1072e0ef435e86bb094a199c487866913ce27ac5b0815f009629942d2872296c317dc1e3833d06a60a2c01c817719ca29942d385f108f218720a2c90f078a0f2c19e8167051624ec0128177013605140f148918b461c823bbc36d13de33bc4c78cdd12ea0b2437788911126213c44a888510d6100406689d1121e2ea4333877713da09b41e5814716c2278463f87230dba163c25285c896c309b41e58d0502b61c846628b608eef03344e8836d13de33bc4c7840117422ea43338cdd12ea0b24377888f11461f3419e828b02ee0d444878353007216ec44a888510d6) (ReplayFast.packedGroup 6 0x95437788b10d753d56268851d09e13d4e23e811f00713d4613c8e5c9e9f131c29685ea97f719cc5fd4f4d8b6a3d2e1c087208c0b1f1c12b400d801a002c302487196fa2ccc16d83431e3a2c6477b8d8d0cef083452f8467005621c433b4e6989a639a45814b6980f63d145b484e29e9323d40254f4785860aaa7a2c1530ad6171a72cc44d1cb211227a1c9f705560ab40d3809b128927de54089f69e8310e44604f3f80b6015c0f386fd03c53cf61298a62979b06245e64f11808200fc0218d4d07a613c427c86f100e613f437580b70b76152420b888d176a223c5be84dd11ae22cc79b858f186a119479c83e70ffe1d147888f3b811223ea79cc3cf0a013cde7068b02983f017402c8c1e9e6b047c08983369ca30b147284f3388f60fd2798c66b0ed13cbe1e985fe9e5b14d40714f2b88da1162794c21904e53a1e1738e869e4f08440fd4f25822a0f22791c11902d53c861648b189e3f0a74150830703313c761a1871294bf0f941ee8a5e9e333c4c78a8d971e313c6e28284890a053c666b98a47038208243a54d97834a365c3124f178132140c09480c09e2b1804789c18502f62982788c181051d3c3e04d80c09e1b14e437f4f0b965a0ae2583c079160d3c2631d87089c6b1cdc71a45db8bb61112783c2551842203c3fd848709652f361a48b18960f0f8c5838bcc9e0b025415f4f0386862c6275ec59d1d793c0620283e31ba10ffe00c83fe9dff02cc15f4ec5836a090c7624efd878e0f0c369873a9df70f5c3014ef9833e07a277bc70b19050ffe1ff84209deb0d0c5d088c50fe13bce2b484e09de3115c34e865c9ddf156c776c4a10cb93bae35285af0e493ba639286c30e413b9e0558b949dcb0e1c3924ee390ca1af2770c24303693b7e59987ee9dbb1dbc3f3836e9db71cbc1be871e8f5f1ebc0d74ed7845a3b5a76cc17305153b5e11383a0896f120c25b4ed595f22a0a769cb7519413b461b383a29d7709546f24d67812a3aea19fc33f1acd3b3e1a1828c9d9b1a6c3a14dbf8a3e36fa765c1f906753b26704801a9d8f1ea40c64ec58476197a761c24507293b060fc838906752f661618bd89d7f0d0c1454da9830636a26c6c3411b193af6396871c9d77051c0714c2b98562e4275cc34300f215a44164db58b2236d275bc6690e253ad61578a5910953ace39a86390e113ac611d81fc9d5f1bc4756cc2b0a093aae12181b69d53134c27c4ea79532140a5c0cb81184d369e2c98da69d4b027428147e394b20aba1a6c7510fc60d32751c3810e62169c3904ea1834e0b4c5a34e9f847209c274ec3670b1e1c9254dc2e115353a6e1d3810307413a6622f846109c13a5e08583a3020a0404271410b8216041c27145298a52144274ac24f16f21aea749c59d0e413a460fc865e9d1f137c1474e8d824e298a745c187181d3a260a1813d066d33b65da8cec9d0f05541d187f116da302a742c73716fd38ee12a81a71c761892741c52b1d030c443814e7f84aa070273ec1a7038139ee02384109cf30d0c55b48478686211a73bc5f10dee17b273ac40517e930160c38255180a1fc41d04e738cce324a738c0eb01ce04cc0b64b1382aa2c4c5e34e6f8686172c63287129cdb0ddc39587209cd70f941ee8a609cd312642b04e678822145a0b8c17102d2175c09a8720826f04dc0b64e658cea398e1a287129cc306243004e5f8d0219fc01c4e5d811e0a725a6c03500661a3241dcb4d0a090e6e0d3809b080a00645f0883710762cfc3cb87e1038e03141cd82b09cb718e42264e5989221052524c4070812292272bc5911a652bd657a828a9cab026c4a64a7594ea1f62729c33504260cea728cc571926069c42c83431572296431282af055604ac68f4e4f8d7222c43774e4d83261862725c1871809053e1a3814f075139261568e3906d60db2723c13702d139161c383329c87064c340867f05360a7c08d80389c83299c4d64e3f9236012a52fc18114bd38f617882b69c77219435d4e39855a08b415747cd86860b643e64b4589ea13dc08f8b44956334d45584d298dca34a271bc513093a104271ac52f15b936b602a804f1b5938ce0398ac69c6309ac36e4a9b80f22ebc54d828c9c5f1cdc56e4e2d8cd21ae2590c2d9164138ae21583f49c53134c2bb84f49c4f1cdc6c8c5391b2138960c381c49bd701546f544e980b2017427485f09c470f7c20e4e219c42016402e83250be9388602c805d0be5387e00a80110a0938761b687610039386e01588229c3314b42bb84d31b55385e1f786169c2b0b8c709c155074d38460d186249bb7376c32f4e0f88da0fd2706c06109f1382e202841c9c131d943b64e0793fe36f42804e058752380e3ae88569bd337a420e4e018b8a04a42e54dff895e119c35c4d9582ee36521fec3fd0a0137f60a981090b8d37ee268851b09e137e628f84f49bef14fc41c4df58c32187431983f29be72e641464df189a628326f7c3ef09ed37b633786b89bd7014c35e4d3980aa34e26f4cbb51019379e05682b89bcb12c435e4de3892213326f0c5331b55377e33c86169bbb1fe43314ddb8ff218626ecc56b00f6138a6ebc4db1bab09fc3744dd3834e28426e8c0190841373e09e80709b9b055c3b7879c9aa7172423085c691c300540078d5311c1372e24b84109b9305e46d047c98cea1f226e3c087024129760d38a5c9b8b))) (q (ReplayFast.packedGroup 6 0x1a3a02dc4e50b1e00b449583ab00b613a4459cc2b0dd9139639683ab00b700b448d8417009a199c3718031123a0fd45e4890f11f613c427c805981061522026c04d124200b4495858f008200fc02186ed111a2ed45c88bcb1a9901362728b9d12520164016892b0dc6017402d8041007e010c485862f0c7a247447b804d11f62fb4489890f09e213e429a852d124a23d448d86ed0d360ba444786dd16ea02243978dc3120e061c7888602809b00b449584e5173a24a402c890b124218f447b862f123a163c371805d00b622cc48d804d121e13c429a892511ea1a6c61a86dd0e5e241a459c041007e010c5f5404d805a24ac2c7804d008200fc45980430dda223c44a888d112e2dd457c8a97176a1d7c3e485c50b8e35342d5891309c63a645688c0982022fce70d84b4973b00b449586e3173a13c44878c0917db010401f80430ad22fb25cec58f005a24ac5f9890b11f62e744894c09956a24942fb8c8511fd2fce7b9802d125623ec489858f008200fc02186690dda223c4468b7516662ed449285ff1e7223fc55e8bed92362fae2ce8d4c957b119420b802d12561b8c0268041007e22cc02185690ade243c1f384f90a6a022440288f51b8600ac1708bcc91ff1b943718041007e010c389833d1a9a240c07d8cab0ac123ee020803f008616ac6a644e587a600b449586e300620eac48e83f907ea139449480590c7a10e447b84f50dda223c5ba8603030e3cea46bc72d1c411396016892b07a602ee3348bb280b3017402d86db0e2a1b82016cf7300b202ec3728041007e010c01885fb005a24a449088fb0a3a14cc2728913121601cc49284050112017c6e18beb11ae1bf431d88f71e16061c55e88fe97d7010c020803f11f600c405d80590bf6139449280610dc6193c2b08d4c91af017402d88d70db523ee01689290bf6016448788fb1216149c31c8c0891f72494016892917d618ec47b80590dee0f8c490805d00b623ec36e86670bfe21845e488151236148c29e89131e0223d25f5c02d1252249446b805d00b61b6c36f86670e662fcc58f48fb805a24a446bc69b125d00b635785fb01761b8c018802d11f6235c334892f17da0fd45f5890f183f022427c4beb8d5e235c334892f17da242c05d8041007e010c5f58bc91236307c6a64bed922617ec02c853318120164299890f0a72246c2b4853f11ea02ec3718041007e010c37e86f70c7e23dc7ba8bed0b1e1c746a686a90caa156a5f6c84d1066309c2e388ff02aa2fb246bc0590a4e242c291891b0a3a243c410c669179100b602c802d1042149c28e890b1942243a410c913124200b414185fb00b2235c026802f11660674410890b080a19a45fd8ca116b617fc62b890f031206041eb88f70a5e1d3479f891b0eda067c2b7834b0c4e31bc38948218bf601642998c090c7e23dc3348c56805b17ec02c80bb00622184585802d09ca243c410890b0a7e14e447a891b17e315a45e34821806202ec02c85fb005a13944878861102a0f8c41088f50a5614f4489891b09622fc420e4821806202ec02c85fb005a139448783e310c22c2c5ea44e58dc614cc1fa84f8805b218440a8b0b10b22ae414185fb00b200bc0168921033a208448584e50a3a14dc297891311ea246c20284b10c4e108c0cf80191e7e23da272c02d05062084485807309ca243a410c53f0a66024a02cc6e30176208448784f10756247463d892909ea01cc1e98059008200fc0218083011223d46e1892f0e56241c16c8669068632dc2ff4c7b98f60162410c059104224a463dc727125d20861d5891d00b231ec410890b17d72f24656891a904331ec01884dd07560fe448e80590dca017402b802f082e113437c863f11ee24bc3958729120e246c2b48f750fde21fc40784af0332208454388a70e263c745f5482191ee247437288d7009a22cc30085ff18ae05ec1ee88fb0e9a3c544458821068e020478388f49eeb1b945ba8b330c02315c389817717d531ee1d58c8498f303ec2b04c49836e079a5f6cbed120d2fae5f588fa80b324bc710891b0dfe02ec371803100b224a43168639123a242c1fa84f1121e21545e4c569163d215602e805b18f1016602c83ab8bee249202cce2112361c0c16086ff123a19a402c88fb06060c1c18482f1120e23dc47a88ff04aa248462481a70d221c7c1b38e150fda29641554059923a0eac710891b0e060b0437f80bb0dc600c402c88f7061a0c4431f890711ea3ae442a890e80b319a40c389030c02218c3ea80591d7e241a02cc05b00b22f221d5c6af0e061bfc46b804d008200fc017802d00860eac38f869118f6248448e86691892370c1b28bed061a23fc72888f6989324843578303060e0bc448388f70c8a23fc610886518910eae19e8e2112361c0c05d86e3005e00b41b383ab120e0d941838309052e23dc47a84f504aa243c70a85690fde2ccc75b8f73924a17dc48e4f7196ea20ca274c9130b4613a20d0c24d0342071a7b7c0eb00be03a27b6c08f09e93dae175829c9ed318ec7b3c2fb0e01367e4468a59055e026c155812b112a2a5c59f8625080a2de4524836d02f61d846cf467796662be42b484e100f619dc3894f0b9e160aea7b0c29f0536046c7b04f6584f20a6c7b1c35506ae00e27b0c22100713d7e05e887a9ebb0e2435387249eb70c1c18480229eb30d4c07981209eaf) (q (ReplayFast.packedGroup 6 0x147457e502f8c7e14cc17d8704a05b40b449c82cf126940b617382d51315391e4a382e7139117d62fa8e470bd540ae2998639199540a65eb8d3893ef095470a4991932227dc4ad502786a60d4401c4d1d808e3472812c4d109a627ca62dc29b18b60a82811c71f0e4208fc810c4a11efd407e1978feaa03b1a7434f8f7e9ea7020c656402d805a3d4a7adc02d1eb53d860168f609ecb00b47b24e5f805a397a721c02d1c852d160168b449a5f00b46974d2d805a34b2344c02d0d11339e0168ce6880300b42004aa5805a2a92556c02d1559008e0168022804b00b40124aa9805a2aa201cc02d007129a60168a68a03700b42bf857d0071406604781170232397437384f49563023c55850178162146280ac21f054129de0168a76a0270cfc3a54dd38e3e16d415f450d8a1a349a4cacdd3132940462f785f308ea132a7b1c02d1ec52ac60168e5d053e2ac410e900f823e0d82806c221043e0a8a805c4e30b8e040405c815700fa1e0c3cd4bf38b8a37f45f9500983260a7a803c49b200b135c801c56300ce22ba800c05f1fff13642884ffd87120ccc11f87248ed7050c3b54ffb8806129c2114ff9805a16042c180389fef15f42b04ff589b628327f9c6630cba08fc0fd4ff19fd6198262ac2cf18a93fbe34d86611fdb1c7c7f5c23d03f53fa608e829c9a0f00b41f78dab0c2e186c683847d043e00e2784c30d0e6a3c226e7c6e50dc605046e74fe7892e11627f2c02d08aa00e42bd80ed0ab93f8e1f1841c9fc303cc19c4fdf881e143a4b1c63d12c53f7616a896c9fb71a545244fd98eda1ea41558fd7834e06ac0c54fd5868a094c1d0490f91321d744478b33068e243c3894fd38ed23a541b64fd18d421c727e7c09518493f3609f807083bb325c01681dd00453f2e18887d69f9316c46e14fc78db2083c1374fc58a46143a7e1c2f7061e0c344b68933129e069c6138c9b0c493f0601684c70a723acc2f5830f061a008c45b8e5a9f7f0f8c5a74fbd88de116a7ddc9b5135e254c4d88901131223746424fb9935e061c4a94fb7827e0e427dac0330b193ece4da8669135d3ec64b78f1d13453e3e01687211f1e1c724bfc9791e3a2702456c97f115a28427d7cdc114013eb60bb819f049207927d5c5931ae53ea67d385630ab6044c23a858c9f4f123c23584cc9f4b0d7c2b1855b022611e42c64fa383660ada7d0c11b06c93e7e17d81b49f3b0e347cb4f9b8b663e66352871c9f2f1a9c38f4de9880a0f8c2588de917213e5612286a894eb29d45424f938892112c23983f89f2308dc0f54f8f827e2aa27c6c7290e393e2e0bb8b5a9f1300840f64963804207aa2dac2431efd012e01685b5009525167258962915b251448e89c68cef0a2433b458784fe22b2087c02d021e00e22c2c585006a161a33bc0090ced301616b8c049e27002c7894a5f8016297a1cdc2cb0735292600a8a489ae7004c6b94f8785be3a2a611c2c7184537360288dcc867f0b5c19f4d2b894234aa722c27d1c893e1611d81fa8c1b18347994f8387a6110a7c0c449092211327bfc02d00953df60418070971700b45c54f7b8ad22c427bcc0c10f2e20ba7bbc2fd1bed3dd62c885009ee70fbc27c4f3f86863cf6161828a9e77100c5234be3829a2f8a797c06309e93c4626886e89e070b6c7814f0780320b8c0e44f0183a6150a75cc27d070e0ada72bc4db194532c60588f0a875709dc1d58f0a959f18b4567402d996200b2728c079058e0a3271ec4d31c430a045914e1b8c6a081a6afc08f18f70c1414f42078a6e010e18887048083082c10381c0807f1cd46af402d805a010401f804318f5368e78e8c07830e301a65bc53f0c8932b629a84f489cf0f8c0bb84e7195701cc15148af89ae22ba652caf909c132461828535011e1f5a642c6691ca131ee37484db1a9931be1b68c2b8812395a60fc3a3075208a412c4bed87460ea43a582290f8a09625f5c69b0e5e2f2e1bb871e978b0b9c5cec07718512d4e03186e896a3134c60f4ac18d2a095a55ecbdf0c012a2e0b986008d333d7c34c48cd86fa2332497cf2f09f124ae00c82e302aa095425885c9109e21443dc8811191a07246c285fd17fd24a61f28c82924b11a423185ca9243061c192491d85b23ae248dc2771c79245e13e8ca492270b94377490f820a0e8a439c8730ed1242e0978a4a920f15c41ef84e092070b3c15848ff849e3cf247dc67104a61aea15ec1b5057923de1c38b5091eb10145e2880c91af12346d1485589b62a2a3a9c7530b291d5600c82e316a5195e2ae806d0dd113a61a18a9a890b121424686b889cb09541d443ab80be0a7a1d2c6b307490c963768a9d0c0501761b38ba0805f170c1d4402d9ee600b4495802f122e0c942b286e50dda24bc4478b3300ba1c4c19e8903124a1d5438e865701bb03ec19c405d805e19a44948c9110a9016e56084e280af1e1403e404d81ba024a017c02f008200fc0218d4d12061b8c545403186962c62017c92f005e00c402689210756016c48584e50d1a193c27488d711f61b8c02e8057007e010c01884150b6e11142b083f90a13018427a44e9809a00c401783ab1242016c48584e50d1a00b4495891d0cce163c376888f111a2dd45998bb50bfe23fc1e988fb17da244c4878f390a5a2af448d44e580ba015c317860d088e11342848d24875700bc018868b0bee) (ReplayFast.packedGroup 6 0x443c30490b90386134c1f784ef09d6406c8968dd5225e44641c086e9226701b4898cb3b1efd44661b383911f6e446409a80e303c20392897c9b3221e182485c83670c92009c34d865d0cbe115c10790cb0dba1cbc88c83151f6e039a896c1c3221e134c3048c808387443c3048615159211e44608637225a136c2b28dd507a6269c0e18d3f136d44b664086e722461632895c2d314b9449e88786091592135c374912709d644a60348510a24f23047a0842b110544962bd8038a247047408f82a0a1af0bb486b5121848a1c7288fcc83134d446e64189eaa22f0bbc86b510f93662b24887854f21d626e40a191118b5e3dfa887c9b9159226cc88488b709de10dc21e843908f238ac887911707020dfc888511789a6445c88d863f223e091438b83911f6e1c0c09a813b01c60c4c2b186551a09447e38e86f9113644767dd896ea23715dc26983670e861c7412283911f6e04d409d80e30ac619546829119935a268c49b89b71dea25ba88bc38f071a444688891158d4a3dfa888c8931efd443e56489b3221210dc21e843908f238ac1e9869b07f213bc80d8893221e1cbc718510f8d362a9c31e910d221e0e447db813501c60c6c44d9110a227350468989cca22326bc4db90d50649443e31e869b06ce08f411b86dd2192226c1608989136226dc52e8952a21b0e3c885c38d1efd442623c83f4a20f40dc14e5063848a418a881c7351c6144060338562a1f7011c09d90e599ba158a849d0e910a92b268728ac90c1242e48499101028643a285fcf6305412b2687d90bf21264404874910121f642fc269909321ca0f4c024824506e60e2411e8383217243f437280fb08aa383c19c8439085610dc7a98f6309ea017c0438ac90b7217d488186390c7e441684f8a32a2071cf431e8920a203215484950fba12643941af90fb20c243f287fc6390d5543f632e86610dc60cbc2b050fb8ab6157c371832f0cc543de6958f7ea12743948498609217243dc69590f982863dfa87bd0e52126182485c90f599b62a7e26d8a9f1efd336e09d8cdaa1df437c87683f2a12726e484990e521de42fc2698a4f1efd43ce269855b0aba383c0308a30a127439487784d307a643ac7078455087210ac27a805f1592424c4dc50dd958e261a849c08909a63d4c11b823d06ce0e341bf90dd02ee066c31f90f1143e26143018b75212543c619289aea1df0d7c85990eb1efe136c2ad84a107f200dc7f850ed806e3fca875c2451a7a3fc2872c9b321ca28ba874cf7f0932439e26d8c78a1cb0e2453b8854a1c728d486986ee975f09ec62e4ad7946a277c4b58987145227fc4a68405175e006456b4dd193b6259451189f91ba2251a870c0670a2d437e23683f2a1bb0224043835d044600e26e8c4051ba1000600088b4a1b726a461389368567038c15980eaa1b301241c850d784ee0a7a86acfb912dd434e4d082c9130d434639a8adca19f16a47bf4c0586863012866c3050539432e21b847309914326369863d0e5e066c1ae8222a18f066c11150ad93b628f68568a22933f28f44cf82c3139928f651b8a3c94b728d452d89a0a18b16bc861c4db0ab5430601a803706c1324e1a18c92a17f050c09d8b02938b09544e250bda05a1bba489c96b1226273a85dc9b7134e2a6c49b50b9848a08f432f50b792d628d44c382df12d628a451a8a5d134142d639c86dca167050c09d855e972f27fc5148b9713bd28c621c84f4932b17fc4d748c9946228944ee89fb080a23224afc99512bd42c61be9046a13b42744ff50af887210ac28750ad972227e2855c6031302061c4b243af87620ebc36e50a986023972709c9c91426384c4a350a78e5a17aa852d099146924864c38a3512d6248451050a39f0e261a850c3070535427e49688f112d628845148987190a268284eca1913be27c45148569187d426e512840513b94266376888f15f2425e50c8ef313e142563768a34a1271f6444786ed133e252c43589fca1232dd4847c5ff14394236079811b0671422e52582aa9a5b00e422a8d2c9fc33d8c7f04139827e04e419d424184820e52844c035006e0d8a843c0eb18fe009a6cfc59913fd052e0a585c7025a0312405c6691821122e0d38895152e1894245888d14b2367c15782ab16f2102c095880aa10b134c7348cdd0ac138ce71984f8a1071b7436b8233041e18c41375081808a011c354477f898e1dfa83fc6e5053d41f626c80af0a2d41ee812851f1ed941e60c782a29d93054c0aa8ec8a0ef1f0c12b50758fd20dba839c1011b9941c60478dbe9ad70b946b5506f871e169c3924fdf8a363f7a836c1b3057d41ae1c780ad057d3bfe1c78efea0d30d0c1d1506785f2009c071506586e20cd2831c2370db941860a184a120bf09147bf505d89b2145a82dc6df0dae086c13750598f521db282bc35b02d541563b0801ea0a71d0c39044b7884212dc212427383d607a410b8272a0a31a94392504f84ee0bb47d1504d80720fc4278504b842e09c2824c5311ff213d2823c7430e39411620785149fcb167c7f250438d3e098c36d50418ad229fa711ce991c4540fe1c0871e9d5b3ab4376503d998a1c7c3508f7ea077022c14e50398da61b2c111503786b60d6401c5033a066157281ac4d3160640ce2ad80f31f0b115401c4cb78dc619943fe8f84961b074c65b8b0ca0630bf417d802295fb))))) (q (q (q (ReplayFast.packedGroup 6 0x42be26d90aea1df27a44f08b9113a13c9608d8f24a15f10ac30489b3149e43bc1f68637087a10e48a990af0dd2455c3a1827f22b6163c38a865d0ab2018c7bf827b00d244e401c89b71a7e22345da915d0242058486d515d822e038c86d49199aa224628adc6090cad455e0e1871f22ae45663538a76a2af293c0e1872322ab1a9c7bf51538c1218bc877515199ba43b42d78722a15f16ac2ad90af21bd42ee85d896ea0b341640c5514f95de042464149c5938a25828a6c9a1184e253286dd0db1311452e2b48a10a293197411f8662a28f0b241708934a28b1a9c69e442b88560f4c8a0d141136d450e79680e7061605b28a0c6ed111e2dd44ca513f911e2ccc89ecfb30e2544e635381f50cbd43c60bb90f0932b3ecc4ca50ff831e0a6a876c49b19b9439610982a0885726cc21586e309a60fe41af90ec885710ac4dc50c981ee2c0c820c14100e1220e0308560885726cc21584791c560fd421b91130d3622dc80d88830b62153c69e8f7e9107070c774442b93661a6c0e1842b0e5e1c7a215d0e50872070c4d9869b0e3e10ac3728d171e5e0d7a215c1c313663ba42c7869b0e3e439431e9139087210dc441842b226210f437490ff026e44f418a8f6f20820fac27a803900c2432432d8560a08325bc72089a9131224dc82089a6a27b2ec41fc835f006e43042b0819922770184150513984fe070c4d98ee90b621a6c38f90e50872293c37490ff22720fac27a803900c21584044865b219144e61af8f7f0cc2158411d911980ce0afa87fc03507f243ee04384f4a1cb37d42c785ab136e431e376888d176a42464d2908f935239ee5c889b0946f28dc4cf896c9beb383c1fa84790ab52b2613286dc94e716c47bf48838b3a1cb42f5858b8aee22da18fc58f0ac507862cd84a2838707840e18ac908f2162c4418a730c12185431a8df509a6406c18f913694e7220c564847903c2162c0e18e2b07f20fd4269901b086e18fc0fb8a73226e1b9473d84570aaa0ce47b1910520c70e1477ac3831efd39ee330824521fe12845714a7387120e2c8974883959211e40f0858b0386220c30486150c6a37d4269901b145e0c7e1c4837704ea0c7a441cac908f207842c581c30aca0f4c1fc84d31a22220c517837714e6260478e89c894e72294659908e910709e43fb458b8c5a18e41fa431f863e1ba21e6c23d046e088a159c1f70cc507860e18ac908f2446480d81e10b16220c159860922710ace56491190aee078423c858b11061cec80d84ef1e82070c1e983f5087a0acc1ba835104ce28bc0fb913704461b940ec8339079a019c0738f228567406c159899721c6223c5ba8a1b944229cc51942b38aee15fc1b3838502da286c1598e13943228d44e789871dea2532441c6310c7a0fd22c5c58b2232220c2c5864291070fbc324458b959244640f0901b0386162c30a888306a209ac11181f7145d2b5e511896514ba266a441cac9223211e40e184ef0b16185485f83ef0c1215dc0f0901b0afe134c7a083d30e7e384c4418ad7072a011c07c81432122439256bc027070a05b41598ad69107245c4418e7b0729384e02490cb20c5162e564911903c2406c27781c308f2384c1a8826b218e09e42c550c7945e07dc8634e13959211e41fa843703c2446480d84ef0aee134c0e1873f20c6286c7098395027e03e40a190fb2252066c84851298dca01c2848c1f70dd2197c363831e9c270e1451781f71ba33dfc80e84570cc1220e4418395027e050c28a4883870a433c4414a1ba036265e13c8f630b1742fc10880dc83c32b2488c84ef0afe15dc7a081c308f20d9c1c4838706ee0e2c0b689970c2a0fbc85f8a1b0c62133c3a18dd1082644bc51686ed111a384c52c802503c22604072899b133e162a709c88d113229643ae89811336267c15682ab012a067c071831703c609247094dd18b5644c4554871c943744644cb83ef0c922b2488c81c3132e182480d8a1b03860e1c5648f4122320e2c4cb860907de009c2bb83770afe05b427784790c2a42fc18a80eb212228b40e1838707a634fc44a85d11ba1424626985ab22523c424cbcac9223215dc0e183770afe0e2c0b683870712406c2778f4108f20d9c1e98e2b07ea10f421b913b043a08444cb90910422087413c818f2279265e31e899704f244f614e83390636019c796513b870e0e2c1bb838906ce42fc4cb9091a12244be7bf91138b5e1a9444949978c7a0c54075899703ee1a6c8978660a12326044cf8a2d1a221bbc848888e943707dc34d865e932f444c51686ed111e2dd48558997143629744b051318b56220a85fc279217d44665649119226144e65179137a17207dc32f866308ae1aaa898c3d3226144d609f8f7ea263159451a9127990627c288ccac9116e230431786370c2a18240e1847907120ddc13a9127223215ec01c81f7063e198c2a98b22a233446426d838b071216340799130a25f115c7bf51278aca0f4c88dd11b14590c7e195831f0445443e2a7865d09421aaa7a0c4eb1e81070e4dc89b3221e182485c8615159211e488c9127038618b431a86331bea009c269857709de13ac374827f190244bc899c381226544be1b383911f6e04d4071896f1e8726b44c489b512a6268c49b82c51e862dbc4fb512d8e562dfa88cc54f0e3619720e1cac90aca0f4c0e18577223e26da0e1cac91366) (ReplayFast.packedGroup 6 0x13e40478548a38709e426980fb10aa02248e0857d032a42fa3b9c57d217d068e729901a82f305e40d187729f6b00dc7da51c18ac611bc7b191bf98d60ce411e81fca37b38c401c51bb843a0d928c9c21d066d0ca64ef8a191bca28ca0ddc32908f206ec8c983f8a1d343a40da51b98226158a8dbc9e5096227428dac959034e263a8d9c4bf03c143260c7829e838742fc13c8211219106ee194901b038606ec8d1c0fb234546c607d8e52a35f03ec19a51ada04e0cda8d5c9db142630fc51151a9934a26b461f89b0a1d308ec87451a781c60c6a8d2c5512036468e1408e52a34314dc7b64e9f8e560f2474f871ea14f429c509519f84f20d3c181919d866608cc1e25199844640e436a85f0a31f263c5ee893a83a309841e181d1048d461e51e8a2ca1d308d411150c99ec60cca52bc1b3048d28f64ed8a571479338e3938cc4977f069c20e8bbf10190cc633183310dd132a63938ce2865346640e181bb230e463c8c984db0652439c236c6e50ab232a2194c32908da0d7c194855905020cec0fb81f90072046c86490e8a333463c0dd81c32331466e194855905020cec0fb81f90072046c82090e8a32f465c78f5199a1ce465e2ac919585020cd2194c5610652198a8c9c60909b62cf40dd51918b620a0407d8ec121d1463e42a81baa31b09bc36e518b972227fa564c6a30e5e2b228c3c1bb10aa36066c090e6a30b28b450e898112ca266c0c38f20a30728a44b589df13fe26844e7839b1299073e0e782469ef3026c7bc517f93b6288c59c89f889cb28ac4e484e512c945a65da90aca2b314bc0448e28a2af09e41a790a8a1db1e5c43150cb9a2228742ff8a87114e1c4c53390a78ad227aa844c0f90b3e157a7a0c59d214d34b634d8d2c9e3f19748a486aa9a3703ec6354c518092346a5dbc4d3148b220c27a461580be3c2a21cc94f188e25b20ddc1bb137110ae8a48eef18a106ee0e181bb1e3e18547a08a45087218fc2158caf06060bdc88e4a4589a6383c1fa8df508f23fdc2d885af11063dfc27a8cdf0d4e1bdc38f442b837618fc0e18f1f0c2a3d042158bb70aca26bc86a89b51f6625bc4d18b5b148a3c725dbc63f08723d0421584d309ea01cc4d7895321aa26d44b789a316b60d0c16b8bb69e831c9c774871f0b6216bc6dbc6a31efd10ae2698db71c1e0fd4322847921820c1c2158883053936de31f83d31b6d3cbe13b82f1111536de4d78953136a3ecc4d185ff16ea21fc61086910e3e1be444d461583763c7c26981c30c121ba430a872b0e4216c42d78f411b6e153c79789b29e833d048444f2fa2923dfa6dbc4d31e5d18560dd8f1f09a6182437486330c6a18b430a81c303fe0f4c682835d1b6e3d0480d9187219626944d689b1136a26a420284b1083a203455c89b322ae45243488d28a197153c39290ed0d4e196413a82229b6f06ec78f84d30c1218b431a86e9038607fc682863307a636dc844d089085536de269918709ea01cc4d28953135a26c44da896f1352268c20284b1068636da844c6f70e421c7c8ac91509b6f0b5c6db828c9e3f070c0dd81ff07a6432c45b83f907ee0d7c01a8037087218e431f8f1f0e562dfc390871f211216c474f83c507920c3c0b54f1fa2d23c7c4d790d515b6269a8b4c1ff21053c7e860842b006e452c37188831e3d452e26d86e8a1970f4c0e181bb03fe18b431986091182437c21586e909ae2bee4d289ad1362269c4da8afb13513a4e8a589e8919315a450a442b8dce01b42b041ff8e523a4a0ddc9b9136e070c4648f41085645fc8c183ef230e406c27786150c120f4c8b486310dda06ec44a8a972196461413581ff0445432e3978e310e46124c86541ff8d461a6c0ff41bb8dda225454b85d1230a46244d28953136225bc4d189a9080a3c0c0dd8420a31309ec1505169838623247a0842b22fe460c1f7918707a645a28c3d1311a06127c20851698dda22542e889b522d226a2705ce0b1351461610991570d22197c4d9518387a626dc2b2911ea2ff23248bf89b6a303029c7bf517f8aee15941e9911ea2fb254c4d88ea1131145ee2988f6c820b04141d4517994263bcc4f55177867a45d603982a0a2e720544434b1d89ae2c72841c9ad0ad2269a77ed0830cbd077e77e81df07913bbe22b8eee9ddb115c7765171930e0b6c4e7516f84ee0bb414d48c9919226e28b6c4570b36156a8b5c9bd1de6270a8b4c9a5135a322c4d851679c3e189456881ad00794596012831703c5458e613894684131af410486b8a2c324ec4ac8d651379232626d88c8a2bf03b401c4afb896210147798afb083945762e88c8a919323242d8915b81ee15728abc9a5136242be59c89a8919310ac30490af09a60fc4464859d160626cc5278d2f9efe03c4685d13900712eae34d8722919334bc85784d31366293c21583ef0c2a18240e183d30dd236b43a191570b561c5432f864900c63dfc68584f50466152418581e3002e23244db86ed112a17444d28bab1359455e0368b029b5b455438f4d2f936610ac304869b215e134c52783ef0c62009c30a81c307a61ba47748d030e3e163c3978dd500c609ec0348f7f09ea0c5411291390a920384697814701fe26dc69f888f112a223444b8b7d0ba229643af8dad1352262445e88dd134a254c4d6896f134635c46da8bd922a7404c52350af89b642bc2ce915b0855)) (q (ReplayFast.packedGroup 6 0x1bb44478af92482268491e82c105a625ac31e89df09ce2e9291ec1df144228d491e863d13be0f8c7bd523da39e077c51a8647082e48f2920c34f01f6419291eca2914421bb4447896b0aca225454b8af9069e23c446a892d1ef60f74271807303320a8c17589a109163482919d233145d47de3b4874b06da207c0a691f69d1f061c74751cf83be28848e7923d137148fe0cf8b46a47b0cf45178a35247a40d410c8355130e45c442a8a350dde223c5be8a2f206a19f401b84d30aee1cfc563828b00e6061c4b5863d01f6158c22b84c90dba1a7c7e6523d946a27c442a833d0aca48f47b1846f1fea2b8a91ec98722e21bbc4478af916fa2a0c14589df030e18f44b551cf937221544e78a35145e473c4dc523b918a28d28e7d2330d5e473c91a923988ae48de26d8ae2a39f03e48e7923123b9473e07c856511e2235449689f10dda223c438898704f231ac09f84db00e2158c08e91cea46b3dfc0fc9192a4674494918c1f7232548be3018af31e79362e0a18d8a953b08f419a46f388a211fc36084a28baf0f241e285d702ce0b0401186f3153a1112916c4010d3e34f2915d02706e60f22914c5f91679489e16d8e32a44b015402885ca922315dc5a8404f80aa013c48884050845488e13e83712443409c8fe51fb898a47ea90ac67d242932f61aa818f0e2309e414d44b78ce61c4449188cf13b627ac1f1857315361d2c3b1881f003612da0b1d1250bd617c40b1810d197a151a0ecc11d2246076414e4cab82ee32aa90fc7391635487613d913aa43703cc8928a5b022e17c290cc11d00713f3614091d11f9a3dfa90bc55308aa198a7f0c0391ec60474151455384f23f8401c42b38dc6154c15951f1898a47c290ac35504d207dc0c78222a427135c07d828123a22c3c19d85ad03f23dfa908c28123a1304e015874b1046291c25a8c12a41f3ce41f35035a03640d254eca9d189d48364b78f8712a528c680d84d3122e0244518520b84f23d8c8fe52098cf6115426183eb0afa11fa903c05100a60e9a902c3a71ec609e41b391fca407120c311520188aa130c23f51ff89162fd28dec401237947f619a833301e647ca492c8970ebe223c5ba8155124a172c22f85fea3f719ec0dd91f0a3f3479c3a551f7896a172a8fac095018111a623485fea3e707dc01c51f18cf611542bc847ea3df00540098626a3d7115423f51c589a614b48e24c4f87a6313c0dd51e9842206628f3c3e50ce617fa8f2c1530b9504c609891e3821a05a27a7c5771e9d475604a80c4a35b311c4a950f99456284c6b186b89fe7011c2cf8c989f0b17dc33386710cde18743a5819101fe3e147f94e8d8a6a290a721c1930bee390c30e4a4389a6290a744c51708621442548c667152138368ee901b1c19077e0ef89b8922f134c48b4d9f89b6320248bc09123a9184609681290189181e269857722f50c6630881ba83bf43e433386070c26478c517867f1cbe1a0407f80f31b3e077c13e90b7122e18dc7448319067a28d46a08d7b111e225444c8b3316fa32343ae892d11aa23c4514896b139e261c5198713101e09546b584610d760ea419f82310d263a32744c5651d1235ec51a4e89911e2ccc8f2491781e642dc48b8d9f0cce3a2451a8d9f1452277c8b889ff0dde22345da91e90b1e2e4285bd02720c93a26079811f20ca28d48b891e69b3f03cc13c8f6322460c6619c865323d5077e87c8a2f1cbe1a0433f91e30c22077c31b8a3501e603fc3338d3f111e22545998b7d191a0c646cf91e5125a2354478896b139e42dc4c389a1146609541a18f3d101e0dac1b486bb0306121c2308a629b3f409c8f5865323250c6669f888f1666159408f91250e76479485b836706323cd4119827083bf28d407986671b3e409c0ef8a5b23d6194c22b91ad1d1247b61b98f7ea3d73fd42b04a5ba066157c37386530671077e32480ff0aca04642bf9125019a1cec37681df111e22341b3837506e62be45998a59125a23544788a2913be261c4d090d3146628647bf871314b60aac5c38481069204b40d681ab1b41367e3338a370dde223c4468b33176a479c51489df139e261c1a18f1d23d2163c8f58e3313e215a45c88d9f14cd47ae2c784d7231547a67fa9032a3cf1bbc4478b330aca47964e78f1d130d478e87c8679145d419613e906486330f141e481610631477680d8b02a30f3ba43178ad78b56163c8c346318c6247741b3838706ee2b5a8f0c38b23bf0e247bf4ad7945a350456b51dd9dd216bc8ee872f198a29da8eec6e501f6394c19a8365006a047c22d90e693af27442b489d6a3b70e2c84951d98b5e3f428e4d1c90669475e0dd861d23ae452e13c914aa3af18c40cb86310ff2466a8e4c5511dd1466e10e9192a32f164c5c851938502037287cd193145e17dc26d91c91dda465c85c90f8a32f3bb478f85570a9e11548cd9196a3930a0407d91d110aa158c89b90b908aa115c01c91c91efd475680d84f8a38309e407d91c110a9474e02f84f6a3a303ec42a8e53066a158c80d9125023e473e237858ca39b44942f7c5f1087e17ba8c9c1bb0c6228bc8c991cb84f2472a8c9c5f71de23a447bf80f9239a464c30e51cd86ce0e1485b51938ff2464c0cb51c9827e47228e5c4db1645472608e80709d231a7c7484ce1a1723382892c5792249471e6e58516a38b15dc278454989e2) (q (ReplayFast.packedGroup 6 0x16ac0528e889d7b0374757c69b1d79384e07b832f072110de04684369c032a5c64686950c4a089c35d4cad835218925e2c6950d6238045234b43824a0562560c8831d51244e3008a5f0bfd1d9e3b388048f9f25bc5e389368e7b25bc17089368baf134c29a84f0886f134c65641df81e61f3c2a940dd83be03743218a35144228cc21b8a190bae1cf44c3877313e2212626989b9145e03ec424902708aa3fda424c28101f6464c19a823d03ee0dd480d9092908f03ec9098b0f10870dd48f6483f9d5e101c52582ae8f671ff481a47738cd215a4376880b111e2be459984e305121c4a39eca33144228d417f880b02ee211a2ebc4371432037451981df144219a451488f111aa24b451a8641082e273c2eb898722e22d541a18c0f111e2254446818916ea2ccc54b8bb51436313c78e85650ad215b42b78ac713e21db43a5807309a6200c27983e70a6a146c1e78e1313fe1404313822d1b71175e21b8a1901ba28cc0ef8a21145228d432084170c8606e42eb894d02aa1bb4173880b111e22544468897113205dc5ba8a97176a2dcc3ae8c4f13721cf44ff87b313e22b4441f80730ee63aa241fc8f1125a06e40638f0f1e2e007c4d0876122de0db419e824f07511ece376888f16ea2ccc0aa866905ce22643ae8abd111a2ed452c8895152e323457c880b02ee23c446a892d0ad2181c8f384e315a23adc61a8073067a164c1518fd305da268239ec6ed111e2dd459981550cd20b9c44c875d157a225c3af8b73112a323446a892d082e13f426b873d13e2146c27b8dfb00e615940638eb7124a007c1a38e088e7b0b9c33485690c0e479c61a87690eda121442087650b2e184600f814a8baf10dc50c81df144203745198a350c82190c18286ed1016223c0bb8b7515f22ccc6278e8d0bad176e806901a8baf27c42b48eb7067a130654982a2886f28d437685bb01ba28cc0ef8a210cd228a446a892d146a190c0dc8641111e2254446889716ea2ccc5be8c8d152e2ed45b98a1b16b6313c2eb89ff086e261c0c489b9107e0e5c260894d05c21f944218ad10f6627c426985770a5a13cc0398061158e3c5c19e859520ca309c4d044c18616059c29d8ed4886f077c51080dd1466223c5ba8b5b02ee190c48985d713fe077c5108a2901ba28cc4478b7516b605dc62788990eba225c5b9888d176a225454b8c8d0b7619a447888d5125a28d432084170c8606e44e7873d086e26e44f891e715a213044a682e70c0e176c28185010132184447d817f1fb518463b4874b06da207c34a84b31c9d176e2dd84170b1e176c1008bdf028e4732303c5731789176e3b4874b10821d8c2ca801f0c211306182853b004213042c785030a0202541fd85db01d1130629d830509823d922ebc1df1442223c5ba8c4f01ba28cc5ad8a1b166616ec3348a350c82190c26b85990a42175c4c38189107e428c4a6884313e215dc3038b1690872a6c3878b428f67210c424874b0f66117c35c8ac10d7d428e290830b02ce3b560108f6e907f261c46a892d139e45c41a18f1d158e119408484df107d244e17f884795aa26e22ebc5990bae26e2303c06109e517d616482ac886f14b42bb84d30c0e38a42788091086e17d22ebc5d7145d13062bc84c10bd5175e42a857909cf44947b1923081bb139c06e863d0bae26e451a8a2913be1bb44468bb50b1e462c2d485ad1efe0dcc9098a2e8baf26e40ef8a2109ce163c06e863d13be175c51a86ed111e28a45ba89cf108e1cfc627888d176a244c4c3917123160d0c51784d30b5216b47bf82630d3e07e468c84010afe38ca68cc6dd1b8a1982489ca210c7a277c4e7884709a6244c2a4901b242a28ba489ca210b1e277c51a8a19108e41c44a68c350aca2d42423c9f107c642922ebc0dd09ce18f44ef8a290b3227fc51a858f116503764dc81df0c8e105c4b584e70b1e288451a88d5125a211c2eb8a191226137406e8987145e061c16f8f8724121bbc3398675204e223c4468b75176a180c49089ff1e722f3e0188d18924316a42d6923481bb288413c834f0dda03744478b75189e2d42489c4e70b1e077c5148a3513e215a437688970ebe171c489898705be3b52489c6ed112e1d7c4468a59111e2be407d834f05060e5c2c7906518d626841b382d3034e0ac4092900a8baf211c0ef864709ce28d42cd859f0e72131c7bf8265122625ac51085d72145244e1328667145e1a7c85a45d78b36167c7bf8373144209e41a7919d0bae2f3c17583fb112a2a5c690484783be191c20b896b09ce163c5108a29146a235449686af139e48ec48982e5109e223c44a8b7516fa2a5c62787c91242286491e8e8f129a3a3442389869d1f30d40aa856d0ade3a3c2e4523d8b1e235449689f123ce15a47a285c51d1f1d2c40f84b5090e480a490ca351226223c4e791c50b36167c7bf86af13e228bc8fd89211ec648f2490ca2116fa25ac51a82e511e22354496898712423a3c438523d84f247ec0fc83390aa61564079922c89cf139c4dc51cf8a6a3db2273c855239e139c4f8901b145e48ce1a8923089cf1594273898703be288451a86ed1daa223c16f8af912d618f454189de9dab288451a86ed111e261c76a89df0c7a25ac7c381870e1a2c62273d1cf04f20d3c273885501bb406c51781f701b9139e42a89f1239e0d3c0ef8a21146a15949198a191f6a) (ReplayFast.packedGroup 6 0x329e37180fb194e464a488c0dd1d0e2442696cbeb01b92446070891116374354560c96f1e06268a488c0e11222037458d90a301e603748c88ac09a2f197c372833a9637037434d912516c2403406e869b163600d422a8d2d0cc21b8c3728f1723912c6e06e803901e62b0438c854f23fa1b9468b4ac181ba3ba48f084571463136c2b1491181ba0d6434d819b06ba24448ec871d0e3e16c41e68f7e922303747578fb506b20d740cd903903ea29dc1fcd0f51dd10d6606e869b03ee197c330845723c2077e2368ee881c3037434d80e109a60d6436584010cfa19ec2bf89171462077c3068e0f1fd90d6606e80e10d3606ec1fc86ed122e2b043978f1506b2406c8518fe086b30bfc48b818f06b2244458d82a3011e05aa48bc033122d2b060dd84d301ba3af422a857d15813af601c8b51031e485434d84d31d7a084c53486610dca153c2aa808900e22cd463d90d7012a0d9c8168fdb911a29647b0c2ad13113af60c78bae87f306ec07084d301ba1a6c323920915260fe43978e31087e2cb604484f6952728c401c43f981ba03840dd869b16a20fe438e91d915250fe636880dd03760fe47758ee9152716c4218c54f228a3dfa1fcc6471d1a134c06e8b2d1136022418d84f704f641ac1c68431225d038606e80e10d960fe434d8a9287f3037475e869b01c21b2c85286ed111a2ed44478b330cf6100433383f90c7a15047b08fdb216a0cf404290a513521c742c785b10a0602547fb816f01e204827fbc3051fee039a7edc67d08021b2c34d8fdb0e3e1c742a7900b9fd619927fbc1db05453d8613c80f324163b047fb43f981ba3af434d80e10d9619ec33e84010d9a199c32384171ec2402c1fc50b5a1061c4a52ec5c713590fe685286ed14ba008c2a283f9088a136c52784149fdb3fb4332500b8332402a852c5ab0e392976045888d176a136c13d80f100e2157404a80a50b1e2972805c69b023a047c15182c120163e7438f91d9203f0e3c7bf500b8dde225454b888f16ea26c44d78b9f0bfe47bc48089a712a626247f7c3dd23fd3d8633d867d080209e41ab80f3172606647b082a101160c6a7f0cfe100713c561c085b10e45038606e80e11d0f1a6c3978a93a3b21cbc81f871f0a970dfc7bf40e181c20374549854b0dda22345da808501e2136c13d855d00e2163c2d5809514bb140c4d4454b952603840dd80dd0a9600e422a91eb0da23fba2a5c0dd1d7a2974376888d176a2a4c0708f150dc6402c527863d031e10442a591311d0e3ba42c785b11efe413c86d4e8786ce369c7bf83cd067a407c4f289bd1d0e24ea80fc6ed111e2be485a89a5150626ba78ac69b1e29402e323802301ba1a6c75e8a9301c206ec37186e5149e402c6d38f7f071a42f418d888d11162ed4030855d0b1e16ac86d500b81ba3ba438f8d031a4a1b4480f4da78b62336a52eca9301c2037452e8da71a5a00e41b086e30dca115444190cc9b4f1a6c0c7900b1de2197c89c82131b4d402e182808120fd297654989a701ba1a6c0dd80e10c8e480401c82011526297478acef10cbe44e410982111b4f136c90e8f7f0b62157252ec0dd1d7a191c37688990eba225c3af888d176a225454b8b3f111e2be45ba841705061abc37186e51daa020444582c105de26a45948a5d06ce42d477484e3136226bc4d68da70b1e2b448f389190a062fcc8054a5d9c3e2be4594875f16ea42d488f89b1135e429452e91e707ba17f49038e971e2a254a85ac5691c81429670f8b29136226bc4d68a5d15a2479c9038e9723ee365c4a94a9381c2037413c8a93006a03cc9058ec123b52a4e07080dd2146485454950a383761a6c01c845523d643f4368871e952703840dd8647240200e41aa923081c33af406e869b01c23ed439781d91526047c08c8b1b20ca197c32e854f1fd61c8a549cfb51fc216320ecc3770e46154452640e19d7a037407081d90c8e2a4c4d3500d998a1c7c7fbd1d9152b0e2c7bf41d981c23af47da80dd0c7a269c13c8199201a448c13c8fb50d3634b42c686e308aa198478b91d103f2044e7758a7281c33af406e81130c8e1bb44478af901c22a4c54a811f04f607627edc11f0dca076254acfb50dda223c57c85650d3634b42c686e30dca11547f886611dd2340c0fd8551209e349c54a4a9384f22a4c08f81d895273ed434d8d2d0b1a1b8c22a866103f23f6c1c58f1723b23dfa070c30515263fdc08e811f02320a8c0ed80eb01c202942a04ff79f6a34b41b086e501024332549c2791526047408f90cc952709e41828fb50aca1a6c696858d0dc6115423a86611fee2a4c63d4ff783ae076c36e8f171dd2340c09b85411edd044e75e8fb501ba1a6c31e8ff70226428c832865f0cba153c7f58ee8a1473ed406e858d21463f8622a8fee822718f47da80dd0332403485180350226047c7f08b930635428e368863d00463ed40dd80dd0d3634b42c686e308aa198478b8ee91a06349480fc54508893fde31e8ebd01ba3fdc80f4a5d931629744aa501f9f6a407c08e811f03324622832c6e50332448a80fcfb51a5a0d84372819901020a827fbc0dd1d7a18f47da81991fee403613c91231f6a1a6c2c684c3198a46327fbc63d1d7a3ed40cc827901ba1a6c8918d2d0b1a1b8c22a866103f23c5c7edceeb14e63ba2574cd5115d21f245688bf29e2f1c6480f85629dab)))) (q (q (ReplayFast.packedGroup 6 0x37426981a50b3a15dc58b8f4f22f6156c07c80f30c8e05a42f886cd0d8a11ac3918f6300720cbc0c7919888630e1c81e424b813a29220d2c0dd0d8612dc2f7854b01c21abc50e8a23124623ac46789c9142627e4376888f112a225c5ba8a9716e61d7c6278431082e18f4746896509e6391c4a387c90b2616440aa824b0aca15b42b78ea90e9601cc52380c1034a13fc313424b82aa223c5ba87c911321d7444b875f124a172c25a881d103e0db43a5824b029d10c64fc84d30c8e152480d857d031e0d5465e90bf22de0b041828073086112de06e80e10d5e2b0425b858f0b3a3a3a25bcac101ba1b0c07086af096e18f46bd888f0fee05c42b28b48946f0e1c77447f7896e18f456080e11af6223c3578a36896f2b0407086af0c8e06e43fb85bb143a26044f589db0dda2e941f1888f112a062488d8b750ba212dc5e04b35943a288c50989eb13b627e4856840507c63f8c2de911a8fef037436185ef0fed2b0607080dd0d862cd431e8ac109ba35ec447888d176a105c6a0858f179d350659a863d01ba152c0708e130d4247847744b3581ba134c0708b350b3a15dc2ad8e0f130227241a19226966b03743618ac101c22cd42c78a3c966b03743618ac10fef152c07086ed11321d744468a59112a2a5c4478b75143a288c4c089c91426276c4fc8b3905b61a445e687231dca0d9c488859116691b0e2a580e10d5e037439686c30b1e16ac6a087f7147a105c31e8ae98dda225c3af888d176a225454b888f15f22dd450e8a231392284c4f5896513f2429c8f382e515d2138a3fbc27909a61fda0d1c5510345350606e86c30b1e1cb407086af1a823a3e376888f112e1d7c48c898111d6233c4e489eb214e21c26a0c0dd0d8616ac2c780e109ba1bb4447888d176a244420b863d179f35045ba8a1d1302248c467896513f242ac3e48e8b030e3ce43398bce9d0f2a643134911a2d22232361c0dd0d861cb42a580e11dca244420b863d1d0e3a3c3768f61912a2a5c50e8a23124623ac46789c913d625944cd90a722360b3c7f74f4190aa3af67da91c09d1f18f43618ee50d9606ec746831b11353a1e06e80e10a961b0c488863d1c273b946d3c98113920d0c8c24a37a14e2d22488c54b10aa03842b28a370dda223c57c89109693260449188eb119e272443889ea946f191c36180dd0e5a152c070901b0afa08045a486ed112e2dcc51b818f1ec632f485f916f05820c140398d2d886227e251bc8990eba22345da8a59112a223c5ba8a970e5a1b0c7728ee9146e0d9c51189f915a22cd25a4c57d2036191c06e8a8d1a063b941b383891692063c85f8c9989da40025a4cf7f0902080451b86ef111e223444c8b7514b21d7459aca1d1446260449188eb119e272450989db133641a45fd8f47035a2f8a58dcb3913a1244650e89eb1506276a2f7c4d7122105c6263859d0bde3d0429d91d902e200d40868c98959b0e3438f4ac189a624462d590a523b23ba435186d19efe073e2d5813f0276073c2b1454b81c226ca279ca23119e27245098965128e1f24747443f860a0a8a218c9c91426251c4cd83f982aa3c3a0e7ce89238d038606e81cf0d96038434d871d0b6216bc8ef871e81c3073c06e869b0d96429433380e10e3a163c863863d241a26ba1acd0f30799073e0e78d2d01ba1a6c0e7872f1e2a0fe426981bb1cf60d6452783cd0b3a10c47bf8ac9087e13c2218c0dd0e5e1a6c3238eaf04da1b721e6c4d31e6d0d6606e872f1cf61a6c78a85770afe406c8de8eaf097a10c478a854a839f0d6406e80e107f2073c3688b1b0b6216742d78e7b0d3606ec488863d1efe066c1ae84d3079a13cc7f043cd86ba1a6c1e6871e9223191c26486dd0f5b098c7bf46d181ba369c0e7c3f90376038406e869b0da20d641ae89110c8e1eb42d785b10e322c6c8f58f7f039e00e4369c0871d51073e3698b4903ea073a3d6c3f909a606ec79b80dd01c20fe439686d106b2244432381b90aca406c59a87ad008e0804376888f1666269444c875d112a17445ba89ad136226bc5cf8bfb158225bc4d18f1d05b610442fe8ee912020d9c834907d1d922b344d447ad8dda225454b84d30d361abc7bf84812226115c1fd86610ac63bac70989b1054a188c313822f0d2e21ec3d681af02e62b0259ac3f920360d6407080dd0dda223c1ae8b4902ee2cd41c68b75135e1804386896f1e422622279c0f1010e13cc090853502dd2d260fa9038963716c42d784312035244607083590c7a2c6a1acc3f909a603741ac901b232240ca1fcc0dd0d36244431e8e8707f21cbc13686dd1cf62d24757cda70b5e132273dc035006e3f825a4c69b0e5e3c542ce8b490a97152c39143f981ba1a6c1fc90a51d0e244431e86ed111a2ed44d489a51b4e163c73d4da78d361c721fcce87122218f406e86ed111a2ed44d283f91dd2163c2d5908e87f3037438c80e1122218f4743872d0da63abc36881bb23d60d9c376888d14b20d746d383f90092136c11e838d0822157451b806101e2019c01c816d115e088c4d4854103b6038c49b8a8513113abe1b386ed111a296434d8fb51fe23fac26d84550aaa197c01c86e5023a01c404a813f1ba20e3451b8f609d0f03745f580e101ba1a6c806872d1d0e3abc8c88ee89d5f1a6c5b0842f03f229dc7744e878e5a0e241c5871921262d8426d82810dd2) (q (ReplayFast.packedGroup 6 0x19243488a7d15d3048c7bf4acb89a62b0480d91dd1d52156c22a810e958306446c34a7d9c8222f446e89b1136a24044d286ed096222546468a970d7a1ae43118625044e3e1479d447f93660374071802b146e11fc8234a378bee012422b87fd03f6199223fc47f0e492446480834c914715fc80d8e5f1b0e084432f47fd88ae1ff2439ce5f08d51906858872483bf077c39041b188ae228a071c0dd01c61c8438e81df048a1a441b383611efe0e041c786ed112a244454b81b113621894311890113522624204840715310d8635289b283bf091426b81cf1552401c7bf40e3936226cc06e88730e62077c071802b0c8228dc37686910b76105c44a8a9706c229f435386910c4a067c7bf8a6984fe41aa1b0c895152e14845659130842729a4109836094fb22345da8a59112a2a5c646888f16662dd48f789af117a26d448089a713463ecc4d489891c02479c2ff8ad1059e0f7462a836b017a208c25986bf04a60e647e98573227928de06e88730e62077c071802b0e4a28dc53e86ec952704d409f80e894fb1c944468bb514b2225454b888f16ea0d9c8f789af117a24044d389a31f6626a42ff8ad107ba31544c4906f221528de1b3802b0c82037426b81cf1d1202547bf838d12223b5485e4911911a29644d18aed13112426105834c90eb0bfc883487380561d0c0ef881f8dda223c1cb8b7515f22ccc4d788bd136a24044d689a72106202c3b991e709c644f410586d1820e0d32302c45514f9077e4d981df09e715dc1ac41df81ba00ac321864101c61d0c27989b103be1c943538f7f0c0a18c607b8b028c0b1c943538f7f2036099c100856502461a441cb81b90dda223c44a888d1666323454b8bb5227a0cf431886d10cce18944da8901135226240d686bb22ce1812368c565111e2ccc89e833d16ea406c13384d30d9e19641118177136a2d6c4d746cf81ee158a318c2f3078604cc6d944f38e8611fe1bf844187023dfa0efc4d31d12077c219cd030d4e07860578f7e83bf0dfc36840e3936600ac06e86a508ae077c071843311461a3c3718a4f03c21cc47da41e181ba115c352802b01c610cc451872503be19043a184bb222607844d8443388fa430a0f0c049008e0e4413f836707f61d0c22b86e3149e158c892806700c2088410f82a10dda225454b862723de067c23f82c10575038e01581df08ae037435280490c82197433086e30dca3c9c0fd82130e4a293c2b183671f6a178c03380610e6207842f085e7054210cc07186ed111e2dd47d989af11ba24044b7873d088111fe4478b751f6626bc480896f0883269c4d1890f1225077e22b80dd0d4a0124320864309a6293c2b18577203601b4030874304ce1c9485883b1075a06dc14e81df043e078c220843d09ed077e26981bb0cc213dc67e844103c500ae06e81df08fe13cc06e802b08fe1b3c01580dd0c6211fa367c6cf1eba207a365c6a306fe1c8a23fc9b703bf00ac06e847f0d9616bc2d881df10e621d20efc1df1efd21d606e8cc51efd21ce06e8719230d1b2e015847f01ba21cc36586cf81ba461c3fb91de8d970374015847f0c6321cc8ec86cf01ba1b2c39691d70dc63d0431848738cf23d74366881f9efe1fde1c586d589b64842367c0dd0f661b3c36a91d68f671a1434480f323b91b568e186308d9f17dc34d86790cbe07dc81a46cd8bee3bc223fc0dd08fe00ac31785ab0b1e431a363c5f70d3619e473d8eaf0cbe3bf47188ac903f51b0e0ca901b0a9111fe06e8ee900560c6406e847f1365191e08883608a9711bc2b1447f8d3619e4235c5f72172197c793861c805700ac06e846b08fe13ce53b8a2d03bf077c3658cc483bf07e435183891d22077c33044b794ee0e248d2919088ff037477480dd08d60e241c58f7f08fe4762070c45701c246e4527448b88ae1eca23fc0dd005611ac1c4838b1efe1b2c5168ef10dc6115c571446b805626da0b8d10921e503862008ef08057038450e80dd02e21cbc2f780e1005616742a583770e5e1c8c3488a2313f21bb444a8a9708d62ce44b2863d13b500ae0b880dd0a960ddc015872f0bde038437688970ebe22345da8895152e17444478af916ea1cbc3578a231246233c4f589f91426429c8bc8b3523ce138c1f1863d15a225943e4846b0b1e171c60485c488d706fc391899b03b31a44623402b81ba05c439784d3005616742bb8f4f0063156c70783cc8057038406e81710e5e17bc4fc8a1d09ba1abc376888f16ea313c2358647082e26cc1bb802b069e455c5268ce507921b3c36386d504d61c8c0ec8a930ab211fa015ca230dda223c5ba89650f9222345da8895152e2cfc4678923130242ac16f81871f0e00c46cb86730e9600ac43a880507ce0f3c56886970c4511ae06e81710e5e03842f789f90dda225454b8a230c7a276c59c869113660ddc391858f1221069648f804f121105c606e854b08d6167451b86c3034a17bc07086af143a288c49188eb119e27244f589f90dda266c4478895111a0b3c5ba8a97176a479c56884b713b618f40b889650aca069c88d862707ba122a25bc40516720f8c5e08627045e1a5c8a7867510e511ae235863d082e069406e86c30bde038435784b70b1e2ba225bc46b0c7a105c0d280dd0dda152c0708a371ec111ae0d280dd0d861bb44468bb5112a17442f780e11669069625b86c30a96) (ReplayFast.packedGroup 6 0x26a44d18155136a3ecc46e8901117a15a404d82cd1b4644f473283471216213c2e585c7095612bc2c987691a72392470087dc921726a404d8901117a32cc3ed88350bfe0abc1568c271e36242a6d1c9a90136240445e88a5115232cc3ed88350ebe17fc15782ad19a2309c485c3dd121535067238d411c82269c6d1831105fa44726d1c9a30eae25ba6a0ce411c8e038c4d389af1f66268c4b78bc9123a269468a89369987135c2938f7f027604fc8e3856299372ef44d9411180c20a7414f90c10221318610e8038969f09dc2ae86e900c241fc14e8f2f031e191a59ac9cf129a24744c34827880a12c44134abb99be274e26d8b350ac513ce528887d0d79073e4c389df198625aa0b8d029101d038e4d889b31cf6038c0b886331372073c55d89d3063213cc77484d30c6a17dc374896f169e301437b85370e420d9c7a14c0589a6018c27b4b4f89a61cac390837f22652aee0b884f31366134c5a444f39cf6038c0b889b909e62aec4d980e30c66073c0ff87290e3a091434886350d4a26947bf8c9b026a14f48084abb93661ca438e81ff146f0e3c122911489e739ec07181710c6626e40e784f313a618d44d989b512de3abc4d388bd120226a446e8953131226944d68afb2106268c8d482c5034e0f7c1ea8255068620b403d87eb06ce0da46dc87250e92404c3488abb18811fae3f58f4689e7038c4dc8e8f13a605c44b789a7135a268c4d98ef109e61d5e48e893689e7038c31a82fd09e61a9c38b86a523020af2279c725146e44321acd173084505c64e98e7b01c605c44dc8d4118c105c64d78e7b13a6038c0b8863f223a038c73d89d302e218fc4dc89b50cd23a3c4a9896f13460b5c6494171935e30140718b4f1372274c0b889a90cd213cc4c489a512de26b42588c6d13460b0c1ac869117810d661a184d30e3a1bdc1ac856522123adc27b8757114931b675789b282e330140718b4f137226a433484f3134a26b42588171178331b459c417189a61a4438e872513661bdc1c6838f1efe05c422b8bc0980b39ec4da4b4f93a639ec07189b9180a2d3c630cc61039f135c0e780e2969f274c6028e7b169e038c630c63f22392d3e4d789b901c639ec4da86691352269c4d283e315f62d3c3488f8c980b26e407189d31cf63a3c6a08da303fe1ca41b3871d18c218fc4d789b50cd2254c4d18c0512dd318663089ae9a83135c6a080b11d1135060718d411baa1bdc3908f9d1f36407a6d1cf61135e18fc4da86692106254c4d18da312dd3d864d789a7136a19a44d68bc913493d7626b855d0ab6372c870447d88fa1a3a6cfd0e921d60afa4e9c9d31b3e26ca596c4d31be9274e59689d301c618fc2698df501c60c1c5a8827b0112432480d4f418e421c743248f94965b274c73d8645165a06ec1f58f3b8d1e088478ac21f175d2cb673d80e30c8a14cc2698b2c8c17182c1d54ef18e421c747ce86a5203d3ba626985770a5e13c24e9c9d3136535060718dd50dee35024e9cd9f13a53b8e25882551dc618a276ac5f71cad326e4d48953131224dc20281a717c2326c3144d9f8bee367a4e9c9d31372135c0718e7b1daa18fc0e7cdd50dee1c846a0871d039e3e6c82f4ed589ae038c73d86450a4e3a24287827b1f1e1be4742c05f111527d61f189de93a726bc4e980e31cf627d431f89b90e521c74630c691136a19a44d389a91f7e26924fac9d31cf6038c322853913721ca47428b830e3a1a444da8fb312a6268c71d898893a726cc73d80e318c218fc4d389a5135e0f8c57d482193f627d44e9882113c1318673d80e3117a26d44a989b911ba26bc7d989ad210618544c481a71d5e268c1658bd70fb621a4623869118c21c925ebc2cb04aa1fc444088a517ae30844078eb71cca1a541a38d389d5f1cac390871d06fe0e0488a4e8f8e5606fa73dc0e31c8f26cc5de89b891370c2444d4e318a3a375262ccc5910cd355629e8d549bab135c6ea85108c2b0bc413b86151e5d384e29184d715ca37562878dcb220111462bc84512185350638e8d410e4136ce8408f1497832f0427b4d41979e3e5267ec09b05a20aba672cab90fd930362718a5f80f6297a071c0e3136d2f060308562966b126c22d4acb93f22a144a34ac1942605544a34a658326435a3cdc9c9059e266a1fcc9ad134626244d483f9126d195e27189a68c93011c86c4613871a1c92088c21d022200e22a3c9b1136a254c4d182551669122625584890b89132e4c7896d178e24d2234c46508d1038e07189b288ff0884150446b8bc2156a0b1c79b02b1038e235869101c6058c5e040ed9cbe192c2bd80ec88d7037423f80e30bee0c6439288730af6136c32b443f8d4a29920b1c4db02c503b6076855e82c7037423f80e30bee0c645608637224a00ac3248acb082230342ad855d08aa3f9403084cb007203fc0b1810d02221cc42f6854722aa18dc392846b19ca184c21f4ce58dda22542e881a511321d744468bb5191a223c57c836708d6199c45e88dd136226d44d289a713523dfc848896f1346241c61b8225025a121416d8fd514c5303626b8517181301a43744acb808e012454f4649863238645658648979f127c803447f88fe26ca53ec067181a158c237855c88ff038c53e863708fe1a445e0d17d174b136c5a4c5f71ba92cd64a98e7d131129f6071847f0632037435286a70056))) (q (ReplayFast.packedGroup 6 0xdfc800c7270d461c7a2b5c56b1fdd3d9e16c89349ce70c4467a4ddb8c7e3d9a6e4c5f70cf242e244fc6390a7e332a2b5ce73135226cc4dc89a7210626b42c789a30ad60d0c80085f7136a46a458989371eee2624319853f050616bc2d88f7f044a36646fb871505820c444a9877504aa069c26687eb06d6227c85a86671bb5227e4da89531346240445e88dd114a227c41487b90eee1a4c2a3833f1b91400648088dd1f6626bc89e88a51966244a23bc477099939ce4d489a71346420c4dc89ad0b1e2c4c49b83430b5e16c43938f7f0d461c7c11b838d131226cc1618e73200226ba739ca6f134a18e468086d91ce6254a802c63b0db140066cc86c69fef1d143cc87ff1e86117c25883e89cc319b47304fef81be26da5f9c00917e52f5e3348bd69fd300847f44e8b85ae3a2a77ec6791df93d5e1728f569fdb16b48674ec980a23b227e5c5f71f953f4e156809d211500360068fd2982735446094bf39aa22fca55ec67515793f0e1818fc28d87134c3614fcd81f63f327f4c53522851fae16187ea9fcb00cc90d4efd8bee3bf20eec5e103b932c613f8cb0922322f44884fe386e646727f0c279237d3b260038ec89f8337dc8434b698e6a3f02025c5b3009515ae2b58b689f9700cc83248a38bee228a070c5af01c13efe1b9919e838700dc0e14cdb8286336a7dec6e322513ea683380e49f4b16ac80244378afe10da7c7c03324593e368c888549ea713547a94f8989a23f7a7c2c4fd20f53df626a8f7c87bf0e5c1ef46cb8e5e1b2a4cfc283133d00b6110802c9f071d2c3b48a47195a1d127b0c30b1f113d0e5e385c50b96164c0ab4dff9bfe0fa2029c05100a60ea27a0c07b0ad620b2797c593029a171a656c69519593b5e34a8ed70c493c063498a4687a31e7c1e885010b22113a778c1ad0c493a2633b8f028d9b19e43664e798e4a0ae435186a12301391e1888d14993b149c64e4c0993e228cc51089ff1452286441389de81db1b844f784c881bf03b406f8c0909ae26cc2fb8e470dd1330e38e872123b21a8c6614c0981da135c06f85270a22143c2078c0914f9399e4d189b51312254c1a181a704aa1faa604c5f71811395e0c981ed03d209840db4e4789ae01b40348b0f1ccd377659089409937104445749e188e2185a450c8a113c1227e452889f1052294477983fb1f0531b6395870097330ed40f54a7580f20b1c53a40ed81da26e2583c53f1f9503b663680ec83b31cd4784826d086a1b82088c53d0c8d03b64dc81110e52037c0ec80ed1de226ca2afc5f123c6157a076c0e30e521bfc29c81ff0e3a09147a083910bee03b430b861921be1d5a0ecc1d902212bee2fb86790c2e186486f8ddc83b307644dc464786221c221efcd41059a24ca0ecc73303fe2ef455391d90d46407c5838390822326c44dc811101be038c5cc83df05e209dc38285431cae1b8c0ec8061222e0a740ca864687bf038c06f81111732368c4d388bd120226b484189a9134625bc4d289b5080a12c457d89b307a60f7c2fb86170cce3c7445288a711522044646875f08462ffc2e5880f1935368e66587271a92150a5ccc11101be038c5cc89ad134626944c48da3136a12c44d98afb0bee0f4c30d861702ee064c33389530596203c2a387bf1111368e66587271e01326e1298ec89733044406f80e3134625bc4c4834313662ef42fb8afb07a6186c30b81770cce3cf45cc90b48f6b45243abcf270cc5044608889b883b3368c2ae4111993604440ec4495861237da088c4db01be04442fb8c808223038c06f8111092a3d0473c86fb1eb63be20ecc9a7134626b406f896f03b23ddc3ab41d9934625bc1a189ad134e326c4da80df01c6262424a82c3123a24dc6fb853f06223be44a9801704aa069c0e387eb0f6a0d9c55c81d90e49044617882770222136c7234ca38bee328a24acfa90dc62b7c26684951d113be62258415093e3a2632487249cf3391c13d81109c8f15742b18fb508de1634807811d1c2709ec14e4db7826a05ba5a7c3111bed2c1e26d877f8276178e2ae8fbd0ac5037e5a780df09ae3f14291851113721ca47c740df935e269c06f8b4f01c626c47d989b913521ca438e86911f7e269429c89b90b171ca437f439b85e21c020eec5e30b16113206fcb4f0e66391c4d380df1f820c0c186830f135e25bc4a98937160e269206fce47169e1ccc0ee84d70a46144470984c701be17cc2f58119026605a20eecb4f1c8e269c39980e303ba0bc417d82fd135e25bc4a98937160e3c344d241dd969e391c4d382c1135e268c4c481dd0a7a0c2418880df12de254c73c89a483bb268c4d489b10e66038c49b839b134a14e426381dd0be607fc55391d9026a36da1cdc3e3080a0e6c5f0895310660c1c57c8bd512dd037e39984c70efe17ac06f858b1cb5077639984c70be617ac08c912502d2011c02281dd0dc21b7c33e86ac9c8f2d3c0718e469cf7026c0d3883a9c8f1ccc3804d8f90d21f3431381771df1350616182c712712d3e4dc8c6d136226bc4d68e471a822d3c17889a706123d6c0718e7b09ae3e947d48d8f134a3ecc5e44e7b934e24dc4858988969f26bc72080e30e0a391c5a7852b0a7e269c4d88569104226d441389a4969f26c44d38d4101c6391c7d9893717922694625890b131209dc26d8b4f0222368e2b18fb508de403c7f4858c9217) (q (ReplayFast.packedGroup 6 0x22244dec98319c61c9c8ec8dc3127716c41c58720911321a44448b4f1ce61c9c461d09b0c4522263bb83431bba18d4414891d1de625241e987ab9bbe251a017c8210dd6092c4f489bd12ea297c3d587f1109e220445288890d2627ac4f885f7182e3c744f2856d0ade0d0c461893b12b20b5c12a802f101d24ee5a7893a91872794471890d118627448db8bff11fe0534574c5930b9124ee471890d118624ec63282d902aa2e844c783a906d623fa444c9bd14be22244ac8c21182e27c2444c9f1182e2794444893b0d722d3c8db488982aa25d416c88e31186305c78e88fb20d21aec35c856f13d60d9c1278d3911423bac57447ab8dd6092c4108a5f12ea1ee43bb87db102220d43d586eb049627a44f88c170d261a5458289bd12b2095416b834313ca27a464a8e1d13a22ffc43f888921de2ccc3ae8f1d0b7e0ea270ec0b712b20b5c471890d082e3ddc4c791b517b238740e34c95937a256412a82d70686238c461893b22c21fbc3f98b33191a3c743f286bf0b7a140c19f80991a712c16375824b0c6a27a44f889eb114217dc35789bd160a0c445a789d1236e1014211801704e631940db4b058d2224ec16c8c65131e2c1474e8a84960b24ec4c78d330c42463a3d5c8210dd6092c4f489f1137a297c4ba8c17160a1eaa58dc56f0ada23fa582c9e50b2616441a188690eee238c48688c3160a24ec58d895905ae09546108c9510fe16fc675cb331e392c6e5a78b1a960b2c141a182d902aa32543f288fe992b1aec64a83a898cb136c63449d9895e15b42e28c651e391eae60b89bd068621a44f28b3913a21eac4ac8c2111121d7431291611eee46d23d5c86913ca2ce44ec87ab02a615bc2e3884d16663c7460bc66713d6304e2fb88a1087e2a664898f7e93b321a441a890d118623ec43e8a510c4a140c5688407033e025454c89d88f570d0c3d58c0d8cde2c16257856d0d722b6e6758f1c8f5706e44e88791121a230c2fd874b0ee21d8c3d5801f15b6263c13e83871eee0bec49d82b905b205548ea4adb90d21ddc79e8c410319297e4f68a7313e127664ec898e944b47847bf85b10e41286e5948b05173d28468f2874a93b309f460b499982aa354c609495b82aa3cbc69c80771ef2138a4a2c5f91bad24f612786ba9077005400880131075208656d86eb049620844c389811142376c48fc9131b85208656d8a1b15b61bac1258821143a23a66ed88d1922622b67bf88a1850203ec760482195b62284375824b104223a448f8a11138e3a4c51283430cd21c4c45288290eee3bcc45684e307c6297c4ec8f3d0a7e266417e87050c7e2512410c8d10cd220844528e410ad21c4c78e833d1392376c91a89138b621fda410c669196620a45ad85ff1042270c46f89050ad23032410ca670cd232cc62b891d122620844ad893d13f714fc021c63f0085244e2b48835105232cc2718dd91c3e244a468c9fb142a272c464834311a222943898a2b0cce376c8f08e471efe1a9c0fc8d1781f6345a723c5b10da923461a1892711da234465988290f721ddc41a88691de624746a284e31bb20f741f189491f3e277417e853f04fa0e1c15c8705012a18fc2818f1b12ce164c16b8f1891431bac12589bd13ce27b41a189eb1bb622844528eb70aca3e32450c669106a392c45089589bb716bc77584570d4a136c86285631f6a11f4197866091431bac12591e10daa163c2d890ef1bb618fc4c78e471141286e50c89f111e224b44e78a21146615a41a186690e2622946598829143630345ad4913868619a475b8b5b122622ac143875d00a53e7e4ce892714be3cf268ac27d05723e7c15f4adba10e261c84386af145227c44ff8a19139e28842b4891d129a422c4d082fd1a2a277c20283e315062b6c0e78825105605dc31d8ab90ba22e5c210819f002e07a268ac6391a29422e4f88a19068615a449688f111aa27fc161882d1e82422c42788a51e5e1c4c732908f0ce61da42c8836d035a0da47a387d916fa19dc145508f94de17142318bf3090e120c5b3508b93e228642b4882d125a23c44148777212e297c14550878dd6092c539cce30e4e4764539872719c62a5654a8720a0f714e43198708a0bf417c06f5011832640360f681e9046a06da6f4d04f04ee3a1415c424b849626da6efc5f71bbd092e6f4824aa00342745194de99372403406f456b89062fca125c9b10ad625bc12589b901be16bc2d88f7f071a413c26d907b1365242e2d785b120ce3dfa125c9b9200226d44c489a31352037c2c785af0b623dfc112890b12a6092c4d790831bd226b2125c9a9135a240445e88dd21062f5c659883516b6140c280817b0495242e4d189ad136a26a448590831bd346a46178495126d242e4da89a9134e26bc6f489a516ca14fc4858936a00326244d489a7135a268c06f858f210630bc49b89b90b1e16bc2d887271efe40043518237113e40444d28a6f135d33ce1838cf2a0f7328c30a4ddb9bb60bec835c7191efe06cc13f82b6a0cf0e348005065a09e18522b5c56b136d3fbe186863f0e11191e31d86468ad73fbc2b5905f8b3a26e281ec63f0dfd131e29c84c71e12008c64b5039939e2c844a6500584c64012808c62d1b32332636f8cc90db115ae4d88fef0ad626e4806c5b10b5e3dfc395837f20193e5e1bf8f96a01b1c7c35389b29d670c3c29f8eb2a00f) (ReplayFast.packedGroup 6 0xd0c49688f111aa213c4528f2f11923c7452382c30ce219bc7a0874a803b2084375824b003a060e4e789c9013f17dc01491e10b5e1a943fe84570e3a013e33284db1e2d00a64508eeb153100760c186eb0496208419484390052220400e894f137a30844c086670bee228421f891e803b00a44528881109e1fc4017801d009e0b0c1a1856900a63d04797882d001220ec6198b390b22219c57c8b7d120e3cf43b38676809f10142b48f1d1e5e20ec6198b39123a1644433886d15f220543cf8b291bb2241c77984e3009e14143b383d5013e19dc3c4878b0e961d243b7820303521dea00ec821087200a401781a105862294440884f0fe20d0c2b48f1d00a620b479786671076221c00e8c4710ce2df43dd488792ae259431988b48f7f0c4c38041a190420ca421c80291102213c3f8802f0dd6092c2b48f2f123a068400e89490f7e3ddc44f899c8f7f26344ee862d1b45007648e85690686303447d801c83433254498401d9bd620ec16b82551e8220b435e83a90012170469c874b0ed22d9c76b8763080e21bc00e87450f7e0682194c987104210e40178029114a220442786eb0496221c20b840512d623241a185691e3a0b5c0d38f2f0cce18a47a08a2f10ce17dc6198af90f561644483862d065123264d0827d145e22fe7fa8b22910f00bc01488a51042221c2b48f1d13be199c31988b9945e22d62fb87aa910f159c4e847ff8686359221cc02f0052220442786eb049610e447c88db11721ffc4b98987137a12c42b486b90b963cbc622866f02a616443b347ff887222e446d802f0052229442787f110421bac12587ff137a2d3c4998569130205542fb85cb18ca25b41ef885312b619c4731485386d2093c1d347ff8872261a3d5c3430c32185c1e981771de62bfc79e4439904200bc01488810dd6092c21c87ab13a2294c2028b291bb22ce443688150f3e013c7118e1f172224742c885930ece25223d5c4050dd6092c18887ab1ce61c9c6268405165237643ff8b3910ce21b44378b7d102a1e7c3f0804f1c46387c5c88bd90b221d9c46484e306861eea3ffcdd91652101459c886d102a1e7c0278e231c3e2e4428285910b26025447b876789621d9a3d5ca531bb224b44788405082e1eac4d082c31672219c436886f16fa20543cf87e11c462e445ec859106521abc1a18569105a1eee33b8f3c865324b447888d5146623fc19447ab8dd6092c13e84db0c572c8c51744398dd6092c410802f0052213c45284390c56297a3b3c8ff0d7918ae5a789d71e3a199c60989da887327442fd862b106620dc57c8a9712ce247446c84388c5718ac412882f15721f5450a8967068615a4797862515a22c8445a88f3149624d2315c635123a15a47798f1d07a6199c63a8946887328545948949126a30347798c41000900a601788210dd6092c414883510d200a44e78a15138625c448288df117e45ac2b483d3178e24e421c8955160a38444e587450f321ffc3158405172218a42c88faa8c5728546ec85fb199637fc25788870ebe3d0a21ccb4f167226ea014c4390052261a2b3c9df1eee2682014c02903071bac533824a805321a401787ab087220843b38b390bf618ac4e888351c3e20a45948dd910d2285440887b90f763254014874f05ae095470885670e8a1d843b4801d030607223a7c1a51eee23f2014c869192a384412a82d7106a387c4148b290f7217ec2708a151996214c3a2874f005205343b0878b003a027c0e38f1b1ae51eee4148b2912d624b460b462b906a387c4148b2910d21e4403c82d902aa2f1c5ea80c70ace285431587bb12d518ae3158e1100091d9e4348b39104200bc21c876714bf2d3c4ef4767837221a43c888290bf6253403c82d902aa2f1c5ea80c70ace285459c862b803e1d9c1f444398f5600bc41086eb049618ac414897b1de615a445c88db10d220442fd8a1514be253c7088d2312662c244348f770871348e0aa88531873101469148538e8a1ffc0028dff095e214c4434a5f90d225ec50a8a5f169e2c2659c897294bf06e445c88db10d224cc0aa896712da2ce4434879107be310404d874520aa0312315c7ab0dd6092c410802f0c56299a4afc667142617dc450843f122638fa315c8290ad220d470f8ef3123a2c24375824b10d220442fd895f181a285461c8ccb082e1014027862b0c52297c0cf82fd1d71332e2fd80051c22310464ac9571eee254261cc869142a24c47088b3900092856203862292bf1bac1258811142a0c445a781a512be297c13e838701460ae252fc8691672263250ac869105223cc4af84cb12cf0bec5e88eb892bf21a441a87db17b2188c3128ad1080e292a4a4c94919c61c9c8ec893b1e9123de47b899c8c5720d428085910a0a04b44148b2910d2292c31547ab8dd6092c533802f0f5620844148ef307a628bc51988c38c5a377a444c62d14bd1eae375824b137a1bac1258821111221a401787ab1186285431687271a92257c31248c390522c2443488291de60f4c582892712ce305c4ce8f771185305e4348e110fb6069c5ec86291e8e0da45244b058c5a332c39387011ade1b8c37280fb18711eae4108777005e2c14414891d1de625241e9862d0f5522264448821005e286431a88291de60f4c5178ddf14652c164a083431641297e1e98ddf145d274648e894c911300bc41086eb0496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c34a8cb323f2291a33dcd110ace432c26f871311561d74328c9c9158213922b3d0a70acd12e641488a50e2510e600486eb049607541c38b41012a0bc475c832101a6068413c888b036a01cc1218ee50b1e429c53c43218642034c4f5432180120c1c06981a10dd6092c0ea8279064210e4850829d031e01847f0449389c620ac5438b5a88731bac1258a670012034c0d081d51a220cf450e90a71456288c18384390c7e2d9429f84930d2227244a38ac113361c4c1668c2f1156163c3ae8ed10e49124e38988a5114e32cc4348c8d16b618947d686ba88732c7c4ed43218dd6092c13c8387209e0c848d881fc86431bac125838704f2337c19d41d5945e034e375824b0d5629cc00486eb04961d3c0e58c510d561bac125800904f206843a780d30c2a075480e81cb01f60e547bf90931ca60cd42498fcb005a09bc36e86db02da18e437b86f9004e3a14074918283ab072c2c780fb0dc609e43b381431b9e11b403990e70aca0c820e5c0fb0dc6329c383856281a71d3c37180090d561bac125921501f6034c62881f90ac611542a940d38dd6092c004827903421aac3a781cb01f60c1c31d87050dc610e480e83951efe424c90586d5066a159445b802d0972163c69286db13e20754806907f01a601cc3c441d583aa111c5148a2114de277a21cc6eb0496002413c81a10d561d3c0e580fb060e18ec38292150dc6011c3b384390ef6150c8068f6500e6130c21d867b08aa47ac2b185650b1e0c863c489f083971bac12581cb070641920e5c78b203a0c1c13c8f7f2126115c0e590a120fe00b402f866106422d020e5c78b1efe03ec37184570ac6124c80e863b060e09e43dd9193053a194402f86db03962b123ddc78b1efe03ec22b85630926424c80e863b005a374436d83210396246a3c5c385015a2d023c4c4e30f12209221cc0fb09b609e402387670ef60a648c9876b08711dee07d84db00e2349c7e647678102028403846ab83421bac12588e903421bac125800904f21aac3718a190e8227c407d87670c2a2c343bd85690f161eec6538c6b18a21dac1ca47bb81f609e47b1829708aa01c469385628f171b8c83f8f6500e611542718563104a163c3c4cbb522991dee8f4919b03311d9e4f88a1919e61d9a355c1a10d551d9e2b48c088d571bac125800904f2375c3b3877b0542018419c8c6b03ee07e41ca804719b61aac042860500711dee7b1835508aa136c07d86830ac63bb478f47678dd6092c13c8767033247a410f821d226e0cca3b3c6eb049609e4183818f09b603ec341921708723bb42dc8f1f0ed61c1e22a8f628d071a3c23e8aa2887303ec26d827920661b542b1832108aa486414e40d38102034c03841a18dd6092c0d08a730871132e3418ce888730684375824b0012027c265874f0dc61d9c4f584390dc609e483f829b00e6020419e83550e0e47042c7899b12be15a42718825176a458a21cc309087200dc7da90e710aa126422d47678e9e1b8c26586eb049600240d0809f14ce0654375824b04f203ec8e08fe10b1e16c414c8071012a02d42818495106a213c8538d630b891d3e375824b22960022383ca670ad2159e5af871289971bac12580090342027c13c82f1070e3ae45a0805f01f6070c758833a887f15a4617443984f2470407d8d271fc20a5c03843a58066065455643298d060fb466041a1834228ba0d4cda50e01068600486eb049609e445f41838bee19fc22a91490856443c57140558c661c1a00ec61d03761862004c6eb04962084004801d00a7027c4fc402f805227e200ec9ff00132084375824b001228a404f8a2280131bac1258a670dd6092c41081830dd6092c410801d0d2200bc0d08009137a0d0c02a81a900a6163c2c88593154e249c476804e835308ac118822f0fd5014e1a18569058620b434881a90eee1f6c41a8f3d17b2387c280862105560d9c38f80530e4e2134493867683531a444278f2f0b8a12940d4805280ab01542d785b11efe338c4508a2a835323ac47687271df901565538ee51339014e6a885c5090e013e7af869680131bac12586910bf606a400489810bee228402785af1f91013e45087250e3a0e2c6e187fd08ae013a004c6930d2a15a4348834305863d044168009040620a43ed88350652015402880531c06172a194ce1f17b23bcc1a18569058620b40048f410ef2200c194858f0e4a0d9c7a381ab1b4219c47ea8edf1e390ca62b48c3f1e720fa423389d884070d0c34a87f1109e22940298f1d0d661ac4338866f074217143a5883b1b7106a6375824b035226045d2896c83531a4c34a85690d2206a44148811106a3bcc48e8e1f07a60e9410183290a0617dc2c78ee513350e963a788f2865306a441a8e1f10521a4c34a86910406140c282858f080a3b94265898d0c662d3c6b7420386862e140a68f2f0256213442b8b330eba0e9478e41a98d261a54348884f114a3cbc78e86b10ce219bc2e585c5107601440a9858f148e3b9445d874a834300bc375824b104200740d08987146618b446481a9114a20a44448ef2835315a478e86671171068635786950d2628bc3a0898711aa23c449685f70686068441487770fb6376477983d303523cf45ec8177148e186c319863513be25ac4839012835324744a685691bb224b447888d50ace30fc4838e730b26454c4b541a18ad2) (ReplayFast.packedGroup 6 0x1b52445c61b043e185a418c0f9211215747f990df0dc62782196c3850da900be01a83648013002401785ab01be0cb42939131081e244c4098f7e865b002401785ab01be39b419687270bde330c37f474f86ee1c82196c009005e16ac06f874f065a376c50e8d1113d6276c5e48a128e9f002401785ab01be244c7ae832d1efe0e244508d031a221a4411f8a231e6a1634237888b07f6188c434888121f10cb6004802f0b56037c418874f065a2a623a7c009005e16ac06f8f5d1f6a20c40fe874f110f2d848c9432d89ae2c8c775832d161d20c62d5881387121b521bcc3870da900be01789b882d709941bc816a809b0a0407d8f7f00e2142c08d804c8b5b233c475892314c5143629384d70a1e144420784d700be484c1b98fcc805f00bc5174331836e07aa14ac52719ad00be0048847005d06a62b4893702aa2972017c02f1371014e31d878a805f00bc19886390012149c26b87050352014c13c8f5b06121ba414a8f93081e28bc194c4d704f21ba407d81cb0b5a14347bf8071052e142a14ac2790a4e17dc41d85a90b5a03ec7bf850b1ec60a54194405380a628ba285ca9d0671014e00483310a4e00bc31c87050352014c18984d71c420a0407d80a50a2601c41fd8073145225ac4c389a1102628820d4c0090662149c01786390e0a014c178827d09ae32740d48fec866328bc004850b005e0cc444385a90b5a27c450c89df14423dfc5e4901d03f2199c8c987078e0e1982285c02f00a600244e7896b130e0d0c4ef82d713e22adc4188a2080a728644f88009005e014c31d852715ee227a029c02f0c76002426b8a2f116a09e457b83070f16014c443850b004a248480680fb053201c245ac02f0c7628644f88009113f1e2c59a488b89ae22268708562910f09e426b886d83961ba242bc823096920ee26b850f0a22103c53e4831945e0cc626b85f7118619e486f833111821582410c44b089211cc266402f805e26e23eec30917851eee31f878b86222f0a3c4c635060e40423bdcec90b9100be0178a2e8e9f002426b8ebd1eb91aae17d8cf48d07284c5608d630b9119ee13e83831f45161e16182cb129d132e16182ac835303ec26b81a901620e0c03883350236024a15dc1910c3100be00484d7005e09e459186e9242603ec0e58b0f0b5a418c7bf8ec303f2464c7b1835508aa1a0c330402f93e2002415d802f099606a4882456789ae143c6e5855a85770aec2654239847207aa265cb3514310c86110836485771d047418008835309f405582fd1e150336293903c80a709f417d858701f602c41c28b0f17160aea017c00909ae3882004c6eb0496002402980cd06ee00ba0b5c3cb078a045c0b540cd93fe014e0d4800906061bac1258279069e0a7406687351f7e33dc02983210872124e030833888732ea48f44321869e33dc0eb9231033106a606686eb049629cc4f886eb0496299c06681a900a600242b481d71442261c4b589a1030e0b140e78b011d6625320ebc7350c7620c20d4c6eb0496002413e837105ee0ae439a8ae715ba18e40518542819b0024375824b019a33dc1a7830303521cac1bb8c6d1f7e0f140eb904a8353014c00480cd13e2286418186eb049609e41a7829d00e633dc0bb856909c620ac54380d994422d6c51940cd80a60024375824b0352036439583770e4236cc38f85af0b6a1aa42498239019a0c8450940cd93d2243447180cd12ea279c4f68959190a263a190c72b06ee1c842c78a230e560ddc38f869108720c3c7e18569064110e639583770e3e1a4465783c507960d4c0b58c330a7e276a0d4c0530dd6092c47480d980a6002450c89f10ad21bac12580d9130e28a4510910511aa23c44968a3318122684334830d16f6253403c82c714fe2f1c5d6882d0b22164c41583e506960d247008a6281b328642b482f7130e28845198669172a0dc40518c9f129a0cf425c8bc680a700240298acf0012014c18186eb049609e41a7829d19ee065467784390e5644b41bb8e9f01b206a221cc0090dd6092c0298cf7032a0c0c13c834f053a28bc1a7827900aa47f401c810f06ea0dcc08e8f7f03b3115c0c1c4db0ac1014e375824b00a629cc00480530dd6092c517862d0bee1b3446186790c32060c57d87f90996409c8c941838e6a18b413681d91ada1b82029c05313d61bac1258a670012014c0c1872b0dd6092c1bb87210b1e15a421c449385ee3ae221cc981145646ac31981a115ce0c864a38a7f133507560d38c3a830728bc029c6eb0496027c4f880531451015626d818280a71bac1258009174a39044c389a100a625ac0d3828100a906861878df680ab261c5d289a112d60b142fb8ff50306409c8fe836705561f643ee8af9152e3bcc5cb83d30c6635ba029c6eb04960a04375824b00122e944d08e411fea060c81391fd06ea0dcc7bf81b708ae014c2c7855b0ac603cc2c64053861a18d42b4900114fe253402a802117310026375824b0012068402989f914e623a2029c0090dd6092c02981a193fe002600486eb049629cc0ea40d38e4e331a004c0d313d60c8406981a10dd6092c00484391446284c5158a1d1a2209e424982c106121aac33d4493943a15a42b3833d05360a740bb80730925159e50e85670e2601cc452829f1966321a355ca1b0ad220ec4e48947124625944cd8345068e30bc71d8bd70b22)) (q (ReplayFast.packedGroup 6 0x2947e68d4106ce142c156833d0fb22df481c4111801201342cc80df09ae3f146e58ae280ab135c2cc852300aa388441d405589ae16647e285230ace372c2bd88d922490136004905f0012013402a81111d6618e4263859b1c4e2da2088c00900aa1cdc02685391fde044413c8cf7069e0c0c83d8165853a47a4249414584660cca088c009009a015429c8e2f0e6e3fbc882800900aa1cdc6c8804c80ab0024026853900aa1ccc5b84055822205941208a2f001201540a281cf1ec648c4347414584f2051407d81cb0b36167c7bf8ec3047a1c1c28540558bee01540a28681224a154c0fc865321120e520a2c4db0289090608880091a363d8c51781cf8af21154873416582ca0444004804d0a720bc441c861482cb0444004804d0a722d920a2d0b9226e0e54892859f20650446004804d028a05941208111039e4412120c165028a0d9c12041cf82ca05141b381cf145228cc4e789a1130e25ac1a18255034e1faa0e7c1cf145d09064f889ff139e26844c3894d068629d20e7c009028a059402681110bee073c11e90b90d02397c89280f309b615742c79193067a1a220e7c5f7001205141b38165009a04441ca859f01f2073c34088c8839f167c89b912510a9044629c802106222a4c1ca804902210596004814507060e147bf859b145e136c45a41118a7218fc01081110622325c2f48f6e828b177c51781f902630a045d14093836e09ca026c00920be013444f80090e6604c41ba83731efe0cdc25f8a2f0d3a0fdc04984bf0b361b7c13583b3224a17c2098c89f0bbe0c9c44f81cf0bbd024e25f8733220606ec89285f1082605943798038809b227c04983270012227c399804d0126073c11b823d028a28bc8fd8130828b0efc098cf6323250136049889f064e024c098804d028a0902137c1f919cd0906049889f039f28bc0fc8d17080203cc53541458706174a049c131009a227c00483370482024c30a814511861b1402386d50d5a04d48fd84e71ced0516004889f009a04c40498615066e09040a284c5097e3dfc7b1827901f2215419c912503ee2fba0a2c733028a230c3998047039e04d44608e76839f03e413c821b18d6394c19d86dd06ae44945529088828b47ec1fb8f630dba48c413740938012227c19b82410e66177c0a286c50d82073c1ca8047026a1ab473b85f30af6449429e809305663f320e7c009113e013409883370482051436287331aaa0cb47bf849b0abe15944f881cf14410516004889f009a04c419b82410ba60024399827d1aaa0cb47bf84bf028a1b7413782190066083c3464145897e0cb43998d5504fa0fdc5a6814506421a360b483391cee155420991b28bbf002419b86d48ba727c44ef89cf144226844c3896b0686161c55b43f79fca100219bc59b0b3e3dfa120c131009a227c004873304820e6c36a8395008e03e419b86ad07ee336c8f884e6866f09e482d84c51ec60ce47e38215224a296c34642418262227c004873304821efc44f800902621ccc1968f7f097e416c34e8a2e8483227c4188008843709bc1078219066504c644f80090e6618ec08880250262166c2cf8f7f04c6086c183870903d6174c12186de8437227c00487330c760444098859b0b3e3dfc012804d04c6167c2cd863b0e661bfc2e986df0dc216d40f3821f033904c6004889f0e6618ec08880251ed204c4022826304360c1c0f582410da9086e44f813104c6011400487330c7604440128f69009a086c7618241200a0efc0f38177043e449401c868d01e6296c19e89f113be273c51089a1130e0f8c917421b913e04c400487330c76044401286ff043603cc19b8401145d0cde0048733200a0c9e34f8a2e8437086c42a9125005a2a8210dc2630c761ccc80286e1047e086c2ef8327066d086e0228049047e16d419d833303ce03cc8dd41318012227c3998cc70012227c399863b022200947b4821b072a3dfc25f8131224a09a44f7821f1891086e44f863b00121ccc02380f90daa04d446d86ad11c623a42f886d70dbe086c89248e9898a177c7f948e38c762b0a46fc21506420ce246dc009113e1b541b380f90e6618ec0888f6911b619f4464d1251192296a46dc6d50012227c399863b0dfe236c134912519b5236e00487330dc2177c66d48c9867a27c44ff89a11192261a026c89f001201342cf859b1efe1734517468993e227fc4d08987184625322e6c6790bee3a42026c04d113e1734344804911870e5436a41318be204c40b4855d022e3352344c009113e17343448855118315e45f748318e6614f437f46898e66230c86f88c107e613142f5853d0abd173631680090e66011c02286ff0b9a20c4356857b0bbe1a2436b45cd91861b5486f88c12165013644f862d00121ccc355839b0dfe1c0457d88db0b36167c2e68f7f0706136c0178c9f009900be13e80fb005e439a46dc009113e1ccc3558d550c5a0cb446d8049097e416c24d855f0af215ec89286890dc2085c1f98cc091b70cb477a86d4913f002444f905e91b328bc45fc5f703ee397c331489f913e163c45f89f1145227fc4ef8a3314422e447b88ca0919329d44a6402f88b6394c01748bf945e136c71048bb804a07b245cc88b0c2e11c401c489f913e27c442a856513be28cc51088b78cd22c7a45ac0fb0daa158c22b9062913f28bc00485f710aa15ec8928e5f226e) (q (ReplayFast.packedGroup 6 0x1c941b389b5117a23744d88989135e254c15687db17ad024e19389a30126131c06f872905763902263c53303aa038c06f87270e520c9c2698de107de0fcc683857d09ee19242fb806113a61c9215dc0df0e521c9c0ea80e3012614cc38282c11f660aec0898509006e131c1b387250b6a3bac20a84cd1042110c00b83d31352262449b89af013605542ff90ed018916d62848037157514262698508857714cc0ea80e301be1c9c394832709a6008c4d98ef91f4e156c2be84cd03c719247754093864e268c06f8729135a00940ea80e301be1c9c19384d3012616d40f187250ba642042fb80f70ac6477432582ba8ba7075419380df01c6009404985b503c61c944d98eeb22a9078e269864903c604ec8ee81910efe17dc340861883c7192426983911716078c11b86fb03ce0644284d1dd203614222dac5b501be0754071832709a6344c4d8896f13660c4c2fb87050ba61a9c3528f7f01ee15748ee84eb1115174e39383270e4a0d9c73345b58bde26ca049c0df0e4e26d401281d5064e3ecc2e980930e4a1a444d489b117b6269211cc72501c608e4775849b19be158a11ccf7f0b6a08e2049cfb301c6134c1b380930bb604ec2ae85650abe22ac3ae896f06862e8449b45db86ce078c16084c79352262449b84c712dd024e071830703c6011404941e38c920e445c58f9083ab037c39387290b5616bc38a81e303a915660fa825d048d078e23f85371c82078c021911d0c660fca0f1c53709a626cc0f185f7113a020c27a41e38a6e163c2698877135226c44da89a5080a078a249c08309ed11fe29b84d31eda023c18485db0a6e0c2452181bb0e09078e61e85651489075619389a301be1ca44d680df0e521c9c2d589b509a60c9c2c78715136607542fb889d1bc211fa0eac9a309a626d47d98e41092614cc45e88dd120226a44d88989126e26bc166815503aa25bc1a189d903c6157c2b284f5184e01cc60d41e3914a22ac2f481e3196620d43ae807517be06042ff8f3914c1075604d853316ca07544a944939c8211fe4d489b11312269423f893687e7134c2998de107de15f420a84cd0885044e2998b6481bf0fcc089849301be3e7417d870114ee038a249c3f3005217c41f9447f82aa10142588d3303bf31dc2e440df82260d8424983f3064e134c23f80df0e421c7407183670d4e1bfc38083910a5e0b0409d85630aba477432586590caa15942bf84eb1172268c1ae81df0492088c0bb81e30a9726bc4da86690abd078e45287771d7e25ba0efc1df0fe632344d789b5134a26b43348bfe83bf2ee44b740df87e616bc2d88dad0b3a0c9c089853d0b6205bc23f835d07e6134c38d839101be08f42fb86e9113a197c3328e5f0ab2018c09040df82260d8419389a307e61c6c19385b10722077c6938649171608f411b847f0b3a124c2a5860d1f66009423f811309a61a2438081e302ee067410f81bb09f201cc4d7860110c61f544b780df051d1a26012847f064e077c08984d305821bf40f38177033a00dc1fa84f900e626bc30090ed07f118362698551113a13b4894454b89a61c0c43b82c10cc2199c2a584f109ee159403985f39346157c2f4c8a50eee3b3c4b7447f82260fcc6798307182a1c0c67a80e30b5e16c423f8dac82270fcc2f48f9d0be6044c39045f39f3a0e3c2f991150e3917ce1c7911089e7101425884f28bd30fcc2f480290be317cc2f8871c8be71a948f045f18b5e47822f4c5e90a5e167407186fe8bd30fcc2f983270bd21834071849312de077c1f9871b0be20efc7dd460d8dfe1c0429b83128be3134c2e985370dfe191418c88a309e117a60ef83f30be617c42f48f5b1a9e008a0efcd790b56077c38e45f38e421c7c77585b122a917c626983f309260c9c32485e90a661bfc07185b10e360e4411e8bb1203615f42a7889d099a19843728415088a00b410f8b4a8bd30fcc2f485ef8bee34122f4c49307e60c9c26986450dfe11fc38e86a71bea0e447db83cd190204ec2768fbc88ff0c9c2d8871b072208f423f8b510bbf383c2a5866088ff406c2a7889d09da1984372821f08fd124e1f991d920561a6c5de85b10b3a124c31d87ad1991131e0aa809b097d124e53983f3177a242c1f98bbd0b3a40ac363869b0e3e131c8ec832709a6124c11e82371a3219f480d854b09e214dc2e9c9b1135226244a989a5065a24da2afcf1d12dd152e707860d0cc90fce26983f30b5e1c7424d8ae3136514f629b8e808a1b0c1c65e44e790ca3aea263c5ef1af10fce1f98a25136512fe1568b6f20d1124e553871f0b620e421fbc60d03750fce1f9871f071226ca1f9c23f048a0fca1b0c53320790c9e39583270b5e39b41b0871c864f0c9c3958f7f06fe3e5c81183f3826226ca1dfc63315a50dce2d78b3a866f0df417b82bc865b101473d43278e5616c47a54321955635bc0cb803707e50ace4f2916113d909ce23a84cc848327fc4c389a110d625320e7c0fb039e21520ffc0351565073e2a58bee8397142c7e640df87be3d9a026c009009a167406f859d03fe1ca438e91e109b6126c57141119efe0bec33d4055892e110a026c009009a166429180df00aa3754286883a80ab0024026859901be135c02a8a2f04f221b202ac009009a166406f84d70a4614447e2805513e2261c088840f2452025426b88b500be2684909828101f6) (ReplayFast.packedGroup 6 0x18941fd819f01a91a761c386c681ab145c287916501aa079232dc02f09a61d0c5dd89130e423e54554849b1111176e134818f03d9013e4d98059009e037e1bb86d4809f1a7c2be901b0afe00bc2ed84eb09de013c13c8f630386037c85f829d07160e1c033818f02da009c8d3404f8d3e406c32d86af0d3a0e1c027448f81f6073c4e98563091e1b6c107821923251a7635780590d8e013a32dc4dd0cb60d9c1c4838b070e1a7232dc02f0e861ab22edc02f0d3e15f480d85db00561b041c386dd1ec609e432d86f1217a0b047a8465b912a2a5c51189f913b61e6c4cd84050cb62bac0cf826921fe063c0f3830500491b76357804f94721bc444a85d1009d1b06017802b00b21b1c36082791ec6070c199808f03e6084410780251892316a363c27d1dca394c35186a10d8b03e47bf46c194721b14378404f8d82288c0d289c914721bc444a8a9723de22345da8a5913f226044cd8bd915a22de402746c58e4a1a44360c895152e45fa2edc02f0d3e406c100857d09ba1d0c4e486ad06ce0e241c583870d3a09e47b185db0d8628ec85f8073011e1bd444b8b731a59176e68886ed1336223c44a888d059e2dd464685d1152e29645da81a5121e0ab451188eb13f2276c5158a1d013a2b442ed469d939228e434e899b0de2004c447889916fa1d745098981240e288c1a190691efe06b41468ba1020205342408d828d5b0164390469f9366016442a469d93361bc44468a591e8e2602346c3890e49196e51189f913b639d44b24059936616bc02c85b10ab23dfa02cc9b31b023aa42d5802f0b3a134c02c84f08b6b16d44b7870d1f722c620e6c2670786073411145e98e3a0dfc3a145b5934626bc4a98e8b12dd074638f81d10e8515661c491a48a131dec21143f389921b6a193c343158d024e049897a84eb054c1d140df84f242fc1aa8211067102b6269828101f61fdc05a885509da01c2049c3430bd100be2698093005e16ac64e85b5005f024c06f87270e520c9c269802f0a6640bc1f982750052185405682c105fa1be48188115149e3bac2b2836712de268c1a1913d11561d741d189ad087b055449b4115882a2082056c0df0e521c9c049802f07e6134c81782750c2a00a429983270e0a02b42d88719022a10f428481bb1bae193c5db8565136a25bc4d181bb0cce0d0c78e88a5115632cc3ae8c4f141e27144a187fb12c1142627b827f00be0ae221ec509087a020c075450989a6124a1f9c533107218cc1f790311f020fca13ac945012508e613e81a2815b038c7728ee11d7100be049802f174a134c049802f01be00a43938729064e156405682fb0df60bc40cd835d0472163c2d785b10e2a21dc5db8565203615f444e89b50dca0fd427b8f7f00be367c33389a304ea25ec4be893312e624ac4a742759e3a26bc60389528473037c04982f109a60bec0cd86fb1bea142419384d301be024c014835d0e4e13dc0308dd70ac61954327865b0e4a088c1c68274815b00bc269809301be00a43938729064e1a7438280ad0b1e1c6404f86150472383c275856100ce09fc785423986ba066c13f8f0b056e017c7548565203626d487486671f6222a43af89ad188a2692056c0df0e4e024c269802f0e522cb411c868d006e133c209911304fe375c7859101015a19543098f7e84732cb404980df0e4e134c0148559004a1ca43468037099e104c889910d047209fc6f3469d8c8a027c071455981be024c01487270a6e0bf4382864501c616bc2d887190e2a21dc7bf8bb70366156480d4029870e00a2017c02f13651a3e16b89308d1b134c706402f81260c9c1c3827d01f61b545c985af034600bc8428b508577134c91489b2813f16bc2d8906a8127024c04f85ab0a3a244c15d883b013e16d62d58e30857722841b98f7e81930d0c78e82c31be5027e04980df0e4e1ca4269868d013e14cc31983ef07e616bc07d85631f4e015204fc0930d1a027c51180df0e4e1ca4346868f13020c9c4e4809313360b0c0648e1b145616d44af86710cde27e44ed89471582101404d82bb097e16442c983690b5a2fa45c687e48b6b284c16185b48193037c393868f1302266c19389c905860d0c01380c90a6e27e44ed8965080a069c5fa886710de2df43f0875d051a0abc27280731acd1a3e269809304f211fc48980b516b91a3604986830d1323441b9c4d306e51a0e2699228823301cc2b284f4822b05b408a811909e917c65fa818718b117a66f98f1c8bb72fec006437381f60dca2e9c4b1109a21fc6da85c90b962ffc2c98b1a8b6b276c4a389f902aa10145ed809b05761a4474e84be898f163c42a42bb8d0631dc69941d5914229da064c947133627e44ed832d12c9024e06f872703aa038c049853708fe1c1418882bb155e38c40648dbf07de447215dc09303aa038c29b87050622037c39483270e4e11fc269911d098e0aec4e389cb138626fc4c589551376101425889c90bee1ba460283d3177d0aee04981d501c614dc382831101be1c9c23f872912de44742638e41068626a44d889b5131226944a9840504aa069c3f583670e4a1a44771409383aa038c06f87270e520c9c26980930a3a2abc7188067220220ec2ae85650576152e2fb8d068577268c720851d0e0a0b0455780950576044c2a588a50bd232cc03984f707a6265215dc70505820c4c13d86e90caa)))) (q (q (ReplayFast.packedGroup 6 0x375c2f145eb805e018c2698031047e091c32085e9809e01b4017872506ce26dc376888d14b225bc4d4893710d626222f1c9b709931bb44478895111a2ccc6468a59176a26c44d689b5227a37ac45e896f135224dc4c489af0d3e0d2c79844bb8dda223452c89a9126e262439e8bdc88871a441fcc9b704bb1bb444a8a970c4626c2123c04f005e074635385e90e4904361e68063809e16bc2d883f900c6153c0e8810d1efe013c2a7901b228a00b478a41d1a03615fc2fb88a31cbe361c3538756821b091c01785af00c615f4266854f0aa2406c2b283f90b6216ac027803109a63c8c53b86a703ea451444e8667005a1b9420a80d5021a349c038825d00e6110c0e8837f0be60aee4cf8a3913090976353860c848f0aec018406396a2018a086c1b31f3a23343a140638b6216bc7bf804f09a63aa403185f716a5018e02786a70b560fe42698ea9110634947d3845500e600c42788535005e163c06a808700c6017c69880390dd207d432781cd136e1bb44468bb5021907361c6906c821b0974086837f048e073419e84bb228e3f7449944bb9c6624cc264897687f316c42d788ad009d05a64db810d8dda225c06bcb7314720fe2027c03109a6013c2bb859d0a5a2c5c70c855b0d0e178c66e81bb008e12ec24b85eb0bda112c398810d02d2035c71445e3809e47140184559892e178a027c9b3009e0de4027868300620fbc269855909ee196c07d80830ac63e9c24b8443088a18dc011465b89a6013c0e74559809e02b6018851b0a6a02b228fc155059a3c3a027c02f145a26cc027901b0b6216bc7bf838903e604c215dc4d3047f14d4249404f8576013c01883ef16a1013e4d982bb09a600c41f78ea91b5614d40308a7700e616c42d78389047e0a0402f850b067a013c5ab8dd2809f013c465423f805e1d0c1c48131047e1c7a264cc2712d911962ac89b287e7119422f85c481ab190c0118446809f2df44c09147051900c60178031136e1a24027406d86e62a62018c0d500da2c5c07b806d09a603542bb855b162e00c40278a4f08aa17dc69780f11cbd085e5da8c428063035403684d30aee00c2036c0d5009e00bc036869b00560fcc10b851f0bee19e436683a50eea34bc8ee421789a6011c8ad857f203615f420084c90db6086410b8bae8a3f0fcc036851f009e1a6c06a86ad0afe406c20086c10b6b012422b86611a52022479390e487e701b428f802f0056013c34d86c30b6a340c32d841107e604fc457465b8d36134c52784570afe406c7d284010922070a1f9c04f01aa1a6c68183f31efd16d6027806d0d360354392804f00da1a6c017802b0a3e1b0c33e804701aa0e0409d838f0cb628e42da46c38bee19e43668d6d0c32197c36d8f2704c61fe233ec04f00da147c269867d0dda223c44a8b330ba21b04527856508264764889872f094a26944d7896f1352268c2028f030abe17f420e46c180da00bc0158f7f009e1a6c06a83f30e491ab6269803087e7134c11b8df5079a15fc2be840107e519f6036851f1361196e269856323ba371433e82690db5147e02780d5075b1a6c1b991e10e4906960ca8d8680db035432d851f034a01b402386c08637340c38e83810e8501b602780d509a637540178f7f1f36293c5878eeb0e8613b403683ad07620a720d2c51f005e013c06a86ad01c6196c3638f7f0636048c37981a513491a7e04d82d51c7231ba0d2c4d3034a17dc34f83d30d86186a34fc9b50dda22542e8869e86370354027802f09a6190464086550d9d069637688950ba206944da86ed112a2a5c2e88c8d111e2dd414189ad11ba26a418d8fb3135e2624202859117fe380430086270ef208143d48fd68c6317dc445451f8cb6013c318851f0d4a3dfc02786a501aa1b06208907c8a3f18c435680d51baa147c01286c101c6196c027802f09a61904681871d07020ed41d88f7f149e15fc2758873036e07ac88e46318d5a18c437986dd13491bce35689b08c631ab4363802f0d82035432d804f0c8226c47bf89a50dda22542e881a5191a223c5998397135a22f44d489b512de1014258841d07a618c42b2901b1146080489e911d1f6626bc1a581b917fe38041f087468d8f013c2698a4f0afa104c26791128d830354027802f0e861b0435286c70de61c8409f841116391bce35689a50d5a1b044d886dd8d221bb444a8a97215d1b1e32d804f222a1b06017874301aa1c72356c65b009e1ab43528a988d5b03540178bba8cb7196c06a804f0d4e0dfc392469f935a12c4705465b805e035402786a7208d0756232841c81ab00bc0ea80d5009d0c6e4d689a9136a10142588b87083a15941e9854883ab0c6c02781d513490c6e2d5858f009e196c0ea831a8cb7013c0ea89b0863722cc4d441c38cc2083c36d40d594ee22844db405985de0ae2027c9b3009e01642bb8854809f00bc51689b301aa013c34f901b00b20c6c1bb8c9903850c6e02780d504f21a7c2be8f6320360164017865b00561a7435683f520e2375427690bf053a063c18d40d59366035402c80de81ab26cc017869f009e15f480d856500b2196c015869d01aa1ab626987b3091d035651c86f1111a296444a8a970ba2223c599802f005601642698a2313b628744c089c91336369c78e8f0304d2199c2fe86ad02ee0352356c6911a061b6c1b384a51e8e188420e40d58c46) (q (ReplayFast.packedGroup 6 0x248c5158a131392288c44a888d112e226459f8a97176a1d7c3ae85030a022e447a280950812101c028899b04ee0e3415c82bf039a0b04177819f12ca19444a38ac1008202646a98f8280a31bb444b875f111a2ed4613809d148e1e0c400807d15de0fcc1f4404f8b5627e4009858f0b561bb444b875f123222345da8895152e223c57c802f044a16bc51e89eb165214042818e1f07f602545158a131392288c50e8f4515a23514018899b04ee0e3415c904f05de190c2a28023104100c6203809d1f062924336817f182100be5168a2b1302004c2c785ab0dda225c3af8895191a223c57c8b6d044a27ac50989f91392288c6ec82db142623ac46790a70b8a3cbc10188fb1a71004e0188013005e16743968f4e805f004c02a869b005e00ac036857f20361004027872f048d013e00980550d36013c2698051016a03dc13d808900e204fc39240518026015434d8051009e00bc01884d3015a02d44db80d50a3602bc28840d58e4a0d9c09a838f1f6e28e406a90bd1fb624dc4d4809b1311035629a808301a902d602a802f0062004c015805100da1a6c80d857f08023dfc25e8457038502b61d6801280db134c02a8a4f00a2013c8ad8f7e80a3013c0178031002600ac02a92090d36134c02288a10d96184c05685650afe406c200816d00da3e3c0fa825f0dca17dc2aa86db0e4a12941b3826501ae02240388095016a324455882c1136e1bbc447888d112e2dd452c875f136226bc4d68991173e17142e585930b22014441f898881af0d7411180d70335099628d850f0a22109c8e940d781ae14d40418f7d0fae02541608fdb0dde26da06bc9b7016a42f4038889700e6035a056c031015a004c269804f0aba015434d80612412134c27a80f106e502b62698f37009f00bc009802b00aa013c0568a76848f09ac36c410d85aa2e02056c0130e5e00c4904869b09a609941bf80ad0dbe15fc7928ea9086a13d2027ca7700aa004c1238055009e00bc01880130056482434d84d3021a02b4048891709ea10d436f82370e3d04362d884d3009e00c48e7816f005e16ac02a88a1044a163c009802b24121a6c35784170e322d441f7827b0112341427a843506e603fc18a80f1067a1584038864f012a349c8218d371bd20924160810d11a623bc50b8a1f13fa27344a58a2712d21fec3f887f5196620d43af87c90a0e10244cc410d8de222643ae810c86e7100401c825f1a6d013e02a801314ee013c123d01b02d3153c7c740ad880200e412f86d880db1004685404f80da00bc4db85b10062004c02a8f5302de01b41ae80ad062a00c40098055009e01b41ae83ef07a64824200803903ea43c411140ada412097c01c843702de0c52027c5b10b5e004c02a804f2036153c7c78f7e809f16c42d78f7f009e01b42d5802f00aa134c1238f9d02d213e2027c5b10b5e3dfc38c801300da0d742d5803100aa482434d802f09a602b412386d3080200e40fa9139044617dc0cd84f9009e05a60398168862b03c46e342478bae00c2056c4d304be00e404384f880db12dc02ac06d015a406c2be805509de265c4d941e1a1ae008a02ac9b3015a406c0f0802f002600ac02a40ad83c200c4269855d015a0fbc66f40ad96a201b60f080ad00da26cc009872f0d96134c1bb872322a21a84362856280db26cc0f0801309a601b435081ce80db00c405683eb005e004c0f0802b1dca0dcc2bf901b09de098c1d8806d048e1c941b3831514590ec600984d300ce0a0446f848e86e7078442a4315947242f44468a591596266a11fc5590ac502b64d981e1005e004c015823f2036015634e80130062134c05681cf01f601542b1426387161c9202ac4bd00a9091e018851b107501b60b6853500d908fe1e681e1848e00c40f083ef0bf2341210ac2150db50786009803104c618bc123827b16a2022480d823f03c1098e2d5803109a6091c13d8b5101123a342a88071128a349a123c5af0b623dfc23285af0b623dfc4d98013006203ec873828107120cd422d84c308e22b240ff41e1832a187a06ac0e51e5a008418a406d9fd2018e18a80e4809f098c52b4013802616740188b170a5a01847144013809e00c401784d300c60fbc1f5801303c209ec044868901c63cec1b9806d008e03dc06a855d0ece01c42b284eb015e0454123802280db3dfc54f86a50b6a406a009c1e1009e00c401784d300263f7c28d8511015e07447bf401383c2013c01784d306e6004c3208dd70d4a19543678f7e80270dcc017806303c20f4c01883ef009e1a244db80e307d6134c1d886910d4a3dfc09180f701aa1574100856509d6045403680210976004c26443b186e607842f4804f006200bc269853501061c9438e874307020ec41db8f7f01ca115c8804373805e07840e8804e83c3013c2d785b11efe2284018806307de0f4c0179140821b26b449b8be7134503568af91dc80db34fc4478b75135e43543014063809e00c401784d300c604342b2901b0afa01b4746827b011213dc28d81e101c618c411f824701aa1a942da40d5899a105406a4247831e2ebc19e913f0dda26da11fc02d2029078626988a106e63f32036c063021a091c027901b0062134c03680e30c6208fc7ef851b03c2144211fc5eb005e013c031810d09a600c411f824700da406c10085650d221a941fc8f7f002a048c07b85630caa) (ReplayFast.packedGroup 6 0x2be406a804e814f004c0e1805100aa02bc056813506fa269c4d685691efe1bb44478af90cae01cc0538937178e3b544b740a785ea029c0ad80e5057a216c2a04135805e01540288203015b070c4d48055015a11040098051038602bc056802f134e26c472081350bee038c1cb8989136a1bb444a8a9719b215a464183d311ba22f42fd8c41142a066c4b7861b032646b2056c051015e004c0e1802f134e038c2fb89ad2106268c4c482cf1482223c44a8af916662cfc77983d30c2e377c30d8667015902be0e18051002600bc057820906fa04d440f4209805e015402880af0407407c0fac7251d9a1c82057c013038601540578441002600bc0288055038602bc09a86ed111e2be4027839701ab035472041d18d2a3bc206ad08301aa138a09ac72f175503564d786ed111e2ccc5ba913d136a041c06a40af935226c44d189a7135a22f446e8901210626247bf89af059e29040918c29111e223444b8c8316662ed43af83e51cca045c0e8813506d2291c3a580af1e8907463b98e88826b26b445e8901210626244d78a41059e223c446889918522be452c875d0269070e028802f2472070c1c580551efd0736302858c838700bc36a419b8592066a028c9b300a200bc06f419b8de2223c57c8dd9112e1d7c7fb84e080a301445164099871e0052028c9b300a201540178ee5070e1c843a186a1153101464d989f91336026402889c9059e1bc44468897176a1d7c0088a670ad202e49128a23022e0b3c378888f15f22ca44468a59112a2a5c07b8779017a21ec34b8a1518821d3209ace9716662be46a28e650ea21e1c542807c813327e400986ed11321d7444b875f111a2ed452c8895152e223c57c86af0e8627ac51180991652248c50990a71392266c3cd81171e5e04d41b38e971faa066c34a85ad07b231520cdca1518a904d601787208263067c75c411788123dd207bc1ad06d20aaa06bc8ff074101666f58b290d761ae474c88fe802b09dc053805880230054008850511c9026600a80111d5a239202ac013009a00bc02a809906fe1c943538a2c813301540178099071226da04cc7210e4a1a8c3a1405581ae03dc3538055013226a46818dc90dda026406b80f700aa26a444b875f111a29644478b3316ea00bc35386130d96340c1b3804f002626c407186af117a23744809083134626244d782cf23ce399443881170cce243c7ec8c10822f26b411b84d7009243ac36d8dc5094a0e7c2e580a5087903de01781d101af26cc04cc02f1025015600984fd00aa092c4508a2c80ab004c017805501c602644d380d71c821b2c35186131312268c520888f15f23bcc1e98ddf136502b60bb83970abe064c2a34099805e015427e8013044a02b406b86a30d96184c04c89b1015f39044d789a30dda223c57c8ef307ca22345da8e1f0b261644594889714b2225454b8901131202f4167881b015e20fa06bc02f00aa07444d940d5a3ce2d6c3b9820b122102b60278055805e0e2402a86a30e490156009802f1142035406b8a2301ee299c51589c91142004c376888f15f2248c4468bb51c3e2ca444a8a97191a17ec017822515a21a343488a15167202b402a40f7805e0e241cb905281af3444376888f15f22ccc5948a6701ae0e5c4919179214e28ac50e83e50e2630443b9810b1211035e1c4905281ab228402840b98b263a92057c59309fe189c0578a4a816b1e8c0c540af87ba0f42056c593017a291c4028dff190616f41048d7c813f101c2048ea6805f16c42d7802f1efd00c63768b87111e2254446889719062be454b8bb50ebe3ce41f984e30a06140461385c7013a10240808dcd006232b400240318812101c04e8a4b0dda225454b888f15f2351401886950c49010619e8d6a805f00bc45085ab135200bc02082a5013e22842d58013049608942c78e410dda15a4447888d112e2be45da875f09c614042818e1f1232171c4d88409024a02e45c24041805e22842d589a9013e00bc45085ab0026092c020858f1c820e5c112856911ba26c44c486ed111e223444b8af9176a1d7c27185010a06309c2e38409013a41ca027c013134d010601788a1134616ac01788a11352004c2c785ab044a00bc450824b0082026415289b10dda26b48418c35120223744468897009e2ed43af84090a063cbc5c2409f802600bc45089a68133269c4d489a30d5e08944d688dd120226c484189891482223c44b804f15f21d7c20484051de63cbc2e280bd07e6215a020c2251362269c376888f112e013c57c8b330ebe00544d484091346246459489ad136a420c7a28ef31e5e17141f98d39008219c485a402f8026013451685ab005e27e2036c3c50796409c81b8221022e0d8a017c013005e08942c7805100ab0e5c4758a131446429c376888f111a225c57c8bb50ebe138c28185010b8e02e4204812520e5014600989ea805f004c026802e808315a47a28f2f06da0d143b4402f936628b42d589f9005e2b5c0158041005e16c40288d7b0de20b0451c809f08610146009858f005e1abc4f58ad7082e0894447888d112e2be45da875f0a02140c70f891914ce15a477985c50b8e0fcc24184b5024a2952027c88d176a14044d440418d460e2407d813118d608cc7b184c30db600b423890e6805f004c0268a2d0b5627e4017804f0bf60a0c00982250b1e27ac37688cf11d6))) (q (ReplayFast.packedGroup 6 0x18f4080c0eb111e2ccc7d7913c81d71bb450540a18616032c05082a3069e26e206bca650c6e395a050c53f014205dc0c980d88143033c065830b004209b431e8f61032603ac81b835b01ae130c2fc80a10802407436d40d7832605dc29a80cb0a7614fc18580210146036431e84c301ae040206cca350dda223c5ba80d88203064c22383d306be11ec23c806b020209b436d8eab03d504064f88a35145e320c2158fae81d703ac0f583c3056a06da075c049008a09840f58b8b0785039618580210fae112c224816108e640dc83c803881af0294185802101ae07ac05180e1836e012420a40d787f6025407083c1160e035a070c095182a035e51a8ead13fd0286050815b10b502ce04883090a6e406407540af859639f2053c04d141902664c38241129a1f6c3f88ba080b302e44ff4055824e04941564029800228ba009c9f113ea2882000c013009a029c000802900b226da014c001136e23440534001814e00042ce80291f32029c01480010b3a234404c805501c23e5c7518f7e80ab3e7402a40998002167426b8891015e3dfc09f813b15ca22bc2b185211b9500a605380010e5a00a402c89b5014e00a402c80010e62268c053802900b200042ce80e30dda223c44c8b7516fa1d74059896f05b60262059c01300b2269c00087310092011c2ce86a51dd60e4422884570e5a3b547d981b1135e18043718ca102ee156c2b189a500c2077488b81e08133029c009800100521cc40248059008e16743528eeb07220d9c22b896f06860a2c14690691ad60e8485d817700e6051c4a9824905f207b40f28021056a32dc2358fa880b3115c000859d246d00a6000872d014e040401489b5014e040404c800100521cc402c89a2813300042ce819b01ca02cc7bf40598002167405381010052004c0cd82a5134e26a44d88f7f026a41bc348805905b60b9c04c40598dda225454b8c8d11321d744468bb5111e2be47bf81231202237445e8e9715a20164337870d01ad066e3538612826b1bb44468bb5112a2a5c48088dd06ce1c9434886a71efe048c5688625045a3b72080c0a711a22624000873111a2268c000873111a2167407080e5059e1bbc4468a59059e02541568367086503960008ae5115e148420840e19312268c16786ef111a2ed452c8895152e16ec45e88dd120226a44d88ad101c20aac1568fd3035a027420387530a0103864d882cf0dde225454b89a9111a2ed448088dd15a216ec1b3836b06d21d4c28182a917f9037e43f86be814f28b405389b2815b0644556405580aa3dfa053c0ad014e00042ce893b01be135c448871d1efe2aa424d900281bf02b4000859d01be1d3c4e440df815a029c49d8f7f144627e4000859d01aa266c16791d91456037c33880e481bf288c515801313d627e452088990eba223452c8895152e223c5be8af9059e0e5c24080df026a19bc385870d01c230a476b836b020216b2070ce97055606b407040df944628ac1678d1101c903561c38720815b03544d980fb0159035606a89b281333dfc4b789370132262206ac0010e62029c2ce80d514461bb444a8a9701be0b043cd8eb917a63b9206fc01313d627e4000872d14561bb444c875d111a2ed452c8895152e223c5be87311392248c46784810b3a16ec09a8d110cd219c4337870b1dee1c346148ed7020203843b687691336200c4208ee501be1a4450a83e8820301cc4e486071b1a04044a3898109ca0c1413c9008826b27e4000859d01ca0de44cd40e5802627ac376888d14b22254646888f16662be4240804701ca159484940e59d2a248c4678713068e0d140708e9907b21afc1cc8fd281c3248c47588cf0ed216b404e8e4881bf2e4461b812d0b290356000872d014e167435482631efd02be8908890815b135c000859d0aba08fc2f0850e814f26cc000859d102501562d88cbe80a31a8c56640018026013400089b700a2015405380e11531029e0008a2c805f139c6234001815a00bc0288001179e340c05384d70c8203544d940a7805e00040288bcf09ae004c05380af161e293c2fb80f10399029e0178051000202b45e7871d014e1cbc68184d7002602bc22b8a4f1f6a11f47f840af936602b6000802f015e02b435286cd177502b601780df00a2135c05640af8002014405780e181f62c3a057c05109ae48a2056c055005e004c42a8fb503fa470444340a7979e1924681404f84f20a72000c05100aa3dfc4898001016622bc1fd838f0886340a000c051005e015426b8f7f014e004c4898001015a013c2fb8c810dda223c57c90830f9d0006028802f00aa3dfc48980010702340c348825d07f641f2056c4d7015202b464d4001814e00bc02a805109ae3dfc48981f5027e22bc1fd8411015a26c485e8895152e3074009805109ae00bc02a8f7f014e07d409d855d0ac611542c680ff122604fc4578411015a40b402790bd1362105c2b283fb06361abc12e889716e600044478b33126e1d7c4d688dd1202268c4d781a9124a2bac732848d045e47da056c0a90a51029e4d9805109ae00bc0e740518026070c12581c300a200bc05386a51dd61c74056837d0e86035437180ae81ab115c3528013149e158c7da80f108023fc2057c4db01c102b602881c3014e1a947758457015a17dc3fe900a815b004c02881c3014e00bc0f183970d4a1c7439786ed111e) (q (ReplayFast.packedGroup 6 0x273c50c8d5b12d5139e0148a0689cb139449c868f1265139627282dd05b22552272c97105c6253a26bc5b31fa113264c1894f126625ec104897289771a948aa44b796161ef21efc3df1a8225c2247cb39140911f6183829c88f71cac5e5416b808a05aa028c05108d50eee36d83bb0dad0f0e06e8616841f111c38f414584fa0f0c0a2820f0665051613e814504e111ce000896a88d706fc751846a88e31d6c154446b8b4a3dfa232cf9b1f3a32e47bf44618a46162a22dc0a31e1511460a180a4887b169421e444789420292221c7410002278a042c443010a03bc14e8c6b02420c0c6db4443861240ea220c5f70cf2358221ec5a71efd0f6e140850a83d714bc561415b8c760f6c35780b70372137449688f11ed240bc17d87350e66277c0128705139e2864216834302aa06745108a29080a056c6c787f1109e22945d083a91b6a3cbc732822906da1f0c60f419d9be226e413e862a82b73da43998a190ade15b450685650e6a273c0aa834309ba18ec17d8705085a147481789df07b61abc0ce843d08821f445be8a970fde0ea4124815b03d511060bb84d3052226e40398c690c1e13e221ecf690e6a273c17d863b03da07a4124819f07521fc44348b96833b05541a182fb125a23540ce81ed03d228a4124819f080a0ea46728626833b05541a181b9050605dc3e687f1033a08045f643db85c20b1c16c8a351342273c39a8f68878336f420e43838a66152a194c5f70c2e18643da87f91e56126c32f431b8e0a1c0c31c8740862b1a4c90186b8808f011c18d421f8e920f6c3a5416584f20ce209dc13b04f201240fc850b06660e0c122806702ca0a8414e8329062a066410f851d006e34f4026845886531b8c26b865f0cca11c422c43158092144c0cc821f065200dc22c8d3c82cb09e4030850a827709e409d8165053504ee21e827905e204ec8f482a109b2017c030833508823dfc0a183150781110602383950b663e6c37d851082770ccc19c83d90276019c7bf85b30d4a3e6c37d85110a2a1b8c24b8664887b09e467b834f0606059221ccb5b171e39fa21bcd090a0910ce1798b9488571b8c14bcf63052e13d423c84f6884f0e0c7654415811a047c27a4103820637321fccebb139d0ad612a880f0cce0ad21ecc339066604ec1ca427384e6325a1e8c97913822804589893e879b28644e78a33055312c415443cb8a5e43ec7fc904c8793186430b819507e200e210fc21f033108f67f5823d06ea3dfa1e0c143196904364a689a1021a27fa0d8c2ff1a6a40dc0d843b3a04e0dd41e443318c7614dc7b4802506610ec6230880e875b1cac573439f8e0a40c469d41378a6a32441829019026d0e461778d68871f14b46d5438da036473a1c0c0010702197c32e8feb006e3f9a1c0c0010cfe1a047f3900a86f318d463643738c6e385a1b1cf7f0b4a3e621afcaf30bfd0c6e0248394862b144429384108617138c4f142f58e563e5c7cd82bd9e9a3dfa15acf071b2a3612154c1550b950a9e42f862884cb18ec58a426184c21c0a131c3111d020986382863b0e81097e2b489f084bb1d64376424ba04a13d2123c2fb18fd090639b85391fdd08fe39a8537061e35fc75987091e1227fc4ef8a290c5a25ac20285f1144108de000899313822824503869b1db508ce48a8001125908964d082238002264a104c255096200640aa85cb109e21443dc8811191a30c421186211bc9080e2688537016611fc8388f6d08f216220fec0330b11078e68489f283c318ec57b41dd80be05820d9c1b31199073e7298fa10669070e28e84d1038613d40e6d10909ed070e0e1858f00be2aba0e1c1cd0fa61d7c3e88a870a3a1c14160830d03862354478892d139e286451089df129a261c4d0834302aa2e846b885c90b8e0dac1b484a70ade0db455e8768839b147438282c1061a01cc0db41c380e61fc43bb81b7939e3b3c4c341b1a1fe00e20b0c51d09a205820d4c4d109ee017c0b0ce37155d056e0cf8b96826b14dc26a8492824b20d4621410189ee134472c40fd89ba14dc72a842c81c311d43718de081af1cd45b840cb8b424112050c1410149022e070807304f60284045800109b601c407d89b88117008418580e100e6035c065853f0a76028429a808b10b6051c0ad812504f639045058faf0dda225c3af81010b8e03f42c78a0d06ee0d3c5ca8ffd0e420f04072412584f603747208a0b0dda225c3af8faf0202171c07e858f141a0ddc1a7833305461c947fe8f7f0d4a10e2080ca0d164a26aa045c0a10616022c0b0885a81c3032c29a853b0a7e038400089f1146a2864376888f15f215a427140e58616008419840cb81420c2c010808101cd02962db80010b71028605280a10196023c26a84f7239e11e413d88748197032c31f80dd0142025418580211ede051c0b389e31c82282c4f986ed112e1d7c4478af91d5a0fec7d78ef319f2172a06ec00101b9038650586ed111e2be44f180d99f5e138a065c0a10616032c0ad805f0fad032e050830b004202043eb80e501ae2d940658f7f1a76127c051900d036e05dc0f5826d07820ecc39180d881970284072830b004209840f581b3014a0382050c0a1019604041bb8c9e82030284067c0011355032e050800100420c2c06580d7019e14d429d853f067a0d3c092810104da1cbc1538963166e0e045c541258002) (ReplayFast.packedGroup 6 0x1c7c1c4804a8a471c9c506452180be0fd427b44e58a46097c50685990ace15dc02644d784be029a266c25f1419132634a8f00898b091489a44b98e3e1c741c4843c84bf097c06744b79d5e139a12fc25f09cd128e49f807913c505ae39a82f702d60cdc7478edb0942028224ec6a1152911de2d08f8888d71c9c67184d70229070e28e81a880a718ec287805303850ece06e86d6857b401c26b82bc82bf057c39c86c9098a0eca230c49d092e156a228c2eb06e22e540338a4c888717142e3846317c510d634986b114222f12214c49908a10e9e26a8d0682930dac0a483a681cf138c03983091f82039c0a380951d6a172a0cbc3ef08ee133430f8037032d03862268449092211dc26680e11c2d00fe29b803e884f0224532440d8e4e3da21efc5370e09033e06789b887a311a449443cb891a08ac1b643c9901e053c81442f387d22f9425a413384da1cbc1be8b9b05e62cdc099905685e70df417983c4873f15cc5ce43918c0217fc0c0821e871f397c1e4438d8a4a35d21c1c41909c10e068f78f8281b3137406c432189aa0c821bcc4d507950d762b4825c826f022c09b433f89a60e32189c27d084d0ace13b839084130b8c104427189b232220e5c4d5071d060e0248045014a066a090c7311f3a11aa049c011141a01be33386791cbe03fc008808500ca01a4049806f04be26aa037cfaf00de28244f188c712f2281450089c113e605c41388b4f114a229c45489d5105232343af8c3f244a164c2c888e713aa241c47f8bfe812700442fb809309b231a44d54093802201a40908faf00ca18d43c580850cce283417a818312f20f7c0b880928307004403489e282e3270448e893e8243019431a801108c22832034c0650bee01b403480651c36019431a8011024214bc2c58a0c8243048426a85f718d2072a090c06500da02140088e5f01fe19e4333812107be282450089f3118e24544bc8a0511ce264c4ea81e3138224fc258834302aa049473784bf0fe2213c2b6836b075236d447f412180220194037c30d06f22832036c63509aa0e0a032c011141a072c0328011030610340428e5f01fe19e4333806d00de0bd47d78a0101d218cc4e08271114a229c45587770fb62044646875d11c204842c38ae106ba3a544b98957067e09540b8409392f625044e18079012501be036840d0306021400886810cfe19e4333806f0c660aca138cf1d12f105be25b81c0824325446ac898c80db021403686ff0e5600440c1840d1f5e199c2fb8d6f07a6278c2708829114a25fa036c0110bee01b426c86e9050226aa08ac04b152901b6036840d0306021400886810cfe19e433389ab056601be3958f9704e201ba036c40d0306021400886810cfe19e433385f70c66149c036872b1f2e09c40378eaf022a0cf409083d31add04867d789e309c220a445290b4822b3e5c6c590f680df1cac736847b204e362c223406d881a14fc31980650022060c7d780851cbe19e42fb83130e0226ac6b783d3086a10a414080ef00da0cec32684430e4a163c1e8406d8cce1c5c38c91e10946194c19c833d088612e427040658022060c2068585010a397c2fb811500da3ddc31983ad04fe1ba4032806f00d63c2c37d8f9d036a0afc534838702de0482036c11500da119437d8cb080db04542068183010a0044340867f0cf2199c2a182fd05661cac7cb837d04e201b208ac0110306103404286790cce152c08a8f77056703a44e08a011f5e25744bc852113a904560c1840d0cf2152c0088faf010a199c0118115140a270427284c91e3a0d0c45288ab10521d741598bc7127d04562a8839f0c66060c34086790bee045402486a51a5607ec392866507023e9c225439f8c6615440c18679070e04541cf90508aa313645a4454b8e562b72034cf1100d20582290c4b115b6203a206c01113560d8e26a8e208307097c0e540858022021413c89aa810b19fc0c181cb04be3d8c2fb80111cbe34142c2808484bf1ca412f838b07120d8a1aec4b1101e257212fc7290e421c7c353843c839700444d54183802228320abc25f143104861ae81208023004402cc001137100460088e3d009900460e5858f2396397c07980010d0200442cc91250b3e166c7bf81f90306155c1408427211a28d44ff90d31f9e01c2018c1771e4100460008a351c7a000433c91cb0396397c33f8667081a004450c825f04b90046000801121a603cc00090b722e10046079800101fe004485b89870686273a008c33d0062050c00881d907b63dfa008c143067a163c00085650502142c7bf8b0f002100c619e919480231bc4447888d112e2be45be8bb50ebe2b8400889191466261c50c89a113fe01645c38343006229fc0ab440d800227c20e5ce5f01e60a0442a9239005a047426d81ca8197148406541578a0213842e385c51e72055c2418799100e10322a3c2fd196104d60478309004e02cc09a889b04f60fc472e8c61053d080e268820318a515160479116815702ac0b041bb9e6606ea294c2c51aed05b60d382c51c4903a62948a32811b0ae407480e7152602340b6454186ee0f1a101c3090a563db410185e718cd14a60008a08821f134c80d84f109ea42141f5810e8a2b023c73845118c760c34784873504da14cc19880491991143e28e81e08a0b14746bc8705061a1d021efc3df126a25b416c898a89ff))))) (q (q (q (ReplayFast.packedGroup 6 0xbb4210856f0ada268424288ff025a04bc4814101946a286451986ed112e1d7c44a8c8d111e2ccc20b89cf0bf619a45068bff09fe26e405d801307ae0f84405810104a619a449688d511e23c740c0856f14c104060bb8417139e28644c382791abe25340aa83cd0842159426340d78cd23a2a046c4db023601c2023c0930bee186430b87f907da126a01fc633164d005e0f5803f002e011c0cb80a6808f005c01f80a70c660fbc6ef84e6802f00fc4b58a21008e261c0538533011a273c06b8639002e165401184e7137218e44c389cf068614cc16b818702020f4c57a410184fa04042268061097a073c087c313070a3dfa00bc343144228a44b5818713423cfc91787d107a62cfc54b816d1a42005c1fd844881af023402385a5130d023601f8047014e14cc06b84e714662834067909f244615f42ae4047808e09e44dc40479372029c0f5803f011a011c08785270636139c26882970275043e29383090635011e01f8047021e283208cc08f1cba13dc1f58f62821f0c24026833f011e2e2472e404793fe02344e7896b0c2a26841658a29034e288401f81eb143223544788023129a055404d8a0d009a14cc26989b9026a28cc02384a5098612f47b1810f06ce0ac43ef8b730ebe147c08c85ca821f47f41998335021e07cc36240478c72013426985331cb6325c22583eb0092011c230849f1ec6086c1ec8215203504d604d82cb034e095433487e3087238ec43e87ed030a1a541e4408d811a02ae2738a0d108e26e2046c08d1372455c053408d807e25ac514894d0c2a2684053853313fe0c0c38284e7141a02342c780e3206a0d3c918408d834e026c1688c3a807f02344c3803f129a277c055896b026a28a42d38a0d009a134c2ab4135815602344c3896b007e25344ef8a290c2a169a046c0a709ce02342fb896b007e25344ef80ab1452169c4dc8a0d09a631a2046c96b007e253416e89df003202ac4ff81eb125a23544788a21030e0234357813510c21ef43e98efb039207146878c57044e19cc33a876d0ee21f1c12d83431db21d3209ac9df015627fc4b581eb007e25346de82dd003228645b988150f3e108c09a8df1141a170406380c5019e01cc04a828116b104d64ef80ab1c0d023650c8a33026a205404641358cd2061c4308600811b30e4514403f815625ac04689a1014e04d44c38203007e061c0ce89cf1e7e1f4454b8a29034e2e5a0cec537061e1cd4381403f89ce029c1018a210c5a00fc4e7808d134204d44c3896b015627fc4ef85f70cf2110451481770ff2069c202819d1e7d080e04680a7026a441405384e7137237c4710419d8cbe33c43e8408d814e0bf401381eb0a6e06744dc827d014602320cecd570e6a16540ce86448387023c2af40ab83860a444f880ab004e070c14889f10406261c4b589a1058a134429589df14520bdc510909f01d2061c294823f0f6e219c4e7816d1a420d0c20d922e85ef0a442d089f08523137405341c3814e25ac4ef894d003207ac50c892d11aa23c428e84d10b3e070c2898afd012a163c17b89cf02aa0b8c2d5878f0f261e445be85d1109e10846b885c714521594506856f1eaa32ec1e9807307fe16b43168ba7130e0d0c6d482908b5b383c5db442194322afc51942f789a2147417b41c38b3e134428e896b13be253400c81eb14320fec0e183d302c2025421088170f2e16ac4e782f785ee434459884e70c8a388406745ab82aa0b8c062459f8b3e168626884e71c4226e22cfc59f0b423d542be8a0c8b4311e40eec1dd1975167e2cf852189a2147429085128b3f0fec4b58a211342134428e859f130e348429488668b3f26e47b1813b145d07ae4b5859f13be16845198733014e14bc51481eb170604d44a684e50b4d07ae2cf89df12d6168451980a714521ccc4c381eb0c5a28840c385ab13fe10142d7894d1aaa26842d68d21139e219c5be8f3e8b5f28cc51489ff080a07ac3168a21030e00642d783d31dd228322d7cb770c05168627385a1144226e41b180a68b5b26844ef8d4b065a25322d5c59f09c9169e4ff832d134116862cf86690bf6139c4ef89b9141a0134269857722da3ba427283d31c1e27fc2ff908910b23dfc55c81f90bbe1a4459c8a288b3f167c2d087370e6616944c38a0d22b201322d0c5a1130e169c29c8b7e8b4f3c3431c859f0b42261c29c896b14522e0c4d081a7144228cc4e782cb087205dc4dc8703014e3414215c279085631722d0c59f1e1a18e42d085a592d6273c16b8a33144219a464945a19e1a18e42d08e35014d167e2cf84e68b430a0c27391050b3f01942fb86331c2e029a24dc65f0cc6126c22c41a1a0c60cca0cbc3bf032e06843a0459d9466300450c459b860e31fa0cbc3bf107a1d04181830d0046065a2ccc2e3003205542588b73102a1d7c0638d85055201cc5fb459585fa0f7a2c5c9ff19fa26820e6c4d10a3a073465d458784f22cc428e84d11e2210ac28e808909ee183c1504515860631b2059c3090a6e02cc28a45858c1213da2aec4d318d2215407d83130ac239a47bf8cdb08d90f361e689de8a171614285855d0ac212647bf458581f22a3a2b3c07314e1157e2ac8195168a384a2acc27b053d124635c86bf040a08ac3a3419787de18cc299844d089212440cb45579946139a2a8c4051a65152e269920b08aa15f463c453f8e3a) (q (ReplayFast.packedGroup 6 0x28d2014c001002e02b402640058062000400289f101e226e2002c0010062040c50c8397134228a400485fb0aca2354478823309ba1bc44dc888f112a223444b8af9038a2ed43af80c7005217343668f7f02460dd436a858f0a9e3fb42e285c7021a198c4ff90971d3202dc0f7811717223ce40028d47149605f40ba4103800244942bc873904d61a1436c86e113de17944dc815f24563dfa018c00105061abc0048233139e0d0c09a89f1009a28d40818a190af600044d08031155904d600089a10afe02b4556801702ee3c8451a4103930e273c47886f1111e2df474481b6815b406c2bf80ac81e3406c2bf8351155a08448c940d78c6a0372004c009018f000409d4009800200244c380d701da00740c8901b009a28d406e80c70c2d03b62fb84e681af005c4b582df146900261608001001203b40c9801712d628d416982e901ae26844a6829308b503b683f82a3005a0072004c2c1000203b451a80170c6a1c042cd85e109da0022076c00101da064c4b582e901022532076c2c1000203b414d86e502760072076c6eb000200b406e80810c3e253423c82e7206e273a06bc2c1053a0a8c13b819313420b4c4b540c788f20c6437582c100020a0c17082df22e2434c4a6896b1b3a27c41f7901b09de13ac2bb826704fe016434280ed01460ae41db8fa8818303e454440ab9bb239aa02cc0c1072e28d45198a19125a235406b8669212a223c5ba8af900b227c40ab835d18220f4410584e30ee61b4202cca330182035c84a8895191a223c5998b750cd228d41cb8a19125a235405589df096201644c3810110163e1c5fd849080b328cc06b86690182425444a8c8d146a02ac4ef8a1917fe223c44b8b7316ea03c45198669141a202c2ff8bfb07a60f5c838894d00b205dc49688f1069e09e456a82a105820bfc039896b037a031c0a88f1281e328cc06b86690182425444a8c8d146a02ac4ef859d14322ffc11584b1111e2ccc50684d3112e1d7c5b9888d14b22dd41cb88f113fe202c2ff83d30a9215945c387130b9604d42428593020502ae51980d7018242544478a0d112e2dcc4468a5916ea28d405580f10cd2283440585ff07a63a344a6813582ee27fc4dc834f04f22b5415082c105fe0bac039896b1342162c04d8bf881e326e44238a2e8157030406b9095112e1d7c4468bb5112a223c50c8a330cd22ccc4c3810116ea28d4608818712d602ac07889fe82030d2c2b7871281e324b43348c11031206e4646839711e217fc078845f0cd60fcc0808593079608ac83b40f18372105c26e8c8d072e24b446a88f10eda124440183e71e72164c69c8e011451035e51080d7145e03c40ce85f70269067651a88cb15f2035c5178157144217dc33381cf07a606720e7c4e113e1071657c8dd881e3035c38680d7145e07141e98a35144217dc3338a0d003a03c477b89f081e305dc06b8a2f143228cc51a89df0dda283451080c1038a0c6444a85d109620f4c21285f70cce0fc40e78177003225ac7268191130e00e479080f1137242dc4d041cf818228d44a681cf130e26e479092231341073e2fb830104f60e3c1ad8e5c838b28842fb8667033b0f0c50640d7941a288409d80d7145e065e2fb83c28277004451741018dda22c435f40d78e76030451a8a331432035c506815707e20fbc4ef86ed112a32342ce8101025b17dc51741018d2228bc3768895191a2ffc12488970ebe134c2b28011003a197c7778211047a00e479280f11606163c55f81471eb226e206bc3d3146a449c5198a35018223144528a2f0bee286450680110e260cf44dc888107e20fbc14091fd13be33841ba8b870b3a3dfc2c786910915030651a810113be0304510812d01ae0fbc84c40d781ae2882096ca2107a6035e5068a2f01ba17dc0088616818328cc08089df0276273c51a8a190dda223c44a889711322be45998c8d16e61d7c3ae89b9141a065c06b8c111e3a1c4c5178177130e0cf41a38279018227c48ba84e2818309e41e9892d11aa23c4746829b129a0a841608155186a01cc2e5858f090a030422f9035025a00dc47f920481af0f4c4e786ed11321d7444b875f16e622345da8895191a223c5ba89df143224b446a88f10aca055c2b4856f0ada06744c391710686035c730876d064e1d943c28073003e13ec28d807f13fe05545d08cd1075236ec47f419d89a615b42b785690aca0f4c4ef892d11aa3a344a68dfb09f20b9c0aa89ff00e62af4063876d0eca200c00f83e7101e16f479c4197976628d20b6c56509f504ee0808a33145e19a451085f70cce277c51a813b13e2055c50680dd1b36185a09dc669144204d63338e1701ba2832080c9cf146a28cc0808a21026a199c51785f702da261c09d85f70ce219bc50c86ed112e1d7c44a85d1167e323425889cf125a23544788177032606544b582e504aa0fe415a81c1045e2534506819702ae2e1c2e584350252123434c4197811e406c7548f8507a60f044ff416d946a1bb44478b7d05b60d0c686813b803a283209ac101144228d44e78a0d026a261c8b88343163228bc0bb85f70022007209ac101144228d451986ed112a323420b84ff137209e40c98135010231ea09ac101144228d450c8a330dda2254646841709fe064c50680dd17fe092444b875f111a29644e7892d11aa23c4012894d03ce07b40aa83cd033e) (ReplayFast.packedGroup 6 0x1cc6418a2f1372283401a922313420d4c019839700b2004435788f1125a2884009801d130e09e42a9920b018208f480e84bd075e0a7200ec6ed111e2dd433b86010e1a3c82008c009146a2354478892d0cce00442008a2101fe3044641835d07ca082c1a681810051005e4248a0c8013029c00b801d006228cc273806d144219a40048241139e013481789a105860a0c29c8a0d1c523ba403983d306be06da026c017003a002429c8b65130d00760538009003a1332018c0090a5e238c00b401d806228840638017001215dc026801d09cd01360c883788063002477485770a5e17ec2d64009814e139c01880170012288431a80690bee186430b819107e2135401c808709ea00145064009941a01345198669145201744ff80a70062286400484d309e213d41e985ff10c22dcc40a8c8b13be020c00b80a7205e2684018863f09ea01cc4ff8a19129a147c4e7830d0e090176053804d0062005c28284d10c6a18fc5068009037613c2026c0a7145e28344dc8031002e3c24026826312990136004855d0062134c27a89a1002e00c478489cf059a01cc0048a1903c2261c0308855068615840db8b7d167a1fbc02e846c8063029c2998537004a005c018830d009a1cd413682650a22090c198404d80620e5c05384dd085a14cc4ef8a29080a14dc012894d1432005c0dc88d5125a28cc27384b10132268402689870f1228843348a0d001203242c78551187a20cc41b856d0ade2dd4646849116b50326269855b04f611540d840998132029a018c0a70a6e00c44c3804d0133139c50680090aba26e2018ca19014e14dc4a689cf02aa28a429989df09ba10b400b8a0d0012134c01884e70e8202644d081251372213c28690330b1e108204cc4d304ee0e6c374808907ee3aa2018c0a70a6628340048017013209dc0188a2f0aba022423e8ea921820fd204cc0170c76029c2998537004a0c1c2ed8a0d09a6002428e84e7137240cc2a58c5116c50136514894d1342137428e853301fa10b44ef821710961fb43e5878d101a01340648f3f139d013620289a1129a0b1c50c8283002e06e446a88f1125a05dc02689cf02aa147c5f48bdf1b6a0a2404c83a906d20dac01e8a470f8e1d2c12c84ad03aa0aa2026c405129a0b1c50c8017009a28cc06684b1083a0f4c146833d1372283400484d31d52018406bc2810a1503264d080a709ba14cc21689df09fa28a44a682c7002e0c3420b84050a86085c3e5880d051e0a2c19e80cd0e6a09b428880c9078903360398a19146612c420e83d3141a002475440c9848a0cc200ec5f7003902b63988f970e6202b47519114815b1c7c38e837f087902ae38f83370d4a0282029c6e30b090136784863b061a09b429b8533117500a6376888f15f202ac6414009800a0004014804d00a614dc2698a33144219a40048cb30bfe0f4c24940098002001451080291466005c026805308fe261c29b86690aee286480d820109a6139c00485650466213c44088a51e3a26e44e781f704ce02b44ff87bb13be300434885df092502b64e78a29143228cc00b81b90aca23c427e80ad13be12c406640ad8c7e0084072804904e5014e000802914660014510804d0cd215dc50c901b040215f400b8009134206e42b288f1046625345148053072e0c3405689ff0192277c2998cd6819b171435c86bf0b261a541e59076819312c45e084050d2a1a4c61e859306da1f0c12b8bff110220d45f040ad8002005c1198565000a0024014804d203615f42bb8053061a147414a8dd50a4216a42084053944228cc4a68a1909ba268400b89cf0e82014c21689ff0a0a03342908e2b0351014e0aa82cd0cd2080400b88f1013626e428689871e3a032473784bf114a229c03a84ab095e0dac65987db191a0032014c04d000215dc50c80091342005c01485331e12273c02982c106220c1c4a6898702aa02b44ff89b90002406c14080d706ce334c1ca84bf012a139c0b48aae81af406c0d18e5300ce2aba056c0290a66000400b8009203615dc0298311060e3c244e789870686286427e80ad0131014e00080170a6618ec3824029800200242bb8017000a014c4ff8a19203626840eb89cf00520b041888307129a261c04d8155097e02b64dc8367234500a6000801704d218ec1ef802503da26e410e9231145d0026000801705f6002431d804d20361654817894d004a056c2ed898680130004004827d137100260008a33000a288400b8029009a19a42bb8a190c7e15f426784e709a6406c26e8a2913be15941fa800909ee07342168413080a2f6c61e86910b1e038c44981f701f6044409c80708013000400b82fb09ce01342bb857d09da00241304029809a000400b84e705f615f42bb87010e82002691189b8800b000400280290012005c12384e70bee004430b84eb009900c6213804c8013000451a8005001215940188059137228bc13e85cd0d9a3dfc1c280f90daa153411c8fed014227c4614807300e100c600089b900020014517827d0af6449445f81f70aaa115c087833a800b0014014c00101ba035c00b4005800204b4002802900620134273901b0022064400e4031800201648928191018e0072014c001002e016489280c7145e007410e9231137100160008009005228d40028987074a449480d8a1913e2031c30b83d31ef500160008029000a))) (q (ReplayFast.packedGroup 6 0x1ac4ae825504be3ebc5008a070bee009c4f184b1061201bc37b8a0500ca00bc86f861d034a05dc76280850cbe02bc4c981a7059605bc04940af84be07a475c818303f5024e0d382cb01cd02163938a0904aa097c50086910e2e3aec48d888113261ee4057402f872e00fc0048727008e25e420b806b1412257412f8a01140e019450285f72292197434887170d4a3dfc00a802f132501be01f80090e4e2824023897904be3ebc5008a070bee278c3ee89f3010a185c1e984e110564574502406b8326166c0ef802501b609ec63d4047807e00243938a0904be28041cb84e7019e17dc10d89e302e2011c0dc8635062201bc04987ab044a31a413e806b0571011e273828312ba08ac11a804713a908d64ae822b0012097c500821b13c6139c2fb80cf0506105c1908c69132601943d5422b85ae00fc0048727141209541cb825f1402086c4f181711f5e0d0c31986f70df22754258822b028e3f04039882c845738142e5421b89ce0d8c06741e98a56091c2a341df832618d418381e903da08d47948c03201900fe004803f09cd063e0678ce3093a1c7208acc7d13e5043663989e2810f0e1c83384310282345201fc25f140200fc4e085f7140a024c04386ab08ca3e744ae89f3021a063c223871b0d221a6c0a08a091682345412a832909e618cc4ea410d81aa2ef40864087812617dc4c981df010e3e6c3538115019d077e12f81df0e3a1c84352821b0716033a0efc093140a27cc12f8a01007e27042fb858f031e1a4434d8a0903be275420284b109e6294412a8253109620346b8850883bf27cc500803f13820efc6cc89e3087e24fa0c7c71f0852197201fccff12ba283412f803f13aa28140c784e70bee019417a89f3080a02ac4c981a703be40fc32e84990149077e2c78691054d02ae17a8f9704be0df4055418f896e283201fca0d077e366401f8633127e27cc28a83ad12f2264c4f1825f1f5e29fc2c7874f019d04367ce871d04561c8204fc1df172101be4ae8367141a033c503837707160e241c385f713823dfc4c986a5013e1c640658a0b04be18d4720806f0cbe3934195897914da1eac4f140cb941a033c50389c10d5e3dfc04f89930dd60b3c3a186ef0b76264c1678a0d0902223c4468af914b20ab404a8a05031e146406589e313aa241c08683fb20b904364468a59055628140d588990eba3f5444a8a97118e01740d680c91032113c08683d50ef906b644c875d121e1acc74d418f93260b3c15581ad055a231c4f9818f013a101c120409f8d4a264c2fb88c70a7e1c744f9858f093219740498a0514160b3c377888d14b22ed4155809f0a0109060ce8c8e82af0b3c520888f112a223444c8b75152e29643ae82ad0556055c04e81ad142a040c05e87a310f61a5c3348c0f1faa243c0e68fd6847f26ac8ca833d04b901160248045014908f607f87b1035d08ae51b822a847711e47158520847332ec03991f502c108ce540836719520022117c5370612070a115cd1d0725088e26a84f883fb13446fc4037806e07f210fc38722322e4a0e1c4d50385086e0528f7f22421c8210ac08f060a064c2ac40f989aa3dca046c0f91ca60cd404683648423000400442038d2a24f2100cc410276188a0f9ca05172227520f7c34104e907ae07e80c883c308cc2484069846601a421a41d580d208cc22141cf80d208cc26441cd846601a41c841bd846601a410f41bb846601a46d441b7846601a434c41b184663a1a0d1c23320b1027e119809e834301a41198a60833b01a41198752832f08cc03485d2831f08cc7e9418984660e020bec2330e8d05d6034823311fd05a60348bd682bf01a41198bc482b708cc1a6415780d208cc62a400d846601a4006413d80d208cc789413b8466292209ac06904663212096c0691b99045e03482331b4104460348d38821f01a43a4410d80d21d12081c0690466291a07fc06904661de207ec23300d20db205ec069046602f2079c06904661dba01ec069046600f2078c2330ea10396119877081c708cc3b640d784661d2a064c2330ed1031e03482331a3d030609e8446814f029c00880c10602031c06440cd819e0c041a7827901020a72064c0011f5e278c6148073009f033c1a7804e818f0c040b38731019e0d3c2a040c180020c0429a808f22ae09ec14f80c1206e0fac27b84fb0dc600b423787b5140d030613d90a8814f029c16989a1014e0b4c11140a7811611cc045895c813316643de40878e3e1c7485c804a80db0d3c13c874f1fc6012a034c8f10002239a02ec623140901362b88d42806b08cc0038e09003d003e1198007001e298a019c2c3097d00c60778038805713540478d5f031e4122014c279123606d4024823b0341007617883aa802f05dc405401384ee3daa008c9b9145e283400880130066439c9199124802728342bd80f306a63fd406b4011802e27c45068a2f13720e5c0048a3511e224b450c805902ae1abc0088029006228843768c83111e004c57c802b09c601cc01a827d04f2268400e8986806b002402c8a0d0066439c7fa858d098600d480e837501f2410436a40358db61b5c1dd83b5235d00ce22a9027246200e2018c0050d9a17348738f7f050211541ba922080530e5c5178a0d002e27c450c800900b2055c0088a3519060f4c0cb801702ae27c40048a3514321bb44478af909c6) (q (ReplayFast.packedGroup 6 0x11a46da85c910a62fa40628593001d00a65028993058e0064501802706c2275401280b7003a18ec0eb8d79138215b42b789f303c6055410b803310b2212c3f6878d06d20dac55e8db5001e0312013c029004a009c4bc8307008e00742b280191406281401789f3080a00fc86b84d502ee13e41e9860310b2218455c8bb5102a189c20e819f0b7a318c562403f804e02244bc402f822602c40b04029804e25e4089801d0aca00a40ee89f280530064501802712f20c1c0238a051326009400e88c70ada15bc506872b01a627045048155024a12c4334884f110236d45ff8ae902e9009e5028025004e27cc00e80191406148c50480090e5627042b6856f0cd200a417d804717b6033c3488eb9070e1c940cf858f18e100a61a182d902aa27cc05b88c71326078c019836906d600a43f888810752094c0ba81110d2638b2014ccb30f2220d473080c51856003a013c01d0aca3d5465d83d300e600fc00c8a030cd217fc00488630e561f544e082d91d9d007600e8025804e280200eca05003a278c017836113aa010c2dd802513820c34595802913e5009600e89e3005e14f449f836113aa01945028043141200944bc801905b20aa40aa884f0f2201bc03589f280df0d8428e81a9047608e2035c5bb0051019600e89e3005e0d844ea8043141214f449f8d790dfe1c044f9852f061a0bec50089c113260aa442781251409010e00e89e3005e14f449f863b03ae3da46bc86ff1382264c4f9852f141a28040c7858f185d00be0178727001100be5028a090032280c334802512f200744f186eb118e002412f872b140227041a18f1d114a229c45488ab166632cc3bb8869191a1d7c3ae8e6116b617fc101818107a600bc4ea8c73008e010c81782c1127e264c7678ba100ea06f41b58315020500be50480191406002412f8a01118e0aa4017893f1b6227cc2688492808f1bac4ea8c7319ad00be334819717f62ce40a6815301ae073a012c01d13c6006450183070226275401780250a1e13442728b3114122804004872b1382011c154893f016641c404791a103b611e42c4811f0545011e427884d19662ccc5ad8eb7135605dc19e8710804b00bc291802713e62824502801d13c6044c4ea8a01096200bc18380191406231c20280090e5627043348c3d1782164c5038691039e00943828047127e02cc04781db18f60a8c83f84d504f2105410940478cd20554238819704a62dd45998bfb1d6e0d1c06b40258032280c017801d13c6044c4ea80090cd21cac4e08307118e14dc37b893f004a0554238819704922dd47c581ec805f00744f1811313aa0c1c5958703198e27cc502852f005300645018a01141200242028669187a30645ed401d8032280c00e893f004e28040178d0113aa011c4bc8cc718a628140148a08808f01944e080090032280c00e893f005e34044ea83e300d627cc2708825176a033c023874e80d701944e0800905ea139a032c01d127e00bc68089d50032280c032852b0c8e22dc50440658686002400c8a03003a24fc0178d0113aa0f8c4f984e1104a20a45da88a51d6e28240c780478b1e07ca017c02f007f148c504402f804e280400e893f0032280c3348bc913f62752014c82713e5009e12f8008803b00744bc83070032280c01389d50c7e2d9429c8527140227cc5068c6d01a627045048a05005210fc6168993109e033c1c3883514f62d02014c66902aa231c2c98029109e220445285cb04063adc7328347022100a62c885930cd202dc4638cb3105220d443485ff0c02479c27183dd02ee01cc03b90d70312264c21b817f03a204ea013c01d12f2009c50480d31419009e00c88b71405007603c80191406009c4ea8d930052270441488a50032280c00e83430c763adc50440298032280c03c802713aa364c4158a8703ae328450440278c7e01e4271801d905e20a43ea88a5003a075c4e08343001239442068992803b00645018a090cd23c7400489c1061a31b200cc03f003227043958a0c803300fc375800904be1c9c0238979003227543198495003a008c0138c7307de0382013c03f00121c9c00e804712f200644ea8495004618cc12f80270df600bc1e980ed005100be463803f0012097c50087271412011c4bc801913aa125449f801d12ba3ebc4f1802705e2264c27082e304aa05544178af90eba21346b2814f0292214c2e58345022100a64458617089a00a456f868a8053185c22684490cfe378a013c00904be011c4bc801913aa278c7d7863301da139c0138af901b21384067807307a609e430b829d06ae397a013c01913aa18cc62589f30012097c500804712f2125449f803f1f5e00744ae82e30e4e282412a8155118e1fbc4268d65029e27dc2e58f2f067a0d141b38111019e214c0148992803b011c4bc801913aa18cc004803f0e4e0e5c5b2819303be10ec076861a8033011c4bc8417004e08bc0128019084e1e2200cc03f00121c9c5048a0504be28040238979004e08bc49f895d003a1be400c89930c16341200cc2e30032095419681a713e6071c2688098803b011c4bc8027045e24fc4ae803f00121c9c5048a0504be280400e8993065a27cc2c380ce803b00740bb84d501321d52013c417008e25e401f80090e4e282412f8a01072e3ebc035895d004e24fc1048a04804f00fc004872714120e5c0238979082e) (ReplayFast.packedGroup 6 0x13842718c110e260f74083817b030a068200cc00f141619a4376888f16662be4066804d09ba006400384e118220f7409e4019801e282c33486ed111e2be44ae8019067a0d0c4bc82ed0e1e138c6558c10803325740078a0b0dda223c59989ab112a2a5c26e835d0e2618045008a0d015e25e416d80188157003c50580b3111e2be459980cd0cd22dd4026888d14b2225464684dd059e03140558e65068a02f2055c2cf01560032066c57302163ada062c88d176a225464688d7090a333c72740c1801e282c16784dd03260a7c14d8073067a30a405ec06d140902be13c838705da19ec15b843d033e2ff405740b3801e03aa057ca2900022812055c09d055a04bc612409f807a41d204cc1110b95024e10781be810f11cc4ae4085918e278c2b880d680db1c2c0078a0b0dde223c4d58895191a080c44c875d111a2ed454b8b7513c615cc2b888c71b82281c01f805501ae23ec12986930d7e0ea407e819d0f3220740ac84b3184e32844f98a0309b2388202ac1cf02061ae4241805c807f22643ae888d14b20dac02a83a28033278c3858a0d13563ebc03c80e9001e282c3788895191a2df403684a300321cc44e084df15362dd42ff8a05001e282c37888990eba225454b8c8d13c615cc2b88dc1118e080c0428693012608145ef8087007d024e463800f1416278c2b885730de222546468a97010a1a4c50188990eba223452c85d102ee257406b80e30ec6202408187a9003606340018ed90c4e021c12486b5084a2754205863700422f640f682f91325021e1d081270751021647d862501c605cc76340199f5e01e40748a0d140e1c2c2b280190d221a9c352843d1efe05745b586b880f32834503872d0d36006203bc00f1416278c03c8af905c22df4271806d8e1e0a32003c2e50dde095444c875d00ee0b9412a86ef11321d740058895191a001c3858c2080170d1c082400785ca1bbc44a8c8d0016095459f800711321d7403681270e1e0ea2005c66f0761001e003800b039101b611882e50dde22643ae8895167e323412a8dc1010a00f407980bd01fa1fa43ce8823019219c41a2880f075212cc0db836f02b2069c03640858d26281203dc2e50dde22643ae825500ef1c3c1d0407581ae058a037c159075101b61748d8880d7059c177834f06e20f1c39c814480cb1a9c025404f807a1f1a023c1911b5d00fe01f8158808702f4411403f81e61e72019c001071207e479a866108de1622017c62511f63f5a014c07b0341009e06b815e8047069c502401d801e282c4f18faf0dda223c2b3804e803312e4506400f941a008c0078979004e033a007c4e7141a008c757872b003a2824007895d0032280c50280ab026a264a011ca0d003a097c5048a01001e257400c89c104aa033c017893f00461ffc3fd8e1512f20cf41b38279066a0ccc8f4913a8047033c00e8a090032280c3348a0d04be003c4ae87f10fde32cc4148e4b166618044bc817704f2008c4f18faf0e2645dc2714023803a2824007895d13820954506825f1402006450186690fe632345ff89d5101e12943f88cb30bfe0f4c72589790fde2ccc41a802f0046033c3758c730052111438983fb0aca16f42808f5513e500be01787f1001e25744e0801d141200645018669141a097c0178881101e280412a80330b861c3c1d482cb05ae264c30a8978805f00bc067801d141200645018669001e25746598e4b0c0225e40bb8279061228fa017ca0d04be3ebc0198829005d00ce06789c1003a282400c8a030cd2283412f8a01001e257446388a51e3a1c4c4bc833d04f20c2414d8a0523d205a47228992805f283412f8faf019e00745048019140619a4007895d1966392c300897902ee09e4184829f00e60c2a014c279067a18040bb8c5c804f0c0c395825f164a1d3c03680c108f50076273800f12ba00744bc802513820b5c00c8a03030e2834393869b0e3e033c1c389931e7e1f2c5028a59046500965068a0717d6033a00ec01d004a033449f4025941a007428a863913aa281412f800f12ba02dc01289f302d60cb44c94025941a007439382bc803b2704067801d0c7227545028a0d0e4e003c4ae8cc5031e163c0258087022a264a00eca05141a1c9c12f8a01001e257437581d307361bfc49f8993019e063c235858f13e6045421f810c801f003c00e84d71f5d003e0128009001e24fc103863b141200645018a050622011c00e85650cd2009c5ed8c0113e6220442e8f54804f003c49f82070c76282400c8a030a7a19a400e856f0ada1cac4e08311008e12c450289fb0aca06e446386950d26009c0ee89f3080a00a42c980fd02ea1d845ff801b06b100a625884050b9223d4211814d00361d9407f40278032280c33488c7109e21446598835191a17fc5ff83d302ea3d548cb89f2801f0094013836113aa28140078307198e2cac50489f30962002401780290d22317c38e858f006627040aa809e80670ddc067402997b62822007ca05004e0d844ea8025001e0bec7b48b2b141227cc004802918be2f6c017c0190cd2280a014c387019d003e00c89791406009c1b089d5140a009400e85650372231c4c98029141212c40ee89f3042e003c42c887d0f961e34406846919160f4c0178073044500be1638f0f051e05442fe81e0801f05542588993058e02dc684821710b2212c3f6878d1cc2)))) (q (q (ReplayFast.packedGroup 6 0x3c50582c1001a005c00e89e300562704028895d05d20b4c49f8993011e14c40e18545110a004a028c0511412003400b801d13c600ac05389c080a3003400b801d13c600ac4e08051141900ae0078a0b05ca0b3c173895d132624fc13b802a80a31cb40078a0b00a2264c16a82d3127e257413d802a803b033c00b800d0582003c5058279003a016c5018193053e01cc57783d31c86281a02dc017001e282c02d893f05ce0b5403689c080b7003400b801d001e282c0358993059e022c02d89c080d7003400b801d001e282c3768895152e02bc506401980322a1c04b405b82ce0d3c4ea921f07c602ec504401d801e282c4ae82e905ca0b4c49f89c100d6264a00bc00d0582003c505801712ba0ba417289c1016a007200bc00f001a282c0618a03002e264c16789c119de26aa00bc00d0186280c0078a0b002e278c7d78a6500e6016a045c00f14160b3c16a89c1011624fa061c00f1416280400b89e31f5e003416086ed111a2ed406182cf05ce264c49f89ab04ee03543348a09141a0e1c73c82b30572163c53d89f281ab1bb44478af906ba304419e81770981030e500800f002e278c50586ed111e2be47d7800d0506270406a835d1822329410580c281ab00341608669141209b44d58a0d069e0ddc39783c4802f003c0068a0b002e264c16782d5016b270449f9157019d005e006800f141609dc05a8a090dda223c5ba80d5127e005c4d540d5801a08546af8f8b140502d60068277001e282c05a89d50582109c50186ed112a2a5c50280d513820b9c49f808f1cba357c26a821d02ee0c941e9907109f227cc80784050c4e04c450640d5801a03540998a0c81ab00348ab89aa802f0034160800f14160b9c00b89c0816b00344d58a0d016a003c5058a0901aa270411b808b05aa24fa06ac2790582003c50582cf05ce264c49f8387026e39e205aca0d135600340078a0b0d5e029c4e08743059e0b9c4c9893f026e0352053c9ab001a0b040078a0b002f33bc56a8017140500364bc800f14160b8449f82c913260b6c4e082c1001a3b9c4d5406d814e264a006ca07001e282c4f982e1127e0b244c982df12ba0b6c4e082c1135628341b8827d03662e541bd86ed012a3dfc4468ced20a1002e0078a0b059e231c3348097140a002c3778a87191a2a5c00181ab111e22342ff86011882189c5998a5902fe0aac1b581cf100200bc75b806d08d2003426e841907cd00be1a3839901ae117c35f400d8cd2003c5058097191a1ae4348880f12ba1afc0068a870c0205fc545802f12f2000c0bb8a97062a28341cb86af118e02cc4468a59135609e405a8993059e0abc155809502560e640c4806d0ade357c500851903c502d61768ee5070e19ec073871e812f003c20f8a0a801b003c505802f12f200342b284690ae215b454389e31402225426a8c0b009b45ec49f402f8cd20b6c0c08c0e801b003c505800d156a3ada006c669001e282c0068601181e2dd41ce80de801b19a400686bf11022db4059400d82f625740bb833d0cd2003c505839d07321bbc447888d16ea2964070916f1325002e0078a0b0cd229044478b75140a180444a8c8d152e0c542ff8e01111a296459982cf054a231c005880f0d7e094c00684691d6e3c7401a839912f2062c02682ad0f4a24fc04b80fc801b19a4520888f16ea180444a8e01152e323459982cf005e1c3c01f8055001a02d2017c6691d6e3c741a381a28017003c50586691482223c5ba8a050c0222546468a97062a17fc700888d14b22ccc16788c708be002c75b8e651e3a0d1c0d180d715020dac081400b8cd2003c5058a41111e2dd450285ff08be180444a8e0111321d7454b8c8d059e1c3c01f80550f461e9c006802f00da1ad426e83a90016170c2ba400d948222546468669152e0c544468a59111e2dd41678e61064e042400640e7887a1d0a070ca8b055501360bb800f135609e41cb833d009a278c0158c5a806b003c5058c1102ee00d41a1897913560d141a38a01001e282c19e88c70dda223c44a889716ea323454b8e0116e61d7c18a80db13c63ebc65083e5009a0f7406b893f0ec6040c173813d0c2100d60078a0b067a00d44bc86ed1016223c0bb820b15f2030c4d580db84f23172061c8c713c63ebc1f284e3020e056a01ac00f1416304450689c113560ddc0078a0b14021dcc4f18f8712ba0d241a588c7050a060414486ef111e225444b8c8d152e38045b980db0d7e2ffc22f811113aa00d406480e302461c3c3d08803047e0f9c1e7806701de01843138fe9035e24fc04b80c281b72dd47c38257039a1f1206cc66900e60a2414386ef111e2dd459985ff0e260f4c0b640d38c6e17dc1d340b784aa093c0078a0b16aa223452c8895152e231c50a86250c4605cc09d810f17b21eba03cc0791355029e5038121141901f62b882db16221bc42338ceb111d013605b8283001e282c46386ed111e2be476989d501b2029c4e08347009a082c078878700fa034a06cc00f14161bb44478af9067a05dc17782a300e6034e38784e2819b003c50580cd12f20a243878c28819b2704105800f14161bbc4478ed313aa2be415288c70506029c49f839f009a056a05ec00f14161bb44478af9009a19a446382d3017a15cc607800f14161bb44478b75118e05ec0c285ff07ba068205ec6ed111e2be40268b330cd2) (q (ReplayFast.packedGroup 6 0x1bc44478b751326281c1cb834f005600cc5018b5b005e05dc06d89e2806709e4591402f801a003c5058007140219a45ad80cd06b900ae0078a0b001a0084378888d176a264c0038a0109aa00ac05c84d913e500ae1a78279140a003c505800d00421bc444b875f112a2cfc4c980071402231c4f18faf185201cc150829d02ee0c0417f893f12ba0e7c0d381c115b2093412880bf0131008e0b2866101de1002010c451019d00667c2893e802f14fc38c804b03f200cc79a8af08027391477281f90095002e0a08092800f28340098007003224fc2928a0700161c9425d80a91ffd002e0118993002e27040078a0b00b6001c4d58a0d0016280c1b383890716032a00cc01912f2003c5058017138213a40104023801e282c00b89c1004200644bc82db0dde223c00984dd000e00ac03b893e803326ac00c80171382016c4c98a0704f2004c0058a0309b22c8a00cc01904ee003c50580171382257417286ef140e26ac44a8a970026001c5028a0d1dca1a4425d8bd11dfd0066502800f1416005c4e0805b000e003400c8a030016264c4d58a0d05da3b9475c8691247d006650385f7135609c4009c02f001e282c01080171382016c26e85bb118e0034378888f111a226457c8a590eba3a5c7ea803b132600644bc84cb00fa01dc8348013168500660078a0b0042016c006801713821bc401d8993135622643ae8895167e223c57c802f04f200644ae825500f635ac271833d00e60a840bb8023038100660078a0b0042016c0068017138227cc378803b132626ac13c888d14b20064501802f01820c14542893e80772834503805b005e003400b89c1001e282c01086f111321d747ea888f15f23a5c26e80070b76231c4d58ee50976048c01d897900fa01dc03a90688077281c003805b135609f40cd800f1416005c4e0800d0de222643ae8895152e00bc057895d036a010410f402f80b6008400b89c1005e280c00cc0190016264a017c5fb001e282c01089f3002e270402d800d0de222345da8047112a2a5c646888f15f216ec017803b049e08c411686bd0d763a643858b11140a2854314838307d22f942594047825604bc281402f805e016c00780170042282c4e089f3001a1bc444c875d111a2ed426e85bb118e1c2c2b880c5020603f40ce809f0f32309c2b98175010a0d14037402f80b6003c00b80211416270400686f1112a2a5c646888f1666231c5888a05008e199c3898055068a00ba023c05b001e005c4d58a0b138200844f9800d0de2223c5998b1107a6281c2fb804712f209e41b38a05111a2ed444a8b3f0c3a05dc0c9895d1d8a09540e081a71326027c7828f1a808f3c745488f02805713641c6402180b6005c4e089ab140e01444c9800b140600843738e208043005c4e089e3140e01444c9800b140617dc78889f3140a003c505804713aa005c4e0804d12f20d0c4f1802b0dde01444c9803f1e42223452c8895152e32342dd88c7004203dc0ce84a90d2602dc35e405193c600ac0078a0b008e27543778895152e26ac506800700a101364f1802b001e282c0268a030dde225454b805b008e27544f18a0d000e005c4e080cf0016264c028d0171dca27cc348848e809b278c015800f1416033c503807904f228243778895167e014472f858306ae024402682a080a317dc4f180530b02160c02840538bee09e44f18053009a187415083f101220142026c04713aa278c00b89c102ee064c4ae84d50eaa0132029cf6307e2187414c82228057005c4e0800f14160b6c015404793c62814023805300b701e4504405393262834029800f1416005c4e082cf0dde1a44503805b13e61a5434988990eba001c2dd872506ce017c04e809b01fa1e6400581ad140605642f7906912f1017e4468a59001e282c00b8aed1381016e003851908ee1c9409f806d1efd014e0078a0b002e270416786ef112a2a5c623895d002e27042968a070016034c501404780f2011c503800f1416280c5028a09002e27041528007001a19a404b8a87191a2a5c7008a0d062a26ac772869109763d5c5a38123151608f2023c9e3008e014c3408a0680a7014c4f14047808e014e7fc81ca808f0fbc29680171382003c505804712ba0b9403080630c3a1b94029805f00b63c2a031c52d002e27040078a0b02ee065426a89791bde2d540398b2f111d01861f78631140d011e31b804680b7020c044831c800f01e40038a0d087a005c4e08a0900d6016c03185d50b9e26ac13e8a07062607e40458ce714061b8c00c806109ea278a045c1f90bee339a031cacd1419001e0078a0b002e2704504808b13e6163c4638993059e001c4ea86f5112a223454b8a0500432ed41fe840514a2141c34981b0800f283421e806b00b626ac00386e30dce09bc5034007802e270450489930016280c506805b00d6001c2968dab0b9e1c7a003c993001e282c504801713820b3c506805b016626ac4468bb5111e2be404589f30b1e278c6138c8f184a24fc1fd80950a7612e42ec85dd0042257400380bd09c6280c50380730bee322403140218a76005c4e080ab0042280c31b844a805700ac4bc408b8b462832033c27d00ce0cea035ca0d00d601b61c489aa80d710f4506405b941a10f43538a0680a347cc24d40318286408200ec1f903ee03d47bf84530061005e50680ad140d004e078879c801b) (ReplayFast.packedGroup 6 0x163c2e28b9107e63ce45f98e6505e5006e00189c1000e2804006800f14161bc444b875f1e5e223452c8895152e1abc50280f7007a21e434b8a05118e0802009c00d001e282c378888d14b2223c57c800b12f2283450389ab0b663b94828899306ce0ab426c80950066145c501840f15062752005c00b000e006c7d78565000627041a1800d001e282c50086f1111e2df41468073112e1d7c4468bb5112a2a5c5028ad1002627cc243848d0b9205540fe893e80272814005800700363ebc2b2800313820d0c006800f14161bc44478b7d051a01cc4468bb5112a2a5c568805d13e6100c4ea851b0495002e00d870b000e28042b6856f001e282c006800313821bc444a8c8d141a281c463800b0d221a6c25d8a09024605d435d400b940e003c505800d0006270437888990eba22345da8343050628344d5801f004e002c1d49069045203f401f812b1326140c77289f30096004c00e8313044203bc1b2400b918e001c500801b0ada15bc00f800b01c61e142b4800313820d0c006800f14161bc44478b7d004a0a32005c00700363ebc2b2800313820d0c006800f14162804378888f16fa0a3403988990eba22345da8b19179a2f7c501815501f224fc0fe800a804f001c500801b0ada15bc2b4800313820d0c006800f14161bc44478b7d051a22643ae8b19118e1e040648bdf004b055403f401f800e280400d856d0ade003c505800d0006270437888990eba223452c8343163228344d588c70b1e16fc77283a920d22f7c4c98cfb06d607aa00dc00f141600340038a010006270437888970ebe223452c8895152e223c599834316320a0c50689ab118e3c74333820d004a007400f89d5004e006c2c78ee5132600fc50280f701e600f442288790b2e2ce434b866f00d1006e0128283000627040078a0b000e280400686f1111e2ccc78e8667003a007c4ea802706862c6410688970ebe22345da8a59141a26ac46381d5140a006c07b8ee51325009e0078a0b001a001c50086f1112e1d7c50689ab0902129c7bf85c5151a16444f94025800627041a1800d001e282c0038a0116321bc44478b331e3a083444c875d112e1d7c44a8a9716fa283450388c70d221a6c25d8a051412048c334866f1dae01743128ed9091203f407987a501921f9c0c681ef034e0dba00fc00313820d0c006800f1416001c5008b190de2223c5998f1d041a199c5be828d11321d744468a5915f20a0c50689ab118e007400f8367070e0e2c83481ef07422e844c98d4d029a33ec7a384811db2045c07e8d5c803f0a0c00189c1001e282c003800d0de2223c5998f1d0cce00745068a07003e27cc02581f4803f281c00189c1001e282c0038a01001a1bc44478b331e3a105c1a18b19041a2df414688970ebe22345da801f141900862e285010906075200fc1f50e3e163c3a185c50a021abc231856a803b283450389ab000601240fc8389085e19840ff84588037105c2c7804b001707cc4f94003940a26ac506800314122fac5034003801e001c0068a0b004225e41cb8a010dde223c44a889715f232343af800b13c63ebc0e28003095e00ec2e285cb0d261a540948bf10259000e0078a0b000e280401089790016278c00d800d0dde223c57c8faf140e071444a8a97167e2234463800301ca25743e0801d09c613841448d9703e205e401483cf00ba2fd4017401d918e003c50580071402006c00686ef111e071406b88970ebe225454b8b7d1ef60d74145801f03760f3c02e401b869219c41ae4003801e282c0108979001a001c377888f1402002c4f18a070ee6280c2fb8a0d06ee3ebc57c84e109c62fc40dc81c5112e1d7c44a8a970ba232345be8397118e038c3b287a90036000c014818d079e0a2c140805d067a0cd41998691003a03bc72f865c8007038c40180d7000632b41f4817d1ff637940af8bfe803f1a4c0af400b804225e40078a0b001a001c377888f1666225c3af800b0372281c01280350d2a1a4c5b98895152e32341cb8a01004e0d24386870f0056280c00f84af0d7e172c2e282570252013a00fc1b9000e003450088c701c6035c0be876500aa2ffc00f89d50296034c29a893e805700340078a0b000e1bbc4478b750055009e0108979001e282c00680070dde223c59988970ebe002c0dc8025006a13744468bb5112a32345be8b75072e28044638ac7051601cc01387130aca15b40f084b10b7a275407c8a031cc217fc06c80e30a36200c90789f2804f1a4c0078a0b001a001c37788970ebe2804463866f0ce21c2c0134035801e001c0068a0b140204042b7834b0d620112012c00b0372281c0078a0b004225e400680070dde225c3af8895152e32344478b7d16660e5c50080250076010401a81010ade0d2c35b80458f2a2b1a020c349077900ee2578dec806b231c0be82270c4900960038a010d763794333866913aa280c2fb83728017281c01d819f12ba00944c9827d06e2002c05882be801709f41b88007141a00d415f800b037d00ee4ae8025001e282c00686ef112a2a5c5038625005f264c1b880070d222834772871f005e00d402581f900cd00d613e8183036a333410f402f86e21c7c772827d172a0afc1dc81b500260112012c00f14160034377888d14b20e5c0d382ab055e04ac0638ea0804300945048021019d00ae01a85fe8043003c505800d0042))) (q (ReplayFast.packedGroup 5 0x76442a84db0002261c4e78281044a004c01c811b00e202540a08f7f03f20cec1b384cb0fc222648714013801608940ec84db0002261c4e780070502394c10c821d06ce336c5c580dd145244ac043832703ca079c039831701a201c2004c4db0002261c4dc800f002a0034003833d05020024016801303ee394c039866106ce01c422b86ef012a04e44468f7f14b20c4c2fa8224802b0004008400d8002001c006801122e100360058001000e003c4dc834f06aa3d8c4e7845505ca0b9c16790e7010e25344d0912508ea028c0068058801f002c00089b90502003c22a84570caa1964325833b067242e442184c5067a3d8c7bf83850576136c03880730027000486e8006801f28c4005800113720a0400784a109b6439c2b291252036418419d833503f23fb451a80a100e201cc00889f116c2273c614808105ce2532007c1f71ca60ce412282210cc61b8c0188562801b002c50684db137209f406e843300e21cfc08e84010dad002e10880028013047c1b24007801228d2001ca051356002c4bc8279141a281c006800f1416001c50080031382231c00b80130d221a6c25d8a090e860e2c3778721111e225444688971132163c032876b1666323454b8bb50ebe1d744f9833d0e2623ec76b80208027005c50289ab001625e413c8a0d140e00340078a0b000e280400189c10026048c546838b13e607d438f86f10b1e1dac3a1888d112e30d47b186af14b22ed43af893f08ba2e4428085c5002a10244c984b501ee010a00bc9ab001625e450380070aca3ebc38580b309aa223c0198b75011224bc5014013940a28344d5800d001e282c0038a0100062704463801314121d0c377853f0e3e1c744468897113227cc1b383870b1e29643af875d1e5e171c2e28fd51326054c07b8110802726ac0058979141a281c00189c1000e28040078a0b0026278c00d8d4d07121c942c780a5186a005c00c401b9356002c4bc8a07011213546448033141a012400d858f009627cc00189c1000e28040078a0b186a24fc05988970ebe22345da84d5001625e44d582790b8e051c0f98535239e324408c8037033210aa00dc481001e282c00189c1140a002c4bc8a07135600cc50180b3111a296413c8a0d001a231c772905113260d9c1568157012a27cc28b8071092e0c8c19780228027006c0098f7e8037000c4e08007140200340078a0b0de2225c3af888f16662be461489ab001625e413c8a0d140e231c1c4808b0e4a280c2c78e651a8a37f461a805701c5004e0078a0b000e280400189c1001a1bc44478af909c2225c3af888d176a2ccc61486af140a28344d58481002627cc00d89931dca) (q (ReplayFast.packedGroup 2 0x159419a83db000e001402c89f1139e288435786ed1906223c44b83e307ca2be4599875f09c639940398071027e3dfc2408457063e2fca004c00b001e00044dc801500120d547b1845521ce00b489284750e7e0ecc02c4009800226e400a81ff001a0a04004885503b2004c1898f7f0286050404640138016) (ReplayFast.packedGroup 1 0x2738003000226e407d80010022002c00089b90502002419c81f709b6142c8928a672036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h52 h58 h59 h61 h62 h64 h73 h81 h115 h122 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u9 := (R u73 Z368 73)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1057,(R Z4132 u45 45),Z1057,Z1057⟩,Z1751,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u73 Z450 73),Z3828,(R u73 Z450 73),(R u73 Z450 73)⟩,(R u121 (R u73 Z1261 73) 121),Z1958,Z2786⟩,⟨⟨(R u6 Z644 6),(R Z3987 u29 29),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1413,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z854,(R Z4058 u53 53),Z854,Z854⟩,Z1570,Z2366,Z3412⟩⟩,⟨⟨⟨Z187,Z3691,Z187,Z187⟩,⟨(R u70 Z1103 70),(R Z4152 u63 63),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1823 u44 44) u52 52),Z2613⟩,⟨⟨(R u73 Z501 73),Z3874,(R u73 Z501 73),(R u73 Z501 73)⟩,(R Z1320 u122 122),(R u71 Z2004 71),Z2840⟩,⟨⟨Z682,(R Z4004 u115 115),Z682,Z682⟩,Z1456,Z2254,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z899,(R Z4076 u63 63),Z899,Z899⟩,(R Z1609 u64 64),Z2413,Z3479⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3750,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),Z1845,(R Z2694 u115 115)⟩,⟨⟨(R Z550 u44 44),Z3915,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1375,Z2048,Z2886⟩,⟨⟨(R u71 Z730 71),Z4024,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1493,Z2270,(R Z3314 u126 126)⟩,⟨⟨(R Z973 u52 52),(R Z4093 u45 45),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1633,Z2444,Z3524⟩⟩,⟨⟨⟨(R u73 (R u65 Z399 65) 73),Z3782,(R u73 (R u65 Z399 65) 73),(R u73 (R u65 Z399 65) 73)⟩,Z1194,(R u6 Z1920 6),(R Z2750 u125 125)⟩,⟨⟨Z574,Z3955,Z574,Z574⟩,Z1391,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2911⟩,⟨⟨Z777,Z4041,Z777,Z777⟩,(R Z1531 u126 126),(R Z2327 u125 125),Z3351⟩,⟨⟨Z997,Z4113,Z997,Z997⟩,Z1705,Z2473,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3644,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1073 6),(R Z4136 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2570⟩,⟨⟨(R u73 Z457 73),Z3832,(R u73 Z457 73),(R u73 Z457 73)⟩,Z1286,(R u7 Z1976 7),(R Z2801 u126 126)⟩,⟨⟨(R u6 Z651 6),Z3991,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,Z2201,(R Z3104 u122 122)⟩,⟨⟨Z863,(R Z4063 u29 29),Z863,Z863⟩,Z1575,(R Z2379 u126 126),Z3424⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3710,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1118 7),(R (R Z4157 u63 63) u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1827,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z507,Z3878,Z507,Z507⟩,Z1339,Z2017,(R Z2855 u115 115)⟩,⟨⟨(R u7 Z695 7),Z4008,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1462,Z2258,Z3296⟩,⟨⟨Z911,(R Z4080 u29 29),Z911,Z911⟩,(R Z1613 u64 64),Z2419,Z3491⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3757,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,Z1849,(R Z2698 u115 115)⟩,⟨⟨Z556,Z3923,Z556,Z556⟩,Z1379,Z2059,Z2895⟩,⟨⟨Z745,Z4028,Z745,Z745⟩,(R u62 Z1499 62),Z2274,Z3319⟩,⟨⟨(R Z977 u52 52),(R Z4097 u53 53),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1637,(R (R Z2460 u44 44) u64 64),Z3551⟩⟩,⟨⟨⟨(R u73 (R u65 Z408 65) 73),Z3787,(R u73 (R u65 Z408 65) 73),(R u73 (R u65 Z408 65) 73)⟩,Z1202,(R u6 Z1925 6),(R u62 Z2764 62)⟩,⟨⟨Z578,(R Z3967 u115 115),Z578,Z578⟩,Z1395,Z2144,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z786,Z4045,Z786,Z786⟩,Z1539,(R u62 Z2341 62),Z3372⟩,⟨⟨Z1001,(R Z4117 u115 115),Z1001,Z1001⟩,Z1716,Z2481,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3654,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1089 70),(R Z4141 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R (R Z1795 u67 67) u97 97) u115 115),Z2579⟩,⟨⟨Z466,Z3860,Z466,Z466⟩,(R Z1295 u58 58),(R u71 Z1991 71),Z2806⟩,⟨⟨(R u70 Z667 70),Z3995,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R Z2219 u123 123),(R u62 Z3178 62)⟩,⟨⟨Z884,Z4067,Z884,Z884⟩,Z1581,Z2387,Z3434⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3716,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1130 7),Z4162,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1833,Z2686⟩,⟨⟨(R u73 Z516 73),Z3899,(R u73 Z516 73),(R u73 Z516 73)⟩,(R Z1347 u59 59),Z2028,Z2862⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,Z2262,Z3300⟩,⟨⟨Z924,(R (R Z4084 u29 29) u115 115),Z924,Z924⟩,Z1620,Z2424,Z3501⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3761,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1176,Z1880,Z2733⟩,⟨⟨Z561,Z3931,Z561,Z561⟩,Z1383,(R u121 Z2093 121),Z2902⟩,⟨⟨Z752,Z4033,Z752,Z752⟩,Z1509,Z2306,Z3327⟩,⟨⟨Z986,Z4102,Z986,Z986⟩,(R (R Z1661 u41 41) u49 49),Z2465,Z3568⟩⟩,⟨⟨⟨(R u73 Z417 73),Z3817,(R u73 Z417 73),(R u73 Z417 73)⟩,Z1212,(R u70 Z1941 70),(R u62 Z2768 62)⟩,⟨⟨(R u73 Z613 73),(R Z3977 u63 63),(R u73 Z613 73),(R u73 Z613 73)⟩,Z1405,(R Z2164 u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z791,Z4050,Z791,Z791⟩,Z1561,(R u62 Z2346 62),Z3378⟩,⟨⟨(R (R (R Z1028 u5 5) u29 29) u53 53),(R Z4122 u63 63),(R (R (R Z1028 u5 5) u29 29) u53 53),(R (R (R Z1028 u5 5) u29 29) u53 53)⟩,Z1736,Z2485,Z3616⟩⟩⟩,⟨⟨⟨⟨Z161,Z3661,Z161,Z161⟩,⟨(R u70 Z1097 70),(R Z4146 u63 63),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1800,(R Z2589 u122 122)⟩,⟨⟨Z481,Z3864,Z481,Z481⟩,Z1312,(R u71 Z1999 71),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨(R u70 Z674 70),Z3999,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1425,Z2250,Z3247⟩,⟨⟨(R (R Z894 u66 66) u81 81),(R Z4071 u115 115),(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1589,Z2409,Z3469⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3722,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u71 Z1146 71),Z1839,Z2690⟩,⟨⟨Z528,Z3907,Z528,Z528⟩,(R Z1371 u123 123),Z2040,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4019,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),Z2266,Z3310⟩,⟨⟨Z951,(R (R Z4089 u29 29) u63 63),Z951,Z951⟩,Z1626,Z2433,Z3510⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3775,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1186,(R (R Z1900 u69 69) u97 97),Z2742⟩,⟨⟨Z566,Z3943,Z566,Z566⟩,Z1387,(R u121 (R u73 Z2106 73) 121),Z2907⟩,⟨⟨Z761,Z4037,Z761,Z761⟩,Z1518,Z2317,Z3335⟩,⟨⟨Z992,(R Z4107 u115 115),Z992,Z992⟩,Z1698,Z2469,Z3574⟩⟩,⟨⟨⟨Z437,Z3824,Z437,Z437⟩,(R u121 Z1249 121),(R u70 Z1949 70),Z2780⟩,⟨⟨Z622,Z3983,Z622,Z622⟩,Z1409,(R Z2168 u122 122),Z3096⟩,⟨⟨Z847,(R Z4054 u45 45),Z847,Z847⟩,Z1565,Z2357,Z3385⟩,⟨⟨Z1045,(R Z4127 u53 53),Z1045,Z1045⟩,(R (R Z1744 u66 66) u97 97),(R (R (R Z2537 u81 81) u97 97) u115 115),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1067 6),(R Z4133 u45 45),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1752,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u73 Z451 73),Z3829,(R u73 Z451 73),(R u73 Z451 73)⟩,Z1269,(R u7 Z1965 7),Z2791⟩,⟨⟨(R u6 Z647 6),(R Z3988 u29 29),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1414,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z856,Z4059,Z856,Z856⟩,Z1571,Z2368,Z3413⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3696,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1105,(R (R Z4153 u53 53) u115 115),Z1105,Z1105⟩,(R (R Z1824 u44 44) u52 52),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u73 Z503 73),Z3875,(R u73 Z503 73),(R u73 Z503 73)⟩,(R Z1321 u122 122),Z2005,Z2841⟩,⟨⟨Z686,(R Z4005 u53 53),Z686,Z686⟩,Z1457,Z2255,(R Z3261 u125 125)⟩,⟨⟨Z902,(R Z4077 u29 29),Z902,Z902⟩,(R Z1610 u64 64),Z2414,Z3483⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3752,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),Z1846,(R Z2695 u115 115)⟩,⟨⟨(R Z551 u44 44),Z3917,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1376,Z2049,Z2890⟩,⟨⟨(R u71 Z732 71),Z4025,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u62 Z1494 62),Z2271,(R Z3316 u126 126)⟩,⟨⟨(R Z974 u52 52),Z4094,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1634,Z2450,Z3545⟩⟩,⟨⟨⟨(R u73 (R u65 Z402 65) 73),Z3783,(R u73 (R u65 Z402 65) 73),(R u73 (R u65 Z402 65) 73)⟩,Z1196,(R u6 Z1921 6),(R Z2751 u125 125)⟩,⟨⟨Z575,Z3957,Z575,Z575⟩,Z1392,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z778,(R Z4042 u115 115),Z778,Z778⟩,(R Z1532 u126 126),(R Z2328 u125 125),Z3352⟩,⟨⟨Z998,(R Z4114 u45 45),Z998,Z998⟩,Z1707,Z2475,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3645,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1074 6),(R Z4137 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1768,Z2571⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,(R (R Z1291 u25 25) u58 58),(R u7 Z1977 7),(R Z2803 u126 126)⟩,⟨⟨(R u6 Z653 6),Z3992,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,Z2203,(R u62 (R u61 Z3166 61) 62)⟩,⟨⟨Z866,Z4064,Z866,Z866⟩,Z1576,(R Z2380 u126 126),Z3427⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3712,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1120 7),(R Z4158 u53 53),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1828,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z510,Z3879,Z510,Z510⟩,(R (R Z1344 u25 25) u59 59),Z2019,(R Z2857 u115 115)⟩,⟨⟨(R u7 Z703 7),Z4010,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,Z2259,Z3297⟩,⟨⟨Z913,(R (R Z4081 u29 29) u45 45),Z913,Z913⟩,Z1614,Z2420,Z3495⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3758,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1168,Z1850,Z2729⟩,⟨⟨Z557,Z3925,Z557,Z557⟩,Z1380,Z2060,Z2896⟩,⟨⟨Z746,Z4029,Z746,Z746⟩,(R u62 Z1500 62),Z2275,Z3320⟩,⟨⟨Z978,Z4098,Z978,Z978⟩,Z1638,(R (R Z2461 u44 44) u64 64),Z3563⟩⟩,⟨⟨⟨(R u73 (R u65 Z409 65) 73),Z3789,(R u73 (R u65 Z409 65) 73),(R u73 (R u65 Z409 65) 73)⟩,Z1204,(R u70 Z1935 70),Z2765⟩,⟨⟨Z579,(R Z3969 u53 53),Z579,Z579⟩,Z1402,Z2154,Z3052⟩,⟨⟨Z787,(R Z4047 u63 63),Z787,Z787⟩,Z1540,Z2342,Z3373⟩,⟨⟨Z1002,(R Z4118 u53 53),Z1002,Z1002⟩,Z1730,Z2482,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3656,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1091 70),(R Z4142 u53 53),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R (R Z1796 u67 67) u97 97) u115 115),Z2580⟩,⟨⟨(R Z473 u66 66),Z3861,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1300,(R u71 Z1993 71),Z2812⟩,⟨⟨(R u70 Z668 70),Z3996,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1422,(R Z2220 u123 123),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z886,(R Z4068 u45 45),Z886,Z886⟩,Z1584,Z2389,Z3436⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3718,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1139 71),(R Z4164 u63 63),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1835,Z2687⟩,⟨⟨Z519,Z3900,Z519,Z519⟩,Z1354,Z2033,Z2863⟩,⟨⟨(R u71 Z717 71),Z4016,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),Z2263,Z3307⟩,⟨⟨Z929,(R (R Z4085 u29 29) u53 53),Z929,Z929⟩,Z1621,Z2425,Z3506⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3762,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1178,Z1881,Z2736⟩,⟨⟨Z562,Z3933,Z562,Z562⟩,Z1384,(R u121 Z2096 121),Z2903⟩,⟨⟨Z755,(R Z4034 u29 29),Z755,Z755⟩,Z1510,Z2307,Z3328⟩,⟨⟨Z987,Z4103,Z987,Z987⟩,Z1693,Z2466,Z3569⟩⟩,⟨⟨⟨Z421,Z3818,Z421,Z421⟩,Z1213,(R u70 Z1944 70),(R u62 Z2770 62)⟩,⟨⟨Z616,Z3979,Z616,Z616⟩,Z1406,Z2165,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z795 1),Z4051,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1562,(R u62 Z2348 62),Z3380⟩,⟨⟨Z1032,(R Z4123 u45 45),Z1032,Z1032⟩,(R (R Z1741 u66 66) u97 97),Z2486,Z3617⟩⟩⟩,⟨⟨⟨⟨Z162,Z3670,Z162,Z162⟩,⟨(R u70 Z1099 70),(R Z4147 u115 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1803,(R Z2591 u122 122)⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,(R Z1317 u122 122),(R u71 Z2000 71),Z2834⟩,⟨⟨(R u70 Z676 70),Z4000,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1426,Z2251,Z3257⟩,⟨⟨(R (R Z895 u66 66) u81 81),(R Z4072 u53 53),(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1595,Z2410,Z3470⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3724,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1148 71),Z1840,Z2691⟩,⟨⟨Z532,Z3909,Z532,Z532⟩,(R Z1372 u123 123),Z2042,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4021,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),Z2267,(R Z3311 u126 126)⟩,⟨⟨Z954,Z4090,Z954,Z954⟩,Z1628,Z2435,Z3512⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3776,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1187,(R (R Z1901 u69 69) u97 97),Z2745⟩,⟨⟨Z568,Z3947,Z568,Z568⟩,Z1388,(R u121 (R u73 Z2109 73) 121),Z2908⟩,⟨⟨Z771,Z4038,Z771,Z771⟩,Z1519,(R Z2323 u125 125),Z3337⟩,⟨⟨Z993,(R Z4108 u53 53),Z993,Z993⟩,Z1699,Z2470,Z3575⟩⟩,⟨⟨⟨Z440,Z3825,Z440,Z440⟩,(R u121 (R u73 Z1252 73) 121),(R u70 Z1950 70),Z2782⟩,⟨⟨(R u73 Z625 73),Z3984,(R u73 Z625 73),(R u73 Z625 73)⟩,Z1410,(R Z2169 u122 122),Z3097⟩,⟨⟨Z849,Z4055,Z849,Z849⟩,Z1566,Z2359,Z3386⟩,⟨⟨(R (R Z1051 u69 69) u81 81),Z4128,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1746,Z2541,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3641,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,⟨(R u6 Z1069 6),(R (R Z4134 u45 45) u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1754,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u73 Z453 73),Z3830,(R u73 Z453 73),(R u73 Z453 73)⟩,Z1280,(R u7 Z1967 7),Z2792⟩,⟨⟨(R u6 Z648 6),Z3989,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z858,Z4060,Z858,Z858⟩,Z1572,(R Z2376 u126 126),Z3415⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3707,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1110,(R Z4154 u115 115),Z1110,Z1110⟩,(R (R Z1825 u44 44) u52 52),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u73 Z504 73),Z3876,(R u73 Z504 73),(R u73 Z504 73)⟩,Z1322,Z2011,Z2846⟩,⟨⟨(R u7 Z691 7),(R Z4006 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1459,Z2256,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z905,(R Z4078 u29 29),Z905,Z905⟩,(R Z1611 u64 64),Z2416,Z3488⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3754,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),Z1847,(R Z2696 u115 115)⟩,⟨⟨(R Z552 u44 44),Z3919,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1377,Z2051,Z2891⟩,⟨⟨Z735,(R Z4026 u115 115),Z735,Z735⟩,(R u62 Z1496 62),Z2272,Z3317⟩,⟨⟨(R Z975 u52 52),Z4095,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1635,(R (R Z2456 u44 44) u64 64),Z3546⟩⟩,⟨⟨⟨(R u73 (R u65 Z403 65) 73),Z3784,(R u73 (R u65 Z403 65) 73),(R u73 (R u65 Z403 65) 73)⟩,Z1198,(R u6 Z1923 6),(R Z2752 u125 125)⟩,⟨⟨Z576,Z3959,Z576,Z576⟩,Z1393,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z781,(R Z4043 u53 53),Z781,Z781⟩,(R Z1533 u126 126),Z2329,Z3353⟩,⟨⟨Z999,Z4115,Z999,Z999⟩,Z1710,Z2476,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3652,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1076 6),(R (R Z4139 u45 45) u63 63),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,Z2573⟩,⟨⟨Z460,Z3858,Z460,Z460⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1978 7),(R Z2804 u126 126)⟩,⟨⟨(R u70 Z661 70),Z3993,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,Z2214,(R u62 (R u61 Z3167 61) 62)⟩,⟨⟨Z868,Z4065,Z868,Z868⟩,Z1578,(R Z2381 u126 126),Z3432⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3713,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1127 7),(R Z4159 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1830,Z2684⟩,⟨⟨(R u73 Z512 73),Z3881,(R u73 Z512 73),(R u73 Z512 73)⟩,(R (R Z1345 u25 25) u59 59),Z2022,(R Z2858 u115 115)⟩,⟨⟨(R u7 Z704 7),(R Z4013 u63 63),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,Z2260,Z3298⟩,⟨⟨Z916,(R Z4082 u29 29),Z916,Z916⟩,Z1617,Z2421,Z3498⟩⟩,⟨⟨⟨Z315,Z3759,Z315,Z315⟩,Z1170,Z1851,Z2730⟩,⟨⟨Z558,(R Z3927 u115 115),Z558,Z558⟩,Z1381,Z2061,Z2897⟩,⟨⟨Z749,(R Z4031 u63 63),Z749,Z749⟩,(R Z1502 u29 29),Z2303,Z3321⟩,⟨⟨Z979,Z4099,Z979,Z979⟩,Z1639,Z2462,Z3564⟩⟩,⟨⟨⟨(R u73 (R u65 Z411 65) 73),Z3791,(R u73 (R u65 Z411 65) 73),(R u73 (R u65 Z411 65) 73)⟩,Z1207,(R u70 Z1938 70),Z2766⟩,⟨⟨Z610,Z3971,Z610,Z610⟩,Z1403,Z2156,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z789,Z4048,Z789,Z789⟩,(R (R Z1558 u29 29) u63 63),(R u62 Z2343 62),Z3375⟩,⟨⟨Z1003,Z4119,Z1003,Z1003⟩,Z1731,Z2483,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3658,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1093 70),Z4143,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R (R Z1798 u67 67) u97 97) u115 115),Z2583⟩,⟨⟨Z474,Z3862,Z474,Z474⟩,Z1306,(R u71 Z1994 71),Z2813⟩,⟨⟨(R u70 Z670 70),(R Z3997 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1423,(R Z2221 u123 123),Z3245⟩,⟨⟨Z889,Z4069,Z889,Z889⟩,Z1585,(R (R Z2406 u45 45) u63 63),Z3437⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3719,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1142 71),(R Z4166 u63 63),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1836,Z2688⟩,⟨⟨(R Z525 u67 67),Z3903,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1365,Z2034,Z2869⟩,⟨⟨(R u71 Z720 71),Z4017,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),Z2264,Z3308⟩,⟨⟨(R (R (R Z947 u67 67) u81 81) u115 115),(R Z4086 u29 29),(R (R (R Z947 u67 67) u81 81) u115 115),(R (R (R Z947 u67 67) u81 81) u115 115)⟩,Z1622,Z2427,Z3508⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3763,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1181,Z1886,Z2738⟩,⟨⟨Z563,(R Z3937 u63 63),Z563,Z563⟩,Z1385,(R u121 (R u73 Z2100 73) 121),Z2904⟩,⟨⟨Z758,Z4035,Z758,Z758⟩,Z1512,Z2311,Z3331⟩,⟨⟨Z989,(R Z4104 u45 45),Z989,Z989⟩,Z1695,Z2467,Z3570⟩⟩,⟨⟨⟨Z433,Z3820,Z433,Z433⟩,Z1214,(R u70 Z1946 70),(R u62 Z2771 62)⟩,⟨⟨(R u73 Z618 73),Z3980,(R u73 Z618 73),(R u73 Z618 73)⟩,Z1407,(R Z2166 u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4052,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1563,(R Z2351 u45 45),Z3382⟩,⟨⟨Z1034,Z4124,Z1034,Z1034⟩,(R (R Z1742 u66 66) u97 97),Z2487,Z3618⟩⟩⟩,⟨⟨⟨⟨Z163,Z3689,Z163,Z163⟩,⟨(R u70 Z1100 70),(R Z4148 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1820 u44 44) u52 52),(R Z2592 u122 122)⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,(R Z1318 u122 122),(R u71 Z2002 71),Z2835⟩,⟨⟨(R u70 Z677 70),Z4002,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1427,Z2252,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4073,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1598,Z2411,Z3472⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3743,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),Z1841,Z2692⟩,⟨⟨Z533,(R Z3911 u29 29),Z533,Z533⟩,(R Z1373 u123 123),Z2043,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2268,(R Z3312 u126 126)⟩,⟨⟨Z963,Z4091,Z963,Z963⟩,Z1629,Z2437,Z3514⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3778,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1190,Z1905,(R Z2747 u125 125)⟩,⟨⟨Z569,(R Z3951 u29 29),Z569,Z569⟩,Z1389,Z2117,Z2909⟩,⟨⟨Z772,(R Z4039 u45 45),Z772,Z772⟩,(R Z1529 u126 126),(R Z2325 u125 125),Z3339⟩,⟨⟨Z994,Z4109,Z994,Z994⟩,Z1701,Z2471,Z3577⟩⟩,⟨⟨⟨(R Z442 u9 9),Z3826,(R Z442 u9 9),(R Z442 u9 9)⟩,(R u121 Z1255 121),(R u70 Z1951 70),Z2783⟩,⟨⟨(R Z630 u69 69),Z3985,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1411,Z2170,Z3098⟩,⟨⟨Z850,Z4056,Z850,Z850⟩,Z1567,Z2360,Z3388⟩,⟨⟨(R (R Z1053 u69 69) u81 81),Z4129,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1748,Z2560,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3642,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1071 6),(R (R Z4135 u45 45) u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,Z2568⟩,⟨⟨(R u73 Z454 73),Z3831,(R u73 Z454 73),(R u73 Z454 73)⟩,Z1283,(R u7 Z1968 7),(R Z2800 u126 126)⟩,⟨⟨(R u6 Z650 6),Z3990,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,(R (R Z2195 u44 44) u59 59),(R Z3103 u123 123)⟩,⟨⟨Z860,(R Z4062 u63 63),Z860,Z860⟩,Z1573,(R Z2378 u126 126),Z3417⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3708,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u7 Z1116 7),(R Z4155 u115 115),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1826,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z506,Z3877,Z506,Z506⟩,Z1330,Z2016,Z2847⟩,⟨⟨(R u7 Z694 7),Z4007,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1460,Z2257,Z3295⟩,⟨⟨Z907,(R Z4079 u29 29),Z907,Z907⟩,(R Z1612 u64 64),Z2418,Z3489⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,Z1848,(R Z2697 u115 115)⟩,⟨⟨(R Z553 u44 44),(R Z3921 u45 45),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1378,Z2054,Z2892⟩,⟨⟨Z739,(R Z4027 u53 53),Z739,Z739⟩,(R u62 Z1497 62),Z2273,Z3318⟩,⟨⟨(R Z976 u52 52),(R Z4096 u115 115),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1636,(R (R Z2458 u44 44) u64 64),Z3550⟩⟩,⟨⟨⟨(R u73 (R u65 Z405 65) 73),Z3786,(R u73 (R u65 Z405 65) 73),(R u73 (R u65 Z405 65) 73)⟩,Z1200,(R u6 Z1924 6),Z2753⟩,⟨⟨Z577,(R Z3961 u45 45),Z577,Z577⟩,Z1394,(R (R Z2143 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z784,Z4044,Z784,Z784⟩,Z1534,Z2340,Z3359⟩,⟨⟨Z1000,Z4116,Z1000,Z1000⟩,Z1715,Z2477,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3653,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1086 70),Z4140,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1777,Z2577⟩,⟨⟨Z463,Z3859,Z463,Z463⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1988 71),(R Z2805 u126 126)⟩,⟨⟨(R u70 Z664 70),Z3994,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,(R Z2217 u123 123),(R u62 (R u61 Z3168 61) 62)⟩,⟨⟨Z882,Z4066,Z882,Z882⟩,Z1579,Z2382,Z3433⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3715,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1129 7),(R (R Z4161 u53 53) u63 63),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1831,Z2685⟩,⟨⟨(R u73 Z513 73),Z3895,(R u73 Z513 73),(R u73 Z513 73)⟩,(R (R Z1346 u25 25) u59 59),Z2025,Z2859⟩,⟨⟨(R u7 Z706 7),(R Z4014 u63 63),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2261,Z3299⟩,⟨⟨Z919,(R Z4083 u29 29),Z919,Z919⟩,Z1618,Z2422,Z3500⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3760,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1172,(R (R (R Z1876 u5 5) u45 45) u53 53),Z2732⟩,⟨⟨Z560,(R Z3929 u53 53),Z560,Z560⟩,Z1382,Z2063,Z2898⟩,⟨⟨Z751,Z4032,Z751,Z751⟩,Z1508,Z2304,Z3323⟩,⟨⟨Z981,(R Z4101 u63 63),Z981,Z981⟩,(R u1 Z1644 1),Z2464,Z3566⟩⟩,⟨⟨⟨(R u73 (R u65 Z412 65) 73),Z3792,(R u73 (R u65 Z412 65) 73),(R u73 (R u65 Z412 65) 73)⟩,Z1210,(R u70 Z1940 70),(R u62 Z2767 62)⟩,⟨⟨(R u73 Z612 73),Z3973,(R u73 Z612 73),(R u73 Z612 73)⟩,Z1404,Z2161,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z790,(R Z4049 u29 29),Z790,Z790⟩,(R (R Z1560 u29 29) u63 63),(R u62 Z2345 62),Z3376⟩,⟨⟨Z1004,Z4120,Z1004,Z1004⟩,Z1733,Z2484,Z3615⟩⟩⟩,⟨⟨⟨⟨Z141,Z3660,Z141,Z141⟩,⟨(R u70 Z1095 70),Z4144,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,(R Z2588 u122 122)⟩,⟨⟨Z480,Z3863,Z480,Z480⟩,Z1307,(R u71 Z1997 71),(R (R Z2830 u53 53) u63 63)⟩,⟨⟨(R u70 Z673 70),(R Z3998 u45 45),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1424,(R Z2222 u123 123),Z3246⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z4070,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1587,(R (R Z2408 u45 45) u63 63),Z3439⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3721,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),Z1837,Z2689⟩,⟨⟨Z527,Z3905,Z527,Z527⟩,(R Z1370 u123 123),Z2035,Z2875⟩,⟨⟨(R u71 Z721 71),(R Z4018 u29 29),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),Z2265,Z3309⟩,⟨⟨(R (R (R Z950 u67 67) u81 81) u115 115),(R Z4087 u29 29),(R (R (R Z950 u67 67) u81 81) u115 115),(R (R (R Z950 u67 67) u81 81) u115 115)⟩,Z1623,Z2430,Z3509⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3764,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1184,Z1892,Z2739⟩,⟨⟨Z564,Z3940,Z564,Z564⟩,Z1386,(R u121 Z2102 121),Z2906⟩,⟨⟨Z760,Z4036,Z760,Z760⟩,Z1513,Z2313,Z3333⟩,⟨⟨Z990,Z4105,Z990,Z990⟩,Z1696,Z2468,Z3572⟩⟩,⟨⟨⟨Z434,Z3823,Z434,Z434⟩,(R u121 Z1246 121),(R u70 Z1947 70),(R Z2776 u53 53)⟩,⟨⟨(R u73 Z619 73),Z3982,(R u73 Z619 73),(R u73 Z619 73)⟩,Z1408,(R Z2167 u122 122),Z3095⟩,⟨⟨Z845,Z4053,Z845,Z845⟩,Z1564,Z2356,Z3384⟩,⟨⟨Z1039,(R Z4126 u115 115),Z1039,Z1039⟩,(R (R Z1743 u66 66) u97 97),(R u121 Z2519 121),Z3619⟩⟩⟩,⟨⟨⟨⟨Z164,Z3690,Z164,Z164⟩,⟨(R u70 Z1102 70),Z4150,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1821 u44 44),(R Z2593 u122 122)⟩,⟨⟨(R Z495 u9 9),Z3873,(R Z495 u9 9),(R Z495 u9 9)⟩,(R Z1319 u122 122),(R u71 Z2003 71),Z2836⟩,⟨⟨(R u70 Z679 70),(R Z4003 u115 115),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1455,Z2253,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z898,Z4074,Z898,Z898⟩,Z1601,Z2412,Z3477⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3746,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),Z1842,Z2693⟩,⟨⟨Z538,Z3913,Z538,Z538⟩,(R Z1374 u123 123),Z2045,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z729 71),(R Z4023 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1492,Z2269,(R Z3313 u126 126)⟩,⟨⟨Z972,Z4092,Z972,Z972⟩,Z1631,Z2439,Z3515⟩⟩,⟨⟨⟨(R u73 (R u65 Z396 65) 73),Z3780,(R u73 (R u65 Z396 65) 73),(R u73 (R u65 Z396 65) 73)⟩,Z1193,(R u6 Z1918 6),(R Z2748 u125 125)⟩,⟨⟨Z570,Z3953,Z570,Z570⟩,Z1390,Z2135,Z2910⟩,⟨⟨Z775,Z4040,Z775,Z775⟩,(R Z1530 u126 126),(R Z2326 u125 125),Z3341⟩,⟨⟨Z995,(R Z4112 u63 63),Z995,Z995⟩,Z1704,Z2472,Z3578⟩⟩,⟨⟨⟨(R Z443 u9 9),Z3827,(R Z443 u9 9),(R Z443 u9 9)⟩,(R u121 (R u73 Z1258 73) 121),Z1952,Z2785⟩,⟨⟨Z633,Z3986,Z633,Z633⟩,Z1412,Z2188,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z852,(R Z4057 u115 115),Z852,Z852⟩,Z1569,Z2362,Z3390⟩,⟨⟨(R (R Z1056 u69 69) u81 81),(R Z4131 u63 63),(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1749,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
