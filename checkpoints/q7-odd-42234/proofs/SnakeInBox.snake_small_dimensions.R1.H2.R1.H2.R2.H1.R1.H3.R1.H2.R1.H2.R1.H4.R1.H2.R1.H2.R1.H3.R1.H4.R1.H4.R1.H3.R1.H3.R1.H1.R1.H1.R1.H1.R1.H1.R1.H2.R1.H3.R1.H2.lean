import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2461642 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 138553901154406) (lf 548883) (lf 548883)) (lf 4362477615) (lf 14027440272) (lf 141304224653501)) (node (lf 1812111379) (lf 136901614297269) (lf 7181475939) (lf 3187075)) (node (lf 10671579287) (lf 7084401006900703232156) (lf 136355080077480) (lf 17046757502)) (node (lf 1384489) (lf 9445602264933327044768) (lf 495455339618631728) (lf 125356405981236))) (node (node (lf 319495) (lf 4279914871868140961828) (lf 4353854988144777674774) (lf 141304358887615)) (node (lf 47832446984211) (lf 136901614182553) (lf 128108474179749) (lf 12885426181)) (node (lf 725166411895472272) (lf 69823216705583) (lf 7315742765) (lf 1187926)) (node (lf 8560118009301034123400) (lf 56630687883331) (lf 8121131061) (lf 139650191573046))) (node (node (lf 1679505) (lf 105015777091751) (lf 6241869901) (lf 3187075)) (node (lf 7969822186296669536392) (lf 104466155389082) (lf 130857454854342) (lf 16912449541)) (node (lf 125905424130211) (lf 140200551866543) (lf 139104127590573) (lf 98966247473176)) (node (lf 3288703013) (lf 15705161931) (lf 545000433883349048) (lf 128655746220096))) (node (node (lf 1433735) (lf 31339772715033) (lf 8523604047) (lf 3195157)) (node (lf 14832345243) (lf 106115557187765) (lf 8121032805) (lf 1105992)) (node (lf 56628003266595) (lf 106115691421881) (lf 69826438324327) (lf 105564391079976)) (node (lf 7449468967) (lf 5302214727) (lf 8389615707) (lf 16643981398)))) (node (node (node (node (lf 10872733828) (lf 139653681234026) (lf 10872733828) (lf 10872733828)) (lf 91880723694654925561987088) (lf 1810629) (lf 140754468831420)) (node (lf 10182728842672787832836) (lf 101717107875993) (lf 7181459523) (lf 1187845)) (node (lf 14966579351) (lf 9298023808193998979228) (lf 4501501009324950700074) (lf 11275477032)) (node (lf 3837174991453258285064) (lf 5033746499) (lf 974965) (lf 138550545711156))) (node (node (lf 1368199) (lf 103916265447589) (lf 5973401625) (lf 140754603065534)) (node (lf 100066162565254) (lf 9150449853405299277976) (lf 127558718357668) (lf 704517)) (node (lf 11208532131) (lf 106115691405495) (lf 8389501029) (lf 15302008932)) (node (lf 10994736874783114616866) (lf 13826056326) (lf 8523817079) (lf 12482986042))) (node (node (lf 1417373) (lf 104465954168982) (lf 68725718605853) (lf 3293443)) (node (lf 50031738740763) (lf 35738222026781) (lf 130857387475110) (lf 1187847)) (node (lf 99517413531813) (lf 7084410014100092207262) (lf 1135037413930401964) (lf 10201137176)) (node (lf 12684992683) (lf 6241755205) (lf 544999333566283832) (lf 704584))) (node (node (lf 1695919) (lf 35737953542169) (lf 52232909938719) (lf 3277089)) (node (lf 12684861589) (lf 103916399665325) (lf 66527500738601) (lf 1106010)) (node (lf 88859811120685952352403462) (lf 106115691389089) (lf 131407411994831) (lf 125355600674856)) (node (lf 12819243183) (lf 14966989007) (lf 8523833403) (lf 15435874394)))) (node (node (node (lf 303109) (lf 864788446912512144) (lf 14564237461) (lf 2089087)) (node (lf 12147990677) (lf 106115288703129) (lf 59930162274341) (lf 11274616837)) (node (lf 2214846489) (lf 35738356244511) (lf 130857723322538) (lf 12215001142)) (node (lf 128104447402149) (lf 11953832472922519257092) (lf 1007735) (lf 12214403126))) (node (node (lf 684626317392527492) (lf 101167217803412) (lf 8120901705) (lf 141304359002361)) (node (lf 31337759301641) (lf 4501275802401721630746) (lf 61029808365607) (lf 15301640197)) (node (lf 1351717) (lf 106115691372719) (lf 8389500973) (lf 15704662122)) (node (lf 102816082649251) (lf 3837319128084159971336) (lf 8523800679) (lf 136351925076026))) (node (node (lf 253969) (lf 1515577) (lf 16980353181) (lf 3195149)) (node (lf 10604478619) (lf 68723570860085) (lf 57731273498697) (lf 12080021511)) (node (lf 6641602578041397330052) (lf 1581121) (lf 8523735147) (lf 126454038577176)) (node (lf 15906250925) (lf 15906480331) (lf 136904835801273) (lf 15704342600))) (node (node (lf 270353) (lf 66524279119897) (lf 17047478430) (lf 3162411)) (node (lf 1302559) (lf 139100906021021) (lf 7047028777) (lf 15436144742)) (node (lf 100617059360931) (lf 141300197744801) (lf 140203773452495) (lf 138549740404776)) (node (lf 16040452267) (lf 14966972615) (lf 2072701) (lf 17046683738)))) (node (node (node (lf 1351813) (lf 3959840803) (lf 531476438982516806) (lf 572024230268092478)) (node (lf 47830433718291) (lf 136901614280857) (lf 4280113054993776934948) (lf 12214255621)) (node (lf 4362346525) (lf 69823350956087) (lf 1941613) (lf 12886089792)) (node (lf 128104447385737) (lf 56629748359235) (lf 811059) (lf 126456051843126))) (node (node (lf 630801) (lf 4353710855362368127014) (lf 16711884953) (lf 141304291885248)) (node (lf 3246879176145877762056) (lf 104466222637226) (lf 4353900032388126785574) (lf 15704342533)) (node (lf 55528894341157) (lf 140200686117023) (lf 130307900350637) (lf 16912621692)) (node (lf 837765199746654370) (lf 58829979639883) (lf 7986798647) (lf 12885606464))) (node (node (lf 1302673) (lf 66524279136309) (lf 8523604059) (lf 3211535)) (node (lf 6241394717) (lf 68723839311925) (lf 7047274537) (lf 12483354682)) (node (lf 8412526040113757855876) (lf 292768064666533920) (lf 7449927759) (lf 139648178307096)) (node (lf 8707709976289488486564) (lf 8707854109071898132676) (lf 136904768684216) (lf 737366))) (node (node (lf 1319057) (lf 66524279021593) (lf 51683221176352) (lf 3342663)) (node (lf 10805829787) (lf 139101174472877) (lf 136904835915945) (lf 16644104312)) (node (lf 6715398561535624495238) (lf 7121298999747529801888) (lf 1144045712428351662) (lf 105565196386356)) (node (lf 8781505959783715651750) (lf 663631) (lf 563017031415988284) (lf 138553766936676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139653412798566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703017) (lf 1810649) (lf 141304224522429)) (node (lf 1220629) (lf 106115288719529) (lf 6778806339) (lf 3219847)) (node (lf 12819095707) (lf 9298023808194401697964) (lf 1925227) (lf 10200743953)) (node (lf 57727649128487) (lf 9445602263833815416992) (lf 60480387940400) (lf 126455917625396))) (node (node (lf 581639) (lf 4279914871868140961812) (lf 1777753) (lf 141304358756543)) (node (lf 47832447049751) (lf 7084382990303170461848) (lf 130307497435301) (lf 12885991488)) (node (lf 864779649745649808) (lf 69823216705567) (lf 68726792478821) (lf 737297)) (node (lf 8560118009301034107016) (lf 56630687948871) (lf 8389566565) (lf 105565599039546))) (node (node (lf 1286277) (lf 101717107859607) (lf 8389369947) (lf 3195139)) (node (lf 7969822190145161576584) (lf 1548349) (lf 130857454854310) (lf 16912523388)) (node (lf 99517413499043) (lf 140200551866527) (lf 1135037413930598604) (lf 100065759117336)) (node (lf 7315365933) (lf 1679437) (lf 545000433883217976) (lf 136352327729216))) (node (node (lf 1695879) (lf 66524279136297) (lf 8523603999) (lf 3277077)) (node (lf 10805813397) (lf 106115557187757) (lf 7047258185) (lf 704519)) (node (lf 56628540137507) (lf 106115691421873) (lf 61030076833839) (lf 11274879016)) (node (lf 4058562945784431853606) (lf 6375989319) (lf 8389615675) (lf 16912449622)))) (node (node (node (node (lf 1089541) (lf 138555109113976) (lf 1089541) (lf 1089541)) (lf 106114751766697) (lf 1810581) (lf 140754468700348)) (node (lf 99516339658901) (lf 136901614297257) (lf 7181459491) (lf 1187973)) (node (lf 14966841503) (lf 1564735) (lf 131407546245323) (lf 12080021521)) (node (lf 3837174995301750325256) (lf 1613893) (lf 1007733) (lf 139650057355316))) (node (node (lf 1630343) (lf 103916265447573) (lf 66526426882121) (lf 140754602934462)) (node (lf 1253401) (lf 1531963) (lf 129757741613220) (lf 1089622)) (node (lf 11476967587) (lf 106115691405487) (lf 7315693645) (lf 15435874321)) (node (lf 102815948431523) (lf 44535120453701) (lf 8121147495) (lf 125356808634426))) (node (node (lf 1679517) (lf 101167352037526) (lf 8389369933) (lf 3350935)) (node (lf 50031738707987) (lf 68723839311931) (lf 1908841) (lf 1187975)) (node (lf 125905692598437) (lf 9371810785588751483038) (lf 1135037413527748780) (lf 10201251864)) (node (lf 15906218155) (lf 7315628109) (lf 141303956185305) (lf 737352))) (node (node (lf 927837191354318982) (lf 66524816023605) (lf 69825364418591) (lf 3309861)) (node (lf 14832345237) (lf 103916399665309) (lf 57731139051561) (lf 15301640199)) (node (lf 100616656707747) (lf 141300197744825) (lf 131407411994799) (lf 126455112319016)) (node (lf 16040468655) (lf 13893198023) (lf 8255266907) (lf 15704342618)))) (node (node (node (lf 565253) (lf 3691421747) (lf 14832672917) (lf 572024230805094494)) (node (lf 810733705035423876) (lf 136902151184565) (lf 4280131071041755430980) (lf 11275378728)) (node (lf 4362346527) (lf 69823350956091) (lf 1071986469458493610) (lf 12482723857)) (node (lf 128104984289447) (lf 15369609413) (lf 974947) (lf 12214517814))) (node (node (lf 756683911430455428) (lf 103366241058964) (lf 5973286937) (lf 141304359002305)) (node (lf 3246879176145877778452) (lf 105016045559979) (lf 56631493189671) (lf 15301910628)) (node (lf 29139809902627) (lf 106115691372703) (lf 68726792429613) (lf 16643981329)) (node (lf 129204361715875) (lf 3837319128084159954952) (lf 8523800663) (lf 138550948364346))) (node (node (lf 385041) (lf 35737953558581) (lf 138553297830044) (lf 3244301)) (node (lf 12483526811) (lf 68723570860077) (lf 57731273498665) (lf 12080701492)) (node (lf 8412490009117514285188) (lf 35738356162593) (lf 7449960527) (lf 128653061865496)) (node (lf 12684992677) (lf 14832738501) (lf 140754200363224) (lf 16643981384))) (node (node (lf 401425) (lf 35737953443865) (lf 6241787937) (lf 3211569)) (node (lf 4228112407) (lf 106115557138605) (lf 66527500509225) (lf 15704342535)) (node (lf 127005338427555) (lf 141300197728441) (lf 140203773452463) (lf 139649252048936)) (node (lf 12819226791) (lf 16040714439) (lf 68727329366077) (lf 126459138850916)))) (node (node (node (lf 1613957) (lf 3959840787) (lf 423386749323493398) (lf 572022031244836926)) (node (lf 30238650343447) (lf 106115288604825) (lf 4280131071041755185188) (lf 12214902838)) (node (lf 4362346521) (lf 34638576148527) (lf 7315742821) (lf 589841)) (node (lf 6789194545579406164104) (lf 47834058006599) (lf 549504033510670386) (lf 128655075131446))) (node (node (lf 9887797121271134814212) (lf 4353710855362368126998) (lf 16644776088) (lf 141304291852480)) (node (lf 119307817394327) (lf 104466222637210) (lf 4353927054535982366758) (lf 15704563818)) (node (lf 88253503491431971867082756) (lf 105015911309487) (lf 139104127639757) (lf 17046683665)) (node (lf 1053937981860438178) (lf 58829979607107) (lf 7986667575) (lf 12885639232))) (node (node (lf 1433745) (lf 35737953558569) (lf 6376054863) (lf 3244303)) (node (lf 10805813403) (lf 68723839311917) (lf 66527500755017) (lf 12885426183)) (node (lf 1368103) (lf 292768064666468384) (lf 7449927727) (lf 98967321215016)) (node (lf 7449485359) (lf 1695823) (lf 1153058409375531192) (lf 15301640278))) (node (node (lf 1450129) (lf 106115288719541) (lf 51682952740896) (lf 3318163)) (node (lf 10805829783) (lf 139101174472861) (lf 136904835899561) (lf 16912449543)) (node (lf 8486285992611741450374) (lf 9445602264933595545776) (lf 7315529777) (lf 12080185396)) (node (lf 1450033) (lf 5436448841) (lf 563017030879117372) (lf 139653278580836))))) (node (node (node (node (node (lf 1335429) (lf 136355146301546) (lf 1335429) (lf 1335429)) (lf 4362477613) (lf 1777861) (lf 139104127525053)) (node (lf 29138736029715) (lf 106115288719513) (lf 6778806307) (lf 1105925)) (node (lf 14966579355) (lf 9298023808194401697948) (lf 61030211084363) (lf 10201735192)) (node (lf 3837174995301750325284) (lf 4765294659) (lf 60480119504944) (lf 128654940913716))) (node (node (lf 1122439) (lf 4279896855820162596884) (lf 5973401673) (lf 140203773386943)) (node (lf 100615985504407) (lf 9150449853405433594024) (lf 129757943210180) (lf 589829)) (node (lf 864779649745617040) (lf 69823216672815) (lf 68726792478797) (lf 1187930)) (node (lf 1400875) (lf 98530627489893313900199942) (lf 8389566517) (lf 12482838586))) (node (node (lf 1417349) (lf 105015642742935) (lf 6241869853) (lf 3219847)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 127558852591782) (lf 17046683653)) (node (lf 125905692565667) (lf 140200551833775) (lf 1135037413930598572) (lf 102264782405656)) (node (lf 11879686315) (lf 5167996997) (lf 4464643554372395663416) (lf 138551351017536))) (node (node (lf 1433759) (lf 66524279136281) (lf 52232909938767) (lf 3277083)) (node (lf 12684894365) (lf 106115557187741) (lf 7047258153) (lf 1106006)) (node (lf 56628540203047) (lf 106115691421857) (lf 69826438324303) (lf 11274993704)) (node (lf 11879702699) (lf 7449731143) (lf 8523833451) (lf 17046683734)))) (node (node (node (node (lf 73733) (lf 139654620758136) (lf 73733) (lf 73733)) (lf 797232803100295312) (lf 1613973) (lf 139104060407996)) (node (lf 10537345173) (lf 136901614297241) (lf 1876069) (lf 10200743941)) (node (lf 8191210140627843104918) (lf 35738356244535) (lf 131407546245291) (lf 12080783412)) (node (lf 3837174995301750308872) (lf 55530236715075) (lf 958563) (lf 102266795671606))) (node (node (lf 40134926082057) (lf 103366442524836) (lf 48934106505241) (lf 1153061708313116862)) (node (lf 31338296188951) (lf 4501284810151336230954) (lf 1062977070777794724) (lf 737285)) (node (lf 11476983971) (lf 106115691405471) (lf 7315693613) (lf 15436226662)) (node (lf 129204227498147) (lf 3837319128084159971396) (lf 8121147479) (lf 126456320278586))) (node (node (lf 1679533) (lf 855785096552431766) (lf 8389369885) (lf 3227913)) (node (lf 10404368998033204142098) (lf 33539064504365) (lf 7047274597) (lf 10201653272)) (node (lf 125906229469349) (lf 9371810785588483047582) (lf 1957999) (lf 10201284632)) (node (lf 11879686309) (lf 13758980293) (lf 141303956185273) (lf 15301640264))) (node (node (lf 1187857) (lf 31339638497305) (lf 17047478478) (lf 3162407)) (node (lf 14832607389) (lf 139100906021045) (lf 8121032777) (lf 15301927012)) (node (lf 127004935774371) (lf 106115691323553) (lf 140203773485263) (lf 128654135607336)) (node (lf 11745452199) (lf 14966972619) (lf 8255266875) (lf 16643981402)))) (node (node (node (lf 1122437) (lf 3959857203) (lf 120960776175764) (lf 572024230805094462)) (node (lf 1237015) (lf 101716973658265) (lf 4280131071041755430948) (lf 12080021509)) (node (lf 35736342732825) (lf 35738356211759) (lf 129758144315562) (lf 12483436602)) (node (lf 128105521160359) (lf 125358017388676) (lf 1007715) (lf 12214550582))) (node (node (lf 237585) (lf 846777897163456660) (lf 8120901657) (lf 141304358969537)) (node (lf 3246879172297385738248) (lf 103916399583387) (lf 4353927054535982596166) (lf 15435874309)) (node (lf 29140078370853) (lf 140200686117047) (lf 139104127639781) (lf 16644186232)) (node (lf 129205167055019) (lf 1663051) (lf 8523800631) (lf 139650460008506))) (node (node (lf 647185) (lf 31339772813353) (lf 1826911) (lf 3260685)) (node (lf 12483543195) (lf 68723570860061) (lf 8121032807) (lf 12214919222)) (node (lf 8412526037914533249156) (lf 35737953509409) (lf 7449960495) (lf 136349643374616)) (node (lf 15906218149) (lf 15906480325) (lf 140754200363192) (lf 16912449608))) (node (node (lf 663569) (lf 66524816023593) (lf 51683221241936) (lf 3195205)) (node (lf 6375858207) (lf 106115557138589) (lf 136904835916005) (lf 15704580202)) (node (lf 127005875298467) (lf 141300197728433) (lf 1076488969238724782) (lf 100067638165556)) (node (lf 16040452263) (lf 16040845519) (lf 563017031416119388) (lf 128658162139236)))) (node (node (node (lf 73735) (lf 1482805) (lf 531476438982516758) (lf 4686022498755334094910)) (node (lf 47830836387863) (lf 136902151184553) (lf 130307766132933) (lf 12482723845)) (node (lf 87045020344130017658339344) (lf 34638576148511) (lf 8389501035) (lf 1187912)) (node (lf 8560081976655523119240) (lf 56630151028807) (lf 8389599349) (lf 136351656640566))) (node (node (lf 1286289) (lf 4353683833214512447510) (lf 52233044189259) (lf 141304157634752)) (node (lf 6789122479188201341064) (lf 855787295844155546) (lf 131407277777095) (lf 16643981317)) (node (lf 95119098552483) (lf 105015911309471) (lf 139104127639725) (lf 17046839422)) (node (lf 1053944579064430763) (lf 129206509478091) (lf 2039929) (lf 125357211287616))) (node (node (lf 1695889) (lf 35737953558553) (lf 8523604055) (lf 3260687)) (node (lf 10537361557) (lf 68723570810925) (lf 66527500754985) (lf 12886007872)) (node (lf 30239724216359) (lf 292768064398032928) (lf 8523735119) (lf 100066832859176)) (node (lf 7449468971) (lf 6376005711) (lf 8523849851) (lf 15435874390))) (node (node (lf 1712273) (lf 101717107974313) (lf 50583441113120) (lf 3285391)) (node (lf 12819112095) (lf 139100905971885) (lf 128108541542568) (lf 16912539772)) (node (lf 8486322024707362447494) (lf 9445602264933595545760) (lf 60480388137040) (lf 12080300084)) (node (lf 35737416622121) (lf 663629) (lf 563013732344234044) (lf 128658296356966))))) (node (node (node (node (node (lf 1335431) (lf 138554169589866) (lf 1335431) (lf 1335431)) (lf 4362477609) (lf 1777813) (lf 140754468831452)) (node (lf 29139004497941) (lf 136902151184567) (lf 7181492323) (lf 1106053)) (node (lf 12819095703) (lf 9298023808194401632412) (lf 4501501009324950700106) (lf 11274616849)) (node (lf 3837138962656239321096) (lf 5033730115) (lf 59380607877168) (lf 136351522422836))) (node (node (lf 1237127) (lf 4279914870218672078868) (lf 8120901719) (lf 140754603065566)) (node (lf 86871620378758) (lf 9150449853405433495704) (lf 129757943210148) (lf 1089608)) (node (lf 1335331) (lf 69823216672799) (lf 68726792478765) (lf 15301640209)) (node (lf 58827831894059) (lf 98531217785703672605851654) (lf 7852564533) (lf 12482953274))) (node (node (lf 1679493) (lf 104465954168998) (lf 68725718605901) (lf 3227907)) (node (lf 50031738724379) (lf 35738222026797) (lf 1071984270166769830) (lf 17046741118)) (node (lf 125906229436579) (lf 140200551833759) (lf 1067481769849749676) (lf 105563317338136)) (node (lf 11611234469) (lf 7315529805) (lf 545000433077911608) (lf 139650862661696))) (node (node (lf 1695903) (lf 35737953542185) (lf 69825364451415) (lf 3178785)) (node (lf 14832378013) (lf 139101174472891) (lf 66527500738633) (lf 737287)) (node (lf 88859811084653856798556166) (lf 141300197744829) (lf 140203773485287) (lf 11275026472)) (node (lf 11879702695) (lf 14027448519) (lf 8523833435) (lf 15301640282)))) (node (node (node (node (lf 172037) (lf 139654889193596) (lf 172037) (lf 172037)) (lf 864788446912544912) (lf 14832836805) (lf 1153060608667254972)) (node (lf 12147957909) (lf 106115288703145) (lf 64328745918501) (lf 10201636888)) (node (lf 1318945) (lf 35738356244527) (lf 130857723322570) (lf 12214255633)) (node (lf 97318121824421) (lf 55530505183301) (lf 958515) (lf 105565330604086))) (node (node (lf 79790579942186610048679940) (lf 103366442524820) (lf 66526426882073) (lf 140203706269886)) (node (lf 48930482233367) (lf 4501284810151336230938) (lf 1892455) (lf 1089626)) (node (lf 93469629776035) (lf 140200686117051) (lf 8389501005) (lf 15704342545)) (node (lf 129205167038635) (lf 3837319124235667931144) (lf 8121147447) (lf 128655343566906))) (node (node (lf 918828892453732484) (lf 104465886920854) (lf 16980353229) (lf 3178765)) (node (lf 102815008792731) (lf 33539064504349) (lf 66527500755045) (lf 11275395112)) (node (lf 125906229502117) (lf 9371806279240076607646) (lf 7449960551) (lf 125354526933016)) (node (lf 12685025453) (lf 14832738507) (lf 141303956054201) (lf 15435874376))) (node (node (lf 139273) (lf 66524279119913) (lf 14966964382) (lf 3309863)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 8121032745) (lf 15435874311)) (node (lf 127005875314855) (lf 141300197744817) (lf 140203773485231) (lf 136350717116456)) (node (lf 12819226795) (lf 16040714443) (lf 8255135803) (lf 16912449626)))) (node (node (node (lf 1220741) (lf 3959873587) (lf 48934106488855) (lf 572024230804963390)) (node (lf 30238247673875) (lf 136901614280873) (lf 3984965149814424109092) (lf 12080685108)) (node (lf 2214830105) (lf 35738356211743) (lf 130857655943338) (lf 12885426193)) (node (lf 128104984289445) (lf 1630279) (lf 1007667) (lf 125356540198966))) (node (node (lf 368657) (lf 1499191) (lf 66526426767385) (lf 141304224751809)) (node (lf 3246879176145877778440) (lf 105015911211163) (lf 4353927054535982596134) (lf 15436128358)) (node (lf 55528894308389) (lf 140200686117039) (lf 130307900350669) (lf 16912449553)) (node (lf 129205167022243) (lf 58829979623499) (lf 7986798679) (lf 12885491776))) (node (node (lf 9961593105864873607174) (lf 31339772813337) (lf 6376087639) (lf 3162383)) (node (lf 1286173) (lf 35738221977629) (lf 7047274569) (lf 12482723847)) (node (lf 8412526040113556504708) (lf 292768064666533936) (lf 8523735143) (lf 138548666662936)) (node (lf 15906349229) (lf 15906611405) (lf 140754200232120) (lf 17046683720))) (node (node (lf 1187977) (lf 66524816023577) (lf 51683221241888) (lf 3227975)) (node (lf 3468267126628559306774) (lf 139101174472885) (lf 128108608659625) (lf 16643981319)) (node (lf 127005875364007) (lf 141300197728417) (lf 1144045712696787118) (lf 102266661453876)) (node (lf 16040583343) (lf 5436465225) (lf 563017031416119356) (lf 136354743648356)))) (node (node (node (lf 188423) (lf 33538930286629) (lf 531473140380385302) (lf 141304358887647)) (node (lf 47832447000599) (lf 136902151184537) (lf 130307766132901) (lf 12483338298)) (node (lf 106113677910169) (lf 69823216705591) (lf 7315742797) (lf 704529)) (node (lf 8560118005452542083208) (lf 56630687899719) (lf 8121131109) (lf 138550679928886))) (node (node (lf 1417361) (lf 4353710855362368028694) (lf 1810525) (lf 3162371)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 131407277777063) (lf 16644087928)) (node (lf 99517145063587) (lf 140200551866551) (lf 139104127590605) (lf 92369177608216)) (node (lf 1417261) (lf 13826097355) (lf 545000433883349080) (lf 126456722931776))) (node (node (lf 1302663) (lf 66524816023607) (lf 6376054815) (lf 3326223)) (node (lf 12684861595) (lf 68723570810909) (lf 57731273269289) (lf 589831)) (node (lf 56628540153895) (lf 292766964886405152) (lf 8523735087) (lf 102265856147496)) (node (lf 4228243495) (lf 7449747535) (lf 8389615723) (lf 15704342614))) (node (node (lf 1543675923) (lf 101717107974297) (lf 6913040483) (lf 3252619)) (node (lf 14966595743) (lf 139100905971869) (lf 136355080093864) (lf 17046683655)) (node (lf 8486322024707295297670) (lf 9445602264933595480224) (lf 60480388137008) (lf 12080332852)) (node (lf 3288719401) (lf 663625) (lf 141304224653533) (lf 136354877866086))))))
set_option maxRecDepth 524288 in
private def p2461642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96c2bdc57b0d2122c605688dd0d1922be35e80ad0d1a22bc21c85d7015a1a3421c829f05421a8434888b10ba522fe21c85d69163004400684cb11e522be35e89030d2a02b434688af0b4e169435886c1087218c431b86c50d421aa445888c10bb122c614689170d3122be35e80ad0d1a10e44588699115e1764265809500220034125815b117d22c648188b0915f02b434689030d2a0044007828d115e1a62464c5b51191230627d84f50d22230435a49178632234a484c39f0971240e056868d087220a6056868d0532025434486850016023c0608829006524064408033011e0302477c29911bb10e42ec48d58532175a464c3190c2d2306008800d09b223ca45fc8c11103132c2bdc4fb09f2246a056c09511ba02b435e86a9013e1a6445f827904e209dc34886950d42094448488a9110215ec45248bf8d5202b435e88dd117e162c46248bf8d52027c34c80ad0d7a237404a89170d4222fc362833511521a542d088c4917f1a8446285a10d2a247445448998626185a32fc5ad090e13541cf84b48c9709c446b457b82de1ad447783df8b5216fa1eec3dd07bd126e170822c86b713b42e340b980ae192c32f40ad91ba0254354809f0d3202b405c835b0d2a126c128826904da15ec350449b8d3222641adc0b9117a0a0445f89010d4223e419a88d48173165c2c58011001e223c35080b90d2a09a411240b9917a232436086310d8a179c35640ad8d52027c34c88dd012a02e4056849b04a20044007835b0d2a09a4350863711f21b0434e85a511b70854481489187fe11ea1adc891117a21e4185891f04a202ac139869102de1ad4185835b0d8218c446d435b8616172c34486850016248434e82cb00621a941cf8013001a0d6c1d781fb09a2068c0a686b092430c2c19f88da912309442ec84cb12421a54134826d0d421a4431b84f909f61b0435a86b10b4a2242490c2510bb222f443c830b10fa1a44139891f8d4218d446dc8d30d8921f627c887c8173237404a86a9013e1a6446d80b90d420a1c2ea84cb0026003444f491d8616234a46dc69911b6046c35086370c6a0a1c36086c511f216cc22e869d123e247434a491f802221ce2d28872923b18d436288a90616185a48dc6b511221ac248cc2810bb1245e46e80b9801e003408d80b8922b16c430b491385da1832488c2f70c15243e2d48616921b155c309490b85b20d6244cc6950b2e00442c588989213167c2ce86b10d82053417b822c9123004c0088890920f16b42df4905866a22a2481c2d1044d2406128826904e61a54348887902de175443ec6b50b6e21f247dc45711d1126e47d849b0d4123fe2ab88fd88fe12d243ec4cb02b605bc27d86b50d4a1ac41cf847f0971126e128849b0d2a09b42bdc69111fa175224dc0130022003443c815b0baa132c47e8691030e21f435a84f50d4a1ac41d9857b092f125c2c6849a90fb004c006887c91fb132c009800d116e21f435a48fb84a2004c006826904e61a54348887902de175435a84cb10f923e6194824891ef05bc26148bf8026004400688790502056c2ea84cb031222fc35248f5867e0aea479c207031923c62b8862691df136c35248ed82de2292475c1f300d523a6221847691cf0a042eb43df87be184a472c2930bad22c6458869491c7155c30a48e185860d6246fc2170471237621986a491b7003c00680b891b316bc46848d78b42170a46ac6c50bd21a72469c45d0b66185a468c59d0b85233e1b982ba919b157430948cb85ee09ec1be48c98bc6177434e833f0d89231e17682ba918b16b42e148c388ce185a460c1890d2122fe1d78691073e05bc35a48bd8502092245dc2cb0bf122e62a0804e916f13e414e85d4916b05bc12548b385261752458c011001e22be1098224915b0cbc42148a189f62282455c4590c2d22a613d8248914f0be402748a584fa092a451c6370bad228624c86b0911f18d431b888e913f1a9444ec3ff0765226e0088899801e089244bc2970bb1225611286949127110c2fc489188fe1262447c6c50bba1b02446c63711170a1c2ea48898c66181a443c637110b0a1c2eb488389ea174a440c3350d8921fe1cb84188cef196c33f867690fb1a941cf83ae90f70bdc1c148798502092a43bc63310eb0bdc3044873842a0b44110487188fe1252437c0ed08a60f3c1eb851490db17ac2cd485f879e217a431c3f310c521ae2b983f300d521a60db85168a13120428d850890cf05b427c84c490cb16a430a486383ee01aa41dc5a5107521860af84b690bf0f44303485d8146028442dc16302ca20de41b800290b3027c11d485782be08e242ac09f0839187e286861f0c11214e178884490a3144428b81d707a2013a427c659109b00ec322c6450ca1212e2a784b68c7f18fc0014849800600ec31f86810c9d211e3188626908b14f429d804e90870b8415d48418b42088241fc5b5063e185241ec52910770b642fb48398b6e12d241bc0570c861a0c32c48358cb2015a2e4c2170b35171e2e485890b8d20ce0b684c4906313542d585c0905f05bc262482d8b3e20ae27085c09053023c0048827827e08c2412c08f0461208e26a84ed0f9d208626a8782903f09ac3c7481d8f1e206e13a875c9033109c21887c8902f20543c7826b0ee9205612c825f0ef1204e40987f7099a1ffa409c4e109aa1fca408c4270fb5) (ReplayFast.packedGroup 6 0x1c1415087089323175c128828d05161c14384811b12db081c1af49158e4a11642f386090a3226444b689150e5925b62e984cb09f225b24cbc9970e4123fe26685b111fd265e50586310e7a18dc38c86030e4a179c4698991932e26424dac4251369240622c8900941700f40208452940f278438642b3807a01041598452937313d42614999886e171a4c8c30b062626e2159c71d13221cd41598403140e18cc38c84311331281e4c88725087e1cf450387348567264439a82b30e4a25c421f871d0c4e1cf4503c45913852646159872512e2281c39885eb132213d4396854f141a189c5054a0d8c62282e39e85b113fd264620185d30bfe26424f9c42513e52826212839f07fe0eb2503c05d008214d44eac3bf0a1d0ace201897100b601744ea8735140e2824159857909ea264620484a4856700fc01e805d0c6218242eb862b06c2264418082b310be1452504c05b00ba15dc2ba86311105281e02d805d0bfe14d4441857493ab15344ea85190e3a13b44a649d58a9a1c944ea873d0b5227c62f389fe93ab25c450387190c6627c44f586090e220bdc49d870d0b422752503c403137a1c744ccc4ed0e42171c46289990e1928160a6870d0b4216fa501c05d008204ac1df85149403179c30949ff88b2184a4fec14d13f713dc25449f98b6e0e7c26688fc90f701ec03c829310f5269e27b84a490bb08ec42e82389277094449d89a70e19196e32d805693ef13b42df49f5861618724f9c457136927c62d789eb0e2127be18f861693db167c24a493f84f224fc38449eb8c6624824f4c5bb0839279e22b841c93ab27542e049e58a3a177c4c049e385b216942fe43058bbe0c124f0c07900ee0a6421c89d092e3277c22a843f12e211d24efc721084a1c724eec5e10be9276e31a807b00f20cd44ecc28707012686382808f052203124a0c5e31281266613b89a10e0a023c4cc49d784be236245dc5e311752756276871c93a714a42fa49d1811e03124e7c3290e29273616c89cb8b4a17e24e4c4331369271e27c8708927301ec03c8633127127162a784870969270e1ff843108e927061098220937f153431449bd88621c72152c2a5011e0a9a4ddc5a7026e21c24dcc2bb0e2926262f28988936f155c2d885e50c2519de33b8056936b0ffc23a49b38426166a4d8c137044126be1038356935b232438849ab826e125a4d4c47f0b35269e03d807904a2097c43d8718934b046c23b49a38b6e24f24d0c07900ee094413b80c30e09267e016813711e526762dd88549337081c0c5499980f201dc02c86cb014e02a413f80c4932f016401e80d0932b016436580a69327017442f850e9323175c1b0805b00b20bb44738348931f081c2bf498d858608824c5c07b00ee0a2c49a49898aa2184a4c3c4810a3612524c2c54d0c4d260e14b85d49303168c2fa493f80f601dc1288265127d25fe0ba84c892fb05d42624891823622424bdc07b00ee132c27481a30e1125e618988d292ef117430945238b46148a4bac39709892276016889c92e715f44b8c3ff0e3925be10b823a92db1c244b3871c92d70a0411649698a9e25324b3c20712cb0ffc2c349638b3e16ac26785be92c31c84484c9090e39257e27085c692bb0c2c18f837f05ce1c524adc2790b8d256627485be8a47177c2914957861a08ea291c5230bed17262f685c892ab18c43034953813e02da08ac115010e02ca321c6830c85213e427805692a3027c20f494f813e08f24a6c3ff0af9252e109823a927701ec03c826b04b224ec38c4949810e088a4a3c11b08f525161628358908309ac10a82c51081193e327803a92870b0c2fc494185a217e249fc1a102de1c42320c30b057118fe320863e927b0e7c20c493b8e2224e619a8380860b14742fa4303860a012418142438252090c1184937850624d60b781a0914f0bec45349338506091a498c7f709c61f4a42fc85f077d24be313862b0672218a496c92b0ec613943e6492b89e2138c3b449298fae13ac3fd492789521aca492c2fb0c15248e26884d30ec5248619a862a923f0bdc117491b84ea171a483c42b120d240e18683589203179c30b48c58b4209ac46248db884e170a460c5e90c2d22fe2d085c09163153430948af82b61322450c5af0b81225622b8476911f13cc2e3488182b608e243ec31f11a520a60e9804e8d1b108c2e1468589d217022bdc3190c2902b627785c0801702b434686bd1052094445f86bd0af6223c35088290b2a162c009801100161a5413386910d0a132c45046858d7a247c414400b8d7a15ec44786a1105209442c580ad0d1a02543448685001622042e586a911821a6445e887910fa240a414c57b0d7a02b434688290b2e162c008800f0872235444a489f85321752414c57b0b2e162c008800f112a1af42bd858b105217342e58900905320a4440c8b10d7920a635e857b0b2e162c056868d0022003c14c88948af71af4457857b04a2004c00685d50bae132c211889e8af722bc35e857b123e20a434a85a70b4a1ac436084fb0c6e1a4413386a09053172c414457b915e1af448d8251012a0044007891f0af61a8431b86c111021a6447c88db0d39220612a88810d2115ee26582670af5247e12888b092371af445782510d2a22c42e58251120302b434680950d121a140058900920700cc06180c101c603f409148c18996)) (q (ReplayFast.packedGroup 6 0x110c3f54af186260c7c3c74a658c2e2bb45324aef8f4623243c64aed8b6a27ba575c43315d30ffc573c02d076111c600c8017046111b6238806708d92b962f185dd0f692b8e08480a6958b2b345624ae1821202a256fc4e509de1fda019c07700652b7656e875d04ba1cfa56ec27304b61d0a56dc51d0a521fd256cc08d01aa03ba56bc4350e9d2b4e5638ad30a522b5622187e695a31d3404f879490af2b3c42b8ad10be92b4e5638ad18bee0b44221877e959f17842f187a8959b109c21a874a9597109c0044ac9888619b2563c5e3128217d42948780958b1f84214875495871df42138786958300ac01484c8957f143c37c854a8ddb04ac3764a85826e21ca4d8c231045e074c0a948578dc227743d44701842a099c4d846fd861a096c1ab46f98a1e072c28b46f58b721ba2378c11b04e60d7a376c1c702a11ba610b830d04b6215a372c39313a91b8622187a88dbb10a44ce447388e60d7a36cc59d156d002635580088dab1a8c36e46d38d361b52361c6c30db11b3e35f86d28d9b1b1c36746cb8d761b32345c6a70d951a0e34b86828d031a3c340467f8d6e19fa33ec6b30cf919ee349867a8ce31a7c338466d8d5e19b2035c68b00d519863458660804b0054012468780322a120e2c1e5038900ce00a803280630054018402f80de0074017406b8d0e01aa003c00700d5002637280088dbb1b7400446d58daa002236cc6fd00111b4e37c80088d9f1c0400446cd8dea0022365c6e100111a0e36980088d031b34004467f8de2002233ec6ed001119ee36780088ce31b64004466d8dd20022330c6cb00110186030800880bf017c004402b80560022014c02900110096012800880c7018c0044027804e0022001c67b0005015e33e80568c9319f432446478cfe191a326c67f0c99197634186608cab1a0433846538d0219b202bc65d00ad00ee329803a8c93195401d40038c92000a323c647000521762dc885c957b16e425d4abb890221b24c0c5b7083d216e29489808043008442d492f805624ba41ec5a310792a5e2d28a96864f16d41934a9b8b4a2a6a55cc5bb14b528a62d98a28822b09a408a49938c62264a43ec5e910f9197e2a7865e956f16a42e04a6b899a29aa4ddc285149d25062d28940918b134c4dd486b884e231208ec02b10d50226038811c801f003c044420980e6082209dc0110275059e010816682d300840b443a580460e921d3c023074d0e460098390805f00340174ab58bba20ea542c1c715092ace31b8a8694df0a4c24d41c580f607124c5c28f14dd21ee31b887a880313e44c5407d80fa10021d4c02b075100ce01280328127005c049420d80f60832108c07b0421049603c812480630094018412180f20482431c02b10c5029e01380a682fb00a40be4179805205e2054c0270151083e03d820e82b300640ac412380f2048a0bfc02902fd05ee014817a872b006c1ca41578032055a0a9c01902a5055600c815482a300640a84a7580f229d2558c13f029206ea0e2c1c5041d2abe08d826906b12ab60268308955713842df4aa9886a171a553c15b12e92a6628684a68cb3119c309465182b629fa325c29d14e5159621a864a8a4f052c25345258bba2a6c2b280570cb21a0c3288a990a4e149401d4aa5886a170a551c5370a1e0f342524aa1820a0aea54fc1af0571195e32b8056953b072c0dd4a9b889a0b7c2fc4a998bee17d416f82dd089600ea54bc08705be088a54ac46708312a4e2ef8a918a3a17da547c38b075929fe10985bb013e29fa546c45913112a2e27d85d88c87190c0014a8988860c12322c2090076191433946758d0619d2543c2e70c112a160958156950704b415c4a81842629fe12b823c88e711cc2c34a7d8bc229ee22185f494f30b0c2fb4a77836e0ae253ac0f901b60482539c4fb0ba929c626a8a0a94df053424d4a6d85820ae406f88508a8b14d428845438a8601342a24a6b88fe16c42ab84b694d305bc1234a6789ca263a532c3130f1d298e53185b50b761f92531c7930b661e82530c5ad0b5e1e4a52fc8030b661f7252ec175049d11ae02580490a8d0c9e193846b0c2d296e04f8a59885a107a52bc451089e013a52ac37306ce091a529c3ff0a9e135c528c51d0af9293e19980a5049129362dc8a4b890e166a4aec2f712b9292624384b6948f085c1868238948b05042534a43842e29062dc885691d700a44754a3f842a084c3c64a3d88fe12043fe45c98b76172251dc1370929195e3408656947308542cd4a37873e28d622b8a309277085411049398c66094449d89390e2128ce19f824e946316dc20c4a2f8b16184a516c63710f61c32515c21310b128a62ee8976944f17742fa4a258a32288e103858694430e7c38e4a1f8852269250ec2cb0bf5286e22e898894331cf450bc45d0aa217942d98612942b13c44b34a1382360d6241fc5e9107d284631a85d6941f179430a4a0d8ace189a505c5ab0b7d24562a6857c85670acc3948915135b1cd42cf84e10e4216b421385be932f10c42e34991886216fa4aec2ed06912456505840312e2265c48a873d0c4e18ac2eb854d0616264428c895c9323174c265897292bb18241618361141a1c6248aca0b132e100c39284590bce245438c85d7050e1c442da861700f601e44ae49158e4a11642f38915058626444d64a0d84a20d641ab811b040e) (ReplayFast.packedGroup 6 0xaac0058ae501022dd439186e70d5a0772040cb4f16ea0c7c37387230f2a2d04040874c969f2dd43f682d1169e1f9c15588570a320b4449d81310db2132c2534b75888625025b9c0f508b620d25b8c0070cf52c9e00386ce83bb2a6c30b846108c625042258b57109a077441a43fb88960fea466c45d1199089e22e876480ff089c03f800e913714a4438407f80fe10721eec84d07ba20d232ac5610ffd14963f083f7884a1f4a0d4c3f708f502061688215152e2d5c49d889b06420c8c4a0844b01020ac444d8a970896193c32b84610caa04cc29281a88ccb10e43a543dd88c22d7c1ee844b164e11ea292c5250c250336218871a810308545ab82230c92020433280cc83bb185410a82d103ba0ab25b7c15b14d52d7e2308b5e96db155c3c14b6b8aa21e125b4c54d107d2d9e1898aae96cb04b40dc4aaf858a2aba5b1c7c7061a1e825b0c55110090636037807303192d7e1ee847496bb155c3df4b5b8aa21fd25acc5510f812d5e166813512752d56162811306b12d4e07f837e96a300b41d94b4f826e24ea5a6c8450c112d2e279877a968f154441f4b438aae20fa57dc4f50951261e3de84f50f7d25e61ff85510af9236e09b89868ddf1cac377884e90bf13cc3e646778de21bf43ac828d0f41190e044847c891711041fdc3fb08e9122625484a503aa05421f2c2070de1078e29a81e314ae181a1cdc7b7050e1e420fec3ff0fa1078e2a086090392144428a83ef10bd069e1c581310951002e0058aef1662236c0d387e3101e078c33b888b12f21f120f1c4f5121a20020d3caef16620f943b987e50f16069c21287d6834f085439e86c715f6069c40181e3149620220f1c535094e181c30481d314ad069e10a8afb16861f1c133873b0dfe1b142e984390eb21f5c08d802d168e20242cd80b708321224245809d01320e5c1cd864312b2131441a854d02b60c3c0fe81a703c52d1e29a8b4709492d0e44587a1074e26743ac4afb89ea200c49e87d687cb2bbc5988b4307ca108c2148b3112f22bea5a4c20704ce0d5a5a1caef16620f94598897913122d0a1f9c3f307512d1e2078606968b1f44353871d16792d0e309854d0aae2d0c43fc87f12b12d0e35b872d0f7e2cf43fe495989ea130246dc9590f12202c3f188db0ee125664ac878b0eb61e1c5618b3f89de0f7a4acc959165720343b988db0fc925665778b3112b20f9639086ab0c2e0c4c1f2495995de2cc44ac86930e12185c1898761167a26243b6495995de2cc430b831312b2236e13788da92b31f0c4c4872480172bbc598800b0ff225643fd4af983fe16124acc6b30e52185c18987bd167a1abe4c487f48017002c4ac878910161abc3b8495995f21d6c3c38ac312b12be65988af914712c4e1918321109d2be62408af90e121a4c3b7876d167a2c845894af98e022be435787c295f3120435787258d7e1cd459e88048d5f09bc589400b95de002c35587e50fc61d94390877d0e020f963dc8b3d13121f7a005c00b0fe21abc3b387250efe1fbc38087bb167a26243f5400b87ca002a33bcaed0f3d0f9621183e508521d0459f8af90f150f962118b3108520f943b9861715f20c4c33b43e596560f941d3875896571c0457dc67715f32cc41558b1b074e2bea33bc5d7050e0a343a3400b9662002c1858b2b061619dc469878a8cef08542cd867715f21dca33bc481123a19da5a0c439167f0a342eb400b9662002c3c5878911a61c3434b83130ef22cf44c487849093025412440cb81962122005cb31042a002c3b987710b362be6349870909021db459e89790ec1002e598800b042a166c57c8b2b91a6203a57cc48111a619da1d3c4391655002e10a8b310b3604dc005880f0e020c7c3e2879f050e175c2ea843909961f543ab83ff04da00b40c6847b03f6043c1c040f387fe0ec2005c481090611fc5988419083a03cc239800b074e19de363873d10122cf41f2c7010f8d0e9e4da83a68017107420c8481166210fc222800b07ca1b1c39e88090f422cbc18687c687cb0aac18f8b1b15f21a6c3888b3c801711cc079848308fe002c3eb83a780460c8430983e50cee0e9a239c07500e211ea005c43f00461204275839b00161b1c39e8809165e181c30587c70a320b0c133820708e5002e24284830e020c8407985bd00160254594871700ae20d41ff86690c8611ec04c8088967b2cbc228844f108a229c3044b3b8fb6115c3f34b398f761bd43ca4b378e4a001c3364b358ff616cc3ed4b33851a1752598c5e90bde1fc2597c6070c160bec4224b2d82b6062a595c29f0bad2ca61438248964f02243248668964b1dfc22b877c96470b0c49d4b21964209d4135875a96431d841378778963f2c7c131826f0ee92c7e3ad82590eb92c7613785c296372c645324701858a1c0258cc5e90bce1ea2577caef162f116422e87d895df1f9422b87f094cb29945774b1588861fb2536c1b714d92c4e2e185c1102213a4213876487fb1af437b87330eaa11dc23a811702220fe61fe83f9109d2c4604882f5045d2c3e04f842095f72bec3ac4b0d8b7e16a42d787a0961704140684b0988861fc2583c0ff02412c161c984aa960707c40fa812e96031fdc291880495ff01a41f685170df206e257ec75114a61d2257dc74515da1d0a57cc7af15da1e6a1f4c3e900f92bde216899c95eb17842ef87ea95e7))) (q (q (ReplayFast.packedGroup 6 0x12d42e2841700112f3e2dc815f178608e25e6c32f17970b9c15c4bc9802e00645e3c2f704652f16128825917812f0e1288255178311c434b4bbb8b72121c00d8015000a006425684cb17761b0c304862b06c60d840cd8bbf90c219ea5ddc5b9090e005c00c85df17761afc52585a50d2e2ef61498230977716e42ce859a976b001410b8bb5065e19c25dcc5b90d76121c00286330c6a188436186cf176a16742ef859a976f0cbc3154bb18a9212aa5d7c06b0ada1aec00285710cfe0fd434d8045008e1acc2a38baf0d7e293631a80050c560cbc34f82170bda29342d185a70d8621d434b4baf80d615b435d80050d6615c433f8047008a151c34d81bb17622a1e5db869b000a2ed45d785df0bda1b0c5438670976b00145da4bb7800a18cc36185df175e2ed610b82130ce21a5c5d9c2e105712ec6035856d0ae2001435986bb0cfe1a6c197869f042e17b45d7c59f14992d561888b54925f18cc4974bad8a9a186a5c1c01b00322e0a5d5c1b50a2102be0878095002e005421180af017e1a3a5d4c4e70d152df6085810505792dee5bd8b7d02452e9e0218017002a2e425a1c4f9168619fa5d2c5b904712e8e10386c09743011400a8019173f067c0d181e7041d2e760af85b9096d2e6e265889c97330a842eb4b97840e155c2bf46fd840e1bf25cac39f090e2de25c9c13709ca0f125c8c0c501822e3e07d8122971b0ea42644b8b823611f241cc39f10712e262a68a28970f0e7c5744b8585b217f25c1c5190a5212ac3594b81933a1a025bfc25d10b316ec42c4b7d81fa18aa5bdc0ff02452de62a788388a7314e429b804e96ef0a645abc08f045d12e62db84b895730e7c55c4b4f87420e8c41b4b4985fa0bfc02748298c12181c25380ed105112e61cf84df097129ae15d81c90581236e15d82bf03de2a7233cc14d094d14ce2d388da878b12542cc822087570a0413f8ac4874b0cfc15c4391878a0e420efc5a305ba14cc2fb40b988fe13342d88557017212d207ac281048d02e62ee85570b62184c1f183ab004618540ef80f5099a11fc29485a30a5e02e433c849307c60e1422e83a48757155c266847f0a52168c2be83ab0925077e0ef8a6a965708ec0ef823c962705bc145819e952f2a6c2cb8a969097121c4254ae5800e009a561c017003610524a4c07500de0ecc38d493d89c21da2460c1cf041922e6100835690af075c18046fb87d60ea236dc6131312155c3fe46d18a3615f2297c07500e616121fcc53f11710c8629a8019003612aa16ac26f04ce1f0a169c4251279002e00583230f1617a438586d10d2a0fe4231846105aa0f7416942d588c2118c2f4870b0da21a5419082d38cae0b4c16a864f089614bc2fa42d5889a0b542fc43f986461e2c2f483f90c2d04461ff843313920fec23d844d02210fe6191878b0bd2184c191878b00160fe43bd877d084a1b44385855d0aae1e0c2a685e90d2a0b4c20c839712b22b1c225844d1625002e191878b00161e241fc86370db611643bf46db81021de2360c27302360d72350c3cd07290fe6191878715860c8c3ad84ef0b7d0c8e02b8b4f00ae002c407832307f10eb61cf83ac8cef193401d4669873e1082191c6370f8e0b1410a877304ce088c04182070de20d7c33b8759021e10e419143f980ae2caa158c4310fad015e577805705622dd437342b18bd2184c2ae861700ae17a415589411536215c22584430a621ab43918b12844f01d41fc40d989ea176203fc95909e21b6202bc07f0016015c3b882270c6e1d84040c3131181015e15887ef0102116436087370df61f8c3ea842501b2015a040c4590d821cdc37d85e90c2e184c2ae8b790faa19a4136808116ae2132334c43309150ac6158865d86260ff61628b488563002c03f863707fa17a43dd86a10d461c6438b86db08b2184c4c4854d0f821ee43db84250562015a1fec00b07fa01fa088c111109d0ff631b83fd0bd2185c22c8b670f750ff631b85e906261eec38b86db08b2184c2ae8b790f6e10cc22c87170d4209b40408b57091621321fbc02d07fe13c41d843238066031203fcb7b16ee01fa167c4ab0dda1452166c80509021fda09ac42501b30ffc4da80d908f501fe2f48ae50c2615345bd876f10161af435f87350dee1ccc4c4880507fa1fb43f082b107ee015e2f486170c2615745bc865d042a015c166813500fd0ac610a80d7059e031c4228511034a0ac202bc3230642015c334831312910ff63b787ed04da02045ab80ab158a17a430b86f70e66184c2ae8b790d7a0c84426844107f92dee5a58765084e16fc27687628113022402b8668969709bc0564ae588b21fb4572843108b21f2a572cb1d044d2b4e29a860c929302241fc847a8db30e5c1d843c7858a0aba0e1c5350955020610a82cf1291002e155800b15ca02043c58ad30eb61dfc22c861706260c84191878708860aac42b85f903860b545a583c704f21b621e3c70b0da21a5456183c695f3157c57c4b7986460c8441a42d385a62d7e29885f695a71dfc22c8aed0c2e184c3ba83130ef22b4c44584f516d9199e1658a128c871c34003868287bb157c30a43c796be195c1ee8667078e190a040c00b01022d3e58489408103002c5a7808104da09540058b7916ea1e545a0874c96f30204137800b16ef2c544a04081801602045a7cb750ecd077657786168103) (ReplayFast.packedGroup 6 0x1aec00280af0d7e27ec33f854f00d60a2c143867b0d1a1a8a1b4c005015e1afc4fd86a70996011c19086bb0cfe121c1b44ac3820e029a509c1f302f527ee00d801915f5250e33d868d840e13642bf43698d560e7c5bc40bb81760482023c005015e1afc4fd868300d6011400d804700321b0c2d283690d8e250c5c184cb09f613d433d867f0b62155c005898f0ce21b541438329048e05ec03481f503da12ac4a2854886d30da405786bf0036006434684aa93f701ac00b8019050208c2346c94309ea1a340358045008e15244fd8247049e0a342e68ae30c5527ee002804702f601a40fa81ed128b0efc28b494380360064254468d80d60a2c53984fb0c6a2e821b4c0050d862e0c03580450086005c00c8335067e1a8c183869f0466178c41d8682815f1a9c00280af0cf60da43468996924f056c127469b8bc617da346c25104de2f02057c005015e19fc34685ab0d06168434d89270b7d1a6e0028aca8d1b01ac00b801901ff09f411840af803600644fd406b800a01ac36780af084603fc2fec9270b8d03e65c185fc815f02bc34d85af0d7e01ae00280f90d2e005c00c8231052e19ec14c868104660b0c03583e50d4502be00280f90d2e1a6c05782170ce21a34361858f0b2e005c00c823306ca250a346c0170032060e1768232815f03e434b806b0d461a6c00b8005003202bc186867104660bb41b640af815e03fe07c869704a211c2057c0f90d2e01ac3518017000a006405786bf046208cc14c82c314261a02057c69b047608e407c869700d61a8c00b801904660b0c1ac8357015e060c2e340f981f21a6c03586a3128a1b1c18c868c81f301ac0218ac3002e03fc34780150d36084c35585bb0d46094c4a286c7063208ec04a80f901792b0e21186ab00d61a8c34d85bb04a600145618bb50d562514363845d00d61a8c34d83190b7603fc347821304a6001415085d10cf608e40af86b7175a130a5dac6ab128a1b1c03586a30d360c642dd8b818426094c4404b7b840e2d7e1ff858495c310e405f468d8d361aac2dd80ff0d1e084c03586a304a6010c00b80150476025405f80f9821e048c07e80f90d19251634d86ab0b7603fc347806b0d46094c0028945084610e45614945800a1aac57086cf0b42109c4a24ae181fe1a3c0358043002e00541b6863116f602fc0548ae1020e18aa4a2c06b0d461a6c35585bb04a6170a346c06b0d461a6c129800506b22514161868c9593179c22c88c892af084c1298956836b06d416046778cee00ba561c8d70d9d2a960fb834c950f16ec1098253062e028c11d418383f6056c00a80190996060c0ce8692928b094c1868944949b1544507468d857619c2311c0fb0151116e27c85d8835317844e6411f88b606a207fc00500121a6c00285bb0852027c4f3866c80d7001407f86bf00d61b1c34d8623023e1a0435584178852105a311c0050012108c20b84390d1d105e22e85b510a90db6021804708a62b0a1b0c5a50bed03fe07f801700320d8434b82e104650da600d8019099612a216ec2dd16bd0d960028ac886c31a6c12c85a100d61b1c4938ab681ff1a6c035869f01fe0d841b2868f000a1b3c361800517921a0c12c85a10d8e0c7c10b85b5002e005402b829b0476025434680c086cb001436786c30d8e16d40028bc90aca1a0a1b0c00501fe1b0c03586c70d362f24341836504ae0d8400443658d1e10e408f43618d3e0c7c10b8858823f005c00a829f018a030408f80a881ff1a7c00280ff0d062dd433640ff80d61b1c34d85b5002e001400c8a4d04621b3c12882910b3a2a94340406b8d36005c002801901fe105c1b286c306d20c2c311832f066e0ce4035836d0d2e08c41b0823286db001435585bb07e21a7c2f185a5177a0db457f86ca86db085c2cd8239090e056c26486b686d300141b286c301fe1a6c1b486cf0b5e2f142ce8bb486d318d4314436581fe18cc314841715c21a6c1b28bc50d7e00145e4868304ae1a3c543863317861a4c45b8251002a006419b817f06da066a1b2c69b01fe105c3558ae10c6611540028bbb0d9e18a45658b81002e00541b2860b080603041b480be86cb005c00a836506c202f25ddc00517921a0c10986ab0c6618a418588591775105e07f84170d352ef612c82570d7e2eee1d3868e882f189c00284170d0618cc31a86c30d9e16942d78bc517692ee6051841c882f005c00c823104662eec1b0862c81ff1a6c20b8bb90d2e001407f86cf159616bc0028bc5179223443614bbb802e0064118837304652ee634d8005082e03fc36785af04b216845dac5c1124f132c00d801909c2249a07fc339000a18d43158455021203fc3558a870dba1a025d8c4e50a652a1e00b8015053e02f2526c01700322ef220bc69b082e07c42b78573150e29325d7c59d0b812a1e002867f17721aec5d78bb50a9a011400d804700322ec42dc84870036001400c8bc909521a0c2658a870d7e192c5df4a878b7216845254a4d8d36105c2b786bb000a15cc33f8047066e07c402286b30a8e2eec5268a870d9d2eee20b806908dd2ebe00285df0bda1b0c5e68670882f1a6c022800500d60fd42b8856d02fe06ec5d780050cfe2f3c35d854d008a011c5dc8bb5177615245e484170d052f3e00284d70d15105e002867f090e18ac2dc854d000a0c2c5e786930c961b3c5e285a10476)) (q (ReplayFast.packedGroup 6 0xc6430d4b8389ae25325bcca8302f12da61948b6901ba210a5b4c27b045d2d3617682b89693146c2834a138496284c1244b47836e1452589c231045a03a45894b43845a2cf617482eb009d2cbe118822d094e12a407483d51627075c0274b0d89c22c32585c4f9112d2bee1608ae581be2c2a565c42d13452b061eb80ed009d2aa6177860894db1a9c17f860a94af18cc2b983370c51290e31a88b680271c4400386d28023004c0088496941f024406846818e0a001c34049fb8426094c11c499f848e2b0c12549458a9e1e124a1c8a70b7608e411d815f013e1d42463c75b0f061dd43bc86f50eed229e3ee8a430f4d06460ad84fb0e5213e439684cb114e0acc2e5803f008213ec2a3854b0c16064427c85d100b6017431488c711fe05fc096894491ff00fc01e8335067e0c02463c4070461229e23f854d096e22862db872090cb01ec03b819d0ba2066a42dc205109d214e02d805900ba106422b8b36800b00145a44851800a2b921fcc00507f114e60028538908b00145a64829800a2cf2380c00510511b3e0028b2e83c700140f146c7800a29b2030c00500c1017e002805e804f00140134063800a018a014c005005100ae002802a8d7f001456046b7800a295a359c005114d013e002804e8d57001442846a7800a2112351c00510a51a7e07680e105791a5e1cf88fe8d070f541ca465989ae2e522d7c5e70cb10d962148476869f115c21f89b486430f341df40f789de138433d814d0cf902ce0028029004e1a0c12580050b5e18cc366805f00c21b4c0598671069e03dc1b2868f06421b345b485108d1f071c0dc436d800a0db21b2c2f70d0608b2190cb470d9503de34182f7045a001434185af0c661b3431b86cf05ee018433080f703aa08bc1b2867d029a0fe410680e306f102ce34185af0c661b3431b86cf05ee08bc00285a900be02cc30680eb0d1e0c2c190866d8bce19b2347c0d1118d02ce07b80b30aa21b2a341c5af0c6e1b3c128828f052219ec34084ef15510d962cf83648b5f0bdc305800505ee16bc3308683169a18241fc83d70a8e075411645af800a0bdc330868304a20a4c13d86cf0da618241fc867d0b5e20b2341c0050cc2012452b89108c830bdc073860a8bb7039c090447181c203421f1c25911410d9624684e10a862adc00286cb0bca1544432830b0b5200a40138251049a1b4c18f83190ce21b5417380b281ef0014330884501ee114423840f7800a14d433e83650d9e167c330884505fe00a401585db0c1603dc36a83e3106219fc2fec5670991176e002866108a22112238c0050cc2211417f83650d9e14d430580f70daa0f8c33e86cd0b5220b21f1c25104ee08bc045868081ef18cc07b436d8a9a155c560867e86cb0014330884505fe14d429e83650c62182c0758369845e08cc14b815286cb0014013802910f21b4c330884505fe14f429a805f00c2009436680f7069a1b54107831906ca08bc11680dd02a6231c0d08b430ce10d9614c82970d022e8c33d40f785fe1b3407b86cf052618dc30580eb045d03de33e859f09c22adc1288b108167001403086cb153a1904507406b88ba11d200dc41f07c6107200cc283065229a200bc2830499005604f80b2800b00540028acb0d56005c00c86be802f108c0028acb002e1afa00cc42300d610a4347828d174d005600d86b300d600141b4801500321a3c146828901ed03e62b58baa803301ac00a836900361acc00280190d2e0a0413e80f68177159c3144019800a006c35989430d6e0da407c80bb000a006c35980190cf613944cf868a86230404053424588ce262205dc0bb0d9d03e6002801b0d6601ac00a83690daa0a1c14180f78d9e19ec27485c681772ea42e3404581920c4407b40438b4e1c0200ac369000a010c26580150b8e1b3a00ac04301f2006c359806b000a11c434185a7002a005c35585cb01760d9402288f904921a7c19a83230b661b1a022c06b008a029c122806501f608341c0436580d6091c1258333014d02ee00289fa808717f435f800501f212b4361806b08e21a0c00d86b30d4619ec1b48a850ce223e4194804506da1adc1238177041a010c31a86c70bba0d9442d40438086176c1c080fb01751a8e00280190cfe0db61b685d489330e3424184988d27119c20e40f9800a1a8c34980f90d8e005434086ab0236117423d83ff0d1503e60028693002a1a0435584710d061a8c1b480f90d8618c42ea866d08ae1a9c265801b0d6600144d186b70032267c33d40f980361acc2d382d906ca03e251ac33f0c51230e2f388c28d27001436785fd8bfa0da60028251146a1b3c238868306d209ac3514369800a28d4367801b0d660da44b1867e86d309440028a350d9e11c4341826f0d2601ac534833506d128d6128800508e21a0c00a868104da1a4c4fdc0190cfe250e35580050d4e0e7c51a866c86db006c35980050c6e18d436180b90d8d005e03588850c6e0db200ac06b0086005c00a8b410872031406080fb06da18dc09143698d8e01ac194869f0bd20da235dc0fb02411a3631a85d4895b18dc2ea401980d6005400c84f916250da6035800506160cd4363832191a60022057c33514d1011e16885f68037001405786bf13f619fc02383210d76006c00c854f06d212b428c868d0baa18dc3518ba112851a3600c801b06d212b428c80470642) (ReplayFast.packedGroup 6 0x1ce2432c12b02a51b4603c807700b202a405f46c9836e144234dc08f04651a262d687208a6705ac1234435861a25ba200ca230e31065603d87050b3e281c39a40af80b6016402e8bce81270cbc314407b815e1cb426681950e7214a42d1889b08fe100421a863d0e420acc38c81310156016c02c805d00f6190c46287090126056c2db847f121101ee2db807b00ee14cc38482970336056c48445338236081c139853305021c4455c871c8a6708b4161835e886b1004057872d032a1ce426685a302ae1cf431a8434880302bc39681950e7213342d18401086b1cd421a8a0a880302bc396847f032a1ce429484cd0b46226c09880ab00b6016402e82b30802190c46287090d12024a200c0af0e5a065439c8529099a168c44d813108021c6434d87090d920a04388815f0a661c72364c0af091a13f42ea469b899a11fc03d8077052e066c344c8a102b62582200c1310b4601ec03c829314de0e0c38a82c30d350656057872d099a055c39e82b308021cd43188607032a15943448718832b1464057872d0156055c39e805b00b2017432185a7118a21c438481310d92024c14581948127123401e804110ca024c4e741958e2202bc39681950ba6108c390809f14422602364c07b00ee17542eb819103351a2608d81570e7a0acc31886070c161a2416182ed0e2a1b2448187108d93055c39e80af0156123414088e70baa265443c819109f91a2631880ab04a217542eb86890e3209a4139825d0e1a1c243888191132a21e2344c05b00b201744ed82f70e22095c32145658c662442200c0af0e5a10d44b140af815e1c72191c09f042608f2057c0af09c60ffc191873508021c64299870909f21594344891509811a2602e83a88acb055c39e85190a52146c39c87310ace264a299c273005a266a200c3230e6a138c0ab873d0a660cbc2b287150a52100439c45338d121c240ab873d0c6a01ec03c805b00b2017405d83810e620a4c29986428acb0c8c39a86890e12055c39e89db0e22159431a82b300f601e4197871508021ce42d185e3123a1c341498a7907051a260ab8a430e7910060ab873d06461cd44ed87110aca0acc02d805900ba21ec52186430e12169c48e432389c6055c39e840106461c6449c89988647138c191440189c6100424685bd0d1214040ab873d0d921c4419a8bba8d931ce421981570e7a159446c468989c624fc4cc44018e320c8e13b8998815f1c7427180ae80db1b2403686890136025c41b40af8e3a0ffc0ad81570e7a10042648397098602bc388856508660ec4191802d138e1cd2200c1570e7a1c742a685670e6203ce1ff86d0815f1c740ab873d015e1cd44ed84010e321c2427580f30a9a2dea079c71d015e1cd42008709005a13ac219815b09920e5c079491d826e055c39e8a8512761ce416186330c1502be0ab873d015e1c742738998815f094413c82770e1202bc38c46698a3615fa2b2c25d04c2099438c870914861cd2191c43512bd055e02e805b00b2247432183230e6a16a42cf85650e0a26f448e83230e6a19a438c848d007e132c27487090536055c4bd491d86461cd42d4859f0cd21c6448e8739134224dc38e49a180f201dc211843513412476334871905ee24744c6c29116ad247619187350e0a10d42d4859f15550c8e33487190646168c2d38a2d0e710c8e15986690e32123401f803d00822f344c689cf175218dc48e87390a96024c39085b3064628a24e7c39508290c8e2a8873100ba016c02c86430c220a7c2ec84f906462eac38a491d8cd21c6431b87390a521c8414986370e72177403d8079139e24741bc49cf8c6e1ce42ee8a78931b19a438c8721131a21ec1498739139e177403d8079123a0e024e7cbcd00ba0ea45c4498d8e4216cc21c8705179a19a438c807b00f2016c02c805d0c862ba41cb8b89116e1c2409b826d139e1c4404f8213047a056c26285d1131a0e0a5c4c7210cd21c6431b85cb0e722e242604ae98e42117438e86690e32016c02c805d15d218dc39c89b5179f110c59b4ae988721c142118bcd0e3a19a438c88b70e1213ac5744bcd8e5a16c4390871d084a2f061cf885297530e9c472809293bf17a430a46698e421c74334870508ba277c44846698b662f3c5ec8ba90a9a184450386690e5a10042a8873113c2002c5e087148cd32f3c5d4828d0b6611744ef807900ee10e4061871d012a19a25d4c7350b3e16a45d4872d099e26f25d4c7350b52167c5ec854d179e26f426584e91751055e5e6815697b32f642d9872097b711fc25b4bd98e42016c02c805d08ba184c2f38b3697af056409749bd937a16fa5eac12902a51a1613a868490c314b432744d38b6a11fc2698860940f169c5034bd38a321252342c59f0d092f462a88a66979f016402d805d0e222b2459b4bcd80f601dc0d181290341088e0418223011e1c325e4c59d0b7d2f0e2d28bc2978b14744c74bc385b2084c1114bc180ba01041df88690cc124de03d807700b6016402e85bf11a2132c26d84e709e6094439687290e1224dc0d18711029a0964321485b8402216a5dfc4f50ba9273e308807b00f21004143800b139e0e025dec12d05812eee1418a68976b13c4479c02d04e623ca4fbc5a913ed2eb62708ab6905f13dc4174bab8a9a14440db8660975323dc384435586aa25925d3c59d15552e863038738972b)))) (q (q (q (ReplayFast.packedGroup 6 0x7be186825f10b906e60f781b8927300f449b8451108924de01e8a6d0c0d248e1f583be923b13e426149158ae618ba484c2650ee9240e2da861291d705b40cf48c383a60ae2450c777042e1dd243dc25304ce1d72428c1070691199e12e830d0ccd209601e8850896b11fc25a473d928a1e0a25ac92309691ce614582c1025a05ea39ac1090e311cc61a2872d8ade18a2394c1f70ae91b4612986d08e4300f400386c28e3b041c431471983ea02c601e80b08e2b14a4462470983021c2202bc21d00ad1c4612b86d08e1b138c4a647098c22002a382c5b705a51bbe0118b4e80af184402b408980e2022235ac6b50ddd1b962d486128dab12045a446d18b7628aa08fc425023d0b762d282dc87c716841f146bf87ea2bfa349c5bb161d1a3e2d988c28d1316cc34943918bd22bb21c3c387072119fe0f68b648cc304ac347465f807a001c33f43c5807a001c36a43ad807a001c35f42b38ede05bc3ff4191851a0a243b285ad0edd055e01e88ea8163001c014407785ce182a036c27b066a091a02ec15b11bd00f601e871c80b7169416c805984a62702020c319007f057c4fd403d80ee1ca401e81570d1200fc15986070c761c441ff80b107161cb426b83ac807f00fc2128720807f1ce403687310d1200f431c80770e5202c40ab805b00ba1b942bc803f0e6a1014441403f807a1cf42ce89f6807b055c32f873503220f143988689016200fc01e805d00820efc3308b47060e01621d6c721084a0eb232fc157078a1cc4412872d07fe02c41c5843109da0eb4390405980b6016402e80410812103459b83bf140618341198b470e72190c5ba8714878b055c036873903221cd4276843100ee1ca4344871900b6016402e83c50e5a1c8448d870909ee19e44358642878b197c3904191856625520abc519078a1cc436887350e42214c2d0870d0e0a13b40c881570e11214e2d684ed13211c1632f872c8da30f1401f80410a921b4431888528da301dc39480b1093a1c12344c6d10d120f14429c73114321c82344c689056621ec398806d10a61ce243dc0b10da2017402d887b0af201dc394805d0dc921ee03b87290d121c4627a8711094d214e31b86068e2301dc39484f50e2101b628e806c8da302c434486350da21c1620285d28da31a2405880770e5218d4325870900f21c14219838b17351a2639a84310da21ce42ce86888da31b4442987348da31cd439e85a90da21c34450859d0e720acc43d48a191421cf247fc45911b3110c23a48a18e6a226e21889f690f701dc39482f715a621ea368c73508621684368873910a627dc39e487b8e62286c3904853886213b449c85c6906714644a646d18e6a168421886898d1224da058c72101621b4439680770e5212a4388c05d0752198409484c48da302c403b8729094a0f1432c8730816301dc3948721084a02c439a84f50e5a16dc5e040b18e42109403b872900b6016402e85ad016213dc38487110da201dc39481470cc1209602e80410ace2752368c6d10c85064603681910e711c4626580b100ee1ca427b87090e4200fc02084ab0a320f1439885490e221c340c8c3ff0afa288c0c8854d0e321cf42b2863312e2189a388c5ad084a1b462d08b1c8163132c39686d101610f1603b87290a3214d41e240b187fe1c841cf85ad084a171c2df83b104a216843868825130202c438246d18b7a13fc39085ad084a132c03b8a050e51100619f8246878b01b439c419189e225e2023c5e3008d01ee16586fc80db01ec39a806d0e42064439685b70e3a0e7c38e83c50e0a10cc42943c580ee1ca41c2c4fb015d088e0478195852a08c20c8c15700d9062e218835a82af01dc39484f700ba19841d48832808f169402340af88720a842ec406d8e1201b4278871c80db01b439a807b80f6167405785f480f7016c02c805d0bc22cda036c06d080a01dc394870902ae1cb427a807b072e13042a687210be200fc02084a50a9228a42b3873c80f71c2438e807b15d61c12036c0770e521c2403680d90e5a055e38e807b0e0a10cc01683ff07622884390406d8e1201ec38280770e521c7402d805900ba09440ab84f50e5a259c38c8293050e190c38885b902be084c1ff8433005a062c0c4823d16a20ec40ff8133070a0e7403641578e3a1c241ff840102ae18d42e9415780ba016c02c82930c86169414387110e7a16d4005871502ae0dcc1b589730a9a155c3968b790985055e03b872911061cb439080bd8aae28a203dc43900ee1ca438e83ff14461c6403c829f0e7a176427a872d0aae15f203cc635074d01de02e805b00b201ec38289ad13c2190c0ab873d00ee18d438c86310e7221ec0ca80af170901de02e805b00b2226c32180770e7226b40ca807b0e0a01e45a083a70bae1c44368871904a2084c16c822280f326b403d84390e0901de4d682b30c160b0c43d819500f61c1402d805900ba226c3218077080e175c12882a117261c2203bc05d00b6016444d86430566182c161887b032a0644384813709ca01dc12883c480ef226c0c8803f02ae1cf44d682b30c0e010424685470c1601ec382807900ee01642ea80bd09fa02a447f80ba8323055c39e89ad0566181c305807b0e0a01e403b80590542175c2ea80bd032202a447f8246913726b403d89e10e0921ee159851910f614a45d0487b935a055c39e86310a52) (ReplayFast.packedGroup 6 0x2e1653e879496e305b458e4b658982132427b817892cf13b44b346778232046c33b4b4f8a5229f25a5c4f70985032e06380ca9693146441d4b43888627324a2c105058225140e481ba967b182c597c2fb07f12c8e1448b22964f2abc3a84b23868e0294126470d8a361c3258ec4f709892c4e137820e92b70ca415d443789e610dc4ad4b0f8666055c13d8331104a092a582c56b0ad22092581c27d14d100260038008841f13bc2e341cd8342067c0e6820e95f715b43174aed839a083256cc27d132116b62d6813c9583051c1184a9f8ae215cc4124a7582ea00a234fc14f13aa12aa15ec33f0c5d07961eb863703ca0dfc1bd80e7053e013c0e58a75057907961eb81d1009e1a7c0f2820c84170a741bd837d0416039c0274a61867218a2179c2f505e6013a525c5170df219fa44fc4fd113d28861778a9e9417282c3a3825f0e85282e13b82650f1d278622b86dc8bdb17b42f587a89157267c420c16b005120b63048607089e00120dec1c90379077600481dd063e1e4c18583130f7204f43f08287048e05d43ee861115de20b43ec48318c6e20a2416c5ef121920ae29b84f512b2130c491812d0a2d16ae28d87de8b5304fc11645098fb6010c3b241dd8c221f642f781dc85f3051c255413d827a142417c87928a130944004825904ca098c3be874b0eca023c413413d941604f43f182f914c22eba24dc40d04650be617c813d0fc616743ec849b001229f43d385290fb6110c4f0894105861df413d814704590be63dc813d0fc6126c3d382cb0b3a27843ec422b8366001a09ecac10b7a28843ed84e1027a08ac3dc82f905ee08cc047840b0aca1f9456283de85f308ac3dc813d14421f6c3ec849b0f4e17bc004877d05f209c413782590e961d943c989bb02d624cc0978335034a1f9428487df105206b452a83710d6e183456c86a68a13154428442f989361df411587b9027a28843ed8ac100122eb43f2863310521f7c41887dd14ae0be4097816d17621d9217cc1bd05f20eae0e58608845704f451087db09c216f400485a90efa2bec41585ab14c21f740ba85c70756023c4cf822b16050eae1d5823090572b04510882b0fb516a6135814389c22baa09ec49b0f4e04c40a1877d027a21043dc413d82862b0424d87a7001216a435b82f903aa04f43048633149516a60a18a210fb61384560849b0f4e16a4416860b0c662bb2416c77d02622c8a2d4c49b0f4e050c3be800902521f642f7826f04b21d943c98933066a1f942d4830b1155050e0048143027e1adc3b2882d0f72159417b87e5160a094413c8b570e952c1651087db09c22b0455b482d801204fc3b2812914421f6c2708ac10b7a09d441685c7106229843ee8b030452091c280871c96072b141d58b5695ff050c17e823295f7094413b8231011e1d2a525c7e50b52002a510c49b0f4e002451081470efa05043b2826f02622b040a286b714962c8c3064a4b828e1df40a0876504de04a42de849f10621f7426184c5149616a453087e5023a0d1c52e82470212029449782a894972d2c3b24a2195821f6424d87a70bde2aac3be821514422bfc29a87df15f61f742d58a4a95f7288457f854115562b0424d800915f604bc0b681750eca2c7c53080ac95f704b457d81bc95ff183420484aa95f701a45818b8c95db2adc3f24a2195561df45108a0b05f61ee41358aea94432aac3be83f91442129c17c87b904d6132c575c8190b8d2ba60ba816b09fd2b06004859f0b421f6c3be814715572aac17e82ff14412aae1198a7908160fe4306449b8012126c2ce859f0b421f8c3ed877d05da051c53c83f914dd2a8615f8a918206034253cc09104650b8e17282e3009d29be255839308121834536c2f105de013a516c60b0c0e0bc41fc4a2b876e213a510c04f07f22c1250dc2ef0d6d0a9611682a50465126e24d8a0b8996282c3ee8a1b07e7130c1f984c49437282c3ee800902da1d9427987c89417136c3e4449b893616f400485c10b8e16a42d58a610fca1f7419f8a5d02ea282c50c8825014a2b1250cc5710c5e0fc42644a0b867e06c448a8afb0749281e16c8a908937126c3c98259140e1df224dc2510012126c3be826f04d61d943dc816b135b0ca4123449b84a2002424d824b048e267c194808f0f7226b413a876489370944094816b09361d9413a87b8940f094412f82650f721d2c1708b56940b0e7c23387ca94070344027810305de06ac15c49f78b4616943c049e1959e224a4edc9db0ed213743f949db899e13a43b5403d807a2b024eac03d1625271e01e8b42938300f4597492f807a24ba002c03d00090fe601e83f88a7300f429c4845807a2112414c03d10511c0601e87008d9f00f436741e3807a078a363c03d0d8d001e01e80068d6f00f435b46b3807a1aca08ec03d023900c601e803090c700f4431404f807a013a355c03d0d551a9e01e86a68d4700f435149bd857e0ae40818470935b08c409f8026934303945ab499584ee10bc2e34993807a2c9a4c8c03d029a19e425483d5162525ee2d2805692e716e44e24971807a2cf24b7c1d703aa08d24b1c08b052208ba4b0c03d0d4e14424afc03d16e11c7601e824b098a1c74261495584ee171a4a2c10b154124fe0fa8178927704c40c249399272203c2f087f0927317742f387ee926f23543a2485d807a24dc49c82fd0d6d)) (q (ReplayFast.packedGroup 6 0x297e3088a5e807b075c01e435f80e201cc1af44b78a6a129a0b0c161096d277e2ab85b113bd349640188090cb21f5a691cc6d0f3134860a784a69a3f0ff439f4d099a121df2637c14d18de0dd40d14d1d89ae13643b14d1b8c72175268cc14d18dd345e0a389c0995f1f743b284d9195d34563ea8d138fc62ae43ab4d1198c6198428a4d0f869218ba686c2810ba92dfe186821716fd342e43e87b89a131e9c3dc8aaf0e95341e5d887ae9a0b1f6c3be876517621f7a681c7810a361e12680c7810eb6299c3bc4cff83aa18225e8c51b17a132be5d58cae99fb1d74388873e99f70954136874299a7189c2b68cd298f709240528c7a991b057c6464cf999e628a267bc97b0f0133d62ab880e99e7155c3fd4c6180ce3182678cc470a9e2022677c98f0f6d320664087ae9303108c4c04ced931e1f12311c08f053210e43114c53825200a2587cb0f18a515863e885610fad33ae12a8786847b1d5404f823c99d302941274ce7866e0ce44c94ce597d2166a0a2c541028a12aa671c7df10b21d4a670c11b0ea503fe0a680fe99bf153c3ee434980ce0d221e5c3450c5d0f261e483ca99bb019c032857499a718ac0fb8cd283df085c0f74c3381fa041c06149d393a630ca66dc81917c52f262d684cb179132e62f18cb8998f144433084aa918b23143b7472b8e56331c38d4cd9800e19f266bc7cd0fe6268c3ed4cd5868a18a2669c3470e413346351860a839f074c0e7819a999f1a9c3064ccd8f7e09ac3c14ccb836e04ba071c0e301ca08ba664c0b90fc52d4e0858b52998f01d4037871f073e0ec2662c07100e60d72661c0050c190f2e1e5849290cb071c4324cc1961e092234fc04d0d3d32fe13a82770e7d32f624f853713a908d6045823499771dec12c8790847b098411e4cb985a208541564cb783960ae265ac94d0fa93286650880c99670cf419d80069187230c0a845bf8b7e171c2ce877104f21d5a658c7c3139a1e1a578caf116c532be3b287dd0fbe1e4c0af8a48995b16b43ff85b90f3932ae3e28ca70ead32a63ac8ca7884a2242374c7a50ec61f3c3c886e90f6d32963d9880f0fc6328e2d9800a983330643e04c0b98161fe2580cb0110153136626861299431e7418c87c2903b207412f82630ec1327e0bc8c98993b23243cd4c9b8f360c643e04c9987e20fd42644c9784262ec43ae4c4b98961dc264ac551101d324e0db82c08d2710cc1cf869299230b844c64a5187fe153c5284c8f988e28a2646c39f157906c60d8800699171d743cb877519132ec43cd4c878aae134a0bbc177048d32162ab857a990724343c14c818f821e6c3fe86f50ed931fe4a0878298fb1efc1868798913317a422e8898986b17e461a8777139a1e8a634cc3518d21dda63cc5e901022d743094c4d8c2e31e46264c7b816220941264c798ac231d263bc7af00ae1e125b1cb630f6931d63d683130f7d31ce406859d101d31c63c5826b0f8d31be13e822c98db1f744ce875098d726743a9496d8eca25b43dc4c6985b21e8a46bc5ad11ad229e3d387930f720c344534c678f22268c3cc417182e2093a5ffcbff0ed1319610b879c98c7143c0f8851484e30964138874298c301942bc4c5f8a52011a62ec1490459316e3fd859f101931663fb85a70f0d315e3d183190f1928fe0d68514914328fc4504c55849e091c13f8ae298a70924123802702e22092628c3910f39188e06286230181313e3d583130f7931363d783130f81312e09b878898931854623c5570aa21ff2622c79704b21e02621c107104931062a7898e987f18d44724c3d85e62e6a61dc39f12e530e60fb8626986f09fc1184c3585a20b2c3bc4c338f5622ec3de4c318f6630be3cf87c510021bd43b84c2d89922f02615c4270fc52f965f287f70b46202a614c9710465309e04087c2984b16842cf878098471e5c132874e903f16e440f4c218f622034384876e96d72dac3c54c1f8aae1eb2453c793114e1d9260ec2f3046517062d685c0983714744044c198f721edc32c87be878f08541e34bf7975e2fda1a4c069069112e60af84b8982f002c608c9f7182130563d082590f15304e13d89b098231fe42d3878891a316b44684c0f81021fea425c295045d207e0af884a902b20543ce82530f85205640a881e981316b4604880c981b1dc4605cbb10f1130262d987e0980f2b6c2fb4c05809601341834bf597ea1e842dc880298033004601c59d0b4a1e1a600c80b0b421e225ffc2070f792fe656d8bf90ff12ff60f981b1836204ba5fdc3410686001a5fcc51b100d2fde30b86150aae2f3a5fac5b10b6a1e625f9c347068a001a292c8190a492fc62d685be97df1e0c3be87850cb21dea593c7ad0f7e2c9c3c14be98b5a2fa43f04bed8d6618325f5c27b04592fa62d685b70ffd2ebe5d78a5f0fc92f9e2df8be58b3a167c3fc4be38b5a2f2232ac65510092f8659085c68b530a5c2d44bdf94be1b6a5eec80f17b711743f14bd988ba1f6a5e7c45d0fb92f365e687e495fb2bf43a94bcd8fae200c565875894bf16c452f4bc1947a1fd424387f2975f16dc52f4bad8c1a181c173863a97572eac2dd85b90fb92eae3c985b70f312ea62d6879d0b761f82010c02104712e8608381010581133e08080a8863b16b42678bda86370c6c18e88349737053414782349727001c36648eb827e23aa5c4c5670c5d) (ReplayFast.packedGroup 6 0xb408d89529bff1d5c3cf87ef13c21f8a62bc2bf0572040c5524b6396c60aac62b4dfd95a21f626fdc79506321eea6fccaef0c2526963a589a50f7137de2da86148bcb17942f387ea9beb31740274b8f93921e92430ca7d0fe1031621c80c5018210540738b8e8a5714ac4304df38d0a1fc26f8c5a50be90e7609483f287330e641ce88369a7f111469f4def89f217526f6c4f914d137ae084846e90c723dc417833310c5378666487e491d320ec3e348598122216411981470d9921666f387591bd21f1c4748de10f42097402589710f6a2d8c10b88590fc937860488281123208c411784a101da1052474cde90f8e379c3ac80910096108c08d8de10f420a0411780050fe22bbc474880e9bc31f942118de71bc21d626f4c2931621379e1c280331343024414c8439134203126f2c51912c9378e17b86370c11271e11789c7012207540274de195de26726efc2d9135d011e3d480470efd37765ec8988933309944cc4ddb90322fc26ecc25d0ea90dfe0e881d706fd229641280b111490f2e2b783ca875b2e241a283ac9baf13dc33c4dd5867e18aa365c0070d95374e3b082790e8d374612888d09b9f15cc3134d0f8c6a343a6e6c4f91305372e3df87cf16f61daa63fcc7f10012cae0968178875b2e242b383470759006e01d864f0c8e006c0508b2a9b930814290857e9b8f0c3c1fe4b23905e05bc5a58b2302392d2e0b78b4a9b6713c43e9405d8f3a0c3402e401b8cae18fc050801a998b13b4277876295bf046c3a4493d95be24f43b74931926213846d9481b84be206a163ccc510b62134163835690cf13d443348a58c8622944af4dc5890217226bfcd7f0f99370e18683fc97ff097c2e349fb861a27ea42bc60b10ae181a0abc06500d2055c5c4490993b617020b8c34502e11bc63a7876917fe1bc43de481798022fc240ac815102e1e1a138c27112121d026deccdd1b79177e2ef850687c71e241f1879e9b83167c2708bf09b7f18f43144dbd820618ba6ddca710cbd36e6319882889b7136c2e34db790462fc242bc46b10ad36d650585c29b6713b43e64db1931e1f0a676cced0ee136be3db87910dfa1d8a33bc677076136b627384e90ec50d6608c83589b5725343db4d0f8ae2343a0e6c16f039936a616283569b4f0c441274da584ce1cfa4a2c5a51289368e18589fa9a830ffc08f847b08fa259422f8d409b43168c3ed4d9f806205fa6cec6a10a2d366e21c8b989b331efc3dc87b70ec212e43c74d978ea233c43e74d958ffa1f3c6c9c51d12992e1e21484d9170d2ca619a8b289b230ea44334a6982de0a2c38e8a689b1f1e94278875e9b1b35643e04d8b868224525caca63172936263e283190f3d361e1f883f5098136163fd84e30fad29ae53582c09b071e043ed87970e221d3a6c0c5510fa12d6e5ad87fa9aff2ec43b14aad80962ab26bec3ef07d625fa0d5c1ab057d055e433815710c6130a6bdc1e5116f18dc45b4c0d981a1fe26bcc7c9142e1f426bbc63700ed35d63c082130f2d15de26284c103ea15da433c4c50e321302014c4f90752219c0144d3b87de0fac2604029875200a4262403f8a52299a009c34306820c2c3218d3b0026197c01f895e9ae7200c3e387a10f1600fc3b940418082203a6b8cd4f1aa535be18882c0999333243ee4d6d8ea202e43a74d379a6e1efa6b5c2a1151512d62dc84b49ad3012c024854a8dd71ae4379872f109d158635886eb0e4e213a0f2c63703ca01da020c8010f121f143b880410f3d134e3e687cf0ac21d8c269879082ff13ec14b817e9abb35743e049df8626277a33bc67708f535966b288789acf1e945bd875e9acb055c45e4d1d9a3a1dac27887ce9ac70a2c5394d6197621e2a6afc11b04e600b405b4d5d99c207f423d4d5b97621daa6acc7d119e21d4a6abc25304b61d6a4a5c253129535560e981589aa7075c1844ab19562219267cccf90ff5082e10581e4988313646204d51867e14ca5cac6130bba1f145ca879e9a9f012c02485489997051c6654a33853228ca6a6c4fb052e2642519c971138e08bc0a7808b009d004e05888251466004a535ca6b0375352e16c83e484030c54100835c9a930ffc42d8584972b203c5ee8b949a8f1c143db4d458e0a1dea6a1c4d70fa93506226844b10b534fe08b84769a7b044c23d4d3b86820d0c1e2473984921ce41274d398c2e184c185854d0d8d332666487da9a6f02e43de4bb9851e26420f3c45f177105fe0a68d170346067c0f3817e98d731ac3cd4d358ec2207c3c74d338ff614d44044d3189ae20e2697c5190b0d34b62ca8c6f101d1cb619b872c9a571d644ce87a08d17001c3454d29854229ca673c00717e605c2438cce70c5514b6296813910e12fde3088bf699e310cc448467780e219da302c10b0c0907960f28ab292c70bd44b1481f89b2207a480c5ad12012da61758b68804316dc11d80a301420082624ca5f189131be2d9890c97bf09ec6374b0f8c222f7a501ca0301a523362d988cc940f09ec58745bf8b5a16fa4a2c5df140d22fe2d688be8cef003433b460580ca25120f2c60503c92c362cf8b0c8e1308743844ac793ee2b1a5f3c5ad17cd2e9e2da8b9495e316b45d340ad8b5a02b251bc4af19e11a162128a368c8316b4342437186e219022e2c5ad0b89170e2d685c285570aac5784815843a2052693c27b123d))) (q (q (ReplayFast.packedGroup 6 0x279a02bc33506521dcc02b875e9c5f102c306493f927e1302282c50512c90b2626c8b9c855f0b2406382ae954f0bfc5534e2d840e0c4c3604c6f8b1631ba5cfc297029a375c0d181d1029a2e7a715c6430f7d2b7e56f87b694cb16242c58a649c533444713cd3b06411ca639488471c4b042c2374e2389f6260a710c9e10ead34862a08d2096f713c45bd4e1f812a1a22707c6311beb18ac3148cdd1be30fd4237461d95de18726d1c6370c95359657780809a6713c409888f2841b0df41c181e9041933662c6883898bb163c2c582ae96630fc4084800690c3218440746cd976a1f1a1b0c7b50d9a2cc462e8141096e129c407851905a20d8262ec7b51662087462e880f05a2336428c836186c2203a66cc4a5094e34443768c9f86420fbc2884c5d8a6a12dc2528d110dda0c841f785448a07140c3fd86cd17363174699880e98bb1b345cd851918a71fc42f885e1179b38146f84b9b836e12945bf8321168d2e4e62984bf094d12ee03384ba96ff14441f7851496fb144428b83d1077d107e20c841f08ae2b420dac33b03692d3e10384e503092cde21c829f0bb12c765bd87c69627019c034834a95ff03dc3e64acd8faa1f3405c87ce869b0afc15c810306992ac63a089e10efd187e30f8b7c954f11ac3044a9d8f9629a65c5874c94271d043bc8b8b0ef5082e17186370415281e1408d17029a281c0538a12940f0a045098065020e05ec07a40e381c604824ebc1b7057d15ae09782b902b6368a077c311014e03ec07741f9800e05cc115856b03f126f625384a5029e0e4c02749938eb215443a94991993e001a0eac1d502a5257e27b89908cf7159c33d85fc8a170f44491850a923b2f643fd48ab959e17da196c32d000d152e025804905ea022c5cd854a914b01945584363901a1f8434487ec827f0a3c09f82f712bd066e31b88b2827f018c1ea89fd051e264c170806102da04fc111812f0a86143448e88ab0062066c1ba8363158a02ec452889e93270a3c4afc22d11b704fc030c05f00c122964988be680c70a3c58882f31be901860318061000d227e40687ed0f3a1ec43f084670721219e5668bf08a17142c260482588761052390c443008d1c063d687bf0f322dfc3a846d38c6a222a0d4c7e30fb2380c0d4877c8d971d3c272873e8d871f9c27287668d17110c0d446818ee229f43b3467d825205e233dc67f0a2d139e2738e188ce313ec534466d89f61a3232fc7a10f26298c2d743af89e2266c55383ae87a70f4c380461b8eda0a2c3cd4619868e001a2d4c7bb0ece010c3f344db869218a41fa862a824b1adc2058afe81ab035409280ee89a70a4c45144bb80d20d321b6c281045d0da6185868e846b1d4c36e879a838b16a448984db05da07141fc853f0122271c0c185cf094610520e2c6190b52244c30d81c506d2136c48985190c6212ec32f823515de0db42e6892d12320fcc5e68c47129a134a32fc6a70a7602444e7436985da07b40968a9d06d2024435341c589b618dc0e284bb05da173c2e5822d138e00c409588650a7606ec0f681a08c37136c2d4891305da2d3415f81030c36283c11746438ea222443e7461b857e040c2e78a0f0d06105230cc5a9122601240e582ce8b530bb44de86b7038e102c11944db85da182430589bd03961ada25dc2ed16ed0b3e17682ce878b186c2c8861886db0bb4116822f10ca0cde04882cf95422d3211ac2ed052e16a462e822f138e024429d88db01a2019408181bb1699067e31882931bc60bdc2b2819f05ee378c1498631113e0fe424f8234833f067c1be862b01ce2c1a0cfc339066e176c1c181d1041903de2d18b4e81671164040402b8f9a146c3e840078012264c503819f0056257c0048993140e001c07b83c501662c4c32140f78056257c004899304ea00ac4af80091326281c447868a816314d4167402b8162001c015836d19b22c7432f80f70012264c50384db0d1503de07b83c5030200244c9800704be22921b6c0091326167c503836d17e103de00489930976281c07b8009132612ec50385c2897700244c980070b3a168436180b30c850db60048993000e00ac05884cb09aa131432f419f833e1c82014c5b7097500962f38e0e80131a2c012865f00121a1459b4025800e0094014867a804b001c01588670cfa0024058802506da2e4c2fe8b370d96115c67883c5166e002400388251762278432189050da50db60128007001211741b68cf1078a16cc22e86130c3628a42f4830b0d8635ec33840258d0200943368b92804b00944eb86428cdb002422e866c93af001c01588670cfa02c42fe89d6804b001c01288251aca188a336c007001216cc1b6866d0c25093619a824c9c3b115c4ce4dbb8a9a2e72503c68b084a00224ebcbb10d9522d609b8184833f167446880f713ae0f1207bcbf11b76132c1288007004a20940588a070cf6067c07b864304b222d43694a07800e2c4c1318643140e1b4a4ebc00711a2275c13a88a584d622943694e1b809206bc4b04e1988622fc270bc959127f24fc2624b8b88662e2a70ac28b1515384e2f087949c23115c3ca4b8b87fe2e2a707c46718dd114e02484529c1b1ef43f38ac90f2d338667087c09c17248c2874e019c021d5a704c5a314f910862d984209c0f26743c74e019c021e7a702cb09101d380e3f184430fb1380620b880e92a7) (ReplayFast.packedGroup 6 0x31629a8013093e05f429c851900c2031424e8409081a176414681a901b6033c06a80e1867e1b1a06ac30301de03841a380d481c318bc1278a4b07da0c82062c013093e00cc29c80e1011a0a3406240e18026127c0be85390a6a146407080e4893f18d444240e180c206a406d80cf020e029c24f833f01c1127e31485cd0491041e1a386290c5e173471f40cf8ade15b45f9800901c2033c64940e7929a33ba072c06102fa14dc29a85190da6174c2548269035204c4094812b01b602a42b7856d0c4200241278ba101c331a407087830eb61d045c3877a8153145c1df83ed057a1c8405440db90021dc43ea8b870ead02a67238a1310e61ea43a28457171d004e00986350a3202a43ee87650f921ee41ff8e6e815314d429c817d002618d44558bab0066036c24f809501ca133c03080a9020e324a072c6e9084a279c3b387e916721ea206dc5350a7205f400986350a32039406d806113ae231c0738c30915722ac0d4c1a90f7122ae2868c3b017e115c3f48ab90e99143605f8425036502fe3e5874913c21e42009c17d0a6a146468e80130c5618a42a6850d1be2041405f82c1129a1dec3d285a505a222aa428c5a514f9127e0468ae0817f20043cf87710fc632343ea4013806605f429a830b1b4a02fc009832f0e5a0ce4003856d0c4e11541f68517034a127c4008d150f3d127e24f8e4119721d04214877c893f06cc3d3877d1c0625020d9cbab1a46319c20e89a3013e1d22009c0331b4a02fc5d5817d0a6a14646ff8013118e039e63480e18b4a22aa009c17d002615b431383ed10d2018205fc539011a01e421c85d3093e127420a8061007a0384073812f13ae02fc0d98850841b0a4c31a820c92d72b743a3876104c21e3a115c6f50f7105f60be853712e208ac380ca7700c108ae0be8a331a9a3694665806082fb28cc6a6896b0e0232f42e682930a6e136c1df817d00c218a43138517021608aa380cbfd14663534503825105261c02453cdaf0f491c065d586e9114e1c04212839f083d05f62b7850d02fa0184739c147025d346e1a48afa97fb379c29c4a33850232f4503cd1700c125ae29b8d1b12e228cc5fe828112d632f45034e7188ce1e4c18c87b89cdf13645114bfd9a3614dc4b88e6f00c206dc0a38a7717fa0d32737cde90a71346e29c8de90a7214d47378281197a346a737c85912722d8c5fb4e6d8f5a39ae3f480b30f7d398e1c18e6306f92ffe5ff87c49c8339043d243618aae2f741b04d2d97ba200467a83618fc61f546968d30859f0d843c540eb81d61adc0e382ce9cd30f5c1be837b01ce0744027467b8df219ea5b2cb7116c9399e17b813f0c1139960458d269cc707a4576496f811e1594148882d12de1ada730c53f0726113c1ec4e5f889e1adc29e8a3f035a2dfc1df40298a9a00a272ec0330c4539660478c368d431a8472c4e5b8886289a72cc6830a1d395e23f8a389cab165c36d4e539ca20bbc35186b70c0d39463058451108930ce046841485ff0bfc11740c38492030c0608c33011a048a4c8c567017628347218e350682264423783ed10d1393e21c88829c9b18c42e9418984da0622725c08f172138463e888390fbd36866d087e29b9f1fec2d1880e991f323c692436f926a0dbc5814d598ef20c643c54c3b9c221e4a512c4390542116a4f4ca630c29176e1c1837b01fa176a413c28b08b517b614b88268bcb117423d45978bda179457a8631155230ec6e784550b2e1fac3dd8e4b09f218942e9874d0846046c23d83ff0f95165e2f68af50bd6179455487c10b2e18c461d8dcf08aa35622cbc5ed0bca2bd43188c3b0b2e2aa42f587c10c5215347268625854237ba2cbc5ed0bca2bd43188c3b1b9e2aa40e2859706160cfc1a183410c4a001c1f8895913d217ac3c2879b0f821fd41298ce30fa207f42718d9b0eda081c1ab82c3144a18224f4c5ed0bca2bd43188c3b1b9e0cfc22a87eb0fb21e547258def09f20a842e98dfd084627a26e7c62b11e2373c1a180069c971d9c0e2877f1c962ec43f34e4b8c6228b257acaf51c96201a61dc5e50bda18c41d28c3b0ffa1e6c2f681c50f0a179455487c10c6228b43fa8e4f0eda366c3a987df15721f42727c20702be136412988b4987717b42f585e50c620e943ca8c3b0fd12aa6318807715660cbc1eb820a945b28b435b8541155130ee3ec87cb09ae30ea1d2c33f1baa18a41fa8cdd0aea07c41d282c105e203422f2c5e5101217ac3f84cff99fe1f2a726c7d116f61db26d2c1f302f932162dc8c848af716e425787790f162db42bd4d5586320d5a67fcb7b0ecd05660ac8d5519fd34de69b87c484d309a43a38da50e8109a6726826d04d21d82726c77904e61d6a68fcaaf1a3d392e2f587ee94f7147453d4e498ada15bc0034e478f8a1d5c5c587d494570ee45154e4599e21d2a721c0bb0ace2834085846f09b61afc1f8897e9c8310cc3a24a398b4e28e225cc4b90ef938fe5718248949f293c0034e3d8f721e4c3b287dd0dea1e9a71dc7db0f2e26743a74e3988b20e4271bc7bb06261ea271ac6290216189a2f6c5ed0f5e17bc3f54ac98f361f0456487ea87a70f4c30340938c6a024a19bc2ed066e060a465c62b0672001a424c249119603ec071405784a22c7c59087670eca16b43ad85a100ae2122719c63313d626ec718cdf10c51212621385ad1092)) (q (ReplayFast.packedGroup 6 0x1f9c2d18bb10efe1f6423185c90f292c2627a8a890b46110c3ed8b3b1369118e4828463004d2b862a880d509ea2b845ad468181aa13d43408b35100d1a0606a84f517f213e4584830598221a041828c0b08861f9c5d8877e971f1eec22187c4860b30441828c0a9613035427a84f9142b28543b88aab8ece03dc3b44a1597f22aac3ea8a150f892aae55584430f7628543e54aab96122aac3de4b0996122e3c5c58b9795fe1f2a5c7c74f01ee1d32584c0330e3b0a6438e40d595f62ce458484fb00662e3c5e687fd0fd21efc28e8443171603545cb8750979b00cc2cb854f0f822bcc5c58753139a1e145cbc4390532379c7254a37946e200a5c7cb0916722bec5c787fd0fd2110c4f98cde971f13ec51b854f0eda2ce403c8b5d8ea62e1c3ef4b5792821cf2584cafb16ae2c243f94b578a9e2cd259cc7cf0a9e1f4259ac7f501ee1faa584c0f70fd12bee400854f100d2b8658489e495bb13d4252464585ee398c11641db97161f420e0c57d0b0e07040ed86449587115c3dd4ab589ae10ac6378bf0955703dc3dd4a9587fe10cc3b0802d0db22562209c4c9049e15c430c42fd96c637da0a7c6b705fa1adc0a782330d6e053c22883f9082612aa52cc75d0f222dec3c749fb8b1216843ce87c313f61ec20cec77d0ef21d043bd877f08ae329a0a5c14b0339037606e871293a3166c64b82130f3507de0fb8c4289731dd43bd84b90eb526865d887ea933701ec23049478a3a310249bccfb0e8209843ba47ad982211843088ca5126e317c3d6877c926f184459a8cf691ef13e447b47b581f201845a381b71afa32cc0038ba114b91ebe13f8b568f5b16cc60b47a79676335a3afc3310666001a3a2c0950fc630ac4f3471d811e10e44d08b908e27040406846e18e3a091a307c5190c1d1b5e05d83351c851b3e1f68e2488c31e9423087a913e61e9a091ca251cb903061408a2508722d040478b77006603044d089d1014a0ddc0914463850205d4231469d84e6266a2f2c28114ea118e1238ac310f1118623187b50bca118422087a88bcb11143d44463887e1eb43d484430f6618c4303860b0f4e115c3d2846308721d1465387a30aca290c6dc82fb0eee1d7c3d783f917621eaa295c4f11445118e3d687a908861ecc31887a5087e1e9c22b888308c61e8c7218cf1126e215a231c7ad0c62174c27c875f11061eac61f8a5888c311843d186e10f6618dc21f86cf0f5e285c3d344618f4a1eb41ff84610bca289421c852b128e118a295c7ad1b1e359c1ff875f144614642af854d0d3a1c4c36b852b106a1eac42684f501b226e425381bf0532296e09481508bcb0ffc3a28e41023617943d34947884a1e9a230c55d08c2363c6b3446188c20ffc3d68a250e8a39044a3446388c634f2295c4e307fe216c6a485870abe195c29543af97a618320d3c273005a0ebc0d38bb494b31ddc6dc8d068f5b1ea43d687a50d0a1e9a527c4590b6209a251dcacf0f6528ce2748bf0943b2aac509c14700c119be27b88631775059e3378166937b14e44de49dd827e19e24bcc51d12f126563188628803716ec00d4955884a350248bc5a7147523a6214847a9157094c6aa442188ba1082442c2671bbd21ce0828dbc8cf7159c33d42458b66091241dc5e31439205e2d98a948e5b17a448b41e78b76079a296c4cd0a59082e1058d7689cf167c27345af8b6616ba390c5670a1d10de3ab8771086e1f52374c53916fd15ee2818b7e8a971d1c39f83fd0e8914de4aa87568a0714d43f180cf1016140c3ab880109aa14dc4ca87c48a6f14d406787e31016140c3ab842f100214e429b880b09aa29c42df8c01012230f2281c535019e202c40084d50a7230ac2a5857b14e2171c60082630a0515ee2a58535019e202c615880109aa2ffa2a5c5350f3e033c29a854b0c7a146429c880b185634b4669880109aa02342bd854d0c520cfc1a3846f07da1afc28b812b186e205a2bdc80b1002135467680ff102d152e29a88010a960d861b0880e8a970cd41e5857b15f6152a2bdc3cb066a0a142a5856d07da145c123856f825a01822a5c285149d0f2e034806508de0f2a281c54b0ee1133e3f784570fc502a622b83ff13e611ec22180a8835306a43f8417d888627ca067c01309f605f429a8519070a01840a084a9080a38545458bab053a033c400879f0faa1d5c3f1839f14b5033e5d5849d019e17843f487cb1bfa1f643a6839f14b112763bf87750ef61df43a084331c39033e2d2883b0f76110c06742cf8a060b3a134c61318f2307a083c51910c1004e009817d0a6a146468e8107100233d465a41079a3a24e4083826916da25343bd42698b4a17d422181a98fd202f43ec4107927203965e6878a808314d4009893902fa146468e804101b603944748535002614640be8d1d0082039406d85a51cb637ea020cbf5127201040d48107035209a43ae8b970f3109a655a857b0f0506a65fa8d72820f2d7430a40e59b12203a06dcd590ee903563c189e30f7d033e4ee87c4818b278c3dd40098c6a1cb4313862b0ada0ce400440a98f8a046c3ab4013802605f429c85350a32031421c840500c2033c05485cb0ba2041c3138629133e029c67383ed067e292a054c06102fa14dc29a85190da612a413481a9026204ac05480da819f15b45f980d50da606a406780da81ab172c2e88e3f0c55) (ReplayFast.packedGroup 6 0x2cdc216854d08ce130c0ad83f704a20a1c1498323050e1534261895905260ea4034867d094e14641f8892f166e0e6c3a0874d10a21d5a244c4a9025212221cdc293050e1534261815b06a214c43e4839b14fe1dea298c6351106108c2a68959072e0ffc31185310ec9188e2a684c302b6188c3ae8a7f0eb5188e1ff83970a610c8e3ac87e50f42298c1918b6a87ef08340ed854d166e119c4ac8397085a036434684230fae1d641fb877288cf10b410684670eb2118c369862316121d5a233c6b9085a0834233876d0ee61da428d84630da6191431187670b4e29f43b846b9925a10b410687d708c62202233c92d03b608342a6802d07fe10cc23346458c6a118c36985d30efa1dd459284231339188e31b81db0a9a25744238a57132a115453086228473147441d41fd955e11820edc6450472153c2168a370a9a076c57d89950616083431885d50fbe07f40cd888d053a2a9a0fec42d146e08e42a7864519c21d4c2a681db15f6211c22a81fd11d119162168a3703b6083457d86310872174a11cc42d146e076c57d820d0c62174c21c842d146e076c1068afb0c6215344ca830b0baa1d4432288af0d720a5c11c46b98ea210b451b87e903b62bec31886b9074a1e644f087dc8d7310b451b854d041a076c57d86310baa19144ca830b164d191612889950616066c049888d053a1e6445089430ed5076e2168a37041a15342f8864503b61bcc049846318fe11820edc42d146e08342a781db0e5e237403c82a1051a32020edc42d146e19142a68597012622bc35c854f041a076c477875283b715342168a37012622bc2a7864503b51cbe2a787530c8a1cbc0ed88ae8e5f10b451b8645041a1534049846316ae1182379c8af0c8a1fa4379875102361f7421488948de722bc3228597139a0834477873c8d73273439e464595e6110c2a787e88c3727344a28af288c70a4c346442d8c220834216846311ba10e42e9829f0c7114c62788ae688c718442318b6b1326154421688070e5e1ae4379855d0abe165c3ef8d8108ba0b7408844638c22264c2318b590aa210b4403820d0526176421181fd11fe1faa101c4f1040614c44b2446787620e5c26044638aa210b4308820d06a218e4231876d08ce2dac6868c9b1745119e2a884630eda10b46a5880688c7184421683510c72154410681810baa1f7c20b861a885b10b4231864508b2154430889931b0210cc6ae44638c8a083422c842d16b215442cb88dd051a3272216c551041a18dc44586110ba6108c256829f15de31ac3ef420d81aa0834308846316b218dc1d38993041a311c06a846316b218dc1d386451b02184427a8b5b09f215443ef85b308ce10b45558287122e0ccc5b585a718ed2aae3ef8637074e31aa48bc3291af5118e106855108c52126040846088c7083462383510c8a118c3ef8849051a29d41b4824690930d4456446458aa21faa231c7eb08b23632106c0d50a9a118c3188847132a38d41858645041a11bc48b87dd0f322aac1a481c50e7a1c443a881c50e7a1ff45168d9b1ab62122555c20d122e1f7406a86450f32118c31887e913c20e9c3a849d18c62067c14b85651bc6366c2ed4917841a153c3ef87eb0d0a2ce2457c7c10a9e1efa11ccba30ed5083627a84f90c8a03542a68463132a18c471a8847099611bc106823911031f443b187cd00562c1c3bd420d9cba083211cc4f90c8a2aac72e864509f213d464580d508c615344ca86311c6a211c22a864509f213d423780690c460fc418588810ed235d43c082550b7622bc11c488189960354231854d132a18c471a884708aa191427c84f508de01a431185bb0b2e2aac1f8830b122e1db43c28255042627444408c2c93a3169c2dd86450b2e274248bc5bb0902245c3ad85a71365245e240851b07fe245c03c852b0ef12c1e240891695570354231854d132a18c471a884708aa191427c84f508de01a4311820d12bb15344ca830b154e25746c14aa78f0a1db43cd82550426338a4aec54d132a0c2c4ae8cfd0eb525765d886818efe1d044f087748bb71adc01e85da841b01a431881c5154e257426d8b070c16182410682930bb5188e01986310f921f7c3b287db0c4639143dc8bb10efa1594416895d05261adc2edc1d10bb5188e3ed87650c462ec43be464588c603543188b410a9a03543188995108e0cd422a864509f20a2c2eb842316721a047154045813a0112340c54f13461f7a322c0d50a9a265419f8461066a0c2c340864515561cf459c8b350a9e2d743b64b359a3e1efa555c461095e13d44c38d1f0f01191642386311c6a335400383f1143a1912424c7f30a9e1fd2340c0d50a9a123442386311c6a335400383f10c8b13f42e4c97f00c1118e2318809146e13d45ad87d709f21dcc01980d50fe219143ac87e508ae1722322c439110e1c746b045c98ee602ac67887c70c6e0a1c6b083339092191419980e288c7202451b84f516b6120428d87d709f21dcc2658aef0fca109448b8b6b1cba34aa06ac0d509ea2fe423188070fea168c2cb8af30be9118e34080d509ea13e42e487ef192a01e43ab87710ff22ec43c487e308c627843cf45c981aa13d427c8aab01aa13d45fc85c90b1a1204570ca7d0fcd172606a84f5172e1a0457080d509ea1724584cb0901ee01e43a74b0980f21d322e4c54d0126118427a80ab1612))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63e272859f0c821c5c0c785c104f2098c13787030e1e1c2c73282f71089063e3208717031e09e4131826f0e061c3c385808f1a4d063e32087170c661cec2cf84e5156d041e08386ff0e65041e0c7824104a2041c0c0827504f2098c13787170e061c3c38582f712c608b44dd886514ea068c25e89608dff063c120818100661bfc385870990621c5c139871d0e051bfe0c7824104ce20c438b418f806e00e4028805300aa00d40838561099601cc39b818f0e35090638d824106e3109438f4241899601cc0378b2d006e00e4028805300aa00d408385610996063438d807300de01d44a483b109220e5c26481fb8a9a1602083c4f50e661c6c083843103f5041e27a873304f2041c38141fb911e1cca083c10709ea1ccc128827504c61c5c38789bb14ea068e2648b050495041e38d84f509960e5c399843100de01d41d840e58fde205c3f14041808203941b88a2508b61d6414e81068343135c50440e588721d64072810784821f1a072c04106e213e4083878b13ba0392083c1a103f60dc4020829d09f212b440787d70b4a041c3fd8d85031f14a44b2410783420dc4020829d09f212b408384a7031e0fca0d0c37100820a7427c843900621d643f28935034606843d08a6302b6027c37f8a810f151bfe020814d01c91bde37b86bd106d1b363148b290ada37aa362c29d15151b0627387d68c8f188c3eb42b18fae0ac4639880d0c4713b470c42b1901a0ac43eb84e7143a1fea158c80d0f1631c42d082b10b85185666886068b3305dc63d44998ece1dfc38487a8859f0b3c309434f923a11645ee80b90fd10b3e30a8e711bf5016e25b85350dda129464f85148083016c3c5877300820b3c1a780e581ca1fec4188809101d0d3e3ac87d7069e1f945c38802869f13d4072885913790b3e3e380410c4509063eb8aef19e1016e072805b059e203c29a8240859f016c6298519048301043ac87d70fca10943b984f107fe2e1c5a882411005016e3b980410eb21f5c3fd8929026e016c407873b0d8a1bfc01dc529026e169c1368499092a26ac1018a970b3212141c7803b044a0214323405b90621b32020c72f0f4239743c5877304aa1f5c3f2842501ca13c41ff883b0f8e081c02d880302be0e7c36087fb00820b3c54784aa859f1dcc3e3820709e224ea02dc83b01ca1cbc3d08e5d0f161dcc21c8a630fca1f5c167848d0b4e016c00584610fe20d3c03081b7108e36746198960908f13c42a68b1c9077039441886f28e5f1f5c3f2872f1be6200a397c72f01ca00cc21c828d00c229d40618247014a2c144bf83a91afa21a458948099b9e14a4430472f8872221c379c7d70fca2bbc70289b48d83057c12a88b48d732d8c6d4464591761182167c78b0ff613d4167438380c206dc2168b7f070514c603081b70d56275a02dc7c7101e1dcc3fd813700b510b6288851507de0efa1c1caad06f50d362a6842d1c1613020f9c2b918ae0d340f984c286f70ae419e833b000d0c8e18c8df681cb0c8c1bd80e507061f5c3b984f100fe20246c9880e870713ec14b87e50baa34944ee863881cb0c8c404880f0a3a165c072437b8646203c3fd80f70fe10c8e191837190061f9457787050fad0c8e3f88809064613e427a87fb0c8a14c204cc09d013220da07ec63705260bdc1bd838301fa0dc409046458c6e0e9c3ac877317621e2c14983330fca27843d0453186461f5c27c8773099601fc58e432380fe14c43e38323144a188e3eb87e515de32a20f5c8f7126a07ac0e643238ee60c8c3eb45318c6e222c59b85d30fca2bbc2118d2a86472dec3e3424187162b72106c7e70e9e076e4f08796827f01a4032846f1b1501fe09f854d041a076c191853100fe1f2470187b904821df44778b8b0e9509063dc87e30b2e186a03fc54d041a076c19182410a6201fc31188070faa1e7c26784250b7623bc43f8a251819188e03f81db0482188c3e887cb0a3a29f42d28a251cba1dea311c54d03b604fc191820d0a62191403f817d0c4519163dd87b7171e27ca03fc13f0a9a08340ed8323048214c405f807f01521eea03fc13f0646153410681db0a6201fc24ec7d5099e32aa03fc031041a076c19182410b2e02fc30d849d0c8a1d3403f8767052e23ac03046458a9a08340ed813f0646090429880a9017d188e3f5851d0f960ffc512852b0ecd14c642389950217042c6c3846e898f108c3e5874d11221eea233c7db0b4e1df21fbc7c90e9622443dc4305823623a2120c323027e076c106854d0736090418287b70e921f243e587d50852046c47d4305827e153410681db064609041cd88f7060a0fdc3a5874d015310940544305827e1d1c09f876109e21f040ed854d152a28545fc83048483211c4ca8631068a042c2ea800704820fc426343f788660ffc2a681db11ee046c03f87650ece115c23d407f88660ffc0ed854d040e00b403f852b0d822fe41858994864704fc216820d0f8e1f5c3f283ff084a0c8c1cd875902362bbc23d439b851a2372191c42d0fae0c8c3b980330fca109409f87c71012076c2a687a114c60e6c3ac871d16d62ec43fd8aef10fd0e6e12d842d0fca10944a94323885a1f5c1ff813f0f8e076c512875902361f9457788e8827f076c216820d0646290c14e84ad101e306c1cd878b027e19e46e78860873710b44078c1b0b4a2182191c20d03b6) (ReplayFast.packedGroup 6 0x309437586af05da0c444c6874f03b60bb45b48d2712b60ca45f586a7141e22945a643118d5e3094176859f0fb60d1c37585bd076a1c1c62d87090e9e27843cb88f5067e0c44127870b95060182384c2ed0c16023c425818300c221945a682bf0c422a44434846a8e0f3094176860b0b7a184431d46af8b3e30942de86af18b615941a385190dd620442cf87bd0fb630942c489e7012a16f43e689311346259c2e387f30ed2097c47687968e07044c32746af8b3e0d1c61286af0f5616242c586170722313c69387968d5f167c612858901221a9c35743478b3e2cec2cf8c250c1a0bdc3de89130f561624607859f184a183417b87bd00c2204437b86ff031e38ec13e816b068d1bfe2de893d0b8d1bde13b82750e9e063c3b446eb8dd61bbe2d0859f0efe28743f346eb8b3a1fba373c07f16c10cf619e80068dc7027c05a46df80fa150c1ec433d867a29aa35ac8050f0a09643cd468d8fc2115c3f6467f8fc21af43aa8ac5003e0d8a1accb1f0ede33ac3ce42d785ae0d62167c2cf0fb2179c64242cf859e155c0af8abd140a2e9a167c68f0ecd08fe03f82ce8133027c130823e806b00d437b401f803e00d404c41c1806a070201dc01f006a00ea32dc035003e28aa1ccc01f006a0e6200dc01f006a006a163c01f058d195e01a801f12a9008601a80208c9f007c01a885a83df00d400f81ee863700d400f831a8197007c01a80ca8c9300d43774111803e00d40884089803e0222113c01f044d190600f803516e5000e00f80028c7f007c31f4625803e00d441a45c5803e00d432d4583806a007c32b4581806a19222a0c035109914be01a864e89e72b0c3dc44eb87221182274c9b7008112f63b8879f14822002256c7c50ee219043fc44a39b5a217c3b4447d968e0f3c216434784960d1c1234473820a37c2213c87901ea0d1e1a380a6883731943d843cd8a2e0fb45be40cd819a28ea0aec15d02ca1daa1afc5bd127a17121aec2f712c6333a111c5410d6e182a011c6331ccd007e36f86e3003e008c21286e708ae106a066cacf0bde1fba03ac7db0e9e25443cb4073836e0182038c923157d01be6fc804080ab118441f8c3b0c25014e22b87ca80a313e42b384c302da018201ccb8b0f9100de21987c8803b013433f400d806a003400e884e806b1c7c0288053006e015401a803900de1ad439186850e3501be03a861100de1c1c111873309f201c43858473112d01c6111873300de1c1c038870f104e01d4308847280e301d4308806f0e0e088c39980710e2e0a74239845a80e301d4039873700e20c64129890a80e7088c399807300de1c1c27c84ad00ea01bc38382230e6613e451287030e3e00c420b81eb0e1d01ce03a806f0e0e088c399807300e2094414e828b0e2e0d74387407580de1c1c111873300e201d439d80cd0e6e18c431287030e3e0d7c47440cd8e76033411187330e4601bc3838a250e061c7c4f088f70e1d0336039805500a6014401c803500ea00dc2a68567019a1baa1b8c29d0d190d7618c835c844704f4111859d0b42167c39b870b143a1c9a111c42704450d7e22b872284472fc4276871a831f236c111418d85ee2faa0c3c03308721c7472e863711cd01be38d837100a2014c01b8055006a00e403786b509b21caa083c2811381033628e858280df063c0378733006e00e4028805300aa00d42b084e90b3e1bfa037c037007201440298055006a063c2b080cd026201bc1e6818c80df00dc02a803900a600d402881070dd6063c2b0807300ea01bc265807f0a361602037c037007201440298055006a063c2b083cd019a04c4039806f030e056c12885d9084601bc03a84c5072e0ec438d418f820e1c6c0c7873300fe13c429741fb888611f20c7c71b09e6063c2e0859d0b421cdc50e870a831f063c39d80cd04de098c13a870b0e1e1c5c0a380271209063e38d84f3006e015401c8053006a014408386eb0aa214ba066c0cd0e16063c39985a106bd03360668733031f041c01b80550072014c01a80510dd601fc03980750b0614bc28c851b0996129c39340cd806e00e4028805300aa00d40fd8561031e1cdc2ce80cd146507ee0c78737019a2f246e889c0831f07ec066818e83f7094413a822d05ee1c5a0c7c88f0e35041e0c78737020e07ec25e84a309d61ccc2ce86ff819a2fc2275c29308c61764239c4230e7611cc22e871e897b063c39b8717097a1ccc2ce82750b8213cc38d44bd831e1cdc0fd871703021c6c019871d0e062e2c2218722894713c438d41fb831e1cdc039805500a6014401c803500ea00dc0fd85610a5213942c341fb894607ec083807300ea12f4253854d0a32160a25ec1fb020e129c28585168947041c251856f0985128e0fd810715310f36275871a83f7060402a805300a200e401a8037079a15840aa8129031e1cdc083807300ea14a427281fb09850f3638581810dda128c0c78737020e01cc03a83cd0e662b742448519098615342c144a38946144428a856906410f362d2835f84de02b20c7c18f0e4e041c29a835f079a053c48943cd896e348429a84a51a220f3435b8cc286bf0604083818f00b61c9a120c05b0a6a129425b81c51c51063e0c0818f0e6620c438b824104ce1c2c01987088483063c39988310e2e13941af82c30e4601cc03a8d2f00e201d43068609087e18c4020845908f1)) (q (ReplayFast.packedGroup 6 0x17406d86191822005c24483930e561c1c33e817900de129c09680671b0e10142e9856900fe15246a781d701a20afc68785890b16015402045698ad2145a037cc1109120ea44ac854d0e4e16242c58b93080a174c2bb856700dd15de28c8c1112b215342bb863501cd1cae03480651b211c9e3b885a50eb51b763b485a70eb5076630681d90d6d08fe3bf85a70fcd00e601c874a833b1de43a0877b0efe116467840db8e0e08fc02e80db087206740cd857588ce08f611e856b8f2e169c3ba423d841a169c558419d80ba036c30c8439047e162c11e82a3033a17542d3863116761e5c3de88c9008108f602e80db0c3201841f9812902b6101c20181c5046608c416185cf10ba181c28c807f08c210e4205896b0b1208f44b585890ad6291c3a3456b802e36ac36e811b12d9102e3c78743187633c43c840db847e01742c48e4d0ba60104577863701b6071458d40db8ba618dc7268aef0082383402085890b16169c06d8616839707cc0db81cb0a8d08fe02e85890b1628742058707080a186472685d300b6010431b823e847b291c279405d83b6017462c823d08171cac254423d8e0e076c02e8c590726300411e87c30f0e16243ce806107e6056c096812913f629b42b5423d83b601746008c5900c208f41ce84a8847b1f841c984090d662b4c3058805142e18cc406405d8e4e076c030872b00ba00141198a79081638bc02781cb025e05b40ba82a50aca15d202ec72b00ba076c3f080610e4e163c2c4844f07e6056c0b6812d02ea1dbc19b879d0f621cbc20a808f04791cbe0ed879d0b12101c5e382310f860944523472b873a018202ec061073a10340ed87270b122f1c0c1823100ba1f0a393c1db0b122f9439387c300c2091420681471a2e0e4c614805d84a21c1c1f9805d0f611c9e5f28061048a10340a3839318391c3e50984a68aeb1e743f0898d0eaa2b1404f836287c32b144ce401783b6005c26587d309ae13c43ff86190edd07ae0a08060802f07ac00b8a1d0e4e118400b81eb07c215d4020870f0b123592393c01703d615d402083b50b12162c577871f0e4701fc309471f8a6a2d1c0304575802e07ac1f08da3099618c40f18d63145a136c38b80651c6a18642ba471788de001c61c862a8e1f368c1c287470f7213cc3db843309ae1efc1c287470ce2381a1f0c017099607ac1f086370ba634741f984890726103c359860a87c3005c26581eb0b12162c1f08d1d048201fc3878bbf0c6201ba2a5c46106262d9c2a5470f8e0e0a8a1f0c70f07c21c2638487608e1f132c1cd875d09e21e421f0c017099610e4726804103d6162c18c8d1d048201fc6fb41eb802e076c0f58c59125a0f8423387cd09ae0ffc3f98a250e9e22dc365c7bd02362cec47443e18b4e138c3bd41eb802e24c4265819b07c21b2c21c84cd125a00c414b89830c62010438784e30f921f3c20b81eb0f211c3e27187488d970f842658e4d0bb2225c48c804105321c5c38786ca8e2f13943b2470f89ca105c3ae43e18fb6132c0cd87bd038a11842c4892d130618c444c87fa802f132c1f085a3002e2f94608870f0f2e24b414b88dd1b421d3c2d187168e37368438bc9e10fcd1c3e5f28c11125a168c26587cd073600c4686828109ae1fcc1b781ea8e0f01840ba83f2829b023c14a814d046107ee05080a30069005e0ed801703f636cc3b741fb899618640ed80170fa6135c3ff401783f635340fd83e1002e16941c2877b0b4a1dfc221874117161de200bc3850b4a132c36284230d5e1dec3a084d70f06005c3ba87070ef9005e14e86af0efa19b402086c5084605bc43180171c3e1dfa357c3850062192c17c8bdf02fd07ee1f085a5099607ec3578293140d1c1e592899c83f71c1c21c83e10b4a3474357870f03f61d8a387c4390bca1bae27886ea8e1313c43db4707899617641f085a50d5e246414c829303f61bae05f87c883f713c41ff87610e7e1d9c08d843303f51abe3ad84f10ef50f861f08d43100119be3fc84e30fa90f86265861907c1052e0e8814a8c33018429bc16d07e50f863b884f10fa90be60a68b0b052e27f4208823083b716740ed87d509da076c2ce82f90eae0f843cf89990fa90be62ce81db07c21e7c2cf87f90b7a3004047853704a2098c17c82308a6f076c2ce89970fa90f860ed859d0faa10c42cf87f90b7a30041f087c50a6e023c07f86188a6f1f1421885368c33246c3b843e18b7a30042ce859f0ff209ec1f0853f958201821f0c59d0b7a300404783e100da210421b43e18b3a167c3fc83e10cde34b21f0c59d0b7a0f846004345868a18620e7c16b039d0f86047843685f305343b8424580c2051c25441ef85f201820edc5bd0a4a04f40ed8a1d076a076c37584570b4207bc122878b07c215342878b6a87c316245174245848a0e26319834791121824188c44f0d6509162c48419072e16841a385a11a8a1e0a0f7c1db0dd6115c2c48419072e107404a838907c216841fc853f0a6a1e1412286b305e21de43bb8311068e07ba122c5a103b614d43c283f90dd6115c2c48419072e1abc122878a8d5f1684228860b0c662fbc1a3c3470d2b13b43bd43478b7a2f842e3882f102907be34a8783104207bc52485c70eea056c128824a8623153439e84c1099613dc5f041db8b3e076c59d87db087e26d43e641db8b3e2cec2cf87db068e) (ReplayFast.packedGroup 6 0x20c400f85890b16032c42e86310082238c0e284610b1239aa065c1bf003e0fa2029cc61069501160df80e9003e088c3188e0f06160ee402980450a3220b41888233047e340c230851b0a421ac43f980cb0f79014e21c88d51b362d0411986dd0ad6207c14840458772007c074822303fe0f6c0df8e0f061618c41f481c508c20d2447384230f4e03a4211807f003e005c157804500a627e422b87e8808b011471542af929a1f22022c01713461f2c35287b70fa21d241db811b0afe163c2c58045055e193a1f4c23f08ce115c1e385a70fe61d3c56587cc878f1d043c183bb95960a921dcc01f01d2088c0df8e0f071201e412283350ae90cc628d87bc8623182450d860685231fcc2d38782848b18dc1d382908447088c07441bf81d2007c1da858b037e01045778b0f15de01042c4858b0a6a091203dc637165e01ea122c8b10a1d088e577801f0082162c58741fb98c6145425b871f0cc106fe074863103c628b4230819d143a007c0df85191c1e0c2c0ff84db1ac62d04074807f003e088c0fd87b70fa231043b141fb8b1a07ec69887de83f707ec3dc8c410ec9088e59a878283ff1ca470741bf81d218c400f8607087e06fc3f487cf03b727cc3ee41bf81d218c430381ff003e03a4318819d03c628b423081db0d6e06fc50e877d0f72383c35487d90616032e2c580ca83ff007c0748631033a078c516846103b61adc0df807f143a162c707830b03f61f2c3bd86a50f6e032e06583c683f7005c66c41db8fd61f443fe86850fbd0676319812482c3088c304412587120fe4228892481970edc1dd80170b1a162406480cb018e196c2b1816081d3076c3f6801f0ffe1f8434287d2816b0494030405d8b1a2e7202ac04d08a5007e0ed805d0fda018402e81db0fc2049c07480b5100a0ee41dd8055003e316427b876f0fa6300400b819d0a4a0ffc122879d03f620341c48633167907ee37385850d1207fc0fd424583b6017402a801f18b21f4c600819d07fe14943f08127016a20141dc83bb09ee1dbc00b8a75048a203437385850d1207fc04a867f050a092a122c633066a24847198ae314b9067602a805d003e076c62c80b5100a13dc3b787d3002e1f0c103850516f503a60ed801f00ba316460086b700c210240a240b583b6017402a801f18b213dc3b7878718020ed429a80b10e420e4c40680b508122b4a05ac6b314da1f0c32e87b080bb007c02a84f500ba02d421c80e9047d02d600f805509ea0a9427c86dd095e017412282071822005c1da80b50bae18c4020819d07fe16142a6807f0a1e17fc29d86a705e702344e742a58f9a169c3bd419d833a08fc2d384590f9a33c43a74245930e08f62d3877881d303a42d387cd0e9e09143de40e98ef61d041228778816b015427a801f1822173402e84f90dba005c05a86070c161464341841501d21a9c03f88811a02169c5bd87bc84671e142d387f4816b0184233823f182210fc72f89f31101017600f805509ea304405a888700b902d602a84f5003e08fc2e8805d08ce29d4123830b066a1a3c020407b8c120c44303405d88ce304431b83a70479007e02a83b5003e017403d84f50ba2172c27c823301690a4607e891103a21ada119c5e51bd210142018407122208bc11882f310ca134c11985430ace1aaa119c51507b21b7c1f488f0816b01ec02a84f500ba007c2f285cb091e15da03dc05d0876007a02ec01f03b610e43f087d300ba202c3f68b1513e5017602a801f0872287405a401f80aa017400f8a1d00f602d60c7850080f701740ed87e100ba2b1403d4083867e369c47a407b83b601743f6807b0b12279a03dc1db00ba1d5400f8055012a027c3ce88ed143a140200fc05d00aa076c5f284f70ede01ec3aa8ac500c2051c00f870f0462307411982510f860a9c161820714ea020c04a824f06160d5a041c1db0f86357c3e9401f83b61f843f68be500c2051c02a87d309ee1dbc01680170106024420681ef0a3214e440283bb07720a443ce8a751ce6007c05a825104e608b412387c305c20cc40de401f900a049c35e8095003e092c2aa827b1b610a4613086e280f7076c02e805517ca13dc405808f0be61bc4148876f0f861e740308147054a1c3c4b8807b0f611c3e1c9841507ae07ba378c08f0a7d17ce047827f0a7d017602a84f509f201742f986cb818239722f9c5e5057e179461f84d38082368426985a31c01134e3a787970f9a2f6457b405d80ba175c02a84f90066134c318871d0bca010457784d3038a299202ec0550b9a0a4c140829900ba123e42e882d0a32102c03f8017091e25343a4448f891e1f244f087ca891f005c4a6424599e210f45c5405d85320a4c02a84f909ea005c2f9805c81b70ffc365405d85321d5c02a87d509ea13e43b882930f8a1fe400b848e80ab005c02e80db00aa091438785d916160a4c14c85f30eae1dc43e287f90faa123e1ff8a23091e2ed22f9c5a30ed21ef43e683ff144617cc37847278b461e5c38dc71b0e9d0afe15f8da08e1f091402a80db00ba1c3c03083f3080e04a4118470f85020a4c2bbcda108720afe24e85a30419091602a82bf080a091215fc05d00aa0be4387851901b6005c1da858b0bb22464149806107e609140948393081a30a411981d70a92292c2a6856700822d8c6fb878f131e1d72037c7ef0b4a1dfa02ac3f3076a))) (q (q (ReplayFast.packedGroup 6 0x283206ac0290f76078c3f787e901aa189c315856d0e2e0d0c23086670dea1d34694876681ab033c3f487d900521eec0f187ef08aa01ec2a687cb084a135c1cf83ff16be081c10283fb0ced01ee31486cf0a1d00a6325876700f61f2c1ba87e909be067c06a80130fb20e7c199879502be00a4530850f07da11ba199c3350d9903561ba807b01aa0d9c3ca419f86ea1fa43e5807b00121fac06a879513d6294c3f740d58fd61f2c325876706ea1fa426f807b0666057c2dc877f08c6067c06a8a4886ff1fac03f84f11b250d8e27a84630537220c325829a8217042c05d43338f9601ec3f485b90666002422a82d30fb10cce3f583330fd21fbc52987ca8667087403d864b06660d8a1bbcb870fb101ee2de807b0fde06a41bac4f51166222c5df829f0e9a1e543bf81618fb219441f9407b8fda01ec0b043638fd21d9c0f187eb06c60d9e19a8df486c7207c3ca433389ea220c14dc29b05931014244429b89ea0fca105caa9156635dc02083d704160c2c19487950b6a20c452687ea851f1c143e540538e62189c029862a83f7366c54e41d1839210b2092c06900ca11ba090c6330c12182c090845107f104863198121024a36e4402860b0c120f5c166854703a22d4c6f88629065e1ec431981251be218a419a8ba90fda1f8434681fb12de1d54562833283f71fdc2f58a390f0d04964788870824318cc09286330c1618246dc8121100a1ffc243832f0fda07ec19a841b195a17ac4b78c590b3507ee319860b0c1236e409083350f3a1d5434683e10fc104863198e69100a1ffc2a7848702421e1c13d828f0f3a0b243b741218c6639a41eb8121024a1fda090c7ff0a321234235854703a20dfc0fd8121053623120fdccdd16a618b20fcc3ed07e219ea058c1e30a6a02c40a78cc315a60e4c17b8add0c7502c60f181fb0c6e02c40fc806114ea295472f8ad2816320343f68459016107ee29a836309ea2b7471381fa86c7300431d81e283f316843ba85a10b7a30043c585350b1607e43bb8bad0d6e1dfc70d84590a9a1b920fcc31f12021dfa086c0690ae62e32069c39d094d02c61da87550b12162c0308d390f6202c460085f318a102c650e80b10c32016a058c0611cbe2b4c50e87870c22078c3d884f70ede19743e182fb0d660ddc1b383750a4a11b4069839301620ef40fc810d012a0d8a1dac61101560ed440581e3143a018472f8ad30776227c0ba8707133e295427b82a8877701842c4858b1a710ed6055858918062b1403083b502ea332c4cf87b104f6309a1dac79d133a1f82199c99d0f390c0e14e866c84c3168c34287e6837f115c3a641978f221d2433387b681fb0a040c6863701fa065c199417f8c6e0e9a077c4250e9103a63cf85a50ee901763ea85a30f9901163ea85a50ef5007e5fc807f1299005e02280170faa06fc3ab8433003e017200bc045002e168c3e687e715aa27cc6d040758f2e168c3cf4017802e01d400f81bf006203a4022879f0b4a1dd40bf875d0f221e643a18b870f2501d60df804501d2007c1da806100ea033c5a38a3f0a1e318c28a8d11025a12ac1c9840d0812013c130899f050e0c0c02980ef049d014e029856d068909861408ac080eb03a403081bf008a007c2c4858b00ea09841408147158208b40488407081a175c34f83bb093e010457786da87770a04183863908020cfc0968d6f117909862d28bee80eb1d5c40087d50fc6133c565405d90021f543f184cf1345005e00b81bf003e01742d287830e821dec55c877c80bb01143ea801f100206fc6894017846e06fc022801f002e017402281bf0eae1fbc4f08da080bb0f1c2c485a30e9e1f342198da1073e01d200bc0e9002e08dc0df801f006205fc3b1876b0e7e2ae43b24017837e011400f858f0b12005c3ab880104c2057c4a787e2802f01740c08237003e16346cc81bf003e005c3a887dd13c21fa200bc5a5002e060411b804501d2007c1da85890b160eec31a804107b6033c287854d1bf10f6e2d18cf91b410eee2c684b911ca22cc14984fd019e14540398d1104621044255401781d201fc00b858d173a03a403f8045003e005c6ca8800869725343e7405d808a03a400f8017069601fc02e8801178a1ff202ec017069603a403f805c869706fc022801f002e0ed42c683bb06960f1c1ed8dbb0a250f6e28c83db0ff2299c2a6851687b7168c38d43c78fe6168c400434b808a03a41a88181046e007c0398461069630ba1ddc0e9008a007c00b83b50b1a033c28785150a9a0d2c5ce8800869701cc4cd41bf81d2011400f81bf05560d2c2d2878307731dec1dbc77d164a1c121a5c7d50693133c40083118e0a1f8a155c2990de106fe608808f0446304414c80cb89fa2372022c1bf003e03a402280cb06220d2c36e8831047a0aac3188e53168211842b588c70dea0d22155c0e901960c44155434b81d2032c1888439173218c4155c2ab00810d262d387f28623023c0c382238bda0182065c0e9008a06fc00f80cb0616088c15580410c6218ac22a84670622169c1e34311803e03a40df80450196088c1558041061618c4315846708aa1fcc1dd874e855706fc00f85890b16184411f845905561fcc6798612855716242c585a7190508f611e87bc8523118462783130479088e1858831038a2174230863100820aac63a8c4f16de03d2065c0e9008a) (ReplayFast.packedGroup 6 0x216006876704e6099c3a681870efd0206020846100de1e543dd808113be1fa2040c0411c6e118400687670f76081c0408da90efd0206006876701820202037c7bb008200343b38001046e0c64037823f1cba02065d1874c80df003402082370ece1eec12d85b500021f9c18c8bd10fd6081c03786b717460d5c3a682c31cba126470d81af18ad01be00680410ece1eec12d83190f7600343b3804100021f9c5e887eb040e2e8c1ab874d058610e43068ccf0a760bca017c001001a1b0c3ca87670fce165458c81c504161dfc3dd8137040e22ac16183ae802b285c3ec400d801a1d3451287e90f9600043f3801500821a5c3ec4015801a1d3405780010fce132c3e58d9b0c621fbc294894d001a1d3405780010fce366c31887ef0a5201bc226844b0c6a1eec3e584cb144a1fa40c086ad0ab615643ec801508be193c4b2401587fe10941cf847b0762044c017864d0b89003605580c50f96041c3f4800d052e175c3ec8081008200542a689bf0c4e115426383350d261e5200ac00113f21f9a006c0010fce041c3f480c50f961dfc00687d90102010400a89bf13f100561858335067e07f43dd400d800208fc3bf87e70f96041c3f484d108fe10cc03781810d5a1e541ff87d9001a14b41e48a09071a005404280870a5e0184093863e802b095c1098015044a045c24881c0801b046c1ff879504ae134423f843301562b4429683c9023e11ec1008115016e117c00641078f9637b43ca87d9082e010402880010fce1fac03f870c818b02ac062877f052e00c4083815f09f22c0c1b7893503d207320afc7e9018a1dfc05581070fb2057c3f781a900c205ac21341078fb21f2c08387e915721e520afc63101020102083c795015603143bf87cb0fb237f408387ef038a18c431b846100821cb43dd410780021f9c27184f908661ab429481070c6a06643dd4107808228a42a680d50981031606287e91bda1e5427c8160818b1f6400087e70d5a133404080410c6218d43f787bb0a52046c32b87ca810300043f386970f9501be04084f90fd201bc3e580010fce138c06287bb0fb20e7c34b815f00821fbc41487eb06ce25cc3ca40c580de07ea040c06f0f96366c3a685d5053a041a037c0010fce01bc3f786310c6e1f640208aef0f76287c3a68a250f961a5c3f4406f8002020411f877f018a1fa427c806e818b00043f3852901021dfc05c80410c6a0312040c7d9034e06543f781c50c6218dc230804115de1eec2d98080832b1f2c1ff8425034e06543dd863500d601020cac0010fce14a40ca87e9144a1d343e584e30d5a066608d8656832b1f2c0d3829700021f9c34b80410c6a1eec10285d917161d3438e808f03320652102c0010fce069c3e58697008218d43dd843914d1069e3e5829700021f9c6f787d90fd2057c3f7885d0fd601fc28d8b8282bf00043f38697008214a44da8b8308aa2612083cb8b0f7501be00087e70a52289c4f1804106e21eea014c32507b9004e3b3837f0f95000601480010f7618dc31a87ef002613d40d44013805200043dd86370c6a1f2c3f78041166e1d3421980130b9e1f640d4806f0d5e345c50b87eb137a0bd4048836d1bfa385c06ac397084101be01480010f7618dc31a87ef0352186401480010f7618dc31a87ef002606a416483f2802700a400087bb0c6e18d43e587ef00821b142ec876705260a1c1b5837300de1e542da84990e020dfa000c7cb00021dfc6a680130fd200043bf82ab0e9a0ddc3b3401b9a66041a009c0010efe0aac3a6843300620d4427a8b9f02bd000606a80410002165c0d080130035068627d8051019e04ce0f584a680371d3401480d5008218c40d387ee802700042cb802901aa010431880cd0b2a08741a883850ece006c26584f50fd2033c0098795173a153402cc0730a21006e0308b9b036e033c28585690ace2df2000c7d9040a1d340d087950052035402086310fde0b642d286ad0bf20b7454d844b070a1d9c3e584250001003e363806080031604331821304a60b642d28bc300b22a1c00781330002006a102c1a10f2a00a406a80410c621fbc16c85a50d5a02ac08d87d91bfa16ec214894b062a0c5c2fc82dd1536112c11385410c8211ea0d0c1a10fb1069e6a587668343042c0d387cb071606843f441a78052035402086310fde069c5a48adc834f087401480d5008218c41a887e9040a1f2c26b81a6840b153403f83cb019e0e0c66341a787fe15f428c84a516f613ec3b340d581aa18441a886390051067e37688c28027004c1c140d581aa1fa427a819f0a9a01fc55185350699067e06a87e90c222bbc0cf8671174e1e520cfc0d50fd213d43ec85b30c222bbc12085970c2503563ec861115de0a3a014c0290e9a035403d8041082e1f620afc1a70ecd00a60148e4f0fd100a63e58d290ece00a43dd807b0082035418c84df059d03563ca80d50fd2042e27a870681ab01ec02087951ac61d9c3e580290f76155c5bd407b80521eec03d874d01aa18ac18587d902161e545d187671c461b443bf410b80f61d3406a862b061600a43dd8d6317461d9a03dc07b00fe00a43dd8d2919fd035606a888308aa00a472784c681ab1fa43ec807b0fd619643e5407b80521eec08587e9019e03546b1876700a601ec2a684d9040e2d7c3e540539baa014a06ac10b01aa1e52085c4f50216)) (q (ReplayFast.packedGroup 6 0x44423d41a38f7e1fa4155878303460e1431881e31a3a01fc6e541a38d1620020ccc0010f7e1ee434287b6832b06dc53b8aad085906262d885dd0db5061e69d83a883071eb402041678d0a1dea0b0c20d0fb5057e2dd841e82ab24b44a688808127024c31a82871baa26b447c83f50e69041e27e86d710ad03963a1879115961e6206ec55f1bed006e70f8a5c802b057c00d880f0fc6041c2a680dd0eae10a400a879f01ca0e5c2e440158fc6006c00a80dd1c41041e00d880f0b5e005206ec01b01ba289469640dd81ba05540838b4081bb055414680dd0036203c0af87d50fc6109436587ad11f20254344801482bf200400d836082af12ec5be41559cba037400d880f0f3e16d449c8c0d100e2f6c0308c11001634e43d94115811211ea083c01b0c71037600d8015020e03743f180a90fa9037600d810701ba04543cf86391665045606e82ab022a02bc3b84115820e006c08a88010c72393a08ac7890426041c3e2825b0302006c4078319046e12bc25e4107803634b43f1810b0f3e13d400d8015166e388207cc38b0765037600d84f51a5903162dc89a8811b07b4595401f803e01c61998008803f0cd431a8df48037006c03887d4803720043ea801b018a1fe4271808d003d032e460837c811b006c06287570faa01443b8802d0ff2138c21983ff07620e5c2fe815b011a020434e87c4811b1dc43c48c4b0311006e00d80790f89006e3ea801b069101c6267831080370d443ea83ff144a006c21c877100661fe4495871d0f122ec440385670d42288c28c87210a2202342b383cf00e215bc264408d882a0184046812d035a013c26483bd075103163ea8757018a1dc400d8801170e1f8a00dc0c50ee21f5427883ff003613d43f183f3084a12241c580cb16a21d5a065c4f5018a0fcc39587d50ee213c403c839b0f8a19f41038de5094d006e27a80c50ee21f5423187c505561d5c00d8dfe818b13ec05787e306061272006caef0132031428e80cb001a118c00080dd09ea382459d40dd80020264062851d00fe165c088848701f22a22065c00d15de18d45928455176e118416885a501322a4c0624099801a11540048aee801b000422b800c802313d42b38b8902ae25644dc8aa31246143c37c8517105606e415e8178801b0034008854d09e6041c01fcb7b0f91004657784f3001a041c22a862f06162214592801117460aac3a540118002178459d85a30a5217d400681070002178457784f3167620f459284e50a5200442f884551c06111c224803f0a9a18bc1858099135e094412d8273187606fc06080ca813300042328469001a041c57784f305860b6c06e852f1876160c2dd8b7703c2026201fc00d020e00fc2794099813206fa006c00108ae0032089c0df0e25003608a800d167613ec00085e109e617c47018155019e19e40894155800204540068b3b02aa2a24062415589f616940578b2515b2367a08fc0cf094d037616182cb06da118419f88f501ba22f2006c00108ae003208bc30b0559045608a82f91676000408b843d15de01444f280c4822f04545778051018a01fc2f882f916762fe424085de822b2bbc02880010bc213cc30d8b2482272734592411181861f72083c0c30ec903e600b850681d7000c0b340e79b4229f206aca530f9103163ef80c388ae000205dc0e7129a1d8a043c8311052021c05d85ff0a6a1a9c29d835d01220e5441240bb810e0bdc05a860c80c736e4414883100c62eb435b81af14420cdc1b580eb123d018e41485350d4e14ec588809100c60dac0c188651699021e0438db9106202ec40687d70f161f942d08906817720c405d87870ef61e0c3be8b25156902ee06180c5017620c406a87e1004a1fb206ac5a114e102ee41887ff0f9e2f3c3f989c3087e02ea062c831010e169c0628bf10ffd03160438831018a2fc43e940c590621a5c5f887e0818720c429240bb9062021456984ff0d660e4c0f581c28173309462c40879062132c49880858a6a12dc25283930d6610b456981c70d6d00be22786b714da280c0d540138fc61f6c006c0f70fb1000600087e7001a1d9c01780850f76081c00987eb00fe19a2009c00d010a005400987ef0c62000442e8e530efe16a42304085802a004c3f78db9001a1d9c00087e700261fbc03789a10efd01be1228de28027004c00a806f0c6a00343b380010fce0e9c3a680810efe09b454284610126159c38a87e88103002431a8463008e13f405d833903f211ba037c7bb001a1d9c00087e7040e14a401789650f95004e0068012808f18d44568bb708e6024a017c001001a1b0a00ac041001a1d9c00087e7002a165c49c8b19106207143dd86c30efe04dc01787e9190e1e5406184fd073500be58c81c50b2e394c418858b001a000405b802f0d6e17fc30181af01f211f4108815503b1005600087e7002a1fbc2948081008e1f2c0308041002a1fbc0378aef0fb216cc69c40818f960ffc006804100021f9c00a87ef01721fa436187670d5a1f645778a2915f2157410186cb02221d32037c00d06fe1d9a00ac04100de20c400a87ea80df000400686c30ece1f9c3dd806f0f2a021404081c50efe04dc04380c38e9a23cc3e540b7838a1ed4030853d02ea06dc5eb4087808200343b380010fce10e41cd828d0fb21f2c01984fd176210940618a750fd6025405280d50345) (ReplayFast.packedGroup 6 0x3c2a6800100ea004403081e10002003c02a8015007a020c0048a63008202642f088b0807b005404c801100c207840db800f0a9a01545d9803d0c562e54020403d8022018453b8971036e2ecc00a80010bc2324c01e80df0586015407685190a720f5407b8415011e03d207bc001002a178421c80f5857e17da076c01100c229dc17481b71766005404c8c9301be03440338055039a03b42118439080e173c2e583a90bda08c45ea84c50366380c4d240ed802201846498001168e29dc06f80d100ce0c8401e81cd00aa105404780f702c1020e6498a7701be044a03ac0830082298c5778a00801f0044007407394fa0002008c06100aa00441978a63106224e40208aef1a71004603a82b71522012c216810300aa01cc5be83cd0976020c0084075861601540008061036e01d43648b7f0a9a2fec0208a630bce187203ac06113ae06dc03a80010a321a8c00a80ed03720cbc17286e90082304472d40ed80c2275c35181b700ea00046a980ed17f615b41e680119ad2033c0d0801081db005404c85e100aa01045318d38807b06dc01e847c8127059c3be40838c62394a03ac07505c2275c03040758002071400a85e10616015403089d705d614c42a68073068627a402040739c922a9202ecda1078e098402e405580c201d4039833f012600bc02a810b010603d407688f510e611c2076c0ed061103d6039833f01ea03a445e410b94ee06dc437407580e60cfc0498075021601840708a77192606dc72480df174222f4089cd530329042e030807300ea0cfc041810b049e05c4541873901be21cc068410b80e60cfc0748401051a029c66e8109057903a609681131505020e0398001002a1784049833f14ba05d420080f5143237ac14681c11baa020c09585cd058635c425389f7180d01d619f8631132a07fc0fd8e530ae237c46f58a5d0c0901ce0398060807f00fc3b2407380e6005400080410bce01d4577810b016e06dc2bd80e90a8902de587804080eb01cc00a81c5000201d405b81f880eb000402085e7175e2bbc69c86da80e701cc14388f9135a0ca4030812d15060b045d082e501a101ce03a85f100020104039834f1a6e18e42218b411ada046c1b28cc881f725c44e3407380ea17c407d80cf00e60e0a07dc5f1008201d431c8d631a3a03ec3fe89790f9d03ee020800108b2062203ac10b0002080c03a89f714f901d62f880fb0c722d042f24073819e01cc03080751ce503a60748578840714643da8ada8403009402041ff8c623752074c33b01d107ee318861503f507f655082b883f718c41d240b79bda02da0fcc07f0b7a07bc2f385af0b7a07bc5778b0f1bda34120fac4610f6107be020880c83d3023c42541af8c1a0ae40d786b6836b18cc52b88f11195055e1738633065e2edc314861f1be101de1738633065e01dc3048cb70d6d00060ab8001036900be228802e83c329dc5728c9283b3037c06841ad866a18cc1268109035907364b8839303dd072e493831c82af055c3f741c780c205b42648c990751000600086ef0fd907061bd811382260b020dfc4ed117d06e6195832c81f70ca44548b690e26210a071c27b0ebe0de407180fb198106d63e580010c461fb20abc0010fda167431187ca81f3206446840e983e207d40da82b90226093a072c113057101ee53d880480eb14542888c6107de1c62037c9dd029a282a02dc7750b42188a01dc4db03fd00b603d80e90f2201bc03a80e50eba016c3ba802d0f2e13c43a18699007500b63c8806f07fe016c3a1843309ea03943ae84f1005a0fcc07c848880eb1dd4072875d0f2213c43cf863710521e6c03f8bb10f2e13d444183f30912103c1c9894d0d66183a037c0e900ea01bc3cf407581d20ffc02d874308660a4c072875d09e200b403a84f51a2e1b6449f40758f2e14a42f8807514fa0002074c05b0815039603d80d989f2186203dcc3b0f26039402dc07b02ae1dd406c878f00b6173421c88a30f3e06e427a87970a5203a45c241b982ae1dd406c878f00f601e43d0805b0b9a10e4451879f03b21e620abce5d011e088a06cc07b00b6173421c80d909f6116c3cb87910f3206e43cf86310f421a5c3c940d986a201ec02d85cd0872055c06c8799038218c40df41c18f3e384c5a1879482af1e5c0ab81c70f3d016e21c805b0bb1055e3ae807b0f2e322410e887b06a2081c31881c109ca1e441ff85850a9a01840db81570d8d071e709883c80f70e9c21c88d50eea366c3ae85d704a21e3c2e9807b0f3e081c0e384f50f2e2ec43cd8e531c8607020e3c4fd03c6071a03dc43911aa1dd41d381cb0f32073403d81d9817a1e4a03dce130f1e1e845a1807a839b072c21c85d31b3613f20e5ce13087223543ba83a70f1e174c27a883d0f2d071e03f8a5883831e3c0e3877480b70a643ba829f0f1e016c3cf8e130f2a0b64074889280b7016c14c877505421d7421c85d31c9a1e843cb8c890382072c2a685570f32130c0468510839710e4726865f0f29070630082990ad610e4726829f054214ec03081c114c6072c005878c80b710e472687a1053e0a8414c85bd00b61b9c52c41c78d721e320e0c7990ba617647268637054206fe3d0878f0eba155c10384d916be1e420dcc0f70f2906b6718892083571e1c2f78a390fed06a665f8dd283471efc0d181a78ea21f3c21983ff0236)))) (q (q (q (ReplayFast.packedGroup 6 0x3c23088bb002a000c2d28092817700fc04dc047001e026c23040478f7e1ee42798d46807b00fc01e80470f7e030c6a34047800600fc023408380822ebc63c403d8006003c230877d0e961ee401e8764807f000c007803f0082020c27a839b07e612241c580bb0efa152c3dc40bb806e010405d87470f6e1d84384889c817716cc061800f1091020e01f800f00061184041877d0a121ee2041c00f08c201042f48003018616cc00582910c2d00fe00784610002000c38384f5007e2d04318801500bb110c563403f8e0e13d42658003001e018453a899f0b9a390c01f810702b21adc09781c9075500de06280370e9500fe03f8bf9017500e604180148007039c02e8597007e003c0018041175e2c5c626400380ba00fc00080d500060054006844315fa046c23b8429006d000e02e803900fe00fc06a82970c6229cc4c185d70996108c41685190152030c0018642815301fc1574003978206042cb821d001e118406185b714620e7c1d086a50fa21f34076859b0432086c001866b092a372409d4039807e00e408880a8807300040778015088600fc07b803901a903de077801501061a14214874881df017401f80ef0076003c077802d00ba01fc2cb82fd008103d621f8b8a81df00fc00780f50c6201040778baf1cd903be00080f50c6203ba07ac03f1a1a287427e40ef80ba00fc2cb800f149e0102076c0170da90176007846100ba217431880410bd200fc5d78aef04d102a66cb87be8107110c006808280bb0054073803f001e1184000805d052e0a040cb80a91c7901760768001007e284c00a8443001e11842f1805d13a503b6118822d0122003c602830713aa0742073c71d011e088c01940d982321c0a045c08b05fd01d6016883f008100fe0738075001e16f43dc80d901da07bc3188e4300fe00fa076c07501b21d9407680c10e9503b63dc800f1c5a1182073c075002a1f2400680c10e9610cc1fb40db802a110c007864480eb003c0608461000201d406780db05f213d412080150152065a06dc0cf005a01d4007846101b6217431880df90fa010206dc0cf001e118400085ef01820054221872713a5033e06085e480eb030403a85bb0bca00b2060c0c1024501d603a80c5885203ba03ac5e5016e00040078461005a027c3a38753017e005450e8074817f17bc165851d088617ea05bc9e70001026e02085e906262fda04ccca30081025e31881e2808f011c0d3405596ea0052023c00f08c2011c3b2877d007a1d2a023c001001e118434287630e921dec01ec2c507c9004e004803d0eca011c41883030025011e0048237007a1d940078047019e13ec08f84a51a220c841f68d1a808f00f40048765008e366c3188012808f1ee40078461061a1f243a584330236097402380150c6223847284047813203b201ec0090f921f7c11b800f08c200f43dc803b002a380c11c403b801e18c401d403d8eca1f7c000829d0c6a01e418185d50e961f6c28d80471c1e2744185877d04ae00f2023c0e7002900f63ef86a9001e11842dc8217174a08ec0b1816509ae16e404b809b07322712004c03d008e11540078461001208aa023c00f08c208ac01e883100f21d2c3e48e03139100f60c0823700fe32ba007c055002a003401e8047001e165c05b4055807a02fc02a80471756003c2cb8aa903ca01fc0208aef13e900f605f8055007a011c00787c11a6a1efa05fc03d008e01545d580c5033202fc06f8040818b031421c803d008e035414e86371aee176c55940d58f7213cc3df874715961eda062c055005a00f40238bab018a005406a87b909e603d415080db0e8d03d6007803d01aa011c3df87c109e6175c31884e881ab0a7445140c5807a011c00785f103320a743628a11191e378205bc0b7017f011c0078635065e37d201ec03d01aa000405f8e09002902fe0e2803d091a003c06a807f017e165c02a802d17060a94062877a81b710a442a40d5807a003c03f80bf008e28f428d84cd1c21031610980c4817f011c01e800f0ffa146c3e784e3008e003c03f834a807b0d4402385bd007a07bc07a85bd007a07bc00780db002a02fc06a87de817f16f401e81ef01b6005407b800d008e0154081838517560b4c05f410380021a143b185bd007a07bc06d8015001e251c3e840f7801e01fc56d8b830f99036e1a8800f00aa00b43188a2d0fea1f6c40f87691b361f3406d874e81eb068c3f940d39a06299c3c0404781b203d428c804709ea015406983f30e5605e2023c04701ea1464007859700aa00b456d80150c1201fc0008631008211644814047801e03d40238adb002a1464536844f0c0e01540168631008216d42cb807f13fe0002023c0f50a32011c06c84f5094e074c069815081eb03d427a804701b2015403083f302e612241c984050ba6176407b82e306d62de207bc0f509ea011c06c83f3091210142e9839300aa023403080d3001e03dc3188d4f1ae207f207bc1f314da18e207ac04701b2003c03f8154808f01540078597005a03d402380410b6a01fc6fc40f581b2015472e81c5002a0004007807f00aa00b400680f50a3a08d43ef40f581ea1bac05d40f58e7e27843b240ed8002110c04140df801e165c00a800d0e45020e23a847707fe2b7a03ac07f0e9e1d4c3868748807b003c2cb807f00aa0c8c01640119c9e0a8c5df400f80aa) (ReplayFast.packedGroup 6 0x1fc000801700120304001803d09ea1794231800f8082298c4ff400d802e033c004c0010006003c2308009002a20c40bf804700a201fc03a40098076003c2308045001216c40ee4009808a00440098181095e003427e801f002a137c00185bd03de18d4004802d00e229443ef401f802e000c31b82f7029e182a006c003002e066c00a800d08c612bc5d78041007a2432009c00f08c2004c00f80410b62077400080130402007e0088003002e000461f86850cc9004e05584af0006005c02280530c6a118c009802d0eca01b419a81931bd2007a029c4af01560104029801515de004400084431391014e001803d001e11844188051005a0c7c62440518006005c07e819a808f005c00189d108c5011600880c30e09005e0228003002e290c6f688b7008200b40288014802f005c1288011008a000c1ff80470c6e05fc01b8079126e014c577847b021e024c185817700b9024e0018831008201fc1e2405d81960e02029c0990005011e023800f00a6118200bc047001e118400b8053802a0174000401780a601e421c8423008e00444968003007a20c4000807f0126163400b846704660ffc06180970b4e1d3c69f809b0a32148428f838900821a244668af9013a158204dc03d0a0d025e0088d031299024e001883100fe01e4023892d012e024a04cc88d066a06d44ca84bf0359025e0018637008e004404c80970fb502660018637106200445d887df012f025c4198346812f003c04c846080f3011c008892d00061d6c3b48079106201fc079876c80f3003c230801512820156221800080a7014c02386dd0ed21d943ad8001001e118402a8003001e118441888870eda371401640538006014c03c883102fe221c000802d01262ec43ef89e10ea5024e023807f1a06055203cc0530022003c2308015150a1df40be800080a7011c001800f00a61fd4418818300f2127c0b04053808e014c4fb851d15c1014e0238003002a05fc4438160808f011400184f5008e18dc00a863500820144383802c80a3003404940478006011427a829a808b004400185bd00a207bc31a8045106206741b3807f178200b40238d310025011e2de805103de000c31a804510620d9c0168079006e04446364045800200542218011001e11840228685008d014600180511062297c00084591ca9014600a80010886003c2308045017a011e4a0877c808b000401dc44303b6004201ccdeb0491007e001828704921aec4ec40118f92000c0088287003e20c431b817f168a223407e803906ce35e402040398ef6000c31b88b7177e35fa00fc011002a007c01d80411bda16cc01c403b8006000436984f515fd00e600f8039002a0044007846112f617943bd40398006003c23080790182011200fc003002200e431a801e807300543e780bd008100460618003007a003c230802d0b76004403c8038802300b406280110e9100e64f78040800700ec3dc80030e8e10a401c802d0023027c2dd80b6800700ec3dc8039005a003c23080df0022025c01d80030ef2003c2308015171e250201dc011007200b42de805303de00ec0238a2500261f72023c03b0006003c2308039005a0c34684403b8072030c028850d00a2003c2308039005a0c3401d82530b76237c2de805303de000c00888a1007a026c054859b0966011a054c5a51b3618c400a409b807200b42dd80c30022000c00788a1007a106421184251ad6026c152859a813702bc26587cf0f9a12c447e4051802228942de805303de004402884f9001e118401c802d061a00ec12985bb11be056c00087110ea602fc00a8e4d084625d40af40978c62366a049c00f09d5020e43e87da80a700e401fc02d001e118458b8390807b003c23085ef000100ee001877d00720044340877b144a00fc3c14011801e11840088041007200b46858001001e118401c80110082298c05940118072000c0078001007600f40088631002a31a422188a713e61df404187b8807b00ec0078461000600e4016803d0ef21d843de8255150a2ec400a87c10c62264201ec03b000600e40168d57007a1d6c04d80150c62264403f8052807b000c0078461007200b400085ef058a1bf436e803d002a110c61a403d80021d9401c802d0b761da400186dd0076003c450863113222aec3b6403b8076000c007846100721e0c3df8c7d07fa1daa01dc003001e00e400084af0076005446385a501b6066201dc039005a16e4257800f08c200042f78003114218c401d84db0e2e03c471a88c70a9a00f46ab86f50eca1da43488093148e02840b1815d0c9212d201ec5b9007a1ef201dc039012e00ea041c00f08c217bc1628082813700e4016800f08c20c340018c69135d024e2dc89568107110c4e54045808a002a029c0d30ef100e6001808300720ee201fc003076d00f611e89a88073003c230803d1bda00e40208baf162e31e201cc03d007200fc6cd4039801e1184041803d006e024c00080391ac6014c1fb86850b6e17bc72b87cc80a700f414585d50996358c6f6845501862cec02985ab0151024e01e8ded013500e601b80010c6200e2041c03d1bda000c3c1803d008e00dc6f687bf0222190a023c00f08c2366c5128111010600fe0078461000218c402a403d8006003c230803f007a2d0402380bb000218c400a80930f061dac0d18267150a1fca049c0150886)) (q (ReplayFast.packedGroup 6 0xf047304111821e0442017c02f00c1048e02f800108b21844090c0a91311047e27b8526822300fc50e811081a301845378129028201d44cf40a5867e0184537802f025204ac306824f05820bc405280d082330194516411393c20122088c10b00a5043e24681108213234c024400f801e041408888190a322fe443b8109022200ec2e38bf10b3e1bda084c3310f8100ae6628be2802733145f8400f821e0414084800f02260cd428c80130f8200ac6eb876d0fa209d40c5402b822620646e087f480270414084800f021e044c2d683450ae2000428d801311da2d2c01580950862279c3ed40138a360414084800f021e044c19a80130f7a1da413a88190dfd044e02f851b143a00fa088c05f0a3600fa087c105001e042428c806102ea091c62a80b5122a18344898229037a04ba009c105143a003a008c04913e60142007c00f002618ac31485711bd60042009c3450ae223c41f885c8801f003c19a8012801f04140848a75001e146462a8061122a2fe47398147095606f424d410b8a3a017a084c1050a32159c02c801d8ace14443908109068a0eb41df801d18a904263908d7d00c10416082877a820f03842e14105808e10c408080e106b5040e22084450c9d03661ff847b09160362080c04701fa188c3bd40fd814e067405c40f79036017412d807081e705d4370406f89ee01ba06ec32501b901be56c806e81e310dc02940ef9cbe0182076ccbb00a103a6622803e81cf30540f740e58322026a02bc05700e10386070826b0b42188c3db40e18ef61df459288190ef209dc3a08b2101a6188c2c58c2501c21e2c59189a31999038659080d30dca15345a58b6c81bf0e4402e40038006195206dc0030355035600186b481a7000c40a40cf80060d6205cc00301710336001868c8197000c09040c580062092061c00305610306001841a806b000c01a40bf80060b3205ec003126102ee0018ce4815f000c65040ad80062f92054c0031811029e0018c00813b000c610409b80062ea204cc00317d1025e0018bac8127000c574408180060aca03fc00305a901ee001872480f3000c153407580060aa2038c0030edd01a600186bc80cf000c3e14065800618ea02fc00310090176001879c80a7000c405405180061f4a024c0030fc1011e0018786808b000c3aa404180061ffa01fc0030fed00f600185008077000c409402d89ce1e4200bc187098100560018a0b0f3a37643e1400f801e00540b88060802b003c034833f007a0702007c015001e28d46ea81091be1003e19f801705760b0c0078041067e005401d80e90802005c15d83730586094401f800f005a09fc09e8045095900b6001833f002a00ec0748401002e0aec1b98251005a00fc095800f17ca0aa405281b11432242200bc33f002a00ec074840104a200b401f812b020206c450c8003001e2f940008909002d01164688ad7085e148c3a9404180062c0201fc003067e14cc1448ae31baa03a4499863c807729ac01d80e4802b0cfc12788410029005e0018be5001a01ec405401580060cfc1248251049e003c00a817b15060b0c580800317ca242200ac33f00232974030400f867e005c127870b067e005c127800f025a07b415a8a6a801f003c01f85190586004400685f6801f000c01f81d70a920f5419f82c1002e09240088c03045212a40078014807f005c01f8041001f0cfc124824f097e003c51a4041867e0b0400ac873002900fe19f8017049e210419f82c1002e093c020803f10e61c6423782bc807f0cfc00b824914ba00fc2534041867e019c00a403f8452067a00bc33f005a005c19f803b007b07c409282bc807729ac0dd80490e2500b65d08014802f000c19f80e90802004400b82bd1baa00ec00f8be9005900ee0018a9f0c7a0404467402d867e03a42008251012a234400187e10d1a107200fc0030a49005e001833f01d21004128800d0212029c142827f01f22c54658401180060cfc000880b0b5a00440308015025a1d14127400f86e6003a00ac2b903b20b02009c0030c79004619f806700ca00440848101014a0af419e80e90802337400983a916e1004e001825110161f8c3ab842f041e1dc2008c33f049e004415e8605020a2ef2008c003067e093c0ad880b0b5a201c2a6806102d629743b8880109ba2922006caf5019a24e40068e490686005c49c800d1c9204040308003127200342b680cd000217842b38e49068600443fc8503168e0c84400880b09aa12ac0948147049e0f8a008c939019a003472483430e02000c00a80cd0002178449c800d0ace2004724834310160044009879f04be09643e282e10f11005e6498060802b033449c800d1c922e840db805e8027000c2a681cb1015004600180010bc2202c2c58c2b0b8500360068060801f000c6df400d819a06dc364800d13ae1aac6b480cd036e2df443489390d8e0cbc00689d70002178436483d112e21e243e283eb061603843cf85910a062e042fe400d800600042f080cd127203843cf880b0d8e0cbc3e2825f10d206dc5be83eb06821b242c5800d0a062d940568770801b35a454840098f16168432340038b7a000c00b8009001e00340f7863514860d8c040400d801a00fa007c00d0012005c0078dcd001e004c008807f125a00545fc894c802b005c001824510e9003e03f8001000600f431a800e8027) (ReplayFast.packedGroup 6 0x1408280430b2602fc242848301420f2c040813707fa2d3c185815b171217f4598824e8103033402484af010217f41cb801f083102860fa8105058a0304257806900ba1bf421a8a4701d602840244043814a0014001810500f202e402180ae8147159c082821502de028c2fe86870df6145a021c06703ea0b1406084af042a00fc0008043044201c40408131014602ca060c30f117102ce01f821500ce0b14110813916aa047405e805f004e033403380690166161c2be83530aa6040c23c40b380be009c066806700d20d5c16b82270afa014400f855301b102be052800500f200040fa809b01b5028e00085ef0ace01840e3812f1712069408b407980c2000c0008079014a012402886850082159c04a86fb10d102562fe856702da00f4260407980020254052804900f2014204ac01f000601840028105000202e409f80a500ce00fc02480cd00a2017c05f85eb176201c40b680a3008a02bc000859b13ce10641098095072e104c02e40af813603946a840a387fe0c14024401b8c2e0c2c0d74003800a000c06080a90002028c03380b303e9000e00280c1014a01240548aef000202bc02480010bce007c03089ff0d1e34e4185801b000502be2f380af11a503063c581ef0f8e21ac3f240a3803e028a052c01f000a028e05c810680eb007c070804f91ae1a542e3404d9afa15a200ec54d13fd003e03a80c2800b287405e8005001e2baa008c6c10ff5001603380050022217402682ed0c02014402780010092007403c404f83ea07bc18985e902110136002801100a21ebc0228067143a03d4026401180be0014008827f143a012402886590082022c01e8706806704840f7401180a2011403380cd19e10016002885d143a019c0328033009e10fc0088000809f217402e804f05da18040fa818f00e200f437a8017008101e63428040809f183402883ff00a214640f4804b8a5601c2019c067009610fc01980448097001450e8067001e012c0fa805d061a011408d88e1009b333c30680910d060312025c2ed1226333c29d80fb012201e446d8c2880672e2c0284005943a02fc013805f00ce003c01980010092026c2f5805d00d2014405e8659008225342aa855300960b0c1768005018207d41e1830d009a31742cd404d8192031c1638624809701840c7869b025200f41f94033800201740898044801f09440518033001e022c0d4400f8146094404580a3009e28740478251136200f4079892d1cb201345ea8865006604c40258001027a091c185868f01860d1400786a716fd003e10e8bc1001e27b437b8c18809f00cc0518251000a1ebc117822d0122013c0a481a88067028c50e8251006602540528e590f5e074c0658bd50495032e05182510115029612880a300ce011413980a48067028c1288033014b01c4045c061031e05ac4cf403380a2019c0518251030209cc019803d008a396404787af0116074c0a986b701e60124020839f014a260420a40a5880a2e42051c015031e028a016c61116c6029401687a30bd2243a052c0cd09e6097c61d402d84be00b43cb40a381ee20740334097934e047c1c986b717d9022602f8027008225a4028407f8bd626240f7807f0195021622e890e80eb240400040738c463602035c0911bae13dc4fe8393009e01840b6814a80b70e440fa402980020214073807300ea00a4035809703ea38e402d406b80e601441ff808501ce10fc024801f00d5021603a80290712034a03ac0730222000200bc567002e1c82039c0a500e6033c02d8259020a1e2c03a84f716d901d6039805b04b204140698b6b010a0352039c0ed00b60964082878b0b5a1df4429858b164a184a014c02900b609c403a8046806b028c05080348053042c08780e700b6298c024810d00522334193807280530434014407381a6042c08780e706a2033c0c0805b00e602e4074804714c6012408a810d042604942cd80ab06a202fc35380d70112033400f847a824b042c08ec3ff00a1045605e805100d21464006805303be17dc10f82df092e0e3c2a08a2912ca19cc2af8208821f042c000810f0223014c02880cd003e0ffc46c410f8002042c04d807300b6011c10980b901a618cc6dc807b017e21b2086c5e70001042e03980a58172029206ac0a7014b188c07640738a32016c06980a5020a096406a805b020a096402980d301fa01ca06ac3f905f6032a052c0a501ce033c06a8535001a0334531810b121a0102085c4f70c31035653180e701aa262405280cc81a3012400f81e70229029628c805b04b203b427683ff014a14d45b5857c814b029c311405b81da016c02e4093843a09bc02b407f85ce28e40fa407584ae0112013c051004e0104017c0010d0a0122013c111021e00fc09181ef00be14640858053005e01d428c84a5099612ac0138071046e12bc0ce8061024e051435b860d00fe0294068407f80ce081c023807f0262147c290806903ea0c046e380d70a5e194c0b4818480eb01d42508061012604bc086840914de06f43064075804e129c1e9863300c204a44be80f30986047403a862119d1009e27b8a45169605bc2b88345004e093a017c10f007e00bc28c807d89ee04ca017c11100e2017409181ef0216014c023810f007e14640ce80671b8607d4017860d14da0bbc1c984ab14b601f42b884c907d60f9c1ec407d80fa))) (q (q (ReplayFast.packedGroup 6 0xc01a8005001e06a440e808f007e09444d8803d01e600ea007c003006a0014007801504a2009c004c0ff1a3202440188061039e0022013c00f004202f4433400f806a0014013802d001d009e0018005004e05bc58188ed162607dc5c640278006053440c803880471d8c1318790800b00140138cc5006e008a013c003006a0944047853f000a331400fc819003d001601380050097008440c804a804f00d401380470093006c2ce882310cd011e01a82510116000a013c003029a009a022c431003d006e00d82650021010e0038279002100b60018035002a20740a6802c8083005c12f801a801f003c3e3403f802e09d4003403b806a06a400c88190b3a276c5f8403581f2062c0064005800613dc5dc4001800a0002014c06d120a000c0478243182500162218004803317cc001c0290002000c03380470d160062014c0750007000c00ec051009203344da80550031000e0018029009d000e01a800302020cd40278bbb0125000e01d8003003a226c3bd403b809e00a401a809302de206400e8bf109960fca01cc03b003d00d640c801d1b6d009e001803b003e10c4013400380061bca019c00301e1009e0018acc804b000c3374005800a274a011c0030b7d008600180ac803f000c5f3401d8006029a00dc0030f3d00660018052802f000c3e2401180061d5a006c0030fa9002e00187e28013000c183400780061dc2002c00d0007001400180430151000e0028003000e06740544007800a16b4023803f0152001c00285ad00e2000c3198bb100f50016005804315de002c0218003002200240f7806303ea001406f4011801628740058043000e0024496802700be07bc2a880568017001c001801100e2011c00b8633033a002c03d40178022001402e81ef002e006429a800108b2006c02d4019802201340f74017802207bc023800500ba02e401f80010bce037400b801f0906121400c401b8002179c00d8002803301242f388cd0069005e00085e71365002e5d8803e800b001450e800a800b002c001819d0012012400481ef000a285c02f4005801207bc00580070092000400b809d0162001200bc00903de179c0058535003a0162005c009000e01c4496803f0016010c05c8047026e005c01380bf0929005e6dc8002801700240f78123001207bc00b800700060634432801903ea17a417b800b0082155c4bb8048802f0024023803f000e01c400b8bb100bd005e003803d0e0e0212003c007013602a400b8098800f000c0048007004206740f74021800e00240328122800f00240038023007207ba003c009007e001c020847f00760124034800300ba0094013805f0a9e008c0f780010bd6010c0238029042602e44e28839092601dc1d183a103ea008436a831b0cea0e1a012c0090006008c6dc81ee804700240038041009200940004007800e00e400481ef009202041b48000800f0024066803f0006001c02f80bf00660004011807f0209001e004805d000e07bc0228001001202ac02883ff019a012400183510bce2334039813501a100d601a868880e7179c06e4045801201740248045013e007c05b405780122534028404d80020024546805e80370b9c00d400980120044021c003016a1592008c009002206740014011801204140088093000603f440c835e802300240088039800618cc141833513d618a41fa8038802f000c14189eb02de06b2003c003036a295c319856702ae38d400383f1012a1afa008c0290012010c082400980222874004400b84f60134041400980160022008c0110017002c50e80010b5a01e400b8073010e015c40c8b3e80f3002c03985ad0a6a01e437685110a9a27c2043ccc50b8101ce00580650b5a01cc00bc5a1002d01ce22c800b00ca179c03986e480f3000c0e183930d6603bc569404f9032013a032c5350006025c043404b817a2fc2005c00b0b5a012c6ee87f48097167c032400b8016012c03c404d809a1d7c2cc404b80060bdc3d7804a80f3012c001800b031a0bdc03c8083010b021c001408384f601343af80e302ee2bb2026c86516fe01340ea40798096002c00188db0319006600183291795002e02580b90b5a020c00c87ab00161eac2f480b910321f6c53887f301020c2c04240198172012c001807900760064496408381720192040cbbb000501e640c83de80cb13846ed404b80961e5c03c80830f55012e025806500060bdc4c640798006012c64880790172188c3e640798096000c64880658052050a025c037017a2c3461185c6805f09f44af4017951a1e12007c25f0f410016012804080070014001800f009600bc29a8016805f0104017805080970014028804b0082135c044404b80060014013805107fe019c03080790095003e001800f00ca078a007c005001e07d40f780670002116418986e70789003e08c8002800b0204002800f020a03840df87b6802f159c2888721002e1bec27b85fd14ea0232040c005001e0414435813c80f313dc29b400f801e1edc00780050ef203840df40439032235a007c00501c2000c0618065145a010c189800e80871ddc0df87a48007029402180050006041403c81f5007e000405c804108fe08542f780ba808700140018105014a019c03c81f5058a010c014826700e2033405e8051003e028c1ff802706aa11ea021c00300f202940fa803f00ce) (ReplayFast.packedGroup 3 0x840158005001e00fc2e040138026009a015c819001e00aa001c02f000500a60358002804f257c0014023829a000a00dcc29000500664c58002802b27f40014013852a000a004c003039a1eba002c00319220006001803504a2001400981a9002a00240008013000a00d400b82770021004e01a80050026207400c804a8027000c0a6804a800300140108000800b006c01a80050086167401b8012800b000c002803504a21bc2002c01b000a009c2518035008a008a013c0290005006e0018047006a006c037814d0091006e01a8047001e308c00d803715e1003e0c78002800b000c01a8005001e06a4128808f0a7e)) (q (ReplayFast.packedGroup 2 0xdc00c80031b69003600081eb001601f400a83d50036001401880288017208c004c00519b60044004801704ee2baa004ccdb003e000400c8033000b00ac0028025104613bc0098006800b00ac0058005001201042e3842b00190026004800f0056001400b8023000e259c00640098a32003c0048000801f) (ReplayFast.packedGroup 0 0xe800900020094277800d000d00060048cc50b3a002c00280010096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461642 : (runProg 6 (evenMask 217) (s2461642,get4 s2461642 0) p2461642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h56 h64 h100 h105 h106 h112 h120 h122 h123 h125 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3538 u208 208)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2461642 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4156,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u56 Z1172 56),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3199⟩,⟨(R u1 Z373 1),Z1405,(R u57 Z2493 57),Z3866⟩,⟨(R u71 Z723 71),Z1528,(R (R Z2699 u100 100) u120 120),Z3978⟩,⟨Z951,Z1638,(R (R u56 Z2882 56) u184 184),Z4056⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1291 u154 154),(R Z2195 u171 171),Z3246⟩,⟨Z490,Z1421,Z2583,Z3913⟩,⟨(R Z787 u112 112),Z1549,(R u56 Z2757 56),(R Z3996 u107 107)⟩,⟨Z1002,Z1760,(R u57 Z2950 57),Z4076⟩⟩,⟨⟨(R u70 Z273 70),Z1353,(R u48 Z2331 48),Z3318⟩,⟨Z577,(R (R Z1480 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3935⟩,⟨Z875,Z1575,Z2797,Z4016⟩,⟨(R u6 Z1069 6),(R (R (R Z1904 u69 69) u97 97) u109 109),(R (R Z3074 u64 64) u188 188),Z4097⟩⟩,⟨⟨(R u71 Z309 71),Z1383,(R u48 Z2390 48),Z3413⟩,⟨(R u70 Z668 70),Z1508,(R u56 Z2658 56),(R Z3956 u100 100)⟩,⟨Z911,Z1614,Z2817,Z4035⟩,⟨(R u7 Z1129 7),(R u7 Z1971 7),(R u57 Z3111 57),(R Z4129 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4161,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1184,(R u106 (R u105 Z2148 105) 106),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z443 u42 42),Z1409,(R u57 Z2505 57),Z3900⟩,⟨(R u71 Z730 71),Z1533,(R Z2722 u181 181),Z3982⟩,⟨(R Z975 u148 148),(R u1 Z1653 1),(R u57 Z2914 57),Z4061⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1306,(R u48 Z2230 48),(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z526 u73 73) u107 107),Z1427,(R (R Z2591 u113 113) u122 122),(R Z3919 u107 107)⟩,⟨(R u65 Z821 65),Z1561,(R u56 Z2764 56),Z4002⟩,⟨(R Z1027 u5 5),(R (R (R Z1794 u97 97) u100 100) u107 107),(R u57 Z3000 57),(R Z4081 u109 109)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1371 u89 89) u123 123),Z2339,Z3325⟩,⟨Z596,Z1484,(R (R Z2646 u113 113) u123 123),Z3940⟩,⟨Z882,Z1581,(R Z2803 u120 120),(R Z4020 u100 100)⟩,⟨(R u70 Z1091 70),(R u6 Z1923 6),(R (R Z3078 u64 64) u188 188),(R (R Z4103 u100 100) u107 107)⟩⟩,⟨⟨(R u71 Z313 71),Z1387,Z2395,Z3472⟩,⟨(R u70 Z676 70),Z1512,Z2662,(R Z3962 u109 109)⟩,⟨Z924,Z1619,Z2844,Z4041⟩,⟨(R u71 Z1144 71),(R u71 Z1993 71),(R u57 Z3118 57),(R Z4134 u109 109)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1214 u120 120),(R u106 Z2158 106),Z3211⟩,⟨(R u106 Z466 106),Z1413,Z2560,Z3905⟩,⟨(R u48 Z746 48),Z1537,(R (R Z2748 u113 113) u125 125),Z3986⟩,⟨Z981,(R Z1715 u42 42),(R u57 Z2919 57),(R Z4065 u100 100)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1319 u89 89) u122 122),(R u48 Z2240 48),Z3291⟩,⟨Z535,(R Z1453 u157 157),Z2607,Z3925⟩,⟨Z845,Z1565,(R u56 Z2768 56),Z4006⟩,⟨Z1041,(R Z1824 u164 164),(R u57 Z3010 57),Z4087⟩⟩,⟨⟨(R u7 Z285 7),Z1375,(R u106 Z2374 106),Z3373⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1488,Z2650,Z3947⟩,⟨Z892,Z1587,(R u56 Z2808 56),Z4026⟩,⟨(R u70 Z1099 70),(R u70 Z1941 70),Z3098,(R Z4108 u100 100)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1391,(R (R (R Z2431 u107 107) u109 109) u112 112),Z3517⟩,⟨Z686,Z1517,(R u56 Z2666 56),Z3968⟩,⟨Z935,Z1623,Z2849,Z4046⟩,⟨(R u71 Z1152 71),(R u71 Z2002 71),Z3158,(R Z4139 u109 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z1234 57),(R (R Z2191 u41 41) u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨Z478,Z1417,(R Z2565 u178 178),Z3909⟩,⟨(R u48 Z755 48),Z1541,Z2753,Z3990⟩,⟨Z993,Z1749,(R u57 Z2927 57),Z4071⟩⟩,⟨⟨(R u6 Z257 6),(R Z1344 u155 155),(R u106 Z2265 106),(R (R Z3314 u112 112) u120 120)⟩,⟨(R Z553 u140 140),(R (R Z1476 u89 89) u125 125),(R Z2618 u179 179),Z3929⟩,⟨Z863,Z1570,Z2786,Z4012⟩,⟨(R Z1051 u69 69),Z1866,(R u57 Z3014 57),(R Z4092 u107 107)⟩⟩,⟨⟨(R u71 Z301 71),Z1379,(R u48 Z2385 48),Z3384⟩,⟨(R u6 Z648 6),Z1494,(R u56 Z2654 56),Z3952⟩,⟨Z897,(R (R Z1610 u64 64) u160 160),(R u56 Z2812 56),Z4031⟩,⟨Z1105,Z1952,(R (R Z3102 u122 122) u123 123),(R (R Z4123 u107 107) u109 109)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1395,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3651⟩,⟨(R u71 Z714 71),Z1522,Z2682,Z3974⟩,⟨Z945,Z1634,(R Z2857 u120 120),Z4050⟩,⟨Z1158,(R u56 (R u48 Z2019 48) 56),(R (R Z3181 u64 64) u190 190),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4157,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u56 Z1176 56),(R u106 (R u105 Z2144 105) 106),Z3200⟩,⟨Z421,Z1406,(R u57 Z2496 57),Z3868⟩,⟨(R u71 Z726 71),Z1529,Z2700,Z3979⟩,⟨Z958,Z1639,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4057⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1292 u154 154),Z2223,Z3247⟩,⟨Z493,Z1422,Z2586,Z3914⟩,⟨(R Z789 u112 112),Z1550,Z2758,(R Z3997 u109 109)⟩,⟨Z1003,Z1763,(R u57 Z2951 57),Z4077⟩⟩,⟨⟨(R u70 Z274 70),Z1356,(R u48 Z2332 48),Z3319⟩,⟨Z578,Z1481,(R (R Z2642 u113 113) u123 123),Z3936⟩,⟨Z876,Z1576,(R Z2800 u120 120),Z4017⟩,⟨(R u6 Z1077 6),Z1905,(R (R Z3075 u64 64) u188 188),Z4099⟩⟩,⟨⟨(R u71 Z310 71),Z1384,(R u48 Z2392 48),Z3417⟩,⟨(R u70 Z670 70),Z1509,(R u56 Z2659 56),(R Z3959 u107 107)⟩,⟨Z913,Z1615,Z2819,(R Z4036 u100 100)⟩,⟨(R Z1132 u151 151),(R u7 Z1976 7),(R u57 Z3112 57),(R Z4130 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4165,Z35,Z35⟩,Z1200,(R u106 (R u105 Z2150 105) 106),(R (R Z3207 u122 122) u125 125)⟩,⟨Z459,Z1410,(R u57 Z2506 57),Z3902⟩,⟨(R u71 Z732 71),Z1534,Z2729,Z3983⟩,⟨(R Z976 u148 148),Z1693,(R u57 Z2915 57),Z4062⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1307,Z2231,(R (R Z3260 u123 123) u125 125)⟩,⟨Z527,Z1428,(R (R Z2592 u113 113) u122 122),(R Z3920 u107 107)⟩,⟨(R u65 Z824 65),Z1562,(R u56 Z2765 56),Z4003⟩,⟨Z1035,Z1800,(R u57 Z3001 57),Z4083⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1372 u89 89) u123 123),(R u48 Z2343 48),Z3328⟩,⟨Z599,Z1485,Z2647,Z3942⟩,⟨Z884,Z1584,(R Z2805 u120 120),(R Z4022 u107 107)⟩,⟨(R u70 Z1093 70),(R u6 Z1925 6),Z3095,(R (R Z4104 u100 100) u109 109)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1388,Z2401,Z3495⟩,⟨(R u70 Z677 70),Z1513,Z2663,Z3965⟩,⟨Z926,Z1620,Z2845,Z4042⟩,⟨(R u71 Z1146 71),(R u71 Z1997 71),(R u57 Z3122 57),(R Z4135 u109 109)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z1220 57),(R u106 Z2161 106),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z468 u73 73),Z1414,(R Z2562 u178 178),Z3906⟩,⟨(R u48 Z749 48),Z1538,(R Z2750 u125 125),Z3987⟩,⟨Z984,(R u106 Z1736 106),(R u57 Z2920 57),(R Z4067 u107 107)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1320 u89 89) u122 122),(R u48 Z2241 48),Z3294⟩,⟨(R Z550 u140 140),Z1456,Z2610,Z3926⟩,⟨Z847,Z1566,Z2771,Z4009⟩,⟨Z1043,(R Z1825 u164 164),(R u57 Z3011 57),Z4088⟩⟩,⟨⟨(R u7 Z286 7),Z1376,(R (R Z2379 u109 109) u112 112),Z3375⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z1490,Z2651,Z3948⟩,⟨Z894,Z1595,(R u56 Z2809 56),Z4027⟩,⟨(R u70 Z1100 70),(R u70 Z1949 70),(R (R Z3099 u122 122) u123 123),(R Z4110 u100 100)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1392,(R u48 Z2450 48),Z3546⟩,⟨(R u7 Z703 7),Z1518,Z2667,Z3969⟩,⟨Z937,Z1626,Z2850,Z4047⟩,⟨(R u71 Z1153 71),(R u71 Z2003 71),Z3176,Z4147⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z1235 57),(R (R Z2192 u41 41) u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨Z480,Z1418,(R Z2567 u178 178),Z3910⟩,⟨(R u48 Z758 48),Z1545,(R u56 Z2754 56),(R Z3991 u100 100)⟩,⟨Z998,Z1751,(R (R u57 (R Z2929 u41 41) 57) u185 185),Z4072⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1345 u155 155),(R (R (R Z2274 u100 100) u107 107) u112 112),(R (R Z3315 u112 112) u120 120)⟩,⟨Z560,(R (R Z1477 u89 89) u125 125),(R Z2619 u179 179),Z3930⟩,⟨Z866,Z1571,Z2787,Z4013⟩,⟨(R Z1053 u69 69),Z1869,(R u57 Z3015 57),(R Z4093 u109 109)⟩⟩,⟨⟨(R u71 Z302 71),Z1380,(R u48 Z2387 48),Z3385⟩,⟨(R u70 Z661 70),Z1496,Z2655,Z3953⟩,⟨Z898,(R (R Z1611 u64 64) u160 160),(R u56 Z2813 56),Z4032⟩,⟨(R u7 Z1120 7),Z1958,(R Z3104 u122 122),(R Z4125 u107 107)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1402,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3756⟩,⟨(R u71 Z717 71),Z1523,Z2688,Z3975⟩,⟨Z947,Z1635,(R u56 Z2875 56),(R Z4051 u100 100)⟩,⟨Z1163,(R u48 Z2022 48),(R (R Z3182 u64 64) u190 190),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4159,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u56 Z1178 56),(R u106 (R u105 Z2145 105) 106),Z3204⟩,⟨Z424,Z1407,(R u57 Z2497 57),Z3896⟩,⟨(R u71 Z727 71),Z1530,Z2703,Z3980⟩,⟨(R Z973 u148 148),(R u1 Z1644 1),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4058⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1293 u154 154),(R u48 Z2228 48),Z3257⟩,⟨Z506,Z1423,(R (R Z2588 u113 113) u122 122),(R Z3915 u100 100)⟩,⟨(R Z790 u112 112),Z1552,Z2761,(R Z3998 u109 109)⟩,⟨Z1004,Z1768,(R u57 Z2953 57),(R Z4078 u100 100)⟩⟩,⟨⟨(R u70 Z275 70),Z1365,(R u48 Z2333 48),Z3320⟩,⟨Z579,Z1482,(R (R Z2644 u113 113) u123 123),Z3937⟩,⟨Z878,Z1578,(R Z2801 u120 120),Z4018⟩,⟨(R u70 Z1086 70),(R u6 Z1912 6),(R Z3076 u188 188),Z4100⟩⟩,⟨⟨(R u71 Z311 71),Z1385,Z2393,Z3446⟩,⟨(R u70 Z673 70),Z1510,(R u56 Z2660 56),(R Z3960 u107 107)⟩,⟨Z916,Z1616,Z2820,(R Z4038 u107 107)⟩,⟨(R u71 Z1139 71),(R u7 Z1977 7),(R u57 Z3116 57),(R Z4131 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4166,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1212 u120 120),(R u106 (R u105 Z2152 105) 106),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u106 Z460 106),Z1411,Z2541,Z3903⟩,⟨Z735,Z1535,Z2730,Z3984⟩,⟨(R Z977 u148 148),Z1696,(R u57 Z2916 57),Z4063⟩⟩,⟨⟨Z161,(R (R Z1317 u89 89) u122 122),Z2232,(R Z3262 u123 123)⟩,⟨Z533,(R Z1450 u157 157),(R Z2593 u122 122),(R Z3921 u109 109)⟩,⟨(R u65 Z830 65),Z1563,(R u56 Z2766 56),Z4004⟩,⟨Z1037,(R Z1820 u164 164),(R u57 Z3002 57),Z4084⟩⟩,⟨⟨(R u70 Z279 70),(R Z1373 u123 123),(R u48 Z2345 48),Z3353⟩,⟨(R Z602 u5 5),Z1486,(R u56 Z2648 56),Z3944⟩,⟨Z886,Z1585,Z2806,(R Z4023 u109 109)⟩,⟨(R u70 Z1095 70),(R u70 Z1938 70),Z3096,(R Z4106 u100 100)⟩⟩,⟨⟨Z315,Z1389,(R (R (R Z2429 u107 107) u109 109) u112 112),Z3498⟩,⟨(R u70 Z679 70),Z1514,(R u56 Z2664 56),Z3966⟩,⟨Z928,Z1621,Z2846,Z4043⟩,⟨(R u71 Z1148 71),(R u71 Z1999 71),(R u57 Z3123 57),(R Z4137 u109 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z1223 57),(R (R u106 Z2169 106) u122 122),(R (R Z3233 u64 64) u191 191)⟩,⟨Z474,Z1415,(R Z2563 u178 178),Z3907⟩,⟨Z751,Z1539,(R (R Z2751 u113 113) u125 125),Z3988⟩,⟨Z986,(R (R Z1742 u97 97) u100 100),(R u57 Z2923 57),(R Z4068 u109 109)⟩⟩,⟨⟨(R u6 Z255 6),(R Z1321 u122 122),(R u48 Z2242 48),Z3297⟩,⟨(R Z551 u140 140),Z1462,(R Z2615 u179 179),Z3927⟩,⟨Z856,Z1567,Z2784,Z4010⟩,⟨Z1045,Z1852,(R u57 Z3012 57),Z4089⟩⟩,⟨⟨(R u7 Z287 7),Z1377,Z2382,Z3376⟩,⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z1491,(R u56 Z2652 56),Z3950⟩,⟨Z895,Z1604,(R u56 Z2810 56),Z4029⟩,⟨(R u70 Z1102 70),(R u70 Z1950 70),(R (R Z3100 u122 122) u123 123),(R Z4111 u100 100)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1393,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3633⟩,⟨(R u7 Z706 7),Z1519,Z2675,Z3970⟩,⟨Z939,Z1628,(R Z2855 u120 120),Z4048⟩,⟨(R u71 Z1155 71),(R u71 Z2004 71),(R (R Z3179 u64 64) u190 190),Z4148⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1269,(R (R Z2193 u41 41) u171 171),(R Z3237 u191 191)⟩,⟨Z481,Z1419,Z2579,Z3911⟩,⟨Z760,Z1546,(R u56 Z2755 56),(R Z3992 u100 100)⟩,⟨Z1000,Z1752,(R u57 Z2947 57),Z4074⟩⟩,⟨⟨(R u70 Z271 70),(R Z1346 u155 155),Z2278,(R (R Z3316 u112 112) u120 120)⟩,⟨Z574,(R Z1478 u125 125),Z2626,Z3933⟩,⟨Z872,Z1572,Z2788,Z4014⟩,⟨(R Z1054 u69 69),Z1881,Z3052,Z4095⟩⟩,⟨⟨(R u71 Z303 71),Z1381,(R u48 Z2388 48),Z3386⟩,⟨(R u70 Z664 70),Z1499,Z2656,Z3954⟩,⟨Z903,(R (R Z1612 u64 64) u160 160),(R u56 Z2814 56),Z4033⟩,⟨(R u7 Z1126 7),(R u7 Z1967 7),(R u57 Z3106 57),(R Z4126 u107 107)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1403,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3823⟩,⟨(R u71 Z720 71),Z1525,(R (R Z2696 u100 100) u120 120),Z3976⟩,⟨Z949,Z1636,(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4053 u107 107)⟩,⟨Z1168,(R u56 (R u48 Z2025 48) 56),(R (R Z3184 u64 64) u190 190),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u56 Z1181 56),(R u106 (R u105 Z2147 105) 106),(R (R Z3205 u122 122) u125 125)⟩,⟨Z433,Z1408,(R u57 Z2499 57),Z3898⟩,⟨(R u71 Z729 71),Z1531,(R Z2721 u181 181),Z3981⟩,⟨(R Z974 u148 148),(R u1 Z1647 1),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4060⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1294 u154 154),(R u48 Z2229 48),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z522 u73 73) u107 107),Z1426,(R (R Z2589 u113 113) u122 122),(R Z3916 u100 100)⟩,⟨Z792,Z1553,Z2762,Z4001⟩,⟨Z1019,Z1769,(R u57 Z2955 57),(R Z4080 u107 107)⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z1370 u89 89) u123 123),Z2337,Z3321⟩,⟨Z590,Z1483,(R Z2645 u123 123),Z3938⟩,⟨Z880,Z1579,(R Z2802 u120 120),Z4019⟩,⟨(R u70 Z1089 70),(R u6 Z1921 6),(R (R Z3077 u64 64) u188 188),Z4101⟩⟩,⟨⟨(R u71 Z312 71),Z1386,Z2394,Z3469⟩,⟨(R u70 Z674 70),Z1511,Z2661,(R Z3961 u109 109)⟩,⟨Z921,Z1617,Z2843,(R Z4039 u109 109)⟩,⟨(R u71 Z1142 71),(R u71 Z1991 71),(R u57 Z3117 57),(R Z4133 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4167,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1213 u120 120),(R u106 Z2154 106),(R Z3210 u122 122)⟩,⟨(R u106 Z463 106),Z1412,Z2559,Z3904⟩,⟨Z739,Z1536,(R (R Z2747 u113 113) u125 125),Z3985⟩,⟨Z978,Z1705,(R u57 Z2918 57),Z4064⟩⟩,⟨⟨Z162,(R (R Z1318 u89 89) u122 122),Z2233,(R (R Z3263 u123 123) u125 125)⟩,⟨Z534,(R Z1451 u157 157),Z2594,(R Z3922 u109 109)⟩,⟨(R (R Z840 u89 89) u113 113),Z1564,(R u56 Z2767 56),Z4005⟩,⟨Z1039,(R Z1823 u164 164),(R u57 Z3003 57),Z4085⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1374 u89 89) u123 123),(R u106 Z2372 106),Z3372⟩,⟨Z609,Z1487,Z2649,Z3946⟩,⟨Z889,Z1586,(R u56 Z2807 56),Z4025⟩,⟨(R u70 Z1097 70),(R u70 Z1940 70),Z3097,(R Z4107 u100 100)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1390,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3505⟩,⟨Z682,Z1516,(R u56 Z2665 56),Z3967⟩,⟨Z933,Z1622,Z2847,Z4045⟩,⟨(R u71 Z1150 71),(R u71 Z2000 71),(R u57 Z3124 57),(R Z4138 u109 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z1229 57),Z2179,(R (R Z3234 u64 64) u191 191)⟩,⟨Z477,Z1416,(R Z2564 u178 178),Z3908⟩,⟨(R u48 Z752 48),Z1540,(R (R Z2752 u113 113) u125 125),Z3989⟩,⟨Z990,Z1746,(R u57 Z2925 57),Z4070⟩⟩,⟨⟨(R u6 Z256 6),Z1322,Z2243,Z3303⟩,⟨(R Z552 u140 140),Z1468,(R Z2616 u179 179),Z3928⟩,⟨Z860,Z1569,Z2785,Z4011⟩,⟨Z1048,Z1860,(R u57 Z3013 57),(R Z4090 u100 100)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1378,(R u48 Z2383 48),Z3382⟩,⟨Z633,Z1493,(R u56 Z2653 56),Z3951⟩,⟨Z896,(R (R Z1609 u64 64) u160 160),(R u56 Z2811 56),Z4030⟩,⟨(R u70 Z1103 70),(R u70 Z1951 70),(R (R Z3101 u122 122) u123 123),(R Z4112 u100 100)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1394,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3645⟩,⟨(R Z709 u143 143),Z1520,Z2677,Z3973⟩,⟨Z942,Z1629,(R Z2856 u120 120),Z4049⟩,⟨(R u71 Z1156 71),(R u48 Z2016 48),(R (R Z3180 u64 64) u190 190),Z4150⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1280,(R (R Z2194 u41 41) u171 171),Z3245⟩,⟨Z484,Z1420,Z2580,Z3912⟩,⟨Z771,Z1547,(R u56 Z2756 56),(R Z3995 u107 107)⟩,⟨Z1001,Z1754,(R u57 Z2948 57),Z4075⟩⟩,⟨⟨(R u70 Z272 70),(R Z1347 u155 155),Z2329,Z3317⟩,⟨Z575,(R (R Z1479 u89 89) u125 125),Z2627,Z3934⟩,⟨Z873,Z1573,Z2796,Z4015⟩,⟨Z1057,(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R Z3073 u64 64) u188 188),Z4096⟩⟩,⟨⟨(R u71 Z308 71),Z1382,(R u48 Z2389 48),Z3390⟩,⟨(R u70 Z667 70),Z1500,Z2657,(R Z3955 u100 100)⟩,⟨Z907,(R (R Z1613 u64 64) u160 160),(R u56 Z2815 56),Z4034⟩,⟨(R u7 Z1127 7),(R u7 Z1968 7),(R u57 Z3110 57),(R Z4127 u107 107)⟩⟩,⟨⟨(R u1 Z370 1),Z1404,(R u57 Z2490 57),Z3854⟩,⟨(R u71 Z721 71),Z1526,(R (R Z2698 u100 100) u120 120),Z3977⟩,⟨Z950,Z1637,(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4054 u109 109)⟩,⟨(R u56 Z1170 56),(R u56 (R u48 Z2028 48) 56),Z3198,Z4155⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461642 ok2461642)
