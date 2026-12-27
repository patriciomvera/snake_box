import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16175177961) (lf 286739) (lf 286739)) (node (lf 89464347826477860678565896) (lf 1376296) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 103916399665325) (lf 51133398294557)) (node (node (lf 954862087519273109) (lf 139654890193136) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (lf 11806208974138999439392) (lf 13134568226422340206628)) (node (node (lf 6241624093) (lf 3326251) (lf 6241624093) (lf 6241624093)) (lf 31339638579237) (lf 50033081278531) (lf 136905372803303)) (node (node (lf 15235080355) (lf 3539303) (lf 15235080355) (lf 15235080355)) (lf 101717107974297) (lf 5704933443) (lf 132507057823949))) (node (node (node (lf 1679533) (lf 16712016057) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 128654940913716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9298010295745849426076) (lf 1135028616763703452)) (node (node (lf 118209782210711) (lf 3482023) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226791) (lf 136354072559706) (lf 12819226791) (lf 12819226791)) (lf 97322144410151951708749891) (lf 1044961022799544484)) (node (node (lf 6375612447) (lf 3359035) (lf 6375612447) (lf 6375612447)) (lf 828761849185206420) (lf 1053955576194228418) (lf 109412288176133265261609034)) (node (node (lf 125905424130211) (lf 3424627) (lf 125905424130211) (lf 125905424130211)) (lf 136902151184537) (lf 120960574849172) (lf 62129856929839))) (node (node (node (lf 3422773267) (lf 1711436586065690684) (lf 3422773267) (lf 3422773267)) (node (lf 129205167055019) (lf 138550679928886) (lf 129205167055019) (lf 129205167055019)) (lf 69823216672799) (lf 140202699612319)) (node (node (lf 828750302635278472) (lf 3178773) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783085) (lf 128658296356966) (lf 106114751783085) (lf 106114751783085)) (lf 125908377182403) (lf 131407143526567)) (node (node (lf 14966579351) (lf 3162443) (lf 14966579351) (lf 14966579351)) (lf 105015642841239) (lf 14832738501) (lf 1071986469458690218)) (node (node (lf 30239724216359) (lf 3473789) (lf 30239724216359) (lf 30239724216359)) (lf 103916399648939) (lf 991319) (lf 132507192090855))) (node (node (node (lf 46732801187861) (lf 14093884496544365527102) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 119859653066816) (lf 7315234853) (lf 7315234853)) (lf 140200551866543) (lf 7181459523)) (node (node (lf 120409073868947) (lf 3178789) (lf 120409073868947) (lf 120409073868947)) (lf 3557187603) (lf 127008023044291) (lf 8121032807)) (node (node (lf 2617548835) (lf 3178845) (lf 2617548835) (lf 2617548835)) (lf 31339772715033) (lf 14027448519) (lf 68727060930637)) (node (node (lf 127005338427555) (lf 117657945423896) (lf 127005338427555) (lf 127005338427555)) (lf 33539064504349) (lf 104576584825608357357895706) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597587) (lf 8892402629997261095088) (lf 1597587) (lf 1597587)) (node (lf 101716705222823) (lf 131952670539816) (lf 101716705222823) (lf 101716705222823)) (lf 139100906021021) (lf 68725718556701)) (node (node (lf 47832447000599) (lf 138555110064320) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468971) (lf 125358687682646) (lf 7449468971) (lf 7449468971)) (lf 12953575609) (lf 130307766132963)) (node (node (lf 14832345243) (lf 3309873) (lf 14832345243) (lf 14832345243)) (lf 11363464596172608782356) (lf 12175328513094859710530) (lf 132506789388457)) (node (node (lf 1351717) (lf 3457387) (lf 1351717) (lf 1351717)) (lf 136902151184567) (lf 5839151123) (lf 139104127590605))) (node (node (node (lf 148439304618014) (lf 8389615707) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831894059) (lf 139650057355316) (lf 58827831894059) (lf 58827831894059)) (lf 35738356244527) (lf 52232909938767)) (node (node (lf 963870386419859607) (lf 3195149) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1450033) (lf 1884262) (lf 1450033) (lf 1450033)) (lf 13624729795) (lf 61029808365607)) (node (node (lf 4228112407) (lf 3178813) (lf 4228112407) (lf 4228112407)) (lf 93694038668630720082395158) (lf 6241755211) (lf 109412288176132714901618730)) (node (node (lf 99517413531813) (lf 3375481) (lf 99517413531813) (lf 99517413531813)) (lf 9150449853405433495704) (lf 52232641470487) (lf 69826572574799))) (node (node (node (lf 10403094675) (lf 1711436585126035516) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 117660227125306) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691405495) (lf 1004422578034032798)) (node (node (lf 50031738740763) (lf 3211543) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751766697) (lf 139653412798566) (lf 106114751766697) (lf 106114751766697)) (lf 125358554259650) (lf 1071984270166999206)) (node (node (lf 35736342749213) (lf 3342667) (lf 35736342749213) (lf 35736342749213)) (lf 855785096552530070) (lf 1695823) (lf 1941613)) (node (node (lf 56628540137507) (lf 3383707) (lf 56628540137507) (lf 56628540137507)) (lf 105015911276699) (lf 696345) (lf 140203907735783))) (node (node (node (lf 117108257235091) (lf 140203773386943) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 128655746220096) (lf 12684992683) (lf 12684992683)) (lf 7084410014100092207262) (lf 15772459235)) (node (node (lf 981886983818403986) (lf 3162407) (lf 981886983818403986) (lf 981886983818403986)) (lf 3959840787) (lf 126458200121538) (lf 7584161893)) (node (node (lf 2886000675) (lf 3342687) (lf 2886000675) (lf 2886000675)) (lf 35737953542169) (lf 16040714443) (lf 110016382146554406048989228)) (node (node (lf 1035923583082487970) (lf 128653061865496) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 35738221977645) (lf 122610379350171) (lf 9372026984762097385646)))) (node (node (node (node (lf 11275534473) (lf 811091) (lf 11275534473) (lf 11275534473)) (node (lf 97318121808009) (lf 100067638165556) (lf 97318121808009) (lf 97318121808009)) (lf 139101174472877) (lf 139103053766869)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (node (lf 91277957943850287122169894) (lf 136353804124246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12953559217) (lf 130307497681061)) (node (node (lf 12684861589) (lf 3473717) (lf 12684861589) (lf 12684861589)) (lf 101716973740197) (lf 120410282221763) (lf 1080992019110461608)) (node (node (lf 55528357437477) (lf 3309935) (lf 55528357437477) (lf 55528357437477)) (lf 106115288703145) (lf 1744981) (lf 8855504637150434525356))) (node (node (node (lf 13825851550) (lf 8523833403) (lf 13825851550) (lf 13825851550)) (node (lf 10994736881380318609451) (lf 117659958689846) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738356211743) (lf 69825364451359)) (node (node (lf 2214797333) (lf 3326221) (lf 2214797333) (lf 2214797333)) (node (lf 35737416605737) (lf 2064508) (lf 35737416605737) (lf 35737416605737)) (lf 1613893) (lf 13208364209916567142438)) (node (node (lf 10805829787) (lf 3375425) (lf 10805829787) (lf 10805829787)) (lf 11437260579666835849238) (lf 7315497029) (lf 130307900334283)) (node (node (lf 810742502202319010) (lf 3473785) (lf 810742502202319010) (lf 810742502202319010)) (lf 94905178124558541550665770) (lf 14899929286) (lf 61030076833839))) (node (node (node (lf 12013756563) (lf 139104060407996) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 126456320278586) (lf 3288703019) (lf 3288703019)) (lf 106115691372719) (lf 1859683)) (node (node (lf 102815008792731) (lf 3195163) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912544936) (lf 139653681234026) (lf 864788446912544936) (lf 864788446912544936)) (lf 5302181955) (lf 1908841)) (node (node (lf 88521357631641) (lf 3424597) (lf 88521357631641) (lf 88521357631641)) (lf 1515577) (lf 7449747535) (lf 62129722712109)) (node (node (lf 10847144912193109418018) (lf 3506559) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 855787295844221082) (lf 52233044189259) (lf 140203907735727))) (node (node (node (lf 99516339658901) (lf 17114833089) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 139650862661696) (lf 15906250925) (lf 15906250925)) (lf 9371810785588483047582) (lf 15504007363)) (node (node (lf 1946378261) (lf 3375401) (lf 1946378261) (lf 1946378261)) (lf 12148170899) (lf 663623) (lf 7047258153)) (node (node (lf 6644129827) (lf 3391845) (lf 6644129827) (lf 6644129827)) (lf 66524279119897) (lf 8781650092566125297862) (lf 132507057873101)) (node (node (lf 1384489) (lf 139648178307096) (lf 1384489) (lf 1384489)) (lf 68723839311901) (lf 999920078253801626) (lf 13577312605488510992464)))) (node (node (node (node (lf 630813) (lf 1859763) (lf 630813) (lf 630813)) (node (lf 128104984289417) (lf 117659824472116) (lf 128104984289417) (lf 128104984289417)) (lf 7084401006900703232156) (lf 139103053717709)) (node (node (lf 118209782161559) (lf 3326211) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 125358956118106) (lf 16040468655) (lf 16040468655)) (lf 5033730115) (lf 128108474179749)) (node (node (lf 1302559) (lf 3424567) (lf 1302559) (lf 1302559)) (lf 101716973625493) (lf 129206509461699) (lf 1925227)) (node (node (lf 10773348923201055662114) (lf 3457393) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 136901614280873) (lf 121510330671253) (lf 1957999))) (node (node (node (lf 3422724115) (lf 2072701) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 126456051843126) (lf 129204227498147) (lf 129204227498147)) (lf 69823216705591) (lf 122610245099727)) (node (node (lf 6789122479188201341064) (lf 3260687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11215908654132681343016) (lf 131956697071716) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 6778691653) (lf 128108608643239)) (node (node (lf 10671579287) (lf 3522881) (lf 10671579287) (lf 10671579287)) (lf 105015777091751) (lf 14832738507) (lf 131407411962027)) (node (node (lf 1026919682631073957) (lf 3375485) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 94905178124557991190806554) (lf 122060220711062) (lf 69826438291503))) (node (node (node (lf 29139004465171) (lf 1720444884832075838) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703013) (lf 138550948364346) (lf 3288703013) (lf 3288703013)) (lf 140200686117023) (lf 6778806307)) (node (node (lf 120409073885339) (lf 3178785) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466419) (lf 138555109113976) (lf 1466419) (lf 1466419)) (lf 56630687883331) (lf 57731273498665)) (node (node (lf 88521290514584) (lf 3359067) (lf 88521290514584) (lf 88521290514584)) (lf 66524279136309) (lf 7449731143) (lf 68726792478765)) (node (node (lf 100617059377319) (lf 100065759117336) (lf 100617059377319) (lf 100617059377319)) (lf 1548349) (lf 52232909905947) (lf 140203773485263))) (node (node (node (lf 810733705035423890) (lf 16980582641) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8707709976289488486564) (lf 125358553464916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11806208975238779568176) (lf 8634112179769926238370)) (node (node (lf 4093911069) (lf 3162411) (lf 4093911069) (lf 4093911069)) (lf 12550824099) (lf 663561) (lf 8121032745)) (node (node (lf 12013838499) (lf 3359079) (lf 12013838499) (lf 12013838499)) (lf 66524279021593) (lf 14027440332) (lf 130307900350637)) (node (node (lf 89464347826477860678582308) (lf 105564391079976) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557187765) (lf 122060489179290) (lf 13577312604388730732592))))) (node (node (node (node (node (lf 548883) (lf 16175177937) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 125355600674856) (lf 97318121824421) (lf 97318121824421)) (lf 103916399665309) (lf 68725718605901)) (node (node (lf 1237015) (lf 139654890193088) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 138552693194836) (lf 7449485359) (lf 7449485359)) (lf 106115691421881) (lf 13134550210374361710628)) (node (node (lf 10805813403) (lf 3440943) (lf 10805813403) (lf 10805813403)) (lf 33538661834789) (lf 58829979639883) (lf 132506789404841)) (node (node (lf 12013887651) (lf 3359083) (lf 12013887651) (lf 12013887651)) (lf 136901614297269) (lf 5704933395) (lf 132507057823917))) (node (node (node (lf 13691617436) (lf 16712007864) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034107016) (lf 131953475846196) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9298023808193998979228) (lf 1135028616763637916)) (node (node (lf 819742003801809042) (lf 3547567) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16040452263) (lf 138553095848026) (lf 16040452263) (lf 16040452263)) (lf 13356277955) (lf 1062975421309026468)) (node (node (lf 2080595991) (lf 3391803) (lf 2080595991) (lf 2080595991)) (lf 846776247694688404) (lf 1053962173398221003) (lf 109412288176133265261609002)) (node (node (lf 99517413499043) (lf 3473779) (lf 99517413499043) (lf 99517413499043)) (lf 136901614182553) (lf 120960574849172) (lf 69826572574823))) (node (node (node (lf 5570256915) (lf 1711436586065559612) (lf 5570256915) (lf 5570256915)) (node (lf 129205167022243) (lf 139650191573046) (lf 129205167022243) (lf 129205167022243)) (lf 96111964126363120197550110) (lf 140202699579599)) (node (node (lf 828750302635262088) (lf 3195157) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106114751783081) (lf 131956831289446) (lf 106114751783081) (lf 106114751783081)) (lf 125908377247941) (lf 127008828350631)) (node (node (lf 14966841503) (lf 3195211) (lf 14966841503) (lf 14966841503)) (lf 100617327796375) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 56628003282983) (lf 3506557) (lf 56628003282983) (lf 56628003282983)) (lf 103916399648923) (lf 712729) (lf 140203907735787))) (node (node (node (lf 10182981046451145187346) (lf 17114718431) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315365933) (lf 1572928) (lf 7315365933) (lf 7315365933)) (lf 140200551866527) (lf 7181459491)) (node (node (lf 837756402579759250) (lf 3195173) (lf 837756402579759250) (lf 837756402579759250)) (lf 3959873587) (lf 127008023109831) (lf 66527500754985)) (node (node (lf 2885984291) (lf 3277149) (lf 2885984291) (lf 2885984291)) (lf 66524279136297) (lf 14966989007) (lf 68727060930605)) (node (node (lf 127005875298467) (lf 1245208) (lf 127005875298467) (lf 127005875298467)) (lf 68723570860085) (lf 104576584816600607743361050) (lf 9372026984762366017710)))) (node (node (node (node (lf 1597603) (lf 1007715) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 136350717116456) (lf 128105521160359) (lf 128105521160359)) (lf 106115557138605) (lf 12839352759550854397980)) (node (node (lf 47832446984211) (lf 3162371) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243495) (lf 126458199326806) (lf 4228243495) (lf 4228243495)) (lf 12953575601) (lf 128108474425541)) (node (node (lf 10805813397) (lf 3375413) (lf 10805813397) (lf 10805813397)) (lf 11363446580124630417428) (lf 113813212455107) (lf 136904835899561)) (node (node (lf 29139809902627) (lf 3309933) (lf 29139809902627) (lf 29139809902627)) (lf 101717107875993) (lf 6107586627) (lf 139104127590573))) (node (node (node (lf 1433759) (lf 8389615675) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 102266795671606) (lf 58827831861283) (lf 58827831861283)) (lf 35738356244511) (lf 69825364451415)) (node (node (lf 963870386419851410) (lf 3244301) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737416622121) (lf 1917034) (lf 35737416622121) (lf 35737416622121)) (lf 15235342531) (lf 13208364209916567371846)) (node (node (lf 6375596055) (lf 3277119) (lf 6375596055) (lf 6375596055)) (lf 11437260579666835947558) (lf 7315497035) (lf 131407546245347)) (node (node (lf 125905692598437) (lf 3408249) (lf 125905692598437) (lf 125905692598437)) (lf 9150449853405299277976) (lf 52232641372183) (lf 69826572574767))) (node (node (node (lf 12013707411) (lf 16980484317) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 119859250413626) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691405487) (lf 1144036915530088606)) (node (node (lf 50031738707987) (lf 3227927) (lf 50031738707987) (lf 50031738707987)) (node (lf 132503030833321) (lf 131957099724906) (lf 132503030833321) (lf 132503030833321)) (lf 1026937276964839618) (lf 1044962122311188646)) (node (node (lf 35736342749209) (lf 3457359) (lf 35736342749209) (lf 35736342749209)) (lf 828762948696850582) (lf 5436465227) (lf 62129722712165)) (node (node (lf 56628540203047) (lf 3408255) (lf 56628540203047) (lf 56628540203047)) (lf 105015911211163) (lf 8120868889) (lf 132507192058063))) (node (node (node (lf 99516339626131) (lf 140203706269886) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 131954281152576) (lf 15906218155) (lf 15906218155)) (lf 9371810785588751548590) (lf 15369789635)) (node (node (lf 981886983952621714) (lf 3211559) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282405043) (lf 126458200178887) (lf 62129454227497)) (node (node (lf 3422871587) (lf 3514795) (lf 3422871587) (lf 3422871587)) (lf 66524816023605) (lf 14966972615) (lf 110016824881924623630434348)) (node (node (lf 1035927981128999074) (lf 131951596797976) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 35738221977629) (lf 121510733373595) (lf 9372022478413690945710)))) (node (node (node (node (lf 1245321) (lf 811059) (lf 1245321) (lf 1245321)) (node (lf 128104984289445) (lf 102266661453876) (lf 128104984289445) (lf 128104984289445)) (lf 139101174472861) (lf 121510733455517)) (node (node (lf 118207768879251) (lf 3227907) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 138552827412566) (lf 11879702699) (lf 11879702699)) (lf 12953559201) (lf 125909316706469)) (node (node (lf 14832345237) (lf 3522869) (lf 14832345237) (lf 14832345237)) (lf 101716973740181) (lf 129206375243971) (lf 1117020816129425576)) (node (node (lf 55528894308389) (lf 3375473) (lf 55528894308389) (lf 55528894308389)) (lf 106115288703129) (lf 51132995624981) (lf 9298240007368015970476))) (node (node (node (lf 1204243) (lf 8255266907) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 119858981978166) (lf 102816082665643) (lf 102816082665643)) (lf 69823350956087) (lf 69825364418639)) (node (node (lf 3825410069) (lf 3162383) (lf 3825410069) (lf 3825410069)) (node (lf 62125695672361) (lf 2080894) (lf 62125695672361) (lf 62125695672361)) (lf 6778560579) (lf 13208364209366475784230)) (node (node (lf 10805829783) (lf 3408193) (lf 10805829783) (lf 10805829783)) (lf 11437260579116744491030) (lf 7315628109) (lf 130307900334251)) (node (node (lf 1026915284316102818) (lf 3539321) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 94905178124558541550665754) (lf 14899929238) (lf 69826438324303))) (node (node (node (lf 801725406134829203) (lf 2089087) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3020251173) (lf 128655343566906) (lf 3020251173) (lf 3020251173)) (lf 106115691372703) (lf 6913040483)) (node (node (lf 120407194837147) (lf 3244315) (lf 120407194837147) (lf 120407194837147)) (node (lf 1080969475564880044) (lf 136355548954736) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 6912794691) (lf 62129454243941)) (node (node (lf 106113677910173) (lf 3359063) (lf 106113677910173) (lf 106113677910173)) (lf 35737953558581) (lf 5302214727) (lf 68726792478821)) (node (node (lf 96218610196643) (lf 3539327) (lf 96218610196643) (lf 96218610196643)) (lf 855787295844155546) (lf 52233044189211) (lf 140203773485287))) (node (node (node (lf 117108525703317) (lf 17114800369) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 117661971955796) (lf 12684992677) (lf 12684992677)) (lf 9371806279240076607646) (lf 15504007331)) (node (node (lf 4093878299) (lf 3424553) (lf 4093878299) (lf 4093878299)) (lf 12550856883) (lf 5436399625) (lf 8121098345)) (node (node (lf 87650737709102135901454371) (lf 3424613) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35737953443865) (lf 1712209) (lf 132507057873069)) (node (node (lf 26940786663461) (lf 98967321215016) (lf 26940786663461) (lf 26940786663461)) (lf 68723570810925) (lf 122060556427418) (lf 13577312605488510992432)))) (node (node (node (node (lf 147339658756124) (lf 1851570) (lf 147339658756124) (lf 147339658756124)) (node (lf 6789194545579406164104) (lf 1474612) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9298023808194401697964) (lf 139103053717661)) (node (node (lf 100615985488019) (lf 3350935) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 126458467762266) (lf 11745452199) (lf 11745452199)) (lf 5570601027) (lf 130307497435301)) (node (node (lf 2214846491) (lf 3473719) (lf 2214846491) (lf 2214846491)) (lf 103915996881045) (lf 129207314800843) (lf 61030211084331)) (node (node (lf 10773348927599370608674) (lf 3482023) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 136901614280857) (lf 14765695172) (lf 62129856929895))) (node (node (node (lf 5570207763) (lf 68727732019261) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 128655075131446) (lf 129205167038635) (lf 129205167038635)) (lf 69823216705583) (lf 140202699612375)) (node (node (lf 720660063086346376) (lf 3293455) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11216124826914795126824) (lf 136354743648356) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 55531042086981) (lf 131407277777095)) (node (node (lf 12819095707) (lf 3547567) (lf 12819095707) (lf 12819095707)) (lf 105015777091735) (lf 15906480331) (lf 131407411765419)) (node (node (lf 1368103) (lf 3391869) (lf 1368103) (lf 1368103)) (lf 105016045559987) (lf 712789) (lf 110620845065368920025317422))) (node (node (node (lf 46732801122323) (lf 1720444884831944766) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094042157) (lf 139650460008506) (lf 4094042157) (lf 4094042157)) (lf 105015911309487) (lf 7181492323)) (node (node (lf 102815008776339) (lf 3211553) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691421747) (lf 139654620758136) (lf 3691421747) (lf 3691421747)) (lf 56630687948871) (lf 66528037642343)) (node (node (lf 105563922088092) (lf 3391835) (lf 105563922088092) (lf 105563922088092)) (lf 35737953558569) (lf 7449862223) (lf 68727060930661)) (node (node (lf 127005338443943) (lf 102264782405656) (lf 127005338443943) (lf 127005338443943)) (lf 35738222026805) (lf 104576584825608357357961290) (lf 140203773485231))) (node (node (node (lf 954848893111279762) (lf 16980582593) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (lf 11806208975238779568160) (lf 1876069)) (node (node (lf 6241394717) (lf 3195179) (lf 6241394717) (lf 6241394717)) (lf 12550824083) (lf 12101532530699875680264) (lf 132506789404901)) (node (node (lf 15235063971) (lf 3408231) (lf 15235063971) (lf 15235063971)) (lf 94300641436780481776779288) (lf 16107839692) (lf 139104127639757)) (node (node (lf 89464347790445215167578120) (lf 116559507521576) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557187757) (lf 1810525) (lf 16175194349))))) (node (node (node (node (node (lf 141841429446674) (lf 16175145169) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716168335525) (lf 126455112319016) (lf 101716168335525) (lf 101716168335525)) (lf 139100906021045) (lf 68725718605853)) (node (node (lf 30238247673875) (lf 139654890127552) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154468903) (lf 139652204838996) (lf 3154468903) (lf 3154468903)) (lf 106115691421857) (lf 13134568224772871192612)) (node (node (lf 10537361557) (lf 3178801) (lf 10537361557) (lf 10537361557)) (lf 29140480991253) (lf 58829979607107) (lf 136904835915945)) (node (node (lf 15235113123) (lf 3391851) (lf 15235113123) (lf 15235113123)) (lf 106115288719529) (lf 6107619411) (lf 139104396091597))) (node (node (node (lf 385055) (lf 8523849851) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (lf 1564735) (lf 1135028616360984732)) (node (node (lf 963857191877664914) (lf 3383707) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040583343) (lf 139652607492186) (lf 16040583343) (lf 16040583343)) (lf 13624713411) (lf 1062977070777794724)) (node (node (lf 4228112411) (lf 3440955) (lf 4228112411) (lf 4228112411)) (lf 846777897163456660) (lf 1679437) (lf 109411845445267746617638954)) (node (node (lf 125905692565667) (lf 3539315) (lf 125905692565667) (lf 125905692565667)) (lf 7084382990303170461848) (lf 1761367) (lf 62129856897103))) (node (node (node (lf 82814444134824463330082835) (lf 14020088513050138345532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 105565599039546) (lf 837765199746654370) (lf 837765199746654370)) (lf 96114251527134608856825886) (lf 140202699579551)) (node (node (lf 1269787) (lf 3227925) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 136354877866086) (lf 132503030849705) (lf 132503030849705)) (lf 116561924366530) (lf 131407143297191)) (node (node (lf 8191210140627843104918) (lf 3244363) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015642742935) (lf 15906611405) (lf 1062978719843958954)) (node (node (lf 56628540153895) (lf 3539325) (lf 56628540153895) (lf 56628540153895)) (lf 103916399583387) (lf 8120885273) (lf 132507192090831))) (node (node (node (lf 86321931657363) (lf 17114718399) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 125357211287616) (lf 11879686315) (lf 11879686315)) (lf 140200551833775) (lf 106993846205060452603936802)) (node (node (lf 981871590655615122) (lf 3227941) (lf 981871590655615122) (lf 981871590655615122)) (lf 3691405347) (lf 117661570228418) (lf 7047274537)) (node (node (lf 3422855203) (lf 3342685) (lf 3422855203) (lf 3422855203)) (lf 66524279136281) (lf 13893198023) (lf 68726792429645)) (node (node (lf 127005875364007) (lf 125354526933016) (lf 127005875364007) (lf 127005875364007)) (lf 68723570860077) (lf 104576584825607806998102042) (lf 8855513644349823500462)))) (node (node (node (node (lf 13020446866) (lf 1007699) (lf 13020446866) (lf 13020446866)) (node (lf 128104447402121) (lf 138549740404776) (lf 128104447402121) (lf 128104447402121)) (lf 106115557138589) (lf 12839492372788570325020)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 128657222615126) (lf 7449468967) (lf 7449468967)) (lf 12953575585) (lf 128108474425509)) (node (node (lf 12684894365) (lf 3391797) (lf 12684894365) (lf 12684894365)) (lf 11363464594523139899412) (lf 120410416455883) (lf 136905372803241)) (node (node (lf 55528894275619) (lf 3342701) (lf 55528894275619) (lf 55528894275619)) (lf 136901614297257) (lf 6107586579) (lf 9298240007368016167116))) (node (node (node (lf 1695903) (lf 8523833451) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 105565330604086) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 69823350956091) (lf 52232909938719)) (node (node (lf 1253401) (lf 3260685) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 1966192) (lf 62125695688745) (lf 62125695688745)) (lf 15235375299) (lf 13208364209916567371814)) (node (node (lf 6375858207) (lf 3309887) (lf 6375858207) (lf 6375858207)) (lf 11437260579666835947542) (lf 7315529805) (lf 131407546245323)) (node (node (lf 125906229469349) (lf 3424633) (lf 125906229469349) (lf 125906229469349)) (lf 1531963) (lf 12617996332616565440534) (lf 69826438324327))) (node (node (node (lf 10403111059) (lf 16980484285) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 1523770) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691405471) (lf 1144036915530023070)) (node (node (lf 10404224882845128286226) (lf 3277079) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607917) (lf 136355146301546) (lf 132504104607917) (lf 132504104607917)) (lf 125358554316997) (lf 1071984270166769830)) (node (node (lf 35736342732825) (lf 3162451) (lf 35736342732825) (lf 35736342732825)) (lf 855785096552431766) (lf 5436465223) (lf 68727060930667)) (node (node (lf 10846928735012546469922) (lf 3441023) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 102816351084699) (lf 991257) (lf 132507192058031))) (node (node (node (lf 117108525670547) (lf 17114833145) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 136352327729216) (lf 11879686309) (lf 11879686309)) (lf 9371810785588751548574) (lf 15369789603)) (node (node (lf 1286173) (lf 3227943) (lf 1286173) (lf 1286173)) (lf 12550840499) (lf 5436399685) (lf 8121032805)) (node (node (lf 6644097059) (lf 3260771) (lf 6644097059) (lf 6644097059)) (lf 31339638497305) (lf 16040714439) (lf 132507057873125)) (node (node (lf 1035927981531660455) (lf 136349643374616) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 68723839311925) (lf 122610245001371) (lf 1974385)))) (node (node (node (node (lf 1376393) (lf 679987) (lf 1376393) (lf 1376393)) (node (lf 128105521160357) (lf 105565196386356) (lf 128105521160357) (lf 128105521160357)) (lf 139100905971885) (lf 139103053766861)) (node (node (lf 100615985504407) (lf 3260675) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 139652339056726) (lf 11879702695) (lf 11879702695)) (lf 7121298999747529801888) (lf 130307766132933)) (node (node (lf 14832607389) (lf 3359031) (lf 14832607389) (lf 14832607389)) (lf 99517816152213) (lf 129207314784459) (lf 1117024664621465768)) (node (node (lf 55528894341157) (lf 3408241) (lf 55528894341157) (lf 55528894341157)) (lf 136902151184565) (lf 6241820693) (lf 9298226494919463764140))) (node (node (node (lf 1543675923) (lf 8255266875) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 1490998) (lf 129204361732267) (lf 129204361732267)) (lf 69823350956079) (lf 69825364418591)) (node (node (lf 88520954929301) (lf 3211535) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446957) (lf 126459138850916) (lf 62126769446957) (lf 62126769446957)) (lf 55531042021443) (lf 131407277777123)) (node (node (lf 12819112095) (lf 3440961) (lf 12819112095) (lf 12819112095)) (lf 101717107957927) (lf 14027432139) (lf 130307900137643)) (node (node (lf 1026919682362613922) (lf 3187075) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 94905178124558541550600218) (lf 14430027926) (lf 69826438324271))) (node (node (node (lf 1220629) (lf 69826438225983) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 131953878499386) (lf 4094009387) (lf 4094009387)) (lf 140200686117047) (lf 7181475939)) (node (node (lf 102814874558611) (lf 3277083) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080969475564880040) (lf 138554572243056) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 6912860231) (lf 66527500755045)) (node (node (lf 106113677910169) (lf 3408215) (lf 106113677910169) (lf 106113677910169)) (lf 31339772813353) (lf 7449731147) (lf 59930565189677)) (node (node (lf 100616656707747) (lf 92369177608216) (lf 100616656707747) (lf 100616656707747)) (lf 846779546229620890) (lf 51133398278171) (lf 131407411994831))) (node (node (node (lf 117110136316053) (lf 17114800321) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 119860995244116) (lf 15906218149) (lf 15906218149)) (lf 1581121) (lf 15772442819)) (node (node (lf 6241361947) (lf 3457321) (lf 6241361947) (lf 6241361947)) (lf 12282388643) (lf 581641) (lf 66528037642281)) (node (node (lf 11208532131) (lf 3457381) (lf 11208532131) (lf 11208532131)) (lf 66524816023593) (lf 7583965263) (lf 139104127639781)) (node (node (lf 31338833174565) (lf 100066832859176) (lf 31338833174565) (lf 31338833174565)) (lf 68723570810909) (lf 999920078253801626) (lf 13577312605488510795824)))) (node (node (node (node (lf 1417373) (lf 2039929) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 125356405981236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9298023808194401697948) (lf 1135028616763703500)) (node (node (lf 118208171532435) (lf 3416479) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 128657491050586) (lf 12819226795) (lf 12819226795)) (lf 6644342851) (lf 1062977070778040516)) (node (node (lf 2214846487) (lf 3522871) (lf 2214846487) (lf 2214846487)) (lf 846777897163571364) (lf 129207314768067) (lf 59930565173291)) (node (node (lf 95119098552483) (lf 3359091) (lf 95119098552483) (lf 95119098552483)) (lf 106115288604825) (lf 14765695124) (lf 69826572574827))) (node (node (node (lf 1812127763) (lf 68726792364093) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 131953610063926) (lf 102816082649251) (lf 102816082649251)) (lf 69823216705567) (lf 122610245099679)) (node (node (lf 828750302635278484) (lf 3326223) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11216124835161333678124) (lf 138553766936676) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 117111747289283) (lf 131407277777063)) (node (node (lf 14966579355) (lf 3359043) (lf 14966579355) (lf 14966579355)) (lf 101717107859607) (lf 14027432133) (lf 129207851638955)) (node (node (lf 30239321546787) (lf 3416479) (lf 30239321546787) (lf 30239321546787)) (lf 105016045559979) (lf 8120885333) (lf 110621361578709332567638062))) (node (node (node (lf 29139004497941) (lf 14093884496544365527102) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315267629) (lf 116561118134336) (lf 7315267629) (lf 7315267629)) (lf 105015911309471) (lf 6913024067)) (node (node (lf 120407194820755) (lf 3277089) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959857203) (lf 139654889193596) (lf 3959857203) (lf 3959857203)) (lf 118211393151171) (lf 7584161895)) (node (node (lf 105563922088088) (lf 3440987) (lf 105563922088088) (lf 105563922088088)) (lf 35737953558553) (lf 100949364644900102929465414) (lf 62129722662989)) (node (node (lf 127005875314855) (lf 105563317338136) (lf 127005875314855) (lf 127005875314855)) (lf 68723839311931) (lf 104575551798932480008470554) (lf 140203773452495))) (node (node (node (lf 954862087250813074) (lf 16980517057) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3288719403) (lf 128657088397396) (lf 3288719403) (lf 3288719403)) (lf 11806208975238779502624) (lf 59930162520101)) (node (node (lf 4093878293) (lf 3244331) (lf 4093878293) (lf 4093878293)) (lf 6863008549520194945170) (lf 1663051) (lf 136904835916005)) (node (node (lf 11476983971) (lf 3424615) (lf 11476983971) (lf 11476983971)) (lf 106115288719541) (lf 5839167571) (lf 139104127639725)) (node (node (lf 89464347826474012186542088) (lf 117659019165736) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557187741) (lf 51133398294605) (lf 16175194345))))) (node (node (node (node (node (lf 1335443) (lf 16175145137) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 128654135607336) (lf 128104447402149) (lf 128104447402149)) (lf 139100906021037) (lf 68725718556749)) (node (node (lf 30238650343447) (lf 139654621692096) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 1753174) (lf 4228243499) (lf 4228243499)) (lf 12953575613) (lf 13134568226422339960868)) (node (node (lf 12684861595) (lf 3211569) (lf 12684861595) (lf 12684861595)) (lf 11363464596172608782372) (lf 12175256455500821782594) (lf 136905372803301)) (node (node (lf 8338730055520019054755) (lf 3441003) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115288719513) (lf 5839151171) (lf 139104396091565))) (node (node (node (lf 647215) (lf 8389615723) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 138550545711156) (lf 58827831877675) (lf 58827831877675)) (lf 35738356244535) (lf 1826911)) (node (node (lf 963870386017198226) (lf 3178765) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8781505959783715651750) (lf 1867876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15235326147) (lf 1892455)) (node (node (lf 6375596059) (lf 3522875) (lf 6375596059) (lf 6375596059)) (lf 1499191) (lf 5167996997) (lf 109412288176133265261412394)) (node (node (lf 125906229436579) (lf 3252619) (lf 125906229436579) (lf 125906229436579)) (lf 9150449853405433594024) (lf 6376054855) (lf 62129856897071))) (node (node (node (lf 10134659219) (lf 14020088513050138345532) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 116560715481146) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 96114251522628260181950494) (lf 1144036915530088654)) (node (node (lf 50031738724379) (lf 3277077) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607919) (lf 138553901154406) (lf 132504104607919) (lf 132504104607919)) (lf 125358017388738) (lf 1071984270166999238)) (node (node (lf 1318945) (lf 3293515) (lf 1318945) (lf 1318945)) (lf 855785096552530086) (lf 8707854109071898132676) (lf 1071985919098699946)) (node (node (lf 56628003266595) (lf 3359103) (lf 56628003266595) (lf 56628003266595)) (lf 105015911276715) (lf 991317) (lf 132507192090799))) (node (node (node (lf 99516071190675) (lf 17114587327) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 126456722931776) (lf 11611234469) (lf 11611234469)) (lf 140200551833759) (lf 15504023779)) (node (node (lf 981886983952629915) (lf 3309861) (lf 981886983952629915) (lf 981886983952629915)) (lf 3691405331) (lf 126457663250626) (lf 66528037642341)) (node (node (lf 6644080675) (lf 3318163) (lf 6644080675) (lf 6644080675)) (lf 35737953542185) (lf 14966972619) (lf 68726792429613)) (node (node (lf 819750800968704162) (lf 126454038577176) (lf 819750800968704162) (lf 819750800968704162)) (lf 68723570860061) (lf 122610379350219) (lf 9372026984762365821102)))) (node (node (node (node (lf 2751668233) (lf 1007667) (lf 2751668233) (lf 2751668233)) (node (lf 101716705222821) (lf 139649252048936) (lf 101716705222821) (lf 101716705222821)) (lf 139101174472885) (lf 121510733455565)) (node (node (lf 10256777031044749778962) (lf 3195139) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7449600047) (lf 131955757547606) (lf 7449600047) (lf 7449600047)) (lf 12953559225) (lf 130307497681093)) (node (node (lf 14832378013) (lf 3424565) (lf 14832378013) (lf 14832378013)) (lf 11363464596172608667668) (lf 129206509478091) (lf 1117024664621465828)) (node (node (lf 29140078370853) (lf 3285391) (lf 29140078370853) (lf 29140078370853)) (lf 136901614297241) (lf 102157552558725185994768402) (lf 9298240007368016167084))) (node (node (node (lf 1695919) (lf 8523833435) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 116560447045686) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356211759) (lf 69825364451407)) (node (node (lf 18143619768341) (lf 3293453) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 2031736) (lf 62126769446959) (lf 62126769446959)) (lf 1017924579749298371) (lf 13208337187768711561254)) (node (node (lf 86441664369572614550798358) (lf 3350935) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11437233557518980268054) (lf 6241755205) (lf 131407546245291)) (node (node (lf 125906229502117) (lf 3449251) (lf 125906229502117) (lf 125906229502117)) (lf 33539064487979) (lf 122609976533143) (lf 61030076833871))) (node (node (node (lf 12013723795) (lf 16980353213) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (lf 140200686117051) (lf 1144036915261587614)) (node (node (lf 10404368998033204142098) (lf 3162395) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607913) (lf 138554169589866) (lf 132504104607913) (lf 132504104607913)) (lf 1630279) (lf 1071983720075411622)) (node (node (lf 1297054836638056472) (lf 3342675) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 855784546461073558) (lf 6376005711) (lf 62129722712141)) (node (node (lf 10847144907794660253730) (lf 3473791) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 855787295844221098) (lf 1794139) (lf 140203907735759))) (node (node (node (lf 117110136283283) (lf 17114833137) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 138551351017536) (lf 12685025453) (lf 12685025453)) (lf 9371810785588751483038) (lf 15772475619)) (node (node (lf 2214830107) (lf 3309863) (lf 2214830107) (lf 2214830107)) (lf 12148170915) (lf 581701) (lf 66527500738601)) (node (node (lf 3422904355) (lf 3375461) (lf 3422904355) (lf 3422904355)) (lf 66524279119913) (lf 16040845519) (lf 139104396091627)) (node (node (lf 1035927981531652258) (lf 138548666662936) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 68723839311917) (lf 122060556427466) (lf 62129722695729)))) (node (node (node (node (lf 368669) (lf 1666398938913718322) (lf 368669) (lf 368669)) (node (lf 128104447385737) (lf 116560312827956) (lf 128104447385737) (lf 128104447385737)) (lf 139100905971869) (lf 139103053766813)) (node (node (lf 118208171548823) (lf 3293443) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 1785946) (lf 12819243183) (lf 12819243183)) (lf 1597507) (lf 130307766132901)) (node (node (lf 8117414157133615939732) (lf 3408183) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916265447573) (lf 120410416439491) (lf 1117024664621449384)) (node (node (lf 10773132750418941878306) (lf 3441009) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 101716973658265) (lf 12544200348022960848916) (lf 9298240007367613317292))) (node (node (node (lf 1812111379) (lf 8255135803) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 125356540198966) (lf 102815948431523) (lf 102815948431523)) (lf 69823350956063) (lf 12913148743045081579550)) (node (node (lf 101715094462613) (lf 3244303) (lf 101715094462613) (lf 101715094462613)) (node (lf 62126769446953) (lf 128658162139236) (lf 62126769446953) (lf 62126769446953)) (lf 6778626117) (lf 128108608643271)) (node (node (lf 14966595743) (lf 3473729) (lf 14966595743) (lf 14966595743)) (lf 101717107957911) (lf 13758980293) (lf 131407411962059)) (node (node (lf 1026919682631049378) (lf 3219847) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 94905178115550791936065562) (lf 122060220711062) (lf 69826438291535))) (node (node (node (lf 29138736029715) (lf 1720444884832075870) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 136351925076026) (lf 7315234859) (lf 7315234859)) (lf 140200686117039) (lf 6778806339)) (node (node (lf 120407060603027) (lf 3490079) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080969475564863656) (lf 139654083887216) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 6912925767) (lf 7047274597)) (node (node (lf 106113677893785) (lf 3424599) (lf 106113677893785) (lf 106113677893785)) (lf 31339772813337) (lf 6375989319) (lf 68726792478797)) (node (node (lf 127004935774371) (lf 98966247473176) (lf 127004935774371) (lf 127004935774371)) (lf 855786745484361882) (lf 52232909905995) (lf 131407411994799))) (node (node (node (lf 117110136348821) (lf 17114734785) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 1736788) (lf 15906349229) (lf 15906349229)) (lf 35738356260913) (lf 15772442787)) (node (node (lf 2214830101) (lf 3522857) (lf 2214830101) (lf 2214830101)) (lf 12282388627) (lf 663621) (lf 7584161833)) (node (node (lf 11476967587) (lf 3539301) (lf 11476967587) (lf 11476967587)) (lf 66524816023577) (lf 7583965261) (lf 130307900350669)) (node (node (lf 31339370061861) (lf 102265856147496) (lf 31339370061861) (lf 31339370061861)) (lf 95509714830349899919622172) (lf 120960977551514) (lf 13577312605488242360368)))) (node (node (node (node (lf 1679517) (lf 206716307046456) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 126455917625396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9298023808194401632412) (lf 995415378645057692)) (node (node (lf 118209782145171) (lf 3449251) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452267) (lf 131956025983066) (lf 16040452267) (lf 16040452267)) (lf 6644392003) (lf 1062977070778040484)) (node (node (lf 4228128799) (lf 3211577) (lf 4228128799) (lf 4228128799)) (lf 846777897163571348) (lf 981897982156300482) (lf 61030076801067)) (node (node (lf 99517145063587) (lf 3391859) (lf 99517145063587) (lf 99517145063587)) (lf 136902151184553) (lf 14295793812) (lf 62129856929871))) (node (node (node (lf 5570224147) (lf 1711436586065690716) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 136351656640566) (lf 129204361715875) (lf 129204361715875)) (lf 69823216672815) (lf 140202699612367)) (node (node (lf 828746454143238280) (lf 3358995) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97318524526761) (lf 139653278580836) (lf 97318524526761) (lf 97318524526761)) (lf 125907840311491) (lf 128108608413863)) (node (node (lf 12819095703) (lf 3424585) (lf 12819095703) (lf 12819095703)) (lf 105015642841255) (lf 14832771277) (lf 1071986469458690250)) (node (node (lf 56627600613411) (lf 3441021) (lf 56627600613411) (lf 56627600613411)) (lf 105016045559963) (lf 5839167513) (lf 110621361574202983892762670))) (node (node (node (lf 46732801155093) (lf 1720444884026638398) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 117660629778496) (lf 4094009381) (lf 4094009381)) (lf 140200551866551) (lf 6913024035)) (node (node (lf 120409073901723) (lf 3359011) (lf 120409073901723) (lf 120409073901723)) (lf 3557187619) (lf 127007486173379) (lf 62129454243881)) (node (node (lf 105563922071704) (lf 3490139) (lf 105563922071704) (lf 105563922071704)) (lf 66524816023607) (lf 14027448523) (lf 62129722662957)) (node (node (lf 100617059360931) (lf 116558433779736) (lf 100617059360931) (lf 100617059360931)) (lf 33539064504365) (lf 104576584825608357357961242) (lf 140203773452463))) (node (node (node (lf 954862087519248530) (lf 16712081601) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288719399) (lf 131955623329876) (lf 3288719399) (lf 3288719399)) (lf 11806208975238511067168) (lf 13134568226422340206660)) (node (node (lf 6241361941) (lf 3309867) (lf 6241361941) (lf 6241361941)) (lf 1482805) (lf 58829979623499) (lf 128108608659625)) (node (node (lf 12013854883) (lf 3457383) (lf 12013854883) (lf 12013854883)) (lf 101717107974313) (lf 6107603027) (lf 139104396091621)) (node (node (lf 89464347826477860678582280) (lf 119858042454056) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 139101174472891) (lf 68725718605909) (lf 16175194289))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229448a893d12b20cac19685dd0392072c04685ab005222d4448888f000a1284454c4b10b3d01165a6804501be0364454800d05f20f3c59a87410e8e2cb428d8ab1006220945b3404596da2abc5a6880f10162a5c417882915662ac4022800d05f20f3c2128b3508be113c3a08a3514c61d243b7877506be2ab455386e715f626a44d588a5113a24544b8832b16ca1a02022c04501ca04240828a9710522ac45b68aaf169a22fc1e78b3516d21d1a45fc80b05e60bb44288a3514361d243b7877506b22ab455386e715f626ac44e89710cfe12c42d080d1897229da022ca9710522ac44178ab316da2abc5a680c5101e2034405811901a2118c09e8139165a0f3c5af874105e60be417684fd0f321f0c3e98851146a003450d8aad155217ec29c8497094a12a41ac86db0c3e16e440f8a871352229445f895912f2177435686ab0c5216ac0e481cb005222d4448888f000a011402a859e96db2d345b782f9001a2db4454c0df01b22d3c28e8b2d0e8e2ac441288a896df2d341e7813b166a1d043a3853b16d200345b680d90a36008c01882750542061a5b6ca97105e20a45598b6b90da2ac25b4c51d0a322a5c018882f16cf11845594b3582760a9401887d90ad22acc5af8825105e2ac454b80d9165909ee54b8829156220bc5598b5f07b20efc08383c307fe101c2028a630046286c289850f04f6036c00686770e821e643e187d3155a2aa459a880f10160dac36d881f135226ac452889d12f22434356830716cb06ec0c4818684f72a5c4148ab1105e2acc40780310fb61d04334866f154e21bc4368aad15c62abc1b58afb135226ac4d688a5113a227c48a8979121a24d418383090326065413d8a0096c720944178ab1152e101c5b0c51500452d7e3a287430cea19dc00680e101b62a5c41788a9968e2aca13dca9710522ac44198aab165a20bc55980e5009a09ec4548743168f1f6c3ec80309153015429285390a1e14dc01887db054e0aa42d0834f08f2120453b8a35086203dc02f801b029e22a44db88da84f70154292880f101606ec5a385390a1e14dc018827b03b607645548a350d5a0cac2d087a5086229dc014806116bb22d45adc01b16b322444544b4790161d143a1866f0f321ab45544b33878a041c1df80df01c22ccc5a38ab3105a20945558b55965a2ac2599c3d90dce203c4058b33001a2d3c5558827105a1d2c5588ab307fe101c2028a630046286c30a851106d617bc57d863f135626b4018889d113e24344b88997060e19fc0c984b11402151c2b987f10ff21e643cd82a91552076c1534b339666061c5aa8aab0e821d142b48b57854600c25aac1bb07b21b9c407880b104e2ac41ff840514c6286c1b58afb135226ac452889d12f2243418381931402075c5548b538f361ab2599c6e7101619cc33b8aa915561e6c413874b15620ffc2028a6314360dac57d89a913562ccc4d64b51911600125a7c6750a3a1d125a3c0e101be0f14083867b0fda09dc01185450a7617bc31f8031168e1e3c3ed8747169b19d45a5c67700192d1e0838277004614ec2a185450dce0ffc2028a6314360dac40f89ab113a2d1a5a4c0050036222c4da88a6968f03645968aab105a2acc40e880f121a2c6c2f783d907fe101431d8a6314360dac5a2c30900aa16845704b4386562d064d48b3f9392245259dc6e70d012c6e58d8a77105a2acc40580d901c2037c3a48b3b006218fc2f785170a1a003401182f9046e1e2c3c383cf154e2ab422f844f146a298c59a86e7167d2cee58d8a77105a2acc40580d90e92118459d853b0bda008c135878b0f0e0f3c5538aad05e621ac51a887110da1f7c5318aaf15c62cfe1af8afb135622744b88b3d897219fa59dc82d15662c6c2f7863b166f21b45704b3590da2aba58dc82d1566036407080df0e322c6c018846110e221bc4368a63155a2abc59a85ef0c76218c5438af7135226ac452889d12f225c459b8233047a008c59c800c966f0f3c40c82f905da003450d8b3700462ce625e859a966f202c3a4878b04e22a9c15386e70d0219fc0dd81930962280425781db099e1abc5544b358a761484597c4a50b352c6e4058b2f0a36159c28b850d155617cc413882d106a2ac45598a4d01c20364006802305f208dc20383cf10a2117c437886d0e921e2c13a8a3510362ab45578aa7163619cc5788afb155226a44d589ad0f362cce452889d113e25e44b889970d562cc633f84ed0fe12cbe2fb85ef0c7e15bc5598831105a20945268aab156203645968851078a1d0a596c77d0ef6008a595c51b165318fc2f74b2785da0fe41e84b2588722162591c75b16430fb44204b1f86d6298a58ec517095d2c6e1a88359063a286a58cc64315c12c5e0e481cb162b0014014888f136e22d2589c8b500512c4641f8b0f913e26fa586caaf1617171c53b4b09894e129439f4b0783ae1b2a582c86f15ea2ab2581c0990b692c0636d881e95ff07743654afd8d860d3a57dc6e7103d2be6260859e95ef169457a835106be0ddc1b58a3513c6286c1758ae100ea1674427831e95eb1bcc40f4af380ea167a578c6db0dce2aa43338aa695df0dac5164aed945a2bae1ba89f495d317045434ae795ca28b41b58a1095cb0d641af8a1495c72b8c55d8ac50da62b4a571cae3156a1b6c55c4ae38daa1b9c5614ae1955e2b7e53b85bd150d) (q (ReplayFast.packedGroup 6 0x17a459bc23307a52c162318461006117760228aab10662a5c4138ab10bba20b4559886d155e0bcc51a82ed143621c45318353160a26a4452898310de2ab442582fb05f2003440c86150c2e008c203880b0f3221944318b3707a617e4112826709fa129439286a317031d2c5534b378f3201145558833152e209c55885dd105a2acc4368aaf05e628d41768a1b10e2298c1a98b05135622744b889a9114a25e44378aad10962bc417d82f9001a206430a86170046101c40583cd0bd6037c01882990fbe09e455481890db61aac35684cf038a12bc50084b103561a0c5534af18bba0bec17c800d008a2aac4198a97104e2ac4308882d156618fc28b85f907922bc22eec0451556209c5588833152e185430b8023080e18444168ab30bba0f3c1e8823301be17a40188af190da21ac2b68b6e8bbb17740228aab104e2ac44198a970c2a185c0118407105a2acc227846308be11845318031146a2da459b83d501c22bc40068b8115522e16339881a9703209c5588b83154e20b4559886f155a1b4c5c04b838cda206a5c0c827156220b4559886f155a1d2c4138ab110662a5c30a8617004620b4559884b10da21bc5578aad10360d7c57d879b02f626b413c889f0552265c3f94af1904e2ac44168af115652dfe4b88b79937a26aa5b8c91b12ff266c4bf4af190ca21b44378aaf155a206c578835f095619ac338881f0ae22a9c55489ad0ae61d2c3cd889f132e1fc259bc3cb0bf117760228aab104e2ac44198a970c2a185c01184070c2220b4559880f0bce17ac1ea83d104661094227846308be298c0188a350aca206c436886f155e2ab4578835f103e26a44528915065a020c2dc8ae084f70c1c0c486a2808b2dc45588b790bba2acc022827b166e1cec39e824104862dec01885650a32159c2dc800d16fb013c40d4b7b88c619144354b7996e22ac413d804504762de429c861b00452de65b88ab1008a09ec39e873510a20f0440d45dd96e22ac413d80450482090c11d882f0bba2a5c28e851b0a2a0034018802301c20bec30b8b7496e309ec0228241048608ec412882915662a5c28e851b0a2a0034018802316e2038417d846316ef04541e84b7587a22dce0a185f296e309ec0228241048620944148ab3152e14745b48b6d801a2d5607085f292eb22844ba4b1981120cb2406c1c5065509ee0228241047609ec4068ab3104a20bc5588a9701be038406c8031169a2cb4011873f0c2a15bc2f7480d84f60114120823b101a2ac44148a9701be038406c8b69168e2d3401185ef0a8a1cfa406c04504f60f344068b55008a09ec1e68b190e72206a58cc04504760424011861907962cb4120873f169a21ac06d886d163200c213dc045101a09ec2fc8a97105e2acc4148ab116da212c5b88045101a09ec2fc8a97105e2acc4148ab116da08ec407873f103219bc5a6887110de21b44358aa914c62ab4557842508be28d41af8b011352229448a832d0106014c08980230c322c325b8c045101a09ec2fc8a97105e2acc4148ab116da090c11d880b0f321ce45a387c30fa6118c5568aa907a20bcc17682fb146a286c006887110da298c55783530db62c044d488a512f21aac26784af0a82008c30d8b6f8b622b825b6cb6d10a21cbc4354b6d878e2d564288733103509ee0228241047609ec54b882f1566219c022823b0486090413d8a9710522ac4406882f15662db4431873f0ede2ab43ba8aa70e922d5440583d105e60bb417d887110da28d450d800d14c62abc1a986e715f626ac44e89710cfe12c4257856b006219142cd8ae096db206443383d096ab212c39f427b8bee2da45598825156209ec30b8022901b011412083c516aa2acc4068ab110522a5c2fc8b698c822d9e31f8030901b2d545598045077a0f141e0824107fe10145b18a63143621bc5568953155221b440649538cde206a406caaf06d60f64407880d0db6207c4d489ab114a22744a98979121a0c2402a8b690f321cfc5a68b6710d6014c3138083028216b40188643150d2da602a880b0d562d9e40d8739169a21ac02981410062190c26b8a8696bf1a8c34e870b03612d5602283c5047620944178ab1152e10245b3427b8c2a17da022c04504f620641ea8b5516be2acc412882f15622a5c204840716cf17dc5b2c61500452d7e5aa804504f620641ea83d708c611845a380310e862d8c5588829152e18fc2fc4b55808a09ec40c83d507ae1774559846308c200c4287851b16a909ee022827b15662d945a3874716be0f541e982f905f62da40064b5f84f62acc5b28b470e8e1d040228b6316be2ac44148a970a3600c423088bf07ad2d9613d8ab3008a118c1e983d705f20bec0068b5f0e8a2d8c5588829152e19042fc4b6388122cb25afc51d0a262d5654b882915622cd6204893d880e008a13dc045104a20bc5588a9704f614742ee83d5117f0be4448c2fb001917764128ab108122d8a13dc745165a185c2fb4045808a041c13d80df01c22d342d58b47156620945b18ab1165a2d7a2d5c7410e8e09dc250c53b004509ee0228107152e09ec4148b54808b0314407880d1016011401980e1009a0bec06a804901b62a5c1e7882f1052109459a8ab31562117c230844f165a28d40188a6316be1d042a4850f0aca159c27e866f0b7221445548a870bf6187c437886d155a2abc1af8af71352) (ReplayFast.packedGroup 6 0x2e5a5dac083176932fe16d8306997b01544544cbb810616d265cc06f06450ea61d38075075132de64d881a996b064c5d54cb38e720f5a658c1f30fe5323e4168c8e995f1d2433f4cad80be0c2a655c1c50d592f5e0e288170d5a2f5c4cf4ca9886630f4653c32b194b273448cc9af1231328e4e68ca1935e25f264fc193060e2f145d64c9d8cde1cfa64dc007001219e264cc193061d325e15b81fe992b0e6c0614c93856e1fca648c17b1035323e3ce8856991b0e341a54c8b96fe1a02644c1e30d9d321e29085ee990b14842fc4c838cf2206a49cc9d308f6228e45189389903135c63fc7ad0d552c3e587897298fb0e0c175831c98f71eb43564c79896e19fa63bc587111931d631385ee98e70224638c427065931be4138753108131b632a874b0dce19fa447c9b7111d2d765ae802898d70b6c1964c69905a1eb46214c6780ba0c225a8c3db08f52c461b582dd07b60c1a453c8a7003526b658889ac911b22345a84c6587da210a3ddc05f061113fe01487bb1176259c4c84227844e08ac2ef85db018e032c28284ff1691318e5e2868090bb10b442e4941936a250220ec4a50a6e132a20dc41d003a106a630c175067a0c8262fc04f014531761c28c5b83ba08825e5c413179531663e681e10d91315e1c28346988b138c6224c558a821312629c4e1189e1b1c2dc87cd0f9631460508030989f002c27086c7189b1b2c3e681e6989715042654b6596ca1bdc3748a0296cb2d9455c4c498cce1a825b2c6f11411260e36b86f11409229630b8b64908f211c4dc88a51306267439085d7102d30ae207831e9227244c615881e988f0b241114c458f961b1a621c43310b1310641f8c3f978226e261ec43310b5255e4d7895698770e6c4114c39856e080261bcbaf12dd30d63868884888700a42218c339172263c4954c3189ae1aaa617c669103530b603780e100a524a62a789289857228c4d94c2985da0fe418e4c2787220b3c24a48bd92d2226e014889b117930961f183b2984720643a04c2181c217e260fc4a309cd30763db885698370b6c1854c198706208a60bc0e107ad30563c0802291ef228c47b48f3935e23ca609c85b18232f044b74c0f854211ba5fdcc0b10851e163c28bfa981b11545ea4c0b961e243a604c7a3180f194c3554c058ca61e8c36986ac97e311245f84c0383ba1b22600c2f308be0f425ffc2a100612ff648689329253154442b43f792520fda486c9bd121925c64de897097f71e1c01148f1967e23c2359c7ad0d65245648a89c91261227e44f89ac919f26d44674bf990b6156c42c48b58052033c45a88d1936e23425fbc75b0da62eaa5facbc310b52fce20283d097e30bcc1a44bef8986008a5f6c2eb07060d225f5c3dd108523d648881fd1143228447a4be98c722f9e28d85f897cb1e2c0114be390862f864d58bdf937a26ea44ec89d1376210a5eecbc112152f6e243831c97b32cfc4854bd7913a25ea5eac2eb06fa0d225e9c63d0b712f463cc86c8979f14742fc4bcd9146244a5e5c41100452f264d589bd121a0c2a5e3c39910452f164ba8910978726a45e0c9c9138d2efe5d789a8977b26b44d78996977718ec2dc4bb989aa1aaa476c9a711d92ede1d88921914a24825dac4cf0b692de65bc890c97670bac1c1834a97630b741f18306975f27244bc4bad89721a0a5d5c6530d012ea608a86230a7215143a24ba78816008a5d2c8330afe205a5d1c2db138e2734452889f121624c448c830908f602bc1964ba184fa08b25cfc6a10d3e150c3c18022973b1a8434f854309892e6e2b685dc97331f7c2b68030972f090c3a34b958caa1d2c3914b9383ae1c143654b918f821d1a5c7c6550ea61c8258dc6550ea62c843908af793722bc64e489828bbb0a940184045808a2aac4198827152e2ac42ee8af1163601145558af70bba20cc599c5f3152d2bc657b8af10bba0114555882d1566209c5588833152e10242038023166617d42868b45960a21aa599c04515562bdc578882d15660efc4354af7968a2bdc1e18b8e95ef0114555882715622e3c2028a1b07b220cc54b8b4501c220b4559863b150e203c438886d10de298c5578aad10362bdc4d5889d121a0dac183818916662a9c5c4c66b17112e3e0228aab10662a5c5a285dd104e2ac458dcb1b10a12d160228aab104e2ac44168ab310662a5c2ee886f155a21b44388a630c762a1c5578af713562274486880f0bee2e3c42883d9081210142038a1b00460dac29b8b44971f13f40228aab104e2ac44168ab310de2ab4436887114c620cc54b863b150e2abc57b89a9114a260c5b484610c7e2bc44058749109a14ec1e983d10a42089414d881909521c943678b8d8f362aa25c3c53b0bed2bc60228aab105a2acc43185dd008a2aac4198a9715e215a42f74af18bba01145558833152e2bc45c38b8b878617ca5c3c045155620b45598827156221c4531886d155e2bc44378aad170e102401185dd10662a5c2f980451556209c558840514360dac1ec882d156620cc54b880f01be00c43ef8aa9160226ac44e890d060e06240228aab10662a5c07085dd0bde206c5998511154e2e26336800c970f011455588271562101c578c5dd008a2aac4138ab110662a5c4288b1b0be517760228aab105a2acc4138ab110662a5c30a86170046101c5788b05170e17744354b8796d2))) (q (ReplayFast.packedGroup 6 0x37c63a6875b156d37be54385c513c537a600581830a3e1d1a4dec9b7137a29326a9cc0918a7188c2cd4c4f89820032604c59f0226166a4cfc60f133d272604f8348937b21041f18a1a936f20a44158a4a936b129425e89a4933b001c178899c935f0f8c415875b1346302c42049a7803e038a4d2c73f12be1e5a4adc17712b5268e0c98bb093431b4c502499f8bce184c4af8022933b01bc4cdc321063e09cc0d9498f8a3a14542f384c70b3525b616e836703260c1a4b5c42706b611e24b3c51d095d257e39f826b0e8d256e13381b0922b0b8c213835b038a0cac48a847892b31b646a9494f8ce2314a4a6c671189d24be3698c0885270a4c6f4401b925e006a002c92f0009240649789008053259c014489792ce225a4a3c967128d19964c78664915b263c4564899931e226244ac98f1129224e4d3889291cb269c47248cb934e232a462c9a71189250e4db894291f726dc47d48e3936e238a461c9b71185163e4da858e91f326d447c48e9936a23a246bc9af11ad252e4de899e927726f44ad4923937a248a45dc9c9117505ce4e48172924f27244ac49039276249a097c96b025d237e4b5895e8abb266c2ae4817934a205a46bc9a1102d22ee4ce88169173268c40b466592da19922c7c94d0b1d22c64a7858e8abb252c2ae429192060a420b9c8df02e504be46b812e805322ec01448ad917200a200dc8b1003522ae455801a913322b400d40059132001244bc8970009225644a80049127224c0024847904e211a113c835044d34d63698d34974b19545d24ba386ae2e8a619c7a31865327e3788c9e9a7f1d6c69f4c378ca630da671c67119c5348636e8d209637209c58d4d698ca635a26e5c6691b95318617a8c6090bb20c442e46b38cb61aca6bec2f51af935961c38d6497e70bb45f94cb58db232d262cc67318b12e463378b90964b20c45924b938ce62e4a6f6c825164137ae4128858971f209c5c74ba1872a30a2128c2511741354629b8d509117194c32e865f000a066444589b511c137a613282d29bcf0bcc6c34de5822a18946f1c0210845378628d85ee9bbf146c3a24ddd89c61b3a6edc9c710b1376628d873e9baf146c33787d50e7d375638288229ba7128c3654989933626226e8c1ab0445373e39a85f69b9b0c1c487c9af121d26164de89849b971ddc39f85370d39372636888229b8f04f41e84dc58ee21dcc0114dc384760f3a459c8b30051370613582469983135c6604dbf87ea210a6dec28f051a0caa6ddc05d07ea0c226dcc0ff061122be00d8967115d36de4138db58e9a21026d9c70b104536c633786c71b5f13846d6c8bf103536ae4128840911f223c0024da985722d6600d8b59120d308e61183ce9b4f0a0413f832a9b4b09041e74da380aa0c223fcc049020a01fa2a8c5510ff136860bf817d079d367e4e387f2937726f44dd88409b3b099c1e74d9b8392197c3564c338f4a1e9c0148c33088936663d688569b2f090c1e74d9585da0f3a6c9c1570185364631d886a99a717144ef497999a625e26c7c519095d36363f988411b172f7c4ca4c1587ae0f3c08385aa8f1f1e0c60a478d8f1a00843c74d89904e2e526c3c1dd068d25f64d7897d0d5936163758c929b070b8c21c83b29b032c9442c8d7f885a28b26bec1e3069d35ee00f801d0f2111b609f81430b6511ae236802b08d5335666a8b249af328045568ab3149a0adc21684789aef13942b0856d101135d614f82469ae72de41834d718c3618640114d6f891e121c1a34d6d803e008420c4d6b828611ba6b4c6d5103e2efc3574d6786420c74088807a9acb114c04a83489ac7294c1ee8a689ac30d6c6afc2e3084e0caa4cfc99f102d35760d0869e9ab70b7416d8a2a974b12e45d2867f12ea268a6a9c1931aa632d26acc13f0b71355e004800b1a2935563298655158122ce4da88b29aa72f141834d51894a148261bc6ab186e19fa6a7c86b089e22226a6c2dd060d352e16d8b189a93209c3a9883e9a8f209441f4d45856e1fe26a1c6d30cfd25464d789509a830bcc40d4d3f8dd220fc587868092e726bc4b94d3d9a5a273a69dc4331a5d34e639e85f89a5f0b6c63283531a5d34de38388229a6b20943ad8c091a67336441f493f935e24fa698c65b0f5a32aa697c9bf12320cb248ec93b123934b64bf86aa990b00240268c84903b20744404d2b905a2162694c73d07ad349e02880e29a4b199c691c2eb10353486329875b1679347e16c89529a3b0e7424a4d1b901e216268cc4cf0b61345e5e188569a2b0bf440d4ce799ce16ca689c6d31812328c42d4d119946215a687cbeb1a1b2f8440f4d0b85da30ba684c6fd0d91341e5e1881e9a0b13842d8499993362662681c2ed10353406178881a99ff199c0d686ff0d4133f6216885899f71d2c67cc6550d0133de37f869c916f22dc0144cf58df61a72679c8270e9a20fa678c00901c23212677c7c310d533b60c1881a99d72bdc3914ce993562c02673c0830659339628e8b4f079a17e2671c69d0d7612ba670c7490d3d337e1e0874499bb20ac1f1884297d720ac5f54cdb8f46215a4d6cafb0eb626b266ccbaf1371335e4e28bcd060d33563f889c7938e334e4e4899299a31fa439f4ccf85da0f42666c0750185332e61f8842999330fc42b4cc7935a207a662c099071e0302661c79b1983196c3554b978cee) (q (ReplayFast.packedGroup 6 0x259654b82dd07c60eb47038aaf161a259466e8f1b121624844de4f1b87c60b745dbc30900aa3cc466e49bd97820ecc2e9885a93172abc4b08aaf12ca0f8c6a6818b03120b741848e8f155e244c5538a97087610f41d689bd19ba1d24299860516b622bc58988ff131618bc79a8bb71e363a743b486f50f52345a79ac9ab1396207c42b86d11df73bec34f4bb792462eda799cc3f10b525064a085089e6317ec2ce4f2f8ca61b643414ec5824a3c5a5dbc03700760edc4a582871e4122d616e83e31d8a2abc5db89bf1372243c4908bc106120ecc42c885b17f203c401b8ce1024e22d25dbc2dd07c633744208533176e182c07a80ff07663cb6184890f12493b1653b82dd07c6199476289b912422f041d9812710b53b1616e83e319ba21042fd8533176e3b14305892501ea0eca305c60b12c722644b146658cca25964df889f1e1d199653b83e312260b7466e88410bf63b14492866501fe0c244b0cbcd13663c3a332c53305ba0f8c305896112ca258c467801b1d1e095c3ac890b179a0edc4d980cf103e000400180430dc6199445d4f2b97be3a9a5dbc2dd176d39be73780629e532c3c4204f279d860c32792c18f06193c8e04c83490b6a0bd417b859b09460032790c71d045d3c7e2ce8a809e3b02b47004f1b9a9a3a3c0c58b489e3313042cd4f1785ba3a3c1848899006e23540674ce185ba0f8c3d587b50f720a245568aab15520ec43378701124a240c48789c51a9a268c420818919c22a9a38fc2dd137e26e448788d712420ecc1d881710e3e08bc00b818f019e3c5602d830c9e170b741f188ad116623547858cdd1082181c30488a7176f3a3c12b8bb712153c2e16e89bf1372243c4908f0b07653c4e50082dd07c62abc1b78913154e3c444d589a917be248c5e08841076221643a4871b044a1e6477d874115553c465578a011e1f1be440f4f0d8e3e08ba030c06106193c2e16e8ed50612016c0674f0992fe22e2759c36f05ba0f8c4d589a917be24344918cdd10823acc6a68ed5061214cc0c5805b0b26229c45588931176233c47c8661019e08bc1db4f078caa2882782ca230f46287a781ca210f3a288a780c257076d3bfe32c8657111d3bf65c68aac9df7199c3348ef995523bde3d68aaa92d30d9c1ed842d10620b74485890d12422f0449983b30762216442d847b024e0a242ad80ef1166226c46c8969029e16fc31b4ef5955a1e745554ef38b02160c4474ef18cd21a7a777c6671cfa13845ce4eed82fa0912753c91713960cb4753885a9dd729c42138a429dd322ec4b786809dcf0bd417b800c9dcb3b842dc8ee38c7200c2770c4e300613b7e06285f29dbb0a0c14681f8893b12744a548cb865a36f4465808e9db71e8c5334ed995721e7455b4ed78cee08e43a04ed585ba0f84769c06106113b4600781fe9d9f234447d822f076e00dc0674ecd837607e2765c6690ef21a8a764c6670df61a7a489c1930dde244c6a64ec783261a1a762c90f06123b0e02a859c9d832b543d18ac69d7f159c6a84ebd8f821b1a75dc79d16493ae648189d29d6f1bf43838eb595521e8c5564eb386de3a3e16e8e8e9d630bdc40d4eaf8f462c92756c5b50b66138426e864d005607a2755c5810b062232754ca650dfa299a753c6271d4b020c2d94ea38b1a224a3b5c76b00362632750c971121a1a0c65e830a9d2b1a7c74a8a629d3f02642d94e9d8cc23a6e2c5894a9d33070c0df8b149d2f0f6c1844e9583122c4268bcd17103d3a4e350869d04ea06c2748c09906913a3e1ef8e8d831e0c1a4a0c941114d3a2e0f3800b02ea2e72744c5bb14ed3a1e45189d29d0b0adc1b384789d0710e41964e818cb61eb44a589cb10ad39fe2b684e49cfb199c37e86c69cf713042574e798cce1a7273bc5610af139d621e843b16b939ce44988fd045d39c60658b489cdf23144554915856e2452736c2dd1295398e73180cc9cd720c441b8aa49197232c45b4e6985ea07a2733ce131ccb252c4e54e6391a22c4a730ce6106ea0dac4f94e6193f20dbc50a4e5f9cbe0d8c1b78a109cbf27cc1ac89f492db0f6c4b64e5d906220bc5254e5b906235fa72ccab3152e18ac5434e5785c60caa72ac2350e85394e2cf84a30b6939463218e4f8c8a00c2726c00d095616d2725c42707ba11e260ac243182939265298a69084e0eca723c077081a0c7a722ce4513ea0de44ec4e4586ca0d8c4ea4e4394761d4c51b4e41827a039271fc379001e080271ec13702b138ee3c780231c73130c3514e37853e0a8c0c34e3583c21b3a719c2431b8a1d02718cdc50e7d38be01785671c5b1d1c4af82449c5720ac4138a529c5315ac2b384ae9c2f20a44138a9c98f7196c63d4d7f9afe385a713c42d087228b26bfc85b1c2635fa70ece1d1c4b2b443a98abe9c47384c51e8c8f147538863cd87209c3f04f40714e1d95a2385455f4e1b9aaa38663a9867e9c2f291461e8a2a9c2b195433f4df19be22b2c3a98ab89c2710e442d4e118c8e15bc326802b02821fa435d85b49c1f15bc3f48e0d8056193a705c6770c970bbc40d46478c9600b43234e098ffa200439f4e079056209452d4e058cea206a701c141014938065578dff8b9a278a6f7cdef155d37f60a080aa9bf719c43634b8d971a2aaa6fcc2ef103605ec18e4df7863e0c9417781b29beb37cc4fa835d13a937ce1b9835b13b1) (ReplayFast.packedGroup 6 0xf7c42d8bf910b21eac26889e3074214044df89b9121e24841d98127162601842bf88d709f62a9c75b88228a031e7455587a3155219bc3cc83e3106221043a4875b154e1d0475b8f4889a30f8c16e836d1ee2242c5e68921138a0ecc66e81270bfe3c2a1efca7707c60b744e689cb121e2f7c4918cdd10820ecc1d88f3b0bfe181c30487490e9a1d6c1128a97113222bc5558aa711aa23fc3348b4f0e8a14547ba8189061a016c2c980cf11ae00940b8c1711e41000e1f1883105ba000c31388a906a20db41aa89e3146a134474f88231b922a1c31a8501137e26e44b9890f12422f041d983b110b21eac3ce8eb716262a9c47d81930eb60f7c77f86808a030f8c66e88410bf61402454c0030b220f8c41882dd135e22d455385cf1cb207d466e89b917be2f047538859146a3adc1c4882283eb0b742fd85d30b3a0ecc02a8f2c804f243c18440038b220f8c41882dd10b627344e5890f17be248c66e88411e760ecc1d887490ec21d343ad80f50c1622ac457801b15562a9c45380cb0baa231447f89490cd2235c0b8822f111a009c32e8aa90dfa1a7c0c48bb106da000a02cc6650e3e22145568439146a0e2402c8a7703ea189c2e489e31e8a18ce7448a8689a3189c3198e9f150d07d653b8665087228d4212871f15620f8c500883105ba07d47b889e309a226e45e088570f462aa474489bd150d13ee0c98f151dfd134616e83e3140229dc0fa8f7113c610e451a843b1062337442085ff0c0e18243b1874d1cea1ea442b89cb139e248c4cc84d1002a1bdc2ba8e890fee2a1c0fb8099061a015405f44d1915e23fc1f182dd1d8907d61f1883112162f345e089c510ae337442087a90c0e18243b18e7480b3199438f8885087228d41c4843b155a2ac41f18a0110620b74268862710aa319c66e89bf138226e44b9890f127e32844cc892109f6278c7a28dc9104639645438f6d0b9e18cc79c805903ea2a9c0c9875b1af107d647d82dd0dfa2aa426b86ab0d62197432f865b03ea223c117830d006e0eda02ccf6d087a0f8c16e89af06122ec4553818b0dfa2aa476784d70d561ac402c865d1d3113ee42a83e305ba0db46dd83091d1e015437b800f09f639d42bb87610fe113ee2ab854f115213ea767c43b087a20c479c8e750e9e3b3a633c855087228d41f1883105ba17ec63389e31b92167402a8501108236344df890f061207dc18645018e9a1d6c5558501154d319e42a883106da1bdc633862f0ba618143018f391e022d6a633c5fb0c4e2a5c056898a89a319942c8871f110a10e451a8389155a2ac41f18a0110623bcc4e689cb139e243c5ef8cdd108217ec3b087630e9a1d6c5558aa709a2278c280c6690b3a166c40d806905ea313a268c43b087a0f8c16e836d18ce36ec5d883091e72182c455818b00ae15d444984d10a013bce1f18a0110620b7442b86f710463adc55381930eb621044df8973121e35e67b78ec68e3f280441882dd075a21ec43c8a63155a10b41ed83671af224d44998931121e248c5e08e8f1a9a0ecc1d8885b17f221640c5812705122c4c3ce8f3e80c30b744dc892107620a241d989bf121e00a44568b1311fe235438f85831de6033c0c580609eeb13143514f73981633727b8c36d0f753dae60583089d8b2ec47628f6a9edf32f41864d3d8f6e135469e8c1c87bf000401b83df045d3db615987630fe53dae1db818b045d2ede4e689cb121e2f7c5db4f3180aa3cc27adc6fd10453c9605f80c11e27042c0ad4f11871e208a777c6fd1ddd319e1b68c671d1e2d6a759c42d1d0b0f6c7424e95885a216a1efc2dd07be3c924c5c59d1ea217ca4b2cf5b0bdd19963328aae8deb1db434e46658dea20c4500836f12ca173c3328a771e223c4c21e843b1d652596418898b12c919962c8836f1062173c45a843d0cc925861b78a008deb25844e6890f113e2ac45008aaf06de207c36886ef0dc61bd45538aa9155a199c3bf887d1d293da63518f6792b61d127a4c95b0d3d3ab647c822e8abb133c581450196b6229c589888d0f5214042ae4b418ad619324b0c2dd161a2ac45008aaf06de3ab43138f1d13c6258472c8e9f146a3d142d980830df20cb45a0881e92c3189c500836f15620b741d689611e911d3e2bb874f0fe13d9617a8f5d8cee206a772cf510b393ab65578831075a384c42d8857146a1094216879914c621f45568c8f0f462aac5548f1d13c60e1c7728ead15d1000e16e890d12760c340318003019614242f24ee58cde18447728f6510360bdc17a8f5d00193d963378611103617bc17b82f51ec714740064f61827a014a7afcf510bed3d76717851d0c9e3d6e09e85f69eb305042da4f57915a23727aac1e50d9d3d4e0ef83469ea3041402480789e9f04142d04f4d924624ca780c2dd07be0acc7478911121626644908f010fe53d2e37181c5103e2d0472b4f498c22166c2ce85f30bde0154082804901c6129429b8309005a0f642908f47965a21421f0c2dd07c126f604c8ee506920d346be89bc9e8b10e47a1ce9f146936e63ba885087c30f846dc4f418a662d6a79fc8fb045d3cf60c5830a98cf0b741f08c669dcb02641a4834d1afa0bdc0f2800d1dca13845e94f3b87ca210412b83b09e7310f421d8b129d070b8c7414f378c4e3a7a79ac5350af13c6e1718ea69d5b02641a6834905ea26f617b8ead0019)))) (q (q (ReplayFast.packedGroup 6 0x420e29b851ea103041c071507f84ce091283ec10b092941ee08480e49ae70d6416d8d73103d3e1e2a78f86a0f30c7c1918399036541de33786cea0eb0fb4424507383863b743564de7870a11246f35071831a0b7c185506f870a0d327b9cf73176141b633787d71fdd41ae09c80a4a0d318f42d950678bf631920c8c2b1032207e2832c63110b5418e050834ea0c30fd402e830ea0bf12544038880a0bb1eb4695505b8966195c34150598f321d0282bc82f0c56216a7c1c7051f05415632e865f1125414e2f790518ade1cfa090c7d90c7e21aa08fc11f0242216a827c6c50b7141361a285b8a0971ff44355049870e411e04c8bf0a08b0a840f45043856e0fb46c6504188f2210481fcbdf126540f64158840a0730a2c81c503b82d60584183503984fe11e281bc035169140d62028322a067209c7474e8d8bfe20a442143e987d23a32818c3e9060e40be12c8478a05b02ec7e685b2a0571c0c364502984820f5a813c8e5033140962ab86aaa04724cc5ef8c64a04309043a3501f854a11c280ec24108c20f5a80dc3ed08660b6c1a989cd13a6243c48c88a3060e0cac80cc1f3202f0fb423c5015848e0f52046c2db06a610c4046832c9da70fac7694b5186a6109c5a850138f3a34aa808c0c3201f04cc055500d8eb6212269fc1931a7d402e7b588409b131e746c4500983ce1b3a803c7b3116540162aa85e482571104196812b10b5400e3b28ec70a5e20fa800c03701993ffe14d8246927f0fcc49f40878882021c1964ffd8c0e20fa241c32109060c8a7fdc4990a0d3fe645d89a89fef1e6c32d8bd681f311fc07c84789feb0764228834c9fe706541f483069fe310fc6de88589fdf09043a04fed88660caa67ec83119f93fae4128c6499171bbc0c98c8b103d3fa60a1813d07a53aae75588e1032d3f9e04b815a9fcb195c32c888c9fc713b43554fe198be00b42734fdf904a1e8c6c6496b856e25aa7eec4d719853f6e0c986eb056e3e8c49a84789fb3030c05f813302b53f5e25d84b516913f5645d89b89fa7056c0988fcd0be53f463ea8e2c9f9f159c2fb4fcd826e056a67cc19519f13f2e3bc877700453f260e2865d065e022c4494fc787363f1603a831e9f87007c00e87949f83136426d8b149f7f105420b8022902f247440b4fbd81b217da7ddc97b0d593ee61e8826907ad3ede16d86d30ca632d44ac81c512de0fb45d78b3f0d5a0cbc195812918653ed61ee8914977b1fc45de881e9f670a140b4822c9f63333c1ea829d1b813ebe0d6869e9f5b0fb41b381931f453d4e3288f530cfd3eae37586550f3a19fc7d4cd851f4f25c44ca4fa5865a3e1421888b29f4725cc48786811f43204c1834f9f87060e046f74f9d88be0f3a7cdc045106e29327ccc7790eee0c74190811100453e564158ebd808a293269ac46701492cc63378ebc93270fcc3b388409253196416f894a916b20943ad86530da61e8c45a885910ae04b47ca89930d5630dc69a897b194214bc4b88bdf132e2eac42087f10202097c45389291165241e1c18346916b1e8c3698653104a1d6c4e689cb139e25cc6508bdf13322eac33f8c05116a20fc42087f304be0584297827f02022d6c457890711ce0ae46f6819693271e8c3698653104a1d6c4c98857139a273c4b989991661264e3d186d30eb6264c27887f093271e8c3698653104a1d6c4cb8995132625cc5ef8bc1175619fc41f884110b2097c25b81011f2a3e265ad8f889f2f17ec2cd4f958f461b4c3ad828b050230144bc87f29f270e4c6144f918c861f744354f8f8272028a7c6c6711f1719cc0064f898aae3e1e0968b129f0b0cb4145832e9f0707741c6821e9f03015c17083089eff16742cf811517dd3df67238ba69ef72b445648b538cb62d4a716c8191c593de6377881e9eef18bc60e491386de244a7b8c7c10d913dbe2da856b183d3d5e2b68c1e9ea712c42cd4f49978a3cba67ac4c319e93d1631788569e7f18ac5444f2d8afe177a790c04700f12de65bc83089e2f058c129822e9e2b16f44fd416782ce0662785c831124a27341d8871b10b1240e48189c48f770da43dd4cfb8946131a45ec6eb19f518de45e86369e03399442c4efb895215942724cfb832633ea779c857191e1e8c5604ed598da3b3e6088c8e9d8b20c421d87ab10b12f963c48be49d1f196c4a54dc98bca176c06580c70bfa2d226bcc74b0cfd33861b7836714d932c62de8a5c816302c450d4c678e02208a5dbc761107d26f617a8f5292d30f9449fc763108122d6602875b19622eaa454c1c51cad1c7e32f81bf0d5919962cd8635894a140629b84c689f73d442d044d180aa16821efcea5065d07d614081fe8163000c55940618c22167202cc0730b39000e16e88310cca280438f8ab107c6000c43f8a63085a0d9c02c8a7700c2216c5fc885919c2134405889bf13722714487892111463b541d9847b024e046e7ab814e816320c4216806110b20d9c1f18cdd108217fc3a4896912da2ec455381890e0e3bea030c36707c60b744e689cb13a6243c5ef892311463b5466e83b308f617fc303811b1e2d01661b3842d07c620c416e859100b2189c45a85cf1cb216cc0fa808319ba34bc4df89c5146a243c4518e9f061211ec05889e280b30d9c21683e310620b745db885a8007199438f8ab107c6280441882dd110a2ab402c800314ee) (q (ReplayFast.packedGroup 6 0x71437286ae9ec320640a08f60a3b71594254851ea3b31c1436451d7813e0d3a71bc1a11c6d475617c800ca3a7002405251d18fbe21aa8c7c139231d473e37d86c8a39b03641ea51cb827e16ca8e4c7ad1441471e1ee8e8ca38b19547fc48e991d22382800c1971d5b225c47341699366228c4d48b3f1356248c5ef882b07ba0b8c5f590ff12d2395c1d983b10a6603d43a688a7207205a475641278bc6176c0939000a38704fc0294f358abe3cd28e0c43905c60cca8dfc8251992351a8dec0b1142546ee4128d47187e30f28dcc8b51445315e0ec8c56a36f089439151b599fa30fc87f51a5897246928d9c827199235228d8c16f045d46be3d68c36a35b30fc67a51ab8f5a346a8d4cbc1124e216c42b85db051e155427f51a783ca0e241a34e198caa38628d2c6d7186d468e50982e31421468629c852098e30d4c638519f9faa20fa8ceca4f032627da8cdc35306ce27d28ccca1514260f748475197827e11a28cac5f90bde04240715193803a18928c8ca550eb6293a8c7c04d01c5350e3298d42a123288c8488a1ea31b29dc2ff8a96a31710742fc85ef021215043125189812e16ca784cf091985461e0ec8346a30b04442115183871a0f5c0be81e8a30311642318a6f07b629628bfc13f1735372641b8dc89f6f1d6c7db517d85fe45ea7fbc6df1fed3eae0f890c69c371d2c7d5400385fe000a285c6750a152c661ae8b189a971c6470d4cf986ae352a4e4c75519f11f8e17b89c88fc3041401146218fc200bc3f1461d8c3a007c3104dc98afe37228bdc1f101613f6e1b38fdaa18f214c05850c18eb6363279dc82b1e75000e42980029d0320b47404e239062388a285c50b218d322e1b78c8a936b129c4da4de9903237a272dc3ad1cb536064188d809d2b19548604cf590623a521f4c36707d11e063c08cf492d320ac4b44e9d90663a72717c56f1c5d38fe37c8e3e98ff196c63f5155905645528bcc6dd1fb92cf632a8b3ca13b1f3484e4f77905e3dda71ac6731c69384e4188e129b0720c46c150b98cee42e28bbc7d320ed3fd61c28ff49f3b0bcc7ce417184ae05c273dc66b1cf53bb614d8eeca233159488c50d78d1e435a83fc17720fd3e3e0268f8ea0d70134835517594160774562517383621a8a8b8c37d08aa0d1a8b7c4391cad45b600381a71acd45ae1f68cbf86a632fa8b4c2f91035459e02b830aa2cb0bcc22f8346a2c70bac04c838106954586003807891eb003c47a8caca1e70bac6b390f3000e42f28afc82b07c6402a8aec05f06ae0c224b5c3dd12d5456e385914ea2b30fb42198ba31879455e03a839706412c1e2728b06a2ab0f8c420515387220c728a8c59d008e16ca8a7c3a3104545362199092a2970bcc617514982fe079a8a3c35503263b1c5e28d4ca28b05dc0d95143880a21428a0c0750b4144fe1218740a27b07541a3513b88f6120414082baa2730b6c19751378cb2058434051358f7237ac1459128a267002403c51319946217a897c8eb03a144b6486830ea257096c15d51298ca61ab2893c2eb120d44961c18c66a2471d4c32a8c6f0d0244861ec81890639447e0ba81b29ef30dd47bc511d8ebe229a68dc35b0866194c36c81c50d5a26044bf891d139e346c7f64ddb8f3a376c6c2497d838a25f288dc3cd1035446625484e6a22f1c345e3511581f611ea889c5d10e4144461f682db061126d626089b4a21f1824421510da03630f2846c2af2119442e3b182b50fe539a61a48e690699442634e86a3042a1c52883c17d07ad44163d5843f1bd5440e1c28d86a203069c1914c398dee003c1b98c38a1ff20ac1ee8840a1fb01ec19150fb8a9e156c3f850f983122eaa58cc433163143de28e85ee97eb20c42168bf495ff1bfc57f50f5978634aa879c321008e359a878c4ab09cd43be12e847884170d3c1058348a1db1e6c3a58c36a1d703841ea50e98ea61a0286dc75b21b619fa873cca10d55439681f847aa1c719342d950e1894e132a59ec6e91679437e07085f6a1bb328c42c50db92ea270441f50d9894e131a86bc4a7211143564a589171631434e2c28e6520ad43466d081e69e7b0b7c79e50cf8186030402380aaa19b01d42ce50cb8d06204c18550c989521cfa863c777097e1cfc2b684aea18b11248628105164d43161be831e8ed31bfc3b450c388262cb2631c6f10326318c4b64d95880a3652860c74b0e4114065848500a17f28ac52d8d3114a542f61a59045069142ee0898c55001201ea7a6cf4d076142e61218744a1630c8418e8111216142de176831d216b10042018022a1670bbc3368321063a1a7c35081110a8642c613b8022a15f11843ed886aa15b1c145e350ab907e210c3b083e7114d42a606c8116a14f237c4e850a5854a11cc01687e6967b1d2c59e50a38a8a04540114ea38b163a8a850c2ed1f89398e2f285db024a03d4731509f92e6243c7d08682a13b1c0c84dc1db0d9131e63b28c78a1330504051509785de4256178800c850721645fc811f05062c4a4c6c2f10cde0bbc00682eb05da38b429d84a509521b1c36781e719fe1da638187968037006c4c6876898db19f47d04b7f95f62dfc6364fcf9f9e17ca849c2db06a60caa848c79b1441423e4f98a1f1422288c50a89151425423615a8b5ca117045408483d29f6f0d547db50898a86131a843c82f0c56215a842c53b0a41) (ReplayFast.packedGroup 6 0x2e147e783bf10a24bd4258931d0c4e18e42b390b9264d4ca60e29246a64f1b44991d32315614c961cc9242a6474c1c6f89305235e2acc77989cd12e6328433f8ab726432a248bc8ab4a63f0e6418e51af9be22b5c5618acb15722a3c98891aea63b002c98085ee84b72af45638a0d1482289c16d825aa6372aa498cc8b5154d4c5e9878a94a62b2b5c561924715954c4e54985c313dd4c4626b8ac2a61f170c4f8530d83da061a985c00b09914c264169246a60f355455b865b15694c16412882715a14c0e3369168a603143426352ff982219fa97ec85107fe221a97dc63915c14be618e8323072e01ea97bcad515ba2b645678ed515794bd617c8b830c7e0be42f7881b0a1a4362979ca8714ee4bc62df89e2a5df0b6c90e52ed81b204441ea52eb8046145471852e985da1d043b88dc5239b42d48e652e7827e04e41eb52e5854211c2971c139009a02aa970c6130b394b7e56385ff1535108600f802108414b760618db300294b6e36a9129177e207a96cc1ad07220c9296bc98512f54b5633392d38b6a16cc2b590f0a5a3070c3d8c7b10d593c2632d8f08a59f0b3c3818220a06b0bb481a52cd9f9e35442fb525180462e9c9284d0d8dce0dac6868b22a5971f4c43552c989623e5a963d09710354b1640c8320a587199c36386cf0dfe079a960c6670dfe06845ce52bf85e20bbc94852bd95e601d42ce85411ae23efc95dc1a906494ae62d885b309c6025c01852b795e628ba95ac6cf0d9a199c38b52b38cce1bfc3644e71818e39c2073c10701cd4ac60498052a55f02441d552ad917a1d2c7d4528f827a0bcc1eb83f704d2091a946d03f1d0949de93b8e4f8c86219c4318e4f0c8a190c94b81e5251e206417a928ca51f07941a7928f0b5e38d294bc2f7006207948eb5277a4ee4a1c94b846508ce3b8294bd28705ee21ac36291d6a4ef49dc435925f1afa4a442dc527788ca119c43292771dc200343389297068a1b3a955c90307654aa6253859aa54f0f8c6da52a583b20d3a951c4652543119c018529f8b3e302403c529d81323a7c1c5929b9ca207641a6529587164a5294cc1851b814a5e01884dd24b54a562339293812a0d32815c7c920554a46270800ca4bf028492f528fa0c6475c92f8f8d251b40bc006506388ce418a945c38b002a02ea944cb570d952bfe3338afea05f138436745dd88920f42158c56f02861772100d02f05620802943c09f0b714a16229845100614a0e3eb87d500614a063e587cd006149fe47288aaa09f1914050904ea4fb147412251b7a36e0f3a93dc3dd0e9a49e615b8d8ca4ef078c33980310fba377293ac2eb06fe493a939c1e524e33b842dc526f97d60ecc2fd8edea4db044c03d526b8442087c13682d2a4d3130c2cd52678ce200326b3cd6700f600740d952658ac21392931cbe117d549860f28465068d497e3ee87df006149760d790b10d45496e72885b8a4b3005405f48e988be21aa142c161050a094c474525782fe05e410e525585de0032803c7b5200d494e1c38bf0a4a301c418f524f83ba0d2a81bc807100209e25d3c40d174d3d062ce859b0222150c0114b618be617bc06c8b6091d3073c47481988d53209421986a90cba40da12ec3ed104a24d44df89cd202e11ec6f68c6504ba0a0c07d8f4097fb11e45fe83069b87101c6e1524da49a27741af89d8a49b0ddc1b28a2ca49720d44198a4aa06f0fb41a982db10b227344e589d3121e24645ef88a306560cb46328b2120620c2481d80ff0a6640da924cbc51345491e3d68d1118f549163bb86fd1cfa1b248ed817d0e8d490e0cf831c875f27344e5898511ae0ebc3914169884e05a211fc23f006149062729176a47f26ac40f523d89ca1b3a91dc1e303aa1c5291cc3d50276039291bc3fd07f6008a91acb3510a148ce25885a299d71954637875319d539fe3648e7f0d9548c66b89142a45f11241a3522d93fa0dd452f44ff90b22fe427f50ef84c643ba817c25f205d48ae07280230276101c914c237079d489e1e591dea44b1f14911c7c7006148865a6873f0e8a0a7c3e28030a43f01a42ce46ef8dde280c3718ab48ddf1b543778a04a0f72af43778a0c8b070f541e7813b20f516062c08583162d487637181c516872d0c40f521b8ca61b5433f52198ede1d0a90bc6130c1e008a90ac0752427043c2ce4ff985ba0dac7fc8b00a1d31954874521186d23e02907c27506450fa64478b5b05be0fa2906cd710f25482e2a185450b4148260d68faf0d42150c858520795ae10cc5355205975e2cfc8ee8813065d480e51a81c51551480615b81ff11e624d44b551ff88660cb20b4c35f02d2207a8feccc316e20cb28fdc273022a107a8fcc27704ea0c928fbd03f21fd47d603883931bed47ce335800ca3e32cb43a0517f8046229428885eea0e70d2c365917f0d91362e6c587f09b8f17e45dd85ef179b04248c749778b6623de02380a288ef11841e7829f10d50fde0a18dc684b70d540e286d90ca6064c341896f12ee2ebc59f88f7179a44a4357832b065e41cc0fc830706161564094825b08ee03f445983f6a3df20643658dfb23db0a8c0f351eb85ee001c5d98383008e266a8f4cca3225144c63d191311809479e30785f6a3cb10cc42f51e3a3c62b744148aa4a3c720944178aa2848b1d1439f829f0489478639f87430cee477e14e8244a3bb))) (q (q (ReplayFast.packedGroup 6 0x501650d8ab310b6273444f8aaf2807207ca00c35914694ffe31386d10dfe4d3c99d89a901622f0442d8a5aa6c74d8c0588d5b14254ff69f293dd17b611cc0178d5127a2269c34c848709124fee19293590bed4f3e34593cea7ef16c49a850bf94a242fc4fb4bdba7a24f944d3869927ee4d5c1c482eb17b54fe62bd8570a7ef4f449ee93f7278e2b829fbd3f715c13c0e7818a28a7ef4f749e8824908a24efa9fac537094a13129ddc5b3277616c29f9ce9f1c014fc677085b0a54f26ac4d48bdf1782216452d8ad115ae4a9c51453e5a7a2269c12484570d164f929f7caad15522aac51a93a114014fb65d38322a7cb4f745b393cea7a34f744d3868b27a211ac237802f1aa24f9442885f7020e3ac407153eb9cc2207a9f4c06f00da106c13c8022a7cb4f444d393e527cf1c1c44253e5a7a2220a9f1cadb159a2a44562905d09ae328c63f53e195a21d3456b53d190ce4f429efca5f14ce45e453553dd805a35449ae53db85ba0f6c1d953d994364f5e0018a4ca7ab02c452d53d3805e11a29e8c9a70d1609249e7c81b0be617bc02893cc934f269c12492cd01c20f249cf53cd894a00329e5d2910b694f261758320a33b467450953c788a23b8a8e4d1c9143d4f16521835914514f0e26b8c36a7830df44cd53b7a76e16729dfc5b3277b16c401893bb813e137400653b994aa457c51153b7a6b24b329dad3ab0be94ece25184e4a7632b3c9d7c7ad158d4e2e54485c313c937c66f88acb14aa2ae4535938b21d14eb61cb831e934f269c966813b27574d642ce53a98bee4e9e070800ca74b1c1480449a7934e107426484a70bee4e8e1e4881aa74307145a9539fa73a0032577caef147e0d4c5364aef95ca2bba9cec4a710354ce6982935f1c3a216c4e6889f103e4ce29cdc2eb1855269e20e935d134d4e668408850a72f4e5c418882d14a54e5e52d883515a1269e20e89a70bed4d6602493589c5738ac52c8835159d4e4602680a526b2030a980d3071566216c4e689731af237c49804d79957a2b3c6bc8ad4a71b37c4420538b961e43fa9bbc5c714f9387670e8adc934f13242668009134d4d6e00f8021083d4c2e25184c8849309249c2803126164ddc9ad938aa6ef19b434c9376a7174c2c12493850062118496683bf10a235442f7862705f20eb422d844b084a12c49c58b85271a4cbe98393050da24cbc3869391157a2b745678ad510b61d2c97f539592e619fa9c8cdf12722216c4e689cb12e62f7c33f8841272729941f68a1ca7232afc5148ad714e238745878b22a65f4c1412d938f10b64dbc4e68973265d4e3e55f8a291486283c5648a711c4a0b6c1aa83ed12b14e364108df8a7174c2c96683bf10a209249c2803108c2112c441538995762b6c566885b182243a2985c249270a4c2c0185387948a410c4fb5385828604ec2f9530ba6b64c2a9c1c2b714c94df62288884a6174c2c015800726f94e063a69154a6ff170454a537d8b3a4d6496653719be24dc455e4c1398264dee3438aa6a6f34cc4700535b8cee4d92985c24900164d6c985866d0d324ddc01880df028617d46a8851509894dde17c82a126eb08f40c3537388c600c29b8cacf0e962b522dfc5bf13d94dbe5018ab5156e28dc82e8ca31a614d865618ac11c36299a982d30526c14db6058933b14ad4dae703883114b14da675a8858a6cf295c52385cb13b54d96152829d0e814d8e9b1885b139a227c99d8a0b1f56295a9b1ca0f15b628a41b78a0f15922b6c90e8a42a6c34cdc56e532da65a2b6a9afc96f12ea2f044d8885b103e2b6a9adc00b098a007c29b935b26bb050c09d85f4a6b7001c07185f6a6b304140714c818cda32029abc70b26ab02c45265353816229629a8cae9155d4d3e0588a5699030bd440d42498492320401680071f9e038c082859c984b0b74612514787c6451a9a6ca1f143245e4510534b8d9e05fc40d424980164c2c3368699049214347ba5349817e0304085807ea68f196c35652f594fa196c53d4c91a4062802242c4551111092698586990cda3204017802d0016001c97a847308de0bd46488f750712007c01080e30bea18e42b7873f0492061c1a2887b003e1c2c00a8007090a0c7403f80bf016229242e189daa68b2f2c4285343974e0df418e45f18016001c2f880e3003e1312648c02d1902002c0038c91098912162108485018245b297ad30b0d3219b4640802d0016001c97a80e3003e3dd2980c67f154d324600f80e319214bee2438850a5eb18fc2fa4c91a5f617d2640c2f917064bd417c800b09624c042638537165232446405341941e2b4456e8abf152a2b2452189f109ae352c0e2808906c248144b74c818bde18e431390b91f9e0efc42882f919014cfe4b98ca1265e4cf2640c701260e1c3421286d110420c74559933710b627344b98ca1267a4cbc5498acf19022b1a997d307265d4cf655b8a89156a4cd626b8c7ea65f1a0c6a58a210326281a980cfcf077e214497a842509621b44980932f0c72159c85c8ab3266a1c0c574932ca677397c40f5339959a2aec70c8ad8a66f20944168acea66b1c4c999c67322d14cc61c98fc4a65f4bd47e783bf260203641e585ef0a1a008c42882f911060b346488278a65b2b3455d8ac515b241746088d4aa65737ac993cab70f5a2ad2980c00b26022ca298ec3f911054bd617c8b8305f2) (ReplayFast.packedGroup 6 0x1b3a241c5010286092419f86990d1651142cc941d09061bf49e3864f26ae50341c193c8a78f050c31c881b09ce16d41a08c5f08d60e8424692dc89074d44a0e93c7049251143088e2b242e166419f85010286189c34c85410bf61094368863909ce120c38a8bc308d611cca2682c9053a4ff413c940f07b2216c4e58bdf10862ac25e1cb031c01120e21287091106120c5e153c7a6a20cfca0e8249288a184471592170a02050c34c868b084a18e4018829d052e09e4963841b278e4ffaa0ec8670a030924a0e8500a86f3374a0fca2319e628829bfd34f26fe431ca0f542786460c741c0807aa83f291c2dd8a489e1f044c08a83228a030cfc34c82490a8251142cc8611288e1404787942708d6507c9ab54278d324d5c7be88849e1f3c3c9e7940d09ce4fdaa06c02d284d4db61bf93c89e1f184471585990d32150421286d10dfe3c3c235848301624db45298a5914aa503452d4483a82249542414f0f8d164d442d9834110351406a238249288a18442cc833f0d32150421287090df61c1c5e18f0f08d65044241850105de50da787c4250c222f0c2a08f7d28912f0e71580b114a6294452b89f714b6284c3d6836f10b22f0c78754498c22220aa23c249288a184c19f868b282e50e4a24944b288e16c49a8881b1a4e17e46a8802f10ea11a2a28ccf314a54d369a68a22a89f2b3c5498ac722f22b52a26cba725b1512e12492170c220cfc34c868b0dfa206c44484570916121c13c818304995126124833f0d165114a1c8699242e18443098877282e11a4017829d052e354413c85f9083634040715447a232206c69385f8a88b3154124541f8906507c92a534385d64d0aa21c187001951062e585bd13c150fe1758322a87b0e049e4543b90ca15c2a1ccee7103550de9e685f8a83f0bc4241433f84920cfca0f81430bce2f6ca0d93e5161150d641590daa8673d94a194ddf847200c433b8ddea7830bac9e05433827e04ec00682f700a550be1ed9422a85b240c1d8542587c60f7450a537d80a600327a5ca5914822b1c56c8f4b14194c8e5278beb14c922a648c889f103e295c5058ac5115228fa8f0ccfb0b610cfe124854119f61b44a0a8611284a507c313814323c24df4327802f0ade11bc239887f0962436440d833f0d9e4c8a9bed1e1283e050c1249425282a485c30885990a8218e45ff8031054a50b49be942f08d550c65d3831ea85f33ec86c84c70d9e206c004800b0e220bf41cf81a9174e0c92a16c2490a8233ec8f085b5284a21fc86c881b068211aa8f0d41f0c4e509412494150c2238ac2fd842509621b4497b91e126a14bde9b892f7107e26fc4dc89731782216c70e51e18da212c4212942504925054308941f0c4e15040a1863917fe50ac99c8351265a4c1c44192170b321c4c01893c7053a121c2469037031206a410b80c323c150ae67d928121b21b3a6f0ce2b0162294c5278a590ea63782a14cde11561509e0178472a84b219ca0f542394b229045378ac715aa24545065421a6e238ac41f89a7137e24cc4b9867f149e28dc5328ab912d6280aa0fc2492836507600484a52755506e12494198a82131a4d3d371134d505e016813b1aa217e2a0ac24928271504266540b90f611ba9fdc5b510360d0443d846aa7bb3efc68a5361940a4d8455a53ab8a0217e26f0d3071bc14cae5418a930b7a2b626f0c83f137e26e44b98bc11c3a19fc99549a792e22f7c41f8d788a03042409d80e2849309244d3850127561a2c9b28de109824e149ee921f00194f762f983c9185d37869ee81430a02269c9d5868b26ca4fd46f093e58ade00c29eec9a727561a2c34c90f70bde14547ba53d1a16a0c8a9d5c5012756269c31a82b11bc14eae31a85eea6bf0d7c40f4de18e860f2c2fb45018a0209249c289a70d164d949af93651bc14e060a1935f9c5e00c26f0cde1006143869fa9381098914062808249134e43849c2803127563f3a9aed3ab0be514064d382a50a022f6a8f0d35d139a47849b5885aa3c3296c56e882b23c14d764b9889f0d06207c51b836513c9478655f93c526be1a0a870c41d26ba2f6c01885ef1c5e15bc870802123c14e06010824497b70a9472a91e0934f269c5ed868b27464b329b1cca320b94bee5aa93cd0bdd487e018856721bd2f6e9e892fb27a24f744d3869904924f945ed84c10986487c37e936308e600bc0068d5109ce4ed4327859d008e16d29b1cf7d26ad487e4d38bdb098613049f28e2b27a24f7434c8249084a1b449b1940b08e60a8414b800d28224fec31393fd26da503c42d89cb17be487c40f83510b3a086c0348012a43f295c5668ad915a64e045124dffa43e37faa07cadb278a207a9fdc9a70d324f445ed84c3049213049f293dd281611cc006802f1aa20a5c14e85f501ae4fec011540ba7ba502c22893dd277f4efc9a8540d8f3a4a9a9b1c9a717b6130c26093e51c564f4434c8249084a1b4438486fb281a0034a07862726c650465d38cb985e232e2a07d3dd08e600bc6a893b4a81b4f449ee93cf28174f1c9a84f7d85d60df47be831ca7f7121c13c53cfa7e64d425edd3e527a2269c34c8bdb279e1c2c9aa93dd08e600bc6a88395090e4feaa04cacf14822b1c6988a0ca7fb38ac4d589a917be2f0442d93e194b62b7451493e122a94f3e9f28bdb134e092421293cf0c4e4ff4a03ce2b0da2)) (q (ReplayFast.packedGroup 6 0xbbc5c25429a8524b34a3b859ca93715a46a85499a8524b342ce864126b1525e9c08ae0a92b29142198a2a915322a44e64dffa83237fca2285370992524ea40859ca8ff0f8c1db4dffa8fe37faa48c5b5291f011c006548d846a00c290ec4392439522e33b823f0e81522633b82390e89468e06980dd2346008a957c34f068e4abc006548780465216036800ca90716d440d809f169552062f794770bed51fe31a87130f8232728d1ced70019356e6ad91a2a8fb0d1c00681df006151ee21c8a2ea8f34b340309477827a4d626ffcdff28b7516ca3b8635098e13242fb801f1c3e012403054778bde50a420e486199462182a3aca5715762b3456c8a3f0ea6384c6088e14a6734ce440f9471135625c470c53e583ca0d3a6ffd46527ca09246ff54738c7218f43f18031265b26f40064dff89621b4431a84c709922acc00f854123ce387c8c7813d00920144a39870326a218e401892a51bfe4cb2a39c007004206cc7009355133a0c8c1c9935a95cb2b945778a10a8e3296421c8a409c33390c21c8e18a01f030c4ce900f017d387655f8ad115ba38745878d48a8df286c8668deea8db29645638acf148251ae3d68b249c3338645274e439c8628da70cce1914a5390e51d8e431c2951a65278a53233a19543415467949e10b453254658c6a131c2a085eea8c729642168a6ea8c31eb467e545f94a610b4534532d94ae28fc21c932ca8bb064c513545b8c22312a7a5ca5915b228345208a6f06c6109c7a554298bde4d740168d50a83719e40c2803103021f4440382a6a82b4ddc56653e58c6a131c2a085ef273f18ec9a8457b884e299219fd323108635246b142498da209242a0833f0af6506c25284a727ca505c9cf869909821c1c37e870b1a822d9ca0a801d285211c443d8624a8b32a3c2e189eaa8af515c3d1879d1581515e56187ad15954d369a68cd9283d50a62259455216a101c6f25415884a2294011930501b217e4559862710b6503e4e693a399424fba9cfc33f28364f94a0b84a709461294005857b049217ec21284b10da25054308939f26e22d9c98293a3006250a46a093a5103615bca0753a3889622129cfc33f0af6506c2538249282a350490b859927ca505c005870d10e64e8c23883fb273e50140da944b872a0c7a9cfc249282a485c19f857b2836129c6a093e5282e21cc9d18471059a002c004846b273d4e8e3868297103650142354b6796ce4e8aa1dcee30b61503e1e485f8a80b0bb4a0754038e0e131a2bdc33f04921504a0d84a509464f94a0b94030d325014452840728aa00c4a25857b2876221c2458279079650ac2fc543b96ce50eaa25d41b067e4f94a0b94030d320924a0288a5080e515401884a52856512aa02d41b2806130434c833f27ca505c25282490a821b44a025455853a0a5c13c540580161094312801d01b2044c08a85f9230240543138b67260a5012a25c5f907960efc81b5447806250ae31c9350a02b116c1799014a807506c25384a328061c3ca159350a7cb129c252874526ca2c241e585f902864f92a15d3c70b61507633f897512e227044ca87f315aa35245654b6788c22d9aa01d41b094e129419f8249282a485ca24941b282a092490b85990946129419f854109621b44a0b944728561c4c165944b28064d429d1d3a30bf1500e90b83fb0892112c2128611265a4c1c982941d1dc617e41e5827903122acca2a89cd10b24c9c8e4868312ea26c4a01545592e6227c341881f28a728dc1ac8a1ca8970924a0a941b067e12942518611288e220aa15c249282a184419f941b094a128ca0b9447094e002c2a087031a82220c22581e72855511e4029446a89308ec3a2544788c2118c018863f0f9e15c2a22c709098d506e19f941b0d1636b2a19c471282f050ca0b52f7a60a4bdaa16c68b10354bbe5608a0725de28eaa11c7570f6a2d72a0ed21707f60bb48c0933104ce0f542f48f8f0b6d503e17c81b4a80f206433b937ca7a333648bc53bf9526289c5208cf913dd4e0631d85b0a3030bb49e85095a6ca08ec3a087451bbf146c3f4486994761d3451e45018f36410a235c3c7077609e219fc249067e1a2c23593650a02377c434870b212a4d526efc00b2702120a434c2490a0211ac19f868b26ca51144348143133e15bc771864e97cf179c39f856f0fd121a6280846b067e1a2c9b2824918aa1664308921710d211cc09f813517ce1c244404be7802a02ec7004869a6ca50cc6ef93be8a0311ac19f868b26ca1a6412485410bf621a424185010e0e1bf43858f750c26184490b881b05b23b9c84a918108b22f9a8c0c42508d2106c16a8279044a466452694072302508aa03c82b284a50b466e5199a332289a9ffd03f108521a62f388690e7d4ff652b8cdd14494fee18e832505e201ea280c50126a12f9e6938be700614eae1b1921ca12b206c70590948a0311ac19f868b26ca092440d848318aa485c2d9813f009e377c0064483801214749d5446b867e1a6434582490a82140424184a3098250749fe846b0286193ca068d2326ad11ae9fd870b0c4a044c08a93551a460c941ca846aa7fb4d4419f85010286092434c863900620a7414b93fd114a213c13c53fd8a02507424184a30c4e10949fe8bc3280d4ff6124833f090613042a08625022a044ca0e8699064a122444153c7828618e45ff8031054a) (ReplayFast.packedGroup 6 0xb49ac5255a976130c208869927ce0e54a088ba724aa0c72a8fc4e70b6954765348a3b158224545034cd1a97e414c66853e788224ff49f3551994b62b2456b8a0f14e23ed452153fd882254749fe86fd0c6a131ca8c84c8aa3b21b420853fda99e4ff4a8d51478eb6451aa8dc635098e54662a09492aa2f2ad45028a6712da287a7a4c1931e9225b2a8acb0f0cfd544e17583832792206c0bd899aa7fb104443a93fcaa1f2a1ca6cc5c313c54ff6208868b0e0e1c2c40d94d9149a2aa45568ee727f953666809254a99f1324a5dc68b18aa4fd434c8f75003e132c40d542fa85e29ba9fecab11402298c51a942512294a36191831d073601ea265c5f712ca349a208c4110996184462a44cb8822150426586990d1652ec37d86ff18aa1664a6c94cf14ae4a34a8980b0a51b2b4c56d8a5714162b642fd8a6d085a4b1c9fe928d1449533ea6c84cb2976104462a85990dfe150434c868b299e544c9aa54cf8dfe17ec36892c7299d5366a5d824926a24e0435d8d90a97752ec208854109961a64368950f0e1231542cc94d9155d544ea08925527d946b68d68beaa9b34d4430994d926aa425c9f654d98bf6544c05894d914b226ac5ef94c2aa2717ec84b832306420f641a8881f13562f7c5588e07108554465f58c3f19f9543ea5d8880aa1b1e8c67e54d9903e38041a88ae501323a7c7e680bca99f398440f89ab17be4d4ca61ce071086509452d8a131fd629122dfc3930b7d498e93184128b7b16f45234413903e0dd420954bb84924ede92c93509ac307146b05367908650945098c65148949669c08d910ada139a870d4252996284a71dce2b0be2513a63ac095006117c6421883f1ac61d3452a8beb14d5104e78a89fc8823132c36893b70be2214420884130df61bfc4439345081e14dc9a7939727aa02c4a7e94fb13ee284c3ce836f18ea345a5dfce8719f9104e55793b70822132c2f888510da2104c26192cd1f7e2f2c083918f110e1c2473093d5272e02c440f8a5314a226c43d6865b12fe345c63f8c310c4e133c2dc8a4888271a2c9fa85f712ca5362208cbbf1bae132c37f86fb276e17c4428868b110e4d1420784110826123c29b84c3048a533c058800729e201fc92c9366977f132c9db85f110a21a2c71d870921c2130c5df52238b82292271dc8510d321a2c38a87fd1c121d049fa82691c7604440304bbf9796221a2dec5bd149117c69db84cb0da2488ca6186fb0e1217c4a5d8ab3177e53daa85d409194651b25dfd46101622efc99d54bb8be2132ca6187090df6488c9db86d1156652eca7bca57159a282c5628a3f0f5a34c46518b24a9772acc9fa8e2b18ea22a6a7b8a5114722814a5d843906c622a2a7bd21d29733244923521d94a6281c90e8a3a8be34edc26594c30e124d549db92230996530c37d870926a2092434c94f70be251868668e00a84f2934a308a628be31b4426285f10c4e18e4273942701624f5452b8a5313ee2944509836f0f5a52e2a13c01f05d617d41be935b0b6a027ca1345f585d63a4487945f1898a007c9fa85f10bea463c69385b9069e139c01781e8aa13216ca2fd45f0f5a53d2a83c5b32a0b15ac2735503a2aa287aa80cdb5147953fe3a687f2a2a72e9c8a954e79c46539c5294cb19962297aa7eca550006288aa7dca5300062882a7cc04d001953de26594c30df6488ca7b4bbf977e42fa775ceeb14b553de0168d5129e2139c5e99350a9eb29442168a66a9e30504a7854f3827216e2a78c1390be953bea5e8856a9cf323c52a5223a9de132c34594e72446530aa77c4cb29ce130ca6187fd234617cca60c63d26a1488e82992230b3a530401854ed94c653ae67e8a4ca9d31ff48d154e78996530c34593f51c1153960818d26a9c70f8c5928a10a0a7146c82954e1846a537e1608278a43b0b8c1b1921ca9bb08fca2150518a36414276dcedb14d552c6a589358a9b70bac1bf831ca9874edc44050e1a7ea1314870873f0e8a52fc00f8007298600b43f454438e822d5ca2154d9820e349c40d54d78be617dc31f8d50a8830ec409280ce99a730c455445bf8b7e51046698a72845f0edc1d98287045d51fe415947ea76f4edc32085f30492535c09c92cb005a139c5dd9350a9af19040168d510bdd532e1f68a44a76f4edc124939f165621ac3ed8030a76f4edca6554d5874e02e2a69c08913c553465558b531551533e9fa94cda97e00c2a65cae10c764fd42f754c9a4fe065aa63ca6b084e28f2a62c68728b71fcc9c1d38314054c2e0188e3500192de65bc881e9bff19dca4745bf952216fc54044cb9bfe1c3c265945b26153b5651b8a3b147e3b5451e54c381c608fc2b785f4a98352fc28a948b0e8208d4a4354bf8e7e0a7c3a254bda9761e8c51e8e1314a952ee5288e13147152e69b58d16a96b08d4a5a800ca6174c2c2658dff0e1d52de3ed8e54a96b074c0c354b3833a061aa58c02b0fd2468aa57c02b0fd152b6424884310564642a55ca5519ba288aa54c0dd0019529e3ad91548997375c33784cb0c6a131ca32873f23ce1f5c09e803098974b2c3378dd70c82218c8bb8741053600c2265c66f1bae312c265841d00421d144b2823f04895296435949b0bdd4c2e6ff930aa94706a418e54a1916a29aaa4fcc111c314c2e9858880a92f455450d4215863e0854191530ba83252649859496a93b))))) (q (q (q (ReplayFast.packedGroup 6 0x104491493751d7e17dc1e183d92a8e2e1431384b10da254dca169539a60a4c1caab945710ae35e64e689cb12e62f7c9c68d78aa6f4dd4208841d169648a475f85f701b2500c010887f08454c366a0930ca4534dd420882492a6e4bec5a982f9245154deaa382f9079e53760c2881aa9732aaca5c8ab2a6eb10449ba953716aa17bc2f98b611716037c139851b001a19dca6e553784921044aa693a90c6a0924208954d112230ba9bac4110492365c9ba8b6ca8871fa437e8634a6eb09242088d9728864dd2a22c3cd0e894dd612484111b2e51149ba511ba2361d12a22d445049210446cb8b4b0d161bf4aad8cd0a88b09242088d9716961c1c20893758c6a4ea2910c96500612d2e9ba92210e1e511412484112a6e2d2ca9c954da17217b46ce5539aa724ea4694c8190bda34a2a9cd54d0a6e2cd4a9c9443a8860032a9cd54d0bda22441eb823b00460ff44415445aa6e10441248d972a72511429b93a89b2f0be46cb5539a6ea1c4c910cb4b2a6e4dd420882490d16414c91087092aa64e7ca9485ed117e0f42910c6990d162d2ca9b841104925564a9c922105f2090c6d08186a4434884aadc5ed11220f42910d0df12ca4882aacc68b169654dc20882492aa7553429b85ed27ea3674448954d0bda0f5c11d802302221672aa6c5f7078a1d12a9cd3750e29367617c8d9ca887190417d80e1203a487a5a5d537082209242f785f316c2146c11d8b4b117e0f3a5a5c23b01be2d545c582731696510aa9bd5392a9a104412495371d7e17dc4b295592aa621441e287fd100e511c0e9c1d3054d556620895371d7e2594aa682f9049255641e7823d288d5566a9c9553288a008420e84112a6e3afc2fb80d912ca553412483c508460b3c9a886390062074c3fe82a6aaaf2afc568952f15b954dea9b84112a9a0be41248b53046e0f3c203923aaaab515c42b5537aa9a54dc208824929ae037ca9c95530c6a2ca401887d1047a074c16282a6aaa754dc9ba8712aa7354dc9ba870ea4770fec4414f7b8d1645a25a9c5ef0be614dc06c802290ab4c1417c86d1046e54e41e781bb24760f641fd8b5315ca215440f9315136226a44bf8bc11de63dea5a9cb53147d21569828ae5103e26ac4d889a9113e2f7c4bf8bc110aa515c42c94f1268e554651d843314d121569828ac914522b4456e8855268d553e7308d1696a72b345698b5315b15536208954ba5f6551e75f93a8a6eb104412493751bae41b4aa382f90486552601880df07ad551e9ba866f0822551600694a585f6206a9bad53708225294a32863512ca107438190df001a131c01081b905f250ac9ba55438ea65172a52c41104924b3406f80e1294a4bf44405541991e1e746cf553f8ad615bc36754a5a94a18ec31f93b300621f7c985553d85f24dd6339937503c200c2a9bc4110d1654dc966553b880e2142a9cc237030d54de07091d5103554d616d8a3d117a27d27fbc2db1fed546e10382a6a8bb5174506485590aa2b5c9948a7090ab1e7442a825d14d5481e9038a3ca9e3299c2198a38a8c3209c5338ac326530fb46da4d9d84860f5a20ec41104920bb420e93290a82166490b90b51b3a4602994c411083a0bb42ce806f2652506e5c2800ca65310742ce806f219a1044a30953505da092431a84c728ca479ca0d93290019506e31c84e729e23e3c2da5329a8c212c4208841d228654d486682490b3a51943138635283642e4a9b870d260a01bc17686d12a362fb49a08d03030a05ec1e78ba107b24dbc555952f141a2b1c9948a40a6df28dc532843326dd54de3888399033e30a4442541b92ca167403790cd05da496431f881b001a450c17686d121720614a0d83cf26264dc41ec938b1ea625d44e08045271954d6176942caa670bb41fc9330aa63130c8c05461a8c2107662a841d099154be6a58b0f18dd549e54589fd14be2a348d58a30883b104412491430d32107438386fd1742221492c8632a9e32fb41c194f128f9336666c8db4883b1a642088249083a437c8a195271d92131400f90fd111154b63ce8a3ca6eb4dd401855278d321044124841d21be450c262801f21fa549c44150fd85da0fe47c990fcaa5742e400655298e7e52fc3f45527849249645704b53904e36d44df8ca1113e2d4c562935f14cd10761768537083a42d434c83cf199e460407087e1046e4f329bdc0b129f653f452789f7142629143ce92aca243539c4e689cb12e62f7c9c6912126f5546ea7880a49c1b00bc706508fa11e3be677c94eca99f1eb45544411a99e1044a8d5523816a125298dcab315624c6c8d74d1b8f46346a847d50b139a25cc65090bf1556352c8475519aa322b72a5dd4e729f627344b994691c2a000c50e54b183ca0d1a8a3cabf14b62b7456b8a0f1452451c5215255a91e42f2847ca3708724dba208d3fd082219ec34587070dfa1c2c00a92552976184442884c3103621ec41083d91f7e0b642ce94110222012c82980231fa6003403c94b101820bd476b85f30106423ca9187990c4e549c4fb8a51148a28ac0e291e50866329484955279c4e36044e689d31232228ca9391c118e254a47545527aa4e28f2a94c1c518e227e2a93c9f51d0a28b2a92d311151d548e52d8ac915ae283c5388915148554867158ab12a32515ca7689cb17be17c292ac4110e164ff492a9354a82352049668d5127cf) (q (ReplayFast.packedGroup 6 0x4ce41a88d150e06469e500836314693456715871303520c945d394df13962f7c19f8ab097872f0c68a50ed8492092c2f492170a82184484084a326a24e04a31823321da0f4a8a3cfad137d2b8684084a70496179ca5f946315c2420412585e7094e52fc82880310c8218444409121a102092c2f384a71c11420612582490822150426285e9242e3bce5a588911f712d2e17c823707ad092e5a58009094a129c2fa824b0bdd387e388935517da4e922fac8510bee259440d83c32101092e5a584a5094e2e040048ef3049617d4a6b8e1f003e526426645f58c761304319424b9de649243138b4b094a129c5c0824b001600241249469005e00aca14864f0bea12c436884cd003e132c89087052a4a38ac5598ab12602527caaa51219566008400f86d10e2206cc890935b251a4dea890ce2b15662ac49b891a7228e0e5489045f58da21a6437e870b26ae53341c185f4a99b2acca5dd40f29cd451e9b894bb228d51a6a14863328c718e431e8030a88f18f4a1d53df8ade1f9a779cb4b094a17dc06c896524920924779863f0c7600c431984a70946130425e881b00460f0ca238298a6334f7c5344ef39de62d2c25292490c4e129c5c0824b049212c43689463299a51a4382931905e654961c69186a6334c145599301240e53c498c8ab0a8d3189c25384b10da22acc9828d4110360bb4a349152a99b4c1425386d10dfa1c2c6a08ab32973503c8a95463894a2594018856f0c7218cc99bc4a70946002c25886d109823504a5c4ef3849621d45a584a50bee03644b292490c4e129c5c0824b09621b449829463299a4cdc9b895250e0a2acc9838aad1de62734a9bd395154d549699b9371094e12c4368881b05da2acc5568aa7287e25bca84cbc1191e2aaaa66c0310c7218caa31cb4b094a17dc06c89652492189c2538b810496128c005824909621b4426094631a8200c42b7863929734e9498d5469a6e227344e5897317be50fc55e9469157150fea1f8e15144151a655b8a1d26522992a31c4a7094612c436884c1097a008c14c8705057e188491483d92a710a66119871110360f0ca02827905320a54367543f9c2a3b1c50352f1951a4bc453e53378d3212fc829d23720a6008a924c24b10f22d2c25284a717024924715824b0e1a1c0438386270016002425886d110fe4cdc266801f00424d6c2658e1f0366535c559928d275f537c05889cd12e651a29ccc8a9211e2fb44035337969612942538b81249250a2403c8a91c56201c99f89cd29bd4cbe529952f149d4926125887904961c1c5a584a510e6129c5c087010e1a189c2588ab3249235041d68d030da24c1499794b929e1492643f824aa0bf4dbc99b825b267e273442b8b8b299a4eba403cacf158e2a4ca3187ad10c23302125cb4b049612942f7424b969612940048807049617dc4b293988af7171c5008363145d092e9cf824a858f15ec527424b910212c41248b4b100e12944b284a7170217dc00490811c3e040c12582c7110522a652d8add2aae0f7453842c78c4e417c1a886d1058e1c0c55988a914ae2b645668abb141651d43a9837d1c2a492451248a995660d4499c837d26a90b1e3688713059e12541a8838515664ce4a3a424b91021a640058009094a17dc70f801d0496040c4b290812902189c36886fb0e1250ac01882c7156638ac55794df139a227c9f5943f1151537ea848856858f1c2437d82c7092a1ff415381eb066a50b2a23c2bf10c648a2403cb4b094a17dc40384a710a20f0c40d493d90a212f449e539d903e26a45e0882d1a2e216c3d694f0900f4e7c4035389852a09e2403c80711014c9e85a83cea63b0fec829515390b62e2c6479206a0a708cca6f4807969612942538b8112ca17dc40384a50bee0f0c9ce4807a0a61c0c37d880701b2129c3688d03260a189c25384b122a6149425e8ab31a824c745128ad9159a2aec5408a0b147e064c16d865506aa43a49c48c9f12de11041f983f51782229c8038856a63b4cec4d58971154e4ddc32a8e152a861a0a8a9c00b036a008c13c8233288d414e06c905322a64c7436884b107b2555c2538883246e12f4993551b83b20a9a8a9c4bf21db48dc4415053849243b455982ed079e08948299307260a12c4368915315b22b345628abb1a961d4c3d6896f15e21c8a8a9c2ed079e414c8a984bd1615454e176802304ce220c8a98712a1db414c40387fd094e092425886d121da50ac0189229004612f49938ab2a99b47243d68ac707da299a9d7d52f275d4c9e98286271a822abc9939375a802286a993c81f1a2e26ac99389712762352c9bb530d943a289ca978a20a45308cca8d8278a1db1c4c829c699097e50ac0118031046640da576caed06be0d8c4fc4b8b94d230f451d4b8192ca414ca664b4b969610449ba9229170217bc2f992fb16a62e2c6a883c5170a09cc01794650d161c2c9864b81a4520f649ba8b4b0822107412486d10c4e3afc86f85f712ca0f0c1e2953710f621b44108879103650b40068b85030218841a390ed0c7200c415382a9008a2acc555945710ae274c451952517025502a92ca23147a481c535835308f143b636884b115562aa40229525152a2afc56b84d721d95496a2b8857139a25cc650933d18fe38543a59524aa6f104491493751d7e17dc1e180d916961074a9b942d098e008443a8422aa6f) (ReplayFast.packedGroup 6 0x4240118413231e038c016802b02622f4c99589a7169e09a413285bd092a16fc9bf45bd8b7a2aba4d3c7e726fe34949614413804600246a094490b624cac557841321fa269c99d44139962104c4d3c9ab17be4ddc6798aac882310441258541134e13325e1cbc303d1389e7138eea9c3b0054a6a4e0993fa2a2c5468a31038a4d1a2dec5bd24c632c24d3c6990d161044403824b0a823dd425189038b6218ca454c9fb038a28ba41dcad114423fac534441d89ae1ac2208c807049617ec12484b10da2184c2cc92170c221074208904b10d6208443a879915c222a49fe8009094a129c2fc881b0e2203148c780e305b200b401581310fca02f45a78013044a09a41328267064a086c0dd8ab1134e20ec5618a67143e29441f68903201920ee329912912f625c45ef867f295a20ec9b349a7943a293c9918903920651fa454c41d100e092c2a08ae119f616c4208824910d61e6443a904b0c22485c2cc85fb0da2414c258863521b217e488d881b1a820f0c1e6937111520aa413c81891c12269c5498ac727862af24d3d34d104e269a704cab715824f0c54649a7a6e24c1c4d3883f12f626fc98c8a35121e45aa454d371260e5074553485583520c82208c807049615045708cfb0b6222a430886130bf612c436888550822002425284a70bf2038c0169529260e4c1455891af21b62a9a42ac807049615045708cfb0b6222a4308824909621b4498d921710aa08ec5a74ae18496485c40382490982104457080e11ef600326f0c571006122a620e8807049615043838cfb0b621c3486c86350c22485c2cc86130bf6092425886d10bf23824779918f10fe22a48478bed1bc2517c70e4ef3802a0eb46a080df25c621fc0ad80bb20a63bcc9a05053a3020bb413393269de74dbc12d933f137e35245554e09883a1c1c31a824b0a8243647044e3d8ca630c270ed35327aa381c9b38c3f29d9107670e841d0e1d38ee3e18b08883b107412488072095387620e824909824eda70ad205137135e632d86ae883b35e420e870e90ab485c6fe88190cee4e9c7dc441d9af2092c3089217100e092434586990982104420e8dfd10aa4e9c5704dfda89217ac7794d798496201c2a0935123c24d441258611242e201c2a086990982104460985f901c2003411b82cd1105304e88c85b095c317e45a58fb905f64f32166c2cd246e09e2424c6fd0999201e60988490c7a18e431d8ae1100e092c2f485e70c4e150412486d1099a1a2c37e870b285a00c4a948d79114a21ec59b8dfd1a464d526fed3971bfa385470ccac9141e2b445388a4314b64e845b88d609c2b4e5ca5c4dfd94122b0c51e81c5262935e638586fd0da235e49ab8d23299935e69828ab30da20bcc625d40f2aa9304e1258611242e184c57088490c76201c2f485e70a8217ec12484b10da2414c67d84c721b2511c2da80090016206ca5f8c4b0e0a42044108885192a22141609081260a189c70e8c1307b22e9c17e8f550f324c1405894fb10ae293c32a8d789be7282456a8ab914aa288c4f5819306da3dca609d3710c4e125413c8e3d0312026460994711a8e2c3c70c4c95a46e0f4a625c6d115664c1c9828627213d21265708c9510da18cc64a863f276619041248ae1100e092c2f485410bf612c436886130b32414c71d87051896131c86c801526e20024018881b0fbe21d43678f551f9a06ec14d8dfd017621247158df31562417c2f88e151c8627145038acb14a629a4451896a9be7293c5018abd1572299451b89e51be6003c900505f92ea270441f8ab090934dc417683d307b22124828d43f154d21264ba89c110922ac271dc807192a414c12592170b32184c57086410c7e09242f485e70a8217ec25886d120a200c4a5b8e2b26e24c1c4d3897b10ea38eca9b89bea0a33ee440c94491f720bec1798dfd09621b44388803104660f4c1ec92371f9a41441d180bca0a34dc49839313271654544244e0fa6f64f5264ac24b192a18443194c958496150482f84cd1c1a092c2a0905f19f6201c5708599242e325400584a71c1e1c1482893df274a4cdca899354a0a3092c90b8c9515c2129c4038249169e414413482650c9e04dc890c88521db208424a4e0f8496485c82f88070c4e17ec70790ed15622acc555945723662a9a64ac24b0bd2092464a50ed8496179c58487430476104284fd555134e272a82fc63320a7092c2f482490982485c64acef30821201e570824b0bd2179c31385410bf6092425886d10e0e1c34380940319f6436426680150012184c2cc92170c2221cc403863d2876394c40d94bf20a6417ca89887f01463f3464a505fa60a387443f93aea0a74c141d68d4104660bb4a02825b07a6414c9c783d926de210ca97930d137e281c51d83550326427a403c24b15c21c1c2a084cd0c22485c2cc94030016002438690d90e0217a4313824909621b44706912120be093440395131bfa21fc9cc4807900e06d405882cd04f24d4c1ec932ea0bf189c2fd83ad1a823ee41768e1d10fe417a570cae11619420614f829b0d9d34562e38a7e97870a6c9c44b37880e2cda570cae12102128c12586270bf612c436884c10c2243b45e19351270216d455992f7149a380421c80991da92f0e876824b0c22485c2cc908109822b8425384a30016002431385410bf612c49a893811786348c3688ab328ea))) (q (ReplayFast.packedGroup 6 0x17c638486d10be2207c1a892ee8be338ac38486d1136226a44bf8bc10be2281450387ad18fe215c66084cf0c4e39144fe45f18da238ac85f89b3114626a45e089ab17be1c2490e8ac10be24bba995c7e10be54bbe1758d230cd619b43469255258917c61a8837d0702299ca7a89e719fa0f7487f847b029a43bc5fc85f0a43b38ac85f89a9178226c44bf921d256e170454652b79a4619ac336800d013e4b5290ec5cf267142fe4d48bc1136225fc5288a530f5a31fc6608857099e29243138e459c92348a482d4f7120a207c7228f0b06c62802785c5c7256d241617f8e2b0b9e26ac4d889a9113e2f7c491897f17822cfc85f932f243a2b0451c82e306c610e40958b2506563cec80381bd11c2066c4828f0b1b55241656089a9178228e459282e3265e0d8c59f812b200e24143da89ab12462f7c21c8f3b136222841ee83e7057a4cac4538e3f25de181c4f385fb219a29ea90ed21d26731eb432d8c7f20ba330442b92d109aa10f431b53378d2a1042997ca05140e51ac4fa532b958228e43ab82e302562c9480388a6a64f1b440df870927aa4d3c8de932712c2207a993ce2b016226c44bf8a5113ee294c1b787ad18fe345c66084cf0c4e16c452441bf837e220298dc85b10ae481c3d194f0a61b515c42c41bf900206fa2eec2f30bb94bbe4d589b117be25fc41f9408a43f485c2f9505f8cda19ac82f8b050c7e003407085f922324e049a84d2f904e34ba82fd04b0c7e21dc3358819171203847dc83d10846007c08a8fff8a42437a771d21f16a9104e68182490d46104c3848ee30e12256c0df826d04e606948758f9d03d637c45828299209604f4431905e9be337c45944413837e09243518d030e12104c771d1690361104e384895b04e6069420990eb10ce1184231800d103600c46fec3c90a2e17e2209c2990bd2412a0dfc249037e104c33486a324a23b8c9028dfd114a36e420480230a2a437ca954dfd8cd209cc84a8dfd1b713b8e33487090ffa33864ad874088272abc20981bf24c64bf2209cab325de1a34336866b103206fc43e87090da23ffc5c480e1082640d45f9948f084a4b549f14413959a20b45368a0b158a28946709301147e104c313924703764abc212845d08b63b8c9f1441381c22d5420988a527c649262128fb89fff06fc7ff926322853ffe977866d0cd620640df887d0e120924368930d0c4e50ac9318851100a102420380230a8e17b49248fff262b11748474fff87ae3ffc95752499cc24e74aa89248a61b19b4335800d24c62d52977cab3037e0924351925110fa1c2436892ef158a2b345058a6d144a33849808d41147d4c060e28d3105b62dc47f652efa6064bba97bcbc11552417455552ef8e1206fc12486a324a206c4139885124c7184458550eb85f643aa928d143035e2292924d2ef1441481628e84af0e7e15b4a944c4198822162900d2170b412b8617680e115c22d528f0c5f30bde03642888022837f06fc44051af899e330a8c9c5fb09fa17ba890c0e116aa3ee41e885f9242e045429c8624a13f485c2cd505f854e00c26dacbdf1b690a664ad8299036106fe82f909f037d43f61c99250a13f19a4a608d111de600c282fc1bf0e12092468586691a223bcc01886a301be19a44ad8b4f0e8a417c28a8b6112b6417c0d8802305f204541ea505f84e6069444883d49fdf485c5854ef38f8e3fba688c51b0f8a1cfa0dfcab3037e3bcc31393050da22ba45628acd15221eb46888cc0837f3bcc31393050e12092436886390c7a417c7bd86d10e124c1477986270c7218f482f8b0b158a282c5669247038a28fc0df8882a0bf417c5628a0b159a491c0dd81c5147e0bcc6a08b8923ae423e22d8030a0bf2aa47008aab0f5a553c68b90491cbd3bce5598ef326a14146176800701c22d540378ae10c1e40360d791809de72c341248ef31ef72bcc7004f758c1e4602779caaf0e121b445548413267626c44bf8b6e88273504335866d082639269438b889c873ee490b4e1f9166241415e41bf86fa348c3468c2882e7062c16f81bf02e537c628b800c9963145c0184c218042464a5b7ca01155634c451a4ae18bf214e485a8807999e0f5414e82468be3047ca114413a2323084006429984e60f4a125cac518fe2b32124c24b0a82104420986fd098e002c00488071092184490b86130e0a436431a87010bf6092425886d10bf2206c06282d90532463c071802b16de4b2c435824d104221d43cc86bd069a0b549b885f1159e283456a8abd14de0adc57045f19c564dc42f89421137e27044dc8973133224847218cb1031209e41ec8e490caa516c55c4cb1a98a37c25b7c4110826092c2a088490c261bf431a88070bf20a648c784c70012038c098802b005a43640058cfb0c22485c380824916de2d3c134826522412dbe38087050dfa1f9c70f42998822104c125854110921bf486c881b0c6a201c2fc84c70016184490b859919f61c1438085fb049212c4368911b1a820a64829940507860f349b893a50b7e09e43cc87dd05524c144d3883f159e2af4570c6552839269e4df897320a1104e1248411100e104c43586bb27ed16fe01880df0bf1104e12584130c22201c2a084c509462dba209c8070496150420985bd99f64fda209cae108221bec37f86990d16201c12585410bf6092436893f5098a002400584a30bf2) (q (ReplayFast.packedGroup 6 0x293416e8a1a833b06fc5538ab115521b440ce8411260a33744e6897319422aac6a584ef18fd03ee07d913a99bb3bdc42b441188222aba3cac2f5227910460df8aa7161a10443ca89cd139625cc5ef8ab11552194c657934d1f2e33723cad35108224dac0ce885710b610943cc8b0d256e29347008cf51c26298c51a839d25de4fcc7918819133d104636884110f2a273444f881f26a238041a88a1b06d60d64531904714691e565588b0d033a209442b885b0f32109460a93512682003433a851d0e8e257c120946316c1104658692b7037e1e5490b859b082218d47de8dc4a69b25cc6578f7aa5df4d447488e009d7b0bcc22492371d794ac64e48b0f13253e2603492b0851744a41458858833b067455747958ee64d322ded2ef0bf106760df8aa715622c2c0ce8627037e3e242de939d0822150c3ca45bd837e189c01085bd0c4e4e763688f7b23854e6620081a905da0c729c7c76707ca36aa7c4c6d115523e24555419d9002067412486271616134690b921f0bde1454268537b9326229a93ec00b0cea49f20cecab10c4e0674585824926f617cc9c780490b414e3e2f990f7003a0084a7480e2a6f7189c0ce8b0b0da217ec85c923ba38626ac5ef8cdd949a337450d51c3903e4f3c9ba50b984923dea76bc6750a3a257a0cec801037e067455342cd8a2a42e20ced2b716162aa43138b61269a08ec01091c30cee067417c8ed729660b349bd51c38c4e2d8411d9389001a48ec875512185f644848e18030a71319d428e8d111de616fa9bfc0d90bf1473617691cd00454dee3cc81bb03aa2b9496d534d88020b2c11d81a904f14d1e7dc921ea683038417d912117d20f5c99fc63d267309040184c158cee0be460a532f85f64482995c7b709b61aaa993c44b089a00c2977d0b9274d4ade0df871296c3485c5b0526380ee167276ecfbf10a13af61e883cf01b2498a6f5c8311d790a0676e8deb05020a2c0fc49678cea259a953c1c30f7244a293cc5330cfd498e11d8022a22b26cc45189ab17be0fc488a8842a4bb2f7c4b88765243614bc6a352558a2a151a887c3f5221d32be36884b1195e10428a2c26722893e264d589b1135225c45ef897f178243a46a58d4918de31fc89a905d04be14bc0808f88a24725c45ef9122a43b09242cd5109832643a25c7c98517be35248c98b8e9b6b200420843af93960ebc6da5105804249721bbc37506ee27527f7c5c714b93f2603785a09f333e640d788a51b713e6613987750cd2069c7df851504893c2e308859a837f06fc5574cd585c64f6c6388123007a2c5a0dfc1bf24c64cdc76046099312273a0dfc1bf1565181e3048607114d22c63f1800c90d317e40848fca86170f7493c41bf955e0c2c0df92b715d117c604f800c8b9b024400645c185d61a8c190866b0cda49522bac6971f3113c603883248497197435541bf861606fc9b5824b266e1b4438a81ad09e219a476586a31f9641642f88ab1035a3b2c33486a31f9641643bb87490b82207c2e68fef06a20d7c1b2857513962f7c6d583d9064a01c42e389de8b831ddc3a489ab13522f7c5e08d4721fe17ec2bac5c1297a15d476d45c190ae36042bac62726565132278d36b0b9e515c2ba84f10e921a8c328866b0cda21a4563946d148200342e089cd05c600cc65088d71b361aac2e384d3000b001445848698e921a8c336866b28ae21a459289cd113e207c1a892c5291e4b549a844f1a6d615d4a2b8f0b158e2b3c56a946d148233544e68ca109e231fa785c57528ae173459289cb17be351c2fd8ec18b362c2a2e6cf0b1f9115d62e385cd148e2bcc4ed430b861615d412593370cd2206c17a82f7001a2c2c9028c091f95391608485f88617092c38a8575037e4cdc368830b1ab619a49b58cc1135626a45ef8bc11c8a51c421c8a3d147228443d1915519ba215c3a485fb0c4e481435185ef0be606840d58515001a035c0114e4593522f0442c8f051d8226ac5ef889f07c645543a48e44861706fc6ad8a2b0b82292412586d1037e284c1ac881f135624349b58a5114aa1e8c68b86270e2a15d43349337220a291c18586a31d961ddc90b921f09a31f842d0430b831206ac185921709a144162d281bf14a2092c52a87a326d61b445098359103e26a45e08b3f0256296488289b11332345c2ba85cf22121d2487d8636a213092c3688359103e26ac48687150cd206fc99b920522121a8c0c481a1042e0c2c656800d00aa276c04980be8aeb2ba455881bf04964dac36893370aea29349f986272aaa2c2c4e5859b17be17eca1b50bfa43e485c27d4575a6d6173c2ba8cc128ae26ac4d48bdf178251b4a718b252a0228ea660d375103d15d6a2b936b14b2294452a8a53142628ac2e0874d06b22c045de8d17254e15d4220843f0c6d092e99b8cc104961db433486a3035e06fc0d390bea40319a469150bf848a147474c505980ee48027e4c5cd13b13a66680800c9c8b24944e683b110b2089482c4cc1837e1c249aa4c7b87c60b741d849058cbe3f222f8c5c7148d07d60e181f48497092c559414d829a2d72125d327037e1c24368824b15b2542c97783810b9a27ba125d327037e1c243f693370cf61b4448285f114ae2b1456687ad14161b449778d2306a20df41c08b8914da27b40198cfd07ba10b44e689d31942228c1258c7b08f61354269814b1d31) (ReplayFast.packedGroup 6 0x2762a86c175001951f6a138632a8cf0bac942947ca84f54742d953b18706382c1759513103642f433a948e867f2aa4245887f2a1a1c1c98386d1067e296456e8acf276229bc67e89cd194231fc61884cf0b622a4a19fc8010492122c43f950d0e0e519c2cd85fb156638ac19f89b91782509c555552b98622e3c4bd546789161c1ca868ab32a5618cc92a89b91782519ca9b8aaaa8cf2adca33905caa6f1d4c3d68d19234954ae5418a5d148e29f453c8a852a2a1d4c8da55258012028aa3dd47b148d54762d89119179947268e48a28aa2b29f43d68a84aa1b21cc245550b994230c2a80c35514492f362f78bcd0bf1122e2458aaea9f7116401852ab85c620ac1ee90ff084e4aaaa7bc2af0f4e43026e3c78b034a1a8a5b8ca5513ee324c52244d194ba285465689dc8917122c20984d116e24cdc6e394c129ce2c2aa7ac5690a4152ae5618a6b147a35845044dc78916104c2688b711b8e2ba27eeca5114aa294c7ee8a48a84b06b49b64dc7833a371ca5585ee9b8f067438a884f109618544528871266e06ac35194250cda4eec6e354e78c224dcaa12c8a51b22509442594e6a7a700b49e954ed88ca21aaa12d4251b21145e01680090a2e038c2fc52799b7217cc1398107004514be2979278a9d328743298a1ea9cf515423454e38352536a6b1cd632a39535e3cd874d20862912a6ac56d0ad212bc00654c1805a00ac3f2549f8bf25224a544dd98fb23762642c04d190a17e429c85f289172c2c245841309a2527c3f2802b16e22ba40ce933726e6183c3098dc71036349c2fc94aba2324e026e3c66b21e214846e3549f891606742b685691b8e2ba2434c8690ef23b2ca28c267169d13465b8933708261c542688b0a90d3147487b886924f91346268943783563b2a245c48b15614e2640c868d0639122e58584131112122c0ce938910d5388632d8e20a863184c90b8fcb1d96099c3a0538988b2115c018448b89162ba27bdd43728a252aa660c51b12bd122e2098889033a2dc499b802d26e6485c2fd802f0da2364438a84850916121c0d58ecb1c564e243a4883f137e227c7bd8cc0a7133b2c351949f04f14c8e28d89a484d316ac134841e82d32ae45278a6502d228da8eec135027e03024a3d323107e210c8c8875b07ba29aa15cc947057142be1c8819f0649417e1c89430a0a30b2424a4d1197be26144208d630e421e6c673ca5521fe29aa5f0c5450bdd2dc6387841388262aba402cd6116e24772209c19d10de53040ce880517c23444828819d1002104c335866d20be339c0064d118cd21f0c3b690af27121d04688824300625336231932f001953165bd8030a0a30674437878320a2104a3c1c7830f1e036490f5051833a5314335866d20be414400654c58cd21f0c3b6874104762d82688c6691a212f860ce8be1298318ec5744be1833a21bc0ce8be12095526629c85f8a3471f0c3b6949897c32f845854c7b905631ea5f0c7fd1002201499b94991c562ac44029337297217ec7bd819d10ee468c5f09366a97317cca59c5a102764d629b9d3730be5527e336824ca93319a49b2874120fe1a8aa36c2fb1c85439e87389be9c8b146c9778e451655500e28d9402900b20145575037880240da977cdc51a2120160ce8877100942e641a92ee93470dbc4d14ec18f3223a2721c5e91c8520160ce939f1009339e5aa8ae198422b82402c801049220147604ae5982617ba402cb0b100209243fe819d10de42e440293510c1e485c2fd8713033a2dec6c888e9084a2b9457981a912ee4602572c6d115ca207c4d589a917be2cfc5558ce71a92209c5328c651439339e5208a2705b6339aa12c63b239542e60ce939f217149565268aa715561d4c8e1d0ff14c542e658590b9238548ee02380a4a173200485c51c3833a21bc40291a313562f7c5588a4d154e33bc3a98aaaa3471b448e148059002201281ec461182a0032677d425207920160ce939f19de20145858249033a1f0c91d90f70be649548d1523b833a21bc55886d128da33bc2fd923aa347468c9b9d3590b4133be0ce8b0b273e1f0c5b090af04761d0c677851b26e52e0633a851d170151d655e8bad150534e60708d3921d551b640090b91615416600e9058a8d70c4c7025469872e02fc10b8324a8bf024c006545b842e030aa23cfcd219d50fe531942b97d62932a14c867244e17e2a11c611243909fe4bf89990f4e44a413f87f2823b04740a741bfa90216820cec1bf033a1c3a4a3c947121124e649c905ca48f08ec87550f98e9620b4aaa92472a8227340dd82a912e643e410d5421994624ba736c8311cd95076139826f0435502628a8b3485271df414982bf23e21d142b487e89b9f03646e791cca7f70e442078611114a185c0d493fa9b2701c46c9540585d63a7c8b18e910c7218f45ff540392be2d827c4c0e105f63e229fed1f9242d4fde9cc9216a7e722d455653e38486061a9e7cad514de543452c53c38216043418f53b793b627745f589eea75f2a3c45a8a92833b0674559539d8076018a166c771059940de11b81a3206d4d360dd92daa6830a741e852ef85ba22ea95bc233079d44b689689aa9b6b0e440d4821a833b067458686111b6a166a89ecc9b2949411e47c8fb29b3320b46cc4d4b914a179c2f48cf5880e08eca24881907a922c63ca88b099bb0f6c1b584788823)))) (q (q (ReplayFast.packedGroup 6 0x52ba6e3c66d1b8d2bbe17f8aee9ff70df49cd45278a4e3fea85dc59921751e063338780a6d7214c9b554e582625392841c4a52105428e13b90a2838f2d6c4538b13038e2232ab5c7751de155a63ca81d508ca49aa0e3c7a7038e1ab2ab3c7a720721ab2ab2c7a51625558e01b822eaac319a43ba869d285e1a7aaafc6690eea3e6434f4eb9885a33f475c93da9c332b2470c86df141d55762568678aab714ec3c84c9f956e327c50355598b6619a43b6881b0d3e013c0bc800c892306b4a6d84910445555e37286dd1411553e5208d61141954de51a8d61140154ae1ca8822aa431b7c5004c778b1231da859c1a72165542e2a0869ca9af1eb481989cb1a5552d648b8cf8a95f4e1c1ae89d6a89f019c18f542fa7ea5076a5f907f0e894fce9e9886aa74719ac34e4c7385c60d74639538786a60d5c4ee532595624c4655393f315514b5e7c785b2a4f70da402f8027804e09728d5c6d72a5d467e1398022a1630124082807aa12300144114fa7954e2acc5008a63155646ac51a4f978dca280a002c00528fa18442ce85f30b3604141248b2d28213b2e5448a1914be27f49568a8c9ce728743a58a209ac728744f98d851429346e00494f50bf133be1c190f299b3027c85e4ba38eea481219fd337067d21a61ed8ba28b7716ec54340e384ea47e4071831c900b2b443a58d851f4e2eaa245caa71566280451a8d1b14c50cfe38583830b82348a002c0051551038e025807a800b0cfc24580e3000a1c2c739886919de038c434848b000a4cdca3e833f1ce61c2c3688ecb1c56286c4028f971ac633643a6879b270d2016a13848b10ea2012765c00510d2038c99b947d0cd2206c2cd859f242e012c76581a505f921a6558848b000a4cdca3e833f1ce621d438580e30da221a4715909119b229544fb94d714a53366368942721220f8c858919f13fa281c66c9178a33f0f8c16e94270b36167c2fd805526ce26fc4878ca106120d9c98c50b187c60b745048a6b06ce166c2cf85fb00aa3dac9b350919446424485848698cd221a4a1c50b1942627cc510927b142933be6778a269c2b071470a4e73891600140719356800b509c0024cef90ea427a002cab1000a2a9a524cbcd069900168cf848b28fa42c42c880e30da2173c329875b25ae356c6778a49143228c441583e3108221d44df8a5f12e6235c9558bf70cfe126c021818d000933be526882b1ab61d6c32986d110ea33bc4df89c11942235c13f85870b1239cc71e4cd5884e3352739c9bf12e62fdc4dc89210f321e6c4358425143631ec0c681951ce54b5e8cf848b21620cfc38880e3150e21d419386d1149a47f63ad865303e220ac67789bf138225cc650827f17ee286c16e818d11ae161c2c4888f11d6073426b86aea33f0cfc55650b195622a9c19f93f2a13f50bc52c4f9790ea122a710d0f70bde206c88c8677250e0032704c355135d377e15081ee9a232b543d18adc978700b4a5748558a8a1e5a344cbc317b60d3a071d47d01c64cdc2cd848b104251f490b80e3266e122c0d78ecb1c562154a13864b20b21c2c344833f0da2344443a806f001a19ac28b86a309d61d2473d84fd100a377c6b18ace9bbf196c710879b130e3284a858e08900b29545478acb14124c4451e8a6b0cb6201242ac48b28fa038c99b90590e161a2419f88551bbe0e547cb95209bbf038ca3e93370b36122ca3e80e30c960cfc99b9059284e215436886890e1638ac556860f242e06bc688806f110a2e9c00693890a2e1a8c27587491cf613f45558e212746261a325c66d0c9534460d792c523f21a8a42ad3371f964812071d47d09160cfca9b83992162166c19f947d0d1254dc6ef848b073242c484f93711c56215482c942703e20bfc36885fb242e093c43a8af30026441400684970a2e13ac071881905b212bc27e919f1a222b54567944f25ae38828cfcab9146e2a244f28a65156e0b1c26b808920030d748fe4d11a60e20fc8cf8d11137e26e44bd897312423f7498c8a3517560f7421392ab0762010c0b1900081c7441440d94a3095a50742fc81ef0056038a882c2ef1bf2206c0c0941ca13f122c7058399284e416442a909f0019377ea9b947d067e1b446ef9427260e2a9c5558ab1220a515ca9593aea20b2b5c54a8f7d2a55377e2458399067e377c858c63528ca09242f784bd0f2e16648fc4ddf8916509c1cc833f20b2427c42a800d0cee0bbc0cf93250b36183c90b8ba7216252d4a448ddf04d121567e482f100de215490b509f92ce145c2754f7da8ae1e6c5684907892a2212344d47d09160e0c1758907266e1c2c2e09105213d170634686890b81241e175848b070651f419f8f7d284e206caa7878d1936092482c95530cf206040bd8bb3120e4f2423380750149554e175881b0a2e12b49518bcd17d9553e1758e0b1c0a51942cf954d80de0032aa3c2eb0056114c0f489069efb551c3c682490e22166c3079217110a06a47be554785d60e0c70593b11c0a51940068fc900de485c0d493c8aa8704246934fb5940228d47da8a629ac7358c529516d85de45b2902c6690d4648140d38e98aa73523c4cd53f3a7e62acaa9bc33f0e2154766c5883e867f2aa419f848b10e61c1ca3e94272a6e2a9c3868707149a005405893b1201e2a1c50084d70ca6170ca8e500f80ea0e6c807553790fe122aa8ec9dd100a) (q (ReplayFast.packedGroup 6 0x47945648a7115ae290c50795732b3a2f9a8f2d4572baa575c8f28ac3144628249808acaabaf299c4fc8a69038a4c228f2d1e5086627344e7891913320cb4649835313e5575651d8a2d147a47344fa55d3ab9e18cc40d82fb05f208f46a095d128c60b646a586150c2e229492285e900fe3f3411983d325ba10941a88045155a2acc5c68a351922329a2fac5f510a2144459a55d1801a16c42d995c7094612a404b8e930bde17e430b87f902b6208496e55cf8c6608f485455cd8d3a214425f8b34ab97185c4528be52b9306ac34f50a98e16206c17d82f91a8236cc00683a300fa571c31e815d014616d4251869d17ca213442590a8ab8f16c42d984a92b8b3e3c2fc55c384e606e2ae0c275037156f641c8884a67f09dc2114b8784ee2e1a266c54309994256ade8e9e9a9742543198d4b267e4c92adfc2f31d3e0e3cadece910c724c5299fd5bd10322d3407095bf17d20f5499f8d38ab7b35049b74d4b910a18ccade8d4b103219d433b800d01c256fc8758d3907a2090431e8470ab7f213c59a851521bd352e6a5881aab7b0bcc6a0838d1c0a19dc00687e301c2027c22e8be92b772ffc1a54d4b85f20bec006851d1a962cb44258fbc9a972e046a58ce4ab6b3a7c04c8d410c7243c42da5095a12a2212668c66919a256d42fb50958a1619a43ba8b35212a21422f5c5eb2891329e6538858ab733dac42155b78a3617daadac0d91f9556ce55a8a6514062af455b86df056e209c3cd8d8caaeb28d4aba8a00ab63117c3ca555d878a17dcaae881a85cf0b9c44955af86360f52ad6ca5d14f229fc5428a7d092227eaad5caa7155a2aac2488a00a6df2aa42458aaca5d32ad455c8abf14061b7c9b747c7a8ae217a166c2ed0cee090c3e392e90f8a00c406f83d5059a42d2ad1c0e11a72568c2fc55a98e1a208aad3c8572b4b209455847c78f8e09049745247a28a06cc13990ea9b9f10146e792470019373e45291430ef6373aad1c51521692e1e3cb8855170d533632094ccab43007c00e8792ab3f00740d78b9ea86742d401180d9100d473615b954097cf4e844bc8c928b7b0e6c8e6450b8cd21ddc28a94bf2a5233445f3850b0b79494638583992411473617690b5216e0c7c0d7807100452dce33483831d62381444287072166003211ec2ed080a21b4acf95a1047a212c30a8617114a494494690b701c243ac4108bf3046650cc352423d880a450c5f287890f1603648e68bf31f6208f45b98470ab43567c20282ed07060cfc859831d24a22f9406c8fb0ab3f19a43ba925128531a8c124869e9bb319a481e959b08c600c46ec851b0fb21de4a145095914a08eca2490950bd717ac1e9559d8f3221e4436959f15ae515c33487752b39567e43687990cf61e6c3d18f7d2ae619a4acec73f0e824fd411d824316bd50a65cb94290e8d566e81e81212b1e00c2acccfb9048d565e21782af08fd5656179834689b3204c7f6424b89b2092aac9c38d1b651bd638386f4ab2321cc5564fa993f60d9c51788a905b63fb2646c2f3191932d67d48cb4a07b40f417d80e12039563e06f8d9d2b1b00ac32094cd2b1714742df503d8fb6090481e86752b1314743a34b298c7e048428d87d9165217e4610885507961d0a2c4cc2110a9161e650891905b6023446b85870b123f0444986ab0f4a22daac3c2fb07ee3ee48c28052a3070bcc1a49183069d56161a4834f071a07a2ac1c85b10ae10943cc8c14a6ff146c9bf92eeab0300ac06f85f30bf214e46f28c210c4a0f5408991212b0214840058246ab031474121800ca75f4ebc544557f8e163ebaabec82b10622b72733c83105c6399aabdc1ad216655ea7ccc7751f32557c99b86a2aaf7088c10f829503dd1bd633486f4aaf30e646d95577a4024ec2abac6d31b0a25e46555573957e1dd4568557194ca1eec4f2556f8b260c22a4fc36913b11fd6004800b05f9153e2ad854f0fe910ae21593da832b1d7c0ca8baaa4f70fb493d43af8e9a0eba855c969215512463a58490a8e751cc2d840e9800e03a2869c82f21a533660038cd88b831a2c2e054798c2251e2947c143251d47d620691f499eb1df467a4e3d8dae38f29e3c4e1278d4e8636f93a0a80f19d4a0352bd872e4af27bec7ed1ef93d068518f40a3af0bdc8eb50c5880643128d4c82f2351269e5b289a6875f20d41d753dda6b202fa922cb3527b942ae41590aa9b9f373c011515390a6454a890c0e12241376e3399244892320b46ed437d86fa1242915cb4f293d0c2e415830a96cf118c5b340e9a45603a247ac36d11e93ae64188eb899b30bdc66c54f78da653da2e0c6670b81519e1be946684ff1b4c13f530186ce4c02994c8272651510e2b49442900f0bb4403539182724e42a3cd4791e154d2e339934aa51f00ac94751f5803a47d289ac6d522693ec61768fb09f570bfc7d552b1904e4ac2a18c6692861391631f8e44a54f1b6495350538042414aa08c59928214f1e33893c6a583002c96052d18cb64b42675c82719d54a2e94580bca3df002c8f7515f85ba457a638c2db18e155b63098058a80b0e04a02503d8fb640f26dac2c91b693df63538f7c82e7197c0b9547f85ba51fa241c48321ed30964158c249e8309dc7a04c898ce63222906c545241938de3368e369e7b0dbc79e50c585d64312a57c1e51dc138ce33b8e329c4f0eb4713539b88ea) (ReplayFast.packedGroup 6 0x16cc1c688f528c538661c695a8996f0e3417990948b031604a78885a974716c42d991192b892dc633486f50eda4fd4779911b28c617e2434ca7714c62ac451a89e3143610cc16d927a8b0336645c5433f8f1e1a7203fc33f0b024dbc2c0833f00fe21a4a8c93d515ae32dc70c48698b020cfc03f947d0c4e21a44e689191a7a0cfc03f947d0c4e21a44e68581196a273c4cc935519422aa43d18e23266e2e8c5b88749240a4fba5b8cb711f6a2ac2711ccb5110a557c9f74ba3a66e32d45d14d3da956295265bc6691f312e8e5d193ee8f77293453b8a6313c6286c1ed87ba90d352f472d949510bd16062c08884900b1c2c1cc957a8b03393419f863300fe51f431e86270b0221a440284cf0b6a028c62f8cb690d336cc1cc8a4d14c62acc51a89e31436388c21688688b03393419f807f28fa189c3198fd3149a2aa453b8a63154e2ab45598a3513c620c472d842d0dae194c1ae82e31d4e34f44a589cd2262160448c80869fa71c2cab04e4d80fe51f419f86270746208c6d98e4c9d5727344b98e6794ee2a9c5568b3d1555393636881f11c9a0bfc55986d1149a2aa453b8a63154e2ab451a8e5b085a194c89884b9139a399c0e489730d0619fc3af8eaa9c9b2acc5268aa914c62a9c6f58aad146a286c72d842d0ca644c468989cd139634f426989191246335219fc33f110933be7268bb2867f33bc03f935507060cfc7bec71110450cfe1c1833f104539365ff8bec99df0e3403f8cef272e18cca3e86271b66208c9838ab30da2515c5549555139a328435584cf0b6a02640098ab315522a9c55690f91555352e0588a4499df01fc3198cef1a964ec49aa4d4b871a18cc03f8cef28fa189c4118aa715662ab45548deb0da21e8c3298857139a25cc6508caf0d56133c4b385b529060d04a394cefa8fa18e490086690eea558440d9529266e0bd42f386a316be09cc6dc407f80fe221265ad55715861bdc5024ae18c662b845724a3b959e289c5638a0d26022902480ca63155a2ac4555932914350cee12383d2847b17e48d085f2830b2b3c5138a6f15aa4ab4506407f9a9608f489e8d4b047a18cc03f81850676189c31e80a30b6a133c402cab30f8e27346508aa7155224bc55647f98d562aa219dc5b32b8e3e3c05185f90be600b48d0418580fe08f46a586210c661fe419d8185159229c455f8ad7141e2b447be86d3255a2014514818919dd0b5e5608a21159632d45034185a8ae18cca31845b0c72189c6a082f3260e1c4487888230b6a08cc19e8aab105a215c4e589851202214420382d7054e0614aae49018e9221348db433b9a8216c4255800d030a16cc179871115ca208c427833b079d1fe63198d411a960e3441186d111ea518c3fc8ab291eb0bcc22d91868ff316c426784ab001a1e542128aab155211ae9b18c7e80ff08f4319807f2b7e4dba199c35306b627ca0e9ca11147628b451e92ad13e905be6958ac080ff352c11e9307075a18cc2e783a310461b44ada8ab328ae298c03f82ed080a37e49d6881b263e00347268071031206a424b8083114a50cc8bf91430a4a189c3a487c7210a27344e589cf12e624644c28999155620b43918a35086605bc55c8bab158505be3f987f1056a152c283894912023ecc128816f066501fe6a5823d0c660e8c4118ab314c656d4310807f03a6002c2558e4d0b62020c31387c7139a246451a84331fa508ce45285e9109e08cc1ea41d390322acc53186210cf205ec0c2846b0c4e18e431e87c7006243c44e685b51232020c47a81d3114a17a4427884b28aa3ee20e9ca630bee1fe406c815b018608640e98425146a3f4e6358a1a91eb189c3e389cd12324c1c27e85ed210a0f5c47a8e73084a31aa739ce73144531ae1a98c6a91eb28dc51d874b147911ae2d885b315ca139c04b884f005e11c41e7407fa8ae18cc1d188232b6a4c1c40d82f9001a23d4313863d28c61f1c4e5898508d61d246bd884b210a2aac03f8fd309fa20b439180c30bee089410c820d07920a9a235c3a30bea185c45285e900fe056c59b82bf28b611aa842d4570f8e272c4c28aab105a1c8247ac2f9001a16c42d98ae50952137404b80310c2a2294922884b0bf20afc1e49228847b08f453b44d183561a9211ec8f50cda19ac40c823d1a9618cc00680e12152189c31c863d006213445ee9085074a208c3688ab3281e1f1a842c66b0cda32b6006809325a92f7607095bf013e116c02983d102220202268c6331a9623d4335866d001a038485486390c7a00c43138819047a1c2c6d98351071a0e8c5ee90df210a13425eec8a5109e08cc87544d181c2437c4288d5108121a94040818900a6020c55987c7139a134451a82db143513462688bdc8f8f1f1c65694f089a3243c48c91ff09a132b63e38d992aa12f765088a3b147227646cc8bdd195942a62d885b3190a2f9e2b285f891eb08f46a586331036350416c88f514f6297450b8a8514fa5454517843306a620b465390a9115123d6ae786331a82206c17d82f905b208f46a595d10c4e18e4a318be70c2e22942f48be5166e4794212829708d60e940c488230da255cc5148ac91486283c4f881c511e955cea0787c6a3cb18cc6a595cf047a350440d82f905f6574431386392ba62f9e40d82fb05f200346a082d9047a19ec2fa874917ca03642fb8d5109523a4c2da86d10106))) (q (q (ReplayFast.packedGroup 6 0x17ae30a8b35114a185c596823b0bd54ef63be8850a75f2cb4672536f8d962d5c3634b9389ca2e4c00650d18242199c868930310360bec960d2910b61434644281210dfa199c9b79381274200bc33392c121a217ba9d0c5690aca1b1a868c615166a350486853818d9215b4365536f82421bf49b7938102421bf43338615114a350440d8d2f098a4ecc8f753818cce2d542f980d917ca1a7c34e95cd27665434365536f82421bf4960c6672582572c5aa800d23c21e2cae65363932e26fc6498cf3140d4d4e9cd949ea68323d40185207a40e4e4a47ac38d11e9446e88d89eea6034cfc1e752eb8cb61c8a93dc6df1925310e9828ac715ba2b545378a0d14822b3c6218ca32741491656e8abd15aa29bc5068491159d48a665b90eb23a9481ea508a669ccb0b6c7325205943e518456051ffab424cfa60bc2fb182d3e5e3d18ca69307260c7cb51f3844a0a9a7cbcf9715694796412885b187e36aa8dec2d104ca09bc1e751b9951a297c50c8a8916362a4a8dbc00b1d2524761798d411a9619ac070891d21bd29565278a5114b6295445a8a58a34b19a411d8fcb0e89327e407882d14fa327c510491d8a423ee448e51a18026088a250cd2f09421a728bfc825188145769d78a8aa2630b6c8ae511b93ce27ac45a89e49c4753c49038433116a29926a5d30323e63502697c6a104ea1a72621d457188533ae16d83532b71334659480df265e36740064b29805600b4ac5491d803e108a16bd3712b662ae2090c40d10ea21cc0908633081a18eca3e886d123a2ca455382d7146a4dc457285fb27022e8c88d8cd1223213741cd8df90bf20efc92c4cd18c764e042d984cf09ba020c92c842519d633445338a1f158e34bc5604ceb94ba29f45418d2f142d334677e91a4923b18cc206863b28fa21b428581210062118481e8d91260e2a9c3cc8aa90dae16c426790f10d56206c4bd82ed17be2402285c02d16f6118cac794c085af18cc206863b28fa21b409088e91a821e64285891d15623344594856926e22a9c50d85ef14c6379416b83ed1f3a08946754cd1a1e24e0251dc02d2b01142e319840d0c7651f422f838d1c461e5447a80a127790486319840d0c7651f4436930315ca30842858d4b14760484ac68030947718cc206863b28fa21b45728c211a962dc41238cd1171228ec6f290ea824330bc09083c917d1446e31d9381174616cc26e945e9a9721b431d8461207a4cbc5b88b8919a1142e319840d0c7651f4285870b229e2e8a285d30310da18ec22f8d41265e47ca206c07f10fe01fc206887b26491036285840d28fa189c03f887b1a9642a48bf4d4b80fe18cc285947d0c7a18e41c48d4b19b24d54a33866b1a45103603f887f00fe21ec2069324a21b287c5148a2723722872206c07f10fe19a440d807f0a16446c9aa83951c160bc48869337240a3f2c34b840d064a044c7b19480a21b01fc285911b2a564d5284ac2a30e8d352e1c48db28a17142c898910d1a9601fc84a862710fe45fa8c3d51514f545fe9828c4b996a312c559509580fe21fc898863315ca3084285910d00fe4c949818b7119a219ac00680e1265e17e42258539048e48dc8754cd1a606206c17681b10d3e4cdc5af4b718a8a1e4a285c07f10fe44c4992913100fe18cc617930316e2142c17d90950c7218f4668844b00613346319913126062dc42858c2f05f6425431e863900fe48dc0188241001a0f4c28e85e919a14256319909515c944c643d807ea23742a403f510d80fe21ec51590a9873e36ca84ac6251c4303647b185f89a9701fc224887b071218cc3f18d41171228ae43f932490d302641c795bb1d21096e16281d9044101fe12d947d0c4e01fc43c8a2b10d22acc554936b1afe273448c8d39949a54dc5314b7394b2553c537486980fe445c4344a2b80fe21a443c863304b651f43138383222e28ac9cb8b73260e5014879818910461b4469c94df156534e64e689cb12e62f7c92a947496e70e0c69b4a2b80fe445c175887916e64ec2434c25b28fa189c03f8d3910f221a470c935327aa02c470391bd1a9627dc515901b1afd3866386914e90d321a45594d3980fe386412d9354996f4d041ea4ae1955228043728b6e947719b45708b8884b70f7c3198cb704b6247403f839b10461c1c51d8bdd9f4e2aa251dc2ed1cb638144cd898180ce003248ec2ed103656fc1c18cd921e605ec006866b2a26451485895ae84b72acc12d83df9c9a29da12dc25b196e18ccadf83df147629ec53e89fb145e285c372930087bf299c51689f914d228543d6865b05b61b941aa81c51956575c4c08627123a0f7a51dccb700fe21e412d86332b7e28ec9828aa9146a286c555865b1eb928ee5638a6f141a1b9451d425b80fe096c43c88690c660bcc7028e5b1a7218f431c82f300622f740064d398c660bcc7028d411cb638846f28d390019096e03f88790c662dc472d8cb7075a56fc12d90950c4e42a287cc0930b6942a64128a63146a28048868a1aa12b18cc57285b10b66308488c8093012e489400685f90cea0364975425b95062af425c825aa10b1d4c5104cb7956601fc3868bc7196d3f4e6d58f9995561d4c5534ef3ab46003265bccb71de601fa7aec2db07da10cc1a98ea717be24344a5956f10853bce386914f10f221a272dc2f91eb932de53b8633196e39362e489e29c47) (ReplayFast.packedGroup 6 0x16bc65b805310460f6402a83170222221411983510102437c43483a309fa17d41128c17084a189456b8a7114522b445078abf0e963f6a312cc9f22a627345c38f03166e18925c3cc9f22a6273455589cb130a1c845538b371ce517d6a0785f4966f25cc48783092a6a2aaa2facab3193e454c4e589850e522aaa152c12101a219bc339867110320a54152802f0ade00340709499275e11c2152c5f517fe0a9436645f58bea00c4366800d16370a6c60b45f5a7be0a7c60b800c81a317d443f80d0934f00ac00682fb293117b662c803081a30a5459b80d08bbb2094665885681a317d4068887b052a04842ee86fd170e17b486880308bdb048414a85f501a221ec2ee86fd170e00c443d86fd170e1c14a9f8d4103cd1776922936f1b5e193a068c5f510f645a40908d0316361bf43c6824926e21c1498285f5052a189c5598ab10bda22fc00680e101a218e40188cb707b23f4c4dc89a71782215c31284b91db10346559864f1c1a0344a9f85dd03cd17b60048b1d006217b4948864e8bdb112c84084af0bda144464a4b1b82424ccc0908295248a52f40189433182e54da2fac2950c4e04842fa870110f2491458d82f918b200c406f814307ee0f5c6ce93d507b205dc3cc8ab3260a569c4e58bdf15623f4c42087491d912c6e09082950bea1c049228b1b166e4dfa9e3ca6f086629029bfd4bd28e600c258dc1210bea340c43c8295278e00ac06f952d001a2c6c2548965184237941238fe89637048414a85f5278e037c0a1928f10f21c0468192450c4e1b1c36594a10f3206ec2fb84fd1d7e4dfc55995a7139a272c48c8bdf146a516c7e9939314c6286c58d8aaaa8b7289c8a68a6ea78f1c0492294bd278e00340189433182d4f1e3809245001254da922c56b0ade1b1a2fac1212666221414a92450bea2cde31e86328beb048414a94a52a6e0034018864f25224f1c84085f5166e0f4c452945b166917d609094a50bd217b42fa84af1093150c424545b8a2217da5c3d06d0fae09043a385ed0a3a2e1c91445eb8bd6516c42055378c9e4a449b7552d8282050cac3551590861d6c9c95499ab320f5aa39c7d704821d1c60b8f62a8b726fc4dc89731782454c5428ad715a22cf455f543385360a7c3645245852a0484017953f0ad615bc3638705103635048a451b9848e43aa67cca89146e33e44f24185830a2af2890cecb151d3b66a198a7e94f329e4a3e957097a708ec3b987408bd72b742f58a408c4b3b6455f45eb94de10cc9224295824217ac43c82950ce619bc7c680e116aa28ec2fc8c21005e14343124a3b81c228ec5aa4295824217ac380829517a63164890802d2702078c43f8470a24304842f5870117a60be443c8295297a11348904de39bca17ca643c01f1bc52f4e09085eb0e022f4c3e593a10d8e17e426f93a697a717ac43c829502421c04a5e844d027e037c6438d032242505c2fc82fb09fa003425486c717a61e649bf8e8923714dfe38087fb0d39321e43c81210e024dfc09094bd089a51ca2f5c1210bd600bc64386710ce619bc00680e116aa17e429c945b28c33084312c625048e0454875545b8bd6321c09086730ce2003407085f90aca00bc016829510f611c49438632a75f1b3419c8822a1a3146c3ea8b96990f45a46434dfd8ad215946444cf1846e0f52643c2950bd6529440d8dfd001917ae09085eb0cde4344a3080e11477526467845eb852a4c9c2f58121275e1bf43828a3b28b60be400581211a064484a9e81b900423084643545b82424ebc37e8705147617ac17c81211a064484018953d2b8241b29d7c2950bd60484a5e844d11094486681958094770a5499381211476448414a82a5275e037c0708bff0d9e4a4431953af8242340c14a8a3b22420a942f585f90be614e46108de50a42405425493af28b5448609086fd0bd60a5489080e10796003487b8589169d448609086fd0bd60a542fc85f30a7214742c4862526ca044c890800c947717ac14a8121297a51cc98580df1a0628ec2fc84a9117d51ce06f9472a97b4dbc5ff8b9b0d9151ce68185f30bf2379429c851d0c4a003408982fb196e44822f5c12128e60a5409093330bd50a9615287e69c4320b471054abaa5a074a710c7210c1234aa2f5d4a50bd6206c6a083c90be617e430b8e21001a12a4a2d82a5275f0a843674e21a75e00322f5c00d103651d41e486170bf24ebc254930a852b04842f5870110f24cbc3198f8d188a4ccc43f8879265e04843808e21001a51d4a5084a90b7e17e43e680d90d92189414a85450a7e2022a3ac5ef0be6037c9b784a90019388699794751c423712a50c8791842048438086cb0d8e1f345ab824701be340c6f283d28bd7048499981210bd621ec319932f25812c7626f8b1ca1a33e3409040d195622a9c9b883d907f23f4c06889a68bd704843199467024218cc2f5932f1f1a43448c594ab0b1251d48b48c21001a4a4425785390c4a422c84082468bd7048431994ab0bd6519e27185b08bd718542f5866f28cd17ae30a85eb19e25282a55cb551f1a528640d82f92581527e017802d196217baa3eca1d05b628da64fc80b193d51d6668906d00614c2e36586c705461f9a944d289261551ce33794610c2a519e6788f8ca8c304845aa8f8ca8b71f9c9d254338f3a29f2a07cef5156550162198ca6a7ab1b240f0817d2a91)) (q (ReplayFast.packedGroup 6 0x166c2cf80691a96001431f864110ce179c27580311cf64cb216bc87510e6298c15f886d26e21e3416b8fdb071e208c50d86d10e2209242cd859f0bf601a483a89bf1942256400288e922ca1e640dd8aa9083a2a1a4acc63f0c82219c2f384eb00621e540ec800d068e12de40c84ae85af21d44398a63057e21b425b8a1b05ae0e34488895911d2117c179913d298202941a44959857e21d4436887314c612dc50d82d7071a4244488c63f0c82219c01881d9069a0d1c17b8e0285af0fb49b882d7122248146378b2113d2281c407836912b1244665a89bf1f5a280225bc2bf05d60e0c40d8c9b096e060400684ad12220764253905916d2554c9fb85ee922307a41519045217a380c43544b787060bac5d98d35068d0afe4368ab1057e12dc31d85b310da21cc285908f0b62133c041887517462b9488c8fdb1f1217ec868930322b62e24006881b09822d9c16c859f1b22015405b879914c632d47b58911158228e450f874d1e05244670a83ed23360c24adc8911101634b270aca1113e6507c1998e149ed728f45658f6b144543462d88c2d0b3e01549b88dd99bb2298a7b5c82719d70fb46754dd9946a286c63bc3ed20ea0b6c1a98f6a985b128ca3244b7857e12dc4368dd9155221cc25b8c2d10ea21b463b8aac8a03209c2804f0385b60d4c1f68823266e3c0a616c2bf260621b41768fdb103619aca668b89015230b216bd39305ad25e64bc927a9ea725c45ef8f53213717ec6a444b790ea12dc5314cbd806232be31f87d90a36500c2fc8675274d12de43682bf096e21d44398caf1cb632f4847d03d00622d3631f87d90a36500c2fc80e116993ede0ad810b242532f6016958c995f3f6c9b88a1b07da32f47db8ac114722ad441386e906a60b6c6574fb7a6e23f6c50d8c7719793c0e2cd859f0bf60154779cf6b20e932f61f68ac3147a2ae4565835305b61b5c4138cafaa5e32f480544b7857e21cc43a8013195e12dc81e8e5b03de3bcc5568aa9008a2a1c51a8aa714362c8c9cd86dd0ca61d6c1f689bf29ee3c0a779c2ed1b5e0e6440d921724d6359c2cd44b7955221b4439937110ea28d4779939b14360fb416d84b718ef2a1c55593d1120112de98389eb151e2ae456586d7104e4ac4a978c6f201612dc4df805d1f46235c453818d18ed3bce4398caf057e0bb41cc9459150e2a9c55591790dba448c4bd4caf857e21cca2c8caf146a2aa41d68aa714363edc5004caf857e21b4176881b195e40f472d8e05299a00c431f8ef2995f21cc4368caf202b279c2e18a8a995f4dc43289459195e1e6caba938a995f27a42e18a8c857f21d45319015057e001441183a310e621d44368fdb233232bc84f5015857e509ca874fb58dd6436a772d21f242e3b9276cc00900160bf470242bf90e621b443a8ed9156232bc53142a7846a0afc1534caf9fb62aa45568a35149a3e5450d8fb506a60e8c8ad8823154e194c3ad8b2322be26fc02a8973195e167a7ffc0690b3d3f6e866807507364ff41cd8af30492208a7e9caad0eb62a9a781cfa3031a161a4ddca87146a29347ca89e318e60f744dd89169dc7170c5184ed98c76543a71ac74d15553836522915f1429379631a87431bc718d486b87469b5f0e649cc4d67a1ae0922665c4c1253d327e3c68248982f1f5c84d4b878faa4c8a262c4e526dd06c65ce8e93036200842624b3783ba0e348398d8696374e84254936e90930484424824894f3359c4cd47298a3a465219dc7d70e8d074e090805303a619042318875259621b499980df08c61904015949905da17cc6f18c210675189633886c88beb002c01884e50fbe38d2286c50d27262cf44ba89c1120114366db89bf12e6243c59e8a791439121e27286cc854b19cc17c8031160a1f7c9ea41d380a6074c14ac63b0c65074e029812104660a540e9933305490c5e9e1815a854b048437e82951f1a0a540908053046600c40298121001a2c74436918a852b04840298233000e03845aa80310bf2146c286886d28c108ce23091d083a7074c01881210ce6014c3ee86c709c618ca0e9c05302423e3400680d1297a474401840d18fba137c363405382420a5406886710ce619bc02980df0286269a029c1d310fe014c0e9887902421c04068866f0ce619c440c8295046618e47c6803108b64a5a119c64f1c1a00342b585630ade038477186cd293230840ee82d1202a428c404405383a621fc0e9887902421c04068866f0ce619c440c82951f1a03842f5802f0f9a383465b823300a61b345ff8b1a80a716bc0298317104508ce6438de51ffd074e0e9812101a2199c3378819052a189c11986391f1a03840188cb710f60f649828ab315623f4c4dc8bc1281e215a119c1d30242034433786730ce2206414a8e0d001a0384771949910f6121c61091b883a70484068829504661ae47c681d30c6618e484791d683a7048411980d11f1a0384337867310320a542f58e0d196e0f6409080d10cce1adc382866f052a189c15284050bea10942da80831566503c5538a6303a6217c4e68a1b0c13246463545f5824203443338f8d182e089407088191f721c1433786510bea437c27e8ab3154e503c53181d3155610cc4168d2b0c121ca22fac8a51bc917ae2389498854b4c149b885ea8467048406886670cde19cc33888190ca20a5431382a50ad60034018864f01c2) (ReplayFast.packedGroup 6 0xcd4344863f0c82189401893b3210239f46f187408d131f4c33792cb133a120c27291770d8e4d2c15093a48c4b061419a82a712a61f4c337863f0c82267c2fa85a12902012c7b14335854e254c72d903d05f632bc0068b692b15061612682a710ea061419a86670dfa206c3128689098224044ce823d2766131402886cb00562e4c8a449018c7e190426246899a5e1a8490b831102f2168402582fc8c4b0a9c333881b0dfa4ccc4368d0305f600342608d2f0d421a747499217040a456c2d0902b2b4201e219ac8730d120cd40c2824d054e20843128c2d28ca00240058671103647bc1cc82fc8c4b0cd43448635054e18fc32093b30c4a524a344c873066a18d40c282a710421a2411994650e5319c406885be8d13061419a8821054e4ccc31a863f0c824ecc31290df24ce4dba312c60f0c2243643c6824926dd0cd64398335030a093415388751e16166c2cf878d242e18947ed83a300d2106c3448b85030605e413c82d5005e00ac2fa468985fa1a22189c31300de1a2640d8b8524cd18967858335049a21d44ac433590e60a9c9998185049a21d448082331e16166c2cf93710bf601543948fdb074601a40f3882115620cd4535868914c90cd67b583350f32189400647299202166c2cf80550bf621d47859371030a0d4412682a7193e0e6494f82fb265e206c2128ab10e520afc52f8a2d14ca29a44ee8a150dd23d4ca5a42bf857e28d264fd333074a340c64dc06f24cd24060c2824d1e16166c2cf805519363f6c2f488750c8218fc0c28351054e20844338e430062206416c943307a60f6448089bf121e0c2450d4c9b8b3617a490b859f10ea326c1cc929f10ce51b264dc3a50626100465b8b6889d70bb48c0840104ce0f520c2c2a71eb60614439882310da327a0c2c2a710e613ac0c286670dfa34bc34e921710da16843c9853b2901318e435813b047a17e45c4c4a91bf506164398184937700ac435813b047a17e4005867109524e924cec7dd27e5263e33884e4830b21d40c284eb049a3c2c4acd371156226ec53149118ce2206a275c2a71eb613ac0c2c24d054e21d40c28dd51812190400a944689d70a9c6338dd5104613ac39bcd030d6b26747c644eb8b3e01542cd85fb1e1621d49b8824d054e1a9c94f82fb103613ac3948ad489d72ac432886b51d5229a450a84eb13f11ad651a8df5057f286c16d83ed1de5061612682a70d4e21d47ed8c671baa208c785859b0b3e4dc400a85fb00aa0afc8ee886b0f32061435a87299ed629aa35ac3351d521a265348a1513f21954275c8271a7d0cd65b2936312e61cdc4ca8bdf20ea507a15fcfb7219d0936153891d049a19bc3e98eb11a82003428e895f10e6485c43689b5037d0936153891d057e0e3c1c1824d0cce13aa126c2bf054e093431a8689066a18fc9d986b50c1e524a35ad0d916d21f7c7aa4335985a5194338881b066a208436546898c6a0a9c48e8d410ce2436430793a8849b0e0c1c6838f0d120a9c48e81b51e16166c2cf929f0c1e3d4417b8047049a18fc320803108ca4f92126c00910ea08f40178873049a0b543c693e88d130e0c1c7845f05e63c2c2cd929f1c864cba15fc2a7123a0afc00986890cce1bf46928eb1001a1304749891112b11a2615382bf0d121ad4a088c671046018464f46b5854e0afc34482a71046167c39486b50c7e19047018cef253d0afe1538f5b057d247617a8b848a0314048ca473796ca2aac3f98d6327061cc645e8a008e530a9c4118c090b3e1ad494f82eb2aa6506a35ac2f71d62011c35c834a8d13117c6a082f30ce60d24930906b29310afe15388751fb6319c6ea882310da4dc43c682490b36167c2fd8055057e1a245378a0d159e2af452c8a270caa318a344cb6514c6280450d83670e5114066588dfd00190afe153845f1a820bcc72186b510d50a9e153863b0b620afca13845f1a8212ac92c441d94de283455e8a59144e0adc0c983db05ba2ff216bc2f31c850a9e4368ab1057e0b5c7b282a7240219a420e84eb9d62332c00642a7857e0b5c7b2886d09d621cc43a850106a20e341c18cb5036a106c153863f0c82218c4c794930bf6485c307899f103219d486c800d0b3e00c402a80470d121d247068a1b0e53457c83a8a4f228e27da153c86d057e0e0c7b2838d036a21cc65a8351054e13ac43a8ee50e6212c4a328635001238144da90f70bf21ca416c87990bf603146f9891d0e6e298a48eca1329d250d450e4737849e1c641f694ad137e26e44b9890f12420c1c8ce882b2a2e4f6ca3f8429044a058c78b922b11fa1d2447290431a860662398cee510ea21b415f84eb083621cc2cf929f1ea23ac42fc87370e621cf4435827908ca0b52280c2d7054e0afc43684eb10e6208c388891100090a9e43682bf09d621cc1c788230e22001431f864110ce218c4c7803129260764153921689d7117cacd42d7857e21b443a82d709d6320428082eb0706348c335800d00de4f2418f81af0d26416420f4501857e0b5c43684eb1c561074439887514c6286c48e838d0a022aaa48ec3ed1b66208c65a9337123a0da45b3c36713a9256685f81ab044609c43524501955a1d3465a8aa90a02280248ec59b0b3e17ec02a8f7b2b7226fc16e8ca11fb913ae15f886d10ea117c1798d4b01c24cbc600863f1c8624749668fc8883b0afc1c78823266e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119422b85f5193e11a40068015104201449ee899b155a29dc558850d25e1238e2fc88e30b61347668e8aae9b231b549af4d4f87ba49ba69fcab1146a2aac5318aa70ea64aaa69ac667239d34b65268a35084e298a68ec1851615346e5cf81ab00452bae1af8aea99f3002433886cf09524652677c6672479334637e866726dd32f63378705182d32c63768ab492270f6c4894295830a0a5264fc70519dd30b66658a4c979b0aa48f9473195562a9c3988a1a97931b843798ac2974700ac01792cb0cde52f25a6c6ef103d2d2e47185f8968b091c7ce4b2ba1be524a0efc46503be0bd41a742c5858a546a163c2c714392bbe3ad865321ce20fa573caef15ce289257bc46525492b06025800c92ef504403048e38aca12a411e47e5a98204ec43547d18d461b440c48bc9103d1c9e413872115ee4e32392c66710351896392872688b33b747df920e858f28dc1638cf8854b35b4428426f92da282a0c2c18504de0a94312426f84de11643e18b4d16890a9622c82a5284d18ee3348d2e830b11641528185284e189227dc4fb0be5142e54382a79c7a2a9a0c2c18508b209bc5b08477054e113c1fd8cd11b2e32f2153c26f08b22d8415384778c221df4a9d4185830a4d44152845904de40f400287db005606146c8845711121844a7390f728ca130c93c956a88272cac560426f830a09bc55742c191c62c4a137c459054a1894a1382c10c4a18ec308860f242e116415282ed216a11dc137844f10ee54cc6c89053079e142c3f28237277625da137c62505820bb440d863b0c1e184490b8459054a061415384130fa209bc86c8af317450b063128459054a0b04a134ae585923742160cae5030a18ec3088625242e1164152844f07f621dc6c8850b1c0216c42d992590ada128c01882c10b3e02dca914ae58c4a11641529427030a18ec308860f242e17ec22c82a5054e104c3e88b4b15ce09bc5558ae5137e227c5c9c81f0f071b84554426f8f064c0c137800d0cd613046974ae5904e35245728a64969718ec3088ab08fa3117c3e84a3b859606a4111426f81c228ec68d85f90abe2024132826f21d51f4617988e91f721f443e780df00612cae5468e3d156d2b96421883f18ca42149c941a58cda069434f463f97ca008c42882730d3d18ee152845915ca1892242c0750649120e165822304ea202222cc185273d0a96312863b054a4b2c22c8483090a18fc37d95588c7f189415284850cde391431d92cb08b2120ca32863f0c2637149b28641a39600c231fd4b92595121615286250c762cac22cc7d30cde18ec119940329890a96312863b054a199c22c87c90df636446228df32979116615286250c7611643ee87df090a18fc3088641090e2f342d946418c4a116431d8d1c8c7f199c40d85ef0be6526c6f8805126e64a44a7944858cce206c31d930305f60bb4948800d0b7213042df85110062025c32090bf0dfe2e4c3088c2c88b30a94333881b0c4a18ec0c28d91169618fc3098611090a34b444486ff08b23b84363463f9b22199c40d863b0bde17cc69f94b9027601440188d630c7d2d2e31d81851a9e18445c942a58c4a18ec15287c91b222d2c0158df30e0634d25a5c6250c76327c15287c910ee14045a5867112b1140631d802f09c626749438500969736445ff863b16961b3a64fc2a50c4a1f2431d823316f64fc2394c0dd04790a9615286250e5218ec3ee85b1169713844acc3350b651ca61528625196218eca33863b1be606140188d2d0c2234fa152c625196218ec119872912b21f7451d8f8d054a485c64f846301be2d2c9604c9f8fba327c5cc9288854b17cca3a80df0549256631d8233030a2dec6a780310c222562658c6250c7632c468e8611030a189431d8d2d1b22222422c93f09a3b1aec2d8472590161c92658c6250c7617bc2f98635172632c435d94f326b932c631d85f3296636425c9c63b0be617bc1198b5501be32c45c94b2b96561f4c965866f030a485c3088cc11a5a53ec4444b2ba5962cac2f98d1d027600c2243c6672742354434e95a1094111a6435899d08d219c4a5e446990d611a44ce82a1090d37ce0168c629a4f1ba455d4b079f1a2c1c0064be795aa1b9c55e4485830a34b443584851a6a45240188d2717ce4ad26f8c00b02f253d429d86a29ac71a541244d3f8bde00bc0158d5126e534d6016813b08ce08f42fc800b0ce212a48044d2da3a2115c4444d1d80564d72677c7df03b61b244c7c98f0d99332e51a8d5f14c532bea4b8a4c993f19c458e8030985b206c1769303030a1304018846301be222414c8c9504d61a8a5c9d1d528352da6333899f89824c0caa247298466519431a872892b317bc5aa863e920319c406846418cce4c0c34e8d2f103648348f088908c7f4e843398df08c4b06149a8457982aa347220ec57910110d065668abb0ea62b6215fc1db25650a9e0c28888849b4b342cd4185854e1a9c43a81850c7616cc2d884e309c221b4439824d066a19bc3e9895325960b6484b804f001a1094236834117fe52f4a458fb70146476437e882126ba1d2400a80c30bf6015415f8ad514de2904199841c857f0afc5358a3d06664ee215fc2bf148a28b475489f91c12285215fca3506660afa19acbcd0a4208f400f918e849b0a9c31d85b109c2138c9998335147600320c2c2a710ea09340c2866f0fa6) (q (ReplayFast.packedGroup 6 0x208438586d110f621b443c805d0b3640f47858d71109e212c6d781a92946536c40c81c70b6616d43138e11099e446439f9307272e2acca2b87f8838f01742cd8d710e0a40f4410884f29460b6440c81a929b6004c8828daf18121c2c368887b10da21e40418c5f005605040f785b10436133c1499307038e27c44f389db13d2290e713846a838f071ca2b8a4d068636023fccd7f0687273465087f8838f2b5c5388ac915a23bac8008a4280bb1c14410870b1ede41d402e82eb038e35c442794a2838f21b443d870b10421c147b7809f0142071c2d882eb0b3a01dc1a18fbf13d7528c01143438a8612f41249143001a19343ca802f1ad5071e67d84a3183e003430c8543005e1e548a1846e80bb1c147b7870b20ea027c02e85b119f6007c30c80790b39017638586351ebe1c147b79075014212c441086d110f621b443c86271c22193401785490686167430c8d711096131c86c824f10362c2424b8d4105b24e5c5598a6b00ba27944f58b7113d10176a2b93071552423ca6f89cd139e32844cc8a4d14363ae402b805d152e2ab455580c90e9e071a535ca6914ca2dc4535508fa9be27344878a4d143642161b48e968687027c0098079003e007426390d905a6002c0db821b0686206a7afc0610c223d7a7b7cf6f0b6541d68279063805a050460f85b0a09f23dc051859d0012411630c84c6a07b167c94f80470012408e2d995050b691d763ae911ca03333142468e909f4706bc0114bab83261bac3ad8fa284b3134c26a8b1483e72eac3f9913704b207cca644cdb955a2aa454b8f9b19b62aca804d18d15613ff6433929a804f0fb40134fed9926271c6c04fdd950a51ecad64fada74214820a6c47908f60aac0a64f7b9dda42527b5c1410c91193e3338c0315fe114c5cd46498c9206143274f638c8616c27a9c39d00e202d47a9419d830a06727aac19f05de103c97c4f53974e41440114f4d974e4aec0114f29a2ba2a52779c00901553b563ad8f2917ed3aa61b882e122cd38264b890e9031a27245ef86551a9231bc297830307ea252c4558ea30c1537ce03b839b242a030a68ecdd502413456176831f216e01dc13a8022987f19a43ba9561187e15b435d87e9223252fa61fc6690e7e1d04254911927ea1bfc35192c712b530866bf8c3f29852f9e1f682b7204611e25f0c3ed08663fac12e89c5121e2464451830720323fb258cc36908662c645a5c91904b905fe0bf881927021b243eb872d2441162643188650289152e2d885b50c861914027800d00621f6c6f445278fb21f4c27343658cd23f2c35181af034e091429c80228573514493e427d886643d49af41f7955e2ab45858ab103ee2d2c5c386270de628d40c2940f1bd6345c1ac836506c6286c4f18a01081e01d496c41f7955e2d2c23a8627030a173c13e8add159e2b5455e8be703ed09f65a585891a2a09f43738aa684fb2a9c5c384750c4e173ca0a81f7905a1e746478b710caa1d2c68b89cd1396273caa08973130a26643408e95172a1fc40fb82590a96149c13e82b88b132ab42c48627184234745f08ed49a3b189c5a58c211a3a0d441ac86110c4e0614785806128f212c496692fd0a861f8413a8c29143a2dc45104d1d903e54244d44c218c2206145218ad1157e30849e28365219a27c2610cb7f17c312c47854b87830a2aca5b8c6550e964bfc6474b4b830a221a4ddd387065526761ae89ec8d1306bc34f450d8fb653b2280c6e114710de63ab875911550cd64fc837913b90a563b08ffc830b061414a83351a3a04840e98501259621d44ce850d1be6465c2d98688933b347414a81850242140443a92cb10e63aa40e98335133a465c2d981851a3a0cd414a81210a023aa44398689133b19bc6f9851b1bae2f845c34689830a347414a81210a0221d40e986888a030a5468e8185024221cc75481d30a021bf43338487103617bc2fc899d2a85240681f88448a1b061409086670dfa24049c0850d173a3ac4a86499d830a34740908ea90a021bf42438667052a17bc2fc8c2116e2034ca8580228a1b06140e9812110ea2672280c1851a3a048414a85011de62d2c4dd8e09030a347414a8ef31d5221d40e9850d018a238a781cf0f2519318e25484e4937721ac233802d030a04844dd8c628a03061468e81d302420cd443a8ef30a0200c2779c1850c653aa64368d1c9c8b0d5cadc4e2ba09e418a70ac0df0479140601685009c1b199c37d86c69a73075c8154bbb9a722aa25a5c13f02762d2c5dd4e09a4be413c5dd8d7d23ae4a42701ca351a5a0cb2303c9690c0e42aa67cc7a719f137f60be81e69be74a849654df192fe32aa6e8c0cf076d34fe339899a9a4f099c123475190de2ab215ac2b50ea21fca67cc1cb225120d61ed82dd106a10a41148f4d1d092e6657f81dd19de4a545cc4cef83ba4aca64fce85050a0ec24acc67303ae4e022fac58915a61bb455c45898de6349a234ca7709722a9a19ac295030a347409081d323a21f7c14e887310da0cd4234866f17464d943a386fd0b1214ec3cb85b30be600748c744699a3a0a5419a8185024200ac3ef81d323a20a8467c802f12b10cd614a802b030a347409087df03a647441508cf9005e490401781851a3a04843ef829523a20a8401581d319f20cd4234823c8a1b34fc526446980564d6401787df23a20a84677886d10e6) (ReplayFast.packedGroup 6 0x365234bc5430b3513c634b84f0a11f30ec18b9163041a00521b1c363038a45ba2abcc1d0f6e155c358508597aa02c283ac79b24f53a3e4198e8e9ed31dd43348f68a09f39c41175001831a3a8c4a54fff86d609724bec1c510b2329c4e6881312f93a1e42c8e87202d2c6616d8b18804f10cc1a982db004d3f9e3a4921a9f9b166c2f384ae9f5f4a0cac44c35986a208a7bacf6f0b3d3d7e2cf85410b393d6617592089e37025c04985ed00193bbe2d7814126dd3bae9228f5926dd05be17582ef18be4a440b74b0f873637cc03a8b0f017e030c43d8fe6862f0e6c1758cc51d2204d418b4e99a3ee392a74bc6671cfa39068f686ca9c6f206485a91810fc20f5465b87332531389e57f84e103ba1bfc333938119de475c00682f51afa38dc6284e258a820c8c78785990c3d2f8e5f1881e9ba713042d090a30d4536062ce859f0986188a325cd010c96340c00684c106ca3c626b5c59b0b3a3dbc36188f70c7a16c2639c82f10ad2c3e6f98fdb15e6433456bc5410c4525666a38b0f1d8d0806100894d90e62aca31bc01d0c45080663383990706214c626882507360d444a689db0e0221fc31b895914c62a9c51a8a0113c62a5c2198ad7001e1bc44df89b9138a2f7c4b988f312322f044518201187a2fe43138e590c6216cc0418ea70662204c0e08c79162605341f88b5a92b3340c33882ed170a00344ac806f248e3dd231bcc6707320e0c1cd894d13b61c0443f8d6b0b9e2a9ca1f8a4d13c626fc31b891918e535ae4298c67070621fc534882507360d444a68d6b287e293451a8bdf1e3535ae4298825107239646bf89cb17be242c9db4c7394c628d44f18c73149925363808c19129933c64cd804714f125363808bc712992566176881b1f1a3f2431a90de929b21cc2fd8c4d0e0221fc43c89db14c6280451a8aa715662ac47ca8959086625342ce859b00de12c40068c592112131c37880210a7a0b4440487990f82216455589cd0caa1d4c9ca4637946a0b8c531835d1bd62b5c8d69511137e156c48c80871b7a18da626c701173f30ec1ef4ad7a87e20fc6a48749155619bc3e0906d0d9237f43a04a7187aa0f3c09d901e94d33bac71394949487389456e4a33946610cc53049db93b6069c764870121660e6c3338b9f05de3c3c3fd8a4324c63bba521cf0f24c64bca4edc7011832290c4ed84e114e218ca4edc6670e0238344ed8a6894e3290c33387012b3e1e042608a6b9812008a534c667189a3832521c6671d3127a61ee884493b71fec7d7495990460e6ca87490b8b862a1a361cf6f183e00b447b44d5838a13543d286b08c13457ca65900a86873ee48c283d0813b30f421986091399017604e86270b66020c1a194c30bf6167402a82fd17b201721a1c343137d0276412809d00aa16742fd8c2080f301e42f5c59d0b3e150426380090946394c051816f828216c203cc16f0c4e16c42d98047253e01e4251801f098d05be0258ab102de242c5e08ab310460e7c53182d3904a071e61e8a3482df208c1cf8a630096208c1a88055143605bc18482db146905be1f68ab0813b4dac6bf89cd121e2ac402ecd5b14360c241f683e31489012e43c886d10f60174411914f178e0d441c6809d02de071c30c8611109e012c40c866f0ce219cc86c859f00aa523ca4885b309c6189c32683f71ab62acc9cb9153139a243c16989d713ba3a5c4ed42d3949a286c8428a628097206c16992450c9a05042da84e1098e167c025929e85a716c42d984e1009e131c94f41c782de01748a7886d10460e3404e8013178e21ec43c859b0b3a18d47af81c709a2128c27184c7003e008403c91510096193401582d3043a1b0c40d44d18b6a16c40a0904e838f08140e384c721b2374a0e3c01f004201e400381b682df01748a7886d10460e3404e8013178e21ec43c84d10cce130c26081c70b3a05bc2d985b50ad617ac0d581a1290d17ae26086672ad61a7c75f8be50f163d7c03687250c9a003492b802b05a5071e6b8884b2b9105bea4788f7034225640eb802b2ad61f9c959409d80ba208c1c68bc7229e21ec436887902de13442608f6f013a167483188f6813b3e3c0418d71109e212c0d581a50d3e55ac0068819013a071c65b85ea838f4e5c559945713ce071a268c05d0b3635c442584d082df01748a78bc710460e340b747c7996e11c20f7c14111ed071e6c0949510b105be81e90751edd017643d886d10f21c2c410870500ba4af40b780991d3e2c0c7b7856b18123c2c7e6864d198a11b4106834c82df1b4443d886d038e35c42cd859d1ede01cc03480830046150c25e800d03de05bc55941ef9cb60a920b7d30705fa515c48d891912fe27343e386270b62133c35594f102dd071e436887b03de16d42d880830126025c31381c715661f1c4f3c9cd0687246417eca1b14c628d42198c6a838f00745969423003a2cb4720864d0ace33d40e341ef804221b4368887b099e446467d8fff0b363c2c42581ef06860bf45594343a9125124255800c85fb4c1ca2b834305fa1fe6416882f15390bf642c8a63086628d2149c2f919e107be0108cfb0b36212c88c84cf10da1b4443d8ab3038e515c0f7800b09ce15ac2d9808305fa4c1c14942fd948a29a45218a66852753ac4e6891919421aaca788a1f18d628e20f7c00d05fa12ac40d41c79db25224006405d8e0a))) (q (ReplayFast.packedGroup 6 0xf3a033c391081e1f5c5ab887d00ce1dec596877d02ae01c487e8325215e3fec17682f1001a21c4425811701721254913813b08e603ac28e833a81730b0c10982110d7a04e405c406787221f5c5ab840f02a621c403391f9064a4b6418f90af1ff6556c26682f1212e12dc5ee9291042e4044a344bdd8c664a4436394d52615019e0a987d700e22f9426680671eaa0034438839116ae2f745ff9291095e14ec7a985b497ff054c3194bdd80ce2f741c88c5318524294a0686330d8b4a4436786c517fd314e18a881a97bb49d404c863296af20643388673130230aa5aac6c927021f9a4f5c2ef27951f5e43d8e008d8b050c6ac46bd8cde00c458d8fd082a7054c0ac84d18a862d520acc3911c8e2e9c4f5415387220bbc1788153001a1b140ac84d10982150c7e18f4d00ea0c545ab44d182b2054c362839119fe1e3416784d10a8a168403a8315234113460ac81530d8a33fc3c68fc307223d34011807504eb004c51d415982a61b1417882ef001a0e4443e815919fe35ec5aa87911e9a09d403a87d70f2105661c884c10a8635ec3c88f4d04ea01d45ab415385d60e4417f87030e0a1bfc0ac854319f61af40a98d7b1e9a01d485d84d128dd054e5ee81528d7b1bfc2a184c70e061e343b489b502a61af403a80131b6905660ac8b558a8a166a0acc6ff0e060bc417582ed05de0e445d38b550f1a35ec3c8800d1e9a0b2403a80131b6a1afc25b887102b2148c9fd859a82b300b4a06815909292d5617882ef02a601dc03a8b2d0046004c6da86bf001a259c62946c582a60c541778077165a01d40378391001a2d5c3628b54988f1cb43634b578a862d5601187d78026311a362c66f182e008429d898d095e1b14009821e82a719bc3eb8c1702a6482c1c891f9289a417c3cb87c11319054e3eb839123f219bc3ba8b2d21861dec6b88c2b064a42bc68a82f1001a41fc2d084a31bc61b2c3ea820316ae054c08b813b09291f5e1c891f90fae333c7128871165a430c3bd8d711ff60c9408b8d150426125409d84728faf1bfc381839123f21f5c0ed8b5523f219bc3bd8d710d9e33ec2d04ccf8e061bfc6eb839100621f547128b2d218612346158103215e333c178800d0a3238b2712c6ff0e060e448fc8b5590aa2d543cb4dd7872247e40a98b2d1e9a21545aac5430b4514d63e0801f0ee2202429a8b5481a7034c2fb4dcf83ba1c0c65c4a93950217fc55045c58b8a2a4a2d4ca111426356c41885a911752fa65f4851b0c7217bc08487d50cde375c4af92ef165a215265cc66f1ee12fce38181e696ab19bc7184aff871a375254ac3811d2116a65e08b3f1c2616a4741480780124a7a34bc59f0b07150408a862281fb06340009071060e03f4737445986fe4e6491843f7924e26e2147ccef1c4e077457f8b9b027e0d2c2708ee6837f485c0df417b90ae0a3c42d406b81d6057408b404d880a0bb40bd800700120134035806f20f2008411bc4c70b3d081e017847080d701342c1817b10da21ec85082ed080a11648588047196e4bcc035847107ee16ca035c405214205ec348806b009a11640238007216208dc17686a707062ecc9d8831d040e2f1a026cb550d2e0bb45aa869102f6001c40d8c2f046e013496a423785da10141ea8807003a2fca035c2ed103601ac3338aa880d708dc176817b10361a4400390a1080a2a5422c90b100d60f545f988070cde2aa25f9c02104d6187c8a144598d2205ec00382ed080a41e4010801d0c3e116254ac58302f61a44436887b05da10140378cb9009611b4a89914508e20f54017804d21c508de0bd887910da21ec85082ed080a08dc5478a5f152a2a2c5f9858315121094979806f1a020c7c3378399151a12444fe4daf87060c7a11bc23717e71a5c5aac17b080a01bc65c81af14e335c42ce4697a1424bca11bc86d0d2205ec43c887b2142101484a8583084a08dc987469182f60024003886d00a6433c5aa90df1f92373c75f458382f6001c176840517e601248299078846f4bcc004800705da01bc65c831f20f20e641c1802104ea099c2758a7101b611c4017851f0e8656aa0bdc87910da21ec85082ed080a08dc8a185830d2205ec18f807b216235ec1ea8cb7199e1ccc6a0847107ee04fc2d992f282f71a442c181d3046e450c43c886d10f60bb42028399070605ec946801f003a38dc40d417b85da101413a9145036636541ea8a712122002c0bd813b003e35ec2388747005e147a348c691046e450c3c58775080a160c85090b1100e002c336916d034e20845ce469185da08dc8a190350d22206a2c1c2372286160c5f28077206a1a6c2d145838b0608dc8a188791b5e1a5c3c84dafa4c62cb25eec07716591f862cd859d0a861f822c1c23722860bb4010801d04d61e2c8488f0b21b2206a11bc86d10f6428417684051096433c2c18f031ae236bc11d8267046e0c74712800d07062084352881b0ce22f72781cf0302ee099c00690d1215619ac40d50d1801a01ec011831f20f2150441093a2a19f184402950ab803a044c83c50a185da10141cd831f00e242840e9806721220c740bb826710f621b485590cf0056091c596800d0cea008c01688790a261cfc3f48dd51eb64512867c2ed01ca32dc2388ccea1230bb42029090a1570e6c20290a110f60bb418e863318760c5c10b8014a12b21ec5315091a472) (q (ReplayFast.packedGroup 6 0x1ec0308121030a014c26580e312220032071c07b00c204840c2805309962e1203dc879030a0184090807b06361444006867301c62144029887b258e35b203dc0e31042018409086fd0e0a214443d86911dba105c288807b212e34fc40d40e390f2018409081850a760c6c38286fd0f2235ec13b882101c61f9e43d869190f201840c280531c1d0c6e18d8b891f163eb220cc4e11bf50c6e2b487e729ea00ac7c68b1a81c30444139831b0831018603089771e15018643d8a63155621e45568b870c2221ec3488879030a1fe42cd806109624b3406c8f5115a2038465d8de3009618d42f786272aaa273465093210dd22dc26f1d2e90e9652ac9b084331a8630449864cbb871e35046b3882281c318442cd92cd01b22b4406f887b02b601843488f5101c22e1c3ce87f926664bec00686270ce224f42518d410e920b0c36888210e0a005406080831bc627cc65d8a1c9bc7473404e89f48ff31fe40c28045272d2b462618be524691fe63fc886d1c2e378c567483387aa32dc12347f98ff22b444198aa49c4f07144be4e25854207b24bec7a3280925663538a1513e628a4782843312f912e637b84b912b12f861b38be097570d9c59183ed175626fa4acc75b12b12d9e9e78ac693e3446c4f849d79c4a27745b389d69c4b38941b6836913f1389650a837313e538464db93669bc720cc5514c3f946a28045558ff715592db65538aab0e962ab250bca23142e28721b2cddd10f219a43ba83110dfa0d940908b6d10da2f743ba866922323da47ab873e97bb16c42da81411c2219342b3873e96db0d943348879009a21b461f8c2f1a4616c42da82f121310d9618886fd0eea21e4617886d16da166c81e8c09009a0d925b6c6fd0cd213047b7804f001a0bd40c180a30e8a1d04015944286231dd46ee956b17ba378c4118c2f062205e456088bf00c22db26f1c6690eea1a74ab5956127ea01347b34bdd8cd21dd434e956b098212fc2529561009a2f726eec04b1baf29dc385914f1c992f6651a8a1b05b636d43dd8bd9185926f68a78879071a004c110926b052e26f48eb800c9b6b4e6c9c38a1498a70bac178929118a535be05889f69ab300c404a84531cd1205e213881695372a6c2bf8a7a9a2b51ec54247eb805a00ac3f54cff940e4cd44fe4cfb9ec23e3203fc07f0bee17cc2b385210ce2355a66dcf0714392e965558a97174a29da04dc09b00192a769258a53106e2a72545ca8b0c562a6a54ccf3f1531333e1768405206a0f540248105212132ee375874b1926265c4b9867b0e3207c43984a17967a285a629ce410d8d311e0e28ca689e313c47e542d185a22022602c07107020c7a344c78b0d112ffe2b7864897df3e8c18e4bdd8cd21d14a0e895b166a0c146dc44a18dfa1282448d229196e060c448409f83ba1c0c6c3924f027e41cc9408f8d0ce61b3404f809124ca004c24181b7043d2eb61c5929296db19a434e869f283a256c84185690e810bee3348e5b185e3a4c17d8c4e96af2da47494967a7021b2c73f93b3236d081e0168206928b0bb41ea481785c6205c72b46998e8215a43a245fd8faa37722e4c7410e8e14ec28f45538b9229da284ce65187913d61c28bf089df15042cf44bb88b640a225ac073022a1672180c39b00ea02fa128c4e3248a16c2113c3a1104505ae016802f08dd010632984b5097632842bf882f180a1e8c49788d710ae05ac4e5893b130a3cb42ed80410aa6224c47e89450a121d2caa08b95044e09420f9c16b0da6194c2fe860103e622ac7eb88ed0d065324181830083e71b4c0ca875f03e5123617082e914360134526430182d6532416d83012ace0732182c1d30c3a013450d8a770bf6074c30e848d10f221b43198a971f3615fc27786271c9a2acc5568a630746208c6d98dd50da22a9c2348aa90f46194c18289cd10b210cc7a144ef94ee074c54b857f0c3a21b47cd88790bf60f7c1d188231b6637543688aa708d22aa43298cdb139a0c164b9895111ae2eb4182859689b30f541e7813b08e112be1d18dd4891b074c43d861c8583184c09041fda1ee2db20fdc3ed240d066e702800c812721d455940878dfa07c400a86f719422d5c5598eb709b20e540438a3505d6170480c809303760d2c1a38d6f250a0c7418f81a70d32523c26e8e290b61024e37e839519b217041758aa915663adca6886b10aea133c04981a70d32551c00684af12ce16c428c864c812743cc71c9342810f2aa455986f719421c7c17f867b03e2005448c88f3038a135465586b11022204c0fd82ad0566024c4f1800f06c207f404382c10335024e43d8ab3123225445878121201229dc049805509de165a049c39525ba02fc0ab8155091a020c04980e523822c9c52641fb95522acc65081c50d62133c6558813123223cc5ee836113c62fbc0c484f503f52fbe7c98a4d197647025eec1c5123223cc0ff880d03f2003c21c818913c63e4c52644d996ae2acc75b86fd15521bdc0f88ca11232298c5ee8a3519220d6c26c8caa97bb07c45ee4b578dfa07c437b87ed10ea2d5c51a8bdd85d60e0c2e0881a96af07c46508919064e2eec68593ee93d7197474d47d78b6a3bbc2d846bd8d3e1a740d78bee82df199c3928d0102dd11ce01881e72a7d0b0e922936e82df05bc4f542178cde14ec8ed8c4684271c141c8882281d726dc42040b9889a) (ReplayFast.packedGroup 6 0x17dc28e8735117e0f549768f7e80df044c6b8861100de099c848430190320d2c0c090bc85e302641c7801519b20c5c9a440ab80ea0e6c00a8df3199a0c040998af3161e02ac80782f109863f148cf83208d1301d4a1e46178c6a26d4844873e8c2b2d2c84945a986b60b6c2d445af81320e3c17980150b5d142641785088c13105c6fb45af8692030405f91dd00e6056a2d4c1930a2d148616d81931dd102461d088230a423d6c43d80911f124ccc6d692911a0a50ec7e6908104923ebc3c6453b97f60c1a290cf8d0d6e43e228bc25d07da3732188c31100a109461288dad09c21f5a272c00b09c23a5a265c38f1d3e2c0c27184cb0286139440c886889971f8c26544e59606138c74f814310d22e6c17a82f70d89132e94885af1af9102e8ad812101220b0c5f48cbd006108860258220808f061455981211046358c2cf8051030a1c1c4428db30816132c9ab8bf1008e352a265c1211ac6166c2fd87070da201443fc8aad15522ac45558b6f0e9a34ca205c1211046358c2cd921700a2061438388851b661b445c3840b035e31f461480050c4e52ea250c2c30e210c6e5548ef715650b1e02994ce8587014c0c280512649080e6cc820318fd07ee71181fb23c90886411821f873e2212101c6271a3106de94086cc81bb36d44ec8a1106d228b2029c05300a206146ea839f040606dc44287cd0f9603720dbc2030f32014c3828dd5071a0e7c85684af00a206143fc8ab1110a1f2c9408221036e1b2c10f8e7e836f06140db8627027a0b1c16185fb04990b1e4dc8bc12b4e4c5a161c83f108620ec52191b3272506de0eb81b700ff01fc2fc93cd253d06de06f81b681bb037401842038e0a014c1108203005e076c4c791d8844337541c690ad095e1c140c280788407014c3828dd5071a0e7c1a88051215a12bc0c287f91562221410188190ce23e3406e8471044218d4263860f165508862cd859f0bf601547a883432986356c4df8919058e2aac50d87530c1103767c68673103201440c28dd5073e0e3455890ad0ff2037403f8627028633eca4c94110b3617ec6108ab284070d4436486c703ae0824101802d09ca087e9d988068407061401892e5248a4e8426f800d1aee4cbc3a490891ab64ed42cf85fb00aa530c30489b91452336c2d48a18836f00b403f8f8d1aae2c1a048c09720d1014e02984af024101861d78b2480a7024443f818500a60484030826d14d201440098203055206dc1a88ab124aa27144518a1b202e298a101c0130406018409082c304da1c141108351030a014c5348d5b00a21fe45598ab124aa3cac51a4203830a014c090806104da29a46ad8051040506de0c28053024201841368a691ab61c1402881b7043e080e0dd8ab124aa26fc48c8a351376286a0dbc0910596048403081b7040619cc3ff91d884db1c141c6891d00263e0c62d826d036d0b0e0288061030a014c3fc8aa7156249544df8aab0caa29dc543857d0822235a048c09100a2038e0c2888481230e7c68e407f801200b4394407b96420fb49a98cd680c342b4090405180c201ec452807f00a2024420a80e303520e6498f832505e249b2071c06101c601fc97942a5903205ae1778c5281c721e403080e300a2061443d807f00a60c6a071c0e300c20144048887b00fe04840c2805307060baca89891d14f21f8c858800902d608f2071c06100a2024443d807f10f204840c287f90c4e18f431c803101c60e0c0f291eb05d6247453c40e3854a2aca028c07b0c2a185c452887900c204840c280530dfa199c3c5869d034a206c02892452616128c62a4051830a01442518517261501467d6800d00a217e2048c87b00c204840c280530fce1c1404882d91ab62cdc1c681dd0ce23e346c3924f137a05ac7b58c84812321ec03f818510f201840298aa7155a2aac53b8b3d178a1eea03fc09100f62294030812101c6105403f8819289e3e3203fc07b114a038c20a8061024202446fc881b1a02425c161941300fe4a442d885e7096d0b0e37e868881c70184090818500a612bc9aa4091830a018402983a307364d5203dc07b00c20484071838f0122375400a409181c601ec0308121030a014c048881b05d60b0a048c38f030a20647c6809106920d2c9c282a128150b0e071807b071e208c071806102422474758800d103601ec161838f030a014c4248b1d26923dac2f994e527210b0e1c7812110f612bc04c8b03211e208c00a93490d6e3ac2071c07b00c204840c28053095e038c37e86670e4a30ec3fa8b9d02f206c2071c18500c2014c43d887915562ab47338a6912de2f048098ab280ff0184319407b80c2048407190ad00c2048403d887b00fe038c004909705860614030805310f20c6e7268fdc8587001c0c2805307060b0c8568cf0858706145f68bb3270a303a071c07f10f621e40308121030a014c07185ef05862bfc70742c38c4e21e4030818515661fe4152ceab22a5038e43d818500c2014c03f807b001221e409080e329ea14842b28e0f0e0a1b340ee887900c204840c280531c1e1c1436681bb17b1038e29d82a480ff21ec03d80610242061402986671d62340440d80510bee17cc03f8ebf003e128203dc061024201ec07182c300163e3437e881b02f22e72161c6fd1f1a00344b285ef05864914270864881c721e403d80e31af6214408385f681c7)))) (q (q (ReplayFast.packedGroup 6 0x2c1e03a8df31fb12b7656e8139000d2b76a7c813900111ede60e87b72049065e37f819c82cb05940cb4ad186b20b6c0954a9d8e060b3c79a8808952b10cc7ff4a7f8c6210dc42d43038ca625c45ef894b17ee0c0c4204a7987da3a323e5c66f0f9529861cf8dd4949712bc0554a478f3245fa218c431029611fa04ac38305d612bc03a8fc7002a02fc6f98ccd012a124c0ad491d85d6247464d881a814b04fc0524a439c165532518c6f71a8928be2f88f6e90171e8c36f880a94533d64a1290b313ff19acaa649e9871a30d202ec8791c32445c43f80dd00b926f67738c2e90170d9c16d8433038a2034653891b101637c24ddd147164122964528a9c8f2329643c88185136d269e84b8322931f01549be498b8f7224124bbd25d226a2d72488c7ab120b10d442c48a5830a4e5a0e7c8ef039d21a60a09282908b3c64034483b8d72206a40ecc39140105361b9814c8feb20ac6a742f189960bc230ac3530c2901ee17f807a8e4f1c64393454b830a152a3f3c85326351f9677392ae8fc7204c48247cd9dce520a3ddc6a723551de61b38be68eef04f43f24769a12e54e2250c4a1033915d641589e88a4f036c4d341958da60652286c2eb180913c63698cf889ab339445f44bb85e612ea072c2eb152903563e98c9c801b035400640db81b60032032c065001901a6034800c80930124006403380660032004c00901c9029e00480a6800f001c07240a3800e028a052c0070149119e3a6830a88370bac54a809908ca103672885b2866f2c0440f86e314110ace017802b0c9214320c3c10d1bae013a0aec8bf185d0436027870b030e017c3bb876d0cd204348a7903d2b2613047b7822110363f842a5410d809e456ca87404f80d63f2c086804f0712302434a8822809f1db400a810d0eea013c7e5855313c622140ab8cc50c6504360ae804f0eea017c8f181870eda0acc56e8a27158e29045068d1102190ace02787750eda057402f91e3030e1d240588ab305663f2c604869505f62932159d0091402310441f8f05137e246451a82db06aa2034554415d8eda3f2c027818700be03b43ba87491562478c5598a1b140232d45568a97155228d43d1843f0882057430182b316b62c4c7bb8ca309a90ace15983f31fbd057621f883f2a3a46fc4e085771f0e26647b68b5a821b0b6c1aa8c4680fb4f1c56e406b8eda1dd4442804f80fa01ac3ba805f009e061c3b6874910ea40248cc909f02ba10344df407d80d61dd402f804f030e1db43a4866900fa21d440d82d9117e125c08642f794c215fc52e410d8da240245568ab1152e3e6c50d8aa9146a28045318a77021a0d541f68c7717ce1e943d3853b00b610c40c58b1480fb19a440d818700d6013c33482f9117e3a4c251807d0c6606c672885b080fb017c3bb8669005e1f6c6f481b11d261fd4252902080d7013c31988750eea017c027861d030e3f2c3348d4110363d9420d82f7001a0cdc749882105e201f4035802b08ce028473443378d2a128c41183370b69013e0278fcb0cd2206c7b28c0905ee313a086caad1436040e500904314c5013e02f8fcb0eee19a4081881b18123dbc260804f001a152c0c191db0a4e1d1a081c6690eda1dd47e5805f030e21d40818073002a1d2408680bb01864b8c41082fb0836103408b89bf233217ec84f815d936e4384422410d8cd21dd47e5805f030e21d408180732425040e3a48a8726261ca4278815d021a040c09a813710d61cbc1e9840d21c215d2394cb7d014d13c600a85c313c602ee03980ba830f55e40c3801507363f2c03888230186043427841878eea30bc17682eb030e1db43a48875155a28d453186c514022ac415b8e9914991b166fa89dd13f20d845164575937e03aa206c9191775066e680819a837f18ac518843314bd061e6858fcb0eee06fc03b8187072a2e9c192869b181106fe3ba805f23c61db43a4857505d61ca453486c50e1654640df900908191b16abc86c510451ca63bb8ba7072a54ac27883de8aeb1dd402f876d0e9219a492886c50aea208a362d1e306a20e541c18a692a3206fc20686c50e5217fc54f89ff0dbe1da2394c8a90e511da654f89ff149629843d18fec8d8b4b7c53d440d907e31044df89c51db624644518d3d0f46294451c896b140906fe5638b73194a2d9a02fcfcb030a017c36281bf081a0b0493141bf8d8a017c0df83951eb506fe0c281878eea1db4442417fa386293202fc691030a2934058877900be485c3dd86910eee1dd43348769037e05fc0d081d7030e1cd4a4941bf8ef21a4402f81bf242e3f2c036c00d00da16723e5ceb11eca003202fc7cb155e1d243ba86910f9a017c3dd421f843e375202fca4d14362ac44f18a7700be457c1a88f5a8f9b061434893550f961db4557840b0c651f2e0c287750eda20723ddc1850eea1db440e876d155a3f2c3dd956d0f991eee0c287750eda1a443c887791f961d243e69217037e524c2ce8ee5223201b431387cb001a2acc64094ef139a272c48c8bdf149a1eec3ebd471277d1eee3dd95028f9b048455747cba5c235ac7b294908f771e8c3dd89cb17be32ba3ddc8570c4e262a156cec5055a367a06bc0d700191e46abe8e0714b11ca65238a7f150a34545178a7b2afa0b8c7cb41bf8a3a13040df46918d8a1a440e946c5830a1dd43b688808d233f2c06c8779242e) (q (ReplayFast.packedGroup 6 0x24c65ef83e30b223a3454b812110bb19bc620436997be37b416e8923085a3cec7f58533184a03d44868369115e2ec463d88e702c63eac0cc436985220d441b383691a6e280a1b4c29106a256a2148cbdf1fd6248c2168c2501ea37b42998c7b05ba3cec486882b07c60a4401b88af1156229c47388ff118a233c5568b2310ba35341b48063238e164c067802502e2252a42ec16303323fac07a842d05fe0eb40f894fd26523a1478b8931004a1eac5e080cf0ba62172148c309061a0d9c0b18aad115e2c8c1484cbb8baa252a652ce3b098d1a9602a830d031250a435286692821059e33e8166893b126c24e4ca38c0a2f8a64ed2171c864b5c7dc42758e1a3f6c13a432183520bac1908c9b9c0a5532514c38d13b628a40904c8987ba2f8a642d3a707a931de97d8ebf0bed1e864b286490bdd1e4e34e8d2f0f250abe19191408523239c0cc42299366228c44f82af207210a43d08229052109ee40c82d904f5034e08a811101a614749be4c75a96231d41a44c3f80d2167a607c00b0cee207254cc1a10356008c06b921e95174e9c2fb940916e906fe42b81bf10b128ce95387b9086a4372518cf2915322a2c31588b5154506fe0df8a3293bb35c420382f3047638146a083d50cee01242cf493d8b3a166c0398b2d1279276603a8c0e9377199c2728dac846f16c42da8141046d259e034859c903b1d043a285690a3d13e64dd87f688634c541e7433d987e2aa2119c02f0056192411941d783ae2a1ca07886d15622ab4555874d1dfa13dc40e843103ae298ca6c87f90c66208c25780ab06a2280450d86f718aa0cf44df89c10cce259c47989990376325c27c8a3093ab2a1c51a8a9714360d5c4f1481d88623c440eb950e8c8b553418f433da81e2a1c0c2879e83af13dc0eb8c7686531b1c27185b310d604fca5e41d783ae32241ef41d79936503c1a88efd08621e6420c81d71032199c339820500aa0124a47954d0b66219c1a18a4d15624dc48af8a1a840b16745be859e83af10c4a078c891dfa1e6420c86c70d92075c2d986451ca2206ca5781db212e0e920ebcefd08621e6420c8dad149a1b240dd8c9b155a0d44041833d040a523c0eb8a63140228d415b842705c60ca448c89351c962ac2102d40f1dfa10c43cc84191b5a29343648c9b030a32245558aad0b3a167c2fd85410c46131cad0869f0312081440e89ef13ba27644ea874d190920765318ab10e9a15d44df88f3103932266448c9b90da503a644ca6315620e6c1d187991dfa132c55583510862106455687f90e9a28d450d8a0117560adc5538e990cce36b45264c8592d640fc2ba4c778862208a62ad329155523c64788c96907719c4339954c8a431614290479f952e28045558aa7146a286c2c2874b0a43195429043578b0a0d5c16d90d48863503c43684311dea2e1a218c43109ef21d4a07443195563bf437e87050ff22ab42188ab114022a9c5318bab143510c677e86fd26e21c1400a87f90f3e1e845588a01154e298c32a843113c62c1c80484691f6910c63828a01056e1bf45538655152e1b4462a86050c0631dc5c48c6f149a0fbc1768b5b162610c449a84f7126d10c60a5870514020dcc218847f146a109441d912698ef19544df89c109ef25cc4cc84f70cfd315632a8fb51a9227044cc84f789ee3512583c39b160d314e81e859b1812062463e935b0c451a2e4ff868b0b3d247648e95128f9b17c4a8387cc94cf0bcc7028c529473299c51c94f10b51314e6a08f6503fa4e9c25d85f71f9e00c49c28d2889cb1bf42724c4f946a2acca078b24988f1bf473c4849816205ae337881b212e05ac28e84e1109212da620c7c10e812fae4918bdf07ba2fac2ea83b696eb2dd465b85f30bee159c0184b7581be2dd2614c82d0f3a3a52155c367055610d43da8e86984329fc45990071e8930767a88342981f1a6c0d78f7f0b3e0c7c26090968d370c8434d8324980b018c00095628f5320bc3d4862f1a2d2fee705819a97d33a4c350869d02ea1fec6844bd9917e1c924d3c2eb1b5d1a6e40c8dd3212d105e20b83239ae21054191441797b22f9403b84170b421a6c26089a697b32f642cd49ff8cda27fa5ecc4c31db90c8e30d8d7117ca06bc5ec83231032425c5f3c4c10d452f666b881af0c362f942cc86a31b8e27fa3c4c0210f1245ca199ca1f13e6214c51186df066508de47b9525046d2f160828adc94230b6c41284331e562c824acc26b07a50cce50a8a1f14220ccc4ac4bb3942a287c4f98a110666389a5cec60511552e6e3d3956497131d6c87f44c58e9a41d20f0c967171200bc01581e1098a33442518e9297133a2c4b34b858e0a300a507c66f1a81271e64989bb938e421a378c97117be19fc964883e8b5f1bc44dd455d871e21fc633882310e61c3400a8b071436298c1c788230da21fe47cc8b21137e32842d78ab7156a2afc99e855d18fd16be3fc8b21137e32841c788230da226ec5028d6f141e16bc67f4b7d8a8243625b9c3811f891b0e872884283df16742cd86c31ede07bc2d840bf9d3e0e3c04c8015018202fc09b8f1296df0e3c1c1903c80f31c3488b8e1900f12d9e3028dbe96bb4e9c9be4b4b81be2c9a1a2cc890be20d1433886ce8d9b1c0c0ee86cc967b004c9674b378dc232c2595c873016117b627180a10bda17c258ec4e109c63c6a58dd28501c9) (ReplayFast.packedGroup 6 0x535c505822b006e2b148ba8709111a0a3c33384971cfd02ce056832706d20a4456d8bdf10560f8c42191550a66243416e830d01fe018c5ad891f0166353204dc71d18f5018e48682dd07c60c345ef882b1086165448682dd07c60c34415892317be455412b83b7006e031479d81250076015c42180ff0e92059c02a8d4d1072026c1b7835906e2252c50080630ca2230446780cf0b9e28d480487090d3e1a740d084c11dce4df42e689e28137243416e83e3061a20ac4918bdf22aa095c1db80371e76210c07f8d4d06d20a4456d8a81087210b404d80631186247c059cfab06f5026e0b38bdf22aa1d2402b82910eb22b3433482dd12463cec1b48adb085a29b421c8a3f087624341f1830d1056095c1db8037018a049401d80551a9a0d44056836d0026282c5d887091b9e068434e825b158a13044a5865f0cba3b9c58a937d0a92026c018403b921a0b741f1830d17be20ac42180ff0bf6455402a8d4d0522248c2c9803b02e2095c79d83b7024a175406788d3118a02ca0b8c03b0b2603fc2fd853300aa226446380b380c60dc478f4057921a0b741f1830d17be20ac42180ff1a9a015c2c9803b02e202cc031417197be20ac1f1884322aa14cc1b4892305ba230446388cf1132264c12b8f3b157e0edc21e85d5019d015e48682dd07c60c345ef882b108603fc8aa85331a9a0a444a5817106e2015c55d8fe526f505c641582dd12962f7c8aa8f990e3224341f1830d108603fc29981671a9a016c1b4829112460bfc3038abb157e006c1b7945304ae3cec5008dcf076e2ad401b865f0cba225444b88d5118e23fc0b888e79d1a018a303cbdf10560f8c42180ff22aa14cc49182dd132624a444c88af11aa231c47f8c05045e17fc4984167955a016e491890d17be20ac1f182dd22aa210c6db893f0a66016c2c886070c0a059c6a6830d113222bc46388ff016630120b3c60712462f7c1f183691b6e20ac49f884322aa14cc30288af11fe33642ea88e705ba252c8be81668c0f0da417f917b0c0e2a945ef91550eb620ac1f18843127e36dc4918ce48d4b19a4a144607875a0bfc5ef829106d245543a4875b10560f8c42185fb00b6164448682dd15422aec9a781970d4a3c7a02dcbdf05222a141b48a810c0e23e4467882b221e2b6c54983e310864554491890d05ba3eac564830d0b26016c498894b02e20eca542ca9317be0da48aa875b105624fc1f18db71086248c5528cd7150a3eac672cac901ea51fc66c8163204e23f2564cbdf22aa1d6c41583e3108614cc49f8db712460b7444c88af137a235447388ff1296066466c80431591335e5528bdf22aa1d6c41583e3108614cc49f8db71246243416e910f0c0e22bc46788f911ce3364498830906de06640008ac982c65102498cbdf1056443c1f1884322aa248c16e859300b6252c067812512612a965ef882b07c60da441c87ed108617ec8aa85330e9224fc6db8923121a0b7417f83ad1a9a0c341a8836f06e203fc5008899115e22ac46a88c711fe30142c9805b129624c4212817127c22a949e28b811dce361c82a8ac882e310ec21e81711ba124c663d8c25126205c2549cbdf10560f8c148836910864554299893f1b6e248c48682dd0b9e3a343028a93150a226445788ab118e23fc7d58b991a9a0c341b88c0497332f7c41583e3108618148aa853312460b745cc8cd699b73c5c63d4cd990560f8c16e83b328fe0a1c78b4cd7937a252a668c6690f861d025f5d03315892ec638482cf070a088a5ccc5d51d46058ca3f436997be20ac1f1884306d22a9c8aa85330e92243416e8c410c0a2e645d8818904c222ac6688aad00363b2443b8aa914c640cc5f5822b1d4533461f18bdf188220ac42191550a6618144868b991762098445588c5115e23fc16e83091072061480485910522248c6db8f1d18092e661f18bdf188220ac4218605030a0a445578369154e20e480485fb22aa14cc49182dd06a20dbc1ac836b06e2280451a8a6313c62e6422a88771e462aa45568a8713d636dc3b18585115e252c47f865f209d31060c28a9686d3061454b836905222f7c41583e322aa210c4c98533155e18144558c41199b21dc5314c41921a20ac1f182dd06d62c44636900086d32f7c620429185220da45ef915510e63f4a4dec26124fe059a148c29115650da66668707155a0da45ef882b07c60a4455988430bf620e40c290091e3236dc4de8aaa999b0a44559890d17be0f8c411887306a22ab48aa8bb11b6e1d240c48ef115550da64868bdf10560f8c41c82dd06d2208c1a8915510862ec418487490bf6062402a869f0cce1674090900886d30da4148890d17be0f8c16e870b170e3334184919b14c53336415884310723cc4804436981260a461488369197721fc531436997be0da4620d4a7155924c601280ce86d32f7c41583e3108617ec8aa874906d2243416e8aa7155a36dc0018aab0e1619a434f81891e4d0da65ef83e3075a0da4090893118822a9c43f8667155a36dc8aa8aab0e92311ca179428988324c45ef94a714f721fc55649318522298a1b4cbdf10560f8c41c900910850a464918bdf10560b746f6842d1fd61d2463d8c25044a0a441b4867b1f3224c442e8c4114f604843298cbb14e931061b4890d12da214c17f83ad1ade2f7c16e8feb0bf60a4448683e30e1a208c2ce83511b45))) (q (q (ReplayFast.packedGroup 6 0x4a3ca4c8819083a272c5ef824d260a17ec0d28ab0883b06145599305171616048a995a7058e079c3808bd08803037c0ce807f032e034c01685f30bf217ec6a884ad1a822ac47cc859f00aa37621d3d46311c506be0c2807f110506760698b290a3a19d44b292170476512413b8fe882ab1174a4c407f81a6002c06f844d169606bc0ce83a702aa01fa1d3c44d1696037c0ce85f30c1e325490f8265035e00b42fc8d5107f6034c0058145092a01fc135c0b70b3d06760d780d30016037c0ce824d98ee166a0cec63d01a6002c0d7928f026e113406f802b293220640cb8611242e183c1fd8c9504d6099424a819d22920e7c2bc8dee833b04dc0c2863d005606749a890ed10fe2d520cec02d030a1fac51581851102067420e41af889a034c06f851d12ca479c90b823b192906967cc883e81a7037c06985f30c22487c0c288bf1f7211340d2823b08ee100422e813f0bf62acc72d937d00aa2ac44128a3514c633ac50d40d3834a22fc0a181411c86034c4b241a5917e00b470a81431c86037c1264197835e06940cb863a81a7037c1e88fb90a2a36740698022832f065c3488b4f170208ec90b4197898219ac00581af034a037c015949905da065c1d4921e832f34bc0cb83a68753002c0159217048e25942d08fe90a222cd40889237084506be06f802b260606bc90b921f12ca050c1d485a10c76144428e8023048e04447f4463ba606057429343a98982057496641af81be06bc26088bf02ba505c7dc41afa606037c0d78fb910320bb4697870b074f0a64351827712b106be0c28ab301be00b4212814308ba113423685f3075217ec30886fd0e0e1c2c5e194310ff238549868c4325ee19ac4e689b91a06328450d8feb263106960d7859f01be050c90f813f1ac6505c2608691117e06949be41af81be117422681430be6487c0d78599075218ec0cb8015074e477231dc0df0be6184c8b0913302ba01fa1d4c02d1a5e18ec3358e14835f183c27581af216e0ea42cc89ff032e1a823ebc66b0cda32123acc34b069206ec3eb42cd859a42d411d93a712891d5e3ac8757114d222e72f8a0b2a0228fa434c23900452186406888a8faf10943eb46f58dea2ad23ebc861225118ae794862b14622a7a198c08906c20cc23cdc9cd1942170c71e89e48d7b1c1c3c786bc8f231b94618471d943a28dca3e8a6514062f8455e46f5943e281451c8ac6868f1bb437c8a02814b0d2c05283468cbb1d1c2b385c88b27164c3c846078926030a2eac155012e02f22e5c3d30ab72b742da43b993020956a2f80bc807f248c1718b251c2610e47418ff10256156c4658029007e00f447f894b1b060ee412a8f0c8b57103c7a38db923e909a62d5824304d11656336866b187d0b9e17282e6867b0cf450d4593936e20dc55144d994c62ab45008c91192d11de015802d0862136221eca4d065227344e5891905221f5a1aec66f0d8e4c8c63189a486532c9451a4221895e21b455889e30e0a1f4c3378b85197a0ca4771887514c6278c38287d30cde1b240dd8cbd06520d745438089215a206c50d8221227229341b48916865319bc3e98e51065110ee72892b8844319bc022870505b20bb445f8a1b04422acc43a87d314c61b1c20c886d06a6128c2548a87156203541f68749201601542cf8e88844322fc382885308762a1c25784190f8208841ef443b94c2298c21d8a631bd60c9c61e89cd123210f425794d2887b42b417e443b8cde169442986271cb2074c40d84af16c20bb417989e308ee286c51a8b1915610f8636d879b17790ede3398c3e86f727fc35043718ad64a121b7c6751a050db6179922e861b1b8c40f428f85d645c212bc01510f62c1a115ce9f198a04dc7db41a18cde138436785b110d216d20b8c02506de48fa0b3d54d0b39049684b8158819f033c3028603115d033e421883f07e21d9445740b392de26e4340884103120f6498f409b874601d47e290cd1fb6167c25a8ad680c7313444240578a3a22fa021c8390cce2da462386f50d421d24982818900f500eea1c84a90ff6128c671402586d22acc00dc05700c6248c4868bdf10560f8c16e88430bf6006c88780f507c20ecc1a88425280229dc7918ae880372f7c8aa882b07c6210c299801b04c2248c16e889911aa000c0f889bd129600ec012800102c60ec41db843d019d009600d8bdf22aa098441583e3108614cc45788ff1156239444c88d512460b740cc8c6f045e010c0678025024a336a031c00303e2018c01d8a9680c7173c02b809b00c6172c4f1406380c6277a04dc59100ae173c4f1806397be455441583e3108614cc00d8261121a0b741b88dbb0c15015e1488aae8077006c5ef915504c220ac1f188430a662e645ce401b921a0b741f1830d1a9a016c4918bdf10564554421853301fe015c33d803b00c6226400d88d5118e026c1b8894b0e3a0ec41db8125006e239c067409b80b62f7c41583e310864554299890d05ba0c3402b867b01fe018c00d803b06d20a444918adb016628fc4a58439013502ce16e82910076016c5ef882b07c6210c8aa8533121a0c3402b867b01fe018c00d8beb0d4e059c6a6835102e229b405989ed06da282c8ba8b3c82e30da41488adb00b62f7c41583e310864554299890d05ba0c3402b867b01fe018c00d88a70076059c6a68351124610b41b38c7b184a) (ReplayFast.packedGroup 6 0x20e44428a01016208045548d61122e2f7c491842d0c4e1fd201dc1851566010c5268839110a00ec0ce8aab01520614abb80b0833b00ec5008a63030a2acc0218a4d085a0674554865b0f5a41744e68ca10f222a1a0cec03b030a2acc0218a4d10722214054d125218d00ee53181851566010c526842d1072221438680a90242373c0ee8053033a476401d86ca81530e3441c8185110a1c345318ab30086293421683dd0c4e453c009825b01523d940d788190cd219d4a328223143628ec82c954d083e41e2111c70d229e004c52681851566209417f8291217e272c3b982cb10b2088c3cc907f09063cd43a141af9eca29340c28ab30c4e206ca1c82eb179e147450d80c51c5a1e6475c40a98e1a453c009818515662aac0ce81af155241744e58bdf004a31bc05441af871a1c340d78c5a833b2aac0ce8aa90cce014a0cec70d030a2acc31387ad20ba272c0128b8f0153286c5148aa680870614559882510722214531862703a601fc1668aab00860bcc6a080a90ffa4a04788823d033a32341c6934103020d242b484250bf217bc97b93a70bf626e43358d49154d06763138a63107206144428ab3104a074c16680a900861ff4788823d00fe4a046a0819d060108f60e9807f20d6474c2fc8569047902a60e980431a82298c41c8185110a2acc41282cd00fe02a41df88211002092438087070b3e0c042ae923a877f20e40c2888514c62acc41281d3059a010c0548823033b0e0c50d8a0115560614559882512f216ba054c1d31a820bcc555807f030a2acc313870d071a453c9a08013015241ac646924f0692060421283bf07964e9c97b87d7293e26e484d8aa6815317e490f855f0905010e5318839030a2214559882503a60b3451a80a915521c041008a1b05b606748a7804300a5067650d8839110a1c045598a63140213545b4819c89ab10cc2d48aa6815306145598a63146a10cc41c8885104a074c1668aab00fe189c3d6905d13962e3c55387072606135448f82ed1a0602a433589ff16b9135651a8a631436225480d882307462802166c07f0c4e2d849128e5b00421dcc11d8ed703fa13543a182cd274e17ec28d8a1b1f7231940188425137e12ec48c8a3518d633ac041898e94cb19ac9d3934692f306145598a010c4e2a1c0588a4d05e6206c98186670cd62aa40fb93a709ae487c924846a8b5f2a9c7cc85ae912b273448c841c839f225c0e7481d90a639643138edf1056347c1d945b789aa30ba2d5cd8b0ae9139e5548aad140225e49f7426790f6139c133884b1c024af42d5426789ce103c43d88511ae216dc1338e01090b0e4c24245b789ce103c4288d7110e221f42db8819212e1d043a28bc3094a15a401894e1062a167a285c50b155116de273840f10f64de2037c40f10e221ec43e82ed00ae16dc97e8d710476370c667848900de30aa2dbc2ed0eea2cb43bd8e4700ee05642449035228a365202bc6111e8e03647de805716e9139e43d887d1c0208d49a842c99cd6397452d4239a3b6139c2b6873e846b21c402c8895047235c430c8611109e08d411d9449103a476c28c88e70b6108e602c887110f64bf411ad355112a08d4428859b0b3a2f2c25e853700d233b43a24235873a225453288711ae2186411c884f059208d42cc806915022a14018864d26ca52fc82891db016a16da542c57908a63b62540c4dd1b1d08d61ce859f0baa08d42518b031db108d6a2f881d046a00c471785b2912b19a433a867700d2225461f4a658c2255b4a498f470a2a2f2a033c40f00ce214251cd12d103d0a4e30d8c3f01d318646b88611166a03a414942398c3235c43088239181d28de5bf8aac827304c409c80c094633f3c32442698cee09a2156c7ab055928ae3ad82b720810416176831f063a45144a28477216204140038009130128162cd859d1ede185c4da8dfe940747a442c49bd9b4e36a21bec4a91379084e1ca870b229e004c1be82132af52796334870b044204344cf869c93bf0fb44218c55164217ec33487490b36167478c881b098620740c18ac0817f564c05f49c7a036185442c81bb0f3234d24dec4dd2a5126de25b88be91db00bc015864885eb22dc47681cc814b0bd405249a187ae0a6ca4c496591c6564c4ac866b0982348c81e49599dce17c485e4931a0c63dba494c91f00d219ac5af491f87362762478c015160d104e3a5841291cf3fa432648e391c613045b748e396de320451748d580ea35c44278786918f1e8c4e348c38cd6173418042d1805e1f3c1684637804218da352c05f0d49225686c86190b391ffe0cf936c8fd70bac5b94787872e4aea37bc6b7257e206a0b7cb0f02dd1b963ea87468d23012c348882280b3212c02c8b2c8d4300bc40d914927011a6e3628aad1996278c5318a01001e23c2348c87b07491136a2a92b6883b278c5438a3501120bf2200c4010dd62682200ca090db22b0a1f9c4e11cf50ea603a8397035a1a6a126ca010dee2ab20fbc6e5155106be3ff8b84833b199c5f4411780e6045a0cbc14118bd063e3cc8cef28ad055617981550061050e0c783f31ae5034e080860a80ff00ac06f80d30016067403f82ed2932050c2fc84ad103501fe0ce80d30016037c03f88390c2201444b285f318ee144494781f707522cd43c3885080ff067403f80d30016065c06f802b030a06bc20086270286)) (q (ReplayFast.packedGroup 6 0x9d2027c03b150e2a5c4148e5910e62ab400b89bf14c6010c5008c651436013c314862d126a20fc421876307e2067444c88a7146a2374459835b2b2e170c0a74089849a3b42027ca9710522eda00bc03b1cb221cc556804314022a5c4148a630c4e246404480a9150e18b40d78aa901de2e6c3cc886b084a013c3bc8a1b002e0f741f783f1033a29345ad8a352406149419885bd13c5005e01d8e5910e62ab4531804314022a5c41480890c4e03bc3cc886b084a013c3bc8a1b015206bc54386290c5a2aa43d388b311b22e6c00b81c300320a14499814d04b50a16414889c8387005c15b8b5b03861d844804017856e005c3b189010385013e01d8e59011202a433480430c4e06bc02780ef0f321d04112886b084a2a5c54386290c5a21cc5568aa90f4e22cc46c8b9b14c6280415b88290ba6180c3028b5b07de070c4998bdf124624fc1da82751435070e23c847d06e6053a077ca870c4e00ec72c8043011202a40d78aa9152e18a43168ca114c628044398aad056e20a407786030c0a093426b86b1038622cc45383ef0ec636320d7c6690dfa1f4c9658ba31cfa34246e591db0e7e257c3a38ddb23be23a40f340ef807639644398043049a03bc0548a63008628040d7837304b7278c48f8632835f03bc01d8a97150e022405486691cb2328448c8a63008628044398aad056e20a40d7825b07ba09d66818a4c84b74ffc23c41af952e18a431686691cb22804313842525962aa40d782539a4628d2077c03b152e2a1c314862d01121c64650891914c6010c5008e5910e62ab415b882910a6189c50d83ed06ce1de46328425138226e44e292cb133224844518aa924f6120436f824b0ec61d8438f81af01de070c2d386b081df22dc45988ad0052224c453892b11fe0b84077822f088d06be655842f0fc622da0b2cd0b149902a6543803b1cb202243138043140221cc5568aa70eb6298c54b882902ca20fc4e089991b0a1e644358425056e153c4e288a31372248438c862d035e02a400b83f101f211f41ad80ef146a23a452683b507660a248d8823d91f62c4a0d7c043140200ec72c8873155a2a9c3ad8a63152e20a40b2883f1382266437585771a8902a6744803b152e39643138043140221cc5568aa70eb6298c4148165107e27044cc8d850f3221ac2128bab143624640548a2b06e6005458389e282cb010c500803b152e20a472c8873155a298c5538bab14362464313918d150e180c30281650f3221ac21280a914560d441ad8373146a278c04a8f7c815300ec54b86290c5a010c5008e5914c60f641ee83ef033a29344538a3505da22cc7e3828d0151059601d8a97150e18a431686050c0646340218a01105239644398aad14c62eac50d86eb0eb60adc860830b07b20fbc0ce8a4d114e28d417688b31f8e070421780a98662278a044c03b1cb221cc556804314022a5c4148a6303ae2aac3a68089154e361432a899517be2614889883e81132aac01d8e5910e6075c48c804314022a5c4148a630e9a02a48c68a870ba2180c3028089143609348214089807639644398043123e278c12680431402298c1b9803b152e18a43168aab0e9a0adc72c887303ae20a46498d8d132a0fbc0ce8985114e28d439088b30112204c7c240a99556298c0218a01056e00ec72c887303ae33cc4e0899929fe010c01d8e5910e60932021c0a9154e06bc01d8e5910e62a5c5438aad0c5218b40548aa71052298c0218925137e315453c893f18ca29dc2e986030c0a27944538a4d116610a4612404394c60fb40218aa9150e00ec54b858501522a9c3858829121e08f451a82db197e235c0c4865b02ca2aaa11ec0a92b262a9a111c10715b906beabc8a1a82cb19a40c3869e8153010c55481f100762a5c4148e5910e6298c32980a9155a286c3ad86d316460fb44df89c129ee25cc4cc8bf721f606345438ca10b0a18b42c388d705ea0b847e086ae8153010c554803b152e20a472c887314c602a40c48165146a067476a8aac833b0f641ee89a7149a117c6008bc517d90596054818900862aa401d8a97105239644398a63150e16143168629155a1d6c5fb816512de25d41f783f1175e2704278883f1166180c45340a98732010c554803b152e20a472c887314c6189c54385850c5a18a455680a9146a05941ec83dd063a0bb452641658eb6194c42094f7137e22dc4b988d705ce12cc6a140a98da61d6c17f865303e20bac63e936d01660f6408888bb108253dc4df89c1116e25cc4cc88e517ee059441c824f22163b0420f4043a15a00ec72c8aff146a0884555887303ae1c1435381f1152e20a45318aad14361d341f68c55137e2704487891913120d4c8b5911105b6010c74a87210c4a0a14330866304a60cbc0cc80351d59010e0c48aab0076396443981d7152e298c41c85030ba2141442386510caa198c5538c490d3e56842a18023049e0664470888d006a3e9201dca63107206144428ab30086293401d8a3501521c340ce820114360a4448b89cb229a0ca40dd879919724acc1638aaa833b20e40c2888501521c3401d8043149a2acc8a7819d14360a4448b841c833b02a441c8185110a1c34090914f0076010c5268a630c4e0e6413a8013242e20140ce8e0b21ee487ca3294a926e506760c28ab315563e6416391b48153010c526803b146a0b8c0c28a631566) (ReplayFast.packedGroup 6 0xa2455685bb2b222acc726839b1c3230ec1788a010ffa3e9c51a8c9108660d6c40b8a4d020a0f6420182690d86051c081406380c6061454b82892b21018e2c8883900c501ae53187ed1f2a20e450d806b154e2c8c4df897304422212035c7ed107201ac14680e381c62a5a035ca6314360fb43f68f950b2204845548a970afe05947268a79156626fc48789190c6602fc8ad8a35067a466c0358a0105b620343348a1b017e206c69688bf04f64fd425194bf03610a360b28ab314c60a2450d8a79137e25cc1108e4d0bfe3e54333915b14021de42dd80bf09ca36b469642218fda3e542c88aa71cce2eac6908a0104422aa2144ce4d14c617fc2bf8f950b220e6c1448aa708d21ba43ad90db0c6620fc3298823137e2714554870512e6254445184cb140200543438597146a0adc0c4805506b6392c1928fd908062932144ce4d0bfe1644abc8a010c660e6c7ca8c3b010e26fc421943f07b24e2468141659072214c3f688851c9a0a240b289bf0b220a34113870b1402021c319428d851205944df895112e60e5442985ff0afe1fb42c88839264a2a9c23486e90eb6165c3438055215a062400a860706490a2642985ff0fda20e450d8e4d05124c9455384b9095e2802144ce4d10a615fc2e787ed1f2a1644113870b0dfa18cc0588a4d20920cf4334818702ba0df45ee41658bfe3e5441f875b154e33cc55586690e9255fc3b18843052a164450083951f2a18cc4118f5b1d6e021c55489cd1eee21640b283e71ce90a16846847884eb288450b8c111a55096e57888bb0bae30a20f1c0db07a1070e53f817b162507063d581c1194d06be1798a6700fe38141609217244a3d946e2823b274e1d0c25d851b0061028e2d885b50282028a0cece9f1606189c267942110ad053628f874282670a6c6fe410386de0ee2077c17503d1035e22f8c148147028ca928768815306143a4937101521f643ed80311ca224c42d8859b207a446487886371c16340c12240a9a6e21d240c28a050152150429c903d0b3e1cfc70586752a9902a66a990d90c2d022604482050cea19dc03440898112185c4988b46811306146a9859b004214e442a873f297e1f6472891890061014e08189f306162852027c00b09be4b0a01dc8ed10d5006e1779100800b005c002804f00a6396409086fd003654ac50d401b800a014c72c81d3149a013c09086fd008600ec41c848715662ab455580170c4e006c4e58ebb146a0e2404481dd0c9e2922044c0531566001472c81d327ad013e01d8017009e024a01dc87f002d001600b887f0076005c31380531cb22acc027839510461bf40028ba10d1a340a027c043009d014e43a80168077005c01d88751cb100ee00b803b073e010c43f82c30e16456c0098ae5242e075c0c28ab3143620e431390bf243e13042618b53004610f464080d6807706145598043002e02c4526805300be2a9c43f803a80bf4ccc33386fd16ad014e5008a1b030a02c45268053146a0d5416d801700862acc55587f90c4e2aa43d681c5194e109402f8aa72606018440d88bf098202241d0880681130614559862700862aac50080b1149a2aa43d68053146a071402f8047154d018640c8a6480bf196c5c786d91f75014e0c28ab3002e189c1c484491a820bcc1b6818100a607a414d83d7079e4e9c1fd921723c1014e021801710fe199c027c03b154d010e00b862710ea396455986330086017c35286690b6e0ae4a0e881b149a145484b8a990161010e5538043149a214c72c80171072189c027866f103621fc556875b00a6425c175851d21ee28d42fd860f0872291c4d24053954e005c4298e590086013c43f8aad0eb6293441c8a1b00360f8c8aa89cb137224849ec84af0e0a09b451a8439164a20743cc860f06b9013e02780168087214c72c80170c4e074c5b0823b0086013e55488b514f5010e3378dad0a3a1b9419d85be80772ab445a8aa90eb6214c72c80170c4e2aac0298a01007629340e98043143622f44b7897515e2270461491931a8d010e1ca873680772ab445a8aa910a639640298a010dd62aac32a81d70eb6005c31380b100860e5401d8b8f055226544e590fb0652404c79c84251286449c5f681e30ed2013c53b857d150d010e55688b51552214c72c805314021bac555865503ae1d6c00b862701620ab402183af072a00ec5c78a3520260aa44ca8425025a43ec8938bed1136078c4a487690c66013e24b8aad21f6005c1ca88531cb2173c7ed91d302661d3c24a850707b21c9a021caad1556075c32a806080772ab43138aab03ae1fcc5c78994802f189c531803b1cb22a5c43988290086280455682b7002e265c4df804f231a2a1c30186050c5a18a40548aa717561d6c6c28a1b10821e641f7819d114e28d40558df510d622cc0e089e3084a0222054c0a900762a5c0278a870c5218b43028603002e26fc49a8a630086280472c8873155a0adc4148a1b07da0d9c62a893f08f219a445388b3085e10a451a8d41149902a601d8a97009e2a1c314862d231a18143018017137e298c0218a011cb221cc55682b71052247c4f18373015221041f7819d114e28d445981c1085e0226198891b11420222054c0431402298c01d804f150e463448f89e306e62a5c314862d0c0a180c00b89351cb221cc55682b70e9a1d8c41e8aab114e11e433488b30852))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c5558aa90cb62acc4f18a63107220bc60c89e913ae286c50083ed055607dc13d8269121e3284908871f06f905ee0bd81b78cce35020bdca97156620bc020855f073e05ec6f3838908920db443f8b65141e13dc41186bf155a2a9c555873112de25d44b88bc115e227044ca90871b1220fc9c687f3150e08942fd83d90552172c83e859c82f70bcc4a98a97156620bc2af839f10720ce44dc8927178226fc48789732b7a1c04788826d13ae0eb40db801718e6286c5538a0114c6278c5438aab07da064c7c0858520ae1ecc32a87b502f61a1483081c31cc6180c24c83e88673210450d83ed14c506de02087011e220bcc15687011046117422d8339036e00c21cfc839224a0e7c44242038de2080a2afca0f1f31153e76791088a97191c2b84041808212320aac02d00560552020c0410c65150e33a8733001a0f52020c04110f60bc617883de8083123457f886d03a60104319853b9a82396c33a87cc891b2ac40f9c06314ed0106ac9887903ae21ec02681f1152e2acc4178aad14c62a9c50d8aa9155629dc369874b008218c47338469174a25bc61b848d05be2f044888258808315fc43c8aad0da636649848b711d0227344e789d3008212344b98ca11332228c0f9450d955a298c5538a1b15564ab450042a799420a9a256c05110da396443c87f9156655544e58985127621ec323862103ae0bcc2fd884f0c361864074881b0cf212ac256850d196e4fe40aa450d952e031400485df08ee16141128a8f151a2e54544428990f22ab4559882f0b9e21e443d804d0a962144204850d0512150a286c85108122cd443c81d705e62acc02689cd1396273c29d8ca1130a26640258aab0fe239642b9850d095e4c1c99e872116e213f425885468a1b2acc136850d267a48cc5b845438b9e39640eb8ab3105e421caaa8ecb095e150a2a5c59b1a82436425e90888a87075c5598e592aaa09b4765453b939a25cc398450da2c244cc641440b88161672283c36b1fe50a4e45f82928a070fac18444f190a249a459a44e58cee44fa26ac2f31a82254c33986710a4e17c4939834e806b00e401a44cb87020bac7df850d17dd00fe5fc82e3007e000446544b993fe1a4ca98448780ea4eb2241c6731a71120678c8bd885a719ac5f3419986d6223444b88e1114e23bc0cc83eb05a511f64258c23047635c2170c2e11125111e0c982808887113c965443d8cde07742fe9285220641bc77380a1250640ba218c66f084a4c9c3ea84e30bfa1b1c0dd86d1168506de27181b681d3186c074405b80b633a2217c107000d10a62b78bc30c990df612c86aa823b0df408e44039366228c4d48b3f1356248c2138402881724f4034440385c60f746af8e4b076206ec5e643fb85e610c4111c22307ad0f8e5fa881e877f0e1c1798c748773007c26185a122663d4456083d0876b0b6c7f843af8dc64b4432d87b71a6241746cc812d08850e7e2248bd5218a2b74593437d913223721bdcb3902cd0dde8b18ae886df194c3db897686bb088c1e74345a4ee2ba2130c7f70fe609842968b5a8617117c17987cf17fe3dac09e830a866b0be49f143318f822022195c07f170222fc9d383d71f9e4ce202bc61100ae22fc545419ba12e066a18cc823207a167c18c837a80af184402b884d17010ca678c859d0b3601a403984c30cda18fa0bdc82f18ca302c1f6853b1ee60c3c40a82df0bbe176c2ee80f10aaa05ea192c2eb12a50abe26182ae86174a3c883834e85eb0ddc19a42ef839610bc19542d3960226cc45189b112fe26ac48686db1ae60c1c7d082df2ace073435642cd8fb63942165c2db1f090b1e4d48b3f178226ac8b781bd007d05ee7f589b9124e209442d843702f60fb40e188b711a23a8c2ef8105058d0ab660e859d055a167a163d5b905c20332160cab3104a20e4531806313d229dc1608627000a16cc0f780830bf634ec51a42c180c6298c5598a7705fe0b044e689cb12322f7c7f585fb03de1072160ca6305a62aca15cc0310c9a16cc47b8f8f0b3a167c2c18cb6855b1504311810916ed0a46559882510720bfc1d680b1052227a44e58d7e840725ec4e5820284730d441aa8db313f1043626184c1030a0434334881b0472152a14ac2431b2e321c607428d95f20572144c59d1d3e3c842d9427b829610dc49c426987da20944df89cd1fd6210413486050ead009e761802684d329fc7bb88b284434e8463141ed8ce619c44c08d3e806b00d419641e18cce1bf40f041eb83d607b471282a31829059627183450b71051e85480b0820b00dc07880cc81c7075c66481a480d72aa45568a010dbe2aac0eb874d09cd018e031887f00c62ab4071806b152d038e0718e4d0b2218cc0e98a4d030a0484205884881c716ec031887f00c6024c2c880e31cce25bc5e08aad1c9a20e44298165264a2a5c26581d30207313c52640e39c9a018c1d085911eb6208c43a81210e0e2acc54b8165155901ae0b2809280c716441ef806300d62ab4439859110722acc2dd80e3146a27a417840e380c6286c5318f9508660b6c1a98f5d0c2a145c50886a90cfa2aa4553806300d62ab450d8a631f2a39344398ab30b7602fc2578a35140210cc4e340639072018c08189db155a0a24071410380c616440908a9705122ab43838b9e80c7298c7ca859110722a9c031812115522a5c8c686530afe) (q (ReplayFast.packedGroup 6 0x3d1c1de874282ab0a7465b8b630e85035e02b8007040e36b432888bf0076005c21280d702aa11b415c4155952e018455940d7917e001c034896726fa18dc09f80d70f8d02fe6d6865100ae00ec00b8425000e01042368463027e501c5598069152e018641789d480af015c227887b264e381433a8519078e1d1c3a286e50f8a061c9924057800e28d4227801710f64c9c01d815d1b5a194433780571ebe131c6a94057a3c62a5c212948f00d2015c2b594910c8d015e2d9887f221a27c41ab8f2880770bb4702803b07f2290ca25403b85da38140038e5b1a06342c521937d027e00ec020805704760ef483c4057928a1d0c90590b480832d1c80f403b8e7a251485a85390a6e168200bc017264e56dc28d860f242e17e491b823b05620f5440c8cc0802f396c03f8185084a001c1038471203e005c2f985f70a3a36b44b3866f00fe001c0f78648802f06145598e5b00ae2ac441285fb242e3b5c6d688910cde0f6485188431caa26e42f38bc110b6304c002400785e601040038185002e381453387cb0c22183c0d78ebd1109005e003805105e6010440d803b002e0e241c7838300c230741024061802e0e0c003803b071e0bcc020881b00fe109422d803100c23d44102406180a22ac43fc818515660e9c7e785fb000a055201dc01707120e0c003805115621fe4179804110360614559807f0cda199c33588e3274e00ec212845b25ee00c450d89b91f9e419c531403b8cd619b49d3949911da018200bc01705e6001c020881b0076208c6b3859b0b3e302490b80bf02b612ac35b90f10ad625642508e9f206e45820adc041000e01fca1d85b108b60b5a05fc66d0cce230c4b2403b800e0bcc40d803b0cce011a01dc00700a22ac400287f905e6010440d8185156601fc01d86730ce24e9c05f842508b600c47e785fb02ab3ccc0d240bf85e652c4a4c403b802e001c0288ab105e6010440d807f060200ec2129595030219e48e98f110aba128201dc00700a22ac40c2801713062a9c7cc87f905e6010440d865115664bdc4b789b90cfe4b240d24017800e0e34411870b0e1a1c14250400785e6005c22f8007071a23d4ad883490076526456e80a5803a041c5a2403b8076005c22f82f3000e0e341a480412b623814a7c948f18021a5c2ce403b90da005a003c01710da001c01d801708be21d41798637014a045406b912717da2b741eb829b03d2254ca4c40a588be0bcc7ce8c0102122b741a7829b03d2254c12340078076005c439845f10ea010417980e90c6e02fc99980a501ae30043bb8109000d035e08a8422814b005c22f82f3224e02945f640bf9b2e19dc1218ba88077005c22f887505e621b401d80bf01ae365c6ce8243168e041c9738bed267e0a5205fc041002e0bcc01d8e0510da117c43a896712a630bc9d882ac8077005c22f804105e602fc40d815500764aa42f8403b80764aa4a7c403b87ae3ee4a4c8d750075055600b804105e621b422f887517da0d241c782ac817f005c439845f05e64ccc05f834f03be36848c181070eee001a05fc01710da117c43a804105e602948b29127071e30742ce40a582fa088c6d0401780820bcc00b8ab1009a029440d80bf038619c40ad815512ce0a220adc4af04d9055600b8ab10082186c2fd82791cb221e405f81c3141e075c17980a5103619c443d804d152e2acc41791210b0a421c4e5893b0bbe03140aa815b05120e3c2e68069017909e617980a51036070c3388a0f04f10a2600b8ab110f2013443d80bf0386283c0eb826d0a1909e62f885b30b6a4a3c5a041c3817e005c558804105e6029440d81c3009609e433c84ad255109e602081c3002e2ac405280bf05e6206c54b8ab3105e09e430c90d913b909e602082f31c0a23d402588790b3a166ca42948f0511070e00b8ab1014a02fc020887b009a21e454b8ab3105e0bcc0da87111e2209e470281c30a7635c42ce859b1ea25214a4784bb05133d1cac28425077a4da46f289cd0f3209ee650850a84f30104179881b009a19e4253903d095a166a0e1c4070efa08ec13c844d05a902fe00b8ab105e60104052881b0cce21ec05f9593038502fe05f89648387005c55882f31036199c43c8cb5185e075c54b8ab3105e3964aaa89cd194205ea052c2f3170602920bdcaab15522a1c32d8cd2814b4ccc0bd804105e6005c55880e910f22a5c559882f04f6012c1c68e590c8e02940e18f11155a27343688ca11eca2ac443c8ab30082075c1448413267909ee0bd804105e6005c55880e910f6013443c827b0553075c286427b84d2570c9de81b884d319dc19a41c3ab0655520bdc2f30302206a00bc01702f6452c1c48bf106da112417981c3103619aca7c89a0838705f46d083d725ce0ff4003417b802e21fc0bd9310802f20e444281c310722acc0bd8a97105e0104134801713d2080e9838f99154e2aac5548a010db2080a00bc017139a328418d850a802f005c5598a97105e0c6c42b4269838605ec41c82f31c0a09a46a0867704f6321c15586350a7a28bc32384e905520f3c1e8824129f25612154c45d08b60aa2155c27b008209a441c8d410cee0bcc702817b187e166c156903d0a7e14e422e845b0c8e13a4154d2251bc109ee02088391aa60bcc70281c3098d09a60e18d4100820bcc7028a430409070e8a58839110a05ec54b87071e22) (ReplayFast.packedGroup 6 0x1d1405f94bf003a01042ce828d0bf635c4087802d00ae191c0a2922500621f5499240578b122d1a016ce0505da2ac454b8675008200ec3cc800701063bcc053802d00ae21d406a87c3155a02d409ac27b137d02d641495150671015e55880430f32015c41180c30ffa0054382952880af2acc1d089e72b4d010601d8017000e396c05a804100ae00340a040579812007c33a84c1094a128c11b94bf0b6a16c4ab681b1012e15bc3264041816a396c01d80170082008c7af8057026a050645f8cb31b5904d672d80b50082008c7af805700761e640038e050cea12f428982ed0b3626dc5408b5f297e479c89985fb1ae2133c2708031152e2ac404b88290b66189c1668137156610a442b8e19139a00544c18ca101820e8438e8c070de9015e0248e050cea144ca224041816a396c00b823b0082166c2ce8057022f206445f84a52891010600b80b5016e101c11d802100823ee445f8b4f0c45010600b80b5016e101c11d80211cb60f0c0208622816f08ec1e783d3103222fca248b4f0952156a05ac03b002e001c51a872b09a21cbc3968f411036340c6d683d30176008c5968dc51f9609c455880b50bf602dc4db859f09c201547a880890c6e2acc88685e9104a16cc0aa826b2a4502de25185b10bd218da05ac59b0b3a128c7a885b50b6202dc05a82cd120d02ee00e908b0fc100ee00b8007182a00ec11d8241017e2a5c09a881905da22fc05d81170e9213440118c090982128c2da85b1036208dc0a08ab300e616740a685fb1ae212c455888290c2e386419c84730dea26fc38e89830ca64e5205dc03b026a22fc40c823b0176045e39f8b090a2629aa05dc03b026a0f341e088bf1032005c60a80bf0482001c0d780310176128c08b886d08fa2cb432385a1127a042c3948144822f04d445f80bb094600ec40c8017182a02fc0ad40bb807609040d780310e6a1d240af8135079a0f0445f8819002e305405f823b000e39ec25b84bd0046070c5588617022e17ec087804301761ca40a288730c8d02ee51a8e19002a02ec0a0886b03f62aca08bc20502a2045a102c7290b3a21cc08586470289070e09a88bf00761cd411d84b7097a008c12081af00620f341e08819002e305405f800710da11f4323893d0e520514085859c835f06bc3a4815f026a22fc01d823b002e001c51a81c3094615ac2d0886b0bf635c45598ab1008607ee8dd8a62838700ec39a8135117e206400b8c15017e39ec25b84bd03f620e40e1861683f72ac443c886d0c8e4fe20d7c03b0e6a04d41e088bf002e305405f81fb10f221b423e877b0c8e06bc9fc41fb80761cd43a4815f026a22fc1768819002e305405f8007146a2ac410289b51c5226dc43584df1566061c31581fb2219081640c8e31022606bc0e1c8731006152a0d7c4a30b35057e01d8135117e206400b8c15017e053643d814d02b7166c6a985450a721cfa0a6c87f136904d600b8c15007602fc12080071c0a206c617866f0e7a04d41e8814d12ce059c2cd859d21b214f4a4781ef09d2057c64388750926191c0ad415f802e305440d866f000e05347028967007607bc274859d291e5214617859b21b214f409a873d017e0904436887b0c8e057c0adc571028a00c20a6c017026a0f4401d823b022a008c2a0859f0076005c60a80bf152e08ec6b88ab1105204d41e885fb07b2206c3378c2f1c0a001c51a8055148601a41a1887510fe44344f882db1c8904d601d8017182a381411d800d0092008c2778017182a381406bc0490b3902fe120823b00fe2d8490b80310ace3f3c9d483cd1c0900ee00b8c150076010440c9589117d010670293a707ad00ee00b8c150076010402bce0500920f5a020c041103222fc5978746808300ec00b908b0082015c596862280af30546118741216a2cd491b88190cea01241a1403b8b3a00ec020c5450a721d0a01dc0170b3a422c011803b1b5a47c45e989b50b3d00ee00b80231032370c311859c802f001c00b83c9079604ec7028e5b274e0124006803b0082167402b886d165a1864103814c80af005c1e58e5b079238140248007027600ec020859d001a4e9c02b86230a1e482c3a140578076001c00b83cb0792381472d93a70092003409d804100ae206c3378c2f160a4c9202bcdc50e86015c030c51f210614e42d0405790e6081a01dc0170792396c70293a7001a012443d859d1ebe188a00bce5b002e001c02b80611c0a19d41e3803b08da01043a384a90a3216c4582864c8077018470283c7077619d402b803b002e2a5c21280bf10da3964559882f10b6272c49d80d7026a17ec425874509fa176c2c28a86826b21b45598007105e216c4e689191e8e045c20e40d7826a3eda05fc0611c0a0f1c33a80570076005c54b8007156220a405f87470e8a1e64020874908c62acc0df89cb17be0ce205fc061002e144c2528d5280c3015c01d8017084a001c45f815d1b5a02fc39e83d501ae0184643851f0ace056a030cdad0ca22a5c003886d109e2acc4b3806081af22fc6d680bf0e7a0f5406b8b35109e14dc2cd40d7917e36b405f873d07aa015c01d801701ae321c2308e5123b616c205fcdad02ba00ec00b8425000e02fc436886702b72a5c55888290ca20814a4780690b6627520aacceb14c502fe05f8dad117e015c003820701ae33d46b88155006204fca039485165a))) (q (q (ReplayFast.packedGroup 6 0x15c4cf8c4680f3010c0458079002e3e64558887910f60aa202fc74b140d010e0218057011601e402f4043808621e45588701011601e40038a35154e286c50082db03260d5403d822710e6298c55984330a2d01ee021887915622a9c0458a1b00f228040c98007146a0b6c00b87f900f632ea021c01700fe0144021808b00f21fe40038a35152e2d94040407f8116010c00b80790ff2001c51a8b6500fe0614048407f80f22d940218ab1000a005c3c6808b03ae1fe40038a351566038c2fd850d00fe02460408a9680ff022c03c8057002e001c03f9333012202742d084fb1ea228c204ed54b0c6a092433886a10f41024690e82268087005c0218a97030a0144442808b00f2015c99981b5002e01443c6807f000e02442f58f5111ee0e9c2da931d09c2485caa5859a8087005c0eb808b00f2010c43a850c8087005c04580790ff2001c51a8ab3013a2ac45b28aab155a286c5008aa70e620b6c021409d802e075c045807910f61432040c08114462b2c5478ab90a422822045c00700f2015c17680ab13c60044485816f103620ec2f54079a15a298404580a7013a015c3828007110a01e43338250813b015c053808b156212bc00380dd002e1fe451a8873266602747cc8339137e243c50d85eb00aa444453140b59432297c8ac89e0814f12bca87409d8cce022c3828057095e005c4428bd916d203446238793160a15148ff83b88117015c2578007002e1fe443c80510096075c4368ab3112a06fa02bca7700c62ac4436805681031e7c543405794ee018c558887b14c629dc0318ab110f2001c51a8ab3002e075c3fc843310b2273453b8063156221e40268aad12e6015c00b80070e6226ec0f04057956629dc0318ab100ae29dc0318ab110f6298c53b80631562001c51a801710f2075c3fc84331d56216202bcddd0c65010e2a7865504b625ba016c87b1561005e00b802d09190106337824120da085c19d402d802e074c54b805710da2acc4178007146a010472d802d10f6013443c804301022144182809d139a029c6d680b520da022a05ac1d310f2013448c8a97156620bc0038a35075a0ccc5318a97007a45342bf88a91535029e48c8a97105e1944337833305b6235c2bf82f71f522a6a040c043002e074c54b805710da2acc41780070082396c016887b009a21e420480a71b5a19bc05a80810fcd02d6a2f92d28103272c49d89cd03a62a5c4178081018a3cb453b4081923222fc003808126fa020c17e40a7966a19d42898cdf103502763f388570cde41b43cc8dad03ce40ba021c03b1cb6015c016887b009a21e400b8007146a2ab450d8a63008621441828a0110162aa4337906d1b5a022e0f381a08087001c51a887b002e074c54b8a630866013450d835305b618c43178879155a29dc41783d9166a14940218859139a274c48788a31da60a12021c40910f2010a020c02d10f6013443c801703a62a5c0038a350bf6298c42883d908122cd44368525156620bc219804110b2010e3cc8eb50cde206c1e091f08083298c21989cd13a6243c48c88a314ee286c17e91310c020b6c1a99031023a11ea01ec82f05b60d4c61e809d0a1232a44e689cb02da243c49d85df0bb600f4091849f1126234c0828503019900ee4368ab2805b396c5b18b2d00861dd400b808b117e010401d802f0059010604588bf05b2005c0e9886d000e21ec3ba88790e5a015c02084e1099a12da045ce5b16c62cb4021881a80af005c31940439032150a01dc7751cb6005c01d82411b5a00b643d886d10f2074c003863310360b6402084e10059010654b8ab3105e28d475a8a77154e298c554857f0866194c780403b802e074c4368b630b92239c3a384a9120500b69d286c6802f010401d8799002e396c0168043117e36b400693a701b61ce45a383cf00ae17ec1ec8ab31cb2022c30c85dd1561022e59a862280af396c01680d7008700b400b8e050cea0f340218745094a015c8458f4e80af00b470283cd0cea010c3a284a50a2613f472d80b5018a166c54b804100761e642fd862310da2acc72c882f0bc2429c42b4043802e00b470283cd00ae422c59685450e92010401d8799156217ec0218623237e2e1a02bc59b0e9200b470283c305da396c020803b002e12f42608057165a371401182710b3a44cc053822721da04c40458008814f0bb4020803b15621e644428185152e1f4c41481350671022e5ff81fc80af00b41e68017017500b601d8017028200b439783d304ee428c5b1859b097a13043fd8796805b005c01d81411c0a00b402b859f097a045c01140579cb6005c01d8141016a2a5c0168e0505da0b6433a849700821e640038a3500aa44cc0538ab10086015c41480bf0476090439d80230a4a12f44db859b16be133c2fd808b0f861f4c43a8aad02aa287450f86d315dd022e2b684cf0f32022c11387fd0d761fa2045cab3146a161455888292b4e27344e591bf0bba255c46b893b04c64e4c2d685df0cb2022c0798b48817f19d41e9874517522cba05ac0bf169d029e49e884f1ae208ec1e9405780822a1a016c0170076050433a8e5b0082001c0168111022601cc08583d30656214439482411812130402b8ab100862a5c41487991566191c0a2922500621f5442b90150f363ca2016c0170076050401684a50e76422c2d0402d9cb6005c01d81410cea) (ReplayFast.packedGroup 6 0x28d2026c00716562932021caa914023d24553403d8f462efa00dc327000e293400d803d0d89006e0038a4d15660c9c00d803d815602c200dc007149a20c417184391d4e2f7c19381ef0bf6298c43c8ab1000e50aa00bc32700362a1c0c2800710ea21cc00b804b007a07bc31b80430bd6215408985990c4640f429c8e0b148619d412240438e16043418c403d8096456c044401b80162a1c43a886d10e6075c0c28a97064e001c5268ab114c60f745558a01155a006c2fd859b03de12c48ad87bb154d006e3a686dd07ba109c41b82e30b5615d42bb89bf138226e465089991242366c66182b50766134c7384017800e005c3348187021a206c604859f0d4605e43258ed91581005e439871110da208c04485eb074a51ac521400b96d607c41938007149a002c4f1887501562eec50d8025122d002e0fb81c503e2001c5268327015a002c23a88730d35002e43a8a62800f00f443f800b00362ac4002803d009a010c00380170ff221d46254051955a2aa4a9093ee809b0134558801b80364252026c01b008620e453190a910fe01ea01ec01b14c5009e0bb8d268037006c23a800b0086005c0038027009a00f4a93894c807b013400580271c3221e45588005002e006c33d8f99007a010c6aa8475000e1fe451a86d710e62acc21980b525ee0bb4059404d802e006c013803d000e28d436b84d710e62acc219846b1555009e0058a87003600f433d801700a22ab4369802703ae010c6aa800b0ff20134558805705da02cc5d7850a80af19ec23a8339054e26fa026c01b0cf6005c02882c3152e161401e8aad0da6009c0eb80431aaa001c3fc8a35075a01345558a1b05b6235c4a588b91e12261c4cb891712f609fc26d92eb056a02346cd803b847a08b2013caad003619ec00b9371009a39cc0038a3506a6002c3a58a8d004e00ea028c01703ae00f4021801b1aaa19ec23a800700161fe451a840100ae4dc4028804d152e4484739858505b62f5c02f8a0880af010c00d8401002e075c00384e68037010c554801b156621cc0058a8700362acc0c28a97154e005c02187f9000e28d402b915b0026201455685850dba135c50d82db1e122aaa02bc01b156621b45588043002e001c035404780c62daa00dc00b150e006c01ec0431551006e0038a35002e1fe400d8ab100a22a5c021843310f24da44e58585007a0b6c7478aaa807b013450d4027809a286c3a4801700a22a5c2c2800b00861fe40038a35086621e49b489d3114627346508aad10a639640eb83ad007a17ec42883d908f21fbc0bd401b800e28d423a80170ff2011c4e58bdf03e6006c50d8c650bf6009a00dc007002e006c7cc804303e6247c009880508ea001c02389cd1942010c00b8ae0803711d402380570036273465080430016005c0bd405790a6010c00b831a808f010c003800b002e1fe400285808037272c5ef8063000e28d421988530086002c00b8d471b5604041f7801b03a6461c53a8a7d14e64bd471086030a0a434c17388aa8037272c5ef8dab07de351c08083d90bf6005c3fc8b21130a27346508007146a10cc02386d10036208a023c8530086002c00b87f9075a472450f8a211432196c9758e210a52135c45390470d65006e02182ed07323f1c0238f19196a059c336801b00ee1af2023d38b001701e443c8ab1008e005c005804310e62acc02b807f8ff2080a03cc00b002e075c02b807900fe2ac4026850c80ff01e402b8043002e001c0358a6280f321ec021800b00f5015e00b807903ae015c021800b008e012c5588f99260e1fe40038aad154e2aa450d86d30de20bb44bd8995013607bc3f885fb1fc6436a03cc00b008e005c0258ab11f32001c43f8e19222e21cc06e807880af011c0258ab10086015c43f8e1910e60b0202bc0470096010c005805700f721d499240578016005c16181d7008e012c5588007146a0b6c17f80431f324c1c3fc8a6306720d4c1f689c100f2402c4c480551ebe167c2ce8623021e17ac263914f0746128c0618aab0b6206c410682190e46218c43391f2808f29dc0318ab1001621b40038a3500c62ac443d801710f2075c02681d3152e15fc02187f915664c1c531843304ea3994986400b808e002c1ef4047808e015c558807f097e22fc9818cad1035011e023801f00f601fe2de915b0016010c43c801703a62a5c3fc8007067a15fc53b4047808e01ee5588057801607ca023d15b00164c0c023866b1959011e5f2804d03a62d7c3c484070c3e2142005c01700ae002c33584c11e3230242cf805500fe247c8ad8e930e0e005403d804700a22f9443d881b10da208435182d91566020409c846d053102060218007002e1fe45568bb3001628d40048f250532020c212930d139a24641968c6b047101ee2cf802109a224a2023d15b123e17ec02180171562188c0c28ab3008e0e8403d407f80ae13042cf8c090cd6340c8994057a606015a03dc043002e1fe40038a3502aa0cca03cc007156628d450d8a1114c5015e02b88bf002e01e4a47859d00f6007408a883280f701e4a478f5f0046403403c948f1ebe008c03d859f28be22fc003942d0d22360203dc07928be523c009859d0b3e3d7c02b88bf0086005c0039337008e32741d3881b09d6377c24482970d2608741d240798086408a02bc04326060124a7c8f748087010c3a480790cce)) (q (ReplayFast.packedGroup 6 0x134246405390fe002a016c00b005a002c43a883900a6001c52680b1001621fc10f40538016024c0058007149a214c43d887f028e4c92026c87b0015006e48e801a8097001c526883710622e1c54b4047862a326a021c01d00e2182201ec5b1032e16d200dc6f70145005e40c81ec80230254525400b80ae242c0038a4d14c6004450d80171402006c5568047155200f4559800b00ae02b402183a4808f002c00b8057015a00441d2832714362804531801b155a0adc1b98007149a1a9c0238ab3106210b47598935126624dc479890f124600944cc896d27b62ac455386fd062209341b28a97001e30e455581d7018e325c0c58261106a44ba023c00b002e015c056801124ee0e92008c007149a002c1c18a35002e2804531801b155a012c55980111552013448a40118016015c05680170022011c0b78383062617aa023c04b008e2aca025c007149a002c1c18a3505c6005c5008a6300362ab402b83731062014c025855280a72aa4648897c8097002c1c180071a5a006c5568057015a005c0088a0114c62934126869b0376012c555849102de2a9a025c66f03424b1a00dc01700be006c0038a4d14c6005c43c8ab100be21cc559842d0016015c50080ad0e02012c2088a1b074a00944e5805310be189c4a785b10bda16ca029c701000e29343cc84191dce014c487896d0e4a2a9a029c007149a10b443c8ab107ba20ac49289bf076237b4112871b0e922174555404b90f20804558400b80ae242c0258f5b002e280402b804b001e002c5598a6306e6001c5268aa9003607dc5568eb5007a33f450d89cd11e6021c60c84d88097001c5268a6300162acc216883100ae005c5008373154e012c55486d91466006c5568eb5056e33f44e689cf13a632844cc88a3125e49ec3fb847f01f21d742a6814b1165012e5538007149a298c0058ab3085a015c00b8a0106e6012c2088a1b07b6064c5fe82b718ce2ab2025caa7000e2934531800b156610b400b8a0100ae02b46338aad049a012c34d849103762aac2a985eb0342290a025cc67155a2a9c0058ab3002e2804531804b08d2386c1928aaa8097005c48e400b80ae298c00b8a0106e6001c5268185152e20dc41186d110e621b45568ab107ba002c5538bab1456012c50d8d2d064a4ec2005c04700be21b45588873155a208c00b8a0114c61bf45548053001628d4043805d132e13145554047808e29da02ec82327621704691404b955a001c5268aab03ae119a00bc05f002e015c056805d07be012c61a401790da061402e8079154e017c2d28057015a298c0038a4d1562018c1ee8a7710463754368870d155202a455680170ca603ac51a89bf12e619fc5fb84b118a5017602f8057015a0174558804b07bd01761c6805f000e018c53b806b10e60174559406b800e29341cc8a1b004a24cc48b838d146a0d4403c8aa700ae298c556875b16a201ac8af407980be015c5318007149a37743858ab11056018c1ee8a771046564c5e38351146a34b42088a1b004a245c4998ea716a22acc0c28873155a277c4df890f061201ae0578c7080bf2a1c2e1805793c6017c257806b00ae278c02f887914c6001c526886d156620c42168eb526d22734650915b0a1501ae02f805710f2278c5318007149a12bc0258ddd1552048453b886d154e2a5c1648ab30ca615fc75a8cfd139a235c1718411211e28d202fc05710da017c003935480bf017c02b8879155a298c50082b713c6001c526839b00d6005403c8ab3106210b403d83171eb628d455382e306b607042488aab02d62a5c03f89191c06020c0608f25026e16ca03fc935139a03e423f8bf914fe046a03dc05f0c6501e6436805680d7015c436805f13c6015c0358aa9140221e45568a63000e293455987a319fa18cc4e68087187501ae02f8a7702422a5c2bf8007149a20dc02b8879155a280455486df13c60e6c53182b7154e21b43298ab3091610b43d18cfd092228cc175908f139a272c4e88a871cb2328446b893b09f2231c689875904961c7c99582e90a5a1d7c0418e711b923f044a08149025d017e02b89e304ae017a01ec03d1d65017e02b8007149a21b4058405793c6298c0038a4d1562018c53b806b1402017c02b8933155223c450d836700f228d41c78c671eb62ab44d78aa680f328040038a4d12d62cac556406b93c62ac40318a7714c6001c52683a322b638642578c35154e2ab45548b890eb626fc4b98d4309622bcc8ad8aa70eb612bc5548007149a298c5c489bf12e6350c259914f0da2194c63c8bf7137224840c28a97074620ac50d8195031a39c49ed92ab1a5a47f45438e9f01323ff202bc9e31562018c53b86a7000e293402f8917177623c450d801504560014148887300ae2ab202fc9e300c629dc0038a4d004a23c450d40578dba2a1c26b86a7030a2a5c2c28a1b000e10445318a4d106e2ac40128f09122e24cc4aa8aab0b5a020c02b915b154e194c7ea8b8880af298c0038a4d14022eec742838f05661094734405394c616945548017146a006c5568043802a0bc4115886d1436001c5268ab1207a12c40c28a97003632d4029810d0085014e0038a4d106e075c71a8052809b0f745b5401b90f22ac40f9804d0e0e001c5268873104602c41c1801a809b21e4558806314ee21e4026887300ae2acc55893b100fd015e439801b8036) (ReplayFast.packedGroup 6 0x4e4c1f883ef29d21d9436a80cf1156264403d82e505ce532482d407b8daa207c4d48b3f136225fc4a582ef1d4607246cd8d690ab21ef2038c7ed00d621bc66680410092018c03d81f108ea006c0c28a97154e020c4d589a913662f7c59f88a31552024c0388767149a34b451a80cf07ba0b8c1af890908f20bbc15d409390de2ac2048c00d00d643345798541194901ee048807b16150246558808b13562a9c5548a1b0daa0dac40f408780921f0c47480111ca101ee705818506fe0bac70285f114864df41a4831f0276039a030c185152e394403d8241203a0f643a180c5108613f41fb85e080930014020800d10de333423a806b00361f0c0c28a97010e00bc015948b012221ac31380930482308c3a0874307b2206433a84fd0a3e40740108c87018a01240d98061258a40241a885e112ba237c44f89c3169a210c56c4093800a02440c287c300d621bc6668041010e024c04a809d01ca380204ec00508ea006c04e8a25144e284c3778e61191102760028475013638444df890f113e027455d826f14ad027637793ea8137001456c8a59157a244c50640958f8601ac4378ccd0082021c0488093012a00145578ab1149a280450d86ef02e102564378185201217ec043802f001a1f0c015948b05d638140b34093800a11d400d8f4b155e2bb45a68a4d080628d2048c005010e00bc006818508c24d945ed86752106147c29c859b1619021e3e18e5110d606c4320800500820034666847500d61f0c2b285610e261d0c404826505a1010600687c3030a021c272906d00be2dec7288ee1008223a45f99176811b08843634087800a003406a87c30cde1d040c280871dda0a6c0be802123b62cc438181e701124d42045ca4d06d2286a044ce51209a21aa043c005001a0354337886f199a01ac8bb902b197218d425486d1155e11d45588087135624349638aa7149a28044d18a1a810f00149f58e0115e62c2a006c1850ee600340438801042e32e47768b90810f017c002800d1b8a1d244378ccd00d601945578087013216d45858e9f00e6190c9458c1f021e168a043c475010e26ac5ef817f1561021e5538083946a3644554408180e6394a038d0ff149900366e287c3030a018c02f8b7b100201040408b05006201c460a8241103219d400683d68103001432185b10b66380488c84dd172e517a038c7c316f621bc0c28b05006221ac120865d0e8e129403840418cde0104622803080f739444338da48017002c8664079800a493451f899d14d901ae0318ae900c619a43e1876d0e7e0614437806500d600bc841807182b62c2a035c7c30eda01ac334873f00e20614728886b00f2420c8d140798f8621ac3b6806b0cd21cfc03888770aca2c0c9e9407196f6139412080311ca214642b2945f0b7101ae3b68cd080cb001470040539f320ce2025c05308be0bcc0c2804b005601941a781df053607941e783d71906041c0044065800a019404c8e0080cb012c0c2802f08be0fec14f808080af0264574404b85e6061422f804b00ae53740324057a93201ac1ae404b80a6117c1798185069e015c0ee81d52932012c3bb8c83014a0022025c2f308be014c1a4837f09ea0d3c0ea80710412082c025928f1ca20c2c03d864880e33f0c6e09300809713d4179845f06920dfc1a781dd06a2014c00d88e900963e6419c89bf113e018c59b881e80972af40258ac680c70014557405785e6117c1a78053030a018c3c6807102fa015c1eb813d0ff623a2038c05300c61e347e182f308be0d241a781e91b821f2443b83cf11d24cfc7288f9e80c70014179845f069e206c0c081e90d7219c4360852711d200c4728856300c600b49298dee80c721dc8de880880a7117c1798063069e014c6d08f9d053601c439281e880e3018c179845f069e014c6d08f9d053637041238021003a099403882f308be0d3c03c820b1a3619ac31d80310f9e23a403dc5631011014e179845f00c60d3c029817d05360f14a4c407189ea00b2029c00505e6117c031807100a60d22038c2f308be0f5c08380630f1e01c403d840d00c6041c179845f069e0614017802b03ca0024a8f407b85e6117c1a7807b00f20a8c040c8ed11d101ee179845f07ae0d3c0c2866d02ea015c09e904b0d3d01e60f487c91c1a23a42b5928f006101c600282f308be0d2457b838b081a37ba031c45f05e606140318223079d018e031845f05e60614035829f11d223b42f8866b1a8101aea4c8247003a2b72032d2e700ad018e1798b8280bf00149a8405d830a2a5c00d8a8320123cb202bc3cf085e0f5a029c48f1111013645f81e2809700143cc8ad906920d3c1a8934c808b01949be402d800a222200dc01b008a164a00dd5a5170d0046120845b0589002e5798541090e455c95e90b523f5001e02a807317ca21442cc85950fa21a72002c02d00ae001c543800500225362002c0051551001e0028aa9001600b402b8395104600447ad90ad00350016029802d00ae001c52686a700ba07c40318711009a2ac4035804b000a2ab4043868b139a3abc129404b80a62ab4029805d03e21a9c0318711005a017c035804b0f46215c04389cc80bf017c543406b8126002a02fc5c300bd018e005952b0059017e4f1805d03e21a9c0298057005a002c113891f0e21017600588751402002c01686a7009a014c109932480af)))) (q (q (ReplayFast.packedGroup 6 0x8c03280ad00ea1fac0fd805f0b4a2bcc2638027114a2acc5318aa7146a280452682c71ef1009e1769181004e042a04ecaab1566298c18d827d146902560f680bf15562ab45548cc309da0f82041d0cd00c901ee5798635098e128ca5b81b080f303543e9808c8047008c032406ba44a4862021c7850149008e01186192199008e021807905d60d447df87eb063e0c7403b802303520bd2021c079014e010c0bd807b06e606040544043808602a495e80790106010c05482011ae221bc17583510026543c04a81fd00d601dcab481fe8087029c1a881f106e6005403d807500863f62041c0a700f20bac1a8809d0106075440d80e10152038c1808373013201ea070c14100f20bac1a892bd0026077c2028fbf01c216843ff8635097a17c40a5834b03b204d2070c2eb01c205e409f813b2a99077e03c82eb10360d4418f92a903bd075603c80a705d60d440fe807700ea01ec0098373015208046b881d5080a11646fc831d1e8e077c7d88027804e0022100c41529c50756053807903fa01d403d8373015201dc175835103aa0c74a71819f03ff0dec01141d5814e01e40fe807500f60dcc05483511f7e03840ff859a827f075409f879483ff0bac25e837b1162075409fc34b043604fc14b846e83fb0bac1a893c9063e09cc538409d8b4a017a03cc079257a02720fdc4150f0d07de1af8a34813b027457680a683e7070c0c284c31ae24d120f7c69d0d461b440c48a3883db2aac51b8aa683cb3a7c79183711605078e332814a826f04dc0a541e19dd616c20efd097248655320ebc8190cee19d4322414981b2072c719814883a72a7439f41cb826219d439f41b5887e1ee40e58a02834f1c240da414d859e1c0c09ecb310a6a39dc19840d7834e04bc122814d029604f406b41c38cce33da0e0cd9b0d5a1aac0e58258837f41b433784e50e7e04dc098812f264e00c491b804c836b061c0c5806904a9069e33787d5034d06ce11a8ae881af00c411f80d6835f1f7c15f41ada6ea018a0d3c1370e7d0686097814a832f29040258a58832b52c46288348801f003c1b081fe82fb3b9c2f88af724b5011657984c1212e2bcc866854102be3c3c08481a70089055658195051d3d025604a817c805f310430d8619109e2f6401782d309822c140aa895b07a6338c004813d10d5062e3368d5c80770a1c01d41878cd6130434e41858cce1bfcae44181835a0c8ca6d92691f7d05ee15784ca817301d440d84b90b3d009e0158027017104d609c8135006105de2ce817902ee166a0bcc14b28ee05320bbcebf1aa24f9c59941658ce619c403440bb8ce636b2051cea3115502261798b0301322bf46a040618de61be4504401782ee286c00b808900c22ba404ad2a30fba393c0b2406190de028c04a874b1a4a0182044c01702ee022443780bb014602543a580608177286c175817d15d102266928a1a802f05dc50d817b10ca005c0448d2502f1022623292a309c60224367401790ca219c9518667002e05947cc89ef0b8a02ea00bc6730ce20bac1c085cd249e005a0bdc17714360bac0be817b0cce05e20bece4f1f2221ac8e88e2b006105ee6918a1a82f32ba405d4177864a286a0bac65b20721ec20b7c65b0f5e2ee20b6c57f1faa3a3204ecaeb013a0d6c05440178cce005a072d163054203920b5c37f064103f616f80fc805f1f7401741698ce20eda0b3c01d2349057e2e7862282b7173c32640098b9e00220aac5cf0a4505462e7851e829b17dc54b414b8bde2a5a0a4d3a7152d051e3078a96828b184c54b40d981b22a5a06fc0df152d05063088a968277144454b41398c7a2a5a09bc51b152d04d631c8a968263147454b412f8a2a2a5a091c839003626b2090c8271c110476067817a823720a419c411786b20ed208ac81310c1044e4168c2082230e1c6ac410f82d20182027c7091a3500be017804e817302e423b410d905e29fa085c02109d503e62288c5681e74a141df40eb8cea2a02074c671205d039e1a9911081c7199c35a40dd87223d3206dc66f182d035e337833a81830e2c06040d185f203a2067c78300c503165e48062810f41ec043409fa502027a060c0990181030e58f8a1a81830774927834d10323b9c270902f056216e204fc70303ba1b349598c030956206404f4045a8be0112002c005111502fe00285f4817700141a040b5800a3872059c0050fc902ae00283aa8153001450540a7800a29b2052c005110d028e0028acc813b001451f4095800a2b4a049c005110102460028882810f001456c4083800a2a4203dc00513d901c6002871480d700143874061800a2aea02ec0050e2d01260028ae280833fd42289084801b017c002807b001a0244700400d80f61f0c0068071010e018c0208ccd10de01ac02e80490cea38ec540405d830a40241768b7b00362c14018886b203a189c062806100ba2af44ae889f0105012632180490ac216c2024c7c3001a01c403d8049030a21bc30e864309ca01ac7b185b30aca523c2648547216a0bb48c0831f042a083c404407b800a01c40438063009207c4020886f199a11d4035801b0fda2b9c558807b1356207c3708041155101ee002847515ce28d45548475030a2a5c5ef8339121a214c38c8093108618143018aa714361d9c63682db019e22ac4c8807a81272f7c4b88475030a2a5c429871907da) (q (ReplayFast.packedGroup 6 0x2402c86690eea008c006802f002a286c62080c308223e6c5268aad07b61bcc40f8b79135626c44d489b3121a248c4bf8b3f11460c1c00f818905a6012455489eb10363b9c6968c2d146a40c466a80350f4a04540e04049801206243ba82d3004600345568c411f36005401784110cd2286c061867b0d4e50e40244059805e00540118059114a286c62080c30822293455480cf15560f6c40f865b135626c44d9894b121a248c4f5897f11461634588801f02de05d4589888f02c253443a84059804601643a8802f149a005420880090cce1a9c4528a1b018619ec379881f135626a44d9890d12462cfc4518b1103120124169943880b3005450d802f149a0f6c20880090d4e2294061867b0f161dfc6b88aad0de6207c5bc89ab135226cc02a890d12462cfc4518b1101c2012652683db1a5a327c616402f804600540618009005e01244378a1b00da016403882fa80db19a43ba885107b22cd426185a100aa07ba02cc6690eea31046b886190476059ca1b869909820542024c0150012030c011802f1552286c4378aad0de6207c4d8897f133226ac4c28c411f360eb45c68aab29a2047415a874f0cb6330c0dd84cf09a64c0c024805900e201440c3845f01650166981886f155a19ec0f884f11ae206ac169803302fa06640e48a3480931d245f2872301da3ecc47c88a6805f199c0248bd9005e130416987d303863382017c1b717b213042cd81c3005d012642584808047298c02c8023014a012455980150012030c2088a4d019e0f6c001881f0e1226ac4d4890d17820c1c77c81892ad501ae16f82e080b301b401180a50fda012400a80c300122acc7cd8aa9019e207c4d589b1135226cc44f890d12fe2f0459f88a31eee04344c580291212016438c86691a8228d403582db08664eac03f9031057501660678aa915662aac18d811d1b3231fc6348627099e016451a406d801202943bf814109e101667248d40809300540048667014a1dfc3c086fb030e012452680b1030a062c0278d7100d9012600486fb0efe061c5ec4023802a286a00fc837019210aa004c063154e298c02c8327003e005406180230012286c620807b0e320034024881f1366228c4d8897f1356248c48684111f3629345548aad0a0e0f6c4b68b110ca627acab38ff9031a1634751888f11fa23ac11781cd01922e6c96d407b95521b5440f89b112fe21bc03d405994c6008c00a8d5b003e030c0048a1b1882016438c800d0092207c4d589a9121a248c59f8f9b149a28d45548d2d155a30b41ed8b1105de194c1d88ff903923c5c75188fc80b3008c00a8d5b003e030c0048a1b1882164498388a5149a2aac51a8aa91a5a0f6c36a8b791ae6207c0c689ab135226cc491894b1d3a2cfc45193db0b1a22347018b51018e2304057939c803f00241a28059002a008c0048ed90cde206c00f8ac10b3e41142ce401f92a619bc3e98c4103064d2c8f88747003e15940a84059802a008c0048ae924ee021402c8aa6810b21bc00440598d4e030c50d8c41010a16342c58aad00b22bea042cd5b114a030c5558aad238a2bea02cc9ab121a26a459f8a63149a2aac6168aad12da0f6c114903b039d008e03180150186017c004886f017e207c4d8897f0046019403d8e5b00b2102c6b8861b0c32213c11d80b701aa2c140758c3e80f72db404a4023802a030c02f800900ca10ec011805920d9008e032843b0fbe21bc05f881f135625c455681ed0e6212c40ed859b01d20a4a004cab300c60054004807b0186008c061882f0822298c5538a4d1436025c04e83db103e26ac4d489b312462f0445183b319ba11ec06585d905063bfc736407b801205042ce859b0c6a05e2011ca63149a02741f140099566018c00480a50ede008c417805f002a030c032807b010a1b443708cb10f8236c204ec6ed154d021640f8d1713521e645e084e510b6102c212884f08f901ee41786270c5e18c474f8089154e286c59b8a351552207c16d8653036a26ac4d48ea1117622dc0c68ea280d7286c531882f05fa28d404282db0866045c8a6807b09fd00260318023105e017c00a80c3001201ac03240898b6216cc27080bb28bd01ae55386ed103e345c4d4831b1782216c08584250111002600a80c30046017c3138aa70dda207c4d48bc1167e01ac6b8861b01a2002475282fc80132aac1798d41013a0c6c33c8d2b095610942dc8fb90142002204ecd4109aa19c422d845d0be249c2035caa70dda189c02f80650b3a166c74f80a90139008e559805f0282078c09c813500d6008c031406b82820904052806b0ede04bc91a4023804620b45554023802a030c02f814103c6189c50d80650b3a166c039805500460f6459a84bd00d202ec0aa8581139a243c44f8309103e0b6c2804097812e298a085c1c714c5038e0a480df244903862d084c10d1e50e206ac63521b21d12054c1650b62128c6d640a78b360ca42618695246900ee01d8b94802b00547df86190105025e559842d149901ee4f58b168087421c54340238086214200ac0831ae2186419180230efa0054032807b00bd009e40788150bc500560418d7100460c8c30c861b014a019403a81fb002a017c57984c7004e025c81640278cea489471891f10a325232011c0830646018c011802710de019457984b103d9009e04183230c32186c6b8814100c6) (ReplayFast.packedGroup 6 0xfc448480fb17c5014e00d87671082097c340404d80361b5440f89a9178226c44bf89ab00860f9c651404380362f7c9c786d50ca61edc92e89771cea419200ccaa70036006450d8c4110a61a9c03d8591009a1fb43738afb135626c44d4897117be24344cc8b3f011234343ad8037127e2d9c4208121114e0f645318caf1556110c227866f0fa6365c02981f11bce010c51a40539402064c6458ec71fca12c475480331c5201744f186c9083203cc11981e6805b000c01640498036000c0248ace809b014c02686d1017e006403d87c909062ba420c8065087601a484e816928321672029c347009b022400c881f13562f7c556801b001a21dc0294049935626a44a590b905b6065a00cc01900060252021c2db007300e44de87f2807322bc4c88dbd1b5215443df403780361d843018cc6804f000c04840198006024455380270032286c0448aad0e060b3c5748037003601ec2c8809d103e331c4d585fb17be048465780431555009e5538aad016201ec00c8a1b011200e41a3801b0b22207c66389ab12e22f7c4c98841004e0fd4305404380e201643b88dc50896090402140398e923e640388a4c804f006c8018a0080332a9c55980190dda207a00cc0030122022450d8019155a027400d82cf00261c0c4d58bdf13262d9c4d48b3f178201ec2c88ae9006e20fc4208caf0c060f6451a812116b60b6c08b8ad115562c4c21887c101b630542a48419004d00de3a4813d1f31009e026803080332a9c5598a1b00f6006404483470d4e1644500801b198e181440f89ab0c062f7c4c988af121223bc4538b5b164226a459f8bc11362228449d890d0326322c050828110223f945688c1b162600dc31790051a2d006650d807b0b22012400c834700361d943b386a7103e26ac4d489b3113e2f7c486893b004a2f044518b67115e2d6c453890911b6233c01383ed04ba043454a8425086a2c4c2a4862f1a2e155401c89f513ee44ec179814f015a3e0405580cd032a17942c289fc8073006c0c98c99060e041440a85e4804f006c3b38765103e26ac5ef8b67115e242447789a9167e2f044d888a1121a27e40508117015100660018049143601ec2c88ad5010e2834a2e8a6f103e026c4d589b113660eb44b8890d127622844518019004e000c53790ef007201f200cc01b003214c4299852b0d06432c40886590cae049c2f188d3006e224a01cc00314de28340438749049e1d54877819103722b3c21281bb04d219bc3e09077219202ca013c01b103e26a45e0810d1366228c4d5893b121a25c404b80a707d631b464c83070d0600e407880f7102a0b7c013847b0bbe126421a862f1629029e00d810d0ed6229c80389050225025e04f80968093286c353807b0b2211d41a3881f014e26c44d488a117822cfc0448049140202a600d8767103e26ac5ef8b670eca22bc48482bd115623bc5ad875313522cfc5e089b1114224340c980a103f235cc56881bd107a2c4c751862f2351029e00d832708ea286c353807b0b22207c4d589b113522f7c48688a1178202245b387670eca22bc4778909140202860c98281057a07e40e88e3f01f9027e07f8101061d025e4b1860c812b1fb4049408980062ac2042c003012501fe00d836e80f72c2c0314013870a004a01ec9e320922932009c03d0026077404f8453175901c63e081be80df006c3dc828a80db006c1fa8be301fe2de2028c0d91b8a038a024c01b022e111c4fa403d859e1c0c62e401b8006006a004c03d00ba0a92001c00910fa000a021c0d91929000e031800910e2000a01fc3931b2500f63378bfa802b00f40cd40039566005400184171615001e1d48b0a80072c2c0018141002a001c03281770282029a003c141001200fc6dc8bcb098604bc7b4400396162ab40328007000601bca078a1b049a010c4b08d068007001c03781ad105e0194a078a1b049a000c574933b1a2e29344d8862712fe0224028400780ca005401f8007031e010c4e68ca115561bcc57480c1160646bc5544043905e215c79b8042800f005401f81ad000e040c4e6889f15e9001e00483ff035a005401f882f00ca02b451a8aab281e286c57482db0de6169440f87a91a2e001c053859f135626c44d486270c6203442608e9d12fe2cfc044803300922aa432f81c0807f1dd400481f304cd008e0c48c1a802b2ab40048023081e005401f806480cf03940779162807f1fac585402380da019400a8aa7155637aca078b6d143619546458a0115d203040ce8aa8802b2ab45538b0b00ce0024032803f081e0054242818915562db40818c110045019e032803f161600241c9840f266201d424281d704ce019c84b8df7228a01748f7877d0e8a0a9477d40678012099c46a8066807f005403280ad035a356c57d89ab13522f0459f8a351bd62934574812b08722c942d2803e80df01c40324015955a2a9c0328009002a54cc585401580de06b41d68afb135625c44c289b1133226a45e086e7155637aca078b6d143627245ca802302c6005202cc13500b101c60d9800880df0024036806f161501b60328ae9001208d45854059826e2ccc06f8030807b138401e4049911e2324589808f059500260318009161500ee1ba830c806b48b453183751e2900be23f912b08f5008e32a8b3a803f064c7664015991e404c3ce90fb025a00ea004c06314c6))) (q (q (ReplayFast.packedGroup 6 0x2f7c01783e507ce25c42c8801d0cfe1a0429782d90156532445380870002163a00dc00507222acc55380050b22006c1ec83e703ae206c16c8aa9103e26ac5ef938f13522cfc5e089b112fe01fc0488a348037207c4d58bdf271e248c050802f0a6628d430580f51b0500660028075219a05140a380dc802702240098065000a019c344401383e21e0c40f89ab17be006423a801121fe004c7cc4019800a1e0c40f89ab13522f044d8897f06fe0bac00d8a4d00320f64a6d831f003e0074553401f800a067c023401b8036298c0028bdf06fe0bac0ac80f90a4a051c09a81a11f324c1c00e802f156a2afc55b83e707ca02a4019401d800a448c555401b800a0dfc1758a45149e056407c9123028e04d40d08a528033207c05089ab136226a4302897f17822aa45598043154d004e002837f05d6381440d8f651486075c2f8816b26fa041c01e40118176294452d8a4f0fda00a2007c2ff000b003c0168063011201945748005002206b400c80131436003c6208b0b087606bc0308a0102e229345ec83f309823c6460485390181004600283450025001603280890022003c23a801b000a004c4298c4114362aa455680c5146a28046488337006e050c16d93ab02e226c44d4806d133222844bf8b3f115e0cbc4968129186611143588da703ea13cc3fb401b8022003c0098a1b0036293406281711401006e22a8387009641241799165056635940f48b47182900460448a1b003606b4008800f003a2aa455680c5146a2c044d58bdf121a2c2c98180230bf602bc6798749003e2aaa011c8450b39007e146815d00aa008c169401d9436006c0d6800f1552293402d8aac8037004c57484552539004e042800f801e0074031801b001e06b400989611435006e007801b003b030c031401b90ee017c031807b00ca003c06181ad06a2026474f904903ca2c0c2b592851d223b9c040801b026a044401880c1059e025c2bc401b818606b47fa804112c2284a007c06315d2019400d808f001e00745858045001e1f2470686fb163a106421d802b035e31647db8069016900767278e9e80372ba4032800f011e286c006801f003a006c035806f00e2014c01282db0dc6071401d89b1135225fc59f804f1af1006e00f808f001e286c0068c4100364ddc51a8fef05b60fb4554865b018e29da00dc01d003e02b4047800f14360034620859115562aa437093eb13562f7c486811b003628d416d837920662314751939d01ce3cf44fc401d81122aa458580450e12003c047800d0192130c26080d1003a01cc25a859d0bf6042402c88bf0091016687086e1014101269818832803f003c0478a1b001a31040258099014601f4035807100a6007c01283db0cb60b74371803b00922de42bf80550162016203ec00f001a012c045807c8147028c02240b19ca60552051c709019a2c2a047c877001d013e5da832e801f018c0138b0b009e02c4022800f0df601945268b690191013e5858045001e1bec3338781009e2ba403281e1073a055c0398b1d0179003e031800f161500ce73a905c801f018c0138ae914362acc06580b1011211d4526800f1552033c5558a01103e26c44d4897f178202da007c0450b4a11d43f686690eda35040f58aa9019e28d45008c91103e0b6c0a189b113524eac450897f17822cfc21f844101460cbc70f88ad03f2003c4668189011e09a416980328197032c01340cd80ca2c0c0aa84a30191032e0448ae9008a032c26184c100ca0334068c7090f1e013c0c58cac819b0e7403981570b3a069c2fd8749019e02ba065c0450e120194064c59518120cfa022c01100c5000e00180448037006c5b340c7803605b2060c00302bd02ee0018a548097000c02540b780360eba059c01b034902be00d8cc68157006c24e40a980361eda053c0030c2d028e00d85568143006c5f1409f8036251a04dc01b2229025e0018420812b000c4c6409380360a0a048c01b0255021e00d88ba80e3000c567406f80062902035c00314dd01660018a8280a7000c563405180360ec201ec003083d00be00d8840804b000c506401f80062962008caa700322aa40018ab10daa004450d807b0b2200bc55640118006004400686d5143601ec2c8881f13562ac40908aaa8023000c0498019155200445598a1b00062ac43f6801f00361b5440f89ab121a0fd45318be30052064c04f401f8daa207c4d58bdf0ca625c402989a9178226c44bf889f00fe298c21b8ffe802302240388a1b156601ec00d86d5103e26c44bf89a9178244d44d5925d004a194c4b88bdf00a62cfc4868591024229345558ae9003e01b44a5807f115e229c08c8ad111fe489451a8231007a11240288a01070a0044458806f006101460c981731e5e3aa424d888c803f006c36a881f13560094526865312e22f7c02989a9178226c44bf88a105b628d400f83f516ce2f8c02885fb0976016200fc2db146a0094526844905b244d492e86d508ea1fb403f88ab115e04640358909244a125c15e8c150be213d41a7801f140101f64d58b9280e30064554406f81d612c47f38b08805f006c329881f13562f7c4c989710eb6048c1818bf7108214bc0c681010146034a014c01b0daa207c4d48bc1136225fc03789ab24ba194c4b88bdf00a626cc4518029023e10dc88a8b59005d00a600d86d50ca61edc037807f0052) (ReplayFast.packedGroup 5 0x1c008800f0af5004600280110002004e1a889d880232c2c00380030022469c0004011803e0012003cb0b00ca2ba40028075000600041a890cd15e6001c2a09097174e0374251848502ae00fc0d8821108ae1252007c0050006015c606400b80162972001c003010900360fb8a6280170dd44fd40038006009a004c00b0009000e0018ae8800f00140ac90cd0a822bca001c0010006469c0028b0b00020d440328019219a01d457985d50a822e9c09280c1094648542d88c27281a056a001c00500ca026458d8e9f0ad616d2000c0891616001400180011881000e003802680030004032800315d1001e585801100032c2c04e800500023e6405785fb01050006002801b002a00043e9800d0cde001c02e86c9011a01e44af8f7b012a254a003c00d017e000440f89ab00122f7c4918015001e1f4c4298007013e180c30289a9167e26c44cc866f0e321a9c0f88013002e043c01090ff12d228b41718038802f006c911400f801e1f4c04f866f1572339c00b80208037005400087d3001a002405f881f13562f7c04f89230cde49dc087802102fd0056006800901490036004800d004d002657480050002005400d8008802b2c2c0028001087a0e4400d80bf0cde207c4d58bdf0046206c00e949d0029008e042801b95d22c2c0028001003637140a991f500c9006e000814d0f820014337949d064a1d040cd813301d1001e0038c410109001e0038c41004d001e000801b15be00143e08023000e371403b81450b39001e002866f000e1d040e59145212e4fb403b88692a99008e00287c10cde054c0e9401b800200143e0866f0036382c0cd80e9083204c43818133172100863a49191107a1d6c3a094c7147a0894171805080370c9400240078cde00840a380d680030194044801b005a2c2c002839313b22c2c00280010036001c5a689ab17be008c1c9801d15d1007e1478c0d000a01d463093c0800f001400d8bc9103e26ac5ef801f000e008e5268aad14c62e24553401f800a001c002801b1792207c4d58bdf072e00045748b0b003b001403a90cd15e617542fd8541016643645a380a680370224032801b15d200140008c4100062c2a00dc001001a006c3c1881f13562f7c92a401b90ee00060138b0b0002004600880648027348c0024011800a0e4c4ec400195d22c2c0098089000229345598b4d13522cfc5548a0106c628d2000c1f1000200443c183dd002611d4534881f1a1e26ac4d489b301362f7c5e088a321fe11e423d90ef0a662d6c0498ab2800329345318001154e2acc0268aa880031e0c002839103e2004c2d2881f135626a400d8bdf1f324c1c0598aa7001e)) (q (ReplayFast.packedGroup 2 0x4176800301722c2a001c00500020bb458580750b3a167c5be881a80030194003800300020024576800b006a106c002400b800a000400980070002002400685c70015003600280090002001c57682eb06a201d4344899b0346447c1bb400980120004003800c80132c2c002800705d60022003c0650002) (ReplayFast.packedGroup 0 0x318065000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  intro h44 h48 h58 h59 h100 h105 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z2896 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,(R (R Z4040 u48 48) u112 112),Z977,Z977⟩,Z1512,Z2336⟩,⟨⟨(R Z473 u66 66),(R u128 (R Z3311 u112 112) 128),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1118 7),Z4120,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1613 u64 64),(R Z2563 u58 58)⟩,⟨⟨(R u6 Z653 6),Z3525,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1271,Z1863,Z2678⟩,⟨⟨(R u65 Z834 65),Z3792,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1404,(R u57 Z2072 57),Z2791⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3096 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4058,Z1002,Z1002⟩,Z1532,(R Z2378 u112 112)⟩,⟨⟨Z519,Z3335,Z519,Z519⟩,⟨(R u71 Z1153 71),Z4137,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1661,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3589,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1319 u122 122),(R Z1901 u69 69),Z2721⟩,⟨⟨Z875,Z3837,Z875,Z875⟩,Z1420,(R (R Z2168 u105 105) u122 122),Z2810⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z3180 u58 58) u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1045,Z4075,Z1045,Z1045⟩,Z1553,Z2424⟩,⟨⟨(R Z578 u108 108),Z3412,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1191,Z4153,Z1191,Z1191⟩,Z1727,Z2633⟩,⟨⟨(R u71 Z730 71),Z3661,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1360,(R u70 Z1949 70),(R Z2748 u125 125)⟩,⟨⟨Z903,Z3877,Z903,Z903⟩,Z1459,(R u44 (R u36 Z2231 36) 44),Z2833⟩⟩,⟨⟨⟨Z440,(R Z3237 u59 59),Z440,Z440⟩,⟨(R u6 Z1076 6),Z4093,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1575,(R u57 Z2505 57)⟩,⟨⟨Z625,Z3488,Z625,Z625⟩,(R u57 Z1226 57),Z1786,(R u36 Z2655 36)⟩,⟨⟨(R u1 Z795 1),Z3742,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1383,(R u71 Z1991 71),Z2767⟩,⟨⟨Z937,Z4022,Z937,Z937⟩,Z1487,Z2300,Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2908,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z4044,Z982,Z982⟩,Z1517,Z2348⟩,⟨⟨Z484,(R u128 (R Z3316 u112 112) 128),Z484,Z484⟩,⟨(R u7 Z1126 7),Z4125,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u128 Z1620 128),Z2568⟩,⟨⟨(R u70 Z668 70),Z3550,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1292 u58 58),(R Z1875 u5 5),Z2686⟩,⟨⟨Z845,Z3806,Z845,Z845⟩,Z1408,(R u57 Z2080 57),Z2796⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z3111 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1019,Z4062,Z1019,Z1019⟩,Z1536,Z2393⟩,⟨⟨(R Z525 u67 67),Z3373,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1163,(R (R Z4141 u48 48) u112 112),Z1163,Z1163⟩,(R u65 Z1679 65),Z2607⟩,⟨⟨(R u7 Z703 7),Z3598,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1343,(R u6 Z1914 6),Z2726⟩,⟨⟨Z882,Z3858,Z882,Z882⟩,Z1426,Z2183,Z2814⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3184 u58 58) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z4080,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1561,(R Z2430 u112 112)⟩,⟨⟨Z596,Z3424,Z596,Z596⟩,⟨Z1200,Z4157,Z1200,Z1200⟩,(R (R Z1743 u66 66) u100 100),(R Z2642 u123 123)⟩,⟨⟨Z742,Z3670,Z742,Z742⟩,(R Z1371 u123 123),Z1958,Z2753⟩,⟨⟨Z913,Z3881,Z913,Z913⟩,Z1466,(R u44 (R u36 Z2238 36) 44),Z2837⟩⟩,⟨⟨⟨Z451,Z3257,Z451,Z451⟩,⟨(R u70 Z1091 70),Z4097,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1581,(R u121 Z2519 121)⟩,⟨⟨(R Z631 u69 69),Z3498,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u57 Z1235 57),(R (R Z1796 u67 67) u100 100),(R u36 Z2659 36)⟩,⟨⟨(R u1 Z804 1),Z3757,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1387,(R u71 Z2000 71),Z2776⟩,⟨⟨(R Z947 u67 67),Z4027,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1492,Z2306,Z2857⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z2926 57),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z989,Z4048,Z989,Z989⟩,Z1522,Z2361⟩,⟨⟨Z503,Z3320,Z503,Z503⟩,⟨Z1132,Z4129,Z1132,Z1132⟩,(R u128 Z1628 128),Z2574⟩,⟨⟨(R u70 Z676 70),Z3568,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1297,Z1883,(R Z2696 u100 100)⟩,⟨⟨Z858,Z3824,Z858,Z858⟩,Z1412,Z2117,Z2802⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z3118 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1028 u5 5),Z4067,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1540,Z2398⟩,⟨⟨(R u44 Z540 44),Z3380,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1174,(R (R Z4145 u48 48) u112 112),Z1174,Z1174⟩,Z1693,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3614,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1347 u59 59),(R u6 Z1924 6),Z2732⟩,⟨⟨(R Z892 u66 66),Z3862,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1450,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2819⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z3209 u122 122) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1060 6),Z4084,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1565,Z2488⟩,⟨⟨Z609,Z3443,Z609,Z609⟩,⟨(R Z1210 u72 72),Z4161,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u36 Z1747 36),Z2647⟩,⟨⟨Z766,Z3710,Z766,Z766⟩,Z1375,(R u7 Z1968 7),Z2757⟩,⟨⟨(R Z924 u3 3),Z3885,(R Z924 u3 3),(R Z924 u3 3)⟩,(R Z1477 u125 125),Z2278,Z2841⟩⟩,⟨⟨⟨Z459,(R u128 Z3294 128),Z459,Z459⟩,⟨(R u70 Z1099 70),Z4101,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1585,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z638 6),Z3508,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u121 Z1252 121),(R u44 (R u36 Z1804 36) 44),(R u36 Z2663 36)⟩,⟨⟨(R u1 Z811 1),Z3776,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1391,Z2005,Z2782⟩,⟨⟨Z951,Z4031,Z951,Z951⟩,Z1497,(R Z2324 u105 105),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u121 Z2943 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z996,Z4053,Z996,Z996⟩,Z1528,Z2372⟩,⟨⟨Z510,Z3327,Z510,Z510⟩,⟨(R u71 Z1146 71),Z4133,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1647 1),Z2583⟩,⟨⟨Z686,Z3575,Z686,Z686⟩,Z1309,Z1890,Z2700⟩,⟨⟨(R Z868 u2 2),Z3829,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1416,Z2161,Z2806⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3158,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z4071,Z1037,Z1037⟩,Z1547,Z2419⟩,⟨⟨Z574,Z3386,Z574,Z574⟩,⟨(R Z1184 u8 8),Z4149,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u36 Z1707 36),Z2624⟩,⟨⟨(R u71 Z723 71),Z3619,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1353,(R u70 Z1940 70),Z2739⟩,⟨⟨(R Z897 u66 66),Z3873,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1454,(R (R Z2222 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨Z427,(R (R Z3233 u59 59) u64 64),Z427,Z427⟩,⟨(R u6 Z1069 6),Z4088,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1570,(R u57 Z2497 57)⟩,⟨⟨Z616,Z3469,Z616,Z616⟩,⟨Z1216,Z4165,Z1216,Z1216⟩,Z1760,Z2651⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3733,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1379,(R u7 Z1977 7),Z2762⟩,⟨⟨Z929,Z4017,Z929,Z929⟩,Z1481,Z2289,Z2846⟩⟩,⟨⟨⟨(R Z468 u66 66),(R u128 Z3301 128),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1105,Z4116,Z1105,Z1105⟩,(R Z1609 u64 64),Z2537⟩,⟨⟨(R u6 Z647 6),Z3517,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u121 Z1260 121),(R u44 (R u36 Z1817 36) 44),(R u36 Z2667 36)⟩,⟨⟨(R u65 Z826 65),Z3784,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1395,(R (R (R Z2059 u72 72) u100 100) u112 112),Z2786⟩,⟨⟨Z973,Z4035,Z973,Z973⟩,Z1508,(R (R Z2328 u105 105) u125 125),(R Z2885 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z2899 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z4041,Z978,Z978⟩,Z1513,Z2337⟩,⟨⟨Z474,(R u128 (R Z3313 u112 112) 128),Z474,Z474⟩,⟨(R u7 Z1120 7),Z4121,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1614,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3539,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1274,Z1866,Z2680⟩,⟨⟨(R u65 Z835 65),Z3801,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1405,(R u57 Z2074 57),Z2792⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3102 u108 108) u122 122) u123 123),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1003,Z4059,Z1003,Z1003⟩,Z1533,(R Z2379 u112 112)⟩,⟨⟨(R Z521 u67 67),Z3339,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1155 71),Z4138,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1670 65),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3591,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1320 u122 122),(R Z1902 u69 69),Z2722⟩,⟨⟨Z876,Z3839,Z876,Z876⟩,Z1421,(R (R Z2169 u108 108) u122 122),Z2811⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z3181 u58 58) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1048,Z4076,Z1048,Z1048⟩,Z1555,Z2425⟩,⟨⟨(R Z579 u108 108),Z3413,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1194,Z4154,Z1194,Z1194⟩,Z1736,Z2636⟩,⟨⟨(R u71 Z732 71),Z3663,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1362,(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨⟨Z905,Z3878,Z905,Z905⟩,Z1460,(R u44 (R u36 Z2232 36) 44),Z2834⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u128 Z3245 128),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1077 6),(R (R Z4094 u48 48) u112 112),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1576,(R u57 Z2506 57)⟩,⟨⟨(R Z627 u69 69),Z3489,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u57 Z1229 57),Z1789,Z2656⟩,⟨⟨(R u1 Z798 1),Z3746,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1384,(R u71 Z1993 71),Z2768⟩,⟨⟨Z939,(R (R Z4024 u48 48) u112 112),Z939,Z939⟩,Z1488,Z2301,Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2923 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4045,Z986,Z986⟩,Z1518,(R Z2351 u48 48)⟩,⟨⟨Z490,Z3317,Z490,Z490⟩,⟨(R u7 Z1127 7),Z4126,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u128 Z1622 128),Z2570⟩,⟨⟨(R u70 Z670 70),Z3563,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1293 u58 58),Z1879,Z2688⟩,⟨⟨Z847,Z3816,Z847,Z847⟩,Z1409,(R u57 Z2081 57),Z2797⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3112 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4063,Z1022,Z1022⟩,Z1537,Z2394⟩,⟨⟨(R Z526 u67 67),Z3375,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1168,(R (R Z4142 u48 48) u112 112),Z1168,Z1168⟩,(R u65 Z1682 65),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3610,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1344 u59 59),(R u6 Z1915 6),Z2727⟩,⟨⟨Z884,Z3859,Z884,Z884⟩,Z1427,Z2188,Z2815⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u128 Z3198 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z4081,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1562,(R Z2431 u112 112)⟩,⟨⟨Z599,Z3425,Z599,Z599⟩,⟨Z1202,Z4158,Z1202,Z1202⟩,(R Z1744 u66 66),(R Z2644 u123 123)⟩,⟨⟨Z745,Z3684,Z745,Z745⟩,(R Z1372 u123 123),(R u7 Z1962 7),Z2754⟩,⟨⟨Z916,Z3882,Z916,Z916⟩,Z1468,(R u44 Z2239 44),Z2838⟩⟩,⟨⟨⟨Z453,(R (R Z3263 u123 123) u125 125),Z453,Z453⟩,⟨(R u70 Z1093 70),Z4098,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1582,(R u121 Z2522 121)⟩,⟨⟨(R Z632 u69 69),Z3500,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u121 Z1246 121),(R (R Z1797 u67 67) u100 100),Z2660⟩,⟨⟨(R u1 Z806 1),Z3763,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1388,(R u71 Z2002 71),Z2777⟩,⟨⟨(R Z948 u67 67),Z4028,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1493,Z2311,Z2858⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u57 Z2927 57),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z990,Z4049,Z990,Z990⟩,Z1523,Z2362⟩,⟨⟨Z504,Z3321,Z504,Z504⟩,⟨(R u71 Z1139 71),Z4130,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u128 Z1629 128),Z2577⟩,⟨⟨(R u70 Z677 70),Z3570,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1298,Z1884,(R Z2697 u100 100)⟩,⟨⟨Z860,Z3826,Z860,Z860⟩,Z1413,Z2124,Z2803⟩⟩,⟨⟨⟨Z368,(R u57 Z3122 57),Z368,Z368⟩,⟨Z1032,Z4068,Z1032,Z1032⟩,Z1541,Z2399⟩,⟨⟨(R u44 Z543 44),Z3382,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1176,(R (R Z4146 u48 48) u112 112),Z1176,Z1176⟩,(R u36 Z1696 36),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3615,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1348 u59 59),(R u6 Z1925 6),Z2733⟩,⟨⟨(R Z894 u66 66),Z3864,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1451,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2820⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3211,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1063 6),Z4085,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1566,(R u57 Z2490 57)⟩,⟨⟨Z610,Z3445,Z610,Z610⟩,⟨(R Z1213 u72 72),Z4162,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u36 Z1749 36),Z2648⟩,⟨⟨Z768,Z3716,Z768,Z768⟩,Z1376,(R u7 Z1971 7),Z2758⟩,⟨⟨Z925,Z3886,Z925,Z925⟩,(R Z1478 u125 125),Z2280,Z2843⟩⟩,⟨⟨⟨Z460,(R u128 Z3295 128),Z460,Z460⟩,⟨(R u70 Z1100 70),Z4113,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1586,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z641 6),Z3510,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u121 Z1255 121),(R u36 Z1806 36),(R u36 Z2664 36)⟩,⟨⟨Z814,Z3778,Z814,Z814⟩,Z1392,Z2011,Z2783⟩,⟨⟨Z952,Z4032,Z952,Z952⟩,Z1499,(R (R Z2325 u105 105) u125 125),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z998,(R (R Z4055 u48 48) u112 112),Z998,Z998⟩,Z1529,Z2374⟩,⟨⟨Z512,Z3328,Z512,Z512⟩,⟨(R u71 Z1148 71),Z4134,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1649 1),Z2586⟩,⟨⟨(R u7 Z688 7),Z3577,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1312,Z1892,Z2704⟩,⟨⟨(R Z870 u2 2),Z3830,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1417,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2807⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3167,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z4072,Z1039,Z1039⟩,Z1549,Z2420⟩,⟨⟨(R Z575 u108 108),Z3388,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1186 u8 8),Z4150,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1710,Z2626⟩,⟨⟨(R u71 Z726 71),Z3620,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1354,(R u70 Z1941 70),Z2742⟩,⟨⟨Z898,Z3874,Z898,Z898⟩,Z1455,(R u44 (R u36 Z2225 36) 44),Z2829⟩⟩,⟨⟨⟨Z431,(R (R Z3234 u59 59) u64 64),Z431,Z431⟩,⟨(R u6 Z1071 6),Z4089,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1571,(R u57 Z2499 57)⟩,⟨⟨Z618,Z3470,Z618,Z618⟩,⟨(R u57 Z1220 57),Z4166,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1763,Z2652⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3735,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1380,(R u7 Z1978 7),Z2764⟩,⟨⟨Z931,Z4018,Z931,Z931⟩,Z1482,Z2297,Z2847⟩⟩,⟨⟨⟨(R Z469 u66 66),(R u128 Z3303 128),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1110,Z4117,Z1110,Z1110⟩,(R Z1610 u64 64),Z2541⟩,⟨⟨(R u6 Z648 6),Z3519,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u121 Z1261 121),(R u36 Z1822 36),Z2674⟩,⟨⟨(R u65 Z828 65),Z3786,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1400,(R (R (R Z2063 u72 72) u100 100) u112 112),Z2787⟩,⟨⟨Z974,Z4037,Z974,Z974⟩,Z1509,Z2329,(R u128 Z2887 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u128 Z2902 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z979,Z4042,Z979,Z979⟩,Z1514,Z2339⟩,⟨⟨Z477,(R u128 (R Z3314 u112 112) 128),Z477,Z477⟩,⟨(R u7 Z1122 7),Z4122,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1616,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3545,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1277,Z1869,Z2682⟩,⟨⟨(R u65 Z837 65),Z3803,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1406,(R u57 Z2076 57),Z2793⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z3106 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4060,Z1004,Z1004⟩,Z1534,(R Z2381 u112 112)⟩,⟨⟨(R Z522 u67 67),Z3341,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1156 71),Z4139,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1673 65),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3593,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1321 u122 122),Z1905,Z2723⟩,⟨⟨Z878,Z3841,Z878,Z878⟩,Z1422,Z2170,Z2812⟩⟩,⟨⟨⟨Z391,(R Z3182 u64 64),Z391,Z391⟩,⟨(R Z1051 u69 69),Z4077,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1558,Z2427⟩,⟨⟨Z580,Z3415,Z580,Z580⟩,⟨Z1196,Z4155,Z1196,Z1196⟩,(R (R Z1741 u66 66) u100 100),Z2639⟩,⟨⟨Z735,Z3665,Z735,Z735⟩,Z1365,(R u70 Z1951 70),(R Z2751 u125 125)⟩,⟨⟨Z907,Z3879,Z907,Z907⟩,Z1462,(R u44 Z2233 44),Z2835⟩⟩,⟨⟨⟨Z448,(R u128 Z3246 128),Z448,Z448⟩,⟨(R u70 Z1086 70),Z4095,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1578,Z2511⟩,⟨⟨(R Z628 u69 69),Z3491,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u57 Z1231 57),(R (R Z1794 u67 67) u100 100),(R u36 Z2657 36)⟩,⟨⟨(R u1 Z800 1),Z3749,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1385,(R u71 Z1997 71),Z2770⟩,⟨⟨Z942,Z4025,Z942,Z942⟩,Z1490,Z2302,Z2855⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2924 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z987,Z4046,Z987,Z987⟩,Z1519,(R Z2355 u48 48)⟩,⟨⟨Z493,Z3318,Z493,Z493⟩,⟨(R u7 Z1129 7),Z4127,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u128 Z1623 128),Z2571⟩,⟨⟨(R u70 Z673 70),Z3564,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1294 u58 58),Z1880,Z2691⟩,⟨⟨Z854,Z3817,Z854,Z854⟩,Z1410,(R u57 Z2083 57),Z2800⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3116 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4064,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1538,Z2395⟩,⟨⟨Z527,Z3376,Z527,Z527⟩,⟨Z1170,(R (R Z4143 u48 48) u112 112),Z1170,Z1170⟩,(R u65 Z1685 65),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3611,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1345 u59 59),(R u6 Z1921 6),Z2729⟩,⟨⟨Z886,Z3860,Z886,Z886⟩,Z1428,(R Z2196 u59 59),Z2817⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u128 Z3199 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),(R (R Z4082 u48 48) u112 112),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1563,(R Z2432 u112 112)⟩,⟨⟨(R Z601 u5 5),Z3427,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1204,Z4159,Z1204,Z1204⟩,(R (R Z1745 u66 66) u100 100),(R Z2645 u123 123)⟩,⟨⟨Z751,Z3697,Z751,Z751⟩,(R Z1373 u123 123),(R u7 Z1965 7),Z2755⟩,⟨⟨(R Z919 u3 3),Z3883,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1471,(R u44 (R u36 Z2243 36) 44),Z2839⟩⟩,⟨⟨⟨Z454,(R u128 Z3291 128),Z454,Z454⟩,⟨(R u70 Z1095 70),Z4099,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1583,(R u121 Z2523 121)⟩,⟨⟨Z633,Z3501,Z633,Z633⟩,(R u121 Z1249 121),(R u36 Z1800 36),(R u36 Z2661 36)⟩,⟨⟨(R u1 Z808 1),Z3771,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1389,(R u71 Z2003 71),Z2780⟩,⟨⟨(R Z949 u67 67),Z4029,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1494,Z2317,Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u57 Z2928 57),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z992,Z4050,Z992,Z992⟩,Z1525,Z2363⟩,⟨⟨Z506,Z3323,Z506,Z506⟩,⟨(R u71 Z1142 71),Z4131,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1634,Z2579⟩,⟨⟨(R u70 Z679 70),Z3572,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1303,Z1886,(R Z2698 u100 100)⟩,⟨⟨Z863,Z3827,Z863,Z863⟩,Z1414,(R u44 Z2130 44),Z2804⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z3123 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,(R (R Z4069 u48 48) u112 112),Z1034,Z1034⟩,Z1543,Z2401⟩,⟨⟨Z554,Z3384,Z554,Z554⟩,⟨Z1178,Z4147,Z1178,Z1178⟩,Z1701,Z2621⟩,⟨⟨(R u71 Z720 71),Z3616,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1350,(R u70 Z1935 70),Z2736⟩,⟨⟨(R Z895 u66 66),Z3866,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1452,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2821⟩⟩,⟨⟨⟨Z421,Z3231,Z421,Z421⟩,⟨(R u6 Z1065 6),Z4086,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1567,(R u57 Z2493 57)⟩,⟨⟨Z612,Z3446,Z612,Z612⟩,⟨(R Z1214 u72 72),Z4163,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u36 Z1752 36),Z2649⟩,⟨⟨Z771,Z3718,Z771,Z771⟩,Z1377,(R u7 Z1974 7),Z2760⟩,⟨⟨Z926,Z4015,Z926,Z926⟩,(R Z1479 u125 125),Z2283,Z2844⟩⟩,⟨⟨⟨Z463,(R u128 Z3297 128),Z463,Z463⟩,⟨(R u70 Z1102 70),Z4114,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1587,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z642 6),Z3512,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u121 Z1257 121),(R u44 (R u36 Z1808 36) 44),Z2665⟩,⟨⟨(R u65 Z821 65),Z3780,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1393,(R u36 Z2017 36),Z2784⟩,⟨⟨Z953,Z4033,Z953,Z953⟩,Z1500,(R Z2326 u125 125),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4056,Z1000,Z1000⟩,Z1530,(R Z2376 u112 112)⟩,⟨⟨Z513,Z3331,Z513,Z513⟩,⟨(R u71 Z1150 71),Z4135,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1650 1),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3579,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1317 u122 122),Z1895,Z2707⟩,⟨⟨Z872,Z3833,Z872,Z872⟩,Z1418,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2808⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3178,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4073,Z1041,Z1041⟩,Z1550,Z2421⟩,⟨⟨(R Z576 u108 108),Z3390,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1187 u8 8),Z4151,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1724,Z2627⟩,⟨⟨(R u71 Z727 71),Z3621,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1356,(R u70 Z1944 70),Z2745⟩,⟨⟨Z900,Z3875,Z900,Z900⟩,Z1456,(R u44 Z2226 44),Z2830⟩⟩,⟨⟨⟨Z433,(R Z3235 u64 64),Z433,Z433⟩,⟨(R u6 Z1073 6),Z4091,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1572,(R u57 Z2502 57)⟩,⟨⟨Z619,Z3472,Z619,Z619⟩,⟨(R u57 Z1223 57),Z4167,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1783,(R u36 Z2653 36)⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z3737,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1381,Z1979,Z2765⟩,⟨⟨Z933,Z4019,Z933,Z933⟩,Z1485,Z2298,Z2849⟩⟩,⟨⟨⟨(R Z471 u66 66),(R u128 Z3305 128),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1113 7),Z4118,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1611 u64 64),Z2548⟩,⟨⟨(R u6 Z650 6),Z3521,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1263,Z1852,Z2675⟩,⟨⟨(R u65 Z830 65),Z3787,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1402,(R u57 Z2067 57),Z2788⟩,⟨⟨Z975,Z4038,Z975,Z975⟩,Z1510,Z2334,(R u128 Z2890 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z2903 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4043,Z981,Z981⟩,Z1516,Z2346⟩,⟨⟨Z480,(R u128 (R Z3315 u112 112) 128),Z480,Z480⟩,⟨(R u7 Z1124 7),(R (R Z4124 u48 48) u112 112),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u128 Z1617 128),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z667 70),Z3546,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1291 u58 58),(R Z1874 u5 5),Z2684⟩,⟨⟨Z840,Z3805,Z840,Z840⟩,Z1407,(R u57 Z2078 57),Z2794⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z3110 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z4061,Z1013,Z1013⟩,Z1535,Z2382⟩,⟨⟨(R Z524 u67 67),Z3372,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1158,(R (R Z4140 u48 48) u112 112),Z1158,Z1158⟩,(R u65 Z1676 65),Z2594⟩,⟨⟨(R u7 Z701 7),Z3596,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1322,(R u6 Z1912 6),Z2724⟩,⟨⟨Z880,Z3854,Z880,Z880⟩,Z1423,(R u44 Z2175 44),Z2813⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3183 u58 58),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4079,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1560,(R Z2429 u112 112)⟩,⟨⟨Z590,Z3417,Z590,Z590⟩,⟨Z1198,Z4156,Z1198,Z1198⟩,(R (R Z1742 u66 66) u100 100),(R Z2641 u123 123)⟩,⟨⟨Z739,Z3668,Z739,Z739⟩,(R Z1370 u123 123),Z1952,(R Z2752 u125 125)⟩,⟨⟨Z911,Z3880,Z911,Z911⟩,Z1465,(R u44 (R u36 Z2237 36) 44),Z2836⟩⟩,⟨⟨⟨Z450,(R u128 Z3247 128),Z450,Z450⟩,⟨(R u70 Z1089 70),Z4096,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1579,(R u121 Z2516 121)⟩,⟨⟨(R Z630 u69 69),Z3495,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u57 Z1232 57),(R (R Z1795 u67 67) u100 100),Z2658⟩,⟨⟨(R u1 Z802 1),Z3756,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1386,(R u71 Z1999 71),Z2771⟩,⟨⟨(R Z945 u67 67),Z4026,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1491,Z2304,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R u57 Z2925 57),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z988,Z4047,Z988,Z988⟩,Z1520,Z2360⟩,⟨⟨(R Z496 u3 3),Z3319,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1130 7),Z4128,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u128 Z1626 128),Z2573⟩,⟨⟨(R u70 Z674 70),Z3566,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1295 u58 58),Z1881,(R Z2694 u100 100)⟩,⟨⟨Z856,Z3823,Z856,Z856⟩,Z1411,Z2086,Z2801⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3117 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4066,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1539,Z2396⟩,⟨⟨Z528,Z3378,Z528,Z528⟩,⟨Z1172,(R (R Z4144 u48 48) u112 112),Z1172,Z1172⟩,(R Z1687 u105 105),(R Z2618 u59 59)⟩,⟨⟨Z709,Z3613,Z709,Z709⟩,(R Z1346 u59 59),(R u6 Z1923 6),Z2730⟩,⟨⟨Z889,Z3861,Z889,Z889⟩,Z1433,Z2214,Z2818⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u128 Z3200 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z4083,Z1057,Z1057⟩,Z1564,(R Z2433 u112 112)⟩,⟨⟨(R Z602 u5 5),Z3441,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1207,Z4160,Z1207,Z1207⟩,Z1746,(R Z2646 u123 123)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3706,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R Z1374 u123 123),(R u7 Z1967 7),Z2756⟩,⟨⟨(R Z921 u3 3),Z3884,(R Z921 u3 3),(R Z921 u3 3)⟩,(R Z1476 u125 125),Z2276,Z2840⟩⟩,⟨⟨⟨Z457,(R u128 Z3292 128),Z457,Z457⟩,⟨(R u70 Z1097 70),Z4100,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1584,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z635 6),Z3505,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u121 Z1251 121),(R u44 (R u36 Z1801 36) 44),Z2662⟩,⟨⟨(R u1 Z809 1),Z3775,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1390,(R u71 Z2004 71),Z2781⟩,⟨⟨(R Z950 u67 67),Z4030,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1496,(R (R Z2323 u105 105) u125 125),Z2872⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z993,Z4052,Z993,Z993⟩,Z1526,Z2365⟩,⟨⟨Z507,Z3325,Z507,Z507⟩,⟨(R u71 Z1144 71),(R (R Z4132 u48 48) u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1640,Z2580⟩,⟨⟨Z682,Z3574,Z682,Z682⟩,Z1307,Z1889,(R Z2699 u100 100)⟩,⟨⟨(R Z866 u2 2),Z3828,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1415,(R Z2142 u58 58),Z2805⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z3124 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4070,Z1035,Z1035⟩,Z1544,(R Z2404 u48 48)⟩,⟨⟨Z556,Z3385,Z556,Z556⟩,⟨Z1181,Z4148,Z1181,Z1181⟩,(R u36 Z1705 36),Z2623⟩,⟨⟨(R u71 Z721 71),Z3617,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1351,(R u70 Z1938 70),Z2738⟩,⟨⟨(R Z896 u66 66),Z3868,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1453,(R (R Z2221 u108 108) u123 123),Z2823⟩⟩,⟨⟨⟨Z424,(R (R Z3232 u59 59) u64 64),Z424,Z424⟩,⟨(R u6 Z1067 6),Z4087,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1569,(R u57 Z2496 57)⟩,⟨⟨Z613,Z3465,Z613,Z613⟩,⟨(R Z1215 u72 72),Z4164,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u36 Z1754 36),(R u36 Z2650 36)⟩,⟨⟨Z777,Z3719,Z777,Z777⟩,Z1378,(R u7 Z1976 7),Z2761⟩,⟨⟨Z928,Z4016,Z928,Z928⟩,(R Z1480 u125 125),Z2287,Z2845⟩⟩,⟨⟨⟨Z466,(R u128 Z3299 128),Z466,Z466⟩,⟨(R u70 Z1103 70),(R (R Z4115 u48 48) u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1589,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z644 6),Z3515,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u121 Z1258 121),(R u44 (R u36 Z1810 36) 44),(R u36 Z2666 36)⟩,⟨⟨(R u65 Z824 65),Z3783,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1394,(R u36 Z2023 36),Z2785⟩,⟨⟨Z962,Z4034,Z962,Z962⟩,Z1505,(R (R Z2327 u105 105) u125 125),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4057,Z1001,Z1001⟩,Z1531,(R Z2377 u112 112)⟩,⟨⟨Z516,Z3333,Z516,Z516⟩,⟨(R u71 Z1152 71),Z4136,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1659 1),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3582,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1318 u122 122),(R Z1900 u69 69),Z2713⟩,⟨⟨Z873,Z3835,Z873,Z873⟩,Z1419,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2809⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z3179 u58 58) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z4074,Z1043,Z1043⟩,Z1552,Z2422⟩,⟨⟨(R Z577 u108 108),Z3401,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1190,Z4152,Z1190,Z1190⟩,Z1725,Z2630⟩,⟨⟨(R u71 Z729 71),Z3654,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1359,(R u70 Z1946 70),(R Z2747 u125 125)⟩,⟨⟨Z902,Z3876,Z902,Z902⟩,Z1457,(R u44 Z2227 44),Z2832⟩⟩,⟨⟨⟨Z437,(R (R Z3236 u59 59) u64 64),Z437,Z437⟩,⟨(R u6 Z1074 6),Z4092,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1573,(R u57 Z2503 57)⟩,⟨⟨Z622,Z3477,Z622,Z622⟩,(R u57 Z1225 57),Z1784,Z2654⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z3739,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1382,(R u71 Z1988 71),Z2766⟩,⟨⟨Z935,Z4021,Z935,Z935⟩,Z1486,Z2299,Z2850⟩⟩,⟨⟨⟨(R Z472 u66 66),(R u128 Z3308 128),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1116 7),Z4119,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1612 u64 64),(R Z2562 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3524,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1269,Z1860,Z2677⟩,⟨⟨(R u65 Z832 65),Z3789,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1403,(R u57 Z2070 57),Z2790⟩,⟨⟨Z976,Z4039,Z976,Z976⟩,Z1511,Z2335,(R u128 Z2894 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
